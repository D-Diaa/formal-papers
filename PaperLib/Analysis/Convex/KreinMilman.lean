/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.Straszewicz
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Milman's Converse and the Minkowski–Carathéodory Theorem

Convex-hull compactness of finite unions, Milman's converse to the Krein–Milman theorem in
Hausdorff locally convex real topological vector spaces, and the Minkowski–Carathéodory theorem in
finite-dimensional real normed spaces:

1. **Compactness of the convex hull of a finite union of compact convex sets**: in any real
   topological vector space, the convex hull of a finite indexed union or finite bounded union of
   compact convex sets is compact (`Convex.isCompact_convexHull_iUnion`,
   `Convex.isCompact_convexHull_biUnion`), realized as the continuous barycentric image of the
   product of the standard simplex with the product of the nonempty fibers.
2. **Milman's converse to the Krein–Milman theorem**: in a Hausdorff locally convex real
   topological vector space, if `K` is compact and convex and `A ⊆ K` satisfies
   `closure (convexHull ℝ A) = K`, then `K.extremePoints ℝ ⊆ closure A`
   (`Convex.extremePoints_subset_closure_of_closure_convexHull_eq`), and consequently
   `K.extremePoints ℝ ⊆ A` whenever `A` is compact
   (`Convex.extremePoints_subset_of_isCompact_of_closure_convexHull_eq`).
3. **The Minkowski–Carathéodory theorem**: in a finite-dimensional real normed space, every compact
   convex set `K` equals `convexHull ℝ (K.extremePoints ℝ)` without taking topological closure and
   without assuming closedness of `K.extremePoints ℝ` (`Convex.convexHull_extremePoints`).
4. **Sharpness and infinite-extreme-point witnesses**: necessity of `closure A` in Milman's
   converse on `ℝ × ℝ` (`Convex.extremePoints_closedBall_prod_not_subset_ball`), exact convex-hull
   recovery of the Euclidean disk from the unit circle in `EuclideanSpace ℝ (Fin 2)`
   (`Convex.convexHull_sphere_euclideanSpace_fin2`), and necessity of compactness in
   `Convex.convexHull_extremePoints` on `ℝ × ℝ` (`Convex.convexHull_extremePoints_strip_ne`).

## Main declarations

* `Convex.isCompact_convexHull_iUnion`, `Convex.isCompact_convexHull_biUnion`: compactness of the
  convex hull of a finite union of compact convex sets in a real topological vector space.
* `Convex.extremePoints_subset_closure_of_closure_convexHull_eq`,
  `Convex.extremePoints_subset_of_isCompact_of_closure_convexHull_eq`: Milman's converse to the
  Krein–Milman theorem and its compact-generator corollary.
* `Convex.convexHull_extremePoints`: the Minkowski–Carathéodory theorem on finite-dimensional real
  normed spaces.
* `Convex.extremePoints_closedBall_prod_not_subset_ball`,
  `Convex.convexHull_sphere_euclideanSpace_fin2`,
  `Convex.convexHull_extremePoints_strip_ne`: non-vacuity and hypothesis-sharpness witnesses.
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace Convex

/-! ### Section 1: Compactness of the Convex Hull of a Finite Union of Compact Convex Sets -/

section CompactConvexHullUnion

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- In a real topological vector space, the convex hull of a finite indexed union of compact convex
sets is compact. -/
theorem isCompact_convexHull_iUnion [Finite ι] {C : ι → Set E}
    (hcomp : ∀ i, IsCompact (C i)) (hconv : ∀ i, Convex ℝ (C i)) :
    IsCompact (convexHull ℝ (⋃ i, C i)) := by
  classical
  cases nonempty_fintype ι
  let ι' := {i : ι // (C i).Nonempty}
  have hunion : (⋃ i, C i) = ⋃ i : ι', C i.1 := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨⟨i, x, hx⟩, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i.1, hx⟩⟩
  rw [hunion]
  rcases isEmpty_or_nonempty ι' with h_empty | _
  · simp
  let Δ : Set (ι' → ℝ) := univ.pi (fun _ ↦ Icc (0 : ℝ) 1) ∩ {w | ∑ i, w i = 1}
  let P : Set (ι' → E) := univ.pi (fun i : ι' ↦ C i.1)
  have hΔ_comp : IsCompact Δ :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have hP_comp : IsCompact P := isCompact_univ_pi fun i ↦ hcomp i.1
  let φ : (ι' → ℝ) × (ι' → E) → E := fun p ↦ ∑ i : ι', p.1 i • p.2 i
  have hφ_cont : Continuous φ := by fun_prop
  suffices convexHull ℝ (⋃ i : ι', C i.1) = φ '' (Δ ×ˢ P) from
    this ▸ (hΔ_comp.prod hP_comp).image hφ_cont
  refine subset_antisymm ?_ ?_
  · refine convexHull_min ?_ ?_
    · intro x hx
      obtain ⟨i₀, hx₀⟩ := mem_iUnion.mp hx
      let w : ι' → ℝ := Pi.single i₀ 1
      let z : ι' → E := Function.update (fun j : ι' ↦ j.2.some) i₀ x
      refine ⟨(w, z), ⟨⟨fun j _ ↦ ?_, ?_⟩, fun j _ ↦ ?_⟩, ?_⟩
      · dsimp only [w]
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj]
      · simp [w]
      · dsimp only [z]
        by_cases hj : j = i₀
        · subst hj; simpa using hx₀
        · simpa [hj] using j.2.some_mem
      · simp [φ, w, z]
    · rintro _ ⟨⟨u, p⟩, ⟨⟨hu_Icc, hu_sum⟩, hp⟩, rfl⟩
        _ ⟨⟨v, q⟩, ⟨⟨hv_Icc, hv_sum⟩, hq⟩, rfl⟩ a b ha hb hab
      let w : ι' → ℝ := fun i ↦ a * u i + b * v i
      have hw_nn : ∀ i, 0 ≤ w i := fun i ↦
        add_nonneg (mul_nonneg ha (hu_Icc i (mem_univ i)).1)
          (mul_nonneg hb (hv_Icc i (mem_univ i)).1)
      have hw_sum : ∑ i, w i = 1 := by
        simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [mem_ofPred_eq.mp hu_sum, mem_ofPred_eq.mp hv_sum, mul_one, mul_one, hab]
      have hw_le : ∀ i, w i ≤ 1 := fun i ↦
        hw_sum ▸ Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ i)
      let z : ι' → E := fun i ↦
        if 0 < w i then (a * u i / w i) • p i + (b * v i / w i) • q i else i.2.some
      refine ⟨(w, z), ⟨⟨fun i _ ↦ ⟨hw_nn i, hw_le i⟩, hw_sum⟩, fun i _ ↦ ?_⟩, ?_⟩
      · dsimp only [z]
        split_ifs with hwi
        · refine hconv i.1 (hp i (mem_univ i)) (hq i (mem_univ i))
            (div_nonneg (mul_nonneg ha (hu_Icc i (mem_univ i)).1) hwi.le)
            (div_nonneg (mul_nonneg hb (hv_Icc i (mem_univ i)).1) hwi.le) ?_
          rw [← add_div, div_self hwi.ne']
        · exact i.2.some_mem
      · dsimp only [φ]
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [z]
        split_ifs with hwi
        · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwi.ne',
            mul_div_cancel₀ _ hwi.ne', mul_smul, mul_smul]
        · have hwi0 : w i = 0 := le_antisymm (not_lt.mp hwi) (hw_nn i)
          have hau0 : a * u i = 0 := le_antisymm
            (by
              have : a * u i + b * v i = 0 := hwi0
              linarith [mul_nonneg hb (hv_Icc i (mem_univ i)).1])
            (mul_nonneg ha (hu_Icc i (mem_univ i)).1)
          have hbv0 : b * v i = 0 := by
            have : a * u i + b * v i = 0 := hwi0
            linarith
          rw [hwi0, zero_smul, ← mul_smul, ← mul_smul, hau0, hbv0, zero_smul, zero_smul, add_zero]
  · rintro _ ⟨⟨w, z⟩, ⟨⟨hw_Icc, hw_sum⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hw_Icc i (mem_univ i)).1) hw_sum
      fun i _ ↦ subset_convexHull ℝ _ (mem_iUnion.mpr ⟨i, hz i (mem_univ i)⟩)

/-- In a real topological vector space, the convex hull of a union of compact convex sets indexed
by a finite set `s` is compact. -/
theorem isCompact_convexHull_biUnion {s : Set ι} (hs : s.Finite) {C : ι → Set E}
    (hcomp : ∀ i ∈ s, IsCompact (C i)) (hconv : ∀ i ∈ s, Convex ℝ (C i)) :
    IsCompact (convexHull ℝ (⋃ i ∈ s, C i)) := by
  have : Finite s := hs.to_subtype
  rw [biUnion_eq_iUnion]
  exact isCompact_convexHull_iUnion (fun i : s ↦ hcomp i.1 i.2) (fun i : s ↦ hconv i.1 i.2)

end CompactConvexHullUnion

/-! ### Section 2: Milman's Converse to the Krein–Milman Theorem -/

section MilmanConverse

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Milman's converse to the Krein–Milman theorem**: in a Hausdorff locally convex real
topological vector space, if `K` is compact and convex, `A ⊆ K`, and `closure (convexHull ℝ A) = K`,
then every extreme point of `K` belongs to `closure A`. -/
theorem extremePoints_subset_closure_of_closure_convexHull_eq {K A : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hAK : A ⊆ K)
    (hcl : closure (convexHull ℝ A) = K) :
    K.extremePoints ℝ ⊆ closure A := by
  intro x hx
  by_contra hxA
  have hU_nhds : (fun y : E ↦ x + y) ⁻¹' (closure A)ᶜ ∈ 𝓝 (0 : E) :=
    (continuous_const_add x).continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds (by simpa using hxA))
  obtain ⟨V, ⟨hV_nhds, hV_closed⟩, hV_sub⟩ := (closed_nhds_basis (0 : E)).mem_iff.mp hU_nhds
  have hV_symm_nhds : V ∩ -V ∈ 𝓝 (0 : E) :=
    Filter.inter_mem hV_nhds ((Homeomorph.neg E).continuous.continuousAt.preimage_mem_nhds
      (by simpa using hV_nhds))
  obtain ⟨W, ⟨hW_nhds, hW_conv⟩, hW_sub⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp hV_symm_nhds
  let W₀ : Set E := W ∩ -W
  have hW₀_nhds : W₀ ∈ 𝓝 (0 : E) :=
    Filter.inter_mem hW_nhds ((Homeomorph.neg E).continuous.continuousAt.preimage_mem_nhds
      (by simpa using hW_nhds))
  have hW₀_conv : Convex ℝ W₀ := hW_conv.inter hW_conv.neg
  have hclW₀_sub : closure W₀ ⊆ V ∩ -V :=
    closure_minimal (inter_subset_left.trans hW_sub) (hV_closed.inter hV_closed.neg)
  have hx_not_trans : ∀ a ∈ closure A, x ∉ ({a} : Set E) + closure W₀ := by
    rintro a ha ⟨y, hy_mem, b, hb_cl, hab⟩
    rw [mem_singleton_iff.mp hy_mem] at hab
    have hnb_V : -b ∈ V := mem_neg.mp (hclW₀_sub hb_cl).2
    have hnb_U : x + -b ∈ (closure A)ᶜ := hV_sub hnb_V
    have hxa : x + -b = a := by rw [← hab, add_neg_cancel_right]
    exact hnb_U (hxa ▸ ha)
  have hclA_sub_K : closure A ⊆ K := closure_minimal hAK hK_comp.isClosed
  have hclA_comp : IsCompact (closure A) :=
    hK_comp.of_isClosed_subset isClosed_closure hclA_sub_K
  have h0_int : (0 : E) ∈ interior W₀ := mem_interior_iff_mem_nhds.mpr hW₀_nhds
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hclA_comp.elim_finite_subcover_image
    (b := closure A) (c := fun a ↦ ({a} : Set E) + interior W₀)
    (fun a _ ↦ isOpen_interior.add_left)
    (fun a ha ↦ mem_iUnion₂.mpr ⟨a, ha, mem_add.mpr ⟨a, rfl, 0, h0_int, add_zero a⟩⟩)
  let C : E → Set E := fun a ↦ closure (convexHull ℝ (closure A ∩ (({a} : Set E) + closure W₀)))
  have hC_sub_K : ∀ a, C a ⊆ K := fun a ↦
    closure_minimal (convexHull_min (inter_subset_left.trans hclA_sub_K) hK_conv) hK_comp.isClosed
  have hC_comp : ∀ a, IsCompact (C a) := fun a ↦
    hK_comp.of_isClosed_subset isClosed_closure (hC_sub_K a)
  have hC_conv : ∀ a, Convex ℝ (C a) := fun a ↦ (convex_convexHull ℝ _).closure
  have hC_sub_trans : ∀ a, C a ⊆ ({a} : Set E) + closure W₀ := fun a ↦ by
    have htr_closed : IsClosed (({a} : Set E) + closure W₀) := by
      rw [singleton_add]
      exact (Homeomorph.addLeft a).isClosedMap _ isClosed_closure
    exact closure_minimal
      (convexHull_min inter_subset_right ((convex_singleton a).add hW₀_conv.closure)) htr_closed
  let H : Set E := convexHull ℝ (⋃ a ∈ F, C a)
  have hH_comp : IsCompact H :=
    isCompact_convexHull_biUnion hF_fin (fun a _ ↦ hC_comp a) (fun a _ ↦ hC_conv a)
  have hA_sub_H : A ⊆ H := fun z hz ↦ by
    obtain ⟨a, haF, hz_open⟩ := mem_iUnion₂.mp (hF_cov (subset_closure hz))
    have hz_cl : z ∈ ({a} : Set E) + closure W₀ :=
      add_subset_add_left (interior_subset.trans subset_closure) hz_open
    exact subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨a, haF,
      subset_closure (subset_convexHull ℝ _ ⟨subset_closure hz, hz_cl⟩)⟩)
  have hK_sub_H : K ⊆ H :=
    hcl ▸ closure_minimal (convexHull_min hA_sub_H (convex_convexHull ℝ _)) hH_comp.isClosed
  have hxH : x ∈ H := hK_sub_H hx.1
  classical
  dsimp only [H] at hxH
  rw [_root_.convexHull_eq] at hxH
  obtain ⟨ι, t, w, z, hw₀, hw₁, hzs, hx_cm⟩ := hxH
  rw [← Finset.centerMass_filter_ne_zero] at hx_cm
  set t' := {i ∈ t | w i ≠ 0}
  have hw_pos : ∀ i ∈ t', 0 < w i := fun i hi ↦
    (hw₀ i (Finset.mem_filter.mp hi).1).lt_of_ne' (Finset.mem_filter.mp hi).2
  have hsum_t' : ∑ i ∈ t', w i = 1 := by rwa [Finset.sum_filter_ne_zero]
  obtain ⟨i₀, hi₀⟩ : t'.Nonempty := by
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty] at h_emp
    simp [h_emp] at hsum_t'
  have hz_K : convexHull ℝ (z '' (t' : Set ι)) ⊆ K := by
    refine convexHull_min ?_ hK_conv
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨a, _, hza⟩ := mem_iUnion₂.mp (hzs i (Finset.mem_filter.mp hi).1)
    exact hC_sub_K a hza
  have hx_ext : IsExtreme ℝ K {x} := isExtreme_singleton.mpr hx
  have hzi₀ : z i₀ ∈ ({x} : Set E) :=
    hx_ext.mem_of_centerMass_mem hw_pos hz_K (hx_cm.symm ▸ mem_singleton x) hi₀
  obtain ⟨a, haF, hza⟩ := mem_iUnion₂.mp (hzs i₀ (Finset.mem_filter.mp hi₀).1)
  exact hx_not_trans a (hF_sub haF) (hC_sub_trans a (mem_singleton_iff.mp hzi₀ ▸ hza))

/-- Compact-generator corollary of Milman's converse: in a Hausdorff locally convex real topological
vector space, if `K` is compact and convex, `A ⊆ K` is compact, and `closure (convexHull ℝ A) = K`,
then `K.extremePoints ℝ ⊆ A`. -/
theorem extremePoints_subset_of_isCompact_of_closure_convexHull_eq {K A : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hA_comp : IsCompact A) (hAK : A ⊆ K)
    (hcl : closure (convexHull ℝ A) = K) :
    K.extremePoints ℝ ⊆ A :=
  (extremePoints_subset_closure_of_closure_convexHull_eq hK_comp hK_conv hAK hcl).trans
    hA_comp.isClosed.closure_eq.subset

end MilmanConverse

/-! ### Section 3: The Minkowski–Carathéodory Theorem -/

section MinkowskiCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Minkowski–Carathéodory theorem**: in a finite-dimensional real normed space, every compact
convex set equals the convex hull of its extreme points (without taking topological closure). -/
theorem convexHull_extremePoints {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  refine subset_antisymm (convexHull_min extremePoints_subset hK_conv) ?_
  suffices ∀ (n : ℕ) (C : Set E), IsCompact C → Convex ℝ C →
      Module.finrank ℝ (vectorSpan ℝ C) ≤ n → C ⊆ convexHull ℝ (C.extremePoints ℝ) from
    this (Module.finrank ℝ (vectorSpan ℝ K)) K hK_comp hK_conv le_rfl
  intro n
  induction n with
  | zero =>
    intro C hC_comp hC_conv hn x hx
    have hint_sub : intrinsicInterior ℝ C ⊆ convexHull ℝ (C.extremePoints ℝ) :=
      hC_conv.intrinsicInterior_subset_of_exposedPoints_subset_closure hC_comp
        (convex_convexHull ℝ _) (convexHull_min extremePoints_subset hC_conv)
        (exposedPoints_subset_extremePoints.trans
          ((subset_convexHull ℝ _).trans subset_closure))
    obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior hC_conv ⟨x, hx⟩
    have hbot : vectorSpan ℝ C = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    have hxx₀ : x - x₀ = 0 := by
      have hmem : x - x₀ ∈ vectorSpan ℝ C :=
        vsub_mem_vectorSpan ℝ hx (intrinsicInterior_subset hx₀)
      rwa [hbot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hxx₀ ▸ hint_sub hx₀
  | succ n ih =>
    intro C hC_comp hC_conv hn x hx
    have hint_sub : intrinsicInterior ℝ C ⊆ convexHull ℝ (C.extremePoints ℝ) :=
      hC_conv.intrinsicInterior_subset_of_exposedPoints_subset_closure hC_comp
        (convex_convexHull ℝ _) (convexHull_min extremePoints_subset hC_conv)
        (exposedPoints_subset_extremePoints.trans
          ((subset_convexHull ℝ _).trans subset_closure))
    by_cases hx_int : x ∈ intrinsicInterior ℝ C
    · exact hint_sub hx_int
    obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior hC_conv ⟨x, hx⟩
    have hx₀C : x₀ ∈ C := intrinsicInterior_subset hx₀
    let W := (affineSpan ℝ C).direction
    let S : Set W := {v : W | x₀ + (v : E) ∈ C}
    have hS_conv : Convex ℝ S := TauCeti.convex_setOf_add_mem hC_conv
    have h0_int : (0 : W) ∈ interior S :=
      mem_interior_iff_mem_nhds.mpr (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀)
    let vₓ : W := ⟨x - x₀, by
      dsimp only [W]
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ hx hx₀C⟩
    have hvₓ_not_int : vₓ ∉ interior S := by
      have hx_fr : x ∈ intrinsicFrontier ℝ C :=
        hC_comp.isClosed.sdiff_intrinsicInterior (𝕜 := ℝ) ▸ ⟨hx, hx_int⟩
      have hvₓ_fr : vₓ ∈ frontier S :=
        (TauCeti.add_mem_intrinsicFrontier_iff vₓ).mp (by simpa [vₓ] using hx_fr)
      exact hvₓ_fr.2
    obtain ⟨ℓ₀, hℓ₀_lt⟩ :=
      geometric_hahn_banach_open_point hS_conv.interior isOpen_interior hvₓ_not_int
    obtain ⟨ℓ, hℓ_ext, -⟩ := exists_extension_norm_eq W ℓ₀
    have hℓ_pos : 0 < ℓ (x - x₀) := by
      have h0 : (0 : ℝ) < ℓ₀ vₓ := by simpa using hℓ₀_lt 0 h0_int
      exact (hℓ_ext vₓ).symm ▸ h0
    have hℓ_le : ∀ y ∈ C, ℓ y ≤ ℓ x := fun y hy ↦ by
      let vy : W := ⟨y - x₀, by
        dsimp only [W]
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hy hx₀C⟩
      have hvy_cl : vy ∈ closure (interior S) := by
        rw [hS_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩]
        exact subset_closure (by simp [S, vy, hy])
      have hvy_le : ℓ₀ vy ≤ ℓ₀ vₓ :=
        closure_minimal (fun u hu ↦ (hℓ₀_lt u hu).le)
          (isClosed_le ℓ₀.continuous continuous_const) hvy_cl
      have hsub_le : ℓ (y - x₀) ≤ ℓ (x - x₀) := by
        change ℓ (vy : E) ≤ ℓ (vₓ : E)
        rw [hℓ_ext vy, hℓ_ext vₓ]
        exact hvy_le
      linarith [map_sub ℓ y x₀, map_sub ℓ x x₀]
    let F : Set E := {z ∈ C | ∀ y ∈ C, ℓ y ≤ ℓ z}
    have hF_exp : IsExposed ℝ C F := fun _ ↦ ⟨ℓ, rfl⟩
    have hxF : x ∈ F := ⟨hx, hℓ_le⟩
    have hF_const : ∀ z ∈ F, ℓ z = ℓ x := fun z hz ↦
      le_antisymm (hℓ_le z hz.1) (hz.2 x hx)
    have hvspan_le : vectorSpan ℝ F ≤ vectorSpan ℝ C ⊓ LinearMap.ker ℓ.toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨vsub_mem_vectorSpan ℝ ha.1 hb.1, ?_⟩
      change ℓ (a - b) = 0
      rw [map_sub, hF_const a ha, hF_const b hb, sub_self]
    have hker_lt : vectorSpan ℝ C ⊓ LinearMap.ker ℓ.toLinearMap < vectorSpan ℝ C := by
      refine lt_of_le_of_ne inf_le_left fun h_eq ↦ ?_
      have hmem : x - x₀ ∈ vectorSpan ℝ C ⊓ LinearMap.ker ℓ.toLinearMap := by
        rw [h_eq]
        exact vsub_mem_vectorSpan ℝ hx hx₀C
      have hzero : ℓ (x - x₀) = 0 := hmem.2
      linarith
    have hdim_lt : Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ C) :=
      (Submodule.finrank_mono hvspan_le).trans_lt (Submodule.finrank_lt_finrank_of_lt hker_lt)
    have hx_convF : x ∈ convexHull ℝ (F.extremePoints ℝ) :=
      ih F (hF_exp.isCompact hC_comp) (hF_exp.convex hC_conv) (by omega) hxF
    exact convexHull_mono hF_exp.isExtreme.extremePoints_subset_extremePoints hx_convF

end MinkowskiCaratheodory

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Sharpness of `closure A` in Milman's converse on `ℝ × ℝ`: for `K = Metric.closedBall 0 1` and
`A = Metric.ball 0 1` under the product supremum norm, `A ⊆ K` and `closure (convexHull ℝ A) = K`,
so `K.extremePoints ℝ ⊆ closure A`, yet `(1, 1) ∈ K.extremePoints ℝ \ A` and hence
`¬ K.extremePoints ℝ ⊆ A`. -/
theorem extremePoints_closedBall_prod_not_subset_ball :
    Metric.ball (0 : ℝ × ℝ) 1 ⊆ Metric.closedBall (0 : ℝ × ℝ) 1 ∧
      closure (convexHull ℝ (Metric.ball (0 : ℝ × ℝ) 1)) = Metric.closedBall (0 : ℝ × ℝ) 1 ∧
      (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ ⊆
        closure (Metric.ball (0 : ℝ × ℝ) 1) ∧
      ((1 : ℝ), (1 : ℝ)) ∈
        (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ \ Metric.ball (0 : ℝ × ℝ) 1 ∧
      ¬ (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ ⊆ Metric.ball (0 : ℝ × ℝ) 1 := by
  have hcl : closure (convexHull ℝ (Metric.ball (0 : ℝ × ℝ) 1)) =
      Metric.closedBall (0 : ℝ × ℝ) 1 := by
    rw [(convex_ball (0 : ℝ × ℝ) 1).convexHull_eq, closure_ball (0 : ℝ × ℝ) one_ne_zero]
  have hext : (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ ⊆
      closure (Metric.ball (0 : ℝ × ℝ) 1) :=
    extremePoints_subset_closure_of_closure_convexHull_eq
      (isCompact_closedBall (0 : ℝ × ℝ) 1) (convex_closedBall (0 : ℝ × ℝ) 1)
      Metric.ball_subset_closedBall hcl
  have hcorner : ((1 : ℝ), (1 : ℝ)) ∈
      (Metric.closedBall (0 : ℝ × ℝ) 1).extremePoints ℝ \ Metric.ball (0 : ℝ × ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl, ← closedBall_prod_same,
        Real.closedBall_eq_Icc, zero_sub, zero_add, extremePoints_prod,
        Set.extremePoints_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
      exact ⟨Or.inr rfl, Or.inr rfl⟩
    · rw [Metric.mem_ball, Prod.dist_eq]
      norm_num
  exact ⟨Metric.ball_subset_closedBall, hcl, hext, hcorner, fun hsub ↦ hcorner.2 (hsub hcorner.1)⟩

/-- Nontrivial infinite-extreme-point evaluation of `Convex.convexHull_extremePoints` on the
Euclidean plane `EuclideanSpace ℝ (Fin 2)`: the convex hull of the unit circle equals the closed
unit disk. -/
theorem convexHull_sphere_euclideanSpace_fin2 :
    convexHull ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hext : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).extremePoints ℝ =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    StrictConvexSpace.extremePoints_closedBall_eq_sphere
  rw [← hext]
  exact convexHull_extremePoints (isCompact_closedBall _ _) (convex_closedBall _ _)

/-- Sharpness of `IsCompact K` in `Convex.convexHull_extremePoints` on `ℝ × ℝ`: the closed convex
strip `Set.Ici 0 ×ˢ Set.Icc 0 1` is non-compact and does not equal the convex hull of its extreme
points. -/
theorem convexHull_extremePoints_strip_ne :
    IsClosed (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
      Convex ℝ (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
      convexHull ℝ ((Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1).extremePoints ℝ) ≠
        Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 := by
  refine ⟨isClosed_Ici.prod isClosed_Icc, (convex_Ici 0).prod (convex_Icc 0 1), fun h_eq ↦ ?_⟩
  have hext_sub : (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1).extremePoints ℝ ⊆
      ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    rw [extremePoints_prod]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨?_, extremePoints_subset hy⟩
    rw [mem_singleton_iff]
    by_contra hx0
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hseg : x ∈ openSegment ℝ (0 : ℝ) (2 * x) :=
      ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, by ring⟩
    have h0x : (0 : ℝ) = x :=
      hx.2 (le_rfl : (0 : ℝ) ∈ Ici 0) (mem_Ici.mpr (by linarith)) hseg
    exact hx0 h0x.symm
  have hhull_sub : convexHull ℝ ((Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1).extremePoints ℝ) ⊆
      ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    convexHull_min hext_sub ((convex_singleton 0).prod (convex_Icc 0 1))
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    hhull_sub (h_eq.symm ▸ ⟨zero_le_one, le_rfl, zero_le_one⟩)
  exact one_ne_zero hmem.1

end Witnesses

end Convex
