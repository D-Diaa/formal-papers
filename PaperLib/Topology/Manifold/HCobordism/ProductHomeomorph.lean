/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Manifold.HCobordism.Basic
public import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Topological $h$-cobordisms from product homeomorphisms

Let `M` and `N` be compact connected Hausdorff boundaryless topological `n`-manifolds modelled on
`EuclideanSpace ℝ (Fin n)`. If `ψ : M × ℝ ≃ₜ N × ℝ` is a homeomorphism, then `M` and `N` are
topologically $h$-cobordant
(`PaperLib.Topology.Manifold.areTopologicallyHCobordant_of_prod_real_homeomorph`).

The proof follows Chernov–Nemirovski's geometric carving argument in full generality for every
dimension `n : ℕ`:

1. **Separation and orientation normalization (`exists_separated_prodRealHomeomorph`)**: since
   `M` is compact and connected, the image `(Prod.snd ∘ ψ) '' (M × {0})` is bounded in `ℝ`, so
   there exist `S₀ < T` with `ψ '' (M × {0}) ⊆ N × Ioo S₀ T`. Composing `ψ` with the reflection
   `(x, t) ↦ (x, -t)` if necessary ensures `N × Ici T ⊆ ψ '' (M × Ioi 0)`. Connectedness and
   non-compactness of `Iic (0 : ℝ)` then force `N × Iic S₀ ⊆ ψ '' (M × Iio 0)`.
2. **Compactness of the carved region (`isCompact_carvedRegion`)**: the closed region
   `carvedRegion ψ T := (N × Iic T) ∩ ψ '' (M × Ici 0)` lies inside the compact slab
   `N × Icc S₀ T`, hence is compact, and contains the disjoint slices `ψ '' (M × {0})` and
   `N × {T}`.
3. **Half-space manifold-with-boundary atlas (`carvedRegionChartedSpace`)**: covering
   `W := ↥(carvedRegion ψ T)` by the two open subsets `U_M = {w | w.1.2 < T}` and
   `U_N = {w | 0 < (ψ.symm w.1).2}` yields an explicit charted space structure modelled on
   `TauCeti.modelWithCornersHalfSpace (EuclideanSpace ℝ (Fin n))` whose manifold boundary is
   precisely `range ι₀ ∪ range ι₁`, where `ι₀ x = ψ (x, 0)` and `ι₁ y = (y, T)`.
4. **Composite strong deformation retraction (`exists_deformationRetraction_carvedRegion`)**:
   straight-line deformations retract `N × ℝ` onto `B := ψ '' (M × Ici 0)` and then `B` onto
   `carvedRegion ψ T` (staying inside `B` because `t > T` implies `(1 - u) * t + u * T ≥ T`).
   Composing via `ContinuousMap.HomotopicRel.comp_retractions` shows the inclusion
   `carvedRegion ψ T ↪ N × ℝ` is a homotopy equivalence, whence both boundary inclusions
   `ι₀ : M → W` and `ι₁ : N → W` are homotopy equivalences.

## Main declarations

* `PaperLib.Topology.Manifold.carvedRegion`
* `PaperLib.Topology.Manifold.exists_separated_prodRealHomeomorph`
* `PaperLib.Topology.Manifold.isCompact_carvedRegion`
* `PaperLib.Topology.Manifold.carvedRegionChartedSpace`
* `PaperLib.Topology.Manifold.boundary_carvedRegion_eq_union`
* `PaperLib.Topology.Manifold.exists_deformationRetraction_carvedRegion`
* `PaperLib.Topology.Manifold.isTopologicalHCobordism_carvedRegion`
* `PaperLib.Topology.Manifold.areTopologicallyHCobordant_of_prod_real_homeomorph`
-/

public section

noncomputable section

open Manifold Set TauCeti Topology
open scoped ContinuousMap Manifold unitInterval

universe u

namespace PaperLib.Topology.Manifold

/-! ### Step 1: Separation and orientation normalization -/

section Separation

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The carved region `(N × Iic T) ∩ ψ '' (M × Ici 0)` inside `N × ℝ`. -/
def carvedRegion (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ) : Set (N × ℝ) :=
  (univ ×ˢ Iic T) ∩ ψ '' (univ ×ˢ Ici (0 : ℝ))

/-- Definitional unfolding lemma for `PaperLib.Topology.Manifold.carvedRegion`. -/
theorem carvedRegion_def (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ) :
    carvedRegion ψ T = (univ ×ˢ Iic T) ∩ ψ '' (univ ×ˢ Ici (0 : ℝ)) := by
  rfl

/-- Membership characterization for `PaperLib.Topology.Manifold.carvedRegion`. -/
theorem mem_carvedRegion_iff (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ) (p : N × ℝ) :
    p ∈ carvedRegion ψ T ↔ p.2 ≤ T ∧ 0 ≤ (ψ.symm p).2 := by
  simp only [carvedRegion, mem_inter_iff, mem_prod, mem_univ, true_and, mem_Iic, mem_image,
    mem_Ici]
  constructor
  · rintro ⟨hT, ⟨q, hq, hqp⟩⟩
    refine ⟨hT, ?_⟩
    have : ψ.symm p = q := by rw [← hqp, ψ.symm_apply_apply]
    simpa [this] using hq
  · rintro ⟨hT, hs⟩
    exact ⟨hT, ψ.symm p, hs, ψ.apply_symm_apply p⟩

private def flipReal : M × ℝ ≃ₜ M × ℝ :=
  (Homeomorph.refl M).prodCongr (Homeomorph.neg ℝ)

private theorem subset_open_half_of_connected [ConnectedSpace N]
    (ψ : M × ℝ ≃ₜ N × ℝ) {K : Set ℝ} (hK : IsConnected K)
    (hdisj : ∀ x : M, ∀ t ∈ K, (ψ (x, 0)).2 ≠ t) :
    (univ ×ˢ K ⊆ ψ '' (univ ×ˢ Iio (0 : ℝ))) ∨
      (univ ×ˢ K ⊆ ψ '' (univ ×ˢ Ioi (0 : ℝ))) := by
  let S : Set (N × ℝ) := univ ×ˢ K
  have hSconn : IsPreconnected S := (isPreconnected_univ (α := N)).prod hK.isPreconnected
  let U₁ : Set (N × ℝ) := ψ '' (univ ×ˢ Iio (0 : ℝ))
  let U₂ : Set (N × ℝ) := ψ '' (univ ×ˢ Ioi (0 : ℝ))
  have hU₁ : IsOpen U₁ := ψ.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hU₂ : IsOpen U₂ := ψ.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  have hcov : S ⊆ U₁ ∪ U₂ := by
    rintro ⟨y, t⟩ ⟨-, ht⟩
    have hne : (ψ.symm (y, t)).2 ≠ 0 := by
      intro h0
      have hEq : ψ ((ψ.symm (y, t)).1, 0) = (y, t) := by
        rw [← h0]
        exact ψ.apply_symm_apply (y, t)
      exact hdisj (ψ.symm (y, t)).1 t ht (congrArg Prod.snd hEq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      exact ⟨ψ.symm (y, t), ⟨mem_univ _, hlt⟩, ψ.apply_symm_apply _⟩
    · right
      exact ⟨ψ.symm (y, t), ⟨mem_univ _, hgt⟩, ψ.apply_symm_apply _⟩
  have hdisjU : S ∩ (U₁ ∩ U₂) = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨q₁, ⟨-, hq₁⟩, hp₁⟩, ⟨q₂, ⟨-, hq₂⟩, hp₂⟩⟩
    have hq : q₁ = q₂ := ψ.injective (hp₁.trans hp₂.symm)
    subst hq
    linarith [mem_Iio.mp hq₁, mem_Ioi.mp hq₂]
  by_cases h1 : (S ∩ U₁).Nonempty
  · by_cases h2 : (S ∩ U₂).Nonempty
    · exfalso
      obtain ⟨p, hp⟩ := hSconn U₁ U₂ hU₁ hU₂ hcov h1 h2
      have hmem : p ∈ (∅ : Set (N × ℝ)) := by rwa [← hdisjU]
      exact hmem
    · left
      intro p hp
      rcases hcov hp with hp1 | hp2
      · exact hp1
      · exact (h2 ⟨p, hp, hp2⟩).elim
  · right
    intro p hp
    rcases hcov hp with hp1 | hp2
    · exact (h1 ⟨p, hp, hp1⟩).elim
    · exact hp2

/-- **Separation and orientation normalization in `N × ℝ`.** Given compact connected spaces `M` and
`N` and a homeomorphism `ψ : M × ℝ ≃ₜ N × ℝ`, after possibly reversing the real factor on `M × ℝ`
there exist real heights `S₀ < T` such that `(ψ' (x, 0)).2 ∈ (S₀, T)` for every `x : M`, while
`N × [T, ∞) ⊆ ψ' '' (M × (0, ∞))` and `N × (-∞, S₀] ⊆ ψ' '' (M × (-∞, 0))`. -/
theorem exists_separated_prodRealHomeomorph [CompactSpace M] [ConnectedSpace M]
    [CompactSpace N] [ConnectedSpace N] (ψ : M × ℝ ≃ₜ N × ℝ) :
    ∃ (ψ' : M × ℝ ≃ₜ N × ℝ) (S₀ T : ℝ), S₀ < T ∧
      (∀ x : M, (ψ' (x, 0)).2 ∈ Ioo S₀ T) ∧
      univ ×ˢ Ici T ⊆ ψ' '' (univ ×ˢ Ioi (0 : ℝ)) ∧
      univ ×ˢ Iic S₀ ⊆ ψ' '' (univ ×ˢ Iio (0 : ℝ)) := by
  have : Nonempty M := ConnectedSpace.toNonempty
  let f : M → ℝ := fun x ↦ (ψ (x, 0)).2
  have hf_cont : Continuous f :=
    continuous_snd.comp (ψ.continuous.comp (continuous_id.prodMk continuous_const))
  have hKcomp : IsCompact (range f) := isCompact_range hf_cont
  obtain ⟨B, hB⟩ := hKcomp.isBounded.subset_closedBall (0 : ℝ)
  let S₀ : ℝ := -B - 1
  let T : ℝ := B + 1
  have hBnonneg : 0 ≤ B := by
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx₀ : f x₀ ∈ Metric.closedBall (0 : ℝ) B := hB (mem_range_self x₀)
    exact le_trans dist_nonneg (Metric.mem_closedBall.mp hx₀)
  have hST : S₀ < T := by linarith
  have hrange : ∀ x : M, f x ∈ Ioo S₀ T := fun x ↦ by
    have hx : |f x| ≤ B := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hB (mem_range_self x)
    rw [abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  have hdisjT : ∀ x : M, ∀ t ∈ Ici T, (ψ (x, 0)).2 ≠ t := fun x t ht ↦ by
    have hx := (hrange x).2
    have ht' : T ≤ t := ht
    linarith
  have hstep1 : ∃ ψ' : M × ℝ ≃ₜ N × ℝ,
      (∀ x : M, (ψ' (x, 0)).2 ∈ Ioo S₀ T) ∧
      univ ×ˢ Ici T ⊆ ψ' '' (univ ×ˢ Ioi (0 : ℝ)) := by
    rcases subset_open_half_of_connected ψ isConnected_Ici hdisjT with hneg | hpos
    · refine ⟨(flipReal (M := M)).trans ψ, ?_, ?_⟩
      · intro x
        simpa [flipReal] using hrange x
      · intro p hp
        obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hneg hp
        refine ⟨(q.1, -q.2), ⟨mem_univ _, ?_⟩, ?_⟩
        · change 0 < -q.2
          linarith [mem_Iio.mp hq]
        · simp [flipReal]
    · exact ⟨ψ, hrange, hpos⟩
  obtain ⟨ψ', hrange', htop⟩ := hstep1
  refine ⟨ψ', S₀, T, hST, hrange', htop, ?_⟩
  have hdisjS : ∀ x : M, ∀ t ∈ Iic S₀, (ψ' (x, 0)).2 ≠ t := fun x t ht ↦ by
    have hx := (hrange' x).1
    have ht' : t ≤ S₀ := ht
    linarith
  rcases subset_open_half_of_connected ψ' isConnected_Iic hdisjS with hbot | hbad
  · exact hbot
  · exfalso
    have hsub : ψ' '' (univ ×ˢ Iic (0 : ℝ)) ⊆ univ ×ˢ Icc S₀ T := by
      rintro p ⟨q, ⟨-, hq⟩, rfl⟩
      refine ⟨mem_univ _, ?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        obtain ⟨q', ⟨-, hq'⟩, hEq⟩ := hbad ⟨mem_univ _, le_of_lt hlt⟩
        have : q' = q := ψ'.injective hEq
        subst this
        linarith [mem_Iic.mp hq, mem_Ioi.mp hq']
      · by_contra hgt
        push Not at hgt
        obtain ⟨q', ⟨-, hq'⟩, hEq⟩ := htop ⟨mem_univ _, le_of_lt hgt⟩
        have : q' = q := ψ'.injective hEq
        subst this
        linarith [mem_Iic.mp hq, mem_Ioi.mp hq']
    have hclosed : IsClosed (ψ' '' (univ ×ˢ Iic (0 : ℝ))) :=
      ψ'.isClosedMap _ (isClosed_univ.prod isClosed_Iic)
    have hcomp_slab : IsCompact (univ ×ˢ Icc S₀ T : Set (N × ℝ)) :=
      isCompact_univ.prod isCompact_Icc
    have hcomp_img : IsCompact (ψ' '' (univ ×ˢ Iic (0 : ℝ))) :=
      hcomp_slab.of_isClosed_subset hclosed hsub
    have hcomp_dom : IsCompact (univ ×ˢ Iic (0 : ℝ) : Set (M × ℝ)) := by
      have hEq : ψ'.symm '' (ψ' '' (univ ×ˢ Iic (0 : ℝ))) = univ ×ˢ Iic (0 : ℝ) := by
        ext q
        simp only [mem_image, mem_prod, mem_univ, true_and, mem_Iic]
        constructor
        · rintro ⟨_, ⟨q', hq', rfl⟩, hEq⟩
          rw [ψ'.symm_apply_apply] at hEq
          exact hEq ▸ hq'
        · intro hq
          exact ⟨ψ' q, ⟨q, hq, rfl⟩, ψ'.symm_apply_apply q⟩
      rw [← hEq]
      exact hcomp_img.image ψ'.symm.continuous
    have hcomp_Iic : IsCompact (Iic (0 : ℝ)) := by
      have hEq : Prod.snd '' (univ ×ˢ Iic (0 : ℝ) : Set (M × ℝ)) = Iic (0 : ℝ) := by
        ext t
        simp only [mem_image, mem_prod, mem_univ, true_and, mem_Iic]
        exact ⟨fun ⟨_, ht, hEq⟩ ↦ hEq ▸ ht, fun ht ↦ ⟨(Classical.arbitrary M, t), ht, rfl⟩⟩
      rw [← hEq]
      exact hcomp_dom.image continuous_snd
    obtain ⟨C, hC⟩ := hcomp_Iic.isBounded.subset_closedBall (0 : ℝ)
    have hC0 : 0 ≤ C := le_trans dist_nonneg (Metric.mem_closedBall.mp (hC (le_refl (0 : ℝ))))
    have hmem : -C - 1 ∈ Iic (0 : ℝ) := by
      change -C - 1 ≤ 0
      linarith
    have hdist : |-C - 1| ≤ C := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hC hmem
    rw [abs_of_neg (by linarith)] at hdist
    linarith

/-- **Compactness of the carved region.** Under the lower separation bound
`N × (-∞, S₀] ⊆ ψ '' (M × (-∞, 0))`, the carved region `carvedRegion ψ T` is a closed subset of
the compact slab `N × [S₀, T]`, hence compact. -/
theorem isCompact_carvedRegion [CompactSpace N]
    {ψ : M × ℝ ≃ₜ N × ℝ} {S₀ T : ℝ}
    (hbot : univ ×ˢ Iic S₀ ⊆ ψ '' (univ ×ˢ Iio (0 : ℝ))) :
    IsCompact (carvedRegion ψ T) := by
  have hsub : carvedRegion ψ T ⊆ univ ×ˢ Icc S₀ T := by
    intro p hp
    rw [mem_carvedRegion_iff] at hp
    refine ⟨mem_univ _, ?_, hp.1⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨q, ⟨-, hq⟩, hEq⟩ := hbot ⟨mem_univ p.1, le_of_lt hlt⟩
    have : ψ.symm p = q := by rw [← hEq, ψ.symm_apply_apply]
    linarith [hp.2, this ▸ mem_Iio.mp hq]
  have hclosed : IsClosed (carvedRegion ψ T) :=
    (isClosed_univ.prod isClosed_Iic).inter (ψ.isClosedMap _ (isClosed_univ.prod isClosed_Ici))
  exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hclosed hsub

end Separation

/-! ### Step 2: Half-space manifold-with-boundary atlas on the carved region -/

section ManifoldAtlas

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The boundary inclusion `M → ↥(carvedRegion ψ T)` sending `x` to `ψ (x, 0)`. -/
def carvedRegionLeftIncl (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (hleft : ∀ x : M, (ψ (x, 0)).2 < T) : C(M, ↥(carvedRegion ψ T)) where
  toFun x := ⟨ψ (x, 0), by
    rw [mem_carvedRegion_iff, ψ.symm_apply_apply]
    exact ⟨le_of_lt (hleft x), le_refl 0⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ψ.continuous.comp (continuous_id.prodMk continuous_const)

@[simp]
theorem coe_carvedRegionLeftIncl_apply (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (hleft : ∀ x : M, (ψ (x, 0)).2 < T) (x : M) :
    ((carvedRegionLeftIncl ψ T hleft x : ↥(carvedRegion ψ T)) : N × ℝ) = ψ (x, 0) := by
  rfl

/-- The boundary inclusion `N → ↥(carvedRegion ψ T)` sending `y` to `(y, T)`. -/
def carvedRegionRightIncl (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (htop : univ ×ˢ Ici T ⊆ ψ '' (univ ×ˢ Ioi (0 : ℝ))) : C(N, ↥(carvedRegion ψ T)) where
  toFun y := ⟨(y, T), by
    rw [mem_carvedRegion_iff]
    refine ⟨le_refl T, ?_⟩
    obtain ⟨q, ⟨-, hq⟩, hEq⟩ := htop (show (y, T) ∈ univ ×ˢ Ici T from ⟨mem_univ y, le_refl T⟩)
    have hsymm : ψ.symm (y, T) = q := by rw [← hEq, ψ.symm_apply_apply]
    rw [hsymm]
    exact le_of_lt hq⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_id.prodMk continuous_const

@[simp]
theorem coe_carvedRegionRightIncl_apply (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (htop : univ ×ˢ Ici T ⊆ ψ '' (univ ×ˢ Ioi (0 : ℝ))) (y : N) :
    ((carvedRegionRightIncl ψ T htop y : ↥(carvedRegion ψ T)) : N × ℝ) = (y, T) := by
  rfl

variable {E : Type*} [TopologicalSpace E]

private def carvedLeftInv (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (w₀ : ↥(carvedRegion ψ T)) (φ : OpenPartialHomeomorph M E)
    (q : {q : E × ℝ | 0 ≤ q.2}) : ↥(carvedRegion ψ T) :=
  @dite _ (ψ (φ.symm q.1.1, q.1.2) ∈ carvedRegion ψ T) (Classical.propDecidable _)
    (fun h ↦ ⟨ψ (φ.symm q.1.1, q.1.2), h⟩)
    (fun _ ↦ w₀)

private lemma carvedLeftInv_of_mem (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (w₀ : ↥(carvedRegion ψ T)) (φ : OpenPartialHomeomorph M E)
    (q : {q : E × ℝ | 0 ≤ q.2}) (h : ψ (φ.symm q.1.1, q.1.2) ∈ carvedRegion ψ T) :
    carvedLeftInv ψ T w₀ φ q = ⟨ψ (φ.symm q.1.1, q.1.2), h⟩ := by
  unfold carvedLeftInv
  exact dite_eq_left h

private def carvedLeftChart (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (w₀ : ↥(carvedRegion ψ T)) (φ : OpenPartialHomeomorph M E) :
    OpenPartialHomeomorph ↥(carvedRegion ψ T) {q : E × ℝ | 0 ≤ q.2} where
  toFun w := ⟨(φ (ψ.symm w.1).1, (ψ.symm w.1).2), ((mem_carvedRegion_iff ψ T w.1).mp w.2).2⟩
  invFun := carvedLeftInv ψ T w₀ φ
  source := {w : ↥(carvedRegion ψ T) | w.1.2 < T ∧ (ψ.symm w.1).1 ∈ φ.source}
  target :=
    {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target ∧ (ψ (φ.symm q.1.1, q.1.2)).2 < T}
  map_source' w hw := by
    have hmem : (ψ (φ.symm (φ (ψ.symm w.1).1), (ψ.symm w.1).2)).2 < T := by
      rw [φ.left_inv hw.2, Prod.mk.eta, ψ.apply_symm_apply]
      exact hw.1
    exact ⟨φ.map_source hw.2, hmem⟩
  map_target' q hq := by
    have hmem : ψ (φ.symm q.1.1, q.1.2) ∈ carvedRegion ψ T := by
      rw [mem_carvedRegion_iff, ψ.symm_apply_apply]
      exact ⟨le_of_lt hq.2, q.2⟩
    change carvedLeftInv ψ T w₀ φ q ∈
      {w : ↥(carvedRegion ψ T) | w.1.2 < T ∧ (ψ.symm w.1).1 ∈ φ.source}
    rw [carvedLeftInv_of_mem ψ T w₀ φ q hmem]
    refine ⟨hq.2, ?_⟩
    rw [ψ.symm_apply_apply]
    exact φ.map_target hq.1
  left_inv' w hw := by
    have hEq : ψ (φ.symm (φ (ψ.symm w.1).1), (ψ.symm w.1).2) = w.1 := by
      rw [φ.left_inv hw.2, Prod.mk.eta, ψ.apply_symm_apply]
    have hmem : ψ (φ.symm (φ (ψ.symm w.1).1), (ψ.symm w.1).2) ∈ carvedRegion ψ T := by
      rw [hEq]
      exact w.2
    rw [carvedLeftInv_of_mem ψ T w₀ φ _ hmem]
    exact Subtype.ext hEq
  right_inv' q hq := by
    have hmem : ψ (φ.symm q.1.1, q.1.2) ∈ carvedRegion ψ T := by
      rw [mem_carvedRegion_iff, ψ.symm_apply_apply]
      exact ⟨le_of_lt hq.2, q.2⟩
    apply Subtype.ext
    change (φ (ψ.symm (carvedLeftInv ψ T w₀ φ q).1).1,
        (ψ.symm (carvedLeftInv ψ T w₀ φ q).1).2) = q.1
    rw [carvedLeftInv_of_mem ψ T w₀ φ q hmem, ψ.symm_apply_apply]
    exact Prod.ext (φ.right_inv hq.1) rfl
  open_source :=
    (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).inter
      (φ.open_source.preimage (continuous_fst.comp (ψ.symm.continuous.comp continuous_subtype_val)))
  open_target := by
    have hφ_open : IsOpen {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target} :=
      φ.open_target.preimage (continuous_fst.comp continuous_subtype_val)
    have hcont : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ (ψ (φ.symm q.1.1, q.1.2)).2)
        {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target} := by
      have h1 : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ φ.symm q.1.1)
          {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target} :=
        φ.continuousOn_symm.comp (continuous_fst.comp continuous_subtype_val).continuousOn
          (fun _ hq ↦ hq)
      have h2 : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ q.1.2)
          {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target} :=
        (continuous_snd.comp continuous_subtype_val).continuousOn
      exact (continuous_snd.comp ψ.continuous).comp_continuousOn (h1.prodMk h2)
    have hopen' := hcont.isOpen_inter_preimage hφ_open (isOpen_Iio (a := T))
    have hset : {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target ∧ (ψ (φ.symm q.1.1, q.1.2)).2 < T} =
        {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target} ∩
          (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ (ψ (φ.symm q.1.1, q.1.2)).2) ⁻¹' Iio T := rfl
    rwa [hset]
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun w : ↥(carvedRegion ψ T) ↦ φ (ψ.symm w.1).1)
        {w : ↥(carvedRegion ψ T) | w.1.2 < T ∧ (ψ.symm w.1).1 ∈ φ.source} :=
      φ.continuousOn.comp
        (continuous_fst.comp (ψ.symm.continuous.comp continuous_subtype_val)).continuousOn
        (fun _ hw ↦ hw.2)
    have h2 : ContinuousOn (fun w : ↥(carvedRegion ψ T) ↦ (ψ.symm w.1).2)
        {w : ↥(carvedRegion ψ T) | w.1.2 < T ∧ (ψ.symm w.1).1 ∈ φ.source} :=
      (continuous_snd.comp (ψ.symm.continuous.comp continuous_subtype_val)).continuousOn
    exact continuousOn_iff_continuous_domRestrict.mpr <|
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp (h1.prodMk h2)) _
  continuousOn_invFun := by
    let S : Set {q : E × ℝ | 0 ≤ q.2} :=
      {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target ∧ (ψ (φ.symm q.1.1, q.1.2)).2 < T}
    have hcont : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ ψ (φ.symm q.1.1, q.1.2)) S := by
      have h1 : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ φ.symm q.1.1) S :=
        φ.continuousOn_symm.comp (continuous_fst.comp continuous_subtype_val).continuousOn
          (fun _ hq ↦ hq.1)
      have h2 : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ q.1.2) S :=
        (continuous_snd.comp continuous_subtype_val).continuousOn
      exact ψ.continuous.comp_continuousOn (h1.prodMk h2)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    refine (continuousOn_iff_continuous_domRestrict.mp hcont).congr fun q ↦ ?_
    have hmem : ψ (φ.symm q.1.1.1, q.1.1.2) ∈ carvedRegion ψ T := by
      rw [mem_carvedRegion_iff, ψ.symm_apply_apply]
      exact ⟨le_of_lt q.2.2, q.1.2⟩
    exact (congrArg Subtype.val (carvedLeftInv_of_mem ψ T w₀ φ q.1 hmem)).symm

private def carvedRightInv (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (w₀ : ↥(carvedRegion ψ T)) (χ : OpenPartialHomeomorph N E)
    (q : {q : E × ℝ | 0 ≤ q.2}) : ↥(carvedRegion ψ T) :=
  @dite _ ((χ.symm q.1.1, T - q.1.2) ∈ carvedRegion ψ T) (Classical.propDecidable _)
    (fun h ↦ ⟨(χ.symm q.1.1, T - q.1.2), h⟩)
    (fun _ ↦ w₀)

private lemma carvedRightInv_of_mem (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (w₀ : ↥(carvedRegion ψ T)) (χ : OpenPartialHomeomorph N E)
    (q : {q : E × ℝ | 0 ≤ q.2}) (h : (χ.symm q.1.1, T - q.1.2) ∈ carvedRegion ψ T) :
    carvedRightInv ψ T w₀ χ q = ⟨(χ.symm q.1.1, T - q.1.2), h⟩ := by
  unfold carvedRightInv
  exact dite_eq_left h

private def carvedRightChart (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (w₀ : ↥(carvedRegion ψ T)) (χ : OpenPartialHomeomorph N E) :
    OpenPartialHomeomorph ↥(carvedRegion ψ T) {q : E × ℝ | 0 ≤ q.2} where
  toFun w := ⟨(χ w.1.1, T - w.1.2), sub_nonneg.mpr ((mem_carvedRegion_iff ψ T w.1).mp w.2).1⟩
  invFun := carvedRightInv ψ T w₀ χ
  source := {w : ↥(carvedRegion ψ T) | 0 < (ψ.symm w.1).2 ∧ w.1.1 ∈ χ.source}
  target :=
    {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ χ.target ∧ 0 < (ψ.symm (χ.symm q.1.1, T - q.1.2)).2}
  map_source' w hw := by
    refine ⟨χ.map_source hw.2, ?_⟩
    rw [χ.left_inv hw.2, sub_sub_cancel, Prod.mk.eta]
    exact hw.1
  map_target' q hq := by
    have hmem : (χ.symm q.1.1, T - q.1.2) ∈ carvedRegion ψ T := by
      rw [mem_carvedRegion_iff]
      exact ⟨sub_le_self T q.2, le_of_lt hq.2⟩
    change carvedRightInv ψ T w₀ χ q ∈
      {w : ↥(carvedRegion ψ T) | 0 < (ψ.symm w.1).2 ∧ w.1.1 ∈ χ.source}
    rw [carvedRightInv_of_mem ψ T w₀ χ q hmem]
    exact ⟨hq.2, χ.map_target hq.1⟩
  left_inv' w hw := by
    have hEq : (χ.symm (χ w.1.1), T - (T - w.1.2)) = w.1 := by
      rw [χ.left_inv hw.2, sub_sub_cancel]
    have hmem : (χ.symm (χ w.1.1), T - (T - w.1.2)) ∈ carvedRegion ψ T := by
      rw [hEq]
      exact w.2
    rw [carvedRightInv_of_mem ψ T w₀ χ _ hmem]
    exact Subtype.ext hEq
  right_inv' q hq := by
    have hmem : (χ.symm q.1.1, T - q.1.2) ∈ carvedRegion ψ T := by
      rw [mem_carvedRegion_iff]
      exact ⟨sub_le_self T q.2, le_of_lt hq.2⟩
    apply Subtype.ext
    change (χ (carvedRightInv ψ T w₀ χ q).1.1, T - (carvedRightInv ψ T w₀ χ q).1.2) = q.1
    rw [carvedRightInv_of_mem ψ T w₀ χ q hmem]
    exact Prod.ext (χ.right_inv hq.1) (by ring)
  open_source :=
    (isOpen_lt continuous_const
        (continuous_snd.comp (ψ.symm.continuous.comp continuous_subtype_val))).inter
      (χ.open_source.preimage (continuous_fst.comp continuous_subtype_val))
  open_target := by
    have hχ_open : IsOpen {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ χ.target} :=
      χ.open_target.preimage (continuous_fst.comp continuous_subtype_val)
    have hcont : ContinuousOn
        (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ (ψ.symm (χ.symm q.1.1, T - q.1.2)).2)
        {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ χ.target} := by
      have h1 : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ χ.symm q.1.1)
          {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ χ.target} :=
        χ.continuousOn_symm.comp (continuous_fst.comp continuous_subtype_val).continuousOn
          (fun _ hq ↦ hq)
      have h2 : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ T - q.1.2)
          {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ χ.target} :=
        (continuous_const.sub (continuous_snd.comp continuous_subtype_val)).continuousOn
      exact (continuous_snd.comp ψ.symm.continuous).comp_continuousOn (h1.prodMk h2)
    have hopen' := hcont.isOpen_inter_preimage hχ_open (isOpen_Ioi (a := (0 : ℝ)))
    have hset : {q : {q : E × ℝ | 0 ≤ q.2} |
          q.1.1 ∈ χ.target ∧ 0 < (ψ.symm (χ.symm q.1.1, T - q.1.2)).2} =
        {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ χ.target} ∩
          (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ (ψ.symm (χ.symm q.1.1, T - q.1.2)).2) ⁻¹' Ioi 0 := rfl
    rwa [hset]
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun w : ↥(carvedRegion ψ T) ↦ χ w.1.1)
        {w : ↥(carvedRegion ψ T) | 0 < (ψ.symm w.1).2 ∧ w.1.1 ∈ χ.source} :=
      χ.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn
        (fun _ hw ↦ hw.2)
    have h2 : ContinuousOn (fun w : ↥(carvedRegion ψ T) ↦ T - w.1.2)
        {w : ↥(carvedRegion ψ T) | 0 < (ψ.symm w.1).2 ∧ w.1.1 ∈ χ.source} :=
      (continuous_const.sub (continuous_snd.comp continuous_subtype_val)).continuousOn
    exact continuousOn_iff_continuous_domRestrict.mpr <|
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp (h1.prodMk h2)) _
  continuousOn_invFun := by
    let S : Set {q : E × ℝ | 0 ≤ q.2} :=
      {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ χ.target ∧ 0 < (ψ.symm (χ.symm q.1.1, T - q.1.2)).2}
    have hcont : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ (χ.symm q.1.1, T - q.1.2)) S := by
      have h1 : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ χ.symm q.1.1) S :=
        χ.continuousOn_symm.comp (continuous_fst.comp continuous_subtype_val).continuousOn
          (fun _ hq ↦ hq.1)
      have h2 : ContinuousOn (fun q : {q : E × ℝ | 0 ≤ q.2} ↦ T - q.1.2) S :=
        (continuous_const.sub (continuous_snd.comp continuous_subtype_val)).continuousOn
      exact h1.prodMk h2
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    refine (continuousOn_iff_continuous_domRestrict.mp hcont).congr fun q ↦ ?_
    have hmem : (χ.symm q.1.1.1, T - q.1.1.2) ∈ carvedRegion ψ T := by
      rw [mem_carvedRegion_iff]
      exact ⟨sub_le_self T q.1.2, le_of_lt q.2.2⟩
    exact (congrArg Subtype.val (carvedRightInv_of_mem ψ T w₀ χ q.1 hmem)).symm

/-- Explicit half-space `ChartedSpace` structure on `↥(carvedRegion ψ T)` modelled on
`{q : E × ℝ | 0 ≤ q.2}`, built from charts of `M` on `{w | w.1.2 < T}` and charts of `N` on
`{w | 0 < (ψ.symm w.1).2}`. -/
@[instance_reducible]
def carvedRegionChartedSpace [ChartedSpace E M] [ChartedSpace E N]
    (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (htop : univ ×ˢ Ici T ⊆ ψ '' (univ ×ˢ Ioi (0 : ℝ))) :
    ChartedSpace {q : E × ℝ | 0 ≤ q.2} ↥(carvedRegion ψ T) where
  atlas :=
    (⋃ (w₀ : ↥(carvedRegion ψ T)), carvedLeftChart ψ T w₀ '' atlas E M) ∪
    (⋃ (w₀ : ↥(carvedRegion ψ T)), carvedRightChart ψ T w₀ '' atlas E N)
  chartAt w :=
    @ite _ (w.1.2 < T) (Classical.propDecidable _)
      (carvedLeftChart ψ T w (chartAt E (ψ.symm w.1).1))
      (carvedRightChart ψ T w (chartAt E w.1.1))
  mem_chart_source w := by
    by_cases hw : w.1.2 < T
    · rw [ite_eq_left hw]
      exact ⟨hw, mem_chart_source E (ψ.symm w.1).1⟩
    · rw [ite_eq_right hw]
      have hge : T ≤ w.1.2 := le_of_not_gt hw
      obtain ⟨q, ⟨-, hq⟩, hEq⟩ := htop (show w.1 ∈ univ ×ˢ Ici T from ⟨mem_univ w.1.1, hge⟩)
      have hsymm : ψ.symm w.1 = q := by rw [← hEq, ψ.symm_apply_apply]
      refine ⟨?_, mem_chart_source E w.1.1⟩
      rw [hsymm]
      exact hq
  chart_mem_atlas w := by
    by_cases hw : w.1.2 < T
    · rw [ite_eq_left hw]
      left
      exact mem_iUnion.mpr ⟨w, chartAt E (ψ.symm w.1).1, chart_mem_atlas E _, rfl⟩
    · rw [ite_eq_right hw]
      right
      exact mem_iUnion.mpr ⟨w, chartAt E w.1.1, chart_mem_atlas E _, rfl⟩

/-- The manifold boundary of `↥(carvedRegion ψ T)` with respect to
`TauCeti.modelWithCornersHalfSpace E` is the union of the images of `carvedRegionLeftIncl` and
`carvedRegionRightIncl`. -/
theorem boundary_carvedRegion_eq_union {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [ChartedSpace E' M] [ChartedSpace E' N]
    (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (hleft : ∀ x : M, (ψ (x, 0)).2 < T)
    (htop : univ ×ˢ Ici T ⊆ ψ '' (univ ×ˢ Ioi (0 : ℝ))) :
    let _ := carvedRegionChartedSpace (E := E') ψ T htop
    range (carvedRegionLeftIncl ψ T hleft) ∪ range (carvedRegionRightIncl ψ T htop) =
      (modelWithCornersHalfSpace E').boundary ↥(carvedRegion ψ T) := by
  let _ := carvedRegionChartedSpace (E := E') ψ T htop
  ext w
  rw [mem_boundary_modelWithCornersHalfSpace_iff]
  change w ∈ range (carvedRegionLeftIncl ψ T hleft) ∪ range (carvedRegionRightIncl ψ T htop) ↔
    ((@ite _ (w.1.2 < T) (Classical.propDecidable _)
      (carvedLeftChart ψ T w (chartAt E' (ψ.symm w.1).1))
      (carvedRightChart ψ T w (chartAt E' w.1.1))) w).1.2 = 0
  by_cases hw : w.1.2 < T
  · rw [ite_eq_left hw]
    change w ∈ range (carvedRegionLeftIncl ψ T hleft) ∪ range (carvedRegionRightIncl ψ T htop) ↔
      (ψ.symm w.1).2 = 0
    constructor
    · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
      · have h1 : ψ (x, 0) = w.1 := congrArg Subtype.val hx
        rw [← h1, ψ.symm_apply_apply]
      · have h1 : (y, T) = w.1 := congrArg Subtype.val hy
        have hT : T = w.1.2 := congrArg Prod.snd h1
        linarith
    · intro h0
      left
      refine ⟨(ψ.symm w.1).1, Subtype.ext ?_⟩
      change ψ ((ψ.symm w.1).1, 0) = w.1
      rw [← h0, Prod.mk.eta, ψ.apply_symm_apply]
  · rw [ite_eq_right hw]
    have hT : w.1.2 = T := le_antisymm ((mem_carvedRegion_iff ψ T w.1).mp w.2).1 (le_of_not_gt hw)
    change w ∈ range (carvedRegionLeftIncl ψ T hleft) ∪ range (carvedRegionRightIncl ψ T htop) ↔
      T - w.1.2 = 0
    constructor
    · intro _
      linarith
    · intro _
      right
      refine ⟨w.1.1, Subtype.ext ?_⟩
      change (w.1.1, T) = w.1
      exact Prod.ext rfl hT.symm

end ManifoldAtlas

/-! ### Step 3: Strong deformation retraction of `N × ℝ` onto the carved region -/

section DeformationRetraction

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **Strong deformation retraction onto the carved region.** Under the upper separation bound
`N × [T, ∞) ⊆ ψ '' (M × (0, ∞))`, the ambient product `N × ℝ` strongly deformation retracts onto
`carvedRegion ψ T`. -/
theorem exists_deformationRetraction_carvedRegion
    (ψ : M × ℝ ≃ₜ N × ℝ) (T : ℝ)
    (htop : univ ×ˢ Ici T ⊆ ψ '' (univ ×ˢ Ioi (0 : ℝ))) :
    ∃ r : C(N × ℝ, ↥(carvedRegion ψ T)),
      (∀ w : ↥(carvedRegion ψ T), r (ContinuousMap.subtypeVal (carvedRegion ψ T) w) = w) ∧
      Nonempty ((ContinuousMap.id (N × ℝ)).HomotopyRel
        ((ContinuousMap.subtypeVal (carvedRegion ψ T)).comp r) (carvedRegion ψ T)) := by
  let B : Set (N × ℝ) := ψ '' (univ ×ˢ Ici (0 : ℝ))
  let W : Set (N × ℝ) := carvedRegion ψ T
  have hWB : W ⊆ B := inter_subset_right
  -- First strong deformation retraction: `N × ℝ` onto `B`.
  let F₁ : I × (N × ℝ) → N × ℝ := fun q ↦
    let p := ψ.symm q.2
    ψ (p.1, (1 - (q.1 : ℝ)) * p.2 + (q.1 : ℝ) * max p.2 0)
  have hF₁_cont : Continuous F₁ := by
    have hp : Continuous (fun q : I × (N × ℝ) ↦ ψ.symm q.2) :=
      ψ.symm.continuous.comp continuous_snd
    have h1 : Continuous (fun q : I × (N × ℝ) ↦ (ψ.symm q.2).1) := continuous_fst.comp hp
    have h2 : Continuous (fun q : I × (N × ℝ) ↦
        (1 - (q.1 : ℝ)) * (ψ.symm q.2).2 + (q.1 : ℝ) * max (ψ.symm q.2).2 0) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.comp hp)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_snd.comp hp).max continuous_const))
    exact ψ.continuous.comp (h1.prodMk h2)
  have hF₁_zero : ∀ p : N × ℝ, F₁ (0, p) = p := fun p ↦ by
    change ψ ((ψ.symm p).1, (1 - (0 : ℝ)) * (ψ.symm p).2 + (0 : ℝ) * max (ψ.symm p).2 0) = p
    simp
  have hF₁_one : ∀ p : N × ℝ, F₁ (1, p) ∈ B := fun p ↦ by
    change ψ ((ψ.symm p).1, (1 - (1 : ℝ)) * (ψ.symm p).2 + (1 : ℝ) * max (ψ.symm p).2 0) ∈ B
    refine ⟨((ψ.symm p).1, max (ψ.symm p).2 0), ⟨mem_univ _, le_max_right _ _⟩, ?_⟩
    simp
  have hF₁_fix : ∀ (u : I), ∀ p ∈ B, F₁ (u, p) = p := fun u p hp ↦ by
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hp
    have hq0 : 0 ≤ q.2 := hq
    change ψ ((ψ.symm (ψ q)).1,
      (1 - (u : ℝ)) * (ψ.symm (ψ q)).2 + (u : ℝ) * max (ψ.symm (ψ q)).2 0) = ψ q
    rw [ψ.symm_apply_apply, max_eq_left hq0]
    have hlin : (1 - (u : ℝ)) * q.2 + (u : ℝ) * q.2 = q.2 := by ring
    rw [hlin, Prod.mk.eta]
  obtain ⟨r₁, hr₁, ⟨H₁⟩⟩ :=
    exists_strong_deformation_retraction_of_homotopy hF₁_cont hF₁_zero hF₁_one hF₁_fix
  -- Second strong deformation retraction: `B` onto `W`.
  have hF₂_memB : ∀ (u : I) (b : ↥B),
      (b.1.1, (1 - (u : ℝ)) * b.1.2 + (u : ℝ) * min b.1.2 T) ∈ B := fun u b ↦ by
    by_cases hle : b.1.2 ≤ T
    · rw [min_eq_left hle]
      have hlin : (1 - (u : ℝ)) * b.1.2 + (u : ℝ) * b.1.2 = b.1.2 := by ring
      rw [hlin, Prod.mk.eta]
      exact b.2
    · have hgt : T < b.1.2 := lt_of_not_ge hle
      rw [min_eq_right (le_of_lt hgt)]
      have hgeT : T ≤ (1 - (u : ℝ)) * b.1.2 + (u : ℝ) * T := by
        have hu0 : 0 ≤ (u : ℝ) := u.2.1
        have hu1 : (u : ℝ) ≤ 1 := u.2.2
        nlinarith
      obtain ⟨q, ⟨-, hq⟩, hEq⟩ :=
        htop (show (b.1.1, (1 - (u : ℝ)) * b.1.2 + (u : ℝ) * T) ∈ univ ×ˢ Ici T from
          ⟨mem_univ b.1.1, hgeT⟩)
      exact ⟨q, ⟨mem_univ _, le_of_lt hq⟩, hEq⟩
  let F₂ : I × ↥B → ↥B := fun q ↦
    ⟨(q.2.1.1, (1 - (q.1 : ℝ)) * q.2.1.2 + (q.1 : ℝ) * min q.2.1.2 T), hF₂_memB q.1 q.2⟩
  have hF₂_cont : Continuous F₂ := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun q : I × ↥B ↦ q.2.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous (fun q : I × ↥B ↦
        (1 - (q.1 : ℝ)) * q.2.1.2 + (q.1 : ℝ) * min q.2.1.2 T) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).min continuous_const))
    exact h1.prodMk h2
  let S_W : Set ↥B := range (ContinuousMap.inclusion hWB)
  have hS_W_eq : S_W = {b : ↥B | b.1 ∈ W} := range_inclusion hWB
  have hF₂_zero : ∀ b : ↥B, F₂ (0, b) = b := fun b ↦ by
    apply Subtype.ext
    change (b.1.1, (1 - (0 : ℝ)) * b.1.2 + (0 : ℝ) * min b.1.2 T) = b.1
    simp
  have hF₂_one : ∀ b : ↥B, F₂ (1, b) ∈ S_W := fun b ↦ by
    rw [hS_W_eq]
    have hval : (b.1.1, (1 - (1 : ℝ)) * b.1.2 + (1 : ℝ) * min b.1.2 T) =
        (b.1.1, min b.1.2 T) := by
      refine Prod.ext rfl ?_
      ring
    have hmemB : (b.1.1, min b.1.2 T) ∈ B := by
      have hb := hF₂_memB 1 b
      rwa [show ((1 : I) : ℝ) = 1 from rfl, hval] at hb
    change (b.1.1, (1 - (1 : ℝ)) * b.1.2 + (1 : ℝ) * min b.1.2 T) ∈ W
    rw [hval]
    exact ⟨⟨mem_univ _, min_le_right _ _⟩, hmemB⟩
  have hF₂_fix : ∀ (u : I), ∀ b ∈ S_W, F₂ (u, b) = b := fun u b hb ↦ by
    rw [hS_W_eq] at hb
    have hle : b.1.2 ≤ T := ((mem_carvedRegion_iff ψ T b.1).mp hb).1
    apply Subtype.ext
    change (b.1.1, (1 - (u : ℝ)) * b.1.2 + (u : ℝ) * min b.1.2 T) = b.1
    rw [min_eq_left hle]
    have hlin : (1 - (u : ℝ)) * b.1.2 + (u : ℝ) * b.1.2 = b.1.2 := by ring
    rw [hlin, Prod.mk.eta]
  let r₂ : C(↥B, ↥W) :=
    ⟨fun b ↦ ⟨(F₂ (1, b)).1, by
      have := hF₂_one b
      rwa [hS_W_eq] at this⟩, by
      refine Continuous.subtype_mk ?_ _
      exact continuous_subtype_val.comp (hF₂_cont.comp (continuous_const.prodMk continuous_id))⟩
  have hH₂ : (ContinuousMap.id ↥B).HomotopicRel
      ((ContinuousMap.inclusion hWB).comp r₂) (range (ContinuousMap.inclusion hWB)) :=
    ⟨{ toFun := F₂
       continuous_toFun := hF₂_cont
       map_zero_left := hF₂_zero
       map_one_left := fun b ↦ Subtype.ext rfl
       prop' := hF₂_fix }⟩
  have hH₁ : (ContinuousMap.id (N × ℝ)).HomotopicRel
      ((ContinuousMap.subtypeVal B).comp r₁) (range (ContinuousMap.subtypeVal B)) := by
    have hrangeB : range (ContinuousMap.subtypeVal B) = B := Subtype.range_val
    rw [hrangeB]
    exact ⟨H₁⟩
  have hcomp := ContinuousMap.HomotopicRel.comp_retractions hH₁ hH₂ hr₁
  have hinc : (ContinuousMap.subtypeVal B).comp (ContinuousMap.inclusion hWB) =
      ContinuousMap.subtypeVal W :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [hinc] at hcomp
  have hrangeW : range (ContinuousMap.subtypeVal W) = W := Subtype.range_val
  rw [hrangeW] at hcomp
  refine ⟨r₂.comp r₁, fun w ↦ ?_, ?_⟩
  · have hfix := hr₁ (ContinuousMap.inclusion hWB w)
    have h1 : (r₂.comp r₁) (ContinuousMap.subtypeVal W w) = r₂ (ContinuousMap.inclusion hWB w) := by
      change r₂ (r₁ (ContinuousMap.inclusion hWB w).1) = r₂ (ContinuousMap.inclusion hWB w)
      rw [hfix]
    rw [h1]
    apply Subtype.ext
    change (F₂ (1, ContinuousMap.inclusion hWB w)).1 = w.1
    exact congrArg Subtype.val (hF₂_fix 1 (ContinuousMap.inclusion hWB w)
      (by rw [hS_W_eq]; exact w.2))
  · obtain ⟨H⟩ := hcomp
    exact ⟨H⟩

private def sliceRealHomotopyEquiv {X : Type*} [TopologicalSpace X] (t₀ : ℝ) :
    X ≃ₕ X × ℝ where
  toFun := ⟨fun x ↦ (x, t₀), by fun_prop⟩
  invFun := ContinuousMap.fst
  left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  right_inv := ⟨
    { toFun := fun q ↦ (q.2.1, (1 - (q.1 : ℝ)) * t₀ + (q.1 : ℝ) * q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p ↦ by
        change (p.1, (1 - (0 : ℝ)) * t₀ + (0 : ℝ) * p.2) = (p.1, t₀)
        simp
      map_one_left := fun p ↦ by
        change (p.1, (1 - (1 : ℝ)) * t₀ + (1 : ℝ) * p.2) = p
        simp }⟩

private theorem exists_homotopyEquiv_of_comp_retraction
    {X W A : Type*} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace A]
    {ι : C(X, W)} {j : C(W, A)} {r : C(A, W)}
    (hrj : ∀ w : W, r (j w) = w)
    (eA : X ≃ₕ A) (heA : eA.toFun = j.comp ι) :
    ∃ e : X ≃ₕ W, e.toFun = ι := by
  let g : C(W, X) := eA.invFun.comp j
  have hleft : (g.comp ι).Homotopic (ContinuousMap.id X) := by
    have hEq : g.comp ι = eA.invFun.comp eA.toFun := by
      rw [heA, ContinuousMap.comp_assoc]
    rw [hEq]
    exact eA.left_inv
  have hright : (ι.comp g).Homotopic (ContinuousMap.id W) := by
    have hrj_eq : r.comp j = ContinuousMap.id W := ContinuousMap.ext hrj
    have h1 : ι.comp g = r.comp ((eA.toFun.comp eA.invFun).comp j) := by
      ext w
      change ι (eA.invFun (j w)) = r (eA.toFun (eA.invFun (j w)))
      rw [heA, ContinuousMap.comp_apply, hrj]
    rw [h1]
    have h2 : (r.comp ((eA.toFun.comp eA.invFun).comp j)).Homotopic
        (r.comp ((ContinuousMap.id A).comp j)) :=
      (ContinuousMap.Homotopic.refl r).comp (eA.right_inv.comp (ContinuousMap.Homotopic.refl j))
    simpa [ContinuousMap.id_comp, hrj_eq] using h2
  exact ⟨{ toFun := ι, invFun := g, left_inv := hleft, right_inv := hright }, rfl⟩

end DeformationRetraction

/-! ### Step 4: Main theorem — topological $h$-cobordism from a product homeomorphism -/

section MainTheorem

/-- **The carved region is a topological $h$-cobordism.** Given compact Hausdorff boundaryless
topological manifolds `M` and `N` modelled on a real normed space `E`, a homeomorphism
`ψ : M × ℝ ≃ₜ N × ℝ`, and separating heights `S₀ < T` with
`ψ '' (M × {0}) ⊆ N × (S₀, T)`, `N × [T, ∞) ⊆ ψ '' (M × (0, ∞))`, and
`N × (-∞, S₀] ⊆ ψ '' (M × (-∞, 0))`, the carved region `↥(carvedRegion ψ T)` is a topological
$h$-cobordism between `M` and `N` with respect to `TauCeti.modelWithCornersHalfSpace E`. -/
theorem isTopologicalHCobordism_carvedRegion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace E N]
    (ψ : M × ℝ ≃ₜ N × ℝ) {S₀ T : ℝ}
    (hleft : ∀ x : M, (ψ (x, 0)).2 < T)
    (htop : univ ×ˢ Ici T ⊆ ψ '' (univ ×ˢ Ioi (0 : ℝ)))
    (hbot : univ ×ˢ Iic S₀ ⊆ ψ '' (univ ×ˢ Iio (0 : ℝ))) :
    let _ := carvedRegionChartedSpace (E := E) ψ T htop
    IsTopologicalHCobordism (modelWithCornersHalfSpace E)
      (carvedRegionLeftIncl ψ T hleft)
      (carvedRegionRightIncl ψ T htop) := by
  let _ := carvedRegionChartedSpace (E := E) ψ T htop
  have hcomp : CompactSpace ↥(carvedRegion ψ T) :=
    isCompact_iff_compactSpace.mp (isCompact_carvedRegion hbot)
  have hemb_left : Topology.IsClosedEmbedding (carvedRegionLeftIncl ψ T hleft) := by
    have hslice : Topology.IsClosedEmbedding (fun x : M ↦ (x, (0 : ℝ))) :=
      Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (continuous_id.prodMk continuous_const)
        (fun _ _ hxy ↦ congrArg Prod.fst hxy)
        (isClosedMap_prodMk_right (0 : ℝ))
    have hcomp_emb : Topology.IsClosedEmbedding (Subtype.val ∘ carvedRegionLeftIncl ψ T hleft) :=
      ψ.isClosedEmbedding.comp hslice
    exact Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal hcomp_emb
  have hemb_right : Topology.IsClosedEmbedding (carvedRegionRightIncl ψ T htop) := by
    have hcomp_emb : Topology.IsClosedEmbedding (Subtype.val ∘ carvedRegionRightIncl ψ T htop) :=
      Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (continuous_id.prodMk continuous_const)
        (fun _ _ hxy ↦ congrArg Prod.fst hxy)
        (isClosedMap_prodMk_right T)
    exact Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal hcomp_emb
  have hdisj : Disjoint (range (carvedRegionLeftIncl ψ T hleft))
      (range (carvedRegionRightIncl ψ T htop)) := by
    rw [Set.disjoint_iff]
    rintro w ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hEq : ψ (x, 0) = (y, T) :=
      (congrArg Subtype.val hx).trans (congrArg Subtype.val hy).symm
    have h2 : (ψ (x, 0)).2 = T := congrArg Prod.snd hEq
    linarith [hleft x]
  obtain ⟨r, hr, -⟩ := exists_deformationRetraction_carvedRegion ψ T htop
  have hheq_left : ∃ e : M ≃ₕ ↥(carvedRegion ψ T), e.toFun = carvedRegionLeftIncl ψ T hleft := by
    refine exists_homotopyEquiv_of_comp_retraction hr
      ((sliceRealHomotopyEquiv (X := M) 0).trans ψ.toHomotopyEquiv) ?_
    exact ContinuousMap.ext fun _ ↦ rfl
  have hheq_right : ∃ e : N ≃ₕ ↥(carvedRegion ψ T), e.toFun = carvedRegionRightIncl ψ T htop := by
    refine exists_homotopyEquiv_of_comp_retraction hr (sliceRealHomotopyEquiv (X := N) T) ?_
    exact ContinuousMap.ext fun _ ↦ rfl
  exact
    { compactSpace := hcomp
      t2Space := inferInstance
      isManifold := inferInstance
      isClosedEmbedding_left := hemb_left
      isClosedEmbedding_right := hemb_right
      disjoint_range := hdisj
      range_union_range := boundary_carvedRegion_eq_union (E' := E) ψ T hleft htop
      isHomotopyEquiv_left := hheq_left
      isHomotopyEquiv_right := hheq_right }

/-- **Topological $h$-cobordism from a product homeomorphism.** Let `M` and `N` be compact
connected boundaryless topological `n`-manifolds (modelled on `EuclideanSpace ℝ (Fin n)`), with `N`
Hausdorff. If `M × ℝ` and `N × ℝ` are homeomorphic, then `M` and `N` are topologically $h$-cobordant
in dimension `n`. -/
theorem areTopologicallyHCobordant_of_prod_real_homeomorph {n : ℕ} {M N : Type u}
    [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (ψ : M × ℝ ≃ₜ N × ℝ) :
    AreTopologicallyHCobordant n M N := by
  rw [areTopologicallyHCobordant_def]
  obtain ⟨ψ', S₀, T, -, hrange, htop, hbot⟩ := exists_separated_prodRealHomeomorph ψ
  have hleft : ∀ x : M, (ψ' (x, 0)).2 < T := fun x ↦ (hrange x).2
  let _ : ChartedSpace {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ q.2} ↥(carvedRegion ψ' T) :=
    carvedRegionChartedSpace (E := EuclideanSpace ℝ (Fin n)) ψ' T htop
  exact ⟨↥(carvedRegion ψ' T), inferInstance, inferInstance,
    carvedRegionLeftIncl ψ' T hleft, carvedRegionRightIncl ψ' T htop,
    isTopologicalHCobordism_carvedRegion (E := EuclideanSpace ℝ (Fin n)) ψ' hleft htop hbot⟩

end MainTheorem

end PaperLib.Topology.Manifold
