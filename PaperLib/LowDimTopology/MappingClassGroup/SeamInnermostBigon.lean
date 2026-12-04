/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.SurfaceMappingClass.SeamWeakBigon

import PaperLib.Topology.SurfaceMappingClass.WeakBigon
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Innermost Seam Bigon Disjointness

This module upgrades a `≺`-minimal weak seam bigon `(g₀, t₁, t₂)` (from `SeamWeakBigon`) to a
completely innermost seam bigon and proves existence under standard Lean axioms.

## Main definitions

- `PaperLib.LowDimTopology.MappingClassGroup.IsEquivariantSeamDomain`: bundles the equivariance,
  Klein-interior convexity, obstacle-escape, open-seam, endpoint-exit, and `G`-disjointness
  hypotheses on `(G, P_ext, M, m, L_m, w₀, η)`.
- `PaperLib.LowDimTopology.MappingClassGroup.isEquivariantSeamDomain_iff`: 12-conjunct
  characterization of `IsEquivariantSeamDomain`.
- `PaperLib.LowDimTopology.MappingClassGroup.IsInnermostSeamBigon`: bundles all nine ambient
  separation, half-plane orientation, and disjointness conditions for an innermost seam bigon
  `(g₀, t₁, t₂, flip)`.
- `PaperLib.LowDimTopology.MappingClassGroup.isInnermostSeamBigon_iff`: 9-conjunct
  characterization of `IsInnermostSeamBigon`.

## Main results

- `PaperLib.LowDimTopology.MappingClassGroup.minimal_seamBigon_disjoint_geodesic_interior`:
  the interior of a minimal weak seam bigon misses every `G`-translate of `geodesicLine m`.
- `minimal_seamBigon_openArc_disjoint_geodesic_and_halfPlane`
  (in `PaperLib.LowDimTopology.MappingClassGroup`): the open seam arc misses every `G`-translate
  of `geodesicLine m` and enters a single open half-plane of `chordToVertical (g₀ * m) flip`.
- `PaperLib.LowDimTopology.MappingClassGroup.minimal_seamBigon_disjoint_curve_interior`:
  the interior of a minimal weak seam bigon misses every `G`-translate of the image seam curve.
- `PaperLib.LowDimTopology.MappingClassGroup.isInnermostSeamBigon_of_minimal`: every minimal weak
  seam bigon admits a flag `flip : Bool` satisfying `IsInnermostSeamBigon`.
- `PaperLib.LowDimTopology.MappingClassGroup.exists_innermost_seam_bigon`: whenever
  `seamCrossings G m L_m w₀ η f` is nonempty and `G` is discrete, produces an innermost seam
  bigon `(g₀, t₁, t₂, flip)`.

## References

- R. Baer (1928), "Isotopie von Kurven auf orientierbaren, geschlossenen Flächen und ihr
  Zusammenhang mit der topologischen Deformation der Flächen", *J. Reine Angew. Math.* 159,
  101–116. DOI: `10.1515/crll.1928.159.101`.
- D. B. A. Epstein (1966), "Curves on 2-manifolds and isotopies", *Acta Math.* 115, 83–107.
  DOI: `10.1007/bf02392203`.
- E. E. Moise (1977), *Geometric Topology in Dimensions 2 and 3*, Graduate Texts in
  Mathematics 47, Springer. DOI: `10.1007/978-1-4612-9906-6`.
- P. Buser (2010), *Geometry and Spectra of Compact Riemann Surfaces*, Modern Birkhäuser
  Classics, Birkhäuser. DOI: `10.1007/978-0-8176-4992-0`.
- B. Farb and D. Margalit (2011), *A Primer on Mapping Class Groups*, Princeton Mathematical
  Series 49, Princeton Univ. Press. DOI: `10.1515/9781400839049`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open TauCeti TauCeti.UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace PaperLib.LowDimTopology.MappingClassGroup

section Definitions

/-- Equivariant seam-domain package of hypotheses for a discrete-group orthogeodesic seam `m`
of base length `L_m > 0`, inner margin `η > 0`, and outer collar width `w₀ > η` inside a
`G`-invariant domain `P_ext ⊆ ℍ` with `G`-invariant escaping obstacle `M ⊆ ℍ`. -/
structure IsEquivariantSeamDomain (G : Subgroup PSL(2, ℝ)) (P_ext M : Set ℍ)
    (m : PSL(2, ℝ)) (L_m w₀ η : ℝ) : Prop where
  /-- Positive base seam length `L_m > 0`. -/
  pos_length : 0 < L_m
  /-- Positive inner collar margin `η > 0`. -/
  pos_margin : 0 < η
  /-- Strict ordering `η < w₀` between inner margin and outer collar width. -/
  margin_lt_width : η < w₀
  /-- `P_ext` is `G`-invariant. -/
  domain_smul_eq : ∀ g : G, g • P_ext = P_ext
  /-- The Beltrami–Klein image of `interior P_ext` is convex in `ℂ`. -/
  klein_interior_convex : Convex ℝ (kleinVal '' interior P_ext)
  /-- The obstacle `M` is `G`-invariant. -/
  obstacle_smul_eq : ∀ g : G, g • M = M
  /-- Every point of `M` escapes `(interior P_ext)` along a connected subset of `M`. -/
  obstacle_escapes : ∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
    (C ∩ (interior P_ext)ᶜ).Nonempty
  /-- The open extended seam `geodesicLine m '' Ioo (-w₀) (L_m + w₀)` lies in `interior P_ext`. -/
  open_seam_subset_interior : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext
  /-- Both endpoints of the extended seam lie outside `interior P_ext`. -/
  endpoints_not_mem_interior :
    geodesicLine m (-w₀) ∉ interior P_ext ∧ geodesicLine m (L_m + w₀) ∉ interior P_ext
  /-- Any point of `Set.range (geodesicLine m)` in `interior P_ext` lies on the extended seam. -/
  axis_inter_interior_subset_seam :
    Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀)
  /-- Non-identity `G`-translates of the extended seam are disjoint from the extended seam. -/
  disjoint_smul_seam : ∀ g : G, g ≠ 1 →
    Disjoint (g • seamArc m (-w₀) (L_m + w₀)) (seamArc m (-w₀) (L_m + w₀))
  /-- The obstacle `M` is disjoint from the extended seam. -/
  disjoint_obstacle_seam : Disjoint M (seamArc m (-w₀) (L_m + w₀))

/-- Component characterization of `IsEquivariantSeamDomain`. -/
theorem isEquivariantSeamDomain_iff {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ}
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} :
    IsEquivariantSeamDomain G P_ext M m L_m w₀ η ↔
      0 < L_m ∧ 0 < η ∧ η < w₀ ∧
      (∀ g : G, g • P_ext = P_ext) ∧
      Convex ℝ (kleinVal '' interior P_ext) ∧
      (∀ g : G, g • M = M) ∧
      (∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
        (C ∩ (interior P_ext)ᶜ).Nonempty) ∧
      geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext ∧
      (geodesicLine m (-w₀) ∉ interior P_ext ∧ geodesicLine m (L_m + w₀) ∉ interior P_ext) ∧
      Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀) ∧
      (∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀)) (seamArc m (-w₀) (L_m + w₀))) ∧
      Disjoint M (seamArc m (-w₀) (L_m + w₀)) :=
  ⟨fun h ↦ ⟨h.pos_length, h.pos_margin, h.margin_lt_width, h.domain_smul_eq,
      h.klein_interior_convex, h.obstacle_smul_eq, h.obstacle_escapes,
      h.open_seam_subset_interior, h.endpoints_not_mem_interior,
      h.axis_inter_interior_subset_seam, h.disjoint_smul_seam, h.disjoint_obstacle_seam⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ ↦
     ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

/-- Predicate characterizing an innermost weak seam bigon `(g₀, t₁, t₂, flip)` for a transverse
seam map `f : ℍ ≃ₜ ℍ`: its open arc lies in the positive half-plane of
`chordToVertical (g₀ * m) flip`, and its closed hyperbolic disk `seamBigonDiskH` lies in
`interior P_ext \ M`, avoids all other seam translates `h • m̂`, all translates of the outer
stubs, all non-identity translates of the seam curve, the complementary parameter arc, and all
non-identity `G`-translates of itself. -/
structure IsInnermostSeamBigon (G : Subgroup PSL(2, ℝ)) (P_ext M : Set ℍ) (m : PSL(2, ℝ))
    (L_m w₀ η : ℝ) (f : ℍ ≃ₜ ℍ) (g₀ : G) (t₁ t₂ : I) (flip : Bool) : Prop where
  /-- `(g₀, t₁, t₂)` is a weak seam bigon for `f`. -/
  weak_bigon : IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂
  /-- The open bigon arc lies strictly in `{re > 0}` under `chordToVertical (g₀ * m) flip`. -/
  open_arc_in_rightHalfPlane : ∀ t ∈ Ioo t₁ t₂,
    0 < (chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
      (kleinVal (f (seamParam m (-η) (L_m + η) t)))).re
  /-- The closed hyperbolic bigon disk lies inside `interior P_ext`. -/
  disk_subset_interior : seamBigonDiskH m L_m η f t₁ t₂ ⊆ interior P_ext
  /-- The closed hyperbolic bigon disk is disjoint from `M`. -/
  disk_disjoint_obstacle : Disjoint (seamBigonDiskH m L_m η f t₁ t₂) M
  /-- The closed hyperbolic bigon disk avoids `h • m̂` for every `h ≠ g₀`. -/
  disk_disjoint_other_seams : ∀ h : G, h ≠ g₀ →
    Disjoint (seamBigonDiskH m L_m η f t₁ t₂) (h • seamArc m (-w₀) (L_m + w₀))
  /-- The closed hyperbolic bigon disk avoids all `G`-translates of both outer stubs. -/
  disk_disjoint_outer_stubs : ∀ h : G, Disjoint (seamBigonDiskH m L_m η f t₁ t₂)
    (h • (geodesicLine m '' (Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀))))
  /-- The closed hyperbolic bigon disk avoids all non-identity `G`-translates of the seam curve. -/
  disk_disjoint_other_arcs : ∀ h : G, h ≠ 1 → Disjoint (seamBigonDiskH m L_m η f t₁ t₂)
    (h • Set.range (fun t : I ↦ f (seamParam m (-η) (L_m + η) t)))
  /-- Parameters outside `Icc t₁ t₂` map outside the closed hyperbolic bigon disk. -/
  disk_avoids_complement_arc : ∀ t : I, t ∉ Icc t₁ t₂ →
    f (seamParam m (-η) (L_m + η) t) ∉ seamBigonDiskH m L_m η f t₁ t₂
  /-- The closed hyperbolic bigon disk is disjoint from all non-identity `G`-translates of itself.
  -/
  disk_disjoint_translates : ∀ h : G, h ≠ 1 →
    Disjoint (h • seamBigonDiskH m L_m η f t₁ t₂) (seamBigonDiskH m L_m η f t₁ t₂)

/-- Component characterization of `IsInnermostSeamBigon`. -/
theorem isInnermostSeamBigon_iff {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ} {m : PSL(2, ℝ)}
    {L_m w₀ η : ℝ} {f : ℍ ≃ₜ ℍ} {g₀ : G} {t₁ t₂ : I} {flip : Bool} :
    IsInnermostSeamBigon G P_ext M m L_m w₀ η f g₀ t₁ t₂ flip ↔
      IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂ ∧
      (∀ t ∈ Ioo t₁ t₂, 0 < (chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t)))).re) ∧
      seamBigonDiskH m L_m η f t₁ t₂ ⊆ interior P_ext ∧
      Disjoint (seamBigonDiskH m L_m η f t₁ t₂) M ∧
      (∀ h : G, h ≠ g₀ →
        Disjoint (seamBigonDiskH m L_m η f t₁ t₂) (h • seamArc m (-w₀) (L_m + w₀))) ∧
      (∀ h : G, Disjoint (seamBigonDiskH m L_m η f t₁ t₂)
        (h • (geodesicLine m '' (Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀))))) ∧
      (∀ h : G, h ≠ 1 → Disjoint (seamBigonDiskH m L_m η f t₁ t₂)
        (h • Set.range (fun t : I ↦ f (seamParam m (-η) (L_m + η) t)))) ∧
      (∀ t : I, t ∉ Icc t₁ t₂ →
        f (seamParam m (-η) (L_m + η) t) ∉ seamBigonDiskH m L_m η f t₁ t₂) ∧
      (∀ h : G, h ≠ 1 →
        Disjoint (h • seamBigonDiskH m L_m η f t₁ t₂) (seamBigonDiskH m L_m η f t₁ t₂)) :=
  ⟨fun h ↦ ⟨h.weak_bigon, h.open_arc_in_rightHalfPlane, h.disk_subset_interior,
      h.disk_disjoint_obstacle, h.disk_disjoint_other_seams, h.disk_disjoint_outer_stubs,
      h.disk_disjoint_other_arcs, h.disk_avoids_complement_arc, h.disk_disjoint_translates⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

end Definitions

section InnermostSeamBigon

private lemma isTransverseSeamMap_equivariant {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ}
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} {f : ℍ ≃ₜ ℍ}
    (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f) :
    ∀ (g : G) (z : ℍ), f (g • z) = g • f z := by
  rcases (isTransverseSeamMap_def ..).mp hf with ⟨hf_eq, -⟩
  exact hf_eq

private lemma isTransverseSeamMap_fixes_stubs {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ}
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} {f : ℍ ≃ₜ ℍ}
    (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f) :
    ∀ t : ℝ, t ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀) →
      f (geodesicLine m t) = geodesicLine m t := by
  rcases (isTransverseSeamMap_def ..).mp hf with ⟨-, -, -, hf_stubs, -⟩
  exact hf_stubs

private lemma isTransverseSeamMap_local_segment {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ}
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} {f : ℍ ≃ₜ ℍ}
    (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f) :
    ∀ t ∈ Ioo (0 : I) 1, ∀ g : G,
      f (seamParam m (-η) (L_m + η) t) ∈ g • seamArc m (-w₀) (L_m + w₀) →
      ∃ r > (0 : ℝ), ∃ u v : ℂ, u ∈ ball (0 : ℂ) 1 ∧ v ∈ ball (0 : ℂ) 1 ∧
        TauCeti.cross2 (chordEnd ((g : PSL(2, ℝ)) * m) - chordStart ((g : PSL(2, ℝ)) * m))
          (u - chordStart ((g : PSL(2, ℝ)) * m)) < 0 ∧
        0 < TauCeti.cross2 (chordEnd ((g : PSL(2, ℝ)) * m) - chordStart ((g : PSL(2, ℝ)) * m))
          (v - chordStart ((g : PSL(2, ℝ)) * m)) ∧
        ball (kleinVal (f (seamParam m (-η) (L_m + η) t))) r ∩
            Set.range (kleinVal ∘ (fun s : I ↦ f (seamParam m (-η) (L_m + η) s))) =
          ball (kleinVal (f (seamParam m (-η) (L_m + η) t))) r ∩ segment ℝ u v := by
  rcases (isTransverseSeamMap_def ..).mp hf with ⟨-, -, -, -, -, -, -, hf_loc⟩
  exact hf_loc

private lemma isSeamWeakBigon_ordered {G : Subgroup PSL(2, ℝ)} {m : PSL(2, ℝ)}
    {L_m w₀ η : ℝ} {f : ℍ ≃ₜ ℍ} {g₀ : G} {t₁ t₂ : I}
    (hB : IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂) :
    (0 : I) < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 := by
  rcases (isSeamWeakBigon_def ..).mp hB with ⟨ht₁0, ht12, ht₂1, -⟩
  exact ⟨ht₁0, ht12, ht₂1⟩

private lemma isSeamWeakBigon_endpoints_mem {G : Subgroup PSL(2, ℝ)} {m : PSL(2, ℝ)}
    {L_m w₀ η : ℝ} {f : ℍ ≃ₜ ℍ} {g₀ : G} {t₁ t₂ : I}
    (hB : IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂) :
    f (seamParam m (-η) (L_m + η) t₁) ∈ g₀ • seamArc m (-w₀) (L_m + w₀) ∧
      f (seamParam m (-η) (L_m + η) t₂) ∈ g₀ • seamArc m (-w₀) (L_m + w₀) := by
  rcases (isSeamWeakBigon_def ..).mp hB with ⟨-, -, -, ht1m, ht2m, -⟩
  exact ⟨ht1m, ht2m⟩

private lemma isSeamWeakBigon_disjoint_openArc_segment {G : Subgroup PSL(2, ℝ)} {m : PSL(2, ℝ)}
    {L_m w₀ η : ℝ} {f : ℍ ≃ₜ ℍ} {g₀ : G} {t₁ t₂ : I}
    (hB : IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂) :
    Disjoint ((fun t : I ↦ kleinVal (f (seamParam m (-η) (L_m + η) t))) '' Ioo t₁ t₂)
      (segment ℝ (kleinVal (f (seamParam m (-η) (L_m + η) t₁)))
        (kleinVal (f (seamParam m (-η) (L_m + η) t₂)))) := by
  rcases (isSeamWeakBigon_def ..).mp hB with ⟨-, -, -, -, -, hdisj⟩
  exact hdisj

section WithSeamDomain

variable {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ} {m : PSL(2, ℝ)} {L_m w₀ η : ℝ}
variable (hdom : IsEquivariantSeamDomain G P_ext M m L_m w₀ η)

include hdom

private lemma disjoint_smul_seam_pair {h g : G} (hhg : h ≠ g) :
    Disjoint (h • seamArc m (-w₀) (L_m + w₀)) (g • seamArc m (-w₀) (L_m + w₀)) := by
  rw [Set.disjoint_left]
  rintro w ⟨u₁, hu₁, hu₁Eq⟩ ⟨u₂, hu₂, hu₂Eq⟩
  dsimp only at hu₁Eq hu₂Eq
  have h1 : g⁻¹ • w ∈ (g⁻¹ * h) • seamArc m (-w₀) (L_m + w₀) :=
    ⟨u₁, hu₁, by dsimp only; rw [mul_smul, hu₁Eq]⟩
  have h2 : g⁻¹ • w ∈ seamArc m (-w₀) (L_m + w₀) := by rwa [← hu₂Eq, inv_smul_smul]
  exact Set.disjoint_left.mp (hdom.disjoint_smul_seam (g⁻¹ * h) fun heq ↦
    hhg (inv_mul_eq_one.mp heq).symm) h1 h2

section WithTransverseMap

variable {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f)

include hf

/-- For a `≺`-minimal weak seam bigon `(g₀, t₁, t₂)`, no `G`-translate of `geodesicLine m` meets
the open planar interior `seamBigonDisk \ seamBigonBoundary`. -/
theorem minimal_seamBigon_disjoint_geodesic_interior
    {g₀ : G} {t₁ t₂ : I} (hB : IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂)
    (hmin : ∀ (g' : G) (s₁ s₂ : I), IsSeamWeakBigon G m L_m w₀ η f g' s₁ s₂ →
      ∀ h : G, ¬ (h • seamBigonDiskH m L_m η f s₁ s₂ ⊂ seamBigonDiskH m L_m η f t₁ t₂)) :
    ∀ (h : G) (z : ℍ), z ∈ h • Set.range (geodesicLine m) →
      kleinVal z ∉ seamBigonDisk m L_m η f t₁ t₂ \ seamBigonBoundary m L_m η f t₁ t₂ := by
  intro h z hzL hzInt
  set α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  have hα_inj := injective_kleinVal_seamArc m hdom.pos_length hdom.pos_margin f
  obtain ⟨hJ₀, -, -, hH₀_intP, -⟩ := seamBigon_jordan_and_compact hdom.klein_interior_convex
    hdom.obstacle_smul_eq hdom.obstacle_escapes hdom.pos_length hdom.pos_margin
    hdom.margin_lt_width hdom.open_seam_subset_interior hdom.disjoint_obstacle_seam hf hB
  obtain ⟨ht₁0, ht12, ht₂1⟩ := isSeamWeakBigon_ordered hB
  obtain ⟨ht1m, ht2m⟩ := isSeamWeakBigon_endpoints_mem hB
  have hint_inv : ∀ g : G, g • interior P_ext = interior P_ext := fun g ↦ by
    simpa [Set.image_smul, hdom.domain_smul_eq g] using (Homeomorph.smul g).image_interior P_ext
  have hz_mhat : z ∈ h • seamArc m (-w₀) (L_m + w₀) :=
    mem_smul_mhat_of_mem_smul_geodesicLine hdom.domain_smul_eq
      hdom.axis_inter_interior_subset_seam (hH₀_intP hzInt.1) hzL
  obtain ⟨y, hy, rfl⟩ := hz_mhat
  rw [seamArc_def] at hy; obtain ⟨u₀, hu₀, rfl⟩ := hy
  let φ : ℝ → ℂ := fun u ↦ kleinVal (h • geodesicLine m u)
  have hφ_cont : Continuous φ := continuous_subtype_val.comp
    (kleinHomeomorph.continuous.comp ((continuous_const_smul h).comp
      (isometry_geodesicLine m).continuous))
  have hφ_inj : Injective φ := fun _ _ huv ↦
    geodesicLine_injective m (MulAction.injective h (kleinHomeomorph.injective (Subtype.ext huv)))
  have hend_out : ∀ e ∈ ({-w₀, L_m + w₀} : Set ℝ),
      φ e ∉ seamBigonDisk m L_m η f t₁ t₂ := by
    intro e he hmem
    have h1 : h • geodesicLine m e ∈ interior P_ext := hH₀_intP hmem
    have h2 : geodesicLine m e ∈ interior P_ext := by
      have : h⁻¹ • (h • geodesicLine m e) ∈ h⁻¹ • interior P_ext := ⟨_, h1, rfl⟩
      rwa [inv_smul_smul, hint_inv h⁻¹] at this
    rcases he with rfl | rfl
    · exact hdom.endpoints_not_mem_interior.1 h2
    · exact hdom.endpoints_not_mem_interior.2 h2
  have hu₀_lo : -w₀ < u₀ := lt_of_le_of_ne hu₀.1 fun heq ↦
    hend_out (-w₀) (Or.inl rfl) (heq ▸ hzInt.1)
  have hu₀_hi : u₀ < L_m + w₀ := lt_of_le_of_ne hu₀.2 fun heq ↦
    hend_out (L_m + w₀) (Or.inr rfl) (heq ▸ hzInt.1)
  obtain ⟨u_a, u_b, hua_lo, hua_lt, hub_gt, hub_hi, hopen_in, hua_fr, hub_fr⟩ :=
    exists_exit_interval hφ_cont hJ₀.isClosed.isOpen_filledHull_sdiff hu₀_lo hu₀_hi hzInt
      (fun hmem ↦ hend_out (-w₀) (Or.inl rfl) hmem.1)
      (fun hmem ↦ hend_out (L_m + w₀) (Or.inr rfl) hmem.1)
  rw [hJ₀.frontier_filledHull_sdiff] at hua_fr hub_fr
  have hua_mhat : h • geodesicLine m u_a ∈ h • seamArc m (-w₀) (L_m + w₀) :=
    ⟨geodesicLine m u_a, seamArc_def m (-w₀) (L_m + w₀) ▸
      ⟨u_a, ⟨hua_lo, (hua_lt.trans hub_gt).le.trans hub_hi⟩, rfl⟩, rfl⟩
  have hub_mhat : h • geodesicLine m u_b ∈ h • seamArc m (-w₀) (L_m + w₀) :=
    ⟨geodesicLine m u_b, seamArc_def m (-w₀) (L_m + w₀) ▸
      ⟨u_b, ⟨hua_lo.trans (hua_lt.trans hub_gt).le, hub_hi⟩, rfl⟩, rfl⟩
  have hseg_ab : segment ℝ (φ u_a) (φ u_b) = φ '' Icc u_a u_b := by
    have h1 := image_kleinVal_geodesicSegment (h • geodesicLine m u_a)
      (h • geodesicLine m u_b)
    have h2 : geodesicSegment (h • geodesicLine m u_a) (h • geodesicLine m u_b) =
        (fun u ↦ h • geodesicLine m u) '' Icc u_a u_b := by
      change geodesicSegment ((h : PSL(2, ℝ)) • geodesicLine m u_a)
        ((h : PSL(2, ℝ)) • geodesicLine m u_b) = _
      rw [← smul_geodesicSegment, ← seamArc_eq_geodesicSegment m (hua_lt.trans hub_gt).le,
        seamArc_def]
      ext w; simp only [Set.mem_smul_set, Set.mem_image, Subgroup.smul_def]
      exact ⟨fun ⟨_, ⟨u, hu, huEq⟩, hwEq⟩ ↦ ⟨u, hu, huEq ▸ hwEq⟩,
        fun ⟨u, hu, hwEq⟩ ↦ ⟨_, ⟨u, hu, rfl⟩, hwEq⟩⟩
    ext w; simp only [← h1, h2, mem_image, φ]
    exact ⟨fun ⟨_, ⟨u, hu, huEq⟩, hwEq⟩ ↦ ⟨u, hu, huEq ▸ hwEq⟩,
      fun ⟨u, hu, hwEq⟩ ↦ ⟨_, ⟨u, hu, rfl⟩, hwEq⟩⟩
  have hopen_seg : openSegment ℝ (φ u_a) (φ u_b) ⊆
      seamBigonDisk m L_m η f t₁ t₂ \ seamBigonBoundary m L_m η f t₁ t₂ := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := hseg_ab ▸ openSegment_subset_segment ℝ _ _ hw
    have hne_a : u ≠ u_a := fun heq ↦ by
      obtain ⟨a, b, -, hb, hab, hEq⟩ := hw
      have h1 : b • (φ u_b - φ u_a) = 0 := by
        rw [heq] at hEq; simp only [Complex.real_smul] at hEq ⊢
        have hsum : ((a : ℂ) + b) * φ u_a = φ u_a := by
          rw [← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
        linear_combination hEq - hsum
      exact (hua_lt.trans hub_gt).ne' (hφ_inj (sub_eq_zero.mp
        ((smul_eq_zero.mp h1).resolve_left hb.ne')))
    have hne_b : u ≠ u_b := fun heq ↦ by
      obtain ⟨a, b, ha, -, hab, hEq⟩ := hw
      have h1 : a • (φ u_a - φ u_b) = 0 := by
        rw [heq] at hEq; simp only [Complex.real_smul] at hEq ⊢
        have hsum : ((a : ℂ) + b) * φ u_b = φ u_b := by
          rw [← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
        linear_combination hEq - hsum
      exact (hua_lt.trans hub_gt).ne (hφ_inj (sub_eq_zero.mp
        ((smul_eq_zero.mp h1).resolve_left ha.ne')))
    exact hopen_in u ⟨lt_of_le_of_ne hu.1 hne_a.symm, lt_of_le_of_ne hu.2 hne_b⟩
  have hboth_on_arc : (∃ r_a ∈ Icc t₁ t₂, kleinVal (α r_a) = φ u_a) ∧
      (∃ r_b ∈ Icc t₁ t₂, kleinVal (α r_b) = φ u_b) ∧
      ¬ (({φ u_a, φ u_b} : Set ℂ) = {kleinVal (α t₁), kleinVal (α t₂)}) := by
    have hnot_eq : ¬ (({φ u_a, φ u_b} : Set ℂ) = {kleinVal (α t₁), kleinVal (α t₂)}) := by
      intro hEq
      have hseg_eq : openSegment ℝ (φ u_a) (φ u_b) =
          openSegment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) := by
        have h1 : φ u_a = kleinVal (α t₁) ∨ φ u_a = kleinVal (α t₂) := by
          have : φ u_a ∈ ({φ u_a, φ u_b} : Set ℂ) := Or.inl rfl; rwa [hEq] at this
        have h2 : φ u_b = kleinVal (α t₁) ∨ φ u_b = kleinVal (α t₂) := by
          have : φ u_b ∈ ({φ u_a, φ u_b} : Set ℂ) := Or.inr rfl; rwa [hEq] at this
        have hne_ab : φ u_a ≠ φ u_b := hφ_inj.ne (hua_lt.trans hub_gt).ne
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (hne_ab (h1.trans h2.symm)).elim
        · rw [h1, h2]
        · rw [h1, h2, openSegment_symm]
        · exact (hne_ab (h1.trans h2.symm)).elim
      have hmid : (1 / 2 : ℝ) • φ u_a + (1 / 2 : ℝ) • φ u_b ∈ openSegment ℝ (φ u_a) (φ u_b) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      exact (hopen_seg hmid).2 (Or.inr (openSegment_subset_segment ℝ _ _ (hseg_eq ▸ hmid)))
    by_cases hhg : h = g₀
    · subst hhg
      obtain ⟨y₁, hy₁, hy₁Eq⟩ := ht1m; dsimp only at hy₁Eq
      rw [seamArc_def] at hy₁; obtain ⟨v₁, -, rfl⟩ := hy₁
      obtain ⟨y₂, hy₂, hy₂Eq⟩ := ht2m; dsimp only at hy₂Eq
      rw [seamArc_def] at hy₂; obtain ⟨v₂, -, rfl⟩ := hy₂
      set vlo := min v₁ v₂; set vhi := max v₁ v₂
      have hseg_v : segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) = φ '' Icc vlo vhi := by
        have h1 : segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) = segment ℝ (φ vlo) (φ vhi) := by
          rcases le_total v₁ v₂ with hle | hle
          · dsimp only [φ, vlo, vhi, α]
            rw [min_eq_left hle, max_eq_right hle, hy₁Eq, hy₂Eq]
          · rw [segment_symm]; dsimp only [φ, vlo, vhi, α]
            rw [min_eq_right hle, max_eq_left hle, hy₁Eq, hy₂Eq]
        rw [h1]
        have h2 := image_kleinVal_geodesicSegment (h • geodesicLine m vlo)
          (h • geodesicLine m vhi)
        have h3 : geodesicSegment (h • geodesicLine m vlo) (h • geodesicLine m vhi) =
            (fun u ↦ h • geodesicLine m u) '' Icc vlo vhi := by
          change geodesicSegment ((h : PSL(2, ℝ)) • geodesicLine m vlo)
            ((h : PSL(2, ℝ)) • geodesicLine m vhi) = _
          rw [← smul_geodesicSegment, ← seamArc_eq_geodesicSegment m min_le_max, seamArc_def]
          ext w; simp only [Set.mem_smul_set, Set.mem_image, Subgroup.smul_def]
          exact ⟨fun ⟨_, ⟨a, ha, haEq⟩, hwEq⟩ ↦ ⟨a, ha, haEq ▸ hwEq⟩,
            fun ⟨a, ha, hwEq⟩ ↦ ⟨_, ⟨a, ha, rfl⟩, hwEq⟩⟩
        ext w; simp only [← h2, h3, mem_image, φ]
        exact ⟨fun ⟨_, ⟨u, hu, huEq⟩, hwEq⟩ ↦ ⟨u, hu, huEq ▸ hwEq⟩,
          fun ⟨u, hu, hwEq⟩ ↦ ⟨_, ⟨u, hu, rfl⟩, hwEq⟩⟩
      have hu₀_not : u₀ ∉ Icc vlo vhi := fun hu ↦ hzInt.2 (Or.inr (hseg_v ▸ ⟨u₀, hu, rfl⟩))
      have hno_int : ∀ u ∈ Ioo u_a u_b, u ∉ Icc vlo vhi := fun u hu hI ↦
        (hopen_in u hu).2 (Or.inr (hseg_v ▸ ⟨u, hI, rfl⟩))
      have hmem_arc (u : ℝ) (hu_fr : φ u ∈ seamBigonBoundary m L_m η f t₁ t₂)
          (hu_not_open : u ∉ Ioo vlo vhi) :
          ∃ r ∈ Icc t₁ t₂, kleinVal (α r) = φ u := by
        rcases hu_fr with ⟨r, hr, hrEq⟩ | hwS
        · exact ⟨r, hr, hrEq⟩
        · rw [hseg_v] at hwS; obtain ⟨v, hv, hvEq⟩ := hwS
          have huv : v = u := hφ_inj hvEq; subst huv
          rcases eq_or_lt_of_le hv.1 with hEq | hlt1
          · rcases le_total v₁ v₂ with hle | hle
            · exact ⟨t₁, left_mem_Icc.mpr ht12.le,
                by simp only [← hEq, φ, vlo, min_eq_left hle, hy₁Eq, α]⟩
            · exact ⟨t₂, right_mem_Icc.mpr ht12.le,
                by simp only [← hEq, φ, vlo, min_eq_right hle, hy₂Eq, α]⟩
          · rcases eq_or_lt_of_le hv.2 with hEq | hlt2
            · rcases le_total v₁ v₂ with hle | hle
              · exact ⟨t₂, right_mem_Icc.mpr ht12.le,
                  by simp only [hEq, φ, vhi, max_eq_right hle, hy₂Eq, α]⟩
              · exact ⟨t₁, left_mem_Icc.mpr ht12.le,
                  by simp only [hEq, φ, vhi, max_eq_left hle, hy₁Eq, α]⟩
            · exact (hu_not_open ⟨hlt1, hlt2⟩).elim
      have hna : u_a ∉ Ioo vlo vhi := by
        intro hI
        by_cases h1 : u₀ < vlo
        · linarith [hI.1, hua_lt]
        · have h2 : vhi < u₀ := lt_of_le_of_ne (not_lt.mp fun hle ↦ hu₀_not ⟨not_lt.mp h1, hle.le⟩)
            (fun hEq ↦ hu₀_not (by rw [← hEq]; exact right_mem_Icc.mpr min_le_max))
          exact hno_int vhi ⟨hI.2, h2.trans hub_gt⟩ (right_mem_Icc.mpr min_le_max)
      have hnb : u_b ∉ Ioo vlo vhi := by
        intro hI
        by_cases h1 : vhi < u₀
        · linarith [hI.2, hub_gt]
        · have h2 : u₀ < vlo := lt_of_le_of_ne
            (not_le.mp fun hge ↦ hu₀_not ⟨hge, not_lt.mp h1⟩).le
            (fun hEq ↦ hu₀_not (by rw [hEq]; exact left_mem_Icc.mpr min_le_max))
          exact hno_int vlo ⟨hua_lt.trans h2, hI.1⟩ (left_mem_Icc.mpr min_le_max)
      exact ⟨hmem_arc u_a hua_fr hna, hmem_arc u_b hub_fr hnb, hnot_eq⟩
    · have hnot_seg (u : ℝ) (hu_m : h • geodesicLine m u ∈ h • seamArc m (-w₀) (L_m + w₀)) :
          φ u ∉ segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) := fun hwS ↦ by
        rw [← image_kleinVal_geodesicSegment] at hwS
        obtain ⟨q, hq, hqEq⟩ := hwS
        have hqz : q = h • geodesicLine m u := kleinHomeomorph.injective (Subtype.ext hqEq)
        have hseg_mhat : geodesicSegment (α t₁) (α t₂) ⊆ g₀ • seamArc m (-w₀) (L_m + w₀) :=
          geodesicSegment_subset_smul_seamArc ht1m ht2m
        exact Set.disjoint_left.mp (disjoint_smul_seam_pair hdom hhg) hu_m (hseg_mhat (hqz ▸ hq))
      exact ⟨hua_fr.resolve_right (hnot_seg u_a hua_mhat),
        hub_fr.resolve_right (hnot_seg u_b hub_mhat), hnot_eq⟩
  obtain ⟨⟨r_a, hra, hra_eq⟩, ⟨r_b, hrb, hrb_eq⟩, hnot_eq⟩ := hboth_on_arc
  have hr_ne : r_a ≠ r_b := fun hEq ↦ (hua_lt.trans hub_gt).ne
    (hφ_inj (hra_eq.symm.trans ((congrArg (kleinVal ∘ α) hEq).trans hrb_eq)))
  set s₁ := min r_a r_b; set s₂ := max r_a r_b
  have hs12 : s₁ < s₂ := lt_of_le_of_ne min_le_max fun hEq ↦ by
    rcases le_total r_a r_b with hle | hle
    · have : r_a = r_b := by
        simpa only [s₁, s₂, min_eq_left hle, max_eq_right hle] using hEq
      exact hr_ne this
    · have : r_b = r_a := by
        simpa only [s₁, s₂, min_eq_right hle, max_eq_left hle] using hEq
      exact hr_ne this.symm
  have hs_pair : ({kleinVal (α s₁), kleinVal (α s₂)} : Set ℂ) = {φ u_a, φ u_b} ∧
      openSegment ℝ (kleinVal (α s₁)) (kleinVal (α s₂)) = openSegment ℝ (φ u_a) (φ u_b) := by
    rcases le_total r_a r_b with hle | hle
    · simp only [s₁, s₂, min_eq_left hle, max_eq_right hle, hra_eq, hrb_eq, and_self]
    · simp only [s₁, s₂, min_eq_right hle, max_eq_left hle, hra_eq, hrb_eq,
        openSegment_symm, pair_comm, and_self]
  have hs1_m : α s₁ ∈ h • seamArc m (-w₀) (L_m + w₀) := by
    rcases le_total r_a r_b with hle | hle
    · have hEq : α s₁ = h • geodesicLine m u_a := kleinHomeomorph.injective <| Subtype.ext <| by
        change kleinVal (α s₁) = φ u_a
        simp only [s₁, min_eq_left hle, hra_eq]
      exact hEq.symm ▸ hua_mhat
    · have hEq : α s₁ = h • geodesicLine m u_b := kleinHomeomorph.injective <| Subtype.ext <| by
        change kleinVal (α s₁) = φ u_b
        simp only [s₁, min_eq_right hle, hrb_eq]
      exact hEq.symm ▸ hub_mhat
  have hs2_m : α s₂ ∈ h • seamArc m (-w₀) (L_m + w₀) := by
    rcases le_total r_a r_b with hle | hle
    · have hEq : α s₂ = h • geodesicLine m u_b := kleinHomeomorph.injective <| Subtype.ext <| by
        change kleinVal (α s₂) = φ u_b
        simp only [s₂, max_eq_right hle, hrb_eq]
      exact hEq.symm ▸ hub_mhat
    · have hEq : α s₂ = h • geodesicLine m u_a := kleinHomeomorph.injective <| Subtype.ext <| by
        change kleinVal (α s₂) = φ u_a
        simp only [s₂, max_eq_left hle, hra_eq]
      exact hEq.symm ▸ hua_mhat
  have hB₁ : IsSeamWeakBigon G m L_m w₀ η f h s₁ s₂ := by
    refine ⟨ht₁0.trans_le (le_min hra.1 hrb.1), hs12, (max_le hra.2 hrb.2).trans_lt ht₂1,
      hs1_m, hs2_m, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ hwS
    have hopen := mem_openSegment_of_ne_ends hwS (hα_inj.ne ht.1.ne') (hα_inj.ne ht.2.ne)
    have ht_Icc : t ∈ Icc t₁ t₂ :=
      ⟨(le_min hra.1 hrb.1).trans ht.1.le, ht.2.le.trans (max_le hra.2 hrb.2)⟩
    exact (hopen_seg (hs_pair.2 ▸ hopen)).2 (Or.inl ⟨t, ht_Icc, rfl⟩)
  have hJ₁ := (seamBigon_jordan_and_compact hdom.klein_interior_convex hdom.obstacle_smul_eq
    hdom.obstacle_escapes hdom.pos_length hdom.pos_margin hdom.margin_lt_width
    hdom.open_seam_subset_interior hdom.disjoint_obstacle_seam hf hB₁).1
  have hJ₁_sub : seamBigonBoundary m L_m η f s₁ s₂ ⊆ seamBigonDisk m L_m η f t₁ t₂ := by
    rintro w (⟨t, ht, rfl⟩ | hwS)
    · exact TauCeti.subset_filledHull (Or.inl ⟨t, ⟨(le_min hra.1 hrb.1).trans ht.1,
        ht.2.trans (max_le hra.2 hrb.2)⟩, rfl⟩)
    · rcases eq_or_ne w (kleinVal (α s₁)) with rfl | hne1
      · exact TauCeti.subset_filledHull (Or.inl ⟨s₁, ⟨le_min hra.1 hrb.1,
          min_le_max.trans (max_le hra.2 hrb.2)⟩, rfl⟩)
      · rcases eq_or_ne w (kleinVal (α s₂)) with rfl | hne2
        · exact TauCeti.subset_filledHull (Or.inl ⟨s₂, ⟨(le_min hra.1 hrb.1).trans min_le_max,
            max_le hra.2 hrb.2⟩, rfl⟩)
        · exact (hopen_seg (hs_pair.2 ▸ mem_openSegment_of_ne_ends hwS hne1 hne2)).1
  have hD₁_sub : seamBigonDisk m L_m η f s₁ s₂ ⊆ seamBigonDisk m L_m η f t₁ t₂ :=
    (TauCeti.filledHull_mono hJ₁_sub).trans (TauCeti.filledHull_filledHull _).le
  have hstrict : seamBigonDiskH m L_m η f s₁ s₂ ⊂ seamBigonDiskH m L_m η f t₁ t₂ := by
    refine ssubset_iff_subset_ne.mpr ⟨fun _ hw ↦ hD₁_sub hw, fun hEq ↦ ?_⟩
    have hnot_both : ¬ (s₁ = t₁ ∧ s₂ = t₂) := fun ⟨h1, h2⟩ ↦
      hnot_eq (hs_pair.1.symm.trans (by rw [h1, h2]))
    have hex_miss : ∃ t ∈ ({t₁, t₂} : Set I),
        kleinVal (α t) ∉ seamBigonBoundary m L_m η f s₁ s₂ := by
      by_cases h1 : s₁ = t₁
      · have h2 : s₂ < t₂ := lt_of_le_of_ne (max_le hra.2 hrb.2) fun heq ↦ hnot_both ⟨h1, heq⟩
        refine ⟨t₂, Or.inr rfl, fun hmem ↦ ?_⟩
        rcases hmem with ⟨t, ht, htEq⟩ | hwS
        · exact h2.not_ge ((hα_inj htEq).symm ▸ ht.2)
        · exact (hopen_seg (hs_pair.2 ▸ mem_openSegment_of_ne_ends hwS
            (hα_inj.ne (h1 ▸ ht12.ne')) (hα_inj.ne h2.ne'))).2
            (Or.inl ⟨t₂, right_mem_Icc.mpr ht12.le, rfl⟩)
      · have h1' : t₁ < s₁ := lt_of_le_of_ne (le_min hra.1 hrb.1) (Ne.symm h1)
        refine ⟨t₁, Or.inl rfl, fun hmem ↦ ?_⟩
        rcases hmem with ⟨t, ht, htEq⟩ | hwS
        · exact h1'.not_ge ((hα_inj htEq).symm ▸ ht.1)
        · exact (hopen_seg (hs_pair.2 ▸ mem_openSegment_of_ne_ends hwS
            (hα_inj.ne h1'.ne) (hα_inj.ne (h1'.trans hs12).ne))).2
            (Or.inl ⟨t₁, left_mem_Icc.mpr ht12.le, rfl⟩)
    obtain ⟨t, ht_end, ht_not⟩ := hex_miss
    have ht_J₀ : kleinVal (α t) ∈ seamBigonBoundary m L_m η f t₁ t₂ :=
      Or.inl ⟨t, ht_end.elim (fun h ↦ by rw [h]; exact left_mem_Icc.mpr ht12.le)
        (fun h ↦ by rw [h]; exact right_mem_Icc.mpr ht12.le), rfl⟩
    have hnotD₁ := not_mem_subDisk_of_mem_boundary_seam hJ₀ hJ₁ hD₁_sub ht_J₀ ht_not
    have ht_D₀ : α t ∈ seamBigonDiskH m L_m η f t₁ t₂ := TauCeti.subset_filledHull ht_J₀
    rw [← hEq] at ht_D₀
    exact hnotD₁ ht_D₀
  exact hmin h s₁ s₂ hB₁ 1 (by rwa [one_smul])

/-- If a weak seam bigon `(g₀, t₁, t₂)` avoids `G`-translates of `geodesicLine m` in its open
planar interior, then its open arc `α '' Ioo t₁ t₂` avoids every `G`-translate of `geodesicLine m`
and lies entirely in `{re > 0}` under `chordToVertical (g₀ * m) flip` for some `flip : Bool`. -/
theorem minimal_seamBigon_openArc_disjoint_geodesic_and_halfPlane
    {g₀ : G} {t₁ t₂ : I} (hB : IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂)
    (hno_int : ∀ (h : G) (z : ℍ), z ∈ h • Set.range (geodesicLine m) →
      kleinVal z ∉ seamBigonDisk m L_m η f t₁ t₂ \ seamBigonBoundary m L_m η f t₁ t₂) :
    (∀ (h : G) (t : I), t ∈ Ioo t₁ t₂ →
      f (seamParam m (-η) (L_m + η) t) ∉ h • Set.range (geodesicLine m)) ∧
    ∃ flip : Bool, ∀ t ∈ Ioo t₁ t₂,
      0 < (chordToVertical ((g₀ : PSL(2, ℝ)) * m) flip
        (kleinVal (f (seamParam m (-η) (L_m + η) t)))).re := by
  set α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  have hα_cont := continuous_kleinVal_seamArc m L_m η f
  have hα_inj := injective_kleinVal_seamArc m hdom.pos_length hdom.pos_margin f
  obtain ⟨hJ₀, -, -, -, -⟩ := seamBigon_jordan_and_compact hdom.klein_interior_convex
    hdom.obstacle_smul_eq hdom.obstacle_escapes hdom.pos_length hdom.pos_margin
    hdom.margin_lt_width hdom.open_seam_subset_interior hdom.disjoint_obstacle_seam hf hB
  obtain ⟨ht₁0, ht12, ht₂1⟩ := isSeamWeakBigon_ordered hB
  have hdisj := isSeamWeakBigon_disjoint_openArc_segment hB
  have hno_open : ∀ (h : G) (t : I), t ∈ Ioo t₁ t₂ → α t ∉ h • Set.range (geodesicLine m) := by
    intro h t ht htL
    have ht_Ioo : t ∈ Ioo (0 : I) 1 := ⟨ht₁0.trans ht.1, ht.2.trans ht₂1⟩
    have ht_mhat : α t ∈ h • seamArc m (-w₀) (L_m + w₀) :=
      mem_smul_mhat_of_mem_smul_geodesicLine hdom.domain_smul_eq
        hdom.axis_inter_interior_subset_seam
        (mem_interior_P_ext_of_seamParam hdom.pos_length hdom.pos_margin hdom.margin_lt_width
          hdom.open_seam_subset_interior hf t) htL
    obtain ⟨r_l, hr_l, u, v, -, -, hcru, hcrv, hloc⟩ :=
      isTransverseSeamMap_local_segment hf t ht_Ioo h ht_mhat
    have hcl_out : IsClosed (segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) ∪
        (kleinVal ∘ α) '' (Icc (0 : I) t₁ ∪ Icc t₂ 1)) :=
      (TauCeti.range_segmentPath _ _ ▸
        isCompact_range (TauCeti.complexSegmentPath _ _).continuous).isClosed.union
        (((isCompact_Icc.union isCompact_Icc).image hα_cont).isClosed)
    have hnot_out : kleinVal (α t) ∉ segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) ∪
        (kleinVal ∘ α) '' (Icc (0 : I) t₁ ∪ Icc t₂ 1) := by
      rintro (hS | ⟨s, hs, hsEq⟩)
      · exact Set.disjoint_left.mp hdisj ⟨t, ht, rfl⟩ hS
      · have hst := hα_inj hsEq; subst hst
        rcases hs with h1 | h2
        · exact ht.1.not_ge h1.2
        · exact ht.2.not_ge h2.1
    obtain ⟨r_o, hr_o, hball_o⟩ := Metric.isOpen_iff.mp hcl_out.isOpen_compl _ hnot_out
    set r := min r_l r_o
    have hr : 0 < r := lt_min hr_l hr_o
    have hloc_J : ball (kleinVal (α t)) r ∩ seamBigonBoundary m L_m η f t₁ t₂ =
        ball (kleinVal (α t)) r ∩ segment ℝ u v := by
      ext w; simp only [mem_inter_iff]; constructor
      · rintro ⟨hwB, hwJ⟩
        rcases hwJ with ⟨s, -, rfl⟩ | hwS
        · exact ⟨hwB, ((Set.ext_iff.mp hloc (kleinVal (α s))).mp
            ⟨ball_subset_ball (min_le_left _ _) hwB, ⟨s, rfl⟩⟩).2⟩
        · exact (hball_o (ball_subset_ball (min_le_right _ _) hwB) (Or.inl hwS)).elim
      · rintro ⟨hwB, hwS⟩
        obtain ⟨s, rfl⟩ := ((Set.ext_iff.mp hloc w).mpr
          ⟨ball_subset_ball (min_le_left _ _) hwB, hwS⟩).2
        have hs_Icc : s ∈ Icc t₁ t₂ := by
          have hno := hball_o (ball_subset_ball (min_le_right _ _) hwB)
          exact ⟨not_lt.mp fun hlt ↦ hno (Or.inr ⟨s, Or.inl ⟨s.2.1, hlt.le⟩, rfl⟩),
            not_lt.mp fun hgt ↦ hno (Or.inr ⟨s, Or.inr ⟨hgt.le, s.2.2⟩, rfl⟩)⟩
        exact ⟨hwB, Or.inl ⟨s, hs_Icc, rfl⟩⟩
    set kh : PSL(2, ℝ) := (h : PSL(2, ℝ)) * m
    have htL' : α t ∈ Set.range (geodesicLine kh) := by
      change α t ∈ (h : PSL(2, ℝ)) • Set.range (geodesicLine m) at htL
      rwa [smul_geodesicLine_range] at htL
    have hp_open_uv : kleinVal (α t) ∈ openSegment ℝ u v :=
      mem_openSegment_of_cross2_opp (g := kh)
        (((Set.ext_iff.mp hloc (kleinVal (α t))).mp ⟨mem_ball_self hr_l, ⟨t, rfl⟩⟩).2)
        (by simpa only [chordStart_def, chordEnd_def] using
          (mem_range_geodesicLine_iff_cross2_kleinVal kh _).mp htL')
        (by simpa only [chordStart_def, chordEnd_def] using hcru)
        (by simpa only [chordStart_def, chordEnd_def] using hcrv)
    have hp_open_L : kleinVal (α t) ∈ openSegment ℝ (chordStart kh) (chordEnd kh) :=
      (image_kleinHomeomorph_range_geodesicLine kh) ▸ ⟨α t, htL', rfl⟩
    have hcr_ne : TauCeti.cross2 (v - u) (chordEnd kh - chordStart kh) ≠ 0 := by
      simpa only [chordStart_def, chordEnd_def] using cross2_nonzero_of_local_segment (g := kh)
        (by simpa only [chordStart_def, chordEnd_def] using hcru)
        (by simpa only [chordStart_def, chordEnd_def] using hcrv)
    obtain ⟨w, hwL, hwInt⟩ :=
      exists_mem_filledHull_sdiff_of_transverse_segment hJ₀ hr hloc_J hp_open_uv hp_open_L hcr_ne
    have hzw : w ∈ kleinVal '' (h • Set.range (geodesicLine m)) := by
      change w ∈ kleinVal '' ((h : PSL(2, ℝ)) • Set.range (geodesicLine m))
      rw [smul_geodesicLine_range]; exact (image_kleinHomeomorph_range_geodesicLine kh).symm ▸ hwL
    obtain ⟨z, hzL, rfl⟩ := hzw
    exact hno_int h z hzL hwInt
  refine ⟨hno_open, ?_⟩
  set k₀ : PSL(2, ℝ) := (g₀ : PSL(2, ℝ)) * m
  let sfn : I → ℝ := fun t ↦ (chordToVertical k₀ false (kleinVal (α t))).re
  have hsfn_cont : Continuous sfn :=
    Complex.continuous_re.comp ((chordToVertical k₀ false).continuous.comp hα_cont)
  have hsfn_nz : ∀ t ∈ Ioo t₁ t₂, sfn t ≠ 0 := fun t ht h0 ↦ by
    dsimp only [sfn] at h0
    rw [chordToVertical_re] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
    have hhd : ‖chordEnd k₀ - chordStart k₀‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd k₀).symm))
    exact hno_open g₀ t ht (by
      change α t ∈ (g₀ : PSL(2, ℝ)) • Set.range (geodesicLine m)
      rw [smul_geodesicLine_range]
      exact (mem_range_geodesicLine_iff_cross2_kleinVal k₀ (α t)).mpr
        ((mul_eq_zero.mp h0).resolve_left hhd))
  let t_m : I := ⟨((t₁ : ℝ) + (t₂ : ℝ)) / 2,
    ⟨by linarith [t₁.2.1, t₂.2.1], by linarith [t₁.2.2, t₂.2.2]⟩⟩
  have htm : t_m ∈ Ioo t₁ t₂ :=
    ⟨Subtype.mk_lt_mk.mpr (by linarith [show (t₁ : ℝ) < t₂ from ht12]),
     Subtype.mk_lt_mk.mpr (by linarith [show (t₁ : ℝ) < t₂ from ht12])⟩
  have hno_opp (p q : I) (hp : p ∈ Ioo t₁ t₂) (hq : q ∈ Ioo t₁ t₂)
      (hp_neg : sfn p < 0) (hq_pos : 0 < sfn q) : False := by
    let g : ℝ → ℝ := fun r ↦ sfn (clampUnit r)
    have hg_cont : Continuous g := hsfn_cont.comp continuous_clampUnit
    rcases le_total (p : ℝ) (q : ℝ) with hle | hle
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hle hg_cont.continuousOn
        ⟨by simpa only [g, clampUnit_coe] using hp_neg.le,
         by simpa only [g, clampUnit_coe] using hq_pos.le⟩
      have hrI : r ∈ I := ⟨p.2.1.trans hr.1, hr.2.trans q.2.2⟩
      exact hsfn_nz ⟨r, hrI⟩ ⟨hp.1.trans_le hr.1, hr.2.trans_lt hq.2⟩ (by
        simpa only [g, show clampUnit r = ⟨r, hrI⟩ from Subtype.ext (clampUnit_of_mem hrI)]
          using hr0)
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hle hg_cont.continuousOn
        ⟨by simpa only [g, clampUnit_coe] using hp_neg.le,
         by simpa only [g, clampUnit_coe] using hq_pos.le⟩
      have hrI : r ∈ I := ⟨q.2.1.trans hr.1, hr.2.trans p.2.2⟩
      exact hsfn_nz ⟨r, hrI⟩ ⟨hq.1.trans_le hr.1, hr.2.trans_lt hp.2⟩ (by
        simpa only [g, show clampUnit r = ⟨r, hrI⟩ from Subtype.ext (clampUnit_of_mem hrI)]
          using hr0)
  rcases lt_or_gt_of_ne (hsfn_nz t_m htm) with hneg | hpos
  · refine ⟨true, fun t ht ↦ ?_⟩
    have ht_neg : sfn t < 0 := lt_of_le_of_ne (le_of_not_gt fun hpos' ↦
      hno_opp t_m t htm ht hneg hpos') (hsfn_nz t ht)
    have hflip : (chordToVertical k₀ true (kleinVal (α t))).re = -sfn t := by
      simp only [sfn, chordToVertical_re, ↓reduceIte, Bool.false_eq_true, neg_mul]
    linarith
  · refine ⟨false, fun t ht ↦ ?_⟩
    exact lt_of_le_of_ne (le_of_not_gt fun hneg' ↦ hno_opp t t_m ht htm hneg' hpos)
      (hsfn_nz t ht).symm

/-- For a `≺`-minimal weak seam bigon `(g₀, t₁, t₂)`, no `G`-translate of the image seam curve
meets the open planar interior `seamBigonDisk \ seamBigonBoundary`. -/
theorem minimal_seamBigon_disjoint_curve_interior
    {g₀ : G} {t₁ t₂ : I} (hB : IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂)
    (hmin : ∀ (g' : G) (s₁ s₂ : I), IsSeamWeakBigon G m L_m w₀ η f g' s₁ s₂ →
      ∀ h : G, ¬ (h • seamBigonDiskH m L_m η f s₁ s₂ ⊂ seamBigonDiskH m L_m η f t₁ t₂))
    (hno_line_int : ∀ (h : G) (z : ℍ), z ∈ h • Set.range (geodesicLine m) →
      kleinVal z ∉ seamBigonDisk m L_m η f t₁ t₂ \ seamBigonBoundary m L_m η f t₁ t₂)
    (hno_line_open : ∀ (h : G) (t : I), t ∈ Ioo t₁ t₂ →
      f (seamParam m (-η) (L_m + η) t) ∉ h • Set.range (geodesicLine m)) :
    ∀ (h : G) (t : I),
      kleinVal (h • f (seamParam m (-η) (L_m + η) t)) ∉
        seamBigonDisk m L_m η f t₁ t₂ \ seamBigonBoundary m L_m η f t₁ t₂ := by
  intro h t₀ ht₀_int
  set α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  have hf_eq := isTransverseSeamMap_equivariant hf
  have hf_stubs := isTransverseSeamMap_fixes_stubs hf
  have hα_inj := injective_kleinVal_seamArc m hdom.pos_length hdom.pos_margin f
  obtain ⟨hJ₀, -, -, -, -⟩ := seamBigon_jordan_and_compact hdom.klein_interior_convex
    hdom.obstacle_smul_eq hdom.obstacle_escapes hdom.pos_length hdom.pos_margin
    hdom.margin_lt_width hdom.open_seam_subset_interior hdom.disjoint_obstacle_seam hf hB
  obtain ⟨ht₁0, ht12, ht₂1⟩ := isSeamWeakBigon_ordered hB
  obtain ⟨ht1m, ht2m⟩ := isSeamWeakBigon_endpoints_mem hB
  have hdisj := isSeamWeakBigon_disjoint_openArc_segment hB
  have hα0_eq : α 0 = geodesicLine m (-η) := by
    simp only [α, seamParam_def, Set.Icc.coe_zero, zero_mul, add_zero]
    exact hf_stubs (-η) (Or.inl ⟨by linarith [hdom.margin_lt_width], le_rfl⟩)
  have hα1_eq : α 1 = geodesicLine m (L_m + η) := by
    simp only [α, seamParam_def, Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact hf_stubs (L_m + η) (Or.inr ⟨le_rfl, by linarith [hdom.margin_lt_width]⟩)
  have hend_not_D₀ : ∀ e ∈ ({0, 1} : Set I),
      kleinVal (h • α e) ∉ seamBigonDisk m L_m η f t₁ t₂ := by
    intro e he hmem
    have hL_e : h • α e ∈ h • Set.range (geodesicLine m) := by
      rcases he with rfl | rfl
      · exact ⟨geodesicLine m (-η), ⟨-η, rfl⟩, by rw [hα0_eq]⟩
      · exact ⟨geodesicLine m (L_m + η), ⟨L_m + η, rfl⟩, by rw [hα1_eq]⟩
    have hJmem : kleinVal (h • α e) ∈ seamBigonBoundary m L_m η f t₁ t₂ :=
      by_contra fun hnJ ↦ hno_line_int h (h • α e) hL_e ⟨hmem, hnJ⟩
    have hm_e : h • α e ∈ h • seamArc m (-w₀) (L_m + w₀) := by
      rcases he with rfl | rfl
      · exact ⟨geodesicLine m (-η), seamArc_def m (-w₀) (L_m + w₀) ▸
          ⟨-η, ⟨by linarith [hdom.margin_lt_width],
            by linarith [hdom.pos_length, hdom.pos_margin, hdom.margin_lt_width]⟩, rfl⟩,
          by rw [hα0_eq]⟩
      · exact ⟨geodesicLine m (L_m + η), seamArc_def m (-w₀) (L_m + w₀) ▸
          ⟨L_m + η, ⟨by linarith [hdom.pos_length, hdom.pos_margin, hdom.margin_lt_width],
            by linarith [hdom.margin_lt_width]⟩, rfl⟩, by rw [hα1_eq]⟩
    have hbad_open (z : ℍ) (hz : z ∈ g₀ • (geodesicLine m '' Ioo (-η) (L_m + η)))
        (hEq : z = h • α e) : False := by
      obtain ⟨_, ⟨v, hv, rfl⟩, hvEq⟩ := hz; dsimp only at hvEq
      by_cases hhg : h = g₀
      · subst hhg
        have h1 : geodesicLine m v = α e := MulAction.injective h (hvEq.trans hEq)
        rcases he with rfl | rfl
        · rw [hα0_eq] at h1; linarith [geodesicLine_injective m h1, hv.1]
        · rw [hα1_eq] at h1; linarith [geodesicLine_injective m h1, hv.2]
      · have hmg₀ : h • α e ∈ g₀ • seamArc m (-w₀) (L_m + w₀) :=
          ⟨geodesicLine m v, seamArc_def m (-w₀) (L_m + w₀) ▸
            ⟨v, ⟨by linarith [hv.1, hdom.margin_lt_width],
              by linarith [hv.2, hdom.margin_lt_width]⟩, rfl⟩, hvEq.trans hEq⟩
        exact Set.disjoint_left.mp (disjoint_smul_seam_pair hdom hhg) hm_e hmg₀
    rcases hJmem with ⟨t, ht, htEq⟩ | hwS
    · have hteq : α t = h • α e := kleinHomeomorph.injective (Subtype.ext htEq)
      rcases eq_or_lt_of_le ht.1 with h1 | hlt1
      · exact hbad_open (α t₁) (crossing_mem_open_mid hdom.pos_length hdom.pos_margin
          hdom.margin_lt_width hdom.disjoint_smul_seam hf ⟨ht₁0, ht12.trans ht₂1⟩ ht1m)
          (h1 ▸ hteq)
      · rcases eq_or_lt_of_le ht.2 with h2 | hlt2
        · exact hbad_open (α t₂) (crossing_mem_open_mid hdom.pos_length hdom.pos_margin
            hdom.margin_lt_width hdom.disjoint_smul_seam hf ⟨ht₁0.trans ht12, ht₂1⟩ ht2m)
            (h2.symm ▸ hteq)
        · exact hno_line_open h t ⟨hlt1, hlt2⟩
            (by change α t ∈ h • Set.range (geodesicLine m); rwa [hteq])
    · rw [← image_kleinVal_geodesicSegment] at hwS
      obtain ⟨q, hq, hqEq⟩ := hwS
      obtain ⟨_, ⟨v₁, hv₁, rfl⟩, hv₁Eq⟩ := crossing_mem_open_mid hdom.pos_length
        hdom.pos_margin hdom.margin_lt_width hdom.disjoint_smul_seam hf
        ⟨ht₁0, ht12.trans ht₂1⟩ ht1m
      obtain ⟨_, ⟨v₂, hv₂, rfl⟩, hv₂Eq⟩ := crossing_mem_open_mid hdom.pos_length
        hdom.pos_margin hdom.margin_lt_width hdom.disjoint_smul_seam hf
        ⟨ht₁0.trans ht12, ht₂1⟩ ht2m
      dsimp only at hv₁Eq hv₂Eq
      have hseg_sub : geodesicSegment (α t₁) (α t₂) ⊆
          g₀ • (geodesicLine m '' Ioo (-η) (L_m + η)) := by
        change geodesicSegment (f (seamParam m (-η) (L_m + η) t₁))
          (f (seamParam m (-η) (L_m + η) t₂)) ⊆ _
        rw [← hv₁Eq, ← hv₂Eq]
        change geodesicSegment ((g₀ : PSL(2, ℝ)) • _) ((g₀ : PSL(2, ℝ)) • _) ⊆ (g₀ : PSL(2, ℝ)) • _
        rw [← smul_geodesicSegment]
        refine smul_set_mono ?_
        rcases le_total v₁ v₂ with hle | hle
        · rw [← seamArc_eq_geodesicSegment m hle, seamArc_def]
          exact Set.image_mono (Icc_subset_Ioo hv₁.1 hv₂.2)
        · rw [geodesicSegment_comm, ← seamArc_eq_geodesicSegment m hle, seamArc_def]
          exact Set.image_mono (Icc_subset_Ioo hv₂.1 hv₁.2)
      exact hbad_open q (hseg_sub hq) (kleinHomeomorph.injective (Subtype.ext hqEq))
  have ht₀_0 : (0 : ℝ) < t₀ := lt_of_le_of_ne t₀.2.1 fun h0 ↦
    hend_not_D₀ 0 (Or.inl rfl) ((show t₀ = 0 from Subtype.ext h0.symm) ▸ ht₀_int.1)
  have ht₀_1 : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.2.2 fun h1 ↦
    hend_not_D₀ 1 (Or.inr rfl) ((show t₀ = 1 from Subtype.ext h1) ▸ ht₀_int.1)
  let ψ : ℝ → ℂ := fun s ↦ kleinVal (h • α (clampUnit s))
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp
    (kleinHomeomorph.continuous.comp ((continuous_const_smul h).comp
      ((f.continuous.comp (continuous_seamParam m (-η) (L_m + η))).comp continuous_clampUnit)))
  have hψ_coe (s : I) : ψ (s : ℝ) = kleinVal (h • α s) := by
    simp only [ψ, clampUnit_coe]
  obtain ⟨s_a, s_b, hsa_0, hsa_lt, hsb_gt, hsb_1, hopen_in, hsa_fr, hsb_fr⟩ :=
    exists_exit_interval hψ_cont hJ₀.isClosed.isOpen_filledHull_sdiff ht₀_0 ht₀_1
      (by rw [hψ_coe t₀]; exact ht₀_int)
      (fun hmem ↦ hend_not_D₀ 0 (Or.inl rfl)
        (by rw [← Set.Icc.coe_zero, hψ_coe 0] at hmem; exact hmem.1))
      (fun hmem ↦ hend_not_D₀ 1 (Or.inr rfl)
        (by rw [← Set.Icc.coe_one, hψ_coe 1] at hmem; exact hmem.1))
  rw [hJ₀.frontier_filledHull_sdiff] at hsa_fr hsb_fr
  let s₁ : I := ⟨s_a, ⟨hsa_0, (hsa_lt.trans hsb_gt).le.trans hsb_1⟩⟩
  let s₂ : I := ⟨s_b, ⟨hsa_0.trans (hsa_lt.trans hsb_gt).le, hsb_1⟩⟩
  have hca : clampUnit s_a = s₁ := Subtype.ext (clampUnit_of_mem s₁.2)
  have hcb : clampUnit s_b = s₂ := Subtype.ext (clampUnit_of_mem s₂.2)
  have hs₁_fr : kleinVal (h • α s₁) ∈ seamBigonBoundary m L_m η f t₁ t₂ := by
    simpa only [ψ, hca] using hsa_fr
  have hs₂_fr : kleinVal (h • α s₂) ∈ seamBigonBoundary m L_m η f t₁ t₂ := by
    simpa only [ψ, hcb] using hsb_fr
  have hs₁_0 : (0 : I) < s₁ := lt_of_le_of_ne s₁.2.1 fun h0 ↦
    hend_not_D₀ 0 (Or.inl rfl) (TauCeti.subset_filledHull (h0 ▸ hs₁_fr))
  have hs₂_1 : s₂ < 1 := lt_of_le_of_ne s₂.2.2 fun h1 ↦
    hend_not_D₀ 1 (Or.inr rfl) (TauCeti.subset_filledHull (h1 ▸ hs₂_fr))
  have hs12 : s₁ < s₂ := hsa_lt.trans hsb_gt
  have hopen_s : ∀ s ∈ Ioo s₁ s₂,
      kleinVal (h • α s) ∈ seamBigonDisk m L_m η f t₁ t₂ \ seamBigonBoundary m L_m η f t₁ t₂ :=
    fun s hs ↦ by rw [← hψ_coe s]; exact hopen_in (s : ℝ) ⟨hs.1, hs.2⟩
  have hdisj_arc : h ≠ 1 → Disjoint (h • Set.range α) (Set.range α) := fun hh1 ↦ by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ ⟨v, hvEq⟩
    have h1 : f (h • seamParam m (-η) (L_m + η) u) = f (seamParam m (-η) (L_m + η) v) := by
      rw [hf_eq]; exact hvEq.symm
    have hL := hdom.pos_length; have hη := hdom.pos_margin; have hηw := hdom.margin_lt_width
    have hu : seamParam m (-η) (L_m + η) u ∈ seamArc m (-w₀) (L_m + w₀) := by
      rw [seamParam_def, seamArc_def]
      exact ⟨_, ⟨by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1, u.2.2]⟩, rfl⟩
    have hv : seamParam m (-η) (L_m + η) v ∈ seamArc m (-w₀) (L_m + w₀) := by
      rw [seamParam_def, seamArc_def]
      exact ⟨_, ⟨by nlinarith [v.2.1, v.2.2], by nlinarith [v.2.1, v.2.2]⟩, rfl⟩
    exact Set.disjoint_left.mp (hdom.disjoint_smul_seam h hh1) ⟨_, hu, f.injective h1⟩ hv
  have hs1_seg : kleinVal (h • α s₁) ∈ segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) := by
    rcases hs₁_fr with ⟨r, hr, hrEq⟩ | hwS
    · by_cases hh1 : h = 1
      · subst hh1; rw [one_smul] at hrEq ⊢
        have hrs : r = s₁ := hα_inj hrEq; subst hrs
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact right_mem_segment ℝ _ _
        · let sm : I := ⟨((s₁ : ℝ) + min (t₂ : ℝ) (s₂ : ℝ)) / 2,
            ⟨by linarith [s₁.2.1, le_min t₂.2.1 s₂.2.1],
             by linarith [s₁.2.2, (min_le_left (t₂ : ℝ) s₂).trans t₂.2.2]⟩⟩
          have hsm_Ioo : sm ∈ Ioo s₁ s₂ :=
            ⟨Subtype.mk_lt_mk.mpr (by
               linarith [lt_min (show (s₁ : ℝ) < t₂ from hlt) (show (s₁ : ℝ) < s₂ from hs12)]),
             Subtype.mk_lt_mk.mpr (by
               linarith [min_le_right (t₂ : ℝ) s₂, show (s₁ : ℝ) < s₂ from hs12])⟩
          have hsm_Icc : sm ∈ Icc t₁ t₂ :=
            ⟨hr.1.trans hsm_Ioo.1.le,
             Subtype.mk_le_mk.mpr (by
               linarith [min_le_left (t₂ : ℝ) s₂, show (s₁ : ℝ) < t₂ from hlt])⟩
          have hsm_not := (hopen_s sm hsm_Ioo).2
          rw [one_smul] at hsm_not
          exact (hsm_not (Or.inl ⟨sm, hsm_Icc, rfl⟩)).elim
      · exact (Set.disjoint_left.mp (hdisj_arc hh1) ⟨α s₁, ⟨s₁, rfl⟩, rfl⟩
          ⟨r, kleinHomeomorph.injective (Subtype.ext hrEq)⟩).elim
    · exact hwS
  have hs2_seg : kleinVal (h • α s₂) ∈ segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) := by
    rcases hs₂_fr with ⟨r, hr, hrEq⟩ | hwS
    · by_cases hh1 : h = 1
      · subst hh1; rw [one_smul] at hrEq ⊢
        have hrs : r = s₂ := hα_inj hrEq; subst hrs
        rcases eq_or_lt_of_le hr.1 with rfl | hgt
        · exact left_mem_segment ℝ _ _
        · let sm : I := ⟨(max (t₁ : ℝ) (s₁ : ℝ) + (s₂ : ℝ)) / 2,
            ⟨by linarith [(le_max_left (t₁ : ℝ) s₁).trans' t₁.2.1, s₂.2.1],
             by linarith [max_le t₁.2.2 s₁.2.2, s₂.2.2]⟩⟩
          have hsm_Ioo : sm ∈ Ioo s₁ s₂ :=
            ⟨Subtype.mk_lt_mk.mpr (by
               linarith [le_max_right (t₁ : ℝ) s₁, show (s₁ : ℝ) < s₂ from hs12]),
             Subtype.mk_lt_mk.mpr (by
               linarith [max_lt (show (t₁ : ℝ) < s₂ from hgt) (show (s₁ : ℝ) < s₂ from hs12)])⟩
          have hsm_Icc : sm ∈ Icc t₁ t₂ :=
            ⟨Subtype.mk_le_mk.mpr (by
               linarith [le_max_left (t₁ : ℝ) s₁, show (t₁ : ℝ) < s₂ from hgt]),
             hsm_Ioo.2.le.trans hr.2⟩
          have hsm_not := (hopen_s sm hsm_Ioo).2
          rw [one_smul] at hsm_not
          exact (hsm_not (Or.inl ⟨sm, hsm_Icc, rfl⟩)).elim
      · exact (Set.disjoint_left.mp (hdisj_arc hh1) ⟨α s₂, ⟨s₂, rfl⟩, rfl⟩
          ⟨r, kleinHomeomorph.injective (Subtype.ext hrEq)⟩).elim
    · exact hwS
  have hseg_mhat : geodesicSegment (α t₁) (α t₂) ⊆ g₀ • seamArc m (-w₀) (L_m + w₀) :=
    geodesicSegment_subset_smul_seamArc ht1m ht2m
  have hmem_inv (s : I) (hsS : kleinVal (h • α s) ∈ segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂))) :
      α s ∈ (h⁻¹ * g₀) • seamArc m (-w₀) (L_m + w₀) := by
    rw [← image_kleinVal_geodesicSegment] at hsS
    obtain ⟨q, hq, hqEq⟩ := hsS
    obtain ⟨w, hw, hwEq⟩ := hseg_mhat ((kleinHomeomorph.injective (Subtype.ext hqEq)) ▸ hq)
    dsimp only at hwEq
    exact ⟨w, hw, by dsimp only; rw [mul_smul, hwEq, inv_smul_smul]⟩
  have hB₁ : IsSeamWeakBigon G m L_m w₀ η f (h⁻¹ * g₀) s₁ s₂ := by
    refine ⟨hs₁_0, hs12, hs₂_1, hmem_inv s₁ hs1_seg, hmem_inv s₂ hs2_seg, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨s, hs, rfl⟩ hwS
    rw [← image_kleinVal_geodesicSegment] at hwS
    obtain ⟨q, hq, hqEq⟩ := hwS
    have hhq : h • α s ∈ geodesicSegment (h • α s₁) (h • α s₂) := by
      have hqs : q = α s := kleinHomeomorph.injective (Subtype.ext hqEq)
      change (h : PSL(2, ℝ)) • α s ∈
        geodesicSegment ((h : PSL(2, ℝ)) • α s₁) ((h : PSL(2, ℝ)) • α s₂)
      rw [← smul_geodesicSegment]
      exact ⟨α s, by rwa [← hqs], rfl⟩
    have hkhq : kleinVal (h • α s) ∈ segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) :=
      (convex_segment _ _).segment_subset hs1_seg hs2_seg
        ((image_kleinVal_geodesicSegment _ _) ▸ ⟨h • α s, hhq, rfl⟩)
    exact (hopen_s s hs).2 (Or.inr hkhq)
  obtain ⟨hJ₁, hD₁_ball, -, -, -⟩ := seamBigon_jordan_and_compact hdom.klein_interior_convex
    hdom.obstacle_smul_eq hdom.obstacle_escapes hdom.pos_length hdom.pos_margin
    hdom.margin_lt_width hdom.open_seam_subset_interior hdom.disjoint_obstacle_seam hf hB₁
  have hJ₁_ball : seamBigonBoundary m L_m η f s₁ s₂ ⊆ ball (0 : ℂ) 1 :=
    TauCeti.subset_filledHull.trans hD₁_ball
  obtain ⟨hJ₁', hD₁'_iff, -⟩ := klein_smul_filledHull (h : PSL(2, ℝ)) hJ₁ hJ₁_ball
  set J₁' : Set ℂ := (fun z : ℍ ↦ kleinVal ((h : PSL(2, ℝ)) • z)) ''
    (kleinHomeomorph.symm '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹'
      seamBigonBoundary m L_m η f s₁ s₂))
  have hJ₁'_eq : J₁' = ((fun s : I ↦ kleinVal (h • α s)) '' Icc s₁ s₂) ∪
      segment ℝ (kleinVal (h • α s₁)) (kleinVal (h • α s₂)) := by
    ext w; simp only [J₁', mem_image, mem_preimage, mem_union]; constructor
    · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
      have huz : kleinVal (kleinHomeomorph.symm u) = (u : ℂ) := by
        simp only [kleinVal_def, Homeomorph.apply_symm_apply]
      rcases hu with ⟨s, hs, hsEq⟩ | huS
      · have hzs : kleinHomeomorph.symm u = α s :=
          kleinHomeomorph.injective (Subtype.ext (huz.trans hsEq.symm))
        exact Or.inl ⟨s, hs, by rw [hzs]; rfl⟩
      · rw [← image_kleinVal_geodesicSegment] at huS
        obtain ⟨q, hq, hqEq⟩ := huS
        have hqz : kleinHomeomorph.symm u = q :=
          kleinHomeomorph.injective (Subtype.ext (huz.trans hqEq.symm))
        refine Or.inr ((image_kleinVal_geodesicSegment (h • α s₁) (h • α s₂)) ▸ ?_)
        refine ⟨(h : PSL(2, ℝ)) • q, ?_, by rw [hqz]⟩
        change (h : PSL(2, ℝ)) • q ∈
          geodesicSegment ((h : PSL(2, ℝ)) • α s₁) ((h : PSL(2, ℝ)) • α s₂)
        rw [← smul_geodesicSegment]; exact ⟨q, hq, rfl⟩
    · rintro (⟨s, hs, rfl⟩ | hwS)
      · exact ⟨α s, ⟨kleinHomeomorph (α s), Or.inl ⟨s, hs, rfl⟩,
          kleinHomeomorph.symm_apply_apply _⟩, rfl⟩
      · rw [← image_kleinVal_geodesicSegment] at hwS
        obtain ⟨_, hq_smul, rfl⟩ := hwS
        change _ ∈ geodesicSegment ((h : PSL(2, ℝ)) • α s₁) ((h : PSL(2, ℝ)) • α s₂) at hq_smul
        rw [← smul_geodesicSegment] at hq_smul
        obtain ⟨q, hq, rfl⟩ := hq_smul
        exact ⟨q, ⟨kleinHomeomorph q, Or.inr ((image_kleinVal_geodesicSegment _ _) ▸
          ⟨q, hq, rfl⟩), kleinHomeomorph.symm_apply_apply _⟩, rfl⟩
  have hJ₁'_sub : J₁' ⊆ seamBigonDisk m L_m η f t₁ t₂ := by
    rw [hJ₁'_eq]; rintro w (⟨s, hs, rfl⟩ | hwS)
    · rcases eq_or_lt_of_le hs.1 with rfl | hlt1
      · exact TauCeti.subset_filledHull (Or.inr hs1_seg)
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt2
        · exact TauCeti.subset_filledHull (Or.inr hs2_seg)
        · exact (hopen_s s ⟨hlt1, hlt2⟩).1
    · exact TauCeti.subset_filledHull
        (Or.inr ((convex_segment _ _).segment_subset hs1_seg hs2_seg hwS))
  have hD₁'_sub : TauCeti.filledHull J₁' ⊆ seamBigonDisk m L_m η f t₁ t₂ :=
    (TauCeti.filledHull_mono hJ₁'_sub).trans (TauCeti.filledHull_filledHull _).le
  have hH_sub : h • seamBigonDiskH m L_m η f s₁ s₂ ⊆ seamBigonDiskH m L_m η f t₁ t₂ := by
    rintro _ ⟨z, hz, rfl⟩; exact hD₁'_sub ((hD₁'_iff z).mp hz)
  let t_m : I := ⟨((t₁ : ℝ) + (t₂ : ℝ)) / 2,
    ⟨by linarith [t₁.2.1, t₂.2.1], by linarith [t₁.2.2, t₂.2.2]⟩⟩
  have htm : t_m ∈ Ioo t₁ t₂ :=
    ⟨Subtype.mk_lt_mk.mpr (by linarith [show (t₁ : ℝ) < t₂ from ht12]),
     Subtype.mk_lt_mk.mpr (by linarith [show (t₁ : ℝ) < t₂ from ht12])⟩
  have htm_not_J₁' : kleinVal (α t_m) ∉ J₁' := by
    rw [hJ₁'_eq]; rintro (⟨s, hs, hsEq⟩ | hwS)
    · by_cases hh1 : h = 1
      · subst hh1; dsimp only at hsEq; rw [one_smul] at hsEq
        have hst : s = t_m := hα_inj hsEq; subst hst
        rcases eq_or_lt_of_le hs.1 with hEq | hlt1
        · exact Set.disjoint_left.mp hdisj ⟨t_m, htm, rfl⟩
            (by rw [← hEq]; simpa only [one_smul] using hs1_seg)
        · rcases eq_or_lt_of_le hs.2 with hEq | hlt2
          · exact Set.disjoint_left.mp hdisj ⟨t_m, htm, rfl⟩
              (by rw [hEq]; simpa only [one_smul] using hs2_seg)
          · have htm_not := (hopen_s t_m ⟨hlt1, hlt2⟩).2; rw [one_smul] at htm_not
            exact htm_not (Or.inl ⟨t_m, ⟨htm.1.le, htm.2.le⟩, rfl⟩)
      · exact Set.disjoint_left.mp (hdisj_arc hh1) ⟨α s, ⟨s, rfl⟩, rfl⟩
          ⟨t_m, kleinHomeomorph.injective (Subtype.ext hsEq.symm)⟩
    · exact Set.disjoint_left.mp hdisj ⟨t_m, htm, rfl⟩
        ((convex_segment _ _).segment_subset hs1_seg hs2_seg hwS)
  have htm_not_D₁' := not_mem_subDisk_of_mem_boundary_seam hJ₀ hJ₁' hD₁'_sub
    (Or.inl ⟨t_m, ⟨htm.1.le, htm.2.le⟩, rfl⟩) htm_not_J₁'
  have hstrict : h • seamBigonDiskH m L_m η f s₁ s₂ ⊂ seamBigonDiskH m L_m η f t₁ t₂ := by
    refine ssubset_iff_subset_ne.mpr ⟨hH_sub, fun hEq ↦ ?_⟩
    have hmem : α t_m ∈ h • seamBigonDiskH m L_m η f s₁ s₂ :=
      hEq ▸ TauCeti.subset_filledHull (Or.inl ⟨t_m, ⟨htm.1.le, htm.2.le⟩, rfl⟩)
    obtain ⟨z, hz, hzEq⟩ := hmem; dsimp only at hzEq
    have h1 : kleinVal (h • z) ∈ TauCeti.filledHull J₁' := (hD₁'_iff z).mp hz
    rw [hzEq] at h1; exact htm_not_D₁' h1
  exact hmin (h⁻¹ * g₀) s₁ s₂ hB₁ h hstrict

/-- **Minimal Weak Seam Bigon Upgrade**: every `≺`-minimal weak seam bigon `(g₀, t₁, t₂)` admits
an orientation flag `flip : Bool` satisfying all nine properties of `IsInnermostSeamBigon`. -/
theorem isInnermostSeamBigon_of_minimal
    {g₀ : G} {t₁ t₂ : I} (hB : IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂)
    (hmin : ∀ (g' : G) (s₁ s₂ : I), IsSeamWeakBigon G m L_m w₀ η f g' s₁ s₂ →
      ∀ h : G, ¬ (h • seamBigonDiskH m L_m η f s₁ s₂ ⊂ seamBigonDiskH m L_m η f t₁ t₂)) :
    ∃ flip : Bool, IsInnermostSeamBigon G P_ext M m L_m w₀ η f g₀ t₁ t₂ flip := by
  classical
  set α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  have hf_eq := isTransverseSeamMap_equivariant hf
  have hf_stubs := isTransverseSeamMap_fixes_stubs hf
  have hα_inj := injective_kleinVal_seamArc m hdom.pos_length hdom.pos_margin f
  obtain ⟨hJ₀, hD₀_ball, -, hH₀_intP, hH₀_M⟩ := seamBigon_jordan_and_compact
    hdom.klein_interior_convex hdom.obstacle_smul_eq hdom.obstacle_escapes hdom.pos_length
    hdom.pos_margin hdom.margin_lt_width hdom.open_seam_subset_interior hdom.disjoint_obstacle_seam
    hf hB
  obtain ⟨ht₁0, ht12, ht₂1⟩ := isSeamWeakBigon_ordered hB
  obtain ⟨ht1m, ht2m⟩ := isSeamWeakBigon_endpoints_mem hB
  have hdisj := isSeamWeakBigon_disjoint_openArc_segment hB
  have hno_line_int := minimal_seamBigon_disjoint_geodesic_interior hdom hf hB hmin
  obtain ⟨hno_line_open, flip, hT_open⟩ :=
    minimal_seamBigon_openArc_disjoint_geodesic_and_halfPlane hdom hf hB hno_line_int
  have hno_curve_int := minimal_seamBigon_disjoint_curve_interior hdom hf hB hmin
    hno_line_int hno_line_open
  have hseg_mhat : geodesicSegment (α t₁) (α t₂) ⊆ g₀ • seamArc m (-w₀) (L_m + w₀) :=
    geodesicSegment_subset_smul_seamArc ht1m ht2m
  have hseg_open_mid : geodesicSegment (α t₁) (α t₂) ⊆
      g₀ • (geodesicLine m '' Ioo (-η) (L_m + η)) := by
    obtain ⟨_, ⟨v₁, hv₁, rfl⟩, hv₁Eq⟩ := crossing_mem_open_mid hdom.pos_length hdom.pos_margin
      hdom.margin_lt_width hdom.disjoint_smul_seam hf ⟨ht₁0, ht12.trans ht₂1⟩ ht1m
    obtain ⟨_, ⟨v₂, hv₂, rfl⟩, hv₂Eq⟩ := crossing_mem_open_mid hdom.pos_length hdom.pos_margin
      hdom.margin_lt_width hdom.disjoint_smul_seam hf ⟨ht₁0.trans ht12, ht₂1⟩ ht2m
    dsimp only at hv₁Eq hv₂Eq
    change geodesicSegment (f (seamParam m (-η) (L_m + η) t₁))
      (f (seamParam m (-η) (L_m + η) t₂)) ⊆ _
    rw [← hv₁Eq, ← hv₂Eq]
    change geodesicSegment ((g₀ : PSL(2, ℝ)) • _) ((g₀ : PSL(2, ℝ)) • _) ⊆ (g₀ : PSL(2, ℝ)) • _
    rw [← smul_geodesicSegment]; refine smul_set_mono ?_
    rcases le_total v₁ v₂ with hle | hle
    · rw [← seamArc_eq_geodesicSegment m hle, seamArc_def]
      exact Set.image_mono (Icc_subset_Ioo hv₁.1 hv₂.2)
    · rw [geodesicSegment_comm, ← seamArc_eq_geodesicSegment m hle, seamArc_def]
      exact Set.image_mono (Icc_subset_Ioo hv₂.1 hv₁.2)
  have hdisj_other_m : ∀ h : G, h ≠ g₀ →
      Disjoint (seamBigonDiskH m L_m η f t₁ t₂) (h • seamArc m (-w₀) (L_m + w₀)) := by
    intro h hh; rw [Set.disjoint_left]; intro z hzH hzm
    have hzL : z ∈ h • Set.range (geodesicLine m) := by
      obtain ⟨y, hy, rfl⟩ := hzm; rw [seamArc_def] at hy; obtain ⟨s, -, rfl⟩ := hy
      exact ⟨geodesicLine m s, ⟨s, rfl⟩, rfl⟩
    have hzJ : kleinVal z ∈ seamBigonBoundary m L_m η f t₁ t₂ :=
      by_contra fun hnJ ↦ hno_line_int h z hzL ⟨hzH, hnJ⟩
    have hdisj_hg := disjoint_smul_seam_pair hdom hh
    rcases hzJ with ⟨t, ht, htEq⟩ | hwS
    · have hzt : z = α t := kleinHomeomorph.injective (Subtype.ext htEq.symm)
      have hzm' : α t ∈ h • seamArc m (-w₀) (L_m + w₀) := hzt ▸ hzm
      rcases eq_or_lt_of_le ht.1 with h1 | hlt1
      · exact Set.disjoint_left.mp hdisj_hg (by change α t₁ ∈ _; rw [h1]; exact hzm') ht1m
      · rcases eq_or_lt_of_le ht.2 with h2 | hlt2
        · exact Set.disjoint_left.mp hdisj_hg (by change α t₂ ∈ _; rw [← h2]; exact hzm') ht2m
        · exact hno_line_open h t ⟨hlt1, hlt2⟩ (by change α t ∈ _; rwa [← hzt])
    · rw [← image_kleinVal_geodesicSegment] at hwS
      obtain ⟨q, hq, hqEq⟩ := hwS
      exact Set.disjoint_left.mp hdisj_hg hzm
        (hseg_mhat ((kleinHomeomorph.injective (Subtype.ext hqEq)) ▸ hq))
  have hdisj_stubs : ∀ h : G, Disjoint (seamBigonDiskH m L_m η f t₁ t₂)
      (h • (geodesicLine m '' (Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀)))) := by
    intro h; by_cases hhg : h = g₀
    · subst hhg; rw [Set.disjoint_left]; rintro _ hzH ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hzL : h • geodesicLine m s ∈ h • Set.range (geodesicLine m) :=
        ⟨geodesicLine m s, ⟨s, rfl⟩, rfl⟩
      have hzJ : kleinVal (h • geodesicLine m s) ∈ seamBigonBoundary m L_m η f t₁ t₂ :=
        by_contra fun hnJ ↦ hno_line_int h _ hzL ⟨hzH, hnJ⟩
      have hbad (z : ℍ) (hz : z ∈ h • (geodesicLine m '' Ioo (-η) (L_m + η)))
          (hEq : z = h • geodesicLine m s) : False := by
        obtain ⟨_, ⟨v, hv, rfl⟩, hvEq⟩ := hz; dsimp only at hvEq
        have hvs := geodesicLine_injective m (MulAction.injective h (hvEq.trans hEq))
        rcases hs with h1 | h2
        · linarith [hv.1, h1.2]
        · linarith [hv.2, h2.1]
      rcases hzJ with ⟨t, ht, htEq⟩ | hwS
      · have hzt := kleinHomeomorph.injective (Subtype.ext htEq)
        rcases eq_or_lt_of_le ht.1 with h1 | hlt1
        · exact hbad (α t₁) (crossing_mem_open_mid hdom.pos_length hdom.pos_margin
            hdom.margin_lt_width hdom.disjoint_smul_seam hf ⟨ht₁0, ht12.trans ht₂1⟩ ht1m)
            (h1 ▸ hzt)
        · rcases eq_or_lt_of_le ht.2 with h2 | hlt2
          · exact hbad (α t₂) (crossing_mem_open_mid hdom.pos_length hdom.pos_margin
              hdom.margin_lt_width hdom.disjoint_smul_seam hf ⟨ht₁0.trans ht12, ht₂1⟩ ht2m)
              (h2.symm ▸ hzt)
          · exact hno_line_open h t ⟨hlt1, hlt2⟩ (hzt.symm ▸ hzL)
      · rw [← image_kleinVal_geodesicSegment] at hwS
        obtain ⟨q, hq, hqEq⟩ := hwS
        exact hbad q (hseg_open_mid hq) (kleinHomeomorph.injective (Subtype.ext hqEq))
    · refine (hdisj_other_m h hhg).mono_right (smul_set_mono ?_)
      rw [seamArc_def]; refine Set.image_mono fun s hs ↦ ?_
      rcases hs with h1 | h2
      · exact ⟨h1.1, by linarith [h1.2, hdom.pos_length, hdom.pos_margin, hdom.margin_lt_width]⟩
      · exact ⟨by linarith [h2.1, hdom.pos_length, hdom.pos_margin, hdom.margin_lt_width], h2.2⟩
  have hno_chord_open (h : G) (s : I) (hs : s ∈ Ioo (0 : I) 1)
      (hopen : kleinVal (h • α s) ∈ openSegment ℝ (kleinVal (α t₁)) (kleinVal (α t₂))) : False := by
    have hmem_g₀ : h • α s ∈ g₀ • seamArc m (-w₀) (L_m + w₀) := by
      have hS := openSegment_subset_segment ℝ _ _ hopen
      rw [← image_kleinVal_geodesicSegment] at hS
      obtain ⟨q, hq, hqEq⟩ := hS
      exact hseg_mhat ((kleinHomeomorph.injective (Subtype.ext hqEq)) ▸ hq)
    obtain ⟨r_l, hr_l, u, v, -, -, hcru, hcrv, hloc⟩ := local_segment_smul_seam hf h g₀ hs hmem_g₀
    have hcl_arc : IsClosed ((kleinVal ∘ α) '' Icc t₁ t₂) :=
      (isCompact_Icc.image (continuous_kleinVal_seamArc m L_m η f)).isClosed
    have hnot_arc : kleinVal (h • α s) ∉ (kleinVal ∘ α) '' Icc t₁ t₂ := by
      rintro ⟨t, ht, htEq⟩
      rcases eq_or_lt_of_le ht.1 with h1Eq | hlt1
      · obtain ⟨a, b, -, hb, hab, hEq⟩ := hopen
        have h1 : b • (kleinVal (α t₂) - kleinVal (α t₁)) = 0 := by
          change kleinVal (α t) = kleinVal (h • α s) at htEq
          rw [← h1Eq] at htEq; simp only [Complex.real_smul] at hEq ⊢
          have hsum : ((a : ℂ) + b) * kleinVal (α t₁) = kleinVal (α t₁) := by
            rw [← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
          linear_combination hEq + htEq.symm - hsum
        exact ht12.ne' (hα_inj (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hb.ne')))
      · rcases eq_or_lt_of_le ht.2 with h2Eq | hlt2
        · obtain ⟨a, b, ha, -, hab, hEq⟩ := hopen
          have h1 : a • (kleinVal (α t₁) - kleinVal (α t₂)) = 0 := by
            change kleinVal (α t) = kleinVal (h • α s) at htEq
            rw [h2Eq] at htEq; simp only [Complex.real_smul] at hEq ⊢
            have hsum : ((a : ℂ) + b) * kleinVal (α t₂) = kleinVal (α t₂) := by
              rw [← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
            linear_combination hEq + htEq.symm - hsum
          exact ht12.ne (hα_inj (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left ha.ne')))
        · change kleinVal (α t) = kleinVal (h • α s) at htEq
          exact Set.disjoint_left.mp hdisj ⟨t, ⟨hlt1, hlt2⟩, rfl⟩
            (by change kleinVal (α t) ∈ _; rw [htEq]; exact openSegment_subset_segment ℝ _ _ hopen)
    obtain ⟨r_a, hr_a, hball_a⟩ := Metric.isOpen_iff.mp hcl_arc.isOpen_compl _ hnot_arc
    have hloc_J : ball (kleinVal (h • α s)) r_a ∩ seamBigonBoundary m L_m η f t₁ t₂ =
        ball (kleinVal (h • α s)) r_a ∩ segment ℝ (kleinVal (α t₁)) (kleinVal (α t₂)) := by
      ext w; simp only [mem_inter_iff]; constructor
      · rintro ⟨hwB, hwJ⟩; exact ⟨hwB, hwJ.resolve_left (hball_a hwB)⟩
      · rintro ⟨hwB, hwS⟩; exact ⟨hwB, Or.inr hwS⟩
    set k₀ : PSL(2, ℝ) := (g₀ : PSL(2, ℝ)) * m
    have hp_L : h • α s ∈ Set.range (geodesicLine k₀) := by
      rw [← smul_geodesicLine_range]; obtain ⟨y, hy, hyEq⟩ := hmem_g₀; dsimp only at hyEq
      rw [seamArc_def] at hy; obtain ⟨q, -, rfl⟩ := hy; exact ⟨geodesicLine m q, ⟨q, rfl⟩, hyEq⟩
    have hp_open_uv : kleinVal (h • α s) ∈ openSegment ℝ u v :=
      mem_openSegment_of_cross2_opp (g := k₀)
        (((Set.ext_iff.mp hloc (kleinVal (h • α s))).mp
          ⟨mem_ball_self hr_l, ⟨h • α s, ⟨α s, ⟨s, rfl⟩, rfl⟩, rfl⟩⟩).2)
        (by simpa only [chordStart_def, chordEnd_def] using
          (mem_range_geodesicLine_iff_cross2_kleinVal k₀ _).mp hp_L)
        (by simpa only [chordStart_def, chordEnd_def] using hcru)
        (by simpa only [chordStart_def, chordEnd_def] using hcrv)
    have hcr_ne : TauCeti.cross2 (kleinVal (α t₂) - kleinVal (α t₁)) (v - u) ≠ 0 := by
      have h1 : kleinVal (α t₁) ∈ openSegment ℝ (chordStart k₀) (chordEnd k₀) :=
        (image_kleinHomeomorph_range_geodesicLine k₀) ▸ ⟨α t₁, smul_geodesicLine_range _ _ ▸
          (by obtain ⟨y, hy, hyEq⟩ := ht1m; dsimp only at hyEq
              rw [seamArc_def] at hy; obtain ⟨q, -, rfl⟩ := hy
              exact ⟨geodesicLine m q, ⟨q, rfl⟩, hyEq⟩), rfl⟩
      have h2 : kleinVal (α t₂) ∈ openSegment ℝ (chordStart k₀) (chordEnd k₀) :=
        (image_kleinHomeomorph_range_geodesicLine k₀) ▸ ⟨α t₂, smul_geodesicLine_range _ _ ▸
          (by obtain ⟨y, hy, hyEq⟩ := ht2m; dsimp only at hyEq
              rw [seamArc_def] at hy; obtain ⟨q, -, rfl⟩ := hy
              exact ⟨geodesicLine m q, ⟨q, rfl⟩, hyEq⟩), rfl⟩
      obtain ⟨a₁, -, ha₁⟩ := openSegment_eq_image' ℝ (chordStart k₀) (chordEnd k₀) ▸ h1
      obtain ⟨a₂, -, ha₂⟩ := openSegment_eq_image' ℝ (chordStart k₀) (chordEnd k₀) ▸ h2
      have ha_ne : a₂ - a₁ ≠ 0 := fun h0 ↦ ht12.ne (hα_inj (by
        change kleinVal (α t₁) = kleinVal (α t₂)
        rw [← ha₁, ← ha₂, show a₁ = a₂ by linarith]))
      have hsc : TauCeti.cross2 (kleinVal (α t₂) - kleinVal (α t₁)) (v - u) =
          (a₂ - a₁) * TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (v - u) := by
        rw [← ha₁, ← ha₂]; simp only [TauCeti.cross2_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hsc]
      have hnz : TauCeti.cross2 (v - u) (chordEnd k₀ - chordStart k₀) ≠ 0 := by
        simpa only [chordStart_def, chordEnd_def] using cross2_nonzero_of_local_segment (g := k₀)
          (by simpa only [chordStart_def, chordEnd_def] using hcru)
          (by simpa only [chordStart_def, chordEnd_def] using hcrv)
      refine mul_ne_zero ha_ne fun h0 ↦ hnz ?_
      have hskew : TauCeti.cross2 (v - u) (chordEnd k₀ - chordStart k₀) =
          -TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (v - u) := by
        simp only [TauCeti.cross2_apply]; ring
      rw [hskew, h0, neg_zero]
    set d_u := dist u (kleinVal (h • α s)); set d_v := dist v (kleinVal (h • α s))
    have hdu : 0 < d_u := dist_pos.mpr fun heq ↦ by
      have := (mem_range_geodesicLine_iff_cross2_kleinVal k₀ _).mp hp_L
      linarith [heq ▸ hcru]
    have hdv : 0 < d_v := dist_pos.mpr fun heq ↦ by
      have := (mem_range_geodesicLine_iff_cross2_kleinVal k₀ _).mp hp_L
      linarith [heq ▸ hcrv]
    set θ := min (1 / 2) (min (r_l / (2 * d_u)) (r_l / (2 * d_v)))
    have hθ : 0 < θ := lt_min (by norm_num) (lt_min (div_pos hr_l (by positivity))
      (div_pos hr_l (by positivity)))
    set u' : ℂ := (1 - θ) • kleinVal (h • α s) + θ • u
    set v' : ℂ := (1 - θ) • kleinVal (h • α s) + θ • v
    have h2du : 0 < 2 * d_u := mul_pos two_pos hdu
    have h2dv : 0 < 2 * d_v := mul_pos two_pos hdv
    have hu'B : u' ∈ ball (kleinVal (h • α s)) r_l := by
      rw [mem_ball, Complex.dist_eq, show u' - kleinVal (h • α s) = θ • (u - kleinVal (h • α s))
        by simp only [u', Complex.real_smul]; push_cast; ring, norm_smul,
        Real.norm_of_nonneg hθ.le, ← Complex.dist_eq]
      have h1 := (le_div_iff₀ h2du).mp
        ((min_le_right (1 / 2 : ℝ) _).trans (min_le_left (r_l / (2 * d_u)) (r_l / (2 * d_v))))
      linarith
    have hv'B : v' ∈ ball (kleinVal (h • α s)) r_l := by
      rw [mem_ball, Complex.dist_eq, show v' - kleinVal (h • α s) = θ • (v - kleinVal (h • α s))
        by simp only [v', Complex.real_smul]; push_cast; ring, norm_smul,
        Real.norm_of_nonneg hθ.le, ← Complex.dist_eq]
      have h1 := (le_div_iff₀ h2dv).mp
        ((min_le_right (1 / 2 : ℝ) _).trans (min_le_right (r_l / (2 * d_u)) (r_l / (2 * d_v))))
      linarith
    have hp_mid' : kleinVal (h • α s) ∈ openSegment ℝ u' v' := by
      obtain ⟨a, b, ha, hb, hab, hEq⟩ := hp_open_uv
      refine ⟨a, b, ha, hb, hab, ?_⟩
      simp only [u', v', Complex.real_smul] at hEq ⊢
      push_cast
      have hsum : ((a : ℂ) + b) * kleinVal (h • α s) = kleinVal (h • α s) := by
        rw [← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
      linear_combination (1 - (θ : ℂ)) * hsum + (θ : ℂ) * hEq
    have hcr_ne' : TauCeti.cross2 (kleinVal (α t₂) - kleinVal (α t₁)) (v' - u') ≠ 0 := by
      have hdiff : v' - u' = θ • (v - u) := by
        simp only [u', v', Complex.real_smul]; push_cast; ring
      have hsc : TauCeti.cross2 (kleinVal (α t₂) - kleinVal (α t₁)) (v' - u') =
          θ * TauCeti.cross2 (kleinVal (α t₂) - kleinVal (α t₁)) (v - u) := by
        rw [hdiff]
        simp only [TauCeti.cross2_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hsc]; exact mul_ne_zero hθ.ne' hcr_ne
    obtain ⟨w', hw'_uv, hw'Int⟩ := exists_mem_filledHull_sdiff_of_transverse_segment hJ₀ hr_a
      hloc_J hopen hp_mid' hcr_ne'
    have hw'_ball : w' ∈ ball (kleinVal (h • α s)) r_l :=
      (convex_ball _ _).segment_subset hu'B hv'B (openSegment_subset_segment ℝ _ _ hw'_uv)
    have hw'_seg : w' ∈ segment ℝ u v := by
      have hpS := openSegment_subset_segment ℝ u v hp_open_uv
      have hθ_le : θ ≤ 1 := (min_le_left (1 / 2 : ℝ) _).trans (by norm_num)
      have hu'S : u' ∈ segment ℝ u v := (convex_segment u v).segment_subset hpS
        (left_mem_segment ℝ u v)
        (segment_eq_image ℝ (kleinVal (h • α s)) u ▸ ⟨θ, ⟨hθ.le, hθ_le⟩, rfl⟩)
      have hv'S : v' ∈ segment ℝ u v := (convex_segment u v).segment_subset hpS
        (right_mem_segment ℝ u v)
        (segment_eq_image ℝ (kleinVal (h • α s)) v ▸ ⟨θ, ⟨hθ.le, hθ_le⟩, rfl⟩)
      exact (convex_segment u v).segment_subset hu'S hv'S (openSegment_subset_segment ℝ _ _ hw'_uv)
    obtain ⟨_, ⟨_, ⟨t', rfl⟩, rfl⟩, hEq'⟩ := ((Set.ext_iff.mp hloc w').mpr ⟨hw'_ball, hw'_seg⟩).2
    exact hno_curve_int h t' (hEq' ▸ hw'Int)
  have hdisj_other_C : ∀ h : G, h ≠ 1 →
      Disjoint (seamBigonDiskH m L_m η f t₁ t₂) (h • Set.range α) := by
    intro h hh1; rw [Set.disjoint_left]; rintro _ hzH ⟨_, ⟨s, rfl⟩, rfl⟩
    have hzJ : kleinVal (h • α s) ∈ seamBigonBoundary m L_m η f t₁ t₂ :=
      by_contra fun hnJ ↦ hno_curve_int h s ⟨hzH, hnJ⟩
    have hs_Ioo : s ∈ Ioo (0 : I) 1 := by
      have hs0 : s ≠ 0 := fun h0 ↦ by
        subst h0
        have hα0 : α 0 = geodesicLine m (-η) := by
          simp only [α, seamParam_def, Set.Icc.coe_zero, zero_mul, add_zero]
          exact hf_stubs (-η) (Or.inl ⟨by linarith [hdom.margin_lt_width], le_rfl⟩)
        exact Set.disjoint_left.mp (hdisj_stubs h) hzH
          ⟨geodesicLine m (-η),
            ⟨-η, Or.inl ⟨by linarith [hdom.margin_lt_width], le_rfl⟩, rfl⟩, by rw [hα0]⟩
      have hs1 : s ≠ 1 := fun h1 ↦ by
        subst h1
        have hα1 : α 1 = geodesicLine m (L_m + η) := by
          simp only [α, seamParam_def, Set.Icc.coe_one, one_mul, add_sub_cancel]
          exact hf_stubs (L_m + η) (Or.inr ⟨le_rfl, by linarith [hdom.margin_lt_width]⟩)
        exact Set.disjoint_left.mp (hdisj_stubs h) hzH
          ⟨geodesicLine m (L_m + η),
            ⟨L_m + η, Or.inr ⟨le_rfl, by linarith [hdom.margin_lt_width]⟩, rfl⟩, by rw [hα1]⟩
      exact ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0), lt_of_le_of_ne s.2.2 hs1⟩
    have hne_arc : ∀ t : I, h • α s ≠ α t := fun t hEq ↦ by
      have h1 : f (h • seamParam m (-η) (L_m + η) s) = f (seamParam m (-η) (L_m + η) t) := by
        rw [hf_eq]; exact hEq
      have hL := hdom.pos_length; have hη := hdom.pos_margin; have hηw := hdom.margin_lt_width
      have hs_m : seamParam m (-η) (L_m + η) s ∈ seamArc m (-w₀) (L_m + w₀) := by
        rw [seamParam_def, seamArc_def]
        exact ⟨_, ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩, rfl⟩
      have ht_m : seamParam m (-η) (L_m + η) t ∈ seamArc m (-w₀) (L_m + w₀) := by
        rw [seamParam_def, seamArc_def]
        exact ⟨_, ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩, rfl⟩
      exact Set.disjoint_left.mp (hdom.disjoint_smul_seam h hh1) ⟨_, hs_m, f.injective h1⟩ ht_m
    rcases hzJ with ⟨t, -, htEq⟩ | hwS
    · exact hne_arc t (kleinHomeomorph.injective (Subtype.ext htEq.symm))
    · exact hno_chord_open h s hs_Ioo (mem_openSegment_of_ne_ends hwS
        (fun h1 ↦ hne_arc t₁ (kleinHomeomorph.injective (Subtype.ext h1)))
        (fun h2 ↦ hne_arc t₂ (kleinHomeomorph.injective (Subtype.ext h2))))
  have hdisj_out_α : ∀ t : I, t ∉ Icc t₁ t₂ → α t ∉ seamBigonDiskH m L_m η f t₁ t₂ := by
    intro t ht hmem
    have hzJ : kleinVal (α t) ∈ seamBigonBoundary m L_m η f t₁ t₂ :=
      by_contra fun hnJ ↦ hno_curve_int 1 t <| by
        rw [one_smul]; exact ⟨(mem_seamBigonDiskH ..).mp hmem, hnJ⟩
    have ht_Ioo : t ∈ Ioo (0 : I) 1 := by
      have ht0 : t ≠ 0 := fun h0 ↦ by
        subst h0
        have hα0 : α 0 = geodesicLine m (-η) := by
          simp only [α, seamParam_def, Set.Icc.coe_zero, zero_mul, add_zero]
          exact hf_stubs (-η) (Or.inl ⟨by linarith [hdom.margin_lt_width], le_rfl⟩)
        exact Set.disjoint_left.mp (hdisj_stubs 1) hmem
          ⟨geodesicLine m (-η), ⟨-η, Or.inl ⟨by linarith [hdom.margin_lt_width], le_rfl⟩, rfl⟩,
            by dsimp only; rw [one_smul, hα0]⟩
      have ht1 : t ≠ 1 := fun h1 ↦ by
        subst h1
        have hα1 : α 1 = geodesicLine m (L_m + η) := by
          simp only [α, seamParam_def, Set.Icc.coe_one, one_mul, add_sub_cancel]
          exact hf_stubs (L_m + η) (Or.inr ⟨le_rfl, by linarith [hdom.margin_lt_width]⟩)
        exact Set.disjoint_left.mp (hdisj_stubs 1) hmem
          ⟨geodesicLine m (L_m + η),
            ⟨L_m + η, Or.inr ⟨le_rfl, by linarith [hdom.margin_lt_width]⟩, rfl⟩,
            by dsimp only; rw [one_smul, hα1]⟩
      exact ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
    rcases hzJ with ⟨s, hs, hsEq⟩ | hwS
    · exact ht (hα_inj hsEq ▸ hs)
    · have hne1 : t ≠ t₁ := fun h ↦ ht (by rw [h]; exact left_mem_Icc.mpr ht12.le)
      have hne2 : t ≠ t₂ := fun h ↦ ht (by rw [h]; exact right_mem_Icc.mpr ht12.le)
      exact hno_chord_open 1 t ht_Ioo (by
        rw [one_smul]
        exact mem_openSegment_of_ne_ends hwS (hα_inj.ne hne1) (hα_inj.ne hne2))
  have hdisj_trans : ∀ h : G, h ≠ 1 →
      Disjoint (h • seamBigonDiskH m L_m η f t₁ t₂) (seamBigonDiskH m L_m η f t₁ t₂) := by
    have hbd_disj : ∀ h : G, h ≠ 1 → ∀ z : ℍ,
        kleinVal z ∈ seamBigonBoundary m L_m η f t₁ t₂ →
        h • z ∉ seamBigonDiskH m L_m η f t₁ t₂ := fun h hh1 z hzJ hzH ↦ by
      rcases hzJ with ⟨t, -, htEq⟩ | hwS
      · have hzt := kleinHomeomorph.injective (Subtype.ext htEq.symm)
        exact Set.disjoint_left.mp (hdisj_other_C h hh1) hzH ⟨α t, ⟨t, rfl⟩, hzt ▸ rfl⟩
      · rw [← image_kleinVal_geodesicSegment] at hwS
        obtain ⟨q, hq, hqEq⟩ := hwS
        have hzq : z = q := kleinHomeomorph.injective (Subtype.ext hqEq.symm)
        have hmem : h • z ∈ (h * g₀) • seamArc m (-w₀) (L_m + w₀) := by
          obtain ⟨u, hu, huEq⟩ := hseg_mhat (hzq ▸ hq); dsimp only at huEq
          exact ⟨u, hu, by dsimp only; rw [mul_smul, huEq]⟩
        exact Set.disjoint_left.mp (hdisj_other_m (h * g₀) (fun heq ↦ hh1 (mul_right_cancel
          (heq.trans (one_mul g₀).symm)))) hzH hmem
    intro h hh1
    have hJ₀_ball : seamBigonBoundary m L_m η f t₁ t₂ ⊆ ball (0 : ℂ) 1 :=
      TauCeti.subset_filledHull.trans hD₀_ball
    obtain ⟨hJ', hD'_iff, -⟩ := klein_smul_filledHull (h : PSL(2, ℝ)) hJ₀ hJ₀_ball
    set J' : Set ℂ := (fun z : ℍ ↦ kleinVal ((h : PSL(2, ℝ)) • z)) ''
      (kleinHomeomorph.symm '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹'
        seamBigonBoundary m L_m η f t₁ t₂))
    rw [Set.disjoint_left]; rintro z ⟨y, hy, rfl⟩ hzH
    have hz_not_J₀ : kleinVal (h • y) ∉ seamBigonBoundary m L_m η f t₁ t₂ := fun hzJ ↦
      hbd_disj h⁻¹ (inv_ne_one.mpr hh1) (h • y) hzJ (by rwa [inv_smul_smul])
    have hz_not_J' : kleinVal (h • y) ∉ J' := by
      rintro ⟨u, ⟨v, hv, rfl⟩, hEq⟩
      have hu : kleinHomeomorph.symm v = y := MulAction.injective h
        (kleinHomeomorph.injective (Subtype.ext hEq))
      have hv_eq : kleinVal y = (v : ℂ) := by
        rw [← hu]; simp only [kleinVal_def, Homeomorph.apply_symm_apply]
      exact hbd_disj h hh1 y (hv_eq.symm ▸ hv) hzH
    have hz_int' : kleinVal (h • y) ∈ TauCeti.filledHull J' \ J' :=
      ⟨(hD'_iff y).mp hy, hz_not_J'⟩
    have hJ'_disj_J₀ :
        Disjoint (TauCeti.filledHull J' \ J') (seamBigonBoundary m L_m η f t₁ t₂) := by
      rw [Set.disjoint_left]; intro w hw' hwJ₀
      have hw_ball : w ∈ ball (0 : ℂ) 1 := hD₀_ball (TauCeti.subset_filledHull hwJ₀)
      let x : ℍ := kleinHomeomorph.symm ⟨w, hw_ball⟩
      have hkx : kleinVal x = w := by
        simp only [x, kleinVal_def, Homeomorph.apply_symm_apply]
      have hxD' : h⁻¹ • x ∈ seamBigonDiskH m L_m η f t₁ t₂ :=
        (hD'_iff (h⁻¹ • x)).mpr (by
          change kleinVal (h • (h⁻¹ • x)) ∈ TauCeti.filledHull J'
          rw [smul_inv_smul, hkx]; exact hw'.1)
      exact hbd_disj h⁻¹ (inv_ne_one.mpr hh1) x (hkx.symm ▸ hwJ₀) hxD'
    have hcc : TauCeti.filledHull J' \ J' ⊆
        connectedComponentIn (seamBigonBoundary m L_m η f t₁ t₂)ᶜ (kleinVal (h • y)) :=
      hJ'.isConnected_filledHull_sdiff.isPreconnected.subset_connectedComponentIn hz_int'
        (subset_compl_iff_disjoint_right.mpr hJ'_disj_J₀)
    rw [← hJ₀.filledHull_sdiff_eq_connectedComponentIn ⟨hzH, hz_not_J₀⟩] at hcc
    have hcl : TauCeti.filledHull J' ⊆ seamBigonDisk m L_m η f t₁ t₂ := by
      rw [← hJ'.closure_filledHull_sdiff]
      exact hJ₀.isClosed.isClosed_filledHull.closure_subset_iff.mpr (hcc.trans sdiff_subset)
    have hmem_J' : kleinVal (h • α t₁) ∈ J' :=
      ⟨α t₁, ⟨kleinHomeomorph (α t₁), Or.inl ⟨t₁, left_mem_Icc.mpr ht12.le, rfl⟩,
        kleinHomeomorph.symm_apply_apply _⟩, rfl⟩
    exact hbd_disj h hh1 (α t₁) (Or.inl ⟨t₁, left_mem_Icc.mpr ht12.le, rfl⟩)
      (hcl (TauCeti.subset_filledHull hmem_J'))
  exact ⟨flip, ⟨hB, hT_open, hH₀_intP, hH₀_M, hdisj_other_m, hdisj_stubs,
    hdisj_other_C, hdisj_out_α, hdisj_trans⟩⟩

/-- **Innermost Seam Bigon Theorem**: whenever `seamCrossings G m L_m w₀ η f` is nonempty and
`G` is discrete, there exists a minimal weak seam bigon `(g₀, t₁, t₂, flip)` satisfying
`IsInnermostSeamBigon`, giving all ambient separation and disjointness properties needed for a
single planar bigon push. -/
theorem exists_innermost_seam_bigon [DiscreteTopology G]
    (hne : (seamCrossings G m L_m w₀ η f).Nonempty) :
    ∃ (g₀ : G) (t₁ t₂ : I) (flip : Bool),
      IsInnermostSeamBigon G P_ext M m L_m w₀ η f g₀ t₁ t₂ flip := by
  obtain ⟨g₀, t₁, t₂, hB, hmin⟩ := exists_minimal_seamWeakBigon hdom.domain_smul_eq
    hdom.klein_interior_convex hdom.obstacle_smul_eq hdom.obstacle_escapes hdom.pos_length
    hdom.pos_margin hdom.margin_lt_width hdom.open_seam_subset_interior
    hdom.axis_inter_interior_subset_seam hdom.disjoint_smul_seam hdom.disjoint_obstacle_seam hf hne
  obtain ⟨flip, hInn⟩ := isInnermostSeamBigon_of_minimal hdom hf hB hmin
  exact ⟨g₀, t₁, t₂, flip, hInn⟩

end WithTransverseMap

end WithSeamDomain

end InnermostSeamBigon

end PaperLib.LowDimTopology.MappingClassGroup

end
