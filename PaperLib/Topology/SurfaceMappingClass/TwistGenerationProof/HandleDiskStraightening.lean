module

public import PaperLib.Topology.SurfaceMappingClass.BaseCases
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceDescent

/-!
# Canonical Finite Seam and Descended Braid Dehn-Twist Generator Set on `HandleSurface g`

Defines the finite set `TopologicalSpace.handleSeamAndBraidTwists g` of mapping classes on
`TopologicalSpace.HandleSurface g` consisting of the `g` canonical seam Dehn twists
`handleSeamCollar g i` together with the $\binom{2g}{2}$ descended planar braid Dehn twists
`braidTwistCollar (2 * g) j n hjn`, and records membership lemmas and inclusion into
`Homeomorph.MappingClassGroup.dehnTwistGeneratorSet (HandleSurface g)`.

## Main declarations

- `TopologicalSpace.handleSeamAndBraidTwists`
- `TopologicalSpace.mk_seamTwist_mem_handleSeamAndBraidTwists`
- `TopologicalSpace.mk_descend_braidTwist_mem_handleSeamAndBraidTwists`
- `TopologicalSpace.handleSeamAndBraidTwists_subset_dehnTwistGeneratorSet`
-/

public section

noncomputable section

namespace TopologicalSpace

section GeneratorSet

private def braidPairs (g : ℕ) : Finset (Fin (2 * g) × Fin (2 * g)) :=
  Finset.univ.filter fun p : Fin (2 * g) × Fin (2 * g) ↦ p.1 < p.2

private lemma braidPairs_lt {g : ℕ} {p : Fin (2 * g) × Fin (2 * g)} (hp : p ∈ braidPairs g) :
    p.1 < p.2 :=
  (Finset.mem_filter.mp hp).2

/-- Finite set of Dehn twist generators on `HandleSurface g`: the `g` canonical seam Dehn twists
`handleSeamCollar g i` together with the $\binom{2g}{2}$ descended planar braid Dehn twists
`braidTwistCollar (2 * g) j n hjn`. -/
def handleSeamAndBraidTwists (g : ℕ) : Finset (Homeomorph.MappingClassGroup (HandleSurface g)) := by
  classical
  exact
    (Finset.univ.image fun i : Fin g ↦
      Homeomorph.MappingClassGroup.mk ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph 1)) ∪
    ((braidPairs g).attach.image fun p ↦
      Homeomorph.MappingClassGroup.mk
        ((isAnnularCollar_handleSurfaceDescendCollar g
            (braidTwistCollar (2 * g) p.1.1 p.1.2 (braidPairs_lt p.2))
            (isAnnularCollar_braidTwistCollar (2 * g) p.1.1 p.1.2 (braidPairs_lt p.2))
            (range_braidTwistCollar_disjoint_disks (2 * g) p.1.1 p.1.2
              (braidPairs_lt p.2))).twistHomeomorph 1))

/-- Each canonical seam Dehn twist belongs to `handleSeamAndBraidTwists g`. -/
theorem mk_seamTwist_mem_handleSeamAndBraidTwists (g : ℕ) (i : Fin g) :
    Homeomorph.MappingClassGroup.mk ((isAnnularCollar_handleSeamCollar g i).twistHomeomorph 1) ∈
      (handleSeamAndBraidTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) := by
  classical
  rw [handleSeamAndBraidTwists, Finset.mem_coe, Finset.mem_union]
  exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- Each descended planar braid Dehn twist belongs to `handleSeamAndBraidTwists g`. -/
theorem mk_descend_braidTwist_mem_handleSeamAndBraidTwists (g : ℕ) (j n : Fin (2 * g))
    (hjn : j < n) :
    Homeomorph.MappingClassGroup.mk
      ((isAnnularCollar_handleSurfaceDescendCollar g
          (braidTwistCollar (2 * g) j n hjn)
          (isAnnularCollar_braidTwistCollar (2 * g) j n hjn)
          (range_braidTwistCollar_disjoint_disks (2 * g) j n hjn)).twistHomeomorph 1) ∈
      (handleSeamAndBraidTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) := by
  classical
  rw [handleSeamAndBraidTwists, Finset.mem_coe, Finset.mem_union]
  refine Or.inr (Finset.mem_image.mpr ?_)
  refine ⟨⟨(j, n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- Every element of `handleSeamAndBraidTwists g` is a canonical Dehn twist generator of
`Homeomorph.MappingClassGroup (HandleSurface g)`. -/
theorem handleSeamAndBraidTwists_subset_dehnTwistGeneratorSet (g : ℕ) :
    (handleSeamAndBraidTwists g : Set (Homeomorph.MappingClassGroup (HandleSurface g))) ⊆
      Homeomorph.MappingClassGroup.dehnTwistGeneratorSet (HandleSurface g) := by
  classical
  intro x hx
  rw [handleSeamAndBraidTwists, Finset.mem_coe, Finset.mem_union] at hx
  rcases hx with hx | hx
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Homeomorph.MappingClassGroup.mem_dehnTwistGeneratorSet_iff.mpr
      ⟨handleSeamCollar g i, isAnnularCollar_handleSeamCollar g i, rfl⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    exact Homeomorph.MappingClassGroup.mem_dehnTwistGeneratorSet_iff.mpr
      ⟨_, isAnnularCollar_handleSurfaceDescendCollar g
        (braidTwistCollar (2 * g) p.1.1 p.1.2 (braidPairs_lt p.2))
        (isAnnularCollar_braidTwistCollar (2 * g) p.1.1 p.1.2 (braidPairs_lt p.2))
        (range_braidTwistCollar_disjoint_disks (2 * g) p.1.1 p.1.2
          (braidPairs_lt p.2)), rfl⟩

end GeneratorSet

end TopologicalSpace
