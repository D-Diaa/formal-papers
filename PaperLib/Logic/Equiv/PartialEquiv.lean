module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Order.SetNotation

import TauCeti.Logic.Equiv.PartialEquiv

/-!
# Preimage Transport, Triple Transition Cocycles, and Atlas Images for Partial Equivalences

This file extends `TauCeti.Logic.Equiv.PartialEquiv` (`PartialEquiv.image_trans_source_inter`,
`PartialEquiv.preimage_eq_iUnion_symm_image`) with target-restricted inverse image and
source-restricted preimage formulas for compositions and restrictions of partial equivalences,
the triple chart-transition cocycle law for coordinate transitions `eᵢ.symm.trans eⱼ` on a common
base, and indexed atlas image decompositions.

## Main declarations

* `PartialEquiv.symm_image_trans_target_inter`: pushing `(e.trans e').target ∩ t` backward along
  `(e.trans e').symm` pulls `e'.target ∩ t` through `e'.symm` and then its `e.target`-trace
  through `e.symm`.
* `PartialEquiv.source_inter_trans_preimage`: `(e.trans e').source ∩ (e.trans e') ⁻¹' t =
  e.source ∩ e ⁻¹' (e'.source ∩ e' ⁻¹' t)`.
* `PartialEquiv.source_inter_restr_preimage`: `(e.restr u).source ∩ (e.restr u) ⁻¹' v =
  u ∩ (e.source ∩ e ⁻¹' v)`.
* `PartialEquiv.symm_trans_trans_symm_trans_source`,
  `PartialEquiv.restr_symm_trans_image_source_inter_eq`,
  `PartialEquiv.symm_trans_trans_symm_trans_eqOnSource_preimage`,
  `PartialEquiv.symm_trans_trans_symm_trans_eqOnSource_image`,
  `PartialEquiv.symm_trans_trans_symm_trans_eqOnSource_of_inter_subset`,
  `PartialEquiv.not_eqOnSource_triple_ofSet_int`: source formula, source-equivalence cocycle
  identities, overlap-inclusion criterion, and sharpness witness on `ℤ` for triple chart
  transitions `(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)`.
* `PartialEquiv.image_inter_iUnion_source_eq_iUnion_comp_symm_image`,
  `PartialEquiv.image_eq_iUnion_comp_symm_image`: decomposition of the image `f '' s` across a
  family of partial equivalences covering `s`.
-/

public section

namespace PartialEquiv

section PreimageAndTarget

variable {α β γ : Type*}

/-- Pushing a target-restricted subset `(e.trans e').target ∩ t` through the inverse partial
equivalence `(e.trans e').symm` pushes `e'.target ∩ t` through `e'.symm` and then pushes its
`e.target`-trace through `e.symm`. -/
theorem symm_image_trans_target_inter (e : PartialEquiv α β) (e' : PartialEquiv β γ)
    (t : Set γ) :
    (e.trans e').symm '' ((e.trans e').target ∩ t) =
      e.symm '' (e.target ∩ e'.symm '' (e'.target ∩ t)) :=
  e'.symm.image_trans_source_inter e.symm t

/-- Intersecting the preimage `(e.trans e') ⁻¹' t` with `(e.trans e').source` pulls `e'.source ∩
e' ⁻¹' t` back along `e` inside `e.source`. -/
theorem source_inter_trans_preimage (e : PartialEquiv α β) (e' : PartialEquiv β γ)
    (t : Set γ) :
    (e.trans e').source ∩ (e.trans e') ⁻¹' t =
      e.source ∩ e ⁻¹' (e'.source ∩ e' ⁻¹' t) := by
  rw [trans_source, coe_trans, Set.preimage_comp, Set.inter_assoc, ← Set.preimage_inter]

/-- Intersecting the preimage `(e.restr u) ⁻¹' v` with `(e.restr u).source` intersects
`e.source ∩ e ⁻¹' v` with `u`. -/
theorem source_inter_restr_preimage (e : PartialEquiv α β) (u : Set α) (v : Set β) :
    (e.restr u).source ∩ (e.restr u) ⁻¹' v = u ∩ (e.source ∩ e ⁻¹' v) := by
  rw [restr_source, restr_coe, Set.inter_comm e.source u, Set.inter_assoc]

end PreimageAndTarget

section TripleCocycle

variable {α β γ δ : Type*}

/-- The source of the composite coordinate transition
`(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` is the part of `(e₁.symm.trans e₃).source` whose
base point under `e₁.symm` also lies in `e₂.source`. -/
theorem symm_trans_trans_symm_trans_source (e₁ : PartialEquiv α β) (e₂ : PartialEquiv α γ)
    (e₃ : PartialEquiv α δ) :
    ((e₁.symm.trans e₂).trans (e₂.symm.trans e₃)).source =
      (e₁.symm.trans e₃).source ∩ e₁.symm ⁻¹' e₂.source := by
  ext y
  simp only [trans_source, symm_source, Set.mem_inter_iff, Set.mem_preimage, coe_trans,
    Function.comp_apply]
  constructor
  · rintro ⟨⟨hy₁, hy₂⟩, _, hy₃⟩
    rw [e₂.left_inv hy₂] at hy₃
    exact ⟨⟨hy₁, hy₃⟩, hy₂⟩
  · rintro ⟨⟨hy₁, hy₃⟩, hy₂⟩
    refine ⟨⟨hy₁, hy₂⟩, e₂.map_source hy₂, ?_⟩
    rwa [e₂.left_inv hy₂]

/-- Restricting `e₁.symm.trans e₃` to `e₁ '' (e₁.source ∩ e₂.source)` yields the exact same
partial equivalence as restricting to `e₁.symm ⁻¹' e₂.source`. -/
theorem restr_symm_trans_image_source_inter_eq (e₁ : PartialEquiv α β) (e₂ : PartialEquiv α γ)
    (e₃ : PartialEquiv α δ) :
    (e₁.symm.trans e₃).restr (e₁ '' (e₁.source ∩ e₂.source)) =
      (e₁.symm.trans e₃).restr (e₁.symm ⁻¹' e₂.source) := by
  refine PartialEquiv.ext (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
  rw [restr_source, restr_source, e₁.image_source_inter_eq', trans_source, symm_source]
  ext y
  simp only [Set.mem_inter_iff]
  tauto

/-- **Triple transition cocycle (preimage form).** For charts `e₁`, `e₂`, `e₃` on a common base
`α`, the composite transition `(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` is source-equivalent
to `(e₁.symm.trans e₃).restr (e₁.symm ⁻¹' e₂.source)`. -/
theorem symm_trans_trans_symm_trans_eqOnSource_preimage (e₁ : PartialEquiv α β)
    (e₂ : PartialEquiv α γ) (e₃ : PartialEquiv α δ) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈
      (e₁.symm.trans e₃).restr (e₁.symm ⁻¹' e₂.source) := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [symm_trans_trans_symm_trans_source, restr_source]
  · rw [symm_trans_trans_symm_trans_source] at hy
    simp only [coe_trans, restr_coe, Function.comp_apply, e₂.left_inv hy.2]

/-- **Triple transition cocycle (image form).** For charts `e₁`, `e₂`, `e₃` on a common base `α`,
the composite transition `(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` is source-equivalent to
`(e₁.symm.trans e₃).restr (e₁ '' (e₁.source ∩ e₂.source))`. -/
theorem symm_trans_trans_symm_trans_eqOnSource_image (e₁ : PartialEquiv α β)
    (e₂ : PartialEquiv α γ) (e₃ : PartialEquiv α δ) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈
      (e₁.symm.trans e₃).restr (e₁ '' (e₁.source ∩ e₂.source)) := by
  rw [restr_symm_trans_image_source_inter_eq]
  exact symm_trans_trans_symm_trans_eqOnSource_preimage e₁ e₂ e₃

/-- When `e₁.source ∩ e₃.source ⊆ e₂.source`, the triple coordinate transition
`(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` is source-equivalent to `e₁.symm.trans e₃` without
further restriction. -/
theorem symm_trans_trans_symm_trans_eqOnSource_of_inter_subset {e₁ : PartialEquiv α β}
    {e₂ : PartialEquiv α γ} {e₃ : PartialEquiv α δ} (h : e₁.source ∩ e₃.source ⊆ e₂.source) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈ e₁.symm.trans e₃ := by
  have hsub : (e₁.symm.trans e₃).source ⊆ e₁.symm ⁻¹' e₂.source := fun y hy ↦
    h ⟨e₁.map_target hy.1, hy.2⟩
  simpa only [restr_eq_of_source_subset hsub] using
    symm_trans_trans_symm_trans_eqOnSource_preimage e₁ e₂ e₃

/-- Without the overlap inclusion `e₁.source ∩ e₃.source ⊆ e₂.source`, the composite transition
`(e₁.symm.trans e₂).trans (e₂.symm.trans e₃)` need not be source-equivalent to `e₁.symm.trans e₃`,
witnessed by identity charts on `{0, 1}`, `{0}`, and `{0, 1}` in `ℤ`. -/
theorem not_eqOnSource_triple_ofSet_int :
    ¬ (((PartialEquiv.ofSet ({0, 1} : Set ℤ)).symm.trans
          (PartialEquiv.ofSet ({0} : Set ℤ))).trans
        ((PartialEquiv.ofSet ({0} : Set ℤ)).symm.trans
          (PartialEquiv.ofSet ({0, 1} : Set ℤ))) ≈
      (PartialEquiv.ofSet ({0, 1} : Set ℤ)).symm.trans
        (PartialEquiv.ofSet ({0, 1} : Set ℤ))) := by
  intro h
  have hmem : (1 : ℤ) ∈
      ((PartialEquiv.ofSet ({0, 1} : Set ℤ)).symm.trans
        (PartialEquiv.ofSet ({0, 1} : Set ℤ))).source := by
    simp
  rw [← h.source_eq] at hmem
  simp at hmem

end TripleCocycle

section AtlasImage

variable {α β δ ι : Type*}

/-- For any family of partial equivalences `e : ι → PartialEquiv α β` and any map `f : α → δ`,
the image under `f` of the part of `s` covered by `⋃ i, (e i).source` decomposes as the union of
the coordinate images `(f ∘ (e i).symm) '' (e i '' ((e i).source ∩ s))`. -/
theorem image_inter_iUnion_source_eq_iUnion_comp_symm_image (f : α → δ)
    (e : ι → PartialEquiv α β) (s : Set α) :
    f '' (s ∩ ⋃ i, (e i).source) =
      ⋃ i, (f ∘ (e i).symm) '' (e i '' ((e i).source ∩ s)) := by
  have hcomp (i : ι) :
      (f ∘ (e i).symm) '' (e i '' ((e i).source ∩ s)) = f '' ((e i).source ∩ s) := by
    rw [Set.image_comp, (e i).symm_image_image_of_subset_source Set.inter_subset_left]
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iUnion, hcomp]
  constructor
  · rintro ⟨x, ⟨hxs, i, hxe⟩, rfl⟩
    exact ⟨i, x, ⟨hxe, hxs⟩, rfl⟩
  · rintro ⟨i, x, ⟨hxe, hxs⟩, rfl⟩
    exact ⟨x, ⟨hxs, i, hxe⟩, rfl⟩

/-- **Atlas image decomposition.** If a subset `s : Set α` is covered by the sources of a family
of partial equivalences `e : ι → PartialEquiv α β`, then `f '' s` is the union of the coordinate
images `(f ∘ (e i).symm) '' (e i '' ((e i).source ∩ s))`. -/
theorem image_eq_iUnion_comp_symm_image (f : α → δ) (e : ι → PartialEquiv α β) {s : Set α}
    (hs : s ⊆ ⋃ i, (e i).source) :
    f '' s = ⋃ i, (f ∘ (e i).symm) '' (e i '' ((e i).source ∩ s)) := by
  conv_lhs => rw [← Set.inter_eq_self_of_subset_left hs]
  exact image_inter_iUnion_source_eq_iUnion_comp_symm_image f e s

end AtlasImage

end PartialEquiv
