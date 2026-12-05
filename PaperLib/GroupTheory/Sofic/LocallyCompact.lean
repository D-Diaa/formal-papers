/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Sofic.PartialAction
public import PaperLib.Topology.Algebra.SemidirectProduct

import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Locally Compact Sofic Groups, Sofic Approximation Sequences, and Unimodularity

Following Bowen and Burton (2023) and Bowen (2024, Section 2), this module builds on
`PaperLib.GroupTheory.Sofic.PartialAction` to develop local sofic approximations and locally
compact sofic groups, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Good-point loci and interior shrinkage**: good-point sets `M[U]` with antitonicity and
   open-interior shrinkage (`PartialLeftAction.goodSet`, `PartialLeftAction.goodSet_anti`,
   `PartialLeftAction.goodSet_subset_interior_goodSet`, `LocalGSpace.goodSet`).
2. **Local sofic approximations and sequences**: `(U, ε)`-sofic approximations and bundled
   approximation sequences (`PartialLeftAction.IsLocalSoficApprox`, `LcSoficApprox`,
   `Group.IsLcSofic`), independence of the choice of right-Haar measure, and volume divergence for
   non-compact Hausdorff groups (`LcSoficApprox.tendsto_vol_atTop_of_not_compactSpace`).
3. **Bowen–Burton unimodularity theorem**: every locally compact second-countable Hausdorff sofic
   group has trivial modular character and equal left and right Haar measures
   (`LcSoficApprox.modularCharacter_eq_one`, `Group.unimodular_of_isLcSofic`).
4. **Positive and negative witnesses**: compact second-countable Hausdorff groups (in particular
   `Circle`) are locally compact sofic, whereas the `1`-dimensional real affine (`ax + b`) group
   is non-unimodular and hence not locally compact sofic (`Group.isLcSofic_of_compactSpace`,
   `Group.isLcSofic_circle`, `Group.not_isLcSofic_affineGroup`).

## Main definitions

- `PartialLeftAction.goodSet`, `LocalGSpace.goodSet`: good-point locus `M[U]`.
- `PartialLeftAction.IsLocalSoficApprox`: `(U, ε)`-sofic approximation predicate (requiring
  `Nonempty M`, i.e., `0 < vol(M)`).
- `LcSoficApprox`, `LcSoficApprox.changeHaar`: bundled sofic approximation sequence and transport
  between right-Haar measures.
- `Group.IsLcSofic`: locally compact sofic group predicate.
- `PartialLeftAction.affineTwist`, `PartialLeftAction.affineGroup`,
  `PartialLeftAction.prodHomeomorphAffineGroup`, `PartialLeftAction.affineRightHaar`: the
  `1`-dimensional real affine group and its explicit right-Haar measure.

## Main results

- `PartialLeftAction.goodSet_anti`, `PartialLeftAction.goodSet_subset_interior_goodSet`,
  `LocalGSpace.goodSet_anti`, `LocalGSpace.goodSet_subset_interior_goodSet`: antitonicity and
  open-interior shrinkage for good-point loci.
- `PartialLeftAction.isLocalSoficApprox_iff_of_rightHaar`,
  `Group.isLcSofic_iff_nonempty_lcSoficApprox`: invariance under changing right-Haar measure.
- `LcSoficApprox.eventually_compact_subset_U`, `LcSoficApprox.eventually_interior_goodSet`,
  `LcSoficApprox.tendsto_vol_atTop_of_not_compactSpace`: asymptotic exhaustion, interior
  good-point concentration, and volume divergence in the non-compact case.
- `LcSoficApprox.modularCharacter_eq_one`, `LcSoficApprox.isMulLeftInvariant`,
  `Group.IsLcSofic.modularCharacter_eq_one`, `Group.IsLcSofic.isMulRightInvariant`,
  `Group.IsLcSofic.isMulLeftInvariant_of_rightHaar`, `Group.unimodular_of_isLcSofic`:
  Bowen–Burton unimodularity for locally compact sofic groups.
- `Group.isLcSofic_of_compactSpace`, `Group.isLcSofic_circle`,
  `PartialLeftAction.circle_isLocalSoficApprox`, `Group.not_isLcSofic_affineGroup`: compact and
  non-unimodular witnesses.

## References

- V. Capraro and M. Lupini, *Introduction to Sofic and Hyperlinear Groups and Connes' Embedding
  Conjecture*, Springer, 2015, ISBN 9783319193328, doi:10.1007/978-3-319-19333-5.
- G. B. Folland, *A Course in Abstract Harmonic Analysis*, Chapman and Hall/CRC, 2015,
  ISBN 9780429154690, doi:10.1201/b19172.
- L. Bowen, *Measure conjugacy invariants for actions of countable sofic groups*,
  J. Amer. Math. Soc. **23** (2010), 217–245, doi:10.1090/s0894-0347-09-00637-7.
- V. G. Pestov, *Hyperlinear and sofic groups: a brief guide*, Bull. Symbolic Logic **14** (2008),
  449–480, doi:10.2178/bsl/1231081461.

## Tags

sofic group, locally compact group, partial action, Haar measure, modular character, unimodular
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Good-Point Sets and Open-Neighborhood Interior Shrinkage -/

namespace PartialLeftAction

section GoodSet

variable {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M]

/-- The good-point set `M[U]` where every `g, h ∈ U` with `g * h ∈ U` acts associatively on `p`
and `g ↦ α.act g p` is a homeomorphism from `U` onto an open neighborhood of `p`. -/
@[expose] def goodSet (α : PartialLeftAction G M) (U : Set G) : Set M :=
  {p : M |
    (∀ g ∈ U, (g, p) ∈ α.dom) ∧
    (∀ g ∈ U, ∀ h ∈ U, g * h ∈ U →
      (g, α.act h p) ∈ α.dom ∧ α.act g (α.act h p) = α.act (g * h) p) ∧
    ∃ (V : Set M) (e : U ≃ₜ V),
      IsOpen V ∧ p ∈ V ∧ ∀ (g : G) (hg : g ∈ U), (e ⟨g, hg⟩ : M) = α.act g p}

/-- Definitional unfolding of `PartialLeftAction.goodSet`. -/
theorem goodSet_def (α : PartialLeftAction G M) (U : Set G) :
    α.goodSet U =
      {p : M |
        (∀ g ∈ U, (g, p) ∈ α.dom) ∧
        (∀ g ∈ U, ∀ h ∈ U, g * h ∈ U →
          (g, α.act h p) ∈ α.dom ∧ α.act g (α.act h p) = α.act (g * h) p) ∧
        ∃ (V : Set M) (e : U ≃ₜ V),
          IsOpen V ∧ p ∈ V ∧ ∀ (g : G) (hg : g ∈ U), (e ⟨g, hg⟩ : M) = α.act g p} := rfl

@[simp, grind =]
theorem mem_goodSet_iff (α : PartialLeftAction G M) (U : Set G) (p : M) :
    p ∈ α.goodSet U ↔
      (∀ g ∈ U, (g, p) ∈ α.dom) ∧
      (∀ g ∈ U, ∀ h ∈ U, g * h ∈ U →
        (g, α.act h p) ∈ α.dom ∧ α.act g (α.act h p) = α.act (g * h) p) ∧
      ∃ (V : Set M) (e : U ≃ₜ V),
        IsOpen V ∧ p ∈ V ∧ ∀ (g : G) (hg : g ∈ U), (e ⟨g, hg⟩ : M) = α.act g p := Iff.rfl

/-- Whenever `g ∈ U`, every point of `α.goodSet U` lies in `α.sliceDom g`. -/
theorem goodSet_subset_sliceDom (α : PartialLeftAction G M) {U : Set G} {g : G} (hg : g ∈ U) :
    α.goodSet U ⊆ α.sliceDom g := fun _ hp ↦ hp.1 g hg

/-- When `U` is an open neighborhood of `1`, `p ∈ α.goodSet U` is equivalent to partial
associativity on `U` plus existence of a chart `c : α.Chart p` with `c.rng = U`. -/
theorem mem_goodSet_iff_chart {α : PartialLeftAction G M} {U : Set G} (hU : IsOpen U)
    (h1U : (1 : G) ∈ U) (p : M) :
    p ∈ α.goodSet U ↔
      (∀ g ∈ U, ∀ h ∈ U, g * h ∈ U →
        (h, p) ∈ α.dom ∧ (g, α.act h p) ∈ α.dom ∧ (g * h, p) ∈ α.dom ∧
          α.act g (α.act h p) = α.act (g * h) p) ∧
      ∃ c : α.Chart p, c.rng = U :=
  ⟨fun ⟨hdom, hmul, V, e, hV, hpV, he⟩ ↦ ⟨fun g hg h hh hgh ↦
      ⟨hdom h hh, (hmul g hg h hh hgh).1, hdom (g * h) hgh, (hmul g hg h hh hgh).2⟩,
      ⟨⟨V, U, e.symm, hV, hU, hpV, h1U, hdom, he⟩, rfl⟩⟩,
    by rintro ⟨hmul, c, rfl⟩
       exact ⟨c.act_mem, fun g hg h hh hgh ↦ ⟨(hmul g hg h hh hgh).2.1, (hmul g hg h hh hgh).2.2.2⟩,
         c.dom, c.toHomeomorph.symm, c.isOpen_dom, c.mem_dom, c.symm_eq⟩⟩

end GoodSet

private def restrictSubHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U S : Set X} {V : Set Y} (e : U ≃ₜ V) (hSU : S ⊆ U) :
    S ≃ₜ Subtype.val '' (e '' (Subtype.val ⁻¹' S)) :=
  let hsub_V : ∀ z : Subtype.val '' (e '' (Subtype.val ⁻¹' S)), z.1 ∈ V := by
    rintro ⟨_, y, _, rfl⟩; exact y.2
  let hmem_S : ∀ z : Subtype.val '' (e '' (Subtype.val ⁻¹' S)),
      (e.symm ⟨z.1, hsub_V z⟩ : X) ∈ S := by
    rintro ⟨_, _, ⟨u, huS, rfl⟩, rfl⟩
    have hy : (⟨(e u : Y), (e u).2⟩ : V) = e u := rfl
    rw [hy, e.symm_apply_apply]; exact huS
  { toFun := fun s ↦
      ⟨(e ⟨s.1, hSU s.2⟩ : Y), ⟨e ⟨s.1, hSU s.2⟩, ⟨⟨s.1, hSU s.2⟩, s.2, rfl⟩, rfl⟩⟩
    invFun := fun z ↦ ⟨(e.symm ⟨z.1, hsub_V z⟩ : X), hmem_S z⟩
    left_inv := fun s ↦ Subtype.ext <| by
      dsimp only; exact congrArg Subtype.val (e.symm_apply_apply ⟨s.1, hSU s.2⟩)
    right_inv := fun z ↦ Subtype.ext <| by
      dsimp only; exact congrArg Subtype.val (e.apply_symm_apply ⟨z.1, hsub_V z⟩)
    continuous_toFun :=
      (continuous_subtype_val.comp (e.continuous.comp
        (continuous_subtype_val.subtype_mk fun s : S ↦ hSU s.2))).subtype_mk _
    continuous_invFun :=
      (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk hsub_V))).subtype_mk hmem_S }

private theorem isOpen_image_subHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U S : Set X} {V : Set Y} (e : U ≃ₜ V) (hV_open : IsOpen V) (hS_open : IsOpen S) :
    IsOpen (Subtype.val '' (e '' (Subtype.val ⁻¹' S))) :=
  hV_open.isOpenMap_subtype_val _ (e.isOpenMap _ (hS_open.preimage continuous_subtype_val))

section GoodSetAnti

variable {G M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace M]

/-- Antitonicity of `goodSet` on open neighborhoods of `1 : G`: if `W ⊆ U` is an open neighborhood
of `1`, then `α.goodSet U ⊆ α.goodSet W`. -/
theorem goodSet_anti (α : PartialLeftAction G M) {U W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W)
    (hWU : W ⊆ U) : α.goodSet U ⊆ α.goodSet W := by
  rintro p ⟨hdom, hmul, V, e, hV_open, _, he⟩
  refine ⟨fun g hg ↦ hdom g (hWU hg),
    fun g hg h hh hgh ↦ hmul g (hWU hg) h (hWU hh) (hWU hgh),
    Subtype.val '' (e '' (Subtype.val ⁻¹' W)), restrictSubHomeomorph e hWU,
    isOpen_image_subHomeomorph e hV_open hW,
    ⟨e ⟨1, hWU h1W⟩, ⟨⟨1, hWU h1W⟩, h1W, rfl⟩, (he 1 (hWU h1W)).trans (α.act_one p)⟩,
    fun g hg ↦ he g (hWU hg)⟩

/-- Open-interior shrinkage for `goodSet`: if `W` and `V₀` are open neighborhoods of `1 : G` with
`W * V₀ ⊆ U`, then `α.goodSet U ⊆ interior (α.goodSet W)`. -/
theorem goodSet_subset_interior_goodSet [IsTopologicalGroup G] (α : PartialLeftAction G M)
    {W V₀ U : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) (hV₀ : IsOpen V₀)
    (h1V₀ : (1 : G) ∈ V₀) (hWV₀ : W * V₀ ⊆ U) :
    α.goodSet U ⊆ interior (α.goodSet W) := by
  have hV₀U : V₀ ⊆ U := fun v hv ↦ hWV₀ (by simpa only [one_mul] using Set.mul_mem_mul h1W hv)
  have hWU : W ⊆ U := fun g hg ↦ hWV₀ (by simpa only [mul_one] using Set.mul_mem_mul hg h1V₀)
  rintro p ⟨_, hmul, V, e, hV_open, _, he⟩
  refine mem_interior.mpr ⟨Subtype.val '' (e '' (Subtype.val ⁻¹' V₀)), ?_,
    isOpen_image_subHomeomorph e hV_open hV₀,
    ⟨e ⟨1, hV₀U h1V₀⟩, ⟨⟨1, hV₀U h1V₀⟩, h1V₀, rfl⟩, (he 1 (hV₀U h1V₀)).trans (α.act_one p)⟩⟩
  rintro _ ⟨_, ⟨⟨v, hvU⟩, hvV₀, rfl⟩, rfl⟩; rw [he v hvU]
  have hact_W : ∀ g ∈ W, (g, α.act v p) ∈ α.dom ∧ α.act g (α.act v p) = α.act (g * v) p :=
    fun g hg ↦ hmul g (hWU hg) v hvU (hWV₀ (Set.mul_mem_mul hg hvV₀))
  refine ⟨fun g hg ↦ (hact_W g hg).1, fun g hg h hh hgh ↦ ?_, ?_⟩
  · have hhv := hact_W h hh; have hghv := hact_W (g * h) hgh
    have assoc := hmul g (hWU hg) (h * v) (hWV₀ (Set.mul_mem_mul hh hvV₀))
      (by rw [← mul_assoc]; exact hWV₀ (Set.mul_mem_mul hgh hvV₀))
    rw [hhv.2]; exact ⟨assoc.1, by rw [assoc.2, ← mul_assoc, hghv.2]⟩
  · let Wv : Set G := (· * v) '' W
    have hWv_open : IsOpen Wv := (Homeomorph.mulRight v).isOpenMap W hW
    have hWv_sub : Wv ⊆ U := by rintro _ ⟨g, hg, rfl⟩; exact hWV₀ (Set.mul_mem_mul hg hvV₀)
    let mulRightHomeo : W ≃ₜ Wv :=
      { toFun := fun g ↦ ⟨g.1 * v, ⟨g.1, g.2, rfl⟩⟩
        invFun := fun u ↦ ⟨u.1 * v⁻¹, by
          rcases u.2 with ⟨g, hg, hEq⟩; dsimp only at hEq; rw [← hEq, mul_inv_cancel_right]
          exact hg⟩
        left_inv := fun g ↦ Subtype.ext (mul_inv_cancel_right g.1 v)
        right_inv := fun u ↦ Subtype.ext (inv_mul_cancel_right u.1 v)
        continuous_toFun := continuous_induced_rng.mpr <|
          (continuous_mul_const v).comp continuous_subtype_val
        continuous_invFun := continuous_induced_rng.mpr <|
          (continuous_mul_const v⁻¹).comp continuous_subtype_val }
    refine ⟨Subtype.val '' (e '' (Subtype.val ⁻¹' Wv)),
      mulRightHomeo.trans (restrictSubHomeomorph e hWv_sub),
      isOpen_image_subHomeomorph e hV_open hWv_open,
      ⟨e ⟨v, hvU⟩, ⟨⟨v, hvU⟩, ⟨1, h1W, one_mul v⟩, rfl⟩, he v hvU⟩, fun g hg ↦ ?_⟩
    change (e ⟨g * v, hWv_sub ⟨g, hg, rfl⟩⟩ : M) = α.act g (α.act v p)
    rw [he (g * v) (hWv_sub ⟨g, hg, rfl⟩), (hact_W g hg).2]

end GoodSetAnti

end PartialLeftAction

namespace LocalGSpace

section GoodSet

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] (M : LocalGSpace.{u, v} G)

/-- The good-point set `M[U]` of a bundled `LocalGSpace`. -/
@[expose] def goodSet (U : Set G) : Set M := M.action.goodSet U

/-- Definitional unfolding of `LocalGSpace.goodSet`. -/
theorem goodSet_def (U : Set G) : M.goodSet U = M.action.goodSet U := rfl

@[simp, grind =]
theorem mem_goodSet_iff (U : Set G) (p : M) :
    p ∈ M.goodSet U ↔
      (∀ g ∈ U, (g, p) ∈ M.dom) ∧
      (∀ g ∈ U, ∀ h ∈ U, g * h ∈ U →
        (g, M.act h p) ∈ M.dom ∧ M.act g (M.act h p) = M.act (g * h) p) ∧
      ∃ (V : Set M) (e : U ≃ₜ V),
        IsOpen V ∧ p ∈ V ∧ ∀ (g : G) (hg : g ∈ U), (e ⟨g, hg⟩ : M) = M.act g p := Iff.rfl

/-- Whenever `g ∈ U`, every point of `M.goodSet U` belongs to `M.sliceDom g`. -/
theorem goodSet_subset_sliceDom {U : Set G} {g : G} (hg : g ∈ U) :
    M.goodSet U ⊆ M.sliceDom g :=
  M.action.goodSet_subset_sliceDom hg

/-- Antitonicity of `M.goodSet` on open neighborhoods of `1 : G`. -/
theorem goodSet_anti {U W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) (hWU : W ⊆ U) :
    M.goodSet U ⊆ M.goodSet W :=
  M.action.goodSet_anti hW h1W hWU

/-- Open-interior shrinkage `M.goodSet U ⊆ interior (M.goodSet W)` whenever `W * V₀ ⊆ U`. -/
theorem goodSet_subset_interior_goodSet [IsTopologicalGroup G] {W V₀ U : Set G}
    (hW : IsOpen W) (h1W : (1 : G) ∈ W) (hV₀ : IsOpen V₀) (h1V₀ : (1 : G) ∈ V₀)
    (hWV₀ : W * V₀ ⊆ U) :
    M.goodSet U ⊆ interior (M.goodSet W) :=
  M.action.goodSet_subset_interior_goodSet hW h1W hV₀ h1V₀ hWV₀

end GoodSet

end LocalGSpace

/-! ### 2. Local Sofic Approximations and Approximation Sequences -/

namespace PartialLeftAction

section LocalSoficApprox

variable {G M : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M]

/-- A homogeneous local `G`-space `(M, α)` is a *(U, ε)-sofic approximation* to `G` relative to a
right-Haar measure `μR` if `U` is pre-compact and open, `ε > 0`, `M` is nonempty of finite volume,
and `(1 - ε) * vol(M) ≤ vol(M[U])`. -/
@[expose] def IsLocalSoficApprox (α : PartialLeftAction G M) (hα : α.IsHomogeneous) (μR : Measure G)
    (U : Set G) (ε : ℝ) : Prop :=
  IsOpen U ∧ IsCompact (closure U) ∧ 0 < ε ∧ Nonempty M ∧
    α.canonicalVol hα μR Set.univ < ⊤ ∧
    (1 - ε) * (α.canonicalVol hα μR Set.univ).toReal ≤
      (α.canonicalVol hα μR (α.goodSet U)).toReal

/-- Definitional characterization of `PartialLeftAction.IsLocalSoficApprox`. -/
theorem isLocalSoficApprox_iff (α : PartialLeftAction G M) (hα : α.IsHomogeneous) (μR : Measure G)
    (U : Set G) (ε : ℝ) :
    α.IsLocalSoficApprox hα μR U ε ↔
      IsOpen U ∧ IsCompact (closure U) ∧ 0 < ε ∧ Nonempty M ∧
        α.canonicalVol hα μR Set.univ < ⊤ ∧
        (1 - ε) * (α.canonicalVol hα μR Set.univ).toReal ≤
          (α.canonicalVol hα μR (α.goodSet U)).toReal := Iff.rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [BorelSpace G] [BorelSpace M]

private theorem rightHaar_eq_haarScalarFactor_smul (μR₁ μR₂ : Measure G)
    [μR₁.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR₁] [IsFiniteMeasureOnCompacts μR₁]
    [μR₂.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR₂] [IsFiniteMeasureOnCompacts μR₂] :
    ∃ c : ℝ≥0, 0 < c ∧ μR₂ = c • μR₁ := by
  let ν₁ : Measure G := μR₁.inv; let ν₂ : Measure G := μR₂.inv
  have : ν₁.IsHaarMeasure := {}; have : ν₂.IsHaarMeasure := {}
  have : ν₁.Regular := inferInstance; have : ν₂.Regular := inferInstance
  refine ⟨Measure.haarScalarFactor ν₂ ν₁, Measure.haarScalarFactor_pos_of_isHaarMeasure ν₂ ν₁, ?_⟩
  have hν : ν₂ = Measure.haarScalarFactor ν₂ ν₁ • ν₁ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular ν₂ ν₁
  ext S hS; simpa [ν₁, ν₂, Measure.inv_apply, hS] using congrArg (fun ν : Measure G ↦ ν S⁻¹) hν

/-- On a locally compact second-countable Hausdorff group `G`, `IsLocalSoficApprox` is independent
of the choice of right-Haar measure `μR`. -/
theorem isLocalSoficApprox_iff_of_rightHaar
    (α : PartialLeftAction G M) (hα : α.IsHomogeneous) (μR₁ μR₂ : Measure G)
    [μR₁.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR₁] [IsFiniteMeasureOnCompacts μR₁]
    [μR₂.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR₂] [IsFiniteMeasureOnCompacts μR₂]
    (U : Set G) (ε : ℝ) :
    α.IsLocalSoficApprox hα μR₁ U ε ↔ α.IsLocalSoficApprox hα μR₂ U ε := by
  suffices himp : ∀ (μ₁ μ₂ : Measure G)
      [μ₁.IsMulRightInvariant] [Measure.IsOpenPosMeasure μ₁] [IsFiniteMeasureOnCompacts μ₁]
      [μ₂.IsMulRightInvariant] [Measure.IsOpenPosMeasure μ₂] [IsFiniteMeasureOnCompacts μ₂],
      α.IsLocalSoficApprox hα μ₁ U ε → α.IsLocalSoficApprox hα μ₂ U ε from
    ⟨himp μR₁ μR₂, himp μR₂ μR₁⟩
  intro μ₁ μ₂ _ _ _ _ _ _ ⟨hU_open, hU_comp, hε, hM, hfin, hbound⟩
  obtain ⟨c, hc_pos, hμ_eq⟩ := rightHaar_eq_haarScalarFactor_smul μ₁ μ₂
  have hvol_eq : α.canonicalVol hα μ₂ = c • α.canonicalVol hα μ₁ := by
    rw [hμ_eq, α.canonicalVol_smul hα μ₁ c]
  have hc_real : 0 < (c : ℝ) := by exact_mod_cast hc_pos
  refine ⟨hU_open, hU_comp, hε, hM, ?_, ?_⟩
  · rw [hvol_eq, smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfin
  · rw [hvol_eq, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    nlinarith

end LocalSoficApprox

end PartialLeftAction

section BundledSoficApprox

universe u v

/-- A bundled locally compact sofic approximation sequence `(U_i, ε_i, M_i)` to a locally compact
group `G` equipped with right-Haar measure `μR`. -/
structure LcSoficApprox (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μR : Measure G) [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR]
    [IsFiniteMeasureOnCompacts μR] where
  /-- The sequence of open pre-compact subsets exhausting `G`. -/
  U : ℕ → Set G
  /-- The sequence of approximation tolerances converging to `0`. -/
  ε : ℕ → ℝ
  /-- The sequence of approximating homogeneous local `G`-spaces. -/
  space : ℕ → LocalGSpace.{u, v} G
  /-- Monotonicity `U_i ⊆ U_j` for `i ≤ j`. -/
  mono_U : Monotone U
  /-- Exhaustion `⋃ i, U_i = G`. -/
  iUnion_U : (⋃ i, U i) = Set.univ
  /-- Antitonicity `ε_j ≤ ε_i` for `i ≤ j`. -/
  anti_ε : Antitone ε
  /-- Convergence `ε_i → 0` as `i → ∞`. -/
  tendsto_ε : Filter.Tendsto ε Filter.atTop (𝓝 0)
  /-- Each `space i` is a `(U_i, ε_i)`-sofic approximation to `G`. -/
  isApprox : ∀ i, (space i).action.IsLocalSoficApprox (space i).isHomogeneous μR (U i) (ε i)

namespace LcSoficApprox

section BasicHelpers

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μR : Measure G} [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR]
  [IsFiniteMeasureOnCompacts μR] (S : LcSoficApprox.{u, v} G μR)

/-- Each `S.U i` in a sofic approximation sequence is open in `G`. -/
theorem U_isOpen (i : ℕ) : IsOpen (S.U i) := (S.isApprox i).1

/-- Each `S.U i` in a sofic approximation sequence has compact closure in `G`. -/
theorem isCompact_closure_U (i : ℕ) : IsCompact (closure (S.U i)) := (S.isApprox i).2.1

/-- Each error parameter `S.ε i` is strictly positive. -/
theorem ε_pos (i : ℕ) : 0 < S.ε i := (S.isApprox i).2.2.1

/-- Every approximating local `G`-space `S.space i` has finite total canonical volume. -/
theorem vol_univ_lt_top (i : ℕ) : (S.space i).vol μR Set.univ < ⊤ := by
  rw [LocalGSpace.vol_def]; exact (S.isApprox i).2.2.2.2.1

/-- Every approximating local `G`-space `S.space i` has nonzero total canonical volume. -/
theorem vol_univ_ne_zero (i : ℕ) : (S.space i).vol μR Set.univ ≠ 0 :=
  ((S.space i).vol_univ_pos μR).ne'

/-- Finite-measure instance on `(S.space i).vol μR`. -/
instance isFiniteMeasure_vol (i : ℕ) : IsFiniteMeasure ((S.space i).vol μR) :=
  ⟨S.vol_univ_lt_top i⟩

/-- Volume lower bound `(1 - ε_i) * vol(M_i) ≤ vol(M_i[U_i])` at index `i`. -/
theorem goodSet_vol_bound (i : ℕ) :
    (1 - S.ε i) * ((S.space i).vol μR Set.univ).toReal ≤
      ((S.space i).vol μR ((S.space i).goodSet (S.U i))).toReal := by
  rw [LocalGSpace.vol_def, LocalGSpace.goodSet_def]; exact (S.isApprox i).2.2.2.2.2

/-- Every compact subset `K ⊆ G` is eventually contained in `S.U i`. -/
theorem eventually_compact_subset_U {K : Set G} (hK : IsCompact K) :
    ∀ᶠ i in atTop, K ⊆ S.U i := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover S.U S.U_isOpen (by rw [S.iUnion_U]; exact subset_univ K)
  refine Filter.eventually_atTop.mpr ⟨t.sup id, fun j hj ↦ ht.trans ?_⟩
  exact Set.iUnion₂_subset fun i hi ↦ S.mono_U ((Finset.le_sup (f := id) hi).trans hj)

/-- For every pre-compact open neighborhood `W` of `1 : G` and every `δ > 0`, eventually in `i`,
`interior ((S.space i).goodSet W)` has measure at least `(1 - δ) * vol(M_i)` and its complement has
measure at most `δ * vol(M_i)`. -/
theorem eventually_interior_goodSet {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W)
    (hW_comp : IsCompact (closure W)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop,
      (1 - δ) * ((S.space i).vol μR Set.univ).toReal ≤
        ((S.space i).vol μR (interior ((S.space i).goodSet W))).toReal ∧
      ((S.space i).vol μR (interior ((S.space i).goodSet W))ᶜ).toReal ≤
        δ * ((S.space i).vol μR Set.univ).toReal := by
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have h1V₀ : (1 : G) ∈ interior K₀ := mem_interior_iff_mem_nhds.mpr hK₀_nhds
  filter_upwards [S.eventually_compact_subset_U (hW_comp.mul hK₀_comp),
    (tendsto_order.mp S.tendsto_ε).2 δ hδ] with i hi_sub hi_ε
  let Mi := S.space i; let voli := Mi.vol μR
  have hgood_sub : Mi.goodSet (S.U i) ⊆ interior (Mi.goodSet W) :=
    Mi.goodSet_subset_interior_goodSet hW h1W isOpen_interior h1V₀
      ((Set.mul_subset_mul subset_closure interior_subset).trans hi_sub)
  have h1 : (1 - δ) * (voli Set.univ).toReal ≤ (voli (interior (Mi.goodSet W))).toReal :=
    (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg).trans
      ((S.goodSet_vol_bound i).trans
        (ENNReal.toReal_mono (measure_ne_top voli _) (measure_mono hgood_sub)))
  have hadd : (voli (interior (Mi.goodSet W))).toReal +
      (voli (interior (Mi.goodSet W))ᶜ).toReal = (voli Set.univ).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top voli _) (measure_ne_top voli _),
      measure_add_measure_compl isOpen_interior.measurableSet]
  exact ⟨h1, by linarith⟩

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem exists_pairwiseDisjoint_mulRight_finset
    (hnc : ¬ CompactSpace G) {V₀ : Set G} (h1V₀ : (1 : G) ∈ V₀)
    (hV₀_comp : IsCompact (closure V₀)) (n : ℕ) :
    ∃ F : Finset G, (1 : G) ∈ F ∧ F.card = n + 1 ∧
      (F : Set G).PairwiseDisjoint (fun x ↦ (· * x) '' V₀) := by
  let L : Set G := (closure V₀)⁻¹ * closure V₀
  have hL_comp : IsCompact L := hV₀_comp.inv.mul hV₀_comp
  have hex_disj : ∀ F : Finset G, ∃ y : G,
      ∀ x ∈ F, Disjoint ((· * x) '' V₀) ((· * y) '' V₀) := fun F ↦ by
    by_contra hno; push Not at hno
    have huniv : (⋃ x ∈ F, (· * x) '' L) = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
      obtain ⟨x, hxF, hnd⟩ := hno y
      obtain ⟨z, ⟨u, huV₀, rfl⟩, ⟨v, hvV₀, hv_eq⟩⟩ := Set.not_disjoint_iff.mp hnd
      dsimp only at hv_eq
      exact Set.mem_biUnion hxF ⟨v⁻¹ * u,
        Set.mul_mem_mul (Set.inv_mem_inv.mpr (subset_closure hvV₀)) (subset_closure huV₀),
        by dsimp only; rw [mul_assoc, ← hv_eq, inv_mul_cancel_left]⟩
    exact hnc ⟨huniv ▸ F.isCompact_biUnion fun x _ ↦ hL_comp.image (continuous_mul_const x)⟩
  induction n with
  | zero => exact ⟨{1}, Finset.mem_singleton_self 1, Finset.card_singleton 1, by simp⟩
  | succ k ih =>
    obtain ⟨F, h1F, hcard, hdisj⟩ := ih
    obtain ⟨y, hy⟩ := hex_disj F
    have hyF : y ∉ F := fun hy_mem ↦
      Set.disjoint_left.mp (hy y hy_mem) ⟨1, h1V₀, rfl⟩ ⟨1, h1V₀, rfl⟩
    classical
    exact ⟨insert y F, Finset.mem_insert_of_mem h1F,
      by rw [Finset.card_insert_of_notMem hyF, hcard],
      by rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
         exact ⟨hdisj, fun x hxF _ ↦ (hy x hxF).symm⟩⟩

/-- When `G` is Hausdorff and non-compact, the canonical volumes `vol(M_i)` tend to `+∞`. -/
theorem tendsto_vol_atTop_of_not_compactSpace [T2Space G] (hnc : ¬ CompactSpace G) :
    Filter.Tendsto (fun i ↦ ((S.space i).vol μR Set.univ).toReal) Filter.atTop Filter.atTop := by
  -- Step 1: Choose a pre-compact open neighborhood `V₀` of `1` with `0 < μR V₀ < ∞`.
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let V₀ : Set G := interior K₀
  have h1V₀ : (1 : G) ∈ V₀ := mem_interior_iff_mem_nhds.mpr hK₀_nhds
  have hV₀_comp : IsCompact (closure V₀) :=
    hK₀_comp.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hK₀_comp.isClosed)
  have hV₀_pos : 0 < (μR V₀).toReal :=
    ENNReal.toReal_pos (isOpen_interior.measure_pos μR ⟨1, h1V₀⟩).ne'
      ((measure_mono interior_subset).trans_lt hK₀_comp.measure_lt_top).ne
  -- Step 2: Pack `n + 1` disjoint right-translates of `V₀` exceeding any target bound `B`.
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (B / (μR V₀).toReal))
  obtain ⟨F, h1F, hcard, hdisj⟩ :=
    exists_pairwiseDisjoint_mulRight_finset hnc h1V₀ hV₀_comp n
  let W : Set G := ⋃ x ∈ F, (· * x) '' V₀
  have hW_open : IsOpen W :=
    isOpen_biUnion fun x _ ↦ (Homeomorph.mulRight x).isOpenMap V₀ isOpen_interior
  have h1W : (1 : G) ∈ W := Set.mem_biUnion h1F ⟨1, h1V₀, mul_one 1⟩
  have hKW_comp : IsCompact (⋃ x ∈ F, (· * x) '' closure V₀) :=
    F.isCompact_biUnion fun x _ ↦ hV₀_comp.image (continuous_mul_const x)
  have hW_comp : IsCompact (closure W) := hKW_comp.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.iUnion₂_mono fun _ _ ↦ Set.image_mono subset_closure) hKW_comp.isClosed)
  have hμW : μR W = (n + 1 : ℕ) * μR V₀ := by
    rw [measure_biUnion_finset hdisj fun x _ ↦
      ((Homeomorph.mulRight x).isOpenMap V₀ isOpen_interior).measurableSet]
    have htr : ∀ x : G, μR ((· * x) '' V₀) = μR V₀ := fun x ↦ by
      rw [show (· * x) '' V₀ = (· * x⁻¹) ⁻¹' V₀ from Set.ext fun z ↦
        ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu, fun hz ↦ ⟨z * x⁻¹, hz, by simp⟩⟩,
        measure_preimage_mul_right]
    rw [Finset.sum_congr rfl fun x _ ↦ htr x, Finset.sum_const, hcard, nsmul_eq_mul]
  filter_upwards [S.eventually_interior_goodSet hW_open h1W hW_comp (by norm_num : (0 : ℝ) < 1 / 2)]
    with i ⟨hi_lb, _⟩
  let Mi := S.space i; let voli := Mi.vol μR
  have hvol_pos : 0 < (voli Set.univ).toReal :=
    ENNReal.toReal_pos (S.vol_univ_ne_zero i) (S.vol_univ_lt_top i).ne
  have hint_pos : 0 < (voli (interior (Mi.goodSet W))).toReal := by linarith
  obtain ⟨p, hp_int⟩ := (Set.nonempty_iff_ne_empty (s := interior (Mi.goodSet W))).mpr fun h0 ↦ by
    rw [h0, measure_empty, ENNReal.toReal_zero] at hint_pos; exact lt_irrefl 0 hint_pos
  obtain ⟨_, c, hc_rng⟩ :=
    (PartialLeftAction.mem_goodSet_iff_chart hW_open h1W p).mp (interior_subset hp_int)
  have hdom_vol : voli c.dom = μR W := by
    dsimp only [voli]
    rw [LocalGSpace.vol_def,
      PartialLeftAction.canonicalVol_chart_apply_act Mi.action Mi.isHomogeneous μR c Set.Subset.rfl,
      show {g : G | g ∈ c.rng ∧ Mi.action.act g p ∈ c.dom} = W from Set.ext fun g ↦
        ⟨fun h ↦ hc_rng ▸ h.1, fun hg ↦ ⟨hc_rng.symm ▸ hg,
          by rw [← c.symm_eq g (hc_rng.symm ▸ hg)]; exact (c.toHomeomorph.symm _).2⟩⟩]
  have hle_univ : (μR W).toReal ≤ (voli Set.univ).toReal := hdom_vol ▸
    ENNReal.toReal_mono (measure_ne_top voli _) (measure_mono (Set.subset_univ c.dom))
  have hμW_real : (μR W).toReal = (n + 1 : ℝ) * (μR V₀).toReal := by
    rw [hμW, ENNReal.toReal_mul, ENNReal.toReal_natCast]; push_cast; rfl
  have hmul := (div_lt_iff₀ hV₀_pos).mp ((le_max_right 0 _).trans_lt hn)
  nlinarith

end BasicHelpers

section UnimodularityAndHaarChange

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {μR : Measure G} [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR]
  [IsFiniteMeasureOnCompacts μR]

/-- Transport an `LcSoficApprox` sequence to any other right-Haar measure `μR'` on `G`. -/
@[expose] def changeHaar (S : LcSoficApprox.{u, v} G μR) (μR' : Measure G)
    [μR'.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR'] [IsFiniteMeasureOnCompacts μR'] :
    LcSoficApprox.{u, v} G μR' where
  U := S.U
  ε := S.ε
  space := S.space
  mono_U := S.mono_U
  iUnion_U := S.iUnion_U
  anti_ε := S.anti_ε
  tendsto_ε := S.tendsto_ε
  isApprox i := (PartialLeftAction.isLocalSoficApprox_iff_of_rightHaar (S.space i).action
    (S.space i).isHomogeneous μR μR' (S.U i) (S.ε i)).mp (S.isApprox i)

private theorem modularCharacter_mul_one_sub_le_of_approx
    (M : LocalGSpace.{u, v} G) {U : Set G} {ε : ℝ}
    (happrox : M.action.IsLocalSoficApprox M.isHomogeneous μR U ε) {g : G} (hgU : g ∈ U) :
    (Measure.modularCharacter g : ℝ) * (1 - ε) ≤ 1 := by
  obtain ⟨_, _, _, _, hfin, hbound⟩ := happrox
  let vol := M.vol μR
  have hfin' : vol Set.univ < ⊤ := by dsimp only [vol]; rwa [LocalGSpace.vol_def]
  have hvol_real_pos : 0 < (vol Set.univ).toReal :=
    ENNReal.toReal_pos (M.vol_univ_pos μR).ne' hfin'.ne
  have hle_univ : (Measure.modularCharacter g : ℝ≥0∞) * vol (M.goodSet U) ≤ vol Set.univ := by
    rw [← M.vol_act_image_eq_smul μR g (M.goodSet_subset_sliceDom hgU)]
    exact measure_mono (Set.subset_univ _)
  have hreal_le : (Measure.modularCharacter g : ℝ) * (vol (M.goodSet U)).toReal ≤
      (vol Set.univ).toReal := by
    have h := ENNReal.toReal_mono hfin'.ne hle_univ
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  have hbound' : (1 - ε) * (vol Set.univ).toReal ≤ (vol (M.goodSet U)).toReal := by
    simpa only [vol, LocalGSpace.vol_def, LocalGSpace.goodSet_def] using hbound
  have h1 := (mul_le_mul_of_nonneg_left hbound' (NNReal.coe_nonneg _)).trans hreal_le
  nlinarith

private theorem modularCharacter_le_one (S : LcSoficApprox.{u, v} G μR) (g : G) :
    (Measure.modularCharacter g : ℝ) ≤ 1 := by
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (S.iUnion_U ▸ Set.mem_univ g)
  have hle_delta : ∀ δ : ℝ, 0 < δ → (Measure.modularCharacter g : ℝ) * (1 - δ) ≤ 1 := fun δ hδ ↦ by
    obtain ⟨i₁, hi₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp S.tendsto_ε).2 δ hδ)
    let i := max i₀ i₁
    have hmul := modularCharacter_mul_one_sub_le_of_approx (S.space i) (S.isApprox i)
      (S.mono_U (le_max_left i₀ i₁) hi₀)
    exact (mul_le_mul_of_nonneg_left (by linarith [hi₁ i (le_max_right i₀ i₁)])
      (NNReal.coe_nonneg _)).trans hmul
  by_contra hgt; push Not at hgt
  set Δ : ℝ := (Measure.modularCharacter g : ℝ)
  have hΔpos : 0 < Δ := by linarith
  have hbad := hle_delta ((Δ - 1) / (2 * Δ)) (by positivity)
  have heq : Δ * (1 - (Δ - 1) / (2 * Δ)) = (Δ + 1) / 2 := by
    have := hΔpos.ne'; field_simp; ring
  linarith

/-- Any group `G` admitting a sofic approximation sequence `S : LcSoficApprox G μR` has trivial
modular character. -/
theorem modularCharacter_eq_one (S : LcSoficApprox.{u, v} G μR) (g : G) :
    Measure.modularCharacter g = 1 := by
  have h1 := S.modularCharacter_le_one g; have h2 := S.modularCharacter_le_one g⁻¹
  have hmul : (Measure.modularCharacter g : ℝ) * (Measure.modularCharacter g⁻¹ : ℝ) = 1 := by
    exact_mod_cast (show Measure.modularCharacter g * Measure.modularCharacter g⁻¹ = 1 by
      rw [← map_mul, mul_inv_cancel, map_one])
  have hpos : (0 : ℝ) < (Measure.modularCharacter g : ℝ) := Measure.modularCharacterFun_pos g
  exact NNReal.coe_injective (by simp only [NNReal.coe_one]; nlinarith)

/-- For any `S : LcSoficApprox G μR`, the right-Haar measure `μR` is also left-invariant. -/
theorem isMulLeftInvariant (S : LcSoficApprox.{u, v} G μR) : μR.IsMulLeftInvariant :=
  ⟨fun g ↦ by
    let ν : Measure G := μR.inv
    have : ν.IsHaarMeasure := {}; have : ν.Regular := inferInstance
    ext A hA; rw [Measure.map_apply (continuous_const_mul g).measurable hA]
    have hpre : ((g * ·) ⁻¹' A)⁻¹ = (· * g⁻¹) ⁻¹' A⁻¹ :=
      Set.ext fun _ ↦ by simp [Set.mem_inv, Set.mem_preimage, mul_inv_rev, inv_inv]
    rw [show μR ((g * ·) ⁻¹' A) = ν ((g * ·) ⁻¹' A)⁻¹ by simp [ν], hpre,
      Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular ν g⁻¹ A⁻¹,
      S.modularCharacter_eq_one g⁻¹, ENNReal.coe_one, one_mul, show ν A⁻¹ = μR A by simp [ν]]⟩

end UnimodularityAndHaarChange

end LcSoficApprox

end BundledSoficApprox

/-! ### 3. Locally Compact Sofic Groups and Unimodularity -/

namespace Group

section LcSofic

universe u

/-- A locally compact group `G` is *locally compact sofic* if it admits a bundled sofic
approximation sequence `LcSoficApprox.{u, u} G (Measure.haar : Measure G).inv`. -/
@[expose] def IsLcSofic (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] : Prop :=
  Nonempty (LcSoficApprox.{u, u} G (Measure.haar : Measure G).inv)

/-- Definitional characterization of `Group.IsLcSofic`. -/
theorem isLcSofic_def (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    IsLcSofic G ↔ Nonempty (LcSoficApprox.{u, u} G (Measure.haar : Measure G).inv) := Iff.rfl

/-- On a locally compact second-countable Hausdorff Borel group `G`, `IsLcSofic G` is equivalent to
`Nonempty (LcSoficApprox.{u, u} G μR)` for any right-Haar measure `μR` on `G`. -/
theorem isLcSofic_iff_nonempty_lcSoficApprox {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μR : Measure G)
    [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR] [IsFiniteMeasureOnCompacts μR] :
    IsLcSofic G ↔ Nonempty (LcSoficApprox.{u, u} G μR) :=
  ⟨fun ⟨S⟩ ↦ ⟨S.changeHaar μR⟩, fun ⟨S⟩ ↦ ⟨S.changeHaar (Measure.haar : Measure G).inv⟩⟩

section Unimodularity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Every locally compact second-countable Hausdorff sofic group has trivial modular character. -/
theorem IsLcSofic.modularCharacter_eq_one (hG : IsLcSofic G) (g : G) :
    Measure.modularCharacter g = 1 :=
  let ⟨S⟩ := hG; S.modularCharacter_eq_one g

/-- Every left Haar measure on a locally compact second-countable Hausdorff sofic group is also
right-invariant. -/
theorem IsLcSofic.isMulRightInvariant (hG : IsLcSofic G) (μ : Measure G) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  ⟨fun g ↦ by
    have : μ.Regular := inferInstance
    rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular, hG.modularCharacter_eq_one g,
      one_smul]⟩

/-- Every right-Haar measure on a locally compact second-countable Hausdorff sofic group is also
left-invariant. -/
theorem IsLcSofic.isMulLeftInvariant_of_rightHaar (hG : IsLcSofic G) (μR : Measure G)
    [μR.IsMulRightInvariant] [Measure.IsOpenPosMeasure μR] [IsFiniteMeasureOnCompacts μR] :
    μR.IsMulLeftInvariant :=
  let ⟨S⟩ := (isLcSofic_iff_nonempty_lcSoficApprox μR).mp hG; S.isMulLeftInvariant

/-- **Bowen–Burton unimodularity theorem**: every locally compact second-countable Hausdorff sofic
group is unimodular. -/
theorem unimodular_of_isLcSofic (hG : IsLcSofic G) :
    (∀ g : G, Measure.modularCharacter g = 1) ∧
      ∀ (μ : Measure G), μ.IsHaarMeasure → μ.IsMulRightInvariant :=
  ⟨hG.modularCharacter_eq_one, fun μ _ ↦ hG.isMulRightInvariant μ⟩

end Unimodularity

end LcSofic

end Group

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

noncomputable section Witnesses

namespace PartialLeftAction

/-- Every point of `G` belongs to `(ofMulAction G G).goodSet Set.univ`. -/
theorem goodSet_ofMulAction_univ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (ofMulAction G G).goodSet Set.univ = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun p ↦
    let e : (Set.univ : Set G) ≃ₜ (Set.univ : Set G) :=
      (Homeomorph.Set.univ G).trans ((Homeomorph.mulRight p).trans (Homeomorph.Set.univ G).symm)
    ⟨fun _ _ ↦ by simp, fun _ _ _ _ _ ↦ ⟨by simp, by simp [mul_assoc]⟩,
      Set.univ, e, isOpen_univ, Set.mem_univ p, fun g _ ↦ by simp [e]⟩

/-- Any compact second-countable Hausdorff group satisfies `IsLocalSoficApprox` on `Set.univ`. -/
theorem compact_isLocalSoficApprox (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μR : Measure G) [μR.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μR] {ε : ℝ}
    (hε : 0 < ε) :
    (ofMulAction G G).IsLocalSoficApprox (isHomogeneous_ofMulAction_self G) μR Set.univ ε := by
  refine ⟨isOpen_univ, by simpa using isCompact_univ, hε, ⟨1⟩, isCompact_univ.measure_lt_top, ?_⟩
  rw [goodSet_ofMulAction_univ]
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith)

section CircleWitness

/-- Local Borel measurable space on `Circle` for the compact witness. -/
local instance instMeasurableSpaceCircleWitness : MeasurableSpace Circle := borel Circle

/-- Local Borel space proof on `Circle` for the compact witness. -/
local instance instBorelSpaceCircleWitness : BorelSpace Circle := ⟨rfl⟩

/-- Explicit `(Set.univ, 1 / 2)`-sofic approximation witness on `Circle`. -/
theorem circle_isLocalSoficApprox :
    (ofMulAction Circle Circle).IsLocalSoficApprox (isHomogeneous_ofMulAction_self Circle)
      (Measure.haar : Measure Circle).inv Set.univ (1 / 2) :=
  compact_isLocalSoficApprox Circle (Measure.haar : Measure Circle).inv (by norm_num)

end CircleWitness

/-- The exponential scaling twist defining the $1$-dimensional real affine ($ax + b$) group. -/
@[expose] def affineTwist : Multiplicative ℝ →* MulAut (Multiplicative ℝ) where
  toFun a :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Real.exp a.toAdd * x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (Real.exp (-a.toAdd) * x.toAdd)
      left_inv := fun x ↦ by simp [← mul_assoc, ← Real.exp_add]
      right_inv := fun x ↦ by simp [← mul_assoc, ← Real.exp_add]
      map_mul' := fun x y ↦ by simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [Real.exp_add, mul_assoc]

@[simp, grind =]
theorem toAdd_affineTwist (a x : Multiplicative ℝ) :
    (affineTwist a x).toAdd = Real.exp a.toAdd * x.toAdd := rfl

/-- Continuous twisting action instance making `affineGroup` a topological group. -/
@[expose] instance instContinuousActionAffineTwist :
    SemidirectProduct.ContinuousAction affineTwist :=
  ⟨by change Continuous (fun p : Multiplicative ℝ × Multiplicative ℝ ↦
        Multiplicative.ofAdd (Real.exp p.1.toAdd * p.2.toAdd))
      exact continuous_ofAdd.comp
        ((Real.continuous_exp.comp (continuous_toAdd.comp continuous_fst)).mul
          (continuous_toAdd.comp continuous_snd))⟩

/-- The $1$-dimensional real affine ($ax + b$) group. -/
abbrev affineGroup : Type := Multiplicative ℝ ⋊[affineTwist] Multiplicative ℝ

/-- Homeomorphism between `ℝ × ℝ` and `affineGroup`. -/
@[expose] def prodHomeomorphAffineGroup : ℝ × ℝ ≃ₜ affineGroup :=
  let e : ℝ ≃ₜ Multiplicative ℝ := ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩
  (e.prodCongr e).trans SemidirectProduct.homeomorphProd.symm

@[simp, grind =]
theorem prodHomeomorphAffineGroup_apply (p : ℝ × ℝ) :
    prodHomeomorphAffineGroup p = ⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2⟩ := by
  simp [prodHomeomorphAffineGroup]

section AffineMeasure

/-- Local Borel measurable space on `affineGroup` for right-Haar construction. -/
local instance instMeasurableSpaceAffineGroupLocal : MeasurableSpace affineGroup :=
  borel affineGroup

/-- Local Borel space proof on `affineGroup` for right-Haar construction. -/
local instance instBorelSpaceAffineGroupLocal : BorelSpace affineGroup := ⟨rfl⟩

/-- Explicit right-Haar measure on `affineGroup` pushed forward from Lebesgue measure on `ℝ × ℝ`. -/
@[expose] def affineRightHaar : Measure affineGroup :=
  Measure.map prodHomeomorphAffineGroup (volume : Measure (ℝ × ℝ))

/-- Definitional unfolding of `PartialLeftAction.affineRightHaar`. -/
theorem affineRightHaar_def :
    affineRightHaar = Measure.map prodHomeomorphAffineGroup (volume : Measure (ℝ × ℝ)) := rfl

/-- `affineRightHaar` is right-invariant under multiplication in `affineGroup`. -/
theorem isMulRightInvariant_affineRightHaar : affineRightHaar.IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  rw [affineRightHaar_def, Measure.map_map (continuous_mul_const g).measurable
    prodHomeomorphAffineGroup.continuous.measurable]
  have hcomp : ((· * g) ∘ prodHomeomorphAffineGroup : ℝ × ℝ → affineGroup) =
      prodHomeomorphAffineGroup ∘
        fun p : ℝ × ℝ ↦ (p.1 + Real.exp p.2 * g.left.toAdd, p.2 + g.right.toAdd) := by
    funext p; apply SemidirectProduct.ext <;> apply Multiplicative.toAdd.injective <;>
      simp [Function.comp_apply, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        prodHomeomorphAffineGroup_apply, toAdd_mul, toAdd_affineTwist, toAdd_ofAdd]
  rw [hcomp, ← Measure.map_map prodHomeomorphAffineGroup.continuous.measurable (by fun_prop)]
  congr 1; refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf (by fun_prop)]
  change ∫⁻ p : ℝ × ℝ, f (p.1 + Real.exp p.2 * g.left.toAdd, p.2 + g.right.toAdd)
      ∂(volume.prod volume) = ∫⁻ p : ℝ × ℝ, f p ∂(volume.prod volume)
  rw [MeasureTheory.lintegral_prod_symm
      (fun p : ℝ × ℝ ↦ f (p.1 + Real.exp p.2 * g.left.toAdd, p.2 + g.right.toAdd))
      (hf.comp (by fun_prop)).aemeasurable,
    MeasureTheory.lintegral_prod_symm f hf.aemeasurable]
  refine (lintegral_congr fun y ↦ lintegral_add_right_eq_self
    (fun x ↦ f (x, y + g.right.toAdd)) (Real.exp y * g.left.toAdd)).trans ?_
  exact lintegral_add_right_eq_self (fun y ↦ ∫⁻ x : ℝ, f (x, y) ∂volume) g.right.toAdd

/-- `affineRightHaar` assigns strictly positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_affineRightHaar : Measure.IsOpenPosMeasure affineRightHaar := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  rw [affineRightHaar_def, Measure.map_apply prodHomeomorphAffineGroup.continuous.measurable
    hU.measurableSet]
  exact ((hU.preimage prodHomeomorphAffineGroup.continuous).measure_pos volume
    ⟨prodHomeomorphAffineGroup.symm x, by
      rw [Set.mem_preimage, prodHomeomorphAffineGroup.apply_symm_apply]; exact hx⟩).ne'

/-- `affineRightHaar` is finite on compact subsets of `affineGroup`. -/
theorem isFiniteMeasureOnCompacts_affineRightHaar : IsFiniteMeasureOnCompacts affineRightHaar :=
  ⟨fun K hK ↦ by
    rw [affineRightHaar_def, Measure.map_apply prodHomeomorphAffineGroup.continuous.measurable
      hK.measurableSet]
    exact (prodHomeomorphAffineGroup.isCompact_preimage.mpr hK).measure_lt_top⟩

/-- `affineRightHaar` fails left-invariance (witnessing non-unimodularity of `affineGroup`). -/
theorem not_isMulLeftInvariant_affineRightHaar : ¬ affineRightHaar.IsMulLeftInvariant := by
  intro hleft
  let g₀ : affineGroup := SemidirectProduct.inr (Multiplicative.ofAdd (Real.log 2))
  let R : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1
  let S : Set affineGroup := prodHomeomorphAffineGroup '' R
  have hS_meas : MeasurableSet S :=
    prodHomeomorphAffineGroup.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have h1 : affineRightHaar S = 1 := by
    rw [affineRightHaar_def,
      Measure.map_apply prodHomeomorphAffineGroup.continuous.measurable hS_meas,
      Set.preimage_image_eq _ prodHomeomorphAffineGroup.injective]
    simp [R, Measure.volume_eq_prod, Measure.prod_prod]
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hmul : ∀ p : ℝ × ℝ,
      g₀ * prodHomeomorphAffineGroup p = prodHomeomorphAffineGroup (2 * p.1, Real.log 2 + p.2) := by
    intro p; apply SemidirectProduct.ext <;> apply Multiplicative.toAdd.injective
    · simp only [g₀, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, one_mul, prodHomeomorphAffineGroup_apply, toAdd_affineTwist,
        toAdd_ofAdd, hexp2]
    · simp only [g₀, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
        prodHomeomorphAffineGroup_apply, toAdd_mul, toAdd_ofAdd]
  have hpre : prodHomeomorphAffineGroup ⁻¹' ((g₀ * ·) ⁻¹' S) =
      Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (-Real.log 2) (1 - Real.log 2) := by
    ext p
    rw [Set.mem_preimage, Set.mem_preimage, hmul, prodHomeomorphAffineGroup.injective.mem_set_image]
    simp only [R, Set.mem_prod, Set.mem_Ioo]
    exact ⟨fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have h2 : (Measure.map (g₀ * ·) affineRightHaar) S = ENNReal.ofReal (1 / 2) := by
    rw [Measure.map_apply (continuous_const_mul g₀).measurable hS_meas,
      affineRightHaar_def, Measure.map_apply prodHomeomorphAffineGroup.continuous.measurable
        (hS_meas.preimage (continuous_const_mul g₀).measurable), hpre]
    simp [Measure.volume_eq_prod, Measure.prod_prod]
  have hEq := congrArg (fun ν : Measure affineGroup ↦ ν S) (hleft.map_mul_left_eq_self g₀)
  rw [h2, h1] at hEq
  have hreal := congrArg ENNReal.toReal hEq
  norm_num at hreal

end AffineMeasure

end PartialLeftAction

namespace Group

universe u

/-- Compact second-countable Hausdorff groups are locally compact sofic. -/
theorem isLcSofic_of_compactSpace (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
    IsLcSofic G :=
  ⟨{ U := fun _ ↦ Set.univ
     ε := fun i ↦ 1 / (i + 1 : ℝ)
     space := fun _ ↦ LocalGSpace.ofGroup G
     mono_U := fun _ _ _ ↦ Set.Subset.rfl
     iUnion_U := Set.iUnion_const Set.univ
     anti_ε := fun _ _ h ↦
       one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
     tendsto_ε := tendsto_one_div_add_atTop_nhds_zero_nat
     isApprox := fun _ ↦
       PartialLeftAction.compact_isLocalSoficApprox G (Measure.haar : Measure G).inv
         (by positivity) }⟩

section ConcreteWitnesses

/-- Local Borel measurable space on `Circle` for `isLcSofic_circle`. -/
local instance instMeasurableSpaceCircleGroup : MeasurableSpace Circle := borel Circle

/-- Local Borel space proof on `Circle` for `isLcSofic_circle`. -/
local instance instBorelSpaceCircleGroup : BorelSpace Circle := ⟨rfl⟩

/-- Local Borel measurable space on `affineGroup` for `not_isLcSofic_affineGroup`. -/
local instance instMeasurableSpaceAffineGroupWitness :
    MeasurableSpace PartialLeftAction.affineGroup :=
  borel PartialLeftAction.affineGroup

/-- Local Borel space proof on `affineGroup` for `not_isLcSofic_affineGroup`. -/
local instance instBorelSpaceAffineGroupWitness :
    BorelSpace PartialLeftAction.affineGroup := ⟨rfl⟩

/-- The unit circle `Circle` is a nontrivial locally compact sofic group. -/
theorem isLcSofic_circle : IsLcSofic Circle :=
  isLcSofic_of_compactSpace Circle

/-- The $1$-dimensional real affine ($ax + b$) group is not locally compact sofic. -/
theorem not_isLcSofic_affineGroup : ¬ IsLcSofic PartialLeftAction.affineGroup := by
  have : PartialLeftAction.affineRightHaar.IsMulRightInvariant :=
    PartialLeftAction.isMulRightInvariant_affineRightHaar
  have : Measure.IsOpenPosMeasure PartialLeftAction.affineRightHaar :=
    PartialLeftAction.isOpenPosMeasure_affineRightHaar
  have : IsFiniteMeasureOnCompacts PartialLeftAction.affineRightHaar :=
    PartialLeftAction.isFiniteMeasureOnCompacts_affineRightHaar
  intro hG
  exact PartialLeftAction.not_isMulLeftInvariant_affineRightHaar
    (hG.isMulLeftInvariant_of_rightHaar PartialLeftAction.affineRightHaar)

end ConcreteWitnesses

end Group

end Witnesses

end
