/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Topology.ContinuousOn.ClosedGraph

/-!
# Graphs Over Subsets, the Graph Homeomorphism, and Closed-Graph Continuity

For a map `f : X → Y` between topological spaces and a subset `s : Set X`, the graph over `s` is
`s.graphOn f = (fun x ↦ (x, f x)) '' s ⊆ X × Y`. This module relates `ContinuousOn f s` to
continuity and topological embedding of `x ↦ (x, f x)` on the subtype `s`, constructs the
choice-free graph homeomorphism `s ≃ₜ s.graphOn f`, establishes compactness and closedness of
`s.graphOn f`, strengthens `TauCeti.continuousOn_of_isClosed_graphOn` to relative closedness in
`s ×ˢ K` alongside an exact equivalence on closed domains with compact target bounds, and derives
full graph-closure equalities from `ContinuousOn.closure_graphOn_inter`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.ContinuousOn.graphOnHomeomorph`: choice-free homeomorphism `s ≃ₜ s.graphOn f` with
  explicit first-projection inverse for a map continuous on `s`.

## Main results

* `PaperLib.range_graphOn_mk`, `PaperLib.continuousOn_iff_continuous_graphOn_mk`,
  `PaperLib.ContinuousOn.isEmbedding_graphOn`, `PaperLib.continuousOn_iff_isEmbedding_graphOn`:
  range `s.graphOn f` and equivalence of `ContinuousOn f s` with continuity and topological
  embedding of the subtype graph map `fun x : s ↦ ((x : X), f x)`.
* `PaperLib.ContinuousOn.graphOnHomeomorph_def`, `PaperLib.ContinuousOn.graphOnHomeomorph_symm_def`,
  `PaperLib.ContinuousOn.coe_graphOnHomeomorph_apply`,
  `PaperLib.ContinuousOn.graphOnHomeomorph_apply_fst`,
  `PaperLib.ContinuousOn.graphOnHomeomorph_apply_snd`,
  `PaperLib.ContinuousOn.coe_graphOnHomeomorph_symm_apply`: evaluation API for the graph
  homeomorphism and its inverse.
* `PaperLib.ContinuousOn.isCompact_graphOn`, `PaperLib.ContinuousOn.closure_graphOn_inter_self`,
  `PaperLib.ContinuousOn.isClosed_graphOn`, `PaperLib.ContinuousOn.isClosed_graphOn_of_isCompact`:
  compactness, relative closedness in `s ×ˢ univ`, and ambient closedness of `s.graphOn f`.
* `PaperLib.continuousOn_of_closure_graphOn_inter_subset`,
  `PaperLib.continuousOn_iff_isClosed_graphOn_of_mapsTo_isCompact`: relative closed-graph
  continuity criterion in `s ×ˢ K` for compact `K` (strengthening
  `TauCeti.continuousOn_of_isClosed_graphOn`) and the closed-graph equivalence over closed sets.
* `PaperLib.ContinuousOn.closure_graphOn_eq`,
  `PaperLib.ContinuousOn.closure_graphOn_eq_of_closure`: ambient graph-closure recovery from
  relatively dense subsets when the target set is closed (extending
  `ContinuousOn.closure_graphOn_inter`).
* `PaperLib.isCompact_isClosed_closure_graphOn_sq_Ioo_real`,
  `PaperLib.exists_isClosed_graphOn_univ_not_continuousOn_real`: nontrivial positive and negative
  witnesses on `ℝ` illustrating graph-closure recovery and sharpness of the compact target bound.

## References

* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, ISBN 3-88538-006-4.
* [J. R. Munkres, *Topology*][Munkres2000] (2000), 2nd ed., Prentice Hall, Upper Saddle River, NJ,
  ISBN 0-13-181629-2.
* [N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*][bourbaki1966] (1966),
  Hermann, Paris; Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont.
  (Springer reprint 1989, DOI 10.1007/978-3-642-61703-4).

## Tags

graph of a map, closed graph theorem, graph homeomorphism, continuous on, compact codomain
-/

public section

open Set

namespace PaperLib

/-- The range of the subtype graph parametrization `fun x : s ↦ ((x : α), f x)` is `s.graphOn f`. -/
theorem range_graphOn_mk {α β : Type*} (f : α → β) (s : Set α) :
    range (fun x : s ↦ ((x : α), f x)) = s.graphOn f :=
  (image_eq_range (fun x ↦ (x, f x)) s).symm

section ClosedGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map `f : X → Y` is continuous on `s` if and only if the subtype graph map
`fun x : s ↦ ((x : X), f x)` into `X × Y` is continuous. -/
theorem continuousOn_iff_continuous_graphOn_mk {f : X → Y} {s : Set X} :
    ContinuousOn f s ↔ Continuous (fun x : s ↦ ((x : X), f x)) :=
  ⟨fun hf ↦ continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp hf),
    fun h ↦ continuousOn_iff_continuous_domRestrict.mpr (continuous_snd.comp h)⟩

/-- If `f : X → Y` is continuous on `s`, then `fun x : s ↦ ((x : X), f x)` is a topological
embedding into `X × Y`. -/
theorem ContinuousOn.isEmbedding_graphOn {f : X → Y} {s : Set X} (hf : ContinuousOn f s) :
    Topology.IsEmbedding (fun x : s ↦ ((x : X), f x)) :=
  .of_comp (continuousOn_iff_continuous_graphOn_mk.mp hf) continuous_fst .subtypeVal

/-- A map `f : X → Y` is continuous on `s` if and only if `fun x : s ↦ ((x : X), f x)` is a
topological embedding into `X × Y`. -/
theorem continuousOn_iff_isEmbedding_graphOn {f : X → Y} {s : Set X} :
    ContinuousOn f s ↔ Topology.IsEmbedding (fun x : s ↦ ((x : X), f x)) :=
  ⟨ContinuousOn.isEmbedding_graphOn,
    fun h ↦ continuousOn_iff_continuous_graphOn_mk.mpr h.continuous⟩

/-- The explicit choice-free homeomorphism between `s` and the graph `s.graphOn f` of a map
`f : X → Y` continuous on `s`, sending `x : s` to `((x : X), f x)` with inverse induced by
`Prod.fst`. -/
def ContinuousOn.graphOnHomeomorph {f : X → Y} {s : Set X} (hf : ContinuousOn f s) :
    s ≃ₜ s.graphOn f where
  toFun x := ⟨((x : X), f x), mem_graphOn.mpr ⟨x.2, rfl⟩⟩
  invFun p := ⟨p.1.1, (mem_graphOn.mp p.2).1⟩
  left_inv x := by cases x; rfl
  right_inv p := Subtype.ext <| Prod.ext rfl (mem_graphOn.mp p.2).2
  continuous_toFun :=
    (continuousOn_iff_continuous_graphOn_mk.mp hf).subtype_mk fun x ↦ mem_graphOn.mpr ⟨x.2, rfl⟩
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk fun p ↦ (mem_graphOn.mp p.2).1

/-- Explicit subtype evaluation formula for `PaperLib.ContinuousOn.graphOnHomeomorph`. -/
theorem ContinuousOn.graphOnHomeomorph_def {f : X → Y} {s : Set X} (hf : ContinuousOn f s)
    (x : s) :
    ContinuousOn.graphOnHomeomorph hf x = ⟨((x : X), f x), mem_graphOn.mpr ⟨x.2, rfl⟩⟩ :=
  (rfl)

/-- Ambient `X × Y` value of `PaperLib.ContinuousOn.graphOnHomeomorph` at `x : s`. -/
@[simp, grind =]
theorem ContinuousOn.coe_graphOnHomeomorph_apply {f : X → Y} {s : Set X}
    (hf : ContinuousOn f s) (x : s) :
    (ContinuousOn.graphOnHomeomorph hf x : X × Y) = ((x : X), f x) :=
  (rfl)

/-- First coordinate of `PaperLib.ContinuousOn.graphOnHomeomorph` evaluated at `x : s`. -/
theorem ContinuousOn.graphOnHomeomorph_apply_fst {f : X → Y} {s : Set X}
    (hf : ContinuousOn f s) (x : s) :
    (ContinuousOn.graphOnHomeomorph hf x : X × Y).1 = x :=
  (rfl)

/-- Second coordinate of `PaperLib.ContinuousOn.graphOnHomeomorph` evaluated at `x : s`. -/
theorem ContinuousOn.graphOnHomeomorph_apply_snd {f : X → Y} {s : Set X}
    (hf : ContinuousOn f s) (x : s) :
    (ContinuousOn.graphOnHomeomorph hf x : X × Y).2 = f x :=
  (rfl)

/-- Explicit subtype evaluation formula for `(PaperLib.ContinuousOn.graphOnHomeomorph hf).symm`. -/
theorem ContinuousOn.graphOnHomeomorph_symm_def {f : X → Y} {s : Set X}
    (hf : ContinuousOn f s) (p : s.graphOn f) :
    (ContinuousOn.graphOnHomeomorph hf).symm p = ⟨p.1.1, (mem_graphOn.mp p.2).1⟩ :=
  (rfl)

/-- Ambient `X` value of `(PaperLib.ContinuousOn.graphOnHomeomorph hf).symm` at
`p : s.graphOn f`. -/
@[simp, grind =]
theorem ContinuousOn.coe_graphOnHomeomorph_symm_apply {f : X → Y} {s : Set X}
    (hf : ContinuousOn f s) (p : s.graphOn f) :
    ((ContinuousOn.graphOnHomeomorph hf).symm p : X) = p.1.1 :=
  (rfl)

/-- If `s` is compact and `f : X → Y` is continuous on `s`, then `s.graphOn f` is compact in
`X × Y`. -/
theorem ContinuousOn.isCompact_graphOn {f : X → Y} {s : Set X} (hf : ContinuousOn f s)
    (hs : IsCompact s) : IsCompact (s.graphOn f) :=
  hs.image_of_continuousOn (continuousOn_id.prodMk hf)

/-- Over a Hausdorff target `Y`, the graph `s.graphOn f` of a map `f : X → Y` continuous on `s` is
relatively closed in `s ×ˢ univ`: `closure (s.graphOn f) ∩ (s ×ˢ univ) = s.graphOn f`. -/
theorem ContinuousOn.closure_graphOn_inter_self [T2Space Y] {f : X → Y} {s : Set X}
    (hf : ContinuousOn f s) :
    closure (s.graphOn f) ∩ (s ×ˢ univ) = s.graphOn f :=
  hf.closure_graphOn_inter Subset.rfl subset_closure

/-- If `Y` is Hausdorff, `s` is closed in `X`, and `f : X → Y` is continuous on `s`, then
`s.graphOn f` is closed in `X × Y`. -/
theorem ContinuousOn.isClosed_graphOn [T2Space Y] {f : X → Y} {s : Set X}
    (hf : ContinuousOn f s) (hs : IsClosed s) : IsClosed (s.graphOn f) := by
  have hsub : closure (s.graphOn f) ⊆ s ×ˢ univ :=
    closure_minimal (fun p hp ↦ ⟨(mem_graphOn.mp hp).1, mem_univ p.2⟩) (hs.prod isClosed_univ)
  exact closure_eq_iff_isClosed.mp
    ((inter_eq_left.mpr hsub).symm.trans (ContinuousOn.closure_graphOn_inter_self hf))

/-- If both `X` and `Y` are Hausdorff, `s` is compact in `X`, and `f : X → Y` is continuous on `s`,
then `s.graphOn f` is closed in `X × Y`. -/
theorem ContinuousOn.isClosed_graphOn_of_isCompact [T2Space X] [T2Space Y] {f : X → Y} {s : Set X}
    (hf : ContinuousOn f s) (hs : IsCompact s) : IsClosed (s.graphOn f) :=
  (ContinuousOn.isCompact_graphOn hf hs).isClosed

/-- If `f : X → Y` maps `s` into a compact set `K ⊆ Y` and `s.graphOn f` is relatively closed in
`s ×ˢ K` (`closure (s.graphOn f) ∩ (s ×ˢ K) ⊆ s.graphOn f`), then `f` is continuous on `s`. -/
theorem continuousOn_of_closure_graphOn_inter_subset {f : X → Y} {s : Set X} {K : Set Y}
    (hcl : closure (s.graphOn f) ∩ (s ×ˢ K) ⊆ s.graphOn f) (hK : IsCompact K)
    (hfK : MapsTo f s K) : ContinuousOn f s := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : s → K := fun x ↦ ⟨f x, hfK x.2⟩
  let ι : s × K → X × Y := Prod.map Subtype.val Subtype.val
  have hι : Continuous ι := continuous_subtype_val.prodMap continuous_subtype_val
  have hsub : ι '' F.graph ⊆ s.graphOn f := by
    rintro p ⟨⟨x, y⟩, hxy, rfl⟩
    exact mem_graphOn.mpr ⟨x.2, congrArg Subtype.val (Function.mem_graph.mp hxy)⟩
  have hclosed : IsClosed F.graph := by
    refine isClosed_of_closure_subset fun ⟨x, y⟩ hxy ↦ ?_
    have hmem : ι (x, y) ∈ closure (s.graphOn f) ∩ (s ×ˢ K) :=
      ⟨closure_mono hsub (image_closure_subset_closure_image hι ⟨(x, y), hxy, rfl⟩), x.2, y.2⟩
    exact Subtype.ext (mem_graphOn.mp (hcl hmem)).2
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (continuous_of_isClosed_graph hclosed))

/-- When `Y` is Hausdorff, `s` is closed in `X`, and `f` maps `s` into a compact set `K ⊆ Y`, `f`
is continuous on `s` if and only if `s.graphOn f` is closed in `X × Y`. -/
theorem continuousOn_iff_isClosed_graphOn_of_mapsTo_isCompact [T2Space Y] {f : X → Y} {s : Set X}
    {K : Set Y} (hs : IsClosed s) (hK : IsCompact K) (hfK : MapsTo f s K) :
    ContinuousOn f s ↔ IsClosed (s.graphOn f) :=
  ⟨fun hf ↦ ContinuousOn.isClosed_graphOn hf hs,
    fun hf ↦ TauCeti.continuousOn_of_isClosed_graphOn hf hK hfK⟩

/-- Over a Hausdorff target `Y`, if `s` is closed in `X`, `t ⊆ s ⊆ closure t`, and `f : X → Y` is
continuous on `s`, then `closure (t.graphOn f) = s.graphOn f`. -/
theorem ContinuousOn.closure_graphOn_eq [T2Space Y] {f : X → Y} {s t : Set X}
    (hf : ContinuousOn f s) (hs : IsClosed s) (hts : t ⊆ s) (hst : s ⊆ closure t) :
    closure (t.graphOn f) = s.graphOn f := by
  have hsub : closure (t.graphOn f) ⊆ s ×ˢ univ :=
    closure_minimal (fun p hp ↦ ⟨hts (mem_graphOn.mp hp).1, mem_univ p.2⟩) (hs.prod isClosed_univ)
  exact (inter_eq_left.mpr hsub).symm.trans (hf.closure_graphOn_inter hts hst)

/-- Over a Hausdorff target `Y`, if `f : X → Y` is continuous on `closure t`, then
`closure (t.graphOn f) = (closure t).graphOn f`. -/
theorem ContinuousOn.closure_graphOn_eq_of_closure [T2Space Y] {f : X → Y} {t : Set X}
    (hf : ContinuousOn f (closure t)) :
    closure (t.graphOn f) = (closure t).graphOn f :=
  ContinuousOn.closure_graphOn_eq hf isClosed_closure subset_closure Subset.rfl

end ClosedGraph

/-- Positive witness on `ℝ`: the closure of the graph of `x ↦ x ^ 2` over the open interval
`Ioo 0 1` recovers its compact closed graph over `Icc 0 1`. -/
theorem isCompact_isClosed_closure_graphOn_sq_Ioo_real :
    closure ((Ioo (0 : ℝ) 1).graphOn (fun x ↦ x ^ 2)) =
      (Icc (0 : ℝ) 1).graphOn (fun x ↦ x ^ 2) ∧
    IsCompact ((Icc (0 : ℝ) 1).graphOn (fun x ↦ x ^ 2)) ∧
    IsClosed ((Icc (0 : ℝ) 1).graphOn (fun x ↦ x ^ 2)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Icc (0 : ℝ) 1) :=
    (continuous_pow 2).continuousOn
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc (0 : ℝ) 1 := closure_Ioo zero_ne_one
  refine ⟨?_, ContinuousOn.isCompact_graphOn hcont isCompact_Icc,
    ContinuousOn.isClosed_graphOn hcont isClosed_Icc⟩
  simpa only [hcl] using
    ContinuousOn.closure_graphOn_eq_of_closure
      (hcl.symm ▸ hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2) (closure (Ioo (0 : ℝ) 1)))

/-- Negative witness on `ℝ`: the function equal to `0` at `0` and `x⁻¹` for `x ≠ 0` has a closed
graph over `univ`, yet is not continuous on `univ`, showing that the compact target bound in
`TauCeti.continuousOn_of_isClosed_graphOn` cannot be omitted. -/
theorem exists_isClosed_graphOn_univ_not_continuousOn_real :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ (∀ x ≠ 0, f x = x⁻¹) ∧
      IsClosed (univ.graphOn f) ∧ ¬ContinuousOn f univ := by
  classical
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x⁻¹
  have hf0 : f 0 = 0 := by simp only [f, ↓reduceIte]
  have hfnz : ∀ x ≠ 0, f x = x⁻¹ := fun x hx ↦ by simp only [f, hx, ↓reduceIte]
  refine ⟨f, hf0, hfnz, ?_, ?_⟩
  · have hgraph : univ.graphOn f = {((0 : ℝ), (0 : ℝ))} ∪ {p : ℝ × ℝ | p.1 * p.2 = 1} := by
      ext ⟨x, y⟩
      simp only [mem_graphOn, mem_univ, true_and, mem_union, mem_singleton_iff, Prod.mk.injEq,
        mem_ofPred_eq]
      constructor
      · intro hfy
        by_cases hx : x = 0
        · exact .inl ⟨hx, by rw [← hfy, hx, hf0]⟩
        · exact .inr (by rw [← hfy, hfnz x hx, mul_inv_cancel₀ hx])
      · rintro (⟨rfl, rfl⟩ | hxy)
        · exact hf0
        · have hx : x ≠ 0 := fun h0 ↦ by simp only [h0, zero_mul, zero_ne_one] at hxy
          rw [hfnz x hx, ← mul_one x⁻¹, ← hxy, inv_mul_cancel_left₀ hx]
    rw [hgraph]
    exact isClosed_singleton.union
      (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)
  · intro hcont
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (hcont.mono (subset_univ (Icc (0 : ℝ) 1)))).bddAbove
    let c : ℝ := max M 1 + 1
    have hc1 : 1 ≤ c := le_trans (le_max_right M 1) (le_add_of_nonneg_right zero_le_one)
    have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
    have hxmem : c⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hc0.le, inv_le_one_of_one_le₀ hc1⟩
    have hxnz : c⁻¹ ≠ 0 := inv_ne_zero hc0.ne'
    have hle : f c⁻¹ ≤ M := hM ⟨c⁻¹, hxmem, rfl⟩
    rw [hfnz c⁻¹ hxnz, inv_inv] at hle
    have hgt : M < c := lt_of_le_of_lt (le_max_left M 1) (lt_add_one (max M 1))
    exact not_lt_of_ge hle hgt

end PaperLib

end
