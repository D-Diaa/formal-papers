module

public import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.EdgeDehnTwist
public import TauCeti.GroupTheory.HNNExtension.DehnTwist
public import TauCeti.GroupTheory.PushoutI.DehnTwist

import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.BrittonNormalForm
import Mathlib.Tactic.Group

/-!
# One-Edge Cyclic Dehn Twists and Outer Triviality / Infinite-Order Criteria

This module specializes Levitt's edge Dehn twist theory (`EdgeDehnTwist`) to amalgamated free
products (`Monoid.PushoutI`) and HNN extensions (`HNNExtension`), compares one-edge segment twists
with `Monoid.PushoutI.dehnTwist` / `leftDehnTwist`, and proves centralizer, outer-triviality, and
infinite-order criteria directly from Britton normal forms (`BrittonNormalForm` and
`TauCeti.GroupTheory.PushoutI.Reduced`).

*Self-containment note*: Built on `EdgeDehnTwist` and `TauCeti.GroupTheory.*` without importing
legacy `PaperLib.GroupTheory.BassSerre.SegmentSplitting` or `Automorphism.Outer`, which
currently fail to compile against pinned `Mathlib`/`TauCeti`.
-/

public section

universe u v w x

/-! ### Section 0: Outer Automorphism Equivalence Transport -/

namespace MulAut.OutAut

private theorem mulAutCongr_conj {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (g : G) :
    MulAut.congr e (MulAut.conj g) = MulAut.conj (e g) := by
  ext y
  simp [MulAut.congr_apply, MulAut.conj_apply]

private theorem map_innerAut_mulAutCongr {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) :
    (MulAut.innerAut G).map (MulAut.congr e).toMonoidHom = MulAut.innerAut H := by
  ext φ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.mem_innerAut_iff]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨e g, (mulAutCongr_conj e g).symm⟩
  · rintro ⟨h, rfl⟩
    refine ⟨MulAut.conj (e.symm h), ⟨e.symm h, rfl⟩, ?_⟩
    rw [mulAutCongr_conj, e.apply_symm_apply]

/-- Canonical outer-automorphism group isomorphism `Out(G) ≃* Out(H)` induced by `e : G ≃* H`. -/
def congrOfMulEquiv {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    MulAut.OutAut G ≃* MulAut.OutAut H :=
  QuotientGroup.congr (MulAut.innerAut G) (MulAut.innerAut H) (MulAut.congr e)
    (map_innerAut_mulAutCongr e)

/-- Definitional unfolding of `MulAut.OutAut.congrOfMulEquiv`. -/
theorem congrOfMulEquiv_def {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    congrOfMulEquiv e =
      QuotientGroup.congr (MulAut.innerAut G) (MulAut.innerAut H) (MulAut.congr e)
        (by
          ext φ
          simp only [Subgroup.mem_map, MulAut.mem_innerAut_iff]
          exact ⟨fun ⟨_, ⟨g, rfl⟩, h⟩ ↦ ⟨e g, by ext y; simp [← h]⟩,
            fun ⟨h, hh⟩ ↦ ⟨MulAut.conj (e.symm h), ⟨e.symm h, rfl⟩,
              by ext y; simp [← hh]⟩⟩) := by rfl

/-- `MulAut.OutAut.congrOfMulEquiv` intertwines `QuotientGroup.mk'` with `MulAut.congr`. -/
theorem congrOfMulEquiv_mk {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (φ : MulAut G) :
    congrOfMulEquiv e (QuotientGroup.mk' (MulAut.innerAut G) φ) =
      QuotientGroup.mk' (MulAut.innerAut H) (MulAut.congr e φ) := by
  rw [congrOfMulEquiv_def]
  exact QuotientGroup.congr_mk' (MulAut.innerAut G) (MulAut.innerAut H) (MulAut.congr e) _ φ

/-- `MulAut.OutAut.congrOfMulEquiv` intertwines quotient coercion with `MulAut.congr`. -/
@[simp] theorem congrOfMulEquiv_apply {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (φ : MulAut G) :
    congrOfMulEquiv e (φ : MulAut.OutAut G) = (MulAut.congr e φ : MulAut.OutAut H) :=
  congrOfMulEquiv_mk e φ

/-- Symmetry of `MulAut.OutAut.congrOfMulEquiv`. -/
@[simp] theorem congrOfMulEquiv_symm {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) :
    (congrOfMulEquiv e).symm = congrOfMulEquiv e.symm := by
  ext x
  refine QuotientGroup.induction_on x fun φ ↦ ?_
  rw [← QuotientGroup.mk'_apply (MulAut.innerAut H) φ, MulEquiv.symm_apply_eq,
    congrOfMulEquiv_mk, congrOfMulEquiv_mk]
  congr 1
  ext y
  simp only [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_symm,
    MulEquiv.apply_symm_apply]

end MulAut.OutAut

namespace MulEquiv

/-- `MulAut.PreservesSubgroupFamily` transports covariantly across `e : G ≃* H`. -/
theorem preservesSubgroupFamily_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) (ℬ : Set (Subgroup G)) (φ : MulAut G) :
    MulAut.PreservesSubgroupFamily (Subgroup.map e.toMonoidHom '' ℬ) (MulAut.congr e φ) ↔
      MulAut.PreservesSubgroupFamily ℬ φ := by
  have hfwd : ∀ (ψ : MulAut G),
      (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
        (B.map ψ.toMonoidHom).map (MulAut.conj g).toMonoidHom = B') →
      ∀ B ∈ Subgroup.map e.toMonoidHom '' ℬ,
        ∃ B' ∈ Subgroup.map e.toMonoidHom '' ℬ, ∃ h : H,
          (B.map (MulAut.congr e ψ).toMonoidHom).map (MulAut.conj h).toMonoidHom = B' := by
    rintro ψ hψ _ ⟨B, hB, rfl⟩
    obtain ⟨B', hB', g, hg⟩ := hψ B hB
    refine ⟨B'.map e.toMonoidHom, ⟨B', hB', rfl⟩, e g, ?_⟩
    ext y
    rw [← hg]
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      MulAut.congr_apply, MulEquiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨g * ψ b * g⁻¹, ⟨ψ b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
      simp only [map_mul, map_inv, e.symm_apply_apply]
    · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨e (ψ b), ⟨e b, ⟨b, hb, rfl⟩, by simp only [e.symm_apply_apply]⟩, ?_⟩
      simp only [map_mul, map_inv]
  have hbwd : ∀ (ψ : MulAut G),
      (∀ B ∈ Subgroup.map e.toMonoidHom '' ℬ,
        ∃ B' ∈ Subgroup.map e.toMonoidHom '' ℬ, ∃ h : H,
          (B.map (MulAut.congr e ψ).toMonoidHom).map (MulAut.conj h).toMonoidHom = B') →
      ∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
        (B.map ψ.toMonoidHom).map (MulAut.conj g).toMonoidHom = B' := by
    intro ψ hψ B hB
    obtain ⟨_, ⟨B', hB', rfl⟩, h₀, hh₀⟩ := hψ (B.map e.toMonoidHom) ⟨B, hB, rfl⟩
    refine ⟨B', hB', e.symm h₀, ?_⟩
    ext x
    have hx := Subgroup.ext_iff.mp hh₀ (e x)
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      MulAut.congr_apply, MulEquiv.trans_apply] at hx ⊢
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      obtain ⟨b', hb', hb'eq⟩ := hx.mp
        ⟨e (ψ b), ⟨e b, ⟨b, hb, rfl⟩, by simp only [e.symm_apply_apply]⟩,
          by simp [map_mul, map_inv]⟩
      rwa [← e.injective hb'eq]
    · intro hx'
      obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, hxeq⟩ := hx.mpr ⟨x, hx', rfl⟩
      refine ⟨ψ b, ⟨b, hb, rfl⟩, e.injective ?_⟩
      simpa [map_mul, map_inv] using hxeq
  rw [MulAut.preservesSubgroupFamily_iff, MulAut.preservesSubgroupFamily_iff]
  constructor
  · intro h
    refine ⟨hbwd φ h.1, hbwd φ⁻¹ ?_⟩
    simpa only [map_inv] using h.2
  · intro h
    refine ⟨hfwd φ h.1, ?_⟩
    rw [← map_inv (MulAut.congr e)]
    exact hfwd φ⁻¹ h.2

end MulEquiv

/-! ### Section 1: Amalgamated-Product and HNN Edge Dehn Twist Specializations -/

namespace Monoid.PushoutI

section SegmentSpanningTree

open TauCeti.SerreGraph

private theorem segment_path_false_true (T : segment.SpanningTree) :
    T.path (false : segment.V) (true : segment.V) =
      (T.path (false : segment.V) (false : segment.V)).cons (segment.dart (false : segment.E)) := by
  have hred : Path.IsReduced segment (segment.dart (false : segment.E)).toPath :=
    Path.isReduced_toPath segment _
  have hpath : T.path (false : segment.V) (true : segment.V) =
      (segment.dart (false : segment.E)).toPath :=
    segment_isTree.isAcyclic.eq_of_isReduced (T.isReduced_path _ _) hred
  rw [hpath, T.path_self (false : segment.V)]
  rfl

private theorem segment_path_true_false (T : segment.SpanningTree) :
    T.path (true : segment.V) (false : segment.V) =
      (T.path (true : segment.V) (true : segment.V)).cons (segment.dart (true : segment.E)) := by
  have hred : Path.IsReduced segment (segment.dart (true : segment.E)).toPath :=
    Path.isReduced_toPath segment _
  have hpath : T.path (true : segment.V) (false : segment.V) =
      (segment.dart (true : segment.E)).toPath :=
    segment_isTree.isAcyclic.eq_of_isReduced (T.isReduced_path _ _) hred
  rw [hpath, T.path_self (true : segment.V)]
  rfl

private theorem false_mem_segmentSpanningTree_darts :
    (false : segment.E) ∈ segmentSpanningTree.darts := by
  obtain ⟨e, he⟩ := segmentSpanningTree_darts_nonempty
  cases e
  · exact he
  · exact segmentSpanningTree.rev_mem _ he

private theorem true_mem_segmentSpanningTree_darts :
    (true : segment.E) ∈ segmentSpanningTree.darts :=
  segmentSpanningTree.rev_mem _ false_mem_segmentSpanningTree_darts

/-- The dart `false` of `TauCeti.SerreGraph.segment` is oriented away from `false` in
`Monoid.PushoutI.segmentSpanningTree`. -/
theorem segmentSpanningTree_isAwayFrom_false :
    segmentSpanningTree.IsAwayFrom (false : segment.V) (false : segment.E) :=
  (segmentSpanningTree.isAwayFrom_iff (false : segment.V) (false : segment.E)).mpr
    (segment_path_false_true segmentSpanningTree)

/-- The dart `true` of `TauCeti.SerreGraph.segment` is oriented away from `true` in
`Monoid.PushoutI.segmentSpanningTree`. -/
theorem segmentSpanningTree_isAwayFrom_true :
    segmentSpanningTree.IsAwayFrom (true : segment.V) (true : segment.E) :=
  (segmentSpanningTree.isAwayFrom_iff (true : segment.V) (true : segment.E)).mpr
    (segment_path_true_false segmentSpanningTree)

/-- `segmentSpanningTree.orientDart false g₀` is always `false`. -/
theorem segmentSpanningTree_orientDart_false (g₀ : segment.GeomEdge) :
    segmentSpanningTree.orientDart (false : segment.V) g₀ = false := by
  have hmem : segmentSpanningTree.orientDart (false : segment.V) g₀ ∈
      segmentSpanningTree.darts := by
    cases segmentSpanningTree.orientDart (false : segment.V) g₀
    · exact false_mem_segmentSpanningTree_darts
    · exact true_mem_segmentSpanningTree_darts
  have haway := segmentSpanningTree.isAwayFrom_orientDart (v₀ := (false : segment.V)) hmem
  cases h : segmentSpanningTree.orientDart (false : segment.V) g₀
  · rfl
  · rw [h] at haway
    exact absurd haway segmentSpanningTree_isAwayFrom_false.not_rev

/-- `segmentSpanningTree.orientDart true g₀` is always `true`. -/
theorem segmentSpanningTree_orientDart_true (g₀ : segment.GeomEdge) :
    segmentSpanningTree.orientDart (true : segment.V) g₀ = true := by
  have hmem : segmentSpanningTree.orientDart (true : segment.V) g₀ ∈
      segmentSpanningTree.darts := by
    cases segmentSpanningTree.orientDart (true : segment.V) g₀
    · exact false_mem_segmentSpanningTree_darts
    · exact true_mem_segmentSpanningTree_darts
  have haway := segmentSpanningTree.isAwayFrom_orientDart (v₀ := (true : segment.V)) hmem
  cases h : segmentSpanningTree.orientDart (true : segment.V) g₀
  · rw [h] at haway
    exact absurd haway segmentSpanningTree_isAwayFrom_true.not_rev
  · rfl

/-- The tree shadow of `false` from basepoint `false` in `segmentSpanningTree` is `{true}`. -/
theorem segmentSpanningTree_treeShadow_false :
    segmentSpanningTree.treeShadow (false : segment.V) (false : segment.E) =
      {(true : segment.V)} := by
  ext w
  cases w with
  | false =>
    exact ⟨fun h ↦ absurd h (segmentSpanningTree.src_notMem_treeShadow _ _),
      fun h ↦ False.elim (by have h' : (false : Bool) = true := h; cases h')⟩
  | true =>
    exact ⟨fun _ ↦ rfl, fun _ ↦ segmentSpanningTree.tgt_mem_treeShadow_of_isAwayFrom _
      segmentSpanningTree_isAwayFrom_false⟩

/-- The tree shadow of `true` from basepoint `true` in `segmentSpanningTree` is `{false}`. -/
theorem segmentSpanningTree_treeShadow_true :
    segmentSpanningTree.treeShadow (true : segment.V) (true : segment.E) =
      {(false : segment.V)} := by
  ext w
  cases w with
  | false =>
    exact ⟨fun _ ↦ rfl, fun _ ↦ segmentSpanningTree.tgt_mem_treeShadow_of_isAwayFrom _
      segmentSpanningTree_isAwayFrom_true⟩
  | true =>
    exact ⟨fun h ↦ absurd h (segmentSpanningTree.src_notMem_treeShadow _ _),
      fun h ↦ False.elim (by have h' : (true : Bool) = false := h; cases h')⟩

end SegmentSpanningTree

open TauCeti.SerreGraph TauCeti.GraphOfGroups

section SegmentEdgeTwistBridge

variable {G₀ : Type u} {G : Bool → Type w} [Group G₀] [∀ b, Group (G b)]
  (φ : ∀ b : Bool, G₀ →* G b) (hφ : ∀ b, Function.Injective (φ b))

private noncomputable def segmentFwdV :
    ∀ v : segment.V, (segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup v →* PushoutI φ
  | false => of (φ := φ) false
  | true => of (φ := φ) true

private noncomputable def segmentFwd :
    PushoutI (segmentMaps (φ false) (φ true) (hφ false) (hφ true)) →* PushoutI φ :=
  PushoutI.lift (segmentFwdV φ hφ) (base φ) (fun v ↦ by
    cases v
    · rw [segmentMaps_false]; exact of_comp_eq_base (φ := φ) false
    · rw [segmentMaps_true]; exact of_comp_eq_base (φ := φ) true)

private noncomputable def segmentBwdV :
    ∀ b : Bool, G b →* PushoutI (segmentMaps (φ false) (φ true) (hφ false) (hφ true))
  | false => of (φ := segmentMaps (φ false) (φ true) (hφ false) (hφ true)) (false : segment.V)
  | true => of (φ := segmentMaps (φ false) (φ true) (hφ false) (hφ true)) (true : segment.V)

private noncomputable def segmentBwd :
    PushoutI φ →* PushoutI (segmentMaps (φ false) (φ true) (hφ false) (hφ true)) :=
  PushoutI.lift (segmentBwdV φ hφ)
    (base (segmentMaps (φ false) (φ true) (hφ false) (hφ true))) (fun b ↦ by
    cases b
    · refine MonoidHom.ext fun x ↦ ?_
      dsimp only [MonoidHom.comp_apply, segmentBwdV]
      rw [← of_apply_eq_base (segmentMaps (φ false) (φ true) (hφ false) (hφ true))
        (false : segment.V) x, segmentMaps_false]
      rfl
    · refine MonoidHom.ext fun x ↦ ?_
      dsimp only [MonoidHom.comp_apply, segmentBwdV]
      rw [← of_apply_eq_base (segmentMaps (φ false) (φ true) (hφ false) (hφ true))
        (true : segment.V) x, segmentMaps_true]
      rfl)

private theorem segmentFwd_of_false (a : G false) :
    segmentFwd φ hφ
        (of (φ := segmentMaps (φ false) (φ true) (hφ false) (hφ true)) (false : segment.V) a) =
      of (φ := φ) false a := by
  rw [segmentFwd]
  exact PushoutI.lift_of (segmentFwdV φ hφ) (base φ) _ (i := (false : segment.V)) a

private theorem segmentFwd_of_true (b : G true) :
    segmentFwd φ hφ
        (of (φ := segmentMaps (φ false) (φ true) (hφ false) (hφ true)) (true : segment.V) b) =
      of (φ := φ) true b := by
  rw [segmentFwd]
  exact PushoutI.lift_of (segmentFwdV φ hφ) (base φ) _ (i := (true : segment.V)) b

private theorem segmentFwd_base (c : G₀) :
    segmentFwd φ hφ (base (segmentMaps (φ false) (φ true) (hφ false) (hφ true)) c) = base φ c := by
  rw [segmentFwd]
  exact PushoutI.lift_base (segmentFwdV φ hφ) (base φ) _ c

private theorem segmentBwd_of_false (a : G false) :
    segmentBwd φ hφ (of (φ := φ) false a) =
      of (φ := segmentMaps (φ false) (φ true) (hφ false) (hφ true)) (false : segment.V) a := by
  rw [segmentBwd]
  exact PushoutI.lift_of (segmentBwdV φ hφ)
    (base (segmentMaps (φ false) (φ true) (hφ false) (hφ true))) _ a

private theorem segmentBwd_of_true (b : G true) :
    segmentBwd φ hφ (of (φ := φ) true b) =
      of (φ := segmentMaps (φ false) (φ true) (hφ false) (hφ true)) (true : segment.V) b := by
  rw [segmentBwd]
  exact PushoutI.lift_of (segmentBwdV φ hφ)
    (base (segmentMaps (φ false) (φ true) (hφ false) (hφ true))) _ b

private theorem segmentBwd_base (c : G₀) :
    segmentBwd φ hφ (base φ c) =
      base (segmentMaps (φ false) (φ true) (hφ false) (hφ true)) c := by
  rw [segmentBwd]
  exact PushoutI.lift_base (segmentBwdV φ hφ)
    (base (segmentMaps (φ false) (φ true) (hφ false) (hφ true))) _ c

/-- Canonical isomorphism between `PushoutI (segmentMaps (φ false) (φ true) ...)` (indexed over
`segment.V`) and `PushoutI φ` (indexed over `Bool`). -/
noncomputable def segmentPushoutIBoolEquiv :
    PushoutI (segmentMaps (φ false) (φ true) (hφ false) (hφ true)) ≃* PushoutI φ := by
  refine MonoidHom.toMulEquiv (segmentFwd φ hφ) (segmentBwd φ hφ) ?_ ?_
  · refine PushoutI.hom_ext (fun v ↦ MonoidHom.ext fun a ↦ ?_) ?_
    · dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      cases v
      · erw [segmentFwd_of_false φ hφ, segmentBwd_of_false φ hφ]
      · erw [segmentFwd_of_true φ hφ, segmentBwd_of_true φ hφ]
    · refine MonoidHom.ext fun c ↦ ?_
      dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [segmentFwd_base, segmentBwd_base]
  · refine PushoutI.hom_ext (fun b ↦ MonoidHom.ext fun a ↦ ?_) ?_
    · dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      cases b
      · rw [segmentBwd_of_false, segmentFwd_of_false]
      · rw [segmentBwd_of_true, segmentFwd_of_true]
    · refine MonoidHom.ext fun c ↦ ?_
      dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [segmentBwd_base, segmentFwd_base]

/-- Evaluation of `segmentPushoutIBoolEquiv` on the `false` factor. -/
@[simp] theorem segmentPushoutIBoolEquiv_of_false (a : G false) :
    segmentPushoutIBoolEquiv φ hφ
        (of (φ := segmentMaps (φ false) (φ true) (hφ false) (hφ true)) (false : segment.V) a) =
      of (φ := φ) false a := by
  exact segmentFwd_of_false φ hφ a

/-- Evaluation of `segmentPushoutIBoolEquiv` on the `true` factor. -/
@[simp] theorem segmentPushoutIBoolEquiv_of_true (b : G true) :
    segmentPushoutIBoolEquiv φ hφ
        (of (φ := segmentMaps (φ false) (φ true) (hφ false) (hφ true)) (true : segment.V) b) =
      of (φ := φ) true b := by
  exact segmentFwd_of_true φ hφ b

/-- Evaluation of `segmentPushoutIBoolEquiv` on `base`. -/
@[simp] theorem segmentPushoutIBoolEquiv_base (c : G₀) :
    segmentPushoutIBoolEquiv φ hφ
        (base (segmentMaps (φ false) (φ true) (hφ false) (hφ true)) c) =
      base φ c := by
  exact segmentFwd_base φ hφ c

/-- Evaluation of `(segmentPushoutIBoolEquiv φ hφ).symm` on the `false` factor. -/
@[simp] theorem segmentPushoutIBoolEquiv_symm_of_false (a : G false) :
    (segmentPushoutIBoolEquiv φ hφ).symm (of (φ := φ) false a) =
      of (φ := segmentMaps (φ false) (φ true) (hφ false) (hφ true)) (false : segment.V) a :=
  segmentBwd_of_false φ hφ a

/-- Evaluation of `(segmentPushoutIBoolEquiv φ hφ).symm` on the `true` factor. -/
@[simp] theorem segmentPushoutIBoolEquiv_symm_of_true (b : G true) :
    (segmentPushoutIBoolEquiv φ hφ).symm (of (φ := φ) true b) =
      of (φ := segmentMaps (φ false) (φ true) (hφ false) (hφ true)) (true : segment.V) b :=
  segmentBwd_of_true φ hφ b

/-- Evaluation of `(segmentPushoutIBoolEquiv φ hφ).symm` on `base`. -/
@[simp] theorem segmentPushoutIBoolEquiv_symm_base (c : G₀) :
    (segmentPushoutIBoolEquiv φ hφ).symm (base φ c) =
      base (segmentMaps (φ false) (φ true) (hφ false) (hφ true)) c :=
  segmentBwd_base φ hφ c

/-- Canonical isomorphism `π₁Tree (segment (φ false) (φ true) ...) segmentSpanningTree.darts ≃*
PushoutI φ`. -/
noncomputable def segmentEquivBoolPushoutI :
    π₁Tree (segment (φ false) (φ true) (hφ false) (hφ true)) segmentSpanningTree.darts ≃*
      PushoutI φ :=
  (π₁Tree.equivPushoutI (φ false) (φ true) (hφ false) (hφ true)
    segmentSpanningTree_darts_nonempty).trans (segmentPushoutIBoolEquiv φ hφ)

/-- Definitional characterization of `segmentEquivBoolPushoutI`. -/
theorem segmentEquivBoolPushoutI_def :
    segmentEquivBoolPushoutI φ hφ =
      (π₁Tree.equivPushoutI (φ false) (φ true) (hφ false) (hφ true)
        segmentSpanningTree_darts_nonempty).trans (segmentPushoutIBoolEquiv φ hφ) := by
  rfl

/-- Evaluation of `segmentEquivBoolPushoutI` on the `false` vertex embedding. -/
@[simp] theorem segmentEquivBoolPushoutI_of_false (a : G false) :
    segmentEquivBoolPushoutI φ hφ (π₁Tree.of segmentSpanningTree.darts (false : segment.V) a) =
      of (φ := φ) false a := by
  rw [segmentEquivBoolPushoutI_def, MulEquiv.trans_apply]
  erw [π₁Tree.equivPushoutI_of]
  exact segmentPushoutIBoolEquiv_of_false φ hφ a

/-- Evaluation of `segmentEquivBoolPushoutI` on the `true` vertex embedding. -/
@[simp] theorem segmentEquivBoolPushoutI_of_true (b : G true) :
    segmentEquivBoolPushoutI φ hφ (π₁Tree.of segmentSpanningTree.darts (true : segment.V) b) =
      of (φ := φ) true b := by
  rw [segmentEquivBoolPushoutI_def, MulEquiv.trans_apply]
  erw [π₁Tree.equivPushoutI_of]
  exact segmentPushoutIBoolEquiv_of_true φ hφ b

/-- Evaluation of `(segmentEquivBoolPushoutI φ hφ).symm` on the `false` factor. -/
@[simp] theorem segmentEquivBoolPushoutI_symm_of_false (a : G false) :
    (segmentEquivBoolPushoutI φ hφ).symm (of (φ := φ) false a) =
      π₁Tree.of segmentSpanningTree.darts (false : segment.V) a :=
  (MulEquiv.symm_apply_eq (segmentEquivBoolPushoutI φ hφ)).mpr
    (segmentEquivBoolPushoutI_of_false φ hφ a).symm

/-- Evaluation of `(segmentEquivBoolPushoutI φ hφ).symm` on the `true` factor. -/
@[simp] theorem segmentEquivBoolPushoutI_symm_of_true (b : G true) :
    (segmentEquivBoolPushoutI φ hφ).symm (of (φ := φ) true b) =
      π₁Tree.of segmentSpanningTree.darts (true : segment.V) b :=
  (MulEquiv.symm_apply_eq (segmentEquivBoolPushoutI φ hφ)).mpr
    (segmentEquivBoolPushoutI_of_true φ hφ b).symm

/-- Canonical vertex-group identification at `src (orientDart false g₀)` with `G false`. -/
noncomputable def orientFalseCast (g₀ : segment.GeomEdge) :
    (segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup
      (segment.src (segmentSpanningTree.orientDart (false : segment.V) g₀)) ≃* G false :=
  MulEquiv.cast (M := (segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup)
    (congrArg segment.src (segmentSpanningTree_orientDart_false g₀))

/-- Definitional characterization of `orientFalseCast`. -/
theorem orientFalseCast_def (g₀ : segment.GeomEdge) :
    orientFalseCast φ hφ g₀ =
      MulEquiv.cast (M := (segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup)
        (congrArg segment.src (segmentSpanningTree_orientDart_false g₀)) := by
  rfl

/-- Canonical vertex-group identification at `src (orientDart true g₀)` with `G true`. -/
noncomputable def orientTrueCast (g₀ : segment.GeomEdge) :
    (segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup
      (segment.src (segmentSpanningTree.orientDart (true : segment.V) g₀)) ≃* G true :=
  MulEquiv.cast (M := (segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup)
    (congrArg segment.src (segmentSpanningTree_orientDart_true g₀))

/-- Definitional characterization of `orientTrueCast`. -/
theorem orientTrueCast_def (g₀ : segment.GeomEdge) :
    orientTrueCast φ hφ g₀ =
      MulEquiv.cast (M := (segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup)
        (congrArg segment.src (segmentSpanningTree_orientDart_true g₀)) := by
  rfl

private theorem piOneTree_of_cast {Γ : TauCeti.SerreGraph} (𝔸 : TauCeti.GraphOfGroups Γ)
    (T : Set Γ.E) {v₁ v₂ : Γ.V} (h : v₁ = v₂) (w : 𝔸.vertexGroup v₁) :
    π₁Tree.of (𝔸 := 𝔸) T v₁ w =
      π₁Tree.of (𝔸 := 𝔸) T v₂ (MulEquiv.cast (M := 𝔸.vertexGroup) h w) := by
  cases h
  rfl

private theorem piOneTree_of_orientDart_false (g₀ : segment.GeomEdge)
    (w : (segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup
      (segment.src (segmentSpanningTree.orientDart (false : segment.V) g₀))) :
    π₁Tree.of (𝔸 := segment (φ false) (φ true) (hφ false) (hφ true))
      segmentSpanningTree.darts
      (segment.src (segmentSpanningTree.orientDart (false : segment.V) g₀)) w =
    π₁Tree.of (𝔸 := segment (φ false) (φ true) (hφ false) (hφ true))
      segmentSpanningTree.darts (false : segment.V) (orientFalseCast φ hφ g₀ w) := by
  rw [orientFalseCast_def]
  exact piOneTree_of_cast (segment (φ false) (φ true) (hφ false) (hφ true))
    segmentSpanningTree.darts (congrArg segment.src (segmentSpanningTree_orientDart_false g₀)) w

private theorem piOneTree_of_orientDart_true (g₀ : segment.GeomEdge)
    (w : (segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup
      (segment.src (segmentSpanningTree.orientDart (true : segment.V) g₀))) :
    π₁Tree.of (𝔸 := segment (φ false) (φ true) (hφ false) (hφ true))
      segmentSpanningTree.darts
      (segment.src (segmentSpanningTree.orientDart (true : segment.V) g₀)) w =
    π₁Tree.of (𝔸 := segment (φ false) (φ true) (hφ false) (hφ true))
      segmentSpanningTree.darts (true : segment.V) (orientTrueCast φ hφ g₀ w) := by
  rw [orientTrueCast_def]
  exact piOneTree_of_cast (segment (φ false) (φ true) (hφ false) (hφ true))
    segmentSpanningTree.darts (congrArg segment.src (segmentSpanningTree_orientDart_true g₀)) w

/-- Across `segmentEquivBoolPushoutI`, `edgeDehnTwist` at base vertex `false` equals
`Monoid.PushoutI.leftDehnTwist` (with inverted parameter). -/
theorem leftDehnTwist_eq_mulAutCongr_edgeDehnTwist (g₀ : segment.GeomEdge)
    (z : Subgroup.centralizer
      (((segment (φ false) (φ true) (hφ false) (hφ true)).α
          (segmentSpanningTree.orientDart (false : segment.V) g₀)).range :
        Set ((segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup
          (segment.src (segmentSpanningTree.orientDart (false : segment.V) g₀)))))
    (z' : Subgroup.centralizer (Set.range (φ false)))
    (hz : (z' : G false) = orientFalseCast φ hφ g₀ z.1) :
    leftDehnTwist φ z'⁻¹ =
      MulAut.congr (segmentEquivBoolPushoutI φ hφ)
        (edgeDehnTwist (segment (φ false) (φ true) (hφ false) (hφ true))
          segmentSpanningTree (false : segment.V) g₀ z) := by
  have hmem_dart :
      segmentSpanningTree.orientDart (false : segment.V) g₀ ∈ segmentSpanningTree.darts := by
    rw [segmentSpanningTree_orientDart_false g₀]
    exact false_mem_segmentSpanningTree_darts
  ext x
  refine PushoutI.induction_on (motive := fun y ↦
    leftDehnTwist φ z'⁻¹ y =
      MulAut.congr (segmentEquivBoolPushoutI φ hφ)
        (edgeDehnTwist (segment (φ false) (φ true) (hφ false) (hφ true))
          segmentSpanningTree (false : segment.V) g₀ z) y)
    x (fun i y ↦ ?_) (fun c ↦ ?_) (fun u v hu hv ↦ ?_)
  · cases i
    · have hnot : (false : segment.V) ∉
          segmentSpanningTree.treeShadow (false : segment.V)
            (segmentSpanningTree.orientDart (false : segment.V) g₀) := by
        rw [segmentSpanningTree_orientDart_false g₀, segmentSpanningTree_treeShadow_false]
        intro h
        change (false : Bool) = true at h
        cases h
      simp only [leftDehnTwist_of_false, MulAut.congr_apply, MulEquiv.trans_apply,
        segmentEquivBoolPushoutI_symm_of_false]
      erw [edgeDehnTwist_def,
        dartDehnTwist_of_mem_darts_notMem (segment (φ false) (φ true) (hφ false) (hφ true))
          segmentSpanningTree (false : segment.V)
          (fun h ↦ segmentSpanningTree.isAwayFrom_orientDart (false : segment.V) h)
          hmem_dart z hnot y]
      exact (segmentEquivBoolPushoutI_of_false φ hφ y).symm
    · have hin : (true : segment.V) ∈
          segmentSpanningTree.treeShadow (false : segment.V)
            (segmentSpanningTree.orientDart (false : segment.V) g₀) := by
        rw [segmentSpanningTree_orientDart_false g₀, segmentSpanningTree_treeShadow_false]
        rfl
      have hof : π₁Tree.of (𝔸 := segment (φ false) (φ true) (hφ false) (hφ true))
            segmentSpanningTree.darts
            (segment.src (segmentSpanningTree.orientDart (false : segment.V) g₀)) z.1 =
          π₁Tree.of (𝔸 := segment (φ false) (φ true) (hφ false) (hφ true))
            segmentSpanningTree.darts (false : segment.V) (z' : G false) := by
        rw [piOneTree_of_orientDart_false φ hφ g₀ z.1, ← hz]
      simp only [leftDehnTwist_of_true, Subgroup.coe_inv, map_inv, inv_inv,
        MulAut.congr_apply, MulEquiv.trans_apply, segmentEquivBoolPushoutI_symm_of_true]
      erw [edgeDehnTwist_def,
        dartDehnTwist_of_mem_darts_mem (segment (φ false) (φ true) (hφ false) (hφ true))
          segmentSpanningTree (false : segment.V)
          (fun h ↦ segmentSpanningTree.isAwayFrom_orientDart (false : segment.V) h)
          hmem_dart z hin y,
        hof, map_mul, map_mul, map_inv]
      rw [segmentEquivBoolPushoutI_of_false, segmentEquivBoolPushoutI_of_true]
  · have hnot : (false : segment.V) ∉
        segmentSpanningTree.treeShadow (false : segment.V)
          (segmentSpanningTree.orientDart (false : segment.V) g₀) := by
      rw [segmentSpanningTree_orientDart_false g₀, segmentSpanningTree_treeShadow_false]
      intro h
      change (false : Bool) = true at h
      cases h
    rw [leftDehnTwist_base, ← of_apply_eq_base φ false c]
    simp only [MulAut.congr_apply, MulEquiv.trans_apply, segmentEquivBoolPushoutI_symm_of_false]
    erw [edgeDehnTwist_def,
      dartDehnTwist_of_mem_darts_notMem (segment (φ false) (φ true) (hφ false) (hφ true))
        segmentSpanningTree (false : segment.V)
        (fun h ↦ segmentSpanningTree.isAwayFrom_orientDart (false : segment.V) h)
        hmem_dart z hnot (φ false c)]
    exact (segmentEquivBoolPushoutI_of_false φ hφ (φ false c)).symm
  · simp only [map_mul, hu, hv]

/-- Across `segmentEquivBoolPushoutI`, `Monoid.PushoutI.dehnTwist` differs from `edgeDehnTwist` at
base vertex `true` only by inner conjugation by `of true z'`. -/
theorem dehnTwist_eq_conj_mul_mulAutCongr_edgeDehnTwist (g₀ : segment.GeomEdge)
    (z : Subgroup.centralizer
      (((segment (φ false) (φ true) (hφ false) (hφ true)).α
          (segmentSpanningTree.orientDart (true : segment.V) g₀)).range :
        Set ((segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup
          (segment.src (segmentSpanningTree.orientDart (true : segment.V) g₀)))))
    (z' : Subgroup.centralizer (Set.range (φ true)))
    (hz : (z' : G true) = orientTrueCast φ hφ g₀ z.1) :
    dehnTwist φ z' =
      MulAut.conj (of (φ := φ) true z'.1) *
        MulAut.congr (segmentEquivBoolPushoutI φ hφ)
          (edgeDehnTwist (segment (φ false) (φ true) (hφ false) (hφ true))
            segmentSpanningTree (true : segment.V) g₀ z) := by
  have hmem_dart :
      segmentSpanningTree.orientDart (true : segment.V) g₀ ∈ segmentSpanningTree.darts := by
    rw [segmentSpanningTree_orientDart_true g₀]
    exact true_mem_segmentSpanningTree_darts
  have hof : π₁Tree.of (𝔸 := segment (φ false) (φ true) (hφ false) (hφ true))
        segmentSpanningTree.darts
        (segment.src (segmentSpanningTree.orientDart (true : segment.V) g₀)) z.1 =
      π₁Tree.of (𝔸 := segment (φ false) (φ true) (hφ false) (hφ true))
        segmentSpanningTree.darts (true : segment.V) (z' : G true) := by
    rw [piOneTree_of_orientDart_true φ hφ g₀ z.1, ← hz]
  ext x
  refine PushoutI.induction_on (motive := fun y ↦
    dehnTwist φ z' y =
      (MulAut.conj (of (φ := φ) true z'.1) *
        MulAut.congr (segmentEquivBoolPushoutI φ hφ)
          (edgeDehnTwist (segment (φ false) (φ true) (hφ false) (hφ true))
            segmentSpanningTree (true : segment.V) g₀ z)) y)
    x (fun i y ↦ ?_) (fun c ↦ ?_) (fun u v hu hv ↦ ?_)
  · cases i
    · have hin : (false : segment.V) ∈
          segmentSpanningTree.treeShadow (true : segment.V)
            (segmentSpanningTree.orientDart (true : segment.V) g₀) := by
        rw [segmentSpanningTree_orientDart_true g₀, segmentSpanningTree_treeShadow_true]
        rfl
      simp only [dehnTwist_of_false, MulAut.mul_apply, MulAut.congr_apply, MulEquiv.trans_apply,
        MulAut.conj_apply, segmentEquivBoolPushoutI_symm_of_false]
      erw [edgeDehnTwist_def,
        dartDehnTwist_of_mem_darts_mem (segment (φ false) (φ true) (hφ false) (hφ true))
          segmentSpanningTree (true : segment.V)
          (fun h ↦ segmentSpanningTree.isAwayFrom_orientDart (true : segment.V) h)
          hmem_dart z hin y,
        hof, map_mul, map_mul, map_inv, segmentEquivBoolPushoutI_of_true,
        segmentEquivBoolPushoutI_of_false]
      group
    · have hnot : (true : segment.V) ∉
          segmentSpanningTree.treeShadow (true : segment.V)
            (segmentSpanningTree.orientDart (true : segment.V) g₀) := by
        rw [segmentSpanningTree_orientDart_true g₀, segmentSpanningTree_treeShadow_true]
        intro h
        change (true : Bool) = false at h
        cases h
      simp only [dehnTwist_of_true, MulAut.mul_apply, MulAut.congr_apply, MulEquiv.trans_apply,
        MulAut.conj_apply, segmentEquivBoolPushoutI_symm_of_true]
      erw [edgeDehnTwist_def,
        dartDehnTwist_of_mem_darts_notMem (segment (φ false) (φ true) (hφ false) (hφ true))
          segmentSpanningTree (true : segment.V)
          (fun h ↦ segmentSpanningTree.isAwayFrom_orientDart (true : segment.V) h)
          hmem_dart z hnot y,
        segmentEquivBoolPushoutI_of_true]
  · have hzcomm : (of (φ := φ) true z'.1) * of (φ := φ) true (φ true c) *
        (of (φ := φ) true z'.1)⁻¹ = of (φ := φ) true (φ true c) := by
      have hcomm := z'.2 (φ true c) ⟨c, rfl⟩
      rw [← map_mul, ← hcomm, map_mul, ← map_inv, ← map_mul]
      simp
    have hnot : (true : segment.V) ∉
        segmentSpanningTree.treeShadow (true : segment.V)
          (segmentSpanningTree.orientDart (true : segment.V) g₀) := by
      rw [segmentSpanningTree_orientDart_true g₀, segmentSpanningTree_treeShadow_true]
      intro h
      change (true : Bool) = false at h
      cases h
    rw [dehnTwist_base, ← of_apply_eq_base φ true c]
    simp only [MulAut.mul_apply, MulAut.congr_apply, MulEquiv.trans_apply, MulAut.conj_apply,
      segmentEquivBoolPushoutI_symm_of_true]
    erw [edgeDehnTwist_def,
      dartDehnTwist_of_mem_darts_notMem (segment (φ false) (φ true) (hφ false) (hφ true))
        segmentSpanningTree (true : segment.V)
        (fun h ↦ segmentSpanningTree.isAwayFrom_orientDart (true : segment.V) h)
        hmem_dart z hnot (φ true c),
      segmentEquivBoolPushoutI_of_true, hzcomm]
  · simp only [map_mul, hu, hv]

/-- In `MulAut.OutAut`, `Monoid.PushoutI.dehnTwist` corresponds directly to `edgeOuterDehnTwistHom`
under `MulAut.OutAut.congrOfMulEquiv (segmentEquivBoolPushoutI ...)`. -/
theorem mk'_dehnTwist_eq_congrOfMulEquiv_edgeOuterDehnTwistHom (g₀ : segment.GeomEdge)
    (z : Subgroup.centralizer
      (((segment (φ false) (φ true) (hφ false) (hφ true)).α
          (segmentSpanningTree.orientDart (true : segment.V) g₀)).range :
        Set ((segment (φ false) (φ true) (hφ false) (hφ true)).vertexGroup
          (segment.src (segmentSpanningTree.orientDart (true : segment.V) g₀)))))
    (z' : Subgroup.centralizer (Set.range (φ true)))
    (hz : (z' : G true) = orientTrueCast φ hφ g₀ z.1) :
    QuotientGroup.mk' (MulAut.innerAut (PushoutI φ)) (dehnTwist φ z') =
      MulAut.OutAut.congrOfMulEquiv (segmentEquivBoolPushoutI φ hφ)
        (edgeOuterDehnTwistHom (segment (φ false) (φ true) (hφ false) (hφ true))
          segmentSpanningTree (true : segment.V) g₀ z) := by
  rw [dehnTwist_eq_conj_mul_mulAutCongr_edgeDehnTwist φ hφ g₀ z z' hz, map_mul]
  have hin : QuotientGroup.mk' (MulAut.innerAut (PushoutI φ))
      (MulAut.conj (of (φ := φ) true z'.1)) = 1 := by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', MulAut.mem_innerAut_iff]
    exact ⟨_, rfl⟩
  rw [hin, one_mul, QuotientGroup.mk'_apply]
  erw [edgeOuterDehnTwistHom_apply]
  rw [MulAut.OutAut.congrOfMulEquiv_apply]

end SegmentEdgeTwistBridge

section GeneralPushoutIFamilyPreservation

variable {G₀ : Type u} {G : Bool → Type v} [Group G₀] [∀ b, Group (G b)]
  (φ : ∀ b : Bool, G₀ →* G b)

/-- Every amalgam right Dehn twist `Monoid.PushoutI.dehnTwist φ z` preserves the factor vertex
subgroup family `Set.range fun b ↦ (of b).range` up to conjugation. -/
theorem dehnTwist_preservesSubgroupFamily
    (z : Subgroup.centralizer (Set.range (φ true))) :
    MulAut.PreservesSubgroupFamily
      (Set.range fun b : Bool ↦ (of (φ := φ) b).range) (dehnTwist φ z) := by
  have hstep : ∀ (w : Subgroup.centralizer (Set.range (φ true))) (b : Bool),
      ∃ g : PushoutI φ,
        (((of (φ := φ) b).range).map (dehnTwist φ w).toMonoidHom).map
          (MulAut.conj g).toMonoidHom = (of (φ := φ) b).range := by
    intro w b
    rw [← Subgroup.map_top (of (φ := φ) b)]
    cases b
    · refine ⟨1, ?_⟩
      erw [map_dehnTwist_map_of_false]
      ext
      simp
    · refine ⟨(of (φ := φ) true w.1)⁻¹, ?_⟩
      erw [map_dehnTwist_map_of_true]
      rw [Subgroup.map_map]
      ext
      simp [MulAut.conj_apply, mul_assoc]
  rw [MulAut.preservesSubgroupFamily_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨g, hg⟩ := hstep z b
    exact ⟨(of b).range, ⟨b, rfl⟩, g, hg⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨g, hg⟩ := hstep z⁻¹ b
    refine ⟨(of b).range, ⟨b, rfl⟩, g, ?_⟩
    simpa only [← dehnTwist_inv] using hg

/-- Every amalgam right Dehn twist maps into `MulAut.OutAut.subgroupFamilyStabilizer`. -/
theorem mk'_dehnTwist_mem_subgroupFamilyStabilizer
    (z : Subgroup.centralizer (Set.range (φ true))) :
    QuotientGroup.mk' (MulAut.innerAut (PushoutI φ)) (dehnTwist φ z) ∈
      MulAut.OutAut.subgroupFamilyStabilizer
        (Set.range fun b : Bool ↦ (of (φ := φ) b).range) :=
  (MulAut.OutAut.mk'_mem_subgroupFamilyStabilizer_iff _ _).mpr
    (dehnTwist_preservesSubgroupFamily φ z)

/-- Every amalgam left Dehn twist `Monoid.PushoutI.leftDehnTwist φ z` preserves the factor vertex
subgroup family up to conjugation. -/
theorem leftDehnTwist_preservesSubgroupFamily
    (z : Subgroup.centralizer (Set.range (φ false))) :
    MulAut.PreservesSubgroupFamily
      (Set.range fun b : Bool ↦ (of (φ := φ) b).range) (leftDehnTwist φ z) := by
  have hstep : ∀ (w : Subgroup.centralizer (Set.range (φ false))) (b : Bool),
      ∃ g : PushoutI φ,
        (((of (φ := φ) b).range).map (leftDehnTwist φ w).toMonoidHom).map
          (MulAut.conj g).toMonoidHom = (of (φ := φ) b).range := by
    intro w b
    rw [← Subgroup.map_top (of (φ := φ) b)]
    cases b
    · refine ⟨1, ?_⟩
      erw [map_leftDehnTwist_map_of_false]
      ext
      simp
    · refine ⟨(of (φ := φ) false w.1)⁻¹, ?_⟩
      erw [map_leftDehnTwist_map_of_true]
      rw [Subgroup.map_map]
      ext
      simp [MulAut.conj_apply, mul_assoc]
  rw [MulAut.preservesSubgroupFamily_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨g, hg⟩ := hstep z b
    exact ⟨(of b).range, ⟨b, rfl⟩, g, hg⟩
  · rintro _ ⟨b, rfl⟩
    obtain ⟨g, hg⟩ := hstep z⁻¹ b
    refine ⟨(of b).range, ⟨b, rfl⟩, g, ?_⟩
    simpa only [← leftDehnTwist_inv] using hg

/-- Every amalgam left Dehn twist maps into `MulAut.OutAut.subgroupFamilyStabilizer`. -/
theorem mk'_leftDehnTwist_mem_subgroupFamilyStabilizer
    (z : Subgroup.centralizer (Set.range (φ false))) :
    QuotientGroup.mk' (MulAut.innerAut (PushoutI φ)) (leftDehnTwist φ z) ∈
      MulAut.OutAut.subgroupFamilyStabilizer
        (Set.range fun b : Bool ↦ (of (φ := φ) b).range) :=
  (MulAut.OutAut.mk'_mem_subgroupFamilyStabilizer_iff _ _).mpr
    (leftDehnTwist_preservesSubgroupFamily φ z)

end GeneralPushoutIFamilyPreservation

end Monoid.PushoutI

namespace HNNExtension

open TauCeti.SerreGraph TauCeti.GraphOfGroups

/-- Every HNN Dehn twist `HNNExtension.dehnTwist φ z` fixes the base group pointwise and hence
preserves `{(HNNExtension.of).range}` up to conjugation. -/
theorem dehnTwist_preservesSubgroupFamily {G : Type u} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) (z : Subgroup.centralizer (A : Set G)) :
    MulAut.PreservesSubgroupFamily ({(of (φ := φ)).range} : Set (Subgroup (HNNExtension G A B φ)))
      (dehnTwist φ z) := by
  have hstep : ∀ (w : Subgroup.centralizer (A : Set G)),
      (((of (φ := φ)).range).map (dehnTwist φ w).toMonoidHom).map
        (MulAut.conj (1 : HNNExtension G A B φ)).toMonoidHom = (of (φ := φ)).range := fun w ↦ by
    rw [← Subgroup.map_top (of (φ := φ))]
    erw [map_dehnTwist_map_of]
    ext
    simp
  rw [MulAut.preservesSubgroupFamily_iff]
  refine ⟨?_, ?_⟩
  · rintro _ rfl
    exact ⟨_, rfl, 1, hstep z⟩
  · rintro _ rfl
    refine ⟨_, rfl, 1, ?_⟩
    simpa only [← dehnTwist_inv] using hstep z⁻¹

/-- Every HNN Dehn twist maps into `MulAut.OutAut.subgroupFamilyStabilizer`. -/
theorem mk'_dehnTwist_mem_subgroupFamilyStabilizer {G : Type u} [Group G]
    {A B : Subgroup G} (φ : A ≃* B) (z : Subgroup.centralizer (A : Set G)) :
    QuotientGroup.mk' (MulAut.innerAut (HNNExtension G A B φ)) (dehnTwist φ z) ∈
      MulAut.OutAut.subgroupFamilyStabilizer
        ({(of (φ := φ)).range} : Set (Subgroup (HNNExtension G A B φ))) :=
  (MulAut.OutAut.mk'_mem_subgroupFamilyStabilizer_iff _ _).mpr
    (dehnTwist_preservesSubgroupFamily φ z)

end HNNExtension

/-! ### Section 2: Amalgam and HNN Centralizers and Outer Dehn Twist Criteria -/

private theorem isChain_append_of_symm {α : Type*} {R : α → α → Prop} :
    ∀ (l₁ l₂ : List α), l₁.IsChain R → l₂.IsChain R →
      (∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, R x y) → (l₁ ++ l₂).IsChain R
  | [], _, _, h₂, _ => h₂
  | [x], l₂, _, h₂, hlink => by
    cases l₂ with
    | nil => simp
    | cons y ys =>
      simpa using List.IsChain.cons_cons (hlink x (by simp) y (by simp)) h₂
  | x :: a :: t, l₂, h₁, h₂, hlink => by
    simp only [List.cons_append]
    exact List.IsChain.cons_cons (List.IsChain.rel h₁)
      (isChain_append_of_symm (a :: t) l₂ h₁.tail h₂ fun u hu v hv ↦
        hlink u (by simpa using hu) v hv)

private theorem isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ x y, R x y → R y x) :
    ∀ {l : List α}, l.IsChain R → l.reverse.IsChain R
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton x
  | x :: y :: t, h => by
    rw [List.reverse_cons]
    refine isChain_append_of_symm _ _ (isChain_reverse_of_symm hsymm h.tail)
      (List.isChain_singleton x) fun u hu z hz ↦ ?_
    simp only [Option.mem_def, List.head?_singleton, Option.some.injEq] at hz
    subst hz
    have hu_eq : u = y := by
      have hu' : u ∈ (y :: t).reverse.getLast? := hu
      rw [List.getLast?_reverse] at hu'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu'
      exact hu'.symm
    subst hu_eq
    exact hsymm x u (List.IsChain.rel h)

private theorem isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ x y, R x y → S (f x) (f y)) :
    ∀ {l : List α}, l.IsChain R → (l.map f).IsChain S
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton (f x)
  | x :: y :: _t, h =>
    List.IsChain.cons_cons (hf x y (List.IsChain.rel h))
      (isChain_map f hf h.tail)

namespace Monoid.PushoutI

section AmalgamOuterCriteria

private def sigmaToSum {G : Bool → Type u} : (Σ b : Bool, G b) → G false ⊕ G true
  | ⟨false, x⟩ => .inl x
  | ⟨true, x⟩ => .inr x

private def sigmaInv {G : Bool → Type u} [∀ b, Inv (G b)] :
    (Σ b : Bool, G b) → Σ b : Bool, G b
  | ⟨b, x⟩ => ⟨b, x⁻¹⟩

private theorem evalAmalgam_map_sigmaToSum {G₀ : Type v} {G : Bool → Type u}
    [Group G₀] [∀ b, Group (G b)] (φ : ∀ b : Bool, G₀ →* G b) (L : List (Σ b : Bool, G b)) :
    evalAmalgam (of (φ := φ) false) (of (φ := φ) true) (L.map sigmaToSum) =
      (L.map fun l ↦ of (φ := φ) l.1 l.2).prod := by
  induction L with
  | nil => simp [evalAmalgam_nil]
  | cons hd tl ih =>
    rcases hd with ⟨b, x⟩
    cases b <;> simp [sigmaToSum, evalAmalgam_cons_inl, evalAmalgam_cons_inr, ih]

private theorem prod_map_sigmaInv_reverse {G₀ : Type v} {G : Bool → Type u}
    [Group G₀] [∀ b, Group (G b)] (φ : ∀ b : Bool, G₀ →* G b) (L : List (Σ b : Bool, G b)) :
    ((L.reverse.map sigmaInv).map fun l ↦ of (φ := φ) l.1 l.2).prod =
      ((L.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹ := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨b, x⟩
    rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, ih]
    simp [sigmaInv, mul_inv_rev]

private theorem evalAmalgam_sandwich_notMem_range {G₀ : Type v} {G : Bool → Type u}
    [Group G₀] [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b}
    (hφ : ∀ b, Function.Injective (φ b))
    {L : List (Σ b : Bool, G b)} (hL : L ≠ [])
    (hc : L.IsChain (fun l l' ↦ l.1 ≠ l'.1))
    (hred : ∀ l ∈ L, l.2 ∉ (φ l.1).range)
    (hlast : (L.getLast hL).1 = true)
    {a₀ : G false} (ha₀ : a₀ ∉ (φ false).range) :
    (L.map fun l ↦ of (φ := φ) l.1 l.2).prod * of (φ := φ) false a₀ *
        ((L.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹ ∉
      (of (φ := φ) false).range := by
  let L_inv : List (Σ b : Bool, G b) := L.reverse.map sigmaInv
  let mid : List (Σ b : Bool, G b) := [⟨false, a₀⟩]
  let W : List (Σ b : Bool, G b) := L ++ mid ++ L_inv
  have hc_inv : L_inv.IsChain (fun l l' ↦ l.1 ≠ l'.1) := by
    have hrev : L.reverse.IsChain (fun l l' ↦ l.1 ≠ l'.1) :=
      isChain_reverse_of_symm (fun _ _ h ↦ h.symm) hc
    exact isChain_map sigmaInv (fun (l l' : Σ b : Bool, G b) (h : l.1 ≠ l'.1) ↦ h) hrev
  have hlink1 : (L ++ mid).IsChain (fun l l' ↦ l.1 ≠ l'.1) := by
    refine isChain_append_of_symm L mid hc (List.isChain_singleton _) ?_
    intro u hu y hy
    simp only [mid, Option.mem_def, List.head?_singleton, Option.some.injEq] at hy
    subst hy
    have hu_eq : u = L.getLast hL := by
      rw [List.getLast?_eq_some_getLast hL] at hu
      exact Option.some.inj hu.symm
    subst hu_eq
    simp [hlast]
  have hlink2 : W.IsChain (fun l l' ↦ l.1 ≠ l'.1) := by
    refine isChain_append_of_symm (L ++ mid) L_inv hlink1 hc_inv ?_
    intro u hu y hy
    have hu_eq : u = ⟨false, a₀⟩ := by
      rw [List.getLast?_append_of_ne_nil L (by simp [mid]), List.getLast?_singleton] at hu
      exact Option.some.inj hu.symm
    have hrev_ne : L.reverse ≠ [] := by simp [hL]
    have hy_fst : y.1 = (L.getLast hL).1 := by
      have hy' : y ∈ (L.reverse.map sigmaInv).head? := hy
      rw [List.head?_map, List.head?_reverse, List.getLast?_eq_some_getLast hL] at hy'
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hy'
      rw [← hy']
      rfl
    rw [hu_eq, hy_fst, hlast]
    exact Bool.false_ne_true
  have hredW : ∀ l ∈ W, l.2 ∉ (φ l.1).range := by
    intro l hl
    simp only [W, mid, List.mem_append, List.mem_singleton] at hl
    rcases hl with (hl | rfl) | hl
    · exact hred l hl
    · exact ha₀
    · simp only [L_inv, List.mem_map, List.mem_reverse] at hl
      obtain ⟨⟨b, g₀⟩, hg₀, rfl⟩ := hl
      exact fun hmem ↦ hred ⟨b, g₀⟩ hg₀ (((φ b).range.inv_mem_iff).mp hmem)
  have hlen : 2 ≤ (W.map sigmaToSum).length := by
    simp only [W, mid, List.length_map, List.length_append, List.length_singleton]
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
    omega
  have hchain_sum : (W.map sigmaToSum).IsChain (fun x y ↦ x.isLeft ≠ y.isLeft) := by
    refine isChain_map sigmaToSum (fun l₁ l₂ hne ↦ ?_) hlink2
    rcases l₁ with ⟨b₁, _⟩
    rcases l₂ with ⟨b₂, _⟩
    cases b₁ <;> cases b₂ <;> simp_all [sigmaToSum]
  have hmem_sum : ∀ x ∈ W.map sigmaToSum,
      Sum.elim (· ∉ (φ false).range) (· ∉ (φ true).range) x := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨⟨b, g₀⟩, hg₀, rfl⟩ := hx
    cases b
    · simpa only [sigmaToSum, Sum.elim_inl] using hredW ⟨false, g₀⟩ hg₀
    · simpa only [sigmaToSum, Sum.elim_inr] using hredW ⟨true, g₀⟩ hg₀
  have hnp : ¬ HasAmalgamPinch (φ false) (φ true) (W.map sigmaToSum) := by
    rw [not_hasAmalgamPinch_iff_of_two_le _ _ hlen]
    exact ⟨hchain_sum, hmem_sum⟩
  have heval_not := (evalAmalgam_notMem_range_of hφ hlen hnp).1
  have heval_eq : evalAmalgam (of (φ := φ) false) (of (φ := φ) true) (W.map sigmaToSum) =
      (L.map fun l ↦ of (φ := φ) l.1 l.2).prod * of (φ := φ) false a₀ *
        ((L.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹ := by
    rw [evalAmalgam_map_sigmaToSum]
    simp only [W, mid, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [prod_map_sigmaInv_reverse]
  rwa [← heval_eq]

private theorem isChain_getLast_of_append {α : Type*} {R : α → α → Prop} :
    ∀ (l₁ : List α) (a : α), (l₁ ++ [a]).IsChain R → (h₁ : l₁ ≠ []) → R (l₁.getLast h₁) a
  | [], _, _, h₁ => absurd rfl h₁
  | [_], _, h, _ => List.IsChain.rel h
  | _ :: y :: t, a, h, _ => by
    have h' : ((y :: t) ++ [a]).IsChain R := by simpa using h.tail
    exact isChain_getLast_of_append (y :: t) a h' (by simp)

private theorem list_eq_nil_of_commute_conj {G₀ : Type v} {G : Bool → Type u}
    [Group G₀] [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b}
    (hφ : ∀ b, Function.Injective (φ b)) {x : PushoutI φ} {g : G false}
    {L : List (Σ b : Bool, G b)} (hc : L.IsChain (fun l l' ↦ l.1 ≠ l'.1))
    (hred : ∀ l ∈ L, l.2 ∉ (φ l.1).range)
    (hhead : ∀ l ∈ L.head?, l.1 ≠ false)
    (hx : x = of (φ := φ) false g * (L.map fun l ↦ of (φ := φ) l.1 l.2).prod)
    (a_of : G false → G false) (ha : ∀ d : G false, a_of d ∉ (φ false).range)
    (hcomm : ∀ d : G false, Commute x (of (φ := φ) false (d⁻¹ * a_of d * d))) :
    L = [] := by
  by_contra hL
  cases hlst : L.getLast hL with
  | mk b_last d =>
    cases b_last
    · have hlen2 : 2 ≤ L.length := by
        by_contra hlt
        have hlen1 : L.length = 1 := by
          have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
          omega
        rcases L with _ | ⟨hd, tl⟩
        · exact hL rfl
        · have htl : tl = [] := by
            simp only [List.length_cons] at hlen1
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst htl
          have hhd := hhead hd (by simp)
          have hd_eq : hd = ⟨false, d⟩ := by simpa using hlst
          rw [hd_eq] at hhd
          exact hhd rfl
      let L' := L.dropLast
      have hL' : L' ≠ [] := by
        intro hnil
        have hlen_drop : L'.length = L.length - 1 := List.length_dropLast
        rw [hnil, List.length_nil] at hlen_drop
        omega
      have hdecomp : L = L' ++ [⟨false, d⟩] := by
        have h1 := (List.dropLast_append_getLast hL).symm
        rwa [hlst] at h1
      have hc' : L'.IsChain (fun l l' ↦ l.1 ≠ l'.1) := hc.prefix (List.dropLast_prefix L)
      have hred' : ∀ l ∈ L', l.2 ∉ (φ l.1).range :=
        fun l hl ↦ hred l (List.dropLast_subset L hl)
      have hlast' : (L'.getLast hL').1 = true := by
        have hne_pair : (L'.getLast hL').1 ≠ false :=
          isChain_getLast_of_append L' ⟨false, d⟩ (hdecomp ▸ hc) hL'
        cases h1 : (L'.getLast hL').1
        · exact absurd h1 hne_pair
        · rfl
      have hcd := hcomm d
      have hprod_decomp : (L.map fun l ↦ of (φ := φ) l.1 l.2).prod =
          (L'.map fun l ↦ of (φ := φ) l.1 l.2).prod * of (φ := φ) false d := by
        conv_lhs => rw [hdecomp]
        simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
      have hconj : (L'.map fun l ↦ of (φ := φ) l.1 l.2).prod * of (φ := φ) false (a_of d) *
          ((L'.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹ =
          of (φ := φ) false (g⁻¹ * (d⁻¹ * a_of d * d) * g) := by
        have hx' : x * of (φ := φ) false (d⁻¹ * a_of d * d) =
            of (φ := φ) false (d⁻¹ * a_of d * d) * x := hcd.eq
        rw [hx, hprod_decomp] at hx'
        have had : of (φ := φ) false d * of (φ := φ) false (d⁻¹ * a_of d * d) *
            (of (φ := φ) false d)⁻¹ = of (φ := φ) false (a_of d) := by
          simp only [← map_inv, ← map_mul]; congr 1; group
        calc (L'.map fun l ↦ of (φ := φ) l.1 l.2).prod * of (φ := φ) false (a_of d) *
              ((L'.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹
            = (of (φ := φ) false g)⁻¹ * (of (φ := φ) false g *
                ((L'.map fun l ↦ of (φ := φ) l.1 l.2).prod * of (φ := φ) false d) *
                of (φ := φ) false (d⁻¹ * a_of d * d)) *
                ((of (φ := φ) false d)⁻¹ *
                  ((L'.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹) := by
                rw [← had]; group
          _ = (of (φ := φ) false g)⁻¹ * (of (φ := φ) false (d⁻¹ * a_of d * d) *
                (of (φ := φ) false g *
                  ((L'.map fun l ↦ of (φ := φ) l.1 l.2).prod * of (φ := φ) false d))) *
                ((of (φ := φ) false d)⁻¹ *
                  ((L'.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹) := by rw [hx']
          _ = of (φ := φ) false (g⁻¹ * (d⁻¹ * a_of d * d) * g) := by
                simp only [map_mul, map_inv]; group
      exact evalAmalgam_sandwich_notMem_range hφ hL' hc' hred' hlast' (ha d)
        ⟨g⁻¹ * (d⁻¹ * a_of d * d) * g, hconj.symm⟩
    · have htrue : (L.getLast hL).1 = true := by rw [hlst]
      have hc0 := hcomm 1
      simp only [inv_one, one_mul, mul_one] at hc0
      have hconj : (L.map fun l ↦ of (φ := φ) l.1 l.2).prod * of (φ := φ) false (a_of 1) *
          ((L.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹ =
          of (φ := φ) false (g⁻¹ * a_of 1 * g) := by
        have hx' : x * of (φ := φ) false (a_of 1) = of (φ := φ) false (a_of 1) * x := hc0.eq
        rw [hx] at hx'
        calc (L.map fun l ↦ of (φ := φ) l.1 l.2).prod * of (φ := φ) false (a_of 1) *
              ((L.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹
            = (of (φ := φ) false g)⁻¹ * (of (φ := φ) false g *
                (L.map fun l ↦ of (φ := φ) l.1 l.2).prod * of (φ := φ) false (a_of 1)) *
                ((L.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹ := by group
          _ = (of (φ := φ) false g)⁻¹ * (of (φ := φ) false (a_of 1) *
                (of (φ := φ) false g * (L.map fun l ↦ of (φ := φ) l.1 l.2).prod)) *
                ((L.map fun l ↦ of (φ := φ) l.1 l.2).prod)⁻¹ := by rw [hx']
          _ = of (φ := φ) false (g⁻¹ * a_of 1 * g) := by
                simp only [map_mul, map_inv]; group
      exact evalAmalgam_sandwich_notMem_range hφ hL hc hred htrue (ha 1)
        ⟨g⁻¹ * a_of 1 * g, hconj.symm⟩

private theorem exists_nil_of_commute_of_false {G₀ : Type v} {G : Bool → Type u}
    [Group G₀] [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b}
    (hφ : ∀ b, Function.Injective (φ b))
    (x : PushoutI φ)
    (hcomm : ∃ a₀ : G false, a₀ ∉ (φ false).range ∧
      ∀ (d : G false), Commute x (of (φ := φ) false (d⁻¹ * a₀ * d))) :
    x ∈ (of (φ := φ) false).range := by
  obtain ⟨a₀, ha₀, hx_comm⟩ := hcomm
  obtain ⟨g, L, hc, hred, hhead, hx⟩ := exists_eq_of_mul_list_prod (φ := φ) false x
  have hL : L = [] :=
    list_eq_nil_of_commute_conj hφ hc hred hhead hx (fun _ ↦ a₀) (fun _ ↦ ha₀) hx_comm
  subst hL
  simp only [List.map_nil, List.prod_nil, mul_one] at hx
  exact ⟨g, hx.symm⟩

/-- In a non-degenerate amalgamated free product (`(φ false).range ≠ ⊤` with injective inclusions),
the centralizer of `(of false).range` inside `PushoutI φ` is `(Subgroup.center (G false)).map
(of false)`. -/
theorem centralizer_of_false_range_eq {G₀ : Type v} {G : Bool → Type u}
    [Group G₀] [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b}
    (hφ : ∀ b, Function.Injective (φ b)) (hne : (φ false).range ≠ ⊤) :
    Subgroup.centralizer ((of (φ := φ) false).range : Set (PushoutI φ)) =
      (Subgroup.center (G false)).map (of (φ := φ) false) := by
  have hne' : ∃ a₀ : G false, a₀ ∉ (φ false).range := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun a _ ↦ hall a)
  obtain ⟨a₀, ha₀⟩ := hne'
  apply le_antisymm
  · intro x hx
    have hx_range : x ∈ (of (φ := φ) false).range :=
      exists_nil_of_commute_of_false hφ x ⟨a₀, ha₀, fun d ↦
        (Subgroup.mem_centralizer_iff.mp hx _ ⟨d⁻¹ * a₀ * d, rfl⟩).symm⟩
    obtain ⟨g, rfl⟩ := hx_range
    refine ⟨g, Subgroup.mem_center_iff.mpr fun a ↦ of_injective hφ false ?_, rfl⟩
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.mp hx _ ⟨a, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hg a]

/-- If no `G false`-conjugate of `a` lies in `(φ false).range`, the centralizer of `of false a` in
`PushoutI φ` is `(Subgroup.centralizer {a}).map (of false)`. -/
theorem centralizer_of_false_eq_of_forall_conj {G₀ : Type v} {G : Bool → Type u}
    [Group G₀] [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b}
    (hφ : ∀ b, Function.Injective (φ b)) {a : G false}
    (ha : ∀ d : G false, d * a * d⁻¹ ∉ (φ false).range) :
    Subgroup.centralizer ({of (φ := φ) false a} : Set (PushoutI φ)) =
      (Subgroup.centralizer {a}).map (of (φ := φ) false) := by
  apply le_antisymm
  · intro x hx
    have hcomm : Commute x (of (φ := φ) false a) :=
      (Subgroup.mem_centralizer_iff.mp hx _ rfl).symm
    obtain ⟨g, L, hc, hred, hhead, hxg⟩ := exists_eq_of_mul_list_prod (φ := φ) false x
    have hL : L = [] :=
      list_eq_nil_of_commute_conj hφ hc hred hhead hxg (fun d ↦ d * a * d⁻¹) ha (fun d ↦ by
        have hsimp : d⁻¹ * (d * a * d⁻¹) * d = a := by group
        rwa [hsimp])
    subst hL
    simp only [List.map_nil, List.prod_nil, mul_one] at hxg
    refine ⟨g, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_, hxg.symm⟩
    rw [Set.mem_singleton_iff.mp hy]
    apply of_injective hφ false
    rw [map_mul, map_mul]
    have hcomm0 : of (φ := φ) false a * x = x * of (φ := φ) false a :=
      Subgroup.mem_centralizer_iff.mp hx _ rfl
    rwa [hxg] at hcomm0
  · rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, ← map_mul, ← map_mul,
      Subgroup.mem_centralizer_iff.mp hg a rfl]

/-- **Outer Triviality Criterion for Amalgam Dehn Twists**: when `φ` is injective, `(φ false).range
≠ ⊤`, and `Subgroup.center (G false) = ⊥`, `dehnTwist φ z` is inner iff `z ∈ center (G true)`. -/
theorem mk'_dehnTwist_eq_one_iff_of_center_eq_bot {G₀ : Type v} {G : Bool → Type u}
    [Group G₀] [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b}
    (hφ : ∀ b, Function.Injective (φ b)) (hne : (φ false).range ≠ ⊤)
    (hZ : Subgroup.center (G false) = ⊥)
    (z : Subgroup.centralizer (Set.range (φ true))) :
    QuotientGroup.mk' (MulAut.innerAut (PushoutI φ)) (dehnTwist φ z) = 1 ↔
      (z : G true) ∈ Subgroup.center (G true) := by
  constructor
  · intro h1
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', MulAut.mem_innerAut_iff] at h1
    obtain ⟨γ, hγ⟩ := h1
    have hmem : γ ∈ Subgroup.centralizer ((of (φ := φ) false).range : Set (PushoutI φ)) := by
      rintro _ ⟨a, rfl⟩
      have hconj := DFunLike.congr_fun hγ (of (φ := φ) false a)
      rw [dehnTwist_of_false, MulAut.conj_apply] at hconj
      exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
    rw [centralizer_of_false_range_eq hφ hne, hZ, Subgroup.map_bot] at hmem
    have hγ1 : γ = 1 := hmem
    rw [hγ1, map_one] at hγ
    exact (dehnTwist_eq_one_iff φ hφ z).mp hγ.symm
  · intro hz
    rw [dehnTwist_eq_one_of_mem_center φ z hz, map_one]

/-- **Infinite-Order Outer Dehn Twist Criterion**: when both vertex groups are centerless and
`(φ false).range ≠ ⊤`, any infinite-order centralizer parameter `z` induces an infinite-order outer
automorphism in `MulAut.OutAut (PushoutI φ)`. -/
theorem not_isOfFinOrder_mk'_dehnTwist_of_not_isOfFinOrder {G₀ : Type v} {G : Bool → Type u}
    [Group G₀] [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b}
    (hφ : ∀ b, Function.Injective (φ b)) (hne : (φ false).range ≠ ⊤)
    (hZf : Subgroup.center (G false) = ⊥) (hZt : Subgroup.center (G true) = ⊥)
    (z : Subgroup.centralizer (Set.range (φ true))) (hz : ¬ IsOfFinOrder (z : G true)) :
    ¬ IsOfFinOrder (QuotientGroup.mk' (MulAut.innerAut (PushoutI φ)) (dehnTwist φ z)) := by
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨n, hn_pos, hn⟩ := hfin
  have hpow : ∀ k : ℕ, dehnTwist φ z ^ k = dehnTwist φ (z ^ k) := by
    intro k
    induction k with
    | zero => simp [dehnTwist_one]
    | succ k ih => rw [pow_succ, pow_succ, ih, dehnTwist_mul]
  rw [← map_pow, hpow n, mk'_dehnTwist_eq_one_iff_of_center_eq_bot hφ hne hZf, hZt,
    Subgroup.mem_bot, Subgroup.coe_pow] at hn
  exact hz (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, hn⟩)

end AmalgamOuterCriteria

end Monoid.PushoutI

namespace HNNExtension

section HNNOuterCriteria

private theorem exists_not_mem_union_of_ne_top {G : Type u} [Group G] {A B : Subgroup G}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) : ∃ g₀ : G, g₀ ∉ A ∧ g₀ ∉ B := by
  have ha : ∃ a : G, a ∉ A := by
    by_contra h; push Not at h; exact hA (eq_top_iff.mpr fun x _ ↦ h x)
  have hb : ∃ b : G, b ∉ B := by
    by_contra h; push Not at h; exact hB (eq_top_iff.mpr fun x _ ↦ h x)
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  by_cases haB : a ∈ B
  · by_cases hbA : b ∈ A
    · refine ⟨a * b, fun h ↦ ?_, fun h ↦ ?_⟩
      · exact ha ((A.mul_mem_cancel_right hbA).mp h)
      · exact hb ((B.mul_mem_cancel_left haB).mp h)
    · exact ⟨b, hbA, hb⟩
  · exact ⟨a, ha, haB⟩

private def listHeadFst {G : Type u} : List (ℤˣ × G) → ℤˣ → ℤˣ
  | [], u_mid => u_mid
  | (u, _) :: _, _ => u

private theorem getLast?_cons_of_ne_nil {α : Type*} (a : α) :
    ∀ {l : List α}, l ≠ [] → (a :: l).getLast? = l.getLast?
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

private def hnnSandwichList {G : Type u} [Inv G] :
    List (ℤˣ × G) → ℤˣ → G → G → List (ℤˣ × G)
  | [], u_mid, a₀, tail => [(u_mid, a₀), (-u_mid, tail)]
  | (u, g) :: tl, u_mid, a₀, tail => (u, g) :: hnnSandwichList tl u_mid a₀ g⁻¹ ++ [(-u, tail)]

private theorem hnnSandwichList_ne_nil {G : Type u} [Inv G] (M : List (ℤˣ × G))
    (u_mid : ℤˣ) (a₀ tail : G) : hnnSandwichList M u_mid a₀ tail ≠ [] := by
  cases M <;> simp [hnnSandwichList]

private theorem hnnSandwichList_head? {G : Type u} [Inv G] (M : List (ℤˣ × G))
    (u_mid : ℤˣ) (a₀ tail : G) :
    ∀ y ∈ (hnnSandwichList M u_mid a₀ tail).head?, y.1 = listHeadFst M u_mid := by
  cases M with
  | nil => simp [hnnSandwichList, listHeadFst]
  | cons p tl =>
    rcases p with ⟨u, g⟩
    simp [hnnSandwichList, listHeadFst]

private theorem hnnSandwichList_getLast {G : Type u} [Inv G] :
    ∀ (M : List (ℤˣ × G)) (u_mid : ℤˣ) (a₀ tail : G),
      (hnnSandwichList M u_mid a₀ tail).getLast? = some (-(listHeadFst M u_mid), tail)
  | [], u_mid, a₀, tail => by simp [hnnSandwichList, listHeadFst]
  | (u, g) :: tl, u_mid, a₀, tail => by
    simp only [hnnSandwichList, listHeadFst]
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]

private theorem hnnSandwichList_prod {G : Type u} [Group G] {A B : Subgroup G} (φ : A ≃* B) :
    ∀ (M : List (ℤˣ × G)) (u_mid : ℤˣ) (a₀ tail : G),
      ((hnnSandwichList M u_mid a₀ tail).map
          fun x ↦ (t ^ (x.1 : ℤ) * of (φ := φ) x.2 : HNNExtension G A B φ)).prod =
        (M.map fun x ↦ t ^ (x.1 : ℤ) * of x.2).prod * t ^ (u_mid : ℤ) * of a₀ *
          t ^ (-u_mid : ℤ) *
          ((M.map fun x ↦ t ^ (x.1 : ℤ) * of x.2).prod)⁻¹ * of tail
  | [], u_mid, a₀, tail => by
    simp [hnnSandwichList, mul_assoc]
  | (u, g) :: tl, u_mid, a₀, tail => by
    have ih := hnnSandwichList_prod φ tl u_mid a₀ g⁻¹
    simp only [hnnSandwichList, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      List.map_nil, List.prod_nil, mul_one, ih, map_inv, mul_inv_rev, Units.val_neg, zpow_neg]
    group

private theorem hnnSandwichList_isChain {G : Type u} [Group G] (A B : Subgroup G) :
    ∀ (M : List (ℤˣ × G)) (u_mid : ℤˣ) (a₀ b₀ tail : G),
      a₀ ∉ A → a₀ ∉ B →
      (M ++ [(u_mid, b₀)]).IsChain (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) →
      (hnnSandwichList M u_mid a₀ tail).IsChain
        (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1)
  | [], u_mid, a₀, _b₀, tail, ha₀A, ha₀B, _ => by
    refine List.IsChain.cons_cons ?_ (List.isChain_singleton _)
    intro hmem
    rcases Int.units_eq_one_or u_mid with rfl | rfl
    · rw [toSubgroup_one] at hmem; exact absurd hmem ha₀A
    · rw [toSubgroup_neg_one] at hmem; exact absurd hmem ha₀B
  | (u, g) :: tl, u_mid, a₀, b₀, tail, ha₀A, ha₀B, hM => by
    have ih := hnnSandwichList_isChain A B tl u_mid a₀ b₀ g⁻¹ ha₀A ha₀B hM.tail
    have hlink : g ∈ toSubgroup A B u → u = listHeadFst tl u_mid := by
      cases htl : tl with
      | nil =>
        rw [htl] at hM
        simpa [listHeadFst] using List.IsChain.rel hM
      | cons hd' tl' =>
        rw [htl] at hM
        simpa [listHeadFst] using List.IsChain.rel hM
    have hfront : ((u, g) :: hnnSandwichList tl u_mid a₀ g⁻¹).IsChain
        (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
      refine isChain_append_of_symm [(u, g)] (hnnSandwichList tl u_mid a₀ g⁻¹)
        (List.isChain_singleton _) ih ?_
      intro x hx y hy
      simp only [Option.mem_def, List.getLast?_singleton, Option.some.injEq] at hx
      subst hx
      rw [hnnSandwichList_head? tl u_mid a₀ g⁻¹ y hy]
      exact hlink
    refine isChain_append_of_symm ((u, g) :: hnnSandwichList tl u_mid a₀ g⁻¹) [(-u, tail)]
      hfront (List.isChain_singleton _) ?_
    intro x hx y hy
    simp only [Option.mem_def, List.head?_singleton, Option.some.injEq] at hy
    subst hy
    have hlast_eq : x = (-(listHeadFst tl u_mid), g⁻¹) := by
      have hx' : x ∈ (hnnSandwichList tl u_mid a₀ g⁻¹).getLast? := by
        simpa only [Option.mem_def,
          getLast?_cons_of_ne_nil (u, g) (hnnSandwichList_ne_nil tl u_mid a₀ g⁻¹)] using hx
      rw [hnnSandwichList_getLast tl u_mid a₀ g⁻¹] at hx'
      exact Option.some.inj hx'.symm
    subst hlast_eq
    intro hg_inv
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or (listHeadFst tl u_mid) with hhd | hhd
    · rw [hhd]
    · rw [hhd] at hlink hg_inv
      have hg_mem : g ∈ toSubgroup A B 1 := by
        simpa [toSubgroup_one, Subgroup.inv_mem_iff] using hg_inv
      exact absurd (hlink hg_mem) (by decide)
    · rw [hhd] at hlink hg_inv
      have hg_mem : g ∈ toSubgroup A B (-1) := by
        simpa [toSubgroup_neg_one, Subgroup.inv_mem_iff] using hg_inv
      exact absurd (hlink hg_mem) (by decide)
    · rw [hhd]

/-- In an HNN extension `HNNExtension G A B φ` with proper associated subgroups `A ≠ ⊤` and
`B ≠ ⊤`, the centralizer of `of.range` equals `(Subgroup.center G).map of`. -/
theorem centralizer_of_range_eq {G : Type u} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    Subgroup.centralizer ((of (φ := φ)).range : Set (HNNExtension G A B φ)) =
      (Subgroup.center G).map (of (φ := φ)) := by
  obtain ⟨a₀, ha₀A, ha₀B⟩ := exists_not_mem_union_of_ne_top hA hB
  let d : NormalWord.TransversalPair G A B := Classical.arbitrary _
  apply le_antisymm
  · intro x hx
    let nw := NormalWord.equiv (φ := φ) (d := d) x
    have hx_prod : nw.prod φ = x := (NormalWord.equiv (φ := φ) (d := d)).symm_apply_apply x
    have hx_eval : (⟨nw.head, nw.toList⟩ : RawWord G).eval φ = x := by
      rw [RawWord.eval_def, ← hx_prod]
      rfl
    have hnil : nw.toList = [] := by
      by_contra hL
      let M := nw.toList.dropLast
      have hdecomp : nw.toList = M ++ [nw.toList.getLast hL] :=
        (List.dropLast_append_getLast hL).symm
      cases hlst : nw.toList.getLast hL with
      | mk u_last g_last =>
        have hchain_decomp : (M ++ [(u_last, g_last)]).IsChain
            (fun a b ↦ a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
          have h1 := nw.chain
          rwa [hdecomp, hlst] at h1
        let W : RawWord G := ⟨1, hnnSandwichList M u_last a₀ (1 : G)⟩
        have hW_ne : W.toList ≠ [] := hnnSandwichList_ne_nil M u_last a₀ 1
        have hW_np : ¬ W.HasPinch A B := by
          rw [RawWord.not_hasPinch_iff_isChain]
          exact hnnSandwichList_isChain A B M u_last a₀ g_last 1 ha₀A ha₀B hchain_decomp
        have hnot_mem : W.eval φ ∉ (of (φ := φ)).range :=
          RawWord.eval_notMem_of_range_of_not_hasPinch (φ := φ) hW_ne hW_np
        have ha_comm : x * of (φ := φ) (g_last⁻¹ * a₀ * g_last) =
            of (φ := φ) (g_last⁻¹ * a₀ * g_last) * x :=
          (Subgroup.mem_centralizer_iff.mp hx _ ⟨g_last⁻¹ * a₀ * g_last, rfl⟩).symm
        have hP_decomp : (nw.toList.map fun z ↦
            (t ^ (z.1 : ℤ) * of (φ := φ) z.2 : HNNExtension G A B φ)).prod =
            (M.map fun z ↦ t ^ (z.1 : ℤ) * of z.2).prod *
              (t ^ (u_last : ℤ) * of g_last) := by
          conv_lhs => rw [hdecomp, hlst]
          simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one]
        have hW_eval : W.eval φ =
            (M.map fun z ↦ (t ^ (z.1 : ℤ) * of (φ := φ) z.2 : HNNExtension G A B φ)).prod *
              t ^ (u_last : ℤ) * of a₀ * t ^ (-u_last : ℤ) *
              ((M.map fun z ↦ t ^ (z.1 : ℤ) * of z.2).prod)⁻¹ := by
          simp only [W, RawWord.eval_def, map_one, one_mul, hnnSandwichList_prod, mul_one]
        have hW_in_range : W.eval φ =
            of (φ := φ) (nw.head⁻¹ * (g_last⁻¹ * a₀ * g_last) * nw.head) := by
          rw [← hx_eval, RawWord.eval_def, hP_decomp] at ha_comm
          rw [hW_eval]
          have hgoal : (M.map fun z ↦
                (t ^ (z.1 : ℤ) * of (φ := φ) z.2 : HNNExtension G A B φ)).prod *
              t ^ (u_last : ℤ) * of a₀ * t ^ (-u_last : ℤ) *
              ((M.map fun z ↦ t ^ (z.1 : ℤ) * of z.2).prod)⁻¹ =
              (of (φ := φ) nw.head)⁻¹ *
                (of nw.head * ((M.map fun z ↦ t ^ (z.1 : ℤ) * of z.2).prod *
                  (t ^ (u_last : ℤ) * of g_last)) * of (g_last⁻¹ * a₀ * g_last)) *
                (of g_last)⁻¹ * t ^ (-u_last : ℤ) *
                ((M.map fun z ↦ t ^ (z.1 : ℤ) * of z.2).prod)⁻¹ := by
            simp only [map_mul, map_inv, zpow_neg]; group
          rw [hgoal, ha_comm]
          simp only [map_mul, map_inv, zpow_neg]; group
        exact hnot_mem ⟨_, hW_in_range.symm⟩
    have hx_of : x = of nw.head := by
      rw [← hx_eval, RawWord.eval_def, hnil]
      simp
    refine ⟨nw.head, Subgroup.mem_center_iff.mpr fun a ↦ of_injective (φ := φ) ?_, hx_of.symm⟩
    rw [map_mul, map_mul, ← hx_of]
    exact Subgroup.mem_centralizer_iff.mp hx _ ⟨a, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hg a]

/-- **Outer Triviality Criterion for HNN Dehn Twists**: when `A ≠ ⊤`, `B ≠ ⊤`, and
`Subgroup.center G = ⊥`, `HNNExtension.dehnTwist φ z` is inner iff `z = 1`. -/
theorem mk'_dehnTwist_eq_one_iff_of_center_eq_bot {G : Type u} [Group G] {A B : Subgroup G}
    (φ : A ≃* B) (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hZ : Subgroup.center G = ⊥)
    (z : Subgroup.centralizer (A : Set G)) :
    QuotientGroup.mk' (MulAut.innerAut (HNNExtension G A B φ)) (dehnTwist φ z) = 1 ↔ z = 1 := by
  constructor
  · intro h1
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk', MulAut.mem_innerAut_iff] at h1
    obtain ⟨γ, hγ⟩ := h1
    have hmem : γ ∈ Subgroup.centralizer ((of (φ := φ)).range : Set (HNNExtension G A B φ)) := by
      rintro _ ⟨a, rfl⟩
      have hconj := DFunLike.congr_fun hγ (of a)
      rw [dehnTwist_of, MulAut.conj_apply] at hconj
      exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
    rw [centralizer_of_range_eq φ hA hB, hZ, Subgroup.map_bot] at hmem
    have hγ1 : γ = 1 := hmem
    rw [hγ1, map_one] at hγ
    exact (dehnTwist_eq_one_iff φ z).mp hγ.symm
  · rintro rfl
    rw [dehnTwist_one, map_one]

end HNNOuterCriteria

end HNNExtension
