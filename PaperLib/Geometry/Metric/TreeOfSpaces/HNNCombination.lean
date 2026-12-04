module

public import PaperLib.Geometry.Metric.TreeOfSpaces.GroupAction
public import PaperLib.Topology.GeodesicQuasiIsometry

import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The HNN $\mathrm{CAT}(0)$ Combination Theorem and Equal-Speed Axis Amalgamation

Specialization of `PaperLib.Geometry.Metric.TreeOfSpaces.GroupAction` to Higman–Neumann–Neumann
extensions `HNNExtension B H₁ H₂ φ` acting on their Bass–Serre loop trees (under standard Lean
axioms):

1. **`HNNGluingDiagram` and explicit HNN tree-of-spaces realization**
   (`PaperLib.HNNExtension.HNNGluingDiagram`, `PaperLib.HNNExtension.HNNGluingDiagram.diagram`,
   `PaperLib.HNNExtension.HNNGluingDiagram.action`,
   `PaperLib.HNNExtension.HNNGluingDiagram.baseInV`,
   `PaperLib.HNNExtension.HNNGluingDiagram.toIsometryEquiv_of_baseInV`,
   `PaperLib.HNNExtension.HNNGluingDiagram.dist_t_smul_baseInV_eq`,
   `PaperLib.HNNExtension.HNNGluingDiagram.dist_t_inv_smul_baseInV_eq`).
2. **HNN $\mathrm{CAT}(0)$ combination theorem**
   (`PaperLib.HNNExtension.HNNGluingDiagram.isGeodesicallyConvex_range_attach`,
   `PaperLib.HNNExtension.HNNGluingDiagram.isMetricallyLocallyFinite`,
   `PaperLib.HNNExtension.HNNGluingDiagram.geometric_action_treeOfSpaces`,
   `PaperLib.HNNExtension.HNNGluingDiagram.isCATZeroGroup`).
3. **Equal-speed hyperbolic axis amalgamation**
   (`PaperLib.HNNExtension.exists_equalSpeedAxisHNN_isCATZeroGroup`).

## Main declarations
- `PaperLib.HNNExtension.HNNGluingDiagram`, `PaperLib.HNNExtension.HNNGluingDiagram.diagram`,
  `PaperLib.HNNExtension.HNNGluingDiagram.action`,
  `PaperLib.HNNExtension.HNNGluingDiagram.baseInV`,
  `PaperLib.HNNExtension.HNNGluingDiagram.toIsometryEquiv_of_baseInV`,
  `PaperLib.HNNExtension.HNNGluingDiagram.dist_t_smul_baseInV_eq`,
  `PaperLib.HNNExtension.HNNGluingDiagram.dist_t_inv_smul_baseInV_eq`.
- `PaperLib.HNNExtension.HNNGluingDiagram.isMetricallyLocallyFinite`,
  `PaperLib.HNNExtension.HNNGluingDiagram.geometric_action_treeOfSpaces`,
  `PaperLib.HNNExtension.HNNGluingDiagram.isCATZeroGroup`.
- `PaperLib.HNNExtension.exists_equalSpeedAxisHNN_isCATZeroGroup`.

## References
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  Chapter II.11.
- M. Bestvina and M. Feighn, *A combination theorem for negatively curved groups*,
  J. Differential Geom. 35 (1992), 85–101.
- J.-P. Serre, *Trees*, Springer, 1980.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer, 2001.
-/

public section

open Filter Function Set
open scoped Topology Pointwise

universe u w

namespace PaperLib.HNNExtension
open _root_.Metric (IsGeodesicallyConvex isGeodesicallyConvex_iff tendsto_atTop closedBall
  mem_closedBall)
open _root_.HNNExtension

/-! ### 1. HNN Geometric Gluing Data and Tree-of-Spaces Realization -/

section HNNCombination

/-- Geometric gluing data for an HNN extension `HNNExtension B H₁ H₂ φ`, consisting of a base
metric space `Y` with an isometric `B`-action, a nonempty edge metric space `Z` with an isometric
`C`-action, an isomorphism `j₁ : C ≃* H₁`, and equivariant isometric embeddings `ι₁, ι₂ : Z → Y`. -/
structure HNNGluingDiagram (B : Type u) [Group B] (H₁ H₂ : Subgroup B) (φ : H₁ ≃* H₂)
    (C : Type*) [Group C] (Y Z : Type w) [MetricSpace Y] [MetricSpace Z] [Nonempty Z]
    [MulAction B Y] [IsIsometricSMul B Y] [MulAction C Z] [IsIsometricSMul C Z] where
  /-- Identification of `C` with the source subgroup `H₁ ≤ B`. -/
  j₁ : C ≃* H₁
  /-- Source isometric attaching map `Z → Y`. -/
  ι₁ : Z → Y
  /-- Target isometric attaching map `Z → Y`. -/
  ι₂ : Z → Y
  /-- `ι₁` is an isometry. -/
  isometry_ι₁ : Isometry ι₁
  /-- `ι₂` is an isometry. -/
  isometry_ι₂ : Isometry ι₂
  /-- Equivariance `ι₁ (c • z) = (j₁ c : B) • ι₁ z`. -/
  equivariant_ι₁ : ∀ (c : C) (z : Z), ι₁ (c • z) = (j₁ c : B) • ι₁ z
  /-- Equivariance `ι₂ (c • z) = (φ (j₁ c) : B) • ι₂ z`. -/
  equivariant_ι₂ : ∀ (c : C) (z : Z), ι₂ (c • z) = (φ (j₁ c) : B) • ι₂ z

namespace HNNGluingDiagram

section Construction
variable {B : Type u} [Group B] {H₁ H₂ : Subgroup B} {φ : H₁ ≃* H₂}
  {C : Type*} [Group C] {Y Z : Type w} [MetricSpace Y] [MetricSpace Z] [Nonempty Z]
  [MulAction B Y] [IsIsometricSMul B Y] [MulAction C Z] [IsIsometricSMul C Z]
  (M : HNNGluingDiagram B H₁ H₂ φ C Y Z)

private noncomputable def repV (v : (bassSerreGTree φ).V) : HNNExtension B H₁ H₂ φ :=
  by classical exact if v = bassSerreBaseVertex φ then 1
    else (MulAction.exists_smul_eq (HNNExtension B H₁ H₂ φ) (bassSerreBaseVertex φ) v).choose

private lemma repV_v₀ : repV (φ := φ) (bassSerreBaseVertex φ) = 1 := by simp [repV]

private lemma repV_smul (v : (bassSerreGTree φ).V) :
    repV (φ := φ) v • bassSerreBaseVertex φ = v := by
  classical
  dsimp only [repV]; split_ifs with h
  · rw [h, one_smul]
  · exact (MulAction.exists_smul_eq (HNNExtension B H₁ H₂ φ) (bassSerreBaseVertex φ) v).choose_spec

private noncomputable def ofStabV {g : HNNExtension B H₁ H₂ φ}
    (hg : g • bassSerreBaseVertex φ = bassSerreBaseVertex φ) : B :=
  ((stabilizer_bassSerreBaseVertex φ ▸ hg : g ∈ (HNNExtension.of (φ := φ)).range)).choose

private lemma of_ofStabV {g : HNNExtension B H₁ H₂ φ}
    (hg : g • bassSerreBaseVertex φ = bassSerreBaseVertex φ) :
    HNNExtension.of (φ := φ) (ofStabV hg) = g :=
  ((stabilizer_bassSerreBaseVertex φ ▸ hg : g ∈ (HNNExtension.of (φ := φ)).range)).choose_spec

private noncomputable def cocycleV (g : HNNExtension B H₁ H₂ φ) (v : (bassSerreGTree φ).V) : B :=
  ofStabV (g := (repV (φ := φ) (g • v))⁻¹ * g * repV (φ := φ) v) (by
    rw [mul_smul, mul_smul, repV_smul, inv_smul_eq_iff, repV_smul])

private lemma of_cocycleV (g : HNNExtension B H₁ H₂ φ) (v : (bassSerreGTree φ).V) :
    HNNExtension.of (φ := φ) (cocycleV g v) =
      (repV (φ := φ) (g • v))⁻¹ * g * repV (φ := φ) v := of_ofStabV _

private lemma cocycleV_one (v : (bassSerreGTree φ).V) : cocycleV (φ := φ) 1 v = 1 :=
  HNNExtension.of_injective (φ := φ) <| by
    rw [of_cocycleV, map_one, one_smul, mul_one, inv_mul_cancel]

private lemma cocycleV_mul (g h : HNNExtension B H₁ H₂ φ) (v : (bassSerreGTree φ).V) :
    cocycleV (φ := φ) (g * h) v = cocycleV g (h • v) * cocycleV h v :=
  HNNExtension.of_injective (φ := φ) <| by
    rw [map_mul, of_cocycleV, of_cocycleV, of_cocycleV, mul_smul]; group

private lemma cocycleV_of_v₀ (b : B) :
    cocycleV (φ := φ) (HNNExtension.of b) (bassSerreBaseVertex φ) = b := by
  have hb_fix : HNNExtension.of (φ := φ) b • bassSerreBaseVertex φ = bassSerreBaseVertex φ := by
    change HNNExtension.of b ∈ MulAction.stabilizer _ (bassSerreBaseVertex φ)
    rw [stabilizer_bassSerreBaseVertex]; exact ⟨b, rfl⟩
  exact HNNExtension.of_injective (φ := φ) <| by rw [of_cocycleV, hb_fix, repV_v₀]; group

private def IsPosDart (e : (bassSerreGTree φ).E) : Prop :=
  ∃ g : HNNExtension B H₁ H₂ φ, g • bassSerreBaseDart φ = e

private lemma isPosDart_or_rev (e : (bassSerreGTree φ).E) :
    IsPosDart (φ := φ) e ∨ IsPosDart (φ := φ) ((bassSerreGTree φ).rev e) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (HNNExtension B H₁ H₂ φ)
    ((bassSerreGTree φ).toGeomEdge (bassSerreBaseDart φ)) ((bassSerreGTree φ).toGeomEdge e)
  have hg' : (bassSerreGTree φ).toGeomEdge (g • bassSerreBaseDart φ) =
      (bassSerreGTree φ).toGeomEdge e :=
    (TauCeti.GTree.smul_toGeomEdge_def g (bassSerreBaseDart φ)).symm.trans hg
  rcases ((bassSerreGTree φ).toSerreGraph.toGeomEdge_eq_toGeomEdge_iff).1 hg'.symm with h1 | h2
  · exact Or.inl ⟨g, h1⟩
  · exact Or.inr ⟨g, h2⟩

private lemma not_isPosDart_and_rev (e : (bassSerreGTree φ).E) :
    ¬ (IsPosDart (φ := φ) e ∧ IsPosDart (φ := φ) ((bassSerreGTree φ).rev e)) := by
  rintro ⟨⟨g₁, rfl⟩, ⟨g₂, hg₂⟩⟩
  have hinv : (g₂⁻¹ * g₁) • bassSerreBaseDart φ =
      (bassSerreGTree φ).rev (bassSerreBaseDart φ) := by
    have hg₂' := congrArg (bassSerreGTree φ).rev hg₂
    rw [(bassSerreGTree φ).rev_rev] at hg₂'
    rw [mul_smul, inv_smul_eq_iff, ← (bassSerreGTree φ).rev_smul]; exact hg₂'.symm
  exact (bassSerreGTree φ).smul_ne_rev (g₂⁻¹ * g₁) (bassSerreBaseDart φ) hinv

private lemma isPosDart_smul_iff (g : HNNExtension B H₁ H₂ φ) (e : (bassSerreGTree φ).E) :
    IsPosDart (φ := φ) (g • e) ↔ IsPosDart (φ := φ) e :=
  ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩,
   fun ⟨h, hh⟩ ↦ ⟨g * h, by rw [mul_smul, hh]⟩⟩

private noncomputable def repPos {e : (bassSerreGTree φ).E} (he : IsPosDart (φ := φ) e) :
    HNNExtension B H₁ H₂ φ :=
  by classical exact if e = bassSerreBaseDart φ then 1 else he.choose

private lemma repPos_e₀ : repPos (φ := φ) ⟨1, one_smul _ _⟩ = 1 := by simp [repPos]

private lemma repPos_smul {e : (bassSerreGTree φ).E} (he : IsPosDart (φ := φ) e) :
    repPos he • bassSerreBaseDart φ = e := by
  classical dsimp only [repPos]; split_ifs with h
  · rw [h, one_smul]
  · exact he.choose_spec

private noncomputable def repE (e : (bassSerreGTree φ).E) : HNNExtension B H₁ H₂ φ :=
  by classical exact if he : IsPosDart (φ := φ) e then repPos he
    else repPos ((isPosDart_or_rev e).resolve_left he)

private lemma repE_rev (e : (bassSerreGTree φ).E) :
    repE (φ := φ) ((bassSerreGTree φ).rev e) = repE (φ := φ) e := by
  classical
  dsimp only [repE]
  by_cases he : IsPosDart (φ := φ) e
  · have hnot : ¬ IsPosDart (φ := φ) ((bassSerreGTree φ).rev e) :=
      fun hr ↦ not_isPosDart_and_rev e ⟨he, hr⟩
    rw [dite_eq_right hnot, dite_eq_left he]
    congr 1; exact (bassSerreGTree φ).rev_rev e
  · have hr : IsPosDart (φ := φ) ((bassSerreGTree φ).rev e) := (isPosDart_or_rev e).resolve_left he
    rw [dite_eq_left hr, dite_eq_right he]

private lemma repE_e₀ : repE (φ := φ) (bassSerreBaseDart φ) = 1 := by
  classical
  have he₀ : IsPosDart (φ := φ) (bassSerreBaseDart φ) := ⟨1, one_smul _ _⟩
  rw [repE, dite_eq_left he₀]; exact repPos_e₀

private lemma repE_smul_pos {e : (bassSerreGTree φ).E} (he : IsPosDart (φ := φ) e) :
    repE (φ := φ) e • bassSerreBaseDart φ = e := by
  classical rw [repE, dite_eq_left he]; exact repPos_smul he

private lemma repE_smul_neg {e : (bassSerreGTree φ).E} (he : ¬ IsPosDart (φ := φ) e) :
    repE (φ := φ) e • (bassSerreGTree φ).rev (bassSerreBaseDart φ) = e := by
  have hr : IsPosDart (φ := φ) ((bassSerreGTree φ).rev e) := (isPosDart_or_rev e).resolve_left he
  rw [← repE_rev, ← (bassSerreGTree φ).rev_smul, repE_smul_pos hr, (bassSerreGTree φ).rev_rev]

private noncomputable def ofStabE {g : HNNExtension B H₁ H₂ φ}
    (hg : g • bassSerreBaseDart φ = bassSerreBaseDart φ) : C :=
  M.j₁.symm ((stabilizer_bassSerreBaseDart φ ▸ hg :
    g ∈ ((HNNExtension.of (φ := φ)).comp H₁.subtype).range)).choose

private lemma of_j₁_ofStabE {g : HNNExtension B H₁ H₂ φ}
    (hg : g • bassSerreBaseDart φ = bassSerreBaseDart φ) :
    HNNExtension.of (φ := φ) (M.j₁ (M.ofStabE hg) : B) = g := by
  have h := ((stabilizer_bassSerreBaseDart φ ▸ hg :
    g ∈ ((HNNExtension.of (φ := φ)).comp H₁.subtype).range)).choose_spec
  dsimp only [ofStabE]; rw [M.j₁.apply_symm_apply]; exact h

private noncomputable def cocycleE (g : HNNExtension B H₁ H₂ φ) (e : (bassSerreGTree φ).E) : C :=
  M.ofStabE (g := (repE (φ := φ) (g • e))⁻¹ * g * repE (φ := φ) e) (by
    by_cases he : IsPosDart (φ := φ) e
    · have hge : IsPosDart (φ := φ) (g • e) := (isPosDart_smul_iff g e).2 he
      rw [mul_smul, mul_smul, repE_smul_pos he, inv_smul_eq_iff, repE_smul_pos hge]
    · have hge : ¬ IsPosDart (φ := φ) (g • e) := mt (isPosDart_smul_iff g e).1 he
      apply (bassSerreGTree φ).rev_injective
      rw [(bassSerreGTree φ).rev_smul, mul_smul, mul_smul, repE_smul_neg he,
        inv_smul_eq_iff, repE_smul_neg hge])

private lemma of_j₁_cocycleE (g : HNNExtension B H₁ H₂ φ) (e : (bassSerreGTree φ).E) :
    HNNExtension.of (φ := φ) (M.j₁ (M.cocycleE g e) : B) =
      (repE (φ := φ) (g • e))⁻¹ * g * repE (φ := φ) e := M.of_j₁_ofStabE _

private lemma cocycleE_rev (g : HNNExtension B H₁ H₂ φ) (e : (bassSerreGTree φ).E) :
    M.cocycleE g ((bassSerreGTree φ).rev e) = M.cocycleE g e := by
  apply M.j₁.injective; apply Subtype.ext; apply HNNExtension.of_injective (φ := φ)
  rw [M.of_j₁_cocycleE, M.of_j₁_cocycleE, ← (bassSerreGTree φ).rev_smul, repE_rev, repE_rev]

private lemma cocycleE_one (e : (bassSerreGTree φ).E) : M.cocycleE 1 e = 1 := by
  apply M.j₁.injective; apply Subtype.ext; apply HNNExtension.of_injective (φ := φ)
  rw [M.of_j₁_cocycleE, map_one, Submonoid.coe_one, map_one, one_smul, mul_one, inv_mul_cancel]

private lemma cocycleE_mul (g h : HNNExtension B H₁ H₂ φ) (e : (bassSerreGTree φ).E) :
    M.cocycleE (g * h) e = M.cocycleE g (h • e) * M.cocycleE h e := by
  apply M.j₁.injective; apply Subtype.ext; apply HNNExtension.of_injective (φ := φ)
  rw [map_mul, Submonoid.coe_mul, map_mul, M.of_j₁_cocycleE, M.of_j₁_cocycleE, M.of_j₁_cocycleE,
    mul_smul]; group

private noncomputable def attachShiftPos {e : (bassSerreGTree φ).E}
    (he : IsPosDart (φ := φ) e) : B :=
  ofStabV (g := (repV (φ := φ) ((bassSerreGTree φ).src e))⁻¹ * repE (φ := φ) e) (by
    have hsrc : repE (φ := φ) e • bassSerreBaseVertex φ = (bassSerreGTree φ).src e := by
      rw [← bassSerreGTree_src_baseDart φ, ← (bassSerreGTree φ).src_smul, repE_smul_pos he]
    rw [mul_smul, hsrc, inv_smul_eq_iff, repV_smul])

private lemma of_attachShiftPos {e : (bassSerreGTree φ).E} (he : IsPosDart (φ := φ) e) :
    HNNExtension.of (φ := φ) (attachShiftPos he) =
      (repV (φ := φ) ((bassSerreGTree φ).src e))⁻¹ * repE (φ := φ) e := of_ofStabV _

private noncomputable def attachShiftNeg {e : (bassSerreGTree φ).E}
    (he : ¬ IsPosDart (φ := φ) e) : B :=
  ofStabV (g := (repV (φ := φ) ((bassSerreGTree φ).src e))⁻¹ * repE (φ := φ) e *
      (HNNExtension.t : HNNExtension B H₁ H₂ φ)⁻¹) (by
    have hsrc : (repE (φ := φ) e * (HNNExtension.t : HNNExtension B H₁ H₂ φ)⁻¹) •
        bassSerreBaseVertex φ = (bassSerreGTree φ).src e := by
      rw [mul_smul, ← bassSerreGTree_tgt_baseDart φ]
      change repE (φ := φ) e •
        (bassSerreGTree φ).src ((bassSerreGTree φ).rev (bassSerreBaseDart φ)) = _
      rw [← (bassSerreGTree φ).src_smul, repE_smul_neg he]
    rw [mul_assoc, mul_smul, hsrc, inv_smul_eq_iff, repV_smul])

private lemma of_attachShiftNeg {e : (bassSerreGTree φ).E} (he : ¬ IsPosDart (φ := φ) e) :
    HNNExtension.of (φ := φ) (attachShiftNeg he) =
      (repV (φ := φ) ((bassSerreGTree φ).src e))⁻¹ * repE (φ := φ) e *
        (HNNExtension.t : HNNExtension B H₁ H₂ φ)⁻¹ := of_ofStabV _

/-- Source attaching map `Z → Y` on dart `e` of `HNNExtension.bassSerreGTree φ`. -/
noncomputable def attachFun (e : (bassSerreGTree φ).E) : Z → Y :=
  by classical exact if he : IsPosDart (φ := φ) e then fun z ↦ attachShiftPos he • M.ι₁ z
    else fun z ↦ attachShiftNeg he • M.ι₂ z

theorem isometry_attachFun (e : (bassSerreGTree φ).E) : Isometry (M.attachFun e) := by
  classical
  dsimp only [attachFun]; split_ifs with he
  · exact (isometry_smul Y (attachShiftPos he)).comp M.isometry_ι₁
  · exact (isometry_smul Y (attachShiftNeg he)).comp M.isometry_ι₂

private lemma attachFun_compat (g : HNNExtension B H₁ H₂ φ) (e : (bassSerreGTree φ).E) (z : Z) :
    M.attachFun (g • e) (M.cocycleE g e • z) =
      cocycleV g ((bassSerreGTree φ).src e) • M.attachFun e z := by
  classical
  by_cases he : IsPosDart (φ := φ) e
  · have hge : IsPosDart (φ := φ) (g • e) := (isPosDart_smul_iff g e).2 he
    dsimp only [attachFun]
    rw [dite_eq_left hge, dite_eq_left he, M.equivariant_ι₁, smul_smul, smul_smul]
    refine congrArg (· • M.ι₁ z) (HNNExtension.of_injective (φ := φ) ?_)
    rw [map_mul, map_mul, of_attachShiftPos, M.of_j₁_cocycleE, of_cocycleV, of_attachShiftPos,
      (bassSerreGTree φ).src_smul]; group
  · have hge : ¬ IsPosDart (φ := φ) (g • e) := mt (isPosDart_smul_iff g e).1 he
    dsimp only [attachFun]
    rw [dite_eq_right hge, dite_eq_right he, M.equivariant_ι₂, smul_smul, smul_smul]
    refine congrArg (· • M.ι₂ z) (HNNExtension.of_injective (φ := φ) ?_)
    have hhnn : (HNNExtension.t : HNNExtension B H₁ H₂ φ)⁻¹ *
        HNNExtension.of (φ (M.j₁ (M.cocycleE g e)) : B) =
        HNNExtension.of (M.j₁ (M.cocycleE g e) : B) * HNNExtension.t⁻¹ := by
      have h := HNNExtension.t_mul_of (φ := φ) (M.j₁ (M.cocycleE g e))
      calc HNNExtension.t⁻¹ * HNNExtension.of (φ (M.j₁ (M.cocycleE g e)) : B)
          = HNNExtension.t⁻¹ * (HNNExtension.of (φ (M.j₁ (M.cocycleE g e)) : B) * HNNExtension.t) *
              HNNExtension.t⁻¹ := by group
        _ = HNNExtension.t⁻¹ * (HNNExtension.t * HNNExtension.of (M.j₁ (M.cocycleE g e) : B)) *
              HNNExtension.t⁻¹ := by rw [← h]
        _ = HNNExtension.of (M.j₁ (M.cocycleE g e) : B) * HNNExtension.t⁻¹ := by group
    rw [map_mul, map_mul, of_attachShiftNeg, mul_assoc _ _ (HNNExtension.of _), hhnn,
      M.of_j₁_cocycleE, of_cocycleV, of_attachShiftNeg, (bassSerreGTree φ).src_smul]; group

/-- **HNN Tree-of-Spaces Diagram** `M.diagram ε hε` of width `ε > 0` over
`(HNNExtension.bassSerreGTree φ).toSerreGraph` with constant vertex fiber `Y` and edge fiber `Z`. -/
noncomputable abbrev diagram (ε : ℝ) (hε : 0 < ε) :
    Metric.TreeOfSpacesDiagram.{u, u, w} (bassSerreGTree φ).toSerreGraph where
  isTree := (bassSerreGTree φ).isTree
  Y _ := Y
  instMetricY _ := inferInstance
  Z _ := Z
  instMetricZ _ := inferInstance
  instNonemptyZ _ := inferInstance
  revEquiv _ := IsometryEquiv.refl Z
  revEquiv_rev _ _ := HEq.rfl
  attach := M.attachFun
  isometry_attach := M.isometry_attachFun
  ε := ε
  ε_pos := hε

theorem diagram_ε (ε : ℝ) (hε : 0 < ε) : (M.diagram ε hε).ε = ε := by rfl

/-- **Equivariant HNN Action** `M.action ε hε` of `HNNExtension B H₁ H₂ φ` by isometries on
`TreeOfSpaces (M.diagram ε hε)`. -/
noncomputable def action (ε : ℝ) (hε : 0 < ε) :
    Metric.TreeOfSpacesAction (M.diagram ε hε) where
  α g v := Metric.smulIsometryEquiv (cocycleV (φ := φ) g v)
  β g e := Metric.smulIsometryEquiv (M.cocycleE g e)
  one_α v y := heq_of_eq (by
    rw [Metric.smulIsometryEquiv_apply, cocycleV_one]; exact one_smul B (y : Y))
  mul_α g h v y := heq_of_eq (by
    simp only [Metric.smulIsometryEquiv_apply, cocycleV_mul, mul_smul])
  one_β e z := heq_of_eq (by
    rw [Metric.smulIsometryEquiv_apply, M.cocycleE_one]; exact one_smul C (z : Z))
  mul_β g h e z := heq_of_eq (by
    simp only [Metric.smulIsometryEquiv_apply, M.cocycleE_mul, mul_smul])
  rev_compat g e z := heq_of_eq (by
    simp only [Metric.smulIsometryEquiv_apply, M.cocycleE_rev]; rfl)
  attach_compat g e z := heq_of_eq (by
    simp only [Metric.smulIsometryEquiv_apply]; exact M.attachFun_compat g e z)

/-- Rescaling the edge-cylinder width of `M.action ε₁ hε₁` to `ε₂` produces `M.action ε₂ hε₂`. -/
theorem action_withWidth (ε₁ : ℝ) (hε₁ : 0 < ε₁) (ε₂ : ℝ) (hε₂ : 0 < ε₂) :
    (M.action ε₁ hε₁).withWidth ε₂ hε₂ = M.action ε₂ hε₂ := by rfl

private lemma inV_diagram_eq {ε : ℝ} (hε : 0 < ε) {u v : (bassSerreGTree φ).V} (h : u = v)
    {y₁ : (M.diagram ε hε).Y u} {y₂ : (M.diagram ε hε).Y v} (hy : (y₁ : Y) = (y₂ : Y)) :
    Metric.TreeOfSpaces.inV (M.diagram ε hε) u y₁ =
      Metric.TreeOfSpaces.inV (M.diagram ε hε) v y₂ := by
  subst h; exact congrArg (Metric.TreeOfSpaces.inV (M.diagram ε hε) u) hy

private lemma eqRec_diagram_Y {ε : ℝ} (hε : 0 < ε) {u v : (bassSerreGTree φ).V} (h : u = v)
    (y : (M.diagram ε hε).Y u) :
    (Eq.rec (motive := fun x _ ↦ (M.diagram ε hε).Y x) y h : Y) = (y : Y) := by subst h; rfl

/-- Isometric base-vertex embedding `Y → TreeOfSpaces (M.diagram ε hε)` at
`bassSerreBaseVertex φ`. -/
@[expose] noncomputable def baseInV (ε : ℝ) (hε : 0 < ε) :
    Y → Metric.TreeOfSpaces (M.diagram ε hε) :=
  Metric.TreeOfSpaces.inV (M.diagram ε hε) (bassSerreBaseVertex φ)

theorem isometry_baseInV (ε : ℝ) (hε : 0 < ε) : Isometry (M.baseInV ε hε) :=
  Metric.TreeOfSpaces.isometry_inV (M.diagram ε hε) (bassSerreBaseVertex φ)

/-- `B`-equivariance of `M.baseInV ε hε` under `HNNExtension.of b`. -/
@[simp, grind =] theorem toIsometryEquiv_of_baseInV (ε : ℝ) (hε : 0 < ε) (b : B) (y : Y) :
    (M.action ε hε).toIsometryEquiv (HNNExtension.of b) (M.baseInV ε hε y) =
      M.baseInV ε hε (b • y) := by
  have hb_fix : HNNExtension.of (φ := φ) b • bassSerreBaseVertex φ = bassSerreBaseVertex φ := by
    change HNNExtension.of b ∈ MulAction.stabilizer _ (bassSerreBaseVertex φ)
    rw [stabilizer_bassSerreBaseVertex]; exact ⟨b, rfl⟩
  rw [baseInV, Metric.TreeOfSpacesAction.toIsometryEquiv_inV]
  refine M.inV_diagram_eq hε hb_fix ?_
  change Metric.smulIsometryEquiv (cocycleV (HNNExtension.of b) (bassSerreBaseVertex φ)) y = b • y
  rw [Metric.smulIsometryEquiv_apply, cocycleV_of_v₀]

/-- Exact bridge distance formula across the base HNN edge cylinder:
`dist (t • baseInV (ι₁ z₁)) (baseInV (ι₂ z₂)) = √(dist z₁ z₂ ^ 2 + ε ^ 2)`. -/
theorem dist_t_smul_baseInV_eq (ε : ℝ) (hε : 0 < ε) (z₁ z₂ : Z) :
    dist ((M.action ε hε).toIsometryEquiv HNNExtension.t (M.baseInV ε hε (M.ι₁ z₁)))
      (M.baseInV ε hε (M.ι₂ z₂)) = Real.sqrt (dist z₁ z₂ ^ 2 + ε ^ 2) := by
  let D := M.diagram ε hε
  let A := M.action ε hε
  let e₀ := bassSerreBaseDart φ
  have he₀_pos : IsPosDart (φ := φ) e₀ := ⟨1, one_smul _ _⟩
  have hshift₀ : attachShiftPos he₀_pos = 1 :=
    HNNExtension.of_injective (φ := φ) <| by
      rw [of_attachShiftPos, bassSerreGTree_src_baseDart, repV_v₀, repE_e₀, map_one]; group
  have hatt₀ : D.attach e₀ z₁ = M.ι₁ z₁ := by
    classical change M.attachFun e₀ z₁ = M.ι₁ z₁
    rw [attachFun, dite_eq_left he₀_pos, hshift₀, one_smul]
  have hbot : Metric.TreeOfSpaces.inE D e₀ (Metric.sliceZero D.ε D.ε_pos.le z₁) =
      M.baseInV ε hε (M.ι₁ z₁) := by
    rw [Metric.TreeOfSpaces.inE_sliceZero]
    exact M.inV_diagram_eq hε (bassSerreGTree_src_baseDart φ) hatt₀
  have he₀_rev_neg : ¬ IsPosDart (φ := φ) ((bassSerreGTree φ).rev e₀) :=
    fun hr ↦ not_isPosDart_and_rev e₀ ⟨he₀_pos, hr⟩
  have hprod_t : cocycleV (φ := φ) HNNExtension.t ((bassSerreGTree φ).tgt e₀) *
      attachShiftNeg he₀_rev_neg = 1 :=
    HNNExtension.of_injective (φ := φ) <| by
      have ht_tgt : (HNNExtension.t : HNNExtension B H₁ H₂ φ) • (bassSerreGTree φ).tgt e₀ =
          bassSerreBaseVertex φ := by rw [bassSerreGTree_tgt_baseDart, smul_inv_smul]
      rw [map_mul, map_one, of_cocycleV, of_attachShiftNeg]
      change ((repV (φ := φ) (HNNExtension.t • (bassSerreGTree φ).tgt e₀))⁻¹ *
          HNNExtension.t * repV (φ := φ) ((bassSerreGTree φ).tgt e₀)) *
        ((repV (φ := φ) ((bassSerreGTree φ).tgt e₀))⁻¹ *
          repE (φ := φ) ((bassSerreGTree φ).rev e₀) * HNNExtension.t⁻¹) = 1
      rw [ht_tgt, repV_v₀, repE_rev, repE_e₀]; group
  have htop : A.toIsometryEquiv HNNExtension.t
      (Metric.TreeOfSpaces.inE D e₀ (Metric.sliceTop D.ε D.ε_pos.le z₂)) =
      M.baseInV ε hε (M.ι₂ z₂) := by
    rw [Metric.TreeOfSpaces.inE_sliceTop, Metric.TreeOfSpacesAction.toIsometryEquiv_inV]
    have ht_tgt : (HNNExtension.t : HNNExtension B H₁ H₂ φ) • (bassSerreGTree φ).tgt e₀ =
        bassSerreBaseVertex φ := by rw [bassSerreGTree_tgt_baseDart, smul_inv_smul]
    refine M.inV_diagram_eq hε ht_tgt ?_
    classical
    change Metric.smulIsometryEquiv
      (cocycleV HNNExtension.t ((bassSerreGTree φ).tgt e₀))
      (M.attachFun ((bassSerreGTree φ).rev e₀) z₂) = M.ι₂ z₂
    rw [Metric.smulIsometryEquiv_apply, attachFun, dite_eq_right he₀_rev_neg, smul_smul, hprod_t,
      one_smul]
  rw [← hbot, ← htop, (A.toIsometryEquiv HNNExtension.t).isometry.dist_eq,
    Metric.TreeOfSpaces.dist_inE_inE, ← Real.sqrt_sq dist_nonneg, Metric.dist_edgeCylinder_sq]
  simp only [Metric.sliceZero_fst, Metric.sliceTop_fst, Metric.sliceZero_snd_coe,
    Metric.sliceTop_snd_coe, zero_sub, even_two, Even.neg_pow]
  rfl

/-- Symmetric bridge distance formula for `t⁻¹`:
`dist (t⁻¹ • baseInV (ι₂ z₂)) (baseInV (ι₁ z₁)) = √(dist z₁ z₂ ^ 2 + ε ^ 2)`. -/
theorem dist_t_inv_smul_baseInV_eq (ε : ℝ) (hε : 0 < ε) (z₁ z₂ : Z) :
    dist ((M.action ε hε).toIsometryEquiv HNNExtension.t⁻¹ (M.baseInV ε hε (M.ι₂ z₂)))
      (M.baseInV ε hε (M.ι₁ z₁)) = Real.sqrt (dist z₁ z₂ ^ 2 + ε ^ 2) := by
  have hiso := ((M.action ε hε).toIsometryEquiv HNNExtension.t).isometry.dist_eq
    ((M.action ε hε).toIsometryEquiv HNNExtension.t⁻¹ (M.baseInV ε hε (M.ι₂ z₂)))
    (M.baseInV ε hε (M.ι₁ z₁))
  rw [← (M.action ε hε).mul_toIsometryEquiv, mul_inv_cancel,
    (M.action ε hε).one_toIsometryEquiv, dist_comm] at hiso
  exact hiso.symm.trans (M.dist_t_smul_baseInV_eq ε hε z₁ z₂)

/-! ### 2. The HNN $\mathrm{CAT}(0)$ Combination Theorem -/

/-- Every attaching image `Set.range ((M.diagram ε hε).attach e)` is geodesically convex whenever
`Set.range M.ι₁` and `Set.range M.ι₂` are geodesically convex in `Y`. -/
theorem isGeodesicallyConvex_range_attach (ε : ℝ) (hε : 0 < ε)
    (hconv₁ : IsGeodesicallyConvex (Set.range M.ι₁))
    (hconv₂ : IsGeodesicallyConvex (Set.range M.ι₂)) (e : (bassSerreGTree φ).E) :
    IsGeodesicallyConvex (Set.range ((M.diagram ε hε).attach e)) := by
  classical
  change IsGeodesicallyConvex (Set.range (M.attachFun e))
  rw [attachFun]; split_ifs with he
  · have hfun : (fun z ↦ attachShiftPos he • M.ι₁ z) =
        (Metric.smulIsometryEquiv (X := Y) (attachShiftPos he)) ∘ M.ι₁ :=
      funext fun z ↦ (Metric.smulIsometryEquiv_apply _ _).symm
    rw [hfun]; exact Metric.IsGeodesicallyConvex.range_isometryEquiv_comp _ hconv₁
  · have hfun : (fun z ↦ attachShiftNeg he • M.ι₂ z) =
        (Metric.smulIsometryEquiv (X := Y) (attachShiftNeg he)) ∘ M.ι₂ :=
      funext fun z ↦ (Metric.smulIsometryEquiv_apply _ _).symm
    rw [hfun]; exact Metric.IsGeodesicallyConvex.range_isometryEquiv_comp _ hconv₂

/-- Metric local finiteness of `M.diagram ε hε` when `Y` is proper, `B` acts properly
discontinuously on `Y`, and `C` acts cocompactly on `Z`. -/
theorem isMetricallyLocallyFinite [ProperSpace Y] [ProperlyDiscontinuousSMul B Y]
    (hcoZ : ∃ K : Set Z, IsCompact K ∧ ∀ z : Z, ∃ c : C, c • z ∈ K) (ε : ℝ) (hε : 0 < ε) :
    (M.diagram ε hε).IsMetricallyLocallyFinite := by
  let D := M.diagram ε hε
  rw [Metric.TreeOfSpacesDiagram.isMetricallyLocallyFinite_iff]
  have hmlf_v₀ : ∀ (y₀ : D.Y (bassSerreBaseVertex φ)) (R : ℝ),
      {e : (bassSerreGTree φ).E | ∃ (h : (bassSerreGTree φ).src e = bassSerreBaseVertex φ)
        (z : D.Z e), dist (h ▸ D.attach e z) y₀ ≤ R}.Finite := fun y₀ R ↦ by
    let y₀Y : Y := y₀
    obtain ⟨KZ, hKZ_comp, hKZ_cov⟩ := hcoZ
    let actH₁ : MulAction H₁ Z := MulAction.compHom Z M.j₁.symm.toMonoidHom
    let _ : MulAction H₁ Z := actH₁
    have hfin₁ := Metric.finite_cosets_meeting_closedBall H₁ hKZ_comp
      (fun z ↦ by
        obtain ⟨c, hc⟩ := hKZ_cov z
        refine ⟨M.j₁ c, ?_⟩
        change M.j₁.symm (M.j₁ c) • z ∈ KZ; rwa [M.j₁.symm_apply_apply])
      M.isometry_ι₁.continuous
      (fun h z ↦ by
        change M.ι₁ (M.j₁.symm h • z) = (h : B) • M.ι₁ z
        rw [M.equivariant_ι₁, M.j₁.apply_symm_apply])
      y₀Y R
    let j₂Equiv : C ≃* H₂ := M.j₁.trans φ
    let actH₂ : MulAction H₂ Z := MulAction.compHom Z j₂Equiv.symm.toMonoidHom
    let _ : MulAction H₂ Z := actH₂
    have hfin₂ := Metric.finite_cosets_meeting_closedBall H₂ hKZ_comp
      (fun z ↦ by
        obtain ⟨c, hc⟩ := hKZ_cov z
        refine ⟨j₂Equiv c, ?_⟩
        change j₂Equiv.symm (j₂Equiv c) • z ∈ KZ; rwa [j₂Equiv.symm_apply_apply])
      M.isometry_ι₂.continuous
      (fun h z ↦ by
        change M.ι₂ (j₂Equiv.symm h • z) = (h : B) • M.ι₂ z
        rw [M.equivariant_ι₂]
        have hj : φ (M.j₁ (j₂Equiv.symm h)) = h := j₂Equiv.apply_symm_apply h
        rw [hj])
      y₀Y R
    let S := {e : (bassSerreGTree φ).E | ∃ (h : (bassSerreGTree φ).src e = bassSerreBaseVertex φ)
      (z : D.Z e), dist (h ▸ D.attach e z) y₀ ≤ R}
    have hpos_fin : {e ∈ S | IsPosDart (φ := φ) e}.Finite := by
      let toCoset₁ : {e ∈ S | IsPosDart (φ := φ) e} → B ⧸ H₁ :=
        fun e ↦ QuotientGroup.mk (attachShiftPos e.2.2)
      have hinj₁ : Injective toCoset₁ := by
        rintro ⟨e₁, ⟨hs₁, _⟩, hp₁⟩ ⟨e₂, ⟨hs₂, _⟩, hp₂⟩ heq
        apply Subtype.ext
        obtain ⟨h, hh⟩ : ∃ h : H₁, attachShiftPos hp₁ * (h : B) = attachShiftPos hp₂ :=
          ⟨⟨_, QuotientGroup.eq.1 heq⟩, mul_inv_cancel_left _ _⟩
        have hrep_eq : repE (φ := φ) e₁ * HNNExtension.of (h : B) = repE (φ := φ) e₂ := by
          have hm : HNNExtension.of (φ := φ) (attachShiftPos hp₁ * (h : B)) =
              HNNExtension.of (attachShiftPos hp₂) := congrArg _ hh
          rw [map_mul, of_attachShiftPos, of_attachShiftPos, hs₁, hs₂, repV_v₀] at hm
          group at hm; exact hm
        have hfix : HNNExtension.of (φ := φ) (h : B) • bassSerreBaseDart φ =
            bassSerreBaseDart φ := by
          change HNNExtension.of (h : B) ∈ MulAction.stabilizer _ (bassSerreBaseDart φ)
          rw [stabilizer_bassSerreBaseDart]; exact ⟨h, rfl⟩
        dsimp only
        rw [← repE_smul_pos hp₁, ← repE_smul_pos hp₂, ← hrep_eq, mul_smul, hfix]
      have : Finite {q : B ⧸ H₁ | ∃ (b : B) (z : Z),
          QuotientGroup.mk b = q ∧ dist (b • M.ι₁ z) y₀Y ≤ R} := hfin₁.to_subtype
      have hmap₁ : ∀ e : {e ∈ S | IsPosDart (φ := φ) e},
          ∃ (b : B) (z : Z), QuotientGroup.mk b = toCoset₁ e ∧ dist (b • M.ι₁ z) y₀Y ≤ R := by
        intro e
        obtain ⟨hs, z, hz⟩ := e.2.1
        refine ⟨attachShiftPos e.2.2, z, rfl, ?_⟩
        classical
        have hdist : dist (M.attachFun e.1 z) y₀Y ≤ R := by
          have hh : ((hs ▸ D.attach e.1 z : D.Y (bassSerreBaseVertex φ)) : Y) = M.attachFun e.1 z :=
            M.eqRec_diagram_Y hε hs (D.attach e.1 z)
          exact hh ▸ hz
        rwa [attachFun, dite_eq_left e.2.2] at hdist
      exact Set.finite_coe_iff.1 <| Finite.of_injective
        (f := fun e : {e ∈ S | IsPosDart (φ := φ) e} ↦ (⟨toCoset₁ e, hmap₁ e⟩ :
          {q : B ⧸ H₁ | ∃ (b : B) (z : Z), QuotientGroup.mk b = q ∧ dist (b • M.ι₁ z) y₀Y ≤ R}))
        (fun a b hab ↦ hinj₁ (congrArg Subtype.val hab))
    have hneg_fin : {e ∈ S | ¬ IsPosDart (φ := φ) e}.Finite := by
      let toCoset₂ : {e ∈ S | ¬ IsPosDart (φ := φ) e} → B ⧸ H₂ :=
        fun e ↦ QuotientGroup.mk (attachShiftNeg e.2.2)
      have hinj₂ : Injective toCoset₂ := by
        rintro ⟨e₁, ⟨hs₁, _⟩, hn₁⟩ ⟨e₂, ⟨hs₂, _⟩, hn₂⟩ heq
        apply Subtype.ext
        obtain ⟨h₂, hh₂⟩ : ∃ h₂ : H₂, attachShiftNeg hn₁ * (h₂ : B) = attachShiftNeg hn₂ :=
          ⟨⟨_, QuotientGroup.eq.1 heq⟩, mul_inv_cancel_left _ _⟩
        let h₁ := φ.symm h₂
        have hhnn : (HNNExtension.t : HNNExtension B H₁ H₂ φ)⁻¹ * HNNExtension.of (h₂ : B) =
            HNNExtension.of (h₁ : B) * HNNExtension.t⁻¹ := by
          have ht := HNNExtension.t_mul_of (φ := φ) h₁
          rw [φ.apply_symm_apply h₂] at ht
          calc HNNExtension.t⁻¹ * HNNExtension.of (h₂ : B)
              = HNNExtension.t⁻¹ * (HNNExtension.of (h₂ : B) * HNNExtension.t) *
                  HNNExtension.t⁻¹ := by group
            _ = HNNExtension.t⁻¹ * (HNNExtension.t * HNNExtension.of (h₁ : B)) *
                  HNNExtension.t⁻¹ := by rw [← ht]
            _ = HNNExtension.of (h₁ : B) * HNNExtension.t⁻¹ := by group
        have hrep_eq : repE (φ := φ) e₁ * HNNExtension.of (h₁ : B) = repE (φ := φ) e₂ := by
          have hm : HNNExtension.of (φ := φ) (attachShiftNeg hn₁ * (h₂ : B)) =
              HNNExtension.of (attachShiftNeg hn₂) := congrArg _ hh₂
          rw [map_mul, of_attachShiftNeg, of_attachShiftNeg, hs₁, hs₂, repV_v₀,
            mul_assoc _ _ (HNNExtension.of _), hhnn] at hm
          have hm' := congrArg (· * (HNNExtension.t : HNNExtension B H₁ H₂ φ)) hm
          group at hm'; exact hm'
        have hfix_rev : HNNExtension.of (φ := φ) (h₁ : B) •
            (bassSerreGTree φ).rev (bassSerreBaseDart φ) =
            (bassSerreGTree φ).rev (bassSerreBaseDart φ) := by
          rw [← (bassSerreGTree φ).rev_smul]; congr 1
          change HNNExtension.of (h₁ : B) ∈ MulAction.stabilizer _ (bassSerreBaseDart φ)
          rw [stabilizer_bassSerreBaseDart]; exact ⟨h₁, rfl⟩
        dsimp only
        rw [← repE_smul_neg hn₁, ← repE_smul_neg hn₂, ← hrep_eq, mul_smul, hfix_rev]
      have : Finite {q : B ⧸ H₂ | ∃ (b : B) (z : Z),
          QuotientGroup.mk b = q ∧ dist (b • M.ι₂ z) y₀Y ≤ R} := hfin₂.to_subtype
      have hmap₂ : ∀ e : {e ∈ S | ¬ IsPosDart (φ := φ) e},
          ∃ (b : B) (z : Z), QuotientGroup.mk b = toCoset₂ e ∧ dist (b • M.ι₂ z) y₀Y ≤ R := by
        intro e
        obtain ⟨hs, z, hz⟩ := e.2.1
        refine ⟨attachShiftNeg e.2.2, z, rfl, ?_⟩
        classical
        have hdist : dist (M.attachFun e.1 z) y₀Y ≤ R := by
          have hh : ((hs ▸ D.attach e.1 z : D.Y (bassSerreBaseVertex φ)) : Y) = M.attachFun e.1 z :=
            M.eqRec_diagram_Y hε hs (D.attach e.1 z)
          exact hh ▸ hz
        rwa [attachFun, dite_eq_right e.2.2] at hdist
      exact Set.finite_coe_iff.1 <| Finite.of_injective
        (f := fun e : {e ∈ S | ¬ IsPosDart (φ := φ) e} ↦ (⟨toCoset₂ e, hmap₂ e⟩ :
          {q : B ⧸ H₂ | ∃ (b : B) (z : Z), QuotientGroup.mk b = q ∧ dist (b • M.ι₂ z) y₀Y ≤ R}))
        (fun a b hab ↦ hinj₂ (congrArg Subtype.val hab))
    have hS_eq : S = {e ∈ S | IsPosDart (φ := φ) e} ∪ {e ∈ S | ¬ IsPosDart (φ := φ) e} := by
      ext e; simp only [mem_union, mem_sep_iff]; tauto
    change S.Finite; rw [hS_eq]; exact hpos_fin.union hneg_fin
  intro v y R
  let g := repV (φ := φ) v
  have hgv : g • bassSerreBaseVertex φ = v := repV_smul v
  let y₀ : D.Y (bassSerreBaseVertex φ) := cocycleV g⁻¹ v • (y : Y)
  refine (hmlf_v₀ y₀ R).image (g • ·) |>.subset ?_
  rintro e ⟨hse, z, hz⟩
  have hse' : (bassSerreGTree φ).src (g⁻¹ • e) = bassSerreBaseVertex φ := by
    rw [(bassSerreGTree φ).src_smul, hse, ← hgv, inv_smul_smul]
  let z' : D.Z (g⁻¹ • e) := M.cocycleE g⁻¹ e • (z : Z)
  refine ⟨g⁻¹ • e, ⟨hse', z', ?_⟩, smul_inv_smul g e⟩
  have hzY : dist (M.attachFun e z) (y : Y) ≤ R := by
    have hh : ((hse ▸ D.attach e z : D.Y v) : Y) = M.attachFun e z :=
      M.eqRec_diagram_Y hε hse (D.attach e z)
    exact hh ▸ hz
  have hh' : ((hse' ▸ D.attach (g⁻¹ • e) z' : D.Y (bassSerreBaseVertex φ)) : Y) =
      M.attachFun (g⁻¹ • e) (M.cocycleE g⁻¹ e • (z : Z)) :=
    M.eqRec_diagram_Y hε hse' (D.attach (g⁻¹ • e) z')
  change dist ((hse' ▸ D.attach (g⁻¹ • e) z' : D.Y (bassSerreBaseVertex φ)) : Y)
    (cocycleV g⁻¹ v • (y : Y)) ≤ R
  rw [hh', M.attachFun_compat g⁻¹ e z, hse, (isometry_smul Y (cocycleV g⁻¹ v)).dist_eq]
  exact hzY

/-- **HNN $\mathrm{CAT}(0)$ Combination Theorem (Geometric Action Form).**
If `Y` is a nonempty proper $\mathrm{CAT}(0)$ space with a properly discontinuous cocompact
isometric `B`-action, `Z` is proper with a cocompact isometric `C`-action, and both attaching
images `Set.range M.ι₁` and `Set.range M.ι₂` are geodesically convex in `Y`, then for every width
`ε > 0`, `TreeOfSpaces (M.diagram ε hε)` is a nonempty proper $\mathrm{CAT}(0)$ metric space on
which `HNNExtension B H₁ H₂ φ` acts properly discontinuously, cocompactly, and by isometries. -/
theorem geometric_action_treeOfSpaces [Nonempty Y] [ProperSpace Y] [TauCeti.IsCATZeroSpace Y]
    [ProperSpace Z] [ProperlyDiscontinuousSMul B Y]
    (hcoY : ∃ K : Set Y, IsCompact K ∧ ∀ y : Y, ∃ b : B, b • y ∈ K)
    (hcoZ : ∃ K : Set Z, IsCompact K ∧ ∀ z : Z, ∃ c : C, c • z ∈ K)
    (hconv₁ : IsGeodesicallyConvex (Set.range M.ι₁))
    (hconv₂ : IsGeodesicallyConvex (Set.range M.ι₂)) (ε : ℝ) (hε : 0 < ε) :
    let D := M.diagram ε hε
    let A := M.action ε hε
    Nonempty (Metric.TreeOfSpaces D) ∧
      ProperSpace (Metric.TreeOfSpaces D) ∧
      TauCeti.IsCATZeroSpace (Metric.TreeOfSpaces D) ∧
      @IsIsometricSMul (HNNExtension B H₁ H₂ φ) (Metric.TreeOfSpaces D) _ A.mulAction.toSMul ∧
      @ProperlyDiscontinuousSMul (HNNExtension B H₁ H₂ φ) (Metric.TreeOfSpaces D) _
        A.mulAction.toSMul ∧
      (let _ : MulAction (HNNExtension B H₁ H₂ φ) (Metric.TreeOfSpaces D) := A.mulAction
       CompactSpace (MulAction.orbitRel.Quotient (HNNExtension B H₁ H₂ φ)
         (Metric.TreeOfSpaces D))) ∧
      ∃ K : Set (Metric.TreeOfSpaces D), IsCompact K ∧
        ∀ p : Metric.TreeOfSpaces D, ∃ g : HNNExtension B H₁ H₂ φ, A.toIsometryEquiv g p ∈ K := by
  let D := M.diagram ε hε
  let A := M.action ε hε
  have : ∀ v : (bassSerreGTree φ).V, ProperSpace (D.Y v) := fun _ ↦ inferInstanceAs (ProperSpace Y)
  have : ∀ e : (bassSerreGTree φ).E, ProperSpace (D.Z e) := fun _ ↦ inferInstanceAs (ProperSpace Z)
  have : ∀ e : (bassSerreGTree φ).E, CompleteSpace (D.Z e) :=
    fun _ ↦ inferInstanceAs (CompleteSpace Z)
  have : ∀ v : (bassSerreGTree φ).V, TauCeti.IsCATZeroSpace (D.Y v) :=
    fun _ ↦ inferInstanceAs (TauCeti.IsCATZeroSpace Y)
  have hne : Nonempty (Metric.TreeOfSpaces D) := ⟨M.baseInV ε hε (Classical.arbitrary Y)⟩
  have hmlf : D.IsMetricallyLocallyFinite := M.isMetricallyLocallyFinite hcoZ ε hε
  have hprop : ProperSpace (Metric.TreeOfSpaces D) := Metric.TreeOfSpaces.properSpace D hmlf
  have hcat : TauCeti.IsCATZeroSpace (Metric.TreeOfSpaces D) :=
    Metric.TreeOfSpaces.isCATZeroSpace D (M.isGeodesicallyConvex_range_attach ε hε hconv₁ hconv₂)
  have hpd_stab : ∀ v : (bassSerreGTree φ).V,
      @ProperlyDiscontinuousSMul ↥(MulAction.stabilizer (HNNExtension B H₁ H₂ φ) v) (D.Y v) _
        (A.stabMulActionV v).toSMul := fun v ↦ by
    let _ : MulAction ↥(MulAction.stabilizer (HNNExtension B H₁ H₂ φ) v) (D.Y v) :=
      A.stabMulActionV v
    refine ⟨fun {K₁ K₂} hK₁ hK₂ ↦ ?_⟩
    let toB : ↥(MulAction.stabilizer (HNNExtension B H₁ H₂ φ) v) → B := fun h ↦ cocycleV h.1 v
    have hinj : Injective toB := fun h₁ h₂ heq ↦ by
      apply Subtype.ext
      have hm := congrArg (HNNExtension.of (φ := φ)) heq
      rw [of_cocycleV, of_cocycleV, h₁.2, h₂.2] at hm
      calc h₁.1 = repV v * ((repV v)⁻¹ * h₁.1 * repV v) * (repV v)⁻¹ := by group
        _ = repV v * ((repV v)⁻¹ * h₂.1 * repV v) * (repV v)⁻¹ := by rw [hm]
        _ = h₂.1 := by group
    have hfinB : {b : B | (((b • ·) '' (K₁ : Set Y)) ∩ (K₂ : Set Y)).Nonempty}.Finite :=
      ‹ProperlyDiscontinuousSMul B Y›.finite_disjoint_inter_image hK₁ hK₂
    refine (hfinB.preimage hinj.injOn).subset fun h ⟨y, ⟨y₁, hy₁, hy_eq⟩, hy₂⟩ ↦ ?_
    refine ⟨toB h • (y₁ : Y), ⟨y₁, hy₁, rfl⟩, ?_⟩
    have hsmul : ((A.stabMulActionV v).smul h y₁ : Y) = toB h • (y₁ : Y) := by
      apply (Metric.TreeOfSpaces.isometry_inV D v).injective
      rw [A.inV_stabSMulV v h y₁, Metric.TreeOfSpacesAction.toIsometryEquiv_inV]
      exact M.inV_diagram_eq hε h.2 (Metric.smulIsometryEquiv_apply _ _)
    have hyY : (y : Y) = toB h • (y₁ : Y) := hy_eq.symm.trans hsmul
    exact hyY ▸ hy₂
  have : Subsingleton (MulAction.orbitRel.Quotient (HNNExtension B H₁ H₂ φ)
      (bassSerreGTree φ).V) := ⟨fun q₁ q₂ ↦ by
    obtain ⟨v₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨v₂, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound (MulAction.exists_smul_eq _ v₂ v₁)⟩
  have : Subsingleton (MulAction.orbitRel.Quotient (HNNExtension B H₁ H₂ φ)
      (bassSerreGTree φ).GeomEdge) := ⟨fun q₁ q₂ ↦ by
    obtain ⟨e₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨e₂, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound (MulAction.exists_smul_eq _ e₂ e₁)⟩
  have hcoV : ∀ v : (bassSerreGTree φ).V, ∃ K : Set (D.Y v), IsCompact K ∧
      ∀ y : D.Y v, ∃ h : ↥(MulAction.stabilizer (HNNExtension B H₁ H₂ φ) v),
        (A.stabMulActionV v).smul h y ∈ K := fun v ↦ by
    obtain ⟨KY, hKY_comp, hKY_cov⟩ := hcoY
    refine ⟨KY, hKY_comp, fun y ↦ ?_⟩
    obtain ⟨b, hb⟩ := hKY_cov (y : Y)
    let g := repV (φ := φ) v * HNNExtension.of b * (repV (φ := φ) v)⁻¹
    have hgv : g ∈ MulAction.stabilizer (HNNExtension B H₁ H₂ φ) v := by
      have hb₀ : HNNExtension.of (φ := φ) b • bassSerreBaseVertex φ = bassSerreBaseVertex φ := by
        change HNNExtension.of b ∈ MulAction.stabilizer _ (bassSerreBaseVertex φ)
        rw [stabilizer_bassSerreBaseVertex]; exact ⟨b, rfl⟩
      have hinv : (repV (φ := φ) v)⁻¹ • v = bassSerreBaseVertex φ := by
        rw [inv_smul_eq_iff, repV_smul]
      change g • v = v; dsimp only [g]; rw [mul_smul, mul_smul, hinv, hb₀, repV_smul]
    have hcoc : cocycleV g v = b := HNNExtension.of_injective (φ := φ) <| by
      have hgv' : g • v = v := hgv
      rw [of_cocycleV, hgv']; dsimp only [g]; group
    refine ⟨⟨g, hgv⟩, ?_⟩
    have hsmul : ((A.stabMulActionV v).smul ⟨g, hgv⟩ y : Y) = b • (y : Y) := by
      apply (Metric.TreeOfSpaces.isometry_inV D v).injective
      rw [A.inV_stabSMulV v ⟨g, hgv⟩ y, Metric.TreeOfSpacesAction.toIsometryEquiv_inV]
      exact M.inV_diagram_eq hε hgv
        ((Metric.smulIsometryEquiv_apply _ _).trans (congrArg (· • (y : Y)) hcoc))
    exact hsmul.symm ▸ hb
  have hcoE : ∀ e : (bassSerreGTree φ).E, ∃ L : Set (D.Z e), IsCompact L ∧
      ∀ z : D.Z e, ∃ h : ↥(MulAction.stabilizer (HNNExtension B H₁ H₂ φ) e),
        (A.stabMulActionE e).smul h z ∈ L := fun e ↦ by
    obtain ⟨KZ, hKZ_comp, hKZ_cov⟩ := hcoZ
    refine ⟨KZ, hKZ_comp, fun z ↦ ?_⟩
    obtain ⟨c, hc⟩ := hKZ_cov (z : Z)
    let g := repE (φ := φ) e * HNNExtension.of (M.j₁ c : B) * (repE (φ := φ) e)⁻¹
    have hge : g ∈ MulAction.stabilizer (HNNExtension B H₁ H₂ φ) e := by
      have hc₀ : HNNExtension.of (φ := φ) (M.j₁ c : B) • bassSerreBaseDart φ =
          bassSerreBaseDart φ := by
        change HNNExtension.of (M.j₁ c : B) ∈ MulAction.stabilizer _ (bassSerreBaseDart φ)
        rw [stabilizer_bassSerreBaseDart]; exact ⟨M.j₁ c, rfl⟩
      change g • e = e
      by_cases he : IsPosDart (φ := φ) e
      · have hinv : (repE (φ := φ) e)⁻¹ • e = bassSerreBaseDart φ := by
          rw [inv_smul_eq_iff, repE_smul_pos he]
        dsimp only [g]; rw [mul_smul, mul_smul, hinv, hc₀, repE_smul_pos he]
      · have hinv : (repE (φ := φ) e)⁻¹ • e = (bassSerreGTree φ).rev (bassSerreBaseDart φ) := by
          rw [inv_smul_eq_iff, repE_smul_neg he]
        have hc₀_rev : HNNExtension.of (φ := φ) (M.j₁ c : B) •
            (bassSerreGTree φ).rev (bassSerreBaseDart φ) =
            (bassSerreGTree φ).rev (bassSerreBaseDart φ) := by
          rw [← (bassSerreGTree φ).rev_smul, hc₀]
        dsimp only [g]; rw [mul_smul, mul_smul, hinv, hc₀_rev, repE_smul_neg he]
    have hcoc : M.cocycleE g e = c := by
      have hge' : g • e = e := hge
      apply M.j₁.injective; apply Subtype.ext; apply HNNExtension.of_injective (φ := φ)
      rw [M.of_j₁_cocycleE, hge']; dsimp only [g]; group
    refine ⟨⟨g, hge⟩, ?_⟩
    have hsmul : ((A.stabMulActionE e).smul ⟨g, hge⟩ z : Z) = c • (z : Z) := by
      let t₀ : Icc (0 : ℝ) D.ε := ⟨0, left_mem_Icc.2 D.ε_pos.le⟩
      have hinE : Metric.TreeOfSpaces.inE D e
          (WithLp.toLp 2 ((A.stabMulActionE e).smul ⟨g, hge⟩ z, t₀)) =
          Metric.TreeOfSpaces.inE D e (WithLp.toLp 2 (c • (z : Z), t₀)) := by
        rw [A.inE_stabSMulE e ⟨g, hge⟩ z t₀, Metric.TreeOfSpacesAction.toIsometryEquiv_inE]
        have hge' : g • e = e := hge
        have hcyl : Metric.mapCylinderFiber (A.β g e) (WithLp.toLp 2 (z, t₀)) =
            WithLp.toLp 2 (c • (z : Z), t₀) :=
          WithLp.ofLp_injective 2 <| Prod.ext
            ((Metric.mapCylinderFiber_fst _ _).trans
              ((Metric.smulIsometryEquiv_apply _ _).trans (congrArg (· • (z : Z)) hcoc)))
            (Metric.mapCylinderFiber_snd _ _)
        rw [hcyl]
        have hsub : ∀ {d₁ d₂ : (bassSerreGTree φ).E}, d₁ = d₂ → ∀ {z₁ : D.Z d₁} {z₂ : D.Z d₂},
            (z₁ : Z) = (z₂ : Z) → Metric.TreeOfSpaces.inE D d₁ (WithLp.toLp 2 (z₁, t₀)) =
              Metric.TreeOfSpaces.inE D d₂ (WithLp.toLp 2 (z₂, t₀)) := by
          rintro _ _ rfl _ _ hz; exact congrArg (fun w : Z ↦
            Metric.TreeOfSpaces.inE D _ (WithLp.toLp 2 (w, t₀))) hz
        exact hsub hge' rfl
      exact congrArg WithLp.fst ((Metric.TreeOfSpaces.isometry_inE D e).injective hinE)
    exact hsmul.symm ▸ hc
  exact ⟨hne, hprop, hcat, A.isIsometricSMul, A.properlyDiscontinuousSMul hmlf hpd_stab,
    A.compactSpace_orbitRelQuotient hcoV hcoE, A.exists_isCompact_smul_mem hcoV hcoE⟩

/-- In `Type 0`, `HNNGluingDiagram` upgrades directly to `TauCeti.IsCATZeroGroup` on
`HNNExtension B H₁ H₂ φ`. -/
theorem isCATZeroGroup {B₀ : Type} [Group B₀] {H₁₀ H₂₀ : Subgroup B₀} {φ₀ : H₁₀ ≃* H₂₀}
    {C₀ : Type*} [Group C₀] {Y₀ Z₀ : Type} [MetricSpace Y₀] [MetricSpace Z₀] [Nonempty Z₀]
    [MulAction B₀ Y₀] [IsIsometricSMul B₀ Y₀] [MulAction C₀ Z₀] [IsIsometricSMul C₀ Z₀]
    (M₀ : HNNGluingDiagram B₀ H₁₀ H₂₀ φ₀ C₀ Y₀ Z₀) [Nonempty Y₀] [ProperSpace Y₀]
    [TauCeti.IsCATZeroSpace Y₀] [ProperSpace Z₀] [ProperlyDiscontinuousSMul B₀ Y₀]
    (hcoY : ∃ K : Set Y₀, IsCompact K ∧ ∀ y : Y₀, ∃ b : B₀, b • y ∈ K)
    (hcoZ : ∃ K : Set Z₀, IsCompact K ∧ ∀ z : Z₀, ∃ c : C₀, c • z ∈ K)
    (hconv₁ : IsGeodesicallyConvex (Set.range M₀.ι₁))
    (hconv₂ : IsGeodesicallyConvex (Set.range M₀.ι₂)) :
    TauCeti.IsCATZeroGroup (HNNExtension B₀ H₁₀ H₂₀ φ₀) := by
  let D := M₀.diagram 1 zero_lt_one
  let A := M₀.action 1 zero_lt_one
  have : ∀ e, CompleteSpace (D.Z e) := fun _ ↦ inferInstanceAs (CompleteSpace Z₀)
  obtain ⟨hne, hprop, hcat, hiso, hpd, hquot_comp, -⟩ :=
    M₀.geometric_action_treeOfSpaces hcoY hcoZ hconv₁ hconv₂ 1 zero_lt_one
  let _ : ProperSpace (Metric.TreeOfSpaces D) := hprop
  let _ : MulAction (HNNExtension B₀ H₁₀ H₂₀ φ₀) (Metric.TreeOfSpaces D) := A.mulAction
  let _ : IsIsometricSMul (HNNExtension B₀ H₁₀ H₂₀ φ₀) (Metric.TreeOfSpaces D) := hiso
  let _ : TopologicalSpace (HNNExtension B₀ H₁₀ H₂₀ φ₀) := ⊥
  let _ : DiscreteTopology (HNNExtension B₀ H₁₀ H₂₀ φ₀) := ⟨rfl⟩
  have : ContinuousSMul (HNNExtension B₀ H₁₀ H₂₀ φ₀) (Metric.TreeOfSpaces D) :=
    ⟨continuous_prod_of_discrete_left.2 fun g ↦ (isometry_smul _ g).continuous⟩
  obtain ⟨K, hK, hcov⟩ :=
    TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact.1 hquot_comp
  exact ⟨Metric.TreeOfSpaces D, hne, inferInstance, hprop, hcat, A.mulAction, hiso, hpd,
    K, hK, hcov⟩

end Construction
end HNNGluingDiagram

/-! ### 3. Equal-Speed Hyperbolic Axis Amalgamation -/

section AxisAmalgamation

private lemma exists_min_point_of_cocompact {B Y : Type*} [Group B] [MetricSpace Y]
    [ProperSpace Y] [Nonempty Y] [MulAction B Y] [IsIsometricSMul B Y]
    [ProperlyDiscontinuousSMul B Y]
    (hco : ∃ K : Set Y, IsCompact K ∧ ∀ y : Y, ∃ b : B, b • y ∈ K) (g : B) :
    ∃ y₀ : Y, dist y₀ (g • y₀) = (Metric.smulIsometryEquiv (X := Y) g).translationLength := by
  classical
  set L := (Metric.smulIsometryEquiv (X := Y) g).translationLength
  obtain ⟨K, hK, hcov⟩ := hco
  have hseq : ∀ n : ℕ, ∃ x : Y, dist x (g • x) < L + 1 / (n + 1 : ℝ) := fun n ↦ by
    by_contra! hge
    have hle : L + 1 / (n + 1 : ℝ) ≤ L :=
      IsometryEquiv.le_translationLength (g := Metric.smulIsometryEquiv (X := Y) g) fun x ↦ by
        simpa only [Metric.smulIsometryEquiv_apply] using hge x
    have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith
  choose xseq hxseq using hseq
  choose bseq hbseq using fun n ↦ hcov (xseq n)
  let yseq : ℕ → Y := fun n ↦ bseq n • xseq n
  obtain ⟨y_lim, _, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq hbseq
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop.1 hψ_lim 1 zero_lt_one
  let gseq : ℕ → B := fun k ↦ bseq (ψ k) * g * (bseq (ψ k))⁻¹
  have hgseq_dist : ∀ k, dist (yseq (ψ k)) (gseq k • yseq (ψ k)) < L + 1 / (ψ k + 1 : ℝ) := by
    intro k
    have hgy : gseq k • yseq (ψ k) = bseq (ψ k) • (g • xseq (ψ k)) := by
      dsimp only [gseq, yseq]; rw [mul_smul, mul_smul, inv_smul_smul]
    have hiso := (isometry_smul Y (bseq (ψ k))).dist_eq (xseq (ψ k)) (g • xseq (ψ k))
    change dist (yseq (ψ k)) (bseq (ψ k) • (g • xseq (ψ k))) = dist (xseq (ψ k)) (g • xseq (ψ k))
      at hiso
    rw [hgy, hiso]; exact hxseq (ψ k)
  let B_big := closedBall y_lim (L + 2)
  have hfin_conj : {h : B | (((h • ·) '' K) ∩ B_big).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK (isCompact_closedBall y_lim (L + 2))
  have hmem_conj : ∀ k ≥ N₀, gseq k ∈ {h : B | (((h • ·) '' K) ∩ B_big).Nonempty} := by
    intro k hk
    refine ⟨gseq k • yseq (ψ k), ⟨yseq (ψ k), hbseq (ψ k), rfl⟩, mem_closedBall.2 ?_⟩
    have hd1 : dist (yseq (ψ k)) y_lim < 1 := hN₀ k hk
    have hd2 : dist (yseq (ψ k)) (gseq k • yseq (ψ k)) < L + 1 / (ψ k + 1 : ℝ) := hgseq_dist k
    have hinv_le : 1 / (ψ k + 1 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (ψ k : ℝ) + 1) (by positivity)
    have htri := dist_triangle (gseq k • yseq (ψ k)) (yseq (ψ k)) y_lim
    rw [dist_comm (gseq k • yseq (ψ k)) (yseq (ψ k))] at htri
    linarith
  have : Finite {h : B | (((h • ·) '' K) ∩ B_big).Nonempty} := hfin_conj.to_subtype
  let f_tail : {k : ℕ // N₀ ≤ k} → {h : B | (((h • ·) '' K) ∩ B_big).Nonempty} :=
    fun k ↦ ⟨gseq k.1, hmem_conj k.1 k.2⟩
  have : Infinite {k : ℕ // N₀ ≤ k} :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨N₀ + n, Nat.le_add_right N₀ n⟩ : {k : ℕ // N₀ ≤ k}))
      fun _ _ h ↦ Nat.add_left_cancel (congrArg Subtype.val h)
  obtain ⟨h_star, hh_inf⟩ := Finite.exists_infinite_fiber f_tail
  have hh_set_inf : (f_tail ⁻¹' {h_star}).Infinite := Set.infinite_coe_iff.1 hh_inf
  have h_le : dist y_lim (h_star.1 • y_lim) ≤ L := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop.1 hψ_lim (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / ε)
    have hfin_init : {k : {k : ℕ // N₀ ≤ k} | k.1 < max N₁ N₂}.Finite :=
      (Set.finite_lt_nat (max N₁ N₂)).preimage Subtype.val_injective.injOn
    have hdiff_ne : (f_tail ⁻¹' {h_star} \ {k : {k : ℕ // N₀ ≤ k} | k.1 < max N₁ N₂}).Nonempty := by
      by_contra hemp
      exact hh_set_inf (hfin_init.subset fun k hk ↦ by_contra fun hnot ↦ hemp ⟨k, hk, hnot⟩)
    obtain ⟨k₀, hk₀_fib, hk₀_ge⟩ := hdiff_ne
    have hk_max : max N₁ N₂ ≤ k₀.1 := not_lt.1 hk₀_ge
    have hg_eq : gseq k₀.1 = h_star.1 := congrArg Subtype.val hk₀_fib
    have hd_yk : dist (yseq (ψ k₀.1)) y_lim < ε / 3 := hN₁ k₀.1 ((le_max_left _ _).trans hk_max)
    have hd_gyk : dist (h_star.1 • yseq (ψ k₀.1)) (h_star.1 • y_lim) < ε / 3 := by
      rwa [(isometry_smul Y h_star.1).dist_eq]
    have hd_step : dist (yseq (ψ k₀.1)) (h_star.1 • yseq (ψ k₀.1)) < L + 1 / (ψ k₀.1 + 1 : ℝ) :=
      hg_eq ▸ hgseq_dist k₀.1
    have hψ_ge : k₀.1 ≤ ψ k₀.1 := hψ_mono.id_le k₀.1
    have h1_lt : 1 / (ψ k₀.1 + 1 : ℝ) < ε / 3 := by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hN₂
      have hN₂_k : (N₂ : ℝ) ≤ ψ k₀.1 := by
        exact_mod_cast ((le_max_right N₁ N₂).trans hk_max).trans hψ_ge
      nlinarith
    have htri := dist_triangle4 y_lim (yseq (ψ k₀.1)) (h_star.1 • yseq (ψ k₀.1))
      (h_star.1 • y_lim)
    rw [dist_comm y_lim (yseq (ψ k₀.1))] at htri; linarith
  obtain ⟨k_rep, hk_rep⟩ := hh_set_inf.nonempty
  have hg_star : bseq (ψ k_rep.1) * g * (bseq (ψ k_rep.1))⁻¹ = h_star.1 :=
    congrArg Subtype.val hk_rep
  let b₀ := bseq (ψ k_rep.1)
  have hge_L : L ≤ dist (b₀⁻¹ • y_lim) (g • b₀⁻¹ • y_lim) := by
    simpa only [Metric.smulIsometryEquiv_apply] using
      (Metric.smulIsometryEquiv (X := Y) g).translationLength_le_dist (b₀⁻¹ • y_lim)
  refine ⟨b₀⁻¹ • y_lim, le_antisymm ?_ hge_L⟩
  have heq : dist (b₀⁻¹ • y_lim) (g • b₀⁻¹ • y_lim) = dist y_lim (h_star.1 • y_lim) := by
    rw [← (isometry_smul Y b₀).dist_eq (b₀⁻¹ • y_lim) (g • b₀⁻¹ • y_lim)]
    rw [smul_inv_smul, ← mul_smul, ← mul_smul, hg_star]
  exact heq.trans_le h_le

private lemma exists_axis_of_dist_eq_translationLength {Y : Type*} [MetricSpace Y]
    [TauCeti.IsCATZeroSpace Y] (f : Y ≃ᵢ Y) {L : ℝ} (hL_eq : f.translationLength = L)
    (hL : 0 < L) {x : Y} (hx : dist x (f x) = L) :
    ∃ γ : ℝ → Y, Isometry γ ∧ IsGeodesicallyConvex (Set.range γ) ∧
      ∀ s : ℝ, f (γ s) = γ (s + L) := by
  have hpow_dist : ∀ n : ℕ, dist x ((f ^ n) x) = (n : ℝ) * L := by
    have h2 : dist x (f (f x)) = 2 * L := by
      set m := TauCeti.catZeroGeodesic x (f x) (1 / 2)
      have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hxm : dist x m = L / 2 := by
        linarith [(TauCeti.isGeodesicSegment_catZeroGeodesic x (f x)).dist_source_apply hmid, hx]
      have hmfx : dist m (f x) = L / 2 := by
        linarith [(TauCeti.isGeodesicSegment_catZeroGeodesic x (f x)).dist_apply_target hmid, hx]
      have hfx_fm : dist (f x) (f m) = L / 2 := by rw [f.isometry.dist_eq, hxm]
      have hmfm : dist m (f m) = L := le_antisymm
        ((dist_triangle m (f x) (f m)).trans_eq (by linarith))
        (hL_eq ▸ f.translationLength_le_dist m)
      have hcn1 := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half (x := m) (y := f m)
        (m := f x) (by linarith) (by linarith) x
      rw [hx, hxm, hmfm] at hcn1
      have hx_fm : dist x (f m) = 3 / 2 * L := by
        nlinarith [dist_triangle x (f x) (f m), dist_nonneg (x := x) (y := f m)]
      have hfx_ffx : dist (f x) (f (f x)) = L := by rw [f.isometry.dist_eq, hx]
      have hfm_ffx : dist (f m) (f (f x)) = L / 2 := by rw [f.isometry.dist_eq, hmfx]
      have hcn2 := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half (x := f x) (y := f (f x))
        (m := f m) (by linarith) (by linarith) x
      rw [hx_fm, hx, hfx_ffx] at hcn2
      have htri := dist_triangle x (f x) (f (f x)); rw [f.isometry.dist_eq, hx] at htri
      nlinarith [dist_nonneg (x := x) (y := f (f x))]
    have hstep : ∀ k : ℕ, dist x ((f ^ k) x) = (k : ℝ) * L ∧
        dist x ((f ^ (k + 1)) x) = ((k + 1 : ℕ) : ℝ) * L := fun k ↦ by
      induction k with
      | zero => simp [hx]
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hmid1 : dist ((f ^ k) x) ((f ^ (k + 1)) x) = L := by
          rw [pow_succ, IsometryEquiv.coe_mul, Function.comp_apply, (f ^ k).isometry.dist_eq, hx]
        have hmid2 : dist ((f ^ (k + 1)) x) ((f ^ (k + 2)) x) = L := by
          rw [show f ^ (k + 2) = f ^ (k + 1) * f from pow_succ f (k + 1), IsometryEquiv.coe_mul,
            Function.comp_apply, (f ^ (k + 1)).isometry.dist_eq, hx]
        have hspan : dist ((f ^ k) x) ((f ^ (k + 2)) x) = 2 * L := by
          rw [pow_add, IsometryEquiv.coe_mul, Function.comp_apply, (f ^ k).isometry.dist_eq,
            pow_two, IsometryEquiv.coe_mul, Function.comp_apply, h2]
        have hcn := TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half (x := (f ^ k) x)
          (y := (f ^ (k + 2)) x) (m := (f ^ (k + 1)) x) (by linarith) (by linarith) x
        rw [ih.1, ih.2, hspan] at hcn
        have htri := dist_triangle x ((f ^ (k + 1)) x) ((f ^ (k + 2)) x)
        rw [ih.2, hmid2] at htri
        push_cast at hcn htri ⊢; nlinarith [dist_nonneg (x := x) (y := (f ^ (k + 2)) x)]
    exact fun n ↦ (hstep n).1
  let γ : ℝ → Y := fun s ↦ (f ^ ⌊s / L⌋) (TauCeti.catZeroGeodesic x (f x) (Int.fract (s / L)))
  have hγ0 : γ 0 = x := by simp [γ, zero_div, TauCeti.catZeroGeodesic_zero]
  have hγ_f : ∀ s : ℝ, f (γ s) = γ (s + L) := fun s ↦ by
    have hdiv : (s + L) / L = s / L + 1 := by field_simp [hL.ne']
    simp only [γ, hdiv, Int.floor_add_one, Int.fract_add_one, add_comm ⌊s / L⌋ 1, zpow_one_add,
      IsometryEquiv.coe_mul, Function.comp_apply]
  have hγ_zpow : ∀ (k : ℤ) (s : ℝ), (f ^ k) (γ s) = γ (s + (k : ℝ) * L) := fun k s ↦ by
    have hdiv : (s + (k : ℝ) * L) / L = s / L + k := by field_simp [hL.ne']
    simp only [γ, hdiv, Int.floor_add_intCast, Int.fract_add_intCast, add_comm ⌊s / L⌋ k,
      zpow_add, IsometryEquiv.coe_mul, Function.comp_apply]
  have hγ_le : ∀ {a b : ℝ}, a ≤ b → dist (γ a) (γ b) ≤ b - a := by
    have hcell (k : ℤ) {u v : ℝ} (hu : (k : ℝ) * L ≤ u) (huv : u ≤ v)
        (hv : v ≤ ((k + 1 : ℤ) : ℝ) * L) : dist (γ u) (γ v) ≤ v - u := by
      have hu' : 0 ≤ u - (k : ℝ) * L := sub_nonneg.2 hu
      have hv' : v - (k : ℝ) * L ≤ L := by push_cast at hv; linarith
      rw [show γ u = (f ^ k) (γ (u - (k : ℝ) * L)) by rw [hγ_zpow, sub_add_cancel],
        show γ v = (f ^ k) (γ (v - (k : ℝ) * L)) by rw [hγ_zpow, sub_add_cancel],
        (f ^ k).isometry.dist_eq]
      set s₁ := u - (k : ℝ) * L; set s₂ := v - (k : ℝ) * L
      have hs12_le : s₁ ≤ s₂ := sub_le_sub_right huv _
      have hseg := TauCeti.isGeodesicSegment_catZeroGeodesic x (f x)
      have hγ_eval {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < L) :
          γ s = TauCeti.catZeroGeodesic x (f x) (s / L) := by
        have hfl : ⌊s / L⌋ = 0 :=
          Int.floor_eq_zero_iff.2 ⟨div_nonneg hs0 hL.le, (div_lt_one hL).2 hs1⟩
        simp only [γ, hfl, zpow_zero, IsometryEquiv.coe_one, id_eq, Int.fract, Int.cast_zero,
          sub_zero]
      rcases hv'.eq_or_lt with hv_eq | hv_lt
      · have hγs₂ : γ s₂ = f x := by
          rw [hv_eq]; simp only [γ, div_self hL.ne', Int.floor_one, Int.fract_one,
            TauCeti.catZeroGeodesic_zero, zpow_one]
        rcases (hs12_le.trans_eq hv_eq).eq_or_lt with hs1_eq | hs1_lt
        · rw [hs1_eq.trans hv_eq.symm, dist_self]; linarith
        · rw [hγ_eval hu' hs1_lt, hγs₂,
            hseg.dist_apply_target ⟨div_nonneg hu' hL.le, ((div_lt_one hL).2 hs1_lt).le⟩, hx]
          have : (1 - s₁ / L) * L = v - u := by
            have : s₁ + (v - u) = L := by simp only [s₁, s₂] at hv_eq ⊢; linarith
            field_simp [hL.ne']; linarith
          linarith
      · rw [hγ_eval hu' (hs12_le.trans_lt hv_lt), hγ_eval (hu'.trans hs12_le) hv_lt,
          hseg.dist_eq _ ⟨div_nonneg hu' hL.le, ((div_lt_one hL).2 (hs12_le.trans_lt hv_lt)).le⟩
            _ ⟨div_nonneg (hu'.trans hs12_le) hL.le, ((div_lt_one hL).2 hv_lt).le⟩, hx,
          abs_of_nonpos (sub_nonpos.2 (div_le_div_of_nonneg_right hs12_le hL.le))]
        have : -(s₁ / L - s₂ / L) * L = v - u := by simp only [s₁, s₂]; field_simp [hL.ne']; ring
        linarith
    intro a b hab
    set ka := ⌊a / L⌋; set kb := ⌊b / L⌋
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2
      (Int.floor_mono (div_le_div_of_nonneg_right hab hL.le)))
    have hkb : kb = ka + m := by omega
    have hind : ∀ n : ℕ, ∀ u v : ℝ, (ka : ℝ) * L ≤ u → u ≤ v →
        v ≤ ((ka + n + 1 : ℤ) : ℝ) * L → dist (γ u) (γ v) ≤ v - u := fun n ↦ by
      induction n with
      | zero => intro u v hu huv hv; exact hcell ka hu huv (by simpa using hv)
      | succ n ih =>
        intro u v hu huv hv
        set mid := ((ka + n + 1 : ℤ) : ℝ) * L
        by_cases hvm : v ≤ mid
        · exact ih u v hu huv hvm
        · push Not at hvm
          have hv' : v ≤ (((ka + n + 1) + 1 : ℤ) : ℝ) * L := by
            have : (ka + ↑(n + 1) + 1 : ℤ) = (ka + n + 1) + 1 := by omega
            rwa [← this]
          by_cases hum : u ≤ mid
          · linarith [ih u mid hu hum le_rfl, hcell (ka + n + 1) le_rfl hvm.le hv',
              dist_triangle (γ u) (γ mid) (γ v)]
          · push Not at hum; exact hcell (ka + n + 1) hum.le huv hv'
    refine hind m a b ((le_div_iff₀ hL).1 (Int.floor_le (a / L))) hab ?_
    rw [← hkb]; exact_mod_cast (div_le_iff₀ hL).1 (Int.lt_floor_add_one (b / L)).le
  have hiso_γ : Isometry γ := Isometry.of_dist_eq fun s t ↦ by
    rw [Real.dist_eq]
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
    set k := ⌊s / L⌋; set s' := s - (k : ℝ) * L; set t' := t - (k : ℝ) * L
    have hs' : 0 ≤ s' := sub_nonneg.2 ((le_div_iff₀ hL).1 (Int.floor_le (s / L)))
    have hst' : s' ≤ t' := sub_le_sub_right hst _
    rw [show γ s = (f ^ k) (γ s') by rw [hγ_zpow, sub_add_cancel],
      show γ t = (f ^ k) (γ t') by rw [hγ_zpow, sub_add_cancel], (f ^ k).isometry.dist_eq]
    obtain ⟨N, hN⟩ := exists_nat_ge (t' / L)
    have htN : t' ≤ (N : ℝ) * L := (div_le_iff₀ hL).1 hN
    have h0N : dist (γ 0) (γ ((N : ℝ) * L)) = (N : ℝ) * L := by
      have hγN : γ ((N : ℝ) * L) = (f ^ N) x := by simpa [hγ0] using (hγ_zpow (N : ℤ) 0).symm
      rw [hγ0, hγN, hpow_dist N]
    have htri := dist_triangle4 (γ 0) (γ s') (γ t') (γ ((N : ℝ) * L))
    rw [abs_of_nonpos (sub_nonpos.2 hst)]
    have : -(s - t) = t' - s' := by simp only [s', t']; ring
    linarith [hγ_le hs', hγ_le hst', hγ_le htN]
  have hconv_γ : IsGeodesicallyConvex (Set.range γ) := by
    rw [isGeodesicallyConvex_iff]
    rintro σ _ _ hσ ⟨a, rfl⟩ ⟨b, rfl⟩ t ht
    let lin : ℝ → Y := fun u ↦ γ ((1 - u) * a + u * b)
    have hlin_seg : TauCeti.IsGeodesicSegment lin (γ a) (γ b) :=
      ⟨by simp [lin], by simp [lin], fun u _ v _ ↦ by
        dsimp only [lin]
        rw [hiso_γ.dist_eq, hiso_γ.dist_eq, Real.dist_eq, Real.dist_eq,
          show (1 - u) * a + u * b - ((1 - v) * a + v * b) = (u - v) * (b - a) by ring,
          abs_mul, abs_sub_comm a b]⟩
    exact ⟨(1 - t) * a + t * b,
      (hlin_seg.eq_catZeroGeodesic ht).trans (hσ.eq_catZeroGeodesic ht).symm⟩
  exact ⟨γ, hiso_γ, hconv_γ, hγ_f⟩

/-- **HNN $\mathrm{CAT}(0)$ Combination Along Equal-Speed Hyperbolic Axes.**
If `B` acts properly discontinuously, cocompactly, and by isometries on a nonempty proper
$\mathrm{CAT}(0)$ space `Y`, and `h₁, h₂ : B` have equal positive translation length `L > 0`, then
`h₁` and `h₂` generate infinite cyclic subgroups with an isomorphism
`φ : Subgroup.zpowers h₁ ≃* Subgroup.zpowers h₂` mapping `h₁ ↦ h₂`, and
`HNNExtension B (Subgroup.zpowers h₁) (Subgroup.zpowers h₂) φ` is a $\mathrm{CAT}(0)$ group. -/
theorem exists_equalSpeedAxisHNN_isCATZeroGroup {B : Type} [Group B] {Y : Type}
    [MetricSpace Y] [ProperSpace Y] [Nonempty Y] [TauCeti.IsCATZeroSpace Y]
    [MulAction B Y] [IsIsometricSMul B Y] [ProperlyDiscontinuousSMul B Y]
    (hcoY : ∃ K : Set Y, IsCompact K ∧ ∀ y : Y, ∃ b : B, b • y ∈ K)
    {h₁ h₂ : B} {L : ℝ} (hL : 0 < L)
    (hτ₁ : (Metric.smulIsometryEquiv (X := Y) h₁).translationLength = L)
    (hτ₂ : (Metric.smulIsometryEquiv (X := Y) h₂).translationLength = L) :
    ∃ (φ : Subgroup.zpowers h₁ ≃* Subgroup.zpowers h₂),
      (φ ⟨h₁, Subgroup.mem_zpowers h₁⟩ : B) = h₂ ∧
      TauCeti.IsCATZeroGroup (HNNExtension B (Subgroup.zpowers h₁) (Subgroup.zpowers h₂) φ) := by
  obtain ⟨x₁, hx₁⟩ := exists_min_point_of_cocompact hcoY h₁
  obtain ⟨x₂, hx₂⟩ := exists_min_point_of_cocompact hcoY h₂
  have hx₁' : dist x₁ ((Metric.smulIsometryEquiv (X := Y) h₁) x₁) = L := by
    simpa only [Metric.smulIsometryEquiv_apply] using hx₁.trans hτ₁
  have hx₂' : dist x₂ ((Metric.smulIsometryEquiv (X := Y) h₂) x₂) = L := by
    simpa only [Metric.smulIsometryEquiv_apply] using hx₂.trans hτ₂
  obtain ⟨γ₁, hiso₁, hconv₁, hsh₁'⟩ := exists_axis_of_dist_eq_translationLength
    (Metric.smulIsometryEquiv (X := Y) h₁) hτ₁ hL hx₁'
  obtain ⟨γ₂, hiso₂, hconv₂, hsh₂'⟩ := exists_axis_of_dist_eq_translationLength
    (Metric.smulIsometryEquiv (X := Y) h₂) hτ₂ hL hx₂'
  have hsh₁ : ∀ s : ℝ, h₁ • γ₁ s = γ₁ (s + L) := fun s ↦ by
    simpa only [Metric.smulIsometryEquiv_apply] using hsh₁' s
  have hsh₂ : ∀ s : ℝ, h₂ • γ₂ s = γ₂ (s + L) := fun s ↦ by
    simpa only [Metric.smulIsometryEquiv_apply] using hsh₂' s
  have hzpow_axis : ∀ {h : B} {γ : ℝ → Y}, (∀ s, h • γ s = γ (s + L)) →
      ∀ (n : ℤ) (s : ℝ), (h ^ n) • γ s = γ (s + (n : ℝ) * L) := by
    intro h γ hsh n s
    have hnat : ∀ (k : ℕ) (t : ℝ), (h ^ k) • γ t = γ (t + (k : ℝ) * L) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => intro t; rw [pow_succ', mul_smul, ih, hsh]; push_cast; ring_nf
    cases n with
    | ofNat k => simpa using hnat k s
    | negSucc k =>
      rw [zpow_negSucc, inv_smul_eq_iff, hnat (k + 1)]
      congr 1; rw [Int.cast_negSucc]; push_cast; ring
  have hzpow_inj : ∀ {h : B} {γ : ℝ → Y}, Isometry γ → (∀ s, h • γ s = γ (s + L)) →
      Injective (fun n : Multiplicative ℤ ↦ (⟨h ^ n.toAdd, Subgroup.zpow_mem_zpowers h n.toAdd⟩ :
        Subgroup.zpowers h)) := by
    intro h γ hiso hsh m n hmn
    have heq : (h ^ m.toAdd) • γ 0 = (h ^ n.toAdd) • γ 0 :=
      congrArg (fun u : Subgroup.zpowers h ↦ (u : B) • γ 0) hmn
    rw [hzpow_axis hsh m.toAdd 0, hzpow_axis hsh n.toAdd 0, zero_add, zero_add] at heq
    have hcast : (m.toAdd : ℝ) = (n.toAdd : ℝ) := mul_right_cancel₀ hL.ne' (hiso.injective heq)
    exact Multiplicative.toAdd.injective (by exact_mod_cast hcast)
  let hom₁ : Multiplicative ℤ →* Subgroup.zpowers h₁ :=
    { toFun := fun n ↦ ⟨h₁ ^ n.toAdd, Subgroup.zpow_mem_zpowers h₁ n.toAdd⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun m n ↦ Subtype.ext (by simp [toAdd_mul, zpow_add]) }
  let hom₂ : Multiplicative ℤ →* Subgroup.zpowers h₂ :=
    { toFun := fun n ↦ ⟨h₂ ^ n.toAdd, Subgroup.zpow_mem_zpowers h₂ n.toAdd⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun m n ↦ Subtype.ext (by simp [toAdd_mul, zpow_add]) }
  let e₁ : Multiplicative ℤ ≃* Subgroup.zpowers h₁ := MulEquiv.ofBijective hom₁
    ⟨hzpow_inj hiso₁ hsh₁, fun ⟨_, k, rfl⟩ ↦ ⟨Multiplicative.ofAdd k, rfl⟩⟩
  let e₂ : Multiplicative ℤ ≃* Subgroup.zpowers h₂ := MulEquiv.ofBijective hom₂
    ⟨hzpow_inj hiso₂ hsh₂, fun ⟨_, k, rfl⟩ ↦ ⟨Multiplicative.ofAdd k, rfl⟩⟩
  let φ : Subgroup.zpowers h₁ ≃* Subgroup.zpowers h₂ := e₁.symm.trans e₂
  have hφ_gen : (φ ⟨h₁, Subgroup.mem_zpowers h₁⟩ : B) = h₂ := by
    have he₁_one : e₁ (Multiplicative.ofAdd (1 : ℤ)) = ⟨h₁, Subgroup.mem_zpowers h₁⟩ :=
      Subtype.ext (zpow_one h₁)
    rw [← he₁_one]; change (e₂ (e₁.symm (e₁ (Multiplicative.ofAdd (1 : ℤ)))) : B) = h₂
    rw [e₁.symm_apply_apply]; exact zpow_one h₂
  let actZ : MulAction (Multiplicative ℤ) ℝ :=
    { smul := fun n s ↦ s + (n.toAdd : ℝ) * L
      one_smul := fun s ↦ by
        change s + ((1 : Multiplicative ℤ).toAdd : ℝ) * L = s; simp
      mul_smul := fun m n s ↦ by
        change s + ((m * n).toAdd : ℝ) * L = s + (n.toAdd : ℝ) * L + (m.toAdd : ℝ) * L
        simp [toAdd_mul]; ring }
  let _ : MulAction (Multiplicative ℤ) ℝ := actZ
  have hisoZ : IsIsometricSMul (Multiplicative ℤ) ℝ :=
    ⟨fun n ↦ Isometry.of_dist_eq fun s₁ s₂ ↦ by
      change dist (s₁ + (n.toAdd : ℝ) * L) (s₂ + (n.toAdd : ℝ) * L) = dist s₁ s₂
      simp [Real.dist_eq]⟩
  have : ProperlyDiscontinuousSMul (Multiplicative ℤ) ℝ := ⟨fun {K₁ K₂} hK₁ hK₂ ↦ by
    obtain ⟨r₁, hr₁⟩ := hK₁.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨r₂, hr₂⟩ := hK₂.isBounded.subset_closedBall (0 : ℝ)
    set M := (max r₁ 0 + max r₂ 0) / L
    have hfin_int : {k : ℤ | |(k : ℝ)| ≤ M}.Finite := by
      let B_nat := ⌈max M 0⌉₊
      refine ((Finset.Icc (-(B_nat : ℤ)) (B_nat : ℤ)).finite_toSet).subset fun k hk ↦ ?_
      rw [Finset.mem_coe, Finset.mem_Icc]
      have hB : |(k : ℝ)| ≤ B_nat := hk.trans ((le_max_left M 0).trans (Nat.le_ceil _))
      exact ⟨by exact_mod_cast (abs_le.1 hB).1, by exact_mod_cast (abs_le.1 hB).2⟩
    refine (hfin_int.preimage Multiplicative.toAdd.injective.injOn).subset ?_
    rintro n ⟨_, ⟨s₁, hs₁, rfl⟩, hs₂⟩
    have hd₁ : |s₁| ≤ max r₁ 0 := by
      have hm := (mem_closedBall.1 (hr₁ hs₁)).trans (le_max_left r₁ 0)
      rwa [Real.dist_eq, sub_zero] at hm
    have hd₂ : |s₁ + (n.toAdd : ℝ) * L| ≤ max r₂ 0 := by
      have hm : dist (s₁ + (n.toAdd : ℝ) * L) 0 ≤ max r₂ 0 :=
        (mem_closedBall.1 (hr₂ hs₂)).trans (le_max_left r₂ 0)
      rwa [Real.dist_eq, sub_zero] at hm
    have habs : |(n.toAdd : ℝ) * L| ≤ max r₁ 0 + max r₂ 0 := by
      have := abs_add_le (-s₁) (s₁ + (n.toAdd : ℝ) * L)
      rw [abs_neg, neg_add_cancel_left] at this; linarith
    rw [abs_mul, abs_of_pos hL] at habs
    exact (le_div_iff₀ hL).2 habs⟩
  have hcoZ : ∃ K : Set ℝ, IsCompact K ∧ ∀ s : ℝ, ∃ c : Multiplicative ℤ, c • s ∈ K := by
    refine ⟨Icc 0 L, isCompact_Icc, fun s ↦ ⟨Multiplicative.ofAdd (-⌊s / L⌋), ?_⟩⟩
    change s + ((-⌊s / L⌋ : ℤ) : ℝ) * L ∈ Icc 0 L; push_cast
    exact ⟨by linarith [(le_div_iff₀ hL).1 (Int.floor_le (s / L))],
      by linarith [(div_lt_iff₀ hL).1 (Int.lt_floor_add_one (s / L))]⟩
  let M_hnn : HNNGluingDiagram B (Subgroup.zpowers h₁) (Subgroup.zpowers h₂) φ
      (Multiplicative ℤ) Y ℝ :=
    { j₁ := e₁
      ι₁ := γ₁
      ι₂ := γ₂
      isometry_ι₁ := hiso₁
      isometry_ι₂ := hiso₂
      equivariant_ι₁ := fun c s ↦ (hzpow_axis hsh₁ c.toAdd s).symm
      equivariant_ι₂ := fun c s ↦ by
        have hφc : (φ (e₁ c) : B) = h₂ ^ c.toAdd := by
          change (e₂ (e₁.symm (e₁ c)) : B) = _; rw [e₁.symm_apply_apply]; rfl
        rw [hφc]; exact (hzpow_axis hsh₂ c.toAdd s).symm }
  exact ⟨φ, hφ_gen, M_hnn.isCATZeroGroup hcoY hcoZ hconv₁ hconv₂⟩

end AxisAmalgamation
end HNNCombination
end PaperLib.HNNExtension
