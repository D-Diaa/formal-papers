/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Reidemeister.PolygonalSubdivision

import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Polygon.DeltaMove

/-!
# Vertex General Position and Uniform Vertex-Ball Stability for Polygonal Links

Vertex general position and general-position `Δ`-moves in `3`-dimensional real affine space,
together with uniform vertex-ball stability under small single-vertex perturbations.

## Main definitions

* `PaperLib.KnotTheory.PolygonalLink.IsVertexGeneralPosition`: any four distinct indexed vertices
  across all components are affinely independent.
* `PaperLib.KnotTheory.IsGeneralPositionDeltaExpansion`,
  `PaperLib.KnotTheory.IsGeneralPositionDeltaContraction`,
  `PaperLib.KnotTheory.GeneralPositionDeltaEquiv`: general-position `Δ`-moves and the equivalence
  relation they generate with cyclic vertex rotations.

## Main results

* `PaperLib.KnotTheory.PolygonalLink.vertex_injective`,
  `PaperLib.KnotTheory.PolygonalLink.IsVertexGeneralPosition.affineIndependent_three`,
  `PaperLib.KnotTheory.PolygonalLink.IsVertexGeneralPosition.affineIndependent_le_four`.
* `PaperLib.KnotTheory.IsGeneralPositionDeltaExpansion.isVertexGeneralPosition_right`.
* `PaperLib.KnotTheory.GeneralPositionDeltaEquiv.equivalence`,
  `PaperLib.KnotTheory.GeneralPositionDeltaEquiv.deltaEquiv`.
* `PaperLib.KnotTheory.exists_vertexBall_stability_deltaEquiv`: uniform vertex-ball stability
  radius in `3`-dimensional real normed affine space.

## References

* K. Reidemeister, *Elementare Begründung der Knotentheorie*, Abh. Math. Sem. Univ. Hamburg 5
  (1927), 24–32.
* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, GTM 57, Springer (1977), Ch. I.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, GTM 175, Springer (1997), Ch. 1.
* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Stud. Math. 5 (2003), Ch. 1.
-/

public section

open Set Function Module TauCeti KnotTheory

namespace PaperLib.KnotTheory

section GeometryHelpers

private lemma exists_common_pos_bound {ι : Type*} [Finite ι] {Q : ι → ℝ → Prop}
    (h : ∀ i, ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, Q i t) : ∃ t > 0, ∀ i, Q i t := by
  classical
  have := Fintype.ofFinite ι; choose f hfpos hf using h
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let m := (Finset.univ : Finset ι).inf' hne f
    have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hfpos i
    exact ⟨m / 2, half_pos hm, fun i ↦
      hf i (m / 2) ⟨half_pos hm, by linarith [Finset.inf'_le f (Finset.mem_univ i)]⟩⟩
  · exact ⟨1, zero_lt_one, fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩

private lemma finRotate_val_eq {n : ℕ} (x : Fin n) : (finRotate n x).1 = (x.1 + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ m =>
    by_cases hlt : x.1 < m
    · exact (congrArg Fin.val (finRotate_of_lt hlt)).trans (Nat.mod_eq_of_lt (by omega)).symm
    · have hx : x = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hx, finRotate_last, Fin.val_zero, Fin.val_last, Nat.mod_self]

private lemma finRotate_ne_symm {n : ℕ} (h3 : 3 ≤ n) (i j : Fin n)
    (hij : finRotate n i = j) : finRotate n j ≠ i := by
  intro hji; have h1 := congrArg Fin.val hij; have h2 := congrArg Fin.val hji
  rw [finRotate_val_eq] at h1 h2; rw [← h1, Nat.mod_add_mod, add_assoc] at h2
  by_cases hlt : i.1 + 2 < n
  · rw [Nat.mod_eq_of_lt hlt] at h2; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega

private lemma isCompact_simplex3 :
    IsCompact ((Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∩
      {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = 1}) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_eq ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)) continuous_const)

section AffineHelpers

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

private lemma polygon_ext {n : ℕ} {p q : Polygon P n} (h : ∀ k, p k = q k) : p = q := by
  cases p; cases q; congr; exact funext h

private lemma simplePolygon_ext {p q : SimplePolygon ℝ P}
    (hn : p.numVertices = q.numVertices)
    (h : ∀ j : Fin p.numVertices, p.toPolygon j = q.toPolygon (Fin.cast hn j)) : p = q := by
  cases p with | mk n poly hp => cases q with | mk n' poly' hq =>
  dsimp only at hn h; subst hn; have := polygon_ext h; subst this; rfl

private lemma toPolygon_cast_eq {p q : SimplePolygon ℝ P} (h : p = q)
    (hn : p.numVertices = q.numVertices) (k : Fin p.numVertices) :
    p.toPolygon k = q.toPolygon (Fin.cast hn k) := by subst h; rfl

private lemma boundary_eq_of_heq {n₁ n₂ : ℕ} {poly₁ : Polygon P n₁} {poly₂ : Polygon P n₂}
    (hn : n₁ = n₂) (h : HEq poly₁ poly₂) : poly₁.boundary ℝ = poly₂.boundary ℝ := by
  subst hn; cases h; rfl

private lemma isDeltaMove_of_heq {n₁ n₂ : ℕ} {poly₁ : Polygon P n₁} {poly₂ : Polygon P n₂}
    (hn : n₁ = n₂) (hp : HEq poly₁ poly₂) (i : Fin n₂) (c : P) (h : poly₂.IsDeltaMove ℝ i c) :
    ∃ h' : poly₁.IsDeltaMove ℝ (Fin.cast hn.symm i) c,
      h'.triangle.closedInterior = h.triangle.closedInterior := by
        subst hn; cases hp; exact ⟨h, rfl⟩

private lemma edgeSet_subset_boundary {n : ℕ} (poly : Polygon P n) (i : Fin n) :
    poly.edgeSet ℝ i ⊆ poly.boundary ℝ := fun _ ⟨t, ht, h⟩ ↦
  Polygon.mem_boundary_iff.mpr ⟨i, t, ht, h⟩

private lemma affineCombination_fin3_vsub (a b c p : P) {w : Fin 3 → ℝ} (hw : ∑ i, w i = 1) :
    Finset.affineCombination ℝ Finset.univ ![a, b, c] w -ᵥ p =
      w 0 • (a -ᵥ p) + w 1 • (b -ᵥ p) + w 2 • (c -ᵥ p) := by
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw p, vadd_vsub,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]; rfl

private lemma closedInterior_swap01 {a b c : P} (h : AffineIndependent ℝ ![a, b, c]) :
    ∃ h' : AffineIndependent ℝ ![b, a, c],
      (Affine.Simplex.mk ![a, b, c] h).closedInterior =
        (Affine.Simplex.mk ![b, a, c] h').closedInterior := by
  have h' : AffineIndependent ℝ ![b, a, c] := by
    rw [show (![b, a, c] : Fin 3 → P) = ![a, b, c] ∘ Equiv.swap 0 1 by ext i; fin_cases i <;> rfl]
    exact h.comp_embedding (Equiv.swap 0 1).toEmbedding
  refine ⟨h', Set.Subset.antisymm ?_ ?_⟩ <;>
    (rintro _ ⟨wt, hs, hm, rfl⟩
     refine ⟨![wt 1, wt 0, wt 2], by simp [Fin.sum_univ_three] at hs ⊢; linarith,
       fun j ↦ by fin_cases j <;> [exact hm 1; exact hm 0; exact hm 2], eq_of_vsub_eq_zero ?_⟩
     rw [← vsub_sub_vsub_cancel_right _ _ a, affineCombination_fin3_vsub _ _ _ a
       (by simp [Fin.sum_univ_three] at hs ⊢; linarith),
       affineCombination_fin3_vsub _ _ _ a hs]; simp)

private lemma closedInterior_swap02 {a b c : P} (h : AffineIndependent ℝ ![a, b, c]) :
    ∃ h' : AffineIndependent ℝ ![c, b, a],
      (Affine.Simplex.mk ![a, b, c] h).closedInterior =
        (Affine.Simplex.mk ![c, b, a] h').closedInterior := by
  have h' : AffineIndependent ℝ ![c, b, a] := by
    rw [show (![c, b, a] : Fin 3 → P) = ![a, b, c] ∘ Equiv.swap 0 2 by ext i; fin_cases i <;> rfl]
    exact h.comp_embedding (Equiv.swap 0 2).toEmbedding
  refine ⟨h', Set.Subset.antisymm ?_ ?_⟩ <;>
    (rintro _ ⟨wt, hs, hm, rfl⟩
     refine ⟨![wt 2, wt 1, wt 0], by simp [Fin.sum_univ_three] at hs ⊢; linarith,
       fun j ↦ by fin_cases j <;> [exact hm 2; exact hm 1; exact hm 0], eq_of_vsub_eq_zero ?_⟩
     rw [← vsub_sub_vsub_cancel_right _ _ b, affineCombination_fin3_vsub _ _ _ b
       (by simp [Fin.sum_univ_three] at hs ⊢; linarith),
       affineCombination_fin3_vsub _ _ _ b hs]; simp; abel)

private lemma boundary_deltaMove_subset (p : SimplePolygon ℝ P)
    (idx : Fin p.numVertices) (c : P) (hΔ : p.toPolygon.IsDeltaMove ℝ idx c) :
    (p.deltaMove idx c hΔ).toPolygon.boundary ℝ ⊆
      p.toPolygon.boundary ℝ ∪ hΔ.triangle.closedInterior := by
  rw [boundary_eq_of_heq (SimplePolygon.deltaMove_numVertices p idx c hΔ)
    (heq_of_eq (SimplePolygon.deltaMove_toPolygon p idx c hΔ)), Polygon.boundary_insertVertex]
  exact Set.union_subset (Set.iUnion₂_subset fun k _ ↦
    (edgeSet_subset_boundary p.toPolygon k).trans Set.subset_union_left)
    (Set.union_subset (hΔ.affineSegment_left_subset_closedInterior.trans Set.subset_union_right)
      (hΔ.affineSegment_right_subset_closedInterior.trans Set.subset_union_right))

private lemma exists_link_deltaMove_of_eq {m : ℕ} (K : PolygonalLink ℝ P m)
    (i₀ : Fin m) {p : SimplePolygon ℝ P} (hp : K.component i₀ = p)
    (idx : Fin p.numVertices) (c : P) (hΔ : p.toPolygon.IsDeltaMove ℝ idx c)
    (hdisj : ∀ j ≠ i₀, Disjoint hΔ.triangle.closedInterior ((K.component j).toPolygon.boundary ℝ)) :
    ∃ K' : PolygonalLink ℝ P m, K'.component i₀ = p.deltaMove idx c hΔ ∧
      (∀ j ≠ i₀, K'.component j = K.component j) ∧ IsDeltaExpansion K K' := by
  classical
  have hsub := boundary_deltaMove_subset p idx c hΔ
  let K' : PolygonalLink ℝ P m :=
    { component := fun j ↦ if j = i₀ then p.deltaMove idx c hΔ else K.component j
      pairwiseDisjoint_boundary := fun j₁ j₂ hne ↦ by
        dsimp only [Function.onFun]; by_cases h1 : j₁ = i₀
        · subst h1; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm)]
          exact (((hp ▸ K.pairwiseDisjoint_boundary hne :
            Disjoint (p.toPolygon.boundary ℝ) _)).union_left (hdisj j₂ hne.symm)).mono_left hsub
        · by_cases h2 : j₂ = i₀
          · subst h2; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            exact (((hp ▸ K.pairwiseDisjoint_boundary hne.symm :
              Disjoint (p.toPolygon.boundary ℝ) _)).union_left
              (hdisj j₁ hne)).symm.mono_right hsub
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
            exact K.pairwiseDisjoint_boundary hne }
  exact ⟨K', by simp [K'], fun j hj ↦ by simp [K', hj],
    by subst hp; exact ⟨i₀, idx, c, hΔ, hdisj, by simp [K'], fun j hj ↦ by simp [K', hj]⟩⟩

private def mkSimplePolygon (n : ℕ) (hn : NeZero n) (f : Fin n → P)
    (hs : Polygon.IsSimple ℝ (Polygon.mk f)) : SimplePolygon ℝ P :=
  @SimplePolygon.mk ℝ V P _ _ _ _ _ _ n hn (Polygon.mk f) hs

private lemma polygonalLink_eq_mk_of_numVertices {m : ℕ} {M M' : PolygonalLink ℝ P m}
    (hn : ∀ i, (M'.component i).numVertices = (M.component i).numVertices) :
    ∃ (f : ∀ i, Fin (M.component i).numVertices → P)
      (hs : ∀ i, Polygon.IsSimple ℝ (Polygon.mk (f i)))
      (hd : Pairwise (Function.onFun Disjoint fun i ↦ Polygon.boundary ℝ (Polygon.mk (f i)))),
      M' = ⟨fun i ↦ mkSimplePolygon (M.component i).numVertices (M.component i).neZero (f i) (hs i),
        hd⟩ ∧
      ∀ i v, f i v = (M'.component i).toPolygon (Fin.cast (hn i).symm v) := by
  let f : ∀ i, Fin (M.component i).numVertices → P :=
    fun i v ↦ (M'.component i).toPolygon (Fin.cast (hn i).symm v)
  have hpe : ∀ i, HEq (M'.component i).toPolygon (Polygon.mk (f i)) := fun i ↦ by
    have hni := hn i
    cases h : M'.component i with | mk np poly hp =>
    rw [h] at hni; dsimp only at hni; subst hni
    exact heq_of_eq (polygon_ext fun k ↦ by
      change poly k = (M'.component i).toPolygon (Fin.cast (hn i).symm k)
      exact toPolygon_cast_eq h.symm (by rw [h]) k)
  have hs : ∀ i, Polygon.IsSimple ℝ (Polygon.mk (f i)) := fun i ↦ by
    have : ∀ (n₁ n₂ : ℕ) (p₁ : Polygon P n₁) (p₂ : Polygon P n₂),
        n₁ = n₂ → HEq p₁ p₂ → p₁.IsSimple ℝ → p₂.IsSimple ℝ := by rintro _ _ _ _ rfl ⟨⟩ h; exact h
    exact this _ _ _ _ (hn i) (hpe i) (M'.component i).isSimple
  have hd : Pairwise (Function.onFun Disjoint fun i ↦ Polygon.boundary ℝ (Polygon.mk (f i))) :=
    fun i₁ i₂ hne ↦ by
      dsimp only [Function.onFun]
      rw [← boundary_eq_of_heq (hn i₁) (hpe i₁), ← boundary_eq_of_heq (hn i₂) (hpe i₂)]
      exact M'.pairwiseDisjoint_boundary hne
  refine ⟨f, hs, hd, ?_, fun _ _ ↦ rfl⟩
  ext i; exact simplePolygon_ext (hn i) fun j ↦ by simp [mkSimplePolygon, f]

end AffineHelpers

end GeometryHelpers


section VertexGeneralPosition

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- An `m`-component real polygonal link `L` is in **vertex general position** if any four distinct
indexed vertices across all components of `L` are affinely independent in `P`. -/
@[expose] def PolygonalLink.IsVertexGeneralPosition {m : ℕ} (L : PolygonalLink ℝ P m) : Prop :=
  ∀ f : Fin 4 → (Σ i : Fin m, Fin (L.component i).numVertices), Function.Injective f →
    AffineIndependent ℝ fun k ↦ (L.component (f k).1).toPolygon (f k).2

/-- Definitional unfolding of `PolygonalLink.IsVertexGeneralPosition`. -/
theorem PolygonalLink.isVertexGeneralPosition_def {m : ℕ} (L : PolygonalLink ℝ P m) :
    PolygonalLink.IsVertexGeneralPosition L =
      (∀ f : Fin 4 → (Σ i : Fin m, Fin (L.component i).numVertices), Function.Injective f →
        AffineIndependent ℝ fun k ↦ (L.component (f k).1).toPolygon (f k).2) := by rfl

/-- Distinct indexed vertices of a polygonal link are pairwise distinct points in `P`. -/
theorem PolygonalLink.vertex_injective {m : ℕ} (L : PolygonalLink ℝ P m) :
    Function.Injective (fun v : Σ i : Fin m, Fin (L.component i).numVertices ↦
      (L.component v.1).toPolygon v.2) := by
  intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq; dsimp only at heq
  by_cases hi : i₁ = i₂
  · subst hi; congr 1; by_contra hne
    rcases (L.component i₁).isSimple.eq_vertex_of_mem_edgeSet hne
      (Polygon.apply_mem_edgeSet_self ℝ _ k₁)
      (by rw [heq]; exact Polygon.apply_mem_edgeSet_self ℝ _ k₂) with ⟨rfl, heq1⟩ | ⟨rfl, _⟩
    · exact (L.component i₁).isSimple.hasNondegenerateEdges k₁ heq1
    · exact (L.component i₁).isSimple.hasNondegenerateEdges k₂ heq.symm
  · exact False.elim (Set.disjoint_left.mp (L.pairwiseDisjoint_boundary hi)
      ((L.component i₁).toPolygon.apply_mem_boundary ℝ k₁)
      (by rw [heq]; exact (L.component i₂).toPolygon.apply_mem_boundary ℝ k₂))

private lemma simplePolygon_fin3_affineIndependent {p : SimplePolygon ℝ P}
    (h3 : p.numVertices = 3) :
    AffineIndependent ℝ (fun k : Fin 3 ↦ p.toPolygon (Fin.cast h3.symm k)) := by
  cases p with | mk n poly hp =>
  dsimp only at h3 ⊢; subst h3
  let a := poly 0; let b := poly 1; let c := poly 2
  rw [show (fun k : Fin 3 ↦ poly (Fin.cast rfl k)) = ![a, b, c] by ext k; fin_cases k <;> rfl]
  have hab : a ≠ b := hp.hasNondegenerateEdges 0; have hbc : b ≠ c := hp.hasNondegenerateEdges 1
  have h01 : (0 : Fin 3) ≠ 1 := by simp
  have h02 : (0 : Fin 3) ≠ 2 := by simp
  have h12 : (2 : Fin 3) ≠ 1 := by simp
  refine triangle_affineIndependent_of_off_line hab fun hmem ↦ ?_
  have hv := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hmem
    (subset_affineSpan ℝ _ (Set.mem_insert a {b}))
  rw [vectorSpan_pair] at hv; rcases Submodule.mem_span_singleton.mp hv with ⟨t₀, ht₀⟩
  let t : ℝ := -t₀
  have ht : AffineMap.lineMap a b t = c := by
    rw [AffineMap.lineMap_apply, show t • (b -ᵥ a) = c -ᵥ a by
      rw [← ht₀, (neg_vsub_eq_vsub_rev b a).symm, smul_neg, neg_smul], vsub_vadd]
  by_cases ht0 : t ≤ 0
  · have hden : 0 < 1 - t := by linarith
    have ha1 : a ∈ poly.edgeSet ℝ 1 := by
      change a ∈ affineSegment ℝ b c; rw [affineSegment_comm]
      exact ⟨(-t) / (1 - t), ⟨div_nonneg (by linarith) (le_of_lt hden),
        (div_le_one hden).mpr (by linarith)⟩, by
        rw [AffineMap.lineMap_apply, ← ht, AffineMap.lineMap_apply,
          show b -ᵥ (t • (b -ᵥ a) +ᵥ a) = (1 - t) • (b -ᵥ a) by
            rw [vsub_vadd_eq_vsub_sub, sub_smul, one_smul],
          smul_smul, div_mul_cancel₀ _ (ne_of_gt hden), vadd_vadd, ← add_smul,
          neg_add_cancel, zero_smul, zero_vadd]⟩
    rcases hp.eq_vertex_of_mem_edgeSet h01 (left_mem_affineSegment ℝ _ _) ha1 with
      ⟨_, hEq⟩ | ⟨hEq, _⟩ <;> [exact hab hEq; exact h02 hEq]
  · by_cases ht1 : t ≤ 1
    · rcases hp.eq_vertex_of_mem_edgeSet h01 ⟨t, ⟨le_of_not_ge ht0, ht1⟩, ht⟩
        (right_mem_affineSegment ℝ _ _) with ⟨_, hEq⟩ | ⟨hEq, _⟩ <;>
        [exact hbc hEq.symm; exact h02 hEq]
    · have htpos : 0 < t := by linarith
      have hb2 : b ∈ poly.edgeSet ℝ 2 := by
        change b ∈ affineSegment ℝ c a; rw [affineSegment_comm]
        exact ⟨1 / t, ⟨by positivity, (div_le_one htpos).mpr (by linarith)⟩, by
          rw [AffineMap.lineMap_apply, ← ht, AffineMap.lineMap_vsub_left, smul_smul,
            one_div_mul_cancel (ne_of_gt htpos), one_smul, vsub_vadd]⟩
      rcases hp.eq_vertex_of_mem_edgeSet h02 (right_mem_affineSegment ℝ _ _) hb2 with
        ⟨hEq, _⟩ | ⟨_, hEq⟩ <;> [exact h12 hEq; exact hab hEq.symm]

/-- Every triple of distinct indexed vertices of a link in vertex general position is affinely
independent. -/
theorem PolygonalLink.IsVertexGeneralPosition.affineIndependent_three {m : ℕ}
    {L : PolygonalLink ℝ P m} (hL : PolygonalLink.IsVertexGeneralPosition L)
    (f : Fin 3 → (Σ i : Fin m, Fin (L.component i).numVertices)) (hf : Function.Injective f) :
    AffineIndependent ℝ fun k ↦ (L.component (f k).1).toPolygon (f k).2 := by
  classical
  let ι := Σ i : Fin m, Fin (L.component i).numVertices
  by_cases hcard : 4 ≤ Fintype.card ι
  · have hlt : (Finset.image f Finset.univ).card < (Finset.univ : Finset ι).card := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin, Finset.card_univ]
      omega
    obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let g : Fin 4 → ι := Fin.snoc f v₀
    have hg : Function.Injective g := fun a b hab ↦ by
      refine Fin.lastCases (fun hab ↦ ?_) (fun a' hab ↦ ?_) a hab <;>
        refine Fin.lastCases (fun hab ↦ ?_) (fun b' hab ↦ ?_) b hab
      · rfl
      · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hv₀ (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hab.symm⟩))
      · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hv₀ (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, hab⟩))
      · simp only [g, Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hf hab)
    have hcomp : (fun k : Fin 3 ↦ (L.component (f k).1).toPolygon (f k).2) =
        (fun k : Fin 4 ↦ (L.component (g k).1).toPolygon (g k).2) ∘ Fin.castSuccEmb := by
      ext k; change (L.component (f k).1).toPolygon (f k).2 =
        (L.component (g k.castSucc).1).toPolygon (g k.castSucc).2
      rw [show g k.castSucc = f k from Fin.snoc_castSucc (α := fun _ ↦ ι) v₀ f k]
    rw [hcomp]; exact (hL g hg).comp_embedding Fin.castSuccEmb
  · have hm1 : m = 1 := by
      have hmpos : 0 < m := Fin.pos (f 0).1
      have hge : 3 * m ≤ Fintype.card ι := calc 3 * m = ∑ _ : Fin m, 3 := by simp [mul_comm]
        _ ≤ ∑ i : Fin m, (L.component i).numVertices := Finset.sum_le_sum fun i _ ↦ by
            have := (L.component i).neZero; exact (L.component i).isSimple.three_le
        _ = Fintype.card ι := by simp [ι]
      omega
    subst hm1
    have h3 : (L.component 0).numVertices = 3 := by
      have hcard_eq : Fintype.card ι = (L.component 0).numVertices := by simp [ι]
      have := (L.component 0).neZero
      have hge3 : 3 ≤ (L.component 0).numVertices := (L.component 0).isSimple.three_le; omega
    let cast0 : (Σ i : Fin 1, Fin (L.component i).numVertices) → Fin 3 := fun ⟨i, k⟩ ↦
      Fin.cast (by rw [Subsingleton.elim i 0, h3]) k
    let e : Fin 3 ↪ Fin 3 := ⟨fun k ↦ cast0 (f k), fun a b hab ↦ hf <| by
      dsimp only at hab; rcases hfa : f a with ⟨ia, ka⟩; rcases hfb : f b with ⟨ib, kb⟩
      have := Subsingleton.elim ia 0; have := Subsingleton.elim ib 0; subst_vars
      rw [hfa, hfb] at hab; exact Sigma.ext rfl (heq_of_eq (Fin.cast_injective _ hab))⟩
    have hcomp : (fun k : Fin 3 ↦ (L.component (f k).1).toPolygon (f k).2) =
        (fun k : Fin 3 ↦ (L.component 0).toPolygon (Fin.cast h3.symm k)) ∘ e := by
      ext k; change (L.component (f k).1).toPolygon (f k).2 =
        (L.component 0).toPolygon (Fin.cast h3.symm (cast0 (f k)))
      rcases f k with ⟨i, j⟩; have := Subsingleton.elim i 0; subst this; rfl
    rw [hcomp]; exact (simplePolygon_fin3_affineIndependent h3).comp_embedding e

/-- Any `k ≤ 4` distinct indexed vertices of a link in vertex general position are affinely
independent. -/
theorem PolygonalLink.IsVertexGeneralPosition.affineIndependent_le_four {m : ℕ}
    {L : PolygonalLink ℝ P m} (hL : PolygonalLink.IsVertexGeneralPosition L)
    {k : ℕ} (hk : k ≤ 4) (f : Fin k → (Σ i : Fin m, Fin (L.component i).numVertices))
    (hf : Function.Injective f) :
    AffineIndependent ℝ fun j ↦ (L.component (f j).1).toPolygon (f j).2 := by
  interval_cases k
  · exact affineIndependent_of_subsingleton ℝ _
  · exact affineIndependent_of_subsingleton ℝ _
  · rw [affineIndependent_iff_of_fintype]; intro w hw hv j
    have hsum2 : w 0 + w 1 = 0 := by simpa [Fin.sum_univ_two] using hw
    have hv' := (Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw
      ((L.component (f 0).1).toPolygon (f 0).2)).symm.trans hv
    rw [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_two] at hv'
    have h1 : w 1 = 0 := (smul_eq_zero.mp (by simpa using hv')).resolve_right
      (vsub_ne_zero.mpr ((PolygonalLink.vertex_injective L).ne (hf.ne (by decide))))
    fin_cases j
    · dsimp; linarith
    · exact h1
  · exact hL.affineIndependent_three f hf
  · exact hL f hf

/-- Vertex general position is preserved by cyclic rotation of a component. -/
theorem PolygonalLink.IsVertexGeneralPosition.rotateComponent {m : ℕ}
    {L : PolygonalLink ℝ P m} (hL : PolygonalLink.IsVertexGeneralPosition L) (i₀ : Fin m) :
    PolygonalLink.IsVertexGeneralPosition (L.rotateComponent i₀) := by
  intro f hf
  have hnum : ∀ i : Fin m, ((L.rotateComponent i₀).component i).numVertices =
      (L.component i).numVertices := fun i ↦ by by_cases hi : i = i₀ <;> simp [hi]
  let φ : (Σ i : Fin m, Fin ((L.rotateComponent i₀).component i).numVertices) →
      (Σ i : Fin m, Fin (L.component i).numVertices) := fun ⟨i, k⟩ ↦
    ⟨i, if i = i₀ then finRotate _ (Fin.cast (hnum i) k) else Fin.cast (hnum i) k⟩
  have hφ_inj : Function.Injective φ := fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq ↦ by
    have hi : i₁ = i₂ := congrArg Sigma.fst heq; subst hi
    have hk := eq_of_heq (Sigma.mk.inj heq).2; split_ifs at hk
    · exact Sigma.ext rfl (heq_of_eq (Fin.cast_injective _ ((finRotate _).injective hk)))
    · exact Sigma.ext rfl (heq_of_eq (Fin.cast_injective _ hk))
  have hval : ∀ v : Σ i : Fin m, Fin ((L.rotateComponent i₀).component i).numVertices,
      ((L.rotateComponent i₀).component v.1).toPolygon v.2 =
        (L.component (φ v).1).toPolygon (φ v).2 := fun ⟨i, k⟩ ↦ by
    dsimp only [φ]; by_cases hi : i = i₀
    · subst hi; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        toPolygon_cast_eq (L.component_rotateComponent_self i) (hnum i) k]
      exact Polygon.rotate_apply (L.component i).toPolygon _
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      exact toPolygon_cast_eq (L.component_rotateComponent_of_ne hi) (hnum i) k
  simpa [hval] using hL (φ ∘ f) (hφ_inj.comp hf)

/-- Vertex general position is preserved by component permutations. -/
theorem PolygonalLink.IsVertexGeneralPosition.permuteComponents {m : ℕ}
    {L : PolygonalLink ℝ P m} (hL : PolygonalLink.IsVertexGeneralPosition L)
    (e : Equiv.Perm (Fin m)) : PolygonalLink.IsVertexGeneralPosition (L.permuteComponents e) := by
  intro f hf
  have hcomp : ∀ i : Fin m, (L.permuteComponents e).component i = L.component (e.symm i) :=
    PolygonalLink.component_permuteComponents L e
  let φ : (Σ i : Fin m, Fin ((L.permuteComponents e).component i).numVertices) →
      (Σ i : Fin m, Fin (L.component i).numVertices) :=
    fun v ↦ ⟨e.symm v.1, Fin.cast (congrArg SimplePolygon.numVertices (hcomp v.1)) v.2⟩
  have hφ_inj : Function.Injective φ := fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h ↦ by
    have hi : i₁ = i₂ := e.symm.injective (congrArg Sigma.fst h)
    subst hi; congr 1
    exact Fin.cast_injective _ (eq_of_heq (Sigma.mk.inj h).2)
  have hval : ∀ k : Fin 4, ((L.permuteComponents e).component (f k).1).toPolygon (f k).2 =
      (L.component (φ (f k)).1).toPolygon (φ (f k)).2 := fun k ↦
    toPolygon_cast_eq (hcomp (f k).1) (congrArg SimplePolygon.numVertices (hcomp (f k).1)) (f k).2
  simpa [hval] using hL (φ ∘ f) (hφ_inj.comp hf)

/-- A **general-position `Δ`-expansion** from `K` to `J`. -/
@[expose] def IsGeneralPositionDeltaExpansion {m : ℕ} (K J : PolygonalLink ℝ P m) : Prop :=
  PolygonalLink.IsVertexGeneralPosition K ∧
  ∃ (i₀ : Fin m) (idx : Fin (K.component i₀).numVertices) (p₀ : P)
    (hΔ : (K.component i₀).toPolygon.IsDeltaMove ℝ idx p₀),
    (∀ f : Fin 3 → (Σ i : Fin m, Fin (K.component i).numVertices), Function.Injective f →
      AffineIndependent ℝ (Fin.cons p₀ fun k ↦ (K.component (f k).1).toPolygon (f k).2)) ∧
    (∀ j ≠ i₀, Disjoint hΔ.triangle.closedInterior ((K.component j).toPolygon.boundary ℝ)) ∧
    J.component i₀ = (K.component i₀).deltaMove idx p₀ hΔ ∧
    ∀ j ≠ i₀, J.component j = K.component j

/-- Every general-position `Δ`-expansion is an ordinary `Δ`-expansion. -/
theorem IsGeneralPositionDeltaExpansion.isDeltaExpansion {m : ℕ} {K J : PolygonalLink ℝ P m}
    (h : IsGeneralPositionDeltaExpansion K J) : IsDeltaExpansion K J :=
  let ⟨_, i₀, idx, p₀, hΔ, _, hdisj, hi₀, hother⟩ := h; ⟨i₀, idx, p₀, hΔ, hdisj, hi₀, hother⟩

/-- A general-position `Δ`-expansion preserves vertex general position. -/
theorem IsGeneralPositionDeltaExpansion.isVertexGeneralPosition_right {m : ℕ}
    {K J : PolygonalLink ℝ P m} (h : IsGeneralPositionDeltaExpansion K J) :
    PolygonalLink.IsVertexGeneralPosition J := by
  classical
  rcases h with ⟨hK, i₀, idx, p₀, hΔ, hp₀, _, hi₀, hother⟩
  intro g hg
  have hnum_i₀ : (J.component i₀).numVertices = (K.component i₀).numVertices + 1 := by
    rw [hi₀, SimplePolygon.deltaMove_numVertices]
  have hnum_ne : ∀ j ≠ i₀, (J.component j).numVertices = (K.component j).numVertices :=
    fun j hj ↦ by rw [hother j hj]
  let newVert : Σ i : Fin m, Fin (J.component i).numVertices := ⟨i₀, Fin.cast hnum_i₀.symm idx.succ⟩
  have hval_new : (J.component newVert.1).toPolygon newVert.2 = p₀ := by
    rw [toPolygon_cast_eq hi₀ hnum_i₀ (Fin.cast hnum_i₀.symm idx.succ)]
    simp [SimplePolygon.deltaMove_toPolygon]
  have hex_pull : ∀ v : Σ i : Fin m, Fin (J.component i).numVertices, v ≠ newVert →
      ∃ w : Σ i : Fin m, Fin (K.component i).numVertices,
        (J.component v.1).toPolygon v.2 = (K.component w.1).toPolygon w.2 := fun ⟨j, k⟩ hne ↦ by
    by_cases hj : j = i₀
    · subst hj
      have hk_ne : Fin.cast hnum_i₀ k ≠ idx.succ := fun heq ↦ hne <|
        Sigma.ext rfl (heq_of_eq (by simpa using congrArg (Fin.cast hnum_i₀.symm) heq))
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hk_ne
      refine ⟨⟨j, r⟩, ?_⟩
      have h1 := toPolygon_cast_eq hi₀ (congrArg SimplePolygon.numVertices hi₀) k
      have h2 : Fin.cast (congrArg SimplePolygon.numVertices hi₀) k =
          Fin.cast (SimplePolygon.deltaMove_numVertices (K.component j) idx p₀ hΔ).symm
            (idx.succ.succAbove r) := by ext; exact (congrArg Fin.val hr).symm
      rw [h1, h2]
      exact (congrFun (congrArg Polygon.vertices
        (SimplePolygon.deltaMove_toPolygon (K.component j) idx p₀ hΔ)) _).trans
        (Polygon.insertVertex_apply_succAbove (K.component j).toPolygon idx p₀ r)
    · exact ⟨⟨j, Fin.cast (hnum_ne j hj) k⟩, toPolygon_cast_eq (hother j hj) (hnum_ne j hj) k⟩
  let pb : ∀ v : Σ i : Fin m, Fin (J.component i).numVertices, v ≠ newVert →
      Σ i : Fin m, Fin (K.component i).numVertices := fun v hv ↦ Classical.choose (hex_pull v hv)
  have hpb_val : ∀ v (hv : v ≠ newVert),
      (J.component v.1).toPolygon v.2 = (K.component (pb v hv).1).toPolygon (pb v hv).2 :=
    fun v hv ↦ Classical.choose_spec (hex_pull v hv)
  have hpb_inj : ∀ v₁ (hv₁ : v₁ ≠ newVert) v₂ (hv₂ : v₂ ≠ newVert),
      pb v₁ hv₁ = pb v₂ hv₂ → v₁ = v₂ := fun v₁ hv₁ v₂ hv₂ heq ↦
    PolygonalLink.vertex_injective J <| by
      change (J.component v₁.1).toPolygon v₁.2 = (J.component v₂.1).toPolygon v₂.2
      rw [hpb_val v₁ hv₁, hpb_val v₂ hv₂, heq]
  by_cases hmem : ∃ a : Fin 4, g a = newVert
  · rcases hmem with ⟨a, ha⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 a; have hσ0 : σ 0 = a := Equiv.swap_apply_left 0 a
    have hne : ∀ k : Fin 3, g (σ k.succ) ≠ newVert := fun k heq ↦
      Fin.succ_ne_zero k (σ.injective (by rw [hσ0]; exact hg (heq.trans ha.symm)))
    let f : Fin 3 → (Σ i : Fin m, Fin (K.component i).numVertices) :=
      fun k ↦ pb (g (σ k.succ)) (hne k)
    have hf : Function.Injective f := fun k₁ k₂ heq ↦
      Fin.succ_injective _ (σ.injective (hg (hpb_inj _ (hne k₁) _ (hne k₂) heq)))
    have hcomp : (fun k : Fin 4 ↦ (J.component (g k).1).toPolygon (g k).2) =
        (Fin.cons p₀ fun k ↦ (K.component (f k).1).toPolygon (f k).2) ∘ σ.symm := by
      ext k; simp only [Function.comp_apply]
      have hk : k = σ (σ.symm k) := (σ.apply_symm_apply k).symm
      rcases Fin.eq_zero_or_eq_succ (σ.symm k) with h0 | ⟨r, hr⟩
      · rw [h0, Fin.cons_zero, show k = a by rw [hk, h0, hσ0], ha, hval_new]
      · rw [hr, Fin.cons_succ, show k = σ r.succ by rw [hk, hr], ← hpb_val _ (hne r)]
    rw [hcomp]; exact (hp₀ f hf).comp_embedding σ.symm.toEmbedding
  · push Not at hmem
    let f : Fin 4 → (Σ i : Fin m, Fin (K.component i).numVertices) := fun k ↦ pb (g k) (hmem k)
    have hf : Function.Injective f := fun _ _ hab ↦ hg (hpb_inj _ (hmem _) _ (hmem _) hab)
    have hval : (fun k : Fin 4 ↦ (J.component (g k).1).toPolygon (g k).2) =
        fun k ↦ (K.component (f k).1).toPolygon (f k).2 := by ext k; exact hpb_val (g k) (hmem k)
    rw [hval]; exact hK f hf

/-- A **general-position `Δ⁻¹`-contraction** from `K` to `J`. -/
@[expose] def IsGeneralPositionDeltaContraction {m : ℕ} (K J : PolygonalLink ℝ P m) : Prop :=
  IsGeneralPositionDeltaExpansion J K

/-- Definitional unfolding of `IsGeneralPositionDeltaContraction`. -/
theorem isGeneralPositionDeltaContraction_def {m : ℕ} (K J : PolygonalLink ℝ P m) :
    IsGeneralPositionDeltaContraction K J = IsGeneralPositionDeltaExpansion J K := by rfl

/-- Characterization of `IsGeneralPositionDeltaContraction`. -/
@[simp, grind =] theorem isGeneralPositionDeltaContraction_iff {m : ℕ} {K J : PolygonalLink ℝ P m} :
    IsGeneralPositionDeltaContraction K J ↔ IsGeneralPositionDeltaExpansion J K := by rfl

/-- General-position `Δ`-equivalence on `m`-component real polygonal links. -/
@[expose]
def GeneralPositionDeltaEquiv {m : ℕ} : PolygonalLink ℝ P m → PolygonalLink ℝ P m → Prop :=
  Relation.EqvGen fun K J ↦
    IsGeneralPositionDeltaExpansion K J ∨ IsGeneralPositionDeltaContraction K J ∨
    (PolygonalLink.IsVertexGeneralPosition K ∧ ∃ i₀ : Fin m, J = K.rotateComponent i₀)

/-- `GeneralPositionDeltaEquiv` is an equivalence relation. -/
theorem GeneralPositionDeltaEquiv.equivalence (m : ℕ) :
    Equivalence (GeneralPositionDeltaEquiv (P := P) (m := m)) := Relation.EqvGen.is_equivalence _

/-- Reflexivity of `GeneralPositionDeltaEquiv`. -/
@[refl] theorem GeneralPositionDeltaEquiv.refl {m : ℕ} (K : PolygonalLink ℝ P m) :
    GeneralPositionDeltaEquiv K K := Relation.EqvGen.refl K

/-- Symmetry of `GeneralPositionDeltaEquiv`. -/
@[symm] theorem GeneralPositionDeltaEquiv.symm {m : ℕ} {K J : PolygonalLink ℝ P m}
    (h : GeneralPositionDeltaEquiv K J) : GeneralPositionDeltaEquiv J K :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `GeneralPositionDeltaEquiv`. -/
@[trans] theorem GeneralPositionDeltaEquiv.trans {m : ℕ} {K L J : PolygonalLink ℝ P m}
    (h₁ : GeneralPositionDeltaEquiv K L) (h₂ : GeneralPositionDeltaEquiv L J) :
    GeneralPositionDeltaEquiv K J := Relation.EqvGen.trans _ _ _ h₁ h₂

/-- A general-position `Δ`-expansion yields `GeneralPositionDeltaEquiv`. -/
theorem GeneralPositionDeltaEquiv.of_isGeneralPositionDeltaExpansion {m : ℕ}
    {K J : PolygonalLink ℝ P m} (h : IsGeneralPositionDeltaExpansion K J) :
    GeneralPositionDeltaEquiv K J := Relation.EqvGen.rel K J (Or.inl h)

/-- A general-position `Δ`-contraction yields `GeneralPositionDeltaEquiv`. -/
theorem GeneralPositionDeltaEquiv.of_isGeneralPositionDeltaContraction {m : ℕ}
    {K J : PolygonalLink ℝ P m} (h : IsGeneralPositionDeltaContraction K J) :
    GeneralPositionDeltaEquiv K J := Relation.EqvGen.rel K J (Or.inr (Or.inl h))

/-- Rotating a component of a general-position link yields `GeneralPositionDeltaEquiv`. -/
theorem GeneralPositionDeltaEquiv.rotateComponent {m : ℕ} {K : PolygonalLink ℝ P m}
    (hK : PolygonalLink.IsVertexGeneralPosition K) (i₀ : Fin m) :
    GeneralPositionDeltaEquiv K (K.rotateComponent i₀) :=
  Relation.EqvGen.rel K (K.rotateComponent i₀) (Or.inr (Or.inr ⟨hK, i₀, rfl⟩))

/-- Every general-position `Δ`-equivalence is a component-preserving `Δ`-equivalence. -/
theorem GeneralPositionDeltaEquiv.deltaEquiv {m : ℕ} {K J : PolygonalLink ℝ P m}
    (h : GeneralPositionDeltaEquiv K J) : DeltaEquiv K J := by
  induction h with
  | rel K J hrel =>
    rcases hrel with h | h | ⟨_, i₀, rfl⟩
    · exact DeltaEquiv.of_isDeltaExpansion h.isDeltaExpansion
    · exact DeltaEquiv.of_isDeltaContraction h.isDeltaExpansion
    · exact DeltaEquiv.rotateComponent K i₀
  | refl K => exact DeltaEquiv.refl K
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end VertexGeneralPosition



section NormedGeneralPosition

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private lemma inter_adj_tri_of_notMem_affineSpan {u v w p : P}
    (hp : p ∉ affineSpan ℝ ({u, v, w} : Set P))
    (hseg : affineSegment ℝ v w ∩ affineSegment ℝ u v ⊆ {v})
    (hind : AffineIndependent ℝ ![u, v, p]) :
    affineSegment ℝ v w ∩ (Affine.Simplex.mk ![u, v, p] hind).closedInterior ⊆ {v} := by
  rintro z ⟨⟨r, hr, rfl⟩, ⟨wt, hsum, hmem, hzeq⟩⟩
  have hw2 : wt 2 = 0 := by
    by_contra hne; apply hp
    have h1 := congrArg (· -ᵥ v) hzeq
    rw [AffineMap.lineMap_vsub_left, affineCombination_fin3_vsub u v p v hsum, vsub_self, smul_zero,
      add_zero] at h1
    have hpv : p -ᵥ v = (wt 2)⁻¹ • (r • (w -ᵥ v) - wt 0 • (u -ᵥ v)) := by
      simpa [smul_smul, inv_mul_cancel₀ hne] using congrArg ((wt 2)⁻¹ • ·) (eq_sub_of_add_eq' h1)
    have hv_m : v ∈ affineSpan ℝ ({u, v, w} : Set P) := subset_affineSpan ℝ _ (by simp)
    have hdir : p -ᵥ v ∈ (affineSpan ℝ ({u, v, w} : Set P)).direction := by
      rw [hpv]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _
          (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hv_m))
        (Submodule.smul_mem _ _
          (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hv_m)))
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir hv_m
  refine hseg ⟨⟨r, hr, rfl⟩, wt 1, hmem 1, eq_of_vsub_eq_zero ?_⟩
  rw [← hzeq, ← vsub_sub_vsub_cancel_right _ _ u, AffineMap.lineMap_vsub_left,
    affineCombination_fin3_vsub u v p u hsum, hw2, zero_smul, add_zero, vsub_self, smul_zero,
    zero_add, sub_self]

private lemma inter_adj_tri_apex_of_notMem_affineSpan {u v w p : P}
    (hp : p ∉ affineSpan ℝ ({u, v, w} : Set P)) (hu : u ∉ affineSegment ℝ v w)
    (hind : AffineIndependent ℝ ![p, w, v]) :
    affineSegment ℝ p u ∩ (Affine.Simplex.mk ![p, w, v] hind).closedInterior ⊆ {p} := by
  rintro z ⟨⟨r, hr, rfl⟩, ⟨wt, hsum, hmem, hzeq⟩⟩
  have hsum3 : wt 0 + wt 1 + wt 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hsum
  have h1 := congrArg (· -ᵥ u) hzeq
  rw [affineCombination_fin3_vsub p w v u hsum,
    show AffineMap.lineMap p u r -ᵥ u = (1 - r) • (p -ᵥ u) by
      rw [← AffineMap.lineMap_apply_one_sub u p r, AffineMap.lineMap_vsub_left]] at h1
  have hdiff : (1 - r - wt 0) • (p -ᵥ u) = wt 1 • (w -ᵥ u) + wt 2 • (v -ᵥ u) := by
    have h1' : (1 - r) • (p -ᵥ u) = wt 0 • (p -ᵥ u) + (wt 1 • (w -ᵥ u) + wt 2 • (v -ᵥ u)) := by
      simpa [add_assoc] using h1.symm
    rw [sub_smul]; exact (eq_sub_of_add_eq' h1'.symm).symm
  have h0eq : 1 - r - wt 0 = 0 := by
    by_contra hne; apply hp
    have hpu : p -ᵥ u = (1 - r - wt 0)⁻¹ • (wt 1 • (w -ᵥ u) + wt 2 • (v -ᵥ u)) := by
      simpa [smul_smul, inv_mul_cancel₀ hne] using congrArg ((1 - r - wt 0)⁻¹ • ·) hdiff
    have hu_m : u ∈ affineSpan ℝ ({u, v, w} : Set P) := subset_affineSpan ℝ _ (by simp)
    have hdir : p -ᵥ u ∈ (affineSpan ℝ ({u, v, w} : Set P)).direction := by
      rw [hpu]; exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _
          (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hu_m))
        (Submodule.smul_mem _ _
          (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) hu_m)))
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir hu_m
  have hr0 : r = 0 := by
    by_contra hrne; have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hrne)
    have hzero : wt 1 • (w -ᵥ u) + wt 2 • (v -ᵥ u) = 0 := by rw [← hdiff, h0eq, zero_smul]
    apply hu; refine ⟨wt 1 / r, ⟨div_nonneg (hmem 1).1 (le_of_lt hrp),
      (div_le_one hrp).mpr (by linarith [(hmem 2).1])⟩, eq_of_vsub_eq_zero ?_⟩
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, show w -ᵥ v = (w -ᵥ u) - (v -ᵥ u) by simp,
      smul_sub, sub_add_eq_add_sub,
      show (wt 1 / r) • (w -ᵥ u) + (v -ᵥ u) - (wt 1 / r) • (v -ᵥ u) =
        r⁻¹ • (wt 1 • (w -ᵥ u) + wt 2 • (v -ᵥ u)) by
        rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul,
          show r⁻¹ * wt 2 = 1 - r⁻¹ * wt 1 by field_simp [ne_of_gt hrp]; linarith,
          sub_smul, one_smul]; abel, hzero, smul_zero]
  simp [hr0]

omit [MetricSpace P] in
private lemma polygon_insertVertex_rotate_zero {n : ℕ} [NeZero n] (f : Fin n → P) (vstar : P) :
    ((Polygon.mk (Function.update f 0 vstar)).insertVertex 0 (f 0)).rotate =
      (Polygon.mk f).insertVertex ((finRotate n).symm 0) vstar := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m =>
    have hlast : (finRotate (m + 1)).symm 0 = Fin.last m :=
      (finRotate (m + 1)).injective (by rw [Equiv.apply_symm_apply]; exact (finRotate_last (n :=
        m)).symm)
    rw [hlast]; refine polygon_ext fun k ↦ ?_; rw [Polygon.rotate_apply]
    by_cases hk : k = Fin.last (m + 1)
    · subst hk; rw [finRotate_last (n := m + 1),
        show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
        Polygon.insertVertex_apply_castSucc_self, ← Fin.succ_last m,
        Polygon.insertVertex_apply_succ_self]; simp
    · have hklt : k.1 < m + 1 := by
        have := k.isLt; have : k.1 ≠ m + 1 := fun h ↦ hk (Fin.ext (by rw [Fin.val_last]; exact h))
        omega
      let k' : Fin (m + 1) := ⟨k.1, hklt⟩
      rw [show finRotate (m + 2) k = k'.succ from
        Fin.ext (by rw [finRotate_val_eq, Fin.val_succ, Nat.mod_eq_of_lt (by omega)])]
      have hsub1 : (Fin.last m).succ.succAbove k' = k := by
        rw [Fin.succ_last, Fin.succAbove_last]; rfl
      rw [← hsub1, Polygon.insertVertex_apply_succAbove]
      by_cases hk0 : k.1 = 0
      · have hk0' : k' = 0 := Fin.ext hk0; rw [hk0', Polygon.insertVertex_apply_succ_self]
      · have hsub2 : (0 : Fin (m + 1)).succ.succAbove k' = k'.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [k']; omega)
        rw [← hsub2, Polygon.insertVertex_apply_succAbove]
        change Function.update f 0 vstar k' = f k'
        rw [Function.update_of_ne (fun h ↦ hk0 (congrArg Fin.val h))]

omit [MetricSpace P] in
private lemma polygon_insertVertex_eq_of_pos {n : ℕ} (f : Fin n → P) (v₀ : Fin n)
    (hv₀ : 0 < v₀.1) (vstar : P) :
    (Polygon.mk f).insertVertex ((finRotate n).symm v₀) vstar =
      (Polygon.mk (Function.update f v₀ vstar)).insertVertex v₀ (f v₀) := by
  have hu : ((finRotate n).symm v₀).1 = v₀.1 - 1 := by
    have h1 := congrArg Fin.val ((finRotate n).apply_symm_apply v₀)
    rw [finRotate_val_eq] at h1; have := ((finRotate n).symm v₀).isLt
    by_cases hlast : ((finRotate n).symm v₀).1 + 1 = n
    · rw [hlast, Nat.mod_self] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hsu : ((finRotate n).symm v₀).succ = v₀.castSucc :=
    Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc, hu]; omega)
  refine polygon_ext fun k ↦ ?_
  by_cases h1 : k = v₀.castSucc
  · subst h1; rw [← hsu, Polygon.insertVertex_apply_succ_self, hsu,
      Polygon.insertVertex_apply_castSucc_self]; simp
  · by_cases h2 : k = v₀.succ
    · subst h2; rw [Polygon.insertVertex_apply_succ_self]
      have hsub : ((finRotate n).symm v₀).succ.succAbove v₀ = v₀.succ := by
        rw [hsu, Fin.succAbove_of_le_castSucc _ _ le_rfl]
      rw [← hsub, Polygon.insertVertex_apply_succAbove]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq h2
      have hrv : r ≠ v₀ := fun h ↦ by
        subst h
        have hlt : Fin.castSucc r < r.succ := by rw [Fin.lt_def]; simp
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hr; exact h1 hr.symm
      rw [← hr, Polygon.insertVertex_apply_succAbove]
      have hsub : ((finRotate n).symm v₀).succ.succAbove r = v₀.succ.succAbove r := by
        rw [hsu]; by_cases hlt : r.1 < v₀.1
        · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp [hlt]),
            Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
        · have : v₀.1 < r.1 :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hrv (Fin.ext h.symm))
          rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega),
            Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
      rw [← hsub, Polygon.insertVertex_apply_succAbove]
      change f r = Function.update f v₀ vstar r; rw [Function.update_of_ne hrv]

private lemma exists_stability_radius {m : ℕ} (M : PolygonalLink ℝ P m) :
    ∃ ε > 0,
      (∀ (i : Fin m) (k : Fin (M.component i).numVertices),
        2 * ε ≤ dist ((M.component i).toPolygon k) ((M.component i).toPolygon (finRotate _ k))) ∧
      (∀ (i₁ : Fin m) (k₁ : Fin (M.component i₁).numVertices)
         (i₂ : Fin m) (k₂ : Fin (M.component i₂).numVertices),
        Disjoint ((M.component i₁).toPolygon.edgeSet ℝ k₁)
          ((M.component i₂).toPolygon.edgeSet ℝ k₂) →
        ∀ r ∈ Icc (0 : ℝ) 1, ∀ (w₀ w₁ w₂ : ℝ),
          0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
          2 * ε ≤ dist ((M.component i₁).toPolygon.edgePath ℝ k₁ r)
            (Finset.affineCombination ℝ Finset.univ
              ![(M.component i₂).toPolygon k₂, (M.component i₂).toPolygon (finRotate _ k₂),
                (M.component i₂).toPolygon (finRotate _ k₂)] ![w₀, w₁, w₂])) ∧
      (∀ (i : Fin m) (k : Fin (M.component i).numVertices),
        let p := (M.component i).toPolygon
        let a := p (finRotate _ k); let x := p k; let b := p (finRotate _ (finRotate _ k))
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ →
          2 * ε * (α + β + γ) ≤ ‖α • (x -ᵥ a) - β • (b -ᵥ a) - γ • (b -ᵥ a)‖ ∧
          2 * ε * (α + β + γ) ≤ ‖α • (b -ᵥ a) - β • (x -ᵥ a) - γ • (x -ᵥ a)‖) := by
  classical
  let E := Σ i : Fin m, Fin (M.component i).numVertices
  have h1 : ∀ e : E, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀,
      2 * t ≤ dist ((M.component e.1).toPolygon e.2)
        ((M.component e.1).toPolygon (finRotate _ e.2)) := fun ⟨i, k⟩ ↦
    ⟨_ / 2, half_pos (dist_pos.mpr ((M.component i).isSimple.hasNondegenerateEdges k)),
      fun _ ht ↦ by linarith [ht.2]⟩
  have h2 : ∀ p : E × E, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀,
      Disjoint ((M.component p.1.1).toPolygon.edgeSet ℝ p.1.2)
        ((M.component p.2.1).toPolygon.edgeSet ℝ p.2.2) →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ (w₀ w₁ w₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        2 * t ≤ dist ((M.component p.1.1).toPolygon.edgePath ℝ p.1.2 r)
          (Finset.affineCombination ℝ Finset.univ
            ![(M.component p.2.1).toPolygon p.2.2,
              (M.component p.2.1).toPolygon (finRotate _ p.2.2),
              (M.component p.2.1).toPolygon (finRotate _ p.2.2)] ![w₀, w₁, w₂]) :=
    fun ⟨⟨i₁, k₁⟩, ⟨i₂, k₂⟩⟩ ↦ by
      by_cases hd : Disjoint ((M.component i₁).toPolygon.edgeSet ℝ k₁)
          ((M.component i₂).toPolygon.edgeSet ℝ k₂)
      · let a₂ := (M.component i₂).toPolygon k₂
        let b₂ := (M.component i₂).toPolygon (finRotate _ k₂)
        obtain ⟨δ, hδ, hdist⟩ := exists_seg_tri_dist
          (x := (M.component i₁).toPolygon k₁) (y := (M.component i₁).toPolygon (finRotate _ k₁))
          (a := a₂) (b := b₂) (c := b₂) fun r hr w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum heq ↦
          Set.disjoint_left.mp hd ⟨r, hr, rfl⟩ ⟨w₁ + w₂, ⟨by linarith, by linarith⟩, by
            rw [heq]; apply eq_of_vsub_eq_zero
            rw [← vsub_sub_vsub_cancel_right _ _ a₂, AffineMap.lineMap_vsub_left,
              affineCombination_fin3_vsub a₂ b₂ b₂ a₂ (by simp [Fin.sum_univ_three]; linarith)]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, vsub_self, smul_zero, zero_add]
            rw [← add_smul, sub_self]⟩
        exact ⟨δ / 2, half_pos hδ, fun t ht _ r hr w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum ↦
          (by linarith [ht.2] : 2 * t ≤ δ).trans (hdist r hr w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum)⟩
      · exact ⟨1, zero_lt_one, fun _ _ h ↦ absurd h hd⟩
  have h3 : ∀ e : E, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀,
      let p := (M.component e.1).toPolygon
      let a := p (finRotate _ e.2); let x := p e.2; let b := p (finRotate _ (finRotate _ e.2))
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ →
        2 * t * (α + β + γ) ≤ ‖α • (x -ᵥ a) - β • (b -ᵥ a) - γ • (b -ᵥ a)‖ ∧
        2 * t * (α + β + γ) ≤ ‖α • (b -ᵥ a) - β • (x -ᵥ a) - γ • (x -ᵥ a)‖ := fun ⟨i, k⟩ ↦ by
    let p := (M.component i).toPolygon; have := (M.component i).neZero
    have hge3 : 3 ≤ (M.component i).numVertices := (M.component i).isSimple.three_le
    let k' := finRotate _ k
    have hne : k ≠ k' := fun h ↦ by
      have := congrArg Fin.val h; rw [finRotate_val_eq] at this
      by_cases hlt : k.1 + 1 < (M.component i).numVertices
      · rw [Nat.mod_eq_of_lt hlt] at this; omega
      · rw [show k.1 + 1 = (M.component i).numVertices by omega, Nat.mod_self] at this; omega
    have hinter : affineSegment ℝ (p k') (p k) ∩ affineSegment ℝ (p k') (p (finRotate _ k')) ⊆
        {p k'} := by
      intro z ⟨hz1, hz2⟩; rw [affineSegment_comm] at hz1
      rcases (M.component i).isSimple.eq_vertex_of_mem_edgeSet hne hz1 hz2 with ⟨_, rfl⟩ | ⟨hrot, _⟩
      · rfl
      · exact False.elim (finRotate_ne_symm hge3 k k' rfl hrot.symm)
    obtain ⟨η₁, hη₁, hc₁⟩ := cone_sep_of_adj_ray zero_lt_one
      ((M.component i).isSimple.hasNondegenerateEdges k)
      ((M.component i).isSimple.hasNondegenerateEdges k').symm hinter
    obtain ⟨η₂, hη₂, hc₂⟩ := cone_sep_of_adj_ray zero_lt_one
      ((M.component i).isSimple.hasNondegenerateEdges k').symm
      ((M.component i).isSimple.hasNondegenerateEdges k) (by rwa [Set.inter_comm])
    refine ⟨min η₁ η₂ / 2, half_pos (lt_min hη₁ hη₂), fun t ht α β γ hα hβ hγ ↦ ?_⟩
    have hle1 : 2 * t ≤ η₁ := by linarith [ht.2, min_le_left η₁ η₂]
    have hle2 : 2 * t ≤ η₂ := by linarith [ht.2, min_le_right η₁ η₂]
    have hc1' := hc₁ α β γ hα hβ hγ; rw [AffineMap.lineMap_apply_one] at hc1'
    have hc2' := hc₂ α β γ hα hβ hγ; rw [AffineMap.lineMap_apply_one] at hc2'
    exact ⟨(mul_le_mul_of_nonneg_right hle1 (by linarith)).trans hc1',
      (mul_le_mul_of_nonneg_right hle2 (by linarith)).trans hc2'⟩
  obtain ⟨t₁, ht₁, hb₁⟩ := exists_common_pos_bound h1
  obtain ⟨t₂, ht₂, hb₂⟩ := exists_common_pos_bound h2
  obtain ⟨t₃, ht₃, hb₃⟩ := exists_common_pos_bound h3
  refine ⟨min t₁ (min t₂ t₃), lt_min ht₁ (lt_min ht₂ ht₃),
    fun i k ↦ (by linarith [min_le_left t₁ (min t₂ t₃)] : 2 * _ ≤ 2 * t₁).trans (hb₁ ⟨i, k⟩),
    fun i₁ k₁ i₂ k₂ hd r hr w₀ w₁ w₂ hw₀ hw₁ hw₂ hs ↦
      (by linarith [(min_le_right t₁ _).trans (min_le_left t₂ t₃)] : 2 * _ ≤ 2 * t₂).trans
        (hb₂ (⟨i₁, k₁⟩, ⟨i₂, k₂⟩) hd r hr w₀ w₁ w₂ hw₀ hw₁ hw₂ hs),
    fun i k α β γ hα hβ hγ ↦ by
      have hle : 2 * min t₁ (min t₂ t₃) ≤ 2 * t₃ := by
        linarith [(min_le_right t₁ _).trans (min_le_right t₂ t₃)]
      exact ⟨(mul_le_mul_of_nonneg_right hle (by linarith)).trans (hb₃ ⟨i, k⟩ α β γ hα hβ hγ).1,
        (mul_le_mul_of_nonneg_right hle (by linarith)).trans (hb₃ ⟨i, k⟩ α β γ hα hβ hγ).2⟩⟩

private lemma seg_tri_dist_rev {x y a b : P} {δ : ℝ}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ (w₀ w₁ w₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      δ ≤ dist (AffineMap.lineMap x y r)
        (Finset.affineCombination ℝ Finset.univ ![a, b, b] ![w₀, w₁, w₂])) :
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ (w₀ w₁ w₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      δ ≤ dist (AffineMap.lineMap x y r)
        (Finset.affineCombination ℝ Finset.univ ![b, a, a] ![w₀, w₁, w₂]) :=
          fun r hr w₀ w₁ w₂ hw₀ hw₁ hw₂ hs ↦ by
  have heq : Finset.affineCombination ℝ Finset.univ ![b, a, a] ![w₀, w₁, w₂] =
      Finset.affineCombination ℝ Finset.univ ![a, b, b] ![w₁ + w₂, w₀, 0] :=
        eq_of_vsub_eq_zero <| by
    rw [← vsub_sub_vsub_cancel_right _ _ a,
      affineCombination_fin3_vsub b a a a (by simp [Fin.sum_univ_three]; linarith),
      affineCombination_fin3_vsub a b b a (by simp [Fin.sum_univ_three]; linarith)]; simp
  rw [heq]; exact h r hr (w₁ + w₂) w₀ 0 (by linarith) hw₀ le_rfl (by linarith)

private lemma perturbed_isSimple_and_disjoint {m : ℕ} (M : PolygonalLink ℝ P m) {ε : ℝ}
    (h1 : ∀ (i : Fin m) (k : Fin (M.component i).numVertices),
      2 * ε ≤ dist ((M.component i).toPolygon k) ((M.component i).toPolygon (finRotate _ k)))
    (h2 : ∀ (i₁ : Fin m) (k₁ : Fin (M.component i₁).numVertices)
       (i₂ : Fin m) (k₂ : Fin (M.component i₂).numVertices),
      Disjoint ((M.component i₁).toPolygon.edgeSet ℝ k₁) ((M.component i₂).toPolygon.edgeSet ℝ k₂) →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ (w₀ w₁ w₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        2 * ε ≤ dist ((M.component i₁).toPolygon.edgePath ℝ k₁ r)
          (Finset.affineCombination ℝ Finset.univ
            ![(M.component i₂).toPolygon k₂, (M.component i₂).toPolygon (finRotate _ k₂),
              (M.component i₂).toPolygon (finRotate _ k₂)] ![w₀, w₁, w₂]))
    (h3 : ∀ (i : Fin m) (k : Fin (M.component i).numVertices),
      let p := (M.component i).toPolygon
      let a := p (finRotate _ k); let x := p k; let b := p (finRotate _ (finRotate _ k))
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ →
        2 * ε * (α + β + γ) ≤ ‖α • (x -ᵥ a) - β • (b -ᵥ a) - γ • (b -ᵥ a)‖ ∧
        2 * ε * (α + β + γ) ≤ ‖α • (b -ᵥ a) - β • (x -ᵥ a) - γ • (x -ᵥ a)‖)
    (pts : ∀ i : Fin m, Fin (M.component i).numVertices → P)
    (hpts : ∀ i v, dist (pts i v) ((M.component i).toPolygon v) < ε) :
    (∀ i, Polygon.IsSimple ℝ (Polygon.mk (pts i))) ∧
      Pairwise (Function.onFun Disjoint fun i ↦ Polygon.boundary ℝ (Polygon.mk (pts i))) := by
  have hseg_comb : ∀ (p q : P) (r : ℝ), AffineMap.lineMap p q r =
      Finset.affineCombination ℝ Finset.univ ![p, q, q] ![1 - r, r, 0] := fun p q r ↦
    eq_of_vsub_eq_zero <| by
      rw [← vsub_sub_vsub_cancel_right _ _ p, AffineMap.lineMap_vsub_left,
        affineCombination_fin3_vsub p q q p (by simp [Fin.sum_univ_three])]; simp
  have hseg_nn : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → ∀ j : Fin 3, 0 ≤ (![1 - r, r, 0] : Fin 3 → ℝ) j :=
    fun hr j ↦ by
      fin_cases j
      · dsimp; linarith [hr.2]
      · exact hr.1
      · exact le_rfl
  have hseg_disj : ∀ (i₁ : Fin m) (k₁ : Fin (M.component i₁).numVertices)
      (i₂ : Fin m) (k₂ : Fin (M.component i₂).numVertices),
      Disjoint ((M.component i₁).toPolygon.edgeSet ℝ k₁) ((M.component i₂).toPolygon.edgeSet ℝ k₂) →
      Disjoint ((Polygon.mk (pts i₁)).edgeSet ℝ k₁) ((Polygon.mk (pts i₂)).edgeSet ℝ k₂) :=
    fun i₁ k₁ i₂ k₂ hd ↦ Set.disjoint_left.mpr fun z ⟨r₁, hr₁, h1e⟩ ⟨r₂, hr₂, h2e⟩ ↦
      perturbed_seg_comb_ne (h2 i₁ k₁ i₂ k₂ hd) le_rfl (hpts i₁ k₁) (hpts i₁ (finRotate _ k₁))
        (hpts i₂ k₂) (hpts i₂ (finRotate _ k₂)) (hpts i₂ (finRotate _ k₂)) hr₁
        (by simp [Fin.sum_univ_three]) (hseg_nn hr₂)
        (h1e.trans (h2e.symm.trans (hseg_comb _ _ r₂)))
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hne ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
  · refine ⟨fun k heq ↦ ?_, fun {k₁ k₂ z} hk hz1 hz2 ↦ ?_⟩
    · have hbase := h1 i k; have hd1 := hpts i k
      have hd2 : dist (pts i k) ((M.component i).toPolygon (finRotate _ k)) < ε := by
        have heq' : pts i k = pts i (finRotate _ k) := heq
        rw [heq']; exact hpts i (finRotate _ k)
      have htri := dist_triangle ((M.component i).toPolygon k) (pts i k)
        ((M.component i).toPolygon (finRotate _ k))
      rw [dist_comm ((M.component i).toPolygon k) (pts i k)] at htri; linarith
    · by_cases hL : finRotate _ k₁ = k₂
      · left; refine ⟨hL.symm, ?_⟩
        rw [Polygon.edgeSet, affineSegment_comm] at hz1
        rcases hz1 with ⟨s, hs, rfl⟩; rcases hz2 with ⟨r, hr, hzeq⟩
        have heq := perturbed_adj_seg_comb_eq (fun α β γ hα hβ hγ ↦ (h3 i k₁ α β γ hα hβ hγ).1)
          le_rfl (hL ▸ hpts i k₂) (hpts i k₁) (hL ▸ hpts i (finRotate _ k₂))
          (hL ▸ hpts i (finRotate _ k₂)) hs (by simp [Fin.sum_univ_three]) (hseg_nn hr)
          (by simpa [hL] using (hseg_comb _ _ r).symm.trans hzeq)
        simpa [hL] using heq
      · by_cases hR : finRotate _ k₂ = k₁
        · right; refine ⟨hR.symm, ?_⟩
          rw [Polygon.edgeSet, affineSegment_comm] at hz2
          rcases hz2 with ⟨s, hs, rfl⟩; rcases hz1 with ⟨r, hr, hzeq⟩
          have heq := perturbed_adj_seg_comb_eq (fun α β γ hα hβ hγ ↦ (h3 i k₂ α β γ hα hβ hγ).1)
            le_rfl (hR ▸ hpts i k₁) (hpts i k₂) (hR ▸ hpts i (finRotate _ k₁))
            (hR ▸ hpts i (finRotate _ k₁)) hs (by simp [Fin.sum_univ_three]) (hseg_nn hr)
            (by simpa [hR] using (hseg_comb _ _ r).symm.trans hzeq)
          simpa [hR] using heq
        · exfalso
          have hdisj : Disjoint ((M.component i).toPolygon.edgeSet ℝ k₁)
              ((M.component i).toPolygon.edgeSet ℝ k₂) :=
            Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
              rcases (M.component i).isSimple.eq_vertex_of_mem_edgeSet hk hw1 hw2 with
                ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hL h.symm; exact hR h.symm]
          exact Set.disjoint_left.mp (hseg_disj i k₁ i k₂ hdisj) hz1 hz2
  · rcases Polygon.mem_boundary_iff.mp hz1 with ⟨k₁, r₁, hr₁, rfl⟩
    rcases Polygon.mem_boundary_iff.mp hz2 with ⟨k₂, r₂, hr₂, heq⟩
    exact Set.disjoint_left.mp (hseg_disj i₁ k₁ i₂ k₂
      ((M.pairwiseDisjoint_boundary hne).mono (edgeSet_subset_boundary _ k₁)
        (edgeSet_subset_boundary _ k₂))) ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, heq⟩

private lemma single_vertex_move_hΔ1 {m : ℕ} (M : PolygonalLink ℝ P m) {ε : ℝ}
    (h2 : ∀ (i₁ : Fin m) (k₁ : Fin (M.component i₁).numVertices)
       (i₂ : Fin m) (k₂ : Fin (M.component i₂).numVertices),
      Disjoint ((M.component i₁).toPolygon.edgeSet ℝ k₁) ((M.component i₂).toPolygon.edgeSet ℝ k₂) →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ (w₀ w₁ w₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        2 * ε ≤ dist ((M.component i₁).toPolygon.edgePath ℝ k₁ r)
          (Finset.affineCombination ℝ Finset.univ
            ![(M.component i₂).toPolygon k₂, (M.component i₂).toPolygon (finRotate _ k₂),
              (M.component i₂).toPolygon (finRotate _ k₂)] ![w₀, w₁, w₂]))
    (h3 : ∀ (i : Fin m) (k : Fin (M.component i).numVertices),
      let p := (M.component i).toPolygon
      let a := p (finRotate _ k); let x := p k; let b := p (finRotate _ (finRotate _ k))
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ →
        2 * ε * (α + β + γ) ≤ ‖α • (x -ᵥ a) - β • (b -ᵥ a) - γ • (b -ᵥ a)‖ ∧
        2 * ε * (α + β + γ) ≤ ‖α • (b -ᵥ a) - β • (x -ᵥ a) - γ • (x -ᵥ a)‖)
    (f' : ∀ i : Fin m, Fin (M.component i).numVertices → P)
    (hs' : ∀ i, Polygon.IsSimple ℝ (Polygon.mk (f' i)))
    (hd' : ∀ i v, dist (f' i v) ((M.component i).toPolygon v) < ε)
    (i₀ : Fin m) (v₀ : Fin (M.component i₀).numVertices) (vstar : P)
    (hvstar : dist vstar ((M.component i₀).toPolygon v₀) < ε)
    (hv_not3 : vstar ∉ affineSpan ℝ
      ({f' i₀ ((finRotate _).symm v₀), f' i₀ v₀, f' i₀ (finRotate _ v₀)} : Set P)) :
    let u_idx := (finRotate (M.component i₀).numVertices).symm v₀
    ∃ hΔ1 : (Polygon.mk (f' i₀)).IsDeltaMove ℝ u_idx vstar,
      ∀ j ≠ i₀, Disjoint hΔ1.triangle.closedInterior (Polygon.boundary ℝ (Polygon.mk (f' j))) := by
  let n := (M.component i₀).numVertices; have : NeZero n := (M.component i₀).neZero
  have hge3 : 3 ≤ n := (M.component i₀).isSimple.three_le
  let u_idx : Fin n := (finRotate n).symm v₀; let w_idx : Fin n := finRotate n v₀
  have hrot_u : finRotate n u_idx = v₀ := (finRotate n).apply_symm_apply v₀
  let u' := f' i₀ u_idx; let v' := f' i₀ v₀; let w' := f' i₀ w_idx
  have huv_ne : u' ≠ v' := by
    have h := (hs' i₀).hasNondegenerateEdges u_idx; change f' i₀ u_idx ≠
      f' i₀ (finRotate n u_idx) at h
    rwa [hrot_u] at h
  have hu_ne_v : u_idx ≠ v₀ := fun h ↦ huv_ne (by simp [u', v', h])
  have hind1 : AffineIndependent ℝ ![u', v', vstar] := triangle_affineIndependent_of_off_line huv_ne
    fun hm ↦ hv_not3 (affineSpan_mono ℝ (by
      intro x hx; rcases hx with rfl | rfl
      · exact Set.mem_insert u' _
      · exact Set.mem_insert_of_mem u' (Set.mem_insert v' _)) hm)
  have hseg_uv_vw : affineSegment ℝ v' w' ∩ affineSegment ℝ u' v' ⊆ {v'} := fun z ⟨hz1, hz2⟩ ↦ by
    have hz1' : z ∈ (Polygon.mk (f' i₀)).edgeSet ℝ v₀ := hz1
    have hz2' : z ∈ (Polygon.mk (f' i₀)).edgeSet ℝ u_idx := by
      change z ∈ affineSegment ℝ (f' i₀ u_idx) (f' i₀ (finRotate n u_idx)); rwa [hrot_u]
    rcases (hs' i₀).eq_vertex_of_mem_edgeSet hu_ne_v.symm hz1' hz2' with ⟨hrot, _⟩ | ⟨_, heq⟩
    · exact False.elim (finRotate_ne_symm hge3 u_idx v₀ hrot_u hrot.symm)
    · exact heq
  have hpts1 : (![(Polygon.mk (f' i₀)) u_idx, (Polygon.mk (f' i₀)) (finRotate n u_idx), vstar] :
      Fin 3 → P) = ![u', v', vstar] := by
    ext t; fin_cases t
    · rfl
    · exact congrArg (f' i₀) hrot_u
    · rfl
  have hΔ1 : (Polygon.mk (f' i₀)).IsDeltaMove ℝ u_idx vstar := by
    have hind1' : AffineIndependent ℝ ![(Polygon.mk (f' i₀)) u_idx,
        (Polygon.mk (f' i₀)) (finRotate n u_idx), vstar] := by rw [hpts1]; exact hind1
    refine ⟨hind1', fun k hku ↦ ?_⟩
    have htri_eq : (Affine.Simplex.mk ![(Polygon.mk (f' i₀)) u_idx,
        (Polygon.mk (f' i₀)) (finRotate n u_idx), vstar] hind1').closedInterior =
        (Affine.Simplex.mk ![u', v', vstar] hind1).closedInterior := by
      ext z; constructor <;> rintro ⟨wt, hs, hm, rfl⟩
      · exact ⟨wt, hs, hm, by dsimp only; rw [hpts1]⟩
      · exact ⟨wt, hs, hm, by dsimp only; rw [hpts1]⟩
    change affineSegment ℝ (f' i₀ k) (f' i₀ (finRotate n k)) ∩
      (Affine.Simplex.mk ![(Polygon.mk (f' i₀)) u_idx,
        (Polygon.mk (f' i₀)) (finRotate n u_idx), vstar] hind1').closedInterior ⊆
      {f' i₀ u_idx, f' i₀ (finRotate n u_idx)}
    rw [htri_eq, show ({f' i₀ u_idx, f' i₀ (finRotate n u_idx)} : Set P) = {u', v'} by
      rw [hrot_u]]
    by_cases hk_v : k = v₀
    · subst hk_v; exact (inter_adj_tri_of_notMem_affineSpan hv_not3 hseg_uv_vw hind1).trans
        fun _ h ↦ Or.inr h
    · by_cases hk_L : finRotate n k = u_idx
      · by_cases hk_w : k = w_idx
        · subst hk_w; obtain ⟨h1sw, hsw⟩ := closedInterior_swap01 hind1
          rw [hk_L, affineSegment_comm, hsw]
          have hseg_wu : affineSegment ℝ u' w' ∩ affineSegment ℝ v' u' ⊆ {u'} := fun z ⟨h1, h2⟩ ↦ by
            rw [affineSegment_comm] at h1 h2
            have h1' : z ∈ (Polygon.mk (f' i₀)).edgeSet ℝ w_idx := by
              change z ∈ affineSegment ℝ (f' i₀ w_idx) (f' i₀ (finRotate n w_idx)); rwa [hk_L]
            have h2' : z ∈ (Polygon.mk (f' i₀)).edgeSet ℝ u_idx := by
              change z ∈ affineSegment ℝ (f' i₀ u_idx) (f' i₀ (finRotate n u_idx)); rwa [hrot_u]
            rcases (hs' i₀).eq_vertex_of_mem_edgeSet hku h1' h2' with ⟨_, heq⟩ | ⟨hrot, _⟩
            · exact heq
            · exact False.elim (finRotate_ne_symm hge3 w_idx u_idx hk_L hrot.symm)
          have hv_not3' : vstar ∉ affineSpan ℝ ({v', u', w'} : Set P) := by
            have hset : ({v', u', w'} : Set P) = {u', v', w'} := by
              ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rw [hset]; exact hv_not3
          exact (inter_adj_tri_of_notMem_affineSpan hv_not3' hseg_wu h1sw).trans fun _ h ↦ Or.inl h
        · rw [hk_L, affineSegment_comm]
          have hcone : ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ →
              2 * ε * (α + β + γ) ≤
                ‖α • ((M.component i₀).toPolygon k -ᵥ (M.component i₀).toPolygon u_idx) -
                 β • ((M.component i₀).toPolygon v₀ -ᵥ (M.component i₀).toPolygon u_idx) -
                 γ • ((M.component i₀).toPolygon v₀ -ᵥ (M.component i₀).toPolygon u_idx)‖ :=
            fun α β γ hα hβ hγ ↦ by
              have h := (h3 i₀ k α β γ hα hβ hγ).1
              rw [hk_L, hrot_u] at h; exact h
          exact (perturbed_adj_seg_tri_inter (a := (M.component i₀).toPolygon u_idx)
            (x := (M.component i₀).toPolygon k) (b := (M.component i₀).toPolygon v₀)
            (c := (M.component i₀).toPolygon v₀) hcone
            le_rfl (hd' i₀ u_idx) (hd' i₀ k) (hd' i₀ v₀) hvstar hind1).trans fun _ h ↦ Or.inl h
      · have hdisjM : Disjoint ((M.component i₀).toPolygon.edgeSet ℝ k)
            ((M.component i₀).toPolygon.edgeSet ℝ u_idx) :=
          Set.disjoint_left.mpr fun _ hw1 hw2 ↦ by
            rcases (M.component i₀).isSimple.eq_vertex_of_mem_edgeSet hku hw1 hw2 with
              ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hk_L h.symm; exact hk_v (hrot_u ▸ h)]
        rw [(perturbed_seg_tri_disjoint (h2 i₀ k i₀ u_idx hdisjM) le_rfl (hd' i₀ k)
          (hd' i₀ (finRotate n k)) (hd' i₀ u_idx) (hrot_u ▸ hd' i₀ v₀) (hrot_u ▸ hvstar)
          hind1).inter_eq]
        exact empty_subset _
  refine ⟨hΔ1, fun j hj ↦ Set.disjoint_right.mpr fun _ hzj hzT ↦ ?_⟩
  rcases Polygon.mem_boundary_iff.mp hzj with ⟨k, r, hr, rfl⟩
  have hdisjM := (M.pairwiseDisjoint_boundary hj).mono (edgeSet_subset_boundary _ k)
    (edgeSet_subset_boundary _ u_idx)
  have hdisj := perturbed_seg_tri_disjoint (h2 j k i₀ u_idx hdisjM) le_rfl (hd' j k)
    (hd' j (finRotate _ k)) (hd' i₀ u_idx) (hrot_u ▸ hd' i₀ v₀) (hrot_u ▸ hvstar) hind1
  have hzT' : (Polygon.mk (f' j)).edgePath ℝ k r ∈
      (Affine.Simplex.mk ![u', v', vstar] hind1).closedInterior := by
    rcases hzT with ⟨wt, hs, hm, heq⟩; rw [hΔ1.triangle_points] at heq
    have hpts : (![(Polygon.mk (f' i₀)) u_idx, (Polygon.mk (f' i₀)) (finRotate n u_idx), vstar] :
        Fin 3 → P) = ![u', v', vstar] := by ext t; fin_cases t <;> [rfl; exact hrot_u ▸ rfl; rfl]
    rw [hpts] at heq; exact ⟨wt, hs, hm, heq⟩
  exact Set.disjoint_left.mp hdisj ⟨r, hr, rfl⟩ hzT'

private lemma single_vertex_move_hΔ2 {m : ℕ} (M : PolygonalLink ℝ P m) {ε : ℝ}
    (h2 : ∀ (i₁ : Fin m) (k₁ : Fin (M.component i₁).numVertices)
       (i₂ : Fin m) (k₂ : Fin (M.component i₂).numVertices),
      Disjoint ((M.component i₁).toPolygon.edgeSet ℝ k₁) ((M.component i₂).toPolygon.edgeSet ℝ k₂) →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ (w₀ w₁ w₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        2 * ε ≤ dist ((M.component i₁).toPolygon.edgePath ℝ k₁ r)
          (Finset.affineCombination ℝ Finset.univ
            ![(M.component i₂).toPolygon k₂, (M.component i₂).toPolygon (finRotate _ k₂),
              (M.component i₂).toPolygon (finRotate _ k₂)] ![w₀, w₁, w₂]))
    (h3 : ∀ (i : Fin m) (k : Fin (M.component i).numVertices),
      let p := (M.component i).toPolygon
      let a := p (finRotate _ k); let x := p k; let b := p (finRotate _ (finRotate _ k))
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ →
        2 * ε * (α + β + γ) ≤ ‖α • (x -ᵥ a) - β • (b -ᵥ a) - γ • (b -ᵥ a)‖ ∧
        2 * ε * (α + β + γ) ≤ ‖α • (b -ᵥ a) - β • (x -ᵥ a) - γ • (x -ᵥ a)‖)
    (f' : ∀ i : Fin m, Fin (M.component i).numVertices → P)
    (hs' : ∀ i, Polygon.IsSimple ℝ (Polygon.mk (f' i)))
    (hd' : ∀ i v, dist (f' i v) ((M.component i).toPolygon v) < ε)
    (i₀ : Fin m) (v₀ : Fin (M.component i₀).numVertices) (vstar : P)
    (hvstar : dist vstar ((M.component i₀).toPolygon v₀) < ε)
    (fS : ∀ i : Fin m, Fin (M.component i).numVertices → P)
    (hfS : ∀ i v, fS i v = if (⟨i, v⟩ : Σ j, Fin (M.component j).numVertices) = ⟨i₀, v₀⟩
      then vstar else f' i v)
    (hv_not3 : vstar ∉ affineSpan ℝ
      ({f' i₀ ((finRotate _).symm v₀), f' i₀ v₀, f' i₀ (finRotate _ v₀)} : Set P)) :
    ∃ hΔ2 : (Polygon.mk (fS i₀)).IsDeltaMove ℝ v₀ (f' i₀ v₀),
      ∀ j ≠ i₀, Disjoint hΔ2.triangle.closedInterior (Polygon.boundary ℝ (Polygon.mk (fS j))) := by
  let n := (M.component i₀).numVertices; have : NeZero n := (M.component i₀).neZero
  have hge3 : 3 ≤ n := (M.component i₀).isSimple.three_le
  let u_idx : Fin n := (finRotate n).symm v₀; let w_idx : Fin n := finRotate n v₀
  have hrot_u : finRotate n u_idx = v₀ := (finRotate n).apply_symm_apply v₀
  let u' := f' i₀ u_idx; let v' := f' i₀ v₀; let w' := f' i₀ w_idx
  have hdS : ∀ i v, dist (fS i v) ((M.component i).toPolygon v) < ε := fun i v ↦ by
    rw [hfS]; split_ifs with h
    · cases h; exact hvstar
    · exact hd' i v
  have hfS_i₀ : fS i₀ = Function.update (f' i₀) v₀ vstar := by
    funext k; rw [hfS]; by_cases hk : k = v₀
    · subst hk; simp
    · rw [Function.update_of_ne hk]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (eq_of_heq (Sigma.mk.inj h).2) hk
  have huv_ne : u' ≠ v' := by
    have h := (hs' i₀).hasNondegenerateEdges u_idx; change f' i₀ u_idx ≠
      f' i₀ (finRotate n u_idx) at h
    rwa [hrot_u] at h
  have hvw_ne : v' ≠ w' := (hs' i₀).hasNondegenerateEdges v₀
  have hu_ne_v : u_idx ≠ v₀ := fun h ↦ huv_ne (by simp [u', v', h])
  have hw_ne_v : w_idx ≠ v₀ := fun h ↦ hvw_ne (by simp [v', w', h])
  have hfS_u : fS i₀ u_idx = u' := by rw [hfS_i₀, Function.update_of_ne hu_ne_v]
  have hfS_w : fS i₀ w_idx = w' := by rw [hfS_i₀, Function.update_of_ne hw_ne_v]
  have hind2 : AffineIndependent ℝ ![vstar, w', v'] := by
    have h1 := triangle_affineIndependent_of_off_line hvw_ne.symm
      fun hm ↦ hv_not3 (affineSpan_mono ℝ (by
        intro x hx; rcases hx with rfl | rfl
        · exact Set.mem_insert_of_mem u' (Set.mem_insert_of_mem v' rfl)
        · exact Set.mem_insert_of_mem u' (Set.mem_insert v' _)) hm)
    let e : Fin 3 ≃ Fin 3 :=
      ⟨![2, 0, 1], ![1, 2, 0], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩
    rw [show (![vstar, w', v'] : Fin 3 → P) = ![w', v', vstar] ∘ e by ext i; fin_cases i <;> rfl]
    exact h1.comp_embedding e.toEmbedding
  have hseg_uv_vw : affineSegment ℝ v' w' ∩ affineSegment ℝ u' v' ⊆ {v'} := fun z ⟨hz1, hz2⟩ ↦ by
    have hz1' : z ∈ (Polygon.mk (f' i₀)).edgeSet ℝ v₀ := hz1
    have hz2' : z ∈ (Polygon.mk (f' i₀)).edgeSet ℝ u_idx := by
      change z ∈ affineSegment ℝ (f' i₀ u_idx) (f' i₀ (finRotate n u_idx)); rwa [hrot_u]
    rcases (hs' i₀).eq_vertex_of_mem_edgeSet hu_ne_v.symm hz1' hz2' with ⟨hrot, _⟩ | ⟨_, heq⟩
    · exact False.elim (finRotate_ne_symm hge3 u_idx v₀ hrot_u hrot.symm)
    · exact heq
  have hΔ2 : (Polygon.mk (fS i₀)).IsDeltaMove ℝ v₀ v' := by
    have hind2' : AffineIndependent ℝ ![fS i₀ v₀, fS i₀ w_idx, v'] := by
      simpa [hfS_i₀, hfS_w] using hind2
    refine ⟨hind2', fun k hkv ↦ ?_⟩
    have htri_eq : (Affine.Simplex.mk ![fS i₀ v₀, fS i₀ w_idx, v'] hind2').closedInterior =
        (Affine.Simplex.mk ![vstar, w', v'] hind2).closedInterior := by
      ext z; constructor <;> rintro ⟨wt, hs, hm, rfl⟩ <;>
        exact ⟨wt, hs, hm, by congr 1; ext j; fin_cases j <;> simp [hfS_i₀, hfS_w]⟩
    change affineSegment ℝ (fS i₀ k) (fS i₀ (finRotate n k)) ∩
      (Affine.Simplex.mk ![fS i₀ v₀, fS i₀ w_idx, v'] hind2').closedInterior ⊆ {fS i₀ v₀,
        fS i₀ w_idx}
    rw [htri_eq, show fS i₀ v₀ = vstar by simp [hfS_i₀], hfS_w]
    by_cases hk_u : k = u_idx
    · subst hk_u; rw [hrot_u, hfS_u, show fS i₀ v₀ = vstar by simp [hfS_i₀], affineSegment_comm]
      exact (inter_adj_tri_apex_of_notMem_affineSpan hv_not3
        (fun hm ↦ huv_ne (hseg_uv_vw ⟨hm, left_mem_affineSegment ℝ u' v'⟩)) hind2).trans
        fun _ h ↦ Or.inl h
    · by_cases hk_w : k = w_idx
      · subst hk_w; rw [hfS_w]
        by_cases hwn : finRotate n w_idx = u_idx
        · rw [hwn, hfS_u]; obtain ⟨h2sw, hsw⟩ := closedInterior_swap02 hind2; rw [hsw]
          have hseg_wu : affineSegment ℝ w' u' ∩ affineSegment ℝ v' w' ⊆ {w'} := fun z ⟨h1, h2⟩ ↦ by
            have h1' : z ∈ (Polygon.mk (f' i₀)).edgeSet ℝ w_idx := by
              change z ∈ affineSegment ℝ (f' i₀ w_idx) (f' i₀ (finRotate n w_idx)); rwa [hwn]
            rcases (hs' i₀).eq_vertex_of_mem_edgeSet hw_ne_v h1' h2 with ⟨hrot, _⟩ | ⟨_, heq⟩
            · exact False.elim (finRotate_ne_symm hge3 v₀ w_idx rfl hrot.symm)
            · exact heq
          have hv_not3' : vstar ∉ affineSpan ℝ ({v', w', u'} : Set P) := by
            have hset : ({v', w', u'} : Set P) = {u', v', w'} := by
              ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rw [hset]; exact hv_not3
          exact (inter_adj_tri_of_notMem_affineSpan hv_not3' hseg_wu h2sw).trans fun _ h ↦ Or.inr h
        · obtain ⟨h2sw, hsw⟩ := closedInterior_swap01 hind2; rw [hsw]
          exact (perturbed_adj_seg_tri_inter (a := (M.component i₀).toPolygon w_idx)
            (x := (M.component i₀).toPolygon (finRotate n w_idx))
            (b := (M.component i₀).toPolygon v₀) (c := (M.component i₀).toPolygon v₀)
            (fun α β γ hα hβ hγ ↦ (h3 i₀ v₀ α β γ hα hβ hγ).2)
            le_rfl (hd' i₀ w_idx) (hdS i₀ (finRotate n w_idx)) hvstar (hd' i₀ v₀) h2sw).trans
            fun _ h ↦ Or.inr h
      · have hdisjM : Disjoint ((M.component i₀).toPolygon.edgeSet ℝ k)
            ((M.component i₀).toPolygon.edgeSet ℝ v₀) :=
          Set.disjoint_left.mpr fun _ hw1 hw2 ↦ by
            rcases (M.component i₀).isSimple.eq_vertex_of_mem_edgeSet hkv hw1 hw2 with
              ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hk_u ((finRotate n).injective (h.symm.trans hrot_u.symm));
                exact hk_w h]
        obtain ⟨h2sw, hsw⟩ := closedInterior_swap01 hind2; rw [hsw]
        rw [(perturbed_seg_tri_disjoint (seg_tri_dist_rev (h2 i₀ k i₀ v₀ hdisjM)) le_rfl (hdS i₀ k)
          (hdS i₀ (finRotate n k)) (hd' i₀ w_idx) hvstar (hd' i₀ v₀) h2sw).inter_eq]
        exact empty_subset _
  refine ⟨hΔ2, fun j hj ↦ Set.disjoint_right.mpr fun _ hzj hzT ↦ ?_⟩
  rcases Polygon.mem_boundary_iff.mp hzj with ⟨k, r, hr, rfl⟩
  have hdisjM := (M.pairwiseDisjoint_boundary hj).mono (edgeSet_subset_boundary _ k)
    (edgeSet_subset_boundary _ v₀)
  obtain ⟨h2sw, hsw⟩ := closedInterior_swap01 hind2
  have hdisj := perturbed_seg_tri_disjoint (seg_tri_dist_rev (h2 j k i₀ v₀ hdisjM)) le_rfl
    (hdS j k) (hdS j (finRotate _ k)) (hd' i₀ w_idx) hvstar (hd' i₀ v₀) h2sw
  have hzT' : (Polygon.mk (fS j)).edgePath ℝ k r ∈
      (Affine.Simplex.mk ![w', vstar, v'] h2sw).closedInterior := by
    rw [← hsw]; rcases hzT with ⟨wt, hs, hm, heq⟩; rw [hΔ2.triangle_points] at heq
    have hpts : (![(Polygon.mk (fS i₀)) v₀, (Polygon.mk (fS i₀)) (finRotate n v₀), v'] :
        Fin 3 → P) = ![vstar, w', v'] := by
      ext t; fin_cases t
      · change fS i₀ v₀ = vstar; simp [hfS_i₀]
      · exact hfS_w
      · rfl
    rw [hpts] at heq; exact ⟨wt, hs, hm, heq⟩
  exact Set.disjoint_left.mp hdisj ⟨r, hr, rfl⟩ hzT'

private lemma single_vertex_move_equiv {m : ℕ} (M : PolygonalLink ℝ P m) {ε : ℝ}
    (h2 : ∀ (i₁ : Fin m) (k₁ : Fin (M.component i₁).numVertices)
       (i₂ : Fin m) (k₂ : Fin (M.component i₂).numVertices),
      Disjoint ((M.component i₁).toPolygon.edgeSet ℝ k₁) ((M.component i₂).toPolygon.edgeSet ℝ k₂) →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ (w₀ w₁ w₂ : ℝ), 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        2 * ε ≤ dist ((M.component i₁).toPolygon.edgePath ℝ k₁ r)
          (Finset.affineCombination ℝ Finset.univ
            ![(M.component i₂).toPolygon k₂, (M.component i₂).toPolygon (finRotate _ k₂),
              (M.component i₂).toPolygon (finRotate _ k₂)] ![w₀, w₁, w₂]))
    (h3 : ∀ (i : Fin m) (k : Fin (M.component i).numVertices),
      let p := (M.component i).toPolygon
      let a := p (finRotate _ k); let x := p k; let b := p (finRotate _ (finRotate _ k))
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ →
        2 * ε * (α + β + γ) ≤ ‖α • (x -ᵥ a) - β • (b -ᵥ a) - γ • (b -ᵥ a)‖ ∧
        2 * ε * (α + β + γ) ≤ ‖α • (b -ᵥ a) - β • (x -ᵥ a) - γ • (x -ᵥ a)‖)
    (f' : ∀ i : Fin m, Fin (M.component i).numVertices → P)
    (hs' : ∀ i, Polygon.IsSimple ℝ (Polygon.mk (f' i)))
    (hdisj' : Pairwise (Function.onFun Disjoint fun i ↦ Polygon.boundary ℝ (Polygon.mk (f' i))))
    (hd' : ∀ i v, dist (f' i v) ((M.component i).toPolygon v) < ε)
    (i₀ : Fin m) (v₀ : Fin (M.component i₀).numVertices) (vstar : P)
    (hvstar : dist vstar ((M.component i₀).toPolygon v₀) < ε)
    (fS : ∀ i : Fin m, Fin (M.component i).numVertices → P)
    (hfS : ∀ i v, fS i v = if (⟨i, v⟩ : Σ j, Fin (M.component j).numVertices) = ⟨i₀, v₀⟩
      then vstar else f' i v)
    (hsS : ∀ i, Polygon.IsSimple ℝ (Polygon.mk (fS i)))
    (hdisjS : Pairwise (Function.onFun Disjoint fun i ↦ Polygon.boundary ℝ (Polygon.mk (fS i))))
    (havoid : ∀ s : Finset P,
      (∀ x ∈ s, ∃ (i : Fin m) (v : Fin (M.component i).numVertices), f' i v = x) → s.card ≤ 3 →
      vstar ∉ affineSpan ℝ (s : Set P)) :
    let M' : PolygonalLink ℝ P m :=
      ⟨fun i ↦ mkSimplePolygon (M.component i).numVertices (M.component i).neZero (f' i) (hs' i),
        hdisj'⟩
    let M_star : PolygonalLink ℝ P m :=
      ⟨fun i ↦ mkSimplePolygon (M.component i).numVertices (M.component i).neZero (fS i) (hsS i),
        hdisjS⟩
    DeltaEquiv M' M_star ∧
      (PolygonalLink.IsVertexGeneralPosition M' →
        PolygonalLink.IsVertexGeneralPosition M_star ∧ GeneralPositionDeltaEquiv M' M_star) := by
  classical
  intro M' M_star
  let n := (M.component i₀).numVertices; have : NeZero n := (M.component i₀).neZero
  let u_idx : Fin n := (finRotate n).symm v₀; let w_idx : Fin n := finRotate n v₀
  let u' := f' i₀ u_idx; let v' := f' i₀ v₀; let w' := f' i₀ w_idx
  have hfS_i₀ : fS i₀ = Function.update (f' i₀) v₀ vstar := by
    funext k; rw [hfS]; by_cases hk : k = v₀
    · subst hk; simp
    · rw [Function.update_of_ne hk]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (eq_of_heq (Sigma.mk.inj h).2) hk
  have hv_not3 : vstar ∉ affineSpan ℝ ({u', v', w'} : Set P) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using havoid {u', v', w'}
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨i₀, u_idx, rfl⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ⟨i₀, v₀, rfl⟩
          · rw [Finset.mem_singleton.mp hx]; exact ⟨i₀, w_idx, rfl⟩)
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (by simp)))))
  obtain ⟨hΔ1, hdisj1⟩ := single_vertex_move_hΔ1 M h2 h3 f' hs' hd' i₀ v₀ vstar hvstar hv_not3
  obtain ⟨hΔ2, hdisj2⟩ :=
    single_vertex_move_hΔ2 M h2 h3 f' hs' hd' i₀ v₀ vstar hvstar fS hfS hv_not3
  obtain ⟨K₁, hK₁_i₀, hK₁_other, hexp1⟩ :=
    exists_link_deltaMove_of_eq M' i₀ rfl u_idx vstar hΔ1 hdisj1
  obtain ⟨K₂, hK₂_i₀, hK₂_other, hexp2⟩ :=
    exists_link_deltaMove_of_eq M_star i₀ rfl v₀ v' hΔ2 hdisj2
  have hother_eq : ∀ j ≠ i₀, K₁.component j = K₂.component j := fun j hj ↦ by
    rw [hK₁_other j hj, hK₂_other j hj]
    exact simplePolygon_ext rfl fun k ↦
      ((hfS j k).trans (ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h) hj)).symm
  have hlink_rel : K₁ = K₂ ∨ K₁ = K₂.rotateComponent i₀ := by
    by_cases hv0 : 0 < v₀.1
    · left; ext j; by_cases hj : j = i₀
      · subst hj; rw [hK₁_i₀, hK₂_i₀]
        refine simplePolygon_ext (by simp [M', M_star, mkSimplePolygon]) fun k ↦ ?_
        have h1 := SimplePolygon.deltaMove_toPolygon (M'.component j) u_idx vstar hΔ1
        have h2 := SimplePolygon.deltaMove_toPolygon (M_star.component j) v₀ v' hΔ2
        have hpoly := polygon_insertVertex_eq_of_pos (f' j) v₀ hv0 vstar
        rw [← hfS_i₀] at hpoly
        exact (congrFun (congrArg Polygon.vertices h1) k).trans
          ((congrFun (congrArg Polygon.vertices hpoly) k).trans
          (congrFun (congrArg Polygon.vertices h2) k).symm)
      · exact hother_eq j hj
    · right; have hv0_eq : v₀ = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      ext j; by_cases hj : j = i₀
      · subst hj; rw [PolygonalLink.component_rotateComponent_self, hK₁_i₀, hK₂_i₀]
        refine simplePolygon_ext (by simp [M', M_star, mkSimplePolygon]) fun k ↦ ?_
        have h1 := SimplePolygon.deltaMove_toPolygon (M'.component j) u_idx vstar hΔ1
        have h2 := (SimplePolygon.rotate_toPolygon _).trans
          (congrArg Polygon.rotate
            (SimplePolygon.deltaMove_toPolygon (M_star.component j) v₀ v' hΔ2))
        have hpoly := (polygon_insertVertex_rotate_zero (f' j) vstar).symm
        rw [← hv0_eq, ← hfS_i₀] at hpoly
        exact (congrFun (congrArg Polygon.vertices h1) k).trans
          ((congrFun (congrArg Polygon.vertices hpoly) k).trans
          (congrFun (congrArg Polygon.vertices h2) k).symm)
      · rw [PolygonalLink.component_rotateComponent_of_ne K₂ hj]; exact hother_eq j hj
  have hde : DeltaEquiv M' M_star := by
    rcases hlink_rel with rfl | hrot
    · exact (DeltaEquiv.of_isDeltaExpansion hexp1).trans (DeltaEquiv.of_isDeltaContraction hexp2)
    · rw [hrot] at hexp1
      exact (DeltaEquiv.of_isDeltaExpansion hexp1).trans
        ((DeltaEquiv.rotateComponent K₂ i₀).symm.trans (DeltaEquiv.of_isDeltaContraction hexp2))
  refine ⟨hde, fun hM' ↦ ?_⟩
  have havoid_range : ∀ {r : ℕ} (hr : r ≤ 3) (h : Fin r →
    Σ i : Fin m, Fin (M.component i).numVertices),
      vstar ∉ affineSpan ℝ (Set.range fun j ↦ f' (h j).1 (h j).2) := fun hr h ↦ by
    let s : Finset P := Finset.univ.image fun j ↦ f' (h j).1 (h j).2
    have hsr : (s : Set P) = Set.range fun j ↦ f' (h j).1 (h j).2 := by ext x; simp [s]
    rw [← hsr]
    exact havoid s (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact ⟨(h j).1,
      (h j).2, rfl⟩)
      (Finset.card_image_le.trans (by simpa using hr))
  have hgp1 : IsGeneralPositionDeltaExpansion M' K₁ :=
    ⟨hM', i₀, u_idx, vstar, hΔ1, fun f hf ↦
      affineIndependent_cons_of_notMem_affineSpan (hM'.affineIndependent_three f hf)
        (havoid_range le_rfl f), hdisj1, hK₁_i₀, hK₁_other⟩
  have hMS : PolygonalLink.IsVertexGeneralPosition M_star := fun g hg ↦ by
    have hval : (fun k : Fin 4 ↦ (M_star.component (g k).1).toPolygon (g k).2) =
        fun k ↦ if g k = ⟨i₀, v₀⟩ then vstar else f' (g k).1 (g k).2 := by
      ext k; exact hfS (g k).1 (g k).2
    rw [hval]
    exact affineIndependent_of_avoid_one
      (f := fun x : Σ i : Fin m, Fin (M.component i).numVertices ↦ f' x.1 x.2) hg
      (fun r h hr hh _ _ ↦ hM'.affineIndependent_le_four hr h hh)
      (fun r h hr _ _ _ ↦ havoid_range (by omega) h)
  have hgp2 : IsGeneralPositionDeltaExpansion M_star K₂ := by
    refine ⟨hMS, i₀, v₀, v', hΔ2, fun f hf ↦ ?_, hdisj2, hK₂_i₀, hK₂_other⟩
    let Slot := Σ i : Fin m, Fin (M.component i).numVertices
    let g4 : Fin 4 → Option Slot := Fin.cons none (fun k ↦ some (f k))
    have hg4 : Function.Injective g4 := fun a b hab ↦ by
      refine Fin.cases (fun hab ↦ ?_) (fun a' hab ↦ ?_) a hab <;>
        refine Fin.cases (fun hab ↦ ?_) (fun b' hab ↦ ?_) b hab
      · rfl
      · simp [g4] at hab
      · simp [g4] at hab
      · simp only [g4, Fin.cons_succ] at hab
        exact congrArg Fin.succ (hf (Option.some.inj hab))
    let toP : Option Slot → P := fun o ↦ match o with | none => v' | some x => f' x.1 x.2
    have hval : (Fin.cons v' fun k ↦ (M_star.component (f k).1).toPolygon (f k).2) =
        fun k ↦ if g4 k = some ⟨i₀, v₀⟩ then vstar else toP (g4 k) := by
      ext k; refine Fin.cases (by simp [g4, toP]) (fun r ↦ ?_) k
      simp only [Fin.cons_succ, g4, toP, M_star, mkSimplePolygon]
      rcases f r with ⟨fi, fk⟩; rw [hfS fi fk]
      split_ifs with ha hb hc
      · rfl
      · exact absurd (congrArg some ha) hb
      · exact absurd (Option.some.inj hc) ha
      · rfl
    rw [hval]
    let toS : Option Slot → Slot := fun o ↦ match o with | none => ⟨i₀, v₀⟩ | some x => x
    have htoS_inj : ∀ {r : ℕ} (h : Fin r → Option Slot), Function.Injective h →
        (∀ j, h j ≠ some ⟨i₀, v₀⟩) → Function.Injective (toS ∘ h) := fun h hh hne a b e ↦ by
      apply hh; rcases ha : h a with _ | xa <;> rcases hb : h b with _ | xb
      · rfl
      · rw [Function.comp_apply, Function.comp_apply, ha, hb] at e; dsimp only [toS] at e
        exact False.elim (hne b (by rw [hb, ← e]))
      · rw [Function.comp_apply, Function.comp_apply, ha, hb] at e; dsimp only [toS] at e
        exact False.elim (hne a (by rw [ha, e]))
      · rw [Function.comp_apply, Function.comp_apply, ha, hb] at e; dsimp only [toS] at e
        exact congrArg some e
    exact affineIndependent_of_avoid_one hg4
      (fun r h hr hh _ hne ↦ by
        have hcomp : toP ∘ h = fun j ↦ f' (toS (h j)).1 (toS (h j)).2 := by
          ext j; dsimp only [Function.comp_apply]; cases h j <;> rfl
        rw [hcomp]; exact hM'.affineIndependent_le_four hr (toS ∘ h) (htoS_inj h hh hne))
      (fun r h hr _ _ _ ↦ by
        have hcomp : toP ∘ h = fun j ↦ f' (toS (h j)).1 (toS (h j)).2 := by
          ext j; dsimp only [Function.comp_apply]; cases h j <;> rfl
        rw [hcomp]; exact havoid_range (by omega) (toS ∘ h))
  refine ⟨hMS, ?_⟩
  rcases hlink_rel with rfl | hrot
  · exact (GeneralPositionDeltaEquiv.of_isGeneralPositionDeltaExpansion hgp1).trans
      (GeneralPositionDeltaEquiv.of_isGeneralPositionDeltaContraction hgp2)
  · rw [hrot] at hgp1
    exact (GeneralPositionDeltaEquiv.of_isGeneralPositionDeltaExpansion hgp1).trans
      ((GeneralPositionDeltaEquiv.rotateComponent hgp2.isVertexGeneralPosition_right i₀).symm.trans
        (GeneralPositionDeltaEquiv.of_isGeneralPositionDeltaContraction hgp2))

/-- Uniform vertex-ball stability in `3`-dimensional real normed affine space. -/
theorem exists_vertexBall_stability_deltaEquiv {m : ℕ}
    (hV : Module.finrank ℝ V = 3) (M : PolygonalLink ℝ P m) :
    ∃ ε > 0,
      (∀ (pts : ∀ i : Fin m, Fin (M.component i).numVertices → P),
        (∀ i v, dist (pts i v) ((M.component i).toPolygon v) < ε) →
        (∀ i, Polygon.IsSimple ℝ (Polygon.mk (pts i))) ∧
        Pairwise (Function.onFun Disjoint fun i ↦ Polygon.boundary ℝ (Polygon.mk (pts i)))) ∧
      (∀ (M' M'' : PolygonalLink ℝ P m)
        (hn' : ∀ i, (M'.component i).numVertices = (M.component i).numVertices)
        (hn'' : ∀ i, (M''.component i).numVertices = (M.component i).numVertices),
        (∀ i v, dist ((M'.component i).toPolygon (Fin.cast (hn' i).symm v))
          ((M.component i).toPolygon v) < ε) →
        (∀ i v, dist ((M''.component i).toPolygon (Fin.cast (hn'' i).symm v))
          ((M.component i).toPolygon v) < ε) →
        (∃ (i₀ : Fin m) (v₀ : Fin (M.component i₀).numVertices),
          ∀ i v, (⟨i, v⟩ : Σ i : Fin m, Fin (M.component i).numVertices) ≠ ⟨i₀, v₀⟩ →
            (M'.component i).toPolygon (Fin.cast (hn' i).symm v) =
              (M''.component i).toPolygon (Fin.cast (hn'' i).symm v)) →
        DeltaEquiv M' M'' ∧
          (PolygonalLink.IsVertexGeneralPosition M' →
            PolygonalLink.IsVertexGeneralPosition M'' →
            GeneralPositionDeltaEquiv M' M'')) := by
  classical
  obtain ⟨ε, hε, h1, h2, h3⟩ := exists_stability_radius M
  refine ⟨ε, hε, fun pts hpts ↦ perturbed_isSimple_and_disjoint M h1 h2 h3 pts hpts,
    fun M' M'' hn' hn'' hd' hd'' ⟨i₀, v₀, hdiff⟩ ↦ ?_⟩
  have : Nonempty P := ⟨(M.component i₀).toPolygon v₀⟩
  obtain ⟨f', hs', hdisj', rfl, hf'⟩ := polygonalLink_eq_mk_of_numVertices hn'
  obtain ⟨f'', hs'', hdisj'', rfl, hf''⟩ := polygonalLink_eq_mk_of_numVertices hn''
  let Slot := Σ i : Fin m, Fin (M.component i).numVertices
  let allPts : Finset P := (Finset.univ.image fun x : Slot ↦ f' x.1 x.2) ∪
    (Finset.univ.image fun x : Slot ↦ f'' x.1 x.2)
  obtain ⟨vstar, hv_ball, hv_avoid⟩ :=
    exists_planes_avoiding_point hV allPts ((M.component i₀).toPolygon v₀) hε
  let fS : ∀ i : Fin m, Fin (M.component i).numVertices → P :=
    fun i v ↦ if (⟨i, v⟩ : Slot) = ⟨i₀, v₀⟩ then vstar else f' i v
  have hfS_dist : ∀ i v, dist (fS i v) ((M.component i).toPolygon v) < ε := fun i v ↦ by
    dsimp only [fS]; split_ifs with h
    · cases h; exact Metric.mem_ball.mp hv_ball
    · rw [hf']; exact hd' i v
  obtain ⟨hsS, hdisjS⟩ := perturbed_isSimple_and_disjoint M h1 h2 h3 fS hfS_dist
  have h1S := single_vertex_move_equiv M h2 h3 f' hs' hdisj' (fun i v ↦ by rw [hf']; exact hd' i v)
    i₀ v₀ vstar (Metric.mem_ball.mp hv_ball) fS (fun _ _ ↦ rfl) hsS hdisjS
    (fun s hs hc ↦ hv_avoid s (fun x hx ↦ by
      rcases hs x hx with ⟨i, v, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i, v⟩, Finset.mem_univ _, rfl⟩)) hc)
  have h2S := single_vertex_move_equiv M h2 h3 f'' hs'' hdisj''
    (fun i v ↦ by rw [hf'']; exact hd'' i v)
    i₀ v₀ vstar (Metric.mem_ball.mp hv_ball) fS
    (fun i v ↦ by
      dsimp only [fS]; split_ifs with h
      · rfl
      · rw [hf', hf'', hdiff i v h])
    hsS hdisjS
    (fun s hs hc ↦ hv_avoid s (fun x hx ↦ by
      rcases hs x hx with ⟨i, v, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, v⟩, Finset.mem_univ _, rfl⟩)) hc)
  exact ⟨h1S.1.trans h2S.1.symm, fun hM' hM'' ↦ (h1S.2 hM').2.trans (h2S.2 hM'').2.symm⟩

end NormedGeneralPosition

end PaperLib.KnotTheory
