/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Reidemeister.PolygonalSubdivision
public import PaperLib.KnotTheory.Reidemeister.PolygonalStability

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Polygon.DeltaMove

/-!
# General-Position Approximation and Chain Factorization for Polygonal Links

General-position approximation and factorization of arbitrary `Δ`-move chains between
general-position polygonal links in `3`-dimensional real normed affine space, building on
oriented `Δ`-equivalence (`PolygonalSubdivision`) and uniform vertex-ball stability
(`PolygonalStability`).

## Main results

* `PaperLib.KnotTheory.exists_deltaEquiv_isVertexGeneralPosition`: every polygonal link in
  `3`-dimensional real normed affine space is `Δ`-equivalent, via an arbitrarily small vertex
  perturbation, to a polygonal link in vertex general position.
* `PaperLib.KnotTheory.generalPositionDeltaEquiv_iff_deltaEquiv`: between general-position
  polygonal links in `3`-dimensional real normed affine space, general-position `Δ`-equivalence
  coincides with component-preserving `Δ`-equivalence.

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

section NormedGeneralPosition

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private lemma exists_gp_target_in_ball {m : ℕ} [Nonempty P] (hV : Module.finrank ℝ V = 3)
    (M : PolygonalLink ℝ P m) {r : ℝ} (hr : 0 < r) (extra : Finset P) :
    ∃ pts : (Σ i : Fin m, Fin (M.component i).numVertices) → P,
      (∀ x, dist (pts x) ((M.component x.1).toPolygon x.2) < r) ∧
      ∀ (base : (Σ i : Fin m, Fin (M.component i).numVertices) → P)
        (T : Finset (Σ i : Fin m, Fin (M.component i).numVertices)) {k}, k ≤ 4 →
        ∀ g : Fin k → (Σ i : Fin m, Fin (M.component i).numVertices), Function.Injective g →
          (∀ j, g j ∉ T → base (g j) ∈ extra) →
          (∀ {q}, q ≤ k → ∀ h : Fin q → (Σ i : Fin m, Fin (M.component i).numVertices),
            Function.Injective h → (∀ j, h j ∈ Set.range g) → (∀ j, h j ∉ T) →
            AffineIndependent ℝ (base ∘ h)) →
          AffineIndependent ℝ fun j ↦ if g j ∈ T then pts (g j) else base (g j) := by
  classical
  let Slot := Σ i : Fin m, Fin (M.component i).numVertices
  have hind : ∀ S : Finset Slot, ∃ pts : Slot → P,
      (∀ x ∈ S, dist (pts x) ((M.component x.1).toPolygon x.2) < r) ∧
      ∀ (base : Slot → P) (T : Finset Slot), T ⊆ S → ∀ {k}, k ≤ 4 →
        ∀ g : Fin k → Slot, Function.Injective g →
          (∀ j, g j ∉ T → base (g j) ∈ extra) →
          (∀ {q}, q ≤ k → ∀ h : Fin q → Slot, Function.Injective h →
            (∀ j, h j ∈ Set.range g) → (∀ j, h j ∉ T) → AffineIndependent ℝ (base ∘ h)) →
          AffineIndependent ℝ fun j ↦ if g j ∈ T then pts (g j) else base (g j) := by
    intro S; induction S using Finset.induction with
    | empty =>
      refine ⟨fun x ↦ (M.component x.1).toPolygon x.2,
        fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun base T hT {k} _ g hg _ hbase ↦ ?_⟩
      have : T = ∅ := Finset.subset_empty.mp hT; subst this
      simpa [Function.comp_def] using
        hbase le_rfl g hg (fun j ↦ ⟨j, rfl⟩) fun _ ↦ Finset.notMem_empty _
    | @insert v₀ S hv₀ ih =>
      obtain ⟨pts, hdist, hgpS⟩ := ih
      obtain ⟨pstar, hp_ball, hp_avoid⟩ :=
        exists_planes_avoiding_point hV (S.image pts ∪ extra) ((M.component v₀.1).toPolygon v₀.2) hr
      let pts' : Slot → P := Function.update pts v₀ pstar
      refine ⟨pts', fun x hx ↦ ?_, fun base T hT {k} hk g hg hmem hbase ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxS
        · simp [pts', Metric.mem_ball.mp hp_ball]
        · rw [show pts' x = pts x from Function.update_of_ne (fun h ↦ hv₀ (by rwa [h] at hxS)) ..]
          exact hdist x hxS
      · let T' := T.erase v₀
        have hT' : T' ⊆ S := fun x hx ↦
          (Finset.mem_insert.mp (hT (Finset.mem_of_mem_erase hx))).resolve_left
            (Finset.ne_of_mem_erase hx)
        have hsame : ∀ x ∈ T', pts' x = pts x := fun x hx ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hx) ..
        let f' : Slot → P := fun x ↦ if x ∈ T' then pts x else base x
        by_cases hvT : v₀ ∈ T
        · have hval : (fun j : Fin k ↦ if g j ∈ T then pts' (g j) else base (g j)) =
              fun j ↦ if g j = v₀ then pstar else f' (g j) := by
            ext j; by_cases hgv : g j = v₀
            · rw [hgv]; simp [hvT, pts']
            · have hiff : g j ∈ T ↔ g j ∈ T' := (Finset.mem_erase.trans (and_iff_right hgv)).symm
              dsimp only [f']; by_cases hgt : g j ∈ T' <;> simp [hgv, hiff, hgt, hsame]
          rw [hval]
          refine affineIndependent_of_avoid_one hg
            (fun r h hr hh hrng hne ↦ hgpS base T' hT' (hr.trans hk) h hh
              (fun j hj ↦ by
                rcases hrng j with ⟨i, hi⟩
                rw [← hi]; exact hmem i fun hm ↦ hj (Finset.mem_erase.mpr ⟨hne j, hi.symm ▸ hm⟩))
              (fun {q} hq e he herng henot ↦ hbase (hq.trans hr) e he
                (fun j ↦ by rcases herng j with ⟨i, hi⟩; rw [← hi]; exact hrng i)
                (fun j hm ↦ by
                  rcases herng j with ⟨i, hi⟩
                  exact henot j (Finset.mem_erase.mpr ⟨by rw [← hi]; exact hne i, hm⟩))))
            (fun r h hr _ hrng hne ↦ by
              let s : Finset P := Finset.univ.image (f' ∘ h)
              have hsr : (s : Set P) = Set.range (f' ∘ h) := by ext x; simp [s]
              rw [← hsr]
              exact hp_avoid s (fun x hx ↦ by
                rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; dsimp only [Function.comp_apply, f']
                split_ifs with hgt
                · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h j, hT' hgt, rfl⟩)
                · rcases hrng j with ⟨i, hi⟩
                  exact Finset.mem_union_right _
                    (hi ▸ hmem i fun hm ↦ hgt (Finset.mem_erase.mpr ⟨hne j, hi.symm ▸ hm⟩)))
                (Finset.card_image_le.trans (by simp; omega)))
        · have hTeq : T = T' := (Finset.erase_eq_of_notMem hvT).symm
          have hval : (fun j : Fin k ↦ if g j ∈ T then pts' (g j) else base (g j)) =
              fun j ↦ if g j ∈ T' then pts (g j) else base (g j) := by
            ext j; rw [hTeq]; by_cases hgt : g j ∈ T' <;> simp [hgt, hsame]
          rw [hval]; exact hgpS base T' hT' hk g hg (hTeq ▸ hmem) (hTeq ▸ hbase)
  obtain ⟨pts, hd, hgp⟩ := hind Finset.univ
  exact ⟨pts, fun x ↦ hd x (Finset.mem_univ _), fun b T {k} hk g hg hm hbi ↦
    hgp b T (Finset.subset_univ _) hk g hg hm hbi⟩

/-- Every polygonal link in `3`-dimensional real normed affine space is `Δ`-equivalent, via an
arbitrarily small vertex perturbation, to a polygonal link in vertex general position. -/
theorem exists_deltaEquiv_isVertexGeneralPosition {m : ℕ}
    (hV : Module.finrank ℝ V = 3) (K : PolygonalLink ℝ P m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K' : PolygonalLink ℝ P m)
      (hn : ∀ i, (K'.component i).numVertices = (K.component i).numVertices),
      (∀ i v, dist ((K'.component i).toPolygon (Fin.cast (hn i).symm v))
        ((K.component i).toPolygon v) < δ) ∧
      PolygonalLink.IsVertexGeneralPosition K' ∧ DeltaEquiv K K' := by
  classical
  by_cases hm : m = 0
  · subst hm; exact ⟨K, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun f _ ↦ Fin.elim0 (f 0).1,
      DeltaEquiv.refl K⟩
  · have : Nonempty P := ⟨(K.component ⟨0, Nat.pos_of_ne_zero hm⟩).toPolygon
      ⟨0, Nat.pos_of_ne_zero (K.component ⟨0, Nat.pos_of_ne_zero hm⟩).neZero.out⟩⟩
    obtain ⟨ε, hε, hvalid, hstab⟩ := exists_vertexBall_stability_deltaEquiv hV K
    let r := min ε δ; have hr : 0 < r := lt_min hε hδ
    let Slot := Σ i : Fin m, Fin (K.component i).numVertices
    obtain ⟨pts, hdist, hgp⟩ := exists_gp_target_in_ball hV K hr ∅
    let mkL : Finset Slot → PolygonalLink ℝ P m := fun U ↦
      let f : ∀ i, Fin (K.component i).numVertices → P :=
        fun i v ↦ if (⟨i, v⟩ : Slot) ∈ U then pts ⟨i, v⟩ else (K.component i).toPolygon v
      have hfd : ∀ i v, dist (f i v) ((K.component i).toPolygon v) < ε := fun i v ↦ by
        dsimp only [f]; split_ifs
        · exact lt_of_lt_of_le (hdist _) (min_le_left _ _)
        · simpa using hε
      ⟨fun i ↦ mkSimplePolygon (K.component i).numVertices (K.component i).neZero (f i)
        ((hvalid f hfd).1 i), (hvalid f hfd).2⟩
    have hwalk : ∀ U : Finset Slot, DeltaEquiv K (mkL U) := fun U ↦ by
      induction U using Finset.induction with
      | empty =>
        have : K = mkL ∅ := by
          ext i; exact simplePolygon_ext rfl fun j ↦ by simp [mkL, mkSimplePolygon]
        rw [← this]
      | @insert v₀ U _ ih =>
        refine ih.trans (hstab (mkL U) (mkL (insert v₀ U)) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun i v ↦ by dsimp [mkL, mkSimplePolygon]; split_ifs
                        · exact lt_of_lt_of_le (hdist _) (min_le_left _ _)
                        · simpa using hε)
          (fun i v ↦ by dsimp [mkL, mkSimplePolygon]; split_ifs
                        · exact lt_of_lt_of_le (hdist _) (min_le_left _ _)
                        · simpa using hε)
          ⟨v₀.1, v₀.2, fun i v hne ↦ by
            have hne' : (⟨i, v⟩ : Slot) ≠ v₀ := by rwa [Sigma.eta] at hne
            simp [mkL, mkSimplePolygon, hne']⟩).1
    refine ⟨mkL Finset.univ, fun _ ↦ rfl,
      fun i v ↦ by
        simpa [mkL, mkSimplePolygon] using lt_of_lt_of_le (hdist ⟨i, v⟩) (min_le_right _ _),
      fun g hg ↦ by
        have h1 := hgp pts Finset.univ le_rfl g hg (fun _ h ↦ False.elim (h (Finset.mem_univ _)))
          (fun {q} _ h _ _ hnot ↦ by cases q with
            | zero => exact affineIndependent_of_subsingleton ℝ _
            | succ _ => exact False.elim (hnot 0 (Finset.mem_univ _)))
        have h1' : AffineIndependent ℝ (fun j : Fin 4 ↦ pts (g j)) := by simpa using h1
        have hval : (fun j : Fin 4 ↦ ((mkL Finset.univ).component (g j).1).toPolygon (g j).2) =
            fun j ↦ pts (g j) := by
          ext j; rcases hgj : g j with ⟨gi, gk⟩; simp [mkL, mkSimplePolygon]
        rw [hval]; exact h1',
      hwalk Finset.univ⟩

private lemma generalPositionDeltaEquiv_of_vertexBall {m : ℕ} (hV : Module.finrank ℝ V = 3)
    (M : PolygonalLink ℝ P m) {ε : ℝ} (hε : 0 < ε)
    (hvalid : ∀ (pts : ∀ i : Fin m, Fin (M.component i).numVertices → P),
      (∀ i v, dist (pts i v) ((M.component i).toPolygon v) < ε) →
      (∀ i, Polygon.IsSimple ℝ (Polygon.mk (pts i))) ∧
      Pairwise (Function.onFun Disjoint fun i ↦ Polygon.boundary ℝ (Polygon.mk (pts i))))
    (hstab : ∀ (M' M'' : PolygonalLink ℝ P m)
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
          GeneralPositionDeltaEquiv M' M''))
    {K₁ K₂ : PolygonalLink ℝ P m}
    (hn₁ : ∀ i, (K₁.component i).numVertices = (M.component i).numVertices)
    (hn₂ : ∀ i, (K₂.component i).numVertices = (M.component i).numVertices)
    (hd₁ : ∀ i v, dist ((K₁.component i).toPolygon (Fin.cast (hn₁ i).symm v))
      ((M.component i).toPolygon v) < ε)
    (hd₂ : ∀ i v, dist ((K₂.component i).toPolygon (Fin.cast (hn₂ i).symm v))
      ((M.component i).toPolygon v) < ε)
    (hgp₁ : PolygonalLink.IsVertexGeneralPosition K₁)
    (hgp₂ : PolygonalLink.IsVertexGeneralPosition K₂) :
    GeneralPositionDeltaEquiv K₁ K₂ := by
  classical
  by_cases hm : m = 0
  · subst hm; have : K₁ = K₂ := by ext i; exact Fin.elim0 i
    subst this; exact GeneralPositionDeltaEquiv.refl _
  · have : Nonempty P := ⟨(M.component ⟨0, Nat.pos_of_ne_zero hm⟩).toPolygon
      ⟨0, Nat.pos_of_ne_zero (M.component ⟨0, Nat.pos_of_ne_zero hm⟩).neZero.out⟩⟩
    obtain ⟨f₁, hs₁, hdisj₁, rfl, hf₁⟩ := polygonalLink_eq_mk_of_numVertices hn₁
    obtain ⟨f₂, hs₂, hdisj₂, rfl, hf₂⟩ := polygonalLink_eq_mk_of_numVertices hn₂
    let Slot := Σ i : Fin m, Fin (M.component i).numVertices
    let extra : Finset P := (Finset.univ.image fun x : Slot ↦ f₁ x.1 x.2) ∪
      (Finset.univ.image fun x : Slot ↦ f₂ x.1 x.2)
    obtain ⟨pts, hdist, hgp⟩ := exists_gp_target_in_ball hV M hε extra
    let Ltarget : PolygonalLink ℝ P m :=
      ⟨fun i ↦ mkSimplePolygon (M.component i).numVertices (M.component i).neZero
        (fun v ↦ pts ⟨i, v⟩) ((hvalid (fun i v ↦ pts ⟨i, v⟩) (fun i v ↦ hdist ⟨i, v⟩)).1 i),
        (hvalid (fun i v ↦ pts ⟨i, v⟩) (fun i v ↦ hdist ⟨i, v⟩)).2⟩
    have hwalk : ∀ (f : ∀ i : Fin m, Fin (M.component i).numVertices → P)
        (hs : ∀ i, Polygon.IsSimple ℝ (Polygon.mk (f i)))
        (hdj : Pairwise (Function.onFun Disjoint fun i ↦ Polygon.boundary ℝ (Polygon.mk (f i))))
        (hfd : ∀ i v, dist (f i v) ((M.component i).toPolygon v) < ε)
        (hmem : ∀ x : Slot, f x.1 x.2 ∈ extra)
        (hgpB : PolygonalLink.IsVertexGeneralPosition
          ⟨fun i ↦ mkSimplePolygon (M.component i).numVertices (M.component i).neZero (f i) (hs i),
            hdj⟩),
        GeneralPositionDeltaEquiv
          ⟨fun i ↦ mkSimplePolygon (M.component i).numVertices (M.component i).neZero (f i) (hs i),
            hdj⟩ Ltarget := by
      intro f hs hdj hfd hmem hgpB
      let mkL : Finset Slot → PolygonalLink ℝ P m := fun U ↦
        let g : ∀ i, Fin (M.component i).numVertices → P :=
          fun i v ↦ if (⟨i, v⟩ : Slot) ∈ U then pts ⟨i, v⟩ else f i v
        have hgd : ∀ i v, dist (g i v) ((M.component i).toPolygon v) < ε := fun i v ↦ by
          dsimp only [g]; split_ifs
          · exact hdist _
          · exact hfd i v
        ⟨fun i ↦ mkSimplePolygon (M.component i).numVertices (M.component i).neZero (g i)
          ((hvalid g hgd).1 i), (hvalid g hgd).2⟩
      have hmkGP : ∀ U : Finset Slot, PolygonalLink.IsVertexGeneralPosition (mkL U) :=
        fun U g hg ↦ hgp (fun x ↦ f x.1 x.2) U le_rfl g hg (fun j _ ↦ hmem (g j))
          (fun hq h hh _ _ ↦ hgpB.affineIndependent_le_four hq h hh)
      have hind : ∀ U : Finset Slot, GeneralPositionDeltaEquiv (mkL ∅) (mkL U) := fun U ↦ by
        induction U using Finset.induction with
        | empty => exact GeneralPositionDeltaEquiv.refl _
        | @insert v₀ U _ ih =>
          refine ih.trans ((hstab (mkL U) (mkL (insert v₀ U)) (fun _ ↦ rfl) (fun _ ↦ rfl)
            (fun i v ↦ by dsimp [mkL, mkSimplePolygon]; split_ifs
                          · exact hdist _
                          · exact hfd i v)
            (fun i v ↦ by dsimp [mkL, mkSimplePolygon]; split_ifs
                          · exact hdist _
                          · exact hfd i v)
            ⟨v₀.1, v₀.2, fun i v hne ↦ by
              have hne' : (⟨i, v⟩ : Slot) ≠ v₀ := by rwa [Sigma.eta] at hne
              simp [mkL, mkSimplePolygon, hne']⟩).2 (hmkGP U) (hmkGP (insert v₀ U)))
      have h0 : mkL ∅ = ⟨fun i ↦ mkSimplePolygon (M.component i).numVertices (M.component i).neZero
          (f i) (hs i), hdj⟩ := by
        ext i; exact simplePolygon_ext rfl fun j ↦ by
          change (if (⟨i, j⟩ : Slot) ∈ (∅ : Finset Slot) then pts ⟨i, j⟩ else f i j) = f i j
          simp
      have h1 : mkL Finset.univ = Ltarget := by
        ext i; exact simplePolygon_ext rfl fun j ↦ by
          change (if (⟨i, j⟩ : Slot) ∈ (Finset.univ : Finset Slot) then pts ⟨i, j⟩ else f i j) =
            pts ⟨i, j⟩
          simp
      rw [← h0, ← h1]; exact hind Finset.univ
    exact (hwalk f₁ hs₁ hdisj₁ (fun i v ↦ by rw [hf₁]; exact hd₁ i v)
        (fun x ↦ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _,
          rfl⟩)) hgp₁).trans
      (hwalk f₂ hs₂ hdisj₂ (fun i v ↦ by rw [hf₂]; exact hd₂ i v)
        (fun x ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _,
          rfl⟩)) hgp₂).symm

private lemma cone_sep_of_deltaMove_adj {n : ℕ} {poly : Polygon P n} (hp : poly.IsSimple ℝ)
    {idx k : Fin n} {p₀ : P} (hΔ : poly.IsDeltaMove ℝ idx p₀) (hki : k ≠ idx) :
    let a := poly idx; let b := poly (finRotate n idx)
    (finRotate n k = idx → ∃ η > 0, ∀ s u v : ℝ, 0 ≤ s → 0 ≤ u → 0 ≤ v →
      η * (s + u + v) ≤ ‖s • (poly k -ᵥ a) - u • (b -ᵥ a) - v • (p₀ -ᵥ a)‖) ∧
    (k = finRotate n idx → ∃ η > 0, ∀ s u v : ℝ, 0 ≤ s → 0 ≤ u → 0 ≤ v →
      η * (s + u + v) ≤ ‖s • (poly (finRotate n k) -ᵥ b) - u • (a -ᵥ b) - v • (p₀ -ᵥ b)‖) := by
  have hge3 : 3 ≤ n := by
    have : NeZero n := ⟨fun h ↦ by subst h; exact Fin.elim0 idx⟩; exact hp.three_le
  let a := poly idx; let b := poly (finRotate n idx)
  have hcore : ∀ {p q r x : P} (hind : AffineIndependent ℝ ![p, q, r]) (hx : x ≠ p)
      (hsub : affineSegment ℝ p x ∩ (Affine.Simplex.mk ![p, q, r] hind).closedInterior ⊆ {p}),
      ∃ η > 0, ∀ s u v : ℝ, 0 ≤ s → 0 ≤ u → 0 ≤ v →
        η * (s + u + v) ≤ ‖s • (x -ᵥ p) - u • (q -ᵥ p) - v • (r -ᵥ p)‖ := by
    intro p q r x hind hx hsub
    refine exists_cone_sep fun s u v hs hu hv hsum heq ↦ ?_
    by_cases hs0 : s = 0
    · rw [hs0, zero_smul] at heq
      have hsum' : ∑ t : Fin 3, (![-(u + v), u, v] : Fin 3 → ℝ) t = 0 := by
        simp [Fin.sum_univ_three]
      have hwv : Finset.univ.weightedVSub ![p, q, r] ![-(u + v), u, v] = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum' p,
          Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]; simpa using heq.symm
      have hu0 : u = 0 := hind Finset.univ _ hsum' hwv 1 (Finset.mem_univ _)
      have hv0 : v = 0 := hind Finset.univ _ hsum' hwv 2 (Finset.mem_univ _); linarith
    · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      by_cases huv0 : u + v = 0
      · have : u = 0 ∧ v = 0 := ⟨by linarith, by linarith⟩
        rw [this.1, this.2, zero_smul, zero_smul, add_zero] at heq
        exact hx (vsub_eq_zero_iff_eq.mp ((smul_eq_zero.mp heq).resolve_left hs0))
      · let M := max s (u + v); have hM : 0 < M := lt_of_lt_of_le hsp (le_max_left _ _)
        have hmem_seg : (s / M) • (x -ᵥ p) +ᵥ p ∈ affineSegment ℝ p x :=
          ⟨s / M, ⟨by positivity, (div_le_one hM).mpr (le_max_left _ _)⟩,
            by rw [AffineMap.lineMap_apply]⟩
        have hmem_tri : (s / M) • (x -ᵥ p) +ᵥ p ∈
            (Affine.Simplex.mk ![p, q, r] hind).closedInterior := by
          refine ⟨![1 - (u + v) / M, u / M, v / M],
            by simp [Fin.sum_univ_three]; field_simp [ne_of_gt hM]; ring, fun t ↦ ?_,
            eq_of_vsub_eq_zero ?_⟩
          · fin_cases t
            · exact ⟨by dsimp; rw [sub_nonneg]; exact (div_le_one hM).mpr (le_max_right _ _),
                by dsimp; linarith [div_nonneg (show 0 ≤ u + v by linarith) (le_of_lt hM)]⟩
            · exact ⟨div_nonneg hu (le_of_lt hM),
                (div_le_one hM).mpr (le_trans (by linarith) (le_max_right _ _))⟩
            · exact ⟨div_nonneg hv (le_of_lt hM),
                (div_le_one hM).mpr (le_trans (by linarith) (le_max_right _ _))⟩
          · rw [← vsub_sub_vsub_cancel_right _ _ p, affineCombination_fin3_vsub p q r p
              (by simp [Fin.sum_univ_three]; field_simp [ne_of_gt hM]; ring), vadd_vsub]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons, vsub_self, smul_zero, zero_add]
            rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul,
              ← smul_add, ← heq, sub_self]
        have h0 : (s / M) • (x -ᵥ p) = 0 := by
          simpa using congrArg (· -ᵥ p) (hsub ⟨hmem_seg, hmem_tri⟩)
        exact hx (vsub_eq_zero_iff_eq.mp ((smul_eq_zero.mp h0).resolve_left (by positivity)))
  refine ⟨fun hL ↦ hcore hΔ.affineIndependent (by simpa [a, hL] using hp.hasNondegenerateEdges k)
    fun z ⟨hz1, hz2⟩ ↦ ?_, fun hR ↦ ?_⟩
  · have hz1' : z ∈ poly.edgeSet ℝ k := by rw [Polygon.edgeSet, hL, affineSegment_comm]; exact hz1
    have hz2' : z ∈ hΔ.triangle.closedInterior := by
      rcases hz2 with ⟨wt, hs, hm, rfl⟩; exact ⟨wt, hs, hm, by rw [hΔ.triangle_points]⟩
    rcases hΔ.edgeSet_inter_closedInterior_subset hki ⟨hz1', hz2'⟩ with rfl | rfl
    · rfl
    · exfalso
      rcases hp.eq_vertex_of_mem_edgeSet hki hz1' (right_mem_affineSegment ℝ a b) with
        ⟨_, hEq⟩ | ⟨hrot, _⟩
      · exact hp.hasNondegenerateEdges idx (by simpa [a, b, hL] using hEq.symm)
      · exact finRotate_ne_symm hge3 k idx hL hrot.symm
  · obtain ⟨hind_sw, hsw⟩ := closedInterior_swap01 hΔ.affineIndependent
    refine hcore hind_sw (by simpa [b, hR] using (hp.hasNondegenerateEdges k).symm)
      fun z ⟨hz1, hz2⟩ ↦ ?_
    have hz1' : z ∈ poly.edgeSet ℝ k := by
      change z ∈ affineSegment ℝ (poly k) (poly (finRotate n k)); rw [show poly k =
        b by simp [b, hR]]
      exact hz1
    have hz2' : z ∈ hΔ.triangle.closedInterior := by
      rw [← hsw] at hz2; rcases hz2 with ⟨wt, hs, hm, rfl⟩
      exact ⟨wt, hs, hm, by rw [hΔ.triangle_points]⟩
    rcases hΔ.edgeSet_inter_closedInterior_subset hki ⟨hz1', hz2'⟩ with rfl | rfl
    · exfalso
      rcases hp.eq_vertex_of_mem_edgeSet (Ne.symm hki) (left_mem_affineSegment ℝ a b) hz1' with
        ⟨_, hEq⟩ | ⟨hrot, _⟩
      · exact hp.hasNondegenerateEdges idx (by simpa [a, b, hR] using hEq)
      · exact finRotate_ne_symm hge3 idx k hR.symm hrot.symm
    · rfl

private lemma exists_gp_approx_of_isDeltaExpansion {m : ℕ} (hV : Module.finrank ℝ V = 3)
    {K J : PolygonalLink ℝ P m} (h : IsDeltaExpansion K J) {εK εJ : ℝ}
    (hεK : 0 < εK) (hεJ : 0 < εJ) :
    ∃ (K' J' : PolygonalLink ℝ P m)
      (hnK : ∀ i, (K'.component i).numVertices = (K.component i).numVertices)
      (hnJ : ∀ i, (J'.component i).numVertices = (J.component i).numVertices),
      (∀ i v, dist ((K'.component i).toPolygon (Fin.cast (hnK i).symm v))
        ((K.component i).toPolygon v) < εK) ∧
      (∀ i v, dist ((J'.component i).toPolygon (Fin.cast (hnJ i).symm v))
        ((J.component i).toPolygon v) < εJ) ∧
      IsGeneralPositionDeltaExpansion K' J' := by
  classical
  rcases h with ⟨i₀, idx, p₀, hΔ, hdisj, hi₀, hother⟩
  have : Nonempty P := ⟨p₀⟩
  let p := K.component i₀; let n := p.numVertices
  have : NeZero n := p.neZero; let a := p.toPolygon idx; let b := p.toPolygon (finRotate n idx)
  let E := {e : Σ j : Fin m, Fin (K.component j).numVertices // e ≠ ⟨i₀, idx⟩}
  have hedge_bound : ∀ e : E, ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀,
      ∀ (f : ∀ i : Fin m, Fin (K.component i).numVertices → P)
        (_ : ∀ i v, dist (f i v) ((K.component i).toPolygon v) < t) (p₀' : P) (_ : dist p₀' p₀ < t)
        (hind' : AffineIndependent ℝ ![f i₀ idx, f i₀ (finRotate n idx), p₀']),
        let seg' := affineSegment ℝ (f e.1.1 e.1.2) (f e.1.1 (finRotate _ e.1.2))
        if e.1.1 = i₀ then
          seg' ∩ (Affine.Simplex.mk ![f i₀ idx, f i₀ (finRotate n idx), p₀'] hind').closedInterior ⊆
            {f i₀ idx, f i₀ (finRotate n idx)}
        else Disjoint seg'
          (Affine.Simplex.mk ![f i₀ idx, f i₀ (finRotate n idx), p₀'] hind').closedInterior := by
    rintro ⟨⟨j, k⟩, hne⟩
    have hdisj_case : Disjoint ((K.component j).toPolygon.edgeSet ℝ k) hΔ.triangle.closedInterior →
        ∃ t₀ > 0, ∀ t ∈ Ioo (0 : ℝ) t₀,
          ∀ (f : ∀ i : Fin m, Fin (K.component i).numVertices → P)
            (_ : ∀ i v, dist (f i v) ((K.component i).toPolygon v) < t) (p₀' : P)
            (_ : dist p₀' p₀ < t)
            (hind' : AffineIndependent ℝ ![f i₀ idx, f i₀ (finRotate n idx), p₀']),
            Disjoint (affineSegment ℝ (f j k) (f j (finRotate _ k)))
              (Affine.Simplex.mk ![f i₀ idx, f i₀ (finRotate n idx),
                p₀'] hind').closedInterior := by
      intro hd
      obtain ⟨δ, hδ, hdist⟩ := exists_seg_tri_dist
        (x := (K.component j).toPolygon k) (y := (K.component j).toPolygon (finRotate _ k))
        (a := a) (b := b) (c := p₀) fun r hr w₀ w₁ w₂ hw₀ hw₁ hw₂ hs heq ↦
        Set.disjoint_left.mp hd ⟨r, hr, rfl⟩ ⟨![w₀, w₁, w₂], by simp [Fin.sum_univ_three]; linarith,
          fun t ↦ by fin_cases t
                     · exact ⟨hw₀, by dsimp; linarith⟩
                     · exact ⟨hw₁, by dsimp; linarith⟩
                     · exact ⟨hw₂, by dsimp; linarith⟩,
          by rw [hΔ.triangle_points]; exact heq.symm⟩
      exact ⟨δ / 2, half_pos hδ, fun t ht f hdf p₀' hp₀' hind' ↦
        perturbed_seg_tri_disjoint hdist (by linarith [ht.2]) (hdf j k) (hdf j (finRotate _ k))
          (hdf i₀ idx) (hdf i₀ (finRotate n idx)) hp₀' hind'⟩
    by_cases hj : j = i₀
    · subst hj; have hki : k ≠ idx := fun h ↦ hne (by subst h; rfl)
      by_cases hL : finRotate n k = idx
      · obtain ⟨η, hη, hcone⟩ := (cone_sep_of_deltaMove_adj p.isSimple hΔ hki).1 hL
        refine ⟨η / 2, half_pos hη, fun t ht f hdf p₀' hp₀' hind' ↦ ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hL, affineSegment_comm]
        exact (perturbed_adj_seg_tri_inter hcone (by linarith [ht.2]) (hdf j idx) (hdf j k)
          (hdf j (finRotate n idx)) hp₀' hind').trans fun _ h ↦ Or.inl h
      · by_cases hR : k = finRotate n idx
        · obtain ⟨η, hη, hcone⟩ := (cone_sep_of_deltaMove_adj p.isSimple hΔ hki).2 hR
          refine ⟨η / 2, half_pos hη, fun t ht f hdf p₀' hp₀' hind' ↦ ?_⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          obtain ⟨hind_sw, hsw⟩ := closedInterior_swap01 hind'; rw [hsw]
          have hsub := perturbed_adj_seg_tri_inter hcone (by linarith [ht.2])
            (hdf j (finRotate n idx)) (hdf j (finRotate n k)) (hdf j idx) hp₀' hind_sw
          intro z ⟨hz1, hz2⟩
          have hz1' : z ∈ affineSegment ℝ (f j (finRotate n idx)) (f j (finRotate n k)) := by
            rwa [show f j k = f j (finRotate n idx) by rw [hR]] at hz1
          exact Or.inr (hsub ⟨hz1', hz2⟩)
        · have hd : Disjoint (p.toPolygon.edgeSet ℝ k) hΔ.triangle.closedInterior :=
            Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
              rcases hΔ.edgeSet_inter_closedInterior_subset hki ⟨hz1, hz2⟩ with rfl | rfl
              · rcases p.isSimple.eq_vertex_of_mem_edgeSet hki hz1
                  (left_mem_affineSegment ℝ a b) with ⟨h, _⟩ | ⟨h, _⟩ <;>
                  [exact hL h.symm; exact hR h]
              · rcases p.isSimple.eq_vertex_of_mem_edgeSet hki hz1
                  (right_mem_affineSegment ℝ a b) with ⟨h, _⟩ | ⟨h, _⟩ <;>
                  [exact hL h.symm; exact hR h]
          obtain ⟨t₀, ht₀, hb⟩ := hdisj_case hd
          exact ⟨t₀, ht₀, fun t ht f hdf p₀' hp₀' hind' ↦ by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, (hb t ht f hdf p₀' hp₀' hind').inter_eq]
            exact empty_subset _⟩
    · obtain ⟨t₀, ht₀, hb⟩ := hdisj_case ((hdisj j hj).symm.mono_left (edgeSet_subset_boundary _ k))
      exact ⟨t₀, ht₀, fun t ht f hdf p₀' hp₀' hind' ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]; exact hb t ht f hdf p₀' hp₀' hind'⟩
  obtain ⟨t_e, ht_e, hbe⟩ := exists_common_pos_bound hedge_bound
  let r := min t_e (min εK εJ); have hr : 0 < r := lt_min ht_e (lt_min hεK hεJ)
  obtain ⟨K', hnK, hdK_r, hK'_gp, _⟩ := exists_deltaEquiv_isVertexGeneralPosition hV K hr
  obtain ⟨f, hs, hdj, rfl, hf⟩ := polygonalLink_eq_mk_of_numVertices hnK
  have hdf_r : ∀ i v, dist (f i v) ((K.component i).toPolygon v) < r := fun i v ↦ by
    rw [hf]; exact hdK_r i v
  have hdf_t : ∀ i v, dist (f i v) ((K.component i).toPolygon v) < t_e := fun i v ↦
    lt_of_lt_of_le (hdf_r i v) (min_le_left _ _)
  let allK' : Finset P := Finset.univ.image fun x : Σ i : Fin m, Fin (K.component i).numVertices ↦
    f x.1 x.2
  obtain ⟨p₀', hp₀'_ball, hp₀'_avoid⟩ := exists_planes_avoiding_point hV allK' p₀ hr
  have hp₀'_t : dist p₀' p₀ < t_e := lt_of_lt_of_le (Metric.mem_ball.mp hp₀'_ball) (min_le_left _ _)
  have hp₀'_gp : ∀ g : Fin 3 →
    (Σ i : Fin m, Fin (K.component i).numVertices), Function.Injective g →
      AffineIndependent ℝ (Fin.cons p₀' fun k ↦ f (g k).1 (g k).2) := fun g hg ↦ by
    refine affineIndependent_cons_of_notMem_affineSpan (hK'_gp.affineIndependent_three g hg) ?_
    let s : Finset P := Finset.univ.image fun k : Fin 3 ↦ f (g k).1 (g k).2
    have hsr : (s : Set P) = Set.range fun k : Fin 3 ↦ f (g k).1 (g k).2 := by ext x; simp [s]
    rw [← hsr]
    exact hp₀'_avoid s (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Finset.mem_image.mpr ⟨g k, Finset.mem_univ _,
        rfl⟩) (Finset.card_image_le.trans (by simp))
  have hind' : AffineIndependent ℝ ![f i₀ idx, f i₀ (finRotate n idx), p₀'] := by
    refine triangle_affineIndependent_of_off_line ((hs i₀).hasNondegenerateEdges idx) ?_
    simpa [Finset.coe_insert, Finset.coe_singleton] using hp₀'_avoid {f i₀ idx,
      f i₀ (finRotate n idx)}
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_image.mpr ⟨⟨i₀, idx⟩, Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_image.mpr ⟨⟨i₀, finRotate n idx⟩, Finset.mem_univ _, rfl⟩)
      ((Finset.card_insert_le _ _).trans (by simp))
  let K' : PolygonalLink ℝ P m :=
    ⟨fun i ↦ mkSimplePolygon (K.component i).numVertices (K.component i).neZero (f i) (hs i), hdj⟩
  have hΔ' : (Polygon.mk (f i₀)).IsDeltaMove ℝ idx p₀' :=
    ⟨hind', fun k hki ↦ by
      have hsub := hbe ⟨⟨i₀, k⟩,
        fun h ↦ hki (eq_of_heq (Sigma.mk.inj h).2)⟩ f hdf_t p₀' hp₀'_t hind'
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hsub; exact hsub⟩
  have hdisj' : ∀ j ≠ i₀, Disjoint hΔ'.triangle.closedInterior
      ((K'.component j).toPolygon.boundary ℝ) :=
        fun j hj ↦ Set.disjoint_right.mpr fun _ hzj hzT ↦ by
    rcases Polygon.mem_boundary_iff.mp hzj with ⟨k, s, hs', rfl⟩
    have hsub := hbe ⟨⟨j, k⟩, fun h ↦ hj (congrArg Sigma.fst h)⟩ f hdf_t p₀' hp₀'_t hind'
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj] at hsub
    have hzT' : (K'.component j).toPolygon.edgePath ℝ k s ∈
        (Affine.Simplex.mk ![f i₀ idx, f i₀ (finRotate n idx), p₀'] hind').closedInterior := by
      rcases hzT with ⟨wt, hsum, hm, heq⟩; rw [hΔ'.triangle_points] at heq; exact ⟨wt, hsum, hm,
        heq⟩
    exact Set.disjoint_left.mp hsub ⟨s, hs', rfl⟩ hzT'
  obtain ⟨J', hJ'_i₀, hJ'_other, _⟩ := exists_link_deltaMove_of_eq K' i₀ rfl idx p₀' hΔ' hdisj'
  have hnJ : ∀ i, (J'.component i).numVertices = (J.component i).numVertices := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; rw [hJ'_i₀, hi₀]
      exact (SimplePolygon.deltaMove_numVertices (K'.component i) idx p₀' hΔ').trans
        (SimplePolygon.deltaMove_numVertices (K.component i) idx p₀ hΔ).symm
    · rw [hJ'_other i hi, hother i hi]; rfl
  refine ⟨K', J', fun _ ↦ rfl, hnJ,
    fun i v ↦ lt_of_lt_of_le (hdf_r i v) ((min_le_right _ _).trans (min_le_left _ _)),
    fun i v ↦ ?_, ⟨hK'_gp, i₀, idx, p₀', hΔ', hp₀'_gp, hdisj', hJ'_i₀, hJ'_other⟩⟩
  by_cases hi : i = i₀
  · subst hi
    have hnumJ : (J.component i).numVertices = n + 1 := by
      rw [hi₀, SimplePolygon.deltaMove_numVertices]
    let v0 : Fin (n + 1) := Fin.cast hnumJ v
    have hJval : (J.component i).toPolygon v = (p.toPolygon.insertVertex idx p₀) v0 := by
      rw [toPolygon_cast_eq hi₀ (congrArg SimplePolygon.numVertices hi₀) v]
      exact (congrFun (congrArg Polygon.vertices
        (SimplePolygon.deltaMove_toPolygon p idx p₀ hΔ)) _).trans (by congr 1)
    have hJ'val : (J'.component i).toPolygon (Fin.cast (hnJ i).symm v) =
        ((Polygon.mk (f i)).insertVertex idx p₀') v0 := by
      rw [toPolygon_cast_eq hJ'_i₀ (congrArg SimplePolygon.numVertices hJ'_i₀)
        (Fin.cast (hnJ i).symm v)]
      exact (congrFun (congrArg Polygon.vertices
        (SimplePolygon.deltaMove_toPolygon (K'.component i) idx p₀' hΔ')) _).trans (by congr 1)
    rw [hJval, hJ'val]
    by_cases hv : v0 = idx.succ
    · rw [hv, Polygon.insertVertex_apply_succ_self, Polygon.insertVertex_apply_succ_self]
      exact lt_of_lt_of_le (Metric.mem_ball.mp hp₀'_ball)
        ((min_le_right _ _).trans (min_le_right _ _))
    · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hv
      rw [← ht, Polygon.insertVertex_apply_succAbove, Polygon.insertVertex_apply_succAbove]
      exact lt_of_lt_of_le (hdf_r i t) ((min_le_right _ _).trans (min_le_right _ _))
  · rw [toPolygon_cast_eq (hJ'_other i hi) (by rw [hJ'_other i hi]) _,
      toPolygon_cast_eq (hother i hi) (by rw [hother i hi]) _]
    exact lt_of_lt_of_le (hdf_r i _) ((min_le_right _ _).trans (min_le_right _ _))

/-- Between general-position polygonal links in `3`-dimensional real normed affine space,
general-position `Δ`-equivalence coincides with component-preserving `Δ`-equivalence. -/
theorem generalPositionDeltaEquiv_iff_deltaEquiv {m : ℕ}
    (hV : Module.finrank ℝ V = 3) {K J : PolygonalLink ℝ P m}
    (hK : PolygonalLink.IsVertexGeneralPosition K)
    (hJ : PolygonalLink.IsVertexGeneralPosition J) :
    GeneralPositionDeltaEquiv K J ↔ DeltaEquiv K J := by
  refine ⟨GeneralPositionDeltaEquiv.deltaEquiv, fun h ↦ ?_⟩
  let stab : ∀ L : PolygonalLink ℝ P m, {ε : ℝ // 0 < ε ∧ _} := fun L ↦
    ⟨Classical.choose (exists_vertexBall_stability_deltaEquiv hV L),
      Classical.choose_spec (exists_vertexBall_stability_deltaEquiv hV L)⟩
  let R : PolygonalLink ℝ P m → PolygonalLink ℝ P m → Prop := fun L₁ L₂ ↦
    ∀ (L₁' L₂' : PolygonalLink ℝ P m)
      (hn₁ : ∀ i, (L₁'.component i).numVertices = (L₁.component i).numVertices)
      (hn₂ : ∀ i, (L₂'.component i).numVertices = (L₂.component i).numVertices),
      (∀ i v, dist ((L₁'.component i).toPolygon (Fin.cast (hn₁ i).symm v))
        ((L₁.component i).toPolygon v) < (stab L₁).1) →
      (∀ i v, dist ((L₂'.component i).toPolygon (Fin.cast (hn₂ i).symm v))
        ((L₂.component i).toPolygon v) < (stab L₂).1) →
      PolygonalLink.IsVertexGeneralPosition L₁' → PolygonalLink.IsVertexGeneralPosition L₂' →
      GeneralPositionDeltaEquiv L₁' L₂'
  have hR : ∀ {L₁ L₂ : PolygonalLink ℝ P m}, DeltaEquiv L₁ L₂ → R L₁ L₂ := fun hde ↦ by
    induction hde with
    | refl L =>
      intro L₁' L₂' hn₁ hn₂ hd₁ hd₂ hg₁ hg₂
      exact generalPositionDeltaEquiv_of_vertexBall hV L (stab L).2.1 (stab L).2.2.1
        (stab L).2.2.2 hn₁ hn₂ hd₁ hd₂ hg₁ hg₂
    | symm _ _ _ ih =>
      intro L₁' L₂' hn₁ hn₂ hd₁ hd₂ hg₁ hg₂
      exact (ih L₂' L₁' hn₂ hn₁ hd₂ hd₁ hg₂ hg₁).symm
    | trans L₁ L₂ L₃ _ _ ih₁ ih₂ =>
      intro L₁' L₃' hn₁ hn₃ hd₁ hd₃ hg₁ hg₃
      obtain ⟨L₂', hn₂, hd₂, hg₂, _⟩ :=
        exists_deltaEquiv_isVertexGeneralPosition hV L₂ (stab L₂).2.1
      exact (ih₁ L₁' L₂' hn₁ hn₂ hd₁ hd₂ hg₁ hg₂).trans (ih₂ L₂' L₃' hn₂ hn₃ hd₂ hd₃ hg₂ hg₃)
    | rel L₁ L₂ hrel =>
      intro L₁' L₂' hn₁ hn₂ hd₁ hd₂ hg₁ hg₂
      rcases hrel with hexp | hcon | ⟨i₀, rfl⟩
      · obtain ⟨A₁, A₂, hnA₁, hnA₂, hdA₁, hdA₂, hgpExp⟩ :=
          exists_gp_approx_of_isDeltaExpansion hV hexp (stab L₁).2.1 (stab L₂).2.1
        exact (generalPositionDeltaEquiv_of_vertexBall hV L₁ (stab L₁).2.1 (stab L₁).2.2.1
            (stab L₁).2.2.2 hn₁ hnA₁ hd₁ hdA₁ hg₁ hgpExp.1).trans
          ((GeneralPositionDeltaEquiv.of_isGeneralPositionDeltaExpansion hgpExp).trans
            (generalPositionDeltaEquiv_of_vertexBall hV L₂ (stab L₂).2.1 (stab L₂).2.2.1
              (stab L₂).2.2.2 hnA₂ hn₂ hdA₂ hd₂ hgpExp.isVertexGeneralPosition_right hg₂))
      · obtain ⟨A₂, A₁, hnA₂, hnA₁, hdA₂, hdA₁, hgpExp⟩ :=
          exists_gp_approx_of_isDeltaExpansion hV hcon (stab L₂).2.1 (stab L₁).2.1
        exact (generalPositionDeltaEquiv_of_vertexBall hV L₁ (stab L₁).2.1 (stab L₁).2.2.1
            (stab L₁).2.2.2 hn₁ hnA₁ hd₁ hdA₁ hg₁ hgpExp.isVertexGeneralPosition_right).trans
          ((GeneralPositionDeltaEquiv.of_isGeneralPositionDeltaContraction hgpExp).trans
            (generalPositionDeltaEquiv_of_vertexBall hV L₂ (stab L₂).2.1 (stab L₂).2.2.1
              (stab L₂).2.2.2 hnA₂ hn₂ hdA₂ hd₂ hgpExp.1 hg₂))
      · obtain ⟨A₁, hnA₁, hdA₁, hgA₁, _⟩ := exists_deltaEquiv_isVertexGeneralPosition hV L₁
          (lt_min (stab L₁).2.1 (stab (L₁.rotateComponent i₀)).2.1)
        have hrot_hn : ∀ i, ((A₁.rotateComponent i₀).component i).numVertices =
            ((L₁.rotateComponent i₀).component i).numVertices := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp [hnA₁ i]
          · simp [hi, hnA₁ i]
        have hrot_hd : ∀ i v, dist (((A₁.rotateComponent i₀).component i).toPolygon
            (Fin.cast (hrot_hn i).symm v)) (((L₁.rotateComponent i₀).component i).toPolygon v) <
            (stab (L₁.rotateComponent i₀)).1 := fun i v ↦ by
          by_cases hi : i = i₀
          · subst hi
            have hna : ((A₁.rotateComponent i).component i).numVertices =
                (A₁.component i).numVertices := by simp
            have hnl : ((L₁.rotateComponent i).component i).numVertices =
                (L₁.component i).numVertices := by simp
            have h1 := toPolygon_cast_eq (A₁.component_rotateComponent_self i) hna
              (Fin.cast (hrot_hn i).symm v)
            have h2 := toPolygon_cast_eq (L₁.component_rotateComponent_self i) hnl v
            rw [h1, h2]
            have h1' : ((A₁.component i).rotate).toPolygon
                (Fin.cast hna (Fin.cast (hrot_hn i).symm v)) =
                (A₁.component i).toPolygon (finRotate (A₁.component i).numVertices
                  (Fin.cast hna (Fin.cast (hrot_hn i).symm v))) :=
              (congrFun (congrArg Polygon.vertices
                (SimplePolygon.rotate_toPolygon (A₁.component i))) _).trans
                (Polygon.rotate_apply (A₁.component i).toPolygon _)
            have h2' : ((L₁.component i).rotate).toPolygon (Fin.cast hnl v) =
                (L₁.component i).toPolygon
                  (finRotate (L₁.component i).numVertices (Fin.cast hnl v)) :=
              (congrFun (congrArg Polygon.vertices
                (SimplePolygon.rotate_toPolygon (L₁.component i))) _).trans
                (Polygon.rotate_apply (L₁.component i).toPolygon _)
            rw [h1', h2']
            have hcast : finRotate (A₁.component i).numVertices
                (Fin.cast hna (Fin.cast (hrot_hn i).symm v)) =
                Fin.cast (hnA₁ i).symm (finRotate (L₁.component i).numVertices (Fin.cast hnl v))
                  := by
              ext; rw [finRotate_val_eq, Fin.val_cast, Fin.val_cast, Fin.val_cast, finRotate_val_eq,
                Fin.val_cast, hnA₁ i]
            rw [hcast]; exact lt_of_lt_of_le (hdA₁ i _) (min_le_right _ _)
          · have hna : ((A₁.rotateComponent i₀).component i).numVertices =
                (A₁.component i).numVertices := by simp [hi]
            have hnl : ((L₁.rotateComponent i₀).component i).numVertices =
                (L₁.component i).numVertices := by simp [hi]
            rw [toPolygon_cast_eq (A₁.component_rotateComponent_of_ne hi) hna _,
              toPolygon_cast_eq (L₁.component_rotateComponent_of_ne hi) hnl _]
            have hcast : Fin.cast hna (Fin.cast (hrot_hn i).symm v) =
                Fin.cast (hnA₁ i).symm (Fin.cast hnl v) := by ext; rfl
            rw [hcast]; exact lt_of_lt_of_le (hdA₁ i _) (min_le_right _ _)
        exact (generalPositionDeltaEquiv_of_vertexBall hV L₁ (stab L₁).2.1 (stab L₁).2.2.1
            (stab L₁).2.2.2 hn₁ hnA₁ hd₁ (fun i v ↦ lt_of_lt_of_le (hdA₁ i v) (min_le_left _ _))
            hg₁ hgA₁).trans
          ((GeneralPositionDeltaEquiv.rotateComponent hgA₁ i₀).trans
            (generalPositionDeltaEquiv_of_vertexBall hV (L₁.rotateComponent i₀)
              (stab (L₁.rotateComponent i₀)).2.1 (stab (L₁.rotateComponent i₀)).2.2.1
              (stab (L₁.rotateComponent i₀)).2.2.2 hrot_hn hn₂ hrot_hd hd₂
              (hgA₁.rotateComponent i₀) hg₂))
  exact hR h K J (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun i v ↦ by simpa using (stab K).2.1) (fun i v ↦ by simpa using (stab J).2.1) hK hJ

end NormedGeneralPosition

section Examples

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def tetraVerts : Fin 4 → R3 :=
  ![0, WithLp.toLp 2 (Pi.single 0 1), WithLp.toLp 2 (Pi.single 1 1), WithLp.toLp 2 (Pi.single 2 1)]

private lemma tetraVerts_affineIndependent : AffineIndependent ℝ tetraVerts := by
  rw [affineIndependent_iff_of_fintype]; intro w hw hv j
  have hsum4 : w 0 + w 1 + w 2 + w 3 = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hw
  have hv' := (Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0).symm.trans hv
  rw [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_four] at hv'
  have h1 : w 1 = 0 := by
    have hk := congrArg (fun x : R3 ↦ x.ofLp 0) hv'; simpa [tetraVerts, Pi.single_apply] using hk
  have h2 : w 2 = 0 := by
    have hk := congrArg (fun x : R3 ↦ x.ofLp 1) hv'; simpa [tetraVerts, Pi.single_apply] using hk
  have h3 : w 3 = 0 := by
    have hk := congrArg (fun x : R3 ↦ x.ofLp 2) hv'; simpa [tetraVerts, Pi.single_apply] using hk
  fin_cases j
  · dsimp; linarith
  · exact h1
  · exact h2
  · exact h3

private lemma tetraPoly_isSimple : (Polygon.mk tetraVerts).IsSimple ℝ := by
  have hind := tetraVerts_affineIndependent
  refine ⟨fun k heq ↦ ?_, fun {k₁ k₂ z} hk hz1 hz2 ↦ ?_⟩
  · have hne : k ≠ finRotate 4 k := by fin_cases k <;> decide
    exact hne (hind.injective heq)
  · rcases hz1 with ⟨r₁, hr₁, h1⟩; rcases hz2 with ⟨r₂, hr₂, h2⟩
    let w₁ : Fin 4 → ℝ :=
      Function.update (Function.update (0 : Fin 4 → ℝ) k₁ (1 - r₁)) (finRotate 4 k₁) r₁
    let w₂ : Fin 4 → ℝ :=
      Function.update (Function.update (0 : Fin 4 → ℝ) k₂ (1 - r₂)) (finRotate 4 k₂) r₂
    have hsum1 : ∑ i : Fin 4, w₁ i = 1 := by
      fin_cases k₁ <;> simp [w₁, Fin.sum_univ_four]
    have hsum2 : ∑ i : Fin 4, w₂ i = 1 := by
      fin_cases k₂ <;> simp [w₂, Fin.sum_univ_four]
    have hc1 : Finset.affineCombination ℝ Finset.univ tetraVerts w₁ = z := by
      rw [← h1]; apply eq_of_vsub_eq_zero
      rw [← vsub_sub_vsub_cancel_right _ _ 0,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum1 0,
        vadd_vsub, Finset.weightedVSubOfPoint_apply, AffineMap.lineMap_apply]
      fin_cases k₁ <;>
        (simp [w₁, Fin.sum_univ_four, sub_smul, smul_sub]; abel)
    have hc2 : Finset.affineCombination ℝ Finset.univ tetraVerts w₂ = z := by
      rw [← h2]; apply eq_of_vsub_eq_zero
      rw [← vsub_sub_vsub_cancel_right _ _ 0,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum2 0,
        vadd_vsub, Finset.weightedVSubOfPoint_apply, AffineMap.lineMap_apply]
      fin_cases k₂ <;>
        (simp [w₂, Fin.sum_univ_four, sub_smul, smul_sub]; abel)
    have hweq : w₁ = w₂ := by
      funext i; exact sub_eq_zero.mp (hind Finset.univ (w₁ - w₂)
        (by simp [Finset.sum_sub_distrib, hsum1, hsum2])
        (by rw [← Finset.affineCombination_vsub, hc1, hc2, vsub_self]) i (Finset.mem_univ i))
    have h0 := congrFun hweq 0; have h1' := congrFun hweq 1
    have h2' := congrFun hweq 2; have h3' := congrFun hweq 3
    fin_cases k₁ <;> fin_cases k₂ <;>
      simp [w₁, w₂] at hk h0 h1' h2' h3'
    all_goals first
      | (left; exact ⟨by decide, by rw [← h1]; simp [show r₁ = 1 by linarith]⟩)
      | (right; exact ⟨by decide, by rw [← h1]; simp [show r₁ = 0 by linarith]⟩)
      | linarith

private noncomputable def tetraLink : PolygonalLink ℝ R3 1 :=
  ⟨fun _ ↦ mkSimplePolygon 4 ⟨by decide⟩ tetraVerts tetraPoly_isSimple,
    fun i j hne ↦ absurd (Subsingleton.elim i j) hne⟩

/-- Non-degenerate witness: a tetrahedral `4`-gon knot in `ℝ³` is in vertex general position
and satisfies the general-position `Δ`-equivalence characterization. -/
example : PolygonalLink.IsVertexGeneralPosition tetraLink ∧
    (GeneralPositionDeltaEquiv tetraLink tetraLink ↔ DeltaEquiv tetraLink tetraLink) := by
  have hgp : PolygonalLink.IsVertexGeneralPosition tetraLink := fun f hf ↦ by
    let e : Fin 4 → Fin 4 := fun k ↦ (f k).2
    have he : Function.Injective e := fun a b hab ↦
      hf (Sigma.ext (Subsingleton.elim _ _) (heq_of_eq hab))
    exact tetraVerts_affineIndependent.comp_embedding ⟨e, he⟩
  have hfin : Module.finrank ℝ R3 = 3 := by simp [R3]
  exact ⟨hgp, generalPositionDeltaEquiv_iff_deltaEquiv hfin hgp hgp⟩

/-- Concrete collinear edge subdivision in `ℝ³` yields a `DeltaEquiv` via three `Δ`/`Δ⁻¹`-moves. -/
example : ∃ J : PolygonalLink ℝ R3 1, DeltaEquiv tetraLink J ∧
    (J.component 0).numVertices = 5 := by
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hfin : 2 ≤ Module.finrank ℝ R3 := by simp [R3]
  let p' := (tetraLink.component 0).insertVertex 0
    ((tetraLink.component 0).toPolygon.edgePath ℝ 0 (1 / 2))
    ((tetraLink.component 0).isSimple.insertVertex_edgePath 0 hs)
  let J : PolygonalLink ℝ R3 1 :=
    ⟨fun _ ↦ p', fun i j hne ↦ absurd (Subsingleton.elim i j) hne⟩
  exact ⟨J, DeltaEquiv.of_insertVertex_edgePath hfin tetraLink J 0 0 hs rfl
    (fun j hj ↦ absurd (Subsingleton.elim j 0) hj),
    (SimplePolygon.insertVertex_numVertices _ _ _ _).trans rfl⟩

end Examples

end PaperLib.KnotTheory
