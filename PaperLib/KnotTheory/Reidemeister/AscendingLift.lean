/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Reidemeister.DiagramCode

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Polygon.Subdivision

/-!
# Ascending Vertical Lifts of Regular Polygonal Link Projections

Given an `m`-component polygonal link `L` in a `3`-dimensional real affine space with regular
projection along a nonzero direction `d`, subdividing each component's closing edge past all
double points and resetting vertex heights monotonically within disjoint horizontal slabs
`[4i, 4i + 1)` yields an ascending polygonal link `L'` whose crossing-visit shadow agrees with
that of `L` and whose oriented PD-code is planar if and only if that of `L` is planar.

## Main declarations

* `PaperLib.KnotTheory.adaptedCoord`, `PaperLib.KnotTheory.setHeight`.
* `PaperLib.KnotTheory.exists_basis_two_eq`, `PaperLib.KnotTheory.adaptedCoord_apply`,
  `PaperLib.KnotTheory.projAlong_eq_iff_adaptedCoord`, `PaperLib.KnotTheory.adaptedCoord_setHeight`,
  `PaperLib.KnotTheory.projAlong_setHeight`, `PaperLib.KnotTheory.adaptedCoord_lineMap`,
  `PaperLib.KnotTheory.adaptedCoord_mem_closedInterior_bounds`.
* `PaperLib.KnotTheory.exists_ascending_lift`: constructs an ascending vertical lift `L'` of `L`
  in adapted coordinates along `d` with simultaneously planar oriented PD-code and crossing-free
  closing edges.

## References

* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics 5 (2003),
  Chapter 1.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer GTM 175 (1997), Chapter 1.
-/

public section

open Set Function AffineMap Module TauCeti KnotTheory

namespace PaperLib.KnotTheory

variable {V : Type*} {P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-! ### Section 1: Planarity invariance under crossing-visit order isomorphisms -/

private lemma injOn_boundaryParam_crossingVisits {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) :
    InjOn (fun v : Fin m × ℝ ↦ (L.component v.1).toPolygon.boundaryParam v.2)
      (L.crossingVisits p₀ d) := by
  rintro ⟨i, s⟩ hs ⟨j, t⟩ ht hst
  dsimp only at hst
  rw [PolygonalLink.mem_crossingVisits] at hs ht
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (L.pairwiseDisjoint_boundary hne)
      ((L.component i).toPolygon.boundaryParam_mem_boundary s)
      (hst ▸ (L.component j).toPolygon.boundaryParam_mem_boundary t)
  subst hij
  exact Prod.ext rfl ((L.component i).isSimple.injOn_boundaryParam hs.1 ht.1 hst)

private lemma isPlanar_toOrientedPDCode_iff_of_crossingVisitsOrderIso {m : ℕ}
    {L₁ L₂ : PolygonalLink ℝ P m} {p₀ : P} {d : V}
    (hπ₁ : IsRegularProjectionLink L₁ (Polygon.projAlong ℝ p₀ d))
    (hπ₂ : IsRegularProjectionLink L₂ (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V)
    (e : ↥(toLex '' L₁.crossingVisits p₀ d) ≃o ↥(toLex '' L₂.crossingVisits p₀ d))
    (hcomp : ∀ v, (ofLex (e v).val).1 = (ofLex v.val).1)
    (hproj : ∀ v, Polygon.projAlong ℝ p₀ d
        ((L₂.component (ofLex (e v).val).1).toPolygon.boundaryParam (ofLex (e v).val).2) =
      Polygon.projAlong ℝ p₀ d
        ((L₁.component (ofLex v.val).1).toPolygon.boundaryParam (ofLex v.val).2))
    (hdir : ∀ v, ∃ c : ℝ, 0 < c ∧ ∃ r : ℝ,
      let p₁ := (L₁.component (ofLex v.val).1).toPolygon
      let p₂ := (L₂.component (ofLex (e v).val).1).toPolygon
      p₂ (finRotate _ (Polygon.edgeIndexAt _ (ofLex (e v).val).2)) -ᵥ
          p₂ (Polygon.edgeIndexAt _ (ofLex (e v).val).2) =
        c • (p₁ (finRotate _ (Polygon.edgeIndexAt _ (ofLex v.val).2)) -ᵥ
          p₁ (Polygon.edgeIndexAt _ (ofLex v.val).2)) + r • d) :
    (L₁.toOrientedPDCode p₀ d hπ₁ b).toPDCode.IsPlanar ↔
      (L₂.toOrientedPDCode p₀ d hπ₂ b).toPDCode.IsPlanar := by
  obtain ⟨e₁, p₁, hp₁, hrot₁, hedge₁⟩ := L₁.exists_orderIso_toOrientedPDCode_perm p₀ d hπ₁ b
  obtain ⟨e₂, p₂, hp₂, hrot₂, hedge₂⟩ := L₂.exists_orderIso_toOrientedPDCode_perm p₀ d hπ₂ b
  have h2n : 2 * ((L₁.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2) =
      2 * ((L₂.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2) := by
    have := Fintype.card_congr ((e₁.trans e).trans e₂.symm).toEquiv
    simpa using this
  have hcard : (L₁.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2 =
      (L₂.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2 := by omega
  have hiso (k) : e (e₁ k) = e₂ (Fin.cast h2n k) := by
    let φ := ((e₁.trans e).trans e₂.symm).trans (Fin.castOrderIso h2n.symm)
    have hid : φ k = k := le_antisymm
      (by simpa using φ.monotone (φ.symm.strictMono.id_le k)) (φ.strictMono.id_le k)
    simpa [φ] using congrArg (fun x ↦ e₂ (Fin.cast h2n x)) hid
  have hmem₁ (w : ↥(toLex '' L₁.crossingVisits p₀ d)) : ofLex w.val ∈ L₁.crossingVisits p₀ d := by
    obtain ⟨u, hu, huw⟩ := w.2; rwa [← huw, ofLex_toLex]
  have hmem₂ (w : ↥(toLex '' L₂.crossingVisits p₀ d)) : ofLex w.val ∈ L₂.crossingVisits p₀ d := by
    obtain ⟨u, hu, huw⟩ := w.2; rwa [← huw, ofLex_toLex]
  have hpartner (k) : Fin.cast h2n (p₁ k) = p₂ (Fin.cast h2n k) := by
    apply e₂.injective; rw [← hiso]
    apply Subtype.ext; apply ofLex.injective
    refine injOn_boundaryParam_crossingVisits L₂ p₀ d (hmem₂ _) (hmem₂ _) ?_
    dsimp only
    rw [hp₂, ← hiso]
    refine hπ₂.eq_doublePointPartner
      (L₂.mem_support_iff.mpr ⟨_, Polygon.boundaryParam_mem_boundary _ _⟩)
      (L₂.mem_support_iff.mpr ⟨_, Polygon.boundaryParam_mem_boundary _ _⟩)
      (fun heq ↦ ?_) ?_
    · have hEq := e.injective (Subtype.ext (ofLex.injective
        (injOn_boundaryParam_crossingVisits L₂ p₀ d (hmem₂ _) (hmem₂ _) heq)))
      have hk := congrArg (fun w : ↥(toLex '' L₁.crossingVisits p₀ d) ↦
        (L₁.component (ofLex w.val).1).toPolygon.boundaryParam (ofLex w.val).2) hEq
      rw [hp₁] at hk
      exact L₁.doublePointPartner_ne (PolygonalLink.mem_crossingVisits.mp (hmem₁ (e₁ k))).2 hk
    · rw [hproj, hproj, hp₁,
        L₁.apply_doublePointPartner (R := ℝ) (π := ⇑(Polygon.projAlong ℝ p₀ d))]
  have hdet_iff (k) :
      let v₁ := ofLex (e₁ k).val; let v₁' := ofLex (e₁ (p₁ k)).val
      let v₂ := ofLex (e₂ (Fin.cast h2n k)).val
      let v₂' := ofLex (e₂ (p₂ (Fin.cast h2n k))).val
      0 < b.det ![(L₁.component v₁.1).toPolygon (finRotate _ (Polygon.edgeIndexAt _ v₁.2)) -ᵥ
          (L₁.component v₁.1).toPolygon (Polygon.edgeIndexAt _ v₁.2),
        (L₁.component v₁'.1).toPolygon (finRotate _ (Polygon.edgeIndexAt _ v₁'.2)) -ᵥ
          (L₁.component v₁'.1).toPolygon (Polygon.edgeIndexAt _ v₁'.2), d] ↔
      0 < b.det ![(L₂.component v₂.1).toPolygon (finRotate _ (Polygon.edgeIndexAt _ v₂.2)) -ᵥ
          (L₂.component v₂.1).toPolygon (Polygon.edgeIndexAt _ v₂.2),
        (L₂.component v₂'.1).toPolygon (finRotate _ (Polygon.edgeIndexAt _ v₂'.2)) -ᵥ
          (L₂.component v₂'.1).toPolygon (Polygon.edgeIndexAt _ v₂'.2), d] := by
    obtain ⟨c₁, hc₁, r₁, hr₁⟩ := hdir (e₁ k)
    obtain ⟨c₂, hc₂, r₂, hr₂⟩ := hdir (e₁ (p₁ k))
    dsimp only at hr₁ hr₂ ⊢
    rw [← hiso k, ← hpartner k, ← hiso (p₁ k)]
    rw [hr₁, hr₂]
    have hdet_eq : b.det ![c₁ • ((L₁.component (ofLex (e₁ k).val).1).toPolygon
          (finRotate _ (Polygon.edgeIndexAt _ (ofLex (e₁ k).val).2)) -ᵥ
          (L₁.component (ofLex (e₁ k).val).1).toPolygon
            (Polygon.edgeIndexAt _ (ofLex (e₁ k).val).2)) + r₁ • d,
        c₂ • ((L₁.component (ofLex (e₁ (p₁ k)).val).1).toPolygon
          (finRotate _ (Polygon.edgeIndexAt _ (ofLex (e₁ (p₁ k)).val).2)) -ᵥ
          (L₁.component (ofLex (e₁ (p₁ k)).val).1).toPolygon
            (Polygon.edgeIndexAt _ (ofLex (e₁ (p₁ k)).val).2)) + r₂ • d, d] =
        (c₁ * c₂) * b.det ![(L₁.component (ofLex (e₁ k).val).1).toPolygon
          (finRotate _ (Polygon.edgeIndexAt _ (ofLex (e₁ k).val).2)) -ᵥ
          (L₁.component (ofLex (e₁ k).val).1).toPolygon
            (Polygon.edgeIndexAt _ (ofLex (e₁ k).val).2),
        (L₁.component (ofLex (e₁ (p₁ k)).val).1).toPolygon
          (finRotate _ (Polygon.edgeIndexAt _ (ofLex (e₁ (p₁ k)).val).2)) -ᵥ
          (L₁.component (ofLex (e₁ (p₁ k)).val).1).toPolygon
            (Polygon.edgeIndexAt _ (ofLex (e₁ (p₁ k)).val).2), d] := by
      simp only [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    rw [hdet_eq]; exact (mul_pos_iff_of_pos_left (mul_pos hc₁ hc₂)).symm
  have hcv (n₁ n₂ : ℕ) (hn' : n₁ = n₂) (k : Fin (2 * n₁)) (out : Bool) :
      Fin.cast (by omega) (visitHalfEdgeEquiv n₁ (k, out)) =
        visitHalfEdgeEquiv n₂ (Fin.cast (by omega) k, out) :=
    Fin.ext (by simp [visitHalfEdgeEquiv_apply])
  suffices ∀ {n₁ n₂ : ℕ} (hn' : n₁ = n₂) (D₁ : PDCode n₁) (D₂ : PDCode n₂),
      (∀ k, D₁.crossingRotation k =
        Fin.cast (by omega) (D₂.crossingRotation (Fin.cast (by omega) k))) →
      (∀ k, D₁.edgePair.val k = Fin.cast (by omega) (D₂.edgePair.val (Fin.cast (by omega) k))) →
      (D₁.IsPlanar ↔ D₂.IsPlanar) by
    refine this hcard _ _ (fun h ↦ ?_) (fun h ↦ ?_)
    · obtain ⟨⟨k, out⟩, rfl⟩ := (visitHalfEdgeEquiv _).surjective h
      rw [hrot₁, hcv _ _ hcard, hrot₂, hcv _ _ hcard.symm]
      refine congrArg (visitHalfEdgeEquiv _) (Prod.ext (by rw [← hpartner]; rfl) ?_)
      simp only [decide_eq_true_iff]; exact if_congr (hdet_iff k) rfl rfl
    · obtain ⟨⟨k, out⟩, rfl⟩ := (visitHalfEdgeEquiv _).surjective h
      have hfp : ∀ j, (@Finpartition.ofSetoid _ _ _ (Setoid.ker fun t ↦ (ofLex (e₁ t).val).1)
            (Classical.decRel _)).formPerm j =
          Fin.cast h2n.symm ((@Finpartition.ofSetoid _ _ _
            (Setoid.ker fun t ↦ (ofLex (e₂ t).val).1) (Classical.decRel _)).formPerm
              (Fin.cast h2n j)) := by
        have aux : ∀ {n₁ n₂ : ℕ} (hn' : n₁ = n₂) (f₁ : Fin (2 * n₁) → Fin m)
            (f₂ : Fin (2 * n₂) → Fin m) (_ : ∀ j, f₂ (Fin.cast (by omega) j) = f₁ j)
            (d₁) (d₂) (j), (@Finpartition.ofSetoid _ _ _ (Setoid.ker f₁) d₁).formPerm j =
              Fin.cast (by omega) ((@Finpartition.ofSetoid _ _ _ (Setoid.ker f₂) d₂).formPerm
                (Fin.cast (by omega) j)) := by
          rintro n₁ n₂ rfl f₁ f₂ hf d₁ d₂ j; obtain rfl : f₂ = f₁ := funext hf
          obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂; rfl
        exact aux hcard (fun t ↦ (ofLex (e₁ t).val).1) (fun t ↦ (ofLex (e₂ t).val).1)
          (fun j ↦ by rw [← hiso j]; exact hcomp _) _ _
      have hfp_s (j) : (@Finpartition.ofSetoid _ _ _ (Setoid.ker fun t ↦ (ofLex (e₁ t).val).1)
            (Classical.decRel _)).formPerm.symm j =
          Fin.cast h2n.symm ((@Finpartition.ofSetoid _ _ _
            (Setoid.ker fun t ↦ (ofLex (e₂ t).val).1) (Classical.decRel _)).formPerm.symm
              (Fin.cast h2n j)) := by
        apply (@Finpartition.ofSetoid _ _ _ (Setoid.ker fun t ↦ (ofLex (e₁ t).val).1)
          (Classical.decRel _)).formPerm.injective
        rw [Equiv.apply_symm_apply, hfp]; simp
      rw [hedge₁, hcv _ _ hcard, hedge₂]
      cases out <;> exact Fin.ext (by simp [visitHalfEdgeEquiv_apply, hfp, hfp_s])
  rintro n₁ n₂ rfl D₁ D₂ hrot hedge
  have ht : D₁.toPermutationTriple = D₂.toPermutationTriple := PermutationTriple.ext_of_two
    (by rw [PDCode.toPermutationTriple_σ0, PDCode.toPermutationTriple_σ0]; exact Equiv.ext hrot)
    (by rw [PDCode.toPermutationTriple_σ1, PDCode.toPermutationTriple_σ1]; exact Equiv.ext hedge)
  rw [PDCode.isPlanar_def, PDCode.isPlanar_def, ht]

/-! ### Section 2: Adapted affine coordinates along `d ≠ 0` -/

/-- Extend a nonzero direction `d` to a basis whose `2`-nd vector is `d`. -/
theorem exists_basis_two_eq {d : V} (hd : d ≠ 0) (b : Basis (Fin 3) ℝ V) :
    ∃ b' : Basis (Fin 3) ℝ V, b' 2 = d := by
  have hne : ∃ j : Fin 3, b.repr d j ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (b.repr.injective (Finsupp.ext fun j ↦ by simp [h j]))
  obtain ⟨j, hj⟩ := hne
  fin_cases j
  · let v : Fin 3 → V := ![b 2, b 1, d]
    have hdet : b.det v ≠ 0 := by
      have : b.det v = -(b.repr d 0) := by
        simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, Basis.repr_self, v]
      rw [this]; exact neg_ne_zero.mpr hj
    obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.mpr (IsUnit.mk0 _ hdet)
    exact ⟨Basis.mk hli hsp.ge, by simp [v]⟩
  · let v : Fin 3 → V := ![b 0, b 2, d]
    have hdet : b.det v ≠ 0 := by
      have : b.det v = -(b.repr d 1) := by
        simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, Basis.repr_self, v]
      rw [this]; exact neg_ne_zero.mpr hj
    obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.mpr (IsUnit.mk0 _ hdet)
    exact ⟨Basis.mk hli hsp.ge, by simp [v]⟩
  · let v : Fin 3 → V := ![b 0, b 1, d]
    have hdet : b.det v ≠ 0 := by
      have : b.det v = b.repr d 2 := by
        simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, Basis.repr_self, v]
      rw [this]; exact hj
    obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.mpr (IsUnit.mk0 _ hdet)
    exact ⟨Basis.mk hli hsp.ge, by simp [v]⟩

/-- Affine coordinate equivalence centered at `p₀` in the adapted basis `b'`. -/
noncomputable def adaptedCoord (p₀ : P) (b' : Basis (Fin 3) ℝ V) : P ≃ᵃ[ℝ] (Fin 3 → ℝ) :=
  (AffineEquiv.vaddConst ℝ p₀).symm.trans b'.equivFun.toAffineEquiv

/-- Evaluation formula for `adaptedCoord`. -/
theorem adaptedCoord_apply (p₀ : P) (b' : Basis (Fin 3) ℝ V) (x : P) (k : Fin 3) :
    adaptedCoord p₀ b' x k = b'.repr (x -ᵥ p₀) k := by
  rfl

private lemma adaptedCoord_vadd_smul {p₀ : P} {d : V} {b' : Basis (Fin 3) ℝ V} (hb' : b' 2 = d)
    (x : P) (r : ℝ) :
    adaptedCoord p₀ b' (r • d +ᵥ x) =
      Function.update (adaptedCoord p₀ b' x) 2 (adaptedCoord p₀ b' x 2 + r) := by
  ext k
  rw [adaptedCoord_apply, vadd_vsub_assoc, map_add, map_smul, ← hb', b'.repr_self]
  fin_cases k <;> simp [adaptedCoord_apply, add_comm]

/-- Equality of projections along `d = b' 2` matches the first two adapted coordinates. -/
theorem projAlong_eq_iff_adaptedCoord {p₀ : P} {d : V} {b' : Basis (Fin 3) ℝ V}
    (hb' : b' 2 = d) (x y : P) :
    Polygon.projAlong ℝ p₀ d x = Polygon.projAlong ℝ p₀ d y ↔
      adaptedCoord p₀ b' x 0 = adaptedCoord p₀ b' y 0 ∧
      adaptedCoord p₀ b' x 1 = adaptedCoord p₀ b' y 1 := by
  rw [Polygon.projAlong_eq_projAlong_iff]
  constructor
  · rintro ⟨r, hr⟩
    have hxy : x = r • d +ᵥ y := by rw [hr, vsub_vadd]
    rw [hxy, adaptedCoord_vadd_smul hb']
    simp
  · rintro ⟨h0, h1⟩
    refine ⟨adaptedCoord p₀ b' x 2 - adaptedCoord p₀ b' y 2, ?_⟩
    have hxy : x = (adaptedCoord p₀ b' x 2 - adaptedCoord p₀ b' y 2) • d +ᵥ y := by
      apply (adaptedCoord p₀ b').injective
      ext k
      rw [adaptedCoord_vadd_smul hb']
      fin_cases k
      · simpa using h0
      · simpa using h1
      · simp
    conv_rhs => rw [hxy]
    rw [vadd_vsub]

/-- Vertical lift of `x` along `d` to adapted height `h`. -/
noncomputable def setHeight (p₀ : P) (d : V) (b' : Basis (Fin 3) ℝ V) (x : P) (h : ℝ) : P :=
  (h - adaptedCoord p₀ b' x 2) • d +ᵥ x

/-- Adapted coordinates after resetting height to `h`. -/
theorem adaptedCoord_setHeight {p₀ : P} {d : V} {b' : Basis (Fin 3) ℝ V} (hb' : b' 2 = d)
    (x : P) (h : ℝ) :
    adaptedCoord p₀ b' (setHeight p₀ d b' x h) = Function.update (adaptedCoord p₀ b' x) 2 h := by
  rw [setHeight, adaptedCoord_vadd_smul hb', add_sub_cancel]

/-- Resetting height along `d` preserves `Polygon.projAlong ℝ p₀ d`. -/
theorem projAlong_setHeight {p₀ : P} {d : V} {b' : Basis (Fin 3) ℝ V} (hb' : b' 2 = d)
    (x : P) (h : ℝ) :
    Polygon.projAlong ℝ p₀ d (setHeight p₀ d b' x h) = Polygon.projAlong ℝ p₀ d x := by
  rw [projAlong_eq_iff_adaptedCoord hb', adaptedCoord_setHeight hb']
  simp

private lemma setHeight_vsub_setHeight (p₀ : P) (d : V) (b' : Basis (Fin 3) ℝ V)
    (x y : P) (hx hy : ℝ) :
    setHeight p₀ d b' y hy -ᵥ setHeight p₀ d b' x hx =
      (y -ᵥ x) + ((hy - adaptedCoord p₀ b' y 2) - (hx - adaptedCoord p₀ b' x 2)) • d := by
  simp only [setHeight, vadd_vsub_vadd_comm, sub_smul]
  abel

/-- Adapted coordinates commute with affine line maps. -/
theorem adaptedCoord_lineMap {p₀ : P} (b' : Basis (Fin 3) ℝ V) (x y : P) (t : ℝ) (k : Fin 3) :
    adaptedCoord p₀ b' (AffineMap.lineMap x y t) k =
      AffineMap.lineMap (adaptedCoord p₀ b' x k) (adaptedCoord p₀ b' y k) t := by
  have h := congrFun ((adaptedCoord p₀ b').toAffineMap.apply_lineMap x y t) k
  simp [AffineMap.lineMap_apply_module] at h ⊢

/-- Barycentric combinations in a triangle preserve coordinate bounds in adapted coordinates. -/
theorem adaptedCoord_mem_closedInterior_bounds {p₀ : P} (b' : Basis (Fin 3) ℝ V)
    {T : Affine.Triangle ℝ P} {k : Fin 3} {lo hi : ℝ}
    (hlo : ∀ j : Fin 3, lo ≤ adaptedCoord p₀ b' (T.points j) k)
    (hhi : ∀ j : Fin 3, adaptedCoord p₀ b' (T.points j) k ≤ hi)
    {x : P} (hx : x ∈ T.closedInterior) :
    lo ≤ adaptedCoord p₀ b' x k ∧ adaptedCoord p₀ b' x k ≤ hi := by
  obtain ⟨w, hw, hw01, rfl⟩ := hx
  have hmap : adaptedCoord p₀ b' (Finset.univ.affineCombination ℝ T.points w) k =
      ∑ j : Fin 3, w j * adaptedCoord p₀ b' (T.points j) k := by
    have h1 := congrFun
      (Finset.map_affineCombination Finset.univ T.points w hw (adaptedCoord p₀ b').toAffineMap) k
    change (adaptedCoord p₀ b').toAffineMap (Finset.univ.affineCombination ℝ T.points w) k = _
    rw [h1, Finset.affineCombination_eq_linear_combination _ _ _ hw]
    simp
  rw [hmap]
  rw [Fin.sum_univ_three] at hw ⊢
  have h0 := hw01 0; have h1 := hw01 1; have h2 := hw01 2
  constructor
  · have hsum : w 0 * lo + w 1 * lo + w 2 * lo = lo := by linear_combination lo * hw
    have := mul_le_mul_of_nonneg_left (hlo 0) h0.1
    have := mul_le_mul_of_nonneg_left (hlo 1) h1.1
    have := mul_le_mul_of_nonneg_left (hlo 2) h2.1
    linarith
  · have hsum : w 0 * hi + w 1 * hi + w 2 * hi = hi := by linear_combination hi * hw
    have := mul_le_mul_of_nonneg_left (hhi 0) h0.1
    have := mul_le_mul_of_nonneg_left (hhi 1) h1.1
    have := mul_le_mul_of_nonneg_left (hhi 2) h2.1
    linarith

/-! ### Section 3: Closing-edge subdivision and ascending vertical lift -/

private lemma exists_closingEdge_free_subdivision {m : ℕ} (L : PolygonalLink ℝ P m)
    {p₀ : P} {d : V} (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) :
    ∃ (L_sub : PolygonalLink ℝ P m)
      (_ : IsRegularProjectionLink L_sub (Polygon.projAlong ℝ p₀ d))
      (e : ↥(toLex '' L.crossingVisits p₀ d) ≃o ↥(toLex '' L_sub.crossingVisits p₀ d)),
      (∀ i, 4 ≤ (L_sub.component i).numVertices) ∧
      (∀ i, ∀ x ∈ (L_sub.component i).toPolygon.edgeSet ℝ
          ⟨(L_sub.component i).numVertices - 1, Nat.sub_lt (NeZero.pos _) one_pos⟩,
        x ∉ L_sub.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)) ∧
      (∀ v, (ofLex (e v).val).1 = (ofLex v.val).1) ∧
      (∀ v, Polygon.projAlong ℝ p₀ d
          ((L_sub.component (ofLex (e v).val).1).toPolygon.boundaryParam (ofLex (e v).val).2) =
        Polygon.projAlong ℝ p₀ d
          ((L.component (ofLex v.val).1).toPolygon.boundaryParam (ofLex v.val).2)) ∧
      (∀ v, ∃ c : ℝ, 0 < c ∧ ∃ r : ℝ,
        let p₁ := (L.component (ofLex v.val).1).toPolygon
        let p₂ := (L_sub.component (ofLex (e v).val).1).toPolygon
        p₂ (finRotate _ (Polygon.edgeIndexAt _ (ofLex (e v).val).2)) -ᵥ
            p₂ (Polygon.edgeIndexAt _ (ofLex (e v).val).2) =
          c • (p₁ (finRotate _ (Polygon.edgeIndexAt _ (ofLex v.val).2)) -ᵥ
            p₁ (Polygon.edgeIndexAt _ (ofLex v.val).2)) + r • d) := by
  let π := ⇑(Polygon.projAlong ℝ p₀ d)
  have hchoice : ∀ i : Fin m, ∃ s : ℝ, s ∈ Ioo (0 : ℝ) 1 ∧
      ∀ u ∈ Icc s 1,
        (L.component i).toPolygon.edgePath ℝ
          ⟨(L.component i).numVertices - 1, Nat.sub_lt (NeZero.pos _) one_pos⟩ u ∉
        L.doublePoints ℝ π := by
    intro i
    let poly := (L.component i).toPolygon
    let last : Fin (L.component i).numVertices :=
      ⟨(L.component i).numVertices - 1, Nat.sub_lt (NeZero.pos _) one_pos⟩
    let S : Set ℝ := {t ∈ Ioo (0 : ℝ) 1 | poly.edgePath ℝ last t ∈ L.doublePoints ℝ π}
    have hSfin : S.Finite := by
      have hinj : Injective (poly.edgePath ℝ last) :=
        AffineMap.lineMap_injective ℝ ((L.component i).isSimple.hasNondegenerateEdges last)
      exact (hπ.finite_doublePoints.preimage hinj.injOn).subset fun t ht ↦ ht.2
    by_cases hne : S.Nonempty
    · let M := hSfin.toFinset.max' (by rwa [Set.Finite.toFinset_nonempty])
      have hM_mem : M ∈ S := hSfin.mem_toFinset.mp (Finset.max'_mem _ _)
      refine ⟨(M + 1) / 2, ⟨by linarith [hM_mem.1.1, hM_mem.1.2], by linarith [hM_mem.1.2]⟩,
        fun u hu hud ↦ ?_⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · have h0 : poly.edgePath ℝ last 1 = poly (finRotate _ last) := by
          simp [Polygon.edgePath]
        exact hπ.apply_notMem_doublePoints i _ (h0 ▸ hud)
      · have huS : u ∈ S := ⟨⟨by linarith [hM_mem.1.1, hu.1], hu1⟩, hud⟩
        have hle : u ≤ M := Finset.le_max' _ _ (hSfin.mem_toFinset.mpr huS)
        linarith [hu.1, hM_mem.1.2]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 2, by norm_num, fun u hu hud ↦ ?_⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · have h0 : poly.edgePath ℝ last 1 = poly (finRotate _ last) := by
          simp [Polygon.edgePath]
        exact hπ.apply_notMem_doublePoints i _ (h0 ▸ hud)
      · have huS : u ∈ S := ⟨⟨by linarith [hu.1], hu1⟩, hud⟩
        rw [hne] at huS; exact huS
  choose s hsI hsclear using hchoice
  let lastIdx (i : Fin m) : Fin (L.component i).numVertices :=
    ⟨(L.component i).numVertices - 1, Nat.sub_lt (NeZero.pos _) one_pos⟩
  let compSub (i : Fin m) : SimplePolygon ℝ P :=
    (L.component i).insertVertex (lastIdx i)
      ((L.component i).toPolygon.edgePath ℝ (lastIdx i) (s i))
      ((L.component i).isSimple.insertVertex_edgePath (lastIdx i) (hsI i))
  have hbdy (i : Fin m) :
      (compSub i).toPolygon.boundary ℝ = (L.component i).toPolygon.boundary ℝ :=
    Polygon.boundary_insertVertex_edgePath _ (lastIdx i) (Ioo_subset_Icc_self (hsI i))
  let L_sub : PolygonalLink ℝ P m :=
    { component := compSub
      pairwiseDisjoint_boundary := fun i j hij ↦ by
        simp only [Function.onFun, hbdy]; exact L.pairwiseDisjoint_boundary hij }
  have hsupp : L_sub.support = L.support := by
    ext x; simp [PolygonalLink.mem_support_iff, L_sub, hbdy]
  have hdp : L_sub.doublePoints ℝ π = L.doublePoints ℝ π := by
    ext x; simp [PolygonalLink.mem_doublePoints, hsupp]
  have hπ_sub : IsRegularProjectionLink L_sub π := by
    refine ⟨fun i ↦ ?_, fun i j hij v x hx hvx ↦ ?_, fun x y z hx hy hz ↦ ?_⟩
    · change ((L.component i).toPolygon.insertVertex (lastIdx i)
        ((L.component i).toPolygon.edgePath ℝ (lastIdx i) (s i))).IsRegularProjection ℝ π
      rw [Polygon.isRegularProjection_insertVertex_edgePath_iff _ _ (Ioo_subset_Icc_self (hsI i))]
      refine ⟨hπ.component_regular i, fun hd ↦ hsclear i (s i) ⟨le_rfl, (hsI i).2.le⟩ ?_⟩
      obtain ⟨hx, y, hy, hne, hyx⟩ := Polygon.mem_doublePoints.mp hd
      exact L.mem_doublePoints.mpr
        ⟨L.mem_support_iff.mpr ⟨i, hx⟩, y, L.mem_support_iff.mpr ⟨i, hy⟩, hne, hyx⟩
    · rw [hbdy] at hx
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove (lastIdx i).succ v
      · simp only [L_sub, compSub, SimplePolygon.insertVertex_toPolygon,
          Polygon.insertVertex_apply_succ_self] at hvx
        have hs_mem : (L.component i).toPolygon.edgePath ℝ (lastIdx i) (s i) ∈
            (L.component i).toPolygon.boundary ℝ :=
          Polygon.mem_boundary_iff.mpr ⟨lastIdx i, s i, Ioo_subset_Icc_self (hsI i), rfl⟩
        refine hsclear i (s i) ⟨le_rfl, (hsI i).2.le⟩ (L.mem_doublePoints.mpr
          ⟨L.mem_support_iff.mpr ⟨i, hs_mem⟩,
            x, L.mem_support_iff.mpr ⟨j, hx⟩, fun hEq ↦ ?_, hvx.symm⟩)
        exact Set.disjoint_left.mp (L.pairwiseDisjoint_boundary hij) hs_mem (hEq ▸ hx)
      · simp only [L_sub, compSub, SimplePolygon.insertVertex_toPolygon,
          Polygon.insertVertex_apply_succAbove] at hvx
        exact hπ.vertex_not_mem_other hij k hx hvx
    · rw [hsupp] at hx hy hz; exact hπ.eq_or_eq_or_eq_of_apply_eq hx hy hz
  have hφ : ∀ i : Fin m, ∃ φ : ℝ → ℝ, StrictMono φ ∧
      ∀ t ∈ Ico (0 : ℝ) ((L.component i).numVertices : ℝ),
        φ t ∈ Ico (0 : ℝ) (((compSub i).numVertices : ℕ) : ℝ) ∧
        (compSub i).toPolygon.boundaryParam (φ t) = (L.component i).toPolygon.boundaryParam t ∧
        ∃ r : ℝ, 0 < r ∧
          (compSub i).toPolygon (finRotate _ (Polygon.edgeIndexAt _ (φ t))) -ᵥ
              (compSub i).toPolygon (Polygon.edgeIndexAt _ (φ t)) =
            r • ((L.component i).toPolygon (finRotate _ (Polygon.edgeIndexAt _ t)) -ᵥ
              (L.component i).toPolygon (Polygon.edgeIndexAt _ t)) := fun i ↦
    Polygon.exists_strictMono_boundaryParam_insertVertex_edgePath _ (lastIdx i) (hsI i)
  choose φ hφmono hφprop using hφ
  let toFun : ↥(toLex '' L.crossingVisits p₀ d) → ↥(toLex '' L_sub.crossingVisits p₀ d) :=
    fun v ↦ ⟨toLex ((ofLex v.val).1, φ (ofLex v.val).1 (ofLex v.val).2), by
      obtain ⟨u, hu, huv⟩ := v.2
      have hv : ofLex v.val ∈ L.crossingVisits p₀ d := by rwa [← huv, ofLex_toLex]
      rw [PolygonalLink.mem_crossingVisits] at hv
      obtain ⟨hI, hbp, -⟩ := hφprop (ofLex v.val).1 (ofLex v.val).2 hv.1
      refine ⟨((ofLex v.val).1, φ (ofLex v.val).1 (ofLex v.val).2),
        L_sub.mem_crossingVisits.mpr ⟨hI, ?_⟩, rfl⟩
      change (compSub _).toPolygon.boundaryParam (φ _ _) ∈ L_sub.doublePoints ℝ π
      rw [hbp, hdp]; exact hv.2⟩
  have hmono : StrictMono toFun := by
    intro v₁ v₂ hlt
    change Prod.Lex (· < ·) (· < ·) (ofLex (toFun v₁).val) (ofLex (toFun v₂).val)
    rcases (Prod.Lex.lt_iff.mp hlt) with h1 | ⟨h1, h2⟩
    · exact Prod.Lex.left _ _ h1
    · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, ?_⟩)
      dsimp only [toFun, ofLex_toLex]
      rw [← h1]
      exact hφmono _ h2
  have hsurj : Surjective toFun := by
    rintro ⟨w, ⟨⟨i, t'⟩, ht'cv, rfl⟩⟩
    obtain ⟨ht'I, ht'dp⟩ := L_sub.mem_crossingVisits.mp ht'cv
    have hx_mem : (compSub i).toPolygon.boundaryParam t' ∈ (L.component i).toPolygon.boundary ℝ :=
      hbdy i ▸ Polygon.boundaryParam_mem_boundary _ t'
    obtain ⟨t, htI, ht_eq⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hx_mem
    have hv_mem : (i, t) ∈ L.crossingVisits p₀ d :=
      L.mem_crossingVisits.mpr ⟨htI, by rw [ht_eq, ← hdp]; exact ht'dp⟩
    refine ⟨⟨toLex (i, t), ⟨(i, t), hv_mem, rfl⟩⟩, Subtype.ext ?_⟩
    obtain ⟨hφI, hφbp, -⟩ := hφprop i t htI
    have hteq : φ i t = t' := (compSub i).isSimple.injOn_boundaryParam hφI ht'I (hφbp.trans ht_eq)
    exact congrArg toLex (Prod.ext rfl hteq)
  let e : ↥(toLex '' L.crossingVisits p₀ d) ≃o ↥(toLex '' L_sub.crossingVisits p₀ d) :=
    StrictMono.orderIsoOfSurjective toFun hmono hsurj
  have he_val (v : ↥(toLex '' L.crossingVisits p₀ d)) :
      ofLex (e v).val = ((ofLex v.val).1, φ (ofLex v.val).1 (ofLex v.val).2) := rfl
  refine ⟨L_sub, hπ_sub, e, fun i ↦ ?_, fun i x hx hxdp ↦ ?_, fun _ ↦ rfl, fun v ↦ ?_, fun v ↦ ?_⟩
  · have h3 := (L.component i).isSimple.three_le
    change 4 ≤ (L.component i).numVertices + 1; omega
  · rw [hdp] at hxdp
    have hlast_eq : (⟨(L_sub.component i).numVertices - 1, Nat.sub_lt (NeZero.pos _) one_pos⟩ :
        Fin (L_sub.component i).numVertices) = (lastIdx i).succ := Fin.ext (by
      change (L.component i).numVertices + 1 - 1 = (L.component i).numVertices - 1 + 1
      have := (L.component i).isSimple.three_le; omega)
    rw [hlast_eq] at hx
    change x ∈ ((L.component i).toPolygon.insertVertex (lastIdx i)
      ((L.component i).toPolygon.edgePath ℝ (lastIdx i) (s i))).edgeSet ℝ (lastIdx i).succ at hx
    rw [Polygon.edgeSet_insertVertex_succ_self] at hx
    obtain ⟨t, htI, rfl⟩ := hx
    rw [Polygon.edgePath, AffineMap.lineMap_lineMap_left] at hxdp
    refine hsclear i (1 - (1 - t) * (1 - s i)) ⟨?_, ?_⟩ hxdp
    · nlinarith [htI.1, htI.2, (hsI i).1, (hsI i).2]
    · nlinarith [htI.1, htI.2, (hsI i).1, (hsI i).2]
  · obtain ⟨u, hu, huv⟩ := v.2
    have hv : ofLex v.val ∈ L.crossingVisits p₀ d := by rwa [← huv, ofLex_toLex]
    rw [PolygonalLink.mem_crossingVisits] at hv
    obtain ⟨-, hbp, -⟩ := hφprop (ofLex v.val).1 (ofLex v.val).2 hv.1
    change Polygon.projAlong ℝ p₀ d
      ((compSub (ofLex (e v).val).1).toPolygon.boundaryParam (ofLex (e v).val).2) = _
    rw [he_val v]; exact congrArg (Polygon.projAlong ℝ p₀ d) hbp
  · obtain ⟨u, hu, huv⟩ := v.2
    have hv : ofLex v.val ∈ L.crossingVisits p₀ d := by rwa [← huv, ofLex_toLex]
    rw [PolygonalLink.mem_crossingVisits] at hv
    obtain ⟨-, -, r, hr, hvec⟩ := hφprop (ofLex v.val).1 (ofLex v.val).2 hv.1
    refine ⟨r, hr, 0, ?_⟩
    dsimp only
    rw [zero_smul, add_zero]
    change (compSub (ofLex (e v).val).1).toPolygon
        (finRotate _ (Polygon.edgeIndexAt _ (ofLex (e v).val).2)) -ᵥ
      (compSub (ofLex (e v).val).1).toPolygon (Polygon.edgeIndexAt _ (ofLex (e v).val).2) = _
    rw [he_val v]; exact hvec

/-- **Ascending vertical lift**: every regular polygonal link projection admits a slab-separated
ascending lift with the same diagram planarity and crossing-free closing edges. -/
theorem exists_ascending_lift {m : ℕ} (L : PolygonalLink ℝ P m)
    {p₀ : P} {d : V} {b' : Basis (Fin 3) ℝ V} (hb' : b' 2 = d)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V) :
    ∃ (L' : PolygonalLink ℝ P m)
      (hπ' : IsRegularProjectionLink L' (Polygon.projAlong ℝ p₀ d)),
      ((L.toOrientedPDCode p₀ d hπ b).toPDCode.IsPlanar ↔
        (L'.toOrientedPDCode p₀ d hπ' b).toPDCode.IsPlanar) ∧
      (∀ i, 4 ≤ (L'.component i).numVertices) ∧
      (∀ (i : Fin m) (k : Fin (L'.component i).numVertices),
        adaptedCoord p₀ b' ((L'.component i).toPolygon k) 2 =
          4 * (i : ℝ) + (k : ℝ) / ((L'.component i).numVertices : ℝ)) ∧
      (∀ i, ∀ x ∈ (L'.component i).toPolygon.edgeSet ℝ
          ⟨(L'.component i).numVertices - 1, Nat.sub_lt (NeZero.pos _) one_pos⟩,
        ∀ y ∈ (L'.component i).toPolygon.boundary ℝ,
          Polygon.projAlong ℝ p₀ d y = Polygon.projAlong ℝ p₀ d x → y = x) := by
  obtain ⟨L_sub, hπ_sub, e_sub, h4, hclear, hcomp_sub, hproj_sub, hdir_sub⟩ :=
    exists_closingEdge_free_subdivision L hπ
  let π := ⇑(Polygon.projAlong ℝ p₀ d)
  let hfun (i : Fin m) (k : Fin (L_sub.component i).numVertices) : ℝ :=
    4 * (i : ℝ) + (k : ℝ) / ((L_sub.component i).numVertices : ℝ)
  let liftPoly (i : Fin m) : Polygon P (L_sub.component i).numVertices :=
    ⟨fun k ↦ setHeight p₀ d b' ((L_sub.component i).toPolygon k) (hfun i k)⟩
  have hlift_proj (i : Fin m) (k : Fin (L_sub.component i).numVertices) (u : ℝ) :
      π ((liftPoly i).edgePath ℝ k u) = π ((L_sub.component i).toPolygon.edgePath ℝ k u) := by
    rw [projAlong_eq_iff_adaptedCoord hb']
    simp only [Polygon.edgePath, adaptedCoord_lineMap, liftPoly, adaptedCoord_setHeight hb',
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), and_self]
  have hlift_bparam_proj (i : Fin m) (t : ℝ) :
      π ((liftPoly i).boundaryParam t) = π ((L_sub.component i).toPolygon.boundaryParam t) := by
    rw [Polygon.boundaryParam_eq_edgePath_edgeIndexAt,
      Polygon.boundaryParam_eq_edgePath_edgeIndexAt]
    exact hlift_proj i _ _
  have hlift_height (i : Fin m) (k : Fin (L_sub.component i).numVertices) (u : ℝ) :
      adaptedCoord p₀ b' ((liftPoly i).edgePath ℝ k u) 2 =
        AffineMap.lineMap (hfun i k) (hfun i (finRotate _ k)) u := by
    simp [Polygon.edgePath, adaptedCoord_lineMap, liftPoly, adaptedCoord_setHeight hb']
  have hfinRotate_val {n : ℕ} [NeZero n] (k : Fin n) (hk : k.1 + 1 < n) :
      (finRotate n k : ℕ) = k.1 + 1 := by
    rw [finRotate_apply, Fin.val_add]
    have h1 : (1 : Fin n).1 = 1 := Nat.mod_eq_of_lt (show 1 < n by omega)
    rw [h1, Nat.mod_eq_of_lt hk]
  have hlift_height_nonlast (i : Fin m) (k : Fin (L_sub.component i).numVertices)
      (hk : k.1 + 1 < (L_sub.component i).numVertices) (u : ℝ) :
      adaptedCoord p₀ b' ((liftPoly i).edgePath ℝ k u) 2 =
        4 * (i : ℝ) + ((k : ℝ) + u) / ((L_sub.component i).numVertices : ℝ) := by
    have hrot : (finRotate _ k : ℕ) = k.1 + 1 := hfinRotate_val k hk
    rw [hlift_height, AffineMap.lineMap_apply_module]
    dsimp only [hfun]
    rw [hrot, Nat.cast_add_one]
    ring
  have hlift_simple (i : Fin m) : (liftPoly i).IsSimple ℝ := by
    let p := (L_sub.component i).toPolygon
    let M := (L_sub.component i).numVertices
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    refine ⟨fun k hEq ↦ ?_, fun k₁ k₂ x hne hx₁ hx₂ ↦ ?_⟩
    · have hproj := congrArg π hEq
      change Polygon.projAlong ℝ p₀ d (setHeight p₀ d b' (p k) _) =
        Polygon.projAlong ℝ p₀ d (setHeight p₀ d b' (p (finRotate M k)) _) at hproj
      rw [projAlong_setHeight hb', projAlong_setHeight hb'] at hproj
      exact (L_sub.component i).isSimple.hasNondegenerateEdges k
        ((hπ_sub.component_regular i).eq_vertex_of_apply_eq k
          (p.apply_mem_boundary ℝ _) hproj.symm).symm
    · obtain ⟨u₁, hu₁, rfl⟩ := hx₁
      obtain ⟨u₂, hu₂, hx₂eq⟩ := hx₂
      let last : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) one_pos⟩
      have hclear_i (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (j : Fin M) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1)
          (hje : j ≠ last) (hp : π (p.edgePath ℝ last u) = π (p.edgePath ℝ j v)) :
          (j = finRotate M last ∧ u = 1 ∧ v = 0) ∨ (last = finRotate M j ∧ u = 0 ∧ v = 1) := by
        have hEqp : p.edgePath ℝ last u = p.edgePath ℝ j v := by
          by_contra hneq
          exact hclear i _ (Polygon.edgePath_mem_edgeSet last hu)
            (L_sub.mem_doublePoints.mpr
              ⟨L_sub.mem_support_iff.mpr ⟨i, Polygon.mem_boundary_iff.mpr ⟨last, u, hu, rfl⟩⟩,
                p.edgePath ℝ j v,
                L_sub.mem_support_iff.mpr ⟨i, Polygon.mem_boundary_iff.mpr ⟨j, v, hv, rfl⟩⟩,
                Ne.symm hneq, hp.symm⟩)
        rcases (L_sub.component i).isSimple.eq_vertex_of_mem_edgeSet hje.symm
            (Polygon.edgePath_mem_edgeSet last hu) (hEqp ▸ Polygon.edgePath_mem_edgeSet j hv) with
            ⟨hrot, hpt⟩ | ⟨hrot, hpt⟩
        · left
          have hu1 : u = 1 := AffineMap.lineMap_injective ℝ
            ((L_sub.component i).isSimple.hasNondegenerateEdges last)
            (hpt.trans (by rw [← hrot]; exact (AffineMap.lineMap_apply_one _ _).symm))
          have hv0 : v = 0 := AffineMap.lineMap_injective ℝ
            ((L_sub.component i).isSimple.hasNondegenerateEdges j)
            ((hEqp.symm.trans hpt).trans (AffineMap.lineMap_apply_zero _ _).symm)
          exact ⟨hrot, hu1, hv0⟩
        · right
          have hu0 : u = 0 := AffineMap.lineMap_injective ℝ
            ((L_sub.component i).isSimple.hasNondegenerateEdges last)
            (hpt.trans (AffineMap.lineMap_apply_zero _ _).symm)
          have hv1 : v = 1 := AffineMap.lineMap_injective ℝ
            ((L_sub.component i).isSimple.hasNondegenerateEdges j)
            ((hEqp.symm.trans hpt).trans
              (by rw [← hrot]; exact (AffineMap.lineMap_apply_one _ _).symm))
          exact ⟨hrot, hu0, hv1⟩
      by_cases h1 : k₁ = last
      · subst h1
        have hp : π (p.edgePath ℝ last u₁) = π (p.edgePath ℝ k₂ u₂) := by
          rw [← hlift_proj, ← hlift_proj]; exact congrArg π hx₂eq.symm
        rcases hclear_i u₁ hu₁ k₂ u₂ hu₂ hne.symm hp with ⟨rfl, rfl, rfl⟩ | ⟨hrot, rfl, rfl⟩
        · exact Or.inl ⟨rfl, AffineMap.lineMap_apply_one _ _⟩
        · exact Or.inr ⟨hrot, AffineMap.lineMap_apply_zero _ _⟩
      · by_cases h2 : k₂ = last
        · subst h2
          have hp : π (p.edgePath ℝ last u₂) = π (p.edgePath ℝ k₁ u₁) := by
            rw [← hlift_proj, ← hlift_proj]; exact congrArg π hx₂eq
          rcases hclear_i u₂ hu₂ k₁ u₁ hu₁ hne hp with ⟨rfl, rfl, rfl⟩ | ⟨hrot, rfl, rfl⟩
          · exact Or.inr ⟨rfl, AffineMap.lineMap_apply_zero _ _⟩
          · exact Or.inl ⟨hrot, (AffineMap.lineMap_apply_one _ _).trans (congrArg _ hrot.symm)⟩
        · have hk₁ : k₁.1 + 1 < M := by
            have := k₁.2; have : k₁.1 ≠ M - 1 := fun h ↦ h1 (Fin.ext h); omega
          have hk₂ : k₂.1 + 1 < M := by
            have := k₂.2; have : k₂.1 ≠ M - 1 := fun h ↦ h2 (Fin.ext h); omega
          have hz : adaptedCoord p₀ b' ((liftPoly i).edgePath ℝ k₂ u₂) 2 =
              adaptedCoord p₀ b' ((liftPoly i).edgePath ℝ k₁ u₁) 2 :=
            congrArg (fun q ↦ adaptedCoord p₀ b' q 2) hx₂eq
          rw [hlift_height_nonlast i k₁ hk₁ u₁, hlift_height_nonlast i k₂ hk₂ u₂] at hz
          have hku : (k₁.1 : ℝ) + u₁ = (k₂.1 : ℝ) + u₂ := by
            have : ((k₁.1 : ℝ) + u₁) / (M : ℝ) = ((k₂.1 : ℝ) + u₂) / (M : ℝ) := by linarith
            exact (div_left_inj₀ hMpos.ne').mp this
          rcases lt_or_gt_of_ne (fun h : k₁.1 = k₂.1 ↦ hne (Fin.ext h)) with hlt | hlt
          · have hk12 : k₂.1 = k₁.1 + 1 := by
              have hle : (k₂.1 : ℝ) ≤ (k₁.1 : ℝ) + 1 := by linarith [hu₁.2, hu₂.1]
              have : k₂.1 ≤ k₁.1 + 1 := by exact_mod_cast hle
              omega
            have hu1_eq : u₁ = 1 := by
              have : (k₂.1 : ℝ) = (k₁.1 : ℝ) + 1 := by exact_mod_cast hk12
              linarith [hu₁.2, hu₂.1]
            have hrot : k₂ = finRotate M k₁ := Fin.ext (hk12.trans (hfinRotate_val k₁ hk₁).symm)
            exact Or.inl ⟨hrot, by rw [hu1_eq, AffineMap.lineMap_apply_one, hrot]⟩
          · have hk21 : k₁.1 = k₂.1 + 1 := by
              have hle : (k₁.1 : ℝ) ≤ (k₂.1 : ℝ) + 1 := by linarith [hu₂.2, hu₁.1]
              have : k₁.1 ≤ k₂.1 + 1 := by exact_mod_cast hle
              omega
            have hu1_eq : u₁ = 0 := by
              have : (k₁.1 : ℝ) = (k₂.1 : ℝ) + 1 := by exact_mod_cast hk21
              linarith [hu₂.2, hu₁.1]
            have hrot : k₁ = finRotate M k₂ := Fin.ext (hk21.trans (hfinRotate_val k₂ hk₂).symm)
            exact Or.inr ⟨hrot, by rw [hu1_eq, AffineMap.lineMap_apply_zero]⟩
  have hlift_slab (i : Fin m) {x : P} (hx : x ∈ (liftPoly i).boundary ℝ) :
      4 * (i : ℝ) ≤ adaptedCoord p₀ b' x 2 ∧ adaptedCoord p₀ b' x 2 < 4 * (i : ℝ) + 1 := by
    obtain ⟨k, u, hu, rfl⟩ := Polygon.mem_boundary_iff.mp hx
    rw [hlift_height, AffineMap.lineMap_apply_module]
    have hMpos : (0 : ℝ) < ((L_sub.component i).numVertices : ℝ) :=
      Nat.cast_pos.mpr (NeZero.pos _)
    set a := (k : ℝ) / ((L_sub.component i).numVertices : ℝ)
    set c := ((finRotate _ k : ℕ) : ℝ) / ((L_sub.component i).numVertices : ℝ)
    have hlt1 : a < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast k.2)
    have hlt2 : c < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast (finRotate _ k).2)
    have hnn1 : 0 ≤ a := by positivity
    have hnn2 : 0 ≤ c := by positivity
    have hlin : (1 - u) • hfun i k + u • hfun i (finRotate _ k) =
        4 * (i : ℝ) + ((1 - u) * a + u * c) := by
      simp only [smul_eq_mul, hfun, a, c]; ring
    rw [hlin]
    constructor
    · nlinarith [hu.1, hu.2]
    · have : (1 - u) * a + u * c < (1 - u) * 1 + u * 1 := by
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · linarith
        · nlinarith [hu.2]
      linarith
  let compLift (i : Fin m) : SimplePolygon ℝ P :=
    ⟨(L_sub.component i).numVertices, liftPoly i, hlift_simple i⟩
  let L' : PolygonalLink ℝ P m :=
    { component := compLift
      pairwiseDisjoint_boundary := fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
        have hi := hlift_slab i hxi; have hj := hlift_slab j hxj
        rcases lt_or_gt_of_ne (fun h : i.1 = j.1 ↦ hij (Fin.ext h)) with hlt | hlt
        · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          linarith
        · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hlt
          linarith }
  have hparam_bij : ∀ x ∈ L'.support, ∃! v : Fin m × ℝ,
      v.2 ∈ Ico (0 : ℝ) ((L_sub.component v.1).numVertices : ℝ) ∧
      (liftPoly v.1).boundaryParam v.2 = x := by
    intro x hx
    obtain ⟨i, hxi⟩ := L'.mem_support_iff.mp hx
    obtain ⟨t, htI, rfl⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hxi
    refine ⟨(i, t), ⟨htI, rfl⟩, fun ⟨j, s⟩ ⟨hsI, hsEq⟩ ↦ ?_⟩
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (L'.pairwiseDisjoint_boundary hne)
        (Polygon.boundaryParam_mem_boundary _ t) (hsEq ▸ Polygon.boundaryParam_mem_boundary _ s)
    subst hij
    exact Prod.ext rfl ((hlift_simple i).injOn_boundaryParam hsI htI hsEq)
  have hdrop_inj : ∀ {i₁ i₂ : Fin m} {t₁ t₂ : ℝ},
      t₁ ∈ Ico (0 : ℝ) ((L_sub.component i₁).numVertices : ℝ) →
      t₂ ∈ Ico (0 : ℝ) ((L_sub.component i₂).numVertices : ℝ) →
      (L_sub.component i₁).toPolygon.boundaryParam t₁ =
        (L_sub.component i₂).toPolygon.boundaryParam t₂ →
      (liftPoly i₁).boundaryParam t₁ = (liftPoly i₂).boundaryParam t₂ := by
    intro i₁ i₂ t₁ t₂ ht₁ ht₂ heq
    have hij : i₁ = i₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (L_sub.pairwiseDisjoint_boundary hne)
        (Polygon.boundaryParam_mem_boundary _ t₁) (heq ▸ Polygon.boundaryParam_mem_boundary _ t₂)
    subst hij
    rw [(L_sub.component i₁).isSimple.injOn_boundaryParam ht₁ ht₂ heq]
  have hπ' : IsRegularProjectionLink L' π := by
    refine ⟨fun i ↦ ⟨fun x y z hx hy hz hxy hxz ↦ ?_, fun k x hx hxk ↦ ?_⟩,
      fun i j hij k x hx hkx ↦ ?_, fun x y z hx hy hz hxy hxz ↦ ?_⟩
    · obtain ⟨t₁, ht₁, rfl⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hx
      obtain ⟨t₂, ht₂, rfl⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hy
      obtain ⟨t₃, ht₃, rfl⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hz
      rw [hlift_bparam_proj, hlift_bparam_proj] at hxy hxz
      rcases (hπ_sub.component_regular i).eq_or_eq_or_eq_of_apply_eq
          (Polygon.boundaryParam_mem_boundary _ t₁) (Polygon.boundaryParam_mem_boundary _ t₂)
          (Polygon.boundaryParam_mem_boundary _ t₃) hxy hxz with h | h | h
      · exact Or.inl (hdrop_inj ht₁ ht₂ h)
      · exact Or.inr (Or.inl (hdrop_inj ht₁ ht₃ h))
      · exact Or.inr (Or.inr (hdrop_inj ht₂ ht₃ h))
    · obtain ⟨t, ht, rfl⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hx
      change π ((liftPoly i).boundaryParam t) = π ((liftPoly i) k) at hxk
      rw [← (liftPoly i).boundaryParam_natCast k, hlift_bparam_proj, hlift_bparam_proj,
        Polygon.boundaryParam_natCast] at hxk
      have hEq := (hπ_sub.component_regular i).eq_vertex_of_apply_eq k
        (Polygon.boundaryParam_mem_boundary _ t) hxk
      rw [← Polygon.boundaryParam_natCast] at hEq
      change (liftPoly i).boundaryParam t = (liftPoly i) k
      rw [← (liftPoly i).boundaryParam_natCast k]
      exact hdrop_inj ht ⟨Nat.cast_nonneg _, by exact_mod_cast k.2⟩ hEq
    · obtain ⟨t, ht, rfl⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hx
      change π ((liftPoly i) k) = π ((liftPoly j).boundaryParam t) at hkx
      rw [← (liftPoly i).boundaryParam_natCast k, hlift_bparam_proj, hlift_bparam_proj,
        Polygon.boundaryParam_natCast] at hkx
      exact hπ_sub.vertex_not_mem_other hij k (Polygon.boundaryParam_mem_boundary _ t) hkx
    · obtain ⟨⟨i₁, t₁⟩, ⟨ht₁, rfl⟩, -⟩ := hparam_bij x hx
      obtain ⟨⟨i₂, t₂⟩, ⟨ht₂, rfl⟩, -⟩ := hparam_bij y hy
      obtain ⟨⟨i₃, t₃⟩, ⟨ht₃, rfl⟩, -⟩ := hparam_bij z hz
      rw [hlift_bparam_proj, hlift_bparam_proj] at hxy hxz
      rcases hπ_sub.eq_or_eq_or_eq_of_apply_eq
          (L_sub.mem_support_iff.mpr ⟨i₁, Polygon.boundaryParam_mem_boundary _ t₁⟩)
          (L_sub.mem_support_iff.mpr ⟨i₂, Polygon.boundaryParam_mem_boundary _ t₂⟩)
          (L_sub.mem_support_iff.mpr ⟨i₃, Polygon.boundaryParam_mem_boundary _ t₃⟩)
          hxy hxz with h | h | h
      · exact Or.inl (hdrop_inj ht₁ ht₂ h)
      · exact Or.inr (Or.inl (hdrop_inj ht₁ ht₃ h))
      · exact Or.inr (Or.inr (hdrop_inj ht₂ ht₃ h))
  have hcv_eq : L'.crossingVisits p₀ d = L_sub.crossingVisits p₀ d := by
    ext ⟨i, t⟩
    simp only [PolygonalLink.mem_crossingVisits, PolygonalLink.mem_doublePoints]
    constructor
    · rintro ⟨htI, _, y, hy, hne, hpy⟩
      obtain ⟨⟨j, s⟩, ⟨hsI, rfl⟩, -⟩ := hparam_bij y hy
      refine ⟨htI, L_sub.mem_support_iff.mpr ⟨i, Polygon.boundaryParam_mem_boundary _ t⟩,
        (L_sub.component j).toPolygon.boundaryParam s,
        L_sub.mem_support_iff.mpr ⟨j, Polygon.boundaryParam_mem_boundary _ s⟩,
        fun hEq ↦ hne (hdrop_inj hsI htI hEq), ?_⟩
      change π ((L_sub.component j).toPolygon.boundaryParam s) =
        π ((L_sub.component i).toPolygon.boundaryParam t)
      rw [← hlift_bparam_proj j s, ← hlift_bparam_proj i t]
      exact hpy
    · rintro ⟨htI, _, y, hy, hne, hpy⟩
      obtain ⟨j, hjy⟩ := L_sub.mem_support_iff.mp hy
      obtain ⟨s, hsI, rfl⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hjy
      refine ⟨htI, L'.mem_support_iff.mpr ⟨i, Polygon.boundaryParam_mem_boundary _ t⟩,
        (liftPoly j).boundaryParam s,
        L'.mem_support_iff.mpr ⟨j, Polygon.boundaryParam_mem_boundary _ s⟩,
        fun hEq ↦ hne ?_, ?_⟩
      · have hij : j = i := by
          by_contra hne'
          exact Set.disjoint_left.mp (L'.pairwiseDisjoint_boundary hne')
            (Polygon.boundaryParam_mem_boundary _ s) (hEq ▸ Polygon.boundaryParam_mem_boundary _ t)
        subst hij
        rw [(hlift_simple j).injOn_boundaryParam hsI htI hEq]
      · change π ((liftPoly j).boundaryParam s) = π ((liftPoly i).boundaryParam t)
        rw [hlift_bparam_proj j s, hlift_bparam_proj i t]
        exact hpy
  let e_lift : ↥(toLex '' L_sub.crossingVisits p₀ d) ≃o ↥(toLex '' L'.crossingVisits p₀ d) :=
    Set.orderIsoOfEq _ _ (by rw [hcv_eq])
  let e_tot := e_sub.trans e_lift
  have hplanar_iff : (L.toOrientedPDCode p₀ d hπ b).toPDCode.IsPlanar ↔
      (L'.toOrientedPDCode p₀ d hπ' b).toPDCode.IsPlanar := by
    refine isPlanar_toOrientedPDCode_iff_of_crossingVisitsOrderIso hπ hπ' b e_tot
      (fun v ↦ hcomp_sub v) (fun v ↦ ?_) (fun v ↦ ?_)
    · change π ((liftPoly (ofLex (e_sub v).val).1).boundaryParam (ofLex (e_sub v).val).2) = _
      rw [hlift_bparam_proj]; exact hproj_sub v
    · obtain ⟨c, hc, r, hr⟩ := hdir_sub v
      let idx := Polygon.edgeIndexAt (L_sub.component (ofLex (e_sub v).val).1).numVertices
        (ofLex (e_sub v).val).2
      refine ⟨c, hc, r + ((hfun _ (finRotate _ idx) - adaptedCoord p₀ b'
          ((L_sub.component _).toPolygon (finRotate _ idx)) 2) -
        (hfun _ idx - adaptedCoord p₀ b' ((L_sub.component _).toPolygon idx) 2)), ?_⟩
      change setHeight p₀ d b' ((L_sub.component _).toPolygon (finRotate _ idx))
            (hfun _ (finRotate _ idx)) -ᵥ
          setHeight p₀ d b' ((L_sub.component _).toPolygon idx) (hfun _ idx) = _
      rw [setHeight_vsub_setHeight, hr, add_smul, add_assoc]
  refine ⟨L', hπ', hplanar_iff, h4, fun i k ↦ ?_, fun i x hx y hy hpy ↦ ?_⟩
  · change adaptedCoord p₀ b' (setHeight p₀ d b' ((L_sub.component i).toPolygon k) (hfun i k)) 2 = _
    rw [adaptedCoord_setHeight hb', Function.update_self]
  · obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨t, htI, rfl⟩ := Polygon.exists_mem_Ico_boundaryParam_eq hy
    let lastI : Fin (L_sub.component i).numVertices :=
      ⟨(L_sub.component i).numVertices - 1, Nat.sub_lt (NeZero.pos _) one_pos⟩
    change π ((liftPoly i).boundaryParam t) = π ((liftPoly i).edgePath ℝ lastI u) at hpy
    rw [hlift_bparam_proj, hlift_proj] at hpy
    have hEqp : (L_sub.component i).toPolygon.boundaryParam t =
        (L_sub.component i).toPolygon.edgePath ℝ lastI u := by
      by_contra hne
      exact hclear i _ (Polygon.edgePath_mem_edgeSet lastI hu)
        (L_sub.mem_doublePoints.mpr
          ⟨L_sub.mem_support_iff.mpr ⟨i, Polygon.mem_boundary_iff.mpr ⟨lastI, u, hu, rfl⟩⟩,
            (L_sub.component i).toPolygon.boundaryParam t,
            L_sub.mem_support_iff.mpr ⟨i, Polygon.boundaryParam_mem_boundary _ t⟩, hne, hpy⟩)
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · have hrot_last : (finRotate (L_sub.component i).numVertices lastI :
          Fin (L_sub.component i).numVertices) = 0 := Fin.ext (by
        have hM := h4 i
        rw [finRotate_apply, Fin.val_add]
        have h1 : (1 : Fin (L_sub.component i).numVertices).1 = 1 :=
          Nat.mod_eq_of_lt (show 1 < (L_sub.component i).numVertices by omega)
        rw [h1]
        change ((L_sub.component i).numVertices - 1 + 1) % (L_sub.component i).numVertices = 0
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
      have h0 : (L_sub.component i).toPolygon.edgePath ℝ lastI 1 =
          (L_sub.component i).toPolygon.boundaryParam (0 : ℝ) := by
        rw [Polygon.edgePath, AffineMap.lineMap_apply_one, hrot_last]
        simpa using ((L_sub.component i).toPolygon.boundaryParam_natCast 0).symm
      have ht0 : t = 0 := (L_sub.component i).isSimple.injOn_boundaryParam htI
        ⟨le_rfl, Nat.cast_pos.mpr (NeZero.pos _)⟩ (hEqp.trans h0)
      rw [ht0, AffineMap.lineMap_apply_one]
      change (liftPoly i).boundaryParam 0 = (liftPoly i) (finRotate _ lastI)
      rw [hrot_last]
      simpa using (liftPoly i).boundaryParam_natCast 0
    · have hlastI : ((lastI : ℕ) : ℝ) + u ∈ Ico (0 : ℝ) ((L_sub.component i).numVertices : ℝ) := by
        refine ⟨add_nonneg (Nat.cast_nonneg _) hu.1, ?_⟩
        have hM : ((lastI : ℕ) : ℝ) + 1 = ((L_sub.component i).numVertices : ℝ) := by
          have := h4 i; simp only [lastI]; exact_mod_cast Nat.sub_add_cancel (by omega)
        linarith
      rw [← Polygon.boundaryParam_natCast_add _ lastI hu] at hEqp
      rw [(L_sub.component i).isSimple.injOn_boundaryParam htI hlastI hEqp,
        Polygon.boundaryParam_natCast_add _ lastI hu]
      rfl


end PaperLib.KnotTheory
