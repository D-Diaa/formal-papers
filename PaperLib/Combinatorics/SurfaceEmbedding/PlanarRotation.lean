/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.SphereOrientability
public import PaperLib.Combinatorics.SurfaceEmbedding.Examples
public import PaperLib.Combinatorics.PlanarExtremal.StellarTriangulation

import PaperLib.Combinatorics.SurfaceEmbedding.Iso
import Mathlib.Tactic.FinCases

/-!
# Equivalence of Genus-Zero Surface Embeddings and Planar Rotation Systems

This module establishes the bidirectional bridge between genus-`0` closed 2-cell surface
embeddings (`SimpleGraph.SurfaceEmbedding`) and combinatorial planar rotation systems
(`SimpleGraph.PlanarRotation`):

1. **Genus-zero orientability and Euler characteristic**:
   - `TauCeti.SurfaceModel.isOrientable_of_genus_zero` and
     `TauCeti.SurfaceModel.eulerChar_eq_two_of_genus_zero`: every closed polygonal surface model
     of genus `0` is orientable and has Euler characteristic `2`.
   - `SimpleGraph.SurfaceEmbedding.isOrientable_of_genus_zero` and
     `SimpleGraph.SurfaceEmbedding.eulerChar_eq_two_of_genus_zero`.
2. **From genus-`0` surface embeddings to planar rotation systems**:
   - `SimpleGraph.SurfaceEmbedding.toPlanarRotation`: constructs a `G.PlanarRotation` from any
     genus-`0` embedding `Φ : G.SurfaceEmbedding` via `orientedSide σ` and `facePerm * edgePerm`.
   - `SimpleGraph.SurfaceEmbedding.toPlanarRotationFaceEquiv`: canonical bijection from `Φ.Face`
     to the `facePerm`-orbits of `Φ.toPlanarRotation hg`.
   - `SimpleGraph.SurfaceEmbedding.faceVertices_eq_of_sides_eq_three`: when `Φ.sides f = 3`,
     `Φ.faceVertices f = {d.fst, d.snd, ((Φ.toPlanarRotation hg).facePerm d).fst}` for any dart
     `d` in the corresponding orbit.
   - `SimpleGraph.SurfaceEmbedding.isTriangularRotation_toPlanarRotation`,
     `SimpleGraph.SurfaceEmbedding.isStrong_of_forall_sides_eq_three`,
     `SimpleGraph.SurfaceEmbedding.isWagnerPlanar_of_genus_zero`, and
     `SimpleGraph.SurfaceEmbedding.isTopologicallyPlanar_of_genus_zero`.
3. **From planar rotation systems to genus-`0` orientable surface embeddings**:
   - `SimpleGraph.PlanarRotation.toSurfaceEmbedding`: constructs an orientable genus-`0`
     `G.SurfaceEmbedding` with face type `Quotient (Equiv.Perm.SameCycle.setoid P.facePerm)`.
   - `SimpleGraph.PlanarRotation.isOrientable_toSurfaceEmbedding`,
     `SimpleGraph.PlanarRotation.genus_toSurfaceEmbedding`,
     `SimpleGraph.PlanarRotation.sides_toSurfaceEmbedding_eq_three`, and
     `SimpleGraph.PlanarRotation.faceVertices_toSurfaceEmbedding_eq`.
   - Concrete `[Nontrivial]` witness on `completeGraphFin4SurfaceEmbedding`.

## Main declarations

* `TauCeti.SurfaceModel.isOrientable_of_genus_zero`,
  `TauCeti.SurfaceModel.eulerChar_eq_two_of_genus_zero`.
* `SimpleGraph.SurfaceEmbedding.isOrientable_of_genus_zero`,
  `SimpleGraph.SurfaceEmbedding.eulerChar_eq_two_of_genus_zero`.
* `SimpleGraph.SurfaceEmbedding.toPlanarRotation`,
  `SimpleGraph.SurfaceEmbedding.toPlanarRotationFaceEquiv`,
  `SimpleGraph.SurfaceEmbedding.faceVertices_eq_of_sides_eq_three`,
  `SimpleGraph.SurfaceEmbedding.isTriangularRotation_toPlanarRotation`,
  `SimpleGraph.SurfaceEmbedding.isStrong_of_forall_sides_eq_three`,
  `SimpleGraph.SurfaceEmbedding.isWagnerPlanar_of_genus_zero`,
  `SimpleGraph.SurfaceEmbedding.isTopologicallyPlanar_of_genus_zero`.
* `SimpleGraph.PlanarRotation.toSurfaceEmbedding`,
  `SimpleGraph.PlanarRotation.isOrientable_toSurfaceEmbedding`,
  `SimpleGraph.PlanarRotation.genus_toSurfaceEmbedding`,
  `SimpleGraph.PlanarRotation.sides_toSurfaceEmbedding_eq_three`,
  `SimpleGraph.PlanarRotation.faceVertices_toSurfaceEmbedding_eq`,
  `SimpleGraph.isTriangularRotation_toPlanarRotation_completeGraphFin4`.
-/

public section

universe u v w

/-! ### 1. Genus-Zero Orientability and Euler Characteristic -/

namespace TauCeti.SurfaceModel

open PolygonalComplex

/-- Every closed polygonal surface model of genus `0` is orientable. -/
theorem isOrientable_of_genus_zero {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hg : S.genus = 0) : S.IsOrientable := by
  by_contra hno
  have hχ : S.eulerChar = 2 := by
    have h := eulerChar_eq_two_sub_genus hS hno
    rw [hg] at h
    simpa using h
  exact hno (isOrientable_of_eulerChar_eq_two S hS hχ)

/-- Every closed polygonal surface model of genus `0` has Euler characteristic `2`. -/
theorem eulerChar_eq_two_of_genus_zero {S : SurfaceModel.{u, v, w}} (hS : S.IsClosed)
    (hg : S.genus = 0) : S.eulerChar = 2 := by
  have h := eulerChar_eq_two_sub_two_mul_genus hS (isOrientable_of_genus_zero hS hg)
  rw [hg] at h
  simpa using h

end TauCeti.SurfaceModel

namespace SimpleGraph.SurfaceEmbedding

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-- Every closed 2-cell surface embedding of genus `0` is orientable. -/
theorem isOrientable_of_genus_zero {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) : Φ.IsOrientable := by
  rw [Φ.isOrientable_iff]
  rw [Φ.genus_def] at hg
  exact TauCeti.SurfaceModel.isOrientable_of_genus_zero Φ.toSurfaceModel_isClosed hg

/-- Every closed 2-cell surface embedding of genus `0` has Euler characteristic `2`. -/
theorem eulerChar_eq_two_of_genus_zero {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) : Φ.eulerChar = 2 := by
  rw [Φ.eulerChar_def]
  rw [Φ.genus_def] at hg
  exact TauCeti.SurfaceModel.eulerChar_eq_two_of_genus_zero Φ.toSurfaceModel_isClosed hg

end SimpleGraph.SurfaceEmbedding

/-! ### 2. From Genus-Zero Surface Embeddings to Planar Rotation Systems -/

namespace SimpleGraph

open Equiv Equiv.Perm TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

section SurfaceModelPermHelpers

private noncomputable def surfEdgePartner (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed)
    (c : S.Corner) : S.Corner :=
  (S.existsUnique_partner_corner hS c).choose

private lemma surfEdgePartner_ne (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed) (c : S.Corner) :
    surfEdgePartner S hS c ≠ c :=
  (S.existsUnique_partner_corner hS c).choose_spec.1.1

private lemma toGeomEdge_surfEdgePartner (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed)
    (c : S.Corner) :
    S.graph.toGeomEdge (S.outgoing (surfEdgePartner S hS c)) =
      S.graph.toGeomEdge (S.outgoing c) :=
  (S.existsUnique_partner_corner hS c).choose_spec.1.2

private lemma surfEdgePartner_eq_iff (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed)
    {c c' : S.Corner} :
    surfEdgePartner S hS c = c' ↔
      c' ≠ c ∧ S.graph.toGeomEdge (S.outgoing c') = S.graph.toGeomEdge (S.outgoing c) :=
  ⟨fun h ↦ h ▸ ⟨surfEdgePartner_ne S hS c, toGeomEdge_surfEdgePartner S hS c⟩,
    fun h ↦ ((S.existsUnique_partner_corner hS c).choose_spec.2 c' h).symm⟩

private lemma surfEdgePartner_surfEdgePartner (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed)
    (c : S.Corner) :
    surfEdgePartner S hS (surfEdgePartner S hS c) = c :=
  (surfEdgePartner_eq_iff S hS).mpr
    ⟨(surfEdgePartner_ne S hS c).symm, (toGeomEdge_surfEdgePartner S hS c).symm⟩

private noncomputable def surfEdgePerm (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed) :
    Perm S.Corner where
  toFun := surfEdgePartner S hS
  invFun := surfEdgePartner S hS
  left_inv := surfEdgePartner_surfEdgePartner S hS
  right_inv := surfEdgePartner_surfEdgePartner S hS

private def surfFacePerm (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) :
    Perm S.Corner where
  toFun c := cond (σ c.1) (S.nextCorner c) (S.prevCorner c)
  invFun c := cond (σ c.1) (S.prevCorner c) (S.nextCorner c)
  left_inv c := by cases h : σ c.1 <;> simp [h]
  right_inv c := by cases h : σ c.1 <;> simp [h]

private lemma surfFacePerm_of_true (S : SurfaceModel.{u, v, w}) {σ : S.Face → Bool}
    {c : S.Corner} (h : σ c.1 = true) : surfFacePerm S σ c = S.nextCorner c := by
  change cond (σ c.1) (S.nextCorner c) (S.prevCorner c) = _; rw [h]; rfl

private lemma surfFacePerm_of_false (S : SurfaceModel.{u, v, w}) {σ : S.Face → Bool}
    {c : S.Corner} (h : σ c.1 = false) : surfFacePerm S σ c = S.prevCorner c := by
  change cond (σ c.1) (S.nextCorner c) (S.prevCorner c) = _; rw [h]; rfl

private lemma surfFacePerm_fst (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) (c : S.Corner) :
    (surfFacePerm S σ c).1 = c.1 := by
  cases h : σ c.1
  · rw [surfFacePerm_of_false S h, S.prevCorner_fst]
  · rw [surfFacePerm_of_true S h, S.nextCorner_fst]

private lemma bijective_orientedSide (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed)
    {σ : S.Face → Bool}
    (hσ : ∀ c c' : S.Corner, c ≠ c' →
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
      S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c)) :
    Function.Bijective (S.orientedSide σ) := by
  classical
  have _ : Fintype S.Corner := Fintype.ofFinite S.Corner
  have _ : Fintype S.graph.E := Fintype.ofFinite S.graph.E
  refine (Fintype.bijective_iff_injective_and_card (S.orientedSide σ)).mpr ⟨?_, ?_⟩
  · intro c₁ c₂ heq
    by_contra hne
    have hgeom : S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) := by
      have h1 : S.graph.toGeomEdge (S.orientedSide σ c₁) = S.graph.toGeomEdge (S.outgoing c₁) := by
        cases h : σ c₁.1 <;> simp [h]
      have h2 : S.graph.toGeomEdge (S.orientedSide σ c₂) = S.graph.toGeomEdge (S.outgoing c₂) := by
        cases h : σ c₂.1 <;> simp [h]
      rw [← h1, ← h2, heq]
    have hrev := hσ c₁ c₂ hne hgeom
    rw [heq] at hrev
    exact S.graph.rev_ne _ hrev.symm
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hS.natCard_corner_eq_two_mul_geomEdge, S.natCard_dart_eq_two_mul_geomEdge]

private lemma orientedSide_surfEdgePerm (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed)
    {σ : S.Face → Bool}
    (hσ : ∀ c c' : S.Corner, c ≠ c' →
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
      S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c))
    (c : S.Corner) :
    S.orientedSide σ (surfEdgePerm S hS c) = S.graph.rev (S.orientedSide σ c) :=
  hσ c (surfEdgePartner S hS c) (surfEdgePartner_ne S hS c).symm
    (toGeomEdge_surfEdgePartner S hS c).symm

private lemma orbitCount_surfEdgePerm (S : SurfaceModel.{u, v, w}) (hS : S.IsClosed) :
    orbitCount (surfEdgePerm S hS) = Nat.card S.graph.GeomEdge := by
  rw [orbitCount_def]
  let f : Quotient (SameCycle.setoid (surfEdgePerm S hS)) → S.graph.GeomEdge :=
    Quotient.lift (fun c ↦ S.graph.toGeomEdge (S.outgoing c)) fun c₁ c₂ ⟨k, hk⟩ ↦ by
      have hstep : ∀ (n : ℤ) (c : S.Corner),
          S.graph.toGeomEdge (S.outgoing ((surfEdgePerm S hS ^ n) c)) =
            S.graph.toGeomEdge (S.outgoing c) := by
        intro n
        induction n using Int.induction_on with
        | zero => intro c; simp
        | succ m ih =>
          intro c
          rw [zpow_add, zpow_one, Perm.mul_apply, ih]
          exact toGeomEdge_surfEdgePartner S hS c
        | pred m ih =>
          intro c
          rw [zpow_sub, zpow_one, Perm.mul_apply, ih]
          exact toGeomEdge_surfEdgePartner S hS c
      rw [← hk, hstep k c₁]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun c₁ c₂ heq ↦ ?_) heq
    apply Quotient.sound
    change S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) at heq
    by_cases h : c₁ = c₂
    · subst h; exact SameCycle.refl _ _
    · exact ⟨1, by
        simp only [zpow_one]
        exact (surfEdgePartner_eq_iff S hS).mpr ⟨Ne.symm h, heq.symm⟩⟩
  · intro x
    obtain ⟨e, rfl⟩ := S.graph.toGeomEdge_surjective x
    obtain ⟨c, hc | hc⟩ := S.exists_outgoing_eq e
    · exact ⟨Quotient.mk _ c, by change S.graph.toGeomEdge (S.outgoing c) = _; rw [hc]⟩
    · exact ⟨Quotient.mk _ c, by
        change S.graph.toGeomEdge (S.outgoing c) = _; rw [hc, S.graph.toGeomEdge_rev]⟩

private lemma surfFacePerm_sameCycle_iff (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool)
    (c₁ c₂ : S.Corner) :
    (surfFacePerm S σ).SameCycle c₁ c₂ ↔ c₁.1 = c₂.1 := by
  have hfst : ∀ (n : ℤ) (c : S.Corner), ((surfFacePerm S σ ^ n) c).1 = c.1 := by
    intro n
    induction n using Int.induction_on with
    | zero => intro c; simp
    | succ m ih =>
      intro c
      rw [zpow_add, zpow_one, Perm.mul_apply, ih, surfFacePerm_fst]
    | pred m ih =>
      intro c
      rw [zpow_sub, zpow_one, Perm.mul_apply, ih]
      have hinv : ((surfFacePerm S σ)⁻¹ c).1 = c.1 := by
        have h := surfFacePerm_fst S σ ((surfFacePerm S σ)⁻¹ c)
        rw [Perm.inv_def, (surfFacePerm S σ).apply_symm_apply] at h
        exact h.symm
      exact hinv
  constructor
  · rintro ⟨k, rfl⟩; exact (hfst k c₁).symm
  · intro heq
    rcases c₁ with ⟨fa, i₁⟩
    rcases c₂ with ⟨fb, i₂⟩
    dsimp only at heq
    subst heq
    have hpow_nat : ∀ (k : ℕ) (i : Fin (S.sides fa)),
        ((surfFacePerm S σ) ^ k) ⟨fa, i⟩ =
          ⟨fa, ((cond (σ fa) (finRotate (S.sides fa)) (finRotate (S.sides fa)).symm) ^ k) i⟩ := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
        cases h : σ fa
        · simp only [Bool.cond_false]
          rw [surfFacePerm_of_false S h, S.prevCorner_def]
        · simp only [Bool.cond_true]
          rw [surfFacePerm_of_true S h, S.nextCorner_def]
    have hrot_trans : ∀ (n : ℕ) (hn : 0 < n) (a b : Fin n),
        ∃ k : ℕ, ((finRotate n) ^ k) a = b := by
      intro n hn a b
      have h1 : ∀ (k : ℕ) (x : Fin n), (((finRotate n) ^ k) x : ℕ) = (x.1 + k) % n := by
        intro k
        induction k with
        | zero => intro x; simp [Nat.mod_eq_of_lt x.2]
        | succ k ih =>
          intro x
          rw [pow_succ', Perm.mul_apply]
          have hfin : ∀ y : Fin n, (finRotate n y : ℕ) = (y.1 + 1) % n := fun y ↦ by
            have _ : NeZero n := ⟨hn.ne'⟩
            rw [finRotate_apply]
            simp [Fin.val_add]
          rw [hfin, ih x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      refine ⟨(n - a.1) + b.1, Fin.ext ?_⟩
      rw [h1, show a.1 + (n - a.1 + b.1) = n + b.1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt b.2]
    cases h : σ fa
    · obtain ⟨k, hk⟩ := hrot_trans (S.sides fa) (S.sides_pos fa) i₂ i₁
      refine ⟨k, ?_⟩
      rw [zpow_natCast, hpow_nat]
      simp only [h, Bool.cond_false]
      have hinv : ((finRotate (S.sides fa)).symm ^ k) i₁ = i₂ := by
        rw [← hk]
        change ((finRotate (S.sides fa))⁻¹ ^ k) (((finRotate (S.sides fa)) ^ k) i₂) = i₂
        rw [inv_pow, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      rw [hinv]
    · obtain ⟨k, hk⟩ := hrot_trans (S.sides fa) (S.sides_pos fa) i₁ i₂
      exact ⟨k, by rw [zpow_natCast, hpow_nat]; simp [h, hk]⟩

private lemma orbitCount_surfFacePerm (S : SurfaceModel.{u, v, w}) (σ : S.Face → Bool) :
    orbitCount (surfFacePerm S σ) = Nat.card S.Face := by
  rw [orbitCount_def]
  let f : Quotient (SameCycle.setoid (surfFacePerm S σ)) → S.Face :=
    Quotient.lift (fun c ↦ c.1) fun _ _ h ↦ (surfFacePerm_sameCycle_iff S σ _ _).mp h
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun c₁ c₂ heq ↦ ?_) heq
    exact Quotient.sound ((surfFacePerm_sameCycle_iff S σ c₁ c₂).mpr heq)
  · exact fun fa ↦ ⟨Quotient.mk _ ⟨fa, ⟨0, S.sides_pos fa⟩⟩, rfl⟩

private lemma src_orientedSide_surfFacePerm_mul_surfEdgePerm (S : SurfaceModel.{u, v, w})
    (hS : S.IsClosed) {σ : S.Face → Bool}
    (hσ : ∀ c c' : S.Corner, c ≠ c' →
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
      S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c))
    (c : S.Corner) :
    S.graph.src (S.orientedSide σ ((surfFacePerm S σ * surfEdgePerm S hS) c)) =
      S.graph.src (S.orientedSide σ c) := by
  set c' := surfEdgePerm S hS c
  have hc' : S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c) :=
    orientedSide_surfEdgePerm S hS hσ c
  change S.graph.src (S.orientedSide σ (surfFacePerm S σ c')) = _
  cases h : σ c'.1
  · have hout : S.outgoing c' = S.orientedSide σ c :=
      S.graph.rev_injective (by simpa [h] using hc')
    rw [surfFacePerm_of_false S h, S.orientedSide_of_eq_false (by simpa using h),
      ← S.incoming_eq_outgoing_prevCorner, S.graph.src_rev, S.tgt_incoming,
      ← S.src_outgoing, hout]
  · have hout : S.outgoing c' = S.graph.rev (S.orientedSide σ c) := by simpa [h] using hc'
    rw [surfFacePerm_of_true S h, S.orientedSide_of_eq_true (by simpa using h),
      S.src_outgoing, ← S.tgt_outgoing, hout, S.graph.tgt_rev]

private lemma sameCycle_surfFacePerm_mul_surfEdgePerm_of_src_eq (S : SurfaceModel.{u, v, w})
    (hS : S.IsClosed) {σ : S.Face → Bool}
    (hσ : ∀ c c' : S.Corner, c ≠ c' →
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
      S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c))
    {c₁ c₂ : S.Corner}
    (heq : S.graph.src (S.orientedSide σ c₁) = S.graph.src (S.orientedSide σ c₂)) :
    (surfFacePerm S σ * surfEdgePerm S hS).SameCycle c₁ c₂ := by
  let ψ := surfFacePerm S σ * surfEdgePerm S hS
  have hbij := bijective_orientedSide S hS hσ
  have hsame_corner : ∀ (k d₁ d₂ : S.Corner),
      S.orientedSide σ d₁ = S.outgoing k →
      S.orientedSide σ d₂ = S.graph.rev (S.incoming k) →
      ψ.SameCycle d₁ d₂ := by
    intro k d₁ d₂ h₁ h₂
    cases h : σ k.1
    · have hd2 : d₂ = S.prevCorner k := hbij.1 <| by
        rw [h₂, S.orientedSide_of_eq_false (by simpa using h), ← S.incoming_eq_outgoing_prevCorner]
      have hd1 : surfEdgePerm S hS d₁ = k := hbij.1 <| by
        rw [orientedSide_surfEdgePerm S hS hσ d₁, h₁, S.orientedSide_of_eq_false h]
      refine ⟨1, ?_⟩
      simp only [zpow_one]
      change surfFacePerm S σ (surfEdgePerm S hS d₁) = d₂
      rw [hd1, hd2, surfFacePerm_of_false S h]
    · have hd1 : d₁ = k := hbij.1 <| by rw [h₁, S.orientedSide_of_eq_true h]
      have hd2 : surfEdgePerm S hS d₂ = S.prevCorner k := hbij.1 <| by
        rw [orientedSide_surfEdgePerm S hS hσ d₂, h₂, S.graph.rev_rev,
          S.orientedSide_of_eq_true (by simpa using h), ← S.incoming_eq_outgoing_prevCorner]
      refine ⟨-1, ?_⟩
      rw [zpow_neg, zpow_one, Perm.inv_eq_iff_eq]
      symm
      change surfFacePerm S σ (surfEdgePerm S hS d₂) = d₁
      rw [hd2, hd1, surfFacePerm_of_true S (by simpa using h), S.nextCorner_prevCorner]
  set v := S.graph.src (S.orientedSide σ c₁)
  obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
  obtain ⟨-, hpre⟩ := (S.vertexLink v).connected_iff.mp hconn
  obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp hpre
    ⟨S.orientedSide σ c₁, rfl⟩ ⟨S.orientedSide σ c₂, heq.symm⟩
  have hpath : ∀ (a b : (S.vertexLink v).V) (q : (S.vertexLink v).Path a b)
      (ca cb : S.Corner), S.orientedSide σ ca = a.1 → S.orientedSide σ cb = b.1 →
      ψ.SameCycle ca cb := by
    intro a b q
    induction q with
    | nil => intro ca cb ha hb; rw [hbij.1 (ha.trans hb.symm)]
    | @cons x y q d ih =>
      intro ca cb ha hb
      obtain ⟨⟨⟨k, hk⟩, b0⟩, hsrc, htgt⟩ := d
      have hsrc' : ((S.vertexLink v).src (⟨k, hk⟩, b0)).1 = x.1 := congrArg Subtype.val hsrc
      have htgt' : ((S.vertexLink v).src (⟨k, hk⟩, !b0)).1 = y.1 := congrArg Subtype.val htgt
      obtain ⟨cx, hcx⟩ := hbij.2 x.1
      have h1 := ih ca cx ha hcx
      cases b0
      · simp only [vertexLink_src_false, Bool.not_false, vertexLink_src_true] at hsrc' htgt'
        exact h1.trans (hsame_corner k cb cx (hb.trans htgt'.symm) (hcx.trans hsrc'.symm)).symm
      · simp only [vertexLink_src_true, Bool.not_true, vertexLink_src_false] at hsrc' htgt'
        exact h1.trans (hsame_corner k cx cb (hcx.trans hsrc'.symm) (hb.trans htgt'.symm))
  exact hpath _ _ p c₁ c₂ rfl rfl

private lemma orbitCount_surfFacePerm_mul_surfEdgePerm (S : SurfaceModel.{u, v, w})
    (hS : S.IsClosed) {σ : S.Face → Bool}
    (hσ : ∀ c c' : S.Corner, c ≠ c' →
      S.graph.toGeomEdge (S.outgoing c) = S.graph.toGeomEdge (S.outgoing c') →
      S.orientedSide σ c' = S.graph.rev (S.orientedSide σ c)) :
    orbitCount (surfFacePerm S σ * surfEdgePerm S hS) = Nat.card S.graph.V := by
  let ψ := surfFacePerm S σ * surfEdgePerm S hS
  rw [orbitCount_def]
  let f : Quotient (SameCycle.setoid ψ) → S.graph.V :=
    Quotient.lift (fun c ↦ S.graph.src (S.orientedSide σ c)) fun c₁ c₂ ⟨k, hk⟩ ↦ by
      have hstep : ∀ (n : ℤ) (c : S.Corner),
          S.graph.src (S.orientedSide σ ((ψ ^ n) c)) = S.graph.src (S.orientedSide σ c) := by
        intro n
        induction n using Int.induction_on with
        | zero => intro c; simp
        | succ m ih =>
          intro c
          rw [zpow_add, zpow_one, Perm.mul_apply, ih]
          exact src_orientedSide_surfFacePerm_mul_surfEdgePerm S hS hσ c
        | pred m ih =>
          intro c
          rw [zpow_sub, zpow_one, Perm.mul_apply, ih]
          have h1 := (src_orientedSide_surfFacePerm_mul_surfEdgePerm S hS hσ (ψ⁻¹ c)).symm
          have h2 : (surfFacePerm S σ * surfEdgePerm S hS) (ψ⁻¹ c) = c := by
            change ψ (ψ⁻¹ c) = c
            rw [Perm.inv_def, ψ.apply_symm_apply]
          rwa [h2] at h1
      rw [← hk, hstep k c₁]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun c₁ c₂ heq ↦ ?_) heq
    exact Quotient.sound (sameCycle_surfFacePerm_mul_surfEdgePerm_of_src_eq S hS hσ heq)
  · intro v
    obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
    obtain ⟨⟨⟨e, he⟩⟩, -⟩ := (S.vertexLink v).connected_iff.mp hconn
    obtain ⟨c, hc⟩ := (bijective_orientedSide S hS hσ).2 e
    exact ⟨Quotient.mk _ c, by change S.graph.src (S.orientedSide σ c) = v; rw [hc, he]⟩

private lemma sameCycle_permCongr_iff {α β : Type*} (e : α ≃ β) (π : Perm α) (x y : α) :
    (e.permCongr π).SameCycle (e x) (e y) ↔ π.SameCycle x y := by
  have hzpow : ∀ (k : ℤ) (a : α), ((e.permCongr π) ^ k) (e a) = e ((π ^ k) a) := fun k a ↦ by
    have h' : (e.permCongr π) ^ k = e.permCongr (π ^ k) := by
      simpa only [permCongrHom_coe] using (map_zpow e.permCongrHom π k).symm
    rw [h', permCongr_apply, e.symm_apply_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective ((hzpow k x).symm.trans hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, (hzpow k x).trans (congrArg e hk)⟩⟩

private lemma minimalPeriod_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) (y : β) :
    Function.minimalPeriod (e.permCongr σ) y = Function.minimalPeriod σ (e.symm y) := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hz : e.permCongr (σ ^ n) = (e.permCongr σ) ^ n := by
    simpa only [permCongrHom_coe] using map_pow e.permCongrHom σ n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, ← hz, permCongr_apply]
  exact ⟨fun h ↦ e.injective (by rwa [e.apply_symm_apply]),
    fun h ↦ by rw [h, e.apply_symm_apply]⟩

private lemma minimalPeriod_eq_three_of_step {α : Type*} {σ : Perm α} {x y z : α}
    (hxy : σ x = y) (hyz : σ y = z) (hzx : σ z = x) (hne : x ≠ y) :
    Function.minimalPeriod σ x = 3 := by
  have hper : Function.IsPeriodicPt σ 3 x := by
    change σ (σ (σ x)) = x
    rw [hxy, hyz, hzx]
  have hdvd : Function.minimalPeriod σ x ∣ 3 := hper.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by decide, hper⟩
  have hne1 : Function.minimalPeriod σ x ≠ 1 := by
    intro h1
    have hfix : (σ ^ Function.minimalPeriod σ x) x = x := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := σ) (x := x)
    rw [h1, pow_one] at hfix
    exact hne (hfix.symm.trans hxy)
  have hle : Function.minimalPeriod σ x ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  rcases (by omega : Function.minimalPeriod σ x = 2 ∨ Function.minimalPeriod σ x = 3) with h2 | h3
  · exfalso; rw [h2] at hdvd; omega
  · exact h3

private lemma finRotate_three_cases {m : ℕ} (hm : m = 3) (i : Fin m) :
    finRotate m (finRotate m i) = (finRotate m).symm i ∧
      finRotate m i ≠ i ∧
      (finRotate m).symm i ≠ i ∧
      ∀ x : Fin m, x = i ∨ x = finRotate m i ∨ x = (finRotate m).symm i := by
  subst hm
  refine ⟨?_, ?_, ?_, fun x ↦ ?_⟩
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases i <;> fin_cases x <;> decide

end SurfaceModelPermHelpers

namespace SurfaceEmbedding

section ToPlanarRotation

variable {V : Type u} {G : SimpleGraph V}

private noncomputable def orientFn (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) :
    Φ.toSurfaceModel.Face → Bool :=
  ((PolygonalComplex.isOrientable_iff Φ.toSurfaceModel.toPolygonalComplex).mp
    ((Φ.isOrientable_iff).mp (Φ.isOrientable_of_genus_zero hg))).choose

private lemma orientFn_spec (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) :
    ∀ c c' : Φ.toSurfaceModel.Corner, c ≠ c' →
      Φ.toSurfaceModel.graph.toGeomEdge (Φ.toSurfaceModel.outgoing c) =
        Φ.toSurfaceModel.graph.toGeomEdge (Φ.toSurfaceModel.outgoing c') →
      Φ.toSurfaceModel.orientedSide (orientFn Φ hg) c' =
        Φ.toSurfaceModel.graph.rev (Φ.toSurfaceModel.orientedSide (orientFn Φ hg) c) :=
  ((PolygonalComplex.isOrientable_iff Φ.toSurfaceModel.toPolygonalComplex).mp
    ((Φ.isOrientable_iff).mp (Φ.isOrientable_of_genus_zero hg))).choose_spec

private noncomputable def orientedCornerEquiv (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) : Φ.toSurfaceModel.Corner ≃ G.Dart :=
  Equiv.ofBijective (Φ.toSurfaceModel.orientedSide (orientFn Φ hg))
    (bijective_orientedSide Φ.toSurfaceModel Φ.toSurfaceModel_isClosed (orientFn_spec Φ hg))

private noncomputable def orientedRevCornerEquiv (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) : Φ.toSurfaceModel.Corner ≃ G.Dart :=
  (orientedCornerEquiv Φ hg).trans (dartRev G)

private lemma orientedCornerEquiv_surfEdgePerm (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) :
    (orientedCornerEquiv Φ hg).permCongr
        (surfEdgePerm Φ.toSurfaceModel Φ.toSurfaceModel_isClosed) = dartRev G := by
  apply Perm.ext
  intro d
  set eCD := orientedCornerEquiv Φ hg
  change eCD (surfEdgePerm Φ.toSurfaceModel Φ.toSurfaceModel_isClosed (eCD.symm d)) = d.symm
  have h1 := orientedSide_surfEdgePerm Φ.toSurfaceModel Φ.toSurfaceModel_isClosed
    (orientFn_spec Φ hg) (eCD.symm d)
  change eCD (surfEdgePerm Φ.toSurfaceModel Φ.toSurfaceModel_isClosed (eCD.symm d)) =
    (eCD (eCD.symm d)).symm at h1
  rw [h1, eCD.apply_symm_apply]

/-- The planar rotation system `G.PlanarRotation` induced by a genus-`0` closed 2-cell surface
embedding `Φ : G.SurfaceEmbedding`. -/
noncomputable def toPlanarRotation (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) :
    G.PlanarRotation :=
  let S := Φ.toSurfaceModel
  let hS := Φ.toSurfaceModel_isClosed
  let σ := orientFn Φ hg
  let hσ := orientFn_spec Φ hg
  let eCD := orientedCornerEquiv Φ hg
  let α := surfEdgePerm S hS
  let φ := surfFacePerm S σ
  { rot := eCD.permCongr (φ * α)
    fst_rot := fun d ↦ by
      have hsrc := src_orientedSide_surfFacePerm_mul_surfEdgePerm S hS hσ (eCD.symm d)
      have heq : eCD (eCD.symm d) = d := eCD.apply_symm_apply d
      change (eCD ((φ * α) (eCD.symm d))).fst = d.fst
      conv_rhs => rw [← heq]
      exact hsrc
    sameCycle_of_fst_eq := fun d₁ d₂ hfst ↦ by
      have h1 : eCD (eCD.symm d₁) = d₁ := eCD.apply_symm_apply d₁
      have h2 : eCD (eCD.symm d₂) = d₂ := eCD.apply_symm_apply d₂
      have heq : S.graph.src (S.orientedSide σ (eCD.symm d₁)) =
          S.graph.src (S.orientedSide σ (eCD.symm d₂)) := by
        change (eCD (eCD.symm d₁)).fst = (eCD (eCD.symm d₂)).fst
        rw [h1, h2, hfst]
      have hsc := sameCycle_surfFacePerm_mul_surfEdgePerm_of_src_eq S hS hσ heq
      have hc := (sameCycle_permCongr_iff eCD (φ * α) (eCD.symm d₁) (eCD.symm d₂)).mpr hsc
      rwa [h1, h2] at hc
    euler_eq_two := by
      have hrot : orbitCount (eCD.permCongr (φ * α)) = Nat.card V := by
        rw [Equiv.orbitCount_permCongr]
        exact orbitCount_surfFacePerm_mul_surfEdgePerm S hS hσ
      have hrev : orbitCount (dartRev G) = Nat.card S.graph.GeomEdge := by
        rw [← orientedCornerEquiv_surfEdgePerm Φ hg, Equiv.orbitCount_permCongr,
          orbitCount_surfEdgePerm S hS]
      have hface : orbitCount (dartRev G * eCD.permCongr (φ * α)) = Nat.card Φ.Face := by
        rw [← orientedCornerEquiv_surfEdgePerm Φ hg, ← permCongr_mul, Equiv.orbitCount_permCongr]
        have hconj : α * (φ * α) = α * φ * α⁻¹ := by
          have hα : α⁻¹ = α := by
            apply Perm.ext
            intro c
            rw [Perm.inv_eq_iff_eq]
            exact (surfEdgePartner_surfEdgePartner S hS c).symm
          rw [hα, mul_assoc]
        rw [hconj, orbitCount_conj, orbitCount_surfFacePerm S σ]
        rfl
      have hdart : Nat.card G.Dart = 2 * Nat.card S.graph.GeomEdge :=
        S.natCard_dart_eq_two_mul_geomEdge
      have hχ : (Nat.card V : ℤ) - Nat.card S.graph.GeomEdge + Nat.card Φ.Face = 2 := by
        have h := Φ.eulerChar_eq_two_of_genus_zero hg
        rwa [Φ.eulerChar_def, S.eulerChar_def] at h
      rw [hrot, hrev, hface, hdart]
      omega }

private lemma toPlanarRotation_facePerm (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) :
    (Φ.toPlanarRotation hg).facePerm =
      (orientedRevCornerEquiv Φ hg).permCongr
        (surfFacePerm Φ.toSurfaceModel (orientFn Φ hg)) := by
  let S := Φ.toSurfaceModel
  let σ := orientFn Φ hg
  let eCD := orientedCornerEquiv Φ hg
  let eRev := orientedRevCornerEquiv Φ hg
  let α := surfEdgePerm S Φ.toSurfaceModel_isClosed
  let φ := surfFacePerm S σ
  apply Perm.ext
  intro d
  change ((Φ.toPlanarRotation hg).rot d).symm = eRev (φ (eRev.symm d))
  have hsym : eRev.symm d = α (eCD.symm d) := by
    apply eCD.injective
    have hrev : eRev.symm d = eCD.symm d.symm := rfl
    rw [hrev, eCD.apply_symm_apply]
    have h2 : eCD (α (eCD.symm d)) = (eCD (eCD.symm d)).symm :=
      orientedSide_surfEdgePerm S Φ.toSurfaceModel_isClosed (orientFn_spec Φ hg) (eCD.symm d)
    rw [eCD.apply_symm_apply] at h2
    exact h2.symm
  change (eCD (φ (α (eCD.symm d)))).symm = (eCD (φ (eRev.symm d))).symm
  rw [hsym]

/-- Canonical equivalence between the faces of a genus-`0` surface embedding `Φ` and the
`facePerm`-orbits of its induced planar rotation system `Φ.toPlanarRotation hg`. -/
noncomputable def toPlanarRotationFaceEquiv (Φ : G.SurfaceEmbedding.{u, w})
    (hg : Φ.genus = 0) :
    Φ.Face ≃ Quotient (SameCycle.setoid (Φ.toPlanarRotation hg).facePerm) := by
  let P := Φ.toPlanarRotation hg
  let S := Φ.toSurfaceModel
  let eRev := orientedRevCornerEquiv Φ hg
  let corner0 (f : S.Face) : S.Corner := ⟨f, ⟨0, S.sides_pos f⟩⟩
  have hsame : ∀ c₁ c₂ : S.Corner,
      P.facePerm.SameCycle (eRev c₁) (eRev c₂) ↔ c₁.1 = c₂.1 := fun c₁ c₂ ↦ by
    change (Φ.toPlanarRotation hg).facePerm.SameCycle (eRev c₁) (eRev c₂) ↔ c₁.1 = c₂.1
    rw [toPlanarRotation_facePerm Φ hg, sameCycle_permCongr_iff, surfFacePerm_sameCycle_iff]
  refine Equiv.ofBijective
    (fun f : Φ.Face ↦ Quotient.mk (SameCycle.setoid P.facePerm) (eRev (corner0 f)))
    ⟨?_, ?_⟩
  · intro f₁ f₂ heq
    exact (hsame (corner0 f₁) (corner0 f₂)).mp (Quotient.exact heq)
  · intro q
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    refine ⟨(eRev.symm d).1, Quotient.sound ?_⟩
    have hd : d = eRev (eRev.symm d) := (eRev.apply_symm_apply d).symm
    conv_rhs => rw [hd]
    exact (hsame (corner0 (eRev.symm d).1) (eRev.symm d)).mpr rfl

/-- The number of `facePerm`-orbits of `Φ.toPlanarRotation hg` equals `Nat.card Φ.Face`. -/
@[simp, grind =]
theorem orbitCount_facePerm_toPlanarRotation (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) :
    orbitCount (Φ.toPlanarRotation hg).facePerm = Nat.card Φ.Face := by
  rw [orbitCount_def]
  exact Nat.card_congr (Φ.toPlanarRotationFaceEquiv hg).symm

/-- For a triangular face `f` (`Φ.sides f = 3`) in a genus-`0` surface embedding `Φ`, any dart `d`
in the corresponding `facePerm`-orbit of `Φ.toPlanarRotation hg` recovers the face vertex set as
`{d.fst, d.snd, ((Φ.toPlanarRotation hg).facePerm d).fst}`. -/
theorem faceVertices_eq_of_sides_eq_three (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    {f : Φ.Face} (hf : Φ.sides f = 3) {d : G.Dart}
    (hd : Quotient.mk (SameCycle.setoid (Φ.toPlanarRotation hg).facePerm) d =
      Φ.toPlanarRotationFaceEquiv hg f) :
    Φ.faceVertices f = {d.fst, d.snd, ((Φ.toPlanarRotation hg).facePerm d).fst} := by
  let S := Φ.toSurfaceModel
  let σ := orientFn Φ hg
  let eRev := orientedRevCornerEquiv Φ hg
  let φ := surfFacePerm S σ
  let fS : S.Face := f
  have hfS : S.sides fS = 3 := hf
  have hfp : (Φ.toPlanarRotation hg).facePerm = eRev.permCongr φ :=
    toPlanarRotation_facePerm Φ hg
  have hf_eq : (eRev.symm d).1 = fS := by
    have hq : Quotient.mk (SameCycle.setoid (Φ.toPlanarRotation hg).facePerm) d =
        Quotient.mk (SameCycle.setoid (Φ.toPlanarRotation hg).facePerm)
          (eRev ⟨fS, ⟨0, S.sides_pos fS⟩⟩) := hd
    have hsc : (Φ.toPlanarRotation hg).facePerm.SameCycle (eRev (eRev.symm d))
        (eRev ⟨fS, ⟨0, S.sides_pos fS⟩⟩) := by
      have hd_eq : d = eRev (eRev.symm d) := (eRev.apply_symm_apply d).symm
      rw [← hd_eq]
      exact Quotient.exact hq
    rw [hfp, sameCycle_permCongr_iff, surfFacePerm_sameCycle_iff] at hsc
    exact hsc
  obtain ⟨i, hc_eq⟩ : ∃ i : Fin (S.sides fS), eRev.symm d = ⟨fS, i⟩ := by
    rcases hc : eRev.symm d with ⟨f', i'⟩
    have hf'_eq : f' = fS := by rw [hc] at hf_eq; exact hf_eq
    subst hf'_eq
    exact ⟨i', rfl⟩
  have hd_val : d = (S.orientedSide σ ⟨fS, i⟩).symm := by
    have h := congrArg eRev hc_eq
    rw [eRev.apply_symm_apply] at h
    exact h
  have hfd_val : (Φ.toPlanarRotation hg).facePerm d = (S.orientedSide σ (φ ⟨fS, i⟩)).symm := by
    rw [hfp, permCongr_apply, hc_eq]
    rfl
  obtain ⟨hrot2, _, _, hcases⟩ := finRotate_three_cases hfS i
  let fv (j : Fin (S.sides fS)) : V := (S.side fS j).fst
  have htgt (j : Fin (S.sides fS)) : (S.side fS j).snd = fv (finRotate (S.sides fS) j) :=
    Φ.tgt_side f j
  have h3_eq : (d.fst = fv (finRotate (S.sides fS) i) ∧
        d.snd = fv i ∧
        ((Φ.toPlanarRotation hg).facePerm d).fst = fv ((finRotate (S.sides fS)).symm i)) ∨
      (d.fst = fv i ∧
        d.snd = fv (finRotate (S.sides fS) i) ∧
        ((Φ.toPlanarRotation hg).facePerm d).fst = fv ((finRotate (S.sides fS)).symm i)) := by
    cases hσ : σ fS
    · right
      have hd' : d = S.side fS i := by
        rw [hd_val, S.orientedSide_of_eq_false hσ, S.outgoing_def]
        exact Dart.symm_symm _
      have hφ : φ ⟨fS, i⟩ = ⟨fS, (finRotate (S.sides fS)).symm i⟩ := by
        rw [surfFacePerm_of_false S hσ, S.prevCorner_def]
      have hfd' : (Φ.toPlanarRotation hg).facePerm d =
          S.side fS ((finRotate (S.sides fS)).symm i) := by
        rw [hfd_val, hφ, S.orientedSide_of_eq_false hσ, S.outgoing_def]
        exact Dart.symm_symm _
      refine ⟨congrArg (fun x : G.Dart ↦ x.fst) hd', ?_,
        congrArg (fun x : G.Dart ↦ x.fst) hfd'⟩
      rw [hd', htgt i]
    · left
      have hd' : d = (S.side fS i).symm := by
        rw [hd_val, S.orientedSide_of_eq_true hσ, S.outgoing_def]
      have hφ : φ ⟨fS, i⟩ = ⟨fS, finRotate (S.sides fS) i⟩ := by
        rw [surfFacePerm_of_true S hσ, S.nextCorner_def]
      have hfd' : (Φ.toPlanarRotation hg).facePerm d =
          (S.side fS (finRotate (S.sides fS) i)).symm := by
        rw [hfd_val, hφ, S.orientedSide_of_eq_true hσ, S.outgoing_def]
      refine ⟨?_, ?_, ?_⟩
      · change d.fst = (S.side fS (finRotate (S.sides fS) i)).fst
        rw [hd']; exact htgt i
      · rw [hd']; rfl
      · change ((Φ.toPlanarRotation hg).facePerm d).fst =
          (S.side fS ((finRotate (S.sides fS)).symm i)).fst
        rw [hfd', ← hrot2]; exact htgt (finRotate (S.sides fS) i)
  have hmem : ∀ w : V, w ∈ Φ.faceVertices f ↔ ∃ x : Fin (S.sides fS), fv x = w := fun _ ↦
    Φ.mem_faceVertices_iff
  ext v
  simp only [hmem v, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases h3_eq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · constructor
    · rintro ⟨x, rfl⟩
      rcases hcases x with rfl | rfl | rfl
      · exact .inr (.inl h2.symm)
      · exact .inl h1.symm
      · exact .inr (.inr h3.symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨finRotate (S.sides fS) i, h1.symm⟩
      · exact ⟨i, h2.symm⟩
      · exact ⟨(finRotate (S.sides fS)).symm i, h3.symm⟩
  · constructor
    · rintro ⟨x, rfl⟩
      rcases hcases x with rfl | rfl | rfl
      · exact .inl h1.symm
      · exact .inr (.inl h2.symm)
      · exact .inr (.inr h3.symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨i, h1.symm⟩
      · exact ⟨finRotate (S.sides fS) i, h2.symm⟩
      · exact ⟨(finRotate (S.sides fS)).symm i, h3.symm⟩

/-- If every face of a genus-`0` surface embedding `Φ` is a triangle (`Φ.sides f = 3`), then
`Φ.toPlanarRotation hg` is a triangular planar rotation. -/
theorem isTriangularRotation_toPlanarRotation (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0)
    (htri : ∀ f : Φ.Face, Φ.sides f = 3) :
    (Φ.toPlanarRotation hg).IsTriangularRotation := by
  rw [PlanarRotation.isTriangularRotation_iff]
  intro d
  let S := Φ.toSurfaceModel
  let σ := orientFn Φ hg
  let eRev := orientedRevCornerEquiv Φ hg
  let φ := surfFacePerm S σ
  rw [toPlanarRotation_facePerm Φ hg, minimalPeriod_permCongr]
  obtain ⟨⟨f, i⟩, hc_eq⟩ : ∃ c : S.Corner, eRev.symm d = c := ⟨_, rfl⟩
  rw [hc_eq]
  have hf : S.sides f = 3 := htri f
  obtain ⟨hrot2, hne1, hne2, _⟩ := finRotate_three_cases hf i
  have h1 : finRotate (S.sides f) (finRotate (S.sides f) (finRotate (S.sides f) i)) = i := by
    rw [hrot2, Equiv.apply_symm_apply]
  have h2 : (finRotate (S.sides f)).symm
      ((finRotate (S.sides f)).symm ((finRotate (S.sides f)).symm i)) = i := by
    rw [← hrot2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  cases hσ : σ f
  · refine minimalPeriod_eq_three_of_step
      (y := ⟨f, (finRotate (S.sides f)).symm i⟩)
      (z := ⟨f, (finRotate (S.sides f)).symm ((finRotate (S.sides f)).symm i)⟩) ?_ ?_ ?_ ?_
    · rw [surfFacePerm_of_false S hσ, S.prevCorner_def]
    · rw [surfFacePerm_of_false S hσ, S.prevCorner_def]
    · rw [surfFacePerm_of_false S hσ, S.prevCorner_def, h2]
    · intro heq
      exact hne2 (eq_of_heq (Sigma.mk.inj_iff.mp heq).2).symm
  · refine minimalPeriod_eq_three_of_step
      (y := ⟨f, finRotate (S.sides f) i⟩)
      (z := ⟨f, finRotate (S.sides f) (finRotate (S.sides f) i)⟩) ?_ ?_ ?_ ?_
    · rw [surfFacePerm_of_true S hσ, S.nextCorner_def]
    · rw [surfFacePerm_of_true S hσ, S.nextCorner_def]
    · rw [surfFacePerm_of_true S hσ, S.nextCorner_def, h1]
    · intro heq
      exact hne1 (eq_of_heq (Sigma.mk.inj_iff.mp heq).2).symm

/-- Every closed 2-cell surface embedding of a simple graph whose faces all have length `3` is
strong (every face boundary walk is a simple 3-cycle, because simple graphs are loopless). -/
theorem isStrong_of_forall_sides_eq_three (Φ : G.SurfaceEmbedding.{u, w})
    (htri : ∀ f : Φ.Face, Φ.sides f = 3) : Φ.IsStrong := by
  rw [Φ.isStrong_iff]
  intro f
  refine ⟨by rw [htri f], fun i j hij ↦ ?_⟩
  have hf := htri f
  have hrot0 : finRotate (Φ.sides f) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    have _ : NeZero (Φ.sides f) := ⟨by omega⟩
    ext
    rw [finRotate_apply]
    simp [hf]
  have hrot1 : finRotate (Φ.sides f) ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    have _ : NeZero (Φ.sides f) := ⟨by omega⟩
    ext
    rw [finRotate_apply]
    simp [Fin.val_add, hf]
  have hrot2 : finRotate (Φ.sides f) ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
    have _ : NeZero (Φ.sides f) := ⟨by omega⟩
    ext
    rw [finRotate_apply]
    simp [Fin.val_add, hf]
  have h01 : Φ.faceVertex f ⟨0, by omega⟩ ≠ Φ.faceVertex f ⟨1, by omega⟩ := by
    have hadj := (Φ.side f ⟨0, by omega⟩).adj
    rw [Φ.tgt_side f ⟨0, by omega⟩, hrot0] at hadj
    exact hadj.ne
  have h12 : Φ.faceVertex f ⟨1, by omega⟩ ≠ Φ.faceVertex f ⟨2, by omega⟩ := by
    have hadj := (Φ.side f ⟨1, by omega⟩).adj
    rw [Φ.tgt_side f ⟨1, by omega⟩, hrot1] at hadj
    exact hadj.ne
  have h20 : Φ.faceVertex f ⟨2, by omega⟩ ≠ Φ.faceVertex f ⟨0, by omega⟩ := by
    have hadj := (Φ.side f ⟨2, by omega⟩).adj
    rw [Φ.tgt_side f ⟨2, by omega⟩, hrot2] at hadj
    exact hadj.ne
  have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
    rcases i with ⟨iv, hiv⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ := by
    rcases j with ⟨jv, hjv⟩
    have : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · rfl
  · exact (h01 hij).elim
  · exact (h20 hij.symm).elim
  · exact (h01 hij.symm).elim
  · rfl
  · exact (h12 hij).elim
  · exact (h20 hij).elim
  · exact (h12 hij.symm).elim
  · rfl

/-- Every simple graph admitting a genus-`0` closed 2-cell surface embedding is Wagner-planar. -/
theorem isWagnerPlanar_of_genus_zero (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) :
    G.IsWagnerPlanar := by
  have _ : Finite V := Φ.finite_vertex
  have hne : Nonempty G.Dart := inferInstanceAs (Nonempty Φ.toSurfaceModel.graph.E)
  exact (Φ.toPlanarRotation hg).isWagnerPlanar Φ.graph_connected hne

/-- Every simple graph admitting a genus-`0` closed 2-cell surface embedding is topologically
planar. -/
theorem isTopologicallyPlanar_of_genus_zero (Φ : G.SurfaceEmbedding.{u, w}) (hg : Φ.genus = 0) :
    G.IsTopologicallyPlanar := by
  have _ : Finite V := Φ.finite_vertex
  exact (isTopologicallyPlanar_iff_isWagnerPlanar G).mpr (Φ.isWagnerPlanar_of_genus_zero hg)

end ToPlanarRotation

end SurfaceEmbedding

/-! ### 3. From Planar Rotation Systems to Genus-Zero Surface Embeddings -/

section PlanarRotationToSurfaceEmbedding

variable {V : Type u} {G : SimpleGraph V}

private lemma fst_facePerm_inv (P : G.PlanarRotation) (d : G.Dart) :
    (P.facePerm⁻¹ d).fst = d.snd := by
  have h := P.facePerm_snd (P.facePerm⁻¹ d)
  rw [Perm.inv_def, P.facePerm.apply_symm_apply] at h
  exact h.symm

private lemma minimalPeriod_inv_eq {α : Type*} (σ : Perm α) (x : α) :
    Function.minimalPeriod ⇑σ⁻¹ x = Function.minimalPeriod σ x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
  rw [inv_pow]
  exact ⟨fun h ↦ ((σ ^ n).inv_eq_iff_eq.mp h).symm,
    fun h ↦ (σ ^ n).inv_eq_iff_eq.mpr h.symm⟩

private lemma minimalPeriod_facePerm_pos [Finite V] (P : G.PlanarRotation) (d : G.Dart) :
    0 < Function.minimalPeriod P.facePerm d := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  exact Function.minimalPeriod_pos_of_mem_periodicPts (P.facePerm.injective.mem_periodicPts d)

private lemma minimalPeriod_facePerm_eq_of_sameCycle (P : G.PlanarRotation) {d₁ d₂ : G.Dart}
    (h : P.facePerm.SameCycle d₁ d₂) :
    Function.minimalPeriod P.facePerm d₁ = Function.minimalPeriod P.facePerm d₂ := by
  obtain ⟨k, rfl⟩ := h
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
  have hcomm : (P.facePerm ^ n) ((P.facePerm ^ k) d₁) = (P.facePerm ^ k) ((P.facePerm ^ n) d₁) := by
    rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_natCast P.facePerm n, ← zpow_add, add_comm,
      zpow_add]
  rw [hcomm]
  exact (P.facePerm ^ k).injective.eq_iff.symm

private noncomputable def rotComplex [Finite V] (P : G.PlanarRotation) :
    PolygonalComplex.{u, u, u} where
  graph := G.toSerreGraph
  Face := Quotient (SameCycle.setoid P.facePerm)
  sides := fun f ↦ Function.minimalPeriod P.facePerm f.out
  sides_pos := fun f ↦ minimalPeriod_facePerm_pos P f.out
  side := fun f i ↦ ((P.facePerm⁻¹) ^ i.1) f.out
  tgt_side := fun f i ↦ by
    have hm_pos : 0 < Function.minimalPeriod P.facePerm f.out :=
      minimalPeriod_facePerm_pos P f.out
    have hfix : ((P.facePerm⁻¹) ^ Function.minimalPeriod P.facePerm f.out) f.out = f.out := by
      rw [← minimalPeriod_inv_eq P.facePerm f.out, Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    have hsucc : (((P.facePerm⁻¹) ^ i.1) f.out).snd =
        (((P.facePerm⁻¹) ^ (i.1 + 1)) f.out).fst := by
      rw [← fst_facePerm_inv P (((P.facePerm⁻¹) ^ i.1) f.out), pow_succ', Perm.mul_apply]
    rw [toSerreGraph_tgt, toSerreGraph_src]
    change (((P.facePerm⁻¹) ^ i.1) f.out).snd =
      (((P.facePerm⁻¹) ^ (finRotate (Function.minimalPeriod P.facePerm f.out) i).1) f.out).fst
    rw [hsucc]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.2) with hlast | hlt
    · rw [Nat.succ_eq_add_one] at hlast
      have hrot : finRotate (Function.minimalPeriod P.facePerm f.out) i = ⟨0, hm_pos⟩ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with h1 | hgt1
        · ext; have := i.2; omega
        · have _ : NeZero (Function.minimalPeriod P.facePerm f.out) := ⟨hm_pos.ne'⟩
          ext
          rw [finRotate_apply, Fin.val_add]
          have hv1 : ((1 : Fin (Function.minimalPeriod P.facePerm f.out)) : ℕ) = 1 :=
            Nat.mod_eq_of_lt hgt1
          rw [hv1, hlast, Nat.mod_self]
      rw [hrot, hlast, hfix]; rfl
    · have hlt' : i.1 + 1 < Function.minimalPeriod P.facePerm f.out := by
        rw [Nat.succ_eq_add_one] at hlt; exact hlt
      have hgt1 : (1 : ℕ) < Function.minimalPeriod P.facePerm f.out := by omega
      have hrot : finRotate (Function.minimalPeriod P.facePerm f.out) i = ⟨i.1 + 1, hlt'⟩ := by
        have _ : NeZero (Function.minimalPeriod P.facePerm f.out) := ⟨hm_pos.ne'⟩
        ext
        rw [finRotate_apply, Fin.val_add]
        have hv1 : ((1 : Fin (Function.minimalPeriod P.facePerm f.out)) : ℕ) = 1 :=
          Nat.mod_eq_of_lt hgt1
        rw [hv1, Nat.mod_eq_of_lt hlt']
      rw [hrot]

private lemma rotComplex_bijective_outgoing [Finite V] (P : G.PlanarRotation) :
    Function.Bijective (rotComplex P).outgoing := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  refine ⟨?_, ?_⟩
  · rintro ⟨f₁, i₁⟩ ⟨f₂, i₂⟩ heq
    rw [PolygonalComplex.outgoing_def, PolygonalComplex.outgoing_def] at heq
    have hsame : ∀ (f : (rotComplex P).Face) (i : Fin ((rotComplex P).sides f)),
        P.facePerm.SameCycle (Quotient.out f) ((rotComplex P).side f i) := fun f i ↦
      ⟨-(i.1 : ℤ), by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        rfl⟩
    have hf_eq : f₁ = f₂ := by
      have hq1 : (Quotient.mk (SameCycle.setoid P.facePerm) ((rotComplex P).side f₁ i₁) :
          (rotComplex P).Face) = f₁ :=
        (Quotient.sound (hsame f₁ i₁).symm).trans (Quotient.out_eq f₁)
      have hq2 : (Quotient.mk (SameCycle.setoid P.facePerm) ((rotComplex P).side f₂ i₂) :
          (rotComplex P).Face) = f₂ :=
        (Quotient.sound (hsame f₂ i₂).symm).trans (Quotient.out_eq f₂)
      exact hq1.symm.trans ((congrArg (Quotient.mk (SameCycle.setoid P.facePerm)) heq).trans hq2)
    subst hf_eq
    have hi : i₁ = i₂ := by
      apply Fin.ext
      have heq' : ((P.facePerm⁻¹) ^ i₁.1) (Quotient.out f₁) =
          ((P.facePerm⁻¹) ^ i₂.1) (Quotient.out f₁) := heq
      refine Function.iterate_injOn_Iio_minimalPeriod (f := ⇑P.facePerm⁻¹)
        (x := Quotient.out f₁) ?_ ?_ ?_
      · rw [minimalPeriod_inv_eq]; exact i₁.2
      · rw [minimalPeriod_inv_eq]; exact i₂.2
      · simpa only [← Perm.coe_pow] using heq'
    subst hi; rfl
  · intro d
    let f : (rotComplex P).Face := Quotient.mk (SameCycle.setoid P.facePerm) d
    have hsc : (P.facePerm⁻¹).SameCycle (Quotient.out f) d :=
      Perm.sameCycle_inv.mpr (Quotient.exact (Quotient.out_eq f))
    obtain ⟨r, hr⟩ := hsc.exists_nat_pow_eq
    set m := Function.minimalPeriod ⇑P.facePerm⁻¹ (Quotient.out f)
    have hm_pos : 0 < m :=
      Function.minimalPeriod_pos_of_mem_periodicPts (P.facePerm⁻¹.injective.mem_periodicPts _)
    have hm_eq : m = (rotComplex P).sides f := minimalPeriod_inv_eq P.facePerm (Quotient.out f)
    refine ⟨⟨f, ⟨r % m, hm_eq ▸ Nat.mod_lt r hm_pos⟩⟩, ?_⟩
    rw [PolygonalComplex.outgoing_def]
    change ((P.facePerm⁻¹) ^ (r % m)) (Quotient.out f) = d
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := ⇑P.facePerm⁻¹)
      (x := Quotient.out f) (n := r)
    simpa only [Perm.coe_pow] using hmod.trans hr

private lemma rotComplex_linkDegree [Finite V] (P : G.PlanarRotation) (d : G.Dart) :
    (rotComplex P).linkDegree d = 2 := by
  let C := rotComplex P
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite C.Face := Quotient.finite _
  have _ : Finite C.Corner := inferInstance
  have hsc : ∀ x : G.Dart, C.sideCount x = 1 := fun x ↦ by
    obtain ⟨c, hc⟩ := (rotComplex_bijective_outgoing P).2 x
    have _ : Unique {y : C.Corner // C.outgoing y = x} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨y, hy⟩ ↦
        Subtype.ext ((rotComplex_bijective_outgoing P).1 (hy.trans hc.symm))⟩
    exact (C.sideCount_def x).trans Nat.card_unique
  have h1 : C.sideCount (C.graph.rev d) = 1 := hsc (C.graph.rev d)
  have h2 : C.sideCount d = 1 := hsc d
  exact (C.linkDegree_eq_sideCount_rev_add_sideCount d).trans (by rw [h1, h2])

private lemma rotComplex_incoming_eq [Finite V] (P : G.PlanarRotation)
    (c : (rotComplex P).Corner) :
    (rotComplex P).incoming c = P.facePerm ((rotComplex P).outgoing c) := by
  rcases c with ⟨f, i⟩
  rw [(rotComplex P).incoming_def, (rotComplex P).outgoing_def]
  change ((P.facePerm⁻¹) ^ ((finRotate ((rotComplex P).sides f)).symm i).1) (Quotient.out f) =
    P.facePerm (((P.facePerm⁻¹) ^ i.1) (Quotient.out f))
  have hm_pos : 0 < (rotComplex P).sides f := (rotComplex P).sides_pos f
  have hfix : ((P.facePerm⁻¹) ^ ((rotComplex P).sides f)) (Quotient.out f) = Quotient.out f := by
    change ((P.facePerm⁻¹) ^ Function.minimalPeriod P.facePerm (Quotient.out f)) (Quotient.out f) =
      Quotient.out f
    rw [← minimalPeriod_inv_eq P.facePerm (Quotient.out f), Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  cases hk : i.1 with
  | zero =>
    have hi0 : i = ⟨0, hm_pos⟩ := Fin.ext hk
    have hprev : (finRotate ((rotComplex P).sides f)).symm i =
        ⟨(rotComplex P).sides f - 1, by omega⟩ := by
      apply (finRotate ((rotComplex P).sides f)).injective
      rw [Equiv.apply_symm_apply, hi0]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with h1 | hgt1
      · have _ : Subsingleton (Fin ((rotComplex P).sides f)) := by
          rw [← h1]; infer_instance
        exact Subsingleton.elim _ _
      · have _ : NeZero ((rotComplex P).sides f) := ⟨hm_pos.ne'⟩
        ext
        rw [finRotate_apply, Fin.val_add]
        have hv1 : ((1 : Fin ((rotComplex P).sides f)) : ℕ) = 1 := Nat.mod_eq_of_lt hgt1
        rw [hv1, show (rotComplex P).sides f - 1 + 1 = (rotComplex P).sides f by omega,
          Nat.mod_self]
    rw [hprev]
    have hexp : (rotComplex P).sides f - 1 + 1 = (rotComplex P).sides f := by omega
    simp only [pow_zero, Perm.one_apply]
    conv_rhs => rw [← hfix, ← hexp, pow_succ', Perm.mul_apply,
      Perm.inv_def, P.facePerm.apply_symm_apply]
    rfl
  | succ j =>
    have hj_lt : j < (rotComplex P).sides f := by have := i.2; omega
    have hprev : (finRotate ((rotComplex P).sides f)).symm i = ⟨j, hj_lt⟩ := by
      apply (finRotate ((rotComplex P).sides f)).injective
      rw [Equiv.apply_symm_apply]
      have _ : NeZero ((rotComplex P).sides f) := ⟨hm_pos.ne'⟩
      ext
      rw [finRotate_apply, Fin.val_add]
      have hgt1 : 1 < (rotComplex P).sides f := by have := i.2; omega
      have hv1 : ((1 : Fin ((rotComplex P).sides f)) : ℕ) = 1 := Nat.mod_eq_of_lt hgt1
      rw [hv1, hk, Nat.mod_eq_of_lt (by rw [← hk]; exact i.2)]
    rw [hprev, pow_succ', Perm.mul_apply, Perm.inv_def, P.facePerm.apply_symm_apply]

private lemma rotComplex_hasSurfaceLink [Finite V] (P : G.PlanarRotation)
    (hconn : G.Connected) (hne : Nonempty G.Dart) (v : V) :
    (rotComplex P).HasSurfaceLink v := by
  let C := rotComplex P
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite C.Face := Quotient.finite _
  have _ : Finite C.Corner := inferInstance
  have _ : Finite (C.vertexLink v).E :=
    inferInstanceAs (Finite ({c : C.Corner // C.cornerVertex c = v} × Bool))
  refine (C.hasSurfaceLink_iff v).mpr ⟨inferInstance, ?_, .inl fun e _ ↦ rotComplex_linkDegree P e⟩
  have hne_v : Nonempty (C.vertexLink v).V := by
    obtain ⟨d₀⟩ := hne
    by_cases hv : d₀.fst = v
    · exact ⟨⟨d₀, hv⟩⟩
    · obtain ⟨p⟩ := hconn.preconnected v d₀.fst
      cases p with
      | nil => exact (hv rfl).elim
      | @cons _ w _ hvw _ => exact ⟨⟨⟨(v, w), hvw⟩, rfl⟩⟩
  refine (C.vertexLink v).connected_iff.mpr ⟨hne_v, (C.vertexLink v).preconnected_iff.mpr ?_⟩
  have hstep : ∀ (d : G.Dart) (hd : d.fst = v),
      Nonempty ((C.vertexLink v).Path ⟨d, hd⟩ ⟨P.rot d, by exact (P.fst_rot d).trans hd⟩) := by
    intro d hd
    obtain ⟨c, hc⟩ := (rotComplex_bijective_outgoing P).2 d
    have hc_v : C.cornerVertex c = v := (C.src_outgoing c).symm.trans (by
      change (C.outgoing c : G.Dart).fst = v; rw [hc, hd])
    have hrev : C.graph.rev (C.incoming c) = P.rot d := by
      rw [rotComplex_incoming_eq P c, hc]
      change (P.facePerm d).symm = P.rot d
      exact Dart.symm_symm (P.rot d)
    exact C.nonempty_vertexLink_path ⟨c, hc_v⟩ hc.symm hrev.symm
  have hpow : ∀ (k : ℕ) (d : G.Dart) (hd : d.fst = v),
      Nonempty ((C.vertexLink v).Path ⟨d, hd⟩ ⟨(P.rot ^ k) d, by
        have hk := P.fst_rot_zpow k d
        rw [zpow_natCast] at hk
        exact hk.trans hd⟩) := by
    intro k
    induction k with
    | zero => intro d hd; exact ⟨Quiver.Path.nil⟩
    | succ k ih =>
      intro d hd
      have hk := P.fst_rot_zpow k d
      rw [zpow_natCast] at hk
      obtain ⟨p⟩ := ih d hd
      obtain ⟨q⟩ := hstep ((P.rot ^ k) d) (hk.trans hd)
      refine ⟨p.comp ?_⟩
      simpa only [pow_succ', Perm.mul_apply] using q
  rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
  obtain ⟨k, hk⟩ := (P.sameCycle_of_fst_eq d₁ d₂ (hd₁.trans hd₂.symm)).exists_nat_pow_eq
  obtain ⟨p⟩ := hpow k d₁ hd₁
  have hsub : (⟨(P.rot ^ k) d₁, by
      have hk' := P.fst_rot_zpow k d₁
      rw [zpow_natCast] at hk'
      exact hk'.trans hd₁⟩ : (C.vertexLink v).V) = ⟨d₂, hd₂⟩ := Subtype.ext hk
  exact ⟨hsub ▸ p⟩

/-- The orientable genus-`0` closed 2-cell surface embedding `G.SurfaceEmbedding` induced by a
planar rotation system `P : G.PlanarRotation` on a finite connected graph with at least one dart.
Its face type is `Quotient (Equiv.Perm.SameCycle.setoid P.facePerm)`. -/
@[expose] noncomputable def PlanarRotation.toSurfaceEmbedding [Finite V]
    (P : G.PlanarRotation) (hconn : G.Connected) (hne : Nonempty G.Dart) :
    G.SurfaceEmbedding.{u, u} where
  Face := Quotient (SameCycle.setoid P.facePerm)
  finite_face := by
    have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    exact Quotient.finite _
  sides := fun f ↦ Function.minimalPeriod P.facePerm f.out
  sides_pos := fun f ↦ by exact minimalPeriod_facePerm_pos P f.out
  side := fun f i ↦ ((P.facePerm⁻¹) ^ i.1) f.out
  tgt_side := fun f i ↦ by exact (rotComplex P).tgt_side f i
  connected := toSerreGraph_connected_of_connected hconn
  hasSurfaceLink := by exact rotComplex_hasSurfaceLink P hconn hne
  isClosed := by
    exact isClosed_iff_forall_linkDegree_eq_two.mpr (rotComplex_linkDegree P)

/-- The face type of `P.toSurfaceEmbedding hconn hne` is
`Quotient (Equiv.Perm.SameCycle.setoid P.facePerm)`. -/
@[simp, grind =]
theorem PlanarRotation.toSurfaceEmbedding_face [Finite V] (P : G.PlanarRotation)
    (hconn : G.Connected) (hne : Nonempty G.Dart) :
    (P.toSurfaceEmbedding hconn hne).Face = Quotient (SameCycle.setoid P.facePerm) := rfl

/-- The side count of face `⟦d⟧` in `P.toSurfaceEmbedding hconn hne` equals
`Function.minimalPeriod P.facePerm d`. -/
@[simp, grind =]
theorem PlanarRotation.toSurfaceEmbedding_sides_mk [Finite V] (P : G.PlanarRotation)
    (hconn : G.Connected) (hne : Nonempty G.Dart) (d : G.Dart) :
    (P.toSurfaceEmbedding hconn hne).sides (Quotient.mk (SameCycle.setoid P.facePerm) d) =
      Function.minimalPeriod P.facePerm d := by
  have h : P.facePerm.SameCycle (Quotient.mk (SameCycle.setoid P.facePerm) d).out d :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid P.facePerm) d))
  exact minimalPeriod_facePerm_eq_of_sameCycle P h

/-- The surface embedding induced by a `PlanarRotation` is orientable. -/
theorem PlanarRotation.isOrientable_toSurfaceEmbedding [Finite V] (P : G.PlanarRotation)
    (hconn : G.Connected) (hne : Nonempty G.Dart) :
    (P.toSurfaceEmbedding hconn hne).IsOrientable := by
  let Φ := P.toSurfaceEmbedding hconn hne
  rw [Φ.isOrientable_iff, PolygonalComplex.isOrientable_iff]
  refine ⟨fun _ ↦ true, fun c₁ c₂ hne_c hgeom ↦ ?_⟩
  rw [orientedSide_of_eq_true _ rfl, orientedSide_of_eq_true _ rfl]
  have hout_inj : Function.Injective Φ.toSurfaceModel.outgoing := by
    intro a b hab
    rw [Φ.toSurfaceModel.outgoing_def, Φ.toSurfaceModel.outgoing_def] at hab
    let a' : (rotComplex P).Corner := a
    let b' : (rotComplex P).Corner := b
    have heq : (rotComplex P).outgoing a' = (rotComplex P).outgoing b' := by
      rw [(rotComplex P).outgoing_def, (rotComplex P).outgoing_def]
      exact hab
    exact (rotComplex_bijective_outgoing P).1 heq
  have hne_out : Φ.toSurfaceModel.outgoing c₁ ≠ Φ.toSurfaceModel.outgoing c₂ :=
    fun h ↦ hne_c (hout_inj h)
  rcases Φ.toSurfaceModel.graph.toGeomEdge_eq_toGeomEdge_iff.mp hgeom with heq | hrev
  · exact (hne_out heq.symm).elim
  · exact hrev

/-- The surface embedding induced by a `PlanarRotation` has genus `0`. -/
@[simp, grind =]
theorem PlanarRotation.genus_toSurfaceEmbedding [Finite V] (P : G.PlanarRotation)
    (hconn : G.Connected) (hne : Nonempty G.Dart) :
    (P.toSurfaceEmbedding hconn hne).genus = 0 := by
  cases nonempty_fintype V
  classical
  let Φ := P.toSurfaceEmbedding hconn hne
  have ho : Φ.IsOrientable := P.isOrientable_toSurfaceEmbedding hconn hne
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    obtain ⟨d₀⟩ := hne
    by_cases hv : d₀.fst = v
    · exact ⟨d₀.snd, hv ▸ d₀.adj⟩
    · obtain ⟨p⟩ := hconn.preconnected v d₀.fst
      cases p with
      | nil => exact (hv rfl).elim
      | @cons _ w _ hvw _ => exact ⟨w, hvw⟩
  have hV : orbitCount P.rot = Nat.card V := by
    rw [P.orbitCount_rot_eq_card hnoiso, Nat.card_eq_fintype_card]
  have hdart : Nat.card G.Dart = 2 * G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges,
      ← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hpm := (dartRev_isPerfectMatching G).two_mul_orbitCount
  have hface : Nat.card Φ.Face = orbitCount P.facePerm := by
    change Nat.card (Quotient (SameCycle.setoid P.facePerm)) = orbitCount P.facePerm
    exact (orbitCount_def P.facePerm).symm
  have heu := P.euler_eq_two
  change (orbitCount P.rot : ℤ) + orbitCount (dartRev G) + orbitCount P.facePerm =
    (Nat.card G.Dart : ℤ) + 2 at heu
  have hχ : Φ.eulerChar = 2 := by
    rw [Φ.eulerChar_def, Φ.toSurfaceModel.eulerChar_def]
    change (Nat.card V : ℤ) - (Nat.card G.toSerreGraph.GeomEdge : ℤ) + (Nat.card Φ.Face : ℤ) = 2
    rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet]
    omega
  have hg := Φ.eulerChar_eq_two_sub_two_mul_genus ho
  change Φ.genus = 0
  omega

/-- Every finite connected graph with at least one dart admitting a `PlanarRotation` has
orientable genus `0` (`HasOrientableEmbedding 0`). -/
theorem PlanarRotation.hasOrientableEmbedding_zero [Finite V] (P : G.PlanarRotation)
    (hconn : G.Connected) (hne : Nonempty G.Dart) : G.HasOrientableEmbedding 0 :=
  hasOrientableEmbedding_of_surfaceEmbedding G (P.toSurfaceEmbedding hconn hne)
    (P.isOrientable_toSurfaceEmbedding hconn hne) (P.genus_toSurfaceEmbedding hconn hne).le

/-- When `P : G.PlanarRotation` is triangular, every face of `P.toSurfaceEmbedding hconn hne` has
length `3`. -/
theorem PlanarRotation.sides_toSurfaceEmbedding_eq_three [Finite V] (P : G.PlanarRotation)
    (hP : P.IsTriangularRotation) (hconn : G.Connected) (hne : Nonempty G.Dart)
    (f : (P.toSurfaceEmbedding hconn hne).Face) :
    (P.toSurfaceEmbedding hconn hne).sides f = 3 := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f
  rw [P.toSurfaceEmbedding_sides_mk hconn hne d]
  exact hP d

/-- When `P : G.PlanarRotation` is triangular, `P.toSurfaceEmbedding hconn hne` is strong. -/
theorem PlanarRotation.isStrong_toSurfaceEmbedding [Finite V] (P : G.PlanarRotation)
    (hP : P.IsTriangularRotation) (hconn : G.Connected) (hne : Nonempty G.Dart) :
    (P.toSurfaceEmbedding hconn hne).IsStrong :=
  SurfaceEmbedding.isStrong_of_forall_sides_eq_three _
    (P.sides_toSurfaceEmbedding_eq_three hP hconn hne)

/-- When `P : G.PlanarRotation` is triangular, the boundary vertices of face `⟦d⟧` in
`P.toSurfaceEmbedding hconn hne` are `{d.fst, d.snd, (P.facePerm d).fst}`. -/
theorem PlanarRotation.faceVertices_toSurfaceEmbedding_eq [Finite V] (P : G.PlanarRotation)
    (hP : P.IsTriangularRotation) (hconn : G.Connected) (hne : Nonempty G.Dart) (d : G.Dart) :
    (P.toSurfaceEmbedding hconn hne).faceVertices
        (Quotient.mk (SameCycle.setoid P.facePerm) d) =
      {d.fst, d.snd, (P.facePerm d).fst} := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let Φ := P.toSurfaceEmbedding hconn hne
  let f : Quotient (SameCycle.setoid P.facePerm) := Quotient.mk (SameCycle.setoid P.facePerm) d
  let fΦ : Φ.Face := f
  have hsc_inv : ∀ x : G.Dart, (P.facePerm⁻¹).SameCycle f.out x ↔
      x = d ∨ x = P.facePerm d ∨ x = P.facePerm (P.facePerm d) := fun x ↦ by
    rw [Perm.sameCycle_inv]
    have hfd : P.facePerm.SameCycle f.out d := Quotient.exact (Quotient.out_eq f)
    constructor
    · intro hx
      obtain ⟨r, hr⟩ := (hfd.symm.trans hx).exists_nat_pow_eq
      have hmod := Function.iterate_mod_minimalPeriod_eq (f := (P.facePerm : G.Dart → G.Dart))
        (x := d) (n := r)
      rw [hP d] at hmod
      have hpow : (P.facePerm ^ (r % 3)) d = x := by
        simpa only [← Perm.coe_pow] using hmod.trans hr
      have hr3 : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hr3 with h0 | h1 | h2
      · left; rw [h0, pow_zero, Perm.one_apply] at hpow; exact hpow.symm
      · right; left; rw [h1, pow_one] at hpow; exact hpow.symm
      · right; right; rw [h2, pow_two, Perm.mul_apply] at hpow; exact hpow.symm
    · rintro (rfl | rfl | rfl)
      · exact hfd
      · exact hfd.trans ⟨1, rfl⟩
      · exact hfd.trans ⟨2, by rw [zpow_two, Perm.mul_apply]⟩
  have hmem_iff : ∀ x : G.Dart, (P.facePerm⁻¹).SameCycle f.out x ↔
      ∃ i : Fin (Φ.sides fΦ), Φ.side fΦ i = x := fun x ↦ by
    constructor
    · intro h
      obtain ⟨r, hr⟩ := h.exists_nat_pow_eq
      have hm_pos : 0 < Φ.sides fΦ := Φ.sides_pos fΦ
      have hmod := Function.iterate_mod_minimalPeriod_eq (f := ⇑P.facePerm⁻¹)
        (x := f.out) (n := r)
      have hm_eq : Function.minimalPeriod ⇑P.facePerm⁻¹ f.out = Φ.sides fΦ :=
        minimalPeriod_inv_eq P.facePerm f.out
      rw [hm_eq] at hmod
      refine ⟨⟨r % Φ.sides fΦ, Nat.mod_lt r hm_pos⟩, ?_⟩
      change ((P.facePerm⁻¹) ^ (r % Φ.sides fΦ)) f.out = x
      simpa only [← Perm.coe_pow] using hmod.trans hr
    · rintro ⟨i, rfl⟩
      exact ⟨(i.1 : ℤ), by rw [zpow_natCast]; rfl⟩
  obtain ⟨hd2_fst, -⟩ := hP.triangle_of_dart d
  ext v
  change v ∈ Φ.faceVertices fΦ ↔ v ∈ ({d.fst, d.snd, (P.facePerm d).fst} : Set V)
  rw [Φ.mem_faceVertices_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have hx := (hsc_inv (Φ.side fΦ i)).mp ((hmem_iff (Φ.side fΦ i)).mpr ⟨i, rfl⟩)
    rw [Φ.faceVertex_def]
    rcases hx with heq | heq | heq
    · exact .inl (congrArg (fun z : G.Dart ↦ z.fst) heq)
    · exact .inr (.inr (congrArg (fun z : G.Dart ↦ z.fst) heq))
    · rw [heq]; exact .inr (.inl hd2_fst)
  · rintro (rfl | rfl | rfl)
    · obtain ⟨i, hi⟩ := (hmem_iff d).mp ((hsc_inv d).mpr (.inl rfl))
      exact ⟨i, by rw [Φ.faceVertex_def, hi]⟩
    · obtain ⟨i, hi⟩ := (hmem_iff (P.facePerm (P.facePerm d))).mp
        ((hsc_inv _).mpr (.inr (.inr rfl)))
      exact ⟨i, by rw [Φ.faceVertex_def, hi, hd2_fst]⟩
    · obtain ⟨i, hi⟩ := (hmem_iff (P.facePerm d)).mp ((hsc_inv _).mpr (.inr (.inl rfl)))
      exact ⟨i, by rw [Φ.faceVertex_def, hi]⟩

end PlanarRotationToSurfaceEmbedding

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitness

/-- Every face of the tetrahedral surface embedding `completeGraphFin4SurfaceEmbedding` has `3`
sides. -/
theorem forall_sides_completeGraphFin4SurfaceEmbedding :
    ∀ f : completeGraphFin4SurfaceEmbedding.Face,
      completeGraphFin4SurfaceEmbedding.sides f = 3 := by
  let Φ := completeGraphFin4SurfaceEmbedding
  have hstrong : ∀ f : Φ.Face, 3 ≤ Φ.sides f := fun f ↦
    ((Φ.isStrong_iff.mp isStrong_completeGraphFin4SurfaceEmbedding) f).1
  have hE : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← (⊤ : SimpleGraph (Fin 4)).coe_edgeFinset, Set.ncard_coe_finset]
    decide
  have hF_card : Nat.card Φ.Face = 4 := by
    have hχ := Φ.eulerChar_eq_two_of_genus_zero genus_completeGraphFin4SurfaceEmbedding
    rw [Φ.eulerChar_def, Φ.toSurfaceModel.eulerChar_def] at hχ
    change (Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V : ℤ) -
      Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.GeomEdge + Nat.card Φ.Face = 2 at hχ
    rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet] at hχ
    have hV : Nat.card (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V = 4 := Nat.card_fin 4
    rw [hV, hE] at hχ
    omega
  have hsum : (∑ᶠ f : Φ.Face, Φ.sides f) = 12 := by
    rw [Φ.sum_sides_eq_two_mul_edgeCard, hE]
  classical
  have _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  rw [finsum_eq_sum_of_fintype] at hsum
  have h_all_eq : ∀ f : Φ.Face, Φ.sides f = 3 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨f₀, hf₀⟩ := hnot
    have h4 : 4 ≤ Φ.sides f₀ := by have := hstrong f₀; omega
    have hsum_ge : 13 ≤ ∑ f : Φ.Face, Φ.sides f := by
      have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset Φ.Face))
        (f := Φ.sides) (Finset.mem_univ f₀)
      have herase : 9 ≤ ∑ f ∈ Finset.univ.erase f₀, Φ.sides f := by
        calc 9 = 3 * (Finset.univ.erase f₀).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ f₀), Finset.card_univ,
                ← Nat.card_eq_fintype_card, hF_card]
          _ = ∑ _f ∈ Finset.univ.erase f₀, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ f ∈ Finset.univ.erase f₀, Φ.sides f :=
              Finset.sum_le_sum fun f _ ↦ hstrong f
      omega
    omega
  exact h_all_eq

/-- Concrete `[Nontrivial]` witness: the planar rotation system induced by
`completeGraphFin4SurfaceEmbedding` is triangular. -/
theorem isTriangularRotation_toPlanarRotation_completeGraphFin4 :
    (completeGraphFin4SurfaceEmbedding.toPlanarRotation
      genus_completeGraphFin4SurfaceEmbedding).IsTriangularRotation :=
  SurfaceEmbedding.isTriangularRotation_toPlanarRotation
    completeGraphFin4SurfaceEmbedding genus_completeGraphFin4SurfaceEmbedding
    forall_sides_completeGraphFin4SurfaceEmbedding

/-- Concrete `[Nontrivial]` round-trip witness: converting `planarRotationCompleteGraphFin4` into
a `SurfaceEmbedding` produces a strong genus-`0` orientable embedding of $K_4$. -/
theorem isStrong_toSurfaceEmbedding_planarRotationCompleteGraphFin4 :
    let hconn : (completeGraph (Fin 4)).Connected :=
      isVertexConnected_three_completeGraph_fin4.connected (by decide)
    let hne : Nonempty (completeGraph (Fin 4)).Dart := ⟨⟨(0, 1), by decide⟩⟩
    (planarRotationCompleteGraphFin4.toSurfaceEmbedding hconn hne).IsStrong ∧
      (planarRotationCompleteGraphFin4.toSurfaceEmbedding hconn hne).genus = 0 := by
  intro hconn hne
  exact ⟨planarRotationCompleteGraphFin4.isStrong_toSurfaceEmbedding
      isTriangularRotation_planarRotationCompleteGraphFin4 hconn hne,
    planarRotationCompleteGraphFin4.genus_toSurfaceEmbedding hconn hne⟩

end ConcreteWitness

end SimpleGraph
