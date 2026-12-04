module

public import PaperLib.KnotTheory.RandomDiagram.DiagramGraph

import TauCeti.Combinatorics.PermutationTriple.ComputedInvariants
import TauCeti.KnotTheory.PDCode.CrossingInsertion
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar

/-!
# Rooted Diagram Isomorphisms, Canonical Root Orientation, and Labelled Orbit Rigidity

This module develops diagram isomorphisms, rooted diagram rigidity, canonical root-induced strand
orientations, and the free transitive action of `Perm (Fin n) × (Fin n → Fin 4)` on
standard-labelled rooted diagram ensembles.

Explicit non-emptiness witnesses (`generalChainCode`, `twistCode`, `nonempty_chapmanDiagram_iff`)
and Reidemeister knot-type projections live in `PaperLib.KnotTheory.RandomDiagram.Ensembles`.

## Main declarations

* `TauCeti.PDCode.IsDiagramIso`, `TauCeti.PDCode.IsRootedDiagramIso`, `TauCeti.PDCode.RootedIso`,
  `TauCeti.PDCode.IsDiagramIso.regularEquiv` (`\label{prop:rd-iso-reidemeister}`),
  `TauCeti.PDCode.IsRootedDiagramIso.unique` (`\label{thm:rd-labelled-rigidity}`(1)).
* `TauCeti.PDCode.rootedOrientation`, `TauCeti.PDCode.toRootedOrientedPDCode`: canonical
  orientation of a `1`-component rooted diagram `(D, r)` induced by `D.componentPerm` from root `r`,
  preserved by rooted diagram isomorphisms and lifting to `OrientedPDCode.ReidemeisterEquiv`
  and `OrientedPDCode.normalizedAlexanderPoly` invariance.
* `TauCeti.PDCode.portShiftPerm`, `TauCeti.PDCode.portShiftCode`,
  `TauCeti.PDCode.DiagramMode`, `TauCeti.PDCode.LabelledRootedDiagram`,
  `TauCeti.PDCode.ChapmanDiagram`, `TauCeti.PDCode.card_fiber_eq`,
  `TauCeti.PDCode.card_labelledRootedDiagram_eq`,
  `TauCeti.PDCode.uniform_pushforward_probability`.
-/

public section

open scoped Finset

namespace TauCeti

open Equiv Equiv.Perm

namespace PDCode

section DiagramIsomorphism

variable {n : ℕ}

/-- A half-edge permutation `ψ : Perm (Fin (4 * n))` is a **diagram isomorphism** from `D₁` to `D₂`
when it intertwines `crossingRotation` and `edgePair`, preserves half-edge over/under indicators
`halfEdgeIsOver`, and preserves `crossinglessComponentCount`. -/
def IsDiagramIso (D₁ D₂ : PDCode n) (ψ : Perm (Fin (4 * n))) : Prop :=
  (∀ h, ψ (D₁.crossingRotation h) = D₂.crossingRotation (ψ h)) ∧
    (∀ h, ψ (D₁.edgePair.val h) = D₂.edgePair.val (ψ h)) ∧
    (∀ h, D₂.halfEdgeIsOver (ψ h) = D₁.halfEdgeIsOver h) ∧
    D₁.crossinglessComponentCount = D₂.crossinglessComponentCount

/-- Definitional unfolding of `TauCeti.PDCode.IsDiagramIso`. -/
theorem isDiagramIso_def (D₁ D₂ : PDCode n) (ψ : Perm (Fin (4 * n))) :
    D₁.IsDiagramIso D₂ ψ =
      ((∀ h, ψ (D₁.crossingRotation h) = D₂.crossingRotation (ψ h)) ∧
        (∀ h, ψ (D₁.edgePair.val h) = D₂.edgePair.val (ψ h)) ∧
        (∀ h, D₂.halfEdgeIsOver (ψ h) = D₁.halfEdgeIsOver h) ∧
        D₁.crossinglessComponentCount = D₂.crossinglessComponentCount) := (rfl)

/-- Pointwise characterization of `D₁.IsDiagramIso D₂ ψ`. -/
@[grind =]
theorem isDiagramIso_iff {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))} :
    D₁.IsDiagramIso D₂ ψ ↔
      (∀ h, ψ (D₁.crossingRotation h) = D₂.crossingRotation (ψ h)) ∧
        (∀ h, ψ (D₁.edgePair.val h) = D₂.edgePair.val (ψ h)) ∧
        (∀ h, D₂.halfEdgeIsOver (ψ h) = D₁.halfEdgeIsOver h) ∧
        D₁.crossinglessComponentCount = D₂.crossinglessComponentCount := Iff.rfl

/-- Decidability of `TauCeti.PDCode.IsDiagramIso`. -/
instance instDecidableIsDiagramIso (D₁ D₂ : PDCode n) (ψ : Perm (Fin (4 * n))) :
    Decidable (D₁.IsDiagramIso D₂ ψ) :=
  inferInstanceAs (Decidable ((∀ h, ψ (D₁.crossingRotation h) = D₂.crossingRotation (ψ h)) ∧
    (∀ h, ψ (D₁.edgePair.val h) = D₂.edgePair.val (ψ h)) ∧
    (∀ h, D₂.halfEdgeIsOver (ψ h) = D₁.halfEdgeIsOver h) ∧
    D₁.crossinglessComponentCount = D₂.crossinglessComponentCount))

/-- The identity permutation is a diagram isomorphism from `D` to itself. -/
theorem IsDiagramIso.refl (D : PDCode n) : D.IsDiagramIso D 1 :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

/-- The inverse of a diagram isomorphism is a diagram isomorphism in the reverse direction. -/
theorem IsDiagramIso.symm {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))} (h : D₁.IsDiagramIso D₂ ψ) :
    D₂.IsDiagramIso D₁ ψ⁻¹ := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, h.2.2.2.symm⟩
  · apply ψ.injective; simp [h.1]
  · apply ψ.injective; simp [h.2.1]
  · simpa using (h.2.2.1 (ψ⁻¹ x)).symm

/-- Composition of diagram isomorphisms. -/
theorem IsDiagramIso.trans {D₁ D₂ D₃ : PDCode n} {ψ₁ ψ₂ : Perm (Fin (4 * n))}
    (h₁ : D₁.IsDiagramIso D₂ ψ₁) (h₂ : D₂.IsDiagramIso D₃ ψ₂) :
    D₁.IsDiagramIso D₃ (ψ₂ * ψ₁) :=
  ⟨fun x ↦ by simp [Perm.mul_apply, h₁.1, h₂.1],
    fun x ↦ by simp [Perm.mul_apply, h₁.2.1, h₂.2.1],
    fun x ↦ by simp [Perm.mul_apply, h₂.2.2.1, h₁.2.2.1],
    h₁.2.2.2.trans h₂.2.2.2⟩

/-- `D.relabel half cross` is diagram-isomorphic to `D` via `half`. -/
theorem isDiagramIso_relabel (D : PDCode n) (half : Perm (Fin (4 * n))) (cross : Perm (Fin n)) :
    D.IsDiagramIso (D.relabel half cross) half := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, by simp⟩
  · simp [crossingRotation_relabel]
  · simp [relabel_edgePair]
  · conv_lhs => rw [← D.crossing_crossingIndex_slotIndex x]
    conv_rhs => rw [← D.crossing_crossingIndex_slotIndex x]
    have hc : half (D.crossing (D.crossingIndex x) (D.slotIndex x)) =
        (D.relabel half cross).crossing (cross (D.crossingIndex x)) (D.slotIndex x) := by
      simp
    rw [hc, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_def, isOver_def,
      relabel_overPair, Equiv.symm_apply_apply]

/-- `D.rotateCrossing i` is diagram-isomorphic to `D` via the identity half-edge permutation `1`. -/
theorem isDiagramIso_rotateCrossing (D : PDCode n) (i : Fin n) :
    D.IsDiagramIso (D.rotateCrossing i) 1 := by
  refine ⟨fun x ↦ by simp [crossingRotation_rotateCrossing], fun x ↦ by simp, fun x ↦ ?_, by simp⟩
  simp only [Perm.one_apply]
  conv_lhs => rw [← D.crossing_crossingIndex_slotIndex x]
  conv_rhs => rw [← D.crossing_crossingIndex_slotIndex x]
  set j := D.crossingIndex x
  set s := D.slotIndex x
  by_cases hji : j = i
  · subst hji
    have hrot : D.crossing j s = (D.rotateCrossing j).crossing j (s - 1) := by
      rw [crossing_apply, crossing_apply, rotateCrossing_crossing_self]
      congr 1; exact congrArg (fun t ↦ crossingSlotEquiv n (j, t)) (sub_add_cancel s 1).symm
    conv_lhs => rw [hrot]
    rw [halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_def, isOver_def,
      rotateCrossing_overPair_self]
    exact (show ∀ (b : Bool) (t : Fin 4),
      ((!b) == decide (t - 1 = 1 ∨ t - 1 = 3)) = (b == decide (t = 1 ∨ t = 3)) by decide)
      (D.overPair j) s
  · have hrot : D.crossing j s = (D.rotateCrossing i).crossing j s := by
      rw [crossing_apply, crossing_apply, rotateCrossing_crossing_of_ne D i hji]
    conv_lhs => rw [hrot]
    rw [halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_def, isOver_def,
      rotateCrossing_overPair_of_ne D i hji]

/-- A **rooted diagram isomorphism** `ψ : (D₁, r₁) ⟶ (D₂, r₂)` is a diagram isomorphism sending
`r₁` to `r₂`. -/
def IsRootedDiagramIso (D₁ : PDCode n) (r₁ : Fin (4 * n)) (D₂ : PDCode n) (r₂ : Fin (4 * n))
    (ψ : Perm (Fin (4 * n))) : Prop :=
  D₁.IsDiagramIso D₂ ψ ∧ ψ r₁ = r₂

/-- Definitional unfolding of `TauCeti.PDCode.IsRootedDiagramIso`. -/
theorem isRootedDiagramIso_def (D₁ : PDCode n) (r₁ : Fin (4 * n)) (D₂ : PDCode n)
    (r₂ : Fin (4 * n)) (ψ : Perm (Fin (4 * n))) :
    IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ = (D₁.IsDiagramIso D₂ ψ ∧ ψ r₁ = r₂) := (rfl)

/-- Pointwise characterization of `IsRootedDiagramIso`. -/
@[grind =]
theorem isRootedDiagramIso_iff {D₁ : PDCode n} {r₁ : Fin (4 * n)} {D₂ : PDCode n}
    {r₂ : Fin (4 * n)} {ψ : Perm (Fin (4 * n))} :
    IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ ↔ D₁.IsDiagramIso D₂ ψ ∧ ψ r₁ = r₂ := Iff.rfl

/-- Existence of a rooted diagram isomorphism between `(D₁, r₁)` and `(D₂, r₂)`. -/
def RootedIso (x y : PDCode n × Fin (4 * n)) : Prop :=
  ∃ ψ : Perm (Fin (4 * n)), IsRootedDiagramIso x.1 x.2 y.1 y.2 ψ

/-- Definitional unfolding of `TauCeti.PDCode.RootedIso`. -/
theorem rootedIso_def (x y : PDCode n × Fin (4 * n)) :
    RootedIso x y = ∃ ψ : Perm (Fin (4 * n)), IsRootedDiagramIso x.1 x.2 y.1 y.2 ψ := (rfl)

@[grind =]
theorem rootedIso_iff {x y : PDCode n × Fin (4 * n)} :
    RootedIso x y ↔ ∃ ψ : Perm (Fin (4 * n)), IsRootedDiagramIso x.1 x.2 y.1 y.2 ψ := Iff.rfl

/-- Decidability of `TauCeti.PDCode.RootedIso`. -/
instance instDecidableRootedIso (x y : PDCode n × Fin (4 * n)) : Decidable (RootedIso x y) :=
  inferInstanceAs (Decidable (∃ ψ : Perm (Fin (4 * n)), x.1.IsDiagramIso y.1 ψ ∧ ψ x.2 = y.2))

/-- Reflexivity of `TauCeti.PDCode.RootedIso`. -/
theorem RootedIso.refl (x : PDCode n × Fin (4 * n)) : RootedIso x x :=
  ⟨1, .refl x.1, rfl⟩

/-- Symmetry of `TauCeti.PDCode.RootedIso`. -/
theorem RootedIso.symm {x y : PDCode n × Fin (4 * n)} : RootedIso x y → RootedIso y x := by
  rintro ⟨ψ, hψ, hr⟩
  exact ⟨ψ⁻¹, hψ.symm, by simp [← hr]⟩

/-- Transitivity of `TauCeti.PDCode.RootedIso`. -/
theorem RootedIso.trans {x y z : PDCode n × Fin (4 * n)} :
    RootedIso x y → RootedIso y z → RootedIso x z := by
  rintro ⟨ψ₁, h₁, hr₁⟩ ⟨ψ₂, h₂, hr₂⟩
  exact ⟨ψ₂ * ψ₁, h₁.trans h₂, by simp [Perm.mul_apply, hr₁, hr₂]⟩

/-- **Shadow automorphism rigidity**: on a connected diagram code `D`, any half-edge permutation `g`
commuting with `D.crossingRotation` and `D.edgePair.val` and fixing a root `r` is `1`. -/
theorem eq_one_of_comm_crossingRotation_edgePair {D : PDCode n}
    (hconn : D.toPermutationTriple.IsConnected) {g : Perm (Fin (4 * n))}
    (hrot : ∀ h, g (D.crossingRotation h) = D.crossingRotation (g h))
    (hedge : ∀ h, g (D.edgePair.val h) = D.edgePair.val (g h))
    {r : Fin (4 * n)} (hr : g r = r) : g = 1 := by
  ext x
  let f : Fin (4 * n) → Bool := fun z ↦ decide (g z = z)
  have hf_rot (z : Fin (4 * n)) : f (D.toPermutationTriple.σ0 z) = f z := by
    simp only [f, toPermutationTriple_σ0, hrot z, D.crossingRotation.injective.eq_iff]
  have hf_edge (z : Fin (4 * n)) : f (D.toPermutationTriple.σ1 z) = f z := by
    simp only [f, toPermutationTriple_σ1, hedge z, D.edgePair.val.injective.eq_iff]
  obtain ⟨k, hk⟩ := hconn.isPretransitive.exists_smul_eq r x
  have heq := D.toPermutationTriple.apply_eq_of_mem_monodromyGroup hf_rot hf_edge k.2 r
  have hk' : k.1 r = x := hk
  rw [hk'] at heq
  simpa [f, hr] using congrArg Fin.val (by simpa [f, hr] using heq : g x = x)

/-- **Rooted rigidity (`\label{thm:rd-labelled-rigidity}`(1))**: at most one rooted diagram
isomorphism exists between connected rooted diagram codes `(D₁, r₁)` and `(D₂, r₂)`. -/
theorem IsRootedDiagramIso.unique {D₁ D₂ : PDCode n} {r₁ r₂ : Fin (4 * n)}
    {ψ₁ ψ₂ : Perm (Fin (4 * n))} (hconn : D₁.toPermutationTriple.IsConnected)
    (h₁ : IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ₁) (h₂ : IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ₂) :
    ψ₁ = ψ₂ := by
  have hcomp := h₁.1.trans h₂.1.symm
  have hr : (ψ₂⁻¹ * ψ₁) r₁ = r₁ := by
    rw [Perm.mul_apply, h₁.2, ← h₂.2]
    exact Equiv.symm_apply_apply ψ₂ r₁
  have hg : ψ₂⁻¹ * ψ₁ = 1 :=
    eq_one_of_comm_crossingRotation_edgePair hconn hcomp.1 hcomp.2.1 hr
  exact (inv_mul_eq_one.mp hg).symm

private theorem isDiagramIso_pow_crossing {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) (u : Fin n) (s : Fin 4) :
    ψ (D₁.crossing u s) =
      D₂.crossing (D₂.crossingIndex (ψ (D₁.crossing u 0)))
        (s + D₂.slotIndex (ψ (D₁.crossing u 0))) := by
  have hpow (k : ℕ) : ψ ((D₁.crossingRotation ^ k) (D₁.crossing u 0)) =
      (D₂.crossingRotation ^ k) (ψ (D₁.crossing u 0)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, hψ.1, ih, ← Perm.mul_apply, ← pow_succ']
  have h1 := hpow s.val
  rw [D₁.crossingRotation_pow_crossing] at h1
  conv_rhs at h1 => rw [← D₂.crossing_crossingIndex_slotIndex (ψ (D₁.crossing u 0))]
  rw [D₂.crossingRotation_pow_crossing] at h1
  have hs0 : (0 : Fin 4) + Fin.ofNat 4 s.val = s :=
    (show ∀ x : Fin 4, (0 : Fin 4) + Fin.ofNat 4 x.val = x by decide) s
  have hs1 : D₂.slotIndex (ψ (D₁.crossing u 0)) + Fin.ofNat 4 s.val =
      s + D₂.slotIndex (ψ (D₁.crossing u 0)) :=
    (show ∀ x t : Fin 4, t + Fin.ofNat 4 x.val = x + t by decide) s _
  rwa [hs0, hs1] at h1

/-- Crossing bijection induced by a diagram isomorphism `ψ : D₁ ⟶ D₂`. -/
noncomputable def IsDiagramIso.crossingPerm {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) : Perm (Fin n) :=
  Equiv.ofBijective (fun i ↦ D₂.crossingIndex (ψ (D₁.crossing i 0))) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, rfl⟩
    set θi := D₂.slotIndex (ψ (D₁.crossing i 0))
    set θj := D₂.slotIndex (ψ (D₁.crossing j 0))
    have h0 := isDiagramIso_pow_crossing hψ i 0
    rw [zero_add] at h0
    have hj := isDiagramIso_pow_crossing hψ j (θi - θj)
    rw [sub_add_cancel] at hj
    have heq : ψ (D₁.crossing i 0) = ψ (D₁.crossing j (θi - θj)) := by
      rw [h0, hj]
      congr 1
    exact (D₁.crossing_eq_crossing_iff.mp (ψ.injective heq)).1

@[simp]
theorem IsDiagramIso.crossingPerm_apply {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) (i : Fin n) :
    hψ.crossingPerm i = D₂.crossingIndex (ψ (D₁.crossing i 0)) := (rfl)

/-- Slot-shift profile `θ : Fin n → Fin 4` of a diagram isomorphism `ψ : D₁ ⟶ D₂`. -/
def IsDiagramIso.slotShift {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (_ : D₁.IsDiagramIso D₂ ψ) (i : Fin n) : Fin 4 :=
  D₂.slotIndex (ψ (D₁.crossing i 0))

/-- Definitional unfolding of `TauCeti.PDCode.IsDiagramIso.slotShift`. -/
theorem IsDiagramIso.slotShift_def {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) (i : Fin n) :
    hψ.slotShift i = D₂.slotIndex (ψ (D₁.crossing i 0)) := (rfl)

/-- Action of a diagram isomorphism `ψ : D₁ ⟶ D₂` on `D₁.crossing i s`. -/
theorem IsDiagramIso.apply_crossing {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) (i : Fin n) (s : Fin 4) :
    ψ (D₁.crossing i s) = D₂.crossing (hψ.crossingPerm i) (s + hψ.slotShift i) :=
  isDiagramIso_pow_crossing hψ i s

private def rotateCrossingIter (k : ℕ) (i : Fin n) (D : PDCode n) : PDCode n :=
  (fun D' : PDCode n ↦ D'.rotateCrossing i)^[k] D

private theorem rotateCrossingIter_props (k : ℕ) (i : Fin n) (D : PDCode n) :
    RegularEquiv D (rotateCrossingIter k i D) ∧
      (rotateCrossingIter k i D).IsDiagramIso D 1 ∧
      ∀ j s, (rotateCrossingIter k i D).crossing j s =
        if j = i then D.crossing i (s + Fin.ofNat 4 k) else D.crossing j s := by
  induction k with
  | zero =>
    refine ⟨RegularEquiv.refl D, .refl D, fun j s ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp [rotateCrossingIter]
    · simp [rotateCrossingIter, ite_eq_right hji]
  | succ k ih =>
    obtain ⟨hreg, hiso, hcr⟩ := ih
    rw [rotateCrossingIter, Function.iterate_succ_apply']
    set D' := rotateCrossingIter k i D
    refine ⟨hreg.trans (regularEquiv_rotateCrossing D' i),
      (D'.isDiagramIso_rotateCrossing i).symm.trans hiso, fun j s ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, crossing_apply, rotateCrossing_crossing_self, ← crossing_apply]
      change D'.crossing j (s + 1) = D.crossing j (s + Fin.ofNat 4 (k + 1))
      rw [hcr j (s + 1), ite_eq_left rfl]
      congr 1
      have h1 : Fin.ofNat 4 (k + 1) = 1 + Fin.ofNat 4 k :=
        Fin.ext (by simp [Fin.ofNat, Fin.val_add, Nat.add_mod, add_comm])
      rw [h1, add_assoc]
    · rw [ite_eq_right hji, crossing_apply]
      change (D'.rotateCrossing i).halfEdge (crossingSlotEquiv n (j, s)) = D.crossing j s
      rw [rotateCrossing_crossing_of_ne D' i hji, ← crossing_apply]
      exact (hcr j s).trans (by rw [ite_eq_right hji])

private def unrotateAll (θ : Fin n → Fin 4) (D : PDCode n) : PDCode n :=
  (List.finRange n).foldl (fun D' i ↦ rotateCrossingIter (-θ i).val i D') D

private theorem regularEquiv_unrotateAll_and_relabel {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) :
    RegularEquiv D₁ (unrotateAll hψ.slotShift D₁) ∧
      (unrotateAll hψ.slotShift D₁).relabel ψ hψ.crossingPerm = D₂ := by
  set σ := hψ.crossingPerm
  set θ := hψ.slotShift
  let step (D' : PDCode n) (i : Fin n) : PDCode n := rotateCrossingIter (-θ i).val i D'
  have hfold : ∀ (l : List (Fin n)), l.Nodup →
      RegularEquiv D₁ (l.foldl step D₁) ∧ (l.foldl step D₁).IsDiagramIso D₁ 1 ∧
        ∀ j s, (l.foldl step D₁).crossing j s =
          if j ∈ l then D₁.crossing j (s - θ j) else D₁.crossing j s := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil => exact ⟨RegularEquiv.refl D₁, .refl D₁, fun _ _ ↦ rfl⟩
    | append_singleton l a ih =>
      rw [List.nodup_append] at hl
      obtain ⟨hl_nd, _, hdisj⟩ := hl
      have hna : a ∉ l := fun ha ↦ hdisj a ha a (List.mem_singleton_self a) rfl
      obtain ⟨hreg, hiso, hcr⟩ := ih hl_nd
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hreg_a, hiso_a, hcr_a⟩ := rotateCrossingIter_props (-θ a).val a (l.foldl step D₁)
      refine ⟨hreg.trans hreg_a, hiso_a.trans hiso, fun j s ↦ ?_⟩
      rw [hcr_a j s]
      by_cases hja : j = a
      · subst hja
        rw [ite_eq_left rfl, ite_eq_left (by simp), hcr j _, ite_eq_right hna]
        exact congrArg (D₁.crossing j)
          ((show ∀ x y : Fin 4, x + Fin.ofNat 4 (-y).val = x - y by decide) s (θ j))
      · have hm : (j ∈ l ++ [a]) ↔ j ∈ l := by simp [hja]
        rw [ite_eq_right hja, hcr j s]
        by_cases hjl : j ∈ l <;> simp [hm, hjl]
  obtain ⟨hreg, hiso1, hcr⟩ := hfold (List.finRange n) (List.nodup_finRange n)
  refine ⟨hreg, ?_⟩
  rw [unrotateAll]
  set D₁' := (List.finRange n).foldl step D₁
  have hcr' (j : Fin n) (s : Fin 4) : (D₁'.relabel ψ σ).crossing j s = D₂.crossing j s := by
    rw [crossing_relabel, hcr (σ.symm j) s, ite_eq_left (List.mem_finRange _),
      hψ.apply_crossing, sub_add_cancel, Equiv.apply_symm_apply]
  apply PDCode.ext
  · ext z
    obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z
    exact congrArg Fin.val (by simpa [crossing_apply] using hcr' j s)
  · apply Subtype.ext; ext z
    obtain ⟨y, rfl⟩ := ψ.surjective z
    have hep1 : D₁'.edgePair.val y = D₁.edgePair.val y := by simpa using hiso1.2.1 y
    simp [relabel_edgePair, hep1, hψ.2.1]
  · exact (relabel_crossinglessComponentCount D₁' ψ σ).trans (hiso1.2.2.2.trans hψ.2.2.2)
  · funext j
    have hov (D : PDCode n) : D.overPair j = !D.halfEdgeIsOver (D.crossing j 0) := by
      rw [halfEdgeIsOver_crossing, isOver_def]; simp
    rw [hov, hov, hcr' j 0]
    have hrel_iso := D₁'.isDiagramIso_relabel ψ σ
    obtain ⟨y, hy⟩ := ψ.surjective (D₂.crossing j 0)
    have hy1 : D₁'.halfEdgeIsOver y = D₁.halfEdgeIsOver y := by simpa using (hiso1.2.2.1 y).symm
    rw [← hy, hrel_iso.2.2.1 y, hy1, ← hψ.2.2.1 y]

/-- **Diagram isomorphism implies regular isotopy (`\label{prop:rd-iso-reidemeister}`)**: every
diagram isomorphism `ψ : D₁ ⟶ D₂` realizes `D₂` from `D₁` by `rotateCrossing` and `relabel` moves,
hence `RegularEquiv D₁ D₂`. -/
theorem IsDiagramIso.regularEquiv {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) : RegularEquiv D₁ D₂ := by
  obtain ⟨hreg, hrel⟩ := regularEquiv_unrotateAll_and_relabel hψ
  have hrel_reg := regularEquiv_relabel (unrotateAll hψ.slotShift D₁) ψ hψ.crossingPerm
  rw [hrel] at hrel_reg
  exact hreg.trans hrel_reg

/-- Every diagram isomorphism induces unoriented Reidemeister equivalence. -/
theorem IsDiagramIso.reidemeisterEquiv {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) : ReidemeisterEquiv D₁ D₂ :=
  hψ.regularEquiv.reidemeisterEquiv

/-- Planarity is preserved and reflected by diagram isomorphisms. -/
theorem IsDiagramIso.isPlanar_iff {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) : D₁.IsPlanar ↔ D₂.IsPlanar :=
  hψ.reidemeisterEquiv.isPlanar_iff

/-- Component count is invariant under diagram isomorphisms. -/
theorem IsDiagramIso.componentCount_eq {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) : D₁.componentCount = D₂.componentCount :=
  hψ.reidemeisterEquiv.componentCount_eq

/-- Reducedness (`IsReduced`) is preserved and reflected by diagram isomorphisms. -/
theorem IsDiagramIso.isReduced_iff {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) : D₁.IsReduced ↔ D₂.IsReduced := by
  have hcomm (z : Fin (4 * n)) : ψ (D₁.facePerm z) = D₂.facePerm (ψ z) := by
    simp [facePerm_def, hψ.2.1, hψ.1]
  have hsemi : SemiconjBy ψ D₁.facePerm D₂.facePerm :=
    Perm.ext hcomm
  have hface {x y : Fin (4 * n)} :
      D₁.facePerm.SameCycle x y ↔ D₂.facePerm.SameCycle (ψ x) (ψ y) := by
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    · have hpow := congrArg (fun g : Perm (Fin (4 * n)) ↦ g x) (hsemi.zpow_right k)
      exact hpow.symm.trans (congrArg ψ hk)
    · have hpow := congrArg (fun g : Perm (Fin (4 * n)) ↦ g x) (hsemi.zpow_right k)
      exact ψ.injective (hpow.trans hk)
  rw [D₁.isReduced_iff_forall_slot, D₂.isReduced_iff_forall_slot]
  refine ⟨fun h1 j t ↦ ?_, fun h2 i s ↦ ?_⟩
  · set i := hψ.crossingPerm.symm j
    set s := t - hψ.slotShift i
    have ht1 : D₂.crossing j t = ψ (D₁.crossing i s) := by
      rw [hψ.apply_crossing]; simp [i, s]
    have ht2 : D₂.crossing j (t + 2) = ψ (D₁.crossing i (s + 2)) := by
      rw [hψ.apply_crossing, hψ.crossingPerm.apply_symm_apply]
      congr 1
      exact ((show ∀ a b : Fin 4, a - b + 2 + b = a + 2 by decide) t (hψ.slotShift i)).symm
    rw [ne_eq, D₂.face_eq_face_iff, ht1, ht2, ← hface, ← D₁.face_eq_face_iff]
    exact h1 i s
  · rw [ne_eq, D₁.face_eq_face_iff, hface, hψ.apply_crossing, hψ.apply_crossing,
      ← D₂.face_eq_face_iff]
    rw [(show ∀ a b : Fin 4, a + 2 + b = a + b + 2 by decide) s (hψ.slotShift i)]
    exact h2 _ _

/-- Fox determinant is invariant under diagram isomorphisms on planar `1`-component diagrams. -/
theorem IsDiagramIso.foxDeterminant_eq {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (hψ : D₁.IsDiagramIso D₂ ψ) (hplan : D₁.IsPlanar) (hc : D₁.componentCount = 1) :
    D₁.foxDeterminant = D₂.foxDeterminant :=
  hψ.reidemeisterEquiv.foxDeterminant_eq hplan hc

/-- Half-edge permutation `crossingSlotEquiv n (i, s) ↦ crossingSlotEquiv n (σ i, s + θ i)`
implementing the wreath-product group $S_n \ltimes (\mathbb{Z}/4\mathbb{Z})^n$ on standardly
half-edge labelled diagram codes. -/
def portShiftPerm (σ : Perm (Fin n)) (θ : Fin n → Fin 4) : Perm (Fin (4 * n)) :=
  (crossingSlotEquiv n).permCongr
    ((Equiv.prodCongrRight fun i ↦ Equiv.addRight (θ i)).trans
      (Equiv.prodCongr σ (Equiv.refl (Fin 4))))

/-- Definitional unfolding of `TauCeti.PDCode.portShiftPerm`. -/
theorem portShiftPerm_def (σ : Perm (Fin n)) (θ : Fin n → Fin 4) :
    portShiftPerm σ θ = (crossingSlotEquiv n).permCongr
      ((Equiv.prodCongrRight fun i ↦ Equiv.addRight (θ i)).trans
        (Equiv.prodCongr σ (Equiv.refl (Fin 4)))) := (rfl)

/-- Evaluation of `portShiftPerm σ θ` on `crossingSlotEquiv n (i, s)`. -/
@[simp, grind =]
theorem portShiftPerm_crossingSlotEquiv (σ : Perm (Fin n)) (θ : Fin n → Fin 4)
    (i : Fin n) (s : Fin 4) :
    portShiftPerm σ θ (crossingSlotEquiv n (i, s)) = crossingSlotEquiv n (σ i, s + θ i) := by
  simp [portShiftPerm, Equiv.permCongr_apply]

/-- Action of `(σ, θ) ∈ Perm (Fin n) × (Fin n → Fin 4)` on a standardly half-edge labelled diagram
code `D : PDCode n`, producing a standardly half-edge labelled code (`halfEdge = 1`). -/
def portShiftCode (σ : Perm (Fin n)) (θ : Fin n → Fin 4) (D : PDCode n) : PDCode n where
  halfEdge := 1
  edgePair := PerfectMatching.congr (portShiftPerm σ θ) D.edgePair
  crossinglessComponentCount := D.crossinglessComponentCount
  overPair j := !D.isOver (σ.symm j) (-θ (σ.symm j))

/-- Definitional unfolding of `TauCeti.PDCode.portShiftCode`. -/
theorem portShiftCode_def (σ : Perm (Fin n)) (θ : Fin n → Fin 4) (D : PDCode n) :
    portShiftCode σ θ D =
      { halfEdge := 1
        edgePair := PerfectMatching.congr (portShiftPerm σ θ) D.edgePair
        crossinglessComponentCount := D.crossinglessComponentCount
        overPair := fun j ↦ !D.isOver (σ.symm j) (-θ (σ.symm j)) } := (rfl)

@[simp]
theorem portShiftCode_halfEdge (σ : Perm (Fin n)) (θ : Fin n → Fin 4) (D : PDCode n) :
    (portShiftCode σ θ D).halfEdge = 1 := (rfl)

@[simp]
theorem portShiftCode_edgePair (σ : Perm (Fin n)) (θ : Fin n → Fin 4) (D : PDCode n) :
    (portShiftCode σ θ D).edgePair = PerfectMatching.congr (portShiftPerm σ θ) D.edgePair := (rfl)

@[simp]
theorem portShiftCode_crossinglessComponentCount (σ : Perm (Fin n)) (θ : Fin n → Fin 4)
    (D : PDCode n) :
    (portShiftCode σ θ D).crossinglessComponentCount = D.crossinglessComponentCount := (rfl)

@[simp]
theorem portShiftCode_overPair (σ : Perm (Fin n)) (θ : Fin n → Fin 4) (D : PDCode n)
    (j : Fin n) :
    (portShiftCode σ θ D).overPair j = !D.isOver (σ.symm j) (-θ (σ.symm j)) := (rfl)

/-- For standardly half-edge labelled `D` (`D.halfEdge = 1`), `portShiftPerm σ θ` is a diagram
isomorphism `D ⟶ portShiftCode σ θ D`. -/
theorem isDiagramIso_portShiftCode {D : PDCode n} (h1 : D.halfEdge = 1) (σ : Perm (Fin n))
    (θ : Fin n → Fin 4) : D.IsDiagramIso (portShiftCode σ θ D) (portShiftPerm σ θ) := by
  have hcrD (i : Fin n) (s : Fin 4) : D.crossing i s = crossingSlotEquiv n (i, s) := by
    simp [crossing_apply, h1]
  have hcrP (j : Fin n) (t : Fin 4) :
      (portShiftCode σ θ D).crossing j t = crossingSlotEquiv n (j, t) := by
    simp [crossing_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, rfl⟩
  · obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective h
    rw [← hcrD i s, crossingRotation_apply_crossing, hcrD, portShiftPerm_crossingSlotEquiv]
    conv_rhs =>
      rw [hcrD i s, portShiftPerm_crossingSlotEquiv, ← hcrP (σ i) (s + θ i),
        crossingRotation_apply_crossing, hcrP]
    congr 1; ext
    · rfl
    · exact congrArg Fin.val ((show ∀ a b : Fin 4, a + 1 + b = a + b + 1 by decide) s (θ i))
  · simp [portShiftCode]
  · obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective h
    rw [portShiftPerm_crossingSlotEquiv, ← hcrP, halfEdgeIsOver_crossing, ← hcrD,
      halfEdgeIsOver_crossing, isOver_def, isOver_def, portShiftCode]
    simp only [isOver_def, Equiv.symm_apply_apply]
    generalize D.overPair i = b
    generalize θ i = d
    revert b s d; decide

/-- Every diagram isomorphism between standardly half-edge labelled codes `D₁` and `D₂` has the
form `portShiftPerm hψ.crossingPerm hψ.slotShift`, with `D₂ = portShiftCode ... D₁`. -/
theorem eq_portShiftCode_of_isDiagramIso {D₁ D₂ : PDCode n} {ψ : Perm (Fin (4 * n))}
    (h1 : D₁.halfEdge = 1) (h2 : D₂.halfEdge = 1) (hψ : D₁.IsDiagramIso D₂ ψ) :
    ψ = portShiftPerm hψ.crossingPerm hψ.slotShift ∧
      D₂ = portShiftCode hψ.crossingPerm hψ.slotShift D₁ := by
  have hψ_eq : ψ = portShiftPerm hψ.crossingPerm hψ.slotShift := by
    ext h
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective h
    have hc1 : crossingSlotEquiv n (i, s) = D₁.crossing i s := by simp [crossing_apply, h1]
    have hc2 (j : Fin n) (t : Fin 4) : D₂.crossing j t = crossingSlotEquiv n (j, t) := by
      simp [crossing_apply, h2]
    rw [portShiftPerm_crossingSlotEquiv, hc1, hψ.apply_crossing, hc2]
  refine ⟨hψ_eq, ?_⟩
  have hisoP := isDiagramIso_portShiftCode h1 hψ.crossingPerm hψ.slotShift
  rw [← hψ_eq] at hisoP
  apply PDCode.ext
  · rw [h2]; rfl
  · apply Subtype.ext
    ext z
    obtain ⟨y, rfl⟩ := ψ.surjective z
    simp [portShiftCode, ← hψ_eq, hψ.2.1]
  · exact hψ.2.2.2.symm
  · funext j
    have hov (D : PDCode n) (hD : D.halfEdge = 1) :
        D.overPair j = !D.halfEdgeIsOver (crossingSlotEquiv n (j, 0)) := by
      have hc : crossingSlotEquiv n (j, 0) = D.crossing j 0 := by simp [crossing_apply, hD]
      rw [hc, halfEdgeIsOver_crossing, isOver_def]; simp
    rw [hov D₂ h2, hov _ rfl]
    obtain ⟨y, hy⟩ := ψ.surjective (crossingSlotEquiv n (j, 0))
    rw [← hy, hψ.2.2.1 y, hisoP.2.2.1 y]

end DiagramIsomorphism

section RootedOrientation

variable {n : ℕ}

/-- Canonical root-induced orientation bit `ε_{D, r}(h)` on a `1`-component diagram code `D`,
taking `true` on the `D.componentPerm`-cycle of the root `r` and `false` on its opposite cycle. -/
noncomputable def rootedOrientation (D : PDCode n) (r : Fin (4 * n)) : Fin (4 * n) → Bool :=
  fun h ↦ @decide (D.componentPerm.SameCycle r h) (Classical.propDecidable _)

/-- Definitional unfolding of `TauCeti.PDCode.rootedOrientation`. -/
theorem rootedOrientation_def (D : PDCode n) (r h : Fin (4 * n)) :
    D.rootedOrientation r h = @decide (D.componentPerm.SameCycle r h) (Classical.propDecidable _) :=
  (rfl)

/-- Definitional characterization of `TauCeti.PDCode.rootedOrientation`. -/
@[grind =]
theorem rootedOrientation_eq_true_iff (D : PDCode n) (r h : Fin (4 * n)) :
    D.rootedOrientation r h = true ↔ D.componentPerm.SameCycle r h := by
  simp [rootedOrientation]

@[simp]
theorem rootedOrientation_self (D : PDCode n) (r : Fin (4 * n)) :
    D.rootedOrientation r r = true :=
  (D.rootedOrientation_eq_true_iff r r).mpr (SameCycle.refl D.componentPerm r)

/-- On a `1`-component crossing shadow, `D.edgePair` complements `D.rootedOrientation r`. -/
theorem rootedOrientation_edgePair {D : PDCode n} (hc : D.crossingComponentCount = 1)
    (r h : Fin (4 * n)) :
    D.rootedOrientation r (D.edgePair.val h) = !D.rootedOrientation r h := by
  classical
  have h1 : ¬ (D.componentPerm.SameCycle r (D.edgePair.val h) ∧ D.componentPerm.SameCycle r h) := by
    rintro ⟨hre, hrh⟩
    exact D.not_sameCycle_componentPerm_edgePair h (hrh.symm.trans hre)
  have h2 : D.componentPerm.SameCycle r (D.edgePair.val h) ∨ D.componentPerm.SameCycle r h := by
    simpa [or_comm] using D.sameCycle_componentPerm_or_edgePair hc r h
  rcases h2 with hre | hrh
  · have hnh : ¬ D.componentPerm.SameCycle r h := fun hh ↦ h1 ⟨hre, hh⟩
    simp [rootedOrientation, hre, hnh]
  · have hne : ¬ D.componentPerm.SameCycle r (D.edgePair.val h) := fun he ↦ h1 ⟨he, hrh⟩
    simp [rootedOrientation, hne, hrh]

/-- On a `1`-component crossing shadow, `D.crossingTurn` complements `D.rootedOrientation r`. -/
theorem rootedOrientation_crossingTurn {D : PDCode n} (hc : D.crossingComponentCount = 1)
    (r h : Fin (4 * n)) :
    D.rootedOrientation r (D.crossingTurn h) = !D.rootedOrientation r h := by
  have hsc : D.componentPerm.SameCycle r (D.crossingTurn h) ↔
      D.componentPerm.SameCycle r (D.edgePair.val h) := by
    rw [show D.crossingTurn h = D.componentPerm (D.edgePair.val h) by simp [componentPerm_def],
      sameCycle_apply_right]
  have hsame : D.rootedOrientation r (D.crossingTurn h) =
      D.rootedOrientation r (D.edgePair.val h) :=
    Bool.eq_iff_iff.mpr ((D.rootedOrientation_eq_true_iff _ _).trans
      (hsc.trans (D.rootedOrientation_eq_true_iff _ _).symm))
  exact hsame.trans (D.rootedOrientation_edgePair hc r h)

/-- Canonical oriented PD-code `D^{or}` determined by a `1`-component rooted diagram `(D, r)`. -/
noncomputable def toRootedOrientedPDCode (D : PDCode n) (hc : D.componentCount = 1)
    (r : Fin (4 * n)) : OrientedPDCode n where
  toPDCode := D
  orientation := D.rootedOrientation r
  orientation_edgePair h := by
    have hpos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact Fin.elim0 r
    exact D.rootedOrientation_edgePair ((D.componentCount_eq_one_iff_of_pos hpos).mp hc).1 r h
  orientation_oppositeCrossingSlot i slot := by
    have hpos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact Fin.elim0 r
    have hcc : D.crossingComponentCount = 1 :=
      ((D.componentCount_eq_one_iff_of_pos hpos).mp hc).1
    have hct : D.halfEdge (crossingSlotEquiv n (i, oppositeCrossingSlot slot)) =
        D.crossingTurn (D.crossing i slot) := by
      rw [← crossing_apply, crossingTurn_apply_crossing, oppositeCrossingSlot_apply]
    rw [hct, D.rootedOrientation_crossingTurn hcc, ← crossing_apply]
  crossinglessComponents := 0
  card_crossinglessComponents := by
    have hpos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact Fin.elim0 r
    have h0 := ((D.componentCount_eq_one_iff_of_pos hpos).mp hc).2
    simp [h0]

@[simp]
theorem toRootedOrientedPDCode_toPDCode (D : PDCode n) (hc : D.componentCount = 1)
    (r : Fin (4 * n)) :
    (D.toRootedOrientedPDCode hc r).toPDCode = D := (rfl)

@[simp]
theorem toRootedOrientedPDCode_orientation (D : PDCode n) (hc : D.componentCount = 1)
    (r h : Fin (4 * n)) :
    (D.toRootedOrientedPDCode hc r).orientation h = D.rootedOrientation r h := (rfl)

@[simp]
theorem toRootedOrientedPDCode_crossinglessComponents (D : PDCode n) (hc : D.componentCount = 1)
    (r : Fin (4 * n)) :
    (D.toRootedOrientedPDCode hc r).crossinglessComponents = 0 := (rfl)

/-- Every diagram isomorphism `ψ : D₁ ⟶ D₂` conjugates `D₁.componentPerm` to `D₂.componentPerm`,
hence preserves the canonical root-induced orientation (`\label{prop:rd-iso-reidemeister}`). -/
theorem IsRootedDiagramIso.rootedOrientation_apply {D₁ D₂ : PDCode n} {r₁ r₂ : Fin (4 * n)}
    {ψ : Perm (Fin (4 * n))} (hψ : IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ) (h : Fin (4 * n)) :
    D₂.rootedOrientation r₂ (ψ h) = D₁.rootedOrientation r₁ h := by
  have hcomm (z : Fin (4 * n)) : ψ (D₁.componentPerm z) = D₂.componentPerm (ψ z) := by
    have hturn (w : Fin (4 * n)) : ψ (D₁.crossingTurn w) = D₂.crossingTurn (ψ w) := by
      rw [← D₁.crossingRotation_sq, ← D₂.crossingRotation_sq, sq, sq, Perm.mul_apply,
        Perm.mul_apply, hψ.1.1, hψ.1.1]
    rw [componentPerm_def, componentPerm_def, Perm.mul_apply, Perm.mul_apply,
      hturn (D₁.edgePair.val z), hψ.1.2.1 z]
  have hsemi : SemiconjBy ψ D₁.componentPerm D₂.componentPerm := Perm.ext hcomm
  have hsame : D₂.componentPerm.SameCycle r₂ (ψ h) ↔ D₁.componentPerm.SameCycle r₁ h := by
    rw [← hψ.2]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    · have hpow := congrArg (fun g : Perm (Fin (4 * n)) ↦ g r₁) (hsemi.zpow_right k)
      exact ψ.injective (hpow.trans hk)
    · have hpow := congrArg (fun g : Perm (Fin (4 * n)) ↦ g r₁) (hsemi.zpow_right k)
      exact hpow.symm.trans (congrArg ψ hk)
  simp only [rootedOrientation, decide_eq_decide]
  exact hsame

private def rotateOrientedIter (k : ℕ) (i : Fin n) (O : OrientedPDCode n) : OrientedPDCode n :=
  (fun O' : OrientedPDCode n ↦ O'.rotateCrossing i)^[k] O

private theorem rotateOrientedIter_props (k : ℕ) (i : Fin n) (O : OrientedPDCode n) :
    OrientedPDCode.RegularEquiv O (rotateOrientedIter k i O) ∧
      (rotateOrientedIter k i O).toPDCode = rotateCrossingIter k i O.toPDCode ∧
      (rotateOrientedIter k i O).orientation = O.orientation ∧
      (rotateOrientedIter k i O).crossinglessComponents = O.crossinglessComponents := by
  induction k with
  | zero => exact ⟨.refl O, rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hreg, hpd, hori, hcl⟩ := ih
    rw [rotateOrientedIter, Function.iterate_succ_apply',
      rotateCrossingIter, Function.iterate_succ_apply']
    exact ⟨hreg.trans (OrientedPDCode.regularEquiv_rotateCrossing _ i),
      (OrientedPDCode.toPDCode_rotateCrossing _ i).trans (congrArg (·.rotateCrossing i) hpd),
      (OrientedPDCode.rotateCrossing_orientation _ i).trans hori,
      (OrientedPDCode.rotateCrossing_crossinglessComponents _ i).trans hcl⟩

/-- Rooted diagram isomorphisms lift to oriented regular isotopy on the canonical root-oriented
codes `D^{or}` (`\label{prop:rd-iso-reidemeister}`). -/
theorem IsRootedDiagramIso.toRootedOrientedPDCode_regularEquiv {D₁ D₂ : PDCode n}
    {r₁ r₂ : Fin (4 * n)} {ψ : Perm (Fin (4 * n))} (hψ : IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ)
    (hc₁ : D₁.componentCount = 1) (hc₂ : D₂.componentCount = 1) :
    OrientedPDCode.RegularEquiv
      (D₁.toRootedOrientedPDCode hc₁ r₁) (D₂.toRootedOrientedPDCode hc₂ r₂) := by
  set O₁ := D₁.toRootedOrientedPDCode hc₁ r₁
  set O₂ := D₂.toRootedOrientedPDCode hc₂ r₂
  let stepO (O' : OrientedPDCode n) (i : Fin n) : OrientedPDCode n :=
    rotateOrientedIter (-hψ.1.slotShift i).val i O'
  let stepD (D' : PDCode n) (i : Fin n) : PDCode n :=
    rotateCrossingIter (-hψ.1.slotShift i).val i D'
  have hfold (l : List (Fin n)) (O : OrientedPDCode n) :
      OrientedPDCode.RegularEquiv O (l.foldl stepO O) ∧
        (l.foldl stepO O).toPDCode = l.foldl stepD O.toPDCode ∧
        (l.foldl stepO O).orientation = O.orientation ∧
        (l.foldl stepO O).crossinglessComponents = O.crossinglessComponents := by
    induction l generalizing O with
    | nil => exact ⟨.refl O, rfl, rfl, rfl⟩
    | cons a l ih =>
      simp only [List.foldl_cons]
      obtain ⟨hr_a, hpd_a, hori_a, hcl_a⟩ := rotateOrientedIter_props (-hψ.1.slotShift a).val a O
      obtain ⟨hr_l, hpd_l, hori_l, hcl_l⟩ := ih (stepO O a)
      exact ⟨hr_a.trans hr_l, hpd_l.trans (congrArg (l.foldl stepD) hpd_a),
        hori_l.trans hori_a, hcl_l.trans hcl_a⟩
  obtain ⟨hreg, hpd, hori, hcl⟩ := hfold (List.finRange n) O₁
  obtain ⟨_, hrel_pd⟩ := regularEquiv_unrotateAll_and_relabel hψ.1
  set O₁' := (List.finRange n).foldl stepO O₁
  have hrel_eq : O₁'.relabel ψ hψ.1.crossingPerm = O₂ := by
    apply OrientedPDCode.ext
    · rw [OrientedPDCode.relabel_toPDCode, hpd]; exact hrel_pd
    · funext z; obtain ⟨y, rfl⟩ := ψ.surjective z
      rw [OrientedPDCode.relabel_orientation, Equiv.symm_apply_apply, congrFun hori y]
      exact (hψ.rootedOrientation_apply y).symm
    · rw [OrientedPDCode.relabel_crossinglessComponents, hcl]; rfl
  have hrel_reg := OrientedPDCode.regularEquiv_relabel O₁' ψ hψ.1.crossingPerm
  rw [hrel_eq] at hrel_reg
  exact hreg.trans hrel_reg

/-- Rooted diagram isomorphisms lift to oriented Reidemeister equivalence on the canonical
root-oriented codes `D^{or}` (`\label{prop:rd-iso-reidemeister}`). -/
theorem IsRootedDiagramIso.toRootedOrientedPDCode_reidemeisterEquiv {D₁ D₂ : PDCode n}
    {r₁ r₂ : Fin (4 * n)} {ψ : Perm (Fin (4 * n))} (hψ : IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ)
    (hc₁ : D₁.componentCount = 1) (hc₂ : D₂.componentCount = 1) :
    OrientedPDCode.ReidemeisterEquiv
      (D₁.toRootedOrientedPDCode hc₁ r₁) (D₂.toRootedOrientedPDCode hc₂ r₂) :=
  (hψ.toRootedOrientedPDCode_regularEquiv hc₁ hc₂).reidemeisterEquiv

/-- Normalized Alexander polynomial is invariant under rooted diagram isomorphisms on planar
`1`-component diagrams (`\label{prop:rd-iso-reidemeister}`). -/
theorem IsRootedDiagramIso.normalizedAlexanderPoly_eq {D₁ D₂ : PDCode n}
    {r₁ r₂ : Fin (4 * n)} {ψ : Perm (Fin (4 * n))} (hψ : IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ)
    (hplan : D₁.IsPlanar) (hc₁ : D₁.componentCount = 1) (hc₂ : D₂.componentCount = 1) :
    (D₁.toRootedOrientedPDCode hc₁ r₁).normalizedAlexanderPoly =
      (D₂.toRootedOrientedPDCode hc₂ r₂).normalizedAlexanderPoly :=
  (hψ.toRootedOrientedPDCode_reidemeisterEquiv hc₁ hc₂).normalizedAlexanderPoly_eq
    (by simpa using hplan) hc₁

end RootedOrientation

section RigidityAndEnsembles

/-- Ensemble mode: general (`gen`, `n ≥ 1`) or diagrammatically reduced (`red`, `n ≥ 3`). -/
inductive DiagramMode : Type
  | gen
  | red
  deriving DecidableEq, Repr

/-- Minimum crossing threshold `n₀(gen) = 1`, `n₀(red) = 3`. -/
@[expose] def DiagramMode.threshold : DiagramMode → ℕ
  | .gen => 1
  | .red => 3

@[simp]
theorem DiagramMode.threshold_gen : DiagramMode.gen.threshold = 1 := rfl

@[simp]
theorem DiagramMode.threshold_red : DiagramMode.red.threshold = 3 := rfl

/-- Admissibility predicate on a standardly half-edge labelled rooted diagram `(D, r)` for mode
`mode`: `D.halfEdge = 1`, `D.IsPlanar`, `D.componentCount = 1`, and if `mode = .red` then
`D.IsReduced`. -/
@[expose] def IsLabelledEnsembleMember (mode : DiagramMode) {n : ℕ}
    (x : PDCode n × Fin (4 * n)) : Prop :=
  x.1.halfEdge = 1 ∧ x.1.IsPlanar ∧ x.1.componentCount = 1 ∧
    (mode = .red → x.1.IsReduced)

/-- Definitional unfolding of `TauCeti.PDCode.IsLabelledEnsembleMember`. -/
theorem isLabelledEnsembleMember_def (mode : DiagramMode) {n : ℕ}
    (x : PDCode n × Fin (4 * n)) :
    IsLabelledEnsembleMember mode x =
      (x.1.halfEdge = 1 ∧ x.1.IsPlanar ∧ x.1.componentCount = 1 ∧
        (mode = .red → x.1.IsReduced)) := (rfl)

@[grind =]
theorem isLabelledEnsembleMember_iff {mode : DiagramMode} {n : ℕ}
    {x : PDCode n × Fin (4 * n)} :
    IsLabelledEnsembleMember mode x ↔
      x.1.halfEdge = 1 ∧ x.1.IsPlanar ∧ x.1.componentCount = 1 ∧
        (mode = .red → x.1.IsReduced) := Iff.rfl

/-- Standard-labelled finite ensemble `L_n^{mode}` (`\label{thm:rd-labelled-rigidity}`). -/
@[expose] def LabelledRootedDiagram (mode : DiagramMode) (n : ℕ) : Type :=
  {x : PDCode n × Fin (4 * n) // IsLabelledEnsembleMember mode x}

/-- Setoid of rooted diagram isomorphisms on `LabelledRootedDiagram mode n`. -/
@[expose] def LabelledRootedDiagram.isoSetoid (mode : DiagramMode) (n : ℕ) :
    Setoid (LabelledRootedDiagram mode n) where
  r x y := RootedIso x.1 y.1
  iseqv := ⟨fun x ↦ RootedIso.refl x.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Chapman's rooted isomorphism class ensemble `D_n^{mode} = L_n^{mode} / ≃`
(`\label{prop:rd-twist-nonempty}`). -/
@[expose] def ChapmanDiagram (mode : DiagramMode) (n : ℕ) : Type :=
  Quotient (LabelledRootedDiagram.isoSetoid mode n)

/-- Quotient projection `π : L_n^{mode} ↠ D_n^{mode}`. -/
def toChapmanDiagram (mode : DiagramMode) (n : ℕ) :
    LabelledRootedDiagram mode n → ChapmanDiagram mode n :=
  Quotient.mk (LabelledRootedDiagram.isoSetoid mode n)

/-- Definitional unfolding of `TauCeti.PDCode.toChapmanDiagram`. -/
theorem toChapmanDiagram_def (mode : DiagramMode) (n : ℕ) (x : LabelledRootedDiagram mode n) :
    toChapmanDiagram mode n x = Quotient.mk (LabelledRootedDiagram.isoSetoid mode n) x := (rfl)

@[simp, grind =]
theorem toChapmanDiagram_eq_iff {mode : DiagramMode} {n : ℕ}
    {x y : LabelledRootedDiagram mode n} :
    toChapmanDiagram mode n x = toChapmanDiagram mode n y ↔ RootedIso x.1 y.1 :=
  Quotient.eq

/-- Surjectivity of the quotient projection `toChapmanDiagram mode n`. -/
theorem toChapmanDiagram_surjective (mode : DiagramMode) (n : ℕ) :
    Function.Surjective (toChapmanDiagram mode n) :=
  Quotient.mk_surjective

/-- Finiteness of `LabelledRootedDiagram mode n`. -/
noncomputable instance instFintypeLabelledRootedDiagram (mode : DiagramMode) (n : ℕ) :
    Fintype (LabelledRootedDiagram mode n) := by
  classical
  have hinj : Function.Injective (fun x : LabelledRootedDiagram mode n ↦
      (x.1.1.edgePair, x.1.1.overPair, x.1.2)) := by
    intro ⟨⟨D₁, r₁⟩, h₁⟩ ⟨⟨D₂, r₂⟩, h₂⟩ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hep, hov, hr⟩ := heq
    have hc1 : D₁.crossinglessComponentCount = 0 := by
      have hpos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact Fin.elim0 r₁
      exact ((D₁.componentCount_eq_one_iff_of_pos hpos).mp h₁.2.2.1).2
    have hc2 : D₂.crossinglessComponentCount = 0 := by
      have hpos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact Fin.elim0 r₂
      exact ((D₂.componentCount_eq_one_iff_of_pos hpos).mp h₂.2.2.1).2
    have hD : D₁ = D₂ := PDCode.ext (h₁.1.trans h₂.1.symm) hep (hc1.trans hc2.symm) hov
    subst hD; subst hr; rfl
  exact Fintype.ofInjective _ hinj

/-- Classical decidable equality on `LabelledRootedDiagram mode n`. -/
noncomputable instance instDecidableEqLabelledRootedDiagram (mode : DiagramMode) (n : ℕ) :
    DecidableEq (LabelledRootedDiagram mode n) :=
  Classical.decEq _

/-- Finiteness of `ChapmanDiagram mode n`. -/
noncomputable instance instFintypeChapmanDiagram (mode : DiagramMode) (n : ℕ) :
    Fintype (ChapmanDiagram mode n) := by
  classical exact Quotient.fintype (LabelledRootedDiagram.isoSetoid mode n)

/-- Classical decidable equality on `ChapmanDiagram mode n`. -/
noncomputable instance instDecidableEqChapmanDiagram (mode : DiagramMode) (n : ℕ) :
    DecidableEq (ChapmanDiagram mode n) :=
  Classical.decEq _

/-- Action of `(σ, θ) ∈ Perm (Fin n) × (Fin n → Fin 4)` on `(D, r)` preserving
`IsLabelledEnsembleMember mode`. -/
def portShiftMember {mode : DiagramMode} {n : ℕ} (g : Perm (Fin n) × (Fin n → Fin 4))
    (x : LabelledRootedDiagram mode n) : LabelledRootedDiagram mode n where
  val := (portShiftCode g.1 g.2 x.1.1, portShiftPerm g.1 g.2 x.1.2)
  property := by
    have hiso := isDiagramIso_portShiftCode x.2.1 g.1 g.2
    refine ⟨rfl, hiso.isPlanar_iff.mp x.2.2.1,
      hiso.componentCount_eq.symm.trans x.2.2.2.1, fun hm ↦
        hiso.isReduced_iff.mp (x.2.2.2.2 hm)⟩

@[simp]
theorem portShiftMember_val {mode : DiagramMode} {n : ℕ} (g : Perm (Fin n) × (Fin n → Fin 4))
    (x : LabelledRootedDiagram mode n) :
    (portShiftMember g x).1 = (portShiftCode g.1 g.2 x.1.1, portShiftPerm g.1 g.2 x.1.2) := (rfl)

/-- `portShiftMember g x` is rooted diagram-isomorphic to `x`. -/
theorem rootedIso_portShiftMember {mode : DiagramMode} {n : ℕ}
    (g : Perm (Fin n) × (Fin n → Fin 4)) (x : LabelledRootedDiagram mode n) :
    RootedIso x.1 (portShiftMember g x).1 :=
  ⟨portShiftPerm g.1 g.2, isDiagramIso_portShiftCode x.2.1 g.1 g.2, rfl⟩

/-- **Rooted fiber characterization (`\label{thm:rd-labelled-rigidity}`(2))**: the wreath-product
group `Perm (Fin n) × (Fin n → Fin 4)` (of cardinality `n! * 4 ^ n`) acts freely and transitively on
every fiber of `toChapmanDiagram mode n`. -/
theorem card_fiber_eq (mode : DiagramMode) (n : ℕ) (C : ChapmanDiagram mode n) :
    (Finset.univ.filter fun x : LabelledRootedDiagram mode n ↦
      toChapmanDiagram mode n x = C).card = Nat.factorial n * 4 ^ n := by
  classical
  obtain ⟨x₀, rfl⟩ := toChapmanDiagram_surjective mode n C
  let G := Perm (Fin n) × (Fin n → Fin 4)
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 x₀.1.2
    · exact hn
  have hcc : x₀.1.1.crossingComponentCount = 1 :=
    ((x₀.1.1.componentCount_eq_one_iff_of_pos hpos).mp x₀.2.2.2.1).1
  have hconn : x₀.1.1.toPermutationTriple.IsConnected :=
    isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc
  let f : G → LabelledRootedDiagram mode n := fun g ↦ portShiftMember g x₀
  have hmem (g : G) : toChapmanDiagram mode n (f g) = toChapmanDiagram mode n x₀ :=
    Quotient.sound (rootedIso_portShiftMember g x₀).symm
  have hinj : Function.Injective f := by
    intro g₁ g₂ heq
    have heq1 : (f g₁).1 = (f g₂).1 := congrArg Subtype.val heq
    have hD : (f g₁).1.1 = (f g₂).1.1 := congrArg Prod.fst heq1
    have hr : (f g₁).1.2 = (f g₂).1.2 := congrArg Prod.snd heq1
    have h1 : IsRootedDiagramIso x₀.1.1 x₀.1.2 (f g₁).1.1 (f g₁).1.2 (portShiftPerm g₁.1 g₁.2) :=
      ⟨isDiagramIso_portShiftCode x₀.2.1 g₁.1 g₁.2, rfl⟩
    have h2 : IsRootedDiagramIso x₀.1.1 x₀.1.2 (f g₁).1.1 (f g₁).1.2 (portShiftPerm g₂.1 g₂.2) := by
      refine ⟨?_, ?_⟩
      · rw [hD]; exact isDiagramIso_portShiftCode x₀.2.1 g₂.1 g₂.2
      · exact hr.symm
    have hperm : portShiftPerm g₁.1 g₁.2 = portShiftPerm g₂.1 g₂.2 :=
      IsRootedDiagramIso.unique hconn h1 h2
    ext1
    · ext i
      have h0 := congrArg (fun p : Perm (Fin (4 * n)) ↦ p (crossingSlotEquiv n (i, 0))) hperm
      simp only [portShiftPerm_crossingSlotEquiv, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq] at h0
      exact congrArg Fin.val h0.1
    · funext i
      have h0 := congrArg (fun p : Perm (Fin (4 * n)) ↦ p (crossingSlotEquiv n (i, 0))) hperm
      simp only [portShiftPerm_crossingSlotEquiv, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
        zero_add] at h0
      exact h0.2
  have himage : Finset.univ.image f = Finset.univ.filter
      (fun x : LabelledRootedDiagram mode n ↦
        toChapmanDiagram mode n x = toChapmanDiagram mode n x₀) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, rfl⟩; exact hmem g
    · intro hqx
      obtain ⟨ψ, hψ⟩ := Quotient.exact hqx
      have hψ_symm : IsRootedDiagramIso x₀.1.1 x₀.1.2 x.1.1 x.1.2 ψ⁻¹ :=
        ⟨hψ.1.symm, by simp [← hψ.2]⟩
      obtain ⟨hψ_eq', hD_eq'⟩ := eq_portShiftCode_of_isDiagramIso x₀.2.1 x.2.1 hψ_symm.1
      refine ⟨(hψ_symm.1.crossingPerm, hψ_symm.1.slotShift), ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact hD_eq'.symm
      · change portShiftPerm hψ_symm.1.crossingPerm hψ_symm.1.slotShift x₀.1.2 = x.1.2
        rw [← hψ_eq', hψ_symm.2]
  rw [← himage, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Exact total cardinality of `LabelledRootedDiagram mode n`
(`\label{thm:rd-labelled-rigidity}`(2)). -/
theorem card_labelledRootedDiagram_eq (mode : DiagramMode) (n : ℕ) :
    Fintype.card (LabelledRootedDiagram mode n) =
      Nat.factorial n * 4 ^ n * Fintype.card (ChapmanDiagram mode n) := by
  classical
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := toChapmanDiagram mode n) (s := (Finset.univ : Finset (LabelledRootedDiagram mode n)))
    (t := (Finset.univ : Finset (ChapmanDiagram mode n))) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  have hfib : ∀ C ∈ (Finset.univ : Finset (ChapmanDiagram mode n)),
      (Finset.univ.filter fun x ↦ toChapmanDiagram mode n x = C).card =
        Nat.factorial n * 4 ^ n := fun C _ ↦ card_fiber_eq mode n C
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Uniform pushforward probability (`\label{cor:rd-uniform-pushforward}`)**: the fraction of
labelled rooted diagrams projecting into a given rooted isomorphism class `C` equals
`1 / |D_n^{mode}|`. -/
theorem uniform_pushforward_probability (mode : DiagramMode) (n : ℕ) (C : ChapmanDiagram mode n) :
    ((Finset.univ.filter fun x : LabelledRootedDiagram mode n ↦
        toChapmanDiagram mode n x = C).card : ℚ) /
        (Fintype.card (LabelledRootedDiagram mode n) : ℚ) =
      1 / (Fintype.card (ChapmanDiagram mode n) : ℚ) := by
  have hposC : (0 : ℚ) < (Fintype.card (ChapmanDiagram mode n) : ℚ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨C⟩
  have hposG : (0 : ℚ) < ((Nat.factorial n * 4 ^ n : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos n) (pow_pos (by norm_num) n)
  rw [card_fiber_eq, card_labelledRootedDiagram_eq]
  push_cast
  field_simp

end RigidityAndEnsembles

end PDCode

end TauCeti
