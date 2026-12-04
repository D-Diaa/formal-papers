/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessPeriph
public import PaperLib.Combinatorics.SurfaceEmbedding.Basic

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Combinatorial Embedding Schemes, Local Changes, and Re-Embeddings

This module develops combinatorial embedding schemes $(\rho, \lambda)$ for simple graphs on
not necessarily orientable closed surfaces (Mohar--Thomassen, *Graphs on Surfaces*, Section 3.3):

1. **Embedding schemes (`SimpleGraph.EmbeddingScheme`)**: a `SimpleGraph.RotationMap G` paired with
   a symmetric signature `sig : G.Dart → Bool` (`true` = untwisted, `false` = twisted).
2. **Face traversal (`faceStep`, `revState`)**: the face-traversal permutation on `G.Dart × Bool`
   and reverse-traversal involution `revState` satisfying
   `revState * faceStep * revState = faceStep⁻¹` with no `revState`-fixed `faceStep`-orbit.
3. **Local changes and equivalence (`switchSet`, `localChange`, `Equiv`, `EquivClass`)**: switching
   at `S : Set V` conjugates `faceStep` and commutes with `revState`, preserving facial walks,
   strongness, Euler characteristic, and orientability; invariants lift to `EquivClass G`.
4. **Orientability and surface predicates**: `IsOrientable` (equivalent to every closed walk—and
   every simple cycle—having even `walkSign`), `eulerChar`, and `IsOnSphere`, `IsOnProjectivePlane`,
   `IsOnTorus`, `IsOnKleinBottle`.
5. **Strong schemes and cubic canonicalization**: `IsEdgeSimpleFace`, `IsStrong`,
   `isStrong_iff_forall_edgeSimple_of_cubic`, `reembed_reverse_equiv`, and `cubicReembedEquiv`.

## Main declarations

* `SimpleGraph.EmbeddingScheme`, `SimpleGraph.EmbeddingScheme.ofRotationMap`,
  `SimpleGraph.EmbeddingScheme.reembed`, `SimpleGraph.EmbeddingScheme.twistedEdges`,
  `SimpleGraph.EmbeddingScheme.reverse`, `SimpleGraph.EmbeddingScheme.mapIso`.
* `SimpleGraph.EmbeddingScheme.signedRot`, `SimpleGraph.EmbeddingScheme.faceStep`,
  `SimpleGraph.EmbeddingScheme.revState`, `SimpleGraph.EmbeddingScheme.faceStep_conj_revState`,
  `SimpleGraph.EmbeddingScheme.not_sameCycle_faceStep_revState`.
* `SimpleGraph.EmbeddingScheme.DirFace`, `SimpleGraph.EmbeddingScheme.FaceWalk`,
  `SimpleGraph.EmbeddingScheme.faceWalkOf`, `SimpleGraph.EmbeddingScheme.faceWalkLen`,
  `SimpleGraph.EmbeddingScheme.faceWalkVert`, `SimpleGraph.EmbeddingScheme.faceWalkEdge`,
  `SimpleGraph.EmbeddingScheme.two_mul_natCard_faceWalk`,
  `SimpleGraph.EmbeddingScheme.IsEdgeSimpleFace`, `SimpleGraph.EmbeddingScheme.IsStrong`,
  `SimpleGraph.EmbeddingScheme.isStrong_iff_forall_edgeSimple_of_cubic`.
* `SimpleGraph.EmbeddingScheme.switchRotPerm`, `SimpleGraph.EmbeddingScheme.switchSet`,
  `SimpleGraph.EmbeddingScheme.localChange`, `SimpleGraph.EmbeddingScheme.Equiv`,
  `SimpleGraph.EmbeddingScheme.equiv_iff_reflTransGen_localChange`,
  `SimpleGraph.EmbeddingScheme.EquivClass`, `SimpleGraph.EmbeddingScheme.EquivClass.IsStrong`,
  `SimpleGraph.EmbeddingScheme.EquivClass.IsOrientable`,
  `SimpleGraph.EmbeddingScheme.EquivClass.eulerChar`,
  `SimpleGraph.EmbeddingScheme.EquivClass.IsOnSphere`,
  `SimpleGraph.EmbeddingScheme.EquivClass.IsOnProjectivePlane`,
  `SimpleGraph.EmbeddingScheme.EquivClass.IsOnTorus`,
  `SimpleGraph.EmbeddingScheme.EquivClass.IsOnKleinBottle`.
* `SimpleGraph.EmbeddingScheme.IsOrientable`,
  `SimpleGraph.EmbeddingScheme.isOrientable_iff_forall_closed_walkSign`,
  `SimpleGraph.EmbeddingScheme.isOrientable_iff_forall_isCycle_walkSign`,
  `SimpleGraph.EmbeddingScheme.not_isOrientable_iff_exists_isCycle_walkSign_false`,
  `SimpleGraph.EmbeddingScheme.eulerChar`, `SimpleGraph.EmbeddingScheme.IsOnSphere`,
  `SimpleGraph.EmbeddingScheme.IsOnProjectivePlane`, `SimpleGraph.EmbeddingScheme.IsOnTorus`,
  `SimpleGraph.EmbeddingScheme.IsOnKleinBottle`,
  `SimpleGraph.EmbeddingScheme.reembed_reverse_equiv`,
  `SimpleGraph.EmbeddingScheme.rot_ne_rot_inv_of_cubic`,
  `SimpleGraph.EmbeddingScheme.rot_eq_or_eq_inv_at_of_cubic`,
  `SimpleGraph.EmbeddingScheme.reembed_equiv_iff_eq_of_cubic`,
  `SimpleGraph.EmbeddingScheme.exists_equiv_reembed_of_cubic`,
  `SimpleGraph.EmbeddingScheme.cubicReembedEquiv`.
-/

@[expose] public section

universe u

namespace SimpleGraph

open Equiv Equiv.Perm

private lemma finite_dart_of_finite {V : Type u} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective Dart.toProd Dart.toProd_injective
private lemma dart_snd_symm {V : Type u} {G : SimpleGraph V} (d : G.Dart) : d.symm.snd = d.fst :=
  rfl

/-! ### 1. Combinatorial Embedding Schemes -/

/-- A combinatorial *embedding scheme* $(\rho, \lambda)$ of a simple graph `G`: a rotation system
`rotMap : RotationMap G` together with a symmetric edge signature `sig : G.Dart → Bool`, where
`sig d = true` means untwisted ($\lambda(e) = +1$) and `sig d = false` means twisted
($\lambda(e) = -1$). -/
@[ext]
structure EmbeddingScheme {V : Type u} (G : SimpleGraph V) where
  /-- The underlying vertex rotation system $\rho$. -/
  rotMap : RotationMap G
  /-- Edge signature (`true` = untwisted, `false` = twisted). -/
  sig : G.Dart → Bool
  /-- Signature depends only on the underlying undirected edge. -/
  sig_symm : ∀ d : G.Dart, sig d.symm = sig d

namespace EmbeddingScheme

variable {V : Type u} {G : SimpleGraph V}

/-- The untwisted embedding scheme associated to a rotation map `M`. -/
def ofRotationMap (M : RotationMap G) : EmbeddingScheme G where
  rotMap := M
  sig := fun _ ↦ true
  sig_symm := fun _ ↦ rfl

@[simp, grind =] theorem ofRotationMap_rotMap (M : RotationMap G) :
    (ofRotationMap M).rotMap = M := rfl
@[simp, grind =] theorem ofRotationMap_sig (M : RotationMap G) (d : G.Dart) :
    (ofRotationMap M).sig d = true := rfl

/-- Re-embedding a rotation map `M` by twisting the edges in `T : Set (Sym2 V)`. -/
noncomputable def reembed (M : RotationMap G) (T : Set (Sym2 V)) : EmbeddingScheme G := by
  classical
  exact { rotMap := M, sig := fun d ↦ decide (d.edge ∉ T), sig_symm := fun d ↦ by simp }

@[simp, grind =] theorem reembed_rotMap (M : RotationMap G) (T : Set (Sym2 V)) :
    (reembed M T).rotMap = M := rfl
@[simp, grind =] theorem reembed_sig_eq_false_iff (M : RotationMap G) (T : Set (Sym2 V))
    (d : G.Dart) : (reembed M T).sig d = false ↔ d.edge ∈ T := by
  classical
  simp [reembed]
@[simp, grind =] theorem reembed_sig_eq_true_iff (M : RotationMap G) (T : Set (Sym2 V))
    (d : G.Dart) : (reembed M T).sig d = true ↔ d.edge ∉ T := by
  classical
  simp [reembed]

/-- The set of twisted edges (`sig d = false`) of an embedding scheme `E`. -/
def twistedEdges (E : EmbeddingScheme G) : Set (Sym2 V) :=
  {e | ∃ d : G.Dart, d.edge = e ∧ E.sig d = false}
theorem twistedEdges_def (E : EmbeddingScheme G) :
    E.twistedEdges = {e | ∃ d : G.Dart, d.edge = e ∧ E.sig d = false} := rfl

@[simp, grind =] theorem mem_twistedEdges_iff (E : EmbeddingScheme G) (d : G.Dart) :
    d.edge ∈ E.twistedEdges ↔ E.sig d = false := by
  refine ⟨fun ⟨d', hd', hsig⟩ ↦ ?_, fun h ↦ ⟨d, rfl, h⟩⟩
  rcases (dart_edge_eq_iff d' d).mp hd' with rfl | rfl
  · exact hsig
  · rwa [E.sig_symm] at hsig

@[simp, grind =] theorem twistedEdges_reembed (M : RotationMap G) (T : Set (Sym2 V)) :
    (reembed M T).twistedEdges = T ∩ G.edgeSet := by
  ext e
  refine ⟨fun ⟨d, hd, hsig⟩ ↦ hd ▸ ⟨(reembed_sig_eq_false_iff M T d).mp hsig, d.edge_mem⟩,
    fun ⟨heT, heG⟩ ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
  exact ⟨⟨(u, v), G.mem_edgeSet.mp heG⟩, rfl, (reembed_sig_eq_false_iff M T _).mpr heT⟩

/-- Reversing the global orientation of every vertex while keeping all edge signatures. -/
def reverse (E : EmbeddingScheme G) : EmbeddingScheme G where
  rotMap := E.rotMap.reverse
  sig := E.sig
  sig_symm := E.sig_symm

@[simp, grind =] theorem reverse_rotMap (E : EmbeddingScheme G) :
    E.reverse.rotMap = E.rotMap.reverse := rfl
@[simp, grind =] theorem reverse_sig (E : EmbeddingScheme G) (d : G.Dart) :
    E.reverse.sig d = E.sig d := rfl
@[simp, grind =] theorem reverse_reverse (E : EmbeddingScheme G) : E.reverse.reverse = E := by
  ext d <;> simp [reverse]

/-- Transporting an embedding scheme along a graph isomorphism `e : G ≃g H`. -/
def mapIso {W : Type*} {H : SimpleGraph W} (e : G ≃g H) (E : EmbeddingScheme G) :
    EmbeddingScheme H where
  rotMap := E.rotMap.mapIso e
  sig := fun d ↦ E.sig ((RotationMap.isoDartEquiv e).symm d)
  sig_symm := fun d ↦ by
    have hs : (RotationMap.isoDartEquiv e).symm d.symm =
        ((RotationMap.isoDartEquiv e).symm d).symm := by ext <;> rfl
    rw [hs, E.sig_symm]

@[simp, grind =] theorem mapIso_rotMap {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (E : EmbeddingScheme G) : (E.mapIso e).rotMap = E.rotMap.mapIso e := rfl
@[simp, grind =] theorem mapIso_sig {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (E : EmbeddingScheme G) (d : G.Dart) :
    (E.mapIso e).sig (RotationMap.isoDartEquiv e d) = E.sig d := by simp [mapIso]

/-! ### 2. Face Traversal Permutation and Reversal Involution -/

/-- Signed vertex rotation: clockwise (`M.rot`) for `κ = true`, anticlockwise (`M.rot⁻¹`) for
`κ = false`. -/
def signedRot (M : RotationMap G) (κ : Bool) (d : G.Dart) : G.Dart :=
  if κ then M.rot d else M.rot⁻¹ d

@[simp, grind =] theorem signedRot_true (M : RotationMap G) (d : G.Dart) :
    signedRot M true d = M.rot d := rfl
@[simp, grind =] theorem signedRot_false (M : RotationMap G) (d : G.Dart) :
    signedRot M false d = M.rot⁻¹ d := rfl
@[simp] theorem fst_signedRot (M : RotationMap G) (κ : Bool) (d : G.Dart) :
    (signedRot M κ d).fst = d.fst := by
  cases κ with | false => exact M.fst_rot_inv d | true => exact M.fst_rot d
@[simp] theorem signedRot_not_signedRot (M : RotationMap G) (κ : Bool) (d : G.Dart) :
    signedRot M (!κ) (signedRot M κ d) = d := by cases κ <;> simp [signedRot]
@[simp] theorem signedRot_signedRot_not (M : RotationMap G) (κ : Bool) (d : G.Dart) :
    signedRot M κ (signedRot M (!κ) d) = d := by cases κ <;> simp [signedRot]

/-- The face-traversal permutation on signed darts `G.Dart × Bool`. -/
def faceStep (E : EmbeddingScheme G) : Perm (G.Dart × Bool) where
  toFun p := let d' := signedRot E.rotMap p.2 p.1.symm; (d', p.2 == E.sig d')
  invFun p := let κ_prev := (p.2 == E.sig p.1); ((signedRot E.rotMap (!κ_prev) p.1).symm, κ_prev)
  left_inv := fun ⟨d, κ⟩ ↦ by
    dsimp only; set d' := signedRot E.rotMap κ d.symm
    have hκ : ((κ == E.sig d') == E.sig d') = κ := by cases κ <;> cases E.sig d' <;> rfl
    rw [hκ, signedRot_not_signedRot, Dart.symm_symm]
  right_inv := fun ⟨d, κ⟩ ↦ by
    dsimp only; rw [Dart.symm_symm, signedRot_signedRot_not]; cases κ <;> cases E.sig d <;> rfl

theorem faceStep_apply (E : EmbeddingScheme G) (d : G.Dart) (κ : Bool) :
    E.faceStep (d, κ) = (signedRot E.rotMap κ d.symm, κ == E.sig (signedRot E.rotMap κ d.symm)) :=
  rfl
theorem faceStep_inv_apply (E : EmbeddingScheme G) (d : G.Dart) (κ : Bool) :
    E.faceStep⁻¹ (d, κ) = ((signedRot E.rotMap (!(κ == E.sig d)) d).symm, κ == E.sig d) := rfl
@[simp] theorem fst_faceStep_fst (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    (E.faceStep p).1.fst = p.1.snd := by rcases p with ⟨d, κ⟩; simp [faceStep_apply]
@[simp] theorem faceStep_ofRotationMap_true (M : RotationMap G) (d : G.Dart) :
    (ofRotationMap M).faceStep (d, true) = (M.facePerm d, true) := by
  simp [faceStep_apply, RotationMap.facePerm_apply]
@[simp] theorem faceStep_ofRotationMap_false (M : RotationMap G) (d : G.Dart) :
    (ofRotationMap M).faceStep (d, false) = (M.rot⁻¹ d.symm, false) := by simp [faceStep_apply]

/-- The departure orientation sign at `d.fst` corresponding to arrival state `(d, κ)`:
`departSign E (d, κ) = (κ == E.sig d)`. -/
def departSign (E : EmbeddingScheme G) (p : G.Dart × Bool) : Bool := p.2 == E.sig p.1
@[simp, grind =] theorem departSign_apply (E : EmbeddingScheme G) (d : G.Dart) (κ : Bool) :
    E.departSign (d, κ) = (κ == E.sig d) := rfl

/-- The reverse-traversal involution on signed darts: `(d, κ) ↦ (d.symm, !(κ == E.sig d))`. -/
def revState (E : EmbeddingScheme G) : Perm (G.Dart × Bool) where
  toFun p := (p.1.symm, !(p.2 == E.sig p.1))
  invFun p := (p.1.symm, !(p.2 == E.sig p.1))
  left_inv := fun ⟨d, κ⟩ ↦ by
    dsimp only; rw [Dart.symm_symm, E.sig_symm]; congr 1; cases κ <;> cases E.sig d <;> rfl
  right_inv := fun ⟨d, κ⟩ ↦ by
    dsimp only; rw [Dart.symm_symm, E.sig_symm]; congr 1; cases κ <;> cases E.sig d <;> rfl

@[simp, grind =] theorem revState_apply (E : EmbeddingScheme G) (d : G.Dart) (κ : Bool) :
    E.revState (d, κ) = (d.symm, !(κ == E.sig d)) := rfl
@[simp] theorem revState_revState (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    E.revState (E.revState p) = p := E.revState.left_inv p
@[simp] theorem revState_mul_revState (E : EmbeddingScheme G) : E.revState * E.revState = 1 :=
  Equiv.Perm.ext fun p ↦ E.revState_revState p
@[simp] theorem revState_inv (E : EmbeddingScheme G) : E.revState⁻¹ = E.revState :=
  inv_eq_of_mul_eq_one_right E.revState_mul_revState

/-- Conjugating `faceStep` by `revState` inverts `faceStep`. -/
theorem faceStep_conj_revState (E : EmbeddingScheme G) :
    E.revState * E.faceStep * E.revState = E.faceStep⁻¹ := by
  apply Equiv.Perm.ext; rintro ⟨d, κ⟩
  simp only [Perm.mul_apply, revState_apply, faceStep_apply, faceStep_inv_apply, Dart.symm_symm]
  refine Prod.ext rfl ?_
  set d' := signedRot E.rotMap (!(κ == E.sig d)) d
  cases κ <;> cases E.sig d <;> cases E.sig d' <;> rfl

theorem revState_faceStep (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    E.revState (E.faceStep p) = E.faceStep⁻¹ (E.revState p) := by
  have h := congrFun (congrArg DFunLike.coe E.faceStep_conj_revState) (E.revState p)
  simpa only [Perm.mul_apply, E.revState_revState] using h

theorem revState_faceStep_zpow (E : EmbeddingScheme G) (n : ℤ) (p : G.Dart × Bool) :
    E.revState ((E.faceStep ^ n) p) = (E.faceStep ^ (-n)) (E.revState p) := by
  have hz : E.revState * E.faceStep ^ n * E.revState⁻¹ = E.faceStep ^ (-n) := by
    rw [← conj_zpow, E.revState_inv, E.faceStep_conj_revState, inv_zpow, zpow_neg]
  have h := congrFun (congrArg DFunLike.coe hz) (E.revState p)
  simpa only [Perm.mul_apply, E.revState_inv, E.revState_revState] using h

/-- `revState` has no fixed points on `G.Dart × Bool`. -/
theorem revState_ne_self (E : EmbeddingScheme G) (p : G.Dart × Bool) : E.revState p ≠ p := by
  rcases p with ⟨d, κ⟩; intro h; exact d.symm_ne (congrArg Prod.fst h)

/-- `faceStep ∘ revState` has no fixed points on `G.Dart × Bool`. -/
theorem faceStep_revState_ne_self (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    E.faceStep (E.revState p) ≠ p := by
  rcases p with ⟨d, κ⟩; intro h
  have hd : signedRot E.rotMap (!(κ == E.sig d)) d = d := by
    simpa [revState_apply, faceStep_apply] using congrArg Prod.fst h
  have hκ : ((!(κ == E.sig d)) == E.sig (signedRot E.rotMap (!(κ == E.sig d)) d)) = κ := by
    simpa [revState_apply, faceStep_apply] using congrArg Prod.snd h
  rw [hd] at hκ; generalize E.sig d = s at hκ; cases κ <;> cases s <;> cases hκ

/-- `revState` never maps a signed dart into its own `faceStep`-cycle. -/
theorem not_sameCycle_faceStep_revState (E : EmbeddingScheme G)
    (p : G.Dart × Bool) : ¬ E.faceStep.SameCycle p (E.revState p) := by
  rintro ⟨n, hn⟩
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine E.revState_ne_self ((E.faceStep ^ k) p) ?_
    rw [E.revState_faceStep_zpow, ← hn, ← Perm.mul_apply, ← zpow_add,
      show -k + (k + k) = k by omega]
  · have hq : (E.faceStep ^ (-(k + 1))) (E.revState p) = (E.faceStep ^ k) p := by
      rw [← hn, ← Perm.mul_apply, ← zpow_add, show -(k + 1) + (2 * k + 1) = k by omega]
    refine E.faceStep_revState_ne_self ((E.faceStep ^ (k + 1)) p) ?_
    rw [E.revState_faceStep_zpow, hq, ← Perm.mul_apply, ← zpow_one_add, add_comm]

/-! ### 3. Directed and Unoriented Facial Walks -/

/-- A directed facial walk of `E`: a cycle of `E.faceStep` on `G.Dart × Bool`. -/
def DirFace (E : EmbeddingScheme G) : Type u := Quotient (Perm.SameCycle.setoid E.faceStep)
/-- Canonical projection sending a signed dart to its directed facial walk. -/
def dirFaceOf (E : EmbeddingScheme G) (p : G.Dart × Bool) : E.DirFace :=
  Quotient.mk (Perm.SameCycle.setoid E.faceStep) p
@[simp] theorem dirFaceOf_eq_iff (E : EmbeddingScheme G) {p q : G.Dart × Bool} :
    E.dirFaceOf p = E.dirFaceOf q ↔ E.faceStep.SameCycle p q :=
  Quotient.eq (r := Perm.SameCycle.setoid E.faceStep)
@[simp] theorem dirFaceOf_faceStep (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    E.dirFaceOf (E.faceStep p) = E.dirFaceOf p := (E.dirFaceOf_eq_iff).mpr ⟨-1, by simp⟩

/-- Reversal involution on directed facial walks induced by `E.revState`. -/
def dirFaceRev (E : EmbeddingScheme G) : Perm E.DirFace where
  toFun := Quotient.map' E.revState fun _ _ ⟨n, hn⟩ ↦ ⟨-n, by rw [← hn, E.revState_faceStep_zpow]⟩
  invFun := Quotient.map' E.revState fun _ _ ⟨n, hn⟩ ↦ ⟨-n, by rw [← hn, E.revState_faceStep_zpow]⟩
  left_inv q := Quotient.inductionOn q fun p ↦ by
    change E.dirFaceOf (E.revState (E.revState p)) = E.dirFaceOf p; rw [E.revState_revState]
  right_inv q := Quotient.inductionOn q fun p ↦ by
    change E.dirFaceOf (E.revState (E.revState p)) = E.dirFaceOf p; rw [E.revState_revState]
@[simp] theorem dirFaceRev_dirFaceOf (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    E.dirFaceRev (E.dirFaceOf p) = E.dirFaceOf (E.revState p) := rfl
theorem dirFaceRev_ne_self (E : EmbeddingScheme G) (f : E.DirFace) : E.dirFaceRev f ≠ f :=
  Quotient.inductionOn f fun p h ↦
    E.not_sameCycle_faceStep_revState p ((E.dirFaceOf_eq_iff).mp h.symm)
theorem dirFaceRev_involutive (E : EmbeddingScheme G) : Function.Involutive E.dirFaceRev :=
  fun f ↦ E.dirFaceRev.left_inv f

/-- Equivalence relation identifying each directed facial walk with its reversal. -/
def faceWalkSetoid (E : EmbeddingScheme G) : Setoid E.DirFace where
  r f₁ f₂ := f₁ = f₂ ∨ f₁ = E.dirFaceRev f₂
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, E.dirFaceRev_involutive])),
     fun h₁ h₂ ↦ by
       rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
       · exact Or.inl rfl
       · exact Or.inr rfl
       · exact Or.inr rfl
       · exact Or.inl (E.dirFaceRev_involutive _)⟩

/-- An unoriented *facial walk* of an embedding scheme `E`: a pair `{f, dirFaceRev f}` of mutually
reverse directed facial walks. -/
def FaceWalk (E : EmbeddingScheme G) : Type u := Quotient E.faceWalkSetoid
/-- Canonical projection from a signed dart to its unoriented facial walk. -/
def faceWalkOf (E : EmbeddingScheme G) (p : G.Dart × Bool) : E.FaceWalk :=
  Quotient.mk E.faceWalkSetoid (E.dirFaceOf p)
theorem faceWalkOf_eq_iff (E : EmbeddingScheme G) {p q : G.Dart × Bool} :
    E.faceWalkOf p = E.faceWalkOf q ↔
      E.faceStep.SameCycle p q ∨ E.faceStep.SameCycle p (E.revState q) := by
  change (Quotient.mk E.faceWalkSetoid (E.dirFaceOf p) =
    Quotient.mk E.faceWalkSetoid (E.dirFaceOf q)) ↔ _
  rw [Quotient.eq (r := E.faceWalkSetoid)]
  change (E.dirFaceOf p = E.dirFaceOf q ∨ E.dirFaceOf p = E.dirFaceRev (E.dirFaceOf q)) ↔ _
  simp [dirFaceRev_dirFaceOf, dirFaceOf_eq_iff]
@[simp] theorem faceWalkOf_faceStep (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    E.faceWalkOf (E.faceStep p) = E.faceWalkOf p := by
  rw [faceWalkOf_eq_iff]; exact Or.inl ⟨-1, by simp⟩
@[simp] theorem faceWalkOf_revState (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    E.faceWalkOf (E.revState p) = E.faceWalkOf p := by
  rw [faceWalkOf_eq_iff]; exact Or.inr (Perm.SameCycle.refl _ _)

/-- The number of directed facial walks is twice the number of unoriented facial walks. -/
theorem two_mul_natCard_faceWalk [Finite V] (E : EmbeddingScheme G) :
    2 * Nat.card E.FaceWalk = Nat.card E.DirFace := by
  classical
  have _ : Finite G.Dart := finite_dart_of_finite G
  have _ : Finite E.DirFace := Quotient.finite _
  have _ : Fintype E.DirFace := Fintype.ofFinite _
  have hpm : TauCeti.IsPerfectMatching E.dirFaceRev :=
    TauCeti.isPerfectMatching_iff.mpr ⟨E.dirFaceRev_involutive, E.dirFaceRev_ne_self⟩
  have hsq : E.dirFaceRev ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq]; ext x; exact E.dirFaceRev_involutive x
  have hsc : ∀ f₁ f₂ : E.DirFace,
      E.dirFaceRev.SameCycle f₁ f₂ ↔ f₁ = f₂ ∨ f₁ = E.dirFaceRev f₂ := fun f₁ f₂ ↦ by
    refine ⟨?_, fun h ↦ h.elim (fun h ↦ h ▸ Perm.SameCycle.refl _ _) (fun h ↦ ⟨-1, by simp [h]⟩)⟩
    rintro ⟨n, rfl⟩
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; simp [show k + k = 2 * k by omega, zpow_mul, hsq]
    · right; rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one, E.dirFaceRev_involutive]
  have heq : E.FaceWalk ≃ Quotient (Perm.SameCycle.setoid E.dirFaceRev) :=
    Quotient.congr (Equiv.refl _) fun f₁ f₂ ↦ (hsc f₁ f₂).symm
  rw [Nat.card_congr heq, ← TauCeti.orbitCount_def, hpm.two_mul_orbitCount,
    Nat.card_eq_fintype_card]

/-- The length of the facial walk containing signed dart `p` (minimal period of `faceStep` at `p`).
-/
noncomputable def faceWalkLen (E : EmbeddingScheme G) (p : G.Dart × Bool) : ℕ :=
  Function.minimalPeriod E.faceStep p

theorem faceWalkLen_pos [Finite V] (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    0 < E.faceWalkLen p := by
  have _ : Finite G.Dart := finite_dart_of_finite G
  exact Function.minimalPeriod_pos_of_mem_periodicPts (E.faceStep.injective.mem_periodicPts p)

theorem faceWalkLen_revState (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    E.faceWalkLen (E.revState p) = E.faceWalkLen p := by
  have hper : ∀ n : ℕ, (E.faceStep ^ n) (E.revState p) = E.revState p ↔
      (E.faceStep ^ n) p = p := fun n ↦ by
    have h1 := (E.revState_faceStep_zpow (-(n : ℤ)) p).symm
    rw [neg_neg, zpow_natCast] at h1
    rw [h1, E.revState.injective.eq_iff, zpow_neg, zpow_natCast, Perm.inv_def,
      Equiv.symm_apply_eq, eq_comm]
  rw [faceWalkLen, faceWalkLen, Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n; simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow] using hper n

/-- The `i`-th signed dart along the directed facial walk starting from `p`. -/
def faceWalkState (E : EmbeddingScheme G) (p : G.Dart × Bool) (i : ℕ) : G.Dart × Bool :=
  (E.faceStep ^ i) p
/-- The `i`-th vertex along the directed facial walk starting from `p`. -/
def faceWalkVert (E : EmbeddingScheme G) (p : G.Dart × Bool) (i : ℕ) : V :=
  ((E.faceStep ^ i) p).1.fst
/-- The `i`-th undirected edge along the directed facial walk starting from `p`. -/
def faceWalkEdge (E : EmbeddingScheme G) (p : G.Dart × Bool) (i : ℕ) : Sym2 V :=
  ((E.faceStep ^ i) p).1.edge
@[simp] theorem faceWalkState_zero (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    E.faceWalkState p 0 = p := rfl
@[simp] theorem faceWalkState_succ (E : EmbeddingScheme G) (p : G.Dart × Bool) (i : ℕ) :
    E.faceWalkState p (i + 1) = E.faceStep (E.faceWalkState p i) := by
  simp [faceWalkState, pow_succ', Perm.mul_apply]

/-- A directed facial walk starting at `p` is *edge-simple* if all its traversed undirected edges
over one period `Fin (E.faceWalkLen p)` are pairwise distinct. -/
def IsEdgeSimpleFace (E : EmbeddingScheme G) (p : G.Dart × Bool) : Prop :=
  Function.Injective fun i : Fin (E.faceWalkLen p) ↦ E.faceWalkEdge p i.1
theorem isEdgeSimpleFace_def (E : EmbeddingScheme G) (p : G.Dart × Bool) :
    E.IsEdgeSimpleFace p =
      Function.Injective (fun i : Fin (E.faceWalkLen p) ↦ E.faceWalkEdge p i.1) := rfl

/-- A directed facial walk starting at `p` is a *facial cycle* (simple cycle) if its length is at
least `3` and all its visited vertices over one period `Fin (E.faceWalkLen p)` are pairwise
distinct. -/
def IsFacialCycle (E : EmbeddingScheme G) (p : G.Dart × Bool) : Prop :=
  3 ≤ E.faceWalkLen p ∧ Function.Injective fun i : Fin (E.faceWalkLen p) ↦ E.faceWalkVert p i.1
theorem isFacialCycle_def (E : EmbeddingScheme G) (p : G.Dart × Bool) : E.IsFacialCycle p =
    (3 ≤ E.faceWalkLen p ∧ Function.Injective fun i : Fin (E.faceWalkLen p) ↦
      E.faceWalkVert p i.1) := rfl

/-- An embedding scheme `E` is *strong* (circular / closed 2-cell) if every facial walk is a
simple cycle. -/
def IsStrong (E : EmbeddingScheme G) : Prop := ∀ p : G.Dart × Bool, E.IsFacialCycle p
theorem isStrong_def (E : EmbeddingScheme G) :
    E.IsStrong = ∀ p : G.Dart × Bool, E.IsFacialCycle p := rfl
@[simp, grind =] theorem isStrong_iff (E : EmbeddingScheme G) :
    E.IsStrong ↔ ∀ p : G.Dart × Bool, E.IsFacialCycle p := Iff.rfl

private lemma perm_pow_mod_minimalPeriod {α : Type*} (σ : Perm α) (x : α) (n : ℕ) :
    (σ ^ n) x = (σ ^ (n % Function.minimalPeriod σ x)) x := by
  simpa only [Perm.coe_pow] using
    (Function.iterate_mod_minimalPeriod_eq (f := σ) (x := x) (n := n)).symm

private lemma minimalPeriod_perm_pow {α : Type*} (σ : Perm α) (x : α) (k : ℕ) :
    Function.minimalPeriod σ ((σ ^ k) x) = Function.minimalPeriod σ x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n; simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
  rw [← Perm.mul_apply, ← pow_add, Nat.add_comm n k, pow_add, Perm.mul_apply]
  exact (σ ^ k).injective.eq_iff

/-- Every facial cycle is edge-simple. -/
theorem IsFacialCycle.isEdgeSimpleFace [Finite V] {E : EmbeddingScheme G} {p : G.Dart × Bool}
    (hc : E.IsFacialCycle p) : E.IsEdgeSimpleFace p := by
  have _ : Finite G.Dart := finite_dart_of_finite G
  obtain ⟨hlen3, hinj⟩ := hc
  set L := E.faceWalkLen p
  have hsnd : ∀ i : Fin L, ((E.faceStep ^ i.1) p).1.snd = E.faceWalkVert p ((i.1 + 1) % L) :=
    fun i ↦ by
      have h1 := E.fst_faceStep_fst ((E.faceStep ^ i.1) p)
      have h2 : E.faceStep ((E.faceStep ^ i.1) p) = (E.faceStep ^ (i.1 + 1)) p := by
        rw [pow_succ', Perm.mul_apply]
      rw [← h1, h2, perm_pow_mod_minimalPeriod E.faceStep p]; rfl
  intro i j hij
  have hedge : s(E.faceWalkVert p i.1, E.faceWalkVert p ((i.1 + 1) % L)) =
      s(E.faceWalkVert p j.1, E.faceWalkVert p ((j.1 + 1) % L)) := by
    simpa only [faceWalkEdge, Dart.edge, faceWalkVert, hsnd] using hij
  rcases Sym2.eq_iff.mp hedge with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hinj h1
  · exfalso
    have hi : i.1 = (j.1 + 1) % L :=
      congrArg Fin.val (hinj (a₂ := ⟨(j.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) h1)
    have hj : (i.1 + 1) % L = j.1 :=
      congrArg Fin.val (hinj (a₁ := ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) h2)
    have h2mod : (j.1 + 2) % L = j.1 := by
      rw [show j.1 + 2 = j.1 + 1 + 1 by omega, ← Nat.mod_add_mod, ← hi, hj]
    by_cases hcase : j.1 + 2 < L
    · rw [Nat.mod_eq_of_lt hcase] at h2mod; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2mod; omega

/-- Edge-simplicity is invariant along a `faceStep`-orbit. -/
theorem isEdgeSimpleFace_of_sameCycle [Finite V] {E : EmbeddingScheme G} {p q : G.Dart × Bool}
    (hsc : E.faceStep.SameCycle p q) : E.IsEdgeSimpleFace p ↔ E.IsEdgeSimpleFace q := by
  have _ : Finite G.Dart := finite_dart_of_finite G
  suffices ∀ {a b : G.Dart × Bool}, E.faceStep.SameCycle a b →
      E.IsEdgeSimpleFace a → E.IsEdgeSimpleFace b from ⟨this hsc, this hsc.symm⟩
  intro a b hab ha
  obtain ⟨k, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hab
  set L := E.faceWalkLen a
  have hLb : E.faceWalkLen ((E.faceStep ^ k) a) = L := minimalPeriod_perm_pow E.faceStep a k
  have hLpos : 0 < L := E.faceWalkLen_pos a
  intro i j hij
  have hshift : ∀ r : ℕ, E.faceWalkEdge ((E.faceStep ^ k) a) r = E.faceWalkEdge a ((r + k) % L) :=
    fun r ↦ by
      dsimp only [faceWalkEdge]
      rw [← Perm.mul_apply, ← pow_add, perm_pow_mod_minimalPeriod E.faceStep a (r + k)]; rfl
  dsimp only at hij; rw [hshift i.1, hshift j.1] at hij
  have hmod_eq := congrArg Fin.val (ha (a₁ := ⟨(i.1 + k) % L, Nat.mod_lt _ hLpos⟩)
    (a₂ := ⟨(j.1 + k) % L, Nat.mod_lt _ hLpos⟩) hij)
  have h2 : i.1 % L = j.1 % L := Nat.ModEq.add_right_cancel' k hmod_eq
  rw [Nat.mod_eq_of_lt (hLb ▸ i.2), Nat.mod_eq_of_lt (hLb ▸ j.2)] at h2; exact Fin.ext h2

/-- A facial walk is edge-simple iff no two distinct elements of its `faceStep`-orbit share the
same undirected edge. -/
theorem isEdgeSimpleFace_iff_eq_of_sameCycle_edge_eq [Finite V] {E : EmbeddingScheme G}
    {p : G.Dart × Bool} :
    E.IsEdgeSimpleFace p ↔
      ∀ q₁ q₂ : G.Dart × Bool, E.faceStep.SameCycle p q₁ → E.faceStep.SameCycle p q₂ →
        q₁.1.edge = q₂.1.edge → q₁ = q₂ := by
  have _ : Finite G.Dart := finite_dart_of_finite G
  set L := E.faceWalkLen p; have hLpos : 0 < L := E.faceWalkLen_pos p
  have hrep : ∀ q : G.Dart × Bool, E.faceStep.SameCycle p q →
      ∃ i : Fin L, (E.faceStep ^ i.1) p = q := fun q hq ↦ by
    obtain ⟨k, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hq
    exact ⟨⟨k % L, Nat.mod_lt _ hLpos⟩, (perm_pow_mod_minimalPeriod E.faceStep p k).symm⟩
  refine ⟨fun hes q₁ q₂ hq₁ hq₂ hedge ↦ ?_, fun hall i j hij ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hrep q₁ hq₁; obtain ⟨j, rfl⟩ := hrep q₂ hq₂; rw [hes hedge]
  · have hq := hall ((E.faceStep ^ i.1) p) ((E.faceStep ^ j.1) p) ⟨i.1, by simp⟩ ⟨j.1, by simp⟩ hij
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
      (by simpa only [Perm.coe_pow] using hq))

/-- **Cubic graph criterion**: in a cubic (`3`-regular) finite simple graph, an edge-simple closed
facial walk is automatically a facial cycle. -/
theorem isFacialCycle_of_isEdgeSimpleFace_of_cubic [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {E : EmbeddingScheme G} {p : G.Dart × Bool}
    (hes : E.IsEdgeSimpleFace p) : E.IsFacialCycle p := by
  classical
  have _ : Finite G.Dart := finite_dart_of_finite G
  set L := E.faceWalkLen p; have hLpos : 0 < L := E.faceWalkLen_pos p
  have hLge3 : 3 ≤ L := by
    by_contra hlt
    have hp_per := Function.iterate_minimalPeriod (f := E.faceStep) (x := p)
    rcases show L = 1 ∨ L = 2 by omega with h1 | h2
    · have hp1 : E.faceStep p = p := by
        change (E.faceStep^[L]) p = p at hp_per; rwa [h1, Function.iterate_one] at hp_per
      exact p.1.adj.ne ((E.fst_faceStep_fst p).symm.trans (congrArg (fun x ↦ x.1.fst) hp1)).symm
    · have hp2 : E.faceStep (E.faceStep p) = p := by
        change (E.faceStep^[L]) p = p at hp_per
        rwa [h2, Function.iterate_succ_apply', Function.iterate_one] at hp_per
      have hedge : E.faceWalkEdge p 0 = E.faceWalkEdge p 1 := by
        dsimp only [faceWalkEdge]; simp only [pow_zero, Perm.one_apply, pow_one, Dart.edge]
        rw [E.fst_faceStep_fst p, ← E.fst_faceStep_fst (E.faceStep p), hp2, Sym2.eq_swap]
      exact absurd (congrArg Fin.val (hes (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) hedge))
        (by simp)
  let prev (k : Fin L) : Fin L := ⟨(k.1 + L - 1) % L, Nat.mod_lt _ hLpos⟩
  have hprev_succ : ∀ k : Fin L, ((prev k).1 + 1) % L = k.1 := fun k ↦ by
    change ((k.1 + L - 1) % L + 1) % L = k.1
    rw [Nat.mod_add_mod, show k.1 + L - 1 + 1 = k.1 + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.2]
  have hprev_snd : ∀ i : Fin L, ((E.faceStep ^ (prev i).1) p).1.snd = E.faceWalkVert p i.1 :=
    fun i ↦ by
      have hstep := E.fst_faceStep_fst ((E.faceStep ^ (prev i).1) p)
      have h2 : E.faceStep ((E.faceStep ^ (prev i).1) p) = (E.faceStep ^ ((prev i).1 + 1)) p := by
        rw [pow_succ', Perm.mul_apply]
      have hmod := perm_pow_mod_minimalPeriod E.faceStep p ((prev i).1 + 1)
      change _ = (E.faceStep ^ (((prev i).1 + 1) % L)) p at hmod
      rw [← hstep, h2, hmod, hprev_succ i]; rfl
  refine ⟨hLge3, fun i j hij ↦ ?_⟩
  by_contra hne; dsimp only at hij
  set v : V := E.faceWalkVert p i.1
  have hprev_ne : ∀ k : Fin L, prev k ≠ k := fun k h ↦ by
    have hv := hprev_succ k
    by_cases hk : k.1 + 1 < L
    · rw [h, Nat.mod_eq_of_lt hk] at hv; omega
    · rw [h, show k.1 + 1 = L by omega, Nat.mod_self] at hv; omega
  have hprev_inj : Function.Injective prev := fun a b hab ↦ Fin.ext
    ((hprev_succ a).symm.trans ((congrArg (fun x : Fin L ↦ (x.1 + 1) % L) hab).trans
      (hprev_succ b)))
  let S : Finset (Fin L) := {i, prev i, j, prev j}
  have hinc : ∀ k ∈ S, v ∈ E.faceWalkEdge p k.1 := fun k hk ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact Sym2.mem_mk_left _ _
    · dsimp only [faceWalkEdge, Dart.edge]; rw [hprev_snd i]; exact Sym2.mem_mk_right _ _
    · rw [hij]; exact Sym2.mem_mk_left _ _
    · dsimp only [faceWalkEdge, Dart.edge]; rw [hprev_snd j, ← hij]; exact Sym2.mem_mk_right _ _
  have hScard_le : S.card ≤ 3 := by
    have hsub : S.image (fun k : Fin L ↦ E.faceWalkEdge p k.1) ⊆
        G.incidenceFinset v := fun e he ↦ by
      obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp he
      rw [SimpleGraph.mem_incidenceFinset]; exact ⟨((E.faceStep ^ k.1) p).1.edge_mem, hinc k hkS⟩
    have hcard_eq := Finset.card_image_of_injective S hes
    have hdeg3 : (G.incidenceFinset v).card = 3 :=
      (G.card_incidenceFinset_eq_degree v).trans (hcubic.degree_eq v)
    linarith [Finset.card_le_card hsub]
  have h4 : prev i = j ∨ prev j = i := by
    by_contra hneither; push Not at hneither
    have hpi : prev i ≠ prev j := fun h ↦ hne (hprev_inj h)
    have hcard4 : S.card = 4 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [(hprev_ne j).symm]
      · simp [hneither.1, hpi]
      · simp [(hprev_ne i).symm, hne, hneither.2.symm]
    omega
  rcases h4 with h | h
  · exact ((E.faceStep ^ j.1) p).1.adj.ne (hij.symm.trans (h ▸ hprev_snd i).symm)
  · exact ((E.faceStep ^ i.1) p).1.adj.ne ((h ▸ hprev_snd j).trans hij.symm).symm

/-- In a finite cubic graph, an embedding scheme is strong iff every facial walk is edge-simple. -/
theorem isStrong_iff_forall_edgeSimple_of_cubic [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (E : EmbeddingScheme G) :
    E.IsStrong ↔ ∀ p : G.Dart × Bool, E.IsEdgeSimpleFace p :=
  ⟨fun h p ↦ (h p).isEdgeSimpleFace,
   fun h p ↦ isFacialCycle_of_isEdgeSimpleFace_of_cubic hcubic (h p)⟩

/-! ### 4. Local Changes, Vertex-Set Switching, and Scheme Equivalence -/

/-- Permutation reversing `M.rot` at every vertex in `S` and leaving other vertices unchanged. -/
noncomputable def switchRotPerm (M : RotationMap G) (S : Set V) : Perm G.Dart := by
  classical
  exact
    { toFun := fun d ↦ if d.fst ∈ S then M.rot⁻¹ d else M.rot d
      invFun := fun d ↦ if d.fst ∈ S then M.rot d else M.rot⁻¹ d
      left_inv := fun d ↦ by
        by_cases h : d.fst ∈ S
        · have hfst : (M.rot⁻¹ d).fst ∈ S := (M.fst_rot_inv d).symm ▸ h
          simp only [h, hfst, ↓reduceIte]; rw [Perm.inv_def]; exact M.rot.apply_symm_apply d
        · have hfst : (M.rot d).fst ∉ S := (M.fst_rot d).symm ▸ h
          simp only [h, hfst, ↓reduceIte]; rw [Perm.inv_def]; exact M.rot.symm_apply_apply d
      right_inv := fun d ↦ by
        by_cases h : d.fst ∈ S
        · have hfst : (M.rot d).fst ∈ S := (M.fst_rot d).symm ▸ h
          simp only [h, hfst, ↓reduceIte]; rw [Perm.inv_def]; exact M.rot.symm_apply_apply d
        · have hfst : (M.rot⁻¹ d).fst ∉ S := (M.fst_rot_inv d).symm ▸ h
          simp only [h, hfst, ↓reduceIte]; rw [Perm.inv_def]; exact M.rot.apply_symm_apply d }

private lemma switchRotPerm_zpow (M : RotationMap G) (S : Set V) (n : ℤ) (d : G.Dart) :
    ((switchRotPerm M S) ^ n) d =
      @ite _ (d.fst ∈ S) (Classical.propDecidable _) ((M.rot ^ (-n)) d) ((M.rot ^ n) d) := by
  classical
  have hmem : ∀ x : G.Dart, x.fst ∈ S → switchRotPerm M S x = M.rot⁻¹ x := fun x hx ↦ by
    dsimp only [switchRotPerm, Equiv.coe_fn_mk]; simp only [hx, ↓reduceIte]
  have hnot : ∀ x : G.Dart, x.fst ∉ S → switchRotPerm M S x = M.rot x := fun x hx ↦ by
    dsimp only [switchRotPerm, Equiv.coe_fn_mk]; simp only [hx, ↓reduceIte]
  have himem : ∀ x : G.Dart, x.fst ∈ S → (switchRotPerm M S)⁻¹ x = M.rot x := fun x hx ↦ by
    dsimp only [switchRotPerm, Perm.inv_def, Equiv.coe_fn_symm_mk]; simp only [hx, ↓reduceIte]
  have hinot : ∀ x : G.Dart, x.fst ∉ S → (switchRotPerm M S)⁻¹ x = M.rot⁻¹ x := fun x hx ↦ by
    dsimp only [switchRotPerm, Perm.inv_def, Equiv.coe_fn_symm_mk]; simp only [hx, ↓reduceIte]
  induction n using Int.induction_on generalizing d with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [show (k : ℤ) + 1 = 1 + k by omega, zpow_add, zpow_one, Perm.mul_apply, ih d]
    by_cases h : d.fst ∈ S
    · simp only [h, ↓reduceIte, hmem _ ((M.fst_rot_zpow _ _).symm ▸ h),
        show -((k : ℤ) + 1) = -1 + -k by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
    · simp only [h, ↓reduceIte, hnot _ ((M.fst_rot_zpow _ _).symm ▸ h)]
      rw [show (k : ℤ) + 1 = 1 + k by omega, zpow_add, zpow_one, Perm.mul_apply]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -1 + -k by omega, zpow_add, zpow_neg_one, Perm.mul_apply, ih d]
    by_cases h : d.fst ∈ S
    · simp only [h, ↓reduceIte, neg_neg, himem _ ((M.fst_rot_zpow _ _).symm ▸ h),
        show -(-1 + -(k : ℤ)) = 1 + k by omega, zpow_add, zpow_one, Perm.mul_apply]
    · simp only [h, ↓reduceIte, hinot _ ((M.fst_rot_zpow _ _).symm ▸ h),
        zpow_add, zpow_neg_one, Perm.mul_apply]

/-- Switching the local rotation at every vertex in `S : Set V` (reversing `rot` at vertices in `S`)
and flipping `sig` on edges with exactly one endpoint in `S`. -/
noncomputable def switchSet (E : EmbeddingScheme G) (S : Set V) : EmbeddingScheme G := by
  classical
  refine {
    rotMap := {
      rot := switchRotPerm E.rotMap S
      fst_rot := fun d ↦ by
        dsimp only [switchRotPerm, Equiv.coe_fn_mk]
        by_cases h : d.fst ∈ S
        · simp only [h, ↓reduceIte, E.rotMap.fst_rot_inv]
        · simp only [h, ↓reduceIte, E.rotMap.fst_rot]
      sameCycle_rot := fun {d₁ d₂} hfst ↦ by
        obtain ⟨n, hn⟩ := E.rotMap.sameCycle_rot hfst
        by_cases h : d₁.fst ∈ S
        · exact ⟨-n, by rw [switchRotPerm_zpow]; simp only [h, ↓reduceIte, neg_neg, hn]⟩
        · exact ⟨n, by rw [switchRotPerm_zpow]; simp only [h, ↓reduceIte, hn]⟩ }
    sig := fun d ↦ if decide (d.fst ∈ S) == decide (d.snd ∈ S) then E.sig d else !(E.sig d)
    sig_symm := fun d ↦ by
      simp only [Dart.fst_symm, dart_snd_symm, E.sig_symm]
      by_cases h1 : d.fst ∈ S <;> by_cases h2 : d.snd ∈ S <;> simp [h1, h2] }

theorem switchSet_rot_of_mem (E : EmbeddingScheme G) {S : Set V} {d : G.Dart} (h : d.fst ∈ S) :
    (E.switchSet S).rotMap.rot d = E.rotMap.rot⁻¹ d := by
  classical
  change (if d.fst ∈ S then E.rotMap.rot⁻¹ d else E.rotMap.rot d) = _; simp only [h, ↓reduceIte]
theorem switchSet_rot_of_notMem (E : EmbeddingScheme G) {S : Set V} {d : G.Dart} (h : d.fst ∉ S) :
    (E.switchSet S).rotMap.rot d = E.rotMap.rot d := by
  classical
  change (if d.fst ∈ S then E.rotMap.rot⁻¹ d else E.rotMap.rot d) = _; simp only [h, ↓reduceIte]
theorem switchSet_rot_inv_of_mem (E : EmbeddingScheme G) {S : Set V} {d : G.Dart} (h : d.fst ∈ S) :
    (E.switchSet S).rotMap.rot⁻¹ d = E.rotMap.rot d := by
  classical
  change (if d.fst ∈ S then E.rotMap.rot d else E.rotMap.rot⁻¹ d) = _; simp only [h, ↓reduceIte]
theorem switchSet_rot_inv_of_notMem (E : EmbeddingScheme G) {S : Set V} {d : G.Dart}
    (h : d.fst ∉ S) : (E.switchSet S).rotMap.rot⁻¹ d = E.rotMap.rot⁻¹ d := by
  classical
  change (if d.fst ∈ S then E.rotMap.rot d else E.rotMap.rot⁻¹ d) = _; simp only [h, ↓reduceIte]
theorem switchSet_sig_of_iff (E : EmbeddingScheme G) {S : Set V} {d : G.Dart}
    (h : d.fst ∈ S ↔ d.snd ∈ S) : (E.switchSet S).sig d = E.sig d := by
  classical
  change (if (decide (d.fst ∈ S) == decide (d.snd ∈ S)) then E.sig d else !E.sig d) = _
  by_cases h1 : d.fst ∈ S <;> by_cases h2 : d.snd ∈ S <;> simp_all
theorem switchSet_sig_of_not_iff (E : EmbeddingScheme G) {S : Set V} {d : G.Dart}
    (h : ¬ (d.fst ∈ S ↔ d.snd ∈ S)) : (E.switchSet S).sig d = !(E.sig d) := by
  classical
  change (if (decide (d.fst ∈ S) == decide (d.snd ∈ S)) then E.sig d else !E.sig d) = _
  by_cases h1 : d.fst ∈ S <;> by_cases h2 : d.snd ∈ S <;> simp_all

/-- A single *local change* at vertex `v`: flips the cyclic order at `v` and negates `sig` on all
edges incident to `v`. -/
noncomputable def localChange (E : EmbeddingScheme G) (v : V) : EmbeddingScheme G := E.switchSet {v}

@[simp] theorem switchSet_empty (E : EmbeddingScheme G) : E.switchSet ∅ = E :=
  EmbeddingScheme.ext (RotationMap.ext (Equiv.Perm.ext fun d ↦
    E.switchSet_rot_of_notMem (Set.notMem_empty d.fst)))
    (funext fun _ ↦ E.switchSet_sig_of_iff (by simp))
@[simp] theorem switchSet_univ (E : EmbeddingScheme G) : E.switchSet Set.univ = E.reverse :=
  EmbeddingScheme.ext (RotationMap.ext (Equiv.Perm.ext fun d ↦
    E.switchSet_rot_of_mem (Set.mem_univ d.fst)))
    (funext fun _ ↦ E.switchSet_sig_of_iff (by simp))
@[simp] theorem switchSet_switchSet (E : EmbeddingScheme G) (S T : Set V) :
    (E.switchSet S).switchSet T = E.switchSet (symmDiff S T) := by
  refine EmbeddingScheme.ext (RotationMap.ext (Equiv.Perm.ext fun d ↦ ?_)) (funext fun d ↦ ?_)
  · by_cases hS : d.fst ∈ S <;> by_cases hT : d.fst ∈ T
    · rw [switchSet_rot_of_mem _ hT, switchSet_rot_inv_of_mem _ hS,
        switchSet_rot_of_notMem _ (by simp [Set.mem_symmDiff, hS, hT])]
    · rw [switchSet_rot_of_notMem _ hT, switchSet_rot_of_mem _ hS,
        switchSet_rot_of_mem _ (by simp [Set.mem_symmDiff, hS, hT])]
    · rw [switchSet_rot_of_mem _ hT, switchSet_rot_inv_of_notMem _ hS,
        switchSet_rot_of_mem _ (by simp [Set.mem_symmDiff, hS, hT])]
    · rw [switchSet_rot_of_notMem _ hT, switchSet_rot_of_notMem _ hS,
        switchSet_rot_of_notMem _ (by simp [Set.mem_symmDiff, hS, hT])]
  · by_cases hS1 : d.fst ∈ S <;> by_cases hS2 : d.snd ∈ S <;>
      by_cases hT1 : d.fst ∈ T <;> by_cases hT2 : d.snd ∈ T <;>
      simp [switchSet_sig_of_iff, switchSet_sig_of_not_iff, Set.mem_symmDiff, hS1, hS2, hT1, hT2]

/-- The signed-dart bijection witnessing facial-walk invariance under `switchSet E S`:
`(d, κ) ↦ (d, if d.snd ∈ S then !κ else κ)`. -/
noncomputable def switchStateEquiv (G : SimpleGraph V) (S : Set V) : Perm (G.Dart × Bool) := by
  classical
  exact
    { toFun := fun p ↦ (p.1, if p.1.snd ∈ S then !p.2 else p.2)
      invFun := fun p ↦ (p.1, if p.1.snd ∈ S then !p.2 else p.2)
      left_inv := fun ⟨d, κ⟩ ↦ by by_cases h : d.snd ∈ S <;> simp [h]
      right_inv := fun ⟨d, κ⟩ ↦ by by_cases h : d.snd ∈ S <;> simp [h] }

@[simp] theorem switchStateEquiv_fst (S : Set V) (p : G.Dart × Bool) :
    (switchStateEquiv G S p).1 = p.1 := by
  classical
  simp [switchStateEquiv]

/-- Switching a vertex set `S` conjugates `faceStep` by `switchStateEquiv G S`. -/
theorem switchSet_faceStep (E : EmbeddingScheme G) (S : Set V) :
    (E.switchSet S).faceStep = (switchStateEquiv G S).permCongr E.faceStep := by
  classical
  apply Equiv.Perm.ext; rintro ⟨d, κ⟩
  simp only [Equiv.permCongr_apply, faceStep_apply, switchStateEquiv, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk]
  have hrot : signedRot (E.switchSet S).rotMap κ d.symm =
      signedRot E.rotMap (if d.snd ∈ S then !κ else κ) d.symm := by
    have hsnd : d.symm.fst = d.snd := rfl
    cases κ <;> by_cases h : d.snd ∈ S
    · simp only [signedRot_false, h, ↓reduceIte, Bool.not_false, signedRot_true]
      exact E.switchSet_rot_inv_of_mem (hsnd.symm ▸ h)
    · simp only [signedRot_false, h, ↓reduceIte]
      exact E.switchSet_rot_inv_of_notMem (hsnd.symm ▸ h)
    · simp only [signedRot_true, h, ↓reduceIte, Bool.not_true, signedRot_false]
      exact E.switchSet_rot_of_mem (hsnd.symm ▸ h)
    · simp only [signedRot_true, h, ↓reduceIte]; exact E.switchSet_rot_of_notMem (hsnd.symm ▸ h)
  rw [hrot]
  set d' := signedRot E.rotMap (if d.snd ∈ S then !κ else κ) d.symm
  have hd'_fst : d'.fst = d.snd := fst_signedRot _ _ _
  refine Prod.ext rfl ?_
  by_cases hiff : d.snd ∈ S ↔ d'.snd ∈ S
  · rw [E.switchSet_sig_of_iff (hd'_fst ▸ hiff)]
    by_cases h1 : d.snd ∈ S <;> by_cases h2 : d'.snd ∈ S <;> cases κ <;> simp_all
  · rw [E.switchSet_sig_of_not_iff (hd'_fst ▸ hiff)]
    by_cases h1 : d.snd ∈ S <;> by_cases h2 : d'.snd ∈ S <;> cases κ <;> simp_all

/-- Switching a vertex set `S` conjugates `revState` by `switchStateEquiv G S`. -/
theorem switchSet_revState (E : EmbeddingScheme G) (S : Set V) :
    (E.switchSet S).revState = (switchStateEquiv G S).permCongr E.revState := by
  classical
  apply Equiv.Perm.ext; rintro ⟨d, κ⟩
  simp only [Equiv.permCongr_apply, revState_apply, switchStateEquiv, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, dart_snd_symm]
  refine Prod.ext rfl ?_
  by_cases hiff : d.fst ∈ S ↔ d.snd ∈ S
  · rw [E.switchSet_sig_of_iff hiff]
    by_cases h1 : d.fst ∈ S <;> by_cases h2 : d.snd ∈ S <;> cases κ <;> cases E.sig d <;> simp_all
  · rw [E.switchSet_sig_of_not_iff hiff]
    by_cases h1 : d.fst ∈ S <;> by_cases h2 : d.snd ∈ S <;> cases κ <;> cases E.sig d <;> simp_all

/-- Two embedding schemes `E₁` and `E₂` of `G` are *equivalent* if `E₂` can be obtained from `E₁`
by switching a vertex subset `S : Set V` (equivalently, on finite graphs, by a finite sequence of
local changes). Note that taking `S = Set.univ` reverses the global orientation. -/
def Equiv (E₁ E₂ : EmbeddingScheme G) : Prop := ∃ S : Set V, E₁.switchSet S = E₂
theorem equiv_def (E₁ E₂ : EmbeddingScheme G) :
    E₁.Equiv E₂ = ∃ S : Set V, E₁.switchSet S = E₂ := rfl
@[simp, grind =] theorem equiv_iff (E₁ E₂ : EmbeddingScheme G) :
    E₁.Equiv E₂ ↔ ∃ S : Set V, E₁.switchSet S = E₂ := Iff.rfl
theorem Equiv.refl (E : EmbeddingScheme G) : E.Equiv E := ⟨∅, E.switchSet_empty⟩
theorem Equiv.symm {E₁ E₂ : EmbeddingScheme G} (h : E₁.Equiv E₂) : E₂.Equiv E₁ := by
  obtain ⟨S, rfl⟩ := h
  exact ⟨S, by rw [switchSet_switchSet, symmDiff_self, Set.bot_eq_empty, switchSet_empty]⟩
theorem Equiv.trans {E₁ E₂ E₃ : EmbeddingScheme G} (h₁ : E₁.Equiv E₂) (h₂ : E₂.Equiv E₃) :
    E₁.Equiv E₃ := by
  obtain ⟨S, rfl⟩ := h₁; obtain ⟨T, rfl⟩ := h₂
  exact ⟨symmDiff S T, (E₁.switchSet_switchSet S T).symm⟩
theorem equiv_reverse (E : EmbeddingScheme G) : E.Equiv E.reverse := ⟨Set.univ, E.switchSet_univ⟩
theorem equiv_localChange (E : EmbeddingScheme G) (v : V) : E.Equiv (E.localChange v) := ⟨{v}, rfl⟩

/-- On a finite graph, two embedding schemes are equivalent if and only if one can be reached from
the other by a finite sequence of single-vertex local changes. -/
theorem equiv_iff_reflTransGen_localChange [Finite V] (E₁ E₂ : EmbeddingScheme G) :
    E₁.Equiv E₂ ↔
      Relation.ReflTransGen (fun A B : EmbeddingScheme G ↦ ∃ v : V, A.localChange v = B) E₁ E₂ := by
  classical
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨S, rfl⟩
    have hfin : ∀ (F : Finset V) (A : EmbeddingScheme G),
        Relation.ReflTransGen (fun X Y ↦ ∃ v : V, X.localChange v = Y) A
          (A.switchSet (F : Set V)) := fun F ↦ by
      induction F using Finset.induction_on with
      | empty => intro A; simp [Relation.ReflTransGen.refl]
      | @insert v F hv ih =>
        intro A
        have hsd : symmDiff (F : Set V) {v} = insert v (F : Set V) := by
          ext x; by_cases hx : x = v <;> simp [Set.mem_symmDiff, hx, hv]
        refine Relation.ReflTransGen.tail (ih A) ⟨v, ?_⟩
        rw [localChange, switchSet_switchSet, hsd, Finset.coe_insert]
    simpa using hfin S.toFinite.toFinset E₁
  · induction h with
    | refl => exact Equiv.refl E₁
    | tail _ hbc ih => obtain ⟨v, rfl⟩ := hbc; exact ih.trans (equiv_localChange _ v)

/-- `Equiv` is an equivalence relation on `EmbeddingScheme G`. -/
def equivSetoid (G : SimpleGraph V) : Setoid (EmbeddingScheme G) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Equivalence classes of embedding schemes of `G` (inequivalent embeddings of `G`). -/
def EquivClass (G : SimpleGraph V) : Type u := Quotient (equivSetoid G)

private lemma switchSet_faceStep_pow (E : EmbeddingScheme G) (S : Set V) (n : ℕ)
    (p : G.Dart × Bool) :
    ((E.switchSet S).faceStep ^ n) (switchStateEquiv G S p) =
      switchStateEquiv G S ((E.faceStep ^ n) p) := by
  rw [E.switchSet_faceStep S]
  have hz : ((switchStateEquiv G S).permCongr E.faceStep) ^ n =
      (switchStateEquiv G S).permCongr (E.faceStep ^ n) := by
    simpa only [Equiv.permCongrHom_coe] using
      (map_pow (switchStateEquiv G S).permCongrHom E.faceStep n).symm
  rw [hz, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- Two schemes obtained by switching a vertex set have the exact same facial walk lengths,
vertices, and edges (via `switchStateEquiv`). -/
theorem switchSet_faceWalkLen (E : EmbeddingScheme G) (S : Set V) (p : G.Dart × Bool) :
    (E.switchSet S).faceWalkLen (switchStateEquiv G S p) = E.faceWalkLen p := by
  rw [faceWalkLen, faceWalkLen, Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n; simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow,
    E.switchSet_faceStep_pow S n p, (switchStateEquiv G S).injective.eq_iff]

theorem switchSet_isFacialCycle_iff (E : EmbeddingScheme G) (S : Set V) (p : G.Dart × Bool) :
    (E.switchSet S).IsFacialCycle (switchStateEquiv G S p) ↔ E.IsFacialCycle p := by
  rw [IsFacialCycle, IsFacialCycle, E.switchSet_faceWalkLen S p]
  simp only [faceWalkVert, E.switchSet_faceStep_pow S _ p, switchStateEquiv_fst]

/-- Equivalent embedding schemes have the same `IsStrong` status. -/
theorem Equiv.isStrong_iff {E₁ E₂ : EmbeddingScheme G} (h : E₁.Equiv E₂) :
    E₁.IsStrong ↔ E₂.IsStrong := by
  obtain ⟨S, rfl⟩ := h
  refine ⟨fun h1 p ↦ ?_, fun h2 p ↦ (E₁.switchSet_isFacialCycle_iff S p).mp (h2 _)⟩
  simpa using (E₁.switchSet_isFacialCycle_iff S ((switchStateEquiv G S).symm p)).mpr (h1 _)

/-- Switching a vertex set preserves the number of unoriented facial walks. -/
theorem switchSet_natCard_faceWalk [Finite V] (E : EmbeddingScheme G) (S : Set V) :
    Nat.card (E.switchSet S).FaceWalk = Nat.card E.FaceWalk := by
  have h1 := E.two_mul_natCard_faceWalk; have h2 := (E.switchSet S).two_mul_natCard_faceWalk
  have hdir : Nat.card (E.switchSet S).DirFace = Nat.card E.DirFace := by
    rw [DirFace, DirFace, ← TauCeti.orbitCount_def, ← TauCeti.orbitCount_def,
      E.switchSet_faceStep S, Equiv.orbitCount_permCongr]
  omega

/-- Switching a vertex set preserves the number of facial walks when `E₁.Equiv E₂`. -/
theorem Equiv.natCard_faceWalk_eq [Finite V] {E₁ E₂ : EmbeddingScheme G} (h : E₁.Equiv E₂) :
    Nat.card E₁.FaceWalk = Nat.card E₂.FaceWalk := by
  obtain ⟨S, rfl⟩ := h; exact (E₁.switchSet_natCard_faceWalk S).symm

/-! ### 5. Orientability, Euler Characteristic, and Surface Types -/

/-- An embedding scheme `E` is *orientable* if it is equivalent to an untwisted embedding scheme
(one with `sig d = true` for all darts `d`). -/
def IsOrientable (E : EmbeddingScheme G) : Prop :=
  ∃ E' : EmbeddingScheme G, E.Equiv E' ∧ ∀ d : G.Dart, E'.sig d = true
theorem isOrientable_def (E : EmbeddingScheme G) :
    E.IsOrientable = ∃ E' : EmbeddingScheme G, E.Equiv E' ∧ ∀ d : G.Dart, E'.sig d = true := rfl
@[simp, grind =] theorem isOrientable_iff (E : EmbeddingScheme G) :
    E.IsOrientable ↔ ∃ E' : EmbeddingScheme G, E.Equiv E' ∧ ∀ d : G.Dart, E'.sig d = true :=
  Iff.rfl
theorem Equiv.isOrientable_iff {E₁ E₂ : EmbeddingScheme G} (h : E₁.Equiv E₂) :
    E₁.IsOrientable ↔ E₂.IsOrientable :=
  ⟨fun ⟨E', h1, hsig⟩ ↦ ⟨E', h.symm.trans h1, hsig⟩,
   fun ⟨E', h2, hsig⟩ ↦ ⟨E', h.trans h2, hsig⟩⟩
theorem isOrientable_ofRotationMap (M : RotationMap G) : (ofRotationMap M).IsOrientable :=
  ⟨ofRotationMap M, Equiv.refl _, fun _ ↦ rfl⟩

/-- The parity of twisted edges along a walk `p` in `G`: `true` if `p` traverses an even number
of twisted edges, `false` if odd. -/
def walkSign (E : EmbeddingScheme G) : ∀ {u v : V}, G.Walk u v → Bool
  | _, _, .nil => true
  | u, _, .cons h q => (E.sig ⟨(u, _), h⟩ == E.walkSign q)

@[simp] theorem walkSign_nil (E : EmbeddingScheme G) (u : V) :
    E.walkSign (Walk.nil : G.Walk u u) = true := rfl
@[simp] theorem walkSign_cons (E : EmbeddingScheme G) {u v w : V} (h : G.Adj u v)
    (q : G.Walk v w) : E.walkSign (Walk.cons h q) = (E.sig ⟨(u, v), h⟩ == E.walkSign q) := rfl
@[simp] theorem walkSign_copy (E : EmbeddingScheme G) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : E.walkSign (p.copy hu hv) = E.walkSign p := by
  subst hu; subst hv; rfl

theorem walkSign_append (E : EmbeddingScheme G) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    E.walkSign (p.append q) = (E.walkSign p == E.walkSign q) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.cons_append, walkSign_cons, walkSign_cons, ih]
    cases E.sig ⟨(_, _), h⟩ <;> cases E.walkSign p <;> cases E.walkSign q <;> rfl

theorem walkSign_reverse (E : EmbeddingScheme G) {u v : V} (p : G.Walk u v) :
    E.walkSign p.reverse = E.walkSign p := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    have hs : E.sig ⟨(b, a), h.symm⟩ = E.sig ⟨(a, b), h⟩ := E.sig_symm ⟨(a, b), h⟩
    rw [Walk.reverse_cons, walkSign_append, ih, walkSign_cons, walkSign_cons, walkSign_nil, hs]
    cases E.sig ⟨(a, b), h⟩ <;> cases E.walkSign q <;> rfl

theorem walkSign_switchSet (E : EmbeddingScheme G) (S : Set V) {u v : V} (p : G.Walk u v)
    [Decidable (u ∈ S ↔ v ∈ S)] :
    (E.switchSet S).walkSign p =
      if (u ∈ S ↔ v ∈ S) then E.walkSign p else !(E.walkSign p) := by
  classical
  have aux : ∀ {x y : V} (q : G.Walk x y), (E.switchSet S).walkSign q =
      if (x ∈ S ↔ y ∈ S) then E.walkSign q else !(E.walkSign q) := fun q ↦ by
    induction q with
    | nil => simp
    | @cons a b c h r ih =>
      rw [walkSign_cons, ih, walkSign_cons]
      have hsig : (E.switchSet S).sig ⟨(a, b), h⟩ =
          if (a ∈ S ↔ b ∈ S) then E.sig ⟨(a, b), h⟩ else !(E.sig ⟨(a, b), h⟩) := by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · rw [E.switchSet_sig_of_iff (by simp [ha, hb])]; simp [ha, hb]
        · rw [E.switchSet_sig_of_not_iff (by simp [ha, hb])]; simp [ha, hb]
        · rw [E.switchSet_sig_of_not_iff (by simp [ha, hb])]; simp [ha, hb]
        · rw [E.switchSet_sig_of_iff (by simp [ha, hb])]; simp [ha, hb]
      rw [hsig]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
        cases E.sig ⟨(a, b), h⟩ <;> cases E.walkSign r <;> simp [ha, hb, hc]
  convert aux p

/-- **Orientability closed-walk criterion**: an embedding scheme `E` is orientable if and only if
every closed walk has an even number of twisted edges (`walkSign = true`). -/
theorem isOrientable_iff_forall_closed_walkSign (E : EmbeddingScheme G) :
    E.IsOrientable ↔ ∀ (u : V) (p : G.Walk u u), E.walkSign p = true := by
  classical
  refine ⟨?_, fun hclosed ↦ ?_⟩
  · rintro ⟨E', ⟨S, rfl⟩, hall⟩ u p
    have h1 : ∀ {a b : V} (q : G.Walk a b), (E.switchSet S).walkSign q = true := fun q ↦ by
      induction q with | nil => rfl | cons h r ih => simp [walkSign_cons, hall, ih]
    have h2 := h1 p; rw [E.walkSign_switchSet S p] at h2; simpa using h2
  · let root : G.ConnectedComponent → V := fun c ↦ c.exists_rep.choose
    have hroot : ∀ c : G.ConnectedComponent, G.connectedComponentMk (root c) = c := fun c ↦
      c.exists_rep.choose_spec
    let S : Set V := {v | ∃ p : G.Walk (root (G.connectedComponentMk v)) v, E.walkSign p = false}
    refine ⟨E.switchSet S, ⟨S, rfl⟩, fun d ↦ ?_⟩
    have hcomp : G.connectedComponentMk d.fst = G.connectedComponentMk d.snd :=
      ConnectedComponent.sound d.adj.reachable
    set r := root (G.connectedComponentMk d.fst)
    obtain ⟨p⟩ := ConnectedComponent.exact (hroot (G.connectedComponentMk d.fst))
    have hwell : ∀ {v : V} (q₁ q₂ : G.Walk r v), E.walkSign q₁ = E.walkSign q₂ := fun q₁ q₂ ↦ by
      have hc := hclosed r (q₁.append q₂.reverse); rw [walkSign_append, walkSign_reverse] at hc
      cases h1 : E.walkSign q₁ <;> cases h2 : E.walkSign q₂ <;> simp_all
    have hmem_fst : d.fst ∈ S ↔ E.walkSign p = false :=
      ⟨fun ⟨q, hq⟩ ↦ (hwell p q).trans hq, fun hp ↦ ⟨p, hp⟩⟩
    have hmem_snd : d.snd ∈ S ↔ (E.walkSign p == E.sig d) = false := by
      have hr2 : root (G.connectedComponentMk d.snd) = r := by rw [← hcomp]
      have hsign_ext : E.walkSign (p.append (Walk.cons d.adj Walk.nil)) =
          (E.walkSign p == E.sig d) := by
        rw [walkSign_append, walkSign_cons, walkSign_nil]
        cases E.walkSign p <;> cases E.sig d <;> rfl
      rw [← hsign_ext]
      refine ⟨fun ⟨q, hq⟩ ↦ (hwell _ (q.copy hr2 rfl)).trans (by rwa [walkSign_copy]),
        fun h ↦ ⟨(p.append (Walk.cons d.adj Walk.nil)).copy hr2.symm rfl, by rwa [walkSign_copy]⟩⟩
    by_cases hiff : d.fst ∈ S ↔ d.snd ∈ S
    · rw [E.switchSet_sig_of_iff hiff]
      by_cases h1 : d.fst ∈ S <;> by_cases h2 : d.snd ∈ S <;>
        cases hp : E.walkSign p <;> cases hs : E.sig d <;> simp_all
    · rw [E.switchSet_sig_of_not_iff hiff]
      by_cases h1 : d.fst ∈ S <;> by_cases h2 : d.snd ∈ S <;>
        cases hp : E.walkSign p <;> cases hs : E.sig d <;> simp_all

private lemma walkSign_take_drop (E : EmbeddingScheme G) {u v : V} (p : G.Walk u v) (k : ℕ) :
    E.walkSign p = (E.walkSign (p.take k) == E.walkSign (p.drop k)) := by
  conv_lhs => rw [← Walk.append_take_drop_eq p k]; exact E.walkSign_append (p.take k) (p.drop k)

private lemma exists_isCycle_walkSign_false_of_closed (E : EmbeddingScheme G)
    {u : V} (p : G.Walk u u) (hp : E.walkSign p = false) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ E.walkSign c = false := by
  suffices h : ∀ (n : ℕ) (u : V) (p : G.Walk u u), p.length = n → E.walkSign p = false →
      ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ E.walkSign c = false from h p.length u p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u p hlen hp
    by_cases hlt : p.length < 3
    · match p with
      | .nil => simp at hp
      | .cons h₁ .nil => exact absurd rfl h₁.ne
      | .cons (v := v) h₁ (.cons h₂ .nil) =>
        have hs : E.sig ⟨(v, u), h₂⟩ = E.sig ⟨(u, v), h₁⟩ := E.sig_symm ⟨(u, v), h₁⟩
        rw [walkSign_cons, walkSign_cons, walkSign_nil, hs] at hp
        cases hsig : E.sig ⟨(u, v), h₁⟩ <;> simp [hsig] at hp
      | .cons _ (.cons _ (.cons _ q)) => simp [Walk.length_cons] at hlt; omega
    · have hge3 : 3 ≤ p.length := Nat.le_of_not_lt hlt
      by_cases hpath : p.dropLast.IsPath
      · exact ⟨u, p, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hpath, hge3⟩, hp⟩
      · rw [← Walk.IsPath.getVert_injOn_iff, Set.InjOn] at hpath; push Not at hpath
        obtain ⟨a, ha, b, hb, hab_v, hab_ne⟩ := hpath
        change a ≤ p.dropLast.length at ha; change b ≤ p.dropLast.length at hb
        rw [Walk.length_dropLast] at ha hb
        have ha_lt : a < p.length := by omega
        have hb_lt : b < p.length := by omega
        rw [Walk.getVert_dropLast ha_lt, Walk.getVert_dropLast hb_lt] at hab_v
        have hex : ∃ i j : ℕ, i < j ∧ j < p.length ∧ p.getVert i = p.getVert j := by
          rcases Nat.lt_or_gt_of_ne hab_ne with hlt' | hgt'
          · exact ⟨a, b, hlt', hb_lt, hab_v⟩
          · exact ⟨b, a, hgt', ha_lt, hab_v.symm⟩
        obtain ⟨i, j, hij_lt, hj_lt, hij_v⟩ := hex; set k := j - i
        have hend : (p.drop i).getVert k = p.getVert i := by
          rw [Walk.drop_getVert, show i + k = j by omega, hij_v]
        let q₁ : G.Walk (p.getVert i) (p.getVert i) := ((p.drop i).take k).copy rfl hend
        let q₂ : G.Walk u u := (p.take i).append (((p.drop i).drop k).copy hend rfl)
        have hlen1 : q₁.length < n := by
          rw [Walk.length_copy, Walk.take_length]; exact (Nat.min_le_left _ _).trans_lt (by omega)
        have hlen2 : q₂.length < n := by
          rw [Walk.length_append, Walk.take_length, Walk.length_copy, Walk.drop_length,
            Walk.drop_length, Nat.min_eq_left (by omega)]; omega
        have hsign : (E.walkSign (p.take i) ==
            (E.walkSign q₁ == E.walkSign (((p.drop i).drop k).copy hend rfl))) = false := by
          have h1 := E.walkSign_take_drop p i; have h2 := E.walkSign_take_drop (p.drop i) k
          rw [h2, ← walkSign_copy E ((p.drop i).take k) rfl hend,
            ← walkSign_copy E ((p.drop i).drop k) hend rfl] at h1
          rw [← h1, hp]
        have hsplit : ∀ a b c : Bool,
            (a == (b == c)) = false → b = false ∨ (a == c) = false := by decide
        rcases hsplit _ _ _ hsign with hq1 | hq2
        · exact ih q₁.length hlen1 (p.getVert i) q₁ rfl hq1
        · exact ih q₂.length hlen2 u q₂ rfl (by rw [walkSign_append]; exact hq2)

/-- **Orientability simple-cycle criterion**: an embedding scheme `E` is orientable if and only if
every simple cycle has an even number of twisted edges (`walkSign = true`). -/
theorem isOrientable_iff_forall_isCycle_walkSign (E : EmbeddingScheme G) :
    E.IsOrientable ↔ ∀ (u : V) (p : G.Walk u u), p.IsCycle → E.walkSign p = true := by
  rw [isOrientable_iff_forall_closed_walkSign]
  refine ⟨fun h u p _ ↦ h u p, fun h u p ↦ ?_⟩
  cases hp : E.walkSign p with
  | true => rfl
  | false =>
    obtain ⟨w, c, hc, hcf⟩ := E.exists_isCycle_walkSign_false_of_closed p hp
    exact Bool.noConfusion ((h w c hc).symm.trans hcf)

/-- **Non-orientability witness criterion**: an embedding scheme `E` is non-orientable if and only
if `G` contains a simple cycle with an odd number of twisted edges (`walkSign = false`). -/
theorem not_isOrientable_iff_exists_isCycle_walkSign_false (E : EmbeddingScheme G) :
    ¬ E.IsOrientable ↔ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ E.walkSign p = false := by
  rw [isOrientable_iff_forall_isCycle_walkSign]; push Not; simp only [Bool.not_eq_true]

/-- Euler characteristic of an embedding scheme `E`: `|V| - |E(G)| + |FaceWalk(E)|`. -/
noncomputable def eulerChar (E : EmbeddingScheme G) : ℤ :=
  (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (Nat.card E.FaceWalk : ℤ)
theorem eulerChar_def (E : EmbeddingScheme G) :
    E.eulerChar = (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (Nat.card E.FaceWalk : ℤ) := rfl

/-- Equivalent embedding schemes have the same Euler characteristic. -/
theorem Equiv.eulerChar_eq [Finite V] {E₁ E₂ : EmbeddingScheme G} (h : E₁.Equiv E₂) :
    E₁.eulerChar = E₂.eulerChar := by rw [eulerChar_def, eulerChar_def, h.natCard_faceWalk_eq]

private lemma ofRotationMap_faceStep_zpow_true (M : RotationMap G) (n : ℤ) (d : G.Dart) :
    ((ofRotationMap M).faceStep ^ n) (d, true) = ((M.facePerm ^ n) d, true) := by
  induction n using Int.induction_on generalizing d with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 = 1 + k by omega, zpow_add, zpow_one, Perm.mul_apply, ih,
      faceStep_ofRotationMap_true, zpow_add, zpow_one, Perm.mul_apply]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -1 + -k by omega, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
      zpow_add, zpow_neg_one, Perm.mul_apply]
    change (ofRotationMap M).faceStep⁻¹ ((M.facePerm ^ (-(k : ℤ))) d, true) = _
    rw [faceStep_inv_apply]; simp only [ofRotationMap_sig, beq_self_eq_true, Bool.not_true,
      signedRot_false, ofRotationMap_rotMap]
    refine Prod.ext ?_ rfl; dsimp only; apply M.facePerm.injective
    rw [M.facePerm_apply, Dart.symm_symm, Perm.inv_def, M.rot.apply_symm_apply, Perm.inv_def,
      M.facePerm.apply_symm_apply]

/-- For an untwisted scheme `ofRotationMap M`, the Euler characteristic equals
`|V| - |E| + |M.Face|`. -/
theorem eulerChar_ofRotationMap [Finite V] (M : RotationMap G) :
    (ofRotationMap M).eulerChar =
      (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (Nat.card M.Face : ℤ) := by
  classical
  have _ : Finite G.Dart := finite_dart_of_finite G; have _ : Finite M.Face := Quotient.finite _
  have h2 := (ofRotationMap M).two_mul_natCard_faceWalk
  have hdir : Nat.card (ofRotationMap M).DirFace = 2 * Nat.card M.Face := by
    have hsc_true : ∀ d₁ d₂ : G.Dart, (ofRotationMap M).faceStep.SameCycle (d₁, true) (d₂, true) ↔
        M.facePerm.SameCycle d₁ d₂ := fun d₁ d₂ ↦
      ⟨fun ⟨n, hn⟩ ↦ ⟨n,
          congrArg Prod.fst ((ofRotationMap_faceStep_zpow_true M n d₁).symm.trans hn)⟩,
       fun ⟨n, hn⟩ ↦ ⟨n, by rw [ofRotationMap_faceStep_zpow_true, hn]⟩⟩
    have hnot_tf : ∀ d₁ d₂ : G.Dart,
        ¬ (ofRotationMap M).faceStep.SameCycle (d₁, true) (d₂, false) := fun d₁ d₂ ⟨n, hn⟩ ↦ by
      rw [ofRotationMap_faceStep_zpow_true] at hn; exact Bool.noConfusion (congrArg Prod.snd hn)
    let toSum : (ofRotationMap M).DirFace → M.Face ⊕ M.Face := Quotient.lift (fun p ↦
      if p.2 then Sum.inl (M.faceOf p.1) else Sum.inr (M.faceOf p.1.symm))
      fun ⟨d₁, κ₁⟩ ⟨d₂, κ₂⟩ hsc ↦ by
        cases κ₁ <;> cases κ₂
        · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, RotationMap.faceOf_eq_iff]
          obtain ⟨n, hn⟩ := hsc; refine (hsc_true d₁.symm d₂.symm).mp ⟨-n, ?_⟩
          have h := (ofRotationMap M).revState_faceStep_zpow n (d₁, false)
          rw [hn] at h; simpa [revState_apply] using h.symm
        · exact absurd hsc.symm (hnot_tf d₂ d₁)
        · exact absurd hsc (hnot_tf d₁ d₂)
        · simp only [↓reduceIte, Sum.inl.injEq, RotationMap.faceOf_eq_iff]
          exact (hsc_true d₁ d₂).mp hsc
    let ofSum : M.Face ⊕ M.Face → (ofRotationMap M).DirFace := Sum.elim
      (Quotient.lift (fun d ↦ (ofRotationMap M).dirFaceOf (d, true))
        fun d₁ d₂ h ↦ (dirFaceOf_eq_iff _).mpr ((hsc_true d₁ d₂).mpr h))
      (Quotient.lift (fun d ↦ (ofRotationMap M).dirFaceOf (d.symm, false))
        fun d₁ d₂ h ↦ (dirFaceOf_eq_iff _).mpr (by
          obtain ⟨n, hn⟩ := (hsc_true d₁ d₂).mpr h; refine ⟨-n, ?_⟩
          have hr := (ofRotationMap M).revState_faceStep_zpow n (d₁, true)
          rw [hn] at hr; simpa [revState_apply] using hr.symm))
    have heqv : (ofRotationMap M).DirFace ≃ M.Face ⊕ M.Face :=
      { toFun := toSum, invFun := ofSum
        left_inv := fun q ↦ Quotient.inductionOn q fun ⟨d, κ⟩ ↦ by
          cases κ
          · change (ofRotationMap M).dirFaceOf (d.symm.symm, false) =
              (ofRotationMap M).dirFaceOf (d, false); rw [Dart.symm_symm]
          · rfl
        right_inv := fun s ↦ by rcases s with f | f <;> exact Quotient.inductionOn f fun _ ↦ rfl }
    rw [Nat.card_congr heqv, Nat.card_sum, two_mul]
  rw [eulerChar_def]; omega

/-- Embedding on the sphere ($\chi = 2$, orientable). -/
def IsOnSphere (E : EmbeddingScheme G) : Prop := E.IsOrientable ∧ E.eulerChar = 2
/-- Embedding on the projective plane ($\chi = 1$, non-orientable). -/
def IsOnProjectivePlane (E : EmbeddingScheme G) : Prop := ¬ E.IsOrientable ∧ E.eulerChar = 1
/-- Embedding on the torus ($\chi = 0$, orientable). -/
def IsOnTorus (E : EmbeddingScheme G) : Prop := E.IsOrientable ∧ E.eulerChar = 0
/-- Embedding on the Klein bottle ($\chi = 0$, non-orientable). -/
def IsOnKleinBottle (E : EmbeddingScheme G) : Prop := ¬ E.IsOrientable ∧ E.eulerChar = 0

theorem Equiv.isOnSphere_iff [Finite V] {E₁ E₂ : EmbeddingScheme G} (h : E₁.Equiv E₂) :
    E₁.IsOnSphere ↔ E₂.IsOnSphere := and_congr h.isOrientable_iff (by rw [h.eulerChar_eq])
theorem Equiv.isOnProjectivePlane_iff [Finite V] {E₁ E₂ : EmbeddingScheme G} (h : E₁.Equiv E₂) :
    E₁.IsOnProjectivePlane ↔ E₂.IsOnProjectivePlane :=
  and_congr (not_congr h.isOrientable_iff) (by rw [h.eulerChar_eq])
theorem Equiv.isOnTorus_iff [Finite V] {E₁ E₂ : EmbeddingScheme G} (h : E₁.Equiv E₂) :
    E₁.IsOnTorus ↔ E₂.IsOnTorus := and_congr h.isOrientable_iff (by rw [h.eulerChar_eq])
theorem Equiv.isOnKleinBottle_iff [Finite V] {E₁ E₂ : EmbeddingScheme G} (h : E₁.Equiv E₂) :
    E₁.IsOnKleinBottle ↔ E₂.IsOnKleinBottle :=
  and_congr (not_congr h.isOrientable_iff) (by rw [h.eulerChar_eq])

namespace EquivClass

/-- An equivalence class of embedding schemes is *strong* if its representatives are strong. -/
def IsStrong (q : EquivClass G) : Prop :=
  Quotient.lift (fun E : EmbeddingScheme G ↦ E.IsStrong)
    (fun _ _ h ↦ propext (Equiv.isStrong_iff h)) q
theorem isStrong_def (q : EquivClass G) :
    q.IsStrong = Quotient.lift (fun E : EmbeddingScheme G ↦ E.IsStrong)
      (fun _ _ h ↦ propext (Equiv.isStrong_iff h)) q := rfl
@[simp, grind =] theorem isStrong_mk (E : EmbeddingScheme G) :
    IsStrong (Quotient.mk (equivSetoid G) E) ↔ E.IsStrong := Iff.rfl

/-- An equivalence class of embedding schemes is *orientable* if its representatives are
orientable. -/
def IsOrientable (q : EquivClass G) : Prop :=
  Quotient.lift (fun E : EmbeddingScheme G ↦ E.IsOrientable)
    (fun _ _ h ↦ propext (Equiv.isOrientable_iff h)) q
theorem isOrientable_def (q : EquivClass G) :
    q.IsOrientable = Quotient.lift (fun E : EmbeddingScheme G ↦ E.IsOrientable)
      (fun _ _ h ↦ propext (Equiv.isOrientable_iff h)) q := rfl
@[simp, grind =] theorem isOrientable_mk (E : EmbeddingScheme G) :
    IsOrientable (Quotient.mk (equivSetoid G) E) ↔ E.IsOrientable := Iff.rfl
/-- Euler characteristic of an equivalence class of embedding schemes of a finite graph. -/
noncomputable def eulerChar [Finite V] (q : EquivClass G) : ℤ :=
  Quotient.lift (fun E : EmbeddingScheme G ↦ E.eulerChar) (fun _ _ h ↦ Equiv.eulerChar_eq h) q
theorem eulerChar_def [Finite V] (q : EquivClass G) :
    q.eulerChar = Quotient.lift (fun E : EmbeddingScheme G ↦ E.eulerChar)
      (fun _ _ h ↦ Equiv.eulerChar_eq h) q := rfl
@[simp, grind =] theorem eulerChar_mk [Finite V] (E : EmbeddingScheme G) :
    eulerChar (Quotient.mk (equivSetoid G) E) = E.eulerChar := rfl
/-- Equivalence class on the sphere ($\chi = 2$, orientable). -/
def IsOnSphere [Finite V] (q : EquivClass G) : Prop := q.IsOrientable ∧ q.eulerChar = 2
theorem isOnSphere_def [Finite V] (q : EquivClass G) :
    q.IsOnSphere = (q.IsOrientable ∧ q.eulerChar = 2) := rfl
@[simp, grind =] theorem isOnSphere_mk [Finite V] (E : EmbeddingScheme G) :
    IsOnSphere (Quotient.mk (equivSetoid G) E) ↔ E.IsOnSphere := Iff.rfl
/-- Equivalence class on the projective plane ($\chi = 1$, non-orientable). -/
def IsOnProjectivePlane [Finite V] (q : EquivClass G) : Prop := ¬ q.IsOrientable ∧ q.eulerChar = 1
theorem isOnProjectivePlane_def [Finite V] (q : EquivClass G) :
    q.IsOnProjectivePlane = (¬ q.IsOrientable ∧ q.eulerChar = 1) := rfl
@[simp, grind =] theorem isOnProjectivePlane_mk [Finite V] (E : EmbeddingScheme G) :
    IsOnProjectivePlane (Quotient.mk (equivSetoid G) E) ↔ E.IsOnProjectivePlane := Iff.rfl
/-- Equivalence class on the torus ($\chi = 0$, orientable). -/
def IsOnTorus [Finite V] (q : EquivClass G) : Prop := q.IsOrientable ∧ q.eulerChar = 0
theorem isOnTorus_def [Finite V] (q : EquivClass G) :
    q.IsOnTorus = (q.IsOrientable ∧ q.eulerChar = 0) := rfl
@[simp, grind =] theorem isOnTorus_mk [Finite V] (E : EmbeddingScheme G) :
    IsOnTorus (Quotient.mk (equivSetoid G) E) ↔ E.IsOnTorus := Iff.rfl
/-- Equivalence class on the Klein bottle ($\chi = 0$, non-orientable). -/
def IsOnKleinBottle [Finite V] (q : EquivClass G) : Prop := ¬ q.IsOrientable ∧ q.eulerChar = 0
theorem isOnKleinBottle_def [Finite V] (q : EquivClass G) :
    q.IsOnKleinBottle = (¬ q.IsOrientable ∧ q.eulerChar = 0) := rfl
@[simp, grind =] theorem isOnKleinBottle_mk [Finite V] (E : EmbeddingScheme G) :
    IsOnKleinBottle (Quotient.mk (equivSetoid G) E) ↔ E.IsOnKleinBottle := Iff.rfl
end EquivClass

/-! ### 6. Cubic Re-Embedding Canonicalization -/

/-- Re-embedding with the globally reversed rotation map `M.reverse` and the same twisted edge set
`T` produces an equivalent embedding scheme. -/
theorem reembed_reverse_equiv (M : RotationMap G) (T : Set (Sym2 V)) :
    (reembed M.reverse T).Equiv (reembed M T) := by
  have hrev : (reembed M.reverse T).reverse = reembed M T := EmbeddingScheme.ext (by simp) rfl
  simpa only [hrev] using (reembed M.reverse T).equiv_reverse

private lemma transitive_ne_self_of_card_three {α : Type*} [Fintype α] (hcard : Fintype.card α = 3)
    {σ : Perm α} (ht : ∀ x y : α, σ.SameCycle x y) (x : α) : σ x ≠ x := fun h ↦ by
  have hsub : Subsingleton α := ⟨fun y z ↦ by
    obtain ⟨ny, rfl⟩ := ht x y; obtain ⟨nz, rfl⟩ := ht x z
    rw [(Function.IsFixedPt.perm_zpow h ny).eq, (Function.IsFixedPt.perm_zpow h nz).eq]⟩
  have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub; omega

private lemma transitive_sq_ne_self_of_card_three {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) {σ : Perm α} (ht : ∀ x y : α, σ.SameCycle x y) (x : α) :
    σ (σ x) ≠ x := by
  classical
  intro h2
  have horb : ∀ n : ℤ, (σ ^ n) x = x ∨ (σ ^ n) x = σ x := fun n ↦ by
    induction n using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [show (k : ℤ) + 1 = 1 + k by omega, zpow_add, zpow_one, Perm.mul_apply]
      rcases ih with hk | hk <;> rw [hk]
      · exact Or.inr rfl
      · exact Or.inl h2
    | pred k ih =>
      rw [show -(k : ℤ) - 1 = -1 + -k by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
      have hinv : σ⁻¹ x = σ x := by rw [Perm.inv_def]; exact σ.symm_apply_eq.mpr h2.symm
      rcases ih with hk | hk <;> rw [hk]
      · exact Or.inr hinv
      · rw [Perm.inv_def]; exact Or.inl (σ.symm_apply_apply x)
  have hsub : (Finset.univ : Finset α) ⊆ {x, σ x} := fun y _ ↦ by
    obtain ⟨n, rfl⟩ := ht x y; rcases horb n with hy | hy <;> simp [hy]
  have hle := (Finset.card_univ (α := α)).symm ▸ Finset.card_le_card hsub
  have h2le := Finset.card_le_two (a := x) (b := σ x); omega

private lemma transitive_mem_triple_of_card_three {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) {σ : Perm α} (ht : ∀ x y : α, σ.SameCycle x y) (x y : α) :
    y = x ∨ y = σ x ∨ y = σ (σ x) := by
  classical
  have h1 := transitive_ne_self_of_card_three hcard ht x
  have h2 := transitive_sq_ne_self_of_card_three hcard ht x
  have h3 : σ (σ x) ≠ σ x := fun h ↦ h1 (σ.injective h)
  have huniv : ({x, σ x, σ (σ x)} : Finset α) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hcard]
    · exact Finset.notMem_singleton.mpr h3.symm
    · simp [h1.symm, h2.symm]
  have hy : y ∈ ({x, σ x, σ (σ x)} : Finset α) := by rw [huniv]; exact Finset.mem_univ y
  simpa [Finset.mem_insert, Finset.mem_singleton] using hy

private lemma transitive_cube_of_card_three {α : Type*} [Fintype α] (hcard : Fintype.card α = 3)
    {σ : Perm α} (ht : ∀ x y : α, σ.SameCycle x y) (x : α) : σ (σ (σ x)) = x := by
  rcases transitive_mem_triple_of_card_three hcard ht x (σ (σ (σ x))) with h | h | h
  · exact h
  · exact absurd (σ.injective h) (transitive_sq_ne_self_of_card_three hcard ht x)
  · exact absurd h (transitive_ne_self_of_card_three hcard ht (σ (σ x)))

private lemma transitive_eq_of_apply_eq_of_card_three {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) {σ₁ σ₂ : Perm α}
    (ht₁ : ∀ x y : α, σ₁.SameCycle x y) (ht₂ : ∀ x y : α, σ₂.SameCycle x y)
    {x : α} (hx : σ₂ x = σ₁ x) : σ₂ = σ₁ := by
  have h21 : σ₂ (σ₁ x) = σ₁ (σ₁ x) := by
    rcases transitive_mem_triple_of_card_three hcard ht₁ x (σ₂ (σ₁ x)) with h | h | h
    · exact absurd (hx ▸ h) (transitive_sq_ne_self_of_card_three hcard ht₂ x)
    · exact absurd (hx ▸ h) (transitive_ne_self_of_card_three hcard ht₂ (σ₂ x))
    · exact h
  have h22 : σ₂ (σ₁ (σ₁ x)) = x := by
    rcases transitive_mem_triple_of_card_three hcard ht₁ x (σ₂ (σ₁ (σ₁ x))) with h | h | h
    · exact h
    · exact absurd (σ₂.injective (h.trans hx.symm))
        (transitive_sq_ne_self_of_card_three hcard ht₁ x)
    · exact absurd h (transitive_ne_self_of_card_three hcard ht₂ (σ₁ (σ₁ x)))
  ext y; rcases transitive_mem_triple_of_card_three hcard ht₁ x y with rfl | rfl | rfl
  · exact hx
  · exact h21
  · exact h22.trans (transitive_cube_of_card_three hcard ht₁ x).symm

private lemma transitive_eq_or_eq_inv_of_card_three {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) {σ₁ σ₂ : Perm α}
    (ht₁ : ∀ x y : α, σ₁.SameCycle x y) (ht₂ : ∀ x y : α, σ₂.SameCycle x y) :
    σ₂ = σ₁ ∨ σ₂ = σ₁⁻¹ := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  rcases transitive_mem_triple_of_card_three hcard ht₁ x (σ₂ x) with h | h | h
  · exact absurd h (transitive_ne_self_of_card_three hcard ht₂ x)
  · exact Or.inl (transitive_eq_of_apply_eq_of_card_three hcard ht₁ ht₂ h)
  · refine Or.inr (transitive_eq_of_apply_eq_of_card_three hcard
      (fun a b ↦ Perm.sameCycle_inv.mpr (ht₁ a b)) ht₂ (x := x) ?_)
    rw [h, Perm.inv_def]
    exact σ₁.eq_symm_apply.mpr (transitive_cube_of_card_three hcard ht₁ x)

private def rotPermAt (M : RotationMap G) (v : V) : Perm {d : G.Dart // d.fst = v} :=
  M.rot.subtypePerm fun d ↦ by rw [M.fst_rot]
private lemma rotPermAt_sameCycle (M : RotationMap G) (v : V) (x y : {d : G.Dart // d.fst = v}) :
    (rotPermAt M v).SameCycle x y :=
  Perm.sameCycle_subtypePerm.mpr (M.sameCycle_rot (x.2.trans y.2.symm))
private noncomputable def dartAtEquivNeighbor [Fintype V] [DecidableRel G.Adj] (v : V) :
    {d : G.Dart // d.fst = v} ≃ G.neighborFinset v where
  toFun d := ⟨d.1.snd, (G.mem_neighborFinset v d.1.snd).mpr (by convert d.1.adj; exact d.2.symm)⟩
  invFun w := ⟨⟨(v, w.1), (G.mem_neighborFinset v w.1).mp w.2⟩, rfl⟩
  left_inv := fun ⟨d, hd⟩ ↦ Subtype.ext (Dart.ext _ _ (Prod.ext hd.symm rfl))
  right_inv _ := rfl
private lemma card_dartAt_of_cubic [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (v : V) [Fintype {d : G.Dart // d.fst = v}] :
    Fintype.card {d : G.Dart // d.fst = v} = 3 := by
  rw [Fintype.card_congr (dartAtEquivNeighbor v), Fintype.card_coe,
    G.card_neighborFinset_eq_degree v, hcubic.degree_eq v]

/-- In a finite cubic graph, `M.rot d ≠ M.rot⁻¹ d` for every dart `d`. -/
theorem rot_ne_rot_inv_of_cubic [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (M : RotationMap G) (d : G.Dart) : M.rot d ≠ M.rot⁻¹ d := by
  let _ : Fintype {x : G.Dart // x.fst = d.fst} :=
    Fintype.ofEquiv _ (dartAtEquivNeighbor d.fst).symm
  intro h
  refine transitive_sq_ne_self_of_card_three (card_dartAt_of_cubic hcubic d.fst)
    (rotPermAt_sameCycle M d.fst) ⟨d, rfl⟩ (Subtype.ext ?_)
  change M.rot (M.rot d) = d; rw [h, Perm.inv_def]; exact M.rot.apply_symm_apply d

/-- In a finite cubic graph, at every vertex `v`, any two rotation maps either agree on all darts
outgoing from `v` or are mutual inverses on all darts outgoing from `v`. -/
theorem rot_eq_or_eq_inv_at_of_cubic [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (M₁ M₂ : RotationMap G) (v : V) :
    (∀ d : G.Dart, d.fst = v → M₂.rot d = M₁.rot d) ∨
      (∀ d : G.Dart, d.fst = v → M₂.rot d = M₁.rot⁻¹ d) := by
  let _ : Fintype {x : G.Dart // x.fst = v} := Fintype.ofEquiv _ (dartAtEquivNeighbor v).symm
  rcases transitive_eq_or_eq_inv_of_card_three (card_dartAt_of_cubic hcubic v)
      (rotPermAt_sameCycle M₁ v) (rotPermAt_sameCycle M₂ v) with heq | hinv
  · exact Or.inl fun d hd ↦ congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq ⟨d, hd⟩)
  · refine Or.inr fun d hd ↦ (congrArg Subtype.val (Equiv.Perm.ext_iff.mp hinv ⟨d, hd⟩)).trans ?_
    rw [Perm.inv_def]
    exact M₁.rot.eq_symm_apply.mpr
      (congrArg Subtype.val ((rotPermAt M₁ v).apply_symm_apply ⟨d, hd⟩))

/-- In a finite cubic graph, two re-embeddings `reembed M T₁` and `reembed M T₂` with
`T₁, T₂ ⊆ G.edgeSet` are equivalent if and only if `T₁ = T₂`. -/
theorem reembed_equiv_iff_eq_of_cubic [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (M : RotationMap G) {T₁ T₂ : Set (Sym2 V)}
    (hT₁ : T₁ ⊆ G.edgeSet) (hT₂ : T₂ ⊆ G.edgeSet) :
    (reembed M T₁).Equiv (reembed M T₂) ↔ T₁ = T₂ := by
  refine ⟨?_, fun h ↦ h ▸ Equiv.refl _⟩; rintro ⟨S, hS⟩
  have hS_empty : S = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
      rw [G.card_neighborFinset_eq_degree v, hcubic.degree_eq v]; decide)
    let d : G.Dart := ⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩
    have hrot := congrArg (fun E : EmbeddingScheme G ↦ E.rotMap.rot d) hS
    rw [(reembed M T₁).switchSet_rot_of_mem hv, reembed_rotMap, reembed_rotMap] at hrot
    exact rot_ne_rot_inv_of_cubic hcubic M d hrot.symm
  rw [hS_empty, switchSet_empty] at hS
  have htw := congrArg twistedEdges hS
  rwa [twistedEdges_reembed, twistedEdges_reembed,
    Set.inter_eq_left.mpr hT₁, Set.inter_eq_left.mpr hT₂] at htw

/-- Every embedding scheme of a finite cubic graph is equivalent to `reembed M T` for a subset
`T ⊆ G.edgeSet`. -/
theorem exists_equiv_reembed_of_cubic [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (M : RotationMap G) (E : EmbeddingScheme G) :
    ∃ T : Set (Sym2 V), T ⊆ G.edgeSet ∧ E.Equiv (reembed M T) := by
  classical
  let S : Set V := {v : V | ∃ d : G.Dart, d.fst = v ∧ E.rotMap.rot d = M.rot⁻¹ d}
  let E' := E.switchSet S
  have hrotMap : E'.rotMap = M := by
    refine RotationMap.ext (Equiv.Perm.ext fun d ↦ ?_)
    rcases rot_eq_or_eq_inv_at_of_cubic hcubic M E.rotMap d.fst with hpos | hneg
    · have hnot : d.fst ∉ S := fun ⟨d₀, hd₀, hinv⟩ ↦
        rot_ne_rot_inv_of_cubic hcubic M d₀ ((hpos d₀ hd₀).symm.trans hinv)
      rw [E.switchSet_rot_of_notMem hnot, hpos d rfl]
    · have hmem : d.fst ∈ S := ⟨d, rfl, hneg d rfl⟩
      rw [E.switchSet_rot_of_mem hmem]; apply E.rotMap.rot.injective
      rw [Perm.inv_def, E.rotMap.rot.apply_symm_apply, hneg (M.rot d) (M.fst_rot d),
        Perm.inv_def, M.rot.symm_apply_apply]
  have hsig : E' = reembed M E'.twistedEdges := by
    refine EmbeddingScheme.ext hrotMap (funext fun d ↦ ?_)
    cases hs : E'.sig d
    · exact ((reembed_sig_eq_false_iff M E'.twistedEdges d).mpr
        ((E'.mem_twistedEdges_iff d).mpr hs)).symm
    · exact ((reembed_sig_eq_true_iff M E'.twistedEdges d).mpr
        (fun hmem ↦ Bool.noConfusion (((E'.mem_twistedEdges_iff d).mp hmem).symm.trans hs))).symm
  refine ⟨E'.twistedEdges, fun e ⟨d, hd, _⟩ ↦ hd ▸ d.edge_mem, ⟨S, hsig⟩⟩

/-- **Cubic re-embedding canonicalization**: for any finite cubic simple graph and any reference
rotation map `M`, `T ↦ [reembed M T]` is a bijection from edge subsets `T ⊆ G.edgeSet` onto
equivalence classes of embedding schemes `EquivClass G`. -/
noncomputable def cubicReembedEquiv [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (M : RotationMap G) :
    {T : Set (Sym2 V) // T ⊆ G.edgeSet} ≃ EquivClass G :=
  Equiv.ofBijective (fun T ↦ Quotient.mk (equivSetoid G) (reembed M T.1))
    ⟨fun ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ h ↦ Subtype.ext
        ((reembed_equiv_iff_eq_of_cubic hcubic M hT₁ hT₂).mp (Quotient.exact h)),
     fun q ↦ Quotient.inductionOn q fun E ↦ by
       obtain ⟨T, hT, hEq⟩ := exists_equiv_reembed_of_cubic hcubic M E
       exact ⟨⟨T, hT⟩, (Quotient.sound hEq).symm⟩⟩

@[simp] theorem cubicReembedEquiv_apply [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (M : RotationMap G) (T : Set (Sym2 V)) (hT : T ⊆ G.edgeSet) :
    cubicReembedEquiv hcubic M ⟨T, hT⟩ = Quotient.mk (equivSetoid G) (reembed M T) := rfl
@[simp] theorem cubicReembedEquiv_symm_apply_reembed [Fintype V] [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (M : RotationMap G) (T : Set (Sym2 V)) (hT : T ⊆ G.edgeSet) :
    (cubicReembedEquiv hcubic M).symm (Quotient.mk (equivSetoid G) (reembed M T)) = ⟨T, hT⟩ :=
  (Equiv.symm_apply_eq _).mpr (cubicReembedEquiv_apply hcubic M T hT).symm

end EmbeddingScheme

end SimpleGraph
