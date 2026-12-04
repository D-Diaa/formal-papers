module

public import PaperLib.KnotTheory.PDCode.Region.Basic

import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Planar

/-!
# Reidemeister III Face Bijections, Triangle Corner Equations, and Diagram Witnesses

This module establishes the explicit face bijection `reidemeisterThreeFaceEquiv` and exact
12-slot corner-face dictionary (`reidemeisterThree_triangle_faces`,
`cornerFace_reidemeisterThree_of_notMem`, `cornerSlot_reidemeisterThree_triangle`,
`corners_reidemeisterThree_triangle`) for Reidemeister III moves on `TauCeti.PDCode` and
`TauCeti.OrientedPDCode`.

It concludes with explicit `Fin 5` and `Fin 3` face bijections, exact corner-face tables, and
sharpness / non-vacuity witnesses on `rightHandedTrefoilPDCode`, its mirror,
`OrientedPDCode.positiveKink`, `OrientedPDCode.unknot`, and `OrientedPDCode.empty` /
`OrientedPDCode.twoCircleClasp`.

## Main declarations

* `TauCeti.PDCode.reidemeisterThreeFaceEquiv`,
  `TauCeti.PDCode.reidemeisterThreeFaceEquiv_face_of_notMem`,
  `TauCeti.PDCode.reidemeisterThree_triangle_faces`.
* `TauCeti.OrientedPDCode.reidemeisterThreeFaceEquiv`,
  `TauCeti.OrientedPDCode.cornerFace_reidemeisterThree_of_notMem`,
  `TauCeti.OrientedPDCode.cornerSlot_reidemeisterThree_triangle`,
  `TauCeti.OrientedPDCode.corners_reidemeisterThree_triangle`.
* `TauCeti.rightHandedTrefoilFaceEquiv`, `TauCeti.rightHandedTrefoilPDCode_corners`,
  `TauCeti.rightHandedTrefoilPDCode_mirror_corners`,
  `TauCeti.isPlanarKnot_rightHandedTrefoilPDCode`, `TauCeti.isPlanarKnot_unknot`,
  `TauCeti.isPlanarKnot_positiveKink`, `TauCeti.not_isPlanarKnot_empty`,
  `TauCeti.positiveKinkFaceEquiv`, `TauCeti.positiveKink_corners`,
  `TauCeti.positiveKink_corners_table`, `TauCeti.rightHandedTrefoilPDCode_opposite_corners_ne`.
-/
public section

namespace TauCeti

open Equiv Equiv.Perm

/-! ### Reidemeister III (`reidemeisterThree`) face bijection -/

namespace PDCode

variable {n : ℕ}

private def r3LocalFaceMap : Fin 3 × Fin 4 → Fin 3 × Fin 4
  | (0, 0) => (1, 0) | (0, 1) => (0, 1) | (0, 2) => (0, 3) | (0, 3) => (0, 0)
  | (1, 0) => (0, 1) | (1, 1) => (2, 1) | (1, 2) => (2, 2) | (1, 3) => (0, 3)
  | (2, 0) => (1, 0) | (2, 1) => (1, 1) | (2, 2) => (2, 1) | (2, 3) => (0, 1)

private def r3LocalFaceMapInv : Fin 3 × Fin 4 → Fin 3 × Fin 4
  | (0, 0) => (0, 3) | (0, 1) => (0, 1) | (0, 2) => (1, 2) | (0, 3) => (1, 3)
  | (1, 0) => (0, 0) | (1, 1) => (2, 1) | (1, 2) => (0, 1) | (1, 3) => (0, 3)
  | (2, 0) => (2, 1) | (2, 1) => (2, 2) | (2, 2) => (1, 2) | (2, 3) => (0, 1)

private theorem crossingRotation_crossing_eq (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.crossingRotation (D.crossing i s) = D.crossing i (s + 1) := by
  simp [crossing_apply]

private theorem r3_facePerm_in (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) :
    D.facePerm (D.crossing (c 0) 0) = D.crossing (c 2) 0 ∧
    D.facePerm (D.crossing (c 0) 1) = D.crossing (c 1) 0 ∧
    D.facePerm (D.crossing (c 1) 0) = D.crossing (c 2) 3 ∧
    D.facePerm (D.crossing (c 1) 3) = D.crossing (c 0) 2 ∧
    D.facePerm (D.crossing (c 2) 2) = D.crossing (c 1) 1 ∧
    D.facePerm (D.crossing (c 2) 3) = D.crossing (c 0) 1 := by
  obtain ⟨h01, h12, h02⟩ := (hasReidemeisterThreeTriangleArcs_iff D c).mp h
  have h10 : D.edgePair.val (D.crossing (c 1) 0) = D.crossing (c 0) 2 := by
    rw [← h01, D.edgePair.apply_apply]
  have h21 : D.edgePair.val (D.crossing (c 2) 3) = D.crossing (c 1) 1 := by
    rw [← h12, D.edgePair.apply_apply]
  have h20 : D.edgePair.val (D.crossing (c 2) 0) = D.crossing (c 0) 1 := by
    rw [← h02, D.edgePair.apply_apply]
  have hr (j : Fin 3) (s : Fin 4) :
      D.facePerm (D.crossing (c j) s) = D.edgePair.val (D.crossing (c j) (s + 1)) := by
    rw [facePerm_apply, crossingRotation_crossing_eq]
  simp only [hr, Fin.reduceAdd]
  exact ⟨h02, h01, h12, h10, h21, h20⟩

private theorem r3_facePerm_out (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) :
    let D' := D.reidemeisterThree c
    D'.facePerm (D.crossing (c 0) 0) = D.crossing (c 1) 3 ∧
    D'.facePerm (D.crossing (c 0) 1) = D.crossing (c 2) 3 ∧
    D'.facePerm (D.crossing (c 1) 1) = D.crossing (c 2) 0 ∧
    D'.facePerm (D.crossing (c 1) 2) = D.crossing (c 0) 1 ∧
    D'.facePerm (D.crossing (c 2) 2) = D.crossing (c 0) 2 ∧
    D'.facePerm (D.crossing (c 2) 3) = D.crossing (c 1) 2 := by
  intro D'
  obtain ⟨h01, h12, h02⟩ := D.reidemeisterThree_triangleArcs c h
  have h10 : D'.edgePair.val (D.crossing (c 1) 3) = D.crossing (c 0) 1 := by
    rw [← h01, D'.edgePair.apply_apply]
  have h21 : D'.edgePair.val (D.crossing (c 2) 0) = D.crossing (c 1) 2 := by
    rw [← h12, D'.edgePair.apply_apply]
  have h20 : D'.edgePair.val (D.crossing (c 2) 3) = D.crossing (c 0) 2 := by
    rw [← h02, D'.edgePair.apply_apply]
  have hr (j : Fin 3) (s : Fin 4) :
      D'.facePerm (D.crossing (c j) s) = D'.edgePair.val (D.crossing (c j) (s + 1)) := by
    have hrot := crossingRotation_crossing_eq D' (c j) s
    rw [reidemeisterThree_crossing, reidemeisterThree_crossing] at hrot
    rw [facePerm_apply, hrot]
  simp only [hr, Fin.reduceAdd]
  exact ⟨h01, h02, h12, h10, h20, h21⟩

private noncomputable def r3LiftMap (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (m : Fin 3 × Fin 4 → Fin 3 × Fin 4) (x : Fin (4 * n)) : Fin (4 * n) :=
  let p := (crossingSlotEquiv n).symm (D.halfEdge.symm x)
  if hp : p.1 ∈ Set.range c then
    let q := m (Classical.choose hp, p.2)
    D.crossing (c q.1) q.2
  else x

private theorem r3LiftMap_crossing_c (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (m : Fin 3 × Fin 4 → Fin 3 × Fin 4) (j : Fin 3) (s : Fin 4) :
    r3LiftMap D c m (D.crossing (c j) s) = D.crossing (c (m (j, s)).1) (m (j, s)).2 := by
  have hmem : c j ∈ Set.range c := ⟨j, rfl⟩
  simp only [r3LiftMap, crossing_apply, symm_apply_apply, hmem, ↓reduceDIte]
  rw [c.injective (Classical.choose_spec hmem)]

private theorem r3LiftMap_crossing_notMem (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (m : Fin 3 × Fin 4 → Fin 3 × Fin 4) {i : Fin n} (hi : i ∉ Set.range c) (s : Fin 4) :
    r3LiftMap D c m (D.crossing i s) = D.crossing i s := by
  simp [r3LiftMap, crossing_apply, symm_apply_apply, hi]

private def r3IsExtD (p : Fin 3 × Fin 4) : Bool :=
  p == (0, 0) || p == (0, 3) || p == (1, 2) || p == (1, 3) || p == (2, 1) || p == (2, 2)

private theorem r3_edgePair_isExtD (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) {y : Fin (4 * n)}
    (hy : ∀ j s, y = D.crossing (c j) s → r3IsExtD (j, s) = true)
    {j : Fin 3} {s : Fin 4} (heq : D.edgePair.val y = D.crossing (c j) s) :
    r3IsExtD (j, s) = true := by
  obtain ⟨h01, h12, h02⟩ := (hasReidemeisterThreeTriangleArcs_iff D c).mp h
  have hpart : D.edgePair.val (D.crossing (c j) s) = y := by rw [← heq, D.edgePair.apply_apply]
  by_contra hnot
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  all_goals
    obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
  · exact hnot rfl
  · exact absurd (hy 2 0 (by rw [← hpart]; exact h02)) (by decide)
  · exact absurd (hy 1 0 (by rw [← hpart]; exact h01)) (by decide)
  · exact hnot rfl
  · exact absurd (hy 0 2 (by rw [← hpart, ← h01, D.edgePair.apply_apply])) (by decide)
  · exact absurd (hy 2 3 (by rw [← hpart]; exact h12)) (by decide)
  · exact hnot rfl
  · exact hnot rfl
  · exact absurd (hy 0 1 (by rw [← hpart, ← h02, D.edgePair.apply_apply])) (by decide)
  · exact hnot rfl
  · exact hnot rfl
  · exact absurd (hy 1 1 (by rw [← hpart, ← h12, D.edgePair.apply_apply])) (by decide)

private theorem r3_fwd_inv (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) (x : Fin (4 * n)) :
    (D.reidemeisterThree c).face (r3LiftMap D c r3LocalFaceMap (D.facePerm x)) =
      (D.reidemeisterThree c).face (r3LiftMap D c r3LocalFaceMap x) := by
  let D' := D.reidemeisterThree c
  have hhr : D'.crossingRotation = D.crossingRotation := by simp [D', crossingRotation_def]
  have hIn := r3_facePerm_in D c h; have hOut := r3_facePerm_out D c h
  have hcr_inj {i₁ i₂ : Fin n} {s₁ s₂ : Fin 4} (heq : D.crossing i₁ s₁ = D.crossing i₂ s₂) :
      i₁ = i₂ ∧ s₁ = s₂ := by
    rw [crossing_apply, crossing_apply] at heq
    exact Prod.ext_iff.mp ((crossingSlotEquiv n).injective (D.halfEdge.injective heq))
  have hfwd_edge (y : Fin (4 * n))
      (hy : ∀ j s, y = D.crossing (c j) s → r3IsExtD (j, s) = true) :
      D'.face (r3LiftMap D c r3LocalFaceMap (D.edgePair.val y)) =
        D'.face (D'.edgePair.val (D.reidemeisterThreePerm c y)) := by
    rw [D.reidemeisterThree_edgePair_transport c y]
    set w := D.edgePair.val y with hw
    obtain ⟨z, hz⟩ := D.halfEdge.surjective w
    obtain ⟨⟨i, s⟩, hzs⟩ := (crossingSlotEquiv n).surjective z
    have hwi : w = D.crossing i s := by rw [← hz, ← hzs, crossing_apply]
    rw [hwi]
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      have hjs := r3_edgePair_isExtD D c h hy (hw.symm.trans hwi)
      rw [r3LiftMap_crossing_c, reidemeisterThreePerm_apply_crossing]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      all_goals
        obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
      all_goals simp only [r3IsExtD] at hjs
      all_goals try exact absurd hjs (by decide)
      all_goals simp [r3LocalFaceMap, reidemeisterThreeSlots_apply]
    · rw [r3LiftMap_crossing_notMem D c _ hi, reidemeisterThreePerm_crossing_of_notMem D c hi]
  have hex_c (j : Fin 3) (s : Fin 4) (hs : r3IsExtD (j, s) = true) :
      ∀ j' s', D.crossing (c j) s = D.crossing (c j') s' → r3IsExtD (j', s') = true := by
    intro j' s' heq; obtain ⟨h1, h2⟩ := hcr_inj heq
    obtain ⟨rfl, rfl⟩ : j = j' ∧ s = s' := ⟨c.injective h1, h2⟩; exact hs
  obtain ⟨z, rfl⟩ := D.halfEdge.surjective x
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z; rw [← crossing_apply]
  have hrot (i0 : Fin n) (s0 : Fin 4) :
      D.facePerm (D.crossing i0 s0) = D.edgePair.val (D.crossing i0 (s0 + 1)) := by
    rw [facePerm_apply, crossingRotation_crossing_eq]
  have hstep' (i0 : Fin n) (s0 : Fin 4) :
      D'.face (D'.edgePair.val (D.crossing i0 (s0 + 1))) = D'.face (D.crossing i0 s0) := by
    have hrot' : D'.crossingRotation (D.crossing i0 s0) = D.crossing i0 (s0 + 1) := by
      rw [hhr, crossingRotation_crossing_eq]
    rw [← D'.face_facePerm (D.crossing i0 s0), facePerm_apply, hrot']
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    all_goals
      obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    · rw [hIn.1, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
    · rw [hIn.2.1, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
    · rw [hrot]; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c, hfwd_edge _ (hex_c 0 3 rfl), reidemeisterThreePerm_apply_crossing]
      simpa [r3LocalFaceMap, reidemeisterThreeSlots_apply] using hstep' (c 0) 3
    · rw [hrot]; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c, hfwd_edge _ (hex_c 0 0 rfl), reidemeisterThreePerm_apply_crossing]
      simpa [r3LocalFaceMap, reidemeisterThreeSlots_apply] using
        (hstep' (c 1) 3).trans (by rw [← hOut.1, D'.face_facePerm, crossing_apply])
    · rw [hIn.2.2.1, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
    · rw [hrot]; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c, hfwd_edge _ (hex_c 1 2 rfl), reidemeisterThreePerm_apply_crossing]
      simpa [r3LocalFaceMap, reidemeisterThreeSlots_apply] using hstep' (c 2) 1
    · rw [hrot]; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c, hfwd_edge _ (hex_c 1 3 rfl), reidemeisterThreePerm_apply_crossing]
      simpa [r3LocalFaceMap, reidemeisterThreeSlots_apply] using
        (hstep' (c 0) 2).trans (by rw [← hOut.2.2.2.2.1, D'.face_facePerm, crossing_apply])
    · rw [hIn.2.2.2.1, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
    · rw [hrot]; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c, hfwd_edge _ (hex_c 2 1 rfl), reidemeisterThreePerm_apply_crossing]
      simpa [r3LocalFaceMap, reidemeisterThreeSlots_apply] using hstep' (c 1) 0
    · rw [hrot]; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c, hfwd_edge _ (hex_c 2 2 rfl), reidemeisterThreePerm_apply_crossing]
      simpa [r3LocalFaceMap, reidemeisterThreeSlots_apply] using
        (hstep' (c 2) 0).trans (by rw [← hOut.2.2.1, D'.face_facePerm, crossing_apply])
    · rw [hIn.2.2.2.2.1, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
    · rw [hIn.2.2.2.2.2, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
  · rw [r3LiftMap_crossing_notMem D c _ hi, hrot,
      hfwd_edge _ (fun j' s' heq ↦ absurd ⟨j', (hcr_inj heq).1.symm⟩ hi),
      reidemeisterThreePerm_crossing_of_notMem D c hi]
    exact hstep' i s

private theorem r3_bwd_inv (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) (x : Fin (4 * n)) :
    D.face (r3LiftMap D c r3LocalFaceMapInv ((D.reidemeisterThree c).facePerm x)) =
      D.face (r3LiftMap D c r3LocalFaceMapInv x) := by
  let D' := D.reidemeisterThree c
  have hhr : D'.crossingRotation = D.crossingRotation := by simp [D', crossingRotation_def]
  have hIn := r3_facePerm_in D c h; have hOut := r3_facePerm_out D c h
  have hcr_inj {i₁ i₂ : Fin n} {s₁ s₂ : Fin 4} (heq : D.crossing i₁ s₁ = D.crossing i₂ s₂) :
      i₁ = i₂ ∧ s₁ = s₂ := by
    rw [crossing_apply, crossing_apply] at heq
    exact Prod.ext_iff.mp ((crossingSlotEquiv n).injective (D.halfEdge.injective heq))
  have hbwd_edge (y : Fin (4 * n))
      (hy : ∀ j s, (D.reidemeisterThreePerm c).symm y = D.crossing (c j) s →
        r3IsExtD (j, s) = true) :
      D.face (r3LiftMap D c r3LocalFaceMapInv (D'.edgePair.val y)) =
        D.face (D.edgePair.val ((D.reidemeisterThreePerm c).symm y)) := by
    have htr : D'.edgePair.val y =
        D.reidemeisterThreePerm c (D.edgePair.val ((D.reidemeisterThreePerm c).symm y)) := by
      rw [← D.reidemeisterThree_edgePair_transport c, apply_symm_apply]
    rw [htr]; set w := D.edgePair.val ((D.reidemeisterThreePerm c).symm y) with hw
    obtain ⟨z, hz⟩ := D.halfEdge.surjective w
    obtain ⟨⟨i, s⟩, hzs⟩ := (crossingSlotEquiv n).surjective z
    have hwi : w = D.crossing i s := by rw [← hz, ← hzs, crossing_apply]
    rw [hwi]
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      have hjs := r3_edgePair_isExtD D c h hy (hw.symm.trans hwi)
      rw [reidemeisterThreePerm_apply_crossing, r3LiftMap_crossing_c]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      all_goals
        obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
      all_goals simp only [r3IsExtD] at hjs
      all_goals try exact absurd hjs (by decide)
      all_goals simp [reidemeisterThreeSlots_apply, r3LocalFaceMapInv]
    · rw [reidemeisterThreePerm_crossing_of_notMem D c hi, r3LiftMap_crossing_notMem D c _ hi]
  have hsymm_c (j : Fin 3) (t : Fin 4) :
      (D.reidemeisterThreePerm c).symm (D.crossing (c j) t) =
        D.crossing (c (reidemeisterThreeSlots.symm (j, t)).1)
          (reidemeisterThreeSlots.symm (j, t)).2 := by
    apply (D.reidemeisterThreePerm c).injective
    rw [apply_symm_apply, reidemeisterThreePerm_apply_crossing, apply_symm_apply]
  have hex_symm (j0 : Fin 3) (s0 : Fin 4)
      (hs : r3IsExtD (reidemeisterThreeSlots.symm (j0, s0)) = true) :
      ∀ j' s', (D.reidemeisterThreePerm c).symm (D.crossing (c j0) s0) = D.crossing (c j') s' →
        r3IsExtD (j', s') = true := by
    intro j' s' heq; rw [hsymm_c] at heq; obtain ⟨h1, h2⟩ := hcr_inj heq
    have := c.injective h1; subst this h2; exact hs
  obtain ⟨z, rfl⟩ := D.halfEdge.surjective x
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z; rw [← crossing_apply]
  have hrot' (i0 : Fin n) (s0 : Fin 4) :
      D'.facePerm (D.crossing i0 s0) = D'.edgePair.val (D.crossing i0 (s0 + 1)) := by
    rw [facePerm_apply, hhr, crossingRotation_crossing_eq]
  have hstep (i0 : Fin n) (s0 : Fin 4) :
      D.face (D.edgePair.val (D.crossing i0 (s0 + 1))) = D.face (D.crossing i0 s0) := by
    rw [← D.face_facePerm (D.crossing i0 s0), facePerm_apply, crossingRotation_crossing_eq]
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    all_goals
      obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    · rw [hOut.1, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
    · rw [hOut.2.1, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
    · rw [hrot']; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c,
        hbwd_edge _ (hex_symm 0 3 (by rw [reidemeisterThreeSlots_symm_apply]; decide)), hsymm_c]
      simpa [r3LocalFaceMapInv, reidemeisterThreeSlots_symm_apply] using hstep (c 1) 2
    · rw [hrot']; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c,
        hbwd_edge _ (hex_symm 0 0 (by rw [reidemeisterThreeSlots_symm_apply]; decide)), hsymm_c]
      simpa [r3LocalFaceMapInv, reidemeisterThreeSlots_symm_apply] using
        (hstep (c 0) 2).trans (by rw [← hIn.2.2.2.1, D.face_facePerm, crossing_apply])
    · rw [hrot']; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c,
        hbwd_edge _ (hex_symm 1 1 (by rw [reidemeisterThreeSlots_symm_apply]; decide)), hsymm_c]
      simpa [r3LocalFaceMapInv, reidemeisterThreeSlots_symm_apply] using
        (hstep (c 2) 0).trans (by rw [← hIn.1, D.face_facePerm, crossing_apply])
    · rw [hOut.2.2.1, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
    · rw [hOut.2.2.2.1, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
    · rw [hrot']; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c,
        hbwd_edge _ (hex_symm 1 0 (by rw [reidemeisterThreeSlots_symm_apply]; decide)), hsymm_c]
      simpa [r3LocalFaceMapInv, reidemeisterThreeSlots_symm_apply] using hstep (c 0) 3
    · rw [hrot']; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c,
        hbwd_edge _ (hex_symm 2 1 (by rw [reidemeisterThreeSlots_symm_apply]; decide)), hsymm_c]
      simpa [r3LocalFaceMapInv, reidemeisterThreeSlots_symm_apply] using hstep (c 2) 1
    · rw [hrot']; simp only [Fin.reduceAdd]
      rw [r3LiftMap_crossing_c,
        hbwd_edge _ (hex_symm 2 2 (by rw [reidemeisterThreeSlots_symm_apply]; decide)), hsymm_c]
      simpa [r3LocalFaceMapInv, reidemeisterThreeSlots_symm_apply] using
        (hstep (c 1) 1).trans (by rw [← hIn.2.2.2.2.1, D.face_facePerm, crossing_apply])
    · rw [hOut.2.2.2.2.1, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
    · rw [hOut.2.2.2.2.2, r3LiftMap_crossing_c, r3LiftMap_crossing_c]; rfl
  · have hsymm_out : (D.reidemeisterThreePerm c).symm (D.crossing i (s + 1)) =
        D.crossing i (s + 1) := by
      apply (D.reidemeisterThreePerm c).injective
      rw [apply_symm_apply, reidemeisterThreePerm_crossing_of_notMem D c hi]
    rw [r3LiftMap_crossing_notMem D c _ hi, hrot',
      hbwd_edge _ (fun j' s' heq ↦ by
        rw [hsymm_out] at heq; exact absurd ⟨j', (hcr_inj heq).1.symm⟩ hi),
      hsymm_out]
    exact hstep i s

private theorem r3_fwd_sc (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) :
    ∀ x y, D.facePerm.SameCycle x y →
      (D.reidemeisterThree c).face (r3LiftMap D c r3LocalFaceMap x) =
        (D.reidemeisterThree c).face (r3LiftMap D c r3LocalFaceMap y) :=
  fun _ _ hxy ↦ hxy.apply_eq_of_apply_eq
    (f := fun x ↦ (D.reidemeisterThree c).face (r3LiftMap D c r3LocalFaceMap x))
    (r3_fwd_inv D c h)

private theorem r3_bwd_sc (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) :
    ∀ x y, (D.reidemeisterThree c).facePerm.SameCycle x y →
      D.face (r3LiftMap D c r3LocalFaceMapInv x) = D.face (r3LiftMap D c r3LocalFaceMapInv y) :=
  fun _ _ hxy ↦ hxy.apply_eq_of_apply_eq
    (f := fun x ↦ D.face (r3LiftMap D c r3LocalFaceMapInv x))
    (r3_bwd_inv D c h)

/-- Explicit face bijection `D.Face ≃ (D.reidemeisterThree c).Face` for any Reidemeister III
triangle `c`. -/
noncomputable def reidemeisterThreeFaceEquiv (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) : D.Face ≃ (D.reidemeisterThree c).Face where
  toFun := faceLift D (fun x ↦ (D.reidemeisterThree c).face (r3LiftMap D c r3LocalFaceMap x))
    (r3_fwd_sc D c h)
  invFun := faceLift (D.reidemeisterThree c)
    (fun x ↦ D.face (r3LiftMap D c r3LocalFaceMapInv x)) (r3_bwd_sc D c h)
  left_inv f := by
    have hIn := r3_facePerm_in D c h
    obtain ⟨x, rfl⟩ := D.face_surjective f
    rw [faceLift_face, faceLift_face]
    obtain ⟨z, rfl⟩ := D.halfEdge.surjective x
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z; rw [← crossing_apply]
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      rw [r3LiftMap_crossing_c, r3LiftMap_crossing_c]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      all_goals
        obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
      all_goals simp only [r3LocalFaceMap, r3LocalFaceMapInv]
      all_goals first
        | (rw [← hIn.2.2.2.1, D.face_facePerm]) | (rw [← hIn.2.1, D.face_facePerm])
        | (rw [← hIn.2.2.2.2.1, D.face_facePerm]) | (rw [← hIn.1, D.face_facePerm])
        | (rw [← hIn.2.2.2.2.2, D.face_facePerm])
    · rw [r3LiftMap_crossing_notMem D c _ hi, r3LiftMap_crossing_notMem D c _ hi]
  right_inv f := by
    let D' := D.reidemeisterThree c
    have hOut := r3_facePerm_out D c h
    obtain ⟨x, rfl⟩ := D'.face_surjective f
    rw [faceLift_face, faceLift_face]
    obtain ⟨z, rfl⟩ := D.halfEdge.surjective x
    obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z; rw [← crossing_apply]
    by_cases hi : i ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hi
      rw [r3LiftMap_crossing_c, r3LiftMap_crossing_c]
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
      all_goals
        obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
      all_goals simp only [r3LocalFaceMap, r3LocalFaceMapInv]
      all_goals change D'.face _ = D'.face _
      all_goals first
        | rfl
        | rw [← hOut.2.2.2.2.1, D'.face_facePerm]
        | (rw [← hOut.2.2.2.2.2, D'.face_facePerm]; done)
        | (rw [← hOut.2.2.2.1, D'.face_facePerm]; done)
        | rw [← hOut.1, D'.face_facePerm]
        | rw [← hOut.2.2.1, D'.face_facePerm]
        | rw [← hOut.2.1, D'.face_facePerm]
    · rw [r3LiftMap_crossing_notMem D c _ hi, r3LiftMap_crossing_notMem D c _ hi]

/-- Faces at crossings outside the Reidemeister III triangle `c` are transported identically. -/
theorem reidemeisterThreeFaceEquiv_face_of_notMem (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) {i : Fin n} (hi : i ∉ Set.range c) (s : Fin 4) :
    D.reidemeisterThreeFaceEquiv c h (D.face (D.crossing i s)) =
      (D.reidemeisterThree c).face (D.crossing i s) := by
  change faceLift D _ _ (D.face (D.crossing i s)) = _
  rw [faceLift_face, r3LiftMap_crossing_notMem D c _ hi]

/-- The six exterior faces `(F₀..F₅)` and interior triangle faces `S, T` satisfy the exact 12-slot
face table on `c 0, c 1, c 2`. -/
theorem reidemeisterThree_triangle_faces (D : PDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.HasReidemeisterThreeTriangleArcs c) :
    let D' := D.reidemeisterThree c
    let φ := D.reidemeisterThreeFaceEquiv c h
    let F₀ := D.face (D.crossing (c 0) 0)
    let F₁ := D.face (D.crossing (c 2) 1)
    let F₂ := D.face (D.crossing (c 2) 2)
    let F₃ := D.face (D.crossing (c 1) 2)
    let F₄ := D.face (D.crossing (c 1) 3)
    let F₅ := D.face (D.crossing (c 0) 3)
    let S := D.face (D.crossing (c 0) 1)
    let T := D'.face (D.crossing (c 0) 1)
    (D.face (D.crossing (c 0) 2) = F₄ ∧ D.face (D.crossing (c 1) 0) = S ∧
      D.face (D.crossing (c 1) 1) = F₂ ∧ D.face (D.crossing (c 2) 0) = F₀ ∧
      D.face (D.crossing (c 2) 3) = S) ∧
    (φ S = T) ∧
    (D'.face (D.crossing (c 0) 0) = φ F₅ ∧ D'.face (D.crossing (c 0) 2) = φ F₃ ∧
      D'.face (D.crossing (c 0) 3) = φ F₄ ∧ D'.face (D.crossing (c 1) 0) = φ F₀ ∧
      D'.face (D.crossing (c 1) 1) = φ F₁ ∧ D'.face (D.crossing (c 1) 2) = T ∧
      D'.face (D.crossing (c 1) 3) = φ F₅ ∧ D'.face (D.crossing (c 2) 0) = φ F₁ ∧
      D'.face (D.crossing (c 2) 1) = φ F₂ ∧ D'.face (D.crossing (c 2) 2) = φ F₃ ∧
      D'.face (D.crossing (c 2) 3) = T) := by
  intro D' φ F₀ F₁ F₂ F₃ F₄ F₅ S T
  have hIn := r3_facePerm_in D c h; have hOut := r3_facePerm_out D c h
  have hφ (j : Fin 3) (s : Fin 4) :
      φ (D.face (D.crossing (c j) s)) =
        D'.face (D.crossing (c (r3LocalFaceMap (j, s)).1) (r3LocalFaceMap (j, s)).2) := by
    change faceLift D _ _ (D.face (D.crossing (c j) s)) = _
    rw [faceLift_face, r3LiftMap_crossing_c]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hIn.2.2.2.1, D.face_facePerm]
  · rw [← hIn.2.1, D.face_facePerm]
  · rw [← hIn.2.2.2.2.1, D.face_facePerm]
  · rw [← hIn.1, D.face_facePerm]
  · rw [← D.face_facePerm (D.crossing (c 2) 3), hIn.2.2.2.2.2]
  · simpa [S, T, r3LocalFaceMap] using hφ 0 1
  · simpa [F₅, r3LocalFaceMap] using (hφ 0 3).symm
  · rw [hφ 1 2]; simp only [r3LocalFaceMap]; rw [← hOut.2.2.2.2.1, D'.face_facePerm]
  · simpa [F₄, r3LocalFaceMap] using (hφ 1 3).symm
  · simpa [F₀, r3LocalFaceMap] using (hφ 0 0).symm
  · simpa [F₁, r3LocalFaceMap] using (hφ 2 1).symm
  · rw [← D'.face_facePerm (D.crossing (c 1) 2), hOut.2.2.2.1]
  · rw [hφ 0 3]; simp only [r3LocalFaceMap]; rw [← hOut.1, D'.face_facePerm]
  · rw [hφ 2 1]; simp only [r3LocalFaceMap]; rw [← hOut.2.2.1, D'.face_facePerm]
  · simpa [F₂, r3LocalFaceMap] using (hφ 2 2).symm
  · simpa [F₃, r3LocalFaceMap] using (hφ 1 2).symm
  · rw [← hOut.2.1, D'.face_facePerm]

end PDCode

namespace OrientedPDCode

variable {n : ℕ}

/-- Explicit face bijection `D.toPDCode.Face ≃ (D.reidemeisterThree c).toPDCode.Face`. -/
noncomputable def reidemeisterThreeFaceEquiv (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) :
    D.toPDCode.Face ≃ (D.reidemeisterThree c).toPDCode.Face :=
  (D.toPDCode.reidemeisterThreeFaceEquiv c h).trans
    (PDCode.faceCast (D.toPDCode_reidemeisterThree c).symm)

/-- Faces at crossings outside the Reidemeister III triangle `c` are transported identically. -/
theorem reidemeisterThreeFaceEquiv_face_of_notMem (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) {i : Fin n} (hi : i ∉ Set.range c)
    (s : Fin 4) :
    D.reidemeisterThreeFaceEquiv c h (D.toPDCode.face (D.crossing i s)) =
      (D.reidemeisterThree c).toPDCode.face (D.crossing i s) := by
  rw [reidemeisterThreeFaceEquiv, Equiv.trans_apply,
    PDCode.reidemeisterThreeFaceEquiv_face_of_notMem D.toPDCode c h hi, PDCode.faceCast_face]

/-- Crossings outside the Reidemeister III triangle `c` transport every corner face identically. -/
@[simp] theorem cornerFace_reidemeisterThree_of_notMem (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) {i : Fin n} (hi : i ∉ Set.range c)
    (k : Fin 4) :
    (D.reidemeisterThree c).cornerFace i k =
      D.reidemeisterThreeFaceEquiv c h (D.cornerFace i k) := by
  have h0 : i ≠ c 0 := fun h' ↦ hi ⟨0, h'.symm⟩
  have h2 : i ≠ c 2 := fun h' ↦ hi ⟨2, h'.symm⟩
  have hslot : (D.reidemeisterThree c).cornerSlot i k = D.cornerSlot i k := by
    rw [cornerSlot_def, cornerSlot_def, overOutgoingSlot_def, overOutgoingSlot_def,
      crossingSign_reidemeisterThree D c h, toPDCode_reidemeisterThree,
      PDCode.reidemeisterThree_overPair, PDCode.reidemeisterThree_crossing,
      PDCode.reidemeisterThree_crossing, orientation_reidemeisterThree_crossing_of_notMem D c hi,
      orientation_reidemeisterThree_crossing_of_notMem D c hi, Equiv.swap_apply_of_ne_of_ne h0 h2]
  rw [cornerFace_def, cornerFace_def, hslot,
    reidemeisterThreeFaceEquiv_face_of_notMem D c h hi]
  exact congrArg (D.reidemeisterThree c).toPDCode.face
    (by rw [toPDCode_reidemeisterThree, PDCode.reidemeisterThree_crossing])

/-- Inside a Reidemeister III triangle `c`, the corner slot at `c j` in `D.reidemeisterThree c`
equals the corner slot at `c (swap 0 2 j)` in `D`. -/
theorem cornerSlot_reidemeisterThree_triangle (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) (j : Fin 3) (k : Fin 4) :
    (D.reidemeisterThree c).cornerSlot (c j) k = D.cornerSlot (c (Equiv.swap 0 2 j)) k := by
  have hori_tri (l : Fin 3) (s : Fin 4) :
      (D.reidemeisterThree c).orientation (D.crossing (c l) s) =
        D.orientation (D.crossing (c (Equiv.swap 0 2 l)) s) := by
    rw [orientation_reidemeisterThree_crossing]
    obtain ⟨h01, h12, h02⟩ := (PDCode.hasReidemeisterThreeTriangleArcs_iff D.toPDCode c).mp h
    have harc (x y : Fin (4 * n)) (hxy : D.edgePair.val x = y) :
        D.orientation y = !D.orientation x := by rw [← hxy, orientation_edgePair]
    have hopp (m : Fin 3) (s t : Fin 4) (hst : t = s + 2) :
        D.orientation (D.crossing (c m) t) = !D.orientation (D.crossing (c m) s) :=
      D.orientation_crossing_of_add_two_eq (c m) hst.symm
    have h10 : D.orientation (D.crossing (c 1) 0) = D.orientation (D.crossing (c 0) 0) := by
      rw [harc _ _ h01, hopp 0 0 2 rfl, Bool.not_not]
    have h20 : D.orientation (D.crossing (c 2) 0) = !D.orientation (D.crossing (c 0) 1) :=
      harc _ _ h02
    have h21 : D.orientation (D.crossing (c 2) 1) = D.orientation (D.crossing (c 1) 1) := by
      rw [← Bool.not_inj_iff, ← hopp 2 1 3 rfl, harc _ _ h12]
    have h02' := hopp 0 0 2 rfl; have h03 := hopp 0 1 3 rfl
    have h12' := hopp 1 0 2 rfl; have h13 := hopp 1 1 3 rfl
    have h22 := hopp 2 0 2 rfl; have h23 := hopp 2 1 3 rfl
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> decide
    all_goals
      obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    all_goals
      simp only [PDCode.reidemeisterThreeSlots_symm_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
    all_goals simp_all
  rw [cornerSlot_def, cornerSlot_def, overOutgoingSlot_def, overOutgoingSlot_def,
    crossingSign_reidemeisterThree D c h, toPDCode_reidemeisterThree,
    PDCode.reidemeisterThree_crossing, PDCode.reidemeisterThree_crossing,
    PDCode.reidemeisterThree_overPair, ← c.injective.map_swap, hori_tri, hori_tri]

/-- Explicit corner-face dictionary for `c 0, c 1, c 2` in `D` and `D.reidemeisterThree c`. -/
theorem corners_reidemeisterThree_triangle (D : OrientedPDCode n) (c : Fin 3 ↪ Fin n)
    (h : D.toPDCode.HasReidemeisterThreeTriangleArcs c) (j : Fin 3) (k : Fin 4) :
    let D' := D.reidemeisterThree c
    let φ := D.reidemeisterThreeFaceEquiv c h
    let F₀ := D.toPDCode.face (D.crossing (c 0) 0)
    let F₁ := D.toPDCode.face (D.crossing (c 2) 1)
    let F₂ := D.toPDCode.face (D.crossing (c 2) 2)
    let F₃ := D.toPDCode.face (D.crossing (c 1) 2)
    let F₄ := D.toPDCode.face (D.crossing (c 1) 3)
    let F₅ := D.toPDCode.face (D.crossing (c 0) 3)
    let S := D.toPDCode.face (D.crossing (c 0) 1)
    let T := D'.toPDCode.face (D.crossing (c 0) 1)
    D.cornerFace (c j) k =
      ((![![F₀, S, F₄, F₅], ![S, F₂, F₃, F₄], ![F₀, F₁, F₂, S]] : Fin 3 → Fin 4 → _) j)
        (D.cornerSlot (c j) k) ∧
    D'.cornerFace (c (Equiv.swap 0 2 j)) k =
      ((![![φ F₁, φ F₂, φ F₃, T], ![φ F₀, φ F₁, T, φ F₅], ![φ F₅, T, φ F₃, φ F₄]] :
        Fin 3 → Fin 4 → _) j) (D.cornerSlot (c j) k) := by
  intro D' φ F₀ F₁ F₂ F₃ F₄ F₅ S T
  let hcast := PDCode.faceCast (D.toPDCode_reidemeisterThree c).symm
  obtain ⟨⟨h02, h10, h11, h20, h23⟩, _, ⟨h00', h02', h03', h10', h11', h12', h13', h20', h21',
    h22', h23'⟩⟩ := D.toPDCode.reidemeisterThree_triangle_faces c h
  have hc (l : Fin 3) (s : Fin 4) (f : D.toPDCode.Face)
      (heq : (D.toPDCode.reidemeisterThree c).face (D.crossing (c l) s) =
        D.toPDCode.reidemeisterThreeFaceEquiv c h f) :
      D'.toPDCode.face (D.crossing (c l) s) = φ f := by
    simpa [D', φ, reidemeisterThreeFaceEquiv, hcast] using congrArg hcast heq
  have hcT (l : Fin 3) (s : Fin 4)
      (heq : (D.toPDCode.reidemeisterThree c).face (D.crossing (c l) s) =
        (D.toPDCode.reidemeisterThree c).face (D.crossing (c 0) 1)) :
      D'.toPDCode.face (D.crossing (c l) s) = T := by
    simpa [D', T, hcast] using congrArg hcast heq
  have hslot := cornerSlot_reidemeisterThree_triangle D c h (Equiv.swap 0 2 j) k
  rw [Equiv.swap_apply_self] at hslot
  rw [cornerFace_def, cornerFace_def, hslot]
  have hcr (l : Fin 3) (s : Fin 4) : D'.crossing (c l) s = D.crossing (c l) s := by
    rw [toPDCode_reidemeisterThree, PDCode.reidemeisterThree_crossing]
  rw [hcr]; generalize D.cornerSlot (c j) k = s
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  all_goals
    obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Equiv.swap_apply_left,
      Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
  all_goals constructor
  all_goals first
    | rfl | exact h02 | exact h10 | exact h11 | exact h20 | exact h23
    | exact hc 0 0 F₅ h00' | exact hc 0 2 F₃ h02' | exact hc 0 3 F₄ h03'
    | exact hc 1 0 F₀ h10' | exact hc 1 1 F₁ h11' | exact hcT 1 2 h12' | exact hc 1 3 F₅ h13'
    | exact hc 2 0 F₁ h20' | exact hc 2 1 F₂ h21' | exact hc 2 2 F₃ h22' | exact hcT 2 3 h23'

end OrientedPDCode

/-! ### Explicit `Fin 5` trefoil face tables, mirror corners, and sharpness witnesses -/

section Witnesses

private def rightHandedTrefoilLocalFP : Perm (Fin 3 × Fin 4) :=
  rightHandedTrefoilArcPair.val * Equiv.prodCongrRight (fun _ : Fin 3 ↦ finRotate 4)

private def rightHandedTrefoilFaceRep : Fin 5 → Fin 3 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 2)]

private def rightHandedTrefoilFaceLab : Fin 3 × Fin 4 → Fin 5
  | (0, 0) | (2, 2) => 0
  | (0, 1) | (1, 1) | (2, 1) => 1
  | (0, 2) | (1, 0) => 2
  | (0, 3) | (1, 3) | (2, 3) => 3
  | (1, 2) | (2, 0) => 4

private theorem facePerm_rightHandedTrefoil_eq :
    rightHandedTrefoilPDCode.toPDCode.facePerm =
      (PDCode.crossingSlotEquiv 3).permCongr rightHandedTrefoilLocalFP := by
  refine Perm.ext fun x ↦ ?_
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective x
  have hr : rightHandedTrefoilPDCode.toPDCode.crossingRotation
      (PDCode.crossingSlotEquiv 3 (i, s)) = PDCode.crossingSlotEquiv 3 (i, s + 1) := by
    simpa [PDCode.crossing_apply] using
      rightHandedTrefoilPDCode.toPDCode.crossingRotation_crossing i s
  rw [PDCode.facePerm_apply, hr, rightHandedTrefoilPDCode_edgePair_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]
  simp [rightHandedTrefoilLocalFP, Perm.mul_apply, finRotate_apply]

/-- Explicit `Fin 5` bijection for the 5 faces of `rightHandedTrefoilPDCode`. -/
noncomputable def rightHandedTrefoilFaceEquiv : Fin 5 ≃ rightHandedTrefoilPDCode.toPDCode.Face :=
  PDCode.faceEquivOfPerm rightHandedTrefoilPDCode.toPDCode (PDCode.crossingSlotEquiv 3)
    rightHandedTrefoilLocalFP facePerm_rightHandedTrefoil_eq
    rightHandedTrefoilFaceRep rightHandedTrefoilFaceLab
    (fun ⟨i, s⟩ ↦ by
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      all_goals
        obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
      all_goals
        simp [rightHandedTrefoilLocalFP, rightHandedTrefoilFaceLab, Perm.mul_apply,
          finRotate_apply, rightHandedTrefoilArcPair_pairs])
    (fun k ↦ by fin_cases k <;> rfl)
    (fun ⟨i, s⟩ ↦ by
      have hstep (p q : Fin 3 × Fin 4) (hp : rightHandedTrefoilLocalFP p = q) :
          rightHandedTrefoilLocalFP.SameCycle p q := ⟨1, by simpa using hp⟩
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      all_goals
        obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
      all_goals
        simp only [rightHandedTrefoilFaceLab, rightHandedTrefoilFaceRep,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      all_goals first
        | exact SameCycle.refl _ _
        | (apply hstep; simp [rightHandedTrefoilLocalFP, Perm.mul_apply, finRotate_apply,
            rightHandedTrefoilArcPair_pairs]; done)
        | (apply SameCycle.symm; apply hstep; simp [rightHandedTrefoilLocalFP, Perm.mul_apply,
            finRotate_apply, rightHandedTrefoilArcPair_pairs]))

/-- Exact corner-face table of `rightHandedTrefoilPDCode` under `rightHandedTrefoilFaceEquiv`:
`0 ↦ (2, 3, 0, 1)`, `1 ↦ (4, 3, 2, 1)`, `2 ↦ (0, 3, 4, 1)`. -/
theorem rightHandedTrefoilPDCode_corners :
    let F := rightHandedTrefoilFaceEquiv
    (rightHandedTrefoilPDCode.cornerA 0 = F 2 ∧ rightHandedTrefoilPDCode.cornerB 0 = F 3 ∧
      rightHandedTrefoilPDCode.cornerC 0 = F 0 ∧ rightHandedTrefoilPDCode.cornerD 0 = F 1) ∧
    (rightHandedTrefoilPDCode.cornerA 1 = F 4 ∧ rightHandedTrefoilPDCode.cornerB 1 = F 3 ∧
      rightHandedTrefoilPDCode.cornerC 1 = F 2 ∧ rightHandedTrefoilPDCode.cornerD 1 = F 1) ∧
    (rightHandedTrefoilPDCode.cornerA 2 = F 0 ∧ rightHandedTrefoilPDCode.cornerB 2 = F 3 ∧
      rightHandedTrefoilPDCode.cornerC 2 = F 4 ∧ rightHandedTrefoilPDCode.cornerD 2 = F 1) := by
  intro F
  have hslot (i : Fin 3) (k : Fin 4) : rightHandedTrefoilPDCode.cornerSlot i k = 2 + k := by
    rw [OrientedPDCode.cornerSlot_def, OrientedPDCode.overOutgoingSlot_def,
      rightHandedTrefoilPDCode_crossingSign, rightHandedTrefoilPDCode_overPair]
    simp only [↓reduceIte, PDCode.crossing_apply, rightHandedTrefoilPDCode_halfEdge, one_apply,
      rightHandedTrefoilPDCode_orientation_crossing]
    simp
  have hstep (i : Fin 3) (s : Fin 4) :
      rightHandedTrefoilPDCode.toPDCode.facePerm (PDCode.crossingSlotEquiv 3 (i, s)) =
        PDCode.crossingSlotEquiv 3 (rightHandedTrefoilArcPair.val (i, s + 1)) := by
    have hr : rightHandedTrefoilPDCode.toPDCode.crossingRotation
        (PDCode.crossingSlotEquiv 3 (i, s)) = PDCode.crossingSlotEquiv 3 (i, s + 1) := by
      simpa [PDCode.crossing_apply] using
        rightHandedTrefoilPDCode.toPDCode.crossingRotation_crossing i s
    rw [PDCode.facePerm_apply, hr, rightHandedTrefoilPDCode_edgePair_apply]
  have h00 : rightHandedTrefoilPDCode.toPDCode.face (PDCode.crossingSlotEquiv 3 (0, 0)) = F 0 := by
    simp [F, rightHandedTrefoilFaceEquiv, rightHandedTrefoilFaceRep]
  have h01 : rightHandedTrefoilPDCode.toPDCode.face (PDCode.crossingSlotEquiv 3 (0, 1)) = F 1 := by
    simp [F, rightHandedTrefoilFaceEquiv, rightHandedTrefoilFaceRep]
  have h02 : rightHandedTrefoilPDCode.toPDCode.face (PDCode.crossingSlotEquiv 3 (0, 2)) = F 2 := by
    simp [F, rightHandedTrefoilFaceEquiv, rightHandedTrefoilFaceRep]
  have h03 : rightHandedTrefoilPDCode.toPDCode.face (PDCode.crossingSlotEquiv 3 (0, 3)) = F 3 := by
    simp [F, rightHandedTrefoilFaceEquiv, rightHandedTrefoilFaceRep]
  have h12 : rightHandedTrefoilPDCode.toPDCode.face (PDCode.crossingSlotEquiv 3 (1, 2)) = F 4 := by
    simp [F, rightHandedTrefoilFaceEquiv, rightHandedTrefoilFaceRep]
  have hgo (i₁ i₂ : Fin 3) (s₁ s₂ : Fin 4) (r : Fin 5)
      (hr : rightHandedTrefoilPDCode.toPDCode.face (PDCode.crossingSlotEquiv 3 (i₁, s₁)) = F r)
      (he : rightHandedTrefoilArcPair.val (i₁, s₁ + 1) = (i₂, s₂)) :
      rightHandedTrefoilPDCode.toPDCode.face (PDCode.crossingSlotEquiv 3 (i₂, s₂)) = F r := by
    rw [← hr, ← rightHandedTrefoilPDCode.toPDCode.face_facePerm
      (PDCode.crossingSlotEquiv 3 (i₁, s₁)), hstep, he]
  have h10 := hgo 0 1 2 0 2 h02 (by simp [rightHandedTrefoilArcPair_pairs])
  have h11 := hgo 0 1 1 1 1 h01 (by simp [rightHandedTrefoilArcPair_pairs])
  have h23 := hgo 0 2 3 3 3 h03 (by simp [rightHandedTrefoilArcPair_pairs])
  have h13 := hgo 2 1 3 3 3 h23 (by simp [rightHandedTrefoilArcPair_pairs])
  have h20 := hgo 1 2 2 0 4 h12 (by simp [rightHandedTrefoilArcPair_pairs])
  have h21 := hgo 1 2 1 1 1 h11 (by simp [rightHandedTrefoilArcPair_pairs])
  have h22 := hgo 0 2 0 2 0 h00 (by simp [rightHandedTrefoilArcPair_pairs])
  simp [OrientedPDCode.cornerA_def, OrientedPDCode.cornerB_def, OrientedPDCode.cornerC_def,
    OrientedPDCode.cornerD_def, OrientedPDCode.cornerFace_def, hslot,
    h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23]

/-- Exact corner-face table of `rightHandedTrefoilPDCode.mirror`:
`0 ↦ (0, 3, 2, 1)`, `1 ↦ (2, 3, 4, 1)`, `2 ↦ (4, 3, 0, 1)`. -/
theorem rightHandedTrefoilPDCode_mirror_corners :
    let F := rightHandedTrefoilFaceEquiv.trans rightHandedTrefoilPDCode.mirrorFaceEquiv
    (rightHandedTrefoilPDCode.mirror.cornerA 0 = F 0 ∧
      rightHandedTrefoilPDCode.mirror.cornerB 0 = F 3 ∧
      rightHandedTrefoilPDCode.mirror.cornerC 0 = F 2 ∧
      rightHandedTrefoilPDCode.mirror.cornerD 0 = F 1) ∧
    (rightHandedTrefoilPDCode.mirror.cornerA 1 = F 2 ∧
      rightHandedTrefoilPDCode.mirror.cornerB 1 = F 3 ∧
      rightHandedTrefoilPDCode.mirror.cornerC 1 = F 4 ∧
      rightHandedTrefoilPDCode.mirror.cornerD 1 = F 1) ∧
    (rightHandedTrefoilPDCode.mirror.cornerA 2 = F 4 ∧
      rightHandedTrefoilPDCode.mirror.cornerB 2 = F 3 ∧
      rightHandedTrefoilPDCode.mirror.cornerC 2 = F 0 ∧
      rightHandedTrefoilPDCode.mirror.cornerD 2 = F 1) := by
  have h := rightHandedTrefoilPDCode_corners
  simp only [OrientedPDCode.cornerA_def, OrientedPDCode.cornerB_def, OrientedPDCode.cornerC_def,
    OrientedPDCode.cornerD_def, OrientedPDCode.cornerFace_mirror, Equiv.trans_apply] at h ⊢
  simp [h]

/-- `rightHandedTrefoilPDCode` is a planar knot diagram. -/
theorem isPlanarKnot_rightHandedTrefoilPDCode : rightHandedTrefoilPDCode.IsPlanarKnot :=
  OrientedPDCode.isPlanarKnot_iff.mpr
    ⟨isPlanar_rightHandedTrefoilPDCode, rightHandedTrefoilPDCode_componentCount⟩

/-- The oriented crossing-free unknot diagram is a planar knot diagram. -/
theorem isPlanarKnot_unknot (o : Bool) : (OrientedPDCode.unknot o).IsPlanarKnot := by
  refine OrientedPDCode.isPlanarKnot_iff.mpr ⟨PDCode.isPlanar_of_zero _, ?_⟩
  rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add,
    ← OrientedPDCode.card_crossinglessComponents, OrientedPDCode.crossinglessComponents_unknot]
  rfl

/-- The positive kink diagram is a planar knot diagram. -/
theorem isPlanarKnot_positiveKink : OrientedPDCode.positiveKink.IsPlanarKnot :=
  OrientedPDCode.reidemeisterEquiv_positiveKink_unknot.isPlanarKnot_iff.mpr
    (isPlanarKnot_unknot true)

/-- Non-vacuity / negative witness: the empty diagram has `0` components and is not a planar
knot. -/
theorem not_isPlanarKnot_empty : ¬ OrientedPDCode.empty.IsPlanarKnot := by
  intro h
  have h1 : OrientedPDCode.empty.componentCount = 1 := (OrientedPDCode.isPlanarKnot_iff.mp h).2
  have hc : OrientedPDCode.empty.componentCount = 0 := by
    rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add,
      ← OrientedPDCode.card_crossinglessComponents, OrientedPDCode.crossinglessComponents_empty]
    rfl
  omega

private def positiveKinkHalfEquiv : Fin 4 ≃ Fin (4 * 1) :=
  (Equiv.uniqueProd (Fin 4) (Fin 1)).symm.trans (PDCode.crossingSlotEquiv 1)

private theorem facePerm_positiveKink_eq :
    OrientedPDCode.positiveKink.toPDCode.facePerm =
      positiveKinkHalfEquiv.permCongr (Equiv.swap 1 3) := by
  refine Perm.ext fun x ↦ ?_
  obtain ⟨s, rfl⟩ := positiveKinkHalfEquiv.surjective x
  have he (t : Fin 4) : positiveKinkHalfEquiv t = PDCode.crossingSlotEquiv 1 (0, t) := rfl
  have hr : PDCode.kink.crossingRotation (PDCode.crossingSlotEquiv 1 (0, s)) =
      PDCode.crossingSlotEquiv 1 (0, s + 1) := by
    simpa [PDCode.kink_crossing] using PDCode.kink.crossingRotation_crossing 0 s
  rw [OrientedPDCode.toPDCode_positiveKink, PDCode.facePerm_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, he, he, hr, PDCode.kink_edgePair_apply, PDCode.slotSmoothing_true]
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
  all_goals exact congrArg (PDCode.crossingSlotEquiv 1) (by decide)

/-- Explicit `Fin 3` face bijection for `OrientedPDCode.positiveKink`. -/
noncomputable def positiveKinkFaceEquiv : Fin 3 ≃ OrientedPDCode.positiveKink.toPDCode.Face :=
  PDCode.faceEquivOfPerm OrientedPDCode.positiveKink.toPDCode positiveKinkHalfEquiv
    (Equiv.swap 1 3) facePerm_positiveKink_eq
    (![0, 1, 2]) (![0, 1, 2, 1]) (by decide) (fun k ↦ by fin_cases k <;> rfl)
    (fun s ↦ by fin_cases s <;> first | exact SameCycle.refl _ _ | exact ⟨1, by decide⟩)

/-- Exact `Fin 3` corner-face table of `OrientedPDCode.positiveKink`:
`(a, b, c, d) = (F 1, F 2, F 1, F 0)`. -/
theorem positiveKink_corners_table :
    let F := positiveKinkFaceEquiv
    OrientedPDCode.positiveKink.cornerA 0 = F 1 ∧
    OrientedPDCode.positiveKink.cornerB 0 = F 2 ∧
    OrientedPDCode.positiveKink.cornerC 0 = F 1 ∧
    OrientedPDCode.positiveKink.cornerD 0 = F 0 := by
  intro F
  have hslot (k : Fin 4) : OrientedPDCode.positiveKink.cornerSlot 0 k = 1 + k := by
    rw [OrientedPDCode.cornerSlot_def, OrientedPDCode.overOutgoingSlot_def,
      OrientedPDCode.crossingSign_positiveKink]
    have h1 : PDCode.crossingSlotEquiv 1 (0, 1) = 1 := by
      apply Fin.ext; exact PDCode.crossingSlotEquiv_apply_val 0 1
    simp [PDCode.crossing_apply, OrientedPDCode.toPDCode_positiveKink,
      OrientedPDCode.orientation_positiveKink, h1]
  have hstep1 : PDCode.kink.facePerm (PDCode.crossingSlotEquiv 1 (0, 1)) =
      PDCode.crossingSlotEquiv 1 (0, 3) := by
    have h := congrArg (fun σ ↦ σ (positiveKinkHalfEquiv 1)) facePerm_positiveKink_eq
    simpa [positiveKinkHalfEquiv, OrientedPDCode.toPDCode_positiveKink,
      Equiv.permCongr_apply] using h
  have hF (k : Fin 3) :
      F k = OrientedPDCode.positiveKink.toPDCode.face
        (OrientedPDCode.positiveKink.crossing 0 (![0, 1, 2] k)) := by
    simp [F, positiveKinkFaceEquiv, positiveKinkHalfEquiv, OrientedPDCode.toPDCode_positiveKink]
  simp only [OrientedPDCode.cornerA_def, OrientedPDCode.cornerB_def, OrientedPDCode.cornerC_def,
    OrientedPDCode.cornerD_def, OrientedPDCode.cornerFace_def, hslot, Fin.reduceAdd]
  refine ⟨(hF 1).symm, (hF 2).symm, ?_, (hF 0).symm⟩
  rw [hF 1, OrientedPDCode.toPDCode_positiveKink, PDCode.kink_crossing, PDCode.kink_crossing]
  change PDCode.kink.face (PDCode.crossingSlotEquiv 1 (0, 3)) =
    PDCode.kink.face (PDCode.crossingSlotEquiv 1 (0, 1))
  rw [← hstep1, PDCode.face_facePerm]

/-- Sharpness witness: on `OrientedPDCode.positiveKink`, `cornerA 0 = cornerC 0` (nugatory) with
`cornerB 0 ≠ cornerD 0`, contrasting with `rightHandedTrefoilPDCode_opposite_corners_ne`. -/
theorem positiveKink_corners :
    OrientedPDCode.positiveKink.cornerA 0 = OrientedPDCode.positiveKink.cornerC 0 ∧
    OrientedPDCode.positiveKink.cornerB 0 ≠ OrientedPDCode.positiveKink.cornerD 0 := by
  obtain ⟨ha, hb, hc, hd⟩ := positiveKink_corners_table
  refine ⟨ha.trans hc.symm, ?_⟩
  rw [hb, hd]
  exact positiveKinkFaceEquiv.injective.ne (by decide)

/-- Sharpness witness: on the reduced diagram `rightHandedTrefoilPDCode`, opposite corners are
distinct at every crossing. -/
theorem rightHandedTrefoilPDCode_opposite_corners_ne (i : Fin 3) :
    rightHandedTrefoilPDCode.cornerA i ≠ rightHandedTrefoilPDCode.cornerC i ∧
    rightHandedTrefoilPDCode.cornerB i ≠ rightHandedTrefoilPDCode.cornerD i :=
  not_or.mp ((rightHandedTrefoilPDCode.isNugatoryCrossing_iff_corners i).not.mp
    (PDCode.isReduced_iff.mp PDCode.isReduced_rightHandedTrefoilPDCode i))

end Witnesses

end TauCeti
