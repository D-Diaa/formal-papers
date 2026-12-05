/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChordDiagram.Basic

import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Flag Algebra, One-Cycle Signed Chord Diagrams, and Duality

Three-involution flag model for signed chord diagrams, computable boundary-cycle tracing,
one-cycle diagrams, chord-diagram duality and its invariants, and finite involution self-dual
counting.

## Main declarations

- **Flag model**: `TauCeti.flagVertexFlip`, `TauCeti.flagArcFlip`,
  `TauCeti.SignedChordDiagram.flagChordFlip`, `TauCeti.SignedChordDiagram.stepPerm`,
  `TauCeti.SignedChordDiagram.arrivalPoint`,
  `TauCeti.SignedChordDiagram.flagChordFlip_comm_flagVertexFlip`,
  `TauCeti.orbitCount_flagVertexFlip_mul_flagArcFlip`,
  `TauCeti.SignedChordDiagram.isOrientable_iff_bipartite`, `TauCeti.flagEquivDihedral`.
- **One-cycle diagrams & tracing**: `TauCeti.SignedChordDiagram.IsOneCycle`,
  `TauCeti.SignedChordDiagram.boundaryCycleCount`,
  `TauCeti.SignedChordDiagram.even_orbitCount_stepPerm`,
  `TauCeti.SignedChordDiagram.two_mul_boundaryCycleCount`,
  `TauCeti.SignedChordDiagram.isOneCycle_iff_boundaryCycleCount`,
  `TauCeti.SignedChordDiagram.eulerChar_bouquet_iff_isOneCycle`,
  `TauCeti.SignedChordDiagram.traceArrivals`, `TauCeti.SignedChordDiagram.visitSequence`,
  `TauCeti.SignedChordDiagram.isOneCycle_iff_traceArrivals_length`,
  `TauCeti.SignedChordDiagram.isOneCycle_iff_visitSequence`,
  `TauCeti.SignedChordDiagram.isOneCycle_smul_iff`,
  `TauCeti.SignedChordDiagram.even_of_isOrientable_of_isOneCycle`.
- **Duality**: `TauCeti.SignedChordDiagram.dual`, `TauCeti.SignedChordDiagram.dualCanonical`,
  `TauCeti.SignedChordDiagram.dualCanonicalOrId`,
  `TauCeti.SignedChordDiagram.dualCanonicalOrId_def`,
  `TauCeti.SignedChordDiagram.dualCanonicalOrId_of_isOneCycle`,
  `TauCeti.SignedChordDiagram.isOneCycle_dual`, `TauCeti.SignedChordDiagram.dual_dual_equivalent`,
  `TauCeti.SignedChordDiagram.isOrientable_dual_iff`,
  `TauCeti.SignedChordDiagram.equivalent_dual_of_equivalent`,
  `TauCeti.SignedChordDiagram.dual_matches_visitSequence`.
- **Self-dual counting**: `TauCeti.card_add_card_fixedPoints_eq_two_mul_pair_image`,
  `TauCeti.card_fixedPoints_eq_two_mul_pair_image_sub`,
  `TauCeti.SignedChordDiagram.selfDual_count_eq`.
-/

public section

namespace TauCeti

/-! ### Three-involution flag model -/

/-- The vertex-side flag involution `L(p, ε) = (p, !ε)` on `Fin (2 * k) × Bool`. -/
def flagVertexFlip (k : ℕ) : PerfectMatching (Fin (2 * k) × Bool) :=
  PerfectMatching.ofInvolutive (f := fun x ↦ (x.1, !x.2))
    (fun ⟨_, _⟩ ↦ by simp) (fun ⟨_, b⟩ h ↦ by cases b <;> simp at h)

@[simp, grind =] theorem flagVertexFlip_apply (k : ℕ) (p : Fin (2 * k)) (ε : Bool) :
    (flagVertexFlip k).val (p, ε) = (p, !ε) :=
  PerfectMatching.ofInvolutive_apply _ _ (p, ε)

private def flagArcFlipFun (k : ℕ) (x : Fin (2 * k) × Bool) : Fin (2 * k) × Bool :=
  (if x.2 then finRotate (2 * k) x.1 else (finRotate (2 * k)).symm x.1, !x.2)

/-- The boundary-arc flag involution `R(p, ε) = (p ± 1, !ε)` on `Fin (2 * k) × Bool`, advancing
cyclically along the boundary circle when `ε = true` and reversing when `ε = false`. -/
def flagArcFlip (k : ℕ) : PerfectMatching (Fin (2 * k) × Bool) :=
  PerfectMatching.ofInvolutive (f := flagArcFlipFun k)
    (fun ⟨_, b⟩ ↦ by cases b <;> simp only [flagArcFlipFun, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, Equiv.apply_symm_apply, Equiv.symm_apply_apply])
    (fun ⟨_, b⟩ ↦ by cases b <;> simp [flagArcFlipFun])

@[simp, grind =] theorem flagArcFlip_apply (k : ℕ) (p : Fin (2 * k)) (ε : Bool) :
    (flagArcFlip k).val (p, ε) =
      (if ε then finRotate (2 * k) p else (finRotate (2 * k)).symm p, !ε) :=
  PerfectMatching.ofInvolutive_apply _ _ (p, ε)

namespace SignedChordDiagram
variable {k : ℕ}
private def flagChordFlipFun (D : SignedChordDiagram k) (x : Fin (2 * k) × Bool) :
    Fin (2 * k) × Bool :=
  (D.matching.val x.1, if D.sign x.1 then !x.2 else x.2)

/-- The chord-traversal flag involution `F_D(p, ε) = (π(p), σ(p) · (-ε))` crossing each chord
of `D` with a side flip on untwisted chords (`sign = true`) and preserving side on twisted chords
(`sign = false`). -/
def flagChordFlip (D : SignedChordDiagram k) : PerfectMatching (Fin (2 * k) × Bool) :=
  PerfectMatching.ofInvolutive (f := flagChordFlipFun D)
    (fun ⟨p, ε⟩ ↦ by
      simp only [flagChordFlipFun, D.matching.apply_apply, D.sign_matching]
      cases D.sign p <;> cases ε <;> rfl)
    (fun x h ↦ D.matching.apply_ne x.1 (congrArg Prod.fst h))

@[simp, grind =] theorem flagChordFlip_apply (D : SignedChordDiagram k) (p : Fin (2 * k))
    (ε : Bool) :
    D.flagChordFlip.val (p, ε) = (D.matching.val p, if D.sign p then !ε else ε) :=
  PerfectMatching.ofInvolutive_apply _ _ (p, ε)

/-- The boundary-point reached by following the circle arc from flag `st`. -/
def arrivalPoint (k : ℕ) (st : Fin (2 * k) × Bool) : Fin (2 * k) :=
  ((flagArcFlip k).val st).1

theorem arrivalPoint_def (k : ℕ) (st : Fin (2 * k) × Bool) :
    arrivalPoint k st = ((flagArcFlip k).val st).1 := by rfl

@[simp, grind =] theorem arrivalPoint_apply (k : ℕ) (p : Fin (2 * k)) (ε : Bool) :
    arrivalPoint k (p, ε) = if ε then finRotate (2 * k) p else (finRotate (2 * k)).symm p := by
  rw [arrivalPoint_def, flagArcFlip_apply]

/-- The one-step boundary traversal permutation `T_D = F_D * R` on flags `Fin (2 * k) × Bool`. -/
def stepPerm (D : SignedChordDiagram k) : Equiv.Perm (Fin (2 * k) × Bool) :=
  D.flagChordFlip.val * (flagArcFlip k).val

theorem stepPerm_def (D : SignedChordDiagram k) :
    D.stepPerm = D.flagChordFlip.val * (flagArcFlip k).val := by rfl

@[simp, grind =] theorem stepPerm_apply (D : SignedChordDiagram k) (p : Fin (2 * k)) (ε : Bool) :
    D.stepPerm (p, ε) =
      let q := arrivalPoint k (p, ε)
      (D.matching.val q, if D.sign q then ε else !ε) := by
  change D.flagChordFlip.val ((flagArcFlip k).val (p, ε)) = _
  simp only [flagArcFlip_apply, flagChordFlip_apply, arrivalPoint_apply, Bool.not_not]

/-- The chord involution `F_D` commutes with the vertex-side flip `L`. -/
theorem flagChordFlip_comm_flagVertexFlip (D : SignedChordDiagram k) :
    D.flagChordFlip.val * (flagVertexFlip k).val =
      (flagVertexFlip k).val * D.flagChordFlip.val := by
  ext ⟨p, ε⟩ <;> simp only [Equiv.Perm.mul_apply, flagVertexFlip_apply, flagChordFlip_apply]
  cases D.sign p <;> cases ε <;> rfl

end SignedChordDiagram

private theorem flagVertexFlip_mul_flagArcFlip_apply (k : ℕ) (p : Fin (2 * k)) (ε : Bool) :
    ((flagVertexFlip k).val * (flagArcFlip k).val) (p, ε) =
      (if ε then finRotate (2 * k) p else (finRotate (2 * k)).symm p, ε) := by
  simp only [Equiv.Perm.mul_apply, flagArcFlip_apply, flagVertexFlip_apply, Bool.not_not]

private theorem flagVertexFlip_mul_flagArcFlip_zpow (k : ℕ) (n : ℤ) (p : Fin (2 * k)) (ε : Bool) :
    (((flagVertexFlip k).val * (flagArcFlip k).val) ^ n) (p, ε) =
      ((if ε then (finRotate (2 * k)) ^ n else (finRotate (2 * k)) ^ (-n)) p, ε) := by
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ m ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, flagVertexFlip_mul_flagArcFlip_apply, ih]
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_add, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    · simp only [↓reduceIte, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  | pred m ih =>
    have hinv (q : Fin (2 * k)) :
        ((flagVertexFlip k).val * (flagArcFlip k).val)⁻¹ (q, ε) =
          (if ε then (finRotate (2 * k)).symm q else finRotate (2 * k) q, ε) := by
      apply ((flagVertexFlip k).val * (flagArcFlip k).val).injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, flagVertexFlip_mul_flagArcFlip_apply]
      cases ε
      · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply]
      · simp only [↓reduceIte, Equiv.apply_symm_apply]
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_add, neg_neg, zpow_add, zpow_one,
        Equiv.Perm.mul_apply]
    · simp only [↓reduceIte, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- For `0 < k`, the product `L * R` of vertex-side and boundary-arc flips has exactly two orbits,
corresponding to the two orientations of the boundary circle. -/
theorem orbitCount_flagVertexFlip_mul_flagArcFlip {k : ℕ} (hk : 0 < k) :
    orbitCount ((flagVertexFlip k).val * (flagArcFlip k).val) = 2 := by
  set σ := (flagVertexFlip k).val * (flagArcFlip k).val
  have hrot : ∀ p q : Fin (2 * k), (finRotate (2 * k)).SameCycle p q :=
    orbitCount_le_one_iff.mp (by rw [orbitCount_finRotate, ite_eq_right (by omega)])
  have hsc : ∀ x y : Fin (2 * k) × Bool, σ.SameCycle x y ↔ x.2 = y.2 := fun ⟨p, ε⟩ ⟨q, δ⟩ ↦
    ⟨fun ⟨n, hn⟩ ↦ by rw [flagVertexFlip_mul_flagArcFlip_zpow] at hn; exact (Prod.mk.inj hn).2,
     fun h ↦ by
      subst h; obtain ⟨n, rfl⟩ := hrot p q
      cases ε
      · exact ⟨-n, by rw [flagVertexFlip_mul_flagArcFlip_zpow]; simp⟩
      · exact ⟨n, by rw [flagVertexFlip_mul_flagArcFlip_zpow]; simp⟩⟩
  have heq : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ Bool :=
    Equiv.ofBijective (Quotient.lift Prod.snd fun _ _ h ↦ (hsc _ _).mp h)
      ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun x y h ↦ Quotient.sound ((hsc x y).mpr h)) hab,
       fun b ↦ ⟨Quotient.mk _ (⟨0, by omega⟩, b), rfl⟩⟩
  rw [orbitCount_def, Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- A signed chord diagram is orientable iff its flag set `Fin (2 * k) × Bool` admits a
2-coloring flipped by all three involutions `L`, `R`, and `F_D`. -/
theorem SignedChordDiagram.isOrientable_iff_bipartite {k : ℕ} (D : SignedChordDiagram k) :
    D.IsOrientable ↔ ∃ c : Fin (2 * k) × Bool → Bool,
      (∀ x, c ((flagVertexFlip k).val x) = !c x) ∧
      (∀ x, c ((flagArcFlip k).val x) = !c x) ∧
      (∀ x, c (D.flagChordFlip.val x) = !c x) := by
  constructor
  · intro hD; rw [isOrientable_iff] at hD
    exact ⟨Prod.snd, fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp, fun ⟨p, _⟩ ↦ by simp [hD p]⟩
  · rintro ⟨c, hL, hR, hF⟩; rw [isOrientable_iff]; intro p
    have hstep (q : Fin (2 * k)) (ε : Bool) : c (finRotate (2 * k) q, ε) = c (q, ε) := by
      have h1 := hL (finRotate (2 * k) q, !ε); have h2 := hR (q, true); have h3 := hL (q, true)
      cases ε <;> simp only [flagVertexFlip_apply, flagArcFlip_apply, ↓reduceIte, Bool.not_true,
        Bool.not_false] at h1 h2 h3
      · rw [h2, h3]
      · rw [h1, h2, Bool.not_not]
    have hconst (q : Fin (2 * k)) (ε : Bool) : c (q, ε) = c (p, ε) := by
      have hne : 2 * k ≠ 0 := by have := p.isLt; omega
      obtain ⟨n, rfl⟩ :=
        orbitCount_le_one_iff.mp (by rw [orbitCount_finRotate, ite_eq_right hne]) p q
      induction n using Int.induction_on generalizing p with
      | zero => simp
      | succ m ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact (ih _).trans (hstep p ε)
      | pred m ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        exact (ih _).trans (by simpa only [Equiv.apply_symm_apply] using
          (hstep ((finRotate (2 * k)).symm p) ε).symm)
    have hf := hF (p, true); simp only [flagChordFlip_apply, Bool.not_true] at hf
    cases hs : D.sign p
    · rw [hs] at hf; simp only [Bool.false_eq_true, ↓reduceIte] at hf
      rw [hconst (D.matching.val p) true] at hf; exact absurd hf (Bool.not_ne_self _).symm
    · rfl

private theorem revPerm_finRotate_apply (n : ℕ) (p : Fin n) :
    Fin.revPerm (finRotate n p) = (finRotate n).symm (Fin.revPerm p) := by
  cases n with
  | zero => exact p.elim0
  | succ m =>
    ext; change (Fin.rev (finRotate (m + 1) p) : ℕ) = ((finRotate (m + 1)).symm (Fin.rev p) : ℕ)
    rw [finRotate_apply, finRotate_symm_apply]
    have hneg : (-1 : Fin (m + 1)).1 = m := by
      cases m with | zero => simp | succ r => rw [Fin.val_neg]; simp
    rw [show (Fin.rev (p + 1) : ℕ) = m - (p.1 + 1) % (m + 1) by simp [Fin.val_rev, Fin.val_add],
      show (Fin.rev p - 1 : Fin (m + 1)).1 = (m - p.1 + m) % (m + 1) by
        rw [sub_eq_add_neg, Fin.val_add, Fin.val_rev, hneg]; congr 1; omega]
    have hlt := p.isLt
    by_cases hp : p.1 = m
    · simp [hp]
    · rw [Nat.mod_eq_of_lt (a := p.1 + 1) (by omega),
        show m - p.1 + m = (m + 1) + (m - (p.1 + 1)) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]

private theorem revPerm_finRotate_symm_apply (n : ℕ) (p : Fin n) :
    Fin.revPerm ((finRotate n).symm p) = finRotate n (Fin.revPerm p) := by
  have h := congrArg (finRotate n) (revPerm_finRotate_apply n ((finRotate n).symm p))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h; exact h.symm

/-- The flag-space bijection induced by a dihedral symmetry `g : DihedralGroup (2 * k)`:
rotations preserve the direction flag `ε` and reflections flip it. -/
def flagEquivDihedral {k : ℕ} (g : DihedralGroup (2 * k)) :
    (Fin (2 * k) × Bool) ≃ (Fin (2 * k) × Bool) :=
  match g with
  | .r i => ((finRotate (2 * k)) ^ i.val).prodCongr (Equiv.refl Bool)
  | .sr i => (Fin.revPerm * (finRotate (2 * k)) ^ i.val).prodCongr
      ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

@[simp, grind =] theorem flagEquivDihedral_r_apply {k : ℕ} (i : ZMod (2 * k)) (p : Fin (2 * k))
    (ε : Bool) :
    flagEquivDihedral (DihedralGroup.r i) (p, ε) = (((finRotate (2 * k)) ^ i.val) p, ε) := by rfl

@[simp, grind =] theorem flagEquivDihedral_sr_apply {k : ℕ} (i : ZMod (2 * k)) (p : Fin (2 * k))
    (ε : Bool) :
    flagEquivDihedral (DihedralGroup.sr i) (p, ε) =
      (Fin.revPerm (((finRotate (2 * k)) ^ i.val) p), !ε) := by rfl

theorem flagEquivDihedral_fst {k : ℕ} (g : DihedralGroup (2 * k)) (x : Fin (2 * k) × Bool) :
    (flagEquivDihedral g x).1 = dihedralPerm (2 * k) g x.1 := by
  rcases x with ⟨p, ε⟩; cases g <;> simp [dihedralPerm_r, dihedralPerm_sr]

/-- Dihedral flag symmetries commute with `flagVertexFlip`. -/
theorem flagEquivDihedral_flagVertexFlip {k : ℕ} (g : DihedralGroup (2 * k))
    (x : Fin (2 * k) × Bool) :
    flagEquivDihedral g ((flagVertexFlip k).val x) =
      (flagVertexFlip k).val (flagEquivDihedral g x) := by
  rcases x with ⟨p, ε⟩; cases g <;> simp

/-- Dihedral flag symmetries commute with `flagArcFlip`. -/
theorem flagEquivDihedral_flagArcFlip {k : ℕ} (g : DihedralGroup (2 * k))
    (x : Fin (2 * k) × Bool) :
    flagEquivDihedral g ((flagArcFlip k).val x) = (flagArcFlip k).val (flagEquivDihedral g x) := by
  rcases x with ⟨p, ε⟩
  have hcomm (m : ℕ) (q : Fin (2 * k)) :
      ((finRotate (2 * k)) ^ m) (finRotate (2 * k) q) =
        finRotate (2 * k) (((finRotate (2 * k)) ^ m) q) := by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  have hcomm_symm (m : ℕ) (q : Fin (2 * k)) :
      ((finRotate (2 * k)) ^ m) ((finRotate (2 * k)).symm q) =
        (finRotate (2 * k)).symm (((finRotate (2 * k)) ^ m) q) :=
    (finRotate (2 * k)).injective <| by
      rw [← hcomm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  cases g with
  | r i =>
    cases ε
    · simp only [flagArcFlip_apply, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        flagEquivDihedral_r_apply, hcomm_symm]
    · simp only [flagArcFlip_apply, ↓reduceIte, Bool.not_true, flagEquivDihedral_r_apply, hcomm]
  | sr i =>
    cases ε
    · simp only [flagArcFlip_apply, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        flagEquivDihedral_sr_apply, Bool.not_true, hcomm_symm, revPerm_finRotate_symm_apply]
    · simp only [flagArcFlip_apply, ↓reduceIte, Bool.not_true, flagEquivDihedral_sr_apply,
        Bool.false_eq_true, Bool.not_false, hcomm, revPerm_finRotate_apply]

/-- Dihedral flag symmetries intertwine `D.flagChordFlip` with `(g • D).flagChordFlip`. -/
theorem flagEquivDihedral_flagChordFlip {k : ℕ} (g : DihedralGroup (2 * k))
    (D : SignedChordDiagram k) (x : Fin (2 * k) × Bool) :
    flagEquivDihedral g (D.flagChordFlip.val x) =
      (g • D).flagChordFlip.val (flagEquivDihedral g x) := by
  rcases x with ⟨p, ε⟩
  have hm : dihedralPerm (2 * k) g (D.matching.val p) =
      (g • D).matching.val (dihedralPerm (2 * k) g p) := by
    rw [SignedChordDiagram.dihedral_smul_def, SignedChordDiagram.perm_smul_matching_val,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hs : (g • D).sign (dihedralPerm (2 * k) g p) = D.sign p := by
    rw [SignedChordDiagram.dihedral_smul_def, SignedChordDiagram.perm_smul_sign,
      Equiv.symm_apply_apply]
  cases g with
  | r i =>
    simp only [flagEquivDihedral_r_apply, SignedChordDiagram.flagChordFlip_apply,
      ← dihedralPerm_r] at hm hs ⊢; rw [hm, hs]
  | sr i =>
    rw [dihedralPerm_sr, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hm
    rw [dihedralPerm_sr, Equiv.Perm.mul_apply] at hs
    simp only [flagEquivDihedral_sr_apply, SignedChordDiagram.flagChordFlip_apply, hm, hs]
    cases D.sign p <;> cases ε <;> rfl

/-- Dihedral flag symmetries conjugate `D.stepPerm` to `(g • D).stepPerm`. -/
theorem flagEquivDihedral_permCongr_stepPerm {k : ℕ} (g : DihedralGroup (2 * k))
    (D : SignedChordDiagram k) :
    (flagEquivDihedral g).permCongr D.stepPerm = (g • D).stepPerm := by
  refine Equiv.ext fun x ↦ ?_; obtain ⟨y, rfl⟩ := (flagEquivDihedral g).surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, SignedChordDiagram.stepPerm_def,
    SignedChordDiagram.stepPerm_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    flagEquivDihedral_flagChordFlip, flagEquivDihedral_flagArcFlip]

/-! ### One-cycle signed chord diagrams and computable cycle tracing -/

namespace SignedChordDiagram
variable {k : ℕ}
/-- A signed chord diagram `D` is **one-cycle** when its boundary traversal has a single undirected
component, i.e., `k = 0` or `orbitCount D.stepPerm = 2`. -/
def IsOneCycle (D : SignedChordDiagram k) : Prop := k = 0 ∨ orbitCount D.stepPerm = 2

theorem isOneCycle_iff (D : SignedChordDiagram k) :
    D.IsOneCycle ↔ k = 0 ∨ orbitCount D.stepPerm = 2 := Iff.rfl

theorem isOneCycle_iff_orbitCount {D : SignedChordDiagram k} (hk : 0 < k) :
    D.IsOneCycle ↔ orbitCount D.stepPerm = 2 := by rw [isOneCycle_iff]; omega

private def traceLoop (D : SignedChordDiagram k) (start cur : Fin (2 * k) × Bool) :
    ℕ → List (Fin (2 * k))
  | 0 => []
  | fuel + 1 =>
    let q := arrivalPoint k cur
    let nxt := D.stepPerm cur
    if nxt = start then [q] else q :: traceLoop D start nxt fuel

/-- Computable boundary-cycle tracer: starting from `(0, true)` when `0 < k`, records
the arrival points along the cycle of `D.stepPerm` until returning to `(0, true)`. -/
def traceArrivals (D : SignedChordDiagram k) : List (Fin (2 * k)) :=
  if hk : 0 < k then traceLoop D (⟨0, by omega⟩, true) (⟨0, by omega⟩, true) (4 * k) else []

/-- The sequence of chord labels visited along `D.traceArrivals`. -/
def visitSequence (D : SignedChordDiagram k) : List (Fin k) := D.traceArrivals.map D.rgsCode.1

theorem visitSequence_def (D : SignedChordDiagram k) :
    D.visitSequence = D.traceArrivals.map D.rgsCode.1 := by rfl

private theorem traceLoop_length_le (D : SignedChordDiagram k) (start cur : Fin (2 * k) × Bool)
    (fuel : ℕ) : (traceLoop D start cur fuel).length ≤ fuel := by
  induction fuel generalizing cur with
  | zero => simp [traceLoop]
  | succ n ih =>
    simp only [traceLoop]; split_ifs
    · simp
    · simp only [List.length_cons]; have := ih (D.stepPerm cur); omega

/-- The traced arrival sequence has length at most `4 * k`. -/
theorem traceArrivals_length_le (D : SignedChordDiagram k) : D.traceArrivals.length ≤ 4 * k := by
  unfold traceArrivals; split_ifs with hk
  · exact traceLoop_length_le D _ _ (4 * k)
  · simp

private theorem traceLoop_eq_of_first_return (D : SignedChordDiagram k)
    (start : Fin (2 * k) × Bool) {m : ℕ} (hret : (D.stepPerm ^ m) start = start)
    (hmin : ∀ i, 0 < i → i < m → (D.stepPerm ^ i) start ≠ start) :
    ∀ (j fuel : ℕ), j < m → m - j ≤ fuel →
      traceLoop D start ((D.stepPerm ^ j) start) fuel =
        (List.range (m - j)).map fun t ↦ arrivalPoint k ((D.stepPerm ^ (j + t)) start) := by
  intro j fuel hj hfuel; obtain ⟨r, hr⟩ : ∃ r, m - j = r + 1 := ⟨m - j - 1, by omega⟩
  induction r generalizing j fuel with
  | zero =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hnxt : D.stepPerm ((D.stepPerm ^ j) start) = start := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show j + 1 = m by omega, hret]
    rw [hr, traceLoop, ite_eq_left hnxt, List.range_one, List.map_singleton, Nat.add_zero]
  | succ r ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hne : D.stepPerm ((D.stepPerm ^ j) start) ≠ start := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hmin (j + 1) (by omega) (by omega)
    rw [traceLoop, ite_eq_right hne, show D.stepPerm ((D.stepPerm ^ j) start) =
        (D.stepPerm ^ (j + 1)) start by rw [← Equiv.Perm.mul_apply, ← pow_succ'],
      ih (j + 1) f (by omega) (by omega) (by omega), show m - (j + 1) = r + 1 by omega, hr]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.cons.injEq, true_and]
    exact List.map_congr_left fun t _ ↦ by
      simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 t]

private theorem fin_pow_injective {α : Type*} {σ : Equiv.Perm α} {x : α} {m : ℕ}
    (hmin : ∀ i, 0 < i → i < m → (σ ^ i) x ≠ x) :
    Function.Injective (fun i : Fin m ↦ (σ ^ i.1) x) := by
  intro a b hab; dsimp only at hab; ext; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hmin (b.1 - a.1) (by omega) (by omega) ((σ ^ a.1).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, hab])
  · exact hmin (a.1 - b.1) (by omega) (by omega) ((σ ^ b.1).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, hab])

private theorem exists_cyclePeriod {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card α ∧ (σ ^ m) x = x ∧
      ∀ i, 0 < i → i < m → (σ ^ i) x ≠ x := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (σ ^ n) x = x :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  set m := Nat.find hex; have hm := Nat.find_spec hex
  have hmin : ∀ i, 0 < i → i < m → (σ ^ i) x ≠ x := fun i hi him h ↦ Nat.find_min hex him ⟨hi, h⟩
  exact ⟨m, hm.1, by simpa using Fintype.card_le_of_injective _ (fin_pow_injective hmin),
    hm.2, hmin⟩

private theorem sameCycle_iff_exists_fin_pow {α : Type*} {σ : Equiv.Perm α} {x : α} {m : ℕ}
    (hm : 0 < m) (hret : (σ ^ m) x = x) (y : α) :
    σ.SameCycle x y ↔ ∃ i : Fin m, (σ ^ i.1) x = y := by
  have hpow (q : ℕ) : ((σ ^ m) ^ q) x = x := by
    induction q with | zero => simp | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hret]
  have hmod (n : ℕ) : (σ ^ n) x = (σ ^ (n % m)) x := by
    conv_lhs => rw [← Nat.div_add_mod n m, add_comm, pow_add, pow_mul, Equiv.Perm.mul_apply, hpow]
  have hneg (n : ℕ) : (σ ^ (-(n : ℤ))) x = (σ ^ ((m - n % m) % m)) x := by
    apply (σ ^ (n : ℤ)).injective
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply,
      zpow_natCast, ← Equiv.Perm.mul_apply, ← pow_add, hmod]
    have hdiv : (n + (m - n % m) % m) % m = 0 := by
      have hlt := Nat.mod_lt n hm; rw [Nat.add_mod, Nat.mod_mod]
      by_cases h0 : n % m = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (a := m - n % m) (by omega),
          show n % m + (m - n % m) = m by omega, Nat.mod_self]
    rw [hdiv, pow_zero, Equiv.Perm.one_apply]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i.1, by rw [zpow_natCast, hi]⟩⟩
  subst hz; cases z with
  | ofNat n => exact ⟨⟨n % m, Nat.mod_lt n hm⟩, (hmod n).symm⟩
  | negSucc n =>
    exact ⟨⟨(m - (n + 1) % m) % m, Nat.mod_lt _ hm⟩,
      by rw [Int.negSucc_eq, ← Nat.cast_succ, hneg (n + 1)]⟩

private theorem card_sameCycle_eq_period {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x : α} {m : ℕ} (hm : 0 < m) (hret : (σ ^ m) x = x)
    (hmin : ∀ i, 0 < i → i < m → (σ ^ i) x ≠ x) :
    (Finset.univ.filter fun y ↦ σ.SameCycle x y).card = m := by
  have hset : (Finset.univ.filter fun y ↦ σ.SameCycle x y) =
      Finset.univ.image (fun i : Fin m ↦ (σ ^ i.1) x) := by
    ext y; simp [sameCycle_iff_exists_fin_pow hm hret y]
  rw [hset, Finset.card_image_of_injective _ (fin_pow_injective hmin),
    Finset.card_univ, Fintype.card_fin]

/-- `flagArcFlip k` preserves `D.stepPerm`-cycles. -/
theorem sameCycle_arcFlip_iff (D : SignedChordDiagram k) (x y : Fin (2 * k) × Bool) :
    D.stepPerm.SameCycle ((flagArcFlip k).val x) ((flagArcFlip k).val y) ↔
      D.stepPerm.SameCycle x y := by
  rw [stepPerm_def]
  exact D.flagChordFlip.prop.involutive.sameCycle_apply_apply_iff (flagArcFlip k).prop.involutive

private theorem cycle_disjoint_rev_and_le (D : SignedChordDiagram k) (x : Fin (2 * k) × Bool) :
    Disjoint (Finset.univ.filter fun y ↦ D.stepPerm.SameCycle x y)
      (Finset.univ.filter fun y ↦ D.stepPerm.SameCycle ((flagArcFlip k).val x) y) ∧
    (Finset.univ.filter fun y ↦ D.stepPerm.SameCycle ((flagArcFlip k).val x) y).card =
      (Finset.univ.filter fun y ↦ D.stepPerm.SameCycle x y).card := by
  classical
  refine ⟨Finset.disjoint_left.mpr fun y hy1 hy2 ↦
    D.flagChordFlip.prop.not_sameCycle_self_apply (flagArcFlip k).prop x
      ((Finset.mem_filter.mp hy1).2.trans (Finset.mem_filter.mp hy2).2.symm),
    Finset.card_bij (fun y _ ↦ (flagArcFlip k).val y)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (sameCycle_arcFlip_iff D x ((flagArcFlip k).val y)).mp <| by
          simpa only [(flagArcFlip k).apply_apply] using (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h ↦ (flagArcFlip k).val.injective h)
      (fun y hy ↦ ⟨(flagArcFlip k).val y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (sameCycle_arcFlip_iff D x y).mpr (Finset.mem_filter.mp hy).2⟩,
        (flagArcFlip k).apply_apply y⟩)⟩

private theorem oneCycle_orbit_cover {D : SignedChordDiagram k} (hk : 0 < k) (hD : D.IsOneCycle)
    (start : Fin (2 * k) × Bool) :
    ∀ y, D.stepPerm.SameCycle start y ∨ D.stepPerm.SameCycle ((flagArcFlip k).val start) y := by
  classical
  have hne : Quotient.mk (Equiv.Perm.SameCycle.setoid D.stepPerm) start ≠
      Quotient.mk (Equiv.Perm.SameCycle.setoid D.stepPerm) ((flagArcFlip k).val start) :=
    fun h ↦ D.flagChordFlip.prop.not_sameCycle_self_apply (flagArcFlip k).prop start
      (Quotient.exact h)
  have hpair : ({Quotient.mk (Equiv.Perm.SameCycle.setoid D.stepPerm) start,
      Quotient.mk (Equiv.Perm.SameCycle.setoid D.stepPerm) ((flagArcFlip k).val start)} :
      Finset (Quotient (Equiv.Perm.SameCycle.setoid D.stepPerm))) = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_pair hne, ← Nat.card_eq_fintype_card, ← orbitCount_def,
        (isOneCycle_iff_orbitCount hk).mp hD])
  intro y
  have hmem : Quotient.mk (Equiv.Perm.SameCycle.setoid D.stepPerm) y ∈
      ({Quotient.mk (Equiv.Perm.SameCycle.setoid D.stepPerm) start,
        Quotient.mk (Equiv.Perm.SameCycle.setoid D.stepPerm) ((flagArcFlip k).val start)} :
        Finset _) := hpair.symm ▸ Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton, Quotient.eq] at hmem
  exact hmem.imp Equiv.Perm.SameCycle.symm Equiv.Perm.SameCycle.symm

/-- For `0 < k`, a diagram is one-cycle iff the minimal return period of `start` under `D.stepPerm`
is `2 * k`. -/
theorem oneCycle_iff_period_eq {D : SignedChordDiagram k} (hk : 0 < k)
    (start : Fin (2 * k) × Bool) {m : ℕ} (hm0 : 0 < m)
    (hret : (D.stepPerm ^ m) start = start)
    (hmin : ∀ i, 0 < i → i < m → (D.stepPerm ^ i) start ≠ start) :
    D.IsOneCycle ↔ m = 2 * k := by
  classical
  have hcard_tot : Fintype.card (Fin (2 * k) × Bool) = 4 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  set S₁ := Finset.univ.filter fun y ↦ D.stepPerm.SameCycle start y
  set S₂ := Finset.univ.filter fun y ↦ D.stepPerm.SameCycle ((flagArcFlip k).val start) y
  obtain ⟨hdisj, hS₂⟩ := cycle_disjoint_rev_and_le D start
  have hunion_card : (S₁ ∪ S₂).card = 2 * m := by
    rw [Finset.card_union_of_disjoint hdisj, hS₂, card_sameCycle_eq_period hm0 hret hmin]; ring
  constructor
  · intro hD
    have huniv : S₁ ∪ S₂ = Finset.univ := by
      ext y; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact oneCycle_orbit_cover hk hD start y
    have h4 : 2 * m = 4 * k := by rw [← hunion_card, huniv, Finset.card_univ, hcard_tot]
    omega
  · intro hm2k
    have huniv : S₁ ∪ S₂ = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hunion_card, hm2k, hcard_tot]; ring)
    have hne : Quotient.mk (Equiv.Perm.SameCycle.setoid D.stepPerm) start ≠
        Quotient.mk (Equiv.Perm.SameCycle.setoid D.stepPerm) ((flagArcFlip k).val start) :=
      fun h ↦ D.flagChordFlip.prop.not_sameCycle_self_apply (flagArcFlip k).prop start
        (Quotient.exact h)
    have hq : (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid D.stepPerm))) =
        {Quotient.mk _ start, Quotient.mk _ ((flagArcFlip k).val start)} := by
      ext q; induction q using Quotient.ind with
      | _ y =>
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Quotient.eq, true_iff]
        rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ y) with h | h
        · exact Or.inl (Finset.mem_filter.mp h).2.symm
        · exact Or.inr (Finset.mem_filter.mp h).2.symm
    rw [isOneCycle_iff_orbitCount hk, orbitCount_def, Nat.card_eq_fintype_card,
      ← Finset.card_univ, hq, Finset.card_pair hne]

/-- On a one-cycle diagram with `0 < k`, every flag has exact return period `2 * k` under
`D.stepPerm`, and the orbits of `start` and `R(start)` cover all `4 * k` flags. -/
theorem oneCycle_period_eq {D : SignedChordDiagram k} (hk : 0 < k) (hD : D.IsOneCycle)
    (start : Fin (2 * k) × Bool) :
    (D.stepPerm ^ (2 * k)) start = start ∧
    (∀ i, 0 < i → i < 2 * k → (D.stepPerm ^ i) start ≠ start) ∧
    (∀ y, D.stepPerm.SameCycle start y ∨ D.stepPerm.SameCycle ((flagArcFlip k).val start) y) := by
  obtain ⟨m, hm0, _, hret, hmin⟩ := exists_cyclePeriod D.stepPerm start
  have hm2k : m = 2 * k := (oneCycle_iff_period_eq hk start hm0 hret hmin).mp hD
  subst hm2k; exact ⟨hret, hmin, oneCycle_orbit_cover hk hD start⟩

/-- Explicit list formula for `D.traceArrivals` on a one-cycle diagram with `0 < k`. -/
theorem traceArrivals_eq_of_isOneCycle {D : SignedChordDiagram k} (hk : 0 < k)
    (hD : D.IsOneCycle) :
    let start : Fin (2 * k) × Bool := (⟨0, by omega⟩, true)
    D.traceArrivals = (List.range (2 * k)).map fun t ↦ arrivalPoint k ((D.stepPerm ^ t) start) := by
  set start : Fin (2 * k) × Bool := (⟨0, by omega⟩, true)
  obtain ⟨hret, hmin, _⟩ := oneCycle_period_eq hk hD start
  unfold traceArrivals; rw [dite_eq_left hk]
  simpa only [Nat.sub_zero, pow_zero, Equiv.Perm.one_apply, Nat.zero_add] using
    traceLoop_eq_of_first_return D start hret hmin 0 (4 * k) (by omega) (by omega)

/-- For `0 < k`, a signed chord diagram is one-cycle iff `traceArrivals` has length `2 * k`. -/
theorem isOneCycle_iff_traceArrivals_length {D : SignedChordDiagram k} (hk : 0 < k) :
    D.IsOneCycle ↔ D.traceArrivals.length = 2 * k := by
  set start : Fin (2 * k) × Bool := (⟨0, by omega⟩, true)
  obtain ⟨m, hm0, hmle, hret, hmin⟩ := exists_cyclePeriod D.stepPerm start
  have hcard_tot : Fintype.card (Fin (2 * k) × Bool) = 4 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have htrace : D.traceArrivals =
      (List.range m).map fun t ↦ arrivalPoint k ((D.stepPerm ^ t) start) := by
    unfold traceArrivals; rw [dite_eq_left hk]
    simpa only [Nat.sub_zero, pow_zero, Equiv.Perm.one_apply, Nat.zero_add] using
      traceLoop_eq_of_first_return D start hret hmin 0 (4 * k) hm0 (by omega)
  rw [htrace, List.length_map, List.length_range]
  exact oneCycle_iff_period_eq hk start hm0 hret hmin

/-- Decidability of `IsOneCycle` via computable cycle tracing. -/
instance instDecidableIsOneCycle (D : SignedChordDiagram k) : Decidable D.IsOneCycle := by
  by_cases hk : k = 0
  · exact isTrue ((isOneCycle_iff D).mpr (Or.inl hk))
  · exact decidable_of_iff (D.traceArrivals.length = 2 * k)
      (isOneCycle_iff_traceArrivals_length (Nat.pos_of_ne_zero hk)).symm

/-- For `0 < k`, `D` is one-cycle iff `D.traceArrivals` has length `2 * k` and every chord label
occurs exactly twice in `D.visitSequence`. -/
theorem isOneCycle_iff_visitSequence {D : SignedChordDiagram k} (hk : 0 < k) :
    D.IsOneCycle ↔ D.traceArrivals.length = 2 * k ∧ ∀ i : Fin k, D.visitSequence.count i = 2 := by
  classical
  refine ⟨fun hD ↦ ⟨(isOneCycle_iff_traceArrivals_length hk).mp hD, fun i ↦ ?_⟩,
    fun h ↦ (isOneCycle_iff_traceArrivals_length hk).mpr h.1⟩
  set start : Fin (2 * k) × Bool := (⟨0, by omega⟩, true)
  obtain ⟨hret, hmin, hall⟩ := oneCycle_period_eq hk hD start
  set O₁ := Finset.univ.filter fun y ↦ D.stepPerm.SameCycle start y
  set O₂ := Finset.univ.filter fun y ↦ D.stepPerm.SameCycle ((flagArcFlip k).val start) y
  obtain ⟨hdisj, _⟩ := cycle_disjoint_rev_and_le D start
  have huniv : O₁ ∪ O₂ = Finset.univ := by
    ext y; simp only [O₁, O₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact hall y
  set C : Finset (Fin (2 * k) × Bool) := Finset.univ.filter fun x ↦ D.rgsCode.1 x.1 = i
  have hC_card : C.card = 4 := by
    have hprod : C = (Finset.univ.filter fun p : Fin (2 * k) ↦ D.rgsCode.1 p = i) ×ˢ
        (Finset.univ : Finset Bool) := by ext ⟨p, ε⟩; simp [C]
    rw [hprod, Finset.card_product, (isChordCode_iff _).mp D.rgsCode.2.isChordCode i,
      Finset.card_univ, Fintype.card_bool]
  have hF_O : ∀ x ∈ O₁, D.flagChordFlip.val x ∈ O₂ := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((sameCycle_arcFlip_iff D start x).mpr (Finset.mem_filter.mp hx).2).trans
        ⟨1, by simp [stepPerm_def]⟩⟩
  have hF_C (x : Fin (2 * k) × Bool) : D.flagChordFlip.val x ∈ C ↔ x ∈ C := by
    rcases x with ⟨p, ε⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, flagChordFlip_apply,
      rgsCode_val_eq, rgsCodeOfMatching_apply_matching]
  have hCO_eq : (C ∩ O₁).card = (C ∩ O₂).card := by
    refine Finset.card_bij (fun x _ ↦ D.flagChordFlip.val x)
      (fun x hx ↦ Finset.mem_inter.mpr
        ⟨(hF_C x).mpr (Finset.mem_inter.mp hx).1, hF_O x (Finset.mem_inter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ D.flagChordFlip.val.injective h) (fun y hy ↦ ?_)
    refine ⟨D.flagChordFlip.val y, Finset.mem_inter.mpr
      ⟨(hF_C y).mpr (Finset.mem_inter.mp hy).1, ?_⟩, D.flagChordFlip.apply_apply y⟩
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (D.flagChordFlip.val y)) with h1 | h2
    · exact h1
    · have hstep_back : D.stepPerm.SameCycle ((flagArcFlip k).val (D.flagChordFlip.val y)) y :=
        ⟨1, by simp [stepPerm_def]⟩
      have h3 : D.stepPerm.SameCycle start (D.flagChordFlip.val y) :=
        (sameCycle_arcFlip_iff D start (D.flagChordFlip.val y)).mp
          ((Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2.trans hstep_back.symm)
      exact absurd h2
        (Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩))
  have hCO₂_card : (C ∩ O₂).card = 2 := by
    have hsum : (C ∩ O₁).card + (C ∩ O₂).card = C.card := by
      rw [← Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_right
        Finset.inter_subset_right), ← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
    omega
  have hinj : Function.Injective
      (fun t : Fin (2 * k) ↦ (flagArcFlip k).val ((D.stepPerm ^ t.1) start)) :=
    (flagArcFlip k).val.injective.comp (fin_pow_injective hmin)
  have hCO₂_img : C ∩ O₂ =
      (Finset.univ.filter fun t : Fin (2 * k) ↦
        D.rgsCode.1 (arrivalPoint k ((D.stepPerm ^ t.1) start)) = i).image
        (fun t : Fin (2 * k) ↦ (flagArcFlip k).val ((D.stepPerm ^ t.1) start)) := by
    ext y; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, C, O₂]
    refine ⟨fun ⟨hyC, hyO₂⟩ ↦ ?_, fun ⟨t, ht, hEq⟩ ↦
      ⟨hEq ▸ ht, hEq ▸ (sameCycle_arcFlip_iff D start _).mpr ⟨t.1, by rw [zpow_natCast]⟩⟩⟩
    have hsc : D.stepPerm.SameCycle start ((flagArcFlip k).val y) :=
      (sameCycle_arcFlip_iff D start _).mp (by simpa only [(flagArcFlip k).apply_apply] using hyO₂)
    obtain ⟨t, ht⟩ := (sameCycle_iff_exists_fin_pow (by omega) hret _).mp hsc
    exact ⟨t, by rw [arrivalPoint_def, ht, (flagArcFlip k).apply_apply]; exact hyC,
      by rw [ht, (flagArcFlip k).apply_apply]⟩
  rw [visitSequence_def, traceArrivals_eq_of_isOneCycle hk hD, List.map_map]
  have hofFn : (List.range (2 * k)).map
      (D.rgsCode.1 ∘ fun t ↦ arrivalPoint k ((D.stepPerm ^ t) start)) =
      List.ofFn (fun t : Fin (2 * k) ↦ D.rgsCode.1 (arrivalPoint k ((D.stepPerm ^ t.1) start))) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hofFn, List.count_ofFn, ← Finset.card_image_of_injective _ hinj, ← hCO₂_img, hCO₂_card]

/-- Being one-cycle is invariant under the dihedral action on `SignedChordDiagram k`. -/
theorem isOneCycle_smul_iff (g : DihedralGroup (2 * k)) (D : SignedChordDiagram k) :
    (g • D).IsOneCycle ↔ D.IsOneCycle := by
  rw [isOneCycle_iff, isOneCycle_iff, ← flagEquivDihedral_permCongr_stepPerm g D,
    Equiv.orbitCount_permCongr]

/-- Dihedrally equivalent signed chord diagrams are simultaneously one-cycle. -/
theorem Equivalent.isOneCycle_iff {D₁ D₂ : SignedChordDiagram k} (h : Equivalent D₁ D₂) :
    D₁.IsOneCycle ↔ D₂.IsOneCycle := by
  obtain ⟨g, rfl⟩ := (equivalent_iff D₁ D₂).mp h; exact (isOneCycle_smul_iff g D₁).symm

/-- Every orientable one-cycle signed chord diagram has an even number of chords (`k = 2g`). -/
theorem even_of_isOrientable_of_isOneCycle {D : SignedChordDiagram k} (ho : D.IsOrientable)
    (h1 : D.IsOneCycle) : Even k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, rfl⟩
  rw [isOrientable_iff] at ho
  set σ : Equiv.Perm (Fin (2 * k)) := D.matching.val * finRotate (2 * k)
  have hstep_true (p : Fin (2 * k)) : D.stepPerm (p, true) = (σ p, true) := by simp [σ, ho]
  have hstep_pow_true (n : ℤ) (p : Fin (2 * k)) :
      (D.stepPerm ^ n) (p, true) = ((σ ^ n) p, true) := by
    induction n using Int.induction_on generalizing p with
    | zero => simp
    | succ m ih =>
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hstep_true, ih, zpow_add, zpow_one,
        Equiv.Perm.mul_apply]; rfl
    | pred m ih =>
      have hinv (q : Fin (2 * k)) : D.stepPerm⁻¹ (q, true) = (σ⁻¹ q, true) :=
        D.stepPerm.injective (by
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hstep_true]; simp)
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
  have hσ_orb : orbitCount σ = 1 := by
    have hnot_tf (p q : Fin (2 * k)) : ¬ D.stepPerm.SameCycle (p, true) (q, false) := fun ⟨n, hn⟩ ↦
      by rw [hstep_pow_true] at hn; exact Bool.noConfusion (Prod.mk.inj hn).2
    have h0 : Fin (2 * k) := ⟨0, by omega⟩; have : Nonempty (Fin (2 * k)) := ⟨h0⟩
    refine orbitCount_eq_one_of_forall_sameCycle fun p q ↦ ?_
    have hmem (x : Fin (2 * k)) : D.stepPerm.SameCycle (h0, true) (x, true) := by
      rcases oneCycle_orbit_cover hk h1 (h0, true) (x, true) with h | h
      · exact h
      · rw [flagArcFlip_apply] at h; exact absurd h.symm (hnot_tf x (finRotate (2 * k) h0))
    obtain ⟨n, hn⟩ := (hmem p).symm.trans (hmem q)
    rw [hstep_pow_true] at hn; exact ⟨n, (Prod.mk.inj hn).1⟩
  have hsign1 : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (2 * k - 1) := by
    rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin, hσ_orb]
  have hsign2 : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ k * (-1 : ℤˣ) ^ (2 * k - 1) := by
    rw [map_mul, D.matching.prop.sign_eq, Fintype.card_fin, Nat.mul_div_right k two_pos,
      Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin,
      orbitCount_finRotate, ite_eq_right (by omega)]
  have hpow1 : (-1 : ℤˣ) ^ k = 1 :=
    mul_right_cancel (b := (-1 : ℤˣ) ^ (2 * k - 1)) (by rw [one_mul, ← hsign2, hsign1])
  by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
  have hneg : (-1 : ℤˣ) ^ k = -1 := hodd.neg_one_pow
  rw [hneg] at hpow1; exact absurd hpow1 (by decide)

/-! ### Dual chord diagram and duality invariants -/

private theorem comm_vertex_false {k : ℕ} {f : Fin (2 * k) × Bool → Fin (2 * k) × Bool}
    (hcomm : ∀ x, f ((flagVertexFlip k).val x) = (flagVertexFlip k).val (f x)) (p : Fin (2 * k)) :
    f (p, false) = ((f (p, true)).1, !(f (p, true)).2) := by
  have h := hcomm (p, true); simp only [flagVertexFlip_apply, Bool.not_true] at h
  rcases hfx : f (p, true) with ⟨q, b⟩; rw [hfx] at h; simpa using h

private def signedChordDiagramOfFlagMatching {k : ℕ} (F : PerfectMatching (Fin (2 * k) × Bool))
    (hcomm : ∀ x, F.val ((flagVertexFlip k).val x) = (flagVertexFlip k).val (F.val x))
    (hne : ∀ p : Fin (2 * k), (F.val (p, true)).1 ≠ p) : SignedChordDiagram k := by
  have hF_false := comm_vertex_false hcomm
  have hinv_fst : Function.Involutive (fun p : Fin (2 * k) ↦ (F.val (p, true)).1) := fun p ↦ by
    dsimp only; have h := F.apply_apply (p, true); rcases hfx : F.val (p, true) with ⟨q, b⟩
    rw [hfx] at h
    cases b
    · rw [hF_false] at h; exact congrArg Prod.fst h
    · exact congrArg Prod.fst h
  have hsign_m (p : Fin (2 * k)) : (F.val ((F.val (p, true)).1, true)).2 = (F.val (p, true)).2 := by
    have h := F.apply_apply (p, true); rcases hfx : F.val (p, true) with ⟨q, b⟩; rw [hfx] at h
    cases b
    · rw [hF_false] at h; have h2 := congrArg Prod.snd h
      cases hq : (F.val (q, true)).2 <;> simp [hq] at h2 ⊢
    · have h2 := congrArg Prod.snd h; cases hq : (F.val (q, true)).2 <;> simp [hq] at h2 ⊢
  exact { matching := PerfectMatching.ofInvolutive hinv_fst hne
          sign := fun p ↦ !(F.val (p, true)).2, sign_matching := fun p ↦ by simp [hsign_m p] }

private theorem flagChordFlip_signedChordDiagramOfFlagMatching {k : ℕ}
    (F : PerfectMatching (Fin (2 * k) × Bool))
    (hcomm : ∀ x, F.val ((flagVertexFlip k).val x) = (flagVertexFlip k).val (F.val x))
    (hne : ∀ p : Fin (2 * k), (F.val (p, true)).1 ≠ p) :
    (signedChordDiagramOfFlagMatching F hcomm hne).flagChordFlip = F := by
  refine Subtype.ext (Equiv.ext fun ⟨p, ε⟩ ↦ ?_)
  rw [flagChordFlip_apply,
    show (signedChordDiagramOfFlagMatching F hcomm hne).matching.val p = (F.val (p, true)).1 from
      PerfectMatching.ofInvolutive_apply _ _ p,
    show (signedChordDiagramOfFlagMatching F hcomm hne).sign p = !(F.val (p, true)).2 from rfl]
  cases ε
  · rw [comm_vertex_false hcomm]; cases (F.val (p, true)).2 <;> rfl
  · rcases h : F.val (p, true) with ⟨q, b⟩; cases b <;> rfl

private theorem finRotate_val_eq {n : ℕ} (hn : 2 ≤ n) (q : Fin n) :
    (finRotate n q).1 = (q.1 + 1) % n := by
  rcases n with _ | _ | r
  · omega
  · omega
  · rw [finRotate_apply, Fin.val_add]; rfl

private theorem exists_flagEquivDihedral_eq {k : ℕ}
    (e : (Fin (2 * k) × Bool) ≃ (Fin (2 * k) × Bool))
    (hL : ∀ x, e ((flagVertexFlip k).val x) = (flagVertexFlip k).val (e x))
    (hR : ∀ x, e ((flagArcFlip k).val x) = (flagArcFlip k).val (e x)) :
    ∃ g : DihedralGroup (2 * k), e = flagEquivDihedral g := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, Equiv.ext fun ⟨p, _⟩ ↦ p.elim0⟩
  have hL_snd := comm_vertex_false hL
  have hstep (p : Fin (2 * k)) :
      e (finRotate (2 * k) p, true) = ((if (e (p, true)).2 then finRotate (2 * k) (e (p, true)).1
        else (finRotate (2 * k)).symm (e (p, true)).1), (e (p, true)).2) := by
    have h : e (((flagVertexFlip k).val * (flagArcFlip k).val) (p, true)) =
        ((flagVertexFlip k).val * (flagArcFlip k).val) (e (p, true)) := by
      simp only [Equiv.Perm.mul_apply, hL, hR]
    rw [flagVertexFlip_mul_flagArcFlip_apply] at h; simp only [↓reduceIte] at h
    rw [h]; rcases he : e (p, true) with ⟨q, b⟩; rw [flagVertexFlip_mul_flagArcFlip_apply]
  have hfin_pow (m : ℕ) (q : Fin (2 * k)) :
      (((finRotate (2 * k)) ^ m) q).1 = (q.1 + m) % (2 * k) := by
    induction m with
    | zero => simp [Nat.mod_eq_of_lt q.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_eq (by omega), ih,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  set p₀ : Fin (2 * k) := ⟨0, by omega⟩; rcases h0 : e (p₀, true) with ⟨q₀, b₀⟩
  have hpow_p (p : Fin (2 * k)) : ((finRotate (2 * k)) ^ p.1) p₀ = p := by
    ext; rw [hfin_pow]; simp [p₀, Nat.mod_eq_of_lt p.isLt]
  have hswap_pow (a b : Fin (2 * k)) :
      ((finRotate (2 * k)) ^ a.1) b = ((finRotate (2 * k)) ^ b.1) a := by
    calc ((finRotate (2 * k)) ^ a.1) b
        = ((finRotate (2 * k)) ^ a.1) (((finRotate (2 * k)) ^ b.1) p₀) := by rw [hpow_p b]
      _ = ((finRotate (2 * k)) ^ b.1) (((finRotate (2 * k)) ^ a.1) p₀) := by
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
      _ = ((finRotate (2 * k)) ^ b.1) a := by rw [hpow_p a]
  have : NeZero (2 * k) := ⟨by omega⟩
  cases hb : b₀
  · have hiter (m : ℕ) :
        e (((finRotate (2 * k)) ^ m) p₀, true) = ((((finRotate (2 * k)) ^ m)⁻¹) q₀, false) := by
      induction m with
      | zero => simp [h0, hb]
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine Prod.ext ?_ rfl
        rw [← pow_succ', pow_succ, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]; rfl
    have hrev_pow (m : ℕ) (x : Fin (2 * k)) :
        Fin.revPerm (((finRotate (2 * k)) ^ m) x) =
          (((finRotate (2 * k)) ^ m)⁻¹) (Fin.revPerm x) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, revPerm_finRotate_apply, ih,
          ← pow_succ', pow_succ, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]; rfl
    set r₀ : Fin (2 * k) := Fin.revPerm q₀; set i : ZMod (2 * k) := (r₀.1 : ZMod (2 * k))
    refine ⟨DihedralGroup.sr i, Equiv.ext fun ⟨p, ε⟩ ↦ ?_⟩
    have htrue : e (p, true) = flagEquivDihedral (DihedralGroup.sr i) (p, true) := by
      have h1 := hiter p.1; rw [hpow_p] at h1
      rw [h1, flagEquivDihedral_sr_apply, ZMod.val_natCast_of_lt r₀.isLt, Bool.not_true]
      exact Prod.ext (by rw [hswap_pow r₀ p, hrev_pow, show Fin.revPerm r₀ = q₀ by simp [r₀]]) rfl
    cases ε
    · rw [hL_snd, htrue]; simp [flagEquivDihedral_sr_apply]
    · exact htrue
  · have hiter (m : ℕ) :
        e (((finRotate (2 * k)) ^ m) p₀, true) = (((finRotate (2 * k)) ^ m) q₀, true) := by
      induction m with
      | zero => simp [h0, hb]
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
        simp only [↓reduceIte, Equiv.Perm.mul_apply]
    set i : ZMod (2 * k) := (q₀.1 : ZMod (2 * k))
    refine ⟨DihedralGroup.r i, Equiv.ext fun ⟨p, ε⟩ ↦ ?_⟩
    have htrue : e (p, true) = flagEquivDihedral (DihedralGroup.r i) (p, true) := by
      have h1 := hiter p.1; rw [hpow_p] at h1
      rw [h1, flagEquivDihedral_r_apply, ZMod.val_natCast_of_lt q₀.isLt]
      exact Prod.ext (hswap_pow p q₀) rfl
    cases ε
    · rw [hL_snd, htrue]; simp [flagEquivDihedral_r_apply]
    · exact htrue

private theorem equivalent_of_flagEquiv {k : ℕ} {D₁ D₂ : SignedChordDiagram k}
    (e : (Fin (2 * k) × Bool) ≃ (Fin (2 * k) × Bool))
    (hL : ∀ x, e ((flagVertexFlip k).val x) = (flagVertexFlip k).val (e x))
    (hR : ∀ x, e ((flagArcFlip k).val x) = (flagArcFlip k).val (e x))
    (hF : ∀ x, e (D₁.flagChordFlip.val x) = D₂.flagChordFlip.val (e x)) : Equivalent D₁ D₂ := by
  obtain ⟨g, rfl⟩ := exists_flagEquivDihedral_eq e hL hR
  refine (equivalent_iff D₁ D₂).mpr ⟨g, ?_⟩
  have hF_eq : (g • D₁).flagChordFlip = D₂.flagChordFlip := Subtype.ext <| Equiv.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (flagEquivDihedral g).surjective x
    rw [← flagEquivDihedral_flagChordFlip, hF]
  refine SignedChordDiagram.ext (Subtype.ext (Equiv.ext fun p ↦ ?_)) (funext fun p ↦ ?_)
  · simpa [flagChordFlip_apply] using
      congrArg (fun M : PerfectMatching _ ↦ (M.val (p, true)).1) hF_eq
  · have h := congrArg (fun M : PerfectMatching _ ↦ (M.val (p, true)).2) hF_eq
    simp only [flagChordFlip_apply, Bool.not_true] at h
    cases h1 : (g • D₁).sign p <;> cases h2 : D₂.sign p <;> simp [h1, h2] at h ⊢

/-- Flag bijection `φ : Fin (2 * k) × Bool ≃ Fin (2 * k) × Bool` for a one-cycle diagram `D`,
sending `(j, true)` to `T_D^j(0, true)` and `(j, false)` to `F_D(T_D^j(0, true))`. -/
noncomputable def dualFlagEquiv (D : SignedChordDiagram k) (hD : D.IsOneCycle) :
    (Fin (2 * k) × Bool) ≃ (Fin (2 * k) × Bool) := by
  by_cases hk : k = 0
  · subst hk; exact Equiv.refl _
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  set start : Fin (2 * k) × Bool := (⟨0, by omega⟩, true)
  obtain ⟨_, hmin, _⟩ := oneCycle_period_eq hkpos hD start
  set f : Fin (2 * k) × Bool → Fin (2 * k) × Bool := fun ⟨j, b⟩ ↦
    if b then (D.stepPerm ^ j.1) start else D.flagChordFlip.val ((D.stepPerm ^ j.1) start)
  have hF_O2 (j : Fin (2 * k)) : D.stepPerm.SameCycle ((flagArcFlip k).val start)
      (D.flagChordFlip.val ((D.stepPerm ^ j.1) start)) :=
    ((sameCycle_arcFlip_iff D start _).mpr ⟨j.1, by rw [zpow_natCast]⟩).trans
      ⟨1, by simp [stepPerm_def]⟩
  have hnot_eq (a b : Fin (2 * k))
      (hab : D.flagChordFlip.val ((D.stepPerm ^ a.1) start) =
        (D.stepPerm ^ b.1) start) : False := by
    have h1 : D.stepPerm.SameCycle start (D.flagChordFlip.val ((D.stepPerm ^ a.1) start)) :=
      hab ▸ ⟨b.1, by rw [zpow_natCast]⟩
    have hcontra := h1.trans (hF_O2 a).symm; rw [stepPerm_def] at hcontra
    exact D.flagChordFlip.prop.not_sameCycle_self_apply (flagArcFlip k).prop start hcontra
  have hinj : Function.Injective f := by
    rintro ⟨a, ba⟩ ⟨b, bb⟩ hab; cases ba <;> cases bb
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hab
      exact Prod.ext (fin_pow_injective hmin (D.flagChordFlip.val.injective hab)) rfl
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hab; exact (hnot_eq a b hab).elim
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at hab; exact (hnot_eq b a hab.symm).elim
    · simp only [f, ↓reduceIte] at hab; exact Prod.ext (fin_pow_injective hmin hab) rfl
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- Evaluation of `dualFlagEquiv` on `(j, true)` for `0 < k`. -/
theorem dualFlagEquiv_apply_true {D : SignedChordDiagram k} (hk : 0 < k)
    (hD : D.IsOneCycle) (j : Fin (2 * k)) :
    dualFlagEquiv D hD (j, true) = (D.stepPerm ^ j.1) (⟨0, by omega⟩, true) := by
  unfold dualFlagEquiv; rw [dite_eq_right (by omega)]; rfl

/-- Evaluation of `dualFlagEquiv` on `(j, false)` for `0 < k`. -/
theorem dualFlagEquiv_apply_false {D : SignedChordDiagram k} (hk : 0 < k)
    (hD : D.IsOneCycle) (j : Fin (2 * k)) :
    dualFlagEquiv D hD (j, false) =
      D.flagChordFlip.val ((D.stepPerm ^ j.1) (⟨0, by omega⟩, true)) := by
  unfold dualFlagEquiv; rw [dite_eq_right (by omega)]; rfl

/-- `dualFlagEquiv` intertwines `flagVertexFlip k` with `D.flagChordFlip`. -/
theorem dualFlagEquiv_flagVertexFlip (D : SignedChordDiagram k) (hD : D.IsOneCycle)
    (x : Fin (2 * k) × Bool) :
    dualFlagEquiv D hD ((flagVertexFlip k).val x) = D.flagChordFlip.val (dualFlagEquiv D hD x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact x.1.elim0
  rcases x with ⟨j, _ | _⟩ <;>
    simp [dualFlagEquiv_apply_true hk hD, dualFlagEquiv_apply_false hk hD]

/-- `dualFlagEquiv` commutes with `flagArcFlip k`. -/
theorem dualFlagEquiv_flagArcFlip (D : SignedChordDiagram k) (hD : D.IsOneCycle)
    (x : Fin (2 * k) × Bool) :
    dualFlagEquiv D hD ((flagArcFlip k).val x) = (flagArcFlip k).val (dualFlagEquiv D hD x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact x.1.elim0
  set start : Fin (2 * k) × Bool := (⟨0, by omega⟩, true)
  obtain ⟨hret, _, _⟩ := oneCycle_period_eq hk hD start
  have hrot_step (j : Fin (2 * k)) :
      (D.stepPerm ^ (finRotate (2 * k) j).1) start = D.stepPerm ((D.stepPerm ^ j.1) start) := by
    have hlt := j.isLt; rw [finRotate_val_eq (by omega), ← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hj : j.1 + 1 = 2 * k
    · rw [hj, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, hret]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rcases x with ⟨j, _ | _⟩
  · simp only [flagArcFlip_apply, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      dualFlagEquiv_apply_true hk hD, dualFlagEquiv_apply_false hk hD]
    have h := hrot_step ((finRotate (2 * k)).symm j); rw [Equiv.apply_symm_apply] at h
    apply (flagArcFlip k).val.injective; rw [(flagArcFlip k).apply_apply]
    apply D.flagChordFlip.val.injective; rw [D.flagChordFlip.apply_apply]; exact h.symm
  · simp only [flagArcFlip_apply, ↓reduceIte, Bool.not_true,
      dualFlagEquiv_apply_false hk hD, dualFlagEquiv_apply_true hk hD]
    change D.flagChordFlip.val ((D.stepPerm ^ (finRotate (2 * k) j).1) start) =
      (flagArcFlip k).val ((D.stepPerm ^ j.1) start)
    rw [hrot_step j]; simp [stepPerm_def]

private theorem dual_flag_comm_vertex (D : SignedChordDiagram k) (hD : D.IsOneCycle)
    (x : Fin (2 * k) × Bool) :
    (PerfectMatching.congr (dualFlagEquiv D hD).symm (flagVertexFlip k)).val
      ((flagVertexFlip k).val x) =
    (flagVertexFlip k).val
      ((PerfectMatching.congr (dualFlagEquiv D hD).symm (flagVertexFlip k)).val x) := by
  apply (dualFlagEquiv D hD).injective
  simp only [PerfectMatching.congr_val_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [dualFlagEquiv_flagVertexFlip D hD, dualFlagEquiv_flagVertexFlip D hD, Equiv.apply_symm_apply]
  simpa only [Equiv.Perm.mul_apply] using
    (DFunLike.congr_fun (flagChordFlip_comm_flagVertexFlip D) (dualFlagEquiv D hD x)).symm

private theorem dual_flag_fst_ne (D : SignedChordDiagram k) (hD : D.IsOneCycle)
    (j : Fin (2 * k)) :
    ((PerfectMatching.congr (dualFlagEquiv D hD).symm (flagVertexFlip k)).val (j, true)).1 ≠ j := by
  intro heq; set φ := dualFlagEquiv D hD
  set y := (PerfectMatching.congr φ.symm (flagVertexFlip k)).val (j, true)
  have hφy : φ y = (flagVertexFlip k).val (φ (j, true)) := by
    simp [y, PerfectMatching.congr_val_apply]
  rcases (by rcases y with ⟨q, b⟩; dsimp only at heq; subst heq; cases b <;> simp :
      y = (j, true) ∨ y = (j, false)) with hy | hy
  · rw [hy] at hφy; exact (flagVertexFlip k).apply_ne (φ (j, true)) hφy.symm
  · rw [hy, show φ (j, false) = D.flagChordFlip.val (φ (j, true)) by
      simpa only [flagVertexFlip_apply, Bool.not_true] using
        dualFlagEquiv_flagVertexFlip D hD (j, true)] at hφy
    rcases hφj : φ (j, true) with ⟨p, ε⟩
    rw [hφj, flagChordFlip_apply, flagVertexFlip_apply] at hφy
    exact D.matching.apply_ne p (congrArg Prod.fst hφy)

/-- The **dual signed chord diagram** `D.dual hD` of a one-cycle signed chord diagram `D`,
obtained by swapping `L` and `F_D` via `dualFlagEquiv D hD`. -/
noncomputable def dual (D : SignedChordDiagram k) (hD : D.IsOneCycle) : SignedChordDiagram k :=
  signedChordDiagramOfFlagMatching
    (PerfectMatching.congr (dualFlagEquiv D hD).symm (flagVertexFlip k))
    (dual_flag_comm_vertex D hD) (dual_flag_fst_ne D hD)

/-- `dualFlagEquiv D hD` intertwines `(D.dual hD).flagChordFlip` with `flagVertexFlip k`. -/
theorem dualFlagEquiv_flagChordFlip_dual (D : SignedChordDiagram k) (hD : D.IsOneCycle)
    (x : Fin (2 * k) × Bool) :
    dualFlagEquiv D hD ((D.dual hD).flagChordFlip.val x) =
      (flagVertexFlip k).val (dualFlagEquiv D hD x) := by
  have hF : (D.dual hD).flagChordFlip =
      PerfectMatching.congr (dualFlagEquiv D hD).symm (flagVertexFlip k) :=
    flagChordFlip_signedChordDiagramOfFlagMatching _ _ _
  rw [hF, PerfectMatching.congr_val_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- The dual of a one-cycle signed chord diagram is again one-cycle. -/
theorem isOneCycle_dual {D : SignedChordDiagram k} (hD : D.IsOneCycle) :
    (D.dual hD).IsOneCycle := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl rfl
  rw [isOneCycle_iff_orbitCount hk]
  have hconj : (dualFlagEquiv D hD).permCongr (D.dual hD).stepPerm =
      (flagVertexFlip k).val * (flagArcFlip k).val := Equiv.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (dualFlagEquiv D hD).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, stepPerm_def, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, dualFlagEquiv_flagChordFlip_dual, dualFlagEquiv_flagArcFlip]
  rw [← Equiv.orbitCount_permCongr (dualFlagEquiv D hD), hconj,
    orbitCount_flagVertexFlip_mul_flagArcFlip hk]

/-- Duality is an involution up to dihedral equivalence: `(D*)* ~ D`. -/
theorem dual_dual_equivalent {D : SignedChordDiagram k} (hD : D.IsOneCycle) :
    Equivalent ((D.dual hD).dual (isOneCycle_dual hD)) D :=
  equivalent_of_flagEquiv ((dualFlagEquiv (D.dual hD) (isOneCycle_dual hD)).trans
      (dualFlagEquiv D hD))
    (fun x ↦ by simp only [Equiv.trans_apply]; rw [dualFlagEquiv_flagVertexFlip,
      dualFlagEquiv_flagChordFlip_dual])
    (fun x ↦ by simp only [Equiv.trans_apply, dualFlagEquiv_flagArcFlip])
    (fun x ↦ by simp only [Equiv.trans_apply]; rw [dualFlagEquiv_flagChordFlip_dual,
      dualFlagEquiv_flagVertexFlip])

/-- Duality preserves orientability. -/
theorem isOrientable_dual_iff {D : SignedChordDiagram k} (hD : D.IsOneCycle) :
    (D.dual hD).IsOrientable ↔ D.IsOrientable := by
  rw [isOrientable_iff_bipartite, isOrientable_iff_bipartite]; constructor
  · rintro ⟨c, hL, hR, hF⟩
    refine ⟨c ∘ (dualFlagEquiv D hD).symm, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
      obtain ⟨y, rfl⟩ := (dualFlagEquiv D hD).surjective x <;>
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    · rw [← dualFlagEquiv_flagChordFlip_dual D hD, Equiv.symm_apply_apply, hF]
    · rw [← dualFlagEquiv_flagArcFlip D hD, Equiv.symm_apply_apply, hR]
    · rw [← dualFlagEquiv_flagVertexFlip D hD, Equiv.symm_apply_apply, hL]
  · rintro ⟨c, hL, hR, hF⟩
    exact ⟨c ∘ dualFlagEquiv D hD,
      fun x ↦ by simp only [Function.comp_apply, dualFlagEquiv_flagVertexFlip, hF],
      fun x ↦ by simp only [Function.comp_apply, dualFlagEquiv_flagArcFlip, hR],
      fun x ↦ by simp only [Function.comp_apply, dualFlagEquiv_flagChordFlip_dual, hL]⟩

/-- Duality respects dihedral equivalence. -/
theorem equivalent_dual_of_equivalent {D₁ D₂ : SignedChordDiagram k}
    (h₁ : D₁.IsOneCycle) (h₂ : D₂.IsOneCycle) (heq : Equivalent D₁ D₂) :
    Equivalent (D₁.dual h₁) (D₂.dual h₂) := by
  obtain ⟨g, rfl⟩ := (equivalent_iff D₁ D₂).mp heq
  refine equivalent_of_flagEquiv
    (((dualFlagEquiv D₁ h₁).trans (flagEquivDihedral g)).trans (dualFlagEquiv (g • D₁) h₂).symm)
    (fun x ↦ (dualFlagEquiv (g • D₁) h₂).injective <| by
      simp [dualFlagEquiv_flagVertexFlip, flagEquivDihedral_flagChordFlip])
    (fun x ↦ (dualFlagEquiv (g • D₁) h₂).injective <| by
      simp [dualFlagEquiv_flagArcFlip, flagEquivDihedral_flagArcFlip])
    (fun x ↦ (dualFlagEquiv (g • D₁) h₂).injective <| by
      simp [dualFlagEquiv_flagChordFlip_dual, flagEquivDihedral_flagVertexFlip])

/-- The **canonical dual** of a one-cycle signed chord diagram. -/
noncomputable def dualCanonical (D : SignedChordDiagram k) (hD : D.IsOneCycle) :
    SignedChordDiagram k := (D.dual hD).canonicalForm

theorem dualCanonical_def (D : SignedChordDiagram k) (hD : D.IsOneCycle) :
    D.dualCanonical hD = (D.dual hD).canonicalForm := by rfl

/-- `dualCanonical` is well-defined on dihedral equivalence classes. -/
theorem dualCanonical_eq_of_equivalent {D₁ D₂ : SignedChordDiagram k}
    (h₁ : D₁.IsOneCycle) (h₂ : D₂.IsOneCycle) (heq : Equivalent D₁ D₂) :
    D₁.dualCanonical h₁ = D₂.dualCanonical h₂ :=
  (equivalent_iff_canonicalForm_eq _ _).mp (equivalent_dual_of_equivalent h₁ h₂ heq)

/-- `dualCanonical` is one-cycle. -/
theorem isOneCycle_dualCanonical {D : SignedChordDiagram k} (hD : D.IsOneCycle) :
    (D.dualCanonical hD).IsOneCycle :=
  (canonicalForm_equiv (D.dual hD)).isOneCycle_iff.mp (isOneCycle_dual hD)

/-- `dualCanonical` is an involution on canonical one-cycle diagrams. -/
theorem dualCanonical_dualCanonical {D : SignedChordDiagram k} (hD : D.IsOneCycle) :
    (D.dualCanonical hD).dualCanonical (isOneCycle_dualCanonical hD) = D.canonicalForm :=
  (equivalent_iff_canonicalForm_eq _ _).mp <| (equivalence_equivalent k).trans
    (equivalent_dual_of_equivalent (isOneCycle_dualCanonical hD) (isOneCycle_dual hD)
      ((equivalence_equivalent k).symm (canonicalForm_equiv (D.dual hD))))
    (dual_dual_equivalent hD)

/-- The arrival point before step `i` is the chord-mate of the base vertex of
`dualFlagEquiv (i, true)`. -/
theorem arrivalPoint_pred_eq_matching_dualFlag {D : SignedChordDiagram k} (hk : 0 < k)
    (hD : D.IsOneCycle) (i : Fin (2 * k)) :
    arrivalPoint k ((D.stepPerm ^ ((finRotate (2 * k)).symm i).1) (⟨0, by omega⟩, true)) =
      D.matching.val ((dualFlagEquiv D hD (i, true)).1) := by
  have hR := dualFlagEquiv_flagArcFlip D hD (i, false)
  simp only [flagArcFlip_apply, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    dualFlagEquiv_apply_true hk hD, dualFlagEquiv_apply_false hk hD] at hR
  have h1 := congrArg (fun x ↦ ((flagArcFlip k).val x).1) hR
  simp only [(flagArcFlip k).apply_apply] at h1
  rw [arrivalPoint_def, h1, dualFlagEquiv_apply_true hk hD]
  rcases (D.stepPerm ^ i.1) (⟨0, by omega⟩, true) with ⟨p, ε⟩; simp only [flagChordFlip_apply]

/-- Explicit visit-sequence characterization of `D.dual hD` for `0 < k`: two positions `j, j'` are
paired by `(D.dual hD).matching` iff the `((finRotate (2 * k)).symm j)`-th and
`((finRotate (2 * k)).symm j')`-th arrivals hit the same chord of `D`, and
`(D.dual hD).sign j = true` iff those arrivals land on opposite endpoints of that chord. -/
theorem dual_matches_visitSequence {D : SignedChordDiagram k} (hk : 0 < k) (hD : D.IsOneCycle)
    (j : Fin (2 * k)) :
    let start : Fin (2 * k) × Bool := (⟨0, by omega⟩, true)
    let j' := (D.dual hD).matching.val j
    let q (i : Fin (2 * k)) := arrivalPoint k ((D.stepPerm ^ ((finRotate (2 * k)).symm i).1) start)
    D.rgsCode.1 (q j') = D.rgsCode.1 (q j) ∧ ((D.dual hD).sign j = true ↔ q j' ≠ q j) := by
  dsimp only; set j' := (D.dual hD).matching.val j
  set q : Fin (2 * k) → Fin (2 * k) := fun i ↦
    arrivalPoint k ((D.stepPerm ^ ((finRotate (2 * k)).symm i).1) (⟨0, by omega⟩, true))
  have hq_eq (i : Fin (2 * k)) : q i = D.matching.val ((dualFlagEquiv D hD (i, true)).1) :=
    arrivalPoint_pred_eq_matching_dualFlag hk hD i
  have hF_dual := dualFlagEquiv_flagChordFlip_dual D hD (j, true)
  rw [flagChordFlip_apply, Bool.not_true] at hF_dual
  have hL_fst : ((flagVertexFlip k).val (dualFlagEquiv D hD (j, true))).1 =
      (dualFlagEquiv D hD (j, true)).1 := by
    rcases dualFlagEquiv D hD (j, true) with ⟨p, ε⟩; simp only [flagVertexFlip_apply]
  cases hs : (D.dual hD).sign j
  · rw [hs] at hF_dual; simp only [Bool.false_eq_true, ↓reduceIte] at hF_dual
    have hqq : q j' = q j := by
      rw [hq_eq j', hq_eq j, show (dualFlagEquiv D hD (j', true)).1 =
        (dualFlagEquiv D hD (j, true)).1 by have := congrArg Prod.fst hF_dual; rwa [hL_fst] at this]
    refine ⟨congrArg D.rgsCode.1 hqq, ?_⟩; simp only [Bool.false_eq_true, false_iff, not_not]
    exact hqq
  · rw [hs] at hF_dual; simp only [↓reduceIte] at hF_dual
    have hF_j' := dualFlagEquiv_flagVertexFlip D hD (j', true)
    simp only [flagVertexFlip_apply, Bool.not_true] at hF_j'; rw [hF_j'] at hF_dual
    have hfst : D.matching.val (dualFlagEquiv D hD (j', true)).1 =
        (dualFlagEquiv D hD (j, true)).1 := by
      have := congrArg Prod.fst hF_dual; rw [hL_fst] at this
      rcases hφ : dualFlagEquiv D hD (j', true) with ⟨p, ε⟩
      rw [hφ] at this; simpa only [flagChordFlip_apply] using this
    have hqq : q j' = D.matching.val (q j) := by
      rw [hq_eq j', hq_eq j, hfst, D.matching.apply_apply]
    change D.rgsCode.1 (q j') = D.rgsCode.1 (q j) ∧ (true = true ↔ q j' ≠ q j)
    refine ⟨by rw [hqq, rgsCode_val_eq, rgsCodeOfMatching_apply_matching],
      ⟨fun _ ↦ by rw [hqq]; exact D.matching.apply_ne _, fun _ ↦ rfl⟩⟩

end SignedChordDiagram

/-! ### Finite involution fixed-point identity -/

/-- **Finite involution pair-counting identity**: on any finite set `S` closed under an involution
`f`, `S.card + |{x ∈ S | f x = x}| = 2 * |{{x, f x} | x ∈ S}|`. -/
theorem card_add_card_fixedPoints_eq_two_mul_pair_image {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α) (hf : Function.Involutive f) (hS : ∀ x ∈ S, f x ∈ S) :
    S.card + (S.filter fun x ↦ f x = x).card =
      2 * (S.image fun x ↦ ({x, f x} : Finset α)).card := by
  set I := S.image fun x ↦ ({x, f x} : Finset α)
  have h1 : S.card = ∑ P ∈ I, P.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦ ({x, f x} : Finset α)) (t := I)
      fun x hx ↦ Finset.mem_image_of_mem _ hx]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hP; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hx : x ∈ ({x, f x} : Finset α) := by simp
      rw [hp] at hx; simpa using hx
    · rcases h with rfl | rfl
      · exact ⟨ha, rfl⟩
      · exact ⟨hS a ha, by ext y; simp [hf a, or_comm]⟩
  have hfix : (S.filter fun x ↦ f x = x).card = (I.filter fun P ↦ P.card = 1).card :=
    Finset.card_bij (fun x _ ↦ ({x, f x} : Finset α))
      (fun x hx ↦ let ⟨hxS, hfx⟩ := Finset.mem_filter.mp hx
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxS, by simp [hfx]⟩)
      (fun a ha b hb hab ↦ by
        simp only [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2,
          Finset.pair_eq_singleton, Finset.singleton_inj] at hab; exact hab)
      (fun P hP ↦ by
        obtain ⟨hPimg, hP1⟩ := Finset.mem_filter.mp hP
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hPimg
        have hfa : f a = a := by by_contra hne; rw [Finset.card_pair (Ne.symm hne)] at hP1; omega
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hfa⟩, rfl⟩)
  have h2 : ∑ P ∈ I, (2 - P.card) = (I.filter fun P ↦ P.card = 1).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hP
    by_cases hfa : f a = a
    · simp [hfa]
    · rw [Finset.card_pair (Ne.symm hfa)]; simp
  have hsum : (∑ P ∈ I, P.card) + (∑ P ∈ I, (2 - P.card)) = 2 * I.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ P ∈ I, (P.card + (2 - P.card))
        = ∑ _P ∈ I, 2 := Finset.sum_congr rfl fun P hP ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hP; exact Nat.add_sub_of_le Finset.card_le_two
      _ = 2 * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1, hfix, ← h2, hsum]

/-- Integer-difference form `s = 2 * K - N` of `card_add_card_fixedPoints_eq_two_mul_pair_image`. -/
theorem card_fixedPoints_eq_two_mul_pair_image_sub {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α) (hf : Function.Involutive f) (hS : ∀ x ∈ S, f x ∈ S) :
    (S.filter fun x ↦ f x = x).card =
      2 * (S.image fun x ↦ ({x, f x} : Finset α)).card - S.card := by
  have := card_add_card_fixedPoints_eq_two_mul_pair_image S f hf hS; omega

namespace SignedChordDiagram
variable {k : ℕ}
/-- The duality involution extended to all `SignedChordDiagram k` (`dualCanonical` on one-cycle
diagrams, identity otherwise). -/
noncomputable def dualCanonicalOrId (D : SignedChordDiagram k) : SignedChordDiagram k :=
  if hD : D.IsOneCycle then D.dualCanonical hD else D

/-- Definitional expansion of `SignedChordDiagram.dualCanonicalOrId`. -/
theorem dualCanonicalOrId_def (D : SignedChordDiagram k) :
    D.dualCanonicalOrId = if hD : D.IsOneCycle then D.dualCanonical hD else D := by
  rw [dualCanonicalOrId]

/-- Evaluation of `dualCanonicalOrId` on a one-cycle diagram. -/
@[simp, grind =] theorem dualCanonicalOrId_of_isOneCycle {D : SignedChordDiagram k}
    (hD : D.IsOneCycle) : D.dualCanonicalOrId = D.dualCanonical hD := by
  rw [dualCanonicalOrId, dite_eq_left hD]

/-- Evaluation of `dualCanonicalOrId` outside `IsOneCycle`. -/
@[simp] theorem dualCanonicalOrId_of_not_isOneCycle {D : SignedChordDiagram k}
    (hD : ¬ D.IsOneCycle) : D.dualCanonicalOrId = D := by
  rw [dualCanonicalOrId, dite_eq_right hD]

/-- Number of undirected boundary cycles (faces of the cellular embedding of the `k`-petal
bouquet determined by `D`): `1` for `k = 0`, and `orbitCount D.stepPerm / 2` for `0 < k`. -/
noncomputable def boundaryCycleCount (D : SignedChordDiagram k) : ℕ :=
  if k = 0 then 1 else orbitCount D.stepPerm / 2

/-- Definitional expansion of `SignedChordDiagram.boundaryCycleCount`. -/
theorem boundaryCycleCount_def (D : SignedChordDiagram k) :
    D.boundaryCycleCount = if k = 0 then 1 else orbitCount D.stepPerm / 2 := by
  rw [boundaryCycleCount]

/-- For `k = 0`, the empty chord diagram has `1` boundary cycle. -/
@[simp] theorem boundaryCycleCount_zero (D : SignedChordDiagram 0) :
    D.boundaryCycleCount = 1 := by
  simp [boundaryCycleCount]

/-- The permutation `D.stepPerm` has an even number of directed orbits because `flagArcFlip k`
acts freely as a fixed-point-free involution pairing every orbit with its reverse. -/
theorem even_orbitCount_stepPerm (D : SignedChordDiagram k) :
    Even (orbitCount D.stepPerm) := by
  classical
  set Q := Quotient (Equiv.Perm.SameCycle.setoid D.stepPerm)
  set ι : Q → Q := Quotient.lift (fun x ↦ Quotient.mk _ ((flagArcFlip k).val x))
    (fun _ _ h ↦ Quotient.sound ((sameCycle_arcFlip_iff D _ _).mpr h))
  have hinv : Function.Involutive ι := fun q ↦ Quotient.inductionOn q fun x ↦ by
    change Quotient.mk _ ((flagArcFlip k).val ((flagArcFlip k).val x)) = Quotient.mk _ x
    rw [(flagArcFlip k).apply_apply]
  have hfix : ∀ q : Q, ι q ≠ q := fun q ↦ Quotient.inductionOn q fun x h ↦
    D.flagChordFlip.prop.not_sameCycle_self_apply (flagArcFlip k).prop x (Quotient.exact h).symm
  have hstat := card_add_card_fixedPoints_eq_two_mul_pair_image (Finset.univ : Finset Q) ι hinv
    (fun _ _ ↦ Finset.mem_univ _)
  have hfilt : (Finset.univ.filter fun q : Q ↦ ι q = q) = ∅ := by
    ext q; simp [hfix q]
  rw [hfilt, Finset.card_empty, add_zero, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← orbitCount_def] at hstat
  exact ⟨(Finset.univ.image fun q : Q ↦ ({q, ι q} : Finset Q)).card, by omega⟩

/-- Exact product relation guarding the `ℕ` division in `boundaryCycleCount`: for `0 < k`,
`2 * D.boundaryCycleCount = orbitCount D.stepPerm`. -/
theorem two_mul_boundaryCycleCount {D : SignedChordDiagram k} (hk : 0 < k) :
    2 * D.boundaryCycleCount = orbitCount D.stepPerm := by
  rw [boundaryCycleCount, ite_eq_right (Nat.ne_of_gt hk)]
  obtain ⟨m, hm⟩ := even_orbitCount_stepPerm D
  omega

/-- A signed chord diagram `D` is one-cycle iff it has exactly one undirected boundary cycle
(face): `D.IsOneCycle ↔ D.boundaryCycleCount = 1`. -/
theorem isOneCycle_iff_boundaryCycleCount (D : SignedChordDiagram k) :
    D.IsOneCycle ↔ D.boundaryCycleCount = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [isOneCycle_iff]
  · have h2 := two_mul_boundaryCycleCount (D := D) hk
    rw [isOneCycle_iff_orbitCount hk]
    omega

/-- Euler-characteristic characterization of one-cycle diagrams on the cellular bouquet
embedding ($V = 1$, $E = k$, $F = \mathrm{boundaryCycleCount}(D)$):
`1 - k + F = 2 - k` (i.e. a single face) iff `D.IsOneCycle`. -/
theorem eulerChar_bouquet_iff_isOneCycle (D : SignedChordDiagram k) :
    (1 - (k : ℤ) + (D.boundaryCycleCount : ℤ) = 2 - (k : ℤ)) ↔ D.IsOneCycle := by
  rw [isOneCycle_iff_boundaryCycleCount]; omega

/-- **Self-dual counting identity (`s = 2K - N`)** on any finset `S` of canonical one-cycle signed
chord diagrams closed under `dualCanonical`. -/
theorem selfDual_count_eq (S : Finset (SignedChordDiagram k))
    (h1 : ∀ D ∈ S, D.IsOneCycle) (hcan : ∀ D ∈ S, D.canonicalForm = D)
    (hclosed : ∀ D (hD : D ∈ S), D.dualCanonical (h1 D hD) ∈ S) :
    S.card + (S.filter fun D ↦ D.dualCanonicalOrId = D).card =
      2 * (S.image fun D ↦ ({D, D.dualCanonicalOrId} : Finset (SignedChordDiagram k))).card := by
  classical
  set f : SignedChordDiagram k → SignedChordDiagram k := fun D ↦
    if D ∈ S then D.dualCanonicalOrId else D
  have hmem' (D : SignedChordDiagram k) (hD : D ∈ S) : D.dualCanonicalOrId ∈ S := by
    simpa only [dualCanonicalOrId, dite_eq_left (h1 D hD)] using hclosed D hD
  have hf : Function.Involutive f := fun D ↦ by
    by_cases hD : D ∈ S
    · rw [show f D = D.dualCanonicalOrId from ite_eq_left hD,
        show f D.dualCanonicalOrId = D.dualCanonicalOrId.dualCanonicalOrId from
          ite_eq_left (hmem' D hD)]
      simp only [dualCanonicalOrId, dite_eq_left (h1 D hD), dite_eq_left (h1 _ (hclosed D hD)),
        dualCanonical_dualCanonical, hcan D hD]
    · simp only [f, ite_eq_right hD]
  have hstat := card_add_card_fixedPoints_eq_two_mul_pair_image S f hf
    (fun D hD ↦ by simp only [f, ite_eq_left hD]; exact hmem' D hD)
  rwa [show (S.filter fun D ↦ f D = D) = (S.filter fun D ↦ D.dualCanonicalOrId = D) by
      ext D; simp only [Finset.mem_filter, f]; exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, by simpa [h] using h'⟩,
        fun ⟨h, h'⟩ ↦ ⟨h, by simpa [h] using h'⟩⟩,
    show (S.image fun D ↦ ({D, f D} : Finset _)) =
        (S.image fun D ↦ ({D, D.dualCanonicalOrId} : Finset _)) from
      Finset.image_congr fun D hD ↦ by simp only [f, ite_eq_left (show D ∈ S from hD)]] at hstat

end SignedChordDiagram
end TauCeti
