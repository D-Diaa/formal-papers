module

public import PaperLib.Algebra.Quandle.Composition
public import Mathlib.Data.Set.Card

/-!
# Almost Latin Shelves and Quandles

This module defines the `m`-almost Latin condition for shelves and quandles (`Shelf.IsAlmostLatin`)
via point stabilizers `Shelf.pointStabilizer a = {x : X | x ◃ a = a}`, establishes invariance
under shelf equivalences, proves base and sharpness results, and characterizes `1`-almost Latin
quandles as precisely the Latin quandles (`Quandle.isAlmostLatin_one_iff_isLatin`).

## Main declarations
- `Shelf.pointStabilizer`, `Shelf.pointStabilizer_def`, `Shelf.mem_pointStabilizer_iff`:
  the point stabilizer `{x : X | x ◃ a = a}` of an element `a` in a shelf `X`.
- `Shelf.IsAlmostLatin`, `Shelf.isAlmostLatin_def`, `Shelf.isAlmostLatin_iff`:
  a shelf `X` is `m`-almost Latin (`1 ≤ m`) when every `Shelf.pointStabilizer a` is finite of
  cardinality `m` and every equation `x ◃ a = b` with `b ∉ Shelf.pointStabilizer a` has a unique
  solution.
- `Shelf.IsAlmostLatin.of_equiv`, `Shelf.isAlmostLatin_congr`:
  transfer and invariance of `Shelf.IsAlmostLatin` along shelf equivalences `X ≃◃ Y`.
- `Shelf.not_isAlmostLatin_zero`, `Shelf.isAlmostLatin_trivial_fin`:
  refutation of `0`-almost Latin shelves and sharpness witness `Shelf.Trivial (Fin m)` for
  `1 ≤ m`.
- `Quandle.isAlmostLatin_one_iff_isLatin`, `Quandle.witness_isAlmostLatin_one_dihedral_three`:
  equivalence between `Shelf.IsAlmostLatin 1 X` and `Shelf.IsLatin X` for quandles `X`, together
  with the non-trivial witness `Quandle.Dihedral 3`.

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped Quandles

namespace Shelf

/-- The point stabilizer `{x : X | x ◃ a = a}` of an element `a` in a shelf `X`. -/
def pointStabilizer {X : Type*} [Shelf X] (a : X) : Set X :=
  {x : X | x ◃ a = a}

/-- Definitional unfolding of `Shelf.pointStabilizer`. -/
theorem pointStabilizer_def {X : Type*} [Shelf X] (a : X) :
    pointStabilizer a = {x : X | x ◃ a = a} := by rfl

/-- Membership criterion for `Shelf.pointStabilizer`. -/
@[simp, grind =] theorem mem_pointStabilizer_iff {X : Type*} [Shelf X] {a x : X} :
    x ∈ pointStabilizer a ↔ x ◃ a = a := by rfl

/-- A shelf `X` is `m`-almost Latin if `1 ≤ m`, every point stabilizer `Shelf.pointStabilizer a`
is finite of cardinality `m`, and for every `b ∉ Shelf.pointStabilizer a` the equation
`x ◃ a = b` has a unique solution `x : X`. -/
def IsAlmostLatin (m : ℕ) (X : Type*) [Shelf X] : Prop :=
  1 ≤ m ∧
    (∀ a : X, (pointStabilizer a).Finite ∧ (pointStabilizer a).ncard = m) ∧
      (∀ a : X, ∀ b ∉ pointStabilizer a, ∃! x : X, x ◃ a = b)

/-- Definitional unfolding of `Shelf.IsAlmostLatin`. -/
theorem isAlmostLatin_def (m : ℕ) (X : Type*) [Shelf X] :
    IsAlmostLatin m X =
      (1 ≤ m ∧
        (∀ a : X, (pointStabilizer a).Finite ∧ (pointStabilizer a).ncard = m) ∧
          (∀ a : X, ∀ b ∉ pointStabilizer a, ∃! x : X, x ◃ a = b)) := by rfl

/-- Characterization of `Shelf.IsAlmostLatin m X`. -/
theorem isAlmostLatin_iff {m : ℕ} {X : Type*} [Shelf X] :
    IsAlmostLatin m X ↔
      1 ≤ m ∧
        (∀ a : X, (pointStabilizer a).Finite ∧ (pointStabilizer a).ncard = m) ∧
          (∀ a : X, ∀ b ∉ pointStabilizer a, ∃! x : X, x ◃ a = b) := by rfl

private theorem pointStabilizer_image_equiv {X Y : Type*} [Shelf X] [Shelf Y]
    (e : X ≃◃ Y) (c : Y) :
    pointStabilizer c = e '' pointStabilizer (e.symm c) := by
  ext y
  simp only [mem_pointStabilizer_iff, Set.mem_image]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply e.injective
    rw [e.map_act, e.apply_symm_apply, e.apply_symm_apply, hy]
  · rintro ⟨x, hx, rfl⟩
    rw [← e.apply_symm_apply c, ← e.map_act, hx]

/-- Being `m`-almost Latin transfers along a shelf equivalence. -/
theorem IsAlmostLatin.of_equiv {m : ℕ} {X Y : Type*} [Shelf X] [Shelf Y]
    (h : IsAlmostLatin m X) (e : X ≃◃ Y) : IsAlmostLatin m Y := by
  obtain ⟨hm, hcard, huniq⟩ := isAlmostLatin_iff.mp h
  refine isAlmostLatin_iff.mpr ⟨hm, fun c ↦ ?_, fun c d hd ↦ ?_⟩
  · rw [pointStabilizer_image_equiv e c]
    obtain ⟨hfin, hncard⟩ := hcard (e.symm c)
    exact ⟨hfin.image e, (Set.ncard_image_of_injective _ e.injective).trans hncard⟩
  · have hb : e.symm d ∉ pointStabilizer (e.symm c) := by
      intro hmem
      apply hd
      rw [mem_pointStabilizer_iff] at hmem ⊢
      calc d ◃ c = e (e.symm d) ◃ e (e.symm c) := by simp
        _ = e (e.symm d ◃ e.symm c) := (e.map_act _ _).symm
        _ = e (e.symm c) := congrArg e hmem
        _ = c := e.apply_symm_apply c
    obtain ⟨x, hx, hxuniq⟩ := huniq (e.symm c) (e.symm d) hb
    refine ⟨e x, ?_, fun y hy ↦ ?_⟩
    · calc e x ◃ c = e x ◃ e (e.symm c) := by rw [e.apply_symm_apply]
        _ = e (x ◃ e.symm c) := (e.map_act _ _).symm
        _ = e (e.symm d) := congrArg e hx
        _ = d := e.apply_symm_apply d
    · apply e.symm.injective
      rw [e.symm_apply_apply]
      apply hxuniq
      calc e.symm y ◃ e.symm c = e.symm (y ◃ c) := (e.symm.map_act y c).symm
        _ = e.symm d := congrArg e.symm hy

/-- Being `m`-almost Latin is invariant under shelf equivalence. -/
theorem isAlmostLatin_congr {m : ℕ} {X Y : Type*} [Shelf X] [Shelf Y]
    (e : X ≃◃ Y) : IsAlmostLatin m X ↔ IsAlmostLatin m Y :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- No shelf is `0`-almost Latin, since `IsAlmostLatin m X` requires `1 ≤ m`. -/
theorem not_isAlmostLatin_zero {X : Type*} [Shelf X] : ¬ IsAlmostLatin 0 X := by
  intro h
  exact Nat.not_succ_le_zero 0 h.1

/-- For every `m ≥ 1`, the trivial quandle `Shelf.Trivial (Fin m)` is `m`-almost Latin. -/
theorem isAlmostLatin_trivial_fin {m : ℕ} (hm : 1 ≤ m) :
    IsAlmostLatin m (Trivial (Fin m)) := by
  refine isAlmostLatin_iff.mpr ⟨hm, fun a ↦ ?_, fun a b hb ↦ ?_⟩
  · have hstab : pointStabilizer a = Set.univ := by
      ext x
      simp [Trivial.act_eq]
    rw [hstab]
    refine ⟨Set.finite_univ, ?_⟩
    rw [Set.ncard_univ]
    exact (Nat.card_congr (Trivial.equiv (Fin m))).trans (Nat.card_fin m)
  · exfalso
    apply hb
    simp [Trivial.act_eq]

end Shelf

namespace Quandle

/-- A quandle `X` is `1`-almost Latin if and only if it is Latin (`Shelf.IsLatin X`). -/
theorem isAlmostLatin_one_iff_isLatin {X : Type*} [Quandle X] :
    Shelf.IsAlmostLatin 1 X ↔ Shelf.IsLatin X := by
  rw [Shelf.isAlmostLatin_iff, Shelf.isLatin_iff]
  constructor
  · rintro ⟨_, hcard, huniq⟩ a
    obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp (hcard a).2
    have ha : a ∈ Shelf.pointStabilizer a := Shelf.mem_pointStabilizer_iff.mpr Quandle.fix
    rw [hc, Set.mem_singleton_iff] at ha
    have hstab : Shelf.pointStabilizer a = {a} := ha ▸ hc
    refine ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
    · by_cases hbx : x ◃ a = a
      · have hx : x = a :=
          Set.mem_singleton_iff.mp (hstab ▸ Shelf.mem_pointStabilizer_iff.mpr hbx)
        have hy : y = a :=
          Set.mem_singleton_iff.mp (hstab ▸ Shelf.mem_pointStabilizer_iff.mpr (hxy.symm.trans hbx))
        exact hx.trans hy.symm
      · have hb : (x ◃ a) ∉ Shelf.pointStabilizer a :=
          fun h ↦ hbx (Set.mem_singleton_iff.mp (hstab ▸ h))
        obtain ⟨z, _, hzuniq⟩ := huniq a (x ◃ a) hb
        exact (hzuniq x rfl).trans (hzuniq y hxy.symm).symm
    · by_cases hba : b = a
      · exact ⟨a, hba ▸ Quandle.fix⟩
      · obtain ⟨x, hx, _⟩ := huniq a b (fun hb ↦ hba (Set.mem_singleton_iff.mp (hstab ▸ hb)))
        exact ⟨x, hx⟩
  · intro hLat
    refine ⟨le_rfl, fun a ↦ ?_, fun a b _ ↦ (hLat a).existsUnique b⟩
    have hstab : Shelf.pointStabilizer a = {a} := by
      ext x
      simp only [Shelf.mem_pointStabilizer_iff, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ (hLat a).injective (hx.trans Quandle.fix.symm), fun hx ↦ hx ▸ Quandle.fix⟩
    rw [hstab]
    exact ⟨Set.finite_singleton a, Set.ncard_singleton a⟩

/-- `Quandle.Dihedral 3` is `1`-almost Latin. -/
theorem witness_isAlmostLatin_one_dihedral_three :
    Shelf.IsAlmostLatin 1 (Dihedral 3) :=
  isAlmostLatin_one_iff_isLatin.mpr isLatin_dihedral_three

end Quandle
