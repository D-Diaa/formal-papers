module

public import PaperLib.Combinatorics.PlanePermutation.Basic
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision

/-!
# Doubling Construction and Associated Uncolored Ribbon Graph

Given a plane permutation `P = (s, π)` on a type `α`, its **doubled plane permutation**
`P.doubled = (P.doubledS, P.doubledPi)` on `α ⊕ α` inserts a barred copy `Sum.inr x` immediately
after each unbarred element `Sum.inl x` in the cycle order of `P.s`, and pairs `P.π` on the left
summand with `P.doubledPiBar = P.π⁻¹ * P.s` on the right summand. Its diagonal
`P.doubled.diagonal` swaps `Sum.inl (P.π x)` with `Sum.inr x` and is unconditionally a
fixed-point-free involution (`TauCeti.IsPerfectMatching`).

When `α` is finite, `(α ⊕ α, P.doubledPi, P.doubled.diagonal)` defines a canonical uncolored
ribbon graph `P.toRibbonGraph : PaperLib.RibbonGraph` with `orbitCount P.π + orbitCount P.diagonal`
vertices, `Fintype.card α` edges, and `orbitCount P.s` faces. Whenever `P.IsSingleCycle`,
`P.toRibbonGraph` is connected with `1` face and satisfies the Euler–Poincaré genus identity
`2 * g = Fintype.card α + 1 - orbitCount P.π - orbitCount P.diagonal`.

## Main declarations

* `PlanePerm.doubledS`, `PlanePerm.doubledPiBar`, `PlanePerm.doubledPi`, `PlanePerm.doubled`:
  the doubling construction `(ŝ, π̂)` on `α ⊕ α`.
* `PlanePerm.isPerfectMatching_diagonal_doubled`: `P.doubled.diagonal` is a fixed-point-free
  involution swapping `Sum.inl (P.π x)` and `Sum.inr x`.
* `PlanePerm.doubledPiBar_eq_conj_diagonal`, `PlanePerm.π_apply_doubledPiBar`,
  `PlanePerm.doubledSOrbitEquiv`, `PlanePerm.orbitCount_doubledS`,
  `PlanePerm.isSingleCycle_doubled_iff`, `PlanePerm.orbitCount_doubledPiBar`,
  `PlanePerm.orbitCount_doubledPi`: conjugacy and orbit-count conservation under doubling.
* `PlanePerm.toRibbonGraph`: canonical `PaperLib.RibbonGraph` attached to a finite plane
  permutation, with cell counts (`PlanePerm.vertexCount_toRibbonGraph`,
  `PlanePerm.edgeCount_toRibbonGraph`, `PlanePerm.faceCount_toRibbonGraph`), Euler characteristic
  (`PlanePerm.eulerChar_toRibbonGraph`), connectedness
  (`PlanePerm.IsSingleCycle.isConnected_toRibbonGraph`), and genus formulas
  (`PlanePerm.IsSingleCycle.two_sub_two_mul_genus_toRibbonGraph`,
  `PlanePerm.IsSingleCycle.two_mul_genus_toRibbonGraph_eq`,
  `PlanePerm.IsSingleCycle.two_mul_genus_toRibbonGraph_eq_of_orbitCount_diagonal`).
* `halfShiftPermFinSix`, `halfShiftPlanePermFinSix`, `genus_toRibbonGraph_halfShift`,
  `not_isConnected_toRibbonGraph_one_fin_three`: concrete `Fin 6` genus-`1` example and `Fin 3`
  sharpness witness showing connectedness can fail without `PlanePerm.IsSingleCycle`.
-/

public section

open PaperLib
namespace PlanePerm

section Doubling

variable {α : Type*}

/-- The doubled top-row permutation `ŝ` on `α ⊕ α`, inserting `Sum.inr x` immediately after
`Sum.inl x` in the cycle order of `P.s`. -/
@[expose] def doubledS (P : PlanePerm α) : Equiv.Perm (α ⊕ α) where
  toFun
    | Sum.inl x => Sum.inr x
    | Sum.inr x => Sum.inl (P.s x)
  invFun
    | Sum.inl y => Sum.inr (P.s⁻¹ y)
    | Sum.inr x => Sum.inl x
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr x => congrArg Sum.inr (P.s.symm_apply_apply x)
  right_inv
    | Sum.inl y => congrArg Sum.inl (P.s.apply_symm_apply y)
    | Sum.inr _ => rfl

/-- Definitional characterization of `PlanePerm.doubledS`. -/
theorem doubledS_def (P : PlanePerm α) :
    (P.doubledS : α ⊕ α → α ⊕ α) = Sum.elim Sum.inr (fun x ↦ Sum.inl (P.s x)) := by
  funext u
  cases u <;> rfl

/-- On an unbarred element `Sum.inl x`, `P.doubledS` evaluates to `Sum.inr x`. -/
@[simp, grind =]
theorem doubledS_inl (P : PlanePerm α) (x : α) : P.doubledS (Sum.inl x) = Sum.inr x :=
  (rfl)

/-- On a barred element `Sum.inr x`, `P.doubledS` evaluates to `Sum.inl (P.s x)`. -/
@[simp, grind =]
theorem doubledS_inr (P : PlanePerm α) (x : α) : P.doubledS (Sum.inr x) = Sum.inl (P.s x) :=
  (rfl)

/-- On an unbarred element `Sum.inl y`, `P.doubledS.symm` evaluates to `Sum.inr (P.s⁻¹ y)`. -/
@[simp, grind =]
theorem doubledS_symm_inl (P : PlanePerm α) (y : α) :
    P.doubledS.symm (Sum.inl y) = Sum.inr (P.s⁻¹ y) :=
  (rfl)

/-- On a barred element `Sum.inr x`, `P.doubledS.symm` evaluates to `Sum.inl x`. -/
@[simp, grind =]
theorem doubledS_symm_inr (P : PlanePerm α) (x : α) :
    P.doubledS.symm (Sum.inr x) = Sum.inl x :=
  (rfl)

/-- The barred bottom-row permutation `P.π⁻¹ * P.s` on `α`. -/
@[expose] def doubledPiBar (P : PlanePerm α) : Equiv.Perm α :=
  P.π⁻¹ * P.s

/-- Definitional characterization of `PlanePerm.doubledPiBar`. -/
theorem doubledPiBar_def (P : PlanePerm α) : P.doubledPiBar = P.π⁻¹ * P.s :=
  (rfl)

/-- Pointwise evaluation of `P.doubledPiBar`. -/
@[simp, grind =]
theorem doubledPiBar_apply (P : PlanePerm α) (x : α) : P.doubledPiBar x = P.π⁻¹ (P.s x) :=
  (rfl)

/-- Pointwise evaluation of `P.doubledPiBar.symm`. -/
@[simp, grind =]
theorem doubledPiBar_symm_apply (P : PlanePerm α) (x : α) :
    P.doubledPiBar.symm x = P.s⁻¹ (P.π x) :=
  (rfl)

/-- The doubled bottom-row permutation `Equiv.Perm.sumCongr P.π P.doubledPiBar` on `α ⊕ α`. -/
@[expose] def doubledPi (P : PlanePerm α) : Equiv.Perm (α ⊕ α) :=
  Equiv.Perm.sumCongr P.π P.doubledPiBar

/-- Definitional characterization of `PlanePerm.doubledPi`. -/
theorem doubledPi_def (P : PlanePerm α) :
    P.doubledPi = Equiv.Perm.sumCongr P.π P.doubledPiBar :=
  (rfl)

/-- On `Sum.inl x`, `P.doubledPi` acts as `P.π`. -/
@[simp, grind =]
theorem doubledPi_inl (P : PlanePerm α) (x : α) : P.doubledPi (Sum.inl x) = Sum.inl (P.π x) :=
  (rfl)

/-- On `Sum.inr x`, `P.doubledPi` acts as `P.doubledPiBar`. -/
@[simp, grind =]
theorem doubledPi_inr (P : PlanePerm α) (x : α) :
    P.doubledPi (Sum.inr x) = Sum.inr (P.doubledPiBar x) :=
  (rfl)

/-- On `Sum.inl x`, `P.doubledPi.symm` acts as `P.π⁻¹`. -/
@[simp, grind =]
theorem doubledPi_symm_inl (P : PlanePerm α) (x : α) :
    P.doubledPi.symm (Sum.inl x) = Sum.inl (P.π⁻¹ x) :=
  (rfl)

/-- On `Sum.inr x`, `P.doubledPi.symm` acts as `P.doubledPiBar.symm`. -/
@[simp, grind =]
theorem doubledPi_symm_inr (P : PlanePerm α) (x : α) :
    P.doubledPi.symm (Sum.inr x) = Sum.inr (P.doubledPiBar.symm x) :=
  (rfl)

/-- The **doubled plane permutation** `⟨P.doubledS, P.doubledPi⟩` on `α ⊕ α`. -/
@[expose] def doubled (P : PlanePerm α) : PlanePerm (α ⊕ α) where
  s := P.doubledS
  π := P.doubledPi

/-- Definitional characterization of `PlanePerm.doubled`. -/
theorem doubled_def (P : PlanePerm α) : P.doubled = ⟨P.doubledS, P.doubledPi⟩ :=
  (rfl)

/-- The top-row permutation of `P.doubled` is `P.doubledS`. -/
@[simp, grind =]
theorem doubled_s (P : PlanePerm α) : P.doubled.s = P.doubledS :=
  (rfl)

/-- The bottom-row permutation of `P.doubled` is `P.doubledPi`. -/
@[simp, grind =]
theorem doubled_π (P : PlanePerm α) : P.doubled.π = P.doubledPi :=
  (rfl)

/-- On `Sum.inl x`, the diagonal of `P.doubled` evaluates to `Sum.inr (P.π⁻¹ x)`. -/
@[grind =]
theorem diagonal_doubled_inl (P : PlanePerm α) (x : α) :
    P.doubled.diagonal (Sum.inl x) = Sum.inr (P.π⁻¹ x) :=
  (rfl)

/-- On `Sum.inl (P.π x)`, the diagonal of `P.doubled` evaluates to `Sum.inr x`. -/
@[grind =]
theorem diagonal_doubled_inl_π (P : PlanePerm α) (x : α) :
    P.doubled.diagonal (Sum.inl (P.π x)) = Sum.inr x := by
  rw [diagonal_doubled_inl]
  simp

/-- On `Sum.inr x`, the diagonal of `P.doubled` evaluates to `Sum.inl (P.π x)`. -/
@[grind =]
theorem diagonal_doubled_inr (P : PlanePerm α) (x : α) :
    P.doubled.diagonal (Sum.inr x) = Sum.inl (P.π x) := by
  rw [diagonal_apply, doubled_s, doubled_π, Equiv.Perm.inv_def, doubledPi_symm_inr, doubledS_inr,
    doubledPiBar_symm_apply]
  simp

/-- For every plane permutation `P`, the diagonal of `P.doubled` is a fixed-point-free involution
(`TauCeti.IsPerfectMatching`) on `α ⊕ α`. -/
theorem isPerfectMatching_diagonal_doubled (P : PlanePerm α) :
    TauCeti.IsPerfectMatching P.doubled.diagonal := by
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · cases u with
    | inl x =>
      rw [diagonal_doubled_inl, diagonal_doubled_inr]
      simp
    | inr x =>
      rw [diagonal_doubled_inr, diagonal_doubled_inl_π]
  · cases u with
    | inl x =>
      rw [diagonal_doubled_inl]
      exact Sum.inr_ne_inl
    | inr x =>
      rw [diagonal_doubled_inr]
      exact Sum.inl_ne_inr

/-! ### Conjugacy and orbit-count conservation under doubling -/

/-- The barred bottom-row permutation is conjugate to `P.diagonal` via `P.π`:
`P.doubledPiBar = P.π⁻¹ * P.diagonal * P.π`. -/
theorem doubledPiBar_eq_conj_diagonal (P : PlanePerm α) :
    P.doubledPiBar = P.π⁻¹ * P.diagonal * P.π := by
  rw [doubledPiBar_def, diagonal_def, mul_assoc P.π⁻¹, mul_assoc P.s, inv_mul_cancel, mul_one]

/-- Conjugacy relation `P.π (P.doubledPiBar x) = P.diagonal (P.π x)`. -/
theorem π_apply_doubledPiBar (P : PlanePerm α) (x : α) :
    P.π (P.doubledPiBar x) = P.diagonal (P.π x) := by
  rw [doubledPiBar_apply, diagonal_apply_π]
  simp

private theorem doubledS_sq (P : PlanePerm α) :
    P.doubledS ^ 2 = Equiv.Perm.sumCongr P.s P.s := by
  ext u
  cases u <;> simp [pow_two]

private theorem doubledS_zpow_two_mul (P : PlanePerm α) (k : ℤ) :
    P.doubledS ^ (2 * k) = Equiv.Perm.sumCongr (P.s ^ k) (P.s ^ k) := by
  rw [zpow_mul, zpow_two, ← pow_two, doubledS_sq, Equiv.Perm.sumCongr_zpow]

private theorem doubledS_zpow_two_mul_add_one (P : PlanePerm α) (k : ℤ) (x : α) :
    (P.doubledS ^ (2 * k + 1)) (Sum.inl x) = Sum.inr ((P.s ^ k) x) := by
  rw [add_comm (2 * k) 1, zpow_one_add, Equiv.Perm.mul_apply, doubledS_zpow_two_mul]
  rfl

private theorem sameCycle_doubledS_inl_inr (P : PlanePerm α) (x : α) :
    P.doubledS.SameCycle (Sum.inl x) (Sum.inr x) :=
  ⟨1, by simp⟩

private theorem sameCycle_doubledS_inl_inl_iff (P : PlanePerm α) (x y : α) :
    P.doubledS.SameCycle (Sum.inl x) (Sum.inl y) ↔ P.s.SameCycle x y := by
  constructor
  · rintro ⟨m, hm⟩
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, doubledS_zpow_two_mul] at hm
      exact ⟨k, Sum.inl.inj hm⟩
    · rw [doubledS_zpow_two_mul_add_one] at hm
      exact nomatch hm
  · rintro ⟨k, rfl⟩
    refine ⟨2 * k, ?_⟩
    rw [doubledS_zpow_two_mul]
    rfl

private theorem sameCycle_doubledS_iff (P : PlanePerm α) (u v : α ⊕ α) :
    P.doubledS.SameCycle u v ↔ P.s.SameCycle (Sum.elim id id u) (Sum.elim id id v) := by
  cases u with
  | inl x =>
    cases v with
    | inl y => exact P.sameCycle_doubledS_inl_inl_iff x y
    | inr y =>
      constructor
      · intro h
        exact (P.sameCycle_doubledS_inl_inl_iff x y).mp
          (h.trans (P.sameCycle_doubledS_inl_inr y).symm)
      · intro h
        exact ((P.sameCycle_doubledS_inl_inl_iff x y).mpr h).trans
          (P.sameCycle_doubledS_inl_inr y)
  | inr x =>
    cases v with
    | inl y =>
      constructor
      · intro h
        exact (P.sameCycle_doubledS_inl_inl_iff x y).mp
          ((P.sameCycle_doubledS_inl_inr x).trans h)
      · intro h
        exact (P.sameCycle_doubledS_inl_inr x).symm.trans
          ((P.sameCycle_doubledS_inl_inl_iff x y).mpr h)
    | inr y =>
      constructor
      · intro h
        exact (P.sameCycle_doubledS_inl_inl_iff x y).mp
          (((P.sameCycle_doubledS_inl_inr x).trans h).trans
            (P.sameCycle_doubledS_inl_inr y).symm)
      · intro h
        exact ((P.sameCycle_doubledS_inl_inr x).symm.trans
          ((P.sameCycle_doubledS_inl_inl_iff x y).mpr h)).trans
            (P.sameCycle_doubledS_inl_inr y)

/-- Canonical equivalence between the cycle quotient of `P.doubledS` on `α ⊕ α` and the cycle
quotient of `P.s` on `α`, collapsing each pair `{Sum.inl x, Sum.inr x}`. -/
def doubledSOrbitEquiv (P : PlanePerm α) :
    Quotient (Equiv.Perm.SameCycle.setoid P.doubledS) ≃
      Quotient (Equiv.Perm.SameCycle.setoid P.s) where
  toFun := Quotient.lift (fun u ↦ Quotient.mk _ (Sum.elim id id u)) fun _ _ h ↦
    Quotient.sound ((P.sameCycle_doubledS_iff _ _).mp h)
  invFun := Quotient.lift (fun x ↦ Quotient.mk _ (Sum.inl x)) fun x y h ↦
    Quotient.sound ((P.sameCycle_doubledS_inl_inl_iff x y).mpr h)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h u =>
      cases u with
      | inl x => rfl
      | inr x => exact Quotient.sound (P.sameCycle_doubledS_inl_inr x)
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h x => rfl

/-- `doubledSOrbitEquiv` sends the orbit of `Sum.inl x` to the orbit of `x`. -/
@[simp]
theorem doubledSOrbitEquiv_mk_inl (P : PlanePerm α) (x : α) :
    P.doubledSOrbitEquiv (Quotient.mk (Equiv.Perm.SameCycle.setoid P.doubledS) (Sum.inl x)) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid P.s) x :=
  (rfl)

/-- `doubledSOrbitEquiv` sends the orbit of `Sum.inr x` to the orbit of `x`. -/
@[simp]
theorem doubledSOrbitEquiv_mk_inr (P : PlanePerm α) (x : α) :
    P.doubledSOrbitEquiv (Quotient.mk (Equiv.Perm.SameCycle.setoid P.doubledS) (Sum.inr x)) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid P.s) x :=
  (rfl)

/-- The inverse of `doubledSOrbitEquiv` sends the orbit of `x` to the orbit of `Sum.inl x`. -/
@[simp]
theorem doubledSOrbitEquiv_symm_mk (P : PlanePerm α) (x : α) :
    P.doubledSOrbitEquiv.symm (Quotient.mk (Equiv.Perm.SameCycle.setoid P.s) x) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid P.doubledS) (Sum.inl x) :=
  (rfl)

/-- Unconditional orbit-count conservation for the doubled top-row permutation:
`TauCeti.orbitCount P.doubledS = TauCeti.orbitCount P.s`. -/
@[simp, grind =]
theorem orbitCount_doubledS (P : PlanePerm α) :
    TauCeti.orbitCount P.doubledS = TauCeti.orbitCount P.s := by
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  exact Nat.card_congr P.doubledSOrbitEquiv

/-- The doubled plane permutation `P.doubled` is single-cycle iff `P` is single-cycle. -/
theorem isSingleCycle_doubled_iff (P : PlanePerm α) :
    P.doubled.IsSingleCycle ↔ P.IsSingleCycle := by
  simp

/-- Doubling preserves the single-cycle condition. -/
theorem IsSingleCycle.doubled {P : PlanePerm α} (hP : P.IsSingleCycle) :
    P.doubled.IsSingleCycle :=
  P.isSingleCycle_doubled_iff.mpr hP

/-- Unconditional orbit-count conservation for the barred bottom-row restriction:
`TauCeti.orbitCount P.doubledPiBar = TauCeti.orbitCount P.diagonal`. -/
@[simp, grind =]
theorem orbitCount_doubledPiBar (P : PlanePerm α) :
    TauCeti.orbitCount P.doubledPiBar = TauCeti.orbitCount P.diagonal := by
  rw [doubledPiBar_def, diagonal_def, TauCeti.orbitCount_mul_comm]

/-- On a finite type `α`, the doubled bottom-row permutation has orbit count
`TauCeti.orbitCount P.π + TauCeti.orbitCount P.diagonal`. -/
@[simp, grind =]
theorem orbitCount_doubledPi [Finite α] (P : PlanePerm α) :
    TauCeti.orbitCount P.doubledPi = TauCeti.orbitCount P.π + TauCeti.orbitCount P.diagonal := by
  rw [doubledPi_def, Equiv.Perm.orbitCount_sumCongr, orbitCount_doubledPiBar]

end Doubling

/-! ### Associated uncolored ribbon graph -/

section AssociatedRibbonGraph

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- The **associated uncolored ribbon graph** of a plane permutation `P = (s, π)` on a finite type
`α`, with dart set `α ⊕ α`, vertex rotation `P.doubledPi`, and edge reversal
`P.doubled.diagonal`. -/
@[expose] def toRibbonGraph (P : PlanePerm α) : PaperLib.RibbonGraph.{u} where
  D := α ⊕ α
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := P.doubledPi
  edgeRev := P.doubled.diagonal
  isPerfectMatching_edgeRev := P.isPerfectMatching_diagonal_doubled

/-- Definitional characterization of `PlanePerm.toRibbonGraph`. -/
theorem toRibbonGraph_def (P : PlanePerm α) :
    P.toRibbonGraph =
      ⟨α ⊕ α, inferInstance, inferInstance, P.doubledPi, P.doubled.diagonal,
        P.isPerfectMatching_diagonal_doubled⟩ :=
  (rfl)

/-- The dart type of `P.toRibbonGraph` is `α ⊕ α`. -/
@[simp, grind =]
theorem toRibbonGraph_D (P : PlanePerm α) : P.toRibbonGraph.D = (α ⊕ α) :=
  (rfl)

/-- The vertex rotation of `P.toRibbonGraph` is `P.doubledPi`. -/
@[simp, grind =]
theorem toRibbonGraph_rot (P : PlanePerm α) : P.toRibbonGraph.rot = P.doubledPi :=
  (rfl)

/-- The edge reversal of `P.toRibbonGraph` is `P.doubled.diagonal`. -/
@[simp, grind =]
theorem toRibbonGraph_edgeRev (P : PlanePerm α) :
    P.toRibbonGraph.edgeRev = P.doubled.diagonal :=
  (rfl)

/-- The face permutation of `P.toRibbonGraph` is `P.doubledS⁻¹`. -/
@[simp, grind =]
theorem toRibbonGraph_facePerm (P : PlanePerm α) :
    P.toRibbonGraph.facePerm = P.doubledS⁻¹ := by
  rw [PaperLib.RibbonGraph.facePerm_def, toRibbonGraph_edgeRev, toRibbonGraph_rot]
  exact congrArg Inv.inv P.doubled.s_eq_diagonal_mul_π.symm

/-- The vertex count of `P.toRibbonGraph` is `orbitCount P.π + orbitCount P.diagonal`. -/
@[simp, grind =]
theorem vertexCount_toRibbonGraph (P : PlanePerm α) :
    P.toRibbonGraph.vertexCount = TauCeti.orbitCount P.π + TauCeti.orbitCount P.diagonal := by
  rw [PaperLib.RibbonGraph.vertexCount_eq_orbitCount]
  exact P.orbitCount_doubledPi

/-- The edge count of `P.toRibbonGraph` is `Fintype.card α`. -/
@[simp, grind =]
theorem edgeCount_toRibbonGraph (P : PlanePerm α) :
    P.toRibbonGraph.edgeCount = Fintype.card α := by
  have h2 : 2 * P.toRibbonGraph.edgeCount = Fintype.card (α ⊕ α) :=
    P.toRibbonGraph.two_mul_edgeCount
  rw [Fintype.card_sum] at h2
  omega

/-- The face count of `P.toRibbonGraph` is `TauCeti.orbitCount P.s`. -/
@[simp, grind =]
theorem faceCount_toRibbonGraph (P : PlanePerm α) :
    P.toRibbonGraph.faceCount = TauCeti.orbitCount P.s := by
  rw [PaperLib.RibbonGraph.faceCount_eq_orbitCount, toRibbonGraph_facePerm]
  exact (Equiv.Perm.orbitCount_inv P.doubledS).trans P.orbitCount_doubledS

/-- When `P` is single-cycle, `P.toRibbonGraph` has a single face. -/
theorem IsSingleCycle.faceCount_toRibbonGraph {P : PlanePerm α} (hP : P.IsSingleCycle) :
    P.toRibbonGraph.faceCount = 1 := by
  rw [P.faceCount_toRibbonGraph, P.isSingleCycle_def.mp hP]

/-- The Euler characteristic of `P.toRibbonGraph` is
`orbitCount P.π + orbitCount P.diagonal - card α + orbitCount P.s`. -/
theorem eulerChar_toRibbonGraph (P : PlanePerm α) :
    P.toRibbonGraph.eulerChar =
      (TauCeti.orbitCount P.π : ℤ) + (TauCeti.orbitCount P.diagonal : ℤ) -
        (Fintype.card α : ℤ) + (TauCeti.orbitCount P.s : ℤ) := by
  rw [PaperLib.RibbonGraph.eulerChar_def, vertexCount_toRibbonGraph, edgeCount_toRibbonGraph,
    faceCount_toRibbonGraph]
  push_cast
  omega

/-- When `P` is single-cycle, the Euler characteristic of `P.toRibbonGraph` is
`orbitCount P.π + orbitCount P.diagonal - card α + 1`. -/
theorem IsSingleCycle.eulerChar_toRibbonGraph {P : PlanePerm α} (hP : P.IsSingleCycle) :
    P.toRibbonGraph.eulerChar =
      (TauCeti.orbitCount P.π : ℤ) + (TauCeti.orbitCount P.diagonal : ℤ) -
        (Fintype.card α : ℤ) + 1 := by
  rw [P.eulerChar_toRibbonGraph, P.isSingleCycle_def.mp hP]
  rfl

/-- Every single-cycle plane permutation on a finite type produces a connected ribbon graph:
`P.doubledS = P.toRibbonGraph.edgeRev * P.toRibbonGraph.rot` lies in the monodromy group and
acts transitively on `α ⊕ α`. -/
theorem IsSingleCycle.isConnected_toRibbonGraph {P : PlanePerm α} (hP : P.IsSingleCycle) :
    P.toRibbonGraph.IsConnected := by
  have hne : Nonempty α := hP.nonempty
  have hneD : Nonempty P.toRibbonGraph.D := ⟨Sum.inl (Classical.choice hne)⟩
  have hmem : (P.doubledS : Equiv.Perm P.toRibbonGraph.D) ∈ P.toRibbonGraph.monodromyGroup := by
    have hmul : P.toRibbonGraph.edgeRev * P.toRibbonGraph.rot ∈ P.toRibbonGraph.monodromyGroup :=
      mul_mem P.toRibbonGraph.edgeRev_mem_monodromyGroup P.toRibbonGraph.rot_mem_monodromyGroup
    have heq : P.toRibbonGraph.edgeRev * P.toRibbonGraph.rot = P.doubledS :=
      P.doubled.s_eq_diagonal_mul_π.symm
    rwa [heq] at hmul
  have htrans : ∀ u v : α ⊕ α, P.doubledS.SameCycle u v :=
    (P.doubled.isSingleCycle_iff_forall_sameCycle).mp hP.doubled
  rw [PaperLib.RibbonGraph.isConnected_iff]
  refine ⟨hneD, ⟨fun u v ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := htrans u v
  refine ⟨⟨P.doubledS ^ k, zpow_mem hmem k⟩, ?_⟩
  exact hk

/-- **Euler–Poincaré genus formula** for the associated ribbon graph of a single-cycle plane
permutation: `2 - 2g = orbitCount P.π + orbitCount P.diagonal - card α + 1`. -/
theorem IsSingleCycle.two_sub_two_mul_genus_toRibbonGraph {P : PlanePerm α}
    (hP : P.IsSingleCycle) :
    2 - 2 * (P.toRibbonGraph.genus : ℤ) =
      (TauCeti.orbitCount P.π : ℤ) + (TauCeti.orbitCount P.diagonal : ℤ) -
        (Fintype.card α : ℤ) + 1 := by
  rw [hP.isConnected_toRibbonGraph.two_sub_two_mul_genus, hP.eulerChar_toRibbonGraph]

/-- Twice the genus of `P.toRibbonGraph` for a single-cycle plane permutation `P`:
`2g = card α + 1 - orbitCount P.π - orbitCount P.diagonal`. -/
theorem IsSingleCycle.two_mul_genus_toRibbonGraph_eq {P : PlanePerm α}
    (hP : P.IsSingleCycle) :
    2 * (P.toRibbonGraph.genus : ℤ) =
      (Fintype.card α : ℤ) + 1 - (TauCeti.orbitCount P.π : ℤ) -
        (TauCeti.orbitCount P.diagonal : ℤ) := by
  have h := hP.two_sub_two_mul_genus_toRibbonGraph
  omega

/-- Specialization of `two_mul_genus_toRibbonGraph_eq` when the diagonal `P.diagonal` is a single
cycle (`orbitCount P.diagonal = 1`): `2g = card α - orbitCount P.π`. -/
theorem IsSingleCycle.two_mul_genus_toRibbonGraph_eq_of_orbitCount_diagonal {P : PlanePerm α}
    (hP : P.IsSingleCycle) (hD : TauCeti.orbitCount P.diagonal = 1) :
    2 * (P.toRibbonGraph.genus : ℤ) = (Fintype.card α : ℤ) - (TauCeti.orbitCount P.π : ℤ) := by
  have h := hP.two_mul_genus_toRibbonGraph_eq
  rw [hD] at h
  omega

end AssociatedRibbonGraph

end PlanePerm

/-! ### Concrete `Fin 6` genus-`1` example and `Fin 3` disconnected sharpness witness -/

section Examples

/-- If `f : α → Fin k` is invariant under `σ : Equiv.Perm α`, admits a section `g : Fin k → α`,
and every `x` lies within `< d` forward `σ`-steps of `g (f x)`, then `TauCeti.orbitCount σ = k`. -/
theorem orbitCount_eq_of_section {α : Type*} {k d : ℕ} (σ : Equiv.Perm α)
    (f : α → Fin k) (g : Fin k → α)
    (hstep : ∀ x, f (σ x) = f x)
    (hsec : ∀ j, f (g j) = j)
    (hreach : ∀ x, ∃ m : Fin d, (σ ^ m.val) (g (f x)) = x) :
    TauCeti.orbitCount σ = k := by
  have hinv : ∀ x, f (σ⁻¹ x) = f x := fun x ↦ by
    have hx := hstep (σ⁻¹ x)
    simpa using hx.symm
  have hconst : ∀ x y, σ.SameCycle x y → f x = f y := by
    rintro x _ ⟨z, rfl⟩
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, hstep, ih]
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm (- (n : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        hinv, ih]
  let e : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ Fin k :=
    { toFun := Quotient.lift f hconst
      invFun := fun j ↦ Quotient.mk _ (g j)
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h x =>
          obtain ⟨m, hm⟩ := hreach x
          exact Quotient.sound ⟨(m.val : ℤ), by simpa using hm⟩
      right_inv := hsec }
  rw [TauCeti.orbitCount_def, Nat.card_congr e, Nat.card_fin]

/-- The half-period shift `i ↦ i + 3 (mod 6)` on `Fin 6`. -/
@[expose] def halfShiftPermFinSix : Equiv.Perm (Fin 6) where
  toFun i := ⟨(i.val + 3) % 6, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + 3) % 6, Nat.mod_lt _ (by omega)⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

/-- Concrete plane permutation on `Fin 6` with top row `finRotate 6` and bottom row
`halfShiftPermFinSix`. -/
@[expose] def halfShiftPlanePermFinSix : PlanePerm (Fin 6) where
  s := finRotate 6
  π := halfShiftPermFinSix

/-- Natural-number value of `halfShiftPermFinSix i`. -/
@[simp, grind =] lemma halfShiftPermFinSix_val (i : Fin 6) :
    (halfShiftPermFinSix i).val = (i.val + 3) % 6 := rfl

/-- Top-row cycle of `halfShiftPlanePermFinSix`. -/
@[simp, grind =] lemma halfShiftPlanePermFinSix_s :
    halfShiftPlanePermFinSix.s = finRotate 6 := rfl

/-- Bottom-row permutation of `halfShiftPlanePermFinSix`. -/
@[simp, grind =] lemma halfShiftPlanePermFinSix_π :
    halfShiftPlanePermFinSix.π = halfShiftPermFinSix := rfl

/-- `halfShiftPlanePermFinSix` is single-cycle (`orbitCount (finRotate 6) = 1`). -/
theorem isSingleCycle_halfShiftPlanePermFinSix : halfShiftPlanePermFinSix.IsSingleCycle := by
  rw [PlanePerm.isSingleCycle_def]
  exact TauCeti.orbitCount_finRotate 6

/-- `halfShiftPermFinSix` has `3` orbits on `Fin 6`: `(0 3)(1 4)(2 5)`. -/
theorem orbitCount_halfShiftPermFinSix :
    TauCeti.orbitCount halfShiftPermFinSix = 3 := by
  refine orbitCount_eq_of_section (d := 2) halfShiftPermFinSix
    (fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩)
    (fun j ↦ ⟨j.val, by omega⟩) ?_ ?_ ?_ <;> decide

/-- The diagonal of `halfShiftPlanePermFinSix` has `2` orbits on `Fin 6`: `(0 4 2)(1 5 3)`. -/
theorem orbitCount_diagonal_halfShiftPlanePermFinSix :
    TauCeti.orbitCount halfShiftPlanePermFinSix.diagonal = 2 := by
  refine orbitCount_eq_of_section (d := 3) halfShiftPlanePermFinSix.diagonal
    (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
    (fun j ↦ ⟨j.val, by omega⟩) ?_ ?_ ?_ <;> decide

/-- The barred bottom-row restriction of `halfShiftPlanePermFinSix` has `2` orbits. -/
theorem orbitCount_doubledPiBar_halfShiftPlanePermFinSix :
    TauCeti.orbitCount halfShiftPlanePermFinSix.doubledPiBar = 2 := by
  rw [PlanePerm.orbitCount_doubledPiBar, orbitCount_diagonal_halfShiftPlanePermFinSix]

/-- The doubled bottom-row permutation of `halfShiftPlanePermFinSix` has `5` orbits. -/
theorem orbitCount_doubledPi_halfShiftPlanePermFinSix :
    TauCeti.orbitCount halfShiftPlanePermFinSix.doubledPi = 5 := by
  rw [PlanePerm.orbitCount_doubledPi, orbitCount_diagonal_halfShiftPlanePermFinSix]
  exact congrArg (· + 2) orbitCount_halfShiftPermFinSix

/-- The associated ribbon graph of `halfShiftPlanePermFinSix` has `5` vertices. -/
theorem vertexCount_toRibbonGraph_halfShift :
    halfShiftPlanePermFinSix.toRibbonGraph.vertexCount = 5 := by
  rw [PlanePerm.vertexCount_toRibbonGraph, orbitCount_diagonal_halfShiftPlanePermFinSix]
  exact congrArg (· + 2) orbitCount_halfShiftPermFinSix

/-- The associated ribbon graph of `halfShiftPlanePermFinSix` has `6` edges. -/
theorem edgeCount_toRibbonGraph_halfShift :
    halfShiftPlanePermFinSix.toRibbonGraph.edgeCount = 6 := by
  rw [PlanePerm.edgeCount_toRibbonGraph, Fintype.card_fin]

/-- The associated ribbon graph of `halfShiftPlanePermFinSix` has `1` face. -/
theorem faceCount_toRibbonGraph_halfShift :
    halfShiftPlanePermFinSix.toRibbonGraph.faceCount = 1 :=
  isSingleCycle_halfShiftPlanePermFinSix.faceCount_toRibbonGraph

/-- The associated ribbon graph of `halfShiftPlanePermFinSix` has Euler characteristic `0`. -/
theorem eulerChar_toRibbonGraph_halfShift :
    halfShiftPlanePermFinSix.toRibbonGraph.eulerChar = 0 := by
  rw [PaperLib.RibbonGraph.eulerChar_def, vertexCount_toRibbonGraph_halfShift,
    edgeCount_toRibbonGraph_halfShift, faceCount_toRibbonGraph_halfShift]
  rfl

/-- The associated ribbon graph of `halfShiftPlanePermFinSix` is connected. -/
theorem isConnected_toRibbonGraph_halfShift :
    halfShiftPlanePermFinSix.toRibbonGraph.IsConnected :=
  isSingleCycle_halfShiftPlanePermFinSix.isConnected_toRibbonGraph

/-- The associated ribbon graph of `halfShiftPlanePermFinSix` has genus `1`. -/
theorem genus_toRibbonGraph_halfShift :
    halfShiftPlanePermFinSix.toRibbonGraph.genus = 1 := by
  have h := isSingleCycle_halfShiftPlanePermFinSix.two_sub_two_mul_genus_toRibbonGraph
  rw [← isSingleCycle_halfShiftPlanePermFinSix.eulerChar_toRibbonGraph,
    eulerChar_toRibbonGraph_halfShift] at h
  omega

/-- Sharpness witness for `IsSingleCycle.isConnected_toRibbonGraph`: without the single-cycle
hypothesis, the associated ribbon graph of `(1, 1)` on `Fin 3` is disconnected. -/
theorem not_isConnected_toRibbonGraph_one_fin_three :
    ¬ (⟨1, 1⟩ : PlanePerm (Fin 3)).toRibbonGraph.IsConnected := by
  set P : PlanePerm (Fin 3) := ⟨1, 1⟩
  let proj : P.toRibbonGraph.D → Fin 3 := Sum.elim id id
  intro hconn
  rw [PaperLib.RibbonGraph.isConnected_iff] at hconn
  obtain ⟨⟨g, hg⟩, hsmul⟩ := hconn.2.exists_smul_eq (Sum.inl (0 : Fin 3)) (Sum.inl (1 : Fin 3))
  have hpres : ∀ σ ∈ P.toRibbonGraph.monodromyGroup,
      ∀ u : P.toRibbonGraph.D, proj (σ u) = proj u := by
    intro σ hσ
    rw [PaperLib.RibbonGraph.monodromyGroup_def] at hσ
    refine Subgroup.closure_induction ?_ (fun u ↦ rfl) (fun x y _ _ hx hy u ↦ ?_)
      (fun x _ hx u ↦ ?_) hσ
    · rintro τ (rfl | rfl) u
      · cases u <;> rfl
      · cases u <;> rfl
    · rw [Equiv.Perm.mul_apply, hx, hy]
    · have h := hx (x⁻¹ u)
      simpa using h.symm
  have h01 := hpres g hg (Sum.inl 0)
  have hg0 : g (Sum.inl (0 : Fin 3)) = Sum.inl (1 : Fin 3) := hsmul
  rw [hg0] at h01
  exact Fin.zero_ne_one h01.symm

end Examples
