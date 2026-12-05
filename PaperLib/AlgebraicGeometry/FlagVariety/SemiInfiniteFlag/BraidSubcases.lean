/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.BraidCases
public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.BraidSplitAux

/-!
# Type $A_2$ Yang–Baxter Transformation: Case 4 and Case 6 Subcase Partitions

Subcase predicates, complete disjoint partitions, edge-type bridges, and local-window invariance
wrappers for Cases 4 and 6 of the type $A_2$ Yang–Baxter transformation
`pre ++ [α, α+β, β] ++ suf ↦ pre ++ [β, α+β, α] ++ suf` with `⟨α, β^∨⟩ = ⟨β, α^∨⟩ = -1`

## Main declarations

* Case 4 subcase predicates: `IsYBCase4Active`, `IsYBSubcase41`–`IsYBSubcase48`,
  `isYBCase4_mid_downStep_iff`, `isYBCase4Active_stay_dichotomy`, `isYBCase4_partition`,
  `not_isYBSubcase45_and_46`, `isYBSubcase4_pairwise_disjoint`
* Case 6 subcase predicates: `IsYBSubcase61`–`IsYBSubcase610`, `isYBThreeStep_edges_iff`,
  `isYBThreeStep_partition`, `not_isYBCase4_and_isYBThreeStep`, `isYBSubcase6_unique`
* Local-window invariance wrappers: `ybCase4_vs_threeStep_samePath_oppInv`,
  `ybCase4_vs_threeStep_crossPath_sameInv`, `ybThreeStep_vs_threeStep_crossPath_sameInv`,
  `ybCase4_inactive_crossPath_sameInv`
-/

public section

namespace PaperLib.RootPairing.SemiInfiniteFlag

open _root_.RootPairing
open _root_.RootPairing.SemiInfiniteFlag
open PaperLib.SemiInfiniteFlag
open _root_.RootPairing.weylGroup (ofIdx)

/-! ### Local list and root-sign lemmas -/

section RootWindowHelpers

private lemma ybRoot_get' {ι : Type*} (pre suf : List ι) (x y z : ι) :
    (pre ++ [x, y, z] ++ suf)[pre.length]'(by simp) = x ∧
    (pre ++ [x, y, z] ++ suf)[pre.length + 1]'(by simp) = y ∧
    (pre ++ [x, y, z] ++ suf)[pre.length + 2]'(by simp) = z :=
  ⟨by simp [List.append_assoc, List.getElem_append_right],
   by simp [List.append_assoc, List.getElem_append_right],
   by simp [List.append_assoc, List.getElem_append_right]⟩

private lemma length_mul_ofIdx_lt_or_gt {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R]
    [IsDomain R] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (u : P.weylGroup) (r : ι) :
    (TauCeti.weylCoxeterSystem P b).length (u * ofIdx P r) <
        (TauCeti.weylCoxeterSystem P b).length u ∨
      (TauCeti.weylCoxeterSystem P b).length u <
        (TauCeti.weylCoxeterSystem P b).length (u * ofIdx P r) := by
  by_cases h : b.IsPos (P.weylGroupToPerm u r) ↔ b.IsPos r
  · exact Or.inr ((TauCeti.length_lt_length_mul_ofIdx_iff P b u r).mpr h)
  · exact Or.inl ((TauCeti.length_mul_ofIdx_lt_length_iff P b u r).mpr (by
      by_cases hr : b.IsPos r <;> tauto))

end RootWindowHelpers

/-! ### Case 4 subcase predicates -/

section Case4Subcases

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Active Case 4 walks: Case 4 walks carrying an active decoration at `s` or `s+2`. -/
def IsYBCase4Active {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowMiddleMove P b s hs d ∧ (d.1.2 ⟨s, by omega⟩ = true ∨ d.1.2 ⟨s + 2, by omega⟩ = true)

@[simp, grind =] theorem isYBCase4Active_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBCase4Active P b s hs d ↔
      IsWindowMiddleMove P b s hs d ∧
        (d.1.2 ⟨s, by omega⟩ = true ∨ d.1.2 ⟨s + 2, by omega⟩ = true) :=
  Iff.rfl

/-- Active Case 4 walk (`IsYBSubcase41`) with `sgn(w_s⁻¹ β) = sgn(w_s⁻¹ α)` and quantum middle
step. -/
def IsYBSubcase41 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  let u := d.1.1 ⟨s, by omega⟩
  IsYBCase4Active P b s hs d ∧
  (b.IsPos (P.weylGroupToPerm u⁻¹ (Γ[s + 2]'(by omega))) ↔
    b.IsPos (P.weylGroupToPerm u⁻¹ (Γ[s]'(by omega)))) ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase41_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase41 P b s hs d ↔
      IsYBCase4Active P b s hs d ∧
      (b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s + 2]'(by omega))) ↔
        b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 := Iff.rfl

/-- Active Case 4 walk (`IsYBSubcase42`) with `sgn(w_s⁻¹ β) = -sgn(w_s⁻¹ α)`,
`sgn(α) = sgn(β) = sgn(w_s⁻¹ α)`, and quantum middle step. -/
def IsYBSubcase42 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  let u := d.1.1 ⟨s, by omega⟩
  let a := P.weylGroupToPerm u⁻¹ (Γ[s]'(by omega))
  IsYBCase4Active P b s hs d ∧
  (b.IsPos (P.weylGroupToPerm u⁻¹ (Γ[s + 2]'(by omega))) ↔ ¬ b.IsPos a) ∧
  (b.IsPos (Γ[s]'(by omega)) ↔ b.IsPos a) ∧ (b.IsPos (Γ[s + 2]'(by omega)) ↔ b.IsPos a) ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase42_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase42 P b s hs d ↔
      IsYBCase4Active P b s hs d ∧
      (b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s + 2]'(by omega))) ↔
        ¬ b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (b.IsPos (Γ[s]'(by omega)) ↔
        b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (b.IsPos (Γ[s + 2]'(by omega)) ↔
        b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 := Iff.rfl

/-- Active Case 4 walk (`IsYBSubcase43`) with `sgn(w_s⁻¹ β) = -sgn(w_s⁻¹ α)`,
`sgn(α) = -sgn(w_s⁻¹ α)`, and quantum middle step. -/
def IsYBSubcase43 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  let u := d.1.1 ⟨s, by omega⟩
  let a := P.weylGroupToPerm u⁻¹ (Γ[s]'(by omega))
  IsYBCase4Active P b s hs d ∧
  (b.IsPos (P.weylGroupToPerm u⁻¹ (Γ[s + 2]'(by omega))) ↔ ¬ b.IsPos a) ∧
  (b.IsPos (Γ[s]'(by omega)) ↔ ¬ b.IsPos a) ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase43_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase43 P b s hs d ↔
      IsYBCase4Active P b s hs d ∧
      (b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s + 2]'(by omega))) ↔
        ¬ b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (b.IsPos (Γ[s]'(by omega)) ↔
        ¬ b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 := Iff.rfl

/-- Active Case 4 walk (`IsYBSubcase44`) with `sgn(w_s⁻¹ β) = -sgn(w_s⁻¹ α)`,
`sgn(α) = sgn(w_s⁻¹ α) = -sgn(β)`, and quantum middle step. -/
def IsYBSubcase44 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  let u := d.1.1 ⟨s, by omega⟩
  let a := P.weylGroupToPerm u⁻¹ (Γ[s]'(by omega))
  IsYBCase4Active P b s hs d ∧
  (b.IsPos (P.weylGroupToPerm u⁻¹ (Γ[s + 2]'(by omega))) ↔ ¬ b.IsPos a) ∧
  (b.IsPos (Γ[s]'(by omega)) ↔ b.IsPos a) ∧ (b.IsPos (Γ[s + 2]'(by omega)) ↔ ¬ b.IsPos a) ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase44_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase44 P b s hs d ↔
      IsYBCase4Active P b s hs d ∧
      (b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s + 2]'(by omega))) ↔
        ¬ b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (b.IsPos (Γ[s]'(by omega)) ↔
        b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (b.IsPos (Γ[s + 2]'(by omega)) ↔
        ¬ b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 := Iff.rfl

/-- Active Case 4 walk (`IsYBSubcase45`) with `sgn(α) = sgn(w_s⁻¹ α)` and Bruhat middle step. -/
def IsYBSubcase45 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  let u := d.1.1 ⟨s, by omega⟩
  IsYBCase4Active P b s hs d ∧
  (b.IsPos (Γ[s]'(by omega)) ↔ b.IsPos (P.weylGroupToPerm u⁻¹ (Γ[s]'(by omega)))) ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase45_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase45 P b s hs d ↔
      IsYBCase4Active P b s hs d ∧
      (b.IsPos (Γ[s]'(by omega)) ↔
        b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 := Iff.rfl

/-- Active Case 4 walk (`IsYBSubcase46`) with `sgn(β) = sgn(w_s⁻¹ α)` and Bruhat middle step. -/
def IsYBSubcase46 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  let u := d.1.1 ⟨s, by omega⟩
  IsYBCase4Active P b s hs d ∧
  (b.IsPos (Γ[s + 2]'(by omega)) ↔ b.IsPos (P.weylGroupToPerm u⁻¹ (Γ[s]'(by omega)))) ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase46_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase46 P b s hs d ↔
      IsYBCase4Active P b s hs d ∧
      (b.IsPos (Γ[s + 2]'(by omega)) ↔
        b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 := Iff.rfl

/-- Active Case 4 walk (`IsYBSubcase47`) with `sgn(α) = sgn(β) = -sgn(w_s⁻¹ α)` and Bruhat middle
step. -/
def IsYBSubcase47 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  let u := d.1.1 ⟨s, by omega⟩
  let a := P.weylGroupToPerm u⁻¹ (Γ[s]'(by omega))
  IsYBCase4Active P b s hs d ∧
  (b.IsPos (Γ[s]'(by omega)) ↔ ¬ b.IsPos a) ∧ (b.IsPos (Γ[s + 2]'(by omega)) ↔ ¬ b.IsPos a) ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase47_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase47 P b s hs d ↔
      IsYBCase4Active P b s hs d ∧
      (b.IsPos (Γ[s]'(by omega)) ↔
        ¬ b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (b.IsPos (Γ[s + 2]'(by omega)) ↔
        ¬ b.IsPos (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹ (Γ[s]'(by omega)))) ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 := Iff.rfl

/-- Inactive Case 4 walk (`IsYBSubcase48`, `b(s) = b(s+2) = false`). -/
def IsYBSubcase48 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowMiddleMove P b s hs d ∧ d.1.2 ⟨s, by omega⟩ = false ∧ d.1.2 ⟨s + 2, by omega⟩ = false

@[grind =] theorem isYBSubcase48_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase48 P b s hs d ↔
      IsWindowMiddleMove P b s hs d ∧
        d.1.2 ⟨s, by omega⟩ = false ∧ d.1.2 ⟨s + 2, by omega⟩ = false :=
  Iff.rfl

/-- Bridge characterizing the middle step of a Case 4 walk in terms of `IsQuantumEdge` and
`IsBruhatEdge`. -/
theorem isYBCase4_mid_downStep_iff {Γ : List ι} {w : P.weylGroup} {s : ℕ}
    (hs : s + 3 ≤ Γ.length) {d : DecoratedWalk P b Γ w} (h4 : IsWindowMiddleMove P b s hs d) :
    d.1.1 ⟨s + 2, by omega⟩ = ofIdx P (Γ[s + 1]'(by omega)) * d.1.1 ⟨s, by omega⟩ ∧
    ((⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ↔
      TauCeti.IsQuantumEdge P b (d.1.1 ⟨s, by omega⟩)
        (TauCeti.posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹
          (Γ[s + 1]'(by omega))))) ∧
    ((⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ↔
      TauCeti.IsBruhatEdge P b (d.1.1 ⟨s, by omega⟩)
        (TauCeti.posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨s, by omega⟩)⁻¹
          (Γ[s + 1]'(by omega))))) := by
  have h4' := (isWindowMiddleMove_iff P b s hs d).mp h4
  have hqw := ((isDecoratedWalk_iff P b Γ w d.1.1 d.1.2).mp d.2).1
  have hstep : (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ stepSet P Γ d.1.1 := by
    rw [mem_stepSet]; simpa [Fin.castSucc_mk, Fin.succ_mk, h4'.1] using h4'.2.1
  have hw2 : d.1.1 ⟨s + 2, by omega⟩ = ofIdx P (Γ[s + 1]'(by omega)) * d.1.1 ⟨s, by omega⟩ := by
    have hm := (mem_stepSet_iff_eq_ofIdx_mul P b hqw).mp hstep
    simpa [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, h4'.1] using hm
  refine ⟨hw2, ?_, ?_⟩
  · rw [mem_downStepSet_iff_isQuantumEdge P b hqw]
    simp [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, h4'.1, hw2]
  · have hbr := mem_stepSet_sdiff_downStepSet_iff_isBruhatEdge P b hqw
      (t := ⟨s + 1, by omega⟩)
    rw [Finset.mem_sdiff] at hbr
    simpa [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, h4'.1, hstep, hw2] using hbr

/-- On an active Case 4 walk along `pre ++ [α, α+β, β] ++ suf`, `|u⁻¹ α| ∈ b.support` and the
active decoration sits at `s` (if `u⁻¹ α ∈ Δ⁻`) or `s+2` (if `u⁻¹ α ∈ Δ⁺`). -/
theorem isYBCase4Active_stay_dichotomy (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hγ : γ = P.reflectionPerm α β) {w : P.weylGroup}
    {d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w}
    (hact : IsYBCase4Active P b pre.length (by simp) d) :
    TauCeti.posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) ∈ b.support ∧
    (b.IsPos (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) →
      d.1.2 ⟨pre.length, by simp⟩ = false ∧ d.1.2 ⟨pre.length + 2, by simp⟩ = true ∧
      P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α ∈ b.support) ∧
    (¬ b.IsPos (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) →
      d.1.2 ⟨pre.length, by simp⟩ = true ∧ d.1.2 ⟨pre.length + 2, by simp⟩ = false ∧
      negRoot P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) ∈ b.support) := by
  subst hγ
  obtain ⟨h4, hb⟩ := (isYBCase4Active_iff P b pre.length (by simp) d).mp hact
  have h4' := (isWindowMiddleMove_iff P b pre.length (by simp) d).mp h4
  have hbb := ((isDecoratedWalk_iff P b _ w d.1.1 d.1.2).mp d.2).2
  obtain ⟨g0, g1, g2⟩ := ybRoot_get' pre suf α (P.reflectionPerm α β) β
  have hw2 := (isYBCase4_mid_downStep_iff P b (by simp) h4).1
  rw [g1] at hw2
  have hperm2 := (a2_local_roots P hcomm hαβ (d.1.1 ⟨pre.length, by simp⟩)).2.2.2.2.2.2.1
  rw [← hw2] at hperm2
  have hmem0 : d.1.2 ⟨pre.length, by simp⟩ = true →
      negRoot P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) ∈ b.support := fun ht ↦ by
    by_contra hns
    refine Bool.false_ne_true ((hbb ⟨pre.length, by simp⟩ ?_).symm.trans ht)
    rw [mem_staySimpleSet]
    simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, h4'.1, g0, true_and]
    exact hns
  have hmem2 : d.1.2 ⟨pre.length + 2, by simp⟩ = true →
      P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α ∈ b.support := fun ht ↦ by
    by_contra hns
    refine Bool.false_ne_true ((hbb ⟨pre.length + 2, by simp⟩ ?_).symm.trans ht)
    rw [mem_staySimpleSet]
    simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, h4'.2.2, g2, hperm2,
      negRoot_negRoot, true_and]
    exact hns
  rcases hb with hb0 | hb2
  · have hna := hmem0 hb0
    have hneg : ¬ b.IsPos (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) :=
      (isPos_negRoot_iff P b _).mp (b.isPos_of_mem_support hna)
    have hb2f : d.1.2 ⟨pre.length + 2, by simp⟩ = false := hbb ⟨pre.length + 2, by simp⟩ (by
      rw [mem_staySimpleSet]
      simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, h4'.2.2, g2, hperm2,
        negRoot_negRoot, true_and]
      exact fun ha ↦ hneg (b.isPos_of_mem_support ha))
    exact ⟨by rw [TauCeti.posRootAbs_of_isNeg P b hneg]; exact hna,
      fun hp ↦ absurd hp hneg, fun _ ↦ ⟨hb0, hb2f, hna⟩⟩
  · have ha := hmem2 hb2
    have hpos : b.IsPos (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) :=
      b.isPos_of_mem_support ha
    have hb0f : d.1.2 ⟨pre.length, by simp⟩ = false := hbb ⟨pre.length, by simp⟩ (by
      rw [mem_staySimpleSet]
      simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, h4'.1, g0, true_and]
      exact fun hna ↦ (isPos_negRoot_iff P b _).mp (b.isPos_of_mem_support hna) hpos)
    exact ⟨by rw [TauCeti.posRootAbs_of_isPos P b hpos]; exact ha,
      fun _ ↦ ⟨hb0f, hb2, ha⟩, fun hn ↦ absurd hpos hn⟩

/-- **Complete Case 4 partition**: every Case 4 walk belongs to one of
Subcases 4.1–4.8. -/
theorem isYBCase4_partition {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) :
    IsWindowMiddleMove P b s hs d ↔
      IsYBSubcase41 P b s hs d ∨ IsYBSubcase42 P b s hs d ∨ IsYBSubcase43 P b s hs d ∨
      IsYBSubcase44 P b s hs d ∨ IsYBSubcase45 P b s hs d ∨ IsYBSubcase46 P b s hs d ∨
      IsYBSubcase47 P b s hs d ∨ IsYBSubcase48 P b s hs d := by
  constructor
  · intro h4
    by_cases hact : d.1.2 ⟨s, by omega⟩ = true ∨ d.1.2 ⟨s + 2, by omega⟩ = true
    · have hA : IsYBCase4Active P b s hs d := ⟨h4, hact⟩
      set u := d.1.1 ⟨s, by omega⟩; set a := P.weylGroupToPerm u⁻¹ (Γ[s]'(by omega))
      set c := P.weylGroupToPerm u⁻¹ (Γ[s + 2]'(by omega))
      by_cases hd : (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1
      · by_cases hca : b.IsPos c ↔ b.IsPos a
        · exact Or.inl ⟨hA, hca, hd⟩
        · have hca' : b.IsPos c ↔ ¬ b.IsPos a := by by_cases ha : b.IsPos a <;> tauto
          by_cases hαa : b.IsPos (Γ[s]'(by omega)) ↔ b.IsPos a
          · by_cases hβa : b.IsPos (Γ[s + 2]'(by omega)) ↔ b.IsPos a
            · exact Or.inr (Or.inl ⟨hA, hca', hαa, hβa, hd⟩)
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, hca', hαa,
                by by_cases ha : b.IsPos a <;> tauto, hd⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨hA, hca', by by_cases ha : b.IsPos a <;> tauto, hd⟩))
      · by_cases hαa : b.IsPos (Γ[s]'(by omega)) ↔ b.IsPos a
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, hαa, hd⟩))))
        · by_cases hβa : b.IsPos (Γ[s + 2]'(by omega)) ↔ b.IsPos a
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, hβa, hd⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA,
              by by_cases ha : b.IsPos a <;> tauto, by by_cases ha : b.IsPos a <;> tauto, hd⟩))))))
    · push Not at hact
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨h4, Bool.eq_false_iff.mpr hact.1, Bool.eq_false_iff.mpr hact.2⟩))))))
  · rintro (h | h | h | h | h | h | h | h)
    · exact h.1.1
    · exact h.1.1
    · exact h.1.1
    · exact h.1.1
    · exact h.1.1
    · exact h.1.1
    · exact h.1.1
    · exact h.1

/-- Mutual exclusion of Subcase 4.5 and Subcase 4.6 on a type-$A_2$ window. -/
theorem not_isYBSubcase45_and_46 (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hγ : γ = P.reflectionPerm α β) {w : P.weylGroup}
    {d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w}
    (h45 : IsYBSubcase45 P b pre.length (by simp) d)
    (h46 : IsYBSubcase46 P b pre.length (by simp) d) : False := by
  subst hγ
  obtain ⟨hA, hαa, hnd⟩ := h45
  obtain ⟨-, hβa, -⟩ := h46
  obtain ⟨g0, g1, g2⟩ := ybRoot_get' pre suf α (P.reflectionPerm α β) β
  simp only [g0, g2] at hαa hβa
  have hsupp := (isYBCase4Active_stay_dichotomy P b hcomm hαβ rfl hA).1
  have hbr := (isYBCase4_mid_downStep_iff P b (by simp) hA.1).2.2.mp hnd
  rw [g1] at hbr
  set u := d.1.1 ⟨pre.length, by simp⟩
  obtain ⟨hpair, hc, -, -, -, -, -, -, -, -, -, -⟩ := a2_local_roots P hcomm hαβ u
  rw [hc] at hbr
  have hua : P.weylGroupToPerm u (P.weylGroupToPerm u⁻¹ α) = α := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hub : P.weylGroupToPerm u (P.weylGroupToPerm u⁻¹ β) = β := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hpath := (TauCeti.qbg_bbqb_iff P b hcomm hpair u).mpr ⟨hsupp, by rwa [hua], hbr⟩
  have hnot := (TauCeti.qbg_bbqb_signs P b hcomm hpair hpath).2.1
  rw [hub] at hnot
  by_cases ha : b.IsPos (P.weylGroupToPerm u⁻¹ α) <;> tauto

/-- **Pairwise disjointness of Subcases 4.1–4.8**: on a type-$A_2$ window, no walk satisfies two
distinct Case 4 subcases. -/
theorem isYBSubcase4_pairwise_disjoint (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hγ : γ = P.reflectionPerm α β) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w) :
    (¬ (IsYBSubcase41 P b pre.length (by simp) d ∧ IsYBSubcase42 P b pre.length (by simp) d)) ∧
    (¬ (IsYBSubcase41 P b pre.length (by simp) d ∧ IsYBSubcase43 P b pre.length (by simp) d)) ∧
    (¬ (IsYBSubcase41 P b pre.length (by simp) d ∧ IsYBSubcase44 P b pre.length (by simp) d)) ∧
    (¬ (IsYBSubcase42 P b pre.length (by simp) d ∧ IsYBSubcase43 P b pre.length (by simp) d)) ∧
    (¬ (IsYBSubcase42 P b pre.length (by simp) d ∧ IsYBSubcase44 P b pre.length (by simp) d)) ∧
    (¬ (IsYBSubcase43 P b pre.length (by simp) d ∧ IsYBSubcase44 P b pre.length (by simp) d)) ∧
    (¬ (IsYBSubcase45 P b pre.length (by simp) d ∧ IsYBSubcase46 P b pre.length (by simp) d)) ∧
    (¬ (IsYBSubcase45 P b pre.length (by simp) d ∧ IsYBSubcase47 P b pre.length (by simp) d)) ∧
    (¬ (IsYBSubcase46 P b pre.length (by simp) d ∧ IsYBSubcase47 P b pre.length (by simp) d)) ∧
    (∀ (_ : IsYBSubcase41 P b pre.length (by simp) d ∨ IsYBSubcase42 P b pre.length (by simp) d ∨
        IsYBSubcase43 P b pre.length (by simp) d ∨ IsYBSubcase44 P b pre.length (by simp) d),
      ¬ (IsYBSubcase45 P b pre.length (by simp) d ∨ IsYBSubcase46 P b pre.length (by simp) d ∨
        IsYBSubcase47 P b pre.length (by simp) d)) ∧
    (∀ (_ : IsYBCase4Active P b pre.length (by simp) d),
      ¬ IsYBSubcase48 P b pre.length (by simp) d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩; rw [isYBSubcase41_iff] at h1; rw [isYBSubcase42_iff] at h2; tauto
  · rintro ⟨h1, h3⟩; rw [isYBSubcase41_iff] at h1; rw [isYBSubcase43_iff] at h3; tauto
  · rintro ⟨h1, h4⟩; rw [isYBSubcase41_iff] at h1; rw [isYBSubcase44_iff] at h4; tauto
  · rintro ⟨h2, h3⟩; rw [isYBSubcase42_iff] at h2; rw [isYBSubcase43_iff] at h3; tauto
  · rintro ⟨h2, h4⟩; rw [isYBSubcase42_iff] at h2; rw [isYBSubcase44_iff] at h4; tauto
  · rintro ⟨h3, h4⟩; rw [isYBSubcase43_iff] at h3; rw [isYBSubcase44_iff] at h4; tauto
  · exact fun ⟨h5, h6⟩ ↦ not_isYBSubcase45_and_46 P b hcomm hαβ hγ h5 h6
  · rintro ⟨h5, h7⟩; rw [isYBSubcase45_iff] at h5; rw [isYBSubcase47_iff] at h7; tauto
  · rintro ⟨h6, h7⟩; rw [isYBSubcase46_iff] at h6; rw [isYBSubcase47_iff] at h7; tauto
  · rintro (h | h | h | h) (h' | h' | h')
    · exact h'.2.2 h.2.2
    · exact h'.2.2 h.2.2
    · exact h'.2.2.2 h.2.2
    · exact h'.2.2 h.2.2.2.2
    · exact h'.2.2 h.2.2.2.2
    · exact h'.2.2.2 h.2.2.2.2
    · exact h'.2.2 h.2.2.2
    · exact h'.2.2 h.2.2.2
    · exact h'.2.2.2 h.2.2.2
    · exact h'.2.2 h.2.2.2.2
    · exact h'.2.2 h.2.2.2.2
    · exact h'.2.2.2 h.2.2.2.2
  · rintro ⟨_, h | h⟩ ⟨_, h0, h2⟩ <;> simp [h0, h2] at h

end Case4Subcases

/-! ### Case 6 subcase predicates -/

section Case6Subcases

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- **Subcase 6.1**: 3-step `Q–Q–Q` walk (paired with Subcase 4.1). -/
def IsYBSubcase61 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowAllMove P b s hs d ∧
  (⟨s, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (⟨s + 2, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase61_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase61 P b s hs d ↔ IsWindowAllMove P b s hs d ∧
      (⟨s, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (⟨s + 2, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 := Iff.rfl

/-- **Subcase 6.2**: 3-step `B–Q–B` walk with `ℓ(w_{s+3}) < ℓ(w_s)`. -/
def IsYBSubcase62 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowAllMove P b s hs d ∧
  (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩) <
    (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩)

@[grind =] theorem isYBSubcase62_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase62 P b s hs d ↔ IsWindowAllMove P b s hs d ∧
      (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩) <
        (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩) := Iff.rfl

/-- **Subcase 6.3**: 3-step `Q–B–B` walk with `ℓ(w_{s+3}) < ℓ(w_s)`. -/
def IsYBSubcase63 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowAllMove P b s hs d ∧
  (⟨s, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩) <
    (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩)

@[grind =] theorem isYBSubcase63_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase63 P b s hs d ↔ IsWindowAllMove P b s hs d ∧
      (⟨s, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩) <
        (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩) := Iff.rfl

/-- **Subcase 6.4**: 3-step `B–B–Q` walk with `ℓ(w_{s+3}) < ℓ(w_s)`. -/
def IsYBSubcase64 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowAllMove P b s hs d ∧
  (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 2, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩) <
    (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩)

@[grind =] theorem isYBSubcase64_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase64 P b s hs d ↔ IsWindowAllMove P b s hs d ∧
      (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 2, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩) <
        (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩) := Iff.rfl

/-- **Subcase 6.5**: 3-step `B–B–Q` walk with `ℓ(w_s) < ℓ(w_{s+3})`. -/
def IsYBSubcase65 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowAllMove P b s hs d ∧
  (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 2, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩) <
    (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩)

@[grind =] theorem isYBSubcase65_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase65 P b s hs d ↔ IsWindowAllMove P b s hs d ∧
      (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 2, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩) <
        (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩) := Iff.rfl

/-- **Subcase 6.6**: 3-step `Q–B–B` walk with `ℓ(w_s) < ℓ(w_{s+3})`. -/
def IsYBSubcase66 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowAllMove P b s hs d ∧
  (⟨s, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩) <
    (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩)

@[grind =] theorem isYBSubcase66_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase66 P b s hs d ↔ IsWindowAllMove P b s hs d ∧
      (⟨s, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩) <
        (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩) := Iff.rfl

/-- **Subcase 6.7**: 3-step `B–Q–B` walk with `ℓ(w_s) < ℓ(w_{s+3})`. -/
def IsYBSubcase67 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowAllMove P b s hs d ∧
  (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩) <
    (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩)

@[grind =] theorem isYBSubcase67_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase67 P b s hs d ↔ IsWindowAllMove P b s hs d ∧
      (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s, by omega⟩) <
        (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨s + 3, by omega⟩) := Iff.rfl

/-- **Subcase 6.8**: 3-step `B–Q–Q` walk (paired with Subcase 6.9). -/
def IsYBSubcase68 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowAllMove P b s hs d ∧
  (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (⟨s + 2, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase68_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase68 P b s hs d ↔ IsWindowAllMove P b s hs d ∧
      (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (⟨s + 2, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 := Iff.rfl

/-- **Subcase 6.9**: 3-step `Q–Q–B` walk (paired with Subcase 6.8). -/
def IsYBSubcase69 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowAllMove P b s hs d ∧
  (⟨s, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
  (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase69_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase69 P b s hs d ↔ IsWindowAllMove P b s hs d ∧
      (⟨s, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∈ downStepSet P b Γ d.1.1 ∧
      (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 := Iff.rfl

/-- **Subcase 6.10**: 3-step `B–B–B` walk. -/
def IsYBSubcase610 {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) : Prop :=
  IsWindowAllMove P b s hs d ∧
  (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
  (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1

@[grind =] theorem isYBSubcase610_iff {Γ : List ι} {w : P.weylGroup} (s : ℕ)
    (hs : s + 3 ≤ Γ.length) (d : DecoratedWalk P b Γ w) :
    IsYBSubcase610 P b s hs d ↔ IsWindowAllMove P b s hs d ∧
      (⟨s, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 1, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 ∧
      (⟨s + 2, by omega⟩ : Fin Γ.length) ∉ downStepSet P b Γ d.1.1 := Iff.rfl

/-- Bridge characterizing the vertices and edge types of a 3-step walk on a type-$A_2$ window. -/
theorem isYBThreeStep_edges_iff (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hγ : γ = P.reflectionPerm α β) {w : P.weylGroup}
    {d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w}
    (h3 : IsWindowAllMove P b pre.length (by simp) d) :
    d.1.1 ⟨pre.length + 1, by simp⟩ = ofIdx P α * d.1.1 ⟨pre.length, by simp⟩ ∧
    d.1.1 ⟨pre.length + 2, by simp⟩ = ofIdx P γ * (ofIdx P α * d.1.1 ⟨pre.length, by simp⟩) ∧
    d.1.1 ⟨pre.length + 3, by simp⟩ = ofIdx P γ * d.1.1 ⟨pre.length, by simp⟩ ∧
    d.1.1 ⟨pre.length + 3, by simp⟩ = d.1.1 ⟨pre.length, by simp⟩ *
      ofIdx P (P.reflectionPerm (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α)
        (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β)) ∧
    ((⟨pre.length, by simp⟩ : Fin (pre ++ [α, γ, β] ++ suf).length) ∈ downStepSet P b _ d.1.1 ↔
      TauCeti.IsQuantumEdge P b (d.1.1 ⟨pre.length, by simp⟩)
        (TauCeti.posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) ∧
    ((⟨pre.length, by simp⟩ : Fin (pre ++ [α, γ, β] ++ suf).length) ∉ downStepSet P b _ d.1.1 ↔
      TauCeti.IsBruhatEdge P b (d.1.1 ⟨pre.length, by simp⟩)
        (TauCeti.posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) ∧
    ((⟨pre.length + 1, by simp⟩ : Fin (pre ++ [α, γ, β] ++ suf).length) ∈ downStepSet P b _ d.1.1 ↔
      TauCeti.IsQuantumEdge P b
        (d.1.1 ⟨pre.length, by simp⟩ *
          ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α))
        (TauCeti.posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β))) ∧
    ((⟨pre.length + 1, by simp⟩ : Fin (pre ++ [α, γ, β] ++ suf).length) ∉ downStepSet P b _ d.1.1 ↔
      TauCeti.IsBruhatEdge P b
        (d.1.1 ⟨pre.length, by simp⟩ *
          ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α))
        (TauCeti.posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β))) ∧
    ((⟨pre.length + 2, by simp⟩ : Fin (pre ++ [α, γ, β] ++ suf).length) ∈ downStepSet P b _ d.1.1 ↔
      TauCeti.IsQuantumEdge P b
        (d.1.1 ⟨pre.length, by simp⟩ *
          ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) *
          ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β))
        (TauCeti.posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) ∧
    ((⟨pre.length + 2, by simp⟩ : Fin (pre ++ [α, γ, β] ++ suf).length) ∉ downStepSet P b _ d.1.1 ↔
      TauCeti.IsBruhatEdge P b
        (d.1.1 ⟨pre.length, by simp⟩ *
          ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) *
          ofIdx P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ β))
        (TauCeti.posRootAbs P b (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) := by
  subst hγ
  have h3' := (isWindowAllMove_iff P b pre.length (by simp) d).mp h3
  have hqw := ((isDecoratedWalk_iff P b _ w d.1.1 d.1.2).mp d.2).1
  obtain ⟨g0, g1, g2⟩ := ybRoot_get' pre suf α (P.reflectionPerm α β) β
  set u := d.1.1 ⟨pre.length, by simp⟩
  obtain ⟨_, hc, _, _, hp1, _, _, hp2, hu2, _, _, hbraid⟩ := a2_local_roots P hcomm hαβ u
  have hs0 : (⟨pre.length, by simp⟩ : Fin _) ∈ stepSet P _ d.1.1 := (mem_stepSet P).mpr h3'.1
  have hs1 : (⟨pre.length + 1, by simp⟩ : Fin _) ∈ stepSet P _ d.1.1 := (mem_stepSet P).mpr h3'.2.1
  have hs2 : (⟨pre.length + 2, by simp⟩ : Fin _) ∈ stepSet P _ d.1.1 := (mem_stepSet P).mpr h3'.2.2
  have hw1 : d.1.1 ⟨pre.length + 1, by simp⟩ = ofIdx P α * u := by
    simpa [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, g0, u] using
      (mem_stepSet_iff_eq_ofIdx_mul P b hqw).mp hs0
  have hw2 : d.1.1 ⟨pre.length + 2, by simp⟩ =
      ofIdx P (P.reflectionPerm α β) * (ofIdx P α * u) := by
    simpa [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, g1, hw1] using
      (mem_stepSet_iff_eq_ofIdx_mul P b hqw).mp hs1
  have hw3_step : d.1.1 ⟨pre.length + 3, by simp⟩ =
      ofIdx P β * (ofIdx P (P.reflectionPerm α β) * (ofIdx P α * u)) := by
    simpa [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, g2, hw2] using
      (mem_stepSet_iff_eq_ofIdx_mul P b hqw).mp hs2
  have hw3 : d.1.1 ⟨pre.length + 3, by simp⟩ = ofIdx P (P.reflectionPerm α β) * u :=
    hw3_step.trans hbraid
  have hw3' : d.1.1 ⟨pre.length + 3, by simp⟩ =
      u * ofIdx P (P.reflectionPerm (P.weylGroupToPerm u⁻¹ α) (P.weylGroupToPerm u⁻¹ β)) := by
    rw [hw3, ← hc, mul_ofIdx_inv_weylGroupToPerm]
  have hu1 : ofIdx P α * u = u * ofIdx P (P.weylGroupToPerm u⁻¹ α) :=
    (mul_ofIdx_inv_weylGroupToPerm P u α).symm
  have hbr0 := mem_stepSet_sdiff_downStepSet_iff_isBruhatEdge P b hqw (t := ⟨pre.length, by simp⟩)
  have hbr1 := mem_stepSet_sdiff_downStepSet_iff_isBruhatEdge P b hqw
    (t := ⟨pre.length + 1, by simp⟩)
  have hbr2 := mem_stepSet_sdiff_downStepSet_iff_isBruhatEdge P b hqw
    (t := ⟨pre.length + 2, by simp⟩)
  rw [Finset.mem_sdiff] at hbr0 hbr1 hbr2
  refine ⟨hw1, hw2, hw3, hw3', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_downStepSet_iff_isQuantumEdge P b hqw]
    simp [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, hw1, u]
  · simpa [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, g0, hs0, hw1, u] using hbr0
  · rw [mem_downStepSet_iff_isQuantumEdge P b hqw]
    simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, g1, hw1, hw2, true_and]
    rw [hp1, hu1]
  · simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, g1, hs1, hw1, hw2, true_and] at hbr1
    rwa [hp1, hu1] at hbr1
  · rw [mem_downStepSet_iff_isQuantumEdge P b hqw]
    simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, g2, hw2, hw3_step, true_and]
    rw [hp2, hu2]
  · simp only [Fin.castSucc_mk, Fin.succ_mk, Fin.getElem_fin, g2, hs2, hw2, hw3_step,
      true_and] at hbr2
    rwa [hp2, hu2] at hbr2

/-- **Complete Case 6 partition**: every 3-step walk on a type-$A_2$ window
belongs to one of Subcases 6.1–6.10 (`Q–B–Q` is impossible by `TauCeti.not_qbg_qbq`). -/
theorem isYBThreeStep_partition (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β γ : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hγ : γ = P.reflectionPerm α β) {w : P.weylGroup}
    (d : DecoratedWalk P b (pre ++ [α, γ, β] ++ suf) w) :
    IsWindowAllMove P b pre.length (by simp) d ↔
      IsYBSubcase61 P b pre.length (by simp) d ∨ IsYBSubcase62 P b pre.length (by simp) d ∨
      IsYBSubcase63 P b pre.length (by simp) d ∨ IsYBSubcase64 P b pre.length (by simp) d ∨
      IsYBSubcase65 P b pre.length (by simp) d ∨ IsYBSubcase66 P b pre.length (by simp) d ∨
      IsYBSubcase67 P b pre.length (by simp) d ∨ IsYBSubcase68 P b pre.length (by simp) d ∨
      IsYBSubcase69 P b pre.length (by simp) d ∨ IsYBSubcase610 P b pre.length (by simp) d := by
  subst hγ
  constructor
  · intro h3
    obtain ⟨_, _, _, hw3', hq0, _, _, hb1, hq2, _⟩ :=
      isYBThreeStep_edges_iff P b hcomm hαβ rfl h3
    set u := d.1.1 ⟨pre.length, by simp⟩
    have hpair := (a2_local_roots P hcomm hαβ u).1
    have hlen : (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨pre.length + 3, by simp⟩) <
        (TauCeti.weylCoxeterSystem P b).length u ∨
        (TauCeti.weylCoxeterSystem P b).length u <
        (TauCeti.weylCoxeterSystem P b).length (d.1.1 ⟨pre.length + 3, by simp⟩) := by
      rw [hw3']; exact length_mul_ofIdx_lt_or_gt P b u _
    by_cases d0 : (⟨pre.length, by simp⟩ : Fin _) ∈ downStepSet P b _ d.1.1 <;>
    by_cases d1 : (⟨pre.length + 1, by simp⟩ : Fin _) ∈ downStepSet P b _ d.1.1 <;>
    by_cases d2 : (⟨pre.length + 2, by simp⟩ : Fin _) ∈ downStepSet P b _ d.1.1
    · exact Or.inl ⟨h3, d0, d1, d2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h3, d0, d1, d2⟩))))))))
    · exfalso; exact TauCeti.not_qbg_qbq P b hcomm hpair u ⟨hq0.mp d0, hb1.mp d1, hq2.mp d2⟩
    · rcases hlen with hlt | hgt
      · exact Or.inr (Or.inr (Or.inl ⟨h3, d0, d1, d2, hlt⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, d0, d1, d2, hgt⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, d0, d1, d2⟩)))))))
    · rcases hlen with hlt | hgt
      · exact Or.inr (Or.inl ⟨h3, d0, d1, d2, hlt⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, d0, d1, d2, hgt⟩))))))
    · rcases hlen with hlt | hgt
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, d0, d1, d2, hlt⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, d0, d1, d2, hgt⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨h3, d0, d1, d2⟩))))))))
  · rintro (h | h | h | h | h | h | h | h | h | h) <;> exact h.1

/-- Mutual exclusion of Case 4 and Case 6 (`w_{s+1} = w_s` vs `w_{s+1} ≠ w_s`). -/
theorem not_isYBCase4_and_isYBThreeStep {Γ : List ι} {w : P.weylGroup} {s : ℕ}
    (hs : s + 3 ≤ Γ.length) {d : DecoratedWalk P b Γ w}
    (h4 : IsWindowMiddleMove P b s hs d) (h3 : IsWindowAllMove P b s hs d) : False :=
  ((isWindowAllMove_iff P b s hs d).mp h3).1 ((isWindowMiddleMove_iff P b s hs d).mp h4).1

/-- **Pairwise disjointness of Subcases 6.1–6.10** (encoded by a unique index in `Fin 10`). -/
theorem isYBSubcase6_unique {Γ : List ι} {w : P.weylGroup} (s : ℕ) (hs : s + 3 ≤ Γ.length)
    (d : DecoratedWalk P b Γ w) :
    let P6 : Fin 10 → Prop := ![IsYBSubcase61 P b s hs d, IsYBSubcase62 P b s hs d,
      IsYBSubcase63 P b s hs d, IsYBSubcase64 P b s hs d, IsYBSubcase65 P b s hs d,
      IsYBSubcase66 P b s hs d, IsYBSubcase67 P b s hs d, IsYBSubcase68 P b s hs d,
      IsYBSubcase69 P b s hs d, IsYBSubcase610 P b s hs d]
    ∀ i j : Fin 10, P6 i → P6 j → i = j := by
  intro P6 i j hi hj
  fin_cases i <;> fin_cases j <;> simp only [P6] at hi hj ⊢ <;>
    (exfalso; first
      | exact absurd hi.2.1 hj.2.1 | exact absurd hj.2.1 hi.2.1
      | exact absurd hi.2.2.1 hj.2.2.1 | exact absurd hj.2.2.1 hi.2.2.1
      | exact absurd hi.2.2.2 hj.2.2.2 | exact absurd hj.2.2.2 hi.2.2.2
      | exact absurd hi.2.2.2.1 hj.2.2.2 | exact absurd hj.2.2.2 hi.2.2.2.1
      | exact absurd hi.2.2.2 hj.2.2.2.1 | exact absurd hj.2.2.2.1 hi.2.2.2
      | exact lt_asymm hi.2.2.2.2 hj.2.2.2.2)

end Case6Subcases

/-! ### Universal local-window invariance wrappers -/

section WindowWrappers

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

omit [Archimedean R] [Nonempty ι] [P.IsIrreducible] in
private lemma case4_active_ind_eval (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i)
    {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1) {w : P.weylGroup}
    {d : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w}
    (hact : IsYBCase4Active P b pre.length (by simp) d) :
    let u := d.1.1 ⟨pre.length, by simp⟩
    let a := P.weylGroupToPerm u⁻¹ α
    let d₀ := ybInd (negRoot P a ∈ b.support ∧ d.1.2 ⟨pre.length, by simp⟩ = true)
    let d₂ := ybInd (a ∈ b.support ∧ d.1.2 ⟨pre.length + 2, by simp⟩ = true)
    d₂ - d₀ = rootSign P b a ∧ (1 - 2 * d₀) * (1 - 2 * d₂) = -1 := by
  dsimp only
  obtain ⟨_, hpos, hneg⟩ := isYBCase4Active_stay_dichotomy P b hcomm hαβ rfl hact
  by_cases ha : b.IsPos (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α)
  · obtain ⟨h0, h2, hmem⟩ := hpos ha
    have hd₀ : ybInd (negRoot P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) ∈ b.support ∧
        d.1.2 ⟨pre.length, by simp⟩ = true) = 0 :=
      ybInd_neg (fun h ↦ Bool.false_ne_true (h0.symm.trans h.2))
    have hd₂ : ybInd (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α ∈ b.support ∧
        d.1.2 ⟨pre.length + 2, by simp⟩ = true) = 1 :=
      ybInd_pos ⟨hmem, h2⟩
    rw [hd₀, hd₂, rootSign_of_isPos P b ha]; norm_num
  · obtain ⟨h0, h2, hmem⟩ := hneg ha
    have hd₀ : ybInd (negRoot P (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α) ∈ b.support ∧
        d.1.2 ⟨pre.length, by simp⟩ = true) = 1 :=
      ybInd_pos ⟨hmem, h0⟩
    have hd₂ : ybInd (P.weylGroupToPerm (d.1.1 ⟨pre.length, by simp⟩)⁻¹ α ∈ b.support ∧
        d.1.2 ⟨pre.length + 2, by simp⟩ = true) = 0 :=
      ybInd_neg (fun h ↦ Bool.false_ne_true (h2.symm.trans h.2))
    rw [hd₀, hd₂, rootSign_of_isNeg P b ha]; norm_num

/-- **Same-path Case 4 ↔ Case 6 sign-reversing invariant theorem**. -/
theorem ybCase4_vs_threeStep_samePath_oppInv
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup}
    {d₁ d₂ : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w}
    (hact : IsYBCase4Active P b pre.length (by simp) d₁)
    (h3 : IsWindowAllMove P b pre.length (by simp) d₂)
    (hws_out : ∀ i (hi : i < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length + 1),
      (i ≤ pre.length ∨ pre.length + 3 ≤ i) → d₂.1.1 ⟨i, hi⟩ = d₁.1.1 ⟨i, hi⟩)
    (hbb_out : ∀ t (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) → d₂.1.2 ⟨t, ht⟩ = d₁.1.2 ⟨t, ht⟩)
    {qM q₀ q₁ q₂ : ℤ}
    (hqM : ybInd (TauCeti.IsQuantumEdge P b (d₁.1.1 ⟨pre.length, by simp⟩)
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹
        (P.reflectionPerm α β)))) = qM)
    (hq₀ : ybInd (TauCeti.IsQuantumEdge P b (d₁.1.1 ⟨pre.length, by simp⟩)
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) = q₀)
    (hq₁ : ybInd (TauCeti.IsQuantumEdge P b
      (d₁.1.1 ⟨pre.length, by simp⟩ *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α))
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))) = q₁)
    (hq₂ : ybInd (TauCeti.IsQuantumEdge P b
      (d₁.1.1 ⟨pre.length, by simp⟩ *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) = q₂)
    (hsgn : rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β) =
      rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ (P.reflectionPerm α β)))
    (hca : (q₀ + q₂) * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) =
      rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) +
        qM * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹
          (P.reflectionPerm α β)))
    (hcc : q₁ * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β) =
      qM * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹
        (P.reflectionPerm α β))) :
    YBOppInv P b lam d₁ d₂ := by
  obtain ⟨_, _, _, hl1, _⟩ := ybA2_alcoveStepCoLevels P b hcomm hlam hαβ hΓ
  obtain ⟨g0, g1, g2⟩ := ybRoot_get' pre suf α (P.reflectionPerm α β) β
  have h4' := (isWindowMiddleMove_iff P b pre.length (by simp) d₁).mp hact.1
  have hw2₁ := (isYBCase4_mid_downStep_iff P b (by simp) hact.1).1
  rw [g1, ← h4'.1] at hw2₁
  obtain ⟨hw1₂, hw2₂, hw3₂, _, _, _, _, _, _, _⟩ :=
    isYBThreeStep_edges_iff P b hcomm hαβ rfl h3
  have hw3₂' : d₂.1.1 ⟨pre.length + 3, by simp⟩ =
      ofIdx P β * d₂.1.1 ⟨pre.length + 2, by simp⟩ := by
    rw [hw3₂, hw2₂, (a2_local_roots P hcomm hαβ _).2.2.2.2.2.2.2.2.2.2.2]
  have hu : d₂.1.1 ⟨pre.length, by simp⟩ = d₁.1.1 ⟨pre.length, by simp⟩ :=
    hws_out pre.length (by simp) (Or.inl le_rfl)
  obtain ⟨hdsub, hdsgn⟩ := case4_active_ind_eval P b hcomm hαβ hact
  obtain ⟨s₁, q₁', c₁', w₁, deg₁⟩ := a2_eval_win4 P b hcomm hlam (by simp) hαβ rfl g0 g1 g2
    ((isDecoratedWalk_iff P b _ w _ _).mp d₁.2).1 hl1 h4'.1 hw2₁ h4'.2.2
  obtain ⟨s₂, q₂', c₂', w₂, deg₂⟩ := a2_eval_win6 P b hcomm hlam (by simp) hαβ rfl g0 g1 g2
    ((isDecoratedWalk_iff P b _ w _ _).mp d₂.2).1 hl1 hw1₂ (hw1₂ ▸ hw2₂) hw3₂'
  rw [hu] at s₂ q₂' c₂' w₂ deg₂
  rw [hq₀, hq₁, hq₂] at q₂' c₂' deg₂
  rw [hqM] at q₁' c₁' deg₁
  have hA : (q₀ + q₂) * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) =
      qM * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹
        (P.reflectionPerm α β)) +
        ybInd (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α ∈ b.support ∧
          d₁.1.2 ⟨pre.length + 2, by simp⟩ = true) -
        ybInd (negRoot P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) ∈ b.support ∧
          d₁.1.2 ⟨pre.length, by simp⟩ = true) := by linarith
  have hinv := window_invariants P b hlam (rfl : _ = _) (s := pre.length) (k := 3) (by simp)
    ((isDecoratedWalk_iff P b _ w _ _).mp d₁.2).1 ((isDecoratedWalk_iff P b _ w _ _).mp d₂.2).1
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hws_out hbb_out (-1)
    (by rw [s₁, s₂, mul_assoc, hdsgn, hsgn]; ring)
    (by rw [q₁', q₂', hA, hcc])
    (by rw [c₁', c₂', hA, hcc])
    (by rw [w₁, w₂])
    (by rw [deg₁, deg₂, hA, hcc])
  simpa only [ybOppInv_iff, neg_one_mul] using hinv

private lemma ybA2_alcoveStepCoLevels_mid_swap
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf)) :
    (AlcovePath.alcoveStepCoLevels P b lam
      (pre ++ [β, P.reflectionPerm α β, α] ++ suf))[pre.length + 1]'(by simp) =
      (AlcovePath.alcoveStepCoLevels P b lam
        (pre ++ [β, P.reflectionPerm α β, α] ++ suf))[pre.length]'(by simp) +
      (AlcovePath.alcoveStepCoLevels P b lam
        (pre ++ [β, P.reflectionPerm α β, α] ++ suf))[pre.length + 2]'(by simp) := by
  obtain ⟨_, hk0, hk2, hl1, hk1⟩ := ybA2_alcoveStepCoLevels P b hcomm hlam hαβ hΓ
  rw [hk1, hl1, hk0, hk2, add_comm]

private lemma ybA2_crossPath_sameInv_of_window
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup}
    {d₁ : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w}
    {d₂ : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w}
    (hws_out : ∀ i (hi : i < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length + 1),
      (i ≤ pre.length ∨ pre.length + 3 ≤ i) →
      d₂.1.1 ⟨i, by simp at hi ⊢; omega⟩ = d₁.1.1 ⟨i, hi⟩)
    (hbb_out : ∀ t (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) →
      d₂.1.2 ⟨t, by simp at ht ⊢; omega⟩ = d₁.1.2 ⟨t, ht⟩)
    (hs : windowSign P b _ d₂.1.1 d₂.1.2 (by simp : pre.length + 3 ≤ _) =
      windowSign P b _ d₁.1.1 d₁.1.2 (by simp : pre.length + 3 ≤ _))
    (hq : windowQwt P b _ d₂.1.1 d₂.1.2 (by simp : pre.length + 3 ≤ _) =
      windowQwt P b _ d₁.1.1 d₁.1.2 (by simp : pre.length + 3 ≤ _))
    (hc : windowQwtCoroot P b _ d₂.1.1 d₂.1.2 (by simp : pre.length + 3 ≤ _) =
      windowQwtCoroot P b _ d₁.1.1 d₁.1.2 (by simp : pre.length + 3 ≤ _))
    (hw : windowWt P b lam _ d₂.1.1 (by simp : pre.length + 3 ≤ _) =
      windowWt P b lam _ d₁.1.1 (by simp : pre.length + 3 ≤ _))
    (hdeg : windowDeg' P b lam _ d₂.1.1 d₂.1.2 (by simp : pre.length + 3 ≤ _) =
      windowDeg' P b lam _ d₁.1.1 d₁.1.2 (by simp : pre.length + 3 ≤ _)) :
    YBSameInv P b lam d₁ d₂ := by
  obtain ⟨hcol_out, _, _, _, _⟩ := ybA2_alcoveStepCoLevels P b hcomm hlam hαβ hΓ
  have hlen : (pre ++ [β, P.reflectionPerm α β, α] ++ suf).length =
      (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length := by simp
  have hinv := window_invariants P b hlam hlen (s := pre.length) (k := 3) (by simp)
    ((isDecoratedWalk_iff P b _ w _ _).mp d₁.2).1 ((isDecoratedWalk_iff P b _ w _ _).mp d₂.2).1
    (fun t ht hout ↦ getElem_pre_mid_suf pre [α, P.reflectionPerm α β, β]
      [β, P.reflectionPerm α β, α] suf rfl ht hout)
    hcol_out hws_out hbb_out 1 (by rw [one_mul]; exact hs) hq hc hw hdeg
  simpa only [ybSameInv_iff, one_mul] using hinv

/-- **Cross-path Case 4 ↔ Case 6 invariant-preserving theorem**. -/
theorem ybCase4_vs_threeStep_crossPath_sameInv
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup}
    {d₁ : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w}
    {d₂ : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w}
    (hact : IsYBCase4Active P b pre.length (by simp) d₁)
    (h3 : IsWindowAllMove P b pre.length (by simp) d₂)
    (hws_out : ∀ i (hi : i < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length + 1),
      (i ≤ pre.length ∨ pre.length + 3 ≤ i) →
      d₂.1.1 ⟨i, by simp at hi ⊢; omega⟩ = d₁.1.1 ⟨i, hi⟩)
    (hbb_out : ∀ t (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) →
      d₂.1.2 ⟨t, by simp at ht ⊢; omega⟩ = d₁.1.2 ⟨t, ht⟩)
    {qM p₀ p₁ p₂ : ℤ}
    (hqM : ybInd (TauCeti.IsQuantumEdge P b (d₁.1.1 ⟨pre.length, by simp⟩)
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹
        (P.reflectionPerm α β)))) = qM)
    (hp₀ : ybInd (TauCeti.IsQuantumEdge P b (d₁.1.1 ⟨pre.length, by simp⟩)
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))) = p₀)
    (hp₁ : ybInd (TauCeti.IsQuantumEdge P b
      (d₁.1.1 ⟨pre.length, by simp⟩ *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) = p₁)
    (hp₂ : ybInd (TauCeti.IsQuantumEdge P b
      (d₁.1.1 ⟨pre.length, by simp⟩ *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β) *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α))
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))) = p₂)
    (hsgn : -rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) =
      rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ (P.reflectionPerm α β)))
    (hca : p₁ * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) =
      rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) +
        qM * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹
          (P.reflectionPerm α β)))
    (hcc : (p₀ + p₂) * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β) =
      qM * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹
        (P.reflectionPerm α β))) :
    YBSameInv P b lam d₁ d₂ := by
  obtain ⟨_, hk0, hk2, hl1, _⟩ := ybA2_alcoveStepCoLevels P b hcomm hlam hαβ hΓ
  have hl1' := ybA2_alcoveStepCoLevels_mid_swap P b hcomm hlam hαβ hΓ
  obtain ⟨g0, g1, g2⟩ := ybRoot_get' pre suf α (P.reflectionPerm α β) β
  obtain ⟨x0, x1, x2⟩ := ybRoot_get' pre suf β (P.reflectionPerm α β) α
  have h4' := (isWindowMiddleMove_iff P b pre.length (by simp) d₁).mp hact.1
  have hw2₁ := (isYBCase4_mid_downStep_iff P b (by simp) hact.1).1
  rw [g1, ← h4'.1] at hw2₁
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ_comm : P.reflectionPerm α β = P.reflectionPerm β α :=
    TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  obtain ⟨hw1₂, hw2₂, hw3₂, _, _, _, _, _, _, _⟩ :=
    isYBThreeStep_edges_iff P b hcomm hβα hγ_comm h3
  have hw3₂' : d₂.1.1 ⟨pre.length + 3, by simp⟩ =
      ofIdx P α * d₂.1.1 ⟨pre.length + 2, by simp⟩ := by
    have hbr := (a2_local_roots P hcomm hβα (d₂.1.1 ⟨pre.length, by simp⟩)).2.2.2.2.2.2.2.2.2.2.2
    rw [← hγ_comm] at hbr
    rw [hw3₂, hw2₂, hbr]
  have hu : d₂.1.1 ⟨pre.length, by simp⟩ = d₁.1.1 ⟨pre.length, by simp⟩ :=
    hws_out pre.length (by simp) (Or.inl le_rfl)
  obtain ⟨hdsub, hdsgn⟩ := case4_active_ind_eval P b hcomm hαβ hact
  obtain ⟨s₁, q₁', c₁', w₁, deg₁⟩ := a2_eval_win4 P b hcomm hlam (by simp) hαβ rfl g0 g1 g2
    ((isDecoratedWalk_iff P b _ w _ _).mp d₁.2).1 hl1 h4'.1 hw2₁ h4'.2.2
  obtain ⟨s₂, q₂', c₂', w₂, deg₂⟩ := a2_eval_win6 P b hcomm hlam (by simp) hβα hγ_comm x0 x1 x2
    ((isDecoratedWalk_iff P b _ w _ _).mp d₂.2).1 hl1' hw1₂ (hw1₂ ▸ hw2₂) hw3₂'
  rw [hu] at s₂ q₂' c₂' w₂ deg₂
  rw [hp₀, hp₁, hp₂] at q₂' c₂' deg₂
  rw [hk0, hk2] at w₂ deg₂
  rw [hqM] at q₁' c₁' deg₁
  have hA : p₁ * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) =
      qM * rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹
        (P.reflectionPerm α β)) +
        ybInd (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α ∈ b.support ∧
          d₁.1.2 ⟨pre.length + 2, by simp⟩ = true) -
        ybInd (negRoot P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) ∈ b.support ∧
          d₁.1.2 ⟨pre.length, by simp⟩ = true) := by linarith
  exact ybA2_crossPath_sameInv_of_window P b hcomm hlam hαβ hΓ hws_out hbb_out
    (by rw [s₁, s₂, mul_assoc, hdsgn, ← hsgn]; ring)
    (by rw [q₁', q₂', hA, hcc, add_comm])
    (by rw [c₁', c₂', hA, hcc, add_comm])
    (by rw [w₁, w₂, add_comm ((AlcovePath.alcoveStepCoLevels P b lam _)[pre.length + 2]'(by simp)),
      add_comm])
    (by rw [deg₁, deg₂, hA, hcc]; ring)

/-- **Cross-path 3-step ↔ 3-step invariant-preserving theorem**. -/
theorem ybThreeStep_vs_threeStep_crossPath_sameInv
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup}
    {d₁ : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w}
    {d₂ : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w}
    (h3₁ : IsWindowAllMove P b pre.length (by simp) d₁)
    (h3₂ : IsWindowAllMove P b pre.length (by simp) d₂)
    (hws_out : ∀ i (hi : i < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length + 1),
      (i ≤ pre.length ∨ pre.length + 3 ≤ i) →
      d₂.1.1 ⟨i, by simp at hi ⊢; omega⟩ = d₁.1.1 ⟨i, hi⟩)
    (hbb_out : ∀ t (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) →
      d₂.1.2 ⟨t, by simp at ht ⊢; omega⟩ = d₁.1.2 ⟨t, ht⟩)
    {q₀ q₁ q₂ p₀ p₁ p₂ : ℤ}
    (hq₀ : ybInd (TauCeti.IsQuantumEdge P b (d₁.1.1 ⟨pre.length, by simp⟩)
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) = q₀)
    (hq₁ : ybInd (TauCeti.IsQuantumEdge P b
      (d₁.1.1 ⟨pre.length, by simp⟩ *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α))
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))) = q₁)
    (hq₂ : ybInd (TauCeti.IsQuantumEdge P b
      (d₁.1.1 ⟨pre.length, by simp⟩ *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) = q₂)
    (hp₀ : ybInd (TauCeti.IsQuantumEdge P b (d₁.1.1 ⟨pre.length, by simp⟩)
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))) = p₀)
    (hp₁ : ybInd (TauCeti.IsQuantumEdge P b
      (d₁.1.1 ⟨pre.length, by simp⟩ *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α))) = p₁)
    (hp₂ : ybInd (TauCeti.IsQuantumEdge P b
      (d₁.1.1 ⟨pre.length, by simp⟩ *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β) *
        ofIdx P (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α))
      (TauCeti.posRootAbs P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))) = p₂)
    (hsgn : rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ α) =
      rootSign P b (P.weylGroupToPerm (d₁.1.1 ⟨pre.length, by simp⟩)⁻¹ β))
    (hp₁_eq : p₁ = q₀ + q₂) (hp02_eq : p₀ + p₂ = q₁) :
    YBSameInv P b lam d₁ d₂ := by
  obtain ⟨_, hk0, hk2, hl1, _⟩ := ybA2_alcoveStepCoLevels P b hcomm hlam hαβ hΓ
  have hl1' := ybA2_alcoveStepCoLevels_mid_swap P b hcomm hlam hαβ hΓ
  obtain ⟨g0, g1, g2⟩ := ybRoot_get' pre suf α (P.reflectionPerm α β) β
  obtain ⟨x0, x1, x2⟩ := ybRoot_get' pre suf β (P.reflectionPerm α β) α
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ_comm : P.reflectionPerm α β = P.reflectionPerm β α :=
    TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  obtain ⟨hw1₁, hw2₁, hw3₁, _, _, _, _, _, _, _⟩ :=
    isYBThreeStep_edges_iff P b hcomm hαβ rfl h3₁
  obtain ⟨hw1₂, hw2₂, hw3₂, _, _, _, _, _, _, _⟩ :=
    isYBThreeStep_edges_iff P b hcomm hβα hγ_comm h3₂
  have hw3₁' : d₁.1.1 ⟨pre.length + 3, by simp⟩ =
      ofIdx P β * d₁.1.1 ⟨pre.length + 2, by simp⟩ := by
    rw [hw3₁, hw2₁, (a2_local_roots P hcomm hαβ _).2.2.2.2.2.2.2.2.2.2.2]
  have hw3₂' : d₂.1.1 ⟨pre.length + 3, by simp⟩ =
      ofIdx P α * d₂.1.1 ⟨pre.length + 2, by simp⟩ := by
    have hbr := (a2_local_roots P hcomm hβα (d₂.1.1 ⟨pre.length, by simp⟩)).2.2.2.2.2.2.2.2.2.2.2
    rw [← hγ_comm] at hbr
    rw [hw3₂, hw2₂, hbr]
  have hu : d₂.1.1 ⟨pre.length, by simp⟩ = d₁.1.1 ⟨pre.length, by simp⟩ :=
    hws_out pre.length (by simp) (Or.inl le_rfl)
  obtain ⟨s₁, q₁', c₁', w₁, deg₁⟩ := a2_eval_win6 P b hcomm hlam (by simp) hαβ rfl g0 g1 g2
    ((isDecoratedWalk_iff P b _ w _ _).mp d₁.2).1 hl1 hw1₁ (hw1₁ ▸ hw2₁) hw3₁'
  obtain ⟨s₂, q₂', c₂', w₂, deg₂⟩ := a2_eval_win6 P b hcomm hlam (by simp) hβα hγ_comm x0 x1 x2
    ((isDecoratedWalk_iff P b _ w _ _).mp d₂.2).1 hl1' hw1₂ (hw1₂ ▸ hw2₂) hw3₂'
  rw [hq₀, hq₁, hq₂] at q₁' c₁' deg₁
  rw [hu] at s₂ q₂' c₂' w₂ deg₂
  rw [hp₀, hp₁, hp₂] at q₂' c₂' deg₂
  rw [hk0, hk2] at w₂ deg₂
  exact ybA2_crossPath_sameInv_of_window P b hcomm hlam hαβ hΓ hws_out hbb_out
    (by rw [s₁, s₂, hsgn])
    (by rw [q₁', q₂', hp₁_eq, hp02_eq, add_comm])
    (by rw [c₁', c₂', hp₁_eq, hp02_eq, add_comm])
    (by rw [w₁, w₂, add_comm ((AlcovePath.alcoveStepCoLevels P b lam _)[pre.length + 2]'(by simp)),
      add_comm])
    (by rw [deg₁, deg₂, hp₁_eq, hp02_eq]; ring)

/-- **Cross-path inactive Case 4 (Subcase 4.8) invariant-preserving theorem**. -/
theorem ybCase4_inactive_crossPath_sameInv
    (hcomm : ∀ i j, P.pairingIn ℤ i j = P.pairingIn ℤ j i) {lam : M}
    (hlam : lam ∈ P.weightLattice) {pre suf : List ι} {α β : ι} (hαβ : P.pairingIn ℤ α β = -1)
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, P.reflectionPerm α β, β] ++ suf))
    {w : P.weylGroup}
    {d₁ : DecoratedWalk P b (pre ++ [α, P.reflectionPerm α β, β] ++ suf) w}
    {d₂ : DecoratedWalk P b (pre ++ [β, P.reflectionPerm α β, α] ++ suf) w}
    (h48₁ : IsYBSubcase48 P b pre.length (by simp) d₁)
    (h48₂ : IsYBSubcase48 P b pre.length (by simp) d₂)
    (hws_out : ∀ i (hi : i < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length + 1),
      (i ≤ pre.length ∨ pre.length + 3 ≤ i) →
      d₂.1.1 ⟨i, by simp at hi ⊢; omega⟩ = d₁.1.1 ⟨i, hi⟩)
    (hbb_out : ∀ t (ht : t < (pre ++ [α, P.reflectionPerm α β, β] ++ suf).length),
      (t < pre.length ∨ pre.length + 3 ≤ t) →
      d₂.1.2 ⟨t, by simp at ht ⊢; omega⟩ = d₁.1.2 ⟨t, ht⟩) :
    YBSameInv P b lam d₁ d₂ := by
  obtain ⟨_, hk0, hk2, hl1, _⟩ := ybA2_alcoveStepCoLevels P b hcomm hlam hαβ hΓ
  have hl1' := ybA2_alcoveStepCoLevels_mid_swap P b hcomm hlam hαβ hΓ
  obtain ⟨g0, g1, g2⟩ := ybRoot_get' pre suf α (P.reflectionPerm α β) β
  obtain ⟨x0, x1, x2⟩ := ybRoot_get' pre suf β (P.reflectionPerm α β) α
  have h4₁' := (isWindowMiddleMove_iff P b pre.length (by simp) d₁).mp h48₁.1
  have h4₂' := (isWindowMiddleMove_iff P b pre.length (by simp) d₂).mp h48₂.1
  have hw2₁ := (isYBCase4_mid_downStep_iff P b (by simp) h48₁.1).1
  have hw2₂ := (isYBCase4_mid_downStep_iff P b (by simp) h48₂.1).1
  rw [g1, ← h4₁'.1] at hw2₁; rw [x1, ← h4₂'.1] at hw2₂
  have hβα : P.pairingIn ℤ β α = -1 := (hcomm β α).trans hαβ
  have hγ_comm : P.reflectionPerm α β = P.reflectionPerm β α :=
    TauCeti.reflectionPerm_comm_of_pairingIn_neg_one P hcomm hαβ
  have hu : d₂.1.1 ⟨pre.length, by simp⟩ = d₁.1.1 ⟨pre.length, by simp⟩ :=
    hws_out pre.length (by simp) (Or.inl le_rfl)
  obtain ⟨s₁, q₁', c₁', w₁, deg₁⟩ := a2_eval_win4 P b hcomm hlam (by simp) hαβ rfl g0 g1 g2
    (bb := d₁.1.2) ((isDecoratedWalk_iff P b _ w _ _).mp d₁.2).1 hl1 h4₁'.1 hw2₁ h4₁'.2.2
  obtain ⟨s₂, q₂', c₂', w₂, deg₂⟩ := a2_eval_win4 P b hcomm hlam (by simp) hβα hγ_comm x0 x1 x2
    (bb := d₂.1.2) ((isDecoratedWalk_iff P b _ w _ _).mp d₂.2).1 hl1' h4₂'.1 hw2₂ h4₂'.2.2
  rw [h48₁.2.1, h48₁.2.2] at s₁ q₁' c₁' deg₁
  rw [hu] at s₂ q₂' c₂' w₂ deg₂
  rw [h48₂.2.1, h48₂.2.2] at s₂ q₂' c₂' deg₂
  rw [hk0, hk2] at w₂ deg₂
  have hz : ∀ p : Prop, ybInd (p ∧ false = true) = 0 := fun _ ↦ ybInd_neg (by simp)
  simp only [hz] at s₁ q₁' c₁' deg₁ s₂ q₂' c₂' deg₂
  exact ybA2_crossPath_sameInv_of_window P b hcomm hlam hαβ hΓ hws_out hbb_out
    (by rw [s₁, s₂])
    (by rw [q₁', q₂']; module)
    (by rw [c₁', c₂']; module)
    (by rw [w₁, w₂, add_comm ((AlcovePath.alcoveStepCoLevels P b lam _)[pre.length + 2]'(by simp)),
      add_comm])
    (by rw [deg₁, deg₂]; ring)

end WindowWrappers

end PaperLib.RootPairing.SemiInfiniteFlag
