module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.GridPassage

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
# Seppäläinen's Burke Identity and Rectangle Upper Tails for Planar Percolation

This module proves Seppäläinen's exact 4-state Burke stationarity identity for directed planar
longest-common-subsequence percolation and establishes universal upper expectation and exponential
upper-tail bounds for `TauCeti.gridLcsLen` on `Ber(p)^⊗(R × C)` grids:

1. **Seppäläinen's 4-state Burke invariance (`TauCeti.burkeOutTop`, `TauCeti.burkeOutRight`,
   `TauCeti.burke_cell_weight_eq`, `TauCeti.sum_burkeGridRightBoundary_weight_eq`,
   `TauCeti.expected_stationary_gridPassage_eq`)**: proves that whenever
   `α * β = p * (1 - α) * (1 - β)`, sweeping independent `Ber(α)^⊗C` top increments and
   `Ber(p)^⊗(R × C)` bulk indicators through `Ber(β)^⊗R` left increments outputs an exact
   `Ber(β)^⊗R` right-boundary increment vector, giving exact stationary expectation `R * β + C * α`.
2. **Universal rectangle upper expectation and exponential tail
   (`TauCeti.bernoulliGrid_expected_le`, `TauCeti.bernoulliGrid_upper_tail_le`)**: optimizes the
   tilted balance parameters `(α_θ, β_θ)` at `θ = √(R / C)` to prove `𝔼[gridLcsLen] ≤ 2 * √(R C p)`
   and its Bernstein exponential upper tail on arbitrary rectangles.

## Main declarations

- `TauCeti.burkeOutTop`, `TauCeti.burkeOutRight`, `TauCeti.burke_cell_weight_eq`
- `TauCeti.burkeColSweep`, `TauCeti.sum_burkeColSweep_weight_eq`
- `TauCeti.burkeGridRightBoundary`, `TauCeti.sum_burkeGridRightBoundary_weight_eq`
- `TauCeti.gridPassage_bool_eq_top_add_right`, `TauCeti.expected_stationary_gridPassage_eq`
- `TauCeti.bernoulliGrid_expected_le`, `TauCeti.bernoulliGrid_upper_tail_le`
-/

open Finset Function Set

namespace TauCeti

private lemma sum4_rot {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d) =
      ∑ d : D, ∑ a : A, ∑ b : B, ∑ c : C, f a b c d := by
  let e : (A × B × C × D) ≃ (D × A × B × C) :=
    { toFun := fun q ↦ (q.2.2.2, q.1, q.2.1, q.2.2.1)
      invFun := fun q ↦ (q.2.1, q.2.2.1, q.2.2.2, q.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let g : D × A × B × C → ℝ := fun q ↦ f q.2.1 q.2.2.1 q.2.2.2 q.1
  have h1 : (∑ q : A × B × C × D, g (e q)) = ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d := by
    simp only [Fintype.sum_prod_type, g, e]; rfl
  have h2 : (∑ q : D × A × B × C, g q) = ∑ d : D, ∑ a : A, ∑ b : B, ∑ c : C, f a b c d := by
    simp only [Fintype.sum_prod_type, g]
  rw [← h1, ← h2]
  exact Equiv.sum_comp e g

private lemma sum6_reord {A B C D E F : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype F] (f : A → B → C → D → E → F → ℝ) :
    (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, ∑ x : F, f a b c d e x) =
      ∑ b : B, ∑ x : F, ∑ e : E, ∑ a : A, ∑ c : C, ∑ d : D, f a b c d e x := by
  let eqv : (A × B × C × D × E × F) ≃ (B × F × E × A × C × D) :=
    { toFun := fun q ↦ (q.2.1, q.2.2.2.2.2, q.2.2.2.2.1, q.1, q.2.2.1, q.2.2.2.1)
      invFun := fun q ↦ (q.2.2.2.1, q.1, q.2.2.2.2.1, q.2.2.2.2.2, q.2.2.1, q.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let g : B × F × E × A × C × D → ℝ :=
    fun q ↦ f q.2.2.2.1 q.1 q.2.2.2.2.1 q.2.2.2.2.2 q.2.2.1 q.2.1
  have h1 : (∑ q : A × B × C × D × E × F, g (eqv q)) =
      ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, ∑ x : F, f a b c d e x := by
    simp only [Fintype.sum_prod_type, g, eqv]; rfl
  have h2 : (∑ q : B × F × E × A × C × D, g q) =
      ∑ b : B, ∑ x : F, ∑ e : E, ∑ a : A, ∑ c : C, ∑ d : D, f a b c d e x := by
    simp only [Fintype.sum_prod_type, g]
  rw [← h1, ← h2]
  exact Equiv.sum_comp eqv g

/-! ### Seppäläinen's 4-state Burke identity and stationary expectation -/

section BurkeIdentity

/-- Outgoing bottom-edge Boolean indicator `max(a, b, e) - b` of a single Burke cell. -/
@[expose] public def burkeOutTop (a b e : Bool) : Bool :=
  (!b) && (a || e)

/-- Outgoing right-edge Boolean indicator `max(a, b, e) - a` of a single Burke cell. -/
@[expose] public def burkeOutRight (a b e : Bool) : Bool :=
  (!a) && (b || e)

/-- **4-State Burke Single-Cell Invariance**: whenever `α * β = p * (1 - α) * (1 - β)`, pushing
`(a, b, e) ~ Ber(α) ⊗ Ber(β) ⊗ Ber(p)` through `(burkeOutTop, burkeOutRight)` yields exact law
`Ber(α) ⊗ Ber(β)`. -/
public theorem burke_cell_weight_eq {α β p : ℝ} (hbal : α * β = p * (1 - α) * (1 - β))
    (a' b' : Bool) :
    (∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
      (if a then α else 1 - α) * (if b then β else 1 - β) * (if e then p else 1 - p) *
        if burkeOutTop a b e = a' ∧ burkeOutRight a b e = b' then 1 else 0) =
      (if a' then α else 1 - α) * (if b' then β else 1 - β) := by
  simp only [Fintype.sum_bool, burkeOutTop, burkeOutRight]
  cases a' <;> cases b' <;> simp <;> nlinarith [hbal]

/-- Column-sweep operator mapping incoming top bit `a₀ : Bool`, left-column bit vector
`left : Fin R → Bool`, and bulk column `col : Fin R → Bool` to the outgoing right-column bit
vector `Fin R → Bool`. -/
@[expose] public def burkeColSweep {R : ℕ} (a₀ : Bool) (left col : Fin R → Bool) :
    Fin R → Bool :=
  match R with
  | 0 => fun i ↦ Fin.elim0 i
  | _ + 1 =>
    let a₁ := burkeOutTop a₀ (left 0) (col 0)
    let r₀ := burkeOutRight a₀ (left 0) (col 0)
    Fin.cons r₀ (burkeColSweep a₁ (Fin.tail left) (Fin.tail col))

private lemma burkeColSweep_cons {R : ℕ} (a₀ b₀ c₀ : Bool) (left' col' : Fin R → Bool) :
    burkeColSweep a₀ (Fin.cons b₀ left') (Fin.cons c₀ col') =
      Fin.cons (burkeOutRight a₀ b₀ c₀) (burkeColSweep (burkeOutTop a₀ b₀ c₀) left' col') := rfl

private lemma gridPassage_bool_diff_le_one {R C : ℕ} (top : Fin C → Bool) (left : Fin R → Bool)
    (η : Fin R → Fin C → Bool) :
    (∀ (r : Fin (R + 1)) (j : Fin C),
      gridPassage (fun k ↦ if top k then 1 else 0)
          (fun k ↦ if left k then 1 else 0) η r j.castSucc ≤
        gridPassage (fun k ↦ if top k then 1 else 0)
          (fun k ↦ if left k then 1 else 0) η r j.succ ∧
      gridPassage (fun k ↦ if top k then 1 else 0)
          (fun k ↦ if left k then 1 else 0) η r j.succ ≤
        gridPassage (fun k ↦ if top k then 1 else 0)
          (fun k ↦ if left k then 1 else 0) η r j.castSucc + 1) ∧
    (∀ (i : Fin R) (c : Fin (C + 1)),
      gridPassage (fun k ↦ if top k then 1 else 0)
          (fun k ↦ if left k then 1 else 0) η i.castSucc c ≤
        gridPassage (fun k ↦ if top k then 1 else 0)
          (fun k ↦ if left k then 1 else 0) η i.succ c ∧
      gridPassage (fun k ↦ if top k then 1 else 0)
          (fun k ↦ if left k then 1 else 0) η i.succ c ≤
        gridPassage (fun k ↦ if top k then 1 else 0)
          (fun k ↦ if left k then 1 else 0) η i.castSucc c + 1) := by
  let G := gridPassage (fun k ↦ if top k then 1 else 0) (fun k ↦ if left k then 1 else 0) η
  suffices ∀ s : ℕ,
      (∀ (r : Fin (R + 1)) (j : Fin C), r.1 + j.succ.1 ≤ s →
        G r j.castSucc ≤ G r j.succ ∧ G r j.succ ≤ G r j.castSucc + 1) ∧
      (∀ (i : Fin R) (c : Fin (C + 1)), i.succ.1 + c.1 ≤ s →
        G i.castSucc c ≤ G i.succ c ∧ G i.succ c ≤ G i.castSucc c + 1) by
    exact ⟨fun r j ↦ (this (r.1 + j.succ.1)).1 r j le_rfl,
      fun i c ↦ (this (i.succ.1 + c.1)).2 i c le_rfl⟩
  intro s
  induction s with
  | zero =>
    refine ⟨fun r j h ↦ ?_, fun i c h ↦ ?_⟩ <;> simp [Fin.val_succ] at h
  | succ s ih =>
    refine ⟨fun r j ↦ ?_, fun i c ↦ ?_⟩
    · refine Fin.cases ?_ (fun i hrj ↦ ?_) r
      · intro _
        dsimp [G]; rw [gridPassage_zero_succ]; cases top j <;> simp
      · have h1 := ih.1 i.castSucc j (by simp [Fin.val_succ, Fin.val_castSucc] at hrj ⊢; omega)
        have h2 := ih.2 i j.castSucc (by simp [Fin.val_succ, Fin.val_castSucc] at hrj ⊢; omega)
        dsimp [G] at h1 h2 ⊢
        rw [gridPassage_succ_succ]
        cases η i j <;> simp <;> omega
    · refine Fin.cases ?_ (fun j hic ↦ ?_) c
      · intro _
        dsimp [G]; rw [gridPassage_succ_zero]; cases left i <;> simp
      · have h1 := ih.1 i.castSucc j (by simp [Fin.val_succ, Fin.val_castSucc] at hic ⊢; omega)
        have h2 := ih.2 i j.castSucc (by simp [Fin.val_succ, Fin.val_castSucc] at hic ⊢; omega)
        dsimp [G] at h1 h2 ⊢
        rw [gridPassage_succ_succ]
        cases η i j <;> simp <;> omega

private lemma burkeColSweep_spec {R : ℕ} (a₀ : Bool) (left col : Fin R → Bool) :
    ∀ i : Fin R,
      let G := gridPassage (C := 1) (fun _ ↦ if a₀ then 1 else 0) (fun k ↦ if left k then 1 else 0)
        (fun k _ ↦ col k)
      G i.succ (Fin.last 1) - G i.castSucc (Fin.last 1) =
        if burkeColSweep a₀ left col i then 1 else 0 := by
  induction R generalizing a₀ with
  | zero => intro i; exact Fin.elim0 i
  | succ R ih =>
    intro i
    let G := gridPassage (C := 1) (fun _ ↦ if a₀ then 1 else 0) (fun k ↦ if left k then 1 else 0)
      (fun k _ ↦ col k)
    have h00 : G 0 0 = 0 := gridPassage_zero_zero _ _ _
    have h01 : G 0 1 = if a₀ then 1 else 0 := by
      dsimp [G]
      rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, gridPassage_zero_succ]
      change G 0 0 + _ = _; rw [h00, zero_add]
    have h10 : G 1 0 = if left 0 then 1 else 0 := by
      dsimp [G]
      rw [show (1 : Fin (R + 2)) = (0 : Fin (R + 1)).succ from rfl, gridPassage_succ_zero]
      change G 0 0 + _ = _; rw [h00, zero_add]
    have h11 : G 1 1 = max (max (if a₀ then 1 else 0) (if left 0 then 1 else 0))
        (if col 0 then 1 else 0) := by
      dsimp [G]
      rw [show (1 : Fin (R + 2)) = (0 : Fin (R + 1)).succ from rfl,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, gridPassage_succ_succ]
      change max (max (G 0 1) (G 1 0)) (G 0 0 + _) = _
      rw [h01, h10, h00, zero_add]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · change G 1 1 - G 0 1 = if burkeOutRight a₀ (left 0) (col 0) then 1 else 0
      rw [h11, h01]
      cases a₀ <;> cases b : left 0 <;> cases c : col 0 <;> decide
    · have ha₁ : G 1 1 = G 1 0 + if burkeOutTop a₀ (left 0) (col 0) then 1 else 0 := by
        rw [h11, h10]; dsimp [burkeOutTop]
        cases a₀ <;> cases b : left 0 <;> cases c : col 0 <;> decide
      let a₁ := burkeOutTop a₀ (left 0) (col 0)
      let G' := gridPassage (C := 1) (fun _ ↦ if a₁ then 1 else 0)
        (fun k ↦ if Fin.tail left k then 1 else 0) (fun k _ ↦ Fin.tail col k)
      have hshift : ∀ (r : Fin (R + 1)) (c : Fin 2), G r.succ c = G 1 0 + G' r c := by
        intro r
        induction r using Fin.induction with
        | zero =>
          intro c
          refine Fin.cases ?_ (fun c' ↦ ?_) c
          · simp [G']
          · fin_cases c'
            change G 1 1 = G 1 0 + G' 0 1
            rw [ha₁]; dsimp [G']
            rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, gridPassage_zero_succ,
              show (0 : Fin 1).castSucc = 0 from rfl, gridPassage_zero_zero, zero_add]
        | succ r' ihr =>
          intro c
          refine Fin.cases ?_ (fun c' ↦ ?_) c
          · have hr0 : G r'.castSucc.succ 0 = G 1 0 + G' r'.castSucc 0 := ihr 0
            dsimp [G, G'] at hr0 ⊢
            rw [gridPassage_succ_zero, gridPassage_succ_zero, ← Fin.succ_castSucc, hr0,
              Fin.tail, add_assoc]
          · fin_cases c'
            have hr1 : G r'.castSucc.succ 1 = G 1 0 + G' r'.castSucc 1 := ihr 1
            have hr0 : G r'.castSucc.succ 0 = G 1 0 + G' r'.castSucc 0 := ihr 0
            have hprev_left : G r'.succ.succ 0 = G 1 0 + G' r'.succ 0 := by
              dsimp [G, G'] at hr0 ⊢
              rw [gridPassage_succ_zero, gridPassage_succ_zero, ← Fin.succ_castSucc, hr0,
                Fin.tail, add_assoc]
            have hg_lhs : G r'.succ.succ (0 : Fin 1).succ =
                max (max (G r'.castSucc.succ 1) (G r'.succ.succ 0))
                  (G r'.castSucc.succ 0 + if col r'.succ then 1 else 0) := by
              dsimp [G]
              rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, gridPassage_succ_succ,
                ← Fin.succ_castSucc, show (0 : Fin 1).succ = 1 from rfl,
                show (0 : Fin 1).castSucc = 0 from rfl]
            have hg_rhs : G' r'.succ (0 : Fin 1).succ =
                max (max (G' r'.castSucc 1) (G' r'.succ 0))
                  (G' r'.castSucc 0 + if Fin.tail col r' then 1 else 0) := by
              dsimp [G']
              rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, gridPassage_succ_succ,
                show (0 : Fin 1).succ = 1 from rfl, show (0 : Fin 1).castSucc = 0 from rfl]
            have hcol_eq : Fin.tail col r' = col r'.succ := rfl
            change G r'.succ.succ (0 : Fin 1).succ = G 1 0 + G' r'.succ (0 : Fin 1).succ
            rw [hg_lhs, hg_rhs, hr1, hprev_left, hr0, hcol_eq]
            omega
      have hs1 := hshift i'.succ (Fin.last 1)
      have hs0 := hshift i'.castSucc (Fin.last 1)
      change G i'.succ.succ (Fin.last 1) - G i'.castSucc.succ (Fin.last 1) = _
      rw [hs1, hs0, Nat.add_sub_add_left]
      exact ih a₁ (Fin.tail left) (Fin.tail col) i'

/-- **1D Column-Sweep Burke Invariance**: pushing
`(a₀, left, col) ~ Ber(α) ⊗ Ber(β)^⊗R ⊗ Ber(p)^⊗R` through `burkeColSweep` yields exact law
`Ber(β)^⊗R`. -/
public theorem sum_burkeColSweep_weight_eq {R : ℕ} {α β p : ℝ}
    (hbal : α * β = p * (1 - α) * (1 - β)) (out : Fin R → Bool) :
    (∑ a₀ : Bool, ∑ left : Fin R → Bool, ∑ col : Fin R → Bool,
      (if a₀ then α else 1 - α) * bernoulliVecWeight β left * bernoulliVecWeight p col *
        if burkeColSweep a₀ left col = out then 1 else 0) =
      bernoulliVecWeight β out := by
  induction R with
  | zero =>
    have hout : ∀ f : Fin 0 → Bool, f = out := fun f ↦ Subsingleton.elim f out
    simp [hout, bernoulliVecWeight_def]
  | succ R ih =>
    let e : (Bool × (Fin R → Bool)) ≃ (Fin (R + 1) → Bool) :=
      { toFun := fun q ↦ Fin.cons q.1 q.2
        invFun := fun x ↦ (x 0, Fin.tail x)
        left_inv := fun q ↦ by simp
        right_inv := fun x ↦ Fin.cons_self_tail x }
    have hrew : ∀ f : (Fin (R + 1) → Bool) → ℝ,
        (∑ x : Fin (R + 1) → Bool, f x) = ∑ b : Bool, ∑ y : Fin R → Bool, f (Fin.cons b y) := by
      intro f; rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl
    simp_rw [hrew]
    have hw : ∀ (q : ℝ) (b : Bool) (y : Fin R → Bool),
        bernoulliVecWeight q (Fin.cons b y) =
          (if b then q else 1 - q) * bernoulliVecWeight q y := by
      intro q b y; simp [bernoulliVecWeight_def, Fin.prod_univ_succ]
    simp_rw [hw]
    have heq_cons : ∀ (r₀ : Bool) (rest : Fin R → Bool),
        (Fin.cons r₀ rest = out) ↔ (r₀ = out 0 ∧ rest = Fin.tail out) := by
      intro r₀ rest
      exact ⟨fun h ↦ by subst h; simp, fun ⟨h0, ht⟩ ↦ by rw [h0, ht, Fin.cons_self_tail]⟩
    have hsum : (∑ a₀ : Bool, ∑ b₀ : Bool, ∑ left' : Fin R → Bool, ∑ c₀ : Bool,
          ∑ col' : Fin R → Bool,
          (if a₀ then α else 1 - α) * ((if b₀ then β else 1 - β) * bernoulliVecWeight β left') *
            ((if c₀ then p else 1 - p) * bernoulliVecWeight p col') *
            if burkeColSweep a₀ (Fin.cons b₀ left') (Fin.cons c₀ col') = out then 1 else 0) =
        ∑ a₀ : Bool, ∑ b₀ : Bool, ∑ c₀ : Bool,
          ((if a₀ then α else 1 - α) * (if b₀ then β else 1 - β) * (if c₀ then p else 1 - p) *
            if burkeOutRight a₀ b₀ c₀ = out 0 then 1 else 0) *
            (∑ left' : Fin R → Bool, ∑ col' : Fin R → Bool,
              bernoulliVecWeight β left' * bernoulliVecWeight p col' *
                if burkeColSweep (burkeOutTop a₀ b₀ c₀) left' col' = Fin.tail out
                  then 1 else 0) := by
      refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun b₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun left' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col' _ ↦ ?_
      rw [burkeColSweep_cons]
      simp only [heq_cons]
      by_cases h1 : burkeOutRight a₀ b₀ c₀ = out 0
      · by_cases h2 : burkeColSweep (burkeOutTop a₀ b₀ c₀) left' col' = Fin.tail out
        · simp only [h1, h2, and_self, ↓reduceIte]; ring
        · simp [h1, h2]
      · simp [h1]
    rw [hsum]
    have hsplit_a1 : ∀ (a₀ b₀ c₀ : Bool),
        ((if a₀ then α else 1 - α) * (if b₀ then β else 1 - β) * (if c₀ then p else 1 - p) *
          if burkeOutRight a₀ b₀ c₀ = out 0 then 1 else 0) *
          (∑ left' : Fin R → Bool, ∑ col' : Fin R → Bool,
            bernoulliVecWeight β left' * bernoulliVecWeight p col' *
              if burkeColSweep (burkeOutTop a₀ b₀ c₀) left' col' = Fin.tail out then 1 else 0) =
        ∑ a₁ : Bool,
          ((if a₀ then α else 1 - α) * (if b₀ then β else 1 - β) * (if c₀ then p else 1 - p) *
            if burkeOutTop a₀ b₀ c₀ = a₁ ∧ burkeOutRight a₀ b₀ c₀ = out 0 then 1 else 0) *
          (∑ left' : Fin R → Bool, ∑ col' : Fin R → Bool,
            bernoulliVecWeight β left' * bernoulliVecWeight p col' *
              if burkeColSweep a₁ left' col' = Fin.tail out then 1 else 0) := by
      intro a₀ b₀ c₀
      rw [Fintype.sum_bool]
      by_cases hright : burkeOutRight a₀ b₀ c₀ = out 0 <;>
        cases burkeOutTop a₀ b₀ c₀ <;> simp [hright]
    simp_rw [hsplit_a1]
    have hcomm_a1 : (∑ a₀ : Bool, ∑ b₀ : Bool, ∑ c₀ : Bool, ∑ a₁ : Bool,
          ((if a₀ then α else 1 - α) * (if b₀ then β else 1 - β) * (if c₀ then p else 1 - p) *
            if burkeOutTop a₀ b₀ c₀ = a₁ ∧ burkeOutRight a₀ b₀ c₀ = out 0 then 1 else 0) *
          (∑ left' : Fin R → Bool, ∑ col' : Fin R → Bool,
            bernoulliVecWeight β left' * bernoulliVecWeight p col' *
              if burkeColSweep a₁ left' col' = Fin.tail out then 1 else 0)) =
        ∑ a₁ : Bool,
          (∑ a₀ : Bool, ∑ b₀ : Bool, ∑ c₀ : Bool,
            (if a₀ then α else 1 - α) * (if b₀ then β else 1 - β) * (if c₀ then p else 1 - p) *
              if burkeOutTop a₀ b₀ c₀ = a₁ ∧ burkeOutRight a₀ b₀ c₀ = out 0 then 1 else 0) *
          (∑ left' : Fin R → Bool, ∑ col' : Fin R → Bool,
            bernoulliVecWeight β left' * bernoulliVecWeight p col' *
              if burkeColSweep a₁ left' col' = Fin.tail out then 1 else 0) := by
      simp only [Fintype.sum_bool]; ring
    rw [hcomm_a1]
    simp_rw [burke_cell_weight_eq hbal _ (out 0)]
    have hfactor : (∑ a₁ : Bool,
          ((if a₁ then α else 1 - α) * (if out 0 then β else 1 - β)) *
          (∑ left' : Fin R → Bool, ∑ col' : Fin R → Bool,
            bernoulliVecWeight β left' * bernoulliVecWeight p col' *
              if burkeColSweep a₁ left' col' = Fin.tail out then 1 else 0)) =
        (if out 0 then β else 1 - β) *
          (∑ a₁ : Bool, ∑ left' : Fin R → Bool, ∑ col' : Fin R → Bool,
            (if a₁ then α else 1 - α) * bernoulliVecWeight β left' * bernoulliVecWeight p col' *
              if burkeColSweep a₁ left' col' = Fin.tail out then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun left' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun col' _ ↦ by ring
    rw [hfactor, ih (Fin.tail out), ← hw β (out 0) (Fin.tail out), Fin.cons_self_tail]

/-- Multi-column sweep of `burkeColSweep` across `C` columns. -/
@[expose] public def burkeGridRightBoundary {R C : ℕ} (top : Fin C → Bool)
    (left : Fin R → Bool) (η : Fin R → Fin C → Bool) : Fin R → Bool :=
  match C with
  | 0 => left
  | _ + 1 =>
    let mid := burkeGridRightBoundary (Fin.init top) left (fun i ↦ Fin.init (η i))
    burkeColSweep (top (Fin.last _)) mid (fun i ↦ η i (Fin.last _))

private lemma burkeGridRightBoundary_spec {R C : ℕ} (top : Fin C → Bool) (left : Fin R → Bool)
    (η : Fin R → Fin C → Bool) :
    ∀ i : Fin R,
      let G := gridPassage (fun k ↦ if top k then 1 else 0) (fun k ↦ if left k then 1 else 0) η
      G i.succ (Fin.last C) - G i.castSucc (Fin.last C) =
        if burkeGridRightBoundary top left η i then 1 else 0 := by
  induction C with
  | zero =>
    intro i
    change gridPassage _ _ η i.succ 0 - gridPassage _ _ η i.castSucc 0 =
      if left i then 1 else 0
    rw [gridPassage_succ_zero, Nat.add_sub_cancel_left]
  | succ C ih =>
    intro i
    let G := gridPassage (fun k ↦ if top k then 1 else 0) (fun k ↦ if left k then 1 else 0) η
    let mid := burkeGridRightBoundary (Fin.init top) left (fun r ↦ Fin.init (η r))
    let G_init := gridPassage (fun k ↦ if Fin.init top k then 1 else 0)
      (fun k ↦ if left k then 1 else 0) (fun r ↦ Fin.init (η r))
    have hinit_eq : ∀ (r : Fin (R + 1)) (c : Fin (C + 1)), G r c.castSucc = G_init r c := by
      intro r
      induction r using Fin.induction with
      | zero =>
        intro c
        induction c using Fin.induction with
        | zero => simp [G, G_init]
        | succ c' ihc =>
          dsimp [G, G_init] at ihc ⊢
          rw [gridPassage_zero_succ, gridPassage_zero_succ, ihc]; rfl
      | succ r' ihr =>
        intro c
        induction c using Fin.induction with
        | zero =>
          have hr0 : G r'.castSucc 0 = G_init r'.castSucc 0 := ihr 0
          dsimp [G, G_init] at hr0 ⊢
          rw [gridPassage_succ_zero, gridPassage_succ_zero, hr0]
        | succ c' ihc =>
          dsimp [G, G_init] at ihr ihc ⊢
          rw [gridPassage_succ_succ, gridPassage_succ_succ, Fin.succ_castSucc, ihr c'.succ, ihc,
            ihr c'.castSucc]; rfl
    let G1 := gridPassage (C := 1) (fun _ ↦ if top (Fin.last C) then 1 else 0)
      (fun k ↦ if mid k then 1 else 0) (fun r _ ↦ η r (Fin.last C))
    have hlast_col : ∀ (r : Fin (R + 1)) (c : Fin 2),
        G r (if c = 0 then (Fin.last C).castSucc else Fin.last (C + 1)) =
          G 0 (Fin.last C).castSucc + G1 r c := by
      intro r
      induction r using Fin.induction with
      | zero =>
        intro c
        refine Fin.cases ?_ (fun c' ↦ ?_) c
        · simp [G1]
        · have hc' : c' = 0 := Subsingleton.elim c' 0
          subst hc'
          have hne : ((0 : Fin 1).succ = 0) ↔ False := by decide
          simp only [hne, ↓reduceIte]
          have hl : Fin.last (C + 1) = (Fin.last C).succ := Fin.ext (by simp [Fin.val_last])
          dsimp [G, G1]
          rw [hl, gridPassage_zero_succ, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
            gridPassage_zero_succ, show (0 : Fin 1).castSucc = 0 from rfl, gridPassage_zero_zero,
            zero_add]
      | succ r' ihr =>
        intro c
        have hc0 : G r'.succ (Fin.last C).castSucc =
            G 0 (Fin.last C).castSucc + G1 r'.succ 0 := by
          have hprev := ihr 0
          simp only [↓reduceIte] at hprev
          have hdiff := ih (Fin.init top) (fun k ↦ Fin.init (η k)) r'
          change G_init r'.succ (Fin.last C) - G_init r'.castSucc (Fin.last C) =
            if mid r' then 1 else 0 at hdiff
          have hle := (gridPassage_bool_diff_le_one (Fin.init top) left
            (fun k ↦ Fin.init (η k))).2 r' (Fin.last C)
          change G_init r'.castSucc (Fin.last C) ≤ G_init r'.succ (Fin.last C) ∧ _ at hle
          rw [hinit_eq r'.succ (Fin.last C)]
          rw [hinit_eq r'.castSucc (Fin.last C)] at hprev
          have hg1 : G1 r'.succ 0 = G1 r'.castSucc 0 + if mid r' then 1 else 0 := by
            dsimp [G1]; rw [gridPassage_succ_zero]
          rw [hg1]; omega
        refine Fin.cases ?_ (fun c' ↦ ?_) c
        · exact hc0
        · have hc' : c' = 0 := Subsingleton.elim c' 0
          subst hc'
          have hne : ((0 : Fin 1).succ = 0) ↔ False := by decide
          have hne1 : ((1 : Fin 2) = 0) ↔ False := by decide
          simp only [hne, ↓reduceIte]
          have htop_prev := ihr 1
          have hdiag_prev := ihr 0
          simp only [hne1, ↓reduceIte] at htop_prev
          simp only [↓reduceIte] at hdiag_prev
          have hg1_rhs : G1 r'.succ 1 = max (max (G1 r'.castSucc 1) (G1 r'.succ 0))
              (G1 r'.castSucc 0 + if η r' (Fin.last C) then 1 else 0) := by
            dsimp [G1]
            rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, gridPassage_succ_succ,
              show (0 : Fin 1).succ = 1 from rfl, show (0 : Fin 1).castSucc = 0 from rfl]
          have hl : Fin.last (C + 1) = (Fin.last C).succ := Fin.ext (by simp [Fin.val_last])
          have hg_lhs : G r'.succ (Fin.last (C + 1)) =
              max (max (G r'.castSucc (Fin.last (C + 1))) (G r'.succ (Fin.last C).castSucc))
                (G r'.castSucc (Fin.last C).castSucc + if η r' (Fin.last C) then 1 else 0) := by
            dsimp [G]; rw [hl, gridPassage_succ_succ, ← hl]
          change G r'.succ (Fin.last (C + 1)) = G 0 (Fin.last C).castSucc + G1 r'.succ 1
          rw [hg_lhs, htop_prev, hc0, hdiag_prev, hg1_rhs]
          omega
    have hne1 : ((1 : Fin 2) = 0) ↔ False := by decide
    have hs1 := hlast_col i.succ 1
    have hs0 := hlast_col i.castSucc 1
    simp only [hne1, ↓reduceIte] at hs1 hs0
    change G i.succ (Fin.last (C + 1)) - G i.castSucc (Fin.last (C + 1)) = _
    rw [hs1, hs0, Nat.add_sub_add_left]
    exact burkeColSweep_spec (top (Fin.last C)) mid (fun r ↦ η r (Fin.last C)) i

/-- **Multi-Column Burke Invariance**: pushing
`(top, left, η) ~ Ber(α)^⊗C ⊗ Ber(β)^⊗R ⊗ Ber(p)^⊗(R × C)` through `burkeGridRightBoundary` yields
exact law `Ber(β)^⊗R`. -/
public theorem sum_burkeGridRightBoundary_weight_eq {R C : ℕ} {α β p : ℝ}
    (hbal : α * β = p * (1 - α) * (1 - β)) (out : Fin R → Bool) :
    (∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
      bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
        if burkeGridRightBoundary top left η = out then 1 else 0) =
      bernoulliVecWeight β out := by
  induction C generalizing out with
  | zero =>
    let dTop : Fin 0 → Bool := default
    let dGrid : Fin R → Fin 0 → Bool := default
    rw [Fintype.sum_subsingleton _ dTop]
    have hinner : ∀ left : Fin R → Bool,
        (∑ η : Fin R → Fin 0 → Bool,
          bernoulliVecWeight α dTop * bernoulliVecWeight β left * bernoulliGridWeight p η *
            if burkeGridRightBoundary (C := 0) dTop left η = out then 1 else 0) =
        if left = out then bernoulliVecWeight β left else 0 := by
      intro left
      rw [Fintype.sum_subsingleton _ dGrid]
      have hw1 : bernoulliVecWeight α dTop = 1 := by simp [bernoulliVecWeight_def]
      have hw2 : bernoulliGridWeight p dGrid = 1 := by
        simp [bernoulliGridWeight_def, bernoulliVecWeight_def]
      dsimp only [burkeGridRightBoundary]
      rw [hw1, hw2]
      by_cases hlo : left = out <;> simp [hlo]
    simp_rw [hinner]
    simp
  | succ C ih =>
    let eTop : ((Fin C → Bool) × Bool) ≃ (Fin (C + 1) → Bool) :=
      { toFun := fun q ↦ Fin.snoc q.1 q.2
        invFun := fun x ↦ (Fin.init x, x (Fin.last C))
        left_inv := fun q ↦ by simp
        right_inv := fun x ↦ Fin.snoc_init_self x }
    let eGrid : ((Fin R → Fin C → Bool) × (Fin R → Bool)) ≃ (Fin R → Fin (C + 1) → Bool) :=
      { toFun := fun q i ↦ Fin.snoc (q.1 i) (q.2 i)
        invFun := fun η ↦ (fun i ↦ Fin.init (η i), fun i ↦ η i (Fin.last C))
        left_inv := fun q ↦ by ext i j <;> simp
        right_inv := fun η ↦ by funext i; exact Fin.snoc_init_self (η i) }
    rw [← Equiv.sum_comp eTop, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eGrid, Fintype.sum_prod_type]
    have hwTop : ∀ (t' : Fin C → Bool) (a₀ : Bool),
        bernoulliVecWeight α (eTop (t', a₀)) =
          bernoulliVecWeight α t' * (if a₀ then α else 1 - α) := by
      intro t' a₀; simp [eTop, bernoulliVecWeight_def, Fin.prod_univ_castSucc]
    have hwGrid : ∀ (η' : Fin R → Fin C → Bool) (col : Fin R → Bool),
        bernoulliGridWeight p (eGrid (η', col)) =
          bernoulliGridWeight p η' * bernoulliVecWeight p col := by
      intro η' col
      rw [bernoulliGridWeight_def, bernoulliGridWeight_def, bernoulliVecWeight_def,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [eGrid, bernoulliVecWeight_def, Fin.prod_univ_castSucc]
    simp_rw [hwTop, hwGrid]
    have hstep : ∀ (t' : Fin C → Bool) (a₀ : Bool) (left : Fin R → Bool)
        (η' : Fin R → Fin C → Bool) (col : Fin R → Bool),
        burkeGridRightBoundary (eTop (t', a₀)) left (eGrid (η', col)) =
          burkeColSweep a₀ (burkeGridRightBoundary t' left η') col := by
      intro t' a₀ left η' col
      dsimp only [eTop, eGrid, burkeGridRightBoundary]
      simp
    simp_rw [hstep]
    have hmid_part : ∀ (t' : Fin C → Bool) (a₀ : Bool) (left : Fin R → Bool)
        (η' : Fin R → Fin C → Bool) (col : Fin R → Bool),
        (if burkeColSweep a₀ (burkeGridRightBoundary t' left η') col = out then (1 : ℝ) else 0) =
        ∑ mid : Fin R → Bool,
          (if burkeGridRightBoundary t' left η' = mid then 1 else 0) *
            (if burkeColSweep a₀ mid col = out then 1 else 0) := by
      intro t' a₀ left η' col
      rw [Finset.sum_eq_single (burkeGridRightBoundary t' left η')]
      · simp
      · intro mid _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hmid_part, Finset.mul_sum]
    rw [sum6_reord]
    have hfactor : ∀ (a₀ : Bool) (mid col : Fin R → Bool),
        (∑ t' : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η' : Fin R → Fin C → Bool,
          bernoulliVecWeight α t' * (if a₀ then α else 1 - α) * bernoulliVecWeight β left *
            (bernoulliGridWeight p η' * bernoulliVecWeight p col) *
            ((if burkeGridRightBoundary t' left η' = mid then 1 else 0) *
              (if burkeColSweep a₀ mid col = out then 1 else 0))) =
        (if a₀ then α else 1 - α) *
          (∑ t' : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η' : Fin R → Fin C → Bool,
            bernoulliVecWeight α t' * bernoulliVecWeight β left * bernoulliGridWeight p η' *
              if burkeGridRightBoundary t' left η' = mid then 1 else 0) *
          bernoulliVecWeight p col *
          if burkeColSweep a₀ mid col = out then 1 else 0 := by
      intro a₀ mid col
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t' _ ↦ Finset.sum_congr rfl fun left _ ↦
        Finset.sum_congr rfl fun η' _ ↦ by ring
    simp_rw [hfactor, ih]
    exact sum_burkeColSweep_weight_eq hbal out

/-- Decomposition of Boolean-boundary `gridPassage` into the top-boundary sum plus the
right-boundary sum:
`G(R, C) = boolVecCount top + boolVecCount (burkeGridRightBoundary top left η)`. -/
public theorem gridPassage_bool_eq_top_add_right {R C : ℕ} (top : Fin C → Bool)
    (left : Fin R → Bool) (η : Fin R → Fin C → Bool) :
    gridPassage (fun j ↦ if top j then 1 else 0) (fun i ↦ if left i then 1 else 0) η
      (Fin.last R) (Fin.last C) =
      boolVecCount top + boolVecCount (burkeGridRightBoundary top left η) := by
  let G := gridPassage (fun j ↦ if top j then 1 else 0) (fun i ↦ if left i then 1 else 0) η
  have htop : G 0 (Fin.last C) = boolVecCount top := by
    dsimp [G]
    rw [gridPassage_zero_top_eq, boolVecCount_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.val_last, j.isLt]
  have htele : ∀ r : Fin (R + 1),
      G r (Fin.last C) = G 0 (Fin.last C) +
        ∑ i : Fin R, if i.1 < r.1 then
          (if burkeGridRightBoundary top left η i then 1 else 0) else 0 := by
    intro r
    induction r using Fin.induction with
    | zero => simp
    | succ i ihr =>
      have hdiff := burkeGridRightBoundary_spec top left η i
      change G i.succ (Fin.last C) - G i.castSucc (Fin.last C) = _ at hdiff
      have hle := (gridPassage_bool_diff_le_one top left η).2 i (Fin.last C)
      change G i.castSucc (Fin.last C) ≤ G i.succ (Fin.last C) ∧ _ at hle
      have hstep : G i.succ (Fin.last C) = G i.castSucc (Fin.last C) +
          if burkeGridRightBoundary top left η i then 1 else 0 := by omega
      rw [hstep, ihr, add_assoc]
      congr 1
      have hsplit : (∑ k : Fin R, if k.1 < i.succ.1 then
            (if burkeGridRightBoundary top left η k then 1 else 0) else 0) =
          (∑ k : Fin R, if k.1 < i.castSucc.1 then
            (if burkeGridRightBoundary top left η k then 1 else 0) else 0) +
          ∑ k : Fin R, if k = i then
            (if burkeGridRightBoundary top left η k then 1 else 0) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki; simp [Fin.val_succ]
        · have hne : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
          by_cases hlt : k.1 < i.1
          · have hlt' : k.1 < i.1 + 1 := by omega
            simp [Fin.val_succ, hlt, hlt', hki]
          · have hlt' : ¬ k.1 < i.1 + 1 := by omega
            simp [Fin.val_succ, hlt, hlt', hki]
      rw [hsplit]; simp
  change G (Fin.last R) (Fin.last C) = _
  rw [htele (Fin.last R), htop, boolVecCount_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Fin.val_last, i.isLt]

/-- **Seppäläinen's Exact Stationary Expectation Identity**: whenever
`α * β = p * (1 - α) * (1 - β)`, the expected stationary passage value over
`(top, left, η) ~ Ber(α)^⊗C ⊗ Ber(β)^⊗R ⊗ Ber(p)^⊗(R × C)` equals `R * β + C * α`. -/
public theorem expected_stationary_gridPassage_eq {R C : ℕ} {α β p : ℝ}
    (hbal : α * β = p * (1 - α) * (1 - β)) :
    (∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
      bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
        (gridPassage (fun j ↦ if top j then 1 else 0) (fun i ↦ if left i then 1 else 0) η
          (Fin.last R) (Fin.last C) : ℝ)) =
      (R : ℝ) * β + (C : ℝ) * α := by
  simp_rw [gridPassage_bool_eq_top_add_right, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
          (boolVecCount top : ℝ)) = (C : ℝ) * α := by
    have hinner : ∀ top : Fin C → Bool,
        (∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
          bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
            (boolVecCount top : ℝ)) =
        bernoulliVecWeight α top * (boolVecCount top : ℝ) := by
      intro top
      have : (∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
            bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
              (boolVecCount top : ℝ)) =
          (bernoulliVecWeight α top * (boolVecCount top : ℝ)) *
            (∑ left : Fin R → Bool, bernoulliVecWeight β left *
              ∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun left _ ↦ ?_
        exact Finset.sum_congr rfl fun η _ ↦ by ring
      rw [this, sum_bernoulliGridWeight]
      have hleft1 : (∑ left : Fin R → Bool, bernoulliVecWeight β left * 1) = 1 := by
        simp only [mul_one, sum_bernoulliVecWeight]
      rw [hleft1, mul_one]
    simp_rw [hinner]
    exact sum_bernoulliVecWeight_count C α
  have h2 : (∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
          (boolVecCount (burkeGridRightBoundary top left η) : ℝ)) = (R : ℝ) * β := by
    have hpart : ∀ (top : Fin C → Bool) (left : Fin R → Bool) (η : Fin R → Fin C → Bool),
        (boolVecCount (burkeGridRightBoundary top left η) : ℝ) =
          ∑ out : Fin R → Bool,
            (if burkeGridRightBoundary top left η = out then 1 else 0) *
              (boolVecCount out : ℝ) := by
      intro top left η
      rw [Finset.sum_eq_single (burkeGridRightBoundary top left η)]
      · simp
      · intro out _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpart, Finset.mul_sum]
    rw [sum4_rot]
    have hfac : ∀ out : Fin R → Bool,
        (∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
          bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
            ((if burkeGridRightBoundary top left η = out then 1 else 0) *
              (boolVecCount out : ℝ))) =
        (∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
          bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
            if burkeGridRightBoundary top left η = out then 1 else 0) *
          (boolVecCount out : ℝ) := by
      intro out
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun top _ ↦ Finset.sum_congr rfl fun left _ ↦
        Finset.sum_congr rfl fun η _ ↦ by ring
    simp_rw [hfac, sum_burkeGridRightBoundary_weight_eq hbal]
    exact sum_bernoulliVecWeight_count R β
  rw [h1, h2, add_comm]

end BurkeIdentity

/-! ### Rectangle expectation and exponential upper tail -/

section AsymptoticGridBounds

/-- **Universal Rectangle Expectation Upper Bound**: for all `R, C : ℕ` and `p ∈ [0, 1]`, the
expected `gridLcsLen` on `Ber(p)^⊗(R × C)` is at most `2 * √(R * C * p)`. -/
public theorem bernoulliGrid_expected_le (R C : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ)) ≤
      2 * Real.sqrt ((R : ℝ) * (C : ℝ) * p) := by
  by_cases htrivial : R = 0 ∨ C = 0 ∨ p = 0
  · rcases htrivial with rfl | rfl | rfl
    · have h0 : ∀ η : Fin 0 → Fin C → Bool, gridLcsLen η = 0 := fun η ↦
        Nat.eq_zero_of_le_zero ((gridLcsLen_le_boolGridCount η).trans (by
          simp [boolGridCount_def, boolVecCount_def]))
      simp [h0]
    · have h0 : ∀ η : Fin R → Fin 0 → Bool, gridLcsLen η = 0 := fun η ↦
        Nat.eq_zero_of_le_zero ((gridLcsLen_le_boolGridCount η).trans (by
          simp [boolGridCount_def, boolVecCount_def]))
      simp [h0]
    · have hfalse : ∀ η : Fin R → Fin C → Bool,
          bernoulliGridWeight 0 η * (gridLcsLen η : ℝ) = 0 := by
        intro η
        by_cases hη : ∀ i j, η i j = false
        · have hG0 : gridLcsLen η = 0 :=
            Nat.eq_zero_of_le_zero ((gridLcsLen_le_boolGridCount η).trans (by
              simp [boolGridCount_def, boolVecCount_def, hη]))
          simp [hG0]
        · push Not at hη
          rcases hη with ⟨i₀, j₀, hij⟩
          have hij' : η i₀ j₀ = true := by cases h : η i₀ j₀ <;> simp_all
          have hw0 : bernoulliGridWeight 0 η = 0 := by
            rw [bernoulliGridWeight_def]
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            rw [bernoulliVecWeight_def]
            exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hij'])
          simp [hw0]
      simp [hfalse]
  · push Not at htrivial
    rcases htrivial with ⟨hR0, hC0, hp_ne⟩
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_ne)
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR0
    have hC_pos : (0 : ℝ) < C := by exact_mod_cast Nat.pos_of_ne_zero hC0
    set θ : ℝ := Real.sqrt ((R : ℝ) / (C : ℝ))
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
    set α : ℝ := θ * Real.sqrt p / (1 + θ * Real.sqrt p)
    set β : ℝ := θ⁻¹ * Real.sqrt p / (1 + θ⁻¹ * Real.sqrt p)
    have hbal : α * β = p * (1 - α) * (1 - β) := by
      have hd1 : 1 + θ * Real.sqrt p ≠ 0 := by positivity
      have hd2 : 1 + θ⁻¹ * Real.sqrt p ≠ 0 := by positivity
      have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
      dsimp [α, β]; field_simp [hd1, hd2, hθ_pos.ne']
      nlinarith [hsq]
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ 1 by norm_num]) (by positivity)
    have hβ0 : 0 ≤ β := by positivity
    have hβ1 : β ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ 1 by norm_num]) (by positivity)
    have hdom : (∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ)) ≤
        ∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
          bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
            (gridPassage (fun j ↦ if top j then 1 else 0) (fun i ↦ if left i then 1 else 0) η
              (Fin.last R) (Fin.last C) : ℝ) := by
      have hnorm : (∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ)) =
          ∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
            bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
              (gridLcsLen η : ℝ) := by
        have h1 : ∀ top : Fin C → Bool, ∀ left : Fin R → Bool,
            (∑ η : Fin R → Fin C → Bool,
              bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
                (gridLcsLen η : ℝ)) =
            bernoulliVecWeight α top * bernoulliVecWeight β left *
              ∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ) := by
          intro top left; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun η _ ↦ by ring
        simp_rw [h1]
        have h2 : ∀ top : Fin C → Bool,
            (∑ left : Fin R → Bool, bernoulliVecWeight α top * bernoulliVecWeight β left *
              ∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ)) =
            bernoulliVecWeight α top *
              ∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ) := by
          intro top
          have : (∑ left : Fin R → Bool, bernoulliVecWeight α top * bernoulliVecWeight β left *
                ∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ)) =
              bernoulliVecWeight α top * (∑ left : Fin R → Bool, bernoulliVecWeight β left) *
                ∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η * (gridLcsLen η : ℝ) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [this, sum_bernoulliVecWeight, mul_one]
        simp_rw [h2, ← Finset.sum_mul, sum_bernoulliVecWeight, one_mul]
      rw [hnorm]
      refine Finset.sum_le_sum fun top _ ↦ Finset.sum_le_sum fun left _ ↦
        Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (mul_nonneg (bernoulliVecWeight_nonneg hα0 hα1 top)
            (bernoulliVecWeight_nonneg hβ0 hβ1 left)) (bernoulliGridWeight_nonneg hp0 hp1 η))
      exact_mod_cast gridPassage_mono (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _)
        (fun _ _ h ↦ h) (Fin.last R) (Fin.last C)
    rw [expected_stationary_gridPassage_eq hbal] at hdom
    refine hdom.trans ?_
    have hα_le : α ≤ θ * Real.sqrt p :=
      div_le_self (by positivity) (by linarith [show 0 ≤ θ * Real.sqrt p by positivity])
    have hβ_le : β ≤ θ⁻¹ * Real.sqrt p :=
      div_le_self (by positivity) (by linarith [show 0 ≤ θ⁻¹ * Real.sqrt p by positivity])
    have hθC : (C : ℝ) * (θ * Real.sqrt p) = Real.sqrt ((R : ℝ) * (C : ℝ) * p) := by
      dsimp [θ]
      have hsplit : (R : ℝ) * (C : ℝ) * p = ((R : ℝ) / (C : ℝ)) * ((C : ℝ) ^ 2 * p) := by
        field_simp [hC_pos.ne']
      rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hC_pos.le]
      ring
    have hθR : (R : ℝ) * (θ⁻¹ * Real.sqrt p) = Real.sqrt ((R : ℝ) * (C : ℝ) * p) := by
      have hθ_sq : θ ^ 2 = (R : ℝ) / (C : ℝ) := Real.sq_sqrt (by positivity)
      have h1 : (R : ℝ) * θ⁻¹ = (C : ℝ) * θ := by
        field_simp [hθ_pos.ne', hC_pos.ne']
        have := (eq_div_iff hC_pos.ne').mp hθ_sq
        linarith
      calc
        (R : ℝ) * (θ⁻¹ * Real.sqrt p) = ((R : ℝ) * θ⁻¹) * Real.sqrt p := by ring
        _ = (C : ℝ) * (θ * Real.sqrt p) := by rw [h1]; ring
        _ = Real.sqrt ((R : ℝ) * (C : ℝ) * p) := hθC
    calc
      (R : ℝ) * β + (C : ℝ) * α ≤
          (R : ℝ) * (θ⁻¹ * Real.sqrt p) + (C : ℝ) * (θ * Real.sqrt p) :=
        add_le_add (mul_le_mul_of_nonneg_left hβ_le hR_pos.le)
          (mul_le_mul_of_nonneg_left hα_le hC_pos.le)
      _ = 2 * Real.sqrt ((R : ℝ) * (C : ℝ) * p) := by rw [hθR, hθC]; ring

private lemma stationary_tail_lift {R C : ℕ} {α β p μ t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbal : α * β = p * (1 - α) * (1 - β)) :
    (∑ η ∈ Finset.univ.filter (fun η : Fin R → Fin C → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)),
        bernoulliGridWeight p η) ≤
      (∑ top ∈ Finset.univ.filter (fun top : Fin C → Bool ↦ μ + t ≤ (boolVecCount top : ℝ)),
        bernoulliVecWeight α top) +
      (∑ out ∈ Finset.univ.filter (fun out : Fin R → Bool ↦ μ + t ≤ (boolVecCount out : ℝ)),
        bernoulliVecWeight β out) := by
  have hdom_event : ∀ (top : Fin C → Bool) (left : Fin R → Bool) (η : Fin R → Fin C → Bool),
      2 * μ + 2 * t ≤ (gridLcsLen η : ℝ) →
      (μ + t ≤ (boolVecCount top : ℝ)) ∨
        (μ + t ≤ (boolVecCount (burkeGridRightBoundary top left η) : ℝ)) := by
    intro top left η hge
    have hle : gridLcsLen η ≤
        boolVecCount top + boolVecCount (burkeGridRightBoundary top left η) := by
      rw [← gridPassage_bool_eq_top_add_right, gridLcsLen_def]
      exact gridPassage_mono (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _)
        (fun _ _ h ↦ h) (Fin.last R) (Fin.last C)
    have hle_r : (gridLcsLen η : ℝ) ≤
        (boolVecCount top : ℝ) + (boolVecCount (burkeGridRightBoundary top left η) : ℝ) := by
      exact_mod_cast hle
    by_contra hnot; push Not at hnot; linarith
  have h1 : (∑ η ∈ Finset.univ.filter
        (fun η : Fin R → Fin C → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)),
        bernoulliGridWeight p η) =
      ∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
          if 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ) then 1 else 0 := by
    have hf : ∀ (top : Fin C → Bool) (left : Fin R → Bool),
        (∑ η : Fin R → Fin C → Bool,
          bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
            if 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ) then 1 else 0) =
        bernoulliVecWeight α top * bernoulliVecWeight β left *
          ∑ η ∈ Finset.univ.filter
            (fun η : Fin R → Fin C → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)),
            bernoulliGridWeight p η := by
      intro top left; rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ ↦ by split_ifs <;> ring
    simp_rw [hf]
    have hf2 : ∀ top : Fin C → Bool,
        (∑ left : Fin R → Bool, bernoulliVecWeight α top * bernoulliVecWeight β left *
          ∑ η ∈ Finset.univ.filter
            (fun η : Fin R → Fin C → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)),
            bernoulliGridWeight p η) =
        bernoulliVecWeight α top *
          ∑ η ∈ Finset.univ.filter
            (fun η : Fin R → Fin C → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)),
            bernoulliGridWeight p η := by
      intro top
      have : (∑ left : Fin R → Bool, bernoulliVecWeight α top * bernoulliVecWeight β left *
            ∑ η ∈ Finset.univ.filter
              (fun η : Fin R → Fin C → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)),
              bernoulliGridWeight p η) =
          bernoulliVecWeight α top * (∑ left : Fin R → Bool, bernoulliVecWeight β left) *
            ∑ η ∈ Finset.univ.filter
              (fun η : Fin R → Fin C → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)),
              bernoulliGridWeight p η := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [this, sum_bernoulliVecWeight, mul_one]
    simp_rw [hf2, ← Finset.sum_mul, sum_bernoulliVecWeight, one_mul]
  rw [h1]
  have hp_ind : ∀ (top : Fin C → Bool) (left : Fin R → Bool) (η : Fin R → Fin C → Bool),
      (if 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ) then (1 : ℝ) else 0) ≤
        (if μ + t ≤ (boolVecCount top : ℝ) then 1 else 0) +
          (if μ + t ≤ (boolVecCount (burkeGridRightBoundary top left η) : ℝ) then 1 else 0) := by
    intro top left η
    have hA0 : (0 : ℝ) ≤ if μ + t ≤ (boolVecCount top : ℝ) then 1 else 0 := by
      split_ifs <;> norm_num
    have hB0 : (0 : ℝ) ≤
        if μ + t ≤ (boolVecCount (burkeGridRightBoundary top left η) : ℝ) then 1 else 0 := by
      split_ifs <;> norm_num
    by_cases h0 : 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)
    · rcases hdom_event top left η h0 with hA | hB
      · simp only [h0, hA, ↓reduceIte]; linarith
      · simp only [h0, hB, ↓reduceIte]; linarith
    · simp only [h0, ↓reduceIte]; linarith
  calc
    (∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
        bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
          if 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ) then 1 else 0)
        ≤ ∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
            bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
              ((if μ + t ≤ (boolVecCount top : ℝ) then 1 else 0) +
                (if μ + t ≤ (boolVecCount (burkeGridRightBoundary top left η) : ℝ)
                  then 1 else 0)) := by
          refine Finset.sum_le_sum fun top _ ↦ Finset.sum_le_sum fun left _ ↦
            Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left (hp_ind top left η)
              (mul_nonneg (mul_nonneg (bernoulliVecWeight_nonneg hα0 hα1 top)
                (bernoulliVecWeight_nonneg hβ0 hβ1 left))
                (bernoulliGridWeight_nonneg hp0 hp1 η))
    _ = (∑ top ∈ Finset.univ.filter (fun top : Fin C → Bool ↦ μ + t ≤ (boolVecCount top : ℝ)),
          bernoulliVecWeight α top) +
        (∑ out ∈ Finset.univ.filter (fun out : Fin R → Bool ↦ μ + t ≤ (boolVecCount out : ℝ)),
          bernoulliVecWeight β out) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun top _ ↦ ?_
            have : (∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
                  bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
                    if μ + t ≤ (boolVecCount top : ℝ) then 1 else 0) =
                (if μ + t ≤ (boolVecCount top : ℝ) then bernoulliVecWeight α top else 0) *
                  (∑ left : Fin R → Bool, bernoulliVecWeight β left *
                    ∑ η : Fin R → Fin C → Bool, bernoulliGridWeight p η) := by
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun left _ ↦ ?_
              exact Finset.sum_congr rfl fun η _ ↦ by split_ifs <;> ring
            rw [this, sum_bernoulliGridWeight]
            have hleft1 : (∑ left : Fin R → Bool, bernoulliVecWeight β left * 1) = 1 := by
              simp only [mul_one, sum_bernoulliVecWeight]
            rw [hleft1, mul_one]
          · rw [Finset.sum_filter]
            have hpart : ∀ (top : Fin C → Bool) (left : Fin R → Bool) (η : Fin R → Fin C → Bool),
                (if μ + t ≤ (boolVecCount (burkeGridRightBoundary top left η) : ℝ)
                  then (1 : ℝ) else 0) =
                ∑ out : Fin R → Bool,
                  (if burkeGridRightBoundary top left η = out then 1 else 0) *
                    (if μ + t ≤ (boolVecCount out : ℝ) then 1 else 0) := by
              intro top left η
              rw [Finset.sum_eq_single (burkeGridRightBoundary top left η)]
              · simp
              · intro out _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hpart, Finset.mul_sum]
            rw [sum4_rot]
            refine Finset.sum_congr rfl fun out _ ↦ ?_
            have hfac : (∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
                  bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
                    ((if burkeGridRightBoundary top left η = out then 1 else 0) *
                      (if μ + t ≤ (boolVecCount out : ℝ) then 1 else 0))) =
                (∑ top : Fin C → Bool, ∑ left : Fin R → Bool, ∑ η : Fin R → Fin C → Bool,
                  bernoulliVecWeight α top * bernoulliVecWeight β left * bernoulliGridWeight p η *
                    if burkeGridRightBoundary top left η = out then 1 else 0) *
                  (if μ + t ≤ (boolVecCount out : ℝ) then 1 else 0) := by
              simp only [Finset.sum_mul]
              exact Finset.sum_congr rfl fun top _ ↦ Finset.sum_congr rfl fun left _ ↦
                Finset.sum_congr rfl fun η _ ↦ by ring
            rw [hfac, sum_burkeGridRightBoundary_weight_eq hbal]
            split_ifs <;> ring

/-- **Rectangle Exponential Upper Tail**: for all `R, C : ℕ`, `p ∈ [0, 1]`, `μ > 0` with
`√(R * C * p) ≤ μ`, and `t > 0`, the `bernoulliGridWeight p` probability that
`2 * μ + 2 * t ≤ gridLcsLen η` is at most `2 * exp (- t ^ 2 / (8 * μ + 4 * t))`. -/
public theorem bernoulliGrid_upper_tail_le (R C : ℕ) {p μ t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ_ge : Real.sqrt ((R : ℝ) * (C : ℝ) * p) ≤ μ) (hμ_pos : 0 < μ) (ht : 0 < t) :
    (∑ η ∈ Finset.univ.filter (fun η : Fin R → Fin C → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)),
        bernoulliGridWeight p η) ≤
      2 * Real.exp (-(t ^ 2) / (8 * μ + 4 * t)) := by
  by_cases htrivial : R = 0 ∨ C = 0 ∨ p = 0
  · rcases htrivial with rfl | rfl | rfl
    · have hemp : Finset.univ.filter
          (fun η : Fin 0 → Fin C → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)) = ∅ := by
        ext η; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]
        have h0 : gridLcsLen η = 0 :=
          Nat.eq_zero_of_le_zero ((gridLcsLen_le_boolGridCount η).trans (by
            simp [boolGridCount_def, boolVecCount_def]))
        rw [h0, Nat.cast_zero]; positivity
      rw [hemp, Finset.sum_empty]; positivity
    · have hemp : Finset.univ.filter
          (fun η : Fin R → Fin 0 → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)) = ∅ := by
        ext η; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_le]
        have h0 : gridLcsLen η = 0 :=
          Nat.eq_zero_of_le_zero ((gridLcsLen_le_boolGridCount η).trans (by
            simp [boolGridCount_def, boolVecCount_def]))
        rw [h0, Nat.cast_zero]; positivity
      rw [hemp, Finset.sum_empty]; positivity
    · have hzero : ∀ η ∈ Finset.univ.filter
          (fun η : Fin R → Fin C → Bool ↦ 2 * μ + 2 * t ≤ (gridLcsLen η : ℝ)),
          bernoulliGridWeight 0 η = 0 := by
        intro η hη
        rw [Finset.mem_filter] at hη
        by_cases hall : ∀ i j, η i j = false
        · exfalso
          have hG0 : gridLcsLen η = 0 :=
            Nat.eq_zero_of_le_zero ((gridLcsLen_le_boolGridCount η).trans (by
              simp [boolGridCount_def, boolVecCount_def, hall]))
          rw [hG0, Nat.cast_zero] at hη; linarith
        · push Not at hall
          rcases hall with ⟨i₀, j₀, hij⟩
          have hij' : η i₀ j₀ = true := by cases h : η i₀ j₀ <;> simp_all
          rw [bernoulliGridWeight_def]
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [bernoulliVecWeight_def]
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hij'])
      rw [Finset.sum_eq_zero hzero]; positivity
  · push Not at htrivial
    rcases htrivial with ⟨hR0, hC0, hp_ne⟩
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_ne)
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR0
    have hC_pos : (0 : ℝ) < C := by exact_mod_cast Nat.pos_of_ne_zero hC0
    set θ : ℝ := Real.sqrt ((R : ℝ) / (C : ℝ))
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
    set α : ℝ := θ * Real.sqrt p / (1 + θ * Real.sqrt p)
    set β : ℝ := θ⁻¹ * Real.sqrt p / (1 + θ⁻¹ * Real.sqrt p)
    have hbal : α * β = p * (1 - α) * (1 - β) := by
      have hd1 : 1 + θ * Real.sqrt p ≠ 0 := by positivity
      have hd2 : 1 + θ⁻¹ * Real.sqrt p ≠ 0 := by positivity
      have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
      dsimp [α, β]; field_simp [hd1, hd2, hθ_pos.ne']
      nlinarith [hsq]
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ 1 by norm_num]) (by positivity)
    have hβ0 : 0 ≤ β := by positivity
    have hβ1 : β ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ 1 by norm_num]) (by positivity)
    have hθC : (C : ℝ) * (θ * Real.sqrt p) = Real.sqrt ((R : ℝ) * (C : ℝ) * p) := by
      dsimp [θ]
      have hsplit : (R : ℝ) * (C : ℝ) * p = ((R : ℝ) / (C : ℝ)) * ((C : ℝ) ^ 2 * p) := by
        field_simp [hC_pos.ne']
      rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hC_pos.le]
      ring
    have hCα_le : (C : ℝ) * α ≤ μ := by
      have hα_le : α ≤ θ * Real.sqrt p :=
        div_le_self (by positivity) (by linarith [show 0 ≤ θ * Real.sqrt p by positivity])
      exact (mul_le_mul_of_nonneg_left hα_le hC_pos.le).trans (hθC.le.trans hμ_ge)
    have hRβ_le : (R : ℝ) * β ≤ μ := by
      have hβ_le : β ≤ θ⁻¹ * Real.sqrt p :=
        div_le_self (by positivity) (by linarith [show 0 ≤ θ⁻¹ * Real.sqrt p by positivity])
      have hθ_sq : θ ^ 2 = (R : ℝ) / (C : ℝ) := Real.sq_sqrt (by positivity)
      have h1 : (R : ℝ) * θ⁻¹ = (C : ℝ) * θ := by
        field_simp [hθ_pos.ne', hC_pos.ne']
        have := (eq_div_iff hC_pos.ne').mp hθ_sq
        linarith
      have hθR : (R : ℝ) * (θ⁻¹ * Real.sqrt p) = Real.sqrt ((R : ℝ) * (C : ℝ) * p) := by
        calc
          (R : ℝ) * (θ⁻¹ * Real.sqrt p) = ((R : ℝ) * θ⁻¹) * Real.sqrt p := by ring
          _ = (C : ℝ) * (θ * Real.sqrt p) := by rw [h1]; ring
          _ = Real.sqrt ((R : ℝ) * (C : ℝ) * p) := hθC
      exact (mul_le_mul_of_nonneg_left hβ_le hR_pos.le).trans (hθR.le.trans hμ_ge)
    have hprob := stationary_tail_lift (R := R) (C := C) hα0 hα1 hβ0 hβ1 hp0 hp1 hbal (μ := μ)
      (t := t)
    have ht1 := bernoulliVec_tail_le_exp hα0 hα1 hCα_le hμ_pos ht
    have ht2 := bernoulliVec_tail_le_exp hβ0 hβ1 hRβ_le hμ_pos ht
    linarith

end AsymptoticGridBounds

end TauCeti
