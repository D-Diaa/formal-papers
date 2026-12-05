/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovSlice

/-!
# Type $E_6$ Root Classification and Node 2 Codimension-1 Slice Obstruction

This module establishes two key ingredients for Popov's maximal-parabolic classification in
type $E_6$:

1. **Complete classification of the $72$ roots of $E_6$** via `e6_quad_sos` (zero manual case
   splits, using `Bool^5` for `a 0 = ±1` and `(Fin 3)^5` for `a 0 = 0`), yielding in particular
   the uniqueness of the highest root at Bourbaki node $2$ (`e6_node1_g2_unique`).
2. **Codimension-1 slice obstruction at node `2` (Bourbaki node $3$)** (`e6_node2_not_three`):
   using `not_isGenericallyTransitiveOnFlag_three_of_codimOne_slice`, a $6$-step calibrated
   root-subgroup element `u₀`, a $25$-dimensional sparse integer preimage surjectivity certificate
   for the codimension-1 slice `s ↦ (1, w₀, u₀ · x_{γ₁}(s))`, and an explicit degree-$1$ polynomial
   functional annihilating `π_{𝔲_2^-}(Ad((u₀ · x_{γ₁}(s))⁻¹)(𝔮_2))` for all `s`.

All declarations live in `namespace TauCeti.PopovProof` and are completely unconditional under
standard Lean axioms
.

## Main declarations

- `TauCeti.PopovProof.e6_node1_g2_unique`: uniqueness of the highest root
  `vecOfList 6 [1, 2, 2, 3, 2, 1]` as the sole element of `(CartanMatrix.E 6).normTwoShell` with
  coordinate `2` at index `1` (Bourbaki node $2$).
- `TauCeti.PopovProof.e6_node2_not_three`: failure of generic $3$-transitivity for a type-$E_6$
  Chevalley group on the maximal-parabolic flag variety omitting index `2` (Bourbaki node $3$) over
  any algebraically closed field of characteristic $0$.
-/

public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open PaperLib.AlgebraicGeometry.SphericalFlagVariety
open scoped TensorProduct _root_.Matrix

/-! ### Section 1: E_6 Shell Setup and Complete 72-Root Classification -/

private abbrev e6I2 : Fin DynkinType.E6.rank := ⟨2, by decide⟩

private abbrev e6I4 : Fin DynkinType.E6.rank := ⟨4, by decide⟩

private def e6r (x0 x1 x2 x3 x4 x5 : ℤ) : List ℤ :=
  [x0, x1, x2, x3, x4, x5]

private theorem vecOfList6_eq_iff (v : Fin 6 → ℤ) (c0 c1 c2 c3 c4 c5 : ℤ)
    (h0 : c0 = v 0) (h1 : c1 = v 1) (h2 : c2 = v 2)
    (h3 : c3 = v 3) (h4 : c4 = v 4) (h5 : c5 = v 5) :
    vecOfList 6 (e6r c0 c1 c2 c3 c4 c5) = v := by
  ext i; fin_cases i
  · exact vecOfList_length_getD.trans h0
  · exact vecOfList_length_getD.trans h1
  · exact vecOfList_length_getD.trans h2
  · exact vecOfList_length_getD.trans h3
  · exact vecOfList_length_getD.trans h4
  · exact vecOfList_length_getD.trans h5

private theorem e6_hCM : DynkinType.E6.cartanMatrixᵀ = CartanMatrix.E 6 := by
  rw [DynkinType.cartanMatrix_E6]; exact CartanMatrix.E_isSymm 6

private noncomputable abbrev e6Phi (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (ht : DynkinType.E6.Valid) :
    (K ⊗[ℚ] DynkinType.E6.lieAlgebra ht) ≃ₗ⁅K⁆
      (K ⊗[ℤ] _root_.Matrix.ShellLieAlgebra (CartanMatrix.E 6)) :=
  shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6)
    (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
    (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM

private def e6RootsPos : List (List ℤ) :=
  [ e6r 1 0 0 0 0 0, e6r 1 0 1 0 0 0, e6r 1 0 1 1 0 0, e6r 1 1 1 1 0 0,
    e6r 1 0 1 1 1 0, e6r 1 1 1 1 1 0, e6r 1 1 1 2 1 0, e6r 1 1 2 2 1 0,
    e6r 1 0 1 1 1 1, e6r 1 1 1 1 1 1, e6r 1 1 1 2 1 1, e6r 1 1 2 2 1 1,
    e6r 1 1 1 2 2 1, e6r 1 1 2 2 2 1, e6r 1 1 2 3 2 1, e6r 1 2 2 3 2 1 ]

private def e6RootsZeroA : List (List ℤ) :=
  [ e6r 0 (-1) (-1) (-2) (-2) (-1), e6r 0 (-1) (-1) (-2) (-1) (-1),
    e6r 0 (-1) (-1) (-1) (-1) (-1), e6r 0 (-1) 0 (-1) (-1) (-1),
    e6r 0 0 (-1) (-1) (-1) (-1), e6r 0 0 0 (-1) (-1) (-1),
    e6r 0 0 0 0 (-1) (-1), e6r 0 0 0 0 0 (-1),
    e6r 0 (-1) (-1) (-2) (-1) 0, e6r 0 (-1) (-1) (-1) (-1) 0,
    e6r 0 (-1) 0 (-1) (-1) 0, e6r 0 0 (-1) (-1) (-1) 0,
    e6r 0 0 0 (-1) (-1) 0, e6r 0 0 0 0 (-1) 0,
    e6r 0 (-1) (-1) (-1) 0 0, e6r 0 (-1) 0 (-1) 0 0,
    e6r 0 0 (-1) (-1) 0 0, e6r 0 0 0 (-1) 0 0,
    e6r 0 (-1) 0 0 0 0, e6r 0 0 (-1) 0 0 0 ]

private def e6RootsZeroB : List (List ℤ) :=
  [ e6r 0 0 1 0 0 0, e6r 0 1 0 0 0 0, e6r 0 0 0 1 0 0, e6r 0 0 1 1 0 0,
    e6r 0 1 0 1 0 0, e6r 0 1 1 1 0 0, e6r 0 0 0 0 1 0, e6r 0 0 0 1 1 0,
    e6r 0 0 1 1 1 0, e6r 0 1 0 1 1 0, e6r 0 1 1 1 1 0, e6r 0 1 1 2 1 0,
    e6r 0 0 0 0 0 1, e6r 0 0 0 0 1 1, e6r 0 0 0 1 1 1, e6r 0 0 1 1 1 1,
    e6r 0 1 0 1 1 1, e6r 0 1 1 1 1 1, e6r 0 1 1 2 1 1, e6r 0 1 1 2 2 1 ]

private def e6AllRoots : List (List ℤ) :=
  e6RootsPos ++ e6RootsPos.map (vecNeg 6) ++ e6RootsZeroA ++ e6RootsZeroB

private def e6SignPm (b : Bool) : ℤ := if b then 1 else -1

private def e6Fin3Val (b : Fin 3) : ℤ :=
  match b with
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

private def e6FromU (u0 u1 u2 u3 u4 : ℤ) : List ℤ :=
  e6r 1 ((u0 + u1 + u2 + u3 + u4 + 3) / 4) ((u0 + u1 + u2 + u3 - u4 + 5) / 4)
    ((u0 + u1 + u2 + 3) / 2) ((u0 + u1 + 2) / 2) ((u0 + 1) / 2)

private def e6FromV (v0 v1 v2 v3 v4 : ℤ) : List ℤ :=
  e6r 0 ((v0 + v1 + v2 + v3 + v4) / 2) ((v0 + v1 + v2 + v3 - v4) / 2)
    (v0 + v1 + v2) (v0 + v1) v0

private theorem e6_pos_bool5 :
    ∀ b0 b1 b2 b3 b4 : Bool,
      let u0 := e6SignPm b0; let u1 := e6SignPm b1; let u2 := e6SignPm b2
      let u3 := e6SignPm b3; let u4 := e6SignPm b4
      (u0 + u1 + u2 + u3 + u4 + 3) % 4 = 0 →
      e6FromU u0 u1 u2 u3 u4 ∈ e6RootsPos := by decide

private theorem e6_zero_fin3 :
    ∀ b0 b1 b2 b3 b4 : Fin 3,
      let v0 := e6Fin3Val b0; let v1 := e6Fin3Val b1; let v2 := e6Fin3Val b2
      let v3 := e6Fin3Val b3; let v4 := e6Fin3Val b4
      v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 = 2 →
      (v0 + v1 + v2 + v3 + v4) % 2 = 0 →
      e6FromV v0 v1 v2 v3 v4 ∈ e6RootsZeroA ++ e6RootsZeroB := by decide

private theorem e6_int_sq_le_two_cases {z : ℤ} (hz : z ^ 2 ≤ 2) :
    z = -1 ∨ z = 0 ∨ z = 1 := by
  rcases le_or_gt z (-2) with h | h
  · nlinarith
  · rcases le_or_gt 2 z with h2 | h2
    · nlinarith
    · omega

private theorem e6_odd_sq_ge_one {z : ℤ} (hodd : z % 2 ≠ 0) : 1 ≤ z ^ 2 := by
  rcases le_or_gt z (-1) with h | h
  · nlinarith
  · have h1 : 1 ≤ z := by omega
    nlinarith

private theorem e6_exists_signPm {z : ℤ} (hz : z ^ 2 ≤ 1) (hodd : z % 2 ≠ 0) :
    ∃ b : Bool, e6SignPm b = z := by
  rcases e6_int_sq_le_two_cases (by omega : z ^ 2 ≤ 2) with rfl | rfl | rfl
  · exact ⟨false, rfl⟩
  · exact absurd (by decide) hodd
  · exact ⟨true, rfl⟩

private theorem e6_exists_fin3 {z : ℤ} (hz : z ^ 2 ≤ 2) :
    ∃ b : Fin 3, e6Fin3Val b = z := by
  rcases e6_int_sq_le_two_cases hz with rfl | rfl | rfl
  · exact ⟨⟨0, by decide⟩, rfl⟩
  · exact ⟨⟨1, by decide⟩, rfl⟩
  · exact ⟨⟨2, by decide⟩, rfl⟩

private theorem e6_pos_classify {a : (CartanMatrix.E 6).normTwoShell} (h0 : a.1 0 = 1) :
    a.1 ∈ e6RootsPos.map (vecOfList 6) := by
  have hsos := e6_quad_sos a
  rw [h0] at hsos
  have g0 := e6_odd_sq_ge_one (z := 2 * a.1 5 - 1) (by omega)
  have g1 := e6_odd_sq_ge_one (z := 2 * (a.1 4 - a.1 5) - 1) (by omega)
  have g2 := e6_odd_sq_ge_one (z := 2 * (a.1 3 - a.1 4) - 1) (by omega)
  have g3 := e6_odd_sq_ge_one (z := 2 * (a.1 1 + a.1 2 - a.1 3) - 1) (by omega)
  have g4 := e6_odd_sq_ge_one (z := 2 * (a.1 1 - a.1 2) + 1) (by omega)
  obtain ⟨b0, hb0⟩ := e6_exists_signPm (z := 2 * a.1 5 - 1) (by omega) (by omega)
  obtain ⟨b1, hb1⟩ := e6_exists_signPm (z := 2 * (a.1 4 - a.1 5) - 1) (by omega) (by omega)
  obtain ⟨b2, hb2⟩ := e6_exists_signPm (z := 2 * (a.1 3 - a.1 4) - 1) (by omega) (by omega)
  obtain ⟨b3, hb3⟩ :=
    e6_exists_signPm (z := 2 * (a.1 1 + a.1 2 - a.1 3) - 1) (by omega) (by omega)
  obtain ⟨b4, hb4⟩ := e6_exists_signPm (z := 2 * (a.1 1 - a.1 2) + 1) (by omega) (by omega)
  have hmod : (e6SignPm b0 + e6SignPm b1 + e6SignPm b2 +
      e6SignPm b3 + e6SignPm b4 + 3) % 4 = 0 := by
    rw [hb0, hb1, hb2, hb3, hb4]; omega
  refine List.mem_map.mpr ⟨e6FromU (e6SignPm b0) (e6SignPm b1) (e6SignPm b2)
    (e6SignPm b3) (e6SignPm b4), e6_pos_bool5 b0 b1 b2 b3 b4 hmod, ?_⟩
  dsimp only [e6FromU]
  exact vecOfList6_eq_iff a.1 _ _ _ _ _ _
    (by omega) (by rw [hb0, hb1, hb2, hb3, hb4]; omega)
    (by rw [hb0, hb1, hb2, hb3, hb4]; omega) (by rw [hb0, hb1, hb2]; omega)
    (by rw [hb0, hb1]; omega) (by rw [hb0]; omega)

private theorem e6_all_roots_classify (a : (CartanMatrix.E 6).normTwoShell) :
    a.1 ∈ e6AllRoots.map (vecOfList 6) := by
  have hsos := e6_quad_sos a
  have hnn : 0 ≤ (2 * a.1 5 - a.1 0) ^ 2 ∧ 0 ≤ (2 * (a.1 4 - a.1 5) - a.1 0) ^ 2 ∧
      0 ≤ (2 * (a.1 3 - a.1 4) - a.1 0) ^ 2 ∧
      0 ≤ (2 * (a.1 1 + a.1 2 - a.1 3) - a.1 0) ^ 2 ∧
      0 ≤ (2 * (a.1 1 - a.1 2) + a.1 0) ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  have ha0 : a.1 0 = -1 ∨ a.1 0 = 0 ∨ a.1 0 = 1 :=
    e6_int_sq_le_two_cases (by omega)
  rcases ha0 with h0 | h0 | h0
  · let na : (CartanMatrix.E 6).normTwoShell :=
      ⟨-a.1, _root_.Matrix.neg_mem_normTwoShell.mpr a.2⟩
    have hna : na.1 0 = 1 := by change -a.1 0 = 1; omega
    obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (e6_pos_classify hna)
    refine List.mem_map.mpr ⟨vecNeg 6 r, ?_, ?_⟩
    · simp only [e6AllRoots, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩))
    · rw [vecOfList_vecNeg, hreq]; exact neg_neg a.1
  · rw [h0] at hsos
    have hdiv : a.1 5 ^ 2 + (a.1 4 - a.1 5) ^ 2 + (a.1 3 - a.1 4) ^ 2 +
        (a.1 1 + a.1 2 - a.1 3) ^ 2 + (a.1 1 - a.1 2) ^ 2 = 2 := by linarith
    have hnn0 : 0 ≤ a.1 5 ^ 2 ∧ 0 ≤ (a.1 4 - a.1 5) ^ 2 ∧ 0 ≤ (a.1 3 - a.1 4) ^ 2 ∧
        0 ≤ (a.1 1 + a.1 2 - a.1 3) ^ 2 ∧ 0 ≤ (a.1 1 - a.1 2) ^ 2 :=
      ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
    obtain ⟨b0, hb0⟩ := e6_exists_fin3 (z := a.1 5) (by omega)
    obtain ⟨b1, hb1⟩ := e6_exists_fin3 (z := a.1 4 - a.1 5) (by omega)
    obtain ⟨b2, hb2⟩ := e6_exists_fin3 (z := a.1 3 - a.1 4) (by omega)
    obtain ⟨b3, hb3⟩ := e6_exists_fin3 (z := a.1 1 + a.1 2 - a.1 3) (by omega)
    obtain ⟨b4, hb4⟩ := e6_exists_fin3 (z := a.1 1 - a.1 2) (by omega)
    have hsum : e6Fin3Val b0 ^ 2 + e6Fin3Val b1 ^ 2 + e6Fin3Val b2 ^ 2 +
        e6Fin3Val b3 ^ 2 + e6Fin3Val b4 ^ 2 = 2 := by
      rw [hb0, hb1, hb2, hb3, hb4]; exact hdiv
    have hmod : (e6Fin3Val b0 + e6Fin3Val b1 + e6Fin3Val b2 +
        e6Fin3Val b3 + e6Fin3Val b4) % 2 = 0 := by
      rw [hb0, hb1, hb2, hb3, hb4]; omega
    have hmem := e6_zero_fin3 b0 b1 b2 b3 b4 hsum hmod
    refine List.mem_map.mpr ⟨e6FromV (e6Fin3Val b0) (e6Fin3Val b1) (e6Fin3Val b2)
      (e6Fin3Val b3) (e6Fin3Val b4), ?_, ?_⟩
    · simp only [e6AllRoots, List.mem_append] at hmem ⊢
      rcases hmem with hA | hB
      · exact Or.inl (Or.inr hA)
      · exact Or.inr hB
    · dsimp only [e6FromV]
      exact vecOfList6_eq_iff a.1 _ _ _ _ _ _
        (by omega) (by rw [hb0, hb1, hb2, hb3, hb4]; omega)
        (by rw [hb0, hb1, hb2, hb3, hb4]; omega) (by rw [hb0, hb1, hb2]; omega)
        (by rw [hb0, hb1]; omega) (by rw [hb0])
  · obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (e6_pos_classify h0)
    refine List.mem_map.mpr ⟨r, ?_, hreq⟩
    simp only [e6AllRoots, List.mem_append]
    exact Or.inl (Or.inl (Or.inl hr))

private theorem e6_node1_g2_check :
    e6AllRoots.all (fun r ↦ !decide (r.getD 1 0 = 2) ||
      decide (r = e6r 1 2 2 3 2 1)) = true := by decide

/-- Uniqueness of the highest root of type $E_6$ at Bourbaki node $2$: if `a` belongs to
`(CartanMatrix.E 6).normTwoShell` and satisfies `a.1 1 = 2` (coordinate $2$ at index `1`, i.e.,
Bourbaki node $2$), then `a.1` equals the highest root `vecOfList 6 [1, 2, 2, 3, 2, 1]`. -/
theorem e6_node1_g2_unique {a : (CartanMatrix.E 6).normTwoShell} (h1 : a.1 1 = 2) :
    a.1 = vecOfList 6 [1, 2, 2, 3, 2, 1] := by
  obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (e6_all_roots_classify a)
  have hok := List.all_eq_true.mp e6_node1_g2_check r hr
  have hr1 : r.getD 1 0 = 2 := by
    have := congrFun hreq 1
    rw [vecOfList_length_getD] at this
    exact this.trans h1
  simp only [hr1, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
  rw [← hreq, hok]; rfl

/-! ### Section 2: Node 2 Codimension-1 Slice Data and Boolean Certificates -/

private def e6CartanBasis : List (List ℤ) :=
  [ e6r 1 0 0 0 0 0, e6r 0 1 0 0 0 0, e6r 0 0 1 0 0 0,
    e6r 0 0 0 1 0 0, e6r 0 0 0 0 1 0, e6r 0 0 0 0 0 1 ]

private def e6Node2Neg : List (List ℤ) :=
  [ e6r (-1) (-2) (-2) (-3) (-2) (-1), e6r (-1) (-1) (-2) (-3) (-2) (-1),
    e6r (-1) (-1) (-2) (-2) (-2) (-1), e6r (-1) (-1) (-2) (-2) (-1) (-1),
    e6r (-1) (-1) (-2) (-2) (-1) 0, e6r (-1) (-1) (-1) (-2) (-2) (-1),
    e6r (-1) (-1) (-1) (-2) (-1) (-1), e6r (-1) (-1) (-1) (-2) (-1) 0,
    e6r (-1) (-1) (-1) (-1) (-1) (-1), e6r (-1) (-1) (-1) (-1) (-1) 0,
    e6r (-1) (-1) (-1) (-1) 0 0, e6r (-1) 0 (-1) (-1) (-1) (-1),
    e6r (-1) 0 (-1) (-1) (-1) 0, e6r (-1) 0 (-1) (-1) 0 0,
    e6r (-1) 0 (-1) 0 0 0, e6r 0 (-1) (-1) (-2) (-2) (-1),
    e6r 0 (-1) (-1) (-2) (-1) (-1), e6r 0 (-1) (-1) (-2) (-1) 0,
    e6r 0 (-1) (-1) (-1) (-1) (-1), e6r 0 (-1) (-1) (-1) (-1) 0,
    e6r 0 (-1) (-1) (-1) 0 0, e6r 0 0 (-1) (-1) (-1) (-1),
    e6r 0 0 (-1) (-1) (-1) 0, e6r 0 0 (-1) (-1) 0 0,
    e6r 0 0 (-1) 0 0 0 ]

private def e6Node2Q2Roots : List (List ℤ) :=
  [ e6r (-1) 0 0 0 0 0, e6r 0 (-1) 0 (-1) (-1) (-1), e6r 0 (-1) 0 (-1) (-1) 0,
    e6r 0 (-1) 0 (-1) 0 0, e6r 0 (-1) 0 0 0 0, e6r 0 0 0 (-1) (-1) (-1),
    e6r 0 0 0 (-1) (-1) 0, e6r 0 0 0 (-1) 0 0, e6r 0 0 0 0 (-1) (-1),
    e6r 0 0 0 0 (-1) 0, e6r 0 0 0 0 0 (-1), e6r 0 0 0 0 0 1,
    e6r 0 0 0 1 0 0, e6r 0 0 1 0 0 0, e6r 0 0 1 1 0 0,
    e6r 0 1 0 0 0 0, e6r 0 1 0 1 0 0, e6r 0 1 1 1 0 0,
    e6r 1 0 0 0 0 0, e6r 1 0 1 0 0 0, e6r 1 0 1 1 0 0,
    e6r 1 1 1 1 0 0 ]

private def e6Node2Q2 : List (Bool × List ℤ) :=
  e6CartanBasis.map (false, ·) ++ e6Node2Q2Roots.map (true, ·)

private def e6Node2Steps : List (List ℤ × ℤ) :=
  [ (e6r 0 (-1) (-1) (-1) 0 0, 1), (e6r (-1) (-1) (-2) (-2) (-1) 0, 1),
    (e6r (-1) 0 (-1) 0 0 0, 1), (e6r (-1) (-1) (-1) (-1) (-1) (-1), 1),
    (e6r 0 (-1) (-1) (-2) (-1) (-1), 1), (e6r (-1) (-1) (-2) (-3) (-2) (-1), 1) ]

private def e6Node2A1 : List ℤ := e6r (-1) (-1) (-2) (-3) (-2) (-1)

private def e6Node2W0 : List ℤ :=
  [0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 2, 0]

private def e6Node2W1 : List ℤ :=
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0]

private def e6Node2SlicePre : List (ℤ × List (Nat × ℤ)) :=
  [ (1, [(0, 1), (1, 1), (3, 1), (7, -1)]),
    (1, [(28, 1)]),
    (2, [(14, 1), (18, 1)]),
    (1, [(16, 1)]),
    (1, [(0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (28, -1)]),
    (1, [(0, 1), (1, 1), (3, 1), (7, -1), (8, -1), (20, -1)]),
    (1, [(6, -1), (9, -1)]),
    (1, [(6, -1), (19, 1)]),
    (1, [(0, 1), (1, 1), (3, 1)]),
    (1, [(0, 1), (1, 1), (3, 1), (7, -1), (8, 1)]),
    (1, [(9, 1)]),
    (1, [(0, -1), (3, -1), (4, 1), (11, 1), (16, -1), (28, 2)]),
    (1, [(0, -1), (1, -1), (2, -1), (3, -2), (4, -1), (8, 2),
      (12, 1), (17, -1), (20, 1), (28, 2)]),
    (1, [(6, -1), (9, -1), (13, 1)]),
    (1, [(1, -1), (3, -1), (4, -1), (16, 1)]),
    (2, [(15, -1), (18, -1), (26, -1)]),
    (1, [(0, 1), (3, 1), (4, -1), (28, -1)]),
    (1, [(8, -1), (17, 1)]),
    (2, [(14, 1), (18, -1)]),
    (2, [(15, 1), (18, -1), (26, -1)]),
    (1, [(0, -1), (3, -1), (28, 1)]),
    (2, [(14, 1), (18, -1), (22, -2), (24, 2)]),
    (1, [(14, 1), (22, -1), (27, -1)]),
    (1, [(0, 1), (3, 1), (4, -1), (11, -1), (21, -1), (28, -2)]),
    (2, [(14, -1), (18, 1), (24, -2)]) ]

private def e6Node2GenSpec (g : Bool × List ℤ) : ShellSpec :=
  if g.1 then rootSpec 6 g.2 else cartanSpec g.2

private def e6Node2ApplySteps (s : ShellSpec) : ShellSpec :=
  e6Node2Steps.foldl (fun acc p ↦ expAdRootSpec 6 p.1 p.2 acc) s

private def e6Node2SliceImgs : List ShellSpec :=
  (e6Node2Q2.map fun g ↦ e6Node2ApplySteps (e6Node2GenSpec g)) ++ [rootSpec 6 e6Node2A1]

private def e6Node2SliceMat : List (List ℤ) :=
  e6Node2SliceImgs.map fun s ↦ e6Node2Neg.map (rootCoeffSpec s)

private def e6Node2CheckPreRow (mat : List (List ℤ)) (k : Nat)
    (pre : ℤ × List (Nat × ℤ)) : Bool :=
  decide (pre.1 ≠ 0) &&
    pre.2.all (fun p ↦ decide (p.1 < 29)) &&
    (List.finRange 25).all fun m ↦
      let lhs := (pre.2.map fun p ↦ p.2 * (mat.getD p.1 []).getD m.1 0).sum
      decide (lhs = if m.1 = k then pre.1 else 0)

private def e6Node2NullOk (g : Bool × List ℤ) : Bool :=
  let s0 := e6Node2ApplySteps (e6Node2GenSpec g)
  let s1 := bracketSpec 6 (rootSpec 6 e6Node2A1) s0
  let s2 := bracketSpec 6 (rootSpec 6 e6Node2A1) s1
  let c0 := ((List.finRange 25).map fun m ↦
    2 * e6Node2W0.getD m.1 0 * rootCoeffSpec s0 (e6Node2Neg.getD m.1 [])).sum
  let c1 := ((List.finRange 25).map fun m ↦
    2 * e6Node2W1.getD m.1 0 * rootCoeffSpec s0 (e6Node2Neg.getD m.1 []) +
      2 * e6Node2W0.getD m.1 0 * rootCoeffSpec s1 (e6Node2Neg.getD m.1 [])).sum
  let c2 := ((List.finRange 25).map fun m ↦
    2 * e6Node2W1.getD m.1 0 * rootCoeffSpec s1 (e6Node2Neg.getD m.1 []) +
      e6Node2W0.getD m.1 0 * rootCoeffSpec s2 (e6Node2Neg.getD m.1 [])).sum
  let c3 := ((List.finRange 25).map fun m ↦
    e6Node2W1.getD m.1 0 * rootCoeffSpec s2 (e6Node2Neg.getD m.1 [])).sum
  decide (c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0)

private theorem e6_node2_roots_check :
    e6Node2Neg.all (fun r ↦ eIsRoot 6 r && decide (r.getD 2 0 < 0)) &&
    e6Node2Q2Roots.all (fun r ↦ eIsRoot 6 r && decide (0 ≤ r.getD 2 0 ∧ r.getD 4 0 ≤ 0)) &&
    e6Node2Steps.all (fun p ↦ eIsRoot 6 p.1) &&
    eIsRoot 6 e6Node2A1 &&
    e6AllRoots.all (fun r ↦ !decide (r.getD 2 0 < 0) || decide (r ∈ e6Node2Neg)) &&
    e6AllRoots.all (fun r ↦ !decide (0 ≤ r.getD 2 0 ∧ r.getD 4 0 ≤ 0) ||
      decide (r ∈ e6Node2Q2Roots)) = true := by decide

private theorem e6_node2_neg_nodup : e6Node2Neg.Nodup := by decide

private theorem e6_node2_slice_check :
    let mat := e6Node2SliceMat
    (List.finRange 25).all (fun k ↦
      e6Node2CheckPreRow mat k.1 (e6Node2SlicePre.getD k.1 (0, []))) = true := by decide

private theorem e6_node2_null_check :
    e6Node2Q2.all e6Node2NullOk = true := by decide

/-! ### Section 3: Shell-Projection Bridge and Node 2 Slice Obstruction Proof -/

private theorem e6_hopp_i2 (ht : DynkinType.E6.Valid) (γ : Fin DynkinType.E6.numRoots) :
    rootCoord .E6 ht (longestRootPerm .E6 ht γ) e6I2 = -rootCoord .E6 ht γ e6I4 := by
  have hgp : graphPermE6 e6I2 = e6I4 := graphPermE6_apply_two
  rw [← hgp]
  exact e6_rootCoord_longestRootPerm ht γ e6I2

private theorem e6_shellBasis_repr_projNegUnipotent_inr {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (z : K ⊗[ℚ] DynkinType.E6.lieAlgebra ht)
    (a : (CartanMatrix.E 6).normTwoShell) (ha : a.1 e6I2 < 0) :
    (shellBasis (CartanMatrix.E 6) K).repr
        (e6Phi K ht (projNegUnipotent .E6 ht ({e6I2}ᶜ) K z).1) (.inr a) =
      (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht z) (.inr a) := by
  let φ := e6Phi K ht
  let sb := shellBasis (CartanMatrix.E 6) K
  let b := (chevalleyLieBasis .E6 ht).baseChange K
  let p := z - (projNegUnipotent .E6 ht ({e6I2}ᶜ) K z).1
  have hp_mem : p ∈ parabolicLieSubalgebra .E6 ht ({e6I2}ᶜ) K :=
    sub_projNegUnipotent_mem_parabolic K ({e6I2}ᶜ) z
  have hp0 : sb.repr (φ p) (.inr a) = 0 := by
    have hsum : p = ∑ idx : Fin DynkinType.E6.rank ⊕ Fin DynkinType.E6.numRoots,
        b.repr p idx • b idx := (b.sum_repr p).symm
    conv_lhs => rw [hsum]
    rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    cases idx with
    | inl m =>
      have hmem : b (.inl m) ∈ gradeSubmodule .E6 ht e6I2 0 K := by
        rw [show b (.inl m) = (1 : K) ⊗ₜ[ℚ] (DynkinType.E6.lieBasis ht).h m by
          rw [Module.Basis.baseChange_apply, chevalleyLieBasis_inl]]
        exact one_tmul_h_mem_gradeSubmodule_zero K e6I2 m
      have h0 : sb.repr (φ (b (.inl m))) (.inr a) = 0 :=
        ((shell_mem_gradeSubmodule_iff K (ht := ht) (CartanMatrix.E 6)
          (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
          (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM e6I2 0 _).mp hmem).2
          a (by omega)
      rw [h0, mul_zero]
    | inr γ =>
      by_cases hγ : γ ∈ parabolicRoots .E6 ht ({e6I2}ᶜ)
      · have hge : 0 ≤ rootCoord .E6 ht γ e6I2 :=
          (mem_parabolicRoots .E6 ht).mp hγ e6I2 (Set.notMem_compl_iff.mpr rfl)
        have hmem : b (.inr γ) ∈ gradeSubmodule .E6 ht e6I2 (rootCoord .E6 ht γ e6I2) K := by
          rw [show b (.inr γ) = (1 : K) ⊗ₜ[ℚ] DynkinType.E6.chevalleySystem ht γ by
            rw [Module.Basis.baseChange_apply, chevalleyLieBasis_inr]]
          exact one_tmul_chevalleySystem_mem_gradeSubmodule K rfl
        have h0 : sb.repr (φ (b (.inr γ))) (.inr a) = 0 :=
          ((shell_mem_gradeSubmodule_iff K (ht := ht) (CartanMatrix.E 6)
            (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
            (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM e6I2 _ _).mp hmem).2
            a (by omega)
        rw [h0, mul_zero]
      · rw [(mem_parabolicLieSubalgebra_iff .E6 ht ({e6I2}ᶜ) K p).mp hp_mem γ hγ, zero_mul]
  have hsub : sb.repr (φ z) (.inr a) -
      sb.repr (φ (projNegUnipotent .E6 ht ({e6I2}ᶜ) K z).1) (.inr a) = 0 := by
    rw [← Finsupp.sub_apply, ← map_sub, ← map_sub]; exact hp0
  exact (sub_eq_zero.mp hsub).symm

private theorem e6_node2_applySteps_valid {s : ShellSpec} (hs : s.Valid 6 = true)
    (hsteps : e6Node2Steps.all (fun p ↦ eIsRoot 6 p.1) = true) :
    (e6Node2ApplySteps s).Valid 6 = true := by
  dsimp only [e6Node2ApplySteps]
  suffices ∀ (st : List (List ℤ × ℤ)) (x : ShellSpec), x.Valid 6 = true →
      st.all (fun p ↦ eIsRoot 6 p.1) = true →
      (st.foldl (fun acc p ↦ expAdRootSpec 6 p.1 p.2 acc) x).Valid 6 = true from
    this e6Node2Steps s hs hsteps
  intro st
  induction st with
  | nil => intro x hx _; exact hx
  | cons p rest ih =>
    intro x hx hst
    simp only [List.all_cons, Bool.and_eq_true] at hst
    exact ih _ (expAdRootSpec_valid hst.1 p.2 hx) hst.2

private theorem e6_node2_genSpec_valid {g : Bool × List ℤ} (hg : g ∈ e6Node2Q2)
    (hq2r : e6Node2Q2Roots.all (fun r ↦ eIsRoot 6 r &&
      decide (0 ≤ r.getD 2 0 ∧ r.getD 4 0 ≤ 0)) = true) :
    (e6Node2GenSpec g).Valid 6 = true := by
  simp only [e6Node2Q2, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨v, hv, rfl⟩ | ⟨r, hr, rfl⟩
  · dsimp only [e6Node2GenSpec]
    have hlen : v.length = 6 := by
      simp only [e6CartanBasis, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact cartanSpec_valid hlen
  · dsimp only [e6Node2GenSpec]
    exact rootSpec_valid (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hq2r r hr)).1

private theorem e6_node2_gen_mem_q2 {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {g : Bool × List ℤ} (hg : g ∈ e6Node2Q2)
    (hq2r : e6Node2Q2Roots.all (fun r ↦ eIsRoot 6 r &&
      decide (0 ≤ r.getD 2 0 ∧ r.getD 4 0 ≤ 0)) = true) :
    (e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6Node2GenSpec g)) ∈
      parabolicIntersectOpp D K ({e6I2}ᶜ) := by
  rw [shell_mem_parabolicIntersectOpp_iff D K (CartanMatrix.E 6) (hB := instFactPosDefE6)
    (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6)
    e6_hCM (e6_hopp_i2 ht)]
  have happ : shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6)
      (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6) (CartanMatrix.E_diag 6)
      (CartanMatrix.E_off_diag_nonpos 6) e6_hCM
      ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6Node2GenSpec g))) =
      evalShellK K (CartanMatrix.E 6) (e6Node2GenSpec g) := LieEquiv.apply_symm_apply (e6Phi K ht) _
  rw [happ]
  intro a ha
  simp only [e6Node2Q2, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨v, _, rfl⟩ | ⟨r, hr, rfl⟩
  · simp only [e6Node2GenSpec, Bool.false_eq_true, ↓reduceIte, evalShellK_cartanSpec]
    exact shellBasis_repr_shellCartan_inr (CartanMatrix.E 6) K _ a
  · have hok := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hq2r r hr)
    have hcond := of_decide_eq_true hok.2
    simp only [e6Node2GenSpec, ↓reduceIte, evalShellK_rootSpec K hok.1]
    have hne : (⟨vecOfList 6 r, ((eIsRoot_eq_true_iff 6 r).mp hok.1).2⟩ :
        (CartanMatrix.E 6).normTwoShell) ≠ a := by
      intro heq
      have h2 : vecOfList 6 r (2 : Fin 6) = a.1 e6I2 := congrFun (congrArg Subtype.val heq) 2
      have h4 : vecOfList 6 r (4 : Fin 6) = a.1 e6I4 := congrFun (congrArg Subtype.val heq) 4
      rw [vecOfList_length_getD] at h2 h4
      change r.getD 2 0 = a.1 e6I2 at h2
      change r.getD 4 0 = a.1 e6I4 at h4
      rcases ha with hlt | hgt <;> omega
    exact (shellBasis_repr_shellRoot_inr (CartanMatrix.E 6) K _ a).trans (by simp [hne])

private theorem e6_node2_neg_mem {a : (CartanMatrix.E 6).normTwoShell} (ha : a.1 e6I2 < 0) :
    a.1 ∈ e6Node2Neg.map (vecOfList 6) := by
  have hc := e6_node2_roots_check
  simp only [Bool.and_eq_true] at hc
  obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (e6_all_roots_classify a)
  have hok := List.all_eq_true.mp hc.1.2 r hr
  have hr2 : r.getD 2 0 < 0 := by
    have h2 : vecOfList 6 r (2 : Fin 6) = a.1 e6I2 := congrFun hreq 2
    rw [vecOfList_length_getD] at h2
    change r.getD 2 0 = a.1 e6I2 at h2
    omega
  simp only [hr2, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hok
  exact List.mem_map.mpr ⟨r, hok, hreq⟩

private theorem e6_node2_q2_root_mem {a : (CartanMatrix.E 6).normTwoShell}
    (h2 : 0 ≤ a.1 e6I2) (h4 : a.1 e6I4 ≤ 0) :
    a.1 ∈ e6Node2Q2Roots.map (vecOfList 6) := by
  have hc := e6_node2_roots_check
  simp only [Bool.and_eq_true] at hc
  obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (e6_all_roots_classify a)
  have hok := List.all_eq_true.mp hc.2 r hr
  have hr2 : 0 ≤ r.getD 2 0 := by
    have h2' : vecOfList 6 r (2 : Fin 6) = a.1 e6I2 := congrFun hreq 2
    rw [vecOfList_length_getD] at h2'
    change r.getD 2 0 = a.1 e6I2 at h2'
    omega
  have hr4 : r.getD 4 0 ≤ 0 := by
    have h4' : vecOfList 6 r (4 : Fin 6) = a.1 e6I4 := congrFun hreq 4
    rw [vecOfList_length_getD] at h4'
    change r.getD 4 0 = a.1 e6I4 at h4'
    omega
  simp only [hr2, hr4, and_self, decide_true, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at hok
  exact List.mem_map.mpr ⟨r, hok, hreq⟩

private theorem e6_node2_sliceMat_getD {j m : Nat} (hj : j < 29) (hm : m < 25) :
    (e6Node2SliceMat.getD j []).getD m 0 =
      rootCoeffSpec (e6Node2SliceImgs.getD j (cartanSpec (vecZero 6)))
        (e6Node2Neg.getD m []) := by
  have hlenI : e6Node2SliceImgs.length = 29 := by
    simp only [e6Node2SliceImgs, List.length_append, List.length_map, List.length_singleton]
    have hq : e6Node2Q2.length = 28 := by decide
    omega
  have hlenN : e6Node2Neg.length = 25 := by decide
  have hlenM : e6Node2SliceMat.length = 29 := by
    simp only [e6Node2SliceMat, List.length_map, hlenI]
  rw [List.getD_eq_getElem?_getD (l := e6Node2SliceMat),
    List.getElem?_eq_getElem (by omega : j < e6Node2SliceMat.length), Option.getD_some]
  simp only [e6Node2SliceMat, List.getElem_map]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map, hlenN]; exact hm), Option.getD_some,
    List.getElem_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : j < e6Node2SliceImgs.length), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m < e6Node2Neg.length),
    Option.getD_some]

private theorem e6_node2_sliceImgs_getD_28 :
    e6Node2SliceImgs.getD 28 (cartanSpec (vecZero 6)) = rootSpec 6 e6Node2A1 := by
  have hq : e6Node2Q2.length = 28 := by decide
  have hmap : (e6Node2Q2.map fun g ↦ e6Node2ApplySteps (e6Node2GenSpec g)).length = 28 := by
    simp [hq]
  dsimp only [e6Node2SliceImgs]
  have hlen :
      ((e6Node2Q2.map fun g ↦ e6Node2ApplySteps (e6Node2GenSpec g)) ++
        [rootSpec 6 e6Node2A1]).length = 29 := by
    simp only [List.length_append, List.length_singleton, hmap]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 28 < _), Option.getD_some,
    List.getElem_append_right (by omega)]
  simp [hmap]

private theorem e6_node2_sliceImgs_getD_lt {j : Nat}
    (hjQ : j < e6Node2Q2.length) :
    e6Node2SliceImgs.getD j (cartanSpec (vecZero 6)) =
      e6Node2ApplySteps (e6Node2GenSpec (e6Node2Q2[j]'hjQ)) := by
  have hq : e6Node2Q2.length = 28 := by decide
  have hmap : (e6Node2Q2.map fun g ↦ e6Node2ApplySteps (e6Node2GenSpec g)).length = 28 := by
    simp [hq]
  dsimp only [e6Node2SliceImgs]
  have hlen :
      ((e6Node2Q2.map fun g ↦ e6Node2ApplySteps (e6Node2GenSpec g)) ++
        [rootSpec 6 e6Node2A1]).length = 29 := by
    simp only [List.length_append, List.length_singleton, hmap]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < _), Option.getD_some,
    List.getElem_append_left (by omega), List.getElem_map]

private noncomputable def e6Node2NegRoot
    (hneg : e6Node2Neg.all (fun r ↦ eIsRoot 6 r && decide (r.getD 2 0 < 0)) = true)
    (m : Fin 25) : (CartanMatrix.E 6).normTwoShell :=
  have hm : m.1 < e6Node2Neg.length := by
    have hlenN : e6Node2Neg.length = 25 := by decide
    omega
  have hmr := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hneg _ (List.getElem_mem hm))).1
  ⟨vecOfList 6 (e6Node2Neg[m.1]'hm), ((eIsRoot_eq_true_iff 6 _).mp hmr).2⟩

private theorem e6_node2_negRoot_lt
    (hneg : e6Node2Neg.all (fun r ↦ eIsRoot 6 r && decide (r.getD 2 0 < 0)) = true)
    (m : Fin 25) : (e6Node2NegRoot hneg m).1 e6I2 < 0 := by
  have hm : m.1 < e6Node2Neg.length := by
    have hlenN : e6Node2Neg.length = 25 := by decide
    omega
  have hmc := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hneg _ (List.getElem_mem hm))
  change vecOfList 6 (e6Node2Neg[m.1]'hm) (2 : Fin 6) < 0
  rw [vecOfList_length_getD]; exact of_decide_eq_true hmc.2

private theorem e6_node2_negRoot_inj
    (hneg : e6Node2Neg.all (fun r ↦ eIsRoot 6 r && decide (r.getD 2 0 < 0)) = true)
    (k m : Fin 25) : e6Node2NegRoot hneg k = e6Node2NegRoot hneg m ↔ k = m := by
  have hlenN : e6Node2Neg.length = 25 := by decide
  have hk : k.1 < e6Node2Neg.length := by omega
  have hm : m.1 < e6Node2Neg.length := by omega
  have hkr := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hneg _ (List.getElem_mem hk))).1
  have hmr := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hneg _ (List.getElem_mem hm))).1
  dsimp only [e6Node2NegRoot]
  rw [Subtype.ext_iff, vecOfList_eq_iff ((eIsRoot_eq_true_iff 6 _).mp hkr).1
    ((eIsRoot_eq_true_iff 6 _).mp hmr).1]
  constructor
  · intro h; exact Fin.ext ((List.Nodup.getElem_inj_iff e6_node2_neg_nodup).mp h)
  · intro h; subst h; rfl

private noncomputable def e6Node2NegVec {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hneg : e6Node2Neg.all (fun r ↦ eIsRoot 6 r && decide (r.getD 2 0 < 0)) = true)
    (m : Fin 25) : negUnipotentSubmodule .E6 ht ({e6I2}ᶜ) K :=
  ⟨(e6Phi K ht).symm (shellRoot (CartanMatrix.E 6) K (e6Node2NegRoot hneg m)), by
    rw [shell_mem_negUnipotentSubmodule_iff K (ht := ht) (CartanMatrix.E 6)
      (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
      (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM e6I2]
    have happ : shellLieEquivOfCartan (t := .E6) (ht := ht) K (CartanMatrix.E 6)
        (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
        (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM
        ((e6Phi K ht).symm (shellRoot (CartanMatrix.E 6) K (e6Node2NegRoot hneg m))) =
        shellRoot (CartanMatrix.E 6) K (e6Node2NegRoot hneg m) :=
      LieEquiv.apply_symm_apply (e6Phi K ht) _
    rw [happ]
    refine ⟨fun q ↦ shellBasis_repr_shellRoot_inl _ K _ q, fun a ha ↦ ?_⟩
    have hne : e6Node2NegRoot hneg m ≠ a := fun heq ↦ by
      have := e6_node2_negRoot_lt hneg m; rw [heq] at this; omega
    exact (shellBasis_repr_shellRoot_inr _ K _ a).trans (by simp [hne])⟩

private theorem e6_node2_null_gen {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (u₀ : D.points K)
    (hu₀ : ∀ x : ShellSpec, x.Valid 6 = true →
      e6Phi K ht (adjointLieEquiv D K u₀⁻¹
          ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) x))) =
        evalShellK K (CartanMatrix.E 6) (e6Node2ApplySteps x))
    (ha1 : eIsRoot 6 e6Node2A1 = true)
    (γ₁ : Fin DynkinType.E6.numRoots) (c : Kˣ)
    (hφγ : e6Phi K ht ((1 : K) ⊗ₜ[ℚ] DynkinType.E6.chevalleySystem ht γ₁) =
      (c : K) • shellRoot (CartanMatrix.E 6) K
        ⟨vecOfList 6 e6Node2A1, ((eIsRoot_eq_true_iff 6 e6Node2A1).mp ha1).2⟩)
    (hsteps : e6Node2Steps.all (fun p ↦ eIsRoot 6 p.1) = true)
    (hneg : e6Node2Neg.all (fun r ↦ eIsRoot 6 r && decide (r.getD 2 0 < 0)) = true)
    (hq2r : e6Node2Q2Roots.all (fun r ↦ eIsRoot 6 r &&
      decide (0 ≤ r.getD 2 0 ∧ r.getD 4 0 ≤ 0)) = true)
    (s : K) {g : Bool × List ℤ} (hg : g ∈ e6Node2Q2) :
    let φ := e6Phi K ht
    let sb := shellBasis (CartanMatrix.E 6) K
    let τ : K := -((c : K) * s)
    let u_s := u₀ * D.rootSubgroupPoints γ₁ K (Multiplicative.ofAdd s)
    let h_g := φ.symm (evalShellK K (CartanMatrix.E 6) (e6Node2GenSpec g))
    ∑ m : Fin 25,
      (((e6Node2W0.getD m.1 0 : ℤ) : K) + τ * ((e6Node2W1.getD m.1 0 : ℤ) : K)) *
        sb.repr (φ (projNegUnipotent .E6 ht ({e6I2}ᶜ) K (adjointLieEquiv D K u_s⁻¹ h_g)).1)
          (.inr (e6Node2NegRoot hneg m)) = 0 := by
  intro φ sb τ u_s h_g
  let ra1 : (CartanMatrix.E 6).normTwoShell :=
    ⟨vecOfList 6 e6Node2A1, ((eIsRoot_eq_true_iff 6 e6Node2A1).mp ha1).2⟩
  let s0 := e6Node2ApplySteps (e6Node2GenSpec g)
  let s1 := bracketSpec 6 (rootSpec 6 e6Node2A1) s0
  let s2 := bracketSpec 6 (rootSpec 6 e6Node2A1) s1
  have hs0v : s0.Valid 6 = true := e6_node2_applySteps_valid (e6_node2_genSpec_valid hg hq2r) hsteps
  have hs1v : s1.Valid 6 = true := bracketSpec_valid (rootSpec_valid ha1) hs0v
  have hs2v : s2.Valid 6 = true := bracketSpec_valid (rootSpec_valid ha1) hs1v
  have hy : φ (adjointLieEquiv D K u₀⁻¹ h_g) = evalShellK K (CartanMatrix.E 6) s0 :=
    hu₀ (e6Node2GenSpec g) (e6_node2_genSpec_valid hg hq2r)
  have hbr1 : ⁅shellRoot (CartanMatrix.E 6) K ra1, evalShellK K (CartanMatrix.E 6) s0⁆ =
      evalShellK K (CartanMatrix.E 6) s1 := by
    rw [← evalShellK_rootSpec K ha1, ← evalShellK_bracketSpec K (rootSpec_valid ha1) hs0v]
  have hbr2 : ⁅shellRoot (CartanMatrix.E 6) K ra1, evalShellK K (CartanMatrix.E 6) s1⁆ =
      evalShellK K (CartanMatrix.E 6) s2 := by
    rw [← evalShellK_rootSpec K ha1, ← evalShellK_bracketSpec K (rootSpec_valid ha1) hs1v]
  have hAd : φ (adjointLieEquiv D K u_s⁻¹ h_g) =
      φ (adjointLieEquiv D K u₀⁻¹ h_g) +
        τ • ⁅shellRoot (CartanMatrix.E 6) K ra1, φ (adjointLieEquiv D K u₀⁻¹ h_g)⁆ +
        (2⁻¹ : K) • (τ • ⁅shellRoot (CartanMatrix.E 6) K ra1, τ •
          ⁅shellRoot (CartanMatrix.E 6) K ra1, φ (adjointLieEquiv D K u₀⁻¹ h_g)⁆⁆) :=
    shellLieEquiv_adjoint_mul_rootSubgroup_inv_eq K D (CartanMatrix.E 6)
      (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
      (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM u₀ ra1 hφγ s h_g
  rw [hy, hbr1,
    lie_smul τ (shellRoot (CartanMatrix.E 6) K ra1) (evalShellK K (CartanMatrix.E 6) s1),
    hbr2] at hAd
  have hcoord : ∀ m : Fin 25,
      (2 : K) * sb.repr (φ (projNegUnipotent .E6 ht ({e6I2}ᶜ) K
          (adjointLieEquiv D K u_s⁻¹ h_g)).1) (.inr (e6Node2NegRoot hneg m)) =
      (2 : K) * (rootCoeffSpec s0 (e6Node2Neg.getD m.1 []) : K) +
        (2 : K) * τ * (rootCoeffSpec s1 (e6Node2Neg.getD m.1 []) : K) +
        τ ^ 2 * (rootCoeffSpec s2 (e6Node2Neg.getD m.1 []) : K) := by
    intro m
    have hm : m.1 < e6Node2Neg.length := by
      have hlenN : e6Node2Neg.length = 25 := by decide
      omega
    have hmc := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hneg _ (List.getElem_mem hm))
    rw [e6_shellBasis_repr_projNegUnipotent_inr K _ _ (e6_node2_negRoot_lt hneg m), hAd]
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hget : e6Node2Neg[m.1]'hm = e6Node2Neg.getD m.1 [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    have hr0 : sb.repr (evalShellK K (CartanMatrix.E 6) s0) (.inr (e6Node2NegRoot hneg m)) =
        (rootCoeffSpec s0 (e6Node2Neg.getD m.1 []) : K) := by
      rw [← hget]; exact shellBasis_repr_evalShellK_inr K hs0v hmc.1
    have hr1 : sb.repr (evalShellK K (CartanMatrix.E 6) s1) (.inr (e6Node2NegRoot hneg m)) =
        (rootCoeffSpec s1 (e6Node2Neg.getD m.1 []) : K) := by
      rw [← hget]; exact shellBasis_repr_evalShellK_inr K hs1v hmc.1
    have hr2 : sb.repr (evalShellK K (CartanMatrix.E 6) s2) (.inr (e6Node2NegRoot hneg m)) =
        (rootCoeffSpec s2 (e6Node2Neg.getD m.1 []) : K) := by
      rw [← hget]; exact shellBasis_repr_evalShellK_inr K hs2v hmc.1
    rw [hr0, hr1, hr2]
    have h2inv : (2 : K) * (2⁻¹ : K) = 1 := mul_inv_cancel₀ two_ne_zero
    calc (2 : K) * ((rootCoeffSpec s0 (e6Node2Neg.getD m.1 []) : K) +
            τ * (rootCoeffSpec s1 (e6Node2Neg.getD m.1 []) : K) +
            (2⁻¹ : K) * (τ * (τ * (rootCoeffSpec s2 (e6Node2Neg.getD m.1 []) : K))))
        = (2 : K) * (rootCoeffSpec s0 (e6Node2Neg.getD m.1 []) : K) +
          (2 : K) * τ * (rootCoeffSpec s1 (e6Node2Neg.getD m.1 []) : K) +
          ((2 : K) * (2⁻¹ : K)) *
            (τ ^ 2 * (rootCoeffSpec s2 (e6Node2Neg.getD m.1 []) : K)) := by ring
      _ = _ := by rw [h2inv, one_mul]
  have hnull := List.all_eq_true.mp e6_node2_null_check g hg
  simp only [e6Node2NullOk, decide_eq_true_eq] at hnull
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hnull
  have hcast : ∀ (f : Fin 25 → ℤ),
      ((List.finRange 25).map f).sum = 0 → (∑ m : Fin 25, (f m : K)) = 0 := fun f hf ↦ by
    have h1 : (∑ m : Fin 25, f m) = 0 := by rw [Fin.sum_univ_def]; exact hf
    exact_mod_cast h1
  have h0K := hcast _ hc0
  have h1K := hcast _ hc1
  have h2K := hcast _ hc2
  have h3K := hcast _ hc3
  apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
  rw [mul_zero, Finset.mul_sum]
  calc ∑ m : Fin 25, (2 : K) *
        ((((e6Node2W0.getD m.1 0 : ℤ) : K) + τ * ((e6Node2W1.getD m.1 0 : ℤ) : K)) *
          sb.repr (φ (projNegUnipotent .E6 ht ({e6I2}ᶜ) K (adjointLieEquiv D K u_s⁻¹ h_g)).1)
            (.inr (e6Node2NegRoot hneg m)))
      = ∑ m : Fin 25,
          ((((e6Node2W0.getD m.1 0 : ℤ) : K) + τ * ((e6Node2W1.getD m.1 0 : ℤ) : K)) *
            ((2 : K) * (rootCoeffSpec s0 (e6Node2Neg.getD m.1 []) : K) +
              (2 : K) * τ * (rootCoeffSpec s1 (e6Node2Neg.getD m.1 []) : K) +
              τ ^ 2 * (rootCoeffSpec s2 (e6Node2Neg.getD m.1 []) : K))) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← hcoord m]; ring
    _ = (∑ m : Fin 25,
          ((2 * e6Node2W0.getD m.1 0 * rootCoeffSpec s0 (e6Node2Neg.getD m.1 []) : ℤ) : K)) +
        τ * (∑ m : Fin 25,
          ((2 * e6Node2W1.getD m.1 0 * rootCoeffSpec s0 (e6Node2Neg.getD m.1 []) +
            2 * e6Node2W0.getD m.1 0 * rootCoeffSpec s1 (e6Node2Neg.getD m.1 []) : ℤ) : K)) +
        τ ^ 2 * (∑ m : Fin 25,
          ((2 * e6Node2W1.getD m.1 0 * rootCoeffSpec s1 (e6Node2Neg.getD m.1 []) +
            e6Node2W0.getD m.1 0 * rootCoeffSpec s2 (e6Node2Neg.getD m.1 []) : ℤ) : K)) +
        τ ^ 3 * (∑ m : Fin 25,
          ((e6Node2W1.getD m.1 0 * rootCoeffSpec s2 (e6Node2Neg.getD m.1 []) : ℤ) : K)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        push_cast; ring
    _ = 0 := by rw [h0K, h1K, h2K, h3K]; ring

private theorem e6_node2_checkPreRow_spec (mat : List (List ℤ)) (k : Fin 25)
    (pre : ℤ × List (Nat × ℤ))
    (hchk : e6Node2CheckPreRow mat k.1 pre = true) :
    pre.1 ≠ 0 ∧
      pre.2.all (fun p ↦ decide (p.1 < 29)) = true ∧
      ∀ m : Fin 25,
        (pre.2.map fun p ↦ p.2 * (mat.getD p.1 []).getD m.1 0).sum =
          if m.1 = k.1 then pre.1 else 0 := by
  simp only [e6Node2CheckPreRow, Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact ⟨hchk.1.1, hchk.1.2, fun m ↦
    of_decide_eq_true (List.all_eq_true.mp hchk.2 m (List.mem_finRange m))⟩

private theorem e6_node2_heq_of_neg {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hneg : e6Node2Neg.all (fun r ↦ eIsRoot 6 r && decide (r.getD 2 0 < 0)) = true)
    (u v : negUnipotentSubmodule .E6 ht ({e6I2}ᶜ) K)
    (hcoords : ∀ m : Fin 25,
      (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht u.1) (.inr (e6Node2NegRoot hneg m)) =
        (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht v.1) (.inr (e6Node2NegRoot hneg m))) :
    u = v := by
  have hlenN : e6Node2Neg.length = 25 := by decide
  apply Subtype.ext; apply (e6Phi K ht).injective
  apply (shellBasis (CartanMatrix.E 6) K).repr.injective
  obtain ⟨hcu, hru⟩ := (shell_mem_negUnipotentSubmodule_iff K (ht := ht) (CartanMatrix.E 6)
    (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
    (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM e6I2 u.1).mp u.2
  obtain ⟨hcv, hrv⟩ := (shell_mem_negUnipotentSubmodule_iff K (ht := ht) (CartanMatrix.E 6)
    (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
    (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM e6I2 v.1).mp v.2
  ext (q | a)
  · exact (hcu q).trans (hcv q).symm
  · by_cases ha : 0 ≤ a.1 e6I2
    · exact (hru a ha).trans (hrv a ha).symm
    · push Not at ha
      obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (e6_node2_neg_mem ha)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hr
      have ha_eq : a = e6Node2NegRoot hneg ⟨idx, by omega⟩ :=
        Subtype.ext (by dsimp only [e6Node2NegRoot]; rw [← hreq, ← hidx_eq])
      rw [ha_eq]; exact hcoords ⟨idx, by omega⟩

private theorem e6_node2_hspan_neg {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hneg : e6Node2Neg.all (fun r ↦ eIsRoot 6 r && decide (r.getD 2 0 < 0)) = true) :
    Submodule.span K (Set.range (e6Node2NegVec (ht := ht) K hneg)) = ⊤ := by
  let φ := e6Phi K ht
  let sb := shellBasis (CartanMatrix.E 6) K
  rw [eq_top_iff]
  intro v _
  have hv_eq : v = ∑ m : Fin 25,
      sb.repr (φ v.1) (.inr (e6Node2NegRoot hneg m)) • e6Node2NegVec (ht := ht) K hneg m := by
    refine e6_node2_heq_of_neg K hneg v _ fun k ↦ ?_
    rw [Submodule.coe_sum, map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    symm
    rw [Finset.sum_eq_single k]
    · rw [SetLike.val_smul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
        show φ (e6Node2NegVec (ht := ht) K hneg k).1 =
            shellRoot (CartanMatrix.E 6) K (e6Node2NegRoot hneg k) from
          LieEquiv.apply_symm_apply φ _,
        shellBasis_repr_shellRoot_inr]
      simp only [↓reduceIte, mul_one]; rfl
    · intro m _ hmk
      rw [SetLike.val_smul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
        show φ (e6Node2NegVec (ht := ht) K hneg m).1 =
            shellRoot (CartanMatrix.E 6) K (e6Node2NegRoot hneg m) from
          LieEquiv.apply_symm_apply φ _,
        shellBasis_repr_shellRoot_inr]
      have hne : e6Node2NegRoot hneg m ≠ e6Node2NegRoot hneg k :=
        mt (e6_node2_negRoot_inj hneg m k).mp hmk
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hv_eq]
  exact Submodule.sum_mem _ fun m _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

private theorem e6_node2_fSlice_surj {ht : DynkinType.E6.Valid}
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hneg : e6Node2Neg.all (fun r ↦ eIsRoot 6 r && decide (r.getD 2 0 < 0)) = true)
    (mat : List (List ℤ))
    (hmat_chk : (List.finRange 25).all (fun k ↦
      e6Node2CheckPreRow mat k.1 (e6Node2SlicePre.getD k.1 (0, []))) = true)
    (genVec : Fin 29 → negUnipotentSubmodule .E6 ht ({e6I2}ᶜ) K)
    (hgen_coord : ∀ (j : Nat) (hj : j < 29) (m : Fin 25),
      (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (genVec ⟨j, hj⟩).1)
        (.inr (e6Node2NegRoot hneg m)) = ((mat.getD j []).getD m.1 0 : K)) :
    ∀ v : negUnipotentSubmodule .E6 ht ({e6I2}ᶜ) K,
      ∃ x : Fin 29 → K, ∑ j : Fin 29, x j • genVec j = v := by
  let fSlice : (Fin 29 → K) →ₗ[K] negUnipotentSubmodule .E6 ht ({e6I2}ᶜ) K :=
    { toFun := fun x ↦ ∑ j : Fin 29, x j • genVec j
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let src : Nat → (Fin 29 → K) := fun j ↦
    if hj : j < 29 then Pi.single ⟨j, hj⟩ (1 : K) else 0
  have hfSlice_src : ∀ (j : Nat) (hj : j < 29), fSlice (src j) = genVec ⟨j, hj⟩ := fun j hj ↦ by
    have hsrcj : src j = Pi.single (⟨j, hj⟩ : Fin 29) (1 : K) := by
      dsimp only [src]; split_ifs; rfl
    rw [hsrcj]
    dsimp only [fSlice, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsurj := surjective_of_shellPreimages fSlice (e6Node2NegVec (ht := ht) K hneg)
    (e6_node2_hspan_neg K hneg) fun k ↦ by
      let pre := e6Node2SlicePre.getD k.1 (0, [])
      obtain ⟨hne0, hall, hrow⟩ := e6_node2_checkPreRow_spec mat k pre
        (List.all_eq_true.mp hmat_chk k (List.mem_finRange k))
      refine ⟨(pre.2.map fun p ↦ (p.2 : K) • src p.1).sum, pre.1, hne0, ?_⟩
      refine e6_node2_heq_of_neg K hneg _ _ fun m ↦ ?_
      have hlist : ∀ (l : List (Nat × ℤ)), l.all (fun p ↦ decide (p.1 < 29)) = true →
          (shellBasis (CartanMatrix.E 6) K).repr
              (e6Phi K ht (fSlice (l.map fun p ↦ (p.2 : K) • src p.1).sum).1)
              (.inr (e6Node2NegRoot hneg m)) =
            ((l.map fun p ↦ p.2 * (mat.getD p.1 []).getD m.1 0).sum : K) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p rest ih =>
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
          simp only [List.map_cons, List.sum_cons, map_add, map_smul, Submodule.coe_add,
            SetLike.val_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Int.cast_add,
            Int.cast_mul, hfSlice_src p.1 hl.1, hgen_coord p.1 hl.1 m, ih hl.2]
      rw [hlist pre.2 hall, hrow m]
      rw [SetLike.val_smul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
        show e6Phi K ht (e6Node2NegVec (ht := ht) K hneg k).1 =
            shellRoot (CartanMatrix.E 6) K (e6Node2NegRoot hneg k) from
          LieEquiv.apply_symm_apply (e6Phi K ht) _,
        shellBasis_repr_shellRoot_inr]
      by_cases hmk : m.1 = k.1
      · have hkeq : k = m := Fin.ext hmk.symm
        subst hkeq; simp
      · have hne : e6Node2NegRoot hneg k ≠ e6Node2NegRoot hneg m :=
          mt (e6_node2_negRoot_inj hneg k m).mp (fun h ↦ hmk (congrArg Fin.val h).symm)
        simp [hmk, hne]
  exact hsurj

private theorem e6_node2_slice {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (u₀ : D.points K)
    (hu₀ : ∀ x : ShellSpec, x.Valid 6 = true →
      e6Phi K ht (adjointLieEquiv D K u₀⁻¹
          ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) x))) =
        evalShellK K (CartanMatrix.E 6) (e6Node2ApplySteps x))
    (ha1 : eIsRoot 6 e6Node2A1 = true)
    (γ₁ : Fin DynkinType.E6.numRoots) (c : Kˣ)
    (hφγ : e6Phi K ht ((1 : K) ⊗ₜ[ℚ] DynkinType.E6.chevalleySystem ht γ₁) =
      (c : K) • shellRoot (CartanMatrix.E 6) K
        ⟨vecOfList 6 e6Node2A1, ((eIsRoot_eq_true_iff 6 e6Node2A1).mp ha1).2⟩)
    (hsteps : e6Node2Steps.all (fun p ↦ eIsRoot 6 p.1) = true)
    (hneg : e6Node2Neg.all (fun r ↦ eIsRoot 6 r && decide (r.getD 2 0 < 0)) = true)
    (hq2r : e6Node2Q2Roots.all (fun r ↦ eIsRoot 6 r &&
      decide (0 ≤ r.getD 2 0 ∧ r.getD 4 0 ≤ 0)) = true)
    (mat : List (List ℤ))
    (hmat : ∀ {j m : Nat}, j < 29 → m < 25 →
      (mat.getD j []).getD m 0 =
        rootCoeffSpec (e6Node2SliceImgs.getD j (cartanSpec (vecZero 6)))
          (e6Node2Neg.getD m []))
    (hmat_chk : (List.finRange 25).all (fun k ↦
      e6Node2CheckPreRow mat k.1 (e6Node2SlicePre.getD k.1 (0, []))) = true) :
    ∀ v : negUnipotentSubmodule .E6 ht ({e6I2}ᶜ) K,
      ∃ (h : parabolicIntersectOpp D K ({e6I2}ᶜ)) (t : K),
        projNegUnipotent .E6 ht ({e6I2}ᶜ) K (adjointLieEquiv D K u₀⁻¹ h.1) +
          t • projNegUnipotent .E6 ht ({e6I2}ᶜ) K
            ((1 : K) ⊗ₜ[ℚ] DynkinType.E6.chevalleySystem ht γ₁) = v := by
  have hlenN : e6Node2Neg.length = 25 := by decide
  have hlenQ : e6Node2Q2.length = 28 := by decide
  let mkQ2 : Fin 28 → parabolicIntersectOpp D K ({e6I2}ᶜ) := fun j ↦
    have hj : j.1 < e6Node2Q2.length := by omega
    ⟨(e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6) (e6Node2GenSpec (e6Node2Q2[j.1]'hj))),
      e6_node2_gen_mem_q2 D K (List.getElem_mem hj) hq2r⟩
  let genVec : Fin 29 → negUnipotentSubmodule .E6 ht ({e6I2}ᶜ) K := fun j ↦
    if hj : j.1 < 28 then
      projNegUnipotent .E6 ht ({e6I2}ᶜ) K (adjointLieEquiv D K u₀⁻¹ (mkQ2 ⟨j.1, hj⟩).1)
    else
      (c⁻¹ : K) • projNegUnipotent .E6 ht ({e6I2}ᶜ) K
        ((1 : K) ⊗ₜ[ℚ] DynkinType.E6.chevalleySystem ht γ₁)
  have hgen_coord : ∀ (j : Nat) (hj : j < 29) (m : Fin 25),
      (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (genVec ⟨j, hj⟩).1)
        (.inr (e6Node2NegRoot hneg m)) = ((mat.getD j []).getD m.1 0 : K) := by
    intro j hj m
    rw [hmat hj m.2]
    have hm : m.1 < e6Node2Neg.length := by omega
    have hmc := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hneg _ (List.getElem_mem hm))
    have hget : e6Node2Neg[m.1]'hm = e6Node2Neg.getD m.1 [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    by_cases hj28 : j < 28
    · have hjQ : j < e6Node2Q2.length := by omega
      have hgv_eq : genVec ⟨j, hj⟩ =
          projNegUnipotent .E6 ht ({e6I2}ᶜ) K (adjointLieEquiv D K u₀⁻¹ (mkQ2 ⟨j, hj28⟩).1) := by
        simp only [genVec, hj28, ↓reduceDIte]
      rw [hgv_eq, e6_shellBasis_repr_projNegUnipotent_inr K _ _ (e6_node2_negRoot_lt hneg m)]
      have hgv := e6_node2_genSpec_valid (List.getElem_mem hjQ) hq2r
      have hAd := hu₀ _ hgv
      rw [e6_node2_sliceImgs_getD_lt hjQ, ← hget]
      change (shellBasis (CartanMatrix.E 6) K).repr (e6Phi K ht (adjointLieEquiv D K u₀⁻¹
          ((e6Phi K ht).symm (evalShellK K (CartanMatrix.E 6)
            (e6Node2GenSpec (e6Node2Q2[j]'hjQ)))))) (.inr (e6Node2NegRoot hneg m)) = _
      rw [hAd]
      exact shellBasis_repr_evalShellK_inr K (e6_node2_applySteps_valid hgv hsteps) hmc.1
    · have hj_eq : j = 28 := by omega
      subst hj_eq
      have hgv_eq : genVec ⟨28, hj⟩ =
          (c⁻¹ : K) • projNegUnipotent .E6 ht ({e6I2}ᶜ) K
            ((1 : K) ⊗ₜ[ℚ] DynkinType.E6.chevalleySystem ht γ₁) := by
        simp only [genVec, show ¬ (28 < 28) by decide, ↓reduceDIte]
      rw [hgv_eq, SetLike.val_smul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
        e6_shellBasis_repr_projNegUnipotent_inr K _ _ (e6_node2_negRoot_lt hneg m), hφγ, map_smul,
        Finsupp.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ c.ne_zero, one_mul,
        e6_node2_sliceImgs_getD_28, ← hget, ← evalShellK_rootSpec K ha1]
      exact shellBasis_repr_evalShellK_inr K (rootSpec_valid ha1) hmc.1
  intro v
  obtain ⟨x, hx⟩ := e6_node2_fSlice_surj K hneg mat hmat_chk genVec hgen_coord v
  let hVal : K ⊗[ℚ] DynkinType.E6.lieAlgebra ht :=
    ∑ j : Fin 28, x j.castSucc • (mkQ2 j).1
  have hhMem : hVal ∈ parabolicIntersectOpp D K ({e6I2}ᶜ) :=
    Submodule.sum_mem (parabolicIntersectOpp D K ({e6I2}ᶜ)).toSubmodule fun j _ ↦
      Submodule.smul_mem _ _ (mkQ2 j).2
  refine ⟨⟨hVal, hhMem⟩, x (Fin.last 28) * (c⁻¹ : K), ?_⟩
  rw [← hx, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) ?_ ?_
  · dsimp only [hVal]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]
    have hlt : j.1 < 28 := j.2
    simp only [genVec, Fin.val_castSucc, hlt, ↓reduceDIte]
  · simp only [genVec, Fin.val_last, show ¬ (28 < 28) by decide, ↓reduceDIte, mul_smul]

/-- Failure of generic $3$-transitivity at Bourbaki node $3$ in type $E_6$: for any Chevalley
datum `D : DynkinType.ChevalleyDatum .E6 ht` (with `ht : DynkinType.E6.Valid`) and any
algebraically closed field `K` of characteristic $0$, `D` is not generically $3$-transitive on
the maximal-parabolic flag variety for `{(⟨2, by decide⟩ : Fin DynkinType.E6.rank)}ᶜ` (omitting
$0$-indexed node `2`, corresponding to Bourbaki node $3$). -/
theorem e6_node2_not_three {ht : DynkinType.E6.Valid}
    (D : DynkinType.ChevalleyDatum .E6 ht) (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ IsGenericallyTransitiveOnFlag D K
      ({(⟨2, by decide⟩ : Fin DynkinType.E6.rank)}ᶜ) 3 := by
  let φ := e6Phi K ht
  let sb := shellBasis (CartanMatrix.E 6) K
  have hrc := e6_node2_roots_check
  simp only [Bool.and_eq_true] at hrc
  have hneg := hrc.1.1.1.1.1
  have hq2r := hrc.1.1.1.1.2
  have hsteps := hrc.1.1.1.2
  have ha1 := hrc.1.1.2
  obtain ⟨u₀, hu₀⟩ := exists_point_inv_adjoint_eq_foldl_expAdRootSpec K D (CartanMatrix.E 6)
    (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
    (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM rfl e6Node2Steps hsteps
  let ra1 : (CartanMatrix.E 6).normTwoShell :=
    ⟨vecOfList 6 e6Node2A1, ((eIsRoot_eq_true_iff 6 e6Node2A1).mp ha1).2⟩
  obtain ⟨γ₁, c, _, hφγ⟩ := exists_chevalleySystem_eq_smul_shellRoot K (ht := ht)
    (CartanMatrix.E 6) (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
    (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6) e6_hCM ra1
  have hlenQ : e6Node2Q2.length = 28 := by decide
  let mkQ2 : Fin 28 → parabolicIntersectOpp D K ({e6I2}ᶜ) := fun j ↦
    have hj : j.1 < e6Node2Q2.length := by omega
    ⟨φ.symm (evalShellK K (CartanMatrix.E 6) (e6Node2GenSpec (e6Node2Q2[j.1]'hj))),
      e6_node2_gen_mem_q2 D K (List.getElem_mem hj) hq2r⟩
  have hslice := e6_node2_slice D K u₀ hu₀ ha1 γ₁ c hφγ hsteps hneg hq2r
    e6Node2SliceMat e6_node2_sliceMat_getD e6_node2_slice_check
  refine not_isGenericallyTransitiveOnFlag_three_of_codimOne_slice D K u₀ γ₁ hslice
    fun s hsurj ↦ ?_
  let τ : K := -((c : K) * s)
  let u_s := u₀ * D.rootSubgroupPoints γ₁ K (Multiplicative.ofAdd s)
  let ψ : negUnipotentSubmodule .E6 ht ({e6I2}ᶜ) K →ₗ[K] K :=
    { toFun := fun v ↦ ∑ m : Fin 25,
        (((e6Node2W0.getD m.1 0 : ℤ) : K) + τ * ((e6Node2W1.getD m.1 0 : ℤ) : K)) *
          sb.repr (φ v.1) (.inr (e6Node2NegRoot hneg m))
      map_add' := fun u v ↦ by
        simp only [Submodule.coe_add, map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [SetLike.val_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring }
  have hψ_one : ψ (e6Node2NegVec (ht := ht) K hneg (1 : Fin 25)) = (-1 : K) := by
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (1 : Fin 25)]
    · rw [show φ (e6Node2NegVec (ht := ht) K hneg (1 : Fin 25)).1 =
          shellRoot (CartanMatrix.E 6) K (e6Node2NegRoot hneg (1 : Fin 25)) from
          LieEquiv.apply_symm_apply φ _,
        shellBasis_repr_shellRoot_inr]
      have hw0 : e6Node2W0.getD (1 : Fin 25).1 0 = -1 := by decide
      have hw1 : e6Node2W1.getD (1 : Fin 25).1 0 = 0 := by decide
      rw [hw0, hw1]; simp
    · intro m _ hm1
      rw [show φ (e6Node2NegVec (ht := ht) K hneg (1 : Fin 25)).1 =
          shellRoot (CartanMatrix.E 6) K (e6Node2NegRoot hneg (1 : Fin 25)) from
          LieEquiv.apply_symm_apply φ _,
        shellBasis_repr_shellRoot_inr]
      have hne : e6Node2NegRoot hneg (1 : Fin 25) ≠ e6Node2NegRoot hneg m :=
        mt (e6_node2_negRoot_inj hneg (1 : Fin 25) m).mp (Ne.symm hm1)
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  obtain ⟨h, hh⟩ := hsurj (e6Node2NegVec (ht := ht) K hneg (1 : Fin 25))
  have hspan_q2 : h.1 ∈ Submodule.span K
      (Set.range fun j : Fin 28 ↦ (mkQ2 j).1) := by
    have hsum : h.1 = ∑ idx ∈ (sb.repr (φ h.1)).support,
        sb.repr (φ h.1) idx • φ.symm (sb idx) := by
      apply φ.injective; rw [map_sum]
      trans ∑ idx ∈ (sb.repr (φ h.1)).support, sb.repr (φ h.1) idx • sb idx
      · exact (shellBasis_sum_repr (CartanMatrix.E 6) K (φ h.1)).symm
      · refine Finset.sum_congr rfl fun idx _ ↦ by
          rw [map_smul]; exact congrArg (sb.repr (φ h.1) idx • ·) (φ.apply_symm_apply _).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    cases idx with
    | inl q =>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨q.1, by omega⟩, ?_⟩)
      dsimp only [mkQ2]
      apply congrArg φ.symm
      have hlenCB : e6CartanBasis.length = 6 := by decide
      have hqeq : e6Node2Q2[q.1]'(by omega) = (false, e6CartanBasis[q.1]'(by omega)) := by
        have hlenC : (e6CartanBasis.map (false, ·)).length = 6 := by decide
        simp only [e6Node2Q2]
        rw [List.getElem_append_left (by omega : q.1 < (e6CartanBasis.map (false, ·)).length),
          List.getElem_map]
      simp only [hqeq, e6Node2GenSpec, Bool.false_eq_true, ↓reduceIte]
      rw [evalShellK_cartanSpec, shellBasis_inl, ← shellCartan_def]
      congr 1; fin_cases q <;>
        exact vecOfList6_eq_iff _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
    | inr a =>
      by_cases hbad : a.1 e6I2 < 0 ∨ 0 < a.1 e6I4
      · have h0 : sb.repr (φ h.1) (.inr a) = 0 :=
          (shell_mem_parabolicIntersectOpp_iff D K (CartanMatrix.E 6)
            (hB := instFactPosDefE6) (hev := instFactEvenDiagE 6)
            (CartanMatrix.E_diag 6) (CartanMatrix.E_off_diag_nonpos 6)
            e6_hCM (e6_hopp_i2 ht) h.1).mp h.2 a hbad
        rw [h0, zero_smul]; exact Submodule.zero_mem _
      · push Not at hbad
        obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (e6_node2_q2_root_mem hbad.1 hbad.2)
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hr
        have hlenR : e6Node2Q2Roots.length = 22 := by decide
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨6 + idx, by omega⟩, ?_⟩)
        dsimp only [mkQ2]
        apply congrArg φ.symm
        have hgeq : e6Node2Q2[6 + idx]'(by omega) = (true, r) := by
          have hlenC : (e6CartanBasis.map (false, ·)).length = 6 := by decide
          simp only [e6Node2Q2]
          rw [List.getElem_append_right
            (by omega : (e6CartanBasis.map (false, ·)).length ≤ 6 + idx)]
          simp only [hlenC, Nat.add_sub_cancel_left, List.getElem_map, hidx_eq]
        have hrr : eIsRoot 6 r = true :=
          (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hq2r r hr)).1
        simp only [hgeq, e6Node2GenSpec, ↓reduceIte]
        rw [evalShellK_rootSpec K hrr, shellBasis_inr, ← shellRoot_def]
        congr 1; exact Subtype.ext hreq
  let ψAdj : (K ⊗[ℚ] DynkinType.E6.lieAlgebra ht) →ₗ[K] K :=
    ψ.comp ((projNegUnipotent .E6 ht ({e6I2}ᶜ) K).comp
      (adjointLieEquiv D K u_s⁻¹).toLinearMap)
  have hψ_zero : ψAdj h.1 = 0 := by
    refine Submodule.span_induction ?_ (map_zero ψAdj)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [map_smul, hx, smul_zero]) hspan_q2
    rintro _ ⟨j, rfl⟩
    exact e6_node2_null_gen D K u₀ hu₀ ha1 γ₁ c hφγ hsteps hneg hq2r s (List.getElem_mem _)
  have hcontra : (-1 : K) = 0 := by
    rw [← hψ_one, ← hh]; exact hψ_zero
  exact neg_ne_zero.mpr one_ne_zero hcontra

end TauCeti.PopovProof

end
