module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph.CompressedWordsCore1
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph.CompressedWords
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Combinatorics.StructuralDecomposition.StringGraph.NormalCurves

/-!
# Triangulated Planar Normal Curves, Normal Coordinates, and Orbit Counting

This module develops the combinatorial and linear-algebraic theory of normal curves on a
finite triangulated planar surface:

1. **Triangulations and normal-arc coordinates**: Combinatorial triangulations with interior
   edge gluings, normal-arc coordinate vectors, side weights, and the linear matching equations.
2. **Normal curve reconstruction**: Explicit reconstruction of an embedded, non-crossing normal
   curve collection (via port-to-port interior and gluing involutions) from any valid
   non-negative integer normal coordinate vector, recovering exact arc multiplicities.
3. **Orbit structure and interval-shift counting**: Connected component counts via orbits of
   the dihedral action of interior and gluing involutions, together with the Euclidean
   interval-shift orbit count `gcd(m, d)`.
4. **Determinant bounds, basic feasible solutions, and bounded integer solutions**: Row-L1
   subdeterminant bounds, Carathéodory basic feasible solutions, orthant kernel cone
   decompositions, and proximity bounds for non-negative integer solutions of linear systems.
5. **Exponential upper bounds**: Application of the basic-solution and proximity bounds to the
   normal-curve matching equations and triangulated string realizations, yielding explicit
   `2 ^ poly(n)` bounds on normal coordinates and crossing counts.
-/

/-! ## Section 1: Combinatorial Triangulations and Normal-Arc Coordinates -/

/-- A finite combinatorial triangulation with `numTri` triangles (each having 3 cyclically
ordered sides indexed by `Fin 3`) and `numGluing` interior edge gluings pairing distinct
half-edges so that every half-edge participates in at most one gluing. -/
structure Triangulation where
  /-- Number of triangles in the triangulation. -/
  numTri : ℕ
  /-- Number of interior edge gluings. -/
  numGluing : ℕ
  /-- Each gluing pairs two half-edges `(t₁, s₁)` and `(t₂, s₂)`. -/
  gluing : Fin numGluing → (Fin numTri × Fin 3) × (Fin numTri × Fin 3)
  /-- No half-edge is glued to itself. -/
  gluing_ne : ∀ g, (gluing g).1 ≠ (gluing g).2
  /-- Distinct gluings pair disjoint sets of half-edges. -/
  gluing_disjoint : ∀ g₁ g₂, g₁ ≠ g₂ →
    (gluing g₁).1 ≠ (gluing g₂).1 ∧ (gluing g₁).1 ≠ (gluing g₂).2 ∧
    (gluing g₁).2 ≠ (gluing g₂).1 ∧ (gluing g₁).2 ≠ (gluing g₂).2

/-- A non-negative integer normal-arc coordinate vector on a triangulation `T`, assigning to
each triangle `t` and corner `c : Fin 3` the number of normal arcs cutting off corner `c`. -/
abbrev NormalCoord (T : Triangulation) : Type := Fin T.numTri → Fin 3 → ℕ

/-- The number of normal-arc endpoints on side `s` of triangle `t`, equal to the sum of the
two corner coordinates adjacent to side `s` (namely corners `s + 1` and `s + 2`). -/
def sideWeight (T : Triangulation) (x : NormalCoord T) (t : Fin T.numTri) (s : Fin 3) : ℕ :=
  x t (s + 1) + x t (s + 2)

/-- The total number of normal arcs across all triangles and corners of `T`. -/
def totalArcs (T : Triangulation) (x : NormalCoord T) : ℕ :=
  ∑ t : Fin T.numTri, ∑ c : Fin 3, x t c

/-- A normal coordinate vector satisfies the matching equations on `T` if the two half-edges
of every interior gluing carry the same side weight. -/
def IsMatching (T : Triangulation) (x : NormalCoord T) : Prop :=
  ∀ g : Fin T.numGluing,
    sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 =
    sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2

/-- Flattening of a normal coordinate vector into an integer vector indexed by
`Fin T.numTri × Fin 3`. -/
def coordToInt (T : Triangulation) (x : NormalCoord T) : Fin T.numTri × Fin 3 → ℤ :=
  fun p => (x p.1 p.2 : ℤ)

/-- The integer matching matrix of a triangulation `T`, whose rows correspond to interior
gluings and whose columns correspond to triangle-corner pairs `(t, c)`. -/
def matchingMatrix (T : Triangulation) : Matrix (Fin T.numGluing) (Fin T.numTri × Fin 3) ℤ :=
  fun g p =>
    (if p.1 = (T.gluing g).1.1 ∧ p.2 ≠ (T.gluing g).1.2 then (1 : ℤ) else 0) -
    (if p.1 = (T.gluing g).2.1 ∧ p.2 ≠ (T.gluing g).2.2 then (1 : ℤ) else 0)

/-- Cyclic arithmetic helper on `Fin 3`: `(s + 2) + 1 = s`. -/
lemma fin3_add_two_add_one (s : Fin 3) : (s + 2 : Fin 3) + 1 = s := by
  fin_cases s <;> decide

/-- Cyclic arithmetic helper on `Fin 3`: `(s + 2) + 2 = s + 1`. -/
lemma fin3_add_two_add_two (s : Fin 3) : (s + 2 : Fin 3) + 2 = s + 1 := by
  fin_cases s <;> decide

/-- Cyclic arithmetic helper on `Fin 3`: `(s + 1) + 1 = s + 2`. -/
lemma fin3_add_one_add_one (s : Fin 3) : (s + 1 : Fin 3) + 1 = s + 2 := by
  fin_cases s <;> decide

/-- Cyclic arithmetic helper on `Fin 3`: `(s + 1) + 2 = s`. -/
lemma fin3_add_one_add_two (s : Fin 3) : (s + 1 : Fin 3) + 2 = s := by
  fin_cases s <;> decide

/-- The integer side weight on `(t, s)` equals the sum of coordinates over corners `c ≠ s`. -/
lemma sideWeight_eq_sum_ne (T : Triangulation) (x : NormalCoord T)
    (t : Fin T.numTri) (s : Fin 3) :
    (sideWeight T x t s : ℤ) = ∑ c : Fin 3, if c ≠ s then (x t c : ℤ) else 0 := by
  fin_cases s
  · simp [sideWeight, Fin.sum_univ_three]
  · simp [sideWeight, Fin.sum_univ_three]
    ring
  · simp [sideWeight, Fin.sum_univ_three]

/-- The sum of the three side weights of a triangle equals twice the sum of its three corner
coordinates. -/
lemma sum_sideWeight_triangle (T : Triangulation) (x : NormalCoord T) (t : Fin T.numTri) :
    ∑ s : Fin 3, sideWeight T x t s = 2 * ∑ c : Fin 3, x t c := by
  simp [sideWeight, Fin.sum_univ_three]
  ring

/-- The sum of all side weights over all triangle sides equals twice the total number of
normal arcs. -/
lemma sum_sideWeight_eq_two_mul_totalArcs (T : Triangulation) (x : NormalCoord T) :
    ∑ t : Fin T.numTri, ∑ s : Fin 3, sideWeight T x t s = 2 * totalArcs T x := by
  simp [totalArcs, sum_sideWeight_triangle, Finset.mul_sum]

/-- Evaluating the matching matrix on `coordToInt T x` gives the difference of side weights
across each interior gluing. -/
lemma matchingMatrix_mulVec_apply (T : Triangulation) (x : NormalCoord T)
    (g : Fin T.numGluing) :
    Matrix.mulVec (matchingMatrix T) (coordToInt T x) g =
      (sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 : ℤ) -
      (sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 : ℤ) := by
  have hsum : ∀ (t0 : Fin T.numTri) (s0 : Fin 3),
      ∑ p : Fin T.numTri × Fin 3,
        (if p.1 = t0 ∧ p.2 ≠ s0 then (1 : ℤ) else 0) * (x p.1 p.2 : ℤ) =
      (sideWeight T x t0 s0 : ℤ) := by
    intro t0 s0
    rw [Fintype.sum_prod_type, sideWeight_eq_sum_ne, Finset.sum_eq_single t0]
    · simp [ite_mul]
    · intro t _ ht
      simp [ht]
    · intro h
      exact absurd (Finset.mem_univ t0) h
  simp only [Matrix.mulVec, dotProduct, matchingMatrix, coordToInt, sub_mul,
    Finset.sum_sub_distrib, hsum]

/-- A normal coordinate vector satisfies the matching equations if and only if its integer
vector lies in the kernel of `matchingMatrix T`. -/
lemma isMatching_iff_mulVec_eq_zero (T : Triangulation) (x : NormalCoord T) :
    IsMatching T x ↔ Matrix.mulVec (matchingMatrix T) (coordToInt T x) = 0 := by
  simp only [IsMatching, funext_iff, Pi.zero_apply, matchingMatrix_mulVec_apply, sub_eq_zero,
    Nat.cast_inj]

/-- Every row of `matchingMatrix T` has `L1` norm at most `4`. -/
lemma matchingMatrix_row_l1_le (T : Triangulation) (g : Fin T.numGluing) :
    ∑ p : Fin T.numTri × Fin 3, |matchingMatrix T g p| ≤ 4 := by
  have h_ind : ∀ (t₀ : Fin T.numTri) (s₀ : Fin 3),
      ∑ p : Fin T.numTri × Fin 3, |(if p.1 = t₀ ∧ p.2 ≠ s₀ then (1 : ℤ) else 0)| = 2 := by
    intro t₀ s₀
    rw [Fintype.sum_prod_type]
    have h1 : ∀ t : Fin T.numTri,
        (∑ c : Fin 3, |(if t = t₀ ∧ c ≠ s₀ then (1 : ℤ) else 0)|) =
          if t = t₀ then ∑ c : Fin 3, (if c ≠ s₀ then (1 : ℤ) else 0) else 0 := by
      intro t
      by_cases ht : t = t₀
      · subst ht
        simp only [true_and, ite_true]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> simp
      · simp [ht]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    fin_cases s₀ <;> decide
  calc
    ∑ p : Fin T.numTri × Fin 3, |matchingMatrix T g p|
      ≤ ∑ p : Fin T.numTri × Fin 3,
          (|(if p.1 = (T.gluing g).1.1 ∧ p.2 ≠ (T.gluing g).1.2 then (1 : ℤ) else 0)| +
           |(if p.1 = (T.gluing g).2.1 ∧ p.2 ≠ (T.gluing g).2.2 then (1 : ℤ) else 0)|) := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact abs_sub _ _
    _ = (∑ p : Fin T.numTri × Fin 3,
          |(if p.1 = (T.gluing g).1.1 ∧ p.2 ≠ (T.gluing g).1.2 then (1 : ℤ) else 0)|) +
        (∑ p : Fin T.numTri × Fin 3,
          |(if p.1 = (T.gluing g).2.1 ∧ p.2 ≠ (T.gluing g).2.2 then (1 : ℤ) else 0)|) := by
        rw [Finset.sum_add_distrib]
    _ = 2 + 2 := by
        rw [h_ind, h_ind]
    _ = 4 := by norm_num

/-! ## Section 2: Reconstruction of Embedded Normal Curves from Normal Coordinates -/

/-- A port (arc endpoint on a triangle side) of a normal coordinate vector `x` on `T`:
a triple `⟨t, s, k⟩` where `k < sideWeight T x t s` indexes the ports along side `s` of
triangle `t` in counterclockwise boundary order. -/
abbrev Port (T : Triangulation) (x : NormalCoord T) : Type :=
  Σ (t : Fin T.numTri) (s : Fin 3), Fin (sideWeight T x t s)

/-- The corner of triangle `t` cut off by the normal arc incident to port `p`. -/
def portCorner (T : Triangulation) (x : NormalCoord T) (p : Port T x) : Fin 3 :=
  if p.2.2.1 < x p.1 (p.2.1 + 1) then p.2.1 + 1 else p.2.1 + 2

/-- The interior normal-arc involution on `Port T x`, pairing ports across each corner of
every triangle in nested (non-crossing) order. -/
def arcInv (T : Triangulation) (x : NormalCoord T) : Port T x → Port T x
  | ⟨t, s, ⟨k, hk⟩⟩ =>
    if h : k < x t (s + 1) then
      ⟨t, s + 2, ⟨x t s + (x t (s + 1) - 1 - k), by
        simp only [sideWeight, fin3_add_two_add_one, fin3_add_two_add_two]
        omega⟩⟩
    else
      ⟨t, s + 1, ⟨x t (s + 2) - 1 - (k - x t (s + 1)), by
        simp only [sideWeight, fin3_add_one_add_one, fin3_add_one_add_two]
        have hk' : k < x t (s + 1) + x t (s + 2) := hk
        omega⟩⟩

/-- Linear counterclockwise boundary position of a port around the perimeter of its triangle. -/
def portPos (T : Triangulation) (x : NormalCoord T) (p : Port T x) : ℕ :=
  match p.2.1 with
  | ⟨0, _⟩ => p.2.2.1
  | ⟨1, _⟩ => sideWeight T x p.1 0 + p.2.2.1
  | ⟨2, _⟩ => sideWeight T x p.1 0 + sideWeight T x p.1 1 + p.2.2.1

/-- Two chords `{a₁, b₁}` and `{a₂, b₂}` on a linearly ordered circle cross (alternate) if
their endpoints interleave strictly. -/
def ChordsCross (a₁ b₁ a₂ b₂ : ℕ) : Prop :=
  (min a₁ b₁ < min a₂ b₂ ∧ min a₂ b₂ < max a₁ b₁ ∧ max a₁ b₁ < max a₂ b₂) ∨
  (min a₂ b₂ < min a₁ b₁ ∧ min a₁ b₁ < max a₂ b₂ ∧ max a₂ b₂ < max a₁ b₁)

/-- The gluing involution on `Port T x` induced by a matching normal coordinate vector `x`:
glued half-edges are identified in opposite orientation (`k ↦ w - 1 - k`), while unglued
(boundary) ports are fixed. -/
noncomputable def glueInv (T : Triangulation) (x : NormalCoord T) (hx : IsMatching T x)
    (p : Port T x) : Port T x :=
  if h₁ : ∃ g : Fin T.numGluing, (T.gluing g).1 = (p.1, p.2.1) then
    let g := Classical.choose h₁
    let hg := Classical.choose_spec h₁
    let w := sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2
    ⟨(T.gluing g).2.1, (T.gluing g).2.2, ⟨w - 1 - p.2.2.1, by
      have hw : sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 = w := hx g
      have hk : p.2.2.1 < sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 := by
        have hp1 : (T.gluing g).1.1 = p.1 := congrArg Prod.fst hg
        have hp2 : (T.gluing g).1.2 = p.2.1 := congrArg Prod.snd hg
        rw [hp1, hp2]; exact p.2.2.2
      omega⟩⟩
  else if h₂ : ∃ g : Fin T.numGluing, (T.gluing g).2 = (p.1, p.2.1) then
    let g := Classical.choose h₂
    let hg := Classical.choose_spec h₂
    let w := sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2
    ⟨(T.gluing g).1.1, (T.gluing g).1.2, ⟨w - 1 - p.2.2.1, by
      have hw : w = sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 := hx g
      have hk : p.2.2.1 < sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 := by
        have hp1 : (T.gluing g).2.1 = p.1 := congrArg Prod.fst hg
        have hp2 : (T.gluing g).2.2 = p.2.1 := congrArg Prod.snd hg
        rw [hp1, hp2]; exact p.2.2.2
      omega⟩⟩
  else
    p

/-- The interior arc map stays within the same triangle. -/
lemma arcInv_same_tri (T : Triangulation) (x : NormalCoord T) (p : Port T x) :
    (arcInv T x p).1 = p.1 := by
  rcases p with ⟨t, s, ⟨k, hk⟩⟩
  simp only [arcInv]
  split_ifs <;> rfl

/-- The interior arc map has no fixed points. -/
lemma arcInv_ne_self (T : Triangulation) (x : NormalCoord T) (p : Port T x) :
    arcInv T x p ≠ p := by
  rcases p with ⟨t, s, ⟨k, hk⟩⟩
  intro h
  by_cases h1 : k < x t (s + 1)
  · simp only [arcInv, dite_eq_left h1] at h
    have h2 : s + 2 = s := congrArg (fun q => q.2.1) h
    revert h2
    fin_cases s <;> decide
  · simp only [arcInv, dite_eq_right h1] at h
    have h2 : s + 1 = s := congrArg (fun q => q.2.1) h
    revert h2
    fin_cases s <;> decide

/-- The interior arc map is an involution. -/
lemma arcInv_involutive (T : Triangulation) (x : NormalCoord T) :
    Function.Involutive (arcInv T x) := by
  rintro ⟨t, s, ⟨k, hk⟩⟩
  by_cases h₁ : k < x t (s + 1)
  · conv_lhs => arg 3; simp only [arcInv, dite_eq_left h₁]
    have h₂ : ¬ (x t s + (x t (s + 1) - 1 - k) < x t ((s + 2) + 1)) := by
      rw [fin3_add_two_add_one]; omega
    simp only [arcInv, dite_eq_right h₂]
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext (fin3_add_two_add_one s) ?_))
    refine (Fin.heq_ext_iff (by dsimp only; rw [fin3_add_two_add_one])).mpr ?_
    simp only [fin3_add_two_add_one, fin3_add_two_add_two]; omega
  · have hk' : k < x t (s + 1) + x t (s + 2) := hk
    conv_lhs => arg 3; simp only [arcInv, dite_eq_right h₁]
    have h₂ : x t (s + 2) - 1 - (k - x t (s + 1)) < x t ((s + 1) + 1) := by
      rw [fin3_add_one_add_one]; omega
    simp only [arcInv, dite_eq_left h₂]
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext (fin3_add_one_add_two s) ?_))
    refine (Fin.heq_ext_iff (by dsimp only; rw [fin3_add_one_add_two])).mpr ?_
    simp only [fin3_add_one_add_one]; omega

/-- The interior arc involution preserves the corner type of a port. -/
lemma arcInv_preserves_corner (T : Triangulation) (x : NormalCoord T) (p : Port T x) :
    portCorner T x (arcInv T x p) = portCorner T x p := by
  rcases p with ⟨t, s, ⟨k, hk⟩⟩
  simp only [arcInv]
  split_ifs with h
  · simp only [portCorner, fin3_add_two_add_one, fin3_add_two_add_two, h, ↓reduceIte]
    rw [ite_eq_right (by omega)]
  · simp only [portCorner, fin3_add_one_add_one, h, ↓reduceIte]
    have hk' : k < x t (s + 1) + x t (s + 2) := hk
    rw [ite_eq_left (by omega)]


private lemma arcInv_chord_trichotomy (T : Triangulation) (x : NormalCoord T) (p : Port T x) :
    let a := x p.1 0
    let b := x p.1 1
    let c := x p.1 2
    let lo := min (portPos T x p) (portPos T x (arcInv T x p))
    let hi := max (portPos T x p) (portPos T x (arcInv T x p))
    (lo < b ∧ b + 2 * c + 2 * a ≤ hi ∧ lo + hi + 1 = 2 * a + 2 * b + 2 * c) ∨
    (b ≤ lo ∧ hi < b + 2 * c ∧ lo + hi + 1 = 2 * b + 2 * c) ∨
    (b + 2 * c ≤ lo ∧ hi < b + 2 * c + 2 * a ∧ lo + hi + 1 = 2 * a + 2 * b + 4 * c) := by
  rcases p with ⟨t, s, ⟨k, hk⟩⟩
  fin_cases s
  · simp only [arcInv]
    split_ifs with h
    · left
      simp [portPos, sideWeight] at hk h ⊢
      omega
    · right; left
      simp [portPos, sideWeight] at hk h ⊢
      omega
  · simp only [arcInv]
    split_ifs with h
    · right; left
      simp [portPos, sideWeight] at hk h ⊢
      omega
    · right; right
      simp [portPos, sideWeight] at hk h ⊢
      omega
  · simp only [arcInv]
    split_ifs with h
    · right; right
      simp [portPos, sideWeight] at hk h ⊢
      omega
    · left
      simp [portPos, sideWeight] at hk h ⊢
      omega

/-- No two interior normal arcs inside the same triangle cross on the triangle boundary. -/
lemma arcInv_noncrossing (T : Triangulation) (x : NormalCoord T) (p q : Port T x)
    (hpq : p.1 = q.1) :
    ¬ ChordsCross (portPos T x p) (portPos T x (arcInv T x p))
                  (portPos T x q) (portPos T x (arcInv T x q)) := by
  have hp := arcInv_chord_trichotomy T x p
  have hq := arcInv_chord_trichotomy T x q
  rw [← hpq] at hq
  dsimp only at hp hq
  unfold ChordsCross
  rcases hp with h1 | h1 | h1 <;> rcases hq with h2 | h2 | h2 <;> omega

/-- The number of ports in triangle `t` belonging to corner `c` equals `2 * x t c`. -/
lemma card_ports_of_corner (T : Triangulation) (x : NormalCoord T)
    (t : Fin T.numTri) (c : Fin 3) :
    (Finset.univ.filter (fun p : Port T x => p.1 = t ∧ portCorner T x p = c)).card =
      2 * x t c := by
  have h_side (s : Fin 3) :
      (∑ k : Fin (sideWeight T x t s),
        if (if k.1 < x t (s + 1) then s + 1 else s + 2) = c then (1 : ℕ) else 0) =
      if s = c then 0 else x t c := by
    have h_lt : (∑ k : Fin (sideWeight T x t s), if k.1 < x t (s + 1) then (1 : ℕ) else 0) =
        x t (s + 1) := by
      change (∑ k : Fin (x t (s + 1) + x t (s + 2)),
        if k.1 < x t (s + 1) then (1 : ℕ) else 0) = _
      rw [Fin.sum_univ_add]
      have h1 : ∀ i : Fin (x t (s + 1)), (Fin.castAdd (x t (s + 2)) i).1 < x t (s + 1) :=
        fun i => i.2
      have h2 : ∀ i : Fin (x t (s + 2)), ¬ (Fin.natAdd (x t (s + 1)) i).1 < x t (s + 1) :=
        fun i => by simp
      simp
    have h_ge : (∑ k : Fin (sideWeight T x t s), if k.1 < x t (s + 1) then (0 : ℕ) else 1) =
        x t (s + 2) := by
      change (∑ k : Fin (x t (s + 1) + x t (s + 2)),
        if k.1 < x t (s + 1) then (0 : ℕ) else 1) = _
      rw [Fin.sum_univ_add]
      have h1 : ∀ i : Fin (x t (s + 1)), (Fin.castAdd (x t (s + 2)) i).1 < x t (s + 1) :=
        fun i => i.2
      have h2 : ∀ i : Fin (x t (s + 2)), ¬ (Fin.natAdd (x t (s + 1)) i).1 < x t (s + 1) :=
        fun i => by simp
      simp
    have h_ite (P : Prop) [Decidable P] (a b d : Fin 3) :
        (if (if P then a else b) = d then (1 : ℕ) else 0) =
        if P then (if a = d then 1 else 0) else (if b = d then 1 else 0) := by
      split_ifs <;> rfl
    simp_rw [h_ite]
    by_cases hsc : s = c
    · subst hsc
      have h1 : s + 1 ≠ s := by fin_cases s <;> decide
      have h2 : s + 2 ≠ s := by fin_cases s <;> decide
      simp [h1, h2]
    · by_cases h1 : s + 1 = c
      · have h2 : s + 2 ≠ c := by
          rw [← h1]
          fin_cases s <;> decide
        simp_rw [ite_eq_left h1, ite_eq_right h2]
        rw [ite_eq_right hsc, h_lt, h1]
      · have h2 : s + 2 = c := by
          fin_cases s <;> fin_cases c <;> simp_all
        simp_rw [ite_eq_right h1, ite_eq_left h2]
        rw [ite_eq_right hsc, h_ge, h2]
  rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single t]
  · rw [Fintype.sum_sigma]
    simp only [true_and, portCorner]
    simp_rw [h_side]
    fin_cases c <;> simp [Fin.sum_univ_three] <;> ring
  · intro t' _ ht'
    simp [ht']
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-- The total number of ports equals twice the total number of normal arcs. -/
lemma card_port_eq_two_mul_totalArcs (T : Triangulation) (x : NormalCoord T) :
    Fintype.card (Port T x) = 2 * totalArcs T x := by
  simp only [Port, Fintype.card_sigma, Fintype.card_fin]
  exact sum_sideWeight_eq_two_mul_totalArcs T x

/-- The gluing map induced by a matching normal coordinate vector is an involution. -/
lemma glueInv_involutive (T : Triangulation) (x : NormalCoord T) (hx : IsMatching T x) :
    Function.Involutive (glueInv T x hx) := by
  have port_ext : ∀ {a b : Port T x}, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2.1 = b.2.2.1 → a = b := by
    rintro ⟨t₁, s₁, ⟨k₁, hk₁⟩⟩ ⟨t₂, s₂, ⟨k₂, hk₂⟩⟩ rfl rfl h
    dsimp only at h
    subst h
    rfl
  have h_fst : ∀ (p : Port T x) (g : Fin T.numGluing), (T.gluing g).1 = (p.1, p.2.1) →
      (glueInv T x hx p).1 = (T.gluing g).2.1 ∧
      (glueInv T x hx p).2.1 = (T.gluing g).2.2 ∧
      (glueInv T x hx p).2.2.1 = sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 - 1 - p.2.2.1
          := by
    intro p g hg
    have h₁ : ∃ g' : Fin T.numGluing, (T.gluing g').1 = (p.1, p.2.1) := ⟨g, hg⟩
    rw [glueInv, dite_eq_left h₁]
    have hgg : Classical.choose h₁ = g := by
      by_contra hne
      exact (T.gluing_disjoint _ _ hne).1 ((Classical.choose_spec h₁).trans hg.symm)
    dsimp only
    rw [hgg]
    exact ⟨rfl, rfl, rfl⟩
  have h_snd : ∀ (p : Port T x) (g : Fin T.numGluing), (T.gluing g).2 = (p.1, p.2.1) →
      (glueInv T x hx p).1 = (T.gluing g).1.1 ∧
      (glueInv T x hx p).2.1 = (T.gluing g).1.2 ∧
      (glueInv T x hx p).2.2.1 = sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 - 1 - p.2.2.1
          := by
    intro p g hg
    have h₁ : ¬ ∃ g' : Fin T.numGluing, (T.gluing g').1 = (p.1, p.2.1) := by
      rintro ⟨g', hg'⟩
      by_cases hgg : g' = g
      · rw [hgg] at hg'; exact T.gluing_ne g (hg'.trans hg.symm)
      · exact (T.gluing_disjoint g' g hgg).2.1 (hg'.trans hg.symm)
    have h₂ : ∃ g' : Fin T.numGluing, (T.gluing g').2 = (p.1, p.2.1) := ⟨g, hg⟩
    rw [glueInv, dite_eq_right h₁, dite_eq_left h₂]
    have hgg : Classical.choose h₂ = g := by
      by_contra hne
      exact (T.gluing_disjoint _ _ hne).2.2.2 ((Classical.choose_spec h₂).trans hg.symm)
    dsimp only
    rw [hgg]
    exact ⟨rfl, rfl, rfl⟩
  intro p
  by_cases h₁ : ∃ g : Fin T.numGluing, (T.gluing g).1 = (p.1, p.2.1)
  · rcases h₁ with ⟨g, hg⟩
    obtain ⟨hq1, hq2, hq3⟩ := h_fst p g hg
    have hq_pair : (T.gluing g).2 = ((glueInv T x hx p).1, (glueInv T x hx p).2.1) :=
      Prod.ext hq1.symm hq2.symm
    obtain ⟨hr1, hr2, hr3⟩ := h_snd (glueInv T x hx p) g hq_pair
    apply port_ext
    · exact hr1.trans (congrArg Prod.fst hg)
    · exact hr2.trans (congrArg Prod.snd hg)
    · rw [hr3, hq3]
      have hw : sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 =
          sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 := hx g
      have hk : p.2.2.1 < sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 := by
        rw [congrArg Prod.fst hg, congrArg Prod.snd hg]; exact p.2.2.2
      omega
  · by_cases h₂ : ∃ g : Fin T.numGluing, (T.gluing g).2 = (p.1, p.2.1)
    · rcases h₂ with ⟨g, hg⟩
      obtain ⟨hq1, hq2, hq3⟩ := h_snd p g hg
      have hq_pair : (T.gluing g).1 = ((glueInv T x hx p).1, (glueInv T x hx p).2.1) :=
        Prod.ext hq1.symm hq2.symm
      obtain ⟨hr1, hr2, hr3⟩ := h_fst (glueInv T x hx p) g hq_pair
      apply port_ext
      · exact hr1.trans (congrArg Prod.fst hg)
      · exact hr2.trans (congrArg Prod.snd hg)
      · rw [hr3, hq3]
        have hw : sideWeight T x (T.gluing g).1.1 (T.gluing g).1.2 =
            sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 := hx g
        have hk : p.2.2.1 < sideWeight T x (T.gluing g).2.1 (T.gluing g).2.2 := by
          rw [congrArg Prod.fst hg, congrArg Prod.snd hg]; exact p.2.2.2
        omega
    · have hp : glueInv T x hx p = p := by
        rw [glueInv, dite_eq_right h₁, dite_eq_right h₂]
      rw [hp, hp]

/-- **Normal Curve Reconstruction Theorem**: Every valid non-negative integer normal
coordinate vector `x` on `T` reconstructs a non-crossing embedded normal curve collection
given by involutions `arcInv T x` and `glueInv T x hx` on `Port T x`, where `arcInv` is
fixed-point-free, non-crossing inside every triangle, and recovers the exact multiplicity
`x t c` of normal arcs at every triangle-corner `(t, c)`. -/
theorem normalCurve_reconstruction (T : Triangulation) (x : NormalCoord T) (hx : IsMatching T x) :
    Function.Involutive (arcInv T x) ∧
    (∀ p, arcInv T x p ≠ p) ∧
    Function.Involutive (glueInv T x hx) ∧
    (∀ p q, p.1 = q.1 →
      ¬ ChordsCross (portPos T x p) (portPos T x (arcInv T x p))
                    (portPos T x q) (portPos T x (arcInv T x q))) ∧
    (∀ t c,
      (Finset.univ.filter (fun p : Port T x => p.1 = t ∧ portCorner T x p = c)).card =
        2 * x t c) := by
  exact ⟨arcInv_involutive T x, arcInv_ne_self T x, glueInv_involutive T x hx,
    arcInv_noncrossing T x, card_ports_of_corner T x⟩

/-! ## Section 3: Curve Components and Agol-Hass-Thurston Interval-Shift Counting -/

/-- Two ports lie on the same connected component of the reconstructed normal curve collection
if they are connected by alternating steps of `arcInv` and `glueInv`. -/
def SameCurve (T : Triangulation) (x : NormalCoord T) (hx : IsMatching T x) :
    Port T x → Port T x → Prop :=
  Relation.EqvGen (fun p q => q = arcInv T x p ∨ q = glueInv T x hx p)

/-- Equivalence relation setoid on `Port T x` partitioning ports into connected curves. -/
def sameCurveSetoid (T : Triangulation) (x : NormalCoord T) (hx : IsMatching T x) :
    Setoid (Port T x) :=
  ⟨SameCurve T x hx, Relation.EqvGen.is_equivalence _⟩

/-- The number of connected components (closed curves and boundary-to-boundary arcs) of the
reconstructed normal curve collection. -/
noncomputable def numComponents (T : Triangulation) (x : NormalCoord T)
    (hx : IsMatching T x) : ℕ :=
  letI := Classical.decRel (sameCurveSetoid T x hx).r
  Fintype.card (Quotient (sameCurveSetoid T x hx))

/-- Every connected component contains at least two ports, so the number of components is at
most the total number of normal arcs. -/
lemma numComponents_le_totalArcs (T : Triangulation) (x : NormalCoord T)
    (hx : IsMatching T x) :
    numComponents T x hx ≤ totalArcs T x := by
  have hcard := card_port_eq_two_mul_totalArcs T x
  suffices h : 2 * numComponents T x hx ≤ Fintype.card (Port T x) by omega
  let := Classical.decRel (sameCurveSetoid T x hx).r
  let f : Quotient (sameCurveSetoid T x hx) × Bool → Port T x :=
    fun ⟨c, b⟩ => if b then arcInv T x (Quotient.out c) else Quotient.out c
  have hmk : ∀ p, Quotient.mk (sameCurveSetoid T x hx) (f p) = p.1 := by
    rintro ⟨c, b⟩
    cases b
    · exact Quotient.out_eq c
    · simp only [f, ↓reduceIte]
      have hrel : (sameCurveSetoid T x hx).r (Quotient.out c) (arcInv T x (Quotient.out c)) :=
        Relation.EqvGen.rel _ _ (Or.inl rfl)
      rw [← Quotient.sound hrel, Quotient.out_eq]
  have hf : Function.Injective f := by
    rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ h
    have hc : c₁ = c₂ := by
      have := congrArg (Quotient.mk (sameCurveSetoid T x hx)) h
      simpa only [hmk] using this
    subst hc
    cases b₁ <;> cases b₂
    · rfl
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h.symm (arcInv_ne_self T x (Quotient.out c₁))
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h (arcInv_ne_self T x (Quotient.out c₁))
    · rfl
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_bool] at hle
  simpa only [numComponents, mul_comm] using hle

/-- Cyclic shift by `d` on `Fin m`, modeling a parallel band of `m` normal arcs shifted by
offset `d` across a strip of triangles. -/
def shiftStep (m d : ℕ) (a : Fin m) : Fin m :=
  ⟨(a.1 + d) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 a))⟩

/-- Equivalence relation generated by `shiftStep m d` on `Fin m`. -/
def ShiftOrbitRel (m d : ℕ) : Fin m → Fin m → Prop :=
  Relation.EqvGen (fun a b => shiftStep m d a = b)

/-- Setoid of `shiftStep m d` orbits on `Fin m`. -/
def shiftOrbitSetoid (m d : ℕ) : Setoid (Fin m) :=
  ⟨ShiftOrbitRel m d, Relation.EqvGen.is_equivalence _⟩

/-- The number of orbits of the cyclic shift `a ↦ (a + d) % m` on `Fin m`. -/
noncomputable def shiftOrbits (m d : ℕ) : ℕ :=
  letI := Classical.decRel (shiftOrbitSetoid m d).r
  Fintype.card (Quotient (shiftOrbitSetoid m d))

/-- Iterating `shiftStep m d` `r` times adds `r * d` modulo `m`. -/
lemma shiftStep_iterate_val (m d r : ℕ) (a : Fin m) :
    ((shiftStep m d)^[r] a).1 = (a.1 + r * d) % m := by
  induction r with
  | zero =>
    simp [Nat.mod_eq_of_lt a.2]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change (((shiftStep m d)^[r] a).1 + d) % m = _
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    ring

/-- Two elements of `Fin m` lie in the same `shiftStep m d` orbit if and only if they are
congruent modulo `Nat.gcd m d`. -/
lemma shiftOrbitRel_iff_mod_gcd (m d : ℕ) (hm : 0 < m) (a b : Fin m) :
    ShiftOrbitRel m d a b ↔ a.1 % Nat.gcd m d = b.1 % Nat.gcd m d := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      subst hxy
      simp only [shiftStep]
      rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m d), Nat.add_mod,
        Nat.dvd_iff_mod_eq_zero.mp (Nat.gcd_dvd_right m d), Nat.add_zero, Nat.mod_mod]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    have hiter : ∀ r : ℕ, ShiftOrbitRel m d a ((shiftStep m d)^[r] a) := by
      intro r
      induction r with
      | zero => exact Relation.EqvGen.refl a
      | succ r ih =>
        rw [Function.iterate_succ_apply']
        exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ rfl)
    set g := Nat.gcd m d
    set u := Int.gcdA (m : ℤ) (d : ℤ)
    set v := Int.gcdB (m : ℤ) (d : ℤ)
    have hbez : (g : ℤ) = (m : ℤ) * u + (d : ℤ) * v := Int.gcd_eq_gcd_ab (m : ℤ) (d : ℤ)
    have ha_div : (g : ℤ) * (a.1 / g : ℕ) + (a.1 % g : ℕ) = (a.1 : ℤ) := by
      exact_mod_cast Nat.div_add_mod a.1 g
    have hb_div : (g : ℤ) * (b.1 / g : ℕ) + (b.1 % g : ℕ) = (b.1 : ℤ) := by
      exact_mod_cast Nat.div_add_mod b.1 g
    set q : ℤ := (b.1 / g : ℕ) - (a.1 / g : ℕ)
    have hba : (b.1 : ℤ) - (a.1 : ℤ) = (g : ℤ) * q := by
      have h' : ((a.1 % g : ℕ) : ℤ) = ((b.1 % g : ℕ) : ℤ) := by exact_mod_cast h
      dsimp only [q]
      linarith
    have hmZ : (m : ℤ) ≠ 0 := by omega
    set r : ℕ := ((v * q) % (m : ℤ)).toNat
    have hr_cast : (r : ℤ) = (v * q) % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ)
    have hmod : ((a.1 + r * d) % m : ℕ) = b.1 := by
      have hmodZ : (((a.1 + r * d) % m : ℕ) : ℤ) = (b.1 : ℤ) := by
        rw [Int.natCast_emod, Nat.cast_add, Nat.cast_mul, hr_cast]
        calc
          ((a.1 : ℤ) + (v * q) % (m : ℤ) * (d : ℤ)) % (m : ℤ)
              = ((a.1 : ℤ) + (v * q) * (d : ℤ)) % (m : ℤ) := by
                simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
          _ = ((b.1 : ℤ) + (m : ℤ) * (-(u * q))) % (m : ℤ) := by
                congr 1
                have h1 : (b.1 : ℤ) - (a.1 : ℤ) = (m : ℤ) * (u * q) + (v * q) * (d : ℤ) := by
                  rw [hba, hbez]; ring
                rw [mul_neg]
                linarith
          _ = (b.1 : ℤ) := by
                rw [Int.add_mul_emod_self_left,
                  Int.emod_eq_of_lt (by omega) (by exact_mod_cast b.2)]
      exact_mod_cast hmodZ
    have hstep : (shiftStep m d)^[r] a = b := by
      apply Fin.ext
      rw [shiftStep_iterate_val, hmod]
    rw [← hstep]
    exact hiter r

/-- **Agol-Hass-Thurston Interval-Shift Orbit Counting**: For any band of `m > 0` parallel
normal arcs shifted by offset `d`, the number of distinct curve orbits equals `Nat.gcd m d`. -/
theorem aht_shiftOrbits_eq_gcd (m d : ℕ) (hm : 0 < m) :
    shiftOrbits m d = Nat.gcd m d := by
  unfold shiftOrbits
  let := Classical.decRel (shiftOrbitSetoid m d).r
  have hg : 0 < Nat.gcd m d := Nat.gcd_pos_of_pos_left d hm
  have hgm : Nat.gcd m d ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m d)
  let e : Quotient (shiftOrbitSetoid m d) ≃ Fin (Nat.gcd m d) :=
    { toFun := Quotient.lift (fun a : Fin m => ⟨a.1 % Nat.gcd m d, Nat.mod_lt _ hg⟩)
        (fun a b hab => Fin.ext ((shiftOrbitRel_iff_mod_gcd m d hm a b).mp hab))
      invFun := fun r => Quotient.mk (shiftOrbitSetoid m d) ⟨r.1, lt_of_lt_of_le r.2 hgm⟩
      left_inv := fun q => Quotient.inductionOn q fun a =>
        Quotient.sound ((shiftOrbitRel_iff_mod_gcd m d hm _ _).mpr (Nat.mod_mod a.1 (Nat.gcd m d)))
      right_inv := fun r => Fin.ext (Nat.mod_eq_of_lt r.2) }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-! ## Section 4: Determinant Bounds and Basic Feasible Solutions -/

/-- Every row of an integer matrix `A` has `L1` norm at most `R`. -/
def rowL1Bound {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (R : ℕ) : Prop :=
  ∀ i : Fin m, ∑ j : Fin N, |A i j| ≤ (R : ℤ)

/-- Cast an integer matrix entrywise to `ℚ`. -/
def ratMat {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) : Matrix (Fin m) (Fin N) ℚ :=
  A.map Int.cast

/-- Support of a rational vector as a `Finset`. -/
noncomputable def vecSupp {N : ℕ} (x : Fin N → ℚ) : Finset (Fin N) :=
  letI := Classical.decPred (fun j => x j ≠ 0)
  Finset.univ.filter (fun j => x j ≠ 0)

/-- The absolute value of the determinant of a square integer matrix is bounded by the
product of its row `L1` norms. -/
lemma abs_det_le_prod_row_l1 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) :
    |B.det| ≤ ∏ i : Fin k, ∑ j : Fin k, |B i j| := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  let emb : Equiv.Perm (Fin k) ↪ (Fin k → Fin k) :=
    ⟨fun σ => (σ : Fin k → Fin k), DFunLike.coe_injective⟩
  calc
    |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, B.transpose (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i : Fin k, B.transpose (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, |B i (σ i)| := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, Units.smul_def, Finset.abs_prod, Matrix.transpose_apply]
    _ = ∑ f ∈ Finset.univ.map emb, ∏ i : Fin k, |B i (f i)| := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ f : Fin k → Fin k, ∏ i : Fin k, |B i (f i)| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ => ?_
        exact Finset.prod_nonneg fun i _ => abs_nonneg _
    _ = ∏ i : Fin k, ∑ j : Fin k, |B i j| :=
        (Fintype.prod_sum (fun i j => |B i j|)).symm

/-- If every row of a `k × k` integer matrix `B` has `L1` norm at most `R`, then
`|B.det| ≤ R ^ k`. -/
lemma abs_det_le_pow_of_rowL1Bound {k R : ℕ} (B : Matrix (Fin k) (Fin k) ℤ)
    (hB : rowL1Bound B R) :
    |B.det| ≤ (R : ℤ) ^ k := by
  calc
    |B.det| ≤ ∏ i : Fin k, ∑ j : Fin k, |B i j| := abs_det_le_prod_row_l1 B
    _ ≤ ∏ _i : Fin k, (R : ℤ) :=
      Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (B i j)))
        (fun i _ => hB i)
    _ = (R : ℤ) ^ k := by simp

/-- Cramer entry bound under a row-`L1` bound: if `B` is a `k × k` integer matrix with row
`L1` norms `≤ R` and `|b i| ≤ Bnd` for all `i`, then `|cramer B b j| ≤ k * Bnd * R ^ (k - 1)`. -/
lemma abs_cramer_le_of_rowL1Bound {k R Bnd : ℕ} (B : Matrix (Fin k) (Fin k) ℤ)
    (b : Fin k → ℤ) (hB : rowL1Bound B R) (hb : ∀ i, |b i| ≤ (Bnd : ℤ)) (j : Fin k) :
    |Matrix.cramer B b j| ≤ (k : ℤ) * (Bnd : ℤ) * (R : ℤ) ^ (k - 1) := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [Matrix.cramer_apply, Matrix.det_succ_column _ j]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hrhs : (↑(n + 1) : ℤ) * (Bnd : ℤ) * (R : ℤ) ^ (n + 1 - 1) =
        ∑ _i : Fin (n + 1), (Bnd : ℤ) * (R : ℤ) ^ n := by
      simp only [Nat.add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
    rw [hrhs]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : (B.updateCol j b).submatrix i.succAbove j.succAbove =
        B.submatrix i.succAbove j.succAbove := by
      ext r c
      simp only [Matrix.submatrix_apply]
      rw [Matrix.updateCol_ne (Fin.succAbove_ne j c)]
    have hrow : rowL1Bound (B.submatrix i.succAbove j.succAbove) R := by
      intro r
      have hsum := Fin.sum_univ_succAbove (fun c => |B (i.succAbove r) c|) j
      have hle := hB (i.succAbove r)
      have hnn : 0 ≤ |B (i.succAbove r) j| := abs_nonneg _
      simp only [Matrix.submatrix_apply]
      linarith
    rw [Matrix.updateCol_self, hsub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul]
    exact mul_le_mul (hb i) (abs_det_le_pow_of_rowL1Bound _ hrow) (abs_nonneg _)
      (Nat.cast_nonneg Bnd)

/-- **Carathéodory Basic Feasible Solution**: If `A *ᵥ x = b` has a non-negative rational
solution, then it has a non-negative rational solution whose active columns are linearly
independent over `ℚ`. -/
lemma exists_basic_solution {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (b : Fin m → ℤ)
    (x₀ : Fin N → ℚ) (hx₀_nonneg : ∀ j, 0 ≤ x₀ j)
    (hx₀_sol : Matrix.mulVec (ratMat A) x₀ = fun i => (b i : ℚ)) :
    ∃ x : Fin N → ℚ,
      (∀ j, 0 ≤ x j) ∧
      Matrix.mulVec (ratMat A) x = (fun i => (b i : ℚ)) ∧
      LinearIndependent ℚ (fun j : vecSupp x => fun i : Fin m => ratMat A i j.1) := by
  classical
  have hS : ∃ k : ℕ, ∃ x : Fin N → ℚ,
      (∀ j, 0 ≤ x j) ∧
      Matrix.mulVec (ratMat A) x = (fun i => (b i : ℚ)) ∧
      (vecSupp x).card = k :=
    ⟨(vecSupp x₀).card, x₀, hx₀_nonneg, hx₀_sol, rfl⟩
  obtain ⟨x, hx_nonneg, hx_sol, hx_card⟩ := Nat.find_spec hS
  refine ⟨x, hx_nonneg, hx_sol, ?_⟩
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc_sum, j₀, hj₀⟩ := hdep
  have hd_exists : ∃ d : vecSupp x → ℚ,
      (∑ j : vecSupp x, d j • (fun i : Fin m => ratMat A i j.1) = 0) ∧
      ∃ j₁ : vecSupp x, 0 < d j₁ := by
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt
    · refine ⟨fun j => -c j, ?_, j₀, neg_pos.mpr hlt⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hc_sum, neg_zero]
    · exact ⟨c, hc_sum, j₀, hgt⟩
  obtain ⟨d, hd_sum, j₁, hj₁⟩ := hd_exists
  let v : Fin N → ℚ := fun j => if hj : j ∈ vecSupp x then d ⟨j, hj⟩ else 0
  have hv_mul : Matrix.mulVec (ratMat A) v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have h1 : ∑ j : Fin N, ratMat A i j * v j = ∑ j ∈ vecSupp x, ratMat A i j * v j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp [v, hj]
    rw [h1, ← Finset.sum_coe_sort (vecSupp x) (fun j => ratMat A i j * v j)]
    have h2 := congr_fun hd_sum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro j _
    simp [v, j.2, mul_comm]
  let P : Finset (Fin N) := Finset.univ.filter (fun j => 0 < v j)
  have hP_nonempty : P.Nonempty := by
    refine ⟨j₁.1, ?_⟩
    simp [P, v, j₁.2, hj₁]
  obtain ⟨j_min, hj_min_P, hj_min_le⟩ :=
    Finset.exists_min_image P (fun j => x j / v j) hP_nonempty
  have hv_min_pos : 0 < v j_min := (Finset.mem_filter.mp hj_min_P).2
  have hj_min_supp : j_min ∈ vecSupp x := by
    by_contra hnot
    have : v j_min = 0 := by simp [v, hnot]
    linarith
  have hx_min_pos : 0 < x j_min := by
    have hne : x j_min ≠ 0 := by simpa [vecSupp] using hj_min_supp
    exact lt_of_le_of_ne (hx_nonneg j_min) (Ne.symm hne)
  let t : ℚ := x j_min / v j_min
  have ht_pos : 0 < t := div_pos hx_min_pos hv_min_pos
  let y : Fin N → ℚ := fun j => x j - t * v j
  have hy_nonneg : ∀ j, 0 ≤ y j := by
    intro j
    by_cases hvj : 0 < v j
    · have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩
      have hle : t ≤ x j / v j := hj_min_le j hjP
      have hmul : t * v j ≤ x j := (le_div_iff₀ hvj).mp hle
      linarith
    · push Not at hvj
      have hmul : t * v j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hvj
      linarith [hx_nonneg j]
  have hy_sol : Matrix.mulVec (ratMat A) y = fun i => (b i : ℚ) := by
    have hy_eq : y = x - t • v := by
      ext j
      simp [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hv_mul, smul_zero, sub_zero, hx_sol]
  have hsub : vecSupp y ⊆ vecSupp x := by
    intro j hj
    by_contra hnot
    have hxj : x j = 0 := by simpa [vecSupp] using hnot
    have hvj : v j = 0 := by simp [v, hnot]
    have hyj : y j = 0 := by simp [y, hxj, hvj]
    exact (by simpa [vecSupp] using hj : y j ≠ 0) hyj
  have hj_min_not_supp : j_min ∉ vecSupp y := by
    simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    simp [y, t, div_mul_cancel₀ _ (ne_of_gt hv_min_pos)]
  have hssub : vecSupp y ⊂ vecSupp x :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hj_min_not_supp (heq ▸ hj_min_supp)⟩
  have hlt : (vecSupp y).card < Nat.find hS := by
    rw [← hx_card]
    exact Finset.card_lt_card hssub
  exact Nat.find_min hS hlt ⟨y, hy_nonneg, hy_sol, rfl⟩

/-- If an `m × k` rational matrix has linearly independent columns, then it admits a `k × k`
nonsingular submatrix. -/
lemma exists_invertible_submatrix_of_linearIndependent {m k : ℕ}
    (M : Matrix (Fin m) (Fin k) ℚ)
    (hM : LinearIndependent ℚ (fun j : Fin k => fun i : Fin m => M i j)) :
    ∃ r : Fin k → Fin m, Function.Injective r ∧
      (Matrix.of fun i j => M (r i) j).det ≠ 0 := by
  let row : Fin m → (Fin k → ℚ) := fun i j => M i j
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range row)
  have : Finite s := (Set.finite_range row).subset hs_sub
  have : Fintype s := Fintype.ofFinite s
  have hcard_le : Fintype.card s ≤ k := by
    have h := hs_li.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using h
  have hcard_ge : k ≤ Fintype.card s := by
    by_contra hlt
    push Not at hlt
    let φ : (Fin k → ℚ) →ₗ[ℚ] (s → ℚ) :=
      { toFun := fun v u => ∑ j : Fin k, u.1 j * v j
        map_add' := fun v w => by ext u; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by ext u; simp [mul_left_comm, Finset.mul_sum] }
    have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker φ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrange : Module.finrank ℚ (LinearMap.range φ) ≤ Fintype.card s := by
        simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range φ)
      rw [Module.finrank_fin_fun] at hrn
      omega
    have hker_ne : LinearMap.ker φ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let ψ : (Fin k → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun u => ∑ j : Fin k, u j * v j
        map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    have hs_le : Submodule.span ℚ s ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]
      intro u hu
      exact congr_fun hv_ker ⟨u, hu⟩
    rw [hs_span] at hs_le
    have hsum_zero : ∑ j : Fin k, v j • (fun i : Fin m => M i j) = 0 := by
      ext i
      have hi : row i ∈ LinearMap.ker ψ := hs_le (Submodule.subset_span ⟨i, rfl⟩)
      simpa [ψ, row, mul_comm] using hi
    have hv_zero := Fintype.linearIndependent_iff.mp hM v hsum_zero
    exact hv_ne (funext hv_zero)
  have hcard : Fintype.card s = k := le_antisymm hcard_le hcard_ge
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let r : Fin k → Fin m := fun i => Classical.choose (hs_sub (e i).2)
  have hr : ∀ i, row (r i) = (e i).1 := fun i => Classical.choose_spec (hs_sub (e i).2)
  have hr_inj : Function.Injective r := by
    intro i₁ i₂ h
    apply e.injective
    apply Subtype.ext
    rw [← hr i₁, ← hr i₂, h]
  refine ⟨r, hr_inj, ?_⟩
  let B : Matrix (Fin k) (Fin k) ℚ := Matrix.of (fun i j => M (r i) j)
  have hB_li : LinearIndependent ℚ (fun i : Fin k => fun j : Fin k => B i j) := by
    have hcomp : (fun i : Fin k => fun j : Fin k => B i j) = ((↑) : s → (Fin k → ℚ)) ∘ e := by
      ext i j
      exact congr_fun (hr i) j
    rw [hcomp]
    exact hs_li.comp e e.injective
  have hBt_inj : Function.Injective B.transpose.mulVecLin := by
    intro c₁ c₂ h
    have h0 : B.transpose.mulVecLin (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    have h1 : ∑ i : Fin k, (c₁ - c₂) i • (fun j : Fin k => B i j) = 0 := by
      ext j
      have hj := congr_fun h0 j
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        sub_mul, Finset.sum_sub_distrib] using hj
    have h2 := Fintype.linearIndependent_iff.mp hB_li (c₁ - c₂) h1
    ext i
    exact sub_eq_zero.mp (h2 i)
  have hBt_surj : Function.Surjective B.transpose.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hBt_inj
  choose g hg using fun j : Fin k => hBt_surj (Pi.single j 1)
  let C : Matrix (Fin k) (Fin k) ℚ := Matrix.of (fun i j => g j i)
  have hmul : B.transpose * C = 1 := by
    ext i j
    have hij := congr_fun (hg j) i
    simpa [C, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul,
      dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm, mul_comm] using hij
  have hdet : B.transpose.det * C.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  rw [Matrix.det_transpose] at hdet
  intro hzero
  rw [hzero, zero_mul] at hdet
  exact zero_ne_one hdet

/-- Every coordinate of a basic feasible solution to `A *ᵥ x = b` is bounded by
`m * Bnd * R ^ (m - 1)` when `A` has row `L1` norms `≤ R` and `|b i| ≤ Bnd`. -/
lemma basic_solution_entry_bound {m N R Bnd : ℕ} (A : Matrix (Fin m) (Fin N) ℤ)
    (b : Fin m → ℤ) (hA : rowL1Bound A R) (hb : ∀ i, |b i| ≤ (Bnd : ℤ))
    (x : Fin N → ℚ) (hx_sol : Matrix.mulVec (ratMat A) x = fun i => (b i : ℚ))
    (hx_indep : LinearIndependent ℚ (fun j : vecSupp x => fun i : Fin m => ratMat A i j.1)) :
    ∀ j : Fin N, |x j| ≤ (m : ℚ) * (Bnd : ℚ) * (R : ℚ) ^ (m - 1) := by
  intro j
  by_cases hj : x j = 0
  · rw [hj, abs_zero]
    positivity
  set S := vecSupp x
  have hj_mem : j ∈ S := by simp [S, vecSupp, hj]
  set k := S.card
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨j, hj_mem⟩
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let c : Fin k → Fin N := fun t => (e t).1
  have hc_inj : Function.Injective c := Subtype.val_injective.comp e.injective
  let M : Matrix (Fin m) (Fin k) ℚ := fun i t => ratMat A i (c t)
  have hM : LinearIndependent ℚ (fun t : Fin k => fun i : Fin m => M i t) :=
    hx_indep.comp e e.injective
  obtain ⟨r, hr_inj, hdet_rat⟩ := exists_invertible_submatrix_of_linearIndependent M hM
  have hk_le : k ≤ m := by
    simpa using Fintype.card_le_of_injective r hr_inj
  let B : Matrix (Fin k) (Fin k) ℤ := fun i t => A (r i) (c t)
  have hB_row : rowL1Bound B R := by
    intro i
    calc ∑ t : Fin k, |B i t|
        = ∑ j' ∈ Finset.univ.image c, |A (r i) j'| := by
          rw [Finset.sum_image (fun a _ b _ h => hc_inj h)]
      _ ≤ ∑ j' : Fin N, |A (r i) j'| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ (R : ℤ) := hA (r i)
  have hdet_cast : ((B.det : ℤ) : ℚ) = (ratMat B).det := by
    simpa [ratMat] using (Int.castRingHom ℚ).map_det B
  have hB_det_ne : B.det ≠ 0 := by
    intro h
    apply hdet_rat
    have hEq : (Matrix.of fun i t => M (r i) t) = ratMat B := rfl
    rw [hEq, ← hdet_cast, h, Int.cast_zero]
  have hB_det_ge : (1 : ℤ) ≤ |B.det| := by
    have : 0 < |B.det| := abs_pos.mpr hB_det_ne
    omega
  have hR_pos : 1 ≤ R := by
    by_contra hR
    have hR0 : R = 0 := by omega
    have hle := abs_det_le_pow_of_rowL1Bound B hB_row
    rw [hR0, Nat.cast_zero, zero_pow (by omega : k ≠ 0)] at hle
    omega
  let b' : Fin k → ℤ := fun i => b (r i)
  let y : Fin k → ℚ := fun t => x (c t)
  have hBy : Matrix.mulVec (ratMat B) y = fun i => (b' i : ℚ) := by
    ext i
    have hi := congrFun hx_sol (r i)
    simp only [Matrix.mulVec, dotProduct] at hi ⊢
    rw [← hi]
    have hsum_supp : ∑ j' : Fin N, ratMat A (r i) j' * x j' =
        ∑ j' ∈ S, ratMat A (r i) j' * x j' := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j' _ hj'
      have hx0 : x j' = 0 := by
        by_contra hne
        exact hj' (by simp [S, vecSupp, hne])
      simp [hx0]
    rw [hsum_supp, ← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hcramer_eq : (ratMat B).det • y = (ratMat B).cramer (fun i => (b' i : ℚ)) := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hBy, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcramer_cast : ∀ t, ((B.cramer b' t : ℤ) : ℚ) =
      (ratMat B).cramer (fun i => (b' i : ℚ)) t := by
    intro t
    simp only [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct, Int.cast_sum,
      Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hadj : ((B.adjugate t i : ℤ) : ℚ) = (ratMat B).adjugate t i := by
      have h := congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate B) t) i
      simpa [ratMat] using h
    rw [hadj]
  let t₀ : Fin k := e.symm ⟨j, hj_mem⟩
  have ht₀ : c t₀ = j := by simp [c, t₀]
  have hmul : (B.det : ℚ) * x j = ((B.cramer b' t₀ : ℤ) : ℚ) := by
    have h := congrFun hcramer_eq t₀
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [← hdet_cast, ← hcramer_cast t₀] at h
    simpa [y, ht₀] using h
  have habs_eq : |(B.det : ℚ)| * |x j| = (|B.cramer b' t₀| : ℚ) := by
    rw [← abs_mul, hmul]
  have hdet_q : (1 : ℚ) ≤ |(B.det : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hB_det_ge
  have hxj_le : |x j| ≤ (|B.cramer b' t₀| : ℚ) := by
    calc |x j| = 1 * |x j| := (one_mul _).symm
      _ ≤ |(B.det : ℚ)| * |x j| := mul_le_mul_of_nonneg_right hdet_q (abs_nonneg _)
      _ = (|B.cramer b' t₀| : ℚ) := habs_eq
  have hcram_le : |B.cramer b' t₀| ≤ (k : ℤ) * (Bnd : ℤ) * (R : ℤ) ^ (k - 1) :=
    abs_cramer_le_of_rowL1Bound B b' hB_row (fun i => hb (r i)) t₀
  have hcram_q : (|B.cramer b' t₀| : ℚ) ≤ (k : ℚ) * (Bnd : ℚ) * (R : ℚ) ^ (k - 1) := by
    exact_mod_cast hcram_le
  have hk_q : (k : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hk_le
  have hpow_q : (R : ℚ) ^ (k - 1) ≤ (R : ℚ) ^ (m - 1) :=
    pow_le_pow_right₀ (by exact_mod_cast hR_pos) (Nat.sub_le_sub_right hk_le 1)
  calc |x j| ≤ (|B.cramer b' t₀| : ℚ) := hxj_le
    _ ≤ (k : ℚ) * (Bnd : ℚ) * (R : ℚ) ^ (k - 1) := hcram_q
    _ ≤ (m : ℚ) * (Bnd : ℚ) * (R : ℚ) ^ (m - 1) := by gcongr

/-! ## Section 5: Orthant Kernel Cone Decomposition and Bounded Integer Solutions -/

/-- A rational vector `z` lies in the orthant kernel cone of `A` with sign pattern `s` if
`A *ᵥ z = 0` and `s j * z j ≥ 0` for all coordinates `j`. -/
def InOrthantCone {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (s : Fin N → ℤ)
    (z : Fin N → ℚ) : Prop :=
  Matrix.mulVec (ratMat A) z = 0 ∧ ∀ j : Fin N, 0 ≤ (s j : ℚ) * z j

end PaperLib.Combinatorics.StructuralDecomposition.StringGraph.NormalCurves
