module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary Cohomology Eisenstein Filtration and Klingen Congruence Residues on GSp(4)

For a Siegel modular threefold attached to $\mathrm{GSp}_4$ and an algebraic coefficient module
$V_{a, b}$ of dominant highest weight $(a, b; c)$ with $a \ge b \ge 0$, the cohomology of the
toroidal boundary $\partial \mathcal{A}_{2, K}^{\mathrm{tor}}$ is governed by the nerve spectral
sequence of boundary divisors (Faltings and Chai, *Degeneration of Abelian Varieties*, Springer,
1990, Chapter VI, Section 5) and Kostant's theorem on parabolic unipotent radicals (Weissauer,
*Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*, Lecture Notes
in Math., vol. 1980, Springer, 2009, Chapter 2, Theorem 2.1).
-/

@[expose] public section

namespace NumberTheory.ShimuraVarieties.BoundaryEisenGsp4

open Polynomial

/-! ### 1. Dominant GSp(4) Weights, B₂ Weyl Reflections, and Kostant Representatives -/

/-- Algebraic highest-weight parameters `(a, b; central)` (Algebraic Highest Weight Triple). -/
structure GspWeight where
  /-- First `Sp₄` torus highest-weight coordinate `a`. -/
  a : ℕ
  /-- Second `Sp₄` torus highest-weight coordinate `b`. -/
  b : ℕ
  /-- Similitude central character weight `c`. -/
  central : ℤ

/-- Extensionality for `GSp₄` weight triples (Extensionality of Weight Triples). -/
theorem gspWeight_ext {w₁ w₂ : GspWeight} (ha : w₁.a = w₂.a) (hb : w₁.b = w₂.b)
    (hc : w₁.central = w₂.central) : w₁ = w₂ := by
  cases w₁
  cases w₂
  congr

/-- Default `(0, 0; 0)` instance on `GspWeight` (Inhabited Structure on Weight Triples). -/
scoped instance instInhabitedWeight : Inhabited GspWeight := ⟨{ a := 0, b := 0, central := 0 }⟩

/-- Dominance predicate `b ≤ a` for a `GSp₄` weight (Dominant Weight Condition). -/
def IsDominant (w : GspWeight) : Prop := w.b ≤ w.a

/-- Strict regularity `1 ≤ b ∧ b < a` avoiding Levi walls (Regular Weight Condition). -/
def IsRegWeight (w : GspWeight) : Prop := 1 ≤ w.b ∧ w.b < w.a

/-- Central character parity `Even (a + b - c)` across `-I₄` (Central Parity Compatibility). -/
def IsParityCompat (w : GspWeight) : Prop := Even ((w.a : ℤ) + (w.b : ℤ) - w.central)

/-- Every strictly regular weight is dominant with `2 ≤ a` (Dominance of Regular Weights). -/
theorem isDominant_of_reg {w : GspWeight} (hreg : IsRegWeight w) :
    IsDominant w ∧ 2 ≤ w.a := by
  unfold IsRegWeight at hreg
  exact ⟨Nat.le_of_lt hreg.2, by omega⟩

/-- Standard `Sp₄` character-lattice vector `![a, b] : Fin 2 → ℤ` (Torus Character Vector). -/
def torusVec (w : GspWeight) : Fin 2 → ℤ := ![(w.a : ℤ), (w.b : ℤ)]

/-- Coordinate evaluations of `torusVec` (Coordinates of Torus Character Vector). -/
@[scoped simp]
theorem torusVec_coords (w : GspWeight) : torusVec w 0 = (w.a : ℤ) ∧ torusVec w 1 = (w.b : ℤ) :=
  ⟨rfl, rfl⟩

/-- Half-sum `ρ = (2, 1)` of the four positive roots of `Sp₄` (Half-Sum of Positive Roots). -/
def halfSumPos : Fin 2 → ℤ := ![2, 1]

/-- Coordinate values of `ρ = (2, 1)` (Coordinates of the Weyl Vector). -/
@[scoped simp]
theorem halfSumPos_coords : halfSumPos 0 = 2 ∧ halfSumPos 1 = 1 := ⟨rfl, rfl⟩

private theorem mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private theorem vec2_z {u v : Fin 2 → ℤ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext j
  fin_cases j
  · exact h0
  · exact h1

private theorem vec2_z_mk {a₀ a₁ b₀ b₁ : ℤ} (h0 : a₀ = b₀) (h1 : a₁ = b₁) :
    ![a₀, a₁] = ![b₀, b₁] := by rw [h0, h1]

/-- Simple Weyl reflection `s₁` across `α₁ = e₁ - e₂` (Short-Root Weyl Reflection). -/
def reflShort : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]

/-- Simple Weyl reflection `s₂` across `α₂ = 2e₂` (Long-Root Weyl Reflection). -/
def reflLong : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]

/-- Involution laws for `s₁, s₂` (Simple Reflection Involutions and Determinants). -/
theorem simple_refl_inv_and_det :
    (reflShort * reflShort = 1 ∧ reflShort.det = -1) ∧
      (reflLong * reflLong = 1 ∧ reflLong.det = -1) :=
  ⟨⟨mat2_ext (by decide) (by decide) (by decide) (by decide), by decide⟩,
    ⟨mat2_ext (by decide) (by decide) (by decide) (by decide), by decide⟩⟩

/-- Dihedral relations `(s₁ s₂)² = -I₂, (s₁ s₂)⁴ = I₂` (Dihedral Coxeter Relation of Type B2). -/
theorem coxeter_rel_b2 :
    (reflShort * reflLong) ^ 2 = -1 ∧ (reflShort * reflLong) ^ 4 = 1 :=
  ⟨mat2_ext (by decide) (by decide) (by decide) (by decide),
    mat2_ext (by decide) (by decide) (by decide) (by decide)⟩

/-- Minimal Kostant coset representatives `W^{P₁}` (Klingen Kostant Representatives). -/
def kostantKlingen (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => reflShort
  | ⟨2, _⟩ => reflShort * reflLong
  | ⟨3, _⟩ => reflShort * reflLong * reflShort

/-- Minimal Kostant coset representatives `W^{P₂}` (Siegel Kostant Representatives). -/
def kostantSiegel (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => reflLong
  | ⟨2, _⟩ => reflLong * reflShort
  | ⟨3, _⟩ => reflLong * reflShort * reflLong

/-- Matrices of length-`2, 3` elements (Explicit Matrices of Higher Kostant Representatives). -/
theorem kostant_higher_matrices :
    kostantKlingen 2 = Matrix.of ![![0, -1], ![1, 0]] ∧
      kostantKlingen 3 = Matrix.of ![![-1, 0], ![0, 1]] ∧
      kostantSiegel 2 = Matrix.of ![![0, 1], ![-1, 0]] ∧
      kostantSiegel 3 = Matrix.of ![![0, -1], ![-1, 0]] :=
  ⟨mat2_ext (by decide) (by decide) (by decide) (by decide),
    mat2_ext (by decide) (by decide) (by decide) (by decide),
    mat2_ext (by decide) (by decide) (by decide) (by decide),
    mat2_ext (by decide) (by decide) (by decide) (by decide)⟩

/-- Alternating signs `det(w_ℓ) = (-1)^ℓ` (Determinant Signs of Kostant Representatives). -/
theorem kostant_det_sign (i : Fin 4) :
    (kostantKlingen i).det = (-1 : ℤ) ^ (i : ℕ) ∧
      (kostantSiegel i).det = (-1 : ℤ) ^ (i : ℕ) := by
  have hd := simple_refl_inv_and_det
  fin_cases i
  · exact ⟨by simp [kostantKlingen], by simp [kostantSiegel]⟩
  · exact ⟨by simp [kostantKlingen, hd.1.2], by simp [kostantSiegel, hd.2.2]⟩
  · exact ⟨by simp [kostantKlingen, hd.1.2, hd.2.2], by simp [kostantSiegel, hd.1.2, hd.2.2]⟩
  · exact ⟨by simp [kostantKlingen, hd.1.2, hd.2.2], by simp [kostantSiegel, hd.1.2, hd.2.2]⟩

/-- Kostant's shifted Weyl action `w ⋆ λ = w(λ + ρ) - ρ` (Shifted Weyl Action). -/
def shiftedAct (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  M.mulVec (v + halfSumPos) - halfSumPos

/-- Identity matrix acts trivially under `shiftedAct` (Identity Law for Shifted Action). -/
@[scoped simp]
theorem shiftedAct_one (v : Fin 2 → ℤ) : shiftedAct 1 v = v := by
  unfold shiftedAct
  rw [Matrix.one_mulVec, add_sub_cancel_right]

/-- Composition law `(M * N) ⋆ v = M ⋆ (N ⋆ v)` (Composition Law for Shifted Action). -/
theorem shiftedAct_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    shiftedAct (M * N) v = shiftedAct M (shiftedAct N v) := by
  unfold shiftedAct
  rw [sub_add_cancel, Matrix.mulVec_mulVec]

private theorem shiftedAct_mat2_eq (m00 m01 m10 m11 : ℤ) (w : GspWeight) :
    shiftedAct (Matrix.of ![![m00, m01], ![m10, m11]]) (torusVec w) =
      ![m00 * ((w.a : ℤ) + 2) + m01 * ((w.b : ℤ) + 1) - 2,
        m10 * ((w.a : ℤ) + 2) + m11 * ((w.b : ℤ) + 1) - 1] := by
  refine vec2_z ?_ ?_
  · dsimp [shiftedAct, Matrix.mulVec, dotProduct, torusVec, halfSumPos]
    rw [Fin.sum_univ_two]
    rfl
  · dsimp [shiftedAct, Matrix.mulVec, dotProduct, torusVec, halfSumPos]
    rw [Fin.sum_univ_two]
    rfl

/-- Formulas for `w ⋆ (a, b)` across `W^{P₁}` (Shifted Weights for Klingen Representatives). -/
theorem shiftedAct_kostantKlingen_all (w : GspWeight) :
    shiftedAct (kostantKlingen 0) (torusVec w) = ![(w.a : ℤ), (w.b : ℤ)] ∧
      shiftedAct (kostantKlingen 1) (torusVec w) = ![(w.b : ℤ) - 1, (w.a : ℤ) + 1] ∧
      shiftedAct (kostantKlingen 2) (torusVec w) = ![-(w.b : ℤ) - 3, (w.a : ℤ) + 1] ∧
      shiftedAct (kostantKlingen 3) (torusVec w) = ![-(w.a : ℤ) - 4, (w.b : ℤ)] := by
  have hm := kostant_higher_matrices
  refine ⟨shiftedAct_one (torusVec w), ?_, ?_, ?_⟩
  · change shiftedAct reflShort (torusVec w) = _
    rw [reflShort, shiftedAct_mat2_eq]
    exact vec2_z_mk (by ring) (by ring)
  · rw [hm.1, shiftedAct_mat2_eq]
    exact vec2_z_mk (by ring) (by ring)
  · rw [hm.2.1, shiftedAct_mat2_eq]
    exact vec2_z_mk (by ring) (by ring)

/-- Formulas for `w ⋆ (a, b)` across `W^{P₂}` (Shifted Weights for Siegel Representatives). -/
theorem shiftedAct_kostantSiegel_all (w : GspWeight) :
    shiftedAct (kostantSiegel 0) (torusVec w) = ![(w.a : ℤ), (w.b : ℤ)] ∧
      shiftedAct (kostantSiegel 1) (torusVec w) = ![(w.a : ℤ), -(w.b : ℤ) - 2] ∧
      shiftedAct (kostantSiegel 2) (torusVec w) = ![(w.b : ℤ) - 1, -(w.a : ℤ) - 3] ∧
      shiftedAct (kostantSiegel 3) (torusVec w) = ![-(w.b : ℤ) - 3, -(w.a : ℤ) - 3] := by
  have hm := kostant_higher_matrices
  refine ⟨shiftedAct_one (torusVec w), ?_, ?_, ?_⟩
  · change shiftedAct reflLong (torusVec w) = _
    rw [reflLong, shiftedAct_mat2_eq]
    exact vec2_z_mk (by ring) (by ring)
  · rw [hm.2.2.1, shiftedAct_mat2_eq]
    exact vec2_z_mk (by ring) (by ring)
  · rw [hm.2.2.2, shiftedAct_mat2_eq]
    exact vec2_z_mk (by ring) (by ring)

/-- Levi chamber bounds on `W^{P₁}, W^{P₂}` (Levi Dominance of Kostant Representatives). -/
theorem kostant_levi_dominance {w : GspWeight} (hdom : IsDominant w) (i : Fin 4) :
    0 < ((kostantKlingen i).mulVec (torusVec w + halfSumPos)) 1 ∧
      ((kostantSiegel i).mulVec (torusVec w + halfSumPos)) 1 <
        ((kostantSiegel i).mulVec (torusVec w + halfSumPos)) 0 := by
  unfold IsDominant at hdom
  have hk := shiftedAct_kostantKlingen_all w
  have hs := shiftedAct_kostantSiegel_all w
  have hK (j : Fin 4) : (kostantKlingen j).mulVec (torusVec w + halfSumPos) =
      shiftedAct (kostantKlingen j) (torusVec w) + halfSumPos := (sub_add_cancel _ _).symm
  have hS (j : Fin 4) : (kostantSiegel j).mulVec (torusVec w + halfSumPos) =
      shiftedAct (kostantSiegel j) (torusVec w) + halfSumPos := (sub_add_cancel _ _).symm
  fin_cases i
  · change 0 < ((kostantKlingen 0).mulVec (torusVec w + halfSumPos)) 1 ∧
      ((kostantSiegel 0).mulVec (torusVec w + halfSumPos)) 1 <
        ((kostantSiegel 0).mulVec (torusVec w + halfSumPos)) 0
    rw [hK 0, hS 0, hk.1, hs.1]
    dsimp [halfSumPos]
    exact ⟨by omega, by omega⟩
  · change 0 < ((kostantKlingen 1).mulVec (torusVec w + halfSumPos)) 1 ∧
      ((kostantSiegel 1).mulVec (torusVec w + halfSumPos)) 1 <
        ((kostantSiegel 1).mulVec (torusVec w + halfSumPos)) 0
    rw [hK 1, hS 1, hk.2.1, hs.2.1]
    dsimp [halfSumPos]
    exact ⟨by omega, by omega⟩
  · change 0 < ((kostantKlingen 2).mulVec (torusVec w + halfSumPos)) 1 ∧
      ((kostantSiegel 2).mulVec (torusVec w + halfSumPos)) 1 <
        ((kostantSiegel 2).mulVec (torusVec w + halfSumPos)) 0
    rw [hK 2, hS 2, hk.2.2.1, hs.2.2.1]
    dsimp [halfSumPos]
    exact ⟨by omega, by omega⟩
  · change 0 < ((kostantKlingen 3).mulVec (torusVec w + halfSumPos)) 1 ∧
      ((kostantSiegel 3).mulVec (torusVec w + halfSumPos)) 1 <
        ((kostantSiegel 3).mulVec (torusVec w + halfSumPos)) 0
    rw [hK 3, hS 3, hk.2.2.2, hs.2.2.2]
    dsimp [halfSumPos]
    exact ⟨by omega, by omega⟩

/-- Harder–Weissauer Klingen weight `a + 3` (Klingen Boundary Modular Weight). -/
def klingenWeight (w : GspWeight) : ℕ := w.a + 3

/-- Harder–Weissauer Siegel weight `b + 2` (Siegel Boundary Modular Weight). -/
def siegelWeight (w : GspWeight) : ℕ := w.b + 2

/-- Higher-degree Siegel Levi modular weight `a + b + 4` (Higher Siegel Levi Weight). -/
def siegelHighWt (w : GspWeight) : ℕ := w.a + w.b + 4

/-- Kostant derivation of `a + 3` and shift `b` (Kostant Derivation of Klingen Weight). -/
theorem klingenWeight_from_kostant (w : GspWeight) :
    shiftedAct (kostantKlingen 1) (torusVec w) 1 + 2 = (klingenWeight w : ℤ) ∧
      shiftedAct (kostantKlingen 1) (torusVec w) 0 + 1 = (w.b : ℤ) ∧
      shiftedAct (kostantKlingen 2) (torusVec w) 1 + 2 = (klingenWeight w : ℤ) := by
  have h := shiftedAct_kostantKlingen_all w
  rw [h.2.1, h.2.2.1]
  unfold klingenWeight
  dsimp
  exact ⟨by omega, by omega, by omega⟩

/-- Kostant derivation of `b + 2, a + b + 4` (Kostant Derivation of Siegel Weights). -/
theorem siegelWeight_from_kostant (w : GspWeight) :
    -shiftedAct (kostantSiegel 1) (torusVec w) 1 = (siegelWeight w : ℤ) ∧
      shiftedAct (kostantKlingen 0) (torusVec w) 1 + 2 = (siegelWeight w : ℤ) ∧
      shiftedAct (kostantSiegel 1) (torusVec w) 0 -
          shiftedAct (kostantSiegel 1) (torusVec w) 1 + 2 = (siegelHighWt w : ℤ) ∧
      shiftedAct (kostantSiegel 2) (torusVec w) 0 -
          shiftedAct (kostantSiegel 2) (torusVec w) 1 + 2 = (siegelHighWt w : ℤ) := by
  have hs := shiftedAct_kostantSiegel_all w
  have hk := shiftedAct_kostantKlingen_all w
  rw [hs.2.1, hs.2.2.1, hk.1]
  unfold siegelWeight siegelHighWt
  dsimp
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Separation `k_Si < k_Kl < siegelHighWt` (Separation of Boundary Modular Weights). -/
theorem boundary_weight_separation {w : GspWeight} (hdom : IsDominant w) :
    3 ≤ klingenWeight w ∧ 2 ≤ siegelWeight w ∧
      siegelWeight w < klingenWeight w ∧ klingenWeight w < siegelHighWt w := by
  unfold IsDominant at hdom
  unfold klingenWeight siegelWeight siegelHighWt
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Regular bounds `3 ≤ k_Si, 5 ≤ k_Kl` (Regular Weight Modular Separation). -/
theorem boundary_weight_regular {w : GspWeight} (hreg : IsRegWeight w) :
    3 ≤ siegelWeight w ∧ 5 ≤ klingenWeight w ∧ siegelWeight w + 2 ≤ klingenWeight w := by
  unfold IsRegWeight at hreg
  unfold siegelWeight klingenWeight
  exact ⟨by omega, by omega, by omega⟩

/-- Four positive coroots `e₁ - e₂`, `e₂`, `e₁`, `e₁ + e₂` of `Sp₄` (Positive Coroots of Sp4). -/
def posCoroot (i : Fin 4) : Fin 2 → ℤ :=
  match i with
  | ⟨0, _⟩ => ![1, -1]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![1, 0]
  | ⟨3, _⟩ => ![1, 1]

/-- Weyl denominator `6` and coroot positivity (Positive Coroot Weyl Denominator). -/
theorem posCoroot_weyl_denom {w : GspWeight} (hdom : IsDominant w) :
    (∏ i : Fin 4, dotProduct halfSumPos (posCoroot i)) = 6 ∧
      ∀ i : Fin 4, 0 < dotProduct (torusVec w + halfSumPos) (posCoroot i) := by
  unfold IsDominant at hdom
  have hdot (u v : Fin 2 → ℤ) : dotProduct u v = (u 0) * (v 0) + (u 1) * (v 1) := Fin.sum_univ_two _
  refine ⟨?_, fun i => ?_⟩
  · rw [Fin.prod_univ_four, hdot, hdot, hdot, hdot]
    decide
  · rw [hdot]
    fin_cases i
    · dsimp [posCoroot, torusVec, halfSumPos]
      omega
    · dsimp [posCoroot, torusVec, halfSumPos]
      omega
    · dsimp [posCoroot, torusVec, halfSumPos]
      omega
    · dsimp [posCoroot, torusVec, halfSumPos]
      omega

/-- Weyl dimension polynomial over `[CharZero K]` (Virtual Weyl Dimension Polynomial). -/
def weylDimVal (K : Type*) [Field K] (w : GspWeight) : K :=
  (((w.a : K) - (w.b : K) + 1) * ((w.b : K) + 1) * ((w.a : K) + 2) *
    ((w.a : K) + (w.b : K) + 3)) / 6

/-- Coroot product ratio over `[CharZero K]` (Weyl Coroot Ratio Formula). -/
theorem weylDimVal_eq_coroot_ratio (K : Type*) [Field K] [CharZero K] (w : GspWeight) :
    weylDimVal K w =
      ((∏ i : Fin 4, dotProduct (torusVec w + halfSumPos) (posCoroot i) : ℤ) : K) /
        ((∏ i : Fin 4, dotProduct halfSumPos (posCoroot i) : ℤ) : K) := by
  have hdot (u v : Fin 2 → ℤ) : dotProduct u v = (u 0) * (v 0) + (u 1) * (v 1) := Fin.sum_univ_two _
  have hden : (∏ i : Fin 4, dotProduct halfSumPos (posCoroot i)) = 6 := by
    rw [Fin.prod_univ_four, hdot, hdot, hdot, hdot]
    decide
  have hnum : (∏ i : Fin 4, dotProduct (torusVec w + halfSumPos) (posCoroot i)) =
      ((w.a : ℤ) - (w.b : ℤ) + 1) * ((w.b : ℤ) + 1) * ((w.a : ℤ) + 2) *
        ((w.a : ℤ) + (w.b : ℤ) + 3) := by
    rw [Fin.prod_univ_four, hdot, hdot, hdot, hdot]
    dsimp [posCoroot, torusVec, halfSumPos]
    ring
  have hsix : (6 : K) ≠ 0 := by norm_num
  rw [hden, hnum]
  unfold weylDimVal
  push_cast
  rw [div_eq_div_iff hsix hsix]

/-- Natural Weyl dimension formula for `b ≤ a` (Guarded Natural Weyl Dimension Identity). -/
theorem weylDimVal_of_le (K : Type*) [Field K] [CharZero K] (a b : ℕ) (c : ℤ) (hba : b ≤ a) :
    6 * weylDimVal K { a := a, b := b, central := c } =
      (((a - b + 1) * (b + 1) * (a + 2) * (a + b + 3) : ℕ) : K) := by
  have hsix : (6 : K) ≠ 0 := by norm_num
  unfold weylDimVal
  dsimp
  rw [mul_div_cancel₀ _ hsix]
  push_cast [hba]
  ring

/-- Bound `1 ≤ weylDimVal K w` for dominant `w` (Positivity of Dominant Weyl Dimension). -/
theorem weylDimVal_ge_one (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {w : GspWeight} (hdom : IsDominant w) :
    1 ≤ weylDimVal K w ∧ 0 < weylDimVal K w := by
  unfold IsDominant at hdom
  have hab : (w.b : K) ≤ (w.a : K) := Nat.cast_le.mpr hdom
  have hb0 : (0 : K) ≤ (w.b : K) := Nat.cast_nonneg w.b
  have h12 : (1 : K) ≤ ((w.a : K) - (w.b : K) + 1) * ((w.b : K) + 1) := by nlinarith
  have h123 : (2 : K) ≤ ((w.a : K) - (w.b : K) + 1) * ((w.b : K) + 1) * ((w.a : K) + 2) := by
    nlinarith
  have hprod : (6 : K) ≤ ((w.a : K) - (w.b : K) + 1) * ((w.b : K) + 1) * ((w.a : K) + 2) *
      ((w.a : K) + (w.b : K) + 3) := by nlinarith
  have hge : 1 ≤ weylDimVal K w := by
    unfold weylDimVal
    linarith
  exact ⟨hge, by linarith⟩

/-! ### 2. Boundary Cohomology Eisenstein Filtration on H³(∂A₂^tor, V_{a,b}) -/

section BoundaryFiltration

/-- Five-term `K`-linear nerve spectral sequence fragment assembling `B3 = H³(∂A₂^tor, V_{a,b})`
between the Siegel stratum `S3` and Klingen stratum `K3` (Boundary Nerve Filtration Complex). -/
structure BoundaryFilSeq (K S2 S3 B3 K3 S4 : Type*) [Field K]
    [AddCommGroup S2] [Module K S2] [AddCommGroup S3] [Module K S3]
    [AddCommGroup B3] [Module K B3] [AddCommGroup K3] [Module K K3]
    [AddCommGroup S4] [Module K S4] where
  /-- Underlying `GSp₄` algebraic coefficient weight `(a, b; c)`. -/
  weight : GspWeight
  /-- Incoming nerve differential `d₁^{2} : S2 →ₗ[K] S3` into the Siegel stratum. -/
  nervePre : S2 →ₗ[K] S3
  /-- Filtration inclusion/pushforward `ι_Si : S3 →ₗ[K] B3` into `H³(∂)`. -/
  siegelIn : S3 →ₗ[K] B3
  /-- Projection `π_Kl : B3 →ₗ[K] K3` onto the Klingen semi-abelian boundary stratum. -/
  klingenProj : B3 →ₗ[K] K3
  /-- Outgoing nerve coboundary `∂_nerve : K3 →ₗ[K] S4` from the Klingen stratum. -/
  nervePost : K3 →ₗ[K] S4

variable {K S2 S3 B3 K3 S4 : Type*} [Field K]
  [AddCommGroup S2] [Module K S2] [AddCommGroup S3] [Module K S3]
  [AddCommGroup B3] [Module K B3] [AddCommGroup K3] [Module K K3]
  [AddCommGroup S4] [Module K S4]

/-- Extensionality for `BoundaryFilSeq` complexes (Extensionality of Boundary Complexes). -/
theorem boundaryFilSeq_ext {F₁ F₂ : BoundaryFilSeq K S2 S3 B3 K3 S4}
    (hw : F₁.weight = F₂.weight) (hpre : F₁.nervePre = F₂.nervePre)
    (hsi : F₁.siegelIn = F₂.siegelIn) (hkl : F₁.klingenProj = F₂.klingenProj)
    (hpost : F₁.nervePost = F₂.nervePost) : F₁ = F₂ := by
  cases F₁
  cases F₂
  congr

/-- Exactness of a 5-term filtration sequence at `S3, B3, K3` (Exactness of Boundary Filtration). -/
def IsExactBoundary (F : BoundaryFilSeq K S2 S3 B3 K3 S4) : Prop :=
  LinearMap.range F.nervePre = LinearMap.ker F.siegelIn ∧
    LinearMap.range F.siegelIn = LinearMap.ker F.klingenProj ∧
    LinearMap.range F.klingenProj = LinearMap.ker F.nervePost

/-- First Eisenstein filtration step `F¹ H³(∂) = im(ι_Si) ≤ B3` (Siegel Filtration Submodule). -/
def siegelStep (F : BoundaryFilSeq K S2 S3 B3 K3 S4) : Submodule K B3 := LinearMap.range F.siegelIn

/-- Klingen boundary cocycle submodule `ker(∂_nerve) ≤ K3` (Klingen Cocycle Submodule). -/
def klingenStep (F : BoundaryFilSeq K S2 S3 B3 K3 S4) : Submodule K K3 := LinearMap.ker F.nervePost

/-- Vanishing of composites in an exact complex (Differential Relations of Boundary Filtration). -/
theorem exactBoundary_compositions {F : BoundaryFilSeq K S2 S3 B3 K3 S4}
    (hex : IsExactBoundary F) :
    F.siegelIn.comp F.nervePre = 0 ∧
      F.klingenProj.comp F.siegelIn = 0 ∧
      F.nervePost.comp F.klingenProj = 0 ∧
      siegelStep F = LinearMap.ker F.klingenProj := by
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, hex.2.1⟩
  · have hx : F.nervePre x ∈ LinearMap.ker F.siegelIn :=
      hex.1 ▸ LinearMap.mem_range_self F.nervePre x
    exact hx
  · have hx : F.siegelIn x ∈ LinearMap.ker F.klingenProj :=
      hex.2.1 ▸ LinearMap.mem_range_self F.siegelIn x
    exact hx
  · have hx : F.klingenProj x ∈ LinearMap.ker F.nervePost :=
      hex.2.2 ▸ LinearMap.mem_range_self F.klingenProj x
    exact hx

/-- Isomorphism `(S3 ⧸ im(nervePre)) ≃ₗ[K] siegelStep F` (Siegel Graded Piece Isomorphism). -/
noncomputable def siegelGradedIso (F : BoundaryFilSeq K S2 S3 B3 K3 S4)
    (hex : IsExactBoundary F) : (S3 ⧸ LinearMap.range F.nervePre) ≃ₗ[K] siegelStep F :=
  (Submodule.quotEquivOfEq (LinearMap.range F.nervePre) (LinearMap.ker F.siegelIn) hex.1).trans
    F.siegelIn.quotKerEquivRange

/-- Evaluation of `siegelGradedIso` on a coset (Evaluation of Siegel Graded Isomorphism). -/
@[scoped simp]
theorem siegelGradedIso_apply_mk (F : BoundaryFilSeq K S2 S3 B3 K3 S4)
    (hex : IsExactBoundary F) (s : S3) :
    (siegelGradedIso F hex (Submodule.Quotient.mk s) : B3) = F.siegelIn s := rfl

/-- Isomorphism `(B3 ⧸ siegelStep F) ≃ₗ[K] klingenStep F` (Klingen Graded Piece Isomorphism). -/
noncomputable def klingenGradedIso (F : BoundaryFilSeq K S2 S3 B3 K3 S4)
    (hex : IsExactBoundary F) : (B3 ⧸ siegelStep F) ≃ₗ[K] klingenStep F :=
  ((Submodule.quotEquivOfEq (siegelStep F) (LinearMap.ker F.klingenProj) hex.2.1).trans
    F.klingenProj.quotKerEquivRange).trans
      (LinearEquiv.ofEq (LinearMap.range F.klingenProj) (klingenStep F) hex.2.2)

/-- Evaluation of `klingenGradedIso` on a coset (Evaluation of Klingen Graded Isomorphism). -/
@[scoped simp]
theorem klingenGradedIso_apply_mk (F : BoundaryFilSeq K S2 S3 B3 K3 S4)
    (hex : IsExactBoundary F) (b : B3) :
    (klingenGradedIso F hex (Submodule.Quotient.mk b) : K3) = F.klingenProj b := rfl

/-- Filtration and 5-term nerve dimension balance (Dimension Balance of Boundary Filtration). -/
theorem finrank_boundary_filtration
    [FiniteDimensional K S3] [FiniteDimensional K B3] [FiniteDimensional K K3]
    {F : BoundaryFilSeq K S2 S3 B3 K3 S4} (hex : IsExactBoundary F) :
    Module.finrank K B3 = Module.finrank K (klingenStep F) + Module.finrank K (siegelStep F) ∧
      Module.finrank K B3 + Module.finrank K (LinearMap.range F.nervePre) +
          Module.finrank K (LinearMap.range F.nervePost) =
        Module.finrank K S3 + Module.finrank K K3 := by
  have hq := LinearEquiv.finrank_eq (klingenGradedIso F hex)
  have hb3 := Submodule.finrank_quotient_add_finrank (siegelStep F)
  have hs3 := LinearMap.finrank_range_add_finrank_ker F.siegelIn
  have hk3 := LinearMap.finrank_range_add_finrank_ker F.nervePost
  have hpre : Module.finrank K (LinearMap.range F.nervePre) =
      Module.finrank K (LinearMap.ker F.siegelIn) := by rw [hex.1]
  unfold siegelStep at hq hb3 ⊢
  unfold klingenStep at hq ⊢
  exact ⟨by omega, by omega⟩

/-- Degeneration when `nervePre = 0, nervePost = 0` (Regular Weight Boundary Dimension
Additivity). -/
theorem boundary_short_exact_finrank
    [FiniteDimensional K S3] [FiniteDimensional K B3] [FiniteDimensional K K3]
    {F : BoundaryFilSeq K S2 S3 B3 K3 S4} (hex : IsExactBoundary F)
    (hpre : F.nervePre = 0) (hpost : F.nervePost = 0) :
    Function.Injective F.siegelIn ∧
      Function.Surjective F.klingenProj ∧
      Module.finrank K B3 = Module.finrank K K3 + Module.finrank K S3 := by
  have hinj : Function.Injective F.siegelIn :=
    LinearMap.ker_eq_bot.mp (by rw [← hex.1, hpre, LinearMap.range_zero])
  have hsurj : Function.Surjective F.klingenProj :=
    LinearMap.range_eq_top.mp (by rw [hex.2.2, hpost, LinearMap.ker_zero])
  have hbal := (finrank_boundary_filtration hex).2
  have hpre0 : Module.finrank K (LinearMap.range F.nervePre) = 0 := by
    rw [hpre, LinearMap.range_zero, finrank_bot]
  have hpost0 : Module.finrank K (LinearMap.range F.nervePost) = 0 := by
    rw [hpost, LinearMap.range_zero, finrank_bot]
  exact ⟨hinj, hsurj, by omega⟩

/-- Producing `IsExactBoundary F` (Short Exactness Criterion for Boundary Filtration). -/
theorem isExactBoundary_of_shortExact {F : BoundaryFilSeq K S2 S3 B3 K3 S4}
    (hpre : F.nervePre = 0) (hpost : F.nervePost = 0)
    (hinj : Function.Injective F.siegelIn) (hsurj : Function.Surjective F.klingenProj)
    (hmid : LinearMap.range F.siegelIn = LinearMap.ker F.klingenProj) :
    IsExactBoundary F := by
  refine ⟨?_, hmid, ?_⟩
  · rw [hpre, LinearMap.range_zero, LinearMap.ker_eq_bot.mpr hinj]
  · rw [hpost, LinearMap.ker_zero, LinearMap.range_eq_top.mpr hsurj]

end BoundaryFiltration

/-! ### 3. Excision Exact Sequence, Interior Cohomology H³_!, and Poincaré Duality -/

section ExcisionDuality

/-- Four-term excision complex equipped with `cupPair` (Excision Cohomology Sequence). -/
structure ExcisionSeq (K B2 Hc H3 B3 : Type*) [Field K]
    [AddCommGroup B2] [Module K B2] [AddCommGroup Hc] [Module K Hc]
    [AddCommGroup H3] [Module K H3] [AddCommGroup B3] [Module K B3] where
  /-- Connecting boundary coboundary `δ : H²(∂) →ₗ[K] H³_c`. -/
  coboundary : B2 →ₗ[K] Hc
  /-- Forget-supports map `j_! : H³_c →ₗ[K] H³`. -/
  compactMap : Hc →ₗ[K] H3
  /-- Boundary restriction map `r_∂ : H³ →ₗ[K] H³(∂)`. -/
  resMap : H3 →ₗ[K] B3
  /-- Poincaré cup-product pairing `⟨·, ·⟩ : H³_c →ₗ[K] H³ →ₗ[K] K`. -/
  cupPair : Hc →ₗ[K] H3 →ₗ[K] K

variable {K B2 Hc H3 B3 : Type*} [Field K]
  [AddCommGroup B2] [Module K B2] [AddCommGroup Hc] [Module K Hc]
  [AddCommGroup H3] [Module K H3] [AddCommGroup B3] [Module K B3]

/-- Extensionality for `ExcisionSeq` excision structures (Extensionality of Excision Sequences). -/
theorem excisionSeq_ext {E₁ E₂ : ExcisionSeq K B2 Hc H3 B3}
    (hcob : E₁.coboundary = E₂.coboundary) (hcmp : E₁.compactMap = E₂.compactMap)
    (hres : E₁.resMap = E₂.resMap) (hcup : E₁.cupPair = E₂.cupPair) : E₁ = E₂ := by
  cases E₁
  cases E₂
  congr

/-- Exactness of the excision sequence at `H³_c` and `H³` (Exactness of Excision Sequence). -/
def IsExactExcision (E : ExcisionSeq K B2 Hc H3 B3) : Prop :=
  LinearMap.range E.coboundary = LinearMap.ker E.compactMap ∧
    LinearMap.range E.compactMap = LinearMap.ker E.resMap

/-- Interior cohomology `H³_! = im(j_! : H³_c → H³)` (Interior Cohomology Submodule). -/
def interiorCohom (E : ExcisionSeq K B2 Hc H3 B3) : Submodule K H3 := LinearMap.range E.compactMap

/-- Eisenstein boundary image `H³_Eis = im(r_∂ : H³ → H³(∂))` (Eisenstein Boundary Image). -/
def eisenCohom (E : ExcisionSeq K B2 Hc H3 B3) : Submodule K B3 := LinearMap.range E.resMap

/-- Isotropy condition `im(δ) ≤ (H³_!)^⊥` under `cupPair` (Coboundary Isotropy Condition). -/
def IsCoboundaryIso (E : ExcisionSeq K B2 Hc H3 B3) : Prop :=
  ∀ b : B2, ∀ y ∈ interiorCohom E, E.cupPair (E.coboundary b) y = 0

/-- Exactness gives `H³_! = ker(r_∂)` (Kernel Identification of Interior Cohomology). -/
theorem interiorCohom_eq_ker_res {E : ExcisionSeq K B2 Hc H3 B3} (hex : IsExactExcision E) :
    interiorCohom E = LinearMap.ker E.resMap ∧
      E.compactMap.comp E.coboundary = 0 ∧
      E.resMap.comp E.compactMap = 0 := by
  refine ⟨hex.2, LinearMap.ext fun b => ?_, LinearMap.ext fun c => ?_⟩
  · have hb : E.coboundary b ∈ LinearMap.ker E.compactMap :=
      hex.1 ▸ LinearMap.mem_range_self E.coboundary b
    exact hb
  · have hc : E.compactMap c ∈ LinearMap.ker E.resMap :=
      hex.2 ▸ LinearMap.mem_range_self E.compactMap c
    exact hc

/-- Canonical isomorphism `(H³ ⧸ H³_!) ≃ₗ[K] im(r_∂)` (Eisenstein Quotient Isomorphism). -/
noncomputable def eisenQuotIso (E : ExcisionSeq K B2 Hc H3 B3) (hex : IsExactExcision E) :
    (H3 ⧸ interiorCohom E) ≃ₗ[K] eisenCohom E :=
  (Submodule.quotEquivOfEq (interiorCohom E) (LinearMap.ker E.resMap) hex.2).trans
    E.resMap.quotKerEquivRange

/-- Action of `eisenQuotIso` on a coset (Evaluation of Eisenstein Quotient Isomorphism). -/
@[scoped simp]
theorem eisenQuotIso_apply_mk (E : ExcisionSeq K B2 Hc H3 B3) (hex : IsExactExcision E) (x : H3) :
    (eisenQuotIso E hex (Submodule.Quotient.mk x) : B3) = E.resMap x := rfl

/-- Excision dimension decomposition (Rank-Nullity Decomposition of Excision). -/
theorem finrank_excision_decomp
    [FiniteDimensional K Hc] [FiniteDimensional K H3]
    {E : ExcisionSeq K B2 Hc H3 B3} (hex : IsExactExcision E) :
    Module.finrank K H3 = Module.finrank K (interiorCohom E) + Module.finrank K (eisenCohom E) ∧
      Module.finrank K Hc =
        Module.finrank K (interiorCohom E) + Module.finrank K (LinearMap.range E.coboundary) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker E.resMap
  have hker : Module.finrank K (LinearMap.ker E.resMap) =
      Module.finrank K (LinearMap.range E.compactMap) := by rw [← hex.2]
  have h2 := LinearMap.finrank_range_add_finrank_ker E.compactMap
  have hcob : Module.finrank K (LinearMap.ker E.compactMap) =
      Module.finrank K (LinearMap.range E.coboundary) := by rw [hex.1]
  unfold interiorCohom eisenCohom
  exact ⟨by omega, by omega⟩

/-- Criterion `Injective j_! ↔ δ = 0` when `H²(∂) = 0` (Injectivity of Compact Support Map). -/
theorem compactMap_injective_of_vanishing_h2 {E : ExcisionSeq K B2 Hc H3 B3}
    (hex : IsExactExcision E) :
    (Function.Injective E.compactMap ↔ E.coboundary = 0) ∧
      (Subsingleton B2 → Function.Injective E.compactMap) := by
  have hiff : Function.Injective E.compactMap ↔ E.coboundary = 0 := by
    rw [← LinearMap.ker_eq_bot, ← hex.1, LinearMap.range_eq_bot]
  refine ⟨hiff, fun hsub => hiff.mpr (LinearMap.ext fun b => ?_)⟩
  rw [Subsingleton.elim b 0, map_zero, LinearMap.zero_apply]

/-- Restriction of `E.cupPair` to `interiorCohom E` (Restricted Cup Product Map). -/
def cupRestrict (E : ExcisionSeq K B2 Hc H3 B3) : Hc →ₗ[K] Module.Dual K (interiorCohom E) where
  toFun c := (E.cupPair c).comp (interiorCohom E).subtype
  map_add' c₁ c₂ := LinearMap.ext fun y => by simp
  map_smul' r c := LinearMap.ext fun y => by simp

/-- Pointwise evaluation of `cupRestrict` (Evaluation of Restricted Cup Product). -/
@[scoped simp]
theorem cupRestrict_apply (E : ExcisionSeq K B2 Hc H3 B3) (c : Hc) (y : interiorCohom E) :
    cupRestrict E c y = E.cupPair c (y : H3) := rfl

/-- Isotropy yields `ker(j_!) ≤ ker(cupRestrict)` (Kernel Containment for Restricted Cup
Product). -/
theorem ker_compact_le_cupRestrict {E : ExcisionSeq K B2 Hc H3 B3}
    (hex : IsExactExcision E) (hiso : IsCoboundaryIso E) :
    LinearMap.ker E.compactMap ≤ LinearMap.ker (cupRestrict E) := by
  intro c hc
  rw [← hex.1] at hc
  rcases hc with ⟨b, rfl⟩
  exact LinearMap.mem_ker.mpr (LinearMap.ext fun ⟨y, hy⟩ => hiso b y hy)

/-- Descended duality map `H³_! →ₗ[K] Module.Dual K H³_!` (Descended Interior Duality Pairing). -/
noncomputable def interiorDualMap (E : ExcisionSeq K B2 Hc H3 B3)
    (hex : IsExactExcision E) (hiso : IsCoboundaryIso E) :
    interiorCohom E →ₗ[K] Module.Dual K (interiorCohom E) :=
  (Submodule.liftQ (LinearMap.ker E.compactMap) (cupRestrict E)
    (ker_compact_le_cupRestrict hex hiso)).comp E.compactMap.quotKerEquivRange.symm.toLinearMap

/-- Evaluation `(interiorDualMap ⟨j_! c, _⟩) y = ⟨c, y⟩` (Compatibility of Interior Duality
Pairing). -/
@[scoped simp]
theorem interiorDualMap_apply_compact (E : ExcisionSeq K B2 Hc H3 B3)
    (hex : IsExactExcision E) (hiso : IsCoboundaryIso E) (c : Hc) (y : interiorCohom E) :
    interiorDualMap E hex hiso ⟨E.compactMap c, LinearMap.mem_range_self E.compactMap c⟩ y =
      E.cupPair c (y : H3) := by
  have hsymm : E.compactMap.quotKerEquivRange.symm
      ⟨E.compactMap c, LinearMap.mem_range_self E.compactMap c⟩ = Submodule.Quotient.mk c := by
    apply E.compactMap.quotKerEquivRange.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change Submodule.liftQ (LinearMap.ker E.compactMap) (cupRestrict E)
      (ker_compact_le_cupRestrict hex hiso)
      (E.compactMap.quotKerEquivRange.symm
        ⟨E.compactMap c, LinearMap.mem_range_self E.compactMap c⟩) y = E.cupPair c (y : H3)
  rw [hsymm, Submodule.liftQ_apply, cupRestrict_apply]

/-- Nondegeneracy and bijectivity of `interiorDualMap` (Poincare Duality on Interior Cohomology). -/
theorem interiorDualMap_bijective [FiniteDimensional K H3]
    {E : ExcisionSeq K B2 Hc H3 B3} (hex : IsExactExcision E) (hiso : IsCoboundaryIso E)
    (hright : ∀ y : H3, (∀ z : Hc, E.cupPair z y = 0) → y = 0)
    {ε : K} (hε : ε ≠ 0)
    (hsym : ∀ c z : Hc, E.cupPair c (E.compactMap z) = ε * E.cupPair z (E.compactMap c)) :
    Function.Injective (interiorDualMap E hex hiso) ∧
      Function.Bijective (interiorDualMap E hex hiso) := by
  have hinj : Function.Injective (interiorDualMap E hex hiso) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, c, rfl⟩ hker
    rw [LinearMap.mem_ker] at hker
    have hy0 : E.compactMap c = 0 := hright _ fun z => by
      have happ : interiorDualMap E hex hiso
          ⟨E.compactMap c, LinearMap.mem_range_self E.compactMap c⟩
          ⟨E.compactMap z, LinearMap.mem_range_self E.compactMap z⟩ = 0 := by
        rw [hker]
        rfl
      rw [interiorDualMap_apply_compact] at happ
      change E.cupPair c (E.compactMap z) = 0 at happ
      rw [hsym c z] at happ
      exact (mul_eq_zero.mp happ).resolve_left hε
    exact Subtype.ext hy0
  have hdim : Module.finrank K (interiorCohom E) =
      Module.finrank K (Module.Dual K (interiorCohom E)) := Subspace.dual_finrank_eq.symm
  exact ⟨hinj, ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩⟩

end ExcisionDuality

/-! ### 4. Spinor Hecke Polynomials and Klingen–Eisenstein Congruence Splitting -/

/-- Quadratic `GL₂` Euler polynomial `1 - c_p X + p^{a + 2} X²` (Elliptic Modular Hecke
Polynomial). -/
noncomputable def modHeckePoly (R : Type*) [CommRing R] (a p : ℕ) (cp : R) : R[X] :=
  1 - C cp * X + C ((p : R) ^ (a + 2)) * X ^ 2

/-- Factorization `(1 - α_p X)(1 - β_p X)` (Satake Factorization of Elliptic Factor). -/
theorem modHeckePoly_satake (R : Type*) [CommRing R] (a p : ℕ) {cp αp βp : R}
    (hsum : αp + βp = cp) (hprod : αp * βp = (p : R) ^ (a + 2)) :
    modHeckePoly R a p cp = (1 - C αp * X) * (1 - C βp * X) := by
  unfold modHeckePoly
  rw [← hsum, ← hprod]
  simp only [map_add, map_mul]
  ring

/-- Quartic Klingen–Eisenstein `GSp₄` spinor Euler polynomial (Klingen Spinor Euler Polynomial). -/
noncomputable def spinorKlPoly (R : Type*) [CommRing R] (w : GspWeight) (p : ℕ) (cp : R) : R[X] :=
  modHeckePoly R w.a p cp * (1 - C ((p : R) ^ (w.b + 1)) * X) * (1 - C ((p : R) ^ (w.b + 2)) * X)

/-- Klingen–Eisenstein spinor Hecke trace `c_p + p^{b + 1}(1 + p)` (Klingen Spinor Hecke Trace). -/
def klingenTrace (R : Type*) [CommRing R] (w : GspWeight) (p : ℕ) (cp : R) : R :=
  cp + (p : R) ^ (w.b + 1) * (1 + (p : R))

/-- Linear Euler factorization of `spinorKlPoly` (Four-Factor Spinor Satake Factorization). -/
theorem spinorKlPoly_satake (R : Type*) [CommRing R] (w : GspWeight) (p : ℕ) {cp αp βp : R}
    (hsum : αp + βp = cp) (hprod : αp * βp = (p : R) ^ (w.a + 2)) :
    spinorKlPoly R w p cp = (1 - C αp * X) * (1 - C βp * X) *
      (1 - C ((p : R) ^ (w.b + 1)) * X) * (1 - C ((p : R) ^ (w.b + 2)) * X) := by
  unfold spinorKlPoly
  rw [modHeckePoly_satake R w.a p hsum hprod]

private theorem spinorKlPoly_expand (R : Type*) [CommRing R] (w : GspWeight) (p : ℕ) (cp : R) :
    spinorKlPoly R w p cp =
      1 + C (-klingenTrace R w p cp) * X +
        C ((p : R) ^ (w.a + 2) + cp * (p : R) ^ (w.b + 1) * (1 + (p : R)) +
          (p : R) ^ (2 * w.b + 3)) * X ^ 2 +
        C (-((p : R) ^ (w.a + w.b + 3) * (1 + (p : R)) + cp * (p : R) ^ (2 * w.b + 3))) *
          X ^ 3 +
        C ((p : R) ^ (w.a + 2 * w.b + 5)) * X ^ 4 := by
  unfold spinorKlPoly modHeckePoly klingenTrace
  simp only [C_1, map_neg, map_add, map_mul, map_pow]
  ring

private theorem quartic_coeffs_low {R : Type*} [CommRing R] (c1 c2 c3 c4 : R) :
    (1 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4).coeff 0 = 1 ∧
      (1 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4).coeff 1 = c1 ∧
      (1 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4).coeff 4 = c4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num
  · simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num
  · simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num

private theorem quartic_coeffs_mid {R : Type*} [CommRing R] (c1 c2 c3 c4 : R) :
    (1 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4).coeff 2 = c2 ∧
      (1 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4).coeff 3 = c3 := by
  refine ⟨?_, ?_⟩
  · simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num
  · simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num

/-- Coefficients of `spinorKlPoly` in degrees `0`, `1`, `4` and above (Coefficients of Klingen
Spinor Polynomial). -/
theorem spinorKlPoly_coeffs (R : Type*) [CommRing R] (w : GspWeight) (p : ℕ) (cp : R) :
    (spinorKlPoly R w p cp).coeff 0 = 1 ∧
      (spinorKlPoly R w p cp).coeff 1 = -klingenTrace R w p cp ∧
      (spinorKlPoly R w p cp).coeff 4 = (p : R) ^ (w.a + 2 * w.b + 5) ∧
      ∀ n : ℕ, 5 ≤ n → (spinorKlPoly R w p cp).coeff n = 0 := by
  rw [spinorKlPoly_expand R w p cp]
  have hlow := quartic_coeffs_low (-klingenTrace R w p cp)
    ((p : R) ^ (w.a + 2) + cp * (p : R) ^ (w.b + 1) * (1 + (p : R)) + (p : R) ^ (2 * w.b + 3))
    (-((p : R) ^ (w.a + w.b + 3) * (1 + (p : R)) + cp * (p : R) ^ (2 * w.b + 3)))
    ((p : R) ^ (w.a + 2 * w.b + 5))
  refine ⟨hlow.1, hlow.2.1, hlow.2.2, fun n hn => ?_⟩
  have h0 : ¬ (n = 0) := by omega
  have h1 : ¬ (1 = n) := by omega
  have h2 : ¬ (n = 2) := by omega
  have h3 : ¬ (n = 3) := by omega
  have h4 : ¬ (n = 4) := by omega
  simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow, coeff_X, h0, h1, h2, h3, h4,
    ↓reduceIte, mul_zero, add_zero]

/-- Self-dual reciprocal symmetry of `spinorKlPoly` along `a = 2b + 1` (Self-Dual Locus of Spinor
Polynomial). -/
theorem spinorKlPoly_selfDual_locus (R : Type*) [CommRing R] {w : GspWeight}
    (hlocus : w.a = 2 * w.b + 1) (p : ℕ) (cp : R) :
    (spinorKlPoly R w p cp).coeff 3 =
        (p : R) ^ (2 * w.b + 3) * (spinorKlPoly R w p cp).coeff 1 ∧
      (spinorKlPoly R w p cp).coeff 4 =
        ((p : R) ^ (2 * w.b + 3)) ^ 2 * (spinorKlPoly R w p cp).coeff 0 ∧
      (spinorKlPoly R w p cp).coeff 2 =
        (p : R) ^ (w.a + 2) + cp * (p : R) ^ (w.b + 1) * (1 + (p : R)) +
          (p : R) ^ (2 * w.b + 3) := by
  have hc := spinorKlPoly_coeffs R w p cp
  have hmid := quartic_coeffs_mid (-klingenTrace R w p cp)
    ((p : R) ^ (w.a + 2) + cp * (p : R) ^ (w.b + 1) * (1 + (p : R)) + (p : R) ^ (2 * w.b + 3))
    (-((p : R) ^ (w.a + w.b + 3) * (1 + (p : R)) + cp * (p : R) ^ (2 * w.b + 3)))
    ((p : R) ^ (w.a + 2 * w.b + 5))
  rw [← spinorKlPoly_expand R w p cp] at hmid
  refine ⟨?_, ?_, hmid.1⟩
  · rw [hmid.2, hc.2.1, hlocus]
    unfold klingenTrace
    ring
  · rw [hc.2.2.1, hc.1, hlocus]
    ring

/-- Exact polynomial degree `4` of `spinorKlPoly` when `3 ≤ p` over `[CharZero K]` (Quartic Degree
of Spinor Polynomial). -/
theorem spinorKlPoly_degree (K : Type*) [Field K] [CharZero K] (w : GspWeight) {p : ℕ}
    (hp : 3 ≤ p) (cp : K) :
    (spinorKlPoly K w p cp).degree = (4 : WithBot ℕ) := by
  have hc := spinorKlPoly_coeffs K w p cp
  apply Polynomial.degree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.degree_le_iff_coeff_zero]
    exact fun m hm => hc.2.2.2 m (WithBot.coe_lt_coe.mp hm)
  · rw [hc.2.2.1]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))

/-- Diagonal `4 × 4` spinor Satake matrix `diag(α_p, β_p, p^{b + 1}, p^{b + 2})` (Diagonal Spinor
Satake Matrix). -/
def spinorDiagMat {R : Type*} [CommRing R] (αp βp : R) (w : GspWeight) (p : ℕ) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![(αp : R), βp, (p : R) ^ (w.b + 1), (p : R) ^ (w.b + 2)]

/-- Trace, determinant, and reversed characteristic polynomial of `spinorDiagMat` (Spectral
Invariants of Spinor Matrix). -/
theorem spinorDiagMat_invariants (R : Type*) [CommRing R] (w : GspWeight) (p : ℕ)
    {cp αp βp : R} (hsum : αp + βp = cp) (hprod : αp * βp = (p : R) ^ (w.a + 2)) (x : R) :
    (spinorDiagMat αp βp w p).trace = klingenTrace R w p cp ∧
      (spinorDiagMat αp βp w p).det = (p : R) ^ (w.a + 2 * w.b + 5) ∧
      (∏ i : Fin 4, (1 - spinorDiagMat αp βp w p i i * x)) = (spinorKlPoly R w p cp).eval x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold spinorDiagMat klingenTrace
    rw [Matrix.trace_diagonal, Fin.sum_univ_four]
    dsimp
    rw [← hsum]
    ring
  · unfold spinorDiagMat
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    dsimp
    calc
      αp * βp * (p : R) ^ (w.b + 1) * (p : R) ^ (w.b + 2)
          = (p : R) ^ (w.a + 2) * (p : R) ^ (w.b + 1) * (p : R) ^ (w.b + 2) := by rw [hprod]
      _ = (p : R) ^ (w.a + 2 * w.b + 5) := by ring
  · rw [spinorKlPoly_satake R w p hsum hprod, Fin.prod_univ_four]
    simp [spinorDiagMat]

section HeckeCongruence

variable {K B2 Hc H3 B3 : Type*} [Field K]
  [AddCommGroup B2] [Module K B2] [AddCommGroup Hc] [Module K Hc]
  [AddCommGroup H3] [Module K H3] [AddCommGroup B3] [Module K B3]

/-- Intertwining Hecke maps preserve `H³_!` (Hecke Stability of Interior Cohomology). -/
theorem hecke_maps_interiorCohom {E : ExcisionSeq K B2 Hc H3 B3} (hex : IsExactExcision E)
    {TH : H3 →ₗ[K] H3} {TB : B3 →ₗ[K] B3} (heq : E.resMap.comp TH = TB.comp E.resMap) :
    ∀ x ∈ interiorCohom E, TH x ∈ interiorCohom E := by
  intro x hx
  have hx_eq : E.resMap (TH x) = TB (E.resMap x) := LinearMap.congr_fun heq x
  unfold interiorCohom at hx ⊢
  rw [hex.2, LinearMap.mem_ker] at hx ⊢
  rw [hx_eq, hx, map_zero]

/-- Eisenstein cocycle / obstruction vector `TH u - tp • u` (Eisenstein Obstruction Vector). -/
def eisenObsVec (TH : H3 →ₗ[K] H3) (tp : K) (u : H3) : H3 := TH u - tp • u

/-- Cocycle membership and shift invariance (Invariance of Eisenstein Obstruction Cocycle). -/
theorem eisenObsVec_mem_and_invariant {E : ExcisionSeq K B2 Hc H3 B3} (hex : IsExactExcision E)
    {TH : H3 →ₗ[K] H3} {TB : B3 →ₗ[K] B3} (heq : E.resMap.comp TH = TB.comp E.resMap)
    {u : H3} {tp : K} (hbdry : TB (E.resMap u) = tp • E.resMap u) :
    eisenObsVec TH tp u ∈ interiorCohom E ∧
      ((∀ v ∈ interiorCohom E, TH v = tp • v) →
        ∀ v ∈ interiorCohom E, eisenObsVec TH tp (u + v) = eisenObsVec TH tp u) := by
  have hu_eq : E.resMap (TH u) = TB (E.resMap u) := LinearMap.congr_fun heq u
  refine ⟨?_, fun hint v hv => ?_⟩
  · unfold interiorCohom
    rw [hex.2, LinearMap.mem_ker]
    unfold eisenObsVec
    rw [map_sub, map_smul, hu_eq, hbdry, sub_self]
  · unfold eisenObsVec
    rw [map_add, hint v hv, smul_add]
    abel

/-- Canonical lift `(tp - lp)⁻¹ • (TH u - lp • u)` (Canonical Hecke Eisenstein Lift). -/
def heckeEisenLift (TH : H3 →ₗ[K] H3) (lp tp : K) (u : H3) : H3 := (tp - lp)⁻¹ • (TH u - lp • u)

/-- Unique eigenlift when `lp ≠ tp` (Uniqueness of Hecke Eisenstein Lift). -/
theorem heckeEisenLift_unique_eigen {E : ExcisionSeq K B2 Hc H3 B3} (hex : IsExactExcision E)
    {TH : H3 →ₗ[K] H3} {TB : B3 →ₗ[K] B3} (heq : E.resMap.comp TH = TB.comp E.resMap)
    {lp tp : K} (hne : lp ≠ tp) (hint : ∀ v ∈ interiorCohom E, TH v = lp • v)
    {u : H3} (hbdry : TB (E.resMap u) = tp • E.resMap u) :
    E.resMap (heckeEisenLift TH lp tp u) = E.resMap u ∧
      TH (heckeEisenLift TH lp tp u) = tp • heckeEisenLift TH lp tp u ∧
      ∀ e' : H3, E.resMap e' = E.resMap u → TH e' = tp • e' → e' = heckeEisenLift TH lp tp u := by
  have hdiff : tp - lp ≠ 0 := sub_ne_zero.mpr hne.symm
  have hu_eq : E.resMap (TH u) = TB (E.resMap u) := LinearMap.congr_fun heq u
  have hobs := (eisenObsVec_mem_and_invariant hex heq hbdry).1
  have hres : E.resMap (heckeEisenLift TH lp tp u) = E.resMap u := by
    unfold heckeEisenLift
    rw [map_smul, map_sub, map_smul, hu_eq, hbdry, ← sub_smul, inv_smul_smul₀ hdiff]
  have heig : TH (heckeEisenLift TH lp tp u) = tp • heckeEisenLift TH lp tp u := by
    have hact : TH (TH u - tp • u) = lp • (TH u - tp • u) := hint (eisenObsVec TH tp u) hobs
    have hlin : TH (TH u - lp • u) = tp • (TH u - lp • u) := by
      rw [map_sub, map_smul] at hact ⊢
      calc
        TH (TH u) - lp • TH u = (TH (TH u) - tp • TH u) + (tp - lp) • TH u := by
          rw [sub_smul]
          abel
        _ = lp • (TH u - tp • u) + (tp - lp) • TH u := by rw [hact]
        _ = tp • (TH u - lp • u) := by
          rw [smul_sub, sub_smul, smul_sub, smul_smul, smul_smul, mul_comm lp tp]
          abel
    unfold heckeEisenLift
    rw [map_smul, hlin, smul_comm]
  refine ⟨hres, heig, fun e' hres' heig' => ?_⟩
  have hd_mem : e' - heckeEisenLift TH lp tp u ∈ interiorCohom E := by
    unfold interiorCohom
    rw [hex.2, LinearMap.mem_ker, map_sub, hres', hres, sub_self]
  have hd0 : (tp - lp) • (e' - heckeEisenLift TH lp tp u) = 0 := by
    calc
      (tp - lp) • (e' - heckeEisenLift TH lp tp u) =
          (tp • e' - tp • heckeEisenLift TH lp tp u) - lp • (e' - heckeEisenLift TH lp tp u) := by
        rw [sub_smul, smul_sub]
      _ = TH (e' - heckeEisenLift TH lp tp u) - lp • (e' - heckeEisenLift TH lp tp u) := by
        rw [← heig', ← heig, ← map_sub]
      _ = 0 := by rw [hint _ hd_mem, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hd0).resolve_left hdiff)

private theorem isCompl_interior_span_of_res {E : ExcisionSeq K B2 Hc H3 B3}
    (hex : IsExactExcision E) {u e : H3} (hu_ne : E.resMap u ≠ 0)
    (hspan : ∀ x : H3, ∃ c : K, E.resMap x = c • E.resMap u) (hres : E.resMap e = E.resMap u) :
    IsCompl (interiorCohom E) (Submodule.span K {e}) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x ⟨hx_int, hx_sp⟩
    rcases Submodule.mem_span_singleton.mp hx_sp with ⟨c, rfl⟩
    change c • e ∈ E.compactMap.range at hx_int
    rw [hex.2, LinearMap.mem_ker, map_smul, hres] at hx_int
    rcases smul_eq_zero.mp hx_int with rfl | hbad
    · simp
    · exact False.elim (hu_ne hbad)
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rcases hspan x with ⟨c, hc⟩
    have hmem_int : x - c • e ∈ interiorCohom E := by
      unfold interiorCohom
      rw [hex.2, LinearMap.mem_ker, map_sub, map_smul, hres, hc, sub_self]
    have hsum : x = (x - c • e) + c • e := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hmem_int (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

/-- Direct-sum splitting when `lp ≠ tp` (Hecke-Equivariant Eisenstein Splitting). -/
theorem isCompl_interior_heckeEisenLift {E : ExcisionSeq K B2 Hc H3 B3} (hex : IsExactExcision E)
    {TH : H3 →ₗ[K] H3} {TB : B3 →ₗ[K] B3} (heq : E.resMap.comp TH = TB.comp E.resMap)
    {lp tp : K} (hne : lp ≠ tp) (hint : ∀ v ∈ interiorCohom E, TH v = lp • v)
    {u : H3} (hu_ne : E.resMap u ≠ 0) (hspan : ∀ x : H3, ∃ c : K, E.resMap x = c • E.resMap u)
    (hbdry : TB (E.resMap u) = tp • E.resMap u) :
    IsCompl (interiorCohom E) (Submodule.span K {heckeEisenLift TH lp tp u}) :=
  isCompl_interior_span_of_res hex hu_ne hspan
    (heckeEisenLift_unique_eigen hex heq hne hint hbdry).1

/-- Collision splitting iff `eisenObsVec = 0` (Congruence Collision Obstruction Criterion). -/
theorem congruence_collision_split_iff {E : ExcisionSeq K B2 Hc H3 B3} (hex : IsExactExcision E)
    {TH : H3 →ₗ[K] H3} {TB : B3 →ₗ[K] B3} (heq : E.resMap.comp TH = TB.comp E.resMap)
    {tp : K} (hint : ∀ v ∈ interiorCohom E, TH v = tp • v) {u : H3} (hu_ne : E.resMap u ≠ 0)
    (hspan : ∀ x : H3, ∃ c : K, E.resMap x = c • E.resMap u)
    (hbdry : TB (E.resMap u) = tp • E.resMap u) :
    (∃ W : Submodule K H3, (∀ w ∈ W, TH w ∈ W) ∧ IsCompl (interiorCohom E) W) ↔
      eisenObsVec TH tp u = 0 := by
  have hinv := (eisenObsVec_mem_and_invariant hex heq hbdry).2 hint
  refine ⟨?_, fun hobs0 => ⟨Submodule.span K {u}, ?_, isCompl_interior_span_of_res hex hu_ne
    hspan rfl⟩⟩
  · rintro ⟨W, hW_inv, hW_compl⟩
    have htop : u ∈ interiorCohom E ⊔ W := by
      rw [hW_compl.codisjoint.eq_top]
      trivial
    rcases Submodule.mem_sup.mp htop with ⟨v, hv, w, hw, hvw⟩
    have hw_eq : w = u + -v := by
      calc
        w = (v + w) + -v := by abel
        _ = u + -v := by rw [hvw]
    have hobs_w : eisenObsVec TH tp w = eisenObsVec TH tp u := by
      rw [hw_eq]
      exact hinv (-v) (Submodule.neg_mem _ hv)
    have hmem_W : eisenObsVec TH tp w ∈ W :=
      Submodule.sub_mem W (hW_inv w hw) (Submodule.smul_mem W tp hw)
    rw [hobs_w] at hmem_W
    have hbot : eisenObsVec TH tp u ∈ interiorCohom E ⊓ W :=
      ⟨(eisenObsVec_mem_and_invariant hex heq hbdry).1, hmem_W⟩
    rw [hW_compl.disjoint.eq_bot, Submodule.mem_bot] at hbot
    exact hbot
  · intro w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨c * tp, by
      rw [map_smul, sub_eq_zero.mp hobs0, smul_smul]⟩

end HeckeCongruence

/-- Integral `2 × 2` matrix `[[λ_p, r], [0, τ_p]]` (Integral Congruence Hecke Matrix). -/
def congHeckeMat (lp tp r : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![lp, r], ![0, tp]]

/-- Divisibility `(tp - lp) ∣ r` and mod-`ℓ` obstruction (Integral Congruence Denominator
Criterion). -/
theorem congHeckeMat_denominator_iff (lp tp r : ℤ) :
    ((∃ a : ℤ, (congHeckeMat lp tp r).mulVec ![a, 1] = tp • ![a, 1]) ↔ (tp - lp) ∣ r) ∧
      (∀ ℓ : ℕ, (ℓ : ℤ) ∣ (tp - lp) → ¬ ((ℓ : ℤ) ∣ r) →
        ¬ ∃ a : ZMod ℓ, (lp : ZMod ℓ) * a + (r : ZMod ℓ) = (tp : ZMod ℓ) * a) := by
  refine ⟨⟨?_, ?_⟩, fun ℓ hdiv hndiv ⟨a, ha⟩ => ?_⟩
  · rintro ⟨a, ha⟩
    have h0 := congr_fun ha 0
    simp only [congHeckeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0
    exact ⟨a, by linarith⟩
  · rintro ⟨a, rfl⟩
    refine ⟨a, vec2_z ?_ ?_⟩
    · simp only [congHeckeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [congHeckeMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      ring
  · have hdiff0 : (tp : ZMod ℓ) - (lp : ZMod ℓ) = 0 := by
      have hcast : (((tp - lp : ℤ) : ZMod ℓ)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (tp - lp) ℓ).mpr hdiv
      push_cast at hcast
      exact hcast
    have hr0 : (r : ZMod ℓ) = 0 := by
      calc
        (r : ZMod ℓ) = ((lp : ZMod ℓ) * a + (r : ZMod ℓ)) - (lp : ZMod ℓ) * a := by ring
        _ = ((tp : ZMod ℓ) - (lp : ZMod ℓ)) * a := by
          rw [ha]
          ring
        _ = 0 := by rw [hdiff0, zero_mul]
    exact hndiv ((ZMod.intCast_zmod_eq_zero_iff_dvd r ℓ).mp hr0)

/-! ### 5. Closed Ground Realizations over ℚ and Hypothesis-Sharpness Counterexamples -/

/-- Ground realization (i): trivial `GSp₄` weight `(0, 0; 0)` (Trivial Weight Parameter). -/
def weightTriv : GspWeight := { a := 0, b := 0, central := 0 }

/-- Ground realization (ii): regular `GSp₄` weight `(3, 1; 4)` (Regular Weight Parameter). -/
def weightReg : GspWeight := { a := 3, b := 1, central := 4 }

/-- Ground realization (iii): Klingen weight `(9, 0; 9)` (Ramanujan Delta Weight Parameter). -/
def weightDelta : GspWeight := { a := 9, b := 0, central := 9 }

/-- Coordinate fields and basepoint equality for `weightTriv` (Trivial Weight Coordinates). -/
theorem weightTriv_fields :
    (default : GspWeight) = weightTriv ∧
      weightTriv.a = 0 ∧ weightTriv.b = 0 ∧ weightTriv.central = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Closed verification for `weightTriv = (0, 0; 0)` (Trivial Weight Ground Realization). -/
theorem weightTriv_realization :
    IsDominant weightTriv ∧ IsParityCompat weightTriv ∧
      klingenWeight weightTriv = 3 ∧ siegelWeight weightTriv = 2 ∧
      weylDimVal ℚ weightTriv = 1 := by
  refine ⟨show 0 ≤ 0 by decide, ⟨0, rfl⟩, rfl, rfl, ?_⟩
  unfold weylDimVal weightTriv
  norm_num

/-- Coordinate fields and regularity predicates for `weightReg` (Regular Weight Coordinates). -/
theorem weightReg_fields :
    weightReg.a = 3 ∧ weightReg.b = 1 ∧ weightReg.central = 4 ∧
      IsRegWeight weightReg ∧ IsParityCompat weightReg :=
  ⟨rfl, rfl, rfl, ⟨by decide, by decide⟩, ⟨0, rfl⟩⟩

/-- Closed verification for `weightReg = (3, 1; 4)` (Regular Weight Ground Realization). -/
theorem weightReg_realization :
    klingenWeight weightReg = 6 ∧ siegelWeight weightReg = 3 ∧
      siegelHighWt weightReg = 8 ∧ weylDimVal ℚ weightReg = 35 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold weylDimVal weightReg
  norm_num

/-- Coordinates and dominance of `weightDelta = (9, 0; 9)` (Delta Weight Coordinates). -/
theorem weightDelta_fields :
    weightDelta.a = 9 ∧ weightDelta.b = 0 ∧ weightDelta.central = 9 ∧
      IsDominant weightDelta ∧ IsParityCompat weightDelta :=
  ⟨rfl, rfl, rfl, show 0 ≤ 9 by decide, ⟨0, rfl⟩⟩

/-- Boundary weights and Weyl dimension of `weightDelta` (Ramanujan Delta Ground Realization). -/
theorem weightDelta_realization :
    klingenWeight weightDelta = 12 ∧ siegelWeight weightDelta = 2 ∧
      weylDimVal ℚ weightDelta = 220 := by
  refine ⟨rfl, rfl, ?_⟩
  unfold weylDimVal weightDelta
  norm_num

/-- Spinor trace and degree for `weightDelta` at `p = 3` (Delta Spinor Polynomial Evaluation). -/
theorem weightDelta_spinor_eval :
    klingenTrace ℚ weightDelta 3 252 = 264 ∧
      (spinorKlPoly ℚ weightDelta 3 252).coeff 1 = -264 ∧
      (spinorKlPoly ℚ weightDelta 3 252).degree = (4 : WithBot ℕ) := by
  have htr : klingenTrace ℚ weightDelta 3 252 = 264 := by
    unfold klingenTrace weightDelta
    norm_num
  have hc1 : (spinorKlPoly ℚ weightDelta 3 252).coeff 1 = -264 := by
    rw [(spinorKlPoly_coeffs ℚ weightDelta 3 252).2.1, htr]
  exact ⟨htr, hc1, spinorKlPoly_degree ℚ weightDelta (by decide : 3 ≤ 3) 252⟩

/-- Concrete 5-term `BoundaryFilSeq` over `ℚ` (Rational Boundary Filtration Instance). -/
def boundaryReg :
    BoundaryFilSeq ℚ (ℚ × ℚ) (ℚ × ℚ × ℚ) ((ℚ × ℚ) × (ℚ × ℚ)) (ℚ × ℚ × ℚ) (ℚ × ℚ) where
  weight := weightReg
  nervePre := (LinearMap.fst ℚ ℚ ℚ + (2 : ℚ) • LinearMap.snd ℚ ℚ ℚ).prod 0
  siegelIn := (LinearMap.snd ℚ ℚ (ℚ × ℚ)).prod
    (((LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))).prod 0)
  klingenProj :=
    ((LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ (ℚ × ℚ) (ℚ × ℚ)) -
      (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.fst ℚ (ℚ × ℚ) (ℚ × ℚ))).prod
    (((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ (ℚ × ℚ) (ℚ × ℚ))).prod 0)
  nervePost :=
    ((LinearMap.snd ℚ ℚ ℚ).prod ((3 : ℚ) • LinearMap.snd ℚ ℚ ℚ)).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))

/-- Componentwise field evaluations of `boundaryReg` (Fields of Rational Boundary Instance). -/
theorem boundaryReg_fields :
    boundaryReg.weight = weightReg ∧
      boundaryReg.nervePre (1, 1) = (3, 0, 0) ∧
      boundaryReg.siegelIn (0, 1, 2) = ((1, 2), (3, 0)) ∧
      boundaryReg.klingenProj ((0, 0), (1, 2)) = (1, 2, 0) ∧
      boundaryReg.nervePost (0, 0, 1) = (1, 3) := by
  have hpre_ev : boundaryReg.nervePre (1, 1) = (3, 0, 0) := by
    ext
    · norm_num [boundaryReg]
    · rfl
    · rfl
  exact ⟨rfl, hpre_ev, by norm_num [boundaryReg], by norm_num [boundaryReg],
    by norm_num [boundaryReg]⟩

/-- Exactness of `boundaryReg` at all three interior nodes (Exactness of Rational Boundary
Instance). -/
theorem boundaryReg_realization : IsExactBoundary boundaryReg := by
  refine ⟨?_, ?_, ?_⟩
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, rfl⟩
      ext
      · simp [boundaryReg]
      · simp [boundaryReg]
      · simp [boundaryReg]
      · simp [boundaryReg]
    · have hy2 : y.2 = 0 := congr_arg Prod.fst hy
      exact ⟨(y.1, 0), Prod.ext (by simp [boundaryReg]) hy2.symm⟩
  · ext z
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨y, rfl⟩
      simp [boundaryReg]
    · have hz0 : z.2.1 - (z.1.1 + z.1.2) = 0 := congr_arg Prod.fst hz
      have hz1 : z.2.2 = 0 := congr_arg (fun t => t.2.1) hz
      have hz_sum : z.1.1 + z.1.2 = z.2.1 := by linarith
      exact ⟨(0, z.1), Prod.ext rfl (Prod.ext hz_sum hz1.symm)⟩
  · ext w
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun hw => ?_⟩
    · rintro ⟨z, rfl⟩
      simp [boundaryReg]
    · have hw0 : w.2.2 = 0 := congr_arg Prod.fst hw
      exact ⟨((0, 0), (w.1, w.2.1)), Prod.ext (by simp [boundaryReg]) (Prod.ext rfl hw0.symm)⟩

/-- Concrete `ExcisionSeq` over `ℚ` with pairing `cupPair` (Rational Excision Instance). -/
def excisionGround : ExcisionSeq ℚ (ℚ × ℚ) (ℚ × ℚ × ℚ) (ℚ × ℚ × ℚ) (ℚ × ℚ) where
  coboundary := (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod 0
  compactMap := ((LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))).prod
    (((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))).prod 0)
  resMap :=
    ((LinearMap.snd ℚ ℚ ℚ).prod ((2 : ℚ) • LinearMap.snd ℚ ℚ ℚ)).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))
  cupPair :=
    { toFun := fun c =>
        { toFun := fun y => c.1 * y.2.2 + c.2.1 * y.2.1 - c.2.2 * y.1
          map_add' := fun y₁ y₂ => by
            dsimp
            ring
          map_smul' := fun r y => by
            dsimp
            ring }
      map_add' := fun c₁ c₂ => LinearMap.ext fun y => by
        dsimp
        ring
      map_smul' := fun r c => LinearMap.ext fun y => by
        dsimp
        ring }

/-- Exactness `IsExactExcision excisionGround` (Exactness of Rational Excision Instance). -/
theorem isExactExcision_ground : IsExactExcision excisionGround := by
  refine ⟨?_, ?_⟩
  · ext c
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun hc => ?_⟩
    · rintro ⟨b, rfl⟩
      rfl
    · have hc1 : c.2.1 = 0 := congr_arg Prod.fst hc
      have hc2 : c.2.2 = 0 := congr_arg (fun t => t.2.1) hc
      exact ⟨(c.1, 0), Prod.ext (add_zero c.1) (Prod.ext hc1.symm hc2.symm)⟩
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨c, rfl⟩
      simp [excisionGround]
    · have hy0 : y.2.2 = 0 := congr_arg Prod.fst hy
      exact ⟨(0, y.1, y.2.1), Prod.ext rfl (Prod.ext rfl hy0.symm)⟩

/-- Isotropy `IsCoboundaryIso excisionGround` (Coboundary Isotropy of Rational Excision
Instance). -/
theorem isCoboundaryIso_ground : IsCoboundaryIso excisionGround := by
  rintro b y ⟨c, rfl⟩
  simp [excisionGround]

/-- Field evaluations and interior duality on `excisionGround` (Duality Verification on Rational
Excision Instance). -/
theorem excisionGround_realization :
    excisionGround.coboundary (1, 2) = (3, 0, 0) ∧
      excisionGround.compactMap (5, 1, 2) = (1, 2, 0) ∧
      (excisionGround.resMap (1, 2, 3) = (3, 6) ∧
        excisionGround.cupPair (1, 2, 3) (4, 5, 6) = 4) ∧
      Function.Bijective
        (interiorDualMap excisionGround isExactExcision_ground isCoboundaryIso_ground) := by
  have hcob : excisionGround.coboundary (1, 2) = (3, 0, 0) := by
    ext
    · norm_num [excisionGround]
    · rfl
    · rfl
  refine ⟨hcob, rfl, ⟨by norm_num [excisionGround], by norm_num [excisionGround]⟩, ?_⟩
  refine (interiorDualMap_bijective isExactExcision_ground isCoboundaryIso_ground ?_
    (ε := (-1 : ℚ)) (by norm_num) ?_).2
  · intro y hy
    have h0 := hy (1, 0, 0)
    have h1 := hy (0, 1, 0)
    have h2 := hy (0, 0, 1)
    dsimp [excisionGround] at h0 h1 h2
    have hy1 : y.1 = 0 := by linarith
    have hy2 : y.2.1 = 0 := by linarith
    have hy3 : y.2.2 = 0 := by linarith
    exact Prod.ext hy1 (Prod.ext hy2 hy3)
  · intro c z
    simp [excisionGround]
    ring

/-- Rational `T₃`-operator on `ℚ × ℚ × ℚ` for `Δ` (Rational Delta Hecke Operator). -/
def heckeDeltaOp : (ℚ × ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ × ℚ) :=
  ((180 : ℚ) • LinearMap.fst ℚ ℚ (ℚ × ℚ) +
      (42 : ℚ) • ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))).prod
    ((((180 : ℚ) • LinearMap.fst ℚ ℚ ℚ - (84 : ℚ) • LinearMap.snd ℚ ℚ ℚ).comp
        (LinearMap.snd ℚ ℚ (ℚ × ℚ))).prod
      ((264 : ℚ) • ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))))

/-- Boundary `T₃`-operator `[[200, 32], [0, 264]]` on `ℚ × ℚ` (Boundary Delta Hecke Operator). -/
def heckeDeltaBdry : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  ((200 : ℚ) • LinearMap.fst ℚ ℚ ℚ + (32 : ℚ) • LinearMap.snd ℚ ℚ ℚ).prod
    ((264 : ℚ) • LinearMap.snd ℚ ℚ ℚ)

/-- Splitting over `ℚ` and mod-`7` congruence (Rational Splitting and Mod-7 Congruence for
Delta). -/
theorem heckeDeltaOp_splitting_realization :
    LinearMap.comp excisionGround.resMap heckeDeltaOp =
        LinearMap.comp heckeDeltaBdry excisionGround.resMap ∧
      heckeEisenLift heckeDeltaOp 180 264 (0, 0, 1) = ((1 / 2 : ℚ), -1, 1) ∧
      IsCompl (interiorCohom excisionGround)
        (Submodule.span ℚ {heckeEisenLift heckeDeltaOp 180 264 (0, 0, 1)}) ∧
      (¬ ∃ a : ZMod 7, (180 : ZMod 7) * a + (12 : ZMod 7) = (264 : ZMod 7) * a) := by
  have heq : excisionGround.resMap.comp heckeDeltaOp =
      heckeDeltaBdry.comp excisionGround.resMap := LinearMap.ext fun x => by
    ext
    · simp [excisionGround, heckeDeltaOp, heckeDeltaBdry]
      ring
    · simp [excisionGround, heckeDeltaOp, heckeDeltaBdry]
      ring
  have hlift : heckeEisenLift heckeDeltaOp 180 264 (0, 0, 1) = ((1 / 2 : ℚ), -1, 1) := by
    norm_num [heckeEisenLift, heckeDeltaOp]
  have hint : ∀ v ∈ interiorCohom excisionGround, heckeDeltaOp v = (180 : ℚ) • v := by
    rintro v ⟨c, rfl⟩
    ext
    · simp [excisionGround, heckeDeltaOp]
    · simp [excisionGround, heckeDeltaOp]
    · simp [excisionGround, heckeDeltaOp]
  have hu_ne : excisionGround.resMap (0, 0, 1) ≠ 0 := fun h0 => by
    have h01 : (1 : ℚ) = 0 := congr_arg Prod.fst h0
    norm_num at h01
  have hspan : ∀ x : ℚ × ℚ × ℚ, ∃ c : ℚ,
      excisionGround.resMap x = c • excisionGround.resMap (0, 0, 1) := fun x =>
    ⟨x.2.2, Prod.ext (by simp [excisionGround]) (by
      simp [excisionGround]
      ring)⟩
  have hbdry : heckeDeltaBdry (excisionGround.resMap (0, 0, 1)) =
      (264 : ℚ) • excisionGround.resMap (0, 0, 1) := by norm_num [heckeDeltaBdry, excisionGround]
  exact ⟨heq, hlift,
    isCompl_interior_heckeEisenLift isExactExcision_ground heq (by norm_num) hint hu_ne hspan hbdry,
    (congHeckeMat_denominator_iff 180 264 12).2 7 (by norm_num) (by norm_num)⟩

/-- Non-dominant `GSp₄` weight `(0, 2; 2)` with `a = 0 < b = 2` (Non-Dominant Weight Parameter). -/
def weightNonDom : GspWeight := { a := 0, b := 2, central := 2 }

/-- Coordinates and virtual dimension `d(0, 2) = -5` (Virtual Dimension of Non-Dominant Weight). -/
theorem weightNonDom_coords :
    weightNonDom.a = 0 ∧ weightNonDom.b = 2 ∧ weightNonDom.central = 2 ∧
      weylDimVal ℚ weightNonDom = -5 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold weylDimVal weightNonDom
  norm_num

/-- Sharpness (i): `a < b` breaks chamber bounds (Sharpness of Dominant Chamber Positivity). -/
theorem nondominant_weight_sharpness :
    ¬ IsDominant weightNonDom ∧
      dotProduct (torusVec weightNonDom + halfSumPos) (posCoroot 0) = -1 ∧
      klingenWeight weightNonDom < siegelWeight weightNonDom := by
  refine ⟨show ¬ (2 ≤ 0) by decide, ?_, by decide⟩
  dsimp [posCoroot, torusVec, halfSumPos, weightNonDom, dotProduct]
  rw [Fin.sum_univ_two]
  norm_num

/-- Sharpness (ii): irregular weight `(0, 0)` coboundary (Sharpness of Regular Weight
Injectivity). -/
theorem irregular_coboundary_sharpness :
    ¬ IsRegWeight weightTriv ∧ IsExactExcision excisionGround ∧
      LinearMap.ker excisionGround.compactMap ≠ ⊥ ∧
      ¬ Function.Injective excisionGround.compactMap := by
  have hnot_reg : ¬ IsRegWeight weightTriv := by
    unfold IsRegWeight weightTriv
    dsimp
    omega
  have hmem : ((1, 0, 0) : ℚ × ℚ × ℚ) ∈ LinearMap.ker excisionGround.compactMap := rfl
  have hne0 : ((1, 0, 0) : ℚ × ℚ × ℚ) ≠ 0 := fun h => by
    have h0 : (1 : ℚ) = 0 := congr_arg Prod.fst h
    norm_num at h0
  have hker_ne : LinearMap.ker excisionGround.compactMap ≠ ⊥ := fun hbot => by
    rw [hbot, Submodule.mem_bot] at hmem
    exact hne0 hmem
  exact ⟨hnot_reg, isExactExcision_ground, hker_ne, fun hinj =>
    hker_ne (LinearMap.ker_eq_bot.mpr hinj)⟩

/-- Jordan Hecke operator `[[264, 1], [0, 264]]` (Jordan Collision Hecke Operator). -/
def jordanHeckeOp : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  ((264 : ℚ) • LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod
    ((264 : ℚ) • LinearMap.snd ℚ ℚ ℚ)

/-- Interior `1`-dimensional eigenline `ker(snd) ≤ (ℚ × ℚ)` (Jordan Interior Eigenline). -/
def jordanIntSub : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)

/-- Action of `jordanHeckeOp` on `jordanIntSub` (Jordan Operator Action on Interior Line). -/
theorem jordanHeckeOp_eigenline :
    jordanHeckeOp (0, 1) = (1, 264) ∧ ((1, 0) : ℚ × ℚ) ∈ jordanIntSub ∧
      (∀ v ∈ jordanIntSub, jordanHeckeOp v = (264 : ℚ) • v) := by
  refine ⟨by norm_num [jordanHeckeOp], rfl, fun v hv => ?_⟩
  rw [jordanIntSub, LinearMap.mem_ker, LinearMap.snd_apply] at hv
  ext
  · simp [jordanHeckeOp, hv]
  · simp [jordanHeckeOp]

/-- Sharpness (iii): collision Jordan block has no invariant complement (Sharpness of Distinct
Eigenvalue Splitting). -/
theorem jordan_collision_sharpness :
    ∀ W : Submodule ℚ (ℚ × ℚ),
      (∀ w ∈ W, jordanHeckeOp w ∈ W) → ¬ IsCompl jordanIntSub W := by
  intro W hW_inv hcompl
  have htop : ((0, 1) : ℚ × ℚ) ∈ jordanIntSub ⊔ W := by
    rw [hcompl.codisjoint.eq_top]
    trivial
  rcases Submodule.mem_sup.mp htop with ⟨u, hu, w, hw, huw⟩
  rw [jordanIntSub, LinearMap.mem_ker, LinearMap.snd_apply] at hu
  have hw2 : w.2 = 1 := by
    have h2 : u.2 + w.2 = 1 := congr_arg Prod.snd huw
    linarith
  have hdiff_W : jordanHeckeOp w - (264 : ℚ) • w ∈ W :=
    Submodule.sub_mem W (hW_inv w hw) (Submodule.smul_mem W 264 hw)
  have hdiff_eq : jordanHeckeOp w - (264 : ℚ) • w = (1, 0) := by
    ext
    · simp [jordanHeckeOp, hw2]
    · simp [jordanHeckeOp]
  rw [hdiff_eq] at hdiff_W
  have hbot : ((1, 0) : ℚ × ℚ) ∈ jordanIntSub ⊓ W := ⟨jordanHeckeOp_eigenline.2.1, hdiff_W⟩
  rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hbot
  have h10 : (1 : ℚ) = 0 := congr_arg Prod.fst hbot
  norm_num at h10

end NumberTheory.ShimuraVarieties.BoundaryEisenGsp4
