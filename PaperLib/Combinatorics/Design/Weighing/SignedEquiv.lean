module

public import PaperLib.Combinatorics.Design.Weighing.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Signed Permutation Equivalence and Auxiliary Graph Characterization

This module develops the signed permutation action on matrices over a ring `R`, the resulting
signed-permutation equivalence relation `Matrix.SignedPermEquiv`, and the vertex-colored auxiliary
graph `Matrix.signedBipartiteAuxGraph` characterizing signed-permutation equivalence of
`{-1, 0, 1}`-valued matrices:

1. **Boolean sign factors (`Matrix.signedFactor`)**: maps `false ↦ 1` and `true ↦ -1` in any ring
   `R`, with involution, `xor`-multiplicativity, and injectivity APIs.
2. **Signed permutation action (`Matrix.signedPermAction`)**: acts on `Matrix m₁ n₁ R` via row and
   column bijections `eR : m₁ ≃ m₂`, `eC : n₁ ≃ n₂` and Boolean sign assignments `sR : m₂ → Bool`,
   `sC : n₂ → Bool`, preserving `{-1, 0, 1}` entry membership and commuting with transposition.
3. **Signed permutation equivalence (`Matrix.SignedPermEquiv`)**: reflexivity, symmetry,
   transitivity, `Equivalence` instance on `Matrix m n R`, and transpose invariance.
4. **Vertex-colored auxiliary graph (`Matrix.SignedGraphVertex`, `Matrix.signedGraphColor`,
   `Matrix.signedBipartiteAuxGraph`)**: simple graph on `(m × Bool) ⊕ (n × Bool)` with row/column
   two-coloring, intra-part matching edges between `(i, false)` and `(i, true)` (respectively
   `(j, false)` and `(j, true)`), and bipartite edges `(i, s) ~ (j, t)` recording
   `M i j = signedFactor s * signedFactor t`.
5. **Graph-isomorphism characterization (`Matrix.signedPermEquiv_iff_coloredGraphIso`,
   `Matrix.signedPermEquiv_iff_coloredGraphIso_of_charZero`)**: proves that two `{-1, 0, 1}`
   matrices over a ring `R` with `1 ≠ 0` and `1 ≠ -1` (in particular, any `CharZero` ring) are
   signed-permutation equivalent if and only if their auxiliary graphs admit a color-preserving
   graph isomorphism, accompanied by concrete `2 × 2` equivalence, non-equivalence, uncolored
   transpose, and non-ternary sharpness witnesses over `ℤ`.
6. **Design preservation (`Matrix.WeighingDesign.signedPermAction`,
   `Matrix.IsWeighingMatrix.signedPermAction`)**: signed permutation equivalence preserves both
   rectangular weighing designs and square weighing matrices.

## Main declarations

- `Matrix.signedFactor`, `Matrix.signedFactor_false`, `Matrix.signedFactor_true`,
  `Matrix.signedFactor_sq`, `Matrix.signedFactor_mul_signedFactor`, `Matrix.signedFactor_xor`,
  `Matrix.signedFactor_eq_one_iff`, `Matrix.signedFactor_eq_neg_one_iff`,
  `Matrix.signedFactor_ne_zero`: `{±1}` sign factors from Booleans.
- `Matrix.signedPermAction`, `Matrix.signedPermAction_apply`, `Matrix.signedPermAction_refl`,
  `Matrix.signedPermAction_trans`, `Matrix.signedPermAction_symm`,
  `Matrix.signedPermAction_entry_mem`, `Matrix.signedPermAction_transpose`: signed row/column
  permutation action on matrices.
- `Matrix.SignedPermEquiv`, `Matrix.SignedPermEquiv.refl`, `Matrix.SignedPermEquiv.symm`,
  `Matrix.SignedPermEquiv.trans`, `Matrix.SignedPermEquiv.entry_mem`,
  `Matrix.SignedPermEquiv.transpose`, `Matrix.equivalence_signedPermEquiv`: signed-permutation
  equivalence relation.
- `Matrix.SignedGraphVertex`, `Matrix.signedGraphColor`, `Matrix.signedGraphColor_inl`,
  `Matrix.signedGraphColor_inr`, `Matrix.signedBipartiteAuxGraph`,
  `Matrix.signedBipartiteAuxGraph_adj_inl_inl`, `Matrix.signedBipartiteAuxGraph_adj_inr_inr`,
  `Matrix.signedBipartiteAuxGraph_adj_inl_inr`, `Matrix.signedBipartiteAuxGraph_adj_inr_inl`:
  vertex-colored signed auxiliary graph.
- `Matrix.signedBipartiteAuxGraph_row_pair_adj`, `Matrix.signedBipartiteAuxGraph_col_pair_adj`,
  `Matrix.signedPermActionGraphIso`, `Matrix.signedGraphColor_signedPermActionGraphIso`,
  `Matrix.SignedPermEquiv.exists_coloredGraphIso`, `Matrix.signedPermEquiv_of_coloredGraphIso`,
  `Matrix.signedPermEquiv_iff_coloredGraphIso`,
  `Matrix.signedPermEquiv_iff_coloredGraphIso_of_charZero`: color-preserving graph-isomorphism
  characterization of signed permutation equivalence.
- `Matrix.exists_signedPermEquiv_and_not_fin2_witnesses`,
  `Matrix.exists_sharpness_witnesses_fin`: concrete `2 × 2` equivalence/non-equivalence,
  color-preservation, and ternary-entry sharpness witnesses over `ℤ`.
- `Matrix.WeighingDesign.signedPermAction`, `Matrix.weighingDesign_signedPermAction_iff`,
  `Matrix.WeighingDesign.of_signedPermEquiv`, `Matrix.IsWeighingMatrix.signedPermAction`,
  `Matrix.isWeighingMatrix_signedPermAction_iff`, `Matrix.IsWeighingMatrix.of_signedPermEquiv`:
  invariance of weighing designs and weighing matrices under signed permutation actions.
-/

@[expose] public section

namespace Matrix

/-! ### Section 1: Boolean Sign Factors -/

section SignedFactor

variable {R : Type*} [Ring R]

/-- Sign factor in a ring `R` associated with a Boolean flag: `1` for `false` and `-1` for
`true`. -/
def signedFactor (b : Bool) : R := if b then -1 else 1

/-- Definitional unfolding of `Matrix.signedFactor`. -/
theorem signedFactor_def (b : Bool) : (signedFactor b : R) = if b then -1 else 1 := rfl

/-- Evaluating `Matrix.signedFactor` at `false` gives `1`. -/
@[simp, grind =]
theorem signedFactor_false : (signedFactor false : R) = 1 := rfl

/-- Evaluating `Matrix.signedFactor` at `true` gives `-1`. -/
@[simp, grind =]
theorem signedFactor_true : (signedFactor true : R) = -1 := rfl

/-- Every `Matrix.signedFactor` squares to `1`. -/
@[simp, grind =]
theorem signedFactor_sq (b : Bool) : (signedFactor b : R) ^ 2 = 1 := by cases b <;> simp

/-- Negating the Boolean argument negates `Matrix.signedFactor`. -/
@[simp, grind =]
theorem signedFactor_not (b : Bool) : (signedFactor (!b) : R) = -signedFactor b := by
  cases b <;> simp

/-- Any two `Matrix.signedFactor` values commute in an arbitrary ring. -/
theorem signedFactor_comm (b₁ b₂ : Bool) :
    (signedFactor b₁ : R) * signedFactor b₂ = signedFactor b₂ * signedFactor b₁ := by
  cases b₁ <;> cases b₂ <;> simp

/-- Product of two `Matrix.signedFactor` values expressed via Boolean `xor`. -/
theorem signedFactor_mul_signedFactor (b₁ b₂ : Bool) :
    (signedFactor b₁ : R) * signedFactor b₂ = signedFactor (xor b₁ b₂) := by
  cases b₁ <;> cases b₂ <;> simp

/-- `Matrix.signedFactor` converts Boolean `xor` into ring multiplication. -/
theorem signedFactor_xor (b₁ b₂ : Bool) :
    (signedFactor (xor b₁ b₂) : R) = signedFactor b₁ * signedFactor b₂ :=
  (signedFactor_mul_signedFactor b₁ b₂).symm

/-- When `1 ≠ -1` in `R`, `Matrix.signedFactor b = 1` if and only if `b = false`. -/
theorem signedFactor_eq_one_iff (h1n1 : (1 : R) ≠ -1) (b : Bool) :
    (signedFactor b : R) = 1 ↔ b = false := by
  cases b
  · simp
  · simp only [signedFactor_true, Bool.true_eq_false, iff_false]; exact h1n1.symm

/-- When `1 ≠ -1` in `R`, `Matrix.signedFactor b = -1` if and only if `b = true`. -/
theorem signedFactor_eq_neg_one_iff (h1n1 : (1 : R) ≠ -1) (b : Bool) :
    (signedFactor b : R) = -1 ↔ b = true := by
  cases b
  · simp only [signedFactor_false, Bool.false_eq_true, iff_false]; exact h1n1
  · simp

/-- When `1 ≠ -1` in `R`, `Matrix.signedFactor` is injective. -/
theorem signedFactor_injective (h1n1 : (1 : R) ≠ -1) :
    Function.Injective (signedFactor (R := R)) := by
  intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp_all [h1n1.symm]

/-- In a ring with `NeZero (1 : R)`, `Matrix.signedFactor b` is nonzero. -/
theorem signedFactor_ne_zero [NeZero (1 : R)] (b : Bool) : (signedFactor b : R) ≠ 0 := by
  cases b
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

end SignedFactor

/-! ### Section 2: Signed Permutation Action -/

section SignedPermAction

variable {m₁ m₂ m₃ n₁ n₂ n₃ R : Type*} [Ring R]

/-- Signed permutation action on matrices over a ring `R`: permutes rows by `eR`, permutes
columns by `eC`, and scales row `i` by `signedFactor (sR i)` and column `j` by
`signedFactor (sC j)`. -/
def signedPermAction (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool)
    (M : Matrix m₁ n₁ R) : Matrix m₂ n₂ R :=
  Matrix.of fun i j ↦ signedFactor (sR i) * signedFactor (sC j) * M (eR.symm i) (eC.symm j)

/-- Definitional unfolding of `Matrix.signedPermAction`. -/
theorem signedPermAction_def (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool)
    (M : Matrix m₁ n₁ R) :
    signedPermAction eR eC sR sC M =
      Matrix.of fun i j ↦
        signedFactor (sR i) * signedFactor (sC j) * M (eR.symm i) (eC.symm j) := rfl

/-- Entrywise evaluation of `Matrix.signedPermAction`. -/
@[simp, grind =]
theorem signedPermAction_apply (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool)
    (M : Matrix m₁ n₁ R) (i : m₂) (j : n₂) :
    signedPermAction eR eC sR sC M i j =
      signedFactor (sR i) * signedFactor (sC j) * M (eR.symm i) (eC.symm j) := rfl

/-- Identity bijections and constant `false` signs act trivially on any matrix. -/
@[simp]
theorem signedPermAction_refl (M : Matrix m₁ n₁ R) :
    signedPermAction (Equiv.refl m₁) (Equiv.refl n₁) (fun _ ↦ false) (fun _ ↦ false) M = M := by
  ext i j; simp

private theorem signedFactor_prod_assoc (a b c d : Bool) (x : R) :
    (signedFactor a : R) * signedFactor b * (signedFactor c * signedFactor d * x) =
      signedFactor (xor a c) * signedFactor (xor b d) * x := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- Composition law for two consecutive signed permutation actions. -/
theorem signedPermAction_trans (eR₁ : m₁ ≃ m₂) (eC₁ : n₁ ≃ n₂) (sR₁ : m₂ → Bool)
    (sC₁ : n₂ → Bool) (eR₂ : m₂ ≃ m₃) (eC₂ : n₂ ≃ n₃) (sR₂ : m₃ → Bool) (sC₂ : n₃ → Bool)
    (M : Matrix m₁ n₁ R) :
    signedPermAction eR₂ eC₂ sR₂ sC₂ (signedPermAction eR₁ eC₁ sR₁ sC₁ M) =
      signedPermAction (eR₁.trans eR₂) (eC₁.trans eC₂)
        (fun i ↦ xor (sR₂ i) (sR₁ (eR₂.symm i)))
        (fun j ↦ xor (sC₂ j) (sC₁ (eC₂.symm j))) M := by
  ext i j
  simp only [signedPermAction_apply]
  exact signedFactor_prod_assoc (sR₂ i) (sC₂ j) (sR₁ (eR₂.symm i)) (sC₁ (eC₂.symm j))
    (M (eR₁.symm (eR₂.symm i)) (eC₁.symm (eC₂.symm j)))

/-- Left inverse of `Matrix.signedPermAction`. -/
theorem signedPermAction_symm (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool)
    (M : Matrix m₁ n₁ R) :
    signedPermAction eR.symm eC.symm (fun i ↦ sR (eR i)) (fun j ↦ sC (eC j))
      (signedPermAction eR eC sR sC M) = M := by
  rw [signedPermAction_trans]; ext i j; simp

/-- `Matrix.signedPermAction` preserves membership of every entry in `{-1, 0, 1}`. -/
theorem signedPermAction_entry_mem (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool)
    (sC : n₂ → Bool) (M : Matrix m₁ n₁ R)
    (hM : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) (i : m₂) (j : n₂) :
    signedPermAction eR eC sR sC M i j = -1 ∨
      signedPermAction eR eC sR sC M i j = 0 ∨
      signedPermAction eR eC sR sC M i j = 1 := by
  rcases hM (eR.symm i) (eC.symm j) with h | h | h <;>
    cases hsR : sR i <;> cases hsC : sC j <;> simp [h, hsR, hsC]

/-- Transposing commutes with `Matrix.signedPermAction` by swapping row and column data. -/
theorem signedPermAction_transpose (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool)
    (sC : n₂ → Bool) (M : Matrix m₁ n₁ R) :
    (signedPermAction eR eC sR sC M)ᵀ = signedPermAction eC eR sC sR Mᵀ := by
  ext j i; simp [signedFactor_comm]

end SignedPermAction

/-! ### Section 3: Signed Permutation Equivalence Relation -/

section SignedPermEquiv

variable {m₁ m₂ m₃ n₁ n₂ n₃ R : Type*} [Ring R]

/-- Two matrices over a ring `R` are signed-permutation equivalent if one is obtained from the
other by permuting rows and columns and scaling each row and column by `±1`. -/
def SignedPermEquiv (M₁ : Matrix m₁ n₁ R) (M₂ : Matrix m₂ n₂ R) : Prop :=
  ∃ (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool),
    signedPermAction eR eC sR sC M₁ = M₂

/-- Definitional unfolding of `Matrix.SignedPermEquiv`. -/
theorem signedPermEquiv_def (M₁ : Matrix m₁ n₁ R) (M₂ : Matrix m₂ n₂ R) :
    SignedPermEquiv M₁ M₂ =
      (∃ (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool),
        signedPermAction eR eC sR sC M₁ = M₂) := rfl

/-- Characterization of `Matrix.SignedPermEquiv`. -/
theorem signedPermEquiv_iff (M₁ : Matrix m₁ n₁ R) (M₂ : Matrix m₂ n₂ R) :
    SignedPermEquiv M₁ M₂ ↔
      ∃ (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool),
        signedPermAction eR eC sR sC M₁ = M₂ := Iff.rfl

/-- Reflexivity of `Matrix.SignedPermEquiv`. -/
@[refl]
theorem SignedPermEquiv.refl (M : Matrix m₁ n₁ R) : SignedPermEquiv M M :=
  ⟨Equiv.refl m₁, Equiv.refl n₁, fun _ ↦ false, fun _ ↦ false, signedPermAction_refl M⟩

/-- Symmetry of `Matrix.SignedPermEquiv`. -/
@[symm]
theorem SignedPermEquiv.symm {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (h : SignedPermEquiv M₁ M₂) : SignedPermEquiv M₂ M₁ := by
  rcases h with ⟨eR, eC, sR, sC, rfl⟩
  exact ⟨eR.symm, eC.symm, fun i ↦ sR (eR i), fun j ↦ sC (eC j),
    signedPermAction_symm eR eC sR sC M₁⟩

/-- Transitivity of `Matrix.SignedPermEquiv`. -/
@[trans]
theorem SignedPermEquiv.trans {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    {M₃ : Matrix m₃ n₃ R} (h₁₂ : SignedPermEquiv M₁ M₂) (h₂₃ : SignedPermEquiv M₂ M₃) :
    SignedPermEquiv M₁ M₃ := by
  rcases h₁₂ with ⟨eR₁, eC₁, sR₁, sC₁, rfl⟩
  rcases h₂₃ with ⟨eR₂, eC₂, sR₂, sC₂, rfl⟩
  exact ⟨eR₁.trans eR₂, eC₁.trans eC₂,
    fun i ↦ xor (sR₂ i) (sR₁ (eR₂.symm i)), fun j ↦ xor (sC₂ j) (sC₁ (eC₂.symm j)),
    (signedPermAction_trans eR₁ eC₁ sR₁ sC₁ eR₂ eC₂ sR₂ sC₂ M₁).symm⟩

/-- Signed-permutation equivalence preserves membership of all entries in `{-1, 0, 1}`. -/
theorem SignedPermEquiv.entry_mem {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (h : SignedPermEquiv M₁ M₂)
    (hM₁ : ∀ i j, M₁ i j = -1 ∨ M₁ i j = 0 ∨ M₁ i j = 1) (i : m₂) (j : n₂) :
    M₂ i j = -1 ∨ M₂ i j = 0 ∨ M₂ i j = 1 := by
  rcases h with ⟨eR, eC, sR, sC, rfl⟩
  exact signedPermAction_entry_mem eR eC sR sC M₁ hM₁ i j

/-- Signed-permutation equivalence is preserved under matrix transposition. -/
theorem SignedPermEquiv.transpose {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (h : SignedPermEquiv M₁ M₂) : SignedPermEquiv M₁ᵀ M₂ᵀ := by
  rcases h with ⟨eR, eC, sR, sC, rfl⟩
  exact ⟨eC, eR, sC, sR, (signedPermAction_transpose eR eC sR sC M₁).symm⟩

end SignedPermEquiv

/-- `Matrix.SignedPermEquiv` is an equivalence relation on `Matrix m n R`. -/
theorem equivalence_signedPermEquiv (m n R : Type*) [Ring R] :
    Equivalence (fun M₁ M₂ : Matrix m n R ↦ SignedPermEquiv M₁ M₂) where
  refl := SignedPermEquiv.refl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-! ### Section 4: Vertex-Colored Signed Auxiliary Graph -/

section AuxiliaryGraph

/-- Vertex type `(m × Bool) ⊕ (n × Bool)` of the signed auxiliary graph of an `m × n` matrix,
containing two signed copies of every row index and two signed copies of every column index. -/
abbrev SignedGraphVertex (m n : Type*) : Type _ := (m × Bool) ⊕ (n × Bool)

/-- Canonical two-coloring of `Matrix.SignedGraphVertex m n`, assigning `false` to row vertices
and `true` to column vertices. -/
def signedGraphColor {m n : Type*} : SignedGraphVertex m n → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

/-- Row vertices have color `false`. -/
@[simp, grind =]
theorem signedGraphColor_inl {m n : Type*} (p : m × Bool) :
    signedGraphColor (Sum.inl p : SignedGraphVertex m n) = false := rfl

/-- Column vertices have color `true`. -/
@[simp, grind =]
theorem signedGraphColor_inr {m n : Type*} (q : n × Bool) :
    signedGraphColor (Sum.inr q : SignedGraphVertex m n) = true := rfl

/-- The signed auxiliary simple graph associated with an `m × n` matrix `M` over a ring `R`:
- two row vertices `(i₁, s₁)` and `(i₂, s₂)` are adjacent iff `i₁ = i₂` and `s₁ ≠ s₂`;
- two column vertices `(j₁, t₁)` and `(j₂, t₂)` are adjacent iff `j₁ = j₂` and `t₁ ≠ t₂`;
- a row vertex `(i, s)` and a column vertex `(j, t)` are adjacent iff
  `M i j = signedFactor s * signedFactor t`. -/
def signedBipartiteAuxGraph {m n R : Type*} [Ring R] (M : Matrix m n R) :
    SimpleGraph (SignedGraphVertex m n) where
  Adj
    | Sum.inl (i₁, s₁), Sum.inl (i₂, s₂) => i₁ = i₂ ∧ s₁ ≠ s₂
    | Sum.inr (j₁, t₁), Sum.inr (j₂, t₂) => j₁ = j₂ ∧ t₁ ≠ t₂
    | Sum.inl (i, s), Sum.inr (j, t) => M i j = signedFactor s * signedFactor t
    | Sum.inr (j, t), Sum.inl (i, s) => M i j = signedFactor s * signedFactor t
  symm := ⟨by
    intro u v huv
    rcases u with ⟨i₁, s₁⟩ | ⟨j₁, t₁⟩ <;> rcases v with ⟨i₂, s₂⟩ | ⟨j₂, t₂⟩
    · exact ⟨huv.1.symm, huv.2.symm⟩
    · exact huv
    · exact huv
    · exact ⟨huv.1.symm, huv.2.symm⟩⟩
  loopless := ⟨by
    intro u hu
    rcases u with ⟨i, s⟩ | ⟨j, t⟩ <;> exact hu.2 rfl⟩

/-- Adjacency between two row vertices in `Matrix.signedBipartiteAuxGraph`. -/
@[simp, grind =]
theorem signedBipartiteAuxGraph_adj_inl_inl {m n R : Type*} [Ring R] (M : Matrix m n R)
    (i₁ i₂ : m) (s₁ s₂ : Bool) :
    (signedBipartiteAuxGraph M).Adj (Sum.inl (i₁, s₁)) (Sum.inl (i₂, s₂)) ↔
      i₁ = i₂ ∧ s₁ ≠ s₂ := Iff.rfl

/-- Adjacency between two column vertices in `Matrix.signedBipartiteAuxGraph`. -/
@[simp, grind =]
theorem signedBipartiteAuxGraph_adj_inr_inr {m n R : Type*} [Ring R] (M : Matrix m n R)
    (j₁ j₂ : n) (t₁ t₂ : Bool) :
    (signedBipartiteAuxGraph M).Adj (Sum.inr (j₁, t₁)) (Sum.inr (j₂, t₂)) ↔
      j₁ = j₂ ∧ t₁ ≠ t₂ := Iff.rfl

/-- Adjacency from a row vertex to a column vertex in `Matrix.signedBipartiteAuxGraph`. -/
@[simp, grind =]
theorem signedBipartiteAuxGraph_adj_inl_inr {m n R : Type*} [Ring R] (M : Matrix m n R)
    (i : m) (s : Bool) (j : n) (t : Bool) :
    (signedBipartiteAuxGraph M).Adj (Sum.inl (i, s)) (Sum.inr (j, t)) ↔
      M i j = signedFactor s * signedFactor t := Iff.rfl

/-- Adjacency from a column vertex to a row vertex in `Matrix.signedBipartiteAuxGraph`. -/
@[simp, grind =]
theorem signedBipartiteAuxGraph_adj_inr_inl {m n R : Type*} [Ring R] (M : Matrix m n R)
    (j : n) (t : Bool) (i : m) (s : Bool) :
    (signedBipartiteAuxGraph M).Adj (Sum.inr (j, t)) (Sum.inl (i, s)) ↔
      M i j = signedFactor s * signedFactor t := Iff.rfl

/-- The two signed copies `(i, false)` and `(i, true)` of row `i` form an edge. -/
theorem signedBipartiteAuxGraph_row_pair_adj {m n R : Type*} [Ring R] (M : Matrix m n R)
    (i : m) :
    (signedBipartiteAuxGraph M).Adj (Sum.inl (i, false)) (Sum.inl (i, true)) := by simp

/-- The two signed copies `(j, false)` and `(j, true)` of column `j` form an edge. -/
theorem signedBipartiteAuxGraph_col_pair_adj {m n R : Type*} [Ring R] (M : Matrix m n R)
    (j : n) :
    (signedBipartiteAuxGraph M).Adj (Sum.inr (j, false)) (Sum.inr (j, true)) := by simp

end AuxiliaryGraph

/-! ### Section 5: Graph-Isomorphism Characterization of Signed Equivalence -/

section GraphIsoCharacterization

private theorem signedFactor_mul_pair_eq_iff {R : Type*} [Ring R] (a b : Bool) (u v : R) :
    (signedFactor a : R) * signedFactor b * u = signedFactor a * signedFactor b * v ↔ u = v := by
  cases a <;> cases b <;> simp

private theorem signedFactor_xor_mul_xor {R : Type*} [Ring R] (a b s t : Bool) :
    (signedFactor (xor a s) : R) * signedFactor (xor b t) =
      signedFactor a * signedFactor b * (signedFactor s * signedFactor t) := by
  cases a <;> cases b <;> cases s <;> cases t <;> simp

private theorem xor_ne_xor_iff (a b c : Bool) : xor a b ≠ xor a c ↔ b ≠ c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Explicit color-preserving graph isomorphism between `signedBipartiteAuxGraph M` and
`signedBipartiteAuxGraph (signedPermAction eR eC sR sC M)`. -/
def signedPermActionGraphIso {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool)
    (M : Matrix m₁ n₁ R) :
    signedBipartiteAuxGraph M ≃g
      signedBipartiteAuxGraph (signedPermAction eR eC sR sC M) where
  toFun
    | Sum.inl (i, s) => Sum.inl (eR i, xor (sR (eR i)) s)
    | Sum.inr (j, t) => Sum.inr (eC j, xor (sC (eC j)) t)
  invFun
    | Sum.inl (i, s) => Sum.inl (eR.symm i, xor (sR i) s)
    | Sum.inr (j, t) => Sum.inr (eC.symm j, xor (sC j) t)
  left_inv v := by rcases v with ⟨i, s⟩ | ⟨j, t⟩ <;> simp
  right_inv v := by rcases v with ⟨i, s⟩ | ⟨j, t⟩ <;> simp
  map_rel_iff' {u v} := by
    rcases u with ⟨i₁, s₁⟩ | ⟨j₁, t₁⟩ <;> rcases v with ⟨i₂, s₂⟩ | ⟨j₂, t₂⟩ <;>
      simp only [Equiv.coe_fn_mk]
    · rw [signedBipartiteAuxGraph_adj_inl_inl, signedBipartiteAuxGraph_adj_inl_inl,
        eR.apply_eq_iff_eq]
      exact and_congr_right fun h ↦ by subst h; exact xor_ne_xor_iff _ _ _
    · rw [signedBipartiteAuxGraph_adj_inl_inr, signedBipartiteAuxGraph_adj_inl_inr,
        signedPermAction_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        signedFactor_xor_mul_xor, signedFactor_mul_pair_eq_iff]
    · rw [signedBipartiteAuxGraph_adj_inr_inl, signedBipartiteAuxGraph_adj_inr_inl,
        signedPermAction_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        signedFactor_xor_mul_xor, signedFactor_mul_pair_eq_iff]
    · rw [signedBipartiteAuxGraph_adj_inr_inr, signedBipartiteAuxGraph_adj_inr_inr,
        eC.apply_eq_iff_eq]
      exact and_congr_right fun h ↦ by subst h; exact xor_ne_xor_iff _ _ _

/-- `Matrix.signedPermActionGraphIso` preserves `Matrix.signedGraphColor` at every vertex. -/
@[simp]
theorem signedGraphColor_signedPermActionGraphIso {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool)
    (M : Matrix m₁ n₁ R) (v : SignedGraphVertex m₁ n₁) :
    signedGraphColor (signedPermActionGraphIso eR eC sR sC M v) = signedGraphColor v := by
  rcases v with ⟨i, s⟩ | ⟨j, t⟩ <;> rfl

/-- Forward implication of the graph-isomorphism characterization: signed-permutation equivalent
matrices have color-preservingly isomorphic auxiliary graphs over any ring `R`. -/
theorem SignedPermEquiv.exists_coloredGraphIso {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R} (h : SignedPermEquiv M₁ M₂) :
    ∃ φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂,
      ∀ v, signedGraphColor (φ v) = signedGraphColor v := by
  rcases h with ⟨eR, eC, sR, sC, rfl⟩
  exact ⟨signedPermActionGraphIso eR eC sR sC M₁,
    signedGraphColor_signedPermActionGraphIso eR eC sR sC M₁⟩

private def toRowVertex {m n : Type*} :
    {v : SignedGraphVertex m n // signedGraphColor v = false} → m × Bool
  | ⟨Sum.inl p, _⟩ => p
  | ⟨Sum.inr _, h⟩ => absurd h (by simp)

private theorem inl_toRowVertex {m n : Type*} (v : SignedGraphVertex m n)
    (hv : signedGraphColor v = false) : Sum.inl (toRowVertex ⟨v, hv⟩) = v := by
  rcases v with p | q
  · rfl
  · exact absurd hv (by simp)

private def toColVertex {m n : Type*} :
    {v : SignedGraphVertex m n // signedGraphColor v = true} → n × Bool
  | ⟨Sum.inr q, _⟩ => q
  | ⟨Sum.inl _, h⟩ => absurd h (by simp)

private theorem inr_toColVertex {m n : Type*} (v : SignedGraphVertex m n)
    (hv : signedGraphColor v = true) : Sum.inr (toColVertex ⟨v, hv⟩) = v := by
  rcases v with p | q
  · exact absurd hv (by simp)
  · rfl

private theorem symm_coloredGraphIso {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂)
    (hcol : ∀ v, signedGraphColor (φ v) = signedGraphColor v) (w : SignedGraphVertex m₂ n₂) :
    signedGraphColor (φ.symm w) = signedGraphColor w := by
  rw [← hcol (φ.symm w), φ.apply_symm_apply]

private def rowVertexEquiv {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂)
    (hcol : ∀ v, signedGraphColor (φ v) = signedGraphColor v) : m₁ × Bool ≃ m₂ × Bool where
  toFun p := toRowVertex ⟨φ (Sum.inl p), (hcol (Sum.inl p)).trans (signedGraphColor_inl p)⟩
  invFun p := toRowVertex
    ⟨φ.symm (Sum.inl p), (symm_coloredGraphIso φ hcol (Sum.inl p)).trans (signedGraphColor_inl p)⟩
  left_inv p := Sum.inl_injective <| by
    dsimp only; rw [inl_toRowVertex, inl_toRowVertex, φ.symm_apply_apply]
  right_inv p := Sum.inl_injective <| by
    dsimp only; rw [inl_toRowVertex, inl_toRowVertex, φ.apply_symm_apply]

private def colVertexEquiv {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂)
    (hcol : ∀ v, signedGraphColor (φ v) = signedGraphColor v) : n₁ × Bool ≃ n₂ × Bool where
  toFun q := toColVertex ⟨φ (Sum.inr q), (hcol (Sum.inr q)).trans (signedGraphColor_inr q)⟩
  invFun q := toColVertex
    ⟨φ.symm (Sum.inr q), (symm_coloredGraphIso φ hcol (Sum.inr q)).trans (signedGraphColor_inr q)⟩
  left_inv q := Sum.inr_injective <| by
    dsimp only; rw [inr_toColVertex, inr_toColVertex, φ.symm_apply_apply]
  right_inv q := Sum.inr_injective <| by
    dsimp only; rw [inr_toColVertex, inr_toColVertex, φ.apply_symm_apply]

private theorem prod_bool_eq_xor {α : Type*} (p₀ p₁ : α × Bool)
    (h1 : p₀.1 = p₁.1) (h2 : p₀.2 ≠ p₁.2) : p₁ = (p₀.1, xor p₀.2 true) := by
  ext
  · exact h1.symm
  · cases hb : p₀.2 <;> simp_all

private theorem rowVertexEquiv_apply {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂)
    (hcol : ∀ v, signedGraphColor (φ v) = signedGraphColor v) (i : m₁) (s : Bool) :
    rowVertexEquiv φ hcol (i, s) =
      ((rowVertexEquiv φ hcol (i, false)).1, xor (rowVertexEquiv φ hcol (i, false)).2 s) := by
  have hadj : (signedBipartiteAuxGraph M₂).Adj
      (Sum.inl (rowVertexEquiv φ hcol (i, false)))
      (Sum.inl (rowVertexEquiv φ hcol (i, true))) := by
    dsimp only [rowVertexEquiv, Equiv.coe_fn_mk]
    rw [inl_toRowVertex, inl_toRowVertex, φ.map_rel_iff]
    exact signedBipartiteAuxGraph_row_pair_adj M₁ i
  obtain ⟨h1, h2⟩ := (signedBipartiteAuxGraph_adj_inl_inl M₂ _ _ _ _).mp hadj
  cases s
  · ext <;> simp
  · exact prod_bool_eq_xor _ _ h1 h2

private theorem colVertexEquiv_apply {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂)
    (hcol : ∀ v, signedGraphColor (φ v) = signedGraphColor v) (j : n₁) (t : Bool) :
    colVertexEquiv φ hcol (j, t) =
      ((colVertexEquiv φ hcol (j, false)).1, xor (colVertexEquiv φ hcol (j, false)).2 t) := by
  have hadj : (signedBipartiteAuxGraph M₂).Adj
      (Sum.inr (colVertexEquiv φ hcol (j, false)))
      (Sum.inr (colVertexEquiv φ hcol (j, true))) := by
    dsimp only [colVertexEquiv, Equiv.coe_fn_mk]
    rw [inr_toColVertex, inr_toColVertex, φ.map_rel_iff]
    exact signedBipartiteAuxGraph_col_pair_adj M₁ j
  obtain ⟨h1, h2⟩ := (signedBipartiteAuxGraph_adj_inr_inr M₂ _ _ _ _).mp hadj
  cases t
  · ext <;> simp
  · exact prod_bool_eq_xor _ _ h1 h2

private theorem pairEquiv_left_inv {α β : Type*} (e : α × Bool ≃ β × Bool)
    (he : ∀ a s, e (a, s) = ((e (a, false)).1, xor (e (a, false)).2 s)) (a : α) :
    (e.symm ((e (a, false)).1, false)).1 = a := by
  cases hb : (e (a, false)).2
  · have h : ((e (a, false)).1, false) = e (a, false) := by simpa [hb] using (he a false).symm
    rw [h, Equiv.symm_apply_apply]
  · have h : ((e (a, false)).1, false) = e (a, true) := by simpa [hb] using (he a true).symm
    rw [h, Equiv.symm_apply_apply]

private def pairEquivToIndexEquiv {α β : Type*} (e : α × Bool ≃ β × Bool)
    (he : ∀ a s, e (a, s) = ((e (a, false)).1, xor (e (a, false)).2 s))
    (he' : ∀ b s, e.symm (b, s) = ((e.symm (b, false)).1, xor (e.symm (b, false)).2 s)) :
    α ≃ β where
  toFun a := (e (a, false)).1
  invFun b := (e.symm (b, false)).1
  left_inv a := pairEquiv_left_inv e he a
  right_inv b := pairEquiv_left_inv e.symm he' b

private theorem eq_of_mem_ternary_iff {R : Type*} [Ring R]
    (h01 : (1 : R) ≠ 0) (h1n1 : (1 : R) ≠ -1) {a b : R}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hpos : a = 1 ↔ b = 1) (hneg : a = -1 ↔ b = -1) : a = b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · rfl
  · exact absurd (neg_eq_zero.mp (hneg.mp rfl).symm) h01
  · exact absurd (hneg.mp rfl) h1n1
  · exact absurd (neg_eq_zero.mp (hneg.mpr rfl).symm) h01
  · rfl
  · exact absurd (hpos.mpr rfl).symm h01
  · exact absurd (hpos.mp rfl).symm h1n1
  · exact absurd (hpos.mp rfl).symm h01
  · rfl

/-- Backward implication of the graph-isomorphism characterization: if `1 ≠ 0` and `1 ≠ -1` in
`R` and `M₁`, `M₂` have entries in `{-1, 0, 1}`, then any color-preserving graph isomorphism
between their auxiliary graphs induces a signed-permutation equivalence `SignedPermEquiv M₁ M₂`. -/
theorem signedPermEquiv_of_coloredGraphIso {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    (h01 : (1 : R) ≠ 0) (h1n1 : (1 : R) ≠ -1)
    {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (hM₁ : ∀ i j, M₁ i j = -1 ∨ M₁ i j = 0 ∨ M₁ i j = 1)
    (hM₂ : ∀ i j, M₂ i j = -1 ∨ M₂ i j = 0 ∨ M₂ i j = 1)
    (φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂)
    (hcol : ∀ v, signedGraphColor (φ v) = signedGraphColor v) :
    SignedPermEquiv M₁ M₂ := by
  have hsymmR : ∀ p, (rowVertexEquiv φ hcol).symm p =
      rowVertexEquiv φ.symm (symm_coloredGraphIso φ hcol) p := fun _ ↦ rfl
  have hsymmC : ∀ q, (colVertexEquiv φ hcol).symm q =
      colVertexEquiv φ.symm (symm_coloredGraphIso φ hcol) q := fun _ ↦ rfl
  let eR : m₁ ≃ m₂ := pairEquivToIndexEquiv (rowVertexEquiv φ hcol)
    (rowVertexEquiv_apply φ hcol) fun i₂ s ↦ by rw [hsymmR, rowVertexEquiv_apply, ← hsymmR]
  let eC : n₁ ≃ n₂ := pairEquivToIndexEquiv (colVertexEquiv φ hcol)
    (colVertexEquiv_apply φ hcol) fun j₂ t ↦ by rw [hsymmC, colVertexEquiv_apply, ← hsymmC]
  let sR : m₂ → Bool := fun i₂ ↦ (rowVertexEquiv φ hcol (eR.symm i₂, false)).2
  let sC : n₂ → Bool := fun j₂ ↦ (colVertexEquiv φ hcol (eC.symm j₂, false)).2
  refine ⟨eR, eC, sR, sC, ?_⟩
  ext i₂ j₂
  rw [signedPermAction_apply]
  set i₁ : m₁ := eR.symm i₂
  set j₁ : n₁ := eC.symm j₂
  have hadj : ∀ s t : Bool, M₁ i₁ j₁ = signedFactor s * signedFactor t ↔
      M₂ i₂ j₂ = signedFactor (sR i₂) * signedFactor (sC j₂) *
        (signedFactor s * signedFactor t) := by
    intro s t
    have h := φ.map_rel_iff (a := Sum.inl (i₁, s)) (b := Sum.inr (j₁, t))
    rw [← inl_toRowVertex (φ (Sum.inl (i₁, s))) _, ← inr_toColVertex (φ (Sum.inr (j₁, t))) _] at h
    change (signedBipartiteAuxGraph M₂).Adj (Sum.inl (rowVertexEquiv φ hcol (i₁, s)))
      (Sum.inr (colVertexEquiv φ hcol (j₁, t))) ↔ _ at h
    rw [rowVertexEquiv_apply, colVertexEquiv_apply] at h
    change (signedBipartiteAuxGraph M₂).Adj (Sum.inl (eR i₁, xor (sR i₂) s))
      (Sum.inr (eC j₁, xor (sC j₂) t)) ↔ _ at h
    rw [eR.apply_symm_apply, eC.apply_symm_apply] at h
    simpa [signedFactor_xor_mul_xor] using h.symm
  have ha := signedPermAction_entry_mem eR eC sR sC M₁ hM₁ i₂ j₂
  rw [signedPermAction_apply] at ha
  have hpos : signedFactor (sR i₂) * signedFactor (sC j₂) * M₁ i₁ j₁ = 1 ↔ M₂ i₂ j₂ = 1 := by
    have h := hadj (sR i₂) (sC j₂)
    cases hsR : sR i₂ <;> cases hsC : sC j₂ <;> simp_all [neg_eq_iff_eq_neg]
  have hneg : signedFactor (sR i₂) * signedFactor (sC j₂) * M₁ i₁ j₁ = -1 ↔ M₂ i₂ j₂ = -1 := by
    have h := hadj (!(sR i₂)) (sC j₂)
    cases hsR : sR i₂ <;> cases hsC : sC j₂ <;> simp_all [neg_eq_iff_eq_neg]
  exact eq_of_mem_ternary_iff h01 h1n1 ha (hM₂ i₂ j₂) hpos hneg

/-- Auxiliary-graph characterization of signed-permutation equivalence: over any ring `R` with
`1 ≠ 0` and `1 ≠ -1`, two `{-1, 0, 1}` matrices are signed-permutation equivalent if and only if
their signed auxiliary graphs admit a color-preserving graph isomorphism. -/
theorem signedPermEquiv_iff_coloredGraphIso {m₁ m₂ n₁ n₂ R : Type*} [Ring R]
    (h01 : (1 : R) ≠ 0) (h1n1 : (1 : R) ≠ -1)
    {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (hM₁ : ∀ i j, M₁ i j = -1 ∨ M₁ i j = 0 ∨ M₁ i j = 1)
    (hM₂ : ∀ i j, M₂ i j = -1 ∨ M₂ i j = 0 ∨ M₂ i j = 1) :
    SignedPermEquiv M₁ M₂ ↔
      ∃ φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂,
        ∀ v, signedGraphColor (φ v) = signedGraphColor v :=
  ⟨SignedPermEquiv.exists_coloredGraphIso, fun ⟨φ, hcol⟩ ↦
    signedPermEquiv_of_coloredGraphIso h01 h1n1 hM₁ hM₂ φ hcol⟩

/-- Characteristic-zero specialization of `Matrix.signedPermEquiv_iff_coloredGraphIso`. -/
theorem signedPermEquiv_iff_coloredGraphIso_of_charZero {m₁ m₂ n₁ n₂ R : Type*}
    [Ring R] [CharZero R] {M₁ : Matrix m₁ n₁ R} {M₂ : Matrix m₂ n₂ R}
    (hM₁ : ∀ i j, M₁ i j = -1 ∨ M₁ i j = 0 ∨ M₁ i j = 1)
    (hM₂ : ∀ i j, M₂ i j = -1 ∨ M₂ i j = 0 ∨ M₂ i j = 1) :
    SignedPermEquiv M₁ M₂ ↔
      ∃ φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂,
        ∀ v, signedGraphColor (φ v) = signedGraphColor v := by
  have h01 : (1 : R) ≠ 0 := by simp
  have h1n1 : (1 : R) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : R) = 0 := by
      rw [← one_add_one_eq_two, Nat.cast_add, Nat.cast_one]
      conv_rhs => rw [← add_neg_cancel (1 : R)]
      rw [← h]
    exact (Nat.cast_ne_zero (R := R)).mpr (by decide : 2 ≠ 0) h2
  exact signedPermEquiv_iff_coloredGraphIso h01 h1n1 hM₁ hM₂

end GraphIsoCharacterization

/-! ### Section 6: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete `2 × 2` witnesses over `ℤ` for signed-permutation equivalence and non-equivalence
together with their color-preserving auxiliary graph characterization. -/
theorem exists_signedPermEquiv_and_not_fin2_witnesses :
    (∃ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ, SignedPermEquiv M₁ M₂ ∧
      ∃ φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂,
        ∀ v, signedGraphColor (φ v) = signedGraphColor v) ∧
    (∃ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ, ¬ SignedPermEquiv M₁ M₂ ∧
      ¬ ∃ φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂,
        ∀ v, signedGraphColor (φ v) = signedGraphColor v) := by
  let M₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let M₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
  let sR : Fin 2 → Bool := fun i ↦ decide (i = 1)
  let sC : Fin 2 → Bool := fun j ↦ decide (j = 0)
  have hsp : SignedPermEquiv M₁ (signedPermAction (Equiv.swap 0 1) (Equiv.refl (Fin 2)) sR sC M₁) :=
    ⟨Equiv.swap 0 1, Equiv.refl (Fin 2), sR, sC, rfl⟩
  have hM₁ : ∀ i j, M₁ i j = -1 ∨ M₁ i j = 0 ∨ M₁ i j = 1 := fun i j ↦ by
    by_cases h : i = j <;> simp [M₁, h]
  have hM₂ : ∀ i j, M₂ i j = -1 ∨ M₂ i j = 0 ∨ M₂ i j = 1 := fun _ _ ↦ Or.inr (Or.inr rfl)
  have hnot : ¬ SignedPermEquiv M₁ M₂ := by
    rintro ⟨eR, eC, sR', sC', h⟩
    by_cases heq : eR.symm 0 = eC.symm 0
    · have hne : eR.symm 0 ≠ eC.symm 1 := heq ▸ eC.symm.injective.ne (by decide)
      have h01 := congrFun (congrFun h 0) 1
      simp [M₁, M₂, hne] at h01
    · have h00 := congrFun (congrFun h 0) 0
      simp [M₁, M₂, heq] at h00
  refine ⟨⟨M₁, _, hsp, hsp.exists_coloredGraphIso⟩, ⟨M₁, M₂, hnot, ?_⟩⟩
  rwa [← signedPermEquiv_iff_coloredGraphIso_of_charZero hM₁ hM₂]

/-- Sharpness witness for color preservation and entry bounds: transposing `1 × 2` to `2 × 1`
yields isomorphic uncolored graphs without signed equivalence, and the `1 × 1` integer matrices
with entries `2` and `3` yield color-preservingly isomorphic graphs without signed equivalence. -/
theorem exists_sharpness_witnesses_fin :
    (∃ (M₁ : Matrix (Fin 1) (Fin 2) ℤ) (M₂ : Matrix (Fin 2) (Fin 1) ℤ),
      Nonempty (signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂) ∧
      ¬ SignedPermEquiv M₁ M₂) ∧
    (∃ M₁ M₂ : Matrix (Fin 1) (Fin 1) ℤ,
      (∃ φ : signedBipartiteAuxGraph M₁ ≃g signedBipartiteAuxGraph M₂,
        ∀ v, signedGraphColor (φ v) = signedGraphColor v) ∧
      ¬ SignedPermEquiv M₁ M₂) := by
  refine ⟨?_, ?_⟩
  · let M₁ : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
    let M₂ : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1
    refine ⟨M₁, M₂, ⟨⟨Equiv.sumComm _ _, fun {u v} ↦ ?_⟩⟩, fun ⟨eR, _⟩ ↦ ?_⟩
    · rcases u with ⟨i₁, s₁⟩ | ⟨j₁, t₁⟩ <;> rcases v with ⟨i₂, s₂⟩ | ⟨j₂, t₂⟩ <;>
        simp [M₁, M₂, signedFactor_comm]
    · have h := Fintype.card_congr eR; simp at h
  · let M₁ : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 2
    let M₂ : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 3
    refine ⟨M₁, M₂, ⟨⟨Equiv.refl _, fun {u v} ↦ ?_⟩, fun _ ↦ rfl⟩, fun ⟨eR, eC, sR, sC, h⟩ ↦ ?_⟩
    · rcases u with ⟨i₁, s₁⟩ | ⟨j₁, t₁⟩ <;> rcases v with ⟨i₂, s₂⟩ | ⟨j₂, t₂⟩ <;> simp
      · cases s₁ <;> cases t₂ <;> simp [M₁, M₂]
      · cases t₁ <;> cases s₂ <;> simp [M₁, M₂]
    · have h00 := congrFun (congrFun h 0) 0
      cases hsR : sR 0 <;> cases hsC : sC 0 <;> simp [M₁, M₂, hsR, hsC] at h00

end Witnesses

/-! ### Section 7: Preservation of Weighing Designs and Weighing Matrices -/

section Preservation

private lemma card_filter_signed_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [CommRing R] (e : α ≃ β) (s : β → Bool) (f : α → R)
    (P : R → Prop) [DecidablePred (fun a ↦ P (f a))]
    [DecidablePred (fun b ↦ P (signedFactor (s b) * f (e.symm b)))]
    (hP : ∀ x : R, P (-x) ↔ P x) :
    (Finset.univ.filter fun b ↦ P (signedFactor (s b) * f (e.symm b))).card =
      (Finset.univ.filter fun a ↦ P (f a)).card := by
  simp only [Finset.card_filter]
  refine Fintype.sum_equiv e.symm _ _ fun b ↦ ?_
  have hiff : P (signedFactor (s b) * f (e.symm b)) ↔ P (f (e.symm b)) := by
    cases hs : s b
    · simp
    · simpa [signedFactor_true] using hP (f (e.symm b))
  simp [hiff]

/-- The signed permutation action preserves `Matrix.WeighingDesign`. -/
theorem WeighingDesign.signedPermAction {m₁ m₂ n₁ n₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁]
    [DecidableEq n₂] [CommRing R] [DecidableEq R]
    (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool)
    {W : Matrix m₁ n₁ R} {k : ℕ} (hW : W.WeighingDesign k) :
    (Matrix.signedPermAction eR eC sR sC W).WeighingDesign k where
  entry_mem := signedPermAction_entry_mem eR eC sR sC _ hW.entry_mem
  col_weight j := by
    have h1 : (Finset.univ.filter fun i ↦
        Matrix.signedPermAction eR eC sR sC W i j ≠ 0).card =
        (Finset.univ.filter fun i ↦
          signedFactor (sR i) * (signedFactor (sC j) * W (eR.symm i) (eC.symm j)) ≠ 0).card := by
      simp only [signedPermAction_apply, mul_assoc]
    have h2 := card_filter_signed_equiv eR sR
      (fun i ↦ signedFactor (sC j) * W i (eC.symm j)) (fun x ↦ x ≠ 0)
      (fun x ↦ by simp)
    have h3 : (Finset.univ.filter fun i ↦
        signedFactor (sC j) * W i (eC.symm j) ≠ 0).card =
        (Finset.univ.filter fun i ↦ W i (eC.symm j) ≠ 0).card := by
      congr 1
      ext i
      cases sC j <;> simp
    exact h1.trans (h2.trans (h3.trans (hW.col_weight (eC.symm j))))
  row_zeros_le i := by
    have h1 : (Finset.univ.filter fun j ↦
        Matrix.signedPermAction eR eC sR sC W i j = 0).card =
        (Finset.univ.filter fun j ↦
          signedFactor (sC j) * (signedFactor (sR i) * W (eR.symm i) (eC.symm j)) = 0).card := by
      simp only [signedPermAction_apply, mul_comm (signedFactor (sC _)), mul_assoc]
    have h2 := card_filter_signed_equiv eC sC
      (fun j ↦ signedFactor (sR i) * W (eR.symm i) j) (fun x ↦ x = 0)
      (fun x ↦ by simp)
    have h3 : (Finset.univ.filter fun j ↦
        signedFactor (sR i) * W (eR.symm i) j = 0).card =
        (Finset.univ.filter fun j ↦ W (eR.symm i) j = 0).card := by
      congr 1
      ext j
      cases sR i <;> simp
    rw [← Fintype.card_congr eR]
    exact (h1.trans (h2.trans h3)).trans_le (hW.row_zeros_le (eR.symm i))
  transpose_mul := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, transpose_apply, signedPermAction_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hterm : ∀ i : m₂,
        (signedFactor (sR i) * signedFactor (sC j₁) * W (eR.symm i) (eC.symm j₁)) *
          (signedFactor (sR i) * signedFactor (sC j₂) * W (eR.symm i) (eC.symm j₂)) =
        signedFactor (sC j₁) * signedFactor (sC j₂) *
          (W (eR.symm i) (eC.symm j₁) * W (eR.symm i) (eC.symm j₂)) := fun i ↦ by
      cases sR i <;> simp <;> ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum : (∑ i : m₂, W (eR.symm i) (eC.symm j₁) * W (eR.symm i) (eC.symm j₂)) =
        ∑ x : m₁, W x (eC.symm j₁) * W x (eC.symm j₂) :=
      Fintype.sum_equiv eR.symm _ _ fun _ ↦ rfl
    rw [hsum]
    by_cases hj : j₁ = j₂
    · subst hj
      have hself : ∑ x : m₁, W x (eC.symm j₁) * W x (eC.symm j₁) = (k : R) := by
        simpa [Matrix.mul_apply] using congr($hW.transpose_mul (eC.symm j₁) (eC.symm j₁))
      rw [hself]
      cases sC j₁ <;> simp [mul_comm]
    · have hne : eC.symm j₁ ≠ eC.symm j₂ := eC.symm.injective.ne hj
      have horth : ∑ x : m₁, W x (eC.symm j₁) * W x (eC.symm j₂) = 0 := by
        simpa [Matrix.mul_apply, hne] using congr($hW.transpose_mul (eC.symm j₁) (eC.symm j₂))
      rw [horth, mul_zero]
      simp [hj]

/-- Signed permutation action preserves `Matrix.WeighingDesign` iff the original matrix is one. -/
@[simp]
theorem weighingDesign_signedPermAction_iff {m₁ m₂ n₁ n₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁]
    [DecidableEq n₂] [CommRing R] [DecidableEq R]
    (eR : m₁ ≃ m₂) (eC : n₁ ≃ n₂) (sR : m₂ → Bool) (sC : n₂ → Bool)
    (W : Matrix m₁ n₁ R) (k : ℕ) :
    (Matrix.signedPermAction eR eC sR sC W).WeighingDesign k ↔ W.WeighingDesign k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.signedPermAction eR eC sR sC⟩
  have hback := h.signedPermAction eR.symm eC.symm (fun i ↦ sR (eR i)) (fun j ↦ sC (eC j))
  simpa [signedPermAction_symm] using hback

/-- Signed permutation equivalence preserves `Matrix.WeighingDesign`. -/
theorem WeighingDesign.of_signedPermEquiv {m₁ m₂ n₁ n₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [Fintype n₁] [Fintype n₂] [DecidableEq m₁] [DecidableEq m₂] [DecidableEq n₁]
    [DecidableEq n₂] [CommRing R] [DecidableEq R]
    {W₁ : Matrix m₁ n₁ R} {W₂ : Matrix m₂ n₂ R} {k : ℕ}
    (heq : SignedPermEquiv W₁ W₂) (hW₁ : W₁.WeighingDesign k) :
    W₂.WeighingDesign k := by
  rcases heq with ⟨eR, eC, sR, sC, rfl⟩
  exact hW₁.signedPermAction eR eC sR sC

/-- The signed permutation action preserves `Matrix.IsWeighingMatrix`. -/
theorem IsWeighingMatrix.signedPermAction {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [Ring R]
    (eR : n₁ ≃ n₂) (eC : n₁ ≃ n₂) (sR : n₂ → Bool) (sC : n₂ → Bool)
    {W : Matrix n₁ n₁ R} {k : ℕ} (hW : W.IsWeighingMatrix k) :
    (Matrix.signedPermAction eR eC sR sC W).IsWeighingMatrix k := by
  refine ⟨signedPermAction_entry_mem eR eC sR sC _ hW.apply_mem, ?_⟩
  ext i₁ i₂
  simp only [Matrix.mul_apply, transpose_apply, signedPermAction_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ j : n₂,
      (signedFactor (sR i₁) * signedFactor (sC j) * W (eR.symm i₁) (eC.symm j)) *
        (signedFactor (sR i₂) * signedFactor (sC j) * W (eR.symm i₂) (eC.symm j)) =
      signedFactor (sR i₁) *
        ((W (eR.symm i₁) (eC.symm j) * W (eR.symm i₂) (eC.symm j)) *
          signedFactor (sR i₂)) := fun j ↦ by
    cases sR i₁ <;> cases sR i₂ <;> cases sC j <;> simp
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsum : (∑ j : n₂, W (eR.symm i₁) (eC.symm j) * W (eR.symm i₂) (eC.symm j)) =
      (W * Wᵀ) (eR.symm i₁) (eR.symm i₂) := by
    rw [Matrix.mul_apply]
    simp only [transpose_apply]
    exact Fintype.sum_equiv eC.symm _ _ fun _ ↦ rfl
  rw [hsum, hW.mul_transpose, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hi : i₁ = i₂
  · subst hi
    cases sR i₁ <;> simp
  · have hne : eR.symm i₁ ≠ eR.symm i₂ := eR.symm.injective.ne hi
    simp [hi, hne]

/-- Signed permutation action preserves `Matrix.IsWeighingMatrix` iff the original is one. -/
theorem isWeighingMatrix_signedPermAction_iff {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [Ring R]
    (eR : n₁ ≃ n₂) (eC : n₁ ≃ n₂) (sR : n₂ → Bool) (sC : n₂ → Bool)
    (W : Matrix n₁ n₁ R) (k : ℕ) :
    (Matrix.signedPermAction eR eC sR sC W).IsWeighingMatrix k ↔ W.IsWeighingMatrix k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.signedPermAction eR eC sR sC⟩
  have hback := h.signedPermAction eR.symm eC.symm (fun i ↦ sR (eR i)) (fun j ↦ sC (eC j))
  simpa [signedPermAction_symm] using hback

/-- Signed permutation equivalence preserves `Matrix.IsWeighingMatrix`. -/
theorem IsWeighingMatrix.of_signedPermEquiv {n₁ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [Ring R]
    {W₁ : Matrix n₁ n₁ R} {W₂ : Matrix n₂ n₂ R} {k : ℕ}
    (heq : SignedPermEquiv W₁ W₂) (hW₁ : W₁.IsWeighingMatrix k) :
    W₂.IsWeighingMatrix k := by
  rcases heq with ⟨eR, eC, sR, sC, rfl⟩
  exact hW₁.signedPermAction eR eC sR sC

end Preservation

end Matrix
