module

public import PaperLib.Algebra.ClusterAlgebra.WideMatrix

import Mathlib.Tactic.Ring

/-!
# Cluster Quivers, Node-Weighted Mutation, Commuting Mutations, and Quiver Folding

This module develops the combinatorial quiver dictionary for skew-symmetric and wide extended
exchange matrices, combinatorial mutation of node-weighted quivers, commuting zero-coupled matrix
mutations and order-independent `Finset` mutations, and Fomin--Shapiro--Thurston /
Felikson--Shapiro--Tumarkin quiver foldings on top of
`PaperLib.Algebra.ClusterAlgebra.WideMatrix`:

1. **Cluster quivers and skew-symmetric matrix equivalences**: `ClusterAlgebra.ClusterQuiver`
   models loopless 2-cycle-free directed multigraphs, with 2-cycle cancellation constructor
   `ClusterAlgebra.ClusterQuiver.ofRawArrows`, bundled bijections
   `ClusterAlgebra.ClusterQuiver.skewMatrixEquiv` and
   `ClusterAlgebra.ClusterQuiver.extendedMatrixEquiv`, and sign and `natAbs` characterizations.
2. **Node-weighted quivers and modified matrix mutation**: `ClusterAlgebra.NodeWeightedQuiver`
   equips an extended quiver on `K ⊕ M` (with zero frozen-to-frozen arrows) with mutable node
   weights `weight : K → ℕ`. Its combinatorial 4-step mutation
   `ClusterAlgebra.NodeWeightedQuiver.mutate` matches `ClusterAlgebra.modifiedMatrixMutation`
   (`ClusterAlgebra.NodeWeightedQuiver.toExtendedMatrix_mutate`), is involutive, and specializes at
   unit weights to `ClusterAlgebra.wideMatrixMutation`, alongside combinatorial
   `ClusterAlgebra.ClusterQuiver.mutate`.
3. **Commuting matrix mutations and composite `Finset` mutations**: Zero-coupling commutation
   `ClusterAlgebra.matrixMutation_comm`, permutation invariance
   `ClusterAlgebra.listMatrixMutation_perm`, order-independent
   `ClusterAlgebra.finsetMatrixMutation` and wide `ClusterAlgebra.wideFinsetMatrixMutation`,
   closed-form entrywise sum formulas, and involutivity.
4. **Valid quiver foldings and fiber group mutation**: `ClusterAlgebra.IsQuiverFolding`,
   order-independent involutive fiber mutation `ClusterAlgebra.ClusterQuiver.groupMutate`, and the
   non-degenerate $A_3 \to B_2$ folding witness `ClusterAlgebra.isQuiverFolding_a3Quiver`.

## Main declarations

- `ClusterAlgebra.ClusterQuiver`, `ClusterAlgebra.ClusterQuiver.ofRawArrows`,
  `ClusterAlgebra.ClusterQuiver.toMatrix`, `ClusterAlgebra.ClusterQuiver.ofMatrix`,
  `ClusterAlgebra.ClusterQuiver.skewMatrixEquiv`,
  `ClusterAlgebra.ClusterQuiver.toExtendedMatrix`,
  `ClusterAlgebra.ClusterQuiver.ofExtendedMatrix`,
  `ClusterAlgebra.ClusterQuiver.extendedMatrixEquiv`,
  `ClusterAlgebra.ClusterQuiver.mutate`
- `ClusterAlgebra.NodeWeightedQuiver`, `ClusterAlgebra.NodeWeightedQuiver.toExtendedMatrix`,
  `ClusterAlgebra.NodeWeightedQuiver.mutate`,
  `ClusterAlgebra.NodeWeightedQuiver.toExtendedMatrix_mutate`,
  `ClusterAlgebra.NodeWeightedQuiver.mutate_mutate`
- `ClusterAlgebra.listMatrixMutation`, `ClusterAlgebra.listMatrixMutation_apply`,
  `ClusterAlgebra.listMatrixMutation_perm`, `ClusterAlgebra.matrixMutation_comm`,
  `ClusterAlgebra.finsetMatrixMutation`, `ClusterAlgebra.finsetMatrixMutation_eq_foldl`,
  `ClusterAlgebra.finsetMatrixMutation_apply`,
  `ClusterAlgebra.finsetMatrixMutation_finsetMatrixMutation`,
  `ClusterAlgebra.wideFinsetMatrixMutation`, `ClusterAlgebra.wideFinsetMatrixMutation_eq_foldl`,
  `ClusterAlgebra.wideFinsetMatrixMutation_apply_inl`,
  `ClusterAlgebra.wideFinsetMatrixMutation_apply_inr`,
  `ClusterAlgebra.wideFinsetMatrixMutation_apply`,
  `ClusterAlgebra.wideFinsetMatrixMutation_wideFinsetMatrixMutation`
- `ClusterAlgebra.ClusterQuiver.mutateList`, `ClusterAlgebra.ClusterQuiver.groupMutate`,
  `ClusterAlgebra.IsQuiverFolding`, `ClusterAlgebra.IsQuiverFolding.groupMutate_eq_mutateList`,
  `ClusterAlgebra.IsQuiverFolding.groupMutate_groupMutate`,
  `ClusterAlgebra.a3Quiver`, `ClusterAlgebra.a3FoldMap`,
  `ClusterAlgebra.isQuiverFolding_a3Quiver`
-/

@[expose] public section

open Matrix TauCeti

namespace ClusterAlgebra

/-! ### 1. Cluster Quivers and Skew-Symmetric Extended Matrix Equivalences -/

/-- A *cluster quiver* on vertex type `V`: an arrow-multiplicity function `arrows : V → V → ℕ`
with no loops (`arrows v v = 0`) and no oriented 2-cycles (`arrows u v = 0 ∨ arrows v u = 0`). -/
@[ext]
structure ClusterQuiver (V : Type*) where
  /-- Multiplicity of directed arrows from `u` to `v`. -/
  arrows : V → V → ℕ
  /-- Every vertex has zero self-loops. -/
  loopless : ∀ v, arrows v v = 0
  /-- At most one of `arrows u v` and `arrows v u` is nonzero for any pair `(u, v)`. -/
  no_two_cycles : ∀ u v, arrows u v = 0 ∨ arrows v u = 0

namespace ClusterQuiver

variable {V K M : Type*}

@[simp, grind =]
theorem arrows_self (Q : ClusterQuiver V) (v : V) : Q.arrows v v = 0 :=
  Q.loopless v

/-- Positive arrow multiplicity `0 < Q.arrows u v` forces `Q.arrows v u = 0`. -/
theorem arrows_eq_zero_of_pos {Q : ClusterQuiver V} {u v : V} (h : 0 < Q.arrows u v) :
    Q.arrows v u = 0 :=
  (Q.no_two_cycles u v).resolve_left h.ne'

/-- The product of opposite arrow multiplicities in a `ClusterQuiver` vanishes. -/
@[simp, grind =]
theorem arrows_mul_arrows_eq_zero (Q : ClusterQuiver V) (u v : V) :
    Q.arrows u v * Q.arrows v u = 0 := by
  rcases Q.no_two_cycles u v with h | h <;> simp [h]

/-- Default empty `ClusterQuiver` instance on `V`. -/
instance instInhabited : Inhabited (ClusterQuiver V) :=
  ⟨⟨fun _ _ ↦ 0, fun _ ↦ rfl, fun _ _ ↦ Or.inl rfl⟩⟩

/-- Build a `ClusterQuiver` from raw arrow counts `raw : V → V → ℕ` by canceling self-loops and
oriented 2-cycles via truncated subtraction `raw u v - raw v u`. -/
def ofRawArrows (raw : V → V → ℕ) : ClusterQuiver V where
  arrows u v := raw u v - raw v u
  loopless v := Nat.sub_self (raw v v)
  no_two_cycles u v :=
    (le_total (raw u v) (raw v u)).imp Nat.sub_eq_zero_of_le Nat.sub_eq_zero_of_le

theorem ofRawArrows_def (raw : V → V → ℕ) :
    (ofRawArrows raw).arrows = fun u v ↦ raw u v - raw v u := rfl

@[simp, grind =]
theorem ofRawArrows_arrows (raw : V → V → ℕ) (u v : V) :
    (ofRawArrows raw).arrows u v = raw u v - raw v u := rfl

private lemma int_ofRawArrows_sub (raw : V → V → ℕ) (u v : V) :
    ((ofRawArrows raw).arrows u v : ℤ) - ((ofRawArrows raw).arrows v u : ℤ) =
      (raw u v : ℤ) - (raw v u : ℤ) := by
  simp only [ofRawArrows_arrows]; omega

/-- Skew-symmetric integer matrix `B` of `Q : ClusterQuiver K`, with
`B i j = (Q.arrows i j : ℤ) - (Q.arrows j i : ℤ)`. -/
def toMatrix (Q : ClusterQuiver K) : Matrix K K ℤ :=
  Matrix.of fun i j ↦ (Q.arrows i j : ℤ) - (Q.arrows j i : ℤ)

theorem toMatrix_def (Q : ClusterQuiver K) :
    Q.toMatrix = Matrix.of fun i j ↦ (Q.arrows i j : ℤ) - (Q.arrows j i : ℤ) := rfl

@[simp, grind =]
theorem toMatrix_apply (Q : ClusterQuiver K) (i j : K) :
    Q.toMatrix i j = (Q.arrows i j : ℤ) - (Q.arrows j i : ℤ) := rfl

@[simp, grind =]
theorem toMatrix_transpose (Q : ClusterQuiver K) : Q.toMatrixᵀ = -Q.toMatrix := by
  ext i j; simp [toMatrix_apply]

/-- `Q.toMatrix` is skew-symmetrized by `fun _ ↦ 1`. -/
theorem isSkewSymmetrizer_toMatrix (Q : ClusterQuiver K) :
    Q.toMatrix.IsSkewSymmetrizer (fun _ ↦ 1) :=
  ⟨fun _ ↦ zero_lt_one, fun i j ↦ by simp [toMatrix_apply]⟩

/-- Entry `(i, j)` of `Q.toMatrix` is strictly positive iff `0 < Q.arrows i j`. -/
theorem toMatrix_apply_pos_iff (Q : ClusterQuiver K) (i j : K) :
    0 < Q.toMatrix i j ↔ 0 < Q.arrows i j := by
  rw [toMatrix_apply]; rcases Q.no_two_cycles i j with h | h <;> omega

/-- Entry `(i, j)` of `Q.toMatrix` is strictly negative iff `0 < Q.arrows j i`. -/
theorem toMatrix_apply_neg_iff (Q : ClusterQuiver K) (i j : K) :
    Q.toMatrix i j < 0 ↔ 0 < Q.arrows j i := by
  rw [toMatrix_apply]; rcases Q.no_two_cycles i j with h | h <;> omega

/-- Entry `(i, j)` of `Q.toMatrix` vanishes iff there are no arrows between `i` and `j`. -/
theorem toMatrix_apply_eq_zero_iff (Q : ClusterQuiver K) (i j : K) :
    Q.toMatrix i j = 0 ↔ Q.arrows i j = 0 ∧ Q.arrows j i = 0 := by
  rw [toMatrix_apply]; rcases Q.no_two_cycles i j with h | h <;> omega

@[simp, grind =]
theorem posPart_arrows_sub (Q : ClusterQuiver V) (u v : V) :
    ((Q.arrows u v : ℤ) - (Q.arrows v u : ℤ))⁺ = (Q.arrows u v : ℤ) := by
  rw [posPart_def]; rcases Q.no_two_cycles u v with h | h <;> omega

@[simp, grind =]
theorem negPart_arrows_sub (Q : ClusterQuiver V) (u v : V) :
    ((Q.arrows u v : ℤ) - (Q.arrows v u : ℤ))⁻ = (Q.arrows v u : ℤ) := by
  rw [negPart_def]; rcases Q.no_two_cycles u v with h | h <;> omega

/-- Positive part `(Q.toMatrix i j)⁺` equals `(Q.arrows i j : ℤ)`. -/
@[grind =]
theorem posPart_toMatrix_apply (Q : ClusterQuiver K) (i j : K) :
    (Q.toMatrix i j)⁺ = (Q.arrows i j : ℤ) :=
  Q.posPart_arrows_sub i j

/-- Negative part `(Q.toMatrix i j)⁻` equals `(Q.arrows j i : ℤ)`. -/
@[grind =]
theorem negPart_toMatrix_apply (Q : ClusterQuiver K) (i j : K) :
    (Q.toMatrix i j)⁻ = (Q.arrows j i : ℤ) :=
  Q.negPart_arrows_sub i j

/-- `(Q.toMatrix i j).natAbs` equals total arrows `Q.arrows i j + Q.arrows j i` between `i`, `j`. -/
theorem natAbs_toMatrix_apply (Q : ClusterQuiver K) (i j : K) :
    (Q.toMatrix i j).natAbs = Q.arrows i j + Q.arrows j i := by
  rw [toMatrix_apply]; rcases Q.no_two_cycles i j with h | h <;> omega

/-- Construct a `ClusterQuiver` from `B : Matrix K K ℤ` via positive-part arrow counts. -/
def ofMatrix (B : Matrix K K ℤ) : ClusterQuiver K :=
  ofRawArrows fun i j ↦ (B i j)⁺.natAbs

theorem ofMatrix_def (B : Matrix K K ℤ) :
    ofMatrix B = ofRawArrows fun i j ↦ (B i j)⁺.natAbs := rfl

/-- When `Bᵀ = -B`, `(ofMatrix B).arrows i j` equals `(B i j)⁺.natAbs`. -/
theorem ofMatrix_arrows_of_skew {B : Matrix K K ℤ} (hB : Bᵀ = -B) (i j : K) :
    (ofMatrix B).arrows i j = (B i j)⁺.natAbs := by
  have hij : B j i = -B i j := by simpa using congr_fun₂ hB i j
  simp only [ofMatrix_def, ofRawArrows_arrows, hij, posPart_def]; omega

@[simp, grind =]
theorem ofMatrix_toMatrix (Q : ClusterQuiver K) : ofMatrix Q.toMatrix = Q := by
  ext i j
  rw [ofMatrix_arrows_of_skew Q.toMatrix_transpose, posPart_toMatrix_apply, Int.natAbs_natCast]

/-- Right inverse `(ofMatrix B).toMatrix = B` for skew-symmetric `B`. -/
theorem toMatrix_ofMatrix {B : Matrix K K ℤ} (hB : Bᵀ = -B) : (ofMatrix B).toMatrix = B := by
  ext i j
  have hij : B j i = -B i j := by simpa using congr_fun₂ hB i j
  rw [toMatrix_apply, ofMatrix_arrows_of_skew hB, ofMatrix_arrows_of_skew hB, hij, posPart_def,
    posPart_def]
  omega

/-- `ClusterQuiver.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix : ClusterQuiver K → Matrix K K ℤ) :=
  Function.LeftInverse.injective ofMatrix_toMatrix

/-- Bijection between `ClusterQuiver K` and skew-symmetric integer matrices on `K`. -/
def skewMatrixEquiv : ClusterQuiver K ≃ { B : Matrix K K ℤ // Bᵀ = -B } where
  toFun Q := ⟨Q.toMatrix, Q.toMatrix_transpose⟩
  invFun B := ofMatrix B.1
  left_inv := ofMatrix_toMatrix
  right_inv B := Subtype.ext (toMatrix_ofMatrix B.2)

@[simp, grind =]
theorem skewMatrixEquiv_apply_coe (Q : ClusterQuiver K) :
    (skewMatrixEquiv Q : Matrix K K ℤ) = Q.toMatrix := rfl

@[simp, grind =]
theorem skewMatrixEquiv_symm_apply (B : { B : Matrix K K ℤ // Bᵀ = -B }) :
    skewMatrixEquiv.symm B = ofMatrix B.1 := rfl

/-- Extended wide integer exchange matrix `B : Matrix K (K ⊕ M) ℤ` of `Q : ClusterQuiver (K ⊕ M)`
(`B i j > 0` counts arrows `Sum.inl i → j`; `B i j < 0` counts arrows `j → Sum.inl i`). -/
def toExtendedMatrix (Q : ClusterQuiver (K ⊕ M)) : Matrix K (K ⊕ M) ℤ :=
  Matrix.of fun i j ↦ (Q.arrows (Sum.inl i) j : ℤ) - (Q.arrows j (Sum.inl i) : ℤ)

theorem toExtendedMatrix_def (Q : ClusterQuiver (K ⊕ M)) :
    Q.toExtendedMatrix =
      Matrix.of fun i j ↦ (Q.arrows (Sum.inl i) j : ℤ) - (Q.arrows j (Sum.inl i) : ℤ) := rfl

@[simp, grind =]
theorem toExtendedMatrix_apply (Q : ClusterQuiver (K ⊕ M)) (i : K) (j : K ⊕ M) :
    Q.toExtendedMatrix i j = (Q.arrows (Sum.inl i) j : ℤ) - (Q.arrows j (Sum.inl i) : ℤ) := rfl

@[simp, grind =]
theorem toExtendedMatrix_principal_transpose (Q : ClusterQuiver (K ⊕ M)) :
    (principalPart Q.toExtendedMatrix)ᵀ = -principalPart Q.toExtendedMatrix := by
  ext i j; simp [toExtendedMatrix_apply]

/-- `Q.toExtendedMatrix i j > 0` iff `0 < Q.arrows (Sum.inl i) j`. -/
theorem toExtendedMatrix_apply_pos_iff (Q : ClusterQuiver (K ⊕ M)) (i : K) (j : K ⊕ M) :
    0 < Q.toExtendedMatrix i j ↔ 0 < Q.arrows (Sum.inl i) j :=
  Q.toMatrix_apply_pos_iff (Sum.inl i) j

/-- `Q.toExtendedMatrix i j < 0` iff `0 < Q.arrows j (Sum.inl i)`. -/
theorem toExtendedMatrix_apply_neg_iff (Q : ClusterQuiver (K ⊕ M)) (i : K) (j : K ⊕ M) :
    Q.toExtendedMatrix i j < 0 ↔ 0 < Q.arrows j (Sum.inl i) :=
  Q.toMatrix_apply_neg_iff (Sum.inl i) j

/-- Positive part `(Q.toExtendedMatrix i j)⁺` equals `(Q.arrows (Sum.inl i) j : ℤ)`. -/
@[grind =]
theorem posPart_toExtendedMatrix_apply (Q : ClusterQuiver (K ⊕ M)) (i : K) (j : K ⊕ M) :
    (Q.toExtendedMatrix i j)⁺ = (Q.arrows (Sum.inl i) j : ℤ) :=
  Q.posPart_toMatrix_apply (Sum.inl i) j

/-- Negative part `(Q.toExtendedMatrix i j)⁻` equals `(Q.arrows j (Sum.inl i) : ℤ)`. -/
@[grind =]
theorem negPart_toExtendedMatrix_apply (Q : ClusterQuiver (K ⊕ M)) (i : K) (j : K ⊕ M) :
    (Q.toExtendedMatrix i j)⁻ = (Q.arrows j (Sum.inl i) : ℤ) :=
  Q.negPart_toMatrix_apply (Sum.inl i) j

/-- `(Q.toExtendedMatrix i j).natAbs` equals total arrows between `Sum.inl i` and `j`. -/
theorem natAbs_toExtendedMatrix_apply (Q : ClusterQuiver (K ⊕ M)) (i : K) (j : K ⊕ M) :
    (Q.toExtendedMatrix i j).natAbs = Q.arrows (Sum.inl i) j + Q.arrows j (Sum.inl i) :=
  Q.natAbs_toMatrix_apply (Sum.inl i) j

/-- Reconstruct an extended `ClusterQuiver (K ⊕ M)` with zero frozen-to-frozen arrows from
`B : Matrix K (K ⊕ M) ℤ`. -/
def ofExtendedMatrix (B : Matrix K (K ⊕ M) ℤ) : ClusterQuiver (K ⊕ M) :=
  ofRawArrows fun u v ↦ match u, v with
    | Sum.inl i, j => (B i j)⁺.natAbs
    | Sum.inr m, Sum.inl j => (B j (Sum.inr m))⁻.natAbs
    | Sum.inr _, Sum.inr _ => 0

theorem ofExtendedMatrix_def (B : Matrix K (K ⊕ M) ℤ) :
    ofExtendedMatrix B = ofRawArrows fun u v ↦ match u, v with
      | Sum.inl i, j => (B i j)⁺.natAbs
      | Sum.inr m, Sum.inl j => (B j (Sum.inr m))⁻.natAbs
      | Sum.inr _, Sum.inr _ => 0 := rfl

@[simp, grind =]
theorem ofExtendedMatrix_arrows_inr_inr (B : Matrix K (K ⊕ M) ℤ) (m₁ m₂ : M) :
    (ofExtendedMatrix B).arrows (Sum.inr m₁) (Sum.inr m₂) = 0 := rfl

/-- Left inverse `ofExtendedMatrix Q.toExtendedMatrix = Q` when frozen-to-frozen arrows vanish. -/
theorem ofExtendedMatrix_toExtendedMatrix {Q : ClusterQuiver (K ⊕ M)}
    (hQ : ∀ m₁ m₂ : M, Q.arrows (Sum.inr m₁) (Sum.inr m₂) = 0) :
    ofExtendedMatrix Q.toExtendedMatrix = Q := by
  ext (i | m₁) (j | m₂)
  · simp only [ofExtendedMatrix_def, ofRawArrows_arrows, posPart_toExtendedMatrix_apply,
      Int.natAbs_natCast]
    rcases Q.no_two_cycles (Sum.inl i) (Sum.inl j) with h | h <;> omega
  · simp only [ofExtendedMatrix_def, ofRawArrows_arrows, posPart_toExtendedMatrix_apply,
      negPart_toExtendedMatrix_apply, Int.natAbs_natCast]
    rcases Q.no_two_cycles (Sum.inl i) (Sum.inr m₂) with h | h <;> omega
  · simp only [ofExtendedMatrix_def, ofRawArrows_arrows, posPart_toExtendedMatrix_apply,
      negPart_toExtendedMatrix_apply, Int.natAbs_natCast]
    rcases Q.no_two_cycles (Sum.inr m₁) (Sum.inl j) with h | h <;> omega
  · exact (hQ m₁ m₂).symm

/-- Right inverse `(ofExtendedMatrix B).toExtendedMatrix = B` when the principal block is
skew-symmetric. -/
theorem toExtendedMatrix_ofExtendedMatrix {B : Matrix K (K ⊕ M) ℤ}
    (hB : (principalPart B)ᵀ = -principalPart B) :
    (ofExtendedMatrix B).toExtendedMatrix = B := by
  ext i (j | m)
  · have hij : B j (Sum.inl i) = -B i (Sum.inl j) := by simpa using congr_fun₂ hB i j
    rw [toExtendedMatrix_apply, ofExtendedMatrix_def, int_ofRawArrows_sub]
    simp only [hij, posPart_def]; omega
  · rw [toExtendedMatrix_apply, ofExtendedMatrix_def, int_ofRawArrows_sub]
    simp only [posPart_def, negPart_def]; omega

/-- Bijection between extended cluster quivers on `K ⊕ M` with zero frozen-to-frozen arrows and
wide integer matrices `B : Matrix K (K ⊕ M) ℤ` with skew-symmetric principal block. -/
def extendedMatrixEquiv :
    { Q : ClusterQuiver (K ⊕ M) // ∀ m₁ m₂ : M, Q.arrows (Sum.inr m₁) (Sum.inr m₂) = 0 } ≃
      { B : Matrix K (K ⊕ M) ℤ // (principalPart B)ᵀ = -principalPart B } where
  toFun Q := ⟨Q.1.toExtendedMatrix, Q.1.toExtendedMatrix_principal_transpose⟩
  invFun B := ⟨ofExtendedMatrix B.1, ofExtendedMatrix_arrows_inr_inr B.1⟩
  left_inv Q := Subtype.ext (ofExtendedMatrix_toExtendedMatrix Q.2)
  right_inv B := Subtype.ext (toExtendedMatrix_ofExtendedMatrix B.2)

@[simp, grind =]
theorem extendedMatrixEquiv_apply_coe
    (Q : { Q : ClusterQuiver (K ⊕ M) // ∀ m₁ m₂, Q.arrows (Sum.inr m₁) (Sum.inr m₂) = 0 }) :
    (extendedMatrixEquiv Q : Matrix K (K ⊕ M) ℤ) = Q.1.toExtendedMatrix := rfl

@[simp, grind =]
theorem extendedMatrixEquiv_symm_apply_coe
    (B : { B : Matrix K (K ⊕ M) ℤ // (principalPart B)ᵀ = -principalPart B }) :
    (extendedMatrixEquiv.symm B : ClusterQuiver (K ⊕ M)) = ofExtendedMatrix B.1 := rfl

end ClusterQuiver

/-! ### 2. Node-Weighted Quivers and Combinatorial vs. Modified Matrix Mutation -/

section NodeWeighted

variable {K M V : Type*}

/-- A *node-weighted quiver* on mutable vertices `K` and frozen vertices `M`, consisting of a
`ClusterQuiver (K ⊕ M)` with zero frozen-to-frozen arrows and mutable weights `weight : K → ℕ`. -/
@[ext]
structure NodeWeightedQuiver (K M : Type*) where
  /-- Underlying cluster quiver on `K ⊕ M`. -/
  quiver : ClusterQuiver (K ⊕ M)
  /-- Frozen vertices have no arrows between one another. -/
  frozen_zero : ∀ m₁ m₂ : M, quiver.arrows (Sum.inr m₁) (Sum.inr m₂) = 0
  /-- Node weight $d_k \in \mathbb{N}$ attached to each mutable vertex `k : K`. -/
  weight : K → ℕ

namespace NodeWeightedQuiver

/-- Default empty `NodeWeightedQuiver` with unit weights. -/
instance instInhabited : Inhabited (NodeWeightedQuiver K M) :=
  ⟨⟨default, fun _ _ ↦ rfl, fun _ ↦ 1⟩⟩

/-- Extended exchange matrix associated to a `NodeWeightedQuiver`. -/
def toExtendedMatrix (Q : NodeWeightedQuiver K M) : Matrix K (K ⊕ M) ℤ :=
  Q.quiver.toExtendedMatrix

theorem toExtendedMatrix_def (Q : NodeWeightedQuiver K M) :
    Q.toExtendedMatrix = Q.quiver.toExtendedMatrix := rfl

@[simp, grind =]
theorem toExtendedMatrix_apply (Q : NodeWeightedQuiver K M) (i : K) (j : K ⊕ M) :
    Q.toExtendedMatrix i j =
      (Q.quiver.arrows (Sum.inl i) j : ℤ) - (Q.quiver.arrows j (Sum.inl i) : ℤ) := rfl

/-- Combinatorial 4-step node-weighted quiver mutation at mutable vertex `k : K`: count 2-paths
`u → inl k → v` weighted by `weight k` (both mutable) or the mutable endpoint's weight (one
frozen), reverse arrows incident to `Sum.inl k`, and cancel all oriented 2-cycles. -/
def mutate [DecidableEq K] (Q : NodeWeightedQuiver K M) (k : K) : NodeWeightedQuiver K M where
  quiver := ClusterQuiver.ofRawArrows fun u v ↦ match u, v with
    | Sum.inl i, Sum.inl j =>
      if i = k ∨ j = k then Q.quiver.arrows (Sum.inl j) (Sum.inl i)
      else Q.quiver.arrows (Sum.inl i) (Sum.inl j) +
        Q.weight k * (Q.quiver.arrows (Sum.inl i) (Sum.inl k) *
          Q.quiver.arrows (Sum.inl k) (Sum.inl j))
    | Sum.inl i, Sum.inr m =>
      if i = k then Q.quiver.arrows (Sum.inr m) (Sum.inl k)
      else Q.quiver.arrows (Sum.inl i) (Sum.inr m) +
        Q.weight i * (Q.quiver.arrows (Sum.inl i) (Sum.inl k) *
          Q.quiver.arrows (Sum.inl k) (Sum.inr m))
    | Sum.inr m, Sum.inl j =>
      if j = k then Q.quiver.arrows (Sum.inl k) (Sum.inr m)
      else Q.quiver.arrows (Sum.inr m) (Sum.inl j) +
        Q.weight j * (Q.quiver.arrows (Sum.inr m) (Sum.inl k) *
          Q.quiver.arrows (Sum.inl k) (Sum.inl j))
    | Sum.inr _, Sum.inr _ => 0
  frozen_zero _ _ := rfl
  weight := Q.weight

@[simp, grind =]
theorem mutate_weight [DecidableEq K] (Q : NodeWeightedQuiver K M) (k : K) :
    (Q.mutate k).weight = Q.weight := rfl

/-- Combinatorial `NodeWeightedQuiver.mutate` corresponds under `toExtendedMatrix` to
`modifiedMatrixMutation Q.weight Q.toExtendedMatrix k`. -/
@[simp, grind =]
theorem toExtendedMatrix_mutate [DecidableEq K] (Q : NodeWeightedQuiver K M) (k : K) :
    (Q.mutate k).toExtendedMatrix = modifiedMatrixMutation Q.weight Q.toExtendedMatrix k := by
  ext i (j | m)
  · rw [toExtendedMatrix_def, toExtendedMatrix_def, modifiedMatrixMutation_apply_inl]
    simp only [ClusterQuiver.posPart_toExtendedMatrix_apply,
      ClusterQuiver.negPart_toExtendedMatrix_apply]
    simp only [ClusterQuiver.toExtendedMatrix_apply, mutate, ClusterQuiver.int_ofRawArrows_sub]
    by_cases h : i = k ∨ j = k
    · rcases h with rfl | rfl <;> simp
    · push Not at h; simp only [h.1, h.2, or_self, ↓reduceIte]; push_cast; ring
  · rw [toExtendedMatrix_def, toExtendedMatrix_def, modifiedMatrixMutation_apply_inr]
    simp only [ClusterQuiver.posPart_toExtendedMatrix_apply,
      ClusterQuiver.negPart_toExtendedMatrix_apply]
    simp only [ClusterQuiver.toExtendedMatrix_apply, mutate, ClusterQuiver.int_ofRawArrows_sub]
    by_cases hik : i = k
    · subst hik; simp
    · simp only [hik, ↓reduceIte]; push_cast; ring

/-- At unit weights `Q.weight = fun _ ↦ 1`, `NodeWeightedQuiver.mutate` acts on `toExtendedMatrix`
by ordinary `wideMatrixMutation`. -/
theorem toExtendedMatrix_mutate_of_weight_one [DecidableEq K] {Q : NodeWeightedQuiver K M}
    (hw : Q.weight = fun _ ↦ 1) (k : K) :
    (Q.mutate k).toExtendedMatrix = wideMatrixMutation Q.toExtendedMatrix k := by
  rw [toExtendedMatrix_mutate, hw, modifiedMatrixMutation_one]

/-- Combinatorial node-weighted quiver mutation is an involution. -/
@[simp, grind =]
theorem mutate_mutate [DecidableEq K] (Q : NodeWeightedQuiver K M) (k : K) :
    (Q.mutate k).mutate k = Q := by
  refine NodeWeightedQuiver.ext ?_ rfl
  rw [← ClusterQuiver.ofExtendedMatrix_toExtendedMatrix ((Q.mutate k).mutate k).frozen_zero,
    ← ClusterQuiver.ofExtendedMatrix_toExtendedMatrix Q.frozen_zero]
  simp [← toExtendedMatrix_def]

end NodeWeightedQuiver

namespace ClusterQuiver

/-- Combinatorial Fomin--Zelevinsky quiver mutation of `Q : ClusterQuiver V` at `k : V`. -/
def mutate [DecidableEq V] (Q : ClusterQuiver V) (k : V) : ClusterQuiver V :=
  ofRawArrows fun u v ↦
    if u = k ∨ v = k then Q.arrows v u else Q.arrows u v + Q.arrows u k * Q.arrows k v

theorem mutate_def [DecidableEq V] (Q : ClusterQuiver V) (k : V) :
    Q.mutate k = ofRawArrows fun u v ↦
      if u = k ∨ v = k then Q.arrows v u else Q.arrows u v + Q.arrows u k * Q.arrows k v := rfl

/-- `ClusterQuiver.toMatrix` intertwines `ClusterQuiver.mutate` with
`TauCeti.matrixMutation (Function.Embedding.refl V)`. -/
@[simp, grind =]
theorem toMatrix_mutate [DecidableEq V] (Q : ClusterQuiver V) (k : V) :
    (Q.mutate k).toMatrix = matrixMutation (Function.Embedding.refl V) Q.toMatrix k := by
  ext i j; rw [toMatrix_apply, mutate_def, int_ofRawArrows_sub]
  by_cases hik : i = k
  · subst hik; simp
  by_cases hjk : j = k
  · subst hjk; simp
  simp only [hik, hjk, or_self, ↓reduceIte, matrixMutation_refl_apply_of_ne hik hjk,
    posPart_toMatrix_apply, negPart_toMatrix_apply]
  rw [toMatrix_apply]; push_cast; ring

/-- Combinatorial `ClusterQuiver.mutate` is an involution. -/
@[simp, grind =]
theorem mutate_mutate [DecidableEq V] (Q : ClusterQuiver V) (k : V) :
    (Q.mutate k).mutate k = Q :=
  toMatrix_injective (by simp)

end ClusterQuiver

end NodeWeighted

/-! ### 3. Commuting Matrix Mutations and Order-Independent Composite `Finset` Mutation -/

section CompositeMutation

variable {I P R M : Type*}

/-- Left-to-right iterated `TauCeti.matrixMutation` along `l : List P`. -/
def listMatrixMutation [DecidableEq I] [DecidableEq P] (row : P ↪ I) (B : Matrix I P ℤ)
    (l : List P) : Matrix I P ℤ :=
  l.foldl (matrixMutation row) B

theorem listMatrixMutation_def [DecidableEq I] [DecidableEq P] (row : P ↪ I) (B : Matrix I P ℤ)
    (l : List P) : listMatrixMutation row B l = l.foldl (matrixMutation row) B := rfl

@[simp, grind =]
theorem listMatrixMutation_nil [DecidableEq I] [DecidableEq P] (row : P ↪ I) (B : Matrix I P ℤ) :
    listMatrixMutation row B [] = B := rfl

@[simp, grind =]
theorem listMatrixMutation_cons [DecidableEq I] [DecidableEq P] (row : P ↪ I) (B : Matrix I P ℤ)
    (a : P) (l : List P) :
    listMatrixMutation row B (a :: l) = listMatrixMutation row (matrixMutation row B a) l := rfl

@[simp, grind =]
theorem listMatrixMutation_append [DecidableEq I] [DecidableEq P] (row : P ↪ I) (B : Matrix I P ℤ)
    (l₁ l₂ : List P) :
    listMatrixMutation row B (l₁ ++ l₂) =
      listMatrixMutation row (listMatrixMutation row B l₁) l₂ :=
  List.foldl_append

/-- Closed-form entrywise formula for `listMatrixMutation` along any `Nodup` list `l` whose
distinct indices are uncoupled (`∀ a ∈ l, ∀ b ∈ l, a ≠ b → B (row a) b = 0`). -/
theorem listMatrixMutation_apply [DecidableEq I] [DecidableEq P] (row : P ↪ I) (B : Matrix I P ℤ)
    {l : List P} (hl : l.Nodup) (hzero : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → B (row a) b = 0)
    (i : I) (j : P) :
    listMatrixMutation row B l i j =
      if i ∈ l.map row ∨ j ∈ l then -B i j
      else B i j +
        (l.map fun k ↦ (B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻).sum := by
  induction l generalizing B with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl; rcases hl with ⟨ha, ht⟩
    let B' := matrixMutation row B a
    have hcol : ∀ b ∈ t, ∀ r : I, B' r b = B r b := fun b hb r ↦
      matrixMutation_apply_of_apply_row_eq_zero (by rintro rfl; exact ha hb)
        (hzero a List.mem_cons_self b (List.mem_cons_of_mem a hb) (by rintro rfl; exact ha hb)) r
    have hrow : ∀ b ∈ t, ∀ c : P, B' (row b) c = B (row b) c := fun b hb c ↦
      matrixMutation_apply_of_apply_col_eq_zero (fun hrb ↦ by cases row.injective hrb; exact ha hb)
        (hzero b (List.mem_cons_of_mem a hb) a List.mem_cons_self (by rintro rfl; exact ha hb)) c
    have hzero' : ∀ b₁ ∈ t, ∀ b₂ ∈ t, b₁ ≠ b₂ → B' (row b₁) b₂ = 0 := fun b₁ hb₁ b₂ hb₂ hne ↦ by
      rw [hcol b₂ hb₂]
      exact hzero b₁ (List.mem_cons_of_mem a hb₁) b₂ (List.mem_cons_of_mem a hb₂) hne
    rw [listMatrixMutation_cons, ih B' ht hzero']
    by_cases hmem : i ∈ t.map row ∨ j ∈ t
    · have hmem' : i ∈ (a :: t).map row ∨ j ∈ a :: t :=
        hmem.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      simp only [hmem, hmem', ↓reduceIte]
      rcases hmem with hi | hj
      · rcases List.mem_map.mp hi with ⟨b, hb, rfl⟩; rw [hrow b hb]
      · rw [hcol j hj]
    · have hsum :
          (t.map fun k ↦ (B' i k)⁺ * (B' (row k) j)⁺ - (B' i k)⁻ * (B' (row k) j)⁻) =
            (t.map fun k ↦ (B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻) :=
        List.map_congr_left fun k hk ↦ by rw [hcol k hk, hrow k hk]
      rw [hsum]
      by_cases ha_ij : i = row a ∨ j = a
      · have hmem' : i ∈ (a :: t).map row ∨ j ∈ a :: t := by
          rcases ha_ij with hi | hj
          · simp [hi]
          · simp [hj]
        have htsum :
            (t.map fun k ↦ (B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻).sum = 0 := by
          refine List.sum_eq_zero fun x hx ↦ ?_
          rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
          rcases ha_ij with hi | hj
          · rw [hi, hzero a List.mem_cons_self k (List.mem_cons_of_mem a hk)
              (by rintro rfl; exact ha hk)]; simp
          · rw [hj, hzero k (List.mem_cons_of_mem a hk) a List.mem_cons_self
              (by rintro rfl; exact ha hk)]; simp
        simp only [hmem, hmem', ↓reduceIte, htsum, add_zero]
        rcases ha_ij with rfl | rfl
        · exact matrixMutation_apply_row j
        · exact matrixMutation_apply_col i
      · push Not at hmem ha_ij
        simp only [hmem.1, hmem.2, or_self, List.map_cons, List.mem_cons, ha_ij.1, ha_ij.2,
          ↓reduceIte, List.sum_cons]
        rw [show B' i j = B i j + (B i a)⁺ * (B (row a) j)⁺ - (B i a)⁻ * (B (row a) j)⁻ from
          matrixMutation_apply_of_ne ha_ij.1 ha_ij.2]
        ring

/-- Permutation invariance of `listMatrixMutation` along duplicate-free mutually uncoupled lists. -/
theorem listMatrixMutation_perm [DecidableEq I] [DecidableEq P] (row : P ↪ I) (B : Matrix I P ℤ)
    {l₁ l₂ : List P} (hperm : l₁.Perm l₂) (hl₁ : l₁.Nodup)
    (hzero : ∀ a ∈ l₁, ∀ b ∈ l₁, a ≠ b → B (row a) b = 0) :
    listMatrixMutation row B l₁ = listMatrixMutation row B l₂ := by
  have hl₂ : l₂.Nodup := hperm.nodup_iff.mp hl₁
  have hzero₂ : ∀ a ∈ l₂, ∀ b ∈ l₂, a ≠ b → B (row a) b = 0 := fun a ha b hb hab ↦
    hzero a (hperm.mem_iff.mpr ha) b (hperm.mem_iff.mpr hb) hab
  ext i j
  rw [listMatrixMutation_apply row B hl₁ hzero, listMatrixMutation_apply row B hl₂ hzero₂]
  have hmem : (i ∈ l₁.map row ∨ j ∈ l₁) ↔ (i ∈ l₂.map row ∨ j ∈ l₂) := by
    rw [(hperm.map row).mem_iff, hperm.mem_iff]
  simp only [hmem, (hperm.map _).sum_eq]

/-- Two matrix mutations in directions `i` and `j` commute whenever `B (row i) j = 0` and
`B (row j) i = 0`. -/
theorem matrixMutation_comm [DecidableEq I] [DecidableEq P] (row : P ↪ I) (B : Matrix I P ℤ)
    {i j : P} (hij : B (row i) j = 0) (hji : B (row j) i = 0) :
    matrixMutation row (matrixMutation row B i) j =
      matrixMutation row (matrixMutation row B j) i := by
  by_cases h : i = j
  · subst h; rfl
  refine listMatrixMutation_perm row B (List.Perm.swap j i []) (by simp [h]) fun a ha b hb hab ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact hij
  · exact hji
  · exact absurd rfl hab

/-- Order-independent composite matrix mutation of `B : Matrix I P ℤ` along `S : Finset P`. -/
noncomputable def finsetMatrixMutation [DecidableEq I] [DecidableEq P] (row : P ↪ I)
    (B : Matrix I P ℤ) (S : Finset P) : Matrix I P ℤ :=
  listMatrixMutation row B S.toList

theorem finsetMatrixMutation_def [DecidableEq I] [DecidableEq P] (row : P ↪ I)
    (B : Matrix I P ℤ) (S : Finset P) :
    finsetMatrixMutation row B S = listMatrixMutation row B S.toList := rfl

@[simp, grind =]
theorem finsetMatrixMutation_empty [DecidableEq I] [DecidableEq P] (row : P ↪ I)
    (B : Matrix I P ℤ) : finsetMatrixMutation row B ∅ = B := by
  simp [finsetMatrixMutation_def]

@[simp, grind =]
theorem finsetMatrixMutation_singleton [DecidableEq I] [DecidableEq P]
    (row : P ↪ I) (B : Matrix I P ℤ) (k : P) :
    finsetMatrixMutation row B {k} = matrixMutation row B k := by
  simp [finsetMatrixMutation_def]

/-- When `S` is pairwise uncoupled, `finsetMatrixMutation row B S` equals `l.foldl` for every
`Nodup` list `l` with `l.toFinset = S`. -/
theorem finsetMatrixMutation_eq_foldl [DecidableEq I] [DecidableEq P] (row : P ↪ I)
    (B : Matrix I P ℤ) {S : Finset P} {l : List P} (hl : l.Nodup) (hlS : l.toFinset = S)
    (hzero : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → B (row a) b = 0) :
    finsetMatrixMutation row B S = l.foldl (matrixMutation row) B := by
  have hperm : S.toList.Perm l := (List.perm_ext_iff_of_nodup S.nodup_toList hl).mpr fun x ↦ by
    rw [Finset.mem_toList, ← hlS, List.mem_toFinset]
  exact listMatrixMutation_perm row B hperm S.nodup_toList fun a ha b hb hab ↦
    hzero a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab

/-- Closed-form entrywise formula for `finsetMatrixMutation` when `S` is pairwise uncoupled. -/
theorem finsetMatrixMutation_apply_of_ne_zero [DecidableEq I] [DecidableEq P] (row : P ↪ I)
    (B : Matrix I P ℤ) {S : Finset P} (hzero : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → B (row a) b = 0)
    (i : I) (j : P) :
    finsetMatrixMutation row B S i j =
      if i ∈ S.image row ∨ j ∈ S then -B i j
      else B i j + ∑ k ∈ S, ((B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻) := by
  rw [finsetMatrixMutation_def, listMatrixMutation_apply row B S.nodup_toList
    (fun a ha b hb hab ↦ hzero a (Finset.mem_toList.mp ha) b (Finset.mem_toList.mp hb) hab)]
  have hmem : (i ∈ S.toList.map row ∨ j ∈ S.toList) ↔ (i ∈ S.image row ∨ j ∈ S) := by simp
  simp only [hmem, Finset.sum_map_toList]

/-- Closed-form entrywise formula for `finsetMatrixMutation` when
`∀ a ∈ S, ∀ b ∈ S, B (row a) b = 0`. -/
theorem finsetMatrixMutation_apply [DecidableEq I] [DecidableEq P] (row : P ↪ I)
    (B : Matrix I P ℤ) {S : Finset P} (hzero : ∀ a ∈ S, ∀ b ∈ S, B (row a) b = 0)
    (i : I) (j : P) :
    finsetMatrixMutation row B S i j =
      if i ∈ S.image row ∨ j ∈ S then -B i j
      else B i j + ∑ k ∈ S, ((B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻) :=
  finsetMatrixMutation_apply_of_ne_zero row B (fun a ha b hb _ ↦ hzero a ha b hb) i j

/-- Involutivity of `finsetMatrixMutation` along any pairwise uncoupled finite set `S`. -/
theorem finsetMatrixMutation_finsetMatrixMutation [DecidableEq I] [DecidableEq P] (row : P ↪ I)
    (B : Matrix I P ℤ) {S : Finset P} (hzero : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → B (row a) b = 0) :
    finsetMatrixMutation row (finsetMatrixMutation row B S) S = B := by
  let B' := finsetMatrixMutation row B S
  have hzero' : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → B' (row a) b = 0 := fun a ha b hb hab ↦ by
    simp [B', finsetMatrixMutation_apply_of_ne_zero row B hzero, hb, hzero a ha b hb hab]
  ext i j; rw [finsetMatrixMutation_apply_of_ne_zero row B' hzero']
  by_cases hmem : i ∈ S.image row ∨ j ∈ S
  · simp only [B', finsetMatrixMutation_apply_of_ne_zero row B hzero, hmem, ↓reduceIte, neg_neg]
  · simp only [hmem, ↓reduceIte]
    have hBi : B' i j = B i j + ∑ k ∈ S, ((B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻) :=
      by simp only [B', finsetMatrixMutation_apply_of_ne_zero row B hzero, hmem, ↓reduceIte]
    have hsum : ∑ k ∈ S, ((B' i k)⁺ * (B' (row k) j)⁺ - (B' i k)⁻ * (B' (row k) j)⁻) =
        -∑ k ∈ S, ((B i k)⁺ * (B (row k) j)⁺ - (B i k)⁻ * (B (row k) j)⁻) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : B' i k = -B i k := by
        simp [B', finsetMatrixMutation_apply_of_ne_zero row B hzero, hk]
      have hk2 : B' (row k) j = -B (row k) j := by
        simp [B', finsetMatrixMutation_apply_of_ne_zero row B hzero, Finset.mem_image_of_mem row hk]
      rw [hk1, hk2, posPart_neg, posPart_neg, negPart_neg, negPart_neg]; ring
    rw [hBi, hsum]; ring

/-- Order-independent composite wide matrix mutation of `B : Matrix R (R ⊕ M) ℤ` along
`S : Finset R`. -/
noncomputable def wideFinsetMatrixMutation [DecidableEq R] (B : Matrix R (R ⊕ M) ℤ)
    (S : Finset R) : Matrix R (R ⊕ M) ℤ :=
  wideMatrixMutationWord B S.toList

theorem wideFinsetMatrixMutation_def [DecidableEq R] (B : Matrix R (R ⊕ M) ℤ) (S : Finset R) :
    wideFinsetMatrixMutation B S = wideMatrixMutationWord B S.toList := rfl

@[simp, grind =]
theorem wideFinsetMatrixMutation_empty [DecidableEq R] (B : Matrix R (R ⊕ M) ℤ) :
    wideFinsetMatrixMutation B ∅ = B := by
  simp [wideFinsetMatrixMutation_def]

@[simp, grind =]
theorem wideFinsetMatrixMutation_singleton [DecidableEq R] (B : Matrix R (R ⊕ M) ℤ) (k : R) :
    wideFinsetMatrixMutation B {k} = wideMatrixMutation B k := by
  simp [wideFinsetMatrixMutation_def, wideMatrixMutationWord_def]

/-- Transposing `wideMatrixMutationWord B l` yields
`listMatrixMutation Function.Embedding.inl Bᵀ l`. -/
theorem transpose_wideMatrixMutationWord [DecidableEq R] [DecidableEq M] (B : Matrix R (R ⊕ M) ℤ)
    (l : List R) :
    (wideMatrixMutationWord B l)ᵀ = listMatrixMutation Function.Embedding.inl Bᵀ l := by
  induction l generalizing B with
  | nil => rfl
  | cons k l ih =>
    rw [wideMatrixMutationWord_cons, ih, transpose_wideMatrixMutation, listMatrixMutation_cons]

/-- Transposing `wideFinsetMatrixMutation B S` yields
`finsetMatrixMutation Function.Embedding.inl Bᵀ S`. -/
theorem transpose_wideFinsetMatrixMutation [DecidableEq R] [DecidableEq M]
    (B : Matrix R (R ⊕ M) ℤ) (S : Finset R) :
    (wideFinsetMatrixMutation B S)ᵀ = finsetMatrixMutation Function.Embedding.inl Bᵀ S :=
  transpose_wideMatrixMutationWord B S.toList

/-- Order-independence of `wideFinsetMatrixMutation B S` across all `Nodup` lists `l` with
`l.toFinset = S`. -/
theorem wideFinsetMatrixMutation_eq_foldl [DecidableEq R] (B : Matrix R (R ⊕ M) ℤ)
    {S : Finset R} {l : List R} (hl : l.Nodup) (hlS : l.toFinset = S)
    (hzero : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → B a (Sum.inl b) = 0) :
    wideFinsetMatrixMutation B S = l.foldl wideMatrixMutation B := by
  classical
  rw [← transpose_inj, transpose_wideFinsetMatrixMutation, ← wideMatrixMutationWord_def,
    transpose_wideMatrixMutationWord]
  exact finsetMatrixMutation_eq_foldl Function.Embedding.inl Bᵀ hl hlS fun a ha b hb hab ↦
    hzero b hb a ha (Ne.symm hab)

/-- Closed-form mutable-column formula for `wideFinsetMatrixMutation` under zero coupling. -/
theorem wideFinsetMatrixMutation_apply_inl [DecidableEq R] (B : Matrix R (R ⊕ M) ℤ)
    {S : Finset R} (hzero : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → B a (Sum.inl b) = 0) (i j : R) :
    wideFinsetMatrixMutation B S i (Sum.inl j) =
      if i ∈ S ∨ j ∈ S then -B i (Sum.inl j)
      else B i (Sum.inl j) +
        ∑ k ∈ S,
          ((B i (Sum.inl k))⁺ * (B k (Sum.inl j))⁺ - (B i (Sum.inl k))⁻ * (B k (Sum.inl j))⁻) := by
  classical
  have hT := congr_fun₂ (transpose_wideFinsetMatrixMutation B S) (Sum.inl j) i
  rw [transpose_apply] at hT
  rw [hT, finsetMatrixMutation_apply_of_ne_zero (Function.Embedding.inl : R ↪ R ⊕ M) Bᵀ
    (fun a ha b hb hab ↦ hzero b hb a ha (Ne.symm hab))]
  have hmem : (Sum.inl j ∈ S.image (Function.Embedding.inl : R ↪ R ⊕ M) ∨ i ∈ S) ↔
      (i ∈ S ∨ j ∈ S) := by simp [or_comm]
  simp only [hmem]; split_ifs
  · rfl
  · simp only [transpose_apply, Function.Embedding.inl_apply]
    exact congrArg (B i (Sum.inl j) + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Closed-form frozen-column formula for `wideFinsetMatrixMutation` under zero coupling. -/
theorem wideFinsetMatrixMutation_apply_inr [DecidableEq R] (B : Matrix R (R ⊕ M) ℤ)
    {S : Finset R} (hzero : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → B a (Sum.inl b) = 0) (i : R) (m : M) :
    wideFinsetMatrixMutation B S i (Sum.inr m) =
      if i ∈ S then -B i (Sum.inr m)
      else B i (Sum.inr m) +
        ∑ k ∈ S,
          ((B i (Sum.inl k))⁺ * (B k (Sum.inr m))⁺ - (B i (Sum.inl k))⁻ * (B k (Sum.inr m))⁻) := by
  classical
  have hT := congr_fun₂ (transpose_wideFinsetMatrixMutation B S) (Sum.inr m) i
  rw [transpose_apply] at hT
  rw [hT, finsetMatrixMutation_apply_of_ne_zero (Function.Embedding.inl : R ↪ R ⊕ M) Bᵀ
    (fun a ha b hb hab ↦ hzero b hb a ha (Ne.symm hab))]
  have hmem : (Sum.inr m ∈ S.image (Function.Embedding.inl : R ↪ R ⊕ M) ∨ i ∈ S) ↔ i ∈ S := by simp
  simp only [hmem]; split_ifs
  · rfl
  · simp only [transpose_apply, Function.Embedding.inl_apply]
    exact congrArg (B i (Sum.inr m) + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Unified closed-form entrywise formula for `wideFinsetMatrixMutation` when
`∀ a ∈ S, ∀ b ∈ S, B a (Sum.inl b) = 0`. -/
theorem wideFinsetMatrixMutation_apply [DecidableEq R] [DecidableEq M] (B : Matrix R (R ⊕ M) ℤ)
    {S : Finset R} (hzero : ∀ a ∈ S, ∀ b ∈ S, B a (Sum.inl b) = 0) (i : R) (j : R ⊕ M) :
    wideFinsetMatrixMutation B S i j =
      if i ∈ S ∨ j ∈ S.image Sum.inl then -B i j
      else B i j +
        ∑ k ∈ S, ((B i (Sum.inl k))⁺ * (B k j)⁺ - (B i (Sum.inl k))⁻ * (B k j)⁻) := by
  rcases j with j | m
  · simpa using wideFinsetMatrixMutation_apply_inl B (fun a ha b hb _ ↦ hzero a ha b hb) i j
  · simpa using wideFinsetMatrixMutation_apply_inr B (fun a ha b hb _ ↦ hzero a ha b hb) i m

/-- Involutivity of `wideFinsetMatrixMutation` along any pairwise uncoupled `S : Finset R`. -/
theorem wideFinsetMatrixMutation_wideFinsetMatrixMutation [DecidableEq R]
    (B : Matrix R (R ⊕ M) ℤ) {S : Finset R}
    (hzero : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → B a (Sum.inl b) = 0) :
    wideFinsetMatrixMutation (wideFinsetMatrixMutation B S) S = B := by
  classical
  rw [← transpose_inj, transpose_wideFinsetMatrixMutation, transpose_wideFinsetMatrixMutation]
  exact finsetMatrixMutation_finsetMatrixMutation Function.Embedding.inl Bᵀ fun a ha b hb hab ↦
    hzero b hb a ha (Ne.symm hab)

end CompositeMutation

/-! ### 4. Valid Quiver Foldings and Fiber Group Mutation -/

section QuiverFolding

variable {V K : Type*}

namespace ClusterQuiver

/-- Left-to-right iterated quiver mutation of `Q : ClusterQuiver V` along `l : List V`. -/
def mutateList [DecidableEq V] (Q : ClusterQuiver V) (l : List V) : ClusterQuiver V :=
  l.foldl ClusterQuiver.mutate Q

theorem mutateList_def [DecidableEq V] (Q : ClusterQuiver V) (l : List V) :
    Q.mutateList l = l.foldl ClusterQuiver.mutate Q := rfl

@[simp, grind =]
theorem mutateList_nil [DecidableEq V] (Q : ClusterQuiver V) :
    Q.mutateList [] = Q := rfl

@[simp, grind =]
theorem mutateList_cons [DecidableEq V] (Q : ClusterQuiver V) (k : V) (l : List V) :
    Q.mutateList (k :: l) = (Q.mutate k).mutateList l := rfl

@[simp, grind =]
theorem mutateList_append [DecidableEq V] (Q : ClusterQuiver V) (l₁ l₂ : List V) :
    Q.mutateList (l₁ ++ l₂) = (Q.mutateList l₁).mutateList l₂ :=
  List.foldl_append

@[simp, grind =]
theorem toMatrix_mutateList [DecidableEq V] (Q : ClusterQuiver V) (l : List V) :
    (Q.mutateList l).toMatrix = listMatrixMutation (Function.Embedding.refl V) Q.toMatrix l := by
  induction l generalizing Q with
  | nil => rfl
  | cons k l ih =>
    rw [mutateList_cons, ih, toMatrix_mutate, listMatrixMutation_cons]

/-- Group mutation of `Q : ClusterQuiver V` along the fiber `{v : V | π v = k}` of `π : V → K`. -/
noncomputable def groupMutate [Fintype V] [DecidableEq V] [DecidableEq K] (Q : ClusterQuiver V)
    (π : V → K) (k : K) : ClusterQuiver V :=
  Q.mutateList (Finset.univ.filter fun v ↦ π v = k).toList

theorem groupMutate_def [Fintype V] [DecidableEq V] [DecidableEq K] (Q : ClusterQuiver V)
    (π : V → K) (k : K) :
    Q.groupMutate π k = Q.mutateList (Finset.univ.filter fun v ↦ π v = k).toList := rfl

@[simp, grind =]
theorem toMatrix_groupMutate [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : ClusterQuiver V) (π : V → K) (k : K) :
    (Q.groupMutate π k).toMatrix =
      finsetMatrixMutation (Function.Embedding.refl V) Q.toMatrix
        (Finset.univ.filter fun v ↦ π v = k) := by
  rw [groupMutate_def, toMatrix_mutateList, finsetMatrixMutation_def]

/-- When fiber `k` has no internal arrows, `Q.groupMutate π k = Q.mutateList l` for every `Nodup`
enumeration `l` of `{v : V | π v = k}`. -/
theorem groupMutate_eq_mutateList [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : ClusterQuiver V) (π : V → K) {k : K} {l : List V} (hl : l.Nodup)
    (hlk : ∀ v, v ∈ l ↔ π v = k) (hzero : ∀ u v, π u = k → π v = k → Q.arrows u v = 0) :
    Q.groupMutate π k = Q.mutateList l := by
  apply toMatrix_injective; rw [toMatrix_groupMutate, toMatrix_mutateList, listMatrixMutation_def]
  refine finsetMatrixMutation_eq_foldl (Function.Embedding.refl V) Q.toMatrix hl
    (by ext; simp [hlk]) fun a ha b hb _ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact (Q.toMatrix_apply_eq_zero_iff a b).mpr ⟨hzero a b ha hb, hzero b a hb ha⟩

/-- Involutivity of `Q.groupMutate π k` whenever fiber `k` has no internal arrows. -/
theorem groupMutate_groupMutate [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : ClusterQuiver V) (π : V → K) {k : K}
    (hzero : ∀ u v, π u = k → π v = k → Q.arrows u v = 0) :
    (Q.groupMutate π k).groupMutate π k = Q := by
  apply toMatrix_injective; rw [toMatrix_groupMutate, toMatrix_groupMutate]
  refine finsetMatrixMutation_finsetMatrixMutation (Function.Embedding.refl V) Q.toMatrix
    fun a ha b hb _ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact (Q.toMatrix_apply_eq_zero_iff a b).mpr ⟨hzero a b ha hb, hzero b a hb ha⟩

end ClusterQuiver

/-- A map `π : V → K` is a *valid quiver folding* of `Q : ClusterQuiver V` if equal-fiber vertices
carry no arrows both before and after `Q.groupMutate π k` along every fiber `k : K`. -/
@[mk_iff]
structure IsQuiverFolding [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : ClusterQuiver V) (π : V → K) : Prop where
  /-- Vertices in the same `π`-fiber carry zero arrows between one another. -/
  fiber_arrows_eq_zero : ∀ u v : V, π u = π v → Q.arrows u v = 0
  /-- After group mutation along any fiber `k`, equal-fiber vertices still carry zero arrows. -/
  groupMutate_fiber_arrows_eq_zero :
    ∀ (k : K) (u v : V), π u = π v → (Q.groupMutate π k).arrows u v = 0

namespace IsQuiverFolding

/-- Under `IsQuiverFolding Q π`, `Q.toMatrix` vanishes between equal-fiber vertices. -/
theorem toMatrix_eq_zero_of_fiber_eq [Fintype V] [DecidableEq V] [DecidableEq K]
    {Q : ClusterQuiver V} {π : V → K} (h : IsQuiverFolding Q π) {u v : V} (huv : π u = π v) :
    Q.toMatrix u v = 0 :=
  (Q.toMatrix_apply_eq_zero_iff u v).mpr
    ⟨h.fiber_arrows_eq_zero u v huv, h.fiber_arrows_eq_zero v u huv.symm⟩

/-- Under `IsQuiverFolding Q π`, `Q.groupMutate π k` is independent of the fiber ordering. -/
theorem groupMutate_eq_mutateList [Fintype V] [DecidableEq V] [DecidableEq K]
    {Q : ClusterQuiver V} {π : V → K} (h : IsQuiverFolding Q π) {k : K} {l : List V}
    (hl : l.Nodup) (hlk : ∀ v, v ∈ l ↔ π v = k) : Q.groupMutate π k = Q.mutateList l :=
  Q.groupMutate_eq_mutateList π hl hlk fun u v hu hv ↦ h.fiber_arrows_eq_zero u v (hu.trans hv.symm)

/-- Under `IsQuiverFolding Q π`, `Q.groupMutate π k` is involutive in every fiber `k`. -/
theorem groupMutate_groupMutate [Fintype V] [DecidableEq V] [DecidableEq K]
    {Q : ClusterQuiver V} {π : V → K} (h : IsQuiverFolding Q π) (k : K) :
    (Q.groupMutate π k).groupMutate π k = Q :=
  Q.groupMutate_groupMutate π fun u v hu hv ↦ h.fiber_arrows_eq_zero u v (hu.trans hv.symm)

end IsQuiverFolding

/-- The bipartite $A_3$ cluster quiver `0 ← 1 → 2` on `Fin 3`. -/
def a3Quiver : ClusterQuiver (Fin 3) where
  arrows u v := if u = 1 ∧ (v = 0 ∨ v = 2) then 1 else 0
  loopless v := by fin_cases v <;> decide
  no_two_cycles u v := by fin_cases u <;> fin_cases v <;> decide

/-- The folding projection `Fin 3 → Fin 2` identifying outer vertices `0` and `2` into fiber `0`
and sending middle vertex `1` to fiber `1`. -/
def a3FoldMap (v : Fin 3) : Fin 2 :=
  if v = 1 then 1 else 0

/-- `a3FoldMap` is a valid quiver folding of `a3Quiver` with two-element fiber `{0, 2}`. -/
theorem isQuiverFolding_a3Quiver : IsQuiverFolding a3Quiver a3FoldMap where
  fiber_arrows_eq_zero u v huv := by
    revert huv; fin_cases u <;> fin_cases v <;> decide
  groupMutate_fiber_arrows_eq_zero k u v huv := by
    fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · have hl : ([0, 2] : List (Fin 3)).Nodup := by decide
      have hlk : ∀ w : Fin 3, w ∈ ([0, 2] : List (Fin 3)) ↔ a3FoldMap w = 0 := by
        intro w; fin_cases w <;> decide
      rw [a3Quiver.groupMutate_eq_mutateList a3FoldMap hl hlk
        (fun x y hx hy ↦ by revert hx hy; fin_cases x <;> fin_cases y <;> decide)]
      revert huv; fin_cases u <;> fin_cases v <;> decide
    · have hl : ([1] : List (Fin 3)).Nodup := by decide
      have hlk : ∀ w : Fin 3, w ∈ ([1] : List (Fin 3)) ↔ a3FoldMap w = 1 := by
        intro w; fin_cases w <;> decide
      rw [a3Quiver.groupMutate_eq_mutateList a3FoldMap hl hlk
        (fun x y hx hy ↦ by revert hx hy; fin_cases x <;> fin_cases y <;> decide)]
      revert huv; fin_cases u <;> fin_cases v <;> decide

end QuiverFolding

end ClusterAlgebra
