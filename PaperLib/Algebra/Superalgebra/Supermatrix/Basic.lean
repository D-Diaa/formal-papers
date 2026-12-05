module

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.Berezinian

/-!
# Rectangular Supermatrices, Supertrace Cyclicity, and Parity-Flip Symmetry

This module develops rectangular `(m₁ | n₁) × (m₂ | n₂)` parity-block supermatrices
`PaperLib.Superalgebra.RectSupermatrix 𝒜 m₁ n₁ m₂ n₂` over a `ZMod 2`-graded `R₀`-module
`𝒜 : ZMod 2 → Submodule R₀ A`, together with heterogeneous matrix multiplication `hMul`, the square
ring structure on `RectSupermatrix 𝒜 m n m n`, rectangular supertrace cyclicity, Wishart
power-trace duality, and the parity-flip symmetry operator `parityFlip` / `parityFlipEven`.

## Main declarations

- `PaperLib.Superalgebra.RectSupermatrix`: `@[ext]` structure of `(m₁ | n₁) × (m₂ | n₂)`
  parity-block supermatrices `(P, Q, R, S)`.
- `PaperLib.Superalgebra.RectSupermatrix.toMatrix`,
  `PaperLib.Superalgebra.RectSupermatrix.toMatrix_injective`,
  `PaperLib.Superalgebra.RectSupermatrix.instAddCommGroup`,
  `PaperLib.Superalgebra.RectSupermatrix.instModule`,
  `PaperLib.Superalgebra.RectSupermatrix.toEvenSupermatrix`: ambient block-matrix embedding, module
  structure, and linear equivalence with `PaperLib.Superalgebra.EvenSupermatrix`.
- `PaperLib.Superalgebra.RectSupermatrix.hMul`,
  `PaperLib.Superalgebra.RectSupermatrix.toMatrix_hMul`,
  `PaperLib.Superalgebra.RectSupermatrix.hMul_assoc`,
  `PaperLib.Superalgebra.RectSupermatrix.instRing`,
  `PaperLib.Superalgebra.RectSupermatrix.instAlgebra`: heterogeneous rectangular supermatrix
  multiplication, associativity, and square `R₀`-algebra structure.
- `PaperLib.Superalgebra.RectSupermatrix.rectSupertrace`,
  `PaperLib.Superalgebra.RectSupermatrix.supertrace`,
  `PaperLib.Superalgebra.RectSupermatrix.rectSupertrace_hMul_comm`,
  `PaperLib.Superalgebra.RectSupermatrix.supertrace_wishart_pow_eq`: rectangular supertrace, Koszul
  cyclicity `(M.hMul N).rectSupertrace = (N.hMul M).rectSupertrace`, and Wishart power-trace
  duality `((W.hMul V) ^ k).supertrace = ((V.hMul W) ^ k).supertrace` for `k ≥ 1`.
- `PaperLib.Superalgebra.RectSupermatrix.parityFlip`,
  `PaperLib.Superalgebra.EvenSupermatrix.parityFlipEven`,
  `PaperLib.Superalgebra.RectSupermatrix.parityFlip_parityFlip`,
  `PaperLib.Superalgebra.RectSupermatrix.parityFlip_hMul_of_bottom_zero`,
  `PaperLib.Superalgebra.EvenSupermatrix.parityFlipEven_berezinian`: parity-flip symmetry
  operator, anti-involutivity `M.parityFlip.parityFlip = -M`, bottom-zero multiplicativity, and
  the Berezinian inversion identity
  `(parityFlipEven M).berezinian = (-1) ^ |n| * M.berezinian⁻¹`.
-/

public section

open scoped Matrix
open Superalgebra

namespace PaperLib.Superalgebra

/-! ### Rectangular parity-block supermatrices and ambient embedding -/

/-- Bundled `(m₁ | n₁) × (m₂ | n₂)` rectangular parity-block supermatrix `(P, Q, R, S)` over
`𝒜`. -/
@[ext] structure RectSupermatrix {A σ : Type*} [SetLike σ A]
    (𝒜 : ZMod 2 → σ) (m₁ n₁ m₂ n₂ : Type*) where
  /-- Top-left `(m₁ × m₂)` even block. -/
  P : Matrix m₁ m₂ ↥(𝒜 0)
  /-- Top-right `(m₁ × n₂)` odd block. -/
  Q : Matrix m₁ n₂ ↥(𝒜 1)
  /-- Bottom-left `(n₁ × m₂)` odd block. -/
  R : Matrix n₁ m₂ ↥(𝒜 1)
  /-- Bottom-right `(n₁ × n₂)` even block. -/
  S : Matrix n₁ n₂ ↥(𝒜 0)

namespace RectSupermatrix

section Basic
variable {A σ m₁ n₁ m₂ n₂ : Type*} [SetLike σ A] {𝒜 : ZMod 2 → σ}

/-- Ambient block matrix in `Matrix (m₁ ⊕ n₁) (m₂ ⊕ n₂) A` formed by coercing all four blocks. -/
@[expose] def toMatrix (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : Matrix (m₁ ⊕ n₁) (m₂ ⊕ n₂) A :=
  Matrix.fromBlocks (M.P.map Subtype.val) (M.Q.map Subtype.val)
    (M.R.map Subtype.val) (M.S.map Subtype.val)

/-- Definitional unfolding of `M.toMatrix`. -/
theorem toMatrix_def (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : M.toMatrix =
    Matrix.fromBlocks (M.P.map Subtype.val) (M.Q.map Subtype.val)
      (M.R.map Subtype.val) (M.S.map Subtype.val) := rfl

/-- The top-left block of `M.toMatrix` is `M.P.map Subtype.val`. -/
@[simp, grind =] theorem toBlocks₁₁_toMatrix (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.toMatrix.toBlocks₁₁ = M.P.map Subtype.val := rfl

/-- The top-right block of `M.toMatrix` is `M.Q.map Subtype.val`. -/
@[simp, grind =] theorem toBlocks₁₂_toMatrix (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.toMatrix.toBlocks₁₂ = M.Q.map Subtype.val := rfl

/-- The bottom-left block of `M.toMatrix` is `M.R.map Subtype.val`. -/
@[simp, grind =] theorem toBlocks₂₁_toMatrix (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.toMatrix.toBlocks₂₁ = M.R.map Subtype.val := rfl

/-- The bottom-right block of `M.toMatrix` is `M.S.map Subtype.val`. -/
@[simp, grind =] theorem toBlocks₂₂_toMatrix (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.toMatrix.toBlocks₂₂ = M.S.map Subtype.val := rfl

/-- The ambient embedding `toMatrix` is injective. -/
theorem toMatrix_injective :
    Function.Injective (toMatrix : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂ → Matrix (m₁ ⊕ n₁) (m₂ ⊕ n₂) A) :=
  fun _ _ h ↦ by
    rw [toMatrix_def, toMatrix_def, Matrix.fromBlocks_inj] at h
    exact RectSupermatrix.ext (Matrix.map_injective Subtype.val_injective h.1)
      (Matrix.map_injective Subtype.val_injective h.2.1)
      (Matrix.map_injective Subtype.val_injective h.2.2.1)
      (Matrix.map_injective Subtype.val_injective h.2.2.2)

end Basic

section AdditiveStructure
variable {R₀ A m₁ n₁ m₂ n₂ : Type*} [Ring R₀] [Ring A] [Module R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A}

/-- Zero rectangular supermatrix. -/
instance instZero : Zero (RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Entrywise addition of rectangular supermatrices. -/
instance instAdd : Add (RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :=
  ⟨fun M₁ M₂ ↦ ⟨M₁.P + M₂.P, M₁.Q + M₂.Q, M₁.R + M₂.R, M₁.S + M₂.S⟩⟩

/-- Entrywise negation of rectangular supermatrices. -/
instance instNeg : Neg (RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :=
  ⟨fun M ↦ ⟨-M.P, -M.Q, -M.R, -M.S⟩⟩

/-- Entrywise subtraction of rectangular supermatrices. -/
instance instSub : Sub (RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :=
  ⟨fun M₁ M₂ ↦ ⟨M₁.P - M₂.P, M₁.Q - M₂.Q, M₁.R - M₂.R, M₁.S - M₂.S⟩⟩

/-- Entrywise scalar action on rectangular supermatrices. -/
instance instSMul {S₀ : Type*} [SMul S₀ ↥(𝒜 0)] [SMul S₀ ↥(𝒜 1)] :
    SMul S₀ (RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :=
  ⟨fun c M ↦ ⟨c • M.P, c • M.Q, c • M.R, c • M.S⟩⟩

@[simp, grind =] theorem zero_P : (0 : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂).P = 0 := rfl

@[simp, grind =] theorem zero_Q : (0 : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂).Q = 0 := rfl

@[simp, grind =] theorem zero_R : (0 : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂).R = 0 := rfl

@[simp, grind =] theorem zero_S : (0 : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂).S = 0 := rfl

@[simp, grind =] theorem add_P (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ + M₂).P = M₁.P + M₂.P := rfl

@[simp, grind =] theorem add_Q (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ + M₂).Q = M₁.Q + M₂.Q := rfl

@[simp, grind =] theorem add_R (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ + M₂).R = M₁.R + M₂.R := rfl

@[simp, grind =] theorem add_S (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ + M₂).S = M₁.S + M₂.S := rfl

@[simp, grind =] theorem neg_P (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : (-M).P = -M.P := rfl

@[simp, grind =] theorem neg_Q (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : (-M).Q = -M.Q := rfl

@[simp, grind =] theorem neg_R (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : (-M).R = -M.R := rfl

@[simp, grind =] theorem neg_S (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : (-M).S = -M.S := rfl

@[simp, grind =] theorem sub_P (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ - M₂).P = M₁.P - M₂.P := rfl

@[simp, grind =] theorem sub_Q (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ - M₂).Q = M₁.Q - M₂.Q := rfl

@[simp, grind =] theorem sub_R (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ - M₂).R = M₁.R - M₂.R := rfl

@[simp, grind =] theorem sub_S (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ - M₂).S = M₁.S - M₂.S := rfl

@[simp, grind =] theorem smul_P {S₀ : Type*} [SMul S₀ ↥(𝒜 0)] [SMul S₀ ↥(𝒜 1)]
    (c : S₀) (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : (c • M).P = c • M.P := rfl

@[simp, grind =] theorem smul_Q {S₀ : Type*} [SMul S₀ ↥(𝒜 0)] [SMul S₀ ↥(𝒜 1)]
    (c : S₀) (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : (c • M).Q = c • M.Q := rfl

@[simp, grind =] theorem smul_R {S₀ : Type*} [SMul S₀ ↥(𝒜 0)] [SMul S₀ ↥(𝒜 1)]
    (c : S₀) (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : (c • M).R = c • M.R := rfl

@[simp, grind =] theorem smul_S {S₀ : Type*} [SMul S₀ ↥(𝒜 0)] [SMul S₀ ↥(𝒜 1)]
    (c : S₀) (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) : (c • M).S = c • M.S := rfl

/-- `toMatrix` sends `0` to `0`. -/
@[simp, grind =] theorem toMatrix_zero : (0 : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂).toMatrix = 0 := by
  ext (_ | _) (_ | _) : 1 <;> rfl

/-- `toMatrix` preserves addition. -/
@[simp, grind =] theorem toMatrix_add (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ + M₂).toMatrix = M₁.toMatrix + M₂.toMatrix := by ext (_ | _) (_ | _) : 1 <;> rfl

/-- `toMatrix` preserves negation. -/
@[simp, grind =] theorem toMatrix_neg (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (-M).toMatrix = -M.toMatrix := by ext (_ | _) (_ | _) : 1 <;> rfl

/-- `toMatrix` preserves subtraction. -/
@[simp, grind =] theorem toMatrix_sub (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ - M₂).toMatrix = M₁.toMatrix - M₂.toMatrix := by ext (_ | _) (_ | _) : 1 <;> rfl

/-- `toMatrix` preserves `R₀`-scalar multiplication. -/
@[simp, grind =] theorem toMatrix_smul (r : R₀) (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (r • M).toMatrix = r • M.toMatrix := by ext (_ | _) (_ | _) : 1 <;> rfl

/-- Additive commutative group structure on `RectSupermatrix 𝒜 m₁ n₁ m₂ n₂`. -/
instance instAddCommGroup : AddCommGroup (RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :=
  Function.Injective.addCommGroup toMatrix toMatrix_injective toMatrix_zero toMatrix_add
    toMatrix_neg toMatrix_sub (fun _ _ ↦ by ext (_ | _) (_ | _) : 1 <;> rfl)
    (fun _ _ ↦ by ext (_ | _) (_ | _) : 1 <;> rfl)

/-- `R₀`-module structure on `RectSupermatrix 𝒜 m₁ n₁ m₂ n₂`. -/
instance instModule : Module R₀ (RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :=
  Function.Injective.module R₀ ⟨⟨toMatrix, toMatrix_zero⟩, toMatrix_add⟩ toMatrix_injective
    toMatrix_smul

/-- Canonical `R₀`-linear isomorphism identifying square `RectSupermatrix 𝒜 m n m n` with
`EvenSupermatrix 𝒜 m n`. -/
@[expose] def toEvenSupermatrix {m n : Type*} :
    RectSupermatrix 𝒜 m n m n ≃ₗ[R₀] EvenSupermatrix 𝒜 m n where
  toFun M := ⟨M.P, M.Q, M.R, M.S⟩
  invFun M := ⟨M.P, M.Q, M.R, M.S⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `toEvenSupermatrix`. -/
theorem toEvenSupermatrix_def {m n : Type*} :
    (toEvenSupermatrix : RectSupermatrix 𝒜 m n m n ≃ₗ[R₀] EvenSupermatrix 𝒜 m n) =
      ⟨⟨⟨fun M ↦ ⟨M.P, M.Q, M.R, M.S⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
        fun M ↦ ⟨M.P, M.Q, M.R, M.S⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem toEvenSupermatrix_apply {m n : Type*} (M : RectSupermatrix 𝒜 m n m n) :
    toEvenSupermatrix M = ⟨M.P, M.Q, M.R, M.S⟩ := rfl

@[simp, grind =] theorem toEvenSupermatrix_symm_apply {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    (toEvenSupermatrix (𝒜 := 𝒜)).symm M = ⟨M.P, M.Q, M.R, M.S⟩ := rfl

@[grind =] theorem toMatrix_toEvenSupermatrix {m n : Type*} (M : RectSupermatrix 𝒜 m n m n) :
    M.toEvenSupermatrix.toMatrix = M.toMatrix := rfl

@[grind =] theorem toMatrix_toEvenSupermatrix_symm {m n : Type*}
    (M : EvenSupermatrix 𝒜 m n) :
    ((toEvenSupermatrix (𝒜 := 𝒜)).symm M).toMatrix = M.toMatrix := rfl

end AdditiveStructure

/-! ### Heterogeneous multiplication and square supermatrix algebra -/

section Multiplication
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [SetLike.GradedMonoid 𝒜]

/-- Heterogeneous multiplication of `(m₁ | n₁) × (m₂ | n₂)` and `(m₂ | n₂) × (m₃ | n₃)`
rectangular supermatrices. -/
@[expose] def hMul {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    RectSupermatrix 𝒜 m₁ n₁ m₃ n₃ where
  P := M.P * N.P + oddMulOdd M.Q N.R
  Q := evenOddMulLeft M.P N.Q + evenOddMulRight M.Q N.S
  R := evenOddMulRight M.R N.P + evenOddMulLeft M.S N.R
  S := oddMulOdd M.R N.Q + M.S * N.S

/-- Definitional unfolding of `M.hMul N`. -/
theorem hMul_def {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    M.hMul N = ⟨M.P * N.P + oddMulOdd M.Q N.R,
      evenOddMulLeft M.P N.Q + evenOddMulRight M.Q N.S,
      evenOddMulRight M.R N.P + evenOddMulLeft M.S N.R,
      oddMulOdd M.R N.Q + M.S * N.S⟩ := rfl

@[simp, grind =] theorem hMul_P {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    (M.hMul N).P = M.P * N.P + oddMulOdd M.Q N.R := rfl

@[simp, grind =] theorem hMul_Q {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    (M.hMul N).Q = evenOddMulLeft M.P N.Q + evenOddMulRight M.Q N.S := rfl

@[simp, grind =] theorem hMul_R {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    (M.hMul N).R = evenOddMulRight M.R N.P + evenOddMulLeft M.S N.R := rfl

@[simp, grind =] theorem hMul_S {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    (M.hMul N).S = oddMulOdd M.R N.Q + M.S * N.S := rfl

/-- `toMatrix` intertwines heterogeneous multiplication `hMul` with ambient block matrix
multiplication. -/
@[simp, grind =] theorem toMatrix_hMul {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    (M.hMul N).toMatrix = M.toMatrix * N.toMatrix := by
  rw [toMatrix_def, toMatrix_def, toMatrix_def, Matrix.fromBlocks_multiply]
  refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> (ext : 1; simp [Matrix.mul_apply])

/-- Associativity of heterogeneous rectangular supermatrix multiplication `hMul`. -/
theorem hMul_assoc {m₁ n₁ m₂ n₂ m₃ n₃ m₄ n₄ : Type*}
    [Fintype m₂] [Fintype n₂] [Fintype m₃] [Fintype n₃]
    (M₁ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (M₂ : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃)
    (M₃ : RectSupermatrix 𝒜 m₃ n₃ m₄ n₄) :
    (M₁.hMul M₂).hMul M₃ = M₁.hMul (M₂.hMul M₃) :=
  toMatrix_injective <| by simp only [toMatrix_hMul, Matrix.mul_assoc]

@[simp, grind =] theorem zero_hMul {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    (0 : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂).hMul N = 0 :=
  toMatrix_injective <| by simp

@[simp, grind =] theorem hMul_zero {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.hMul (0 : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) = 0 :=
  toMatrix_injective <| by simp

theorem add_hMul {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    (M₁ + M₂).hMul N = M₁.hMul N + M₂.hMul N :=
  toMatrix_injective <| by simp [Matrix.add_mul]

theorem hMul_add {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N₁ N₂ : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    M.hMul (N₁ + N₂) = M.hMul N₁ + M.hMul N₂ :=
  toMatrix_injective <| by simp [Matrix.mul_add]

@[simp, grind =] theorem neg_hMul {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    (-M).hMul N = -(M.hMul N) :=
  toMatrix_injective <| by simp

@[simp, grind =] theorem hMul_neg {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    M.hMul (-N) = -(M.hMul N) :=
  toMatrix_injective <| by simp

@[simp, grind =] theorem smul_hMul {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (r : R₀) (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    (r • M).hMul N = r • (M.hMul N) :=
  toMatrix_injective <| by simp

@[simp, grind =] theorem hMul_smul {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (r : R₀) (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃) :
    M.hMul (r • N) = r • (M.hMul N) :=
  toMatrix_injective <| by simp

/-- Identity square rectangular supermatrix `⟨1, 0, 0, 1⟩`. -/
instance instOne {m n : Type*} [DecidableEq m] [DecidableEq n] :
    One (RectSupermatrix 𝒜 m n m n) := ⟨⟨1, 0, 0, 1⟩⟩

/-- Multiplication on square rectangular supermatrices given by `hMul`. -/
instance instMul {m n : Type*} [Fintype m] [Fintype n] :
    Mul (RectSupermatrix 𝒜 m n m n) := ⟨hMul⟩

@[simp, grind =] theorem one_P {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : RectSupermatrix 𝒜 m n m n).P = 1 := rfl

@[simp, grind =] theorem one_Q {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : RectSupermatrix 𝒜 m n m n).Q = 0 := rfl

@[simp, grind =] theorem one_R {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : RectSupermatrix 𝒜 m n m n).R = 0 := rfl

@[simp, grind =] theorem one_S {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : RectSupermatrix 𝒜 m n m n).S = 1 := rfl

theorem mul_eq_hMul {m n : Type*} [Fintype m] [Fintype n]
    (M₁ M₂ : RectSupermatrix 𝒜 m n m n) : M₁ * M₂ = M₁.hMul M₂ := rfl

@[simp, grind =] theorem toMatrix_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : RectSupermatrix 𝒜 m n m n).toMatrix = 1 := by
  ext (_ | _) (_ | _) : 1
  · simp only [toMatrix_def, one_P, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.one_apply,
      Sum.inl.injEq]; split_ifs <;> rfl
  · rfl
  · rfl
  · simp only [toMatrix_def, one_S, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.one_apply,
      Sum.inr.injEq]; split_ifs <;> rfl

@[simp, grind =] theorem toMatrix_mul {m n : Type*} [Fintype m] [Fintype n]
    (M₁ M₂ : RectSupermatrix 𝒜 m n m n) :
    (M₁ * M₂).toMatrix = M₁.toMatrix * M₂.toMatrix :=
  toMatrix_hMul M₁ M₂

/-- Associative unital ring structure on square `RectSupermatrix 𝒜 m n m n`. -/
instance instRing {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    Ring (RectSupermatrix 𝒜 m n m n) where
  __ := instAddCommGroup; __ := instOne; __ := instMul
  left_distrib _ _ _ := toMatrix_injective <| by simp [mul_add]
  right_distrib _ _ _ := toMatrix_injective <| by simp [add_mul]
  zero_mul _ := toMatrix_injective <| by simp
  mul_zero _ := toMatrix_injective <| by simp
  mul_assoc _ _ _ := toMatrix_injective <| by simp [mul_assoc]
  one_mul _ := toMatrix_injective <| by simp
  mul_one _ := toMatrix_injective <| by simp

/-- `R₀`-algebra structure on square `RectSupermatrix 𝒜 m n m n`. -/
instance instAlgebra {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    Algebra R₀ (RectSupermatrix 𝒜 m n m n) :=
  Algebra.ofModule (fun _ _ _ ↦ toMatrix_injective <| by simp)
    (fun _ _ _ ↦ toMatrix_injective <| by simp)

@[grind =] theorem toEvenSupermatrix_hMul {m n : Type*} [Fintype m] [Fintype n]
    (M N : RectSupermatrix 𝒜 m n m n) :
    (M.hMul N).toEvenSupermatrix = M.toEvenSupermatrix * N.toEvenSupermatrix := rfl

end Multiplication

/-! ### Rectangular supertrace, cyclicity, and Wishart power-trace duality -/

section Supertrace
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A}

/-- Rectangular supertrace `tr(M.P) - tr(M.S) ∈ ↥(𝒜 0)` of a square rectangular supermatrix
`M : RectSupermatrix 𝒜 m n m n`. -/
@[expose] def rectSupertrace {m n : Type*} [Fintype m] [Fintype n]
    (M : RectSupermatrix 𝒜 m n m n) : ↥(𝒜 0) :=
  M.P.trace - M.S.trace

/-- Definitional unfolding of `M.rectSupertrace`. -/
theorem rectSupertrace_def {m n : Type*} [Fintype m] [Fintype n] (M : RectSupermatrix 𝒜 m n m n) :
    M.rectSupertrace = M.P.trace - M.S.trace := rfl

/-- Supertrace accessor on square `RectSupermatrix 𝒜 m n m n`, equal to `M.rectSupertrace`. -/
@[expose] def supertrace {m n : Type*} [Fintype m] [Fintype n]
    (M : RectSupermatrix 𝒜 m n m n) : ↥(𝒜 0) :=
  M.P.trace - M.S.trace

/-- Definitional unfolding of `M.supertrace`. -/
theorem supertrace_def {m n : Type*} [Fintype m] [Fintype n] (M : RectSupermatrix 𝒜 m n m n) :
    M.supertrace = M.P.trace - M.S.trace := rfl

@[simp, grind =] theorem supertrace_eq_rectSupertrace {m n : Type*} [Fintype m] [Fintype n]
    (M : RectSupermatrix 𝒜 m n m n) : M.supertrace = M.rectSupertrace := rfl

@[grind =] theorem toEvenSupermatrix_supertrace {m n : Type*} [Fintype m] [Fintype n]
    (M : RectSupermatrix 𝒜 m n m n) : M.toEvenSupermatrix.supertrace = M.rectSupertrace := rfl

theorem coe_rectSupertrace {m n : Type*} [Fintype m] [Fintype n]
    (M : RectSupermatrix 𝒜 m n m n) :
    (M.rectSupertrace : A) = matrixSupertrace M.toMatrix :=
  M.toEvenSupermatrix.coe_supertrace

private lemma trace_even_mul_even_rect [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
    {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (P₁ : Matrix m₁ m₂ ↥(𝒜 0)) (P₂ : Matrix m₂ m₁ ↥(𝒜 0)) :
    (P₁ * P₂).trace = (P₂ * P₁).trace :=
  Subtype.ext <| by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Submodule.coe_sum,
      SetLike.GradeZero.coe_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact (commute_of_mem_zero (P₁ i j).2 (P₂ j i : A)).eq

private lemma trace_oddMulOdd_comm_rect [SetLike.GradedMonoid 𝒜] [IsSuperCommutative 𝒜]
    {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m n ↥(𝒜 1)) (R : Matrix n m ↥(𝒜 1)) :
    (oddMulOdd Q R).trace = -(oddMulOdd R Q).trace :=
  Subtype.ext <| by
    simp only [Matrix.trace, Matrix.diag, coe_oddMulOdd_apply, Submodule.coe_neg,
      Submodule.coe_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact odd_mul_odd_comm (Q i j).2 (R j i).2

/-- **Rectangular supertrace cyclicity**: over a supercommutative `R₀`-superalgebra,
`(M.hMul N).rectSupertrace = (N.hMul M).rectSupertrace` for all rectangular supermatrices
`M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂` and `N : RectSupermatrix 𝒜 m₂ n₂ m₁ n₁`. -/
theorem rectSupertrace_hMul_comm [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₁ n₁) :
    (M.hMul N).rectSupertrace = (N.hMul M).rectSupertrace := by
  simp only [rectSupertrace_def, hMul_P, hMul_S, Matrix.trace_add]
  rw [trace_even_mul_even_rect M.P N.P, trace_even_mul_even_rect M.S N.S,
    trace_oddMulOdd_comm_rect M.Q N.R, trace_oddMulOdd_comm_rect M.R N.Q]
  abel

private lemma hMul_pow_succ_shift [SetLike.GradedMonoid 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (W : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (V : RectSupermatrix 𝒜 m₂ n₂ m₁ n₁) (r : ℕ) :
    (W.hMul V) ^ (r + 1) = W.hMul ((V.hMul W) ^ r |>.hMul V) := by
  induction r with
  | zero =>
    rw [pow_one, pow_zero]
    exact toMatrix_injective <| by simp
  | succ r ih =>
    calc (W.hMul V) ^ (r + 2)
        = (W.hMul V) ^ (r + 1) * (W.hMul V) := pow_succ _ (r + 1)
      _ = (W.hMul (((V.hMul W) ^ r).hMul V)).hMul (W.hMul V) := by rw [ih, mul_eq_hMul]
      _ = W.hMul ((((V.hMul W) ^ r).hMul V).hMul (W.hMul V)) := hMul_assoc _ _ _
      _ = W.hMul ((((V.hMul W) ^ r).hMul (V.hMul W)).hMul V) := by
          rw [hMul_assoc ((V.hMul W) ^ r) V (W.hMul V), ← hMul_assoc V W V,
            ← hMul_assoc ((V.hMul W) ^ r) (V.hMul W) V]
      _ = W.hMul (((V.hMul W) ^ (r + 1)).hMul V) := by
          rw [← mul_eq_hMul ((V.hMul W) ^ r) (V.hMul W), ← pow_succ]

/-- **Wishart power-trace duality**: for any `k ≥ 1` and rectangular supermatrices
`W : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂` and `V : RectSupermatrix 𝒜 m₂ n₂ m₁ n₁` over a
supercommutative `R₀`-superalgebra, `((W.hMul V) ^ k).supertrace = ((V.hMul W) ^ k).supertrace`. -/
theorem supertrace_wishart_pow_eq [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
    {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (W : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (V : RectSupermatrix 𝒜 m₂ n₂ m₁ n₁) :
    ∀ k ≥ 1, ((W.hMul V) ^ k).supertrace = ((V.hMul W) ^ k).supertrace := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [supertrace_eq_rectSupertrace, supertrace_eq_rectSupertrace, hMul_pow_succ_shift W V r,
    rectSupertrace_hMul_comm W (((V.hMul W) ^ r).hMul V),
    hMul_assoc ((V.hMul W) ^ r) V W, ← mul_eq_hMul ((V.hMul W) ^ r) (V.hMul W), ← pow_succ]

end Supertrace

/-! ### Parity-flip symmetry operator and Berezinian inversion -/

section ParityFlip
variable {R₀ A : Type*} [Ring R₀] [Ring A] [Module R₀ A] {𝒜 : ZMod 2 → Submodule R₀ A}

/-- Parity-flip symmetry operator sending an `(m₁ | n₁) × (m₂ | n₂)` supermatrix `(P, Q, R, S)` to
the `(n₁ | m₁) × (n₂ | m₂)` supermatrix `(-S, -R, Q, P)`. -/
@[expose] def parityFlip {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    RectSupermatrix 𝒜 n₁ m₁ n₂ m₂ :=
  ⟨-M.S, -M.R, M.Q, M.P⟩

/-- Definitional unfolding of `M.parityFlip`. -/
theorem parityFlip_def {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.parityFlip = ⟨-M.S, -M.R, M.Q, M.P⟩ := rfl

@[simp, grind =] theorem parityFlip_P {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.parityFlip.P = -M.S := rfl

@[simp, grind =] theorem parityFlip_Q {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.parityFlip.Q = -M.R := rfl

@[simp, grind =] theorem parityFlip_R {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.parityFlip.R = M.Q := rfl

@[simp, grind =] theorem parityFlip_S {m₁ n₁ m₂ n₂ : Type*} (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.parityFlip.S = M.P := rfl

/-- Double application of `parityFlip` negates a rectangular supermatrix:
`M.parityFlip.parityFlip = -M`. -/
@[simp, grind =] theorem parityFlip_parityFlip {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    M.parityFlip.parityFlip = -M := by
  ext <;> simp

@[simp, grind =] theorem parityFlip_zero {m₁ n₁ m₂ n₂ : Type*} :
    (0 : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂).parityFlip = 0 := by
  ext <;> simp

@[simp, grind =] theorem parityFlip_add {m₁ n₁ m₂ n₂ : Type*}
    (M₁ M₂ : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (M₁ + M₂).parityFlip = M₁.parityFlip + M₂.parityFlip := by
  ext <;> simp [add_comm]

@[simp, grind =] theorem parityFlip_neg {m₁ n₁ m₂ n₂ : Type*}
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (-M).parityFlip = -M.parityFlip := by
  ext <;> simp

@[simp, grind =] theorem parityFlip_smul {m₁ n₁ m₂ n₂ : Type*} (r : R₀)
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) :
    (r • M).parityFlip = r • M.parityFlip := by
  ext <;> simp

end ParityFlip

section ParityFlipMul
variable {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [SetLike.GradedMonoid 𝒜]

/-- Multiplicativity of `parityFlip` when the right factor has vanishing bottom row blocks
(`N.R = 0` and `N.S = 0`). -/
theorem parityFlip_hMul_of_bottom_zero {m₁ n₁ m₂ n₂ m₃ n₃ : Type*} [Fintype m₂] [Fintype n₂]
    (M : RectSupermatrix 𝒜 m₁ n₁ m₂ n₂) (N : RectSupermatrix 𝒜 m₂ n₂ m₃ n₃)
    (hR : N.R = 0) (hS : N.S = 0) :
    M.parityFlip.hMul N.parityFlip = (M.hMul N).parityFlip := by
  ext i j : 2
  · exact Subtype.ext (by simp [parityFlip, hR, hS, Finset.sum_neg_distrib])
  · exact Subtype.ext (by simp [parityFlip, hR, hS, Finset.sum_neg_distrib])
  · simp [parityFlip, hR, hS]
  · simp [parityFlip, hR, hS]

end ParityFlipMul

end RectSupermatrix

namespace EvenSupermatrix

section ParityFlipEven
variable {R₀ A : Type*} [Ring R₀] [Ring A] [Module R₀ A] {𝒜 : ZMod 2 → Submodule R₀ A}

/-- Parity-flip symmetry operator on square even supermatrices sending `(P, Q, R, S)` to
`(-S, -R, Q, P)`. -/
@[expose] def parityFlipEven {m n : Type*} (M : EvenSupermatrix 𝒜 m n) : EvenSupermatrix 𝒜 n m :=
  ⟨-M.S, -M.R, M.Q, M.P⟩

/-- Definitional unfolding of `parityFlipEven M`. -/
theorem parityFlipEven_def {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    parityFlipEven M = ⟨-M.S, -M.R, M.Q, M.P⟩ := rfl

@[simp, grind =] theorem parityFlipEven_P {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    (parityFlipEven M).P = -M.S := rfl

@[simp, grind =] theorem parityFlipEven_Q {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    (parityFlipEven M).Q = -M.R := rfl

@[simp, grind =] theorem parityFlipEven_R {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    (parityFlipEven M).R = M.Q := rfl

@[simp, grind =] theorem parityFlipEven_S {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    (parityFlipEven M).S = M.P := rfl

/-- Double application of `parityFlipEven` negates `M`. -/
@[simp, grind =] theorem parityFlipEven_parityFlipEven {m n : Type*} (M : EvenSupermatrix 𝒜 m n) :
    parityFlipEven (parityFlipEven M) = -M := by
  ext i j : 2 <;> rfl

end ParityFlipEven

section ParityFlipBerezinian
variable {R₀ A m n : Type*} [CommRing R₀] [Invertible (2 : R₀)] [Ring A] [Algebra R₀ A]
variable {𝒜 : ZMod 2 → Submodule R₀ A} [GradedAlgebra 𝒜] [IsSuperCommutative 𝒜]
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Parity-flip Berezinian identity**: when `M.P` and `M.S` are units over `↥(𝒜 0)`,
`(parityFlipEven M).berezinian = (-1) ^ Fintype.card n * Ring.inverse M.berezinian`. -/
theorem parityFlipEven_berezinian (M : EvenSupermatrix 𝒜 m n)
    (hP : IsUnit M.P) (hS : IsUnit M.S) :
    (parityFlipEven M).berezinian = (-1) ^ Fintype.card n * Ring.inverse M.berezinian := by
  have hschurS : IsUnit (M.S - oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (M.isUnit_schurS_of_isUnit_S hS)
  have hodd : oddMulOdd (evenOddMulRight (-M.R) M.P⁻¹) M.Q =
      -oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q) := by
    ext i j : 2
    simp only [coe_oddMulOdd_apply, coe_evenOddMulRight_apply, coe_evenOddMulLeft_apply,
      Matrix.neg_apply, Submodule.coe_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact congrArg Neg.neg Finset.sum_comm
  have hber : M.berezinian =
      M.P.det * Ring.inverse (M.S - oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q)).det :=
    M.berezinian_eq_det_mul_inverse_schur hP hS
  have hinv_ber : Ring.inverse M.berezinian =
      (M.S - oddMulOdd M.R (evenOddMulLeft M.P⁻¹ M.Q)).det * Ring.inverse M.P.det := by
    rw [hber, Ring.mul_inverse_rev, Ring.inverse_inverse hschurS, mul_comm]
  rw [EvenSupermatrix.berezinian_def, parityFlipEven_P, parityFlipEven_Q,
    parityFlipEven_R, parityFlipEven_S, hodd, sub_neg_eq_add, add_comm (-M.S), ← sub_eq_add_neg,
    ← neg_sub, Matrix.det_neg, hinv_ber]
  ring

end ParityFlipBerezinian

end EvenSupermatrix

end PaperLib.Superalgebra
