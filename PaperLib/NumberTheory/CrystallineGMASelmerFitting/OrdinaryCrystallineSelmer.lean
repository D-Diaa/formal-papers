module

public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.OrdinaryFiltrationSelmer
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cocycle Extensions, Baer Sum, and Exact-Category Crystalline GMA Realization

This module constructs the genuine block-upper-triangular extension space `CocycleExtSpace` with
Baer sum, defines the category-cut local cohomology subspace `categorySelmerH1` for any closed
exact category `ExactRepCategory`, and proves Bellaïche–Chenevier Lemma 1.5.8 / Urban Prop. 3.2
via `GMAQuotientRep`, strictly under standard Lean axioms.

## Main declarations

* `MatrixRepSpace`, `CocycleExtSpace`, `cocycleExtRep`, `cocycleExtEquivOfCoboundary`,
  `baerPullbackFiltration`, `baerSumSurjection`, `categorySelmerH1`: genuine block-upper-triangular
  extension representations, Baer sum, and the `k`-subspace `H¹_𝒞(G, Ad(ρ₁, ρ₂; k))`.
* `gmaCocycleInK`, `GMAQuotientRep`, `gmaCocycleClass_mem_categorySelmerH1`,
  `gmaCocycleClass_mem_categorySelmerH1_of_quotient`: ambient GMA quotient realization theorem.
-/

public section

namespace NumberTheory.CrystallineGMASelmerFitting

open NumberTheory GaloisDeformation Matrix

/-! ### Section 1: Cocycle Extensions, Baer Sum, H¹_𝒞, and GMA Realization -/

/-- Wrapped vector space `d → k` carrying the left `G`-representation `g • v = ρ(g) *ᵥ v` for
`ρ : G →* GL d k`. -/
@[ext]
structure MatrixRepSpace {k G d : Type*} [CommRing k] [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.GeneralLinearGroup d k) where
  /-- Construct an element of `MatrixRepSpace ρ` from `d → k`. -/
  of ::
  /-- Underlying coordinate vector in `d → k`. -/
  val : d → k

namespace MatrixRepSpace
variable {k G d : Type*} [CommRing k] [Group G] [Fintype d] [DecidableEq d]
  {ρ : G →* Matrix.GeneralLinearGroup d k}

instance instAddCommGroup : AddCommGroup (MatrixRepSpace ρ) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := MatrixRepSpace.ext (add_assoc _ _ _)
  zero_add _ := MatrixRepSpace.ext (zero_add _)
  add_zero _ := MatrixRepSpace.ext (add_zero _)
  nsmul_zero _ := MatrixRepSpace.ext (zero_smul ℕ _)
  nsmul_succ _ _ := MatrixRepSpace.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := MatrixRepSpace.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := MatrixRepSpace.ext (zero_zsmul _)
  zsmul_succ' _ _ := MatrixRepSpace.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := MatrixRepSpace.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := MatrixRepSpace.ext (neg_add_cancel _)
  add_comm _ _ := MatrixRepSpace.ext (add_comm _ _)

instance instModule : Module k (MatrixRepSpace ρ) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := MatrixRepSpace.ext (one_smul k _)
  mul_smul _ _ _ := MatrixRepSpace.ext (mul_smul _ _ _)
  smul_zero _ := MatrixRepSpace.ext (smul_zero _)
  smul_add _ _ _ := MatrixRepSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := MatrixRepSpace.ext (add_smul _ _ _)
  zero_smul _ := MatrixRepSpace.ext (zero_smul k _)

instance instDistribMulAction : DistribMulAction G (MatrixRepSpace ρ) where
  smul g x := ⟨(ρ g : Matrix d d k) *ᵥ x.val⟩
  one_smul x := MatrixRepSpace.ext <| by
    change (ρ 1 : Matrix d d k) *ᵥ x.val = x.val; rw [map_one]; exact Matrix.one_mulVec x.val
  mul_smul g₁ g₂ x := MatrixRepSpace.ext <| by
    change (ρ (g₁ * g₂) : Matrix d d k) *ᵥ x.val =
      (ρ g₁ : Matrix d d k) *ᵥ ((ρ g₂ : Matrix d d k) *ᵥ x.val)
    rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
  smul_zero _ := MatrixRepSpace.ext (Matrix.mulVec_zero _)
  smul_add _ _ _ := MatrixRepSpace.ext (Matrix.mulVec_add _ _ _)

instance instSMulCommClass : SMulCommClass G k (MatrixRepSpace ρ) where
  smul_comm _ r x := MatrixRepSpace.ext (Matrix.mulVec_smul _ r x.val)

@[simp, grind =] theorem val_smul_group (g : G) (x : MatrixRepSpace ρ) :
    (g • x).val = (ρ g : Matrix d d k) *ᵥ x.val := by rfl
end MatrixRepSpace

private lemma matMulLeft_eq_mul {k d₁ d₂ : Type*} [CommRing k] [Fintype d₁]
    (A : Matrix d₁ d₁ k) (X : Matrix d₁ d₂ k) :
    matMulLeft A X = A * X := by ext i j; simp [matMulLeft_apply, Matrix.mul_apply]

private lemma matMulRight_eq_mul {k d₁ d₂ : Type*} [CommRing k] [Fintype d₂]
    (X : Matrix d₁ d₂ k) (D : Matrix d₂ d₂ k) :
    matMulRight X D = X * D := by ext i j; simp [matMulRight_apply, Matrix.mul_apply, mul_comm]

section CocycleExtensions
variable {k G d₁ d₂ : Type*} [CommRing k] [Group G]
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]

/-- Genuine block-upper-triangular extension representation `E_c = (d₁ → k) × (d₂ → k)` attached
to a `1`-cocycle `c ∈ Z¹(G, BlockGMAAdjoint ρ₁ ρ₂ k)`, with `G`-action
`g • (v₁, v₂) = (ρ₁(g) *ᵥ v₁ + c(g) *ᵥ (ρ₂(g) *ᵥ v₂), ρ₂(g) *ᵥ v₂)`. -/
@[ext]
structure CocycleExtSpace (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k)
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k)
    (c : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) where
  /-- First block coordinate in `d₁ → k`. -/
  fst : d₁ → k
  /-- Second block coordinate in `d₂ → k`. -/
  snd : d₂ → k

namespace CocycleExtSpace
variable {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k}
  {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
  {c : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)}

instance instAddCommGroup : AddCommGroup (CocycleExtSpace ρ₁ ρ₂ c) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := CocycleExtSpace.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := CocycleExtSpace.ext (zero_add _) (zero_add _)
  add_zero _ := CocycleExtSpace.ext (add_zero _) (add_zero _)
  nsmul_zero _ := CocycleExtSpace.ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ _ _ := CocycleExtSpace.ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := CocycleExtSpace.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := CocycleExtSpace.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := CocycleExtSpace.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := CocycleExtSpace.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := CocycleExtSpace.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := CocycleExtSpace.ext (add_comm _ _) (add_comm _ _)

instance instModule : Module k (CocycleExtSpace ρ₁ ρ₂ c) where
  smul r x := ⟨r • x.fst, r • x.snd⟩
  one_smul _ := CocycleExtSpace.ext (one_smul k _) (one_smul k _)
  mul_smul _ _ _ := CocycleExtSpace.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := CocycleExtSpace.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := CocycleExtSpace.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := CocycleExtSpace.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := CocycleExtSpace.ext (zero_smul k _) (zero_smul k _)

/-- Block-upper-triangular `G`-action on `CocycleExtSpace ρ₁ ρ₂ c`. -/
instance instDistribMulAction : DistribMulAction G (CocycleExtSpace ρ₁ ρ₂ c) where
  smul g x :=
    ⟨(ρ₁ g : Matrix d₁ d₁ k) *ᵥ x.fst +
        ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd),
      (ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd⟩
  one_smul x := by
    have hc1 : ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) 1).toMatrix = 0 := by
      rw [c.2.map_one, BlockGMAAdjoint.toMatrix_zero]
    apply CocycleExtSpace.ext
    · change (ρ₁ 1 : Matrix d₁ d₁ k) *ᵥ x.fst +
        ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) 1).toMatrix *ᵥ ((ρ₂ 1 : Matrix d₂ d₂ k) *ᵥ x.snd) =
        x.fst
      rw [hc1, Matrix.zero_mulVec, add_zero, map_one]; exact Matrix.one_mulVec x.fst
    · change (ρ₂ 1 : Matrix d₂ d₂ k) *ᵥ x.snd = x.snd
      rw [map_one]; exact Matrix.one_mulVec x.snd
  mul_smul g₁ g₂ x := by
    apply CocycleExtSpace.ext
    · change (ρ₁ (g₁ * g₂) : Matrix d₁ d₁ k) *ᵥ x.fst +
          ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) (g₁ * g₂)).toMatrix *ᵥ
            ((ρ₂ (g₁ * g₂) : Matrix d₂ d₂ k) *ᵥ x.snd) =
        (ρ₁ g₁ : Matrix d₁ d₁ k) *ᵥ ((ρ₁ g₂ : Matrix d₁ d₁ k) *ᵥ x.fst +
          ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g₂).toMatrix *ᵥ
            ((ρ₂ g₂ : Matrix d₂ d₂ k) *ᵥ x.snd)) +
        ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g₁).toMatrix *ᵥ
          ((ρ₂ g₁ : Matrix d₂ d₂ k) *ᵥ ((ρ₂ g₂ : Matrix d₂ d₂ k) *ᵥ x.snd))
      have hcoc := congrArg BlockGMAAdjoint.toMatrix (c.2 g₁ g₂)
      rw [BlockGMAAdjoint.toMatrix_add, BlockGMAAdjoint.toMatrix_smul_group,
        matMulLeft_eq_mul, matMulRight_eq_mul] at hcoc
      have h1 : (ρ₁ (g₁ * g₂) : Matrix d₁ d₁ k) =
          (ρ₁ g₁ : Matrix d₁ d₁ k) * (ρ₁ g₂ : Matrix d₁ d₁ k) := by rw [map_mul]; rfl
      have h2 : (ρ₂ (g₁ * g₂) : Matrix d₂ d₂ k) =
          (ρ₂ g₁ : Matrix d₂ d₂ k) * (ρ₂ g₂ : Matrix d₂ d₂ k) := by rw [map_mul]; rfl
      rw [hcoc, h1, h2, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hcancel : (ρ₁ g₁ : Matrix d₁ d₁ k) * ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g₂).toMatrix *
            (↑(ρ₂ g₁)⁻¹ : Matrix d₂ d₂ k) * ((ρ₂ g₁ : Matrix d₂ d₂ k) * (ρ₂ g₂ : Matrix d₂ d₂ k)) =
          (ρ₁ g₁ : Matrix d₁ d₁ k) * ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g₂).toMatrix *
            (ρ₂ g₂ : Matrix d₂ d₂ k) := by
        have hinv : (↑(ρ₂ g₁)⁻¹ : Matrix d₂ d₂ k) * (ρ₂ g₁ : Matrix d₂ d₂ k) = 1 :=
          Units.inv_mul (ρ₂ g₁)
        calc _ = (ρ₁ g₁ : Matrix d₁ d₁ k) * ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g₂).toMatrix *
                (((↑(ρ₂ g₁)⁻¹ : Matrix d₂ d₂ k) * (ρ₂ g₁ : Matrix d₂ d₂ k)) *
                  (ρ₂ g₂ : Matrix d₂ d₂ k)) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hinv, Matrix.one_mul]
      rw [hcancel, ← Matrix.mul_assoc ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g₁).toMatrix]; abel
    · change (ρ₂ (g₁ * g₂) : Matrix d₂ d₂ k) *ᵥ x.snd =
        (ρ₂ g₁ : Matrix d₂ d₂ k) *ᵥ ((ρ₂ g₂ : Matrix d₂ d₂ k) *ᵥ x.snd)
      rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
  smul_zero g := CocycleExtSpace.ext
    (by
      change (ρ₁ g : Matrix d₁ d₁ k) *ᵥ 0 +
          ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ 0) = 0
      rw [Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero])
    (Matrix.mulVec_zero _)
  smul_add g x y := CocycleExtSpace.ext
    (by
      change (ρ₁ g : Matrix d₁ d₁ k) *ᵥ (x.fst + y.fst) +
          ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ
            ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ (x.snd + y.snd)) =
        ((ρ₁ g : Matrix d₁ d₁ k) *ᵥ x.fst +
          ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ
            ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd)) +
        ((ρ₁ g : Matrix d₁ d₁ k) *ᵥ y.fst +
          ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ
            ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ y.snd))
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]; abel)
    (Matrix.mulVec_add _ _ _)

instance instSMulCommClass : SMulCommClass G k (CocycleExtSpace ρ₁ ρ₂ c) where
  smul_comm g r x := CocycleExtSpace.ext
    (by
      change (ρ₁ g : Matrix d₁ d₁ k) *ᵥ (r • x.fst) +
          ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ
            ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ (r • x.snd)) =
        r • ((ρ₁ g : Matrix d₁ d₁ k) *ᵥ x.fst +
          ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd))
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add])
    (Matrix.mulVec_smul _ r x.snd)

@[simp, grind =] theorem fst_smul_group (g : G) (x : CocycleExtSpace ρ₁ ρ₂ c) :
    (g • x).fst = (ρ₁ g : Matrix d₁ d₁ k) *ᵥ x.fst +
      ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd) := by rfl

@[simp, grind =] theorem snd_smul_group (g : G) (x : CocycleExtSpace ρ₁ ρ₂ c) :
    (g • x).snd = (ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd := by rfl
end CocycleExtSpace

/-- Coboundary-equivalent `1`-cocycles (`c₁ - c₂ = d⁰(X)`) yield `G`-equivariantly isomorphic
extension representations `CocycleExtSpace ρ₁ ρ₂ c₁ ≃ₗ[k] CocycleExtSpace ρ₁ ρ₂ c₂`. -/
def cocycleExtEquivOfCoboundary {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k}
    {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    {c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)}
    (X : BlockGMAAdjoint ρ₁ ρ₂ k) :
    CocycleExtSpace ρ₁ ρ₂ c₁ ≃ₗ[k] CocycleExtSpace ρ₁ ρ₂ c₂ where
  toFun x := ⟨x.fst + X.toMatrix *ᵥ x.snd, x.snd⟩
  invFun y := ⟨y.fst - X.toMatrix *ᵥ y.snd, y.snd⟩
  left_inv x := CocycleExtSpace.ext (add_sub_cancel_right _ _) rfl
  right_inv y := CocycleExtSpace.ext (sub_add_cancel _ _) rfl
  map_add' x y := CocycleExtSpace.ext
    (by change (x.fst + y.fst) + X.toMatrix *ᵥ (x.snd + y.snd) =
          (x.fst + X.toMatrix *ᵥ x.snd) + (y.fst + X.toMatrix *ᵥ y.snd)
        rw [Matrix.mulVec_add]; abel) rfl
  map_smul' r x := CocycleExtSpace.ext
    (by change r • x.fst + X.toMatrix *ᵥ (r • x.snd) = r • (x.fst + X.toMatrix *ᵥ x.snd)
        rw [Matrix.mulVec_smul, smul_add]) rfl

@[simp, grind =] theorem cocycleExtEquivOfCoboundary_apply
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    {c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)}
    (X : BlockGMAAdjoint ρ₁ ρ₂ k) (x : CocycleExtSpace ρ₁ ρ₂ c₁) :
    cocycleExtEquivOfCoboundary (c₂ := c₂) X x = ⟨x.fst + X.toMatrix *ᵥ x.snd, x.snd⟩ := by rfl

@[simp, grind =] theorem cocycleExtEquivOfCoboundary_symm_apply
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    {c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)}
    (X : BlockGMAAdjoint ρ₁ ρ₂ k) (y : CocycleExtSpace ρ₁ ρ₂ c₂) :
    (cocycleExtEquivOfCoboundary (c₁ := c₁) (c₂ := c₂) X).symm y =
      ⟨y.fst - X.toMatrix *ᵥ y.snd, y.snd⟩ := by rfl

/-- `G`-equivariance of `cocycleExtEquivOfCoboundary X` when `c₁ g - c₂ g = g • X - X`. -/
theorem cocycleExtEquivOfCoboundary_smul {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k}
    {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    {c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)}
    (X : BlockGMAAdjoint ρ₁ ρ₂ k)
    (hX : ∀ g : G, (c₁ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g -
      (c₂ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g = g • X - X)
    (g : G) (x : CocycleExtSpace ρ₁ ρ₂ c₁) :
    cocycleExtEquivOfCoboundary (c₂ := c₂) X (g • x) =
      g • cocycleExtEquivOfCoboundary (c₂ := c₂) X x := by
  apply CocycleExtSpace.ext
  · change ((ρ₁ g : Matrix d₁ d₁ k) *ᵥ x.fst +
        ((c₁ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd)) +
        X.toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd) =
      (ρ₁ g : Matrix d₁ d₁ k) *ᵥ (x.fst + X.toMatrix *ᵥ x.snd) +
        ((c₂ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd)
    have hXg := congrArg (fun Z : BlockGMAAdjoint ρ₁ ρ₂ k ↦ Z.toMatrix * (ρ₂ g : Matrix d₂ d₂ k))
      (hX g)
    rw [BlockGMAAdjoint.toMatrix_sub, BlockGMAAdjoint.toMatrix_sub,
      BlockGMAAdjoint.toMatrix_smul_group, matMulLeft_eq_mul, matMulRight_eq_mul,
      Matrix.sub_mul, Matrix.sub_mul] at hXg
    have hinv : (ρ₁ g : Matrix d₁ d₁ k) * X.toMatrix * (↑(ρ₂ g)⁻¹ : Matrix d₂ d₂ k) *
        (ρ₂ g : Matrix d₂ d₂ k) = (ρ₁ g : Matrix d₁ d₁ k) * X.toMatrix := by
      rw [Matrix.mul_assoc ((ρ₁ g : Matrix d₁ d₁ k) * X.toMatrix), Units.inv_mul, Matrix.mul_one]
    rw [hinv] at hXg
    have hv := congrArg (fun M : Matrix d₁ d₂ k ↦ M *ᵥ x.snd) hXg
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at hv
    rw [Matrix.mulVec_add]
    have hsub :
        ((c₁ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd) +
          X.toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd) =
        (ρ₁ g : Matrix d₁ d₁ k) *ᵥ (X.toMatrix *ᵥ x.snd) +
          ((c₂ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ
            ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd) := by
      have h2 := congrArg (fun z ↦ z + (((c₂ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ
        ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd)) +
        X.toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd)) hv
      abel_nf at h2 ⊢; exact h2
    have h3 := congrArg (fun z ↦ (ρ₁ g : Matrix d₁ d₁ k) *ᵥ x.fst + z) hsub
    abel_nf at h3 ⊢; exact h3
  · rfl

/-- The split extension (`c = 0`) is `G`-equivariantly isomorphic to
`MatrixRepSpace ρ₁ × MatrixRepSpace ρ₂`. -/
def cocycleExtZeroEquivProd (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k)
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k) :
    (MatrixRepSpace ρ₁ × MatrixRepSpace ρ₂) ≃ₗ[k]
      CocycleExtSpace ρ₁ ρ₂ (0 : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) where
  toFun p := ⟨p.1.val, p.2.val⟩
  invFun x := (⟨x.fst⟩, ⟨x.snd⟩)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem cocycleExtZeroEquivProd_apply (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k)
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k) (p : MatrixRepSpace ρ₁ × MatrixRepSpace ρ₂) :
    cocycleExtZeroEquivProd ρ₁ ρ₂ p = ⟨p.1.val, p.2.val⟩ := by rfl

@[simp, grind =] theorem cocycleExtZeroEquivProd_symm_apply
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k)
    (x : CocycleExtSpace ρ₁ ρ₂ (0 : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k))) :
    (cocycleExtZeroEquivProd ρ₁ ρ₂).symm x = (⟨x.fst⟩, ⟨x.snd⟩) := by rfl

theorem cocycleExtZeroEquivProd_smul (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k)
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k) (g : G)
    (p : MatrixRepSpace ρ₁ × MatrixRepSpace ρ₂) :
    cocycleExtZeroEquivProd ρ₁ ρ₂ (g • p) = g • cocycleExtZeroEquivProd ρ₁ ρ₂ p := by
  apply CocycleExtSpace.ext
  · change (ρ₁ g : Matrix d₁ d₁ k) *ᵥ p.1.val =
      (ρ₁ g : Matrix d₁ d₁ k) *ᵥ p.1.val +
      (0 : Matrix d₁ d₂ k) *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ p.2.val)
    rw [Matrix.zero_mulVec, add_zero]
  · rfl

/-- **Baer Pullback Filtration**: `G`-stable submodule `{(x, y) | x.snd = y.snd}` inside
`CocycleExtSpace ρ₁ ρ₂ c₁ × CocycleExtSpace ρ₁ ρ₂ c₂`. -/
def baerPullbackFiltration
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    (c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) :
    OrdinaryFiltration k G (CocycleExtSpace ρ₁ ρ₂ c₁ × CocycleExtSpace ρ₁ ρ₂ c₂) where
  filPlus :=
    { carrier := {p | p.1.snd = p.2.snd}
      add_mem' := fun {p q} hp hq ↦ by
        change p.1.snd + q.1.snd = p.2.snd + q.2.snd; rw [hp, hq]
      zero_mem' := rfl
      smul_mem' := fun r p hp ↦ by change r • p.1.snd = r • p.2.snd; rw [hp] }
  smul_mem' g p hp := by
    change (ρ₂ g : Matrix d₂ d₂ k) *ᵥ p.1.snd = (ρ₂ g : Matrix d₂ d₂ k) *ᵥ p.2.snd; rw [hp]

@[simp, grind =] theorem mem_baerPullbackFiltration_filPlus_iff
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    (c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k))
    (p : CocycleExtSpace ρ₁ ρ₂ c₁ × CocycleExtSpace ρ₁ ρ₂ c₂) :
    p ∈ (baerPullbackFiltration c₁ c₂).filPlus ↔ p.1.snd = p.2.snd := by rfl

/-- Canonical `G`-equivariant surjection from the Baer pullback subrepresentation onto
`CocycleExtSpace ρ₁ ρ₂ (c₁ + c₂)`, sending `((v₁, v₂), (w₁, v₂)) ↦ (v₁ + w₁, v₂)`. -/
def baerSumSurjection
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    (c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) :
    SubRep (baerPullbackFiltration c₁ c₂) →ₗ[k] CocycleExtSpace ρ₁ ρ₂ (c₁ + c₂) where
  toFun p := ⟨p.val.1.1.fst + p.val.1.2.fst, p.val.1.1.snd⟩
  map_add' p q := CocycleExtSpace.ext
    (by change (p.val.1.1.fst + q.val.1.1.fst) + (p.val.1.2.fst + q.val.1.2.fst) =
          (p.val.1.1.fst + p.val.1.2.fst) + (q.val.1.1.fst + q.val.1.2.fst); abel) rfl
  map_smul' r p := CocycleExtSpace.ext (smul_add r _ _).symm rfl

@[simp, grind =] theorem baerSumSurjection_apply
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    (c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k))
    (p : SubRep (baerPullbackFiltration c₁ c₂)) :
    baerSumSurjection c₁ c₂ p = ⟨p.val.1.1.fst + p.val.1.2.fst, p.val.1.1.snd⟩ := by rfl

theorem baerSumSurjection_smul
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    (c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) (g : G)
    (p : SubRep (baerPullbackFiltration c₁ c₂)) :
    baerSumSurjection c₁ c₂ (g • p) = g • baerSumSurjection c₁ c₂ p := by
  have hsnd : p.val.1.1.snd = p.val.1.2.snd := p.val.2
  apply CocycleExtSpace.ext
  · change ((ρ₁ g : Matrix d₁ d₁ k) *ᵥ p.val.1.1.fst +
        ((c₁ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ
          ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ p.val.1.1.snd)) +
      ((ρ₁ g : Matrix d₁ d₁ k) *ᵥ p.val.1.2.fst +
        ((c₂ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ
          ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ p.val.1.2.snd)) =
      (ρ₁ g : Matrix d₁ d₁ k) *ᵥ (p.val.1.1.fst + p.val.1.2.fst) +
        (((c₁ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix +
          ((c₂ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix) *ᵥ
          ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ p.val.1.1.snd)
    rw [← hsnd, Matrix.mulVec_add, Matrix.add_mulVec]; abel
  · rfl

theorem baerSumSurjection_surjective
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    (c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) :
    Function.Surjective (baerSumSurjection c₁ c₂) := fun x ↦
  ⟨⟨⟨(⟨x.fst, x.snd⟩, ⟨0, x.snd⟩), rfl⟩⟩, CocycleExtSpace.ext (add_zero x.fst) rfl⟩
end CocycleExtensions

section CocycleExtensionsField
variable {k G d₁ d₂ : Type*} [Field k] [Group G]
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]

/-- Representation `Representation k G (CocycleExtSpace ρ₁ ρ₂ c)` attached to a `1`-cocycle `c`. -/
def cocycleExtRep (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k)
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k)
    (c : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) :
    Representation k G (CocycleExtSpace ρ₁ ρ₂ c) :=
  Representation.ofDistribMulAction k G (CocycleExtSpace ρ₁ ρ₂ c)

theorem cocycleExtRep_def (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k)
    (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k)
    (c : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) (g : G)
    (x : CocycleExtSpace ρ₁ ρ₂ c) : cocycleExtRep ρ₁ ρ₂ c g x = g • x := by
  simp [cocycleExtRep]

/-- Nonzero scalar rescaling `a • c` yields a `G`-equivariantly isomorphic extension space. -/
def cocycleExtEquivSmul {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k}
    {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    (c : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) {a : k} (ha : a ≠ 0) :
    CocycleExtSpace ρ₁ ρ₂ c ≃ₗ[k] CocycleExtSpace ρ₁ ρ₂ (a • c) where
  toFun x := ⟨a • x.fst, x.snd⟩
  invFun y := ⟨a⁻¹ • y.fst, y.snd⟩
  left_inv x := CocycleExtSpace.ext (inv_smul_smul₀ ha x.fst) rfl
  right_inv y := CocycleExtSpace.ext (smul_inv_smul₀ ha y.fst) rfl
  map_add' x y := CocycleExtSpace.ext (smul_add a x.fst y.fst) rfl
  map_smul' r x := CocycleExtSpace.ext (smul_comm a r x.fst) rfl

@[simp, grind =] theorem cocycleExtEquivSmul_apply
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    (c : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) {a : k} (ha : a ≠ 0)
    (x : CocycleExtSpace ρ₁ ρ₂ c) :
    cocycleExtEquivSmul c ha x = ⟨a • x.fst, x.snd⟩ := by rfl

@[simp, grind =] theorem cocycleExtEquivSmul_symm_apply
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    (c : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) {a : k} (ha : a ≠ 0)
    (y : CocycleExtSpace ρ₁ ρ₂ (a • c)) :
    (cocycleExtEquivSmul c ha).symm y = ⟨a⁻¹ • y.fst, y.snd⟩ := by rfl

theorem cocycleExtEquivSmul_smul
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    (c : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)) {a : k} (ha : a ≠ 0) (g : G)
    (x : CocycleExtSpace ρ₁ ρ₂ c) :
    cocycleExtEquivSmul c ha (g • x) = g • cocycleExtEquivSmul c ha x := by
  apply CocycleExtSpace.ext
  · change a • ((ρ₁ g : Matrix d₁ d₁ k) *ᵥ x.fst +
        ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd)) =
      (ρ₁ g : Matrix d₁ d₁ k) *ᵥ (a • x.fst) +
        (a • ((c : G → BlockGMAAdjoint ρ₁ ρ₂ k) g).toMatrix) *ᵥ ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd)
    rw [smul_add, Matrix.mulVec_smul, Matrix.smul_mulVec]
  · rfl
end CocycleExtensionsField

section CategorySelmer
universe u
variable {k G d₁ d₂ : Type u} [Field k] [Group G]
  [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]

private lemma cocycleExt_mem_of_cohom_eq (C : ExactRepCategory.{u} k G)
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    {c₁ c₂ : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)}
    (heq : firstCohomologyLinearMk k G _ c₁ = firstCohomologyLinearMk k G _ c₂)
    (h₁ : C.mem (CocycleExtSpace ρ₁ ρ₂ c₁)) : C.mem (CocycleExtSpace ρ₁ ρ₂ c₂) := by
  rw [firstCohomologyLinearMk_apply, firstCohomologyLinearMk_apply, firstCohomologyMk_eq_iff,
    mem_oneCoboundaryAddSubgroup_iff] at heq
  obtain ⟨X, hX⟩ := heq
  have hX' : ∀ g : G, (c₁ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g -
      (c₂ : G → BlockGMAAdjoint ρ₁ ρ₂ k) g = g • X - X := fun g ↦ by
    simpa [principalOneCoboundary_apply] using (congrFun hX g).symm
  exact C.mem_of_equiv (cocycleExtEquivOfCoboundary X)
    (cocycleExtEquivOfCoboundary_smul X hX') h₁

/-- **Category-Cut Local Cohomology Subspace `H¹_𝒞(G, Ad(ρ₁, ρ₂))`**: the `k`-submodule of
cohomology classes `[c]` whose extension representation `CocycleExtSpace ρ₁ ρ₂ c` belongs to the
closed exact category `C` (assuming `MatrixRepSpace ρ₁, MatrixRepSpace ρ₂ ∈ C`). -/
def categorySelmerH1 (C : ExactRepCategory.{u} k G)
    (ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k) (ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k)
    (h₁ : C.mem (MatrixRepSpace ρ₁)) (h₂ : C.mem (MatrixRepSpace ρ₂)) :
    Submodule k (FirstCohomology G (BlockGMAAdjoint ρ₁ ρ₂ k)) where
  carrier := {x | ∀ c : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k),
    firstCohomologyLinearMk k G _ c = x → C.mem (CocycleExtSpace ρ₁ ρ₂ c)}
  zero_mem' c hc := by
    have h0 : C.mem (CocycleExtSpace ρ₁ ρ₂ (0 : oneCocycleSubmodule k G _)) :=
      C.mem_of_equiv (cocycleExtZeroEquivProd ρ₁ ρ₂) (cocycleExtZeroEquivProd_smul ρ₁ ρ₂)
        (C.mem_prod h₁ h₂)
    exact cocycleExt_mem_of_cohom_eq C (by rw [map_zero, hc]) h0
  add_mem' {x y} hx hy c hc := by
    obtain ⟨c₁, rfl⟩ := firstCohomologyLinearMk_surjective (R := k) (G := G) x
    obtain ⟨c₂, rfl⟩ := firstCohomologyLinearMk_surjective (R := k) (G := G) y
    have hsum : C.mem (CocycleExtSpace ρ₁ ρ₂ (c₁ + c₂)) :=
      C.mem_of_surjective (baerSumSurjection c₁ c₂) (baerSumSurjection_smul c₁ c₂)
        (baerSumSurjection_surjective c₁ c₂)
        (C.mem_sub (baerPullbackFiltration c₁ c₂) (C.mem_prod (hx c₁ rfl) (hy c₂ rfl)))
    exact cocycleExt_mem_of_cohom_eq C (by rw [map_add, hc]) hsum
  smul_mem' a {x} hx c hc := by
    obtain ⟨c₀, rfl⟩ := firstCohomologyLinearMk_surjective (R := k) (G := G) x
    by_cases ha : a = 0
    · subst ha
      have h0 : C.mem (CocycleExtSpace ρ₁ ρ₂ (0 : oneCocycleSubmodule k G _)) :=
        C.mem_of_equiv (cocycleExtZeroEquivProd ρ₁ ρ₂) (cocycleExtZeroEquivProd_smul ρ₁ ρ₂)
          (C.mem_prod h₁ h₂)
      exact cocycleExt_mem_of_cohom_eq C (by rw [map_zero]; rw [zero_smul] at hc; exact hc.symm) h0
    · have hsc : C.mem (CocycleExtSpace ρ₁ ρ₂ (a • c₀)) :=
        C.mem_of_equiv (cocycleExtEquivSmul c₀ ha) (cocycleExtEquivSmul_smul c₀ ha) (hx c₀ rfl)
      exact cocycleExt_mem_of_cohom_eq C (by rw [map_smul, hc]) hsc

@[grind =] theorem mem_categorySelmerH1_mk_iff (C : ExactRepCategory.{u} k G)
    {ρ₁ : G →* Matrix.GeneralLinearGroup d₁ k} {ρ₂ : G →* Matrix.GeneralLinearGroup d₂ k}
    {h₁ : C.mem (MatrixRepSpace ρ₁)} {h₂ : C.mem (MatrixRepSpace ρ₂)}
    {c : oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)} :
    firstCohomologyLinearMk k G _ c ∈ categorySelmerH1 C ρ₁ ρ₂ h₁ h₂ ↔
      C.mem (CocycleExtSpace ρ₁ ρ₂ c) :=
  ⟨fun h ↦ h c rfl, fun h _ hc' ↦ cocycleExt_mem_of_cohom_eq C hc'.symm h⟩
end CategorySelmer

section GMARealization
universe u
variable {R K k G d₁ d₂ : Type u} [CommRing R] [CommRing K] [Algebra R K] [Field k] [Algebra R k]
  [Group G] [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
  {B C : Submodule R K} {hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap R K)}

/-- The GMA extension `1`-cocycle viewed as an element of
`oneCocycleSubmodule k G (BlockGMAAdjoint ρ₁ ρ₂ k)`. -/
noncomputable def gmaCocycleInK (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] k) :
    oneCocycleSubmodule k G
      (BlockGMAAdjoint (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
        (blockGMADiagRightRep (S := k) hinj hI hIk ρ) k) :=
  ⟨gmaCocycle hinj hI hIk ρ φ, isOneCocycle_gmaCocycle hinj hI hIk ρ φ⟩

@[simp, grind =] theorem gmaCocycleInK_apply (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] k) (g : G) :
    (gmaCocycleInK hinj hI hIk ρ φ : G → _) g = gmaCocycle hinj hI hIk ρ φ g := by rfl

theorem firstCohomologyLinearMk_gmaCocycleInK (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ) (φ : B →ₗ[R] k) :
    firstCohomologyLinearMk k G _ (gmaCocycleInK hinj hI hIk ρ φ) =
      gmaCocycleClass (S := k) k hinj hI hIk ρ φ := by
  rw [firstCohomologyLinearMk_apply, gmaCocycleClass_apply]; rfl

/-- **Canonical GMA Quotient Representation** `GMAQuotientRep`: `(d₁ → Q) × (d₂ → k)` equipped
with the genuine block-upper-triangular GMA `G`-action
`g • (v₁, v₂) = (ρ₁(g) *ᵥ v₁ + (π ∘ blockGMAUpperRight (ρ g)) *ᵥ v₂, ρ₂(g) *ᵥ v₂)`. -/
@[ext]
structure GMAQuotientRep (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (Q : Type u) [AddCommGroup Q] [Module k Q] [Module R Q] [IsScalarTower R k Q]
    (π : B →ₗ[R] Q) where
  /-- Upper block vector in `d₁ → Q`. -/
  fst : d₁ → Q
  /-- Lower block vector in `d₂ → k`. -/
  snd : d₂ → k

namespace GMAQuotientRep
variable {hinj : Function.Injective (algebraMap R K)}
  {I : Ideal R} {hI : reducibilityIdeal B C ≤ I} {hIk : ∀ r ∈ I, algebraMap R k r = 0}
  {ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ}
  {Q : Type u} [AddCommGroup Q] [Module k Q] [Module R Q] [IsScalarTower R k Q]
  {π : B →ₗ[R] Q}

instance instAddCommGroup : AddCommGroup (GMAQuotientRep hinj hI hIk ρ Q π) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := GMAQuotientRep.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := GMAQuotientRep.ext (zero_add _) (zero_add _)
  add_zero _ := GMAQuotientRep.ext (add_zero _) (add_zero _)
  nsmul_zero _ := GMAQuotientRep.ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ _ _ := GMAQuotientRep.ext (succ_nsmul _ _) (succ_nsmul _ _)
  sub_eq_add_neg _ _ := GMAQuotientRep.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  zsmul_zero' _ := GMAQuotientRep.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := GMAQuotientRep.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := GMAQuotientRep.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := GMAQuotientRep.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := GMAQuotientRep.ext (add_comm _ _) (add_comm _ _)

instance instModule : Module k (GMAQuotientRep hinj hI hIk ρ Q π) where
  smul a x := ⟨a • x.fst, a • x.snd⟩
  one_smul _ := GMAQuotientRep.ext (one_smul k _) (one_smul k _)
  mul_smul _ _ _ := GMAQuotientRep.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := GMAQuotientRep.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := GMAQuotientRep.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := GMAQuotientRep.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := GMAQuotientRep.ext (zero_smul k _) (zero_smul k _)

private lemma blockGMAUpperRight_mul_pi (g₁ g₂ : G) (i : d₁) (j : d₂) :
    π (blockGMAUpperRight (ρ (g₁ * g₂) : blockGMA d₁ d₂ B C hBC) i j) =
      (∑ l : d₁, (blockGMADiagLeftRep (S := k) hinj hI hIk ρ g₁ : Matrix d₁ d₁ k) i l •
        π (blockGMAUpperRight (ρ g₂ : blockGMA d₁ d₂ B C hBC) l j)) +
      (∑ l : d₂, (blockGMADiagRightRep (S := k) hinj hI hIk ρ g₂ : Matrix d₂ d₂ k) l j •
        π (blockGMAUpperRight (ρ g₁ : blockGMA d₁ d₂ B C hBC) i l)) := by
  have hmul : (ρ (g₁ * g₂) : blockGMA d₁ d₂ B C hBC) =
      (ρ g₁ : blockGMA d₁ d₂ B C hBC) * (ρ g₂ : blockGMA d₁ d₂ B C hBC) := by
    rw [map_mul, Units.val_mul]
  have hUR : blockGMAUpperRight (ρ (g₁ * g₂) : blockGMA d₁ d₂ B C hBC) i j =
      (∑ l : d₁, blockGMADiagLeft (ρ g₁ : blockGMA d₁ d₂ B C hBC) i l •
        blockGMAUpperRight (ρ g₂ : blockGMA d₁ d₂ B C hBC) l j) +
      (∑ l : d₂, blockGMADiagRight (ρ g₂ : blockGMA d₁ d₂ B C hBC) l j •
        blockGMAUpperRight (ρ g₁ : blockGMA d₁ d₂ B C hBC) i l) := by
    apply Subtype.ext
    have hcoe : (blockGMAUpperRight (ρ (g₁ * g₂) : blockGMA d₁ d₂ B C hBC) i j : K) =
        (∑ l : d₁, (ρ g₁ : blockGMA d₁ d₂ B C hBC).1 (.inl i) (.inl l) *
          (ρ g₂ : blockGMA d₁ d₂ B C hBC).1 (.inl l) (.inr j)) +
        (∑ l : d₂, (ρ g₁ : blockGMA d₁ d₂ B C hBC).1 (.inl i) (.inr l) *
          (ρ g₂ : blockGMA d₁ d₂ B C hBC).1 (.inr l) (.inr j)) := by
      rw [hmul]; simp [coe_blockGMAUpperRight, Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : B.subtype (∑ l : d₁, blockGMADiagLeft (ρ g₁ : blockGMA d₁ d₂ B C hBC) i l •
        blockGMAUpperRight (ρ g₂ : blockGMA d₁ d₂ B C hBC) l j) =
        ∑ l : d₁, (ρ g₁ : blockGMA d₁ d₂ B C hBC).1 (.inl i) (.inl l) *
          (ρ g₂ : blockGMA d₁ d₂ B C hBC).1 (.inl l) (.inr j) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by simp [Algebra.smul_def]
    have h2 : B.subtype (∑ l : d₂, blockGMADiagRight (ρ g₂ : blockGMA d₁ d₂ B C hBC) l j •
        blockGMAUpperRight (ρ g₁ : blockGMA d₁ d₂ B C hBC) i l) =
        ∑ l : d₂, (ρ g₁ : blockGMA d₁ d₂ B C hBC).1 (.inl i) (.inr l) *
          (ρ g₂ : blockGMA d₁ d₂ B C hBC).1 (.inr l) (.inr j) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by simp [Algebra.smul_def, mul_comm]
    rw [hcoe, Submodule.coe_add]; exact congrArg₂ (· + ·) h1.symm h2.symm
  rw [hUR, map_add, map_sum, map_sum]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, coe_blockGMADiagLeftRep, algebraMap_smul])
    (Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, coe_blockGMADiagRightRep, algebraMap_smul])

/-- Genuine block-upper-triangular `G`-action on `GMAQuotientRep hinj hI hIk ρ Q π`. -/
noncomputable instance instDistribMulAction :
    DistribMulAction G (GMAQuotientRep hinj hI hIk ρ Q π) where
  smul g x :=
    ⟨fun i ↦
      (∑ j : d₁, (blockGMADiagLeftRep (S := k) hinj hI hIk ρ g : Matrix d₁ d₁ k) i j • x.fst j) +
      (∑ j : d₂, x.snd j • π (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) i j)),
      (blockGMADiagRightRep (S := k) hinj hI hIk ρ g : Matrix d₂ d₂ k) *ᵥ x.snd⟩
  one_smul x := by
    apply GMAQuotientRep.ext
    · funext i
      change (∑ j : d₁, (blockGMADiagLeftRep (S := k) hinj hI hIk ρ 1 : Matrix d₁ d₁ k) i j •
          x.fst j) +
        (∑ j : d₂, x.snd j • π (blockGMAUpperRight (ρ 1 : blockGMA d₁ d₂ B C hBC) i j)) = x.fst i
      have h1L : (blockGMADiagLeftRep (S := k) hinj hI hIk ρ 1 : Matrix d₁ d₁ k) = 1 := by
        rw [map_one]; rfl
      have h1U : ∀ j : d₂, blockGMAUpperRight (ρ 1 : blockGMA d₁ d₂ B C hBC) i j = 0 := fun j ↦ by
        apply Subtype.ext; rw [coe_blockGMAUpperRight, map_one]
        change (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) K) (.inl i) (.inr j) = 0; simp
      rw [h1L]
      have hsum2 : ∑ j : d₂, x.snd j • π (blockGMAUpperRight (ρ 1 : blockGMA d₁ d₂ B C hBC) i j) =
          0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [h1U j, map_zero, smul_zero]
      rw [hsum2, add_zero]; simp [Matrix.one_apply]
    · change (blockGMADiagRightRep (S := k) hinj hI hIk ρ 1 : Matrix d₂ d₂ k) *ᵥ x.snd = x.snd
      rw [map_one]; exact Matrix.one_mulVec x.snd
  mul_smul g₁ g₂ x := by
    apply GMAQuotientRep.ext
    · funext i
      let ρ₁ := blockGMADiagLeftRep (S := k) hinj hI hIk ρ
      let ρ₂ := blockGMADiagRightRep (S := k) hinj hI hIk ρ
      let U (g : G) (p : d₁) (q : d₂) : Q :=
        π (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) p q)
      change (∑ j : d₁, (ρ₁ (g₁ * g₂) : Matrix d₁ d₁ k) i j • x.fst j) +
          (∑ j : d₂, x.snd j • U (g₁ * g₂) i j) =
        (∑ l : d₁, (ρ₁ g₁ : Matrix d₁ d₁ k) i l •
          ((∑ j : d₁, (ρ₁ g₂ : Matrix d₁ d₁ k) l j • x.fst j) +
            (∑ j : d₂, x.snd j • U g₂ l j))) +
        (∑ l : d₂, ((ρ₂ g₂ : Matrix d₂ d₂ k) *ᵥ x.snd) l • U g₁ i l)
      have hA : ∑ j : d₁, (ρ₁ (g₁ * g₂) : Matrix d₁ d₁ k) i j • x.fst j =
          ∑ l : d₁, (ρ₁ g₁ : Matrix d₁ d₁ k) i l •
            (∑ j : d₁, (ρ₁ g₂ : Matrix d₁ d₁ k) l j • x.fst j) := by
        have hmul1 : (ρ₁ (g₁ * g₂) : Matrix d₁ d₁ k) =
            (ρ₁ g₁ : Matrix d₁ d₁ k) * (ρ₁ g₂ : Matrix d₁ d₁ k) := by rw [map_mul]; rfl
        simp only [hmul1, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
        rw [Finset.sum_comm]
      have hB : ∑ j : d₂, x.snd j • U (g₁ * g₂) i j =
          (∑ l : d₁, (ρ₁ g₁ : Matrix d₁ d₁ k) i l • (∑ j : d₂, x.snd j • U g₂ l j)) +
          (∑ l : d₂, ((ρ₂ g₂ : Matrix d₂ d₂ k) *ᵥ x.snd) l • U g₁ i l) := by
        have hUR := blockGMAUpperRight_mul_pi (hinj := hinj) (hI := hI) (hIk := hIk)
          (ρ := ρ) (π := π) g₁ g₂ i
        simp only [U, hUR, smul_add, Finset.sum_add_distrib]
        congr 1
        · simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
        · simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
      simp only [smul_add, Finset.sum_add_distrib]; rw [hA, hB]; abel
    · change (blockGMADiagRightRep (S := k) hinj hI hIk ρ (g₁ * g₂) : Matrix d₂ d₂ k) *ᵥ x.snd =
        (blockGMADiagRightRep (S := k) hinj hI hIk ρ g₁ : Matrix d₂ d₂ k) *ᵥ
          ((blockGMADiagRightRep (S := k) hinj hI hIk ρ g₂ : Matrix d₂ d₂ k) *ᵥ x.snd)
      rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
  smul_zero g := GMAQuotientRep.ext
    (funext fun i ↦ by
      change (∑ j : d₁, (blockGMADiagLeftRep (S := k) hinj hI hIk ρ g : Matrix d₁ d₁ k) i j •
          (0 : Q)) +
        (∑ j : d₂, (0 : k) • π (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) i j)) = 0
      simp)
    (Matrix.mulVec_zero _)
  smul_add g x y := GMAQuotientRep.ext
    (funext fun i ↦ by
      change (∑ j : d₁, (blockGMADiagLeftRep (S := k) hinj hI hIk ρ g : Matrix d₁ d₁ k) i j •
          (x.fst j + y.fst j)) +
        (∑ j : d₂, (x.snd j + y.snd j) •
          π (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) i j)) =
        ((∑ j : d₁, (blockGMADiagLeftRep (S := k) hinj hI hIk ρ g : Matrix d₁ d₁ k) i j •
            x.fst j) +
          (∑ j : d₂, x.snd j • π (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) i j))) +
        ((∑ j : d₁, (blockGMADiagLeftRep (S := k) hinj hI hIk ρ g : Matrix d₁ d₁ k) i j •
            y.fst j) +
          (∑ j : d₂, y.snd j • π (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) i j)))
      simp only [smul_add, add_smul, Finset.sum_add_distrib]; abel)
    (Matrix.mulVec_add _ _ _)

instance instSMulCommClass : SMulCommClass G k (GMAQuotientRep hinj hI hIk ρ Q π) where
  smul_comm g a x := GMAQuotientRep.ext
    (funext fun i ↦ by
      change (∑ j : d₁, (blockGMADiagLeftRep (S := k) hinj hI hIk ρ g : Matrix d₁ d₁ k) i j •
          (a • x.fst j)) +
        (∑ j : d₂, (a • x.snd j) • π (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) i j)) =
        a • ((∑ j : d₁, (blockGMADiagLeftRep (S := k) hinj hI hIk ρ g : Matrix d₁ d₁ k) i j •
            x.fst j) +
          (∑ j : d₂, x.snd j • π (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) i j)))
      simp only [smul_add, Finset.smul_sum, smul_smul]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm])
        (Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]))
    (Matrix.mulVec_smul _ a x.snd)

@[simp, grind =] theorem fst_smul_group (g : G) (x : GMAQuotientRep hinj hI hIk ρ Q π) (i : d₁) :
    (g • x).fst i =
      (∑ j : d₁, (blockGMADiagLeftRep (S := k) hinj hI hIk ρ g : Matrix d₁ d₁ k) i j • x.fst j) +
      (∑ j : d₂, x.snd j • π (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) i j)) := by rfl

@[simp, grind =] theorem snd_smul_group (g : G) (x : GMAQuotientRep hinj hI hIk ρ Q π) :
    (g • x).snd =
      (blockGMADiagRightRep (S := k) hinj hI hIk ρ g : Matrix d₂ d₂ k) *ᵥ x.snd := by rfl

/-- Canonical `G`-equivariant `k`-linear map from `GMAQuotientRep hinj hI hIk ρ Q π` onto
`CocycleExtSpace ρ₁ ρ₂ (gmaCocycleInK hinj hI hIk ρ φ)` (equivariant whenever `φ = ψ ∘ π`). -/
def toCocycleExt (ψ : Q →ₗ[k] k) (φ : B →ₗ[R] k) :
    GMAQuotientRep hinj hI hIk ρ Q π →ₗ[k]
      CocycleExtSpace (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
        (blockGMADiagRightRep (S := k) hinj hI hIk ρ)
        (gmaCocycleInK hinj hI hIk ρ φ) where
  toFun x := ⟨fun i ↦ ψ (x.fst i), x.snd⟩
  map_add' _ _ := CocycleExtSpace.ext (funext fun _ ↦ map_add ψ _ _) rfl
  map_smul' a _ := CocycleExtSpace.ext (funext fun _ ↦ map_smul ψ a _) rfl

@[simp, grind =] theorem toCocycleExt_apply (ψ : Q →ₗ[k] k) (φ : B →ₗ[R] k)
    (x : GMAQuotientRep hinj hI hIk ρ Q π) :
    toCocycleExt (hinj := hinj) (hI := hI) (hIk := hIk) (ρ := ρ) (π := π) ψ φ x =
      ⟨fun i ↦ ψ (x.fst i), x.snd⟩ := by rfl

theorem toCocycleExt_smul {ψ : Q →ₗ[k] k} {φ : B →ₗ[R] k} (hfac : ∀ b : B, φ b = ψ (π b))
    (g : G) (x : GMAQuotientRep hinj hI hIk ρ Q π) :
    toCocycleExt (hinj := hinj) (hI := hI) (hIk := hIk) (ρ := ρ) (π := π) ψ φ (g • x) =
      g • toCocycleExt (hinj := hinj) (hI := hI) (hIk := hIk) (ρ := ρ) (π := π) ψ φ x := by
  apply CocycleExtSpace.ext
  · funext i
    let ρ₁ := blockGMADiagLeftRep (S := k) hinj hI hIk ρ
    let ρ₂ := blockGMADiagRightRep (S := k) hinj hI hIk ρ
    change ψ ((∑ j : d₁, (ρ₁ g : Matrix d₁ d₁ k) i j • x.fst j) +
        (∑ j : d₂, x.snd j • π (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC) i j))) =
      ((ρ₁ g : Matrix d₁ d₁ k) *ᵥ (fun j ↦ ψ (x.fst j))) i +
      ((gmaCocycle (S := k) hinj hI hIk ρ φ g).toMatrix *ᵥ
        ((ρ₂ g : Matrix d₂ d₂ k) *ᵥ x.snd)) i
    have hcancel : (gmaCocycle (S := k) hinj hI hIk ρ φ g).toMatrix *
        (ρ₂ g : Matrix d₂ d₂ k) =
        (blockGMAUpperRight (ρ g : blockGMA d₁ d₂ B C hBC)).map φ := by
      rw [toMatrix_gmaCocycle, matMulRight_eq_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, hcancel, map_add, map_sum, map_sum]
    congr 1
    · simp only [Matrix.mulVec, dotProduct, map_smul, smul_eq_mul]
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_smul, smul_eq_mul, hfac]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · rfl

theorem toCocycleExt_surjective {ψ : Q →ₗ[k] k} (φ : B →ₗ[R] k)
    (hψ : Function.Surjective ψ) :
    Function.Surjective (toCocycleExt (hinj := hinj) (hI := hI) (hIk := hIk) (ρ := ρ) (π := π)
      ψ φ) := fun y ↦ by
  choose s hs using hψ
  exact ⟨⟨fun i ↦ s (y.fst i), y.snd⟩, CocycleExtSpace.ext (funext fun i ↦ hs (y.fst i)) rfl⟩
end GMAQuotientRep

/-- **Bellaïche–Chenevier Lemma 1.5.8 / Urban Prop. 3.2 (Ambient GMA Quotient Realization)**:
if `GMAQuotientRep hinj hI hIk ρ Q π` lies in the closed exact category `C_cat` (together with
`MatrixRepSpace ρ₁` and `MatrixRepSpace ρ₂`), then for every `φ : B →ₗ[R] k` factoring through
`π : B →ₗ[R] Q` via `ψ : Q →ₗ[k] k`, `gmaCocycleClass k ... φ ∈ categorySelmerH1 C_cat ρ₁ ρ₂`. -/
theorem gmaCocycleClass_mem_categorySelmerH1
    (C_cat : ExactRepCategory.{u} k G)
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (h₁ : C_cat.mem (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)))
    (h₂ : C_cat.mem (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk ρ)))
    {Q : Type u} [AddCommGroup Q] [Module k Q] [Module R Q] [IsScalarTower R k Q]
    (π : B →ₗ[R] Q) (hQ : C_cat.mem (GMAQuotientRep hinj hI hIk ρ Q π))
    (φ : B →ₗ[R] k) (ψ : Q →ₗ[k] k) (hfac : ∀ b : B, φ b = ψ (π b)) :
    gmaCocycleClass (S := k) k hinj hI hIk ρ φ ∈
      categorySelmerH1 C_cat (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
        (blockGMADiagRightRep (S := k) hinj hI hIk ρ) h₁ h₂ := by
  by_cases hψ0 : ψ = 0
  · have hφ0 : φ = 0 := LinearMap.ext fun b ↦ by rw [hfac b, hψ0]; rfl
    rw [hφ0, map_zero]; exact Submodule.zero_mem _
  · have hψ_surj : Function.Surjective ψ := by
      have hne : ∃ q : Q, ψ q ≠ 0 := by
        by_contra hall; push Not at hall; exact hψ0 (LinearMap.ext hall)
      obtain ⟨q, hq⟩ := hne
      exact fun a ↦ ⟨(a * (ψ q)⁻¹) • q, by
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hq, mul_one]⟩
    rw [← firstCohomologyLinearMk_gmaCocycleInK, mem_categorySelmerH1_mk_iff]
    exact C_cat.mem_of_surjective
      (GMAQuotientRep.toCocycleExt (hinj := hinj) (hI := hI) (hIk := hIk) (ρ := ρ) (π := π) ψ φ)
      (GMAQuotientRep.toCocycleExt_smul hfac)
      (GMAQuotientRep.toCocycleExt_surjective φ hψ_surj) hQ

/-- **Bellaïche–Chenevier Lemma 1.5.8 (General Subquotient Realization)**: if a GMA extension
admits a `G`-equivariant `k`-linear surjection from a `G`-stable submodule of an ambient object
`E ∈ C_cat`, then `gmaCocycleClass k ... φ ∈ categorySelmerH1 C_cat ρ₁ ρ₂`. -/
theorem gmaCocycleClass_mem_categorySelmerH1_of_quotient
    (C_cat : ExactRepCategory.{u} k G)
    (hinj : Function.Injective (algebraMap R K))
    {I : Ideal R} (hI : reducibilityIdeal B C ≤ I) (hIk : ∀ r ∈ I, algebraMap R k r = 0)
    (ρ : G →* (blockGMA d₁ d₂ B C hBC)ˣ)
    (h₁ : C_cat.mem (MatrixRepSpace (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)))
    (h₂ : C_cat.mem (MatrixRepSpace (blockGMADiagRightRep (S := k) hinj hI hIk ρ)))
    (φ : B →ₗ[R] k)
    {E : Type u} [AddCommGroup E] [Module k E] [DistribMulAction G E] [SMulCommClass G k E]
    (hE : C_cat.mem E) (L : OrdinaryFiltration k G E)
    (q : SubRep L →ₗ[k]
      CocycleExtSpace (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
        (blockGMADiagRightRep (S := k) hinj hI hIk ρ)
        (gmaCocycleInK hinj hI hIk ρ φ))
    (hq_smul : ∀ (g : G) (x : SubRep L), q (g • x) = g • q x)
    (hq_surj : Function.Surjective q) :
    gmaCocycleClass (S := k) k hinj hI hIk ρ φ ∈
      categorySelmerH1 C_cat (blockGMADiagLeftRep (S := k) hinj hI hIk ρ)
        (blockGMADiagRightRep (S := k) hinj hI hIk ρ) h₁ h₂ := by
  rw [← firstCohomologyLinearMk_gmaCocycleInK, mem_categorySelmerH1_mk_iff]
  exact C_cat.mem_of_surjective q hq_smul hq_surj (C_cat.mem_sub L hE)

end GMARealization

/-! ### Section 2: Concrete Non-Split Exact-Category GMA Witness -/

section CategorySelmerWitness

/-- Closed exact category of `k[G]`-representations on which a subgroup `H ≤ G` acts trivially. -/
def trivialOnSubgroupRepCategory.{u} (k G : Type*) [Field k] [Group G] (H : Subgroup G) :
    ExactRepCategory.{u} k G where
  carrier := {X : RepObj.{u} k G |
    ∀ (h : H) (x : X.carrier), @HSMul.hSMul G X.carrier X.carrier
      (@instHSMul G X.carrier X.distribMulAction.toSMul) h.1 x = x}
  mem_of_equiv e he hV h w := by
    have h1 := he h.1 (e.symm w)
    rw [hV h (e.symm w), e.apply_symm_apply] at h1
    exact h1.symm
  mem_sub S hV h x := SubRep.ext (Subtype.ext (hV h x.val.1))
  mem_quot S hV h q := by
    obtain ⟨v, rfl⟩ := S.toQuotient_surjective q
    rw [← S.toQuotient_smul h.1 v, hV h v]
  mem_prod h₁ h₂ h p := Prod.ext (h₁ h p.1) (h₂ h p.2)
  mem_punit _ _ := rfl

/-- Membership characterization for `trivialOnSubgroupRepCategory`. -/
@[simp, grind =]
theorem trivialOnSubgroupRepCategory_mem_iff.{u} {k G : Type*} [Field k] [Group G]
    (H : Subgroup G) (V : Type u) [AddCommGroup V] [Module k V] [DistribMulAction G V]
    [SMulCommClass G k V] :
    (trivialOnSubgroupRepCategory.{u} k G H).mem V ↔ ∀ (h : H) (v : V), h.1 • v = v := Iff.rfl

/-- **Non-Degenerate Non-Split GMA Realization & Sharpness Witness**: on
`G = Multiplicative ℚ × Multiplicative ℚ` with subgroup `H = {1} × Multiplicative ℚ` and the
unipotent `1 × 1` block GMA representation `(q₁, q₂) ↦ [[1, q₁], [0, 1]]` over `ℚ`, the exact
category `C = trivialOnSubgroupRepCategory ℚ G H` yields a proper nontrivial Selmer subspace
`⊥ < categorySelmerH1 C ρ₁ ρ₂ < ⊤` containing the nonzero GMA extension class via
`gmaCocycleClass_mem_categorySelmerH1`. -/
theorem exists_nontrivial_categorySelmerH1_gma_witness :
    let G := Multiplicative ℚ × Multiplicative ℚ
    let H : Subgroup G :=
      { carrier := {g | g.1 = 1}
        mul_mem' := fun {a b} ha hb ↦ by change a.1 * b.1 = 1; rw [ha, hb, mul_one]
        one_mem' := rfl
        inv_mem' := fun {a} ha ↦ by change a.1⁻¹ = 1; rw [ha, inv_one] }
    let C_cat := trivialOnSubgroupRepCategory.{0} ℚ G H
    let hBC : ∀ b ∈ (⊤ : Submodule ℚ ℚ), ∀ c ∈ (⊥ : Submodule ℚ ℚ),
        b * c ∈ Set.range (algebraMap ℚ ℚ) := fun _ _ c hc ↦
      ⟨0, by simp [(Submodule.mem_bot ℚ).mp hc]⟩
    ∃ (ρ : G →* (blockGMA (Fin 1) (Fin 1) (⊤ : Submodule ℚ ℚ) (⊥ : Submodule ℚ ℚ) hBC)ˣ)
      (hI : reducibilityIdeal (⊤ : Submodule ℚ ℚ) (⊥ : Submodule ℚ ℚ) ≤ ⊥)
      (h₁ : C_cat.mem (MatrixRepSpace (blockGMADiagLeftRep (S := ℚ) Function.injective_id hI
        (fun r hr ↦ (Submodule.mem_bot ℚ).mp hr) ρ)))
      (h₂ : C_cat.mem (MatrixRepSpace (blockGMADiagRightRep (S := ℚ) Function.injective_id hI
        (fun r hr ↦ (Submodule.mem_bot ℚ).mp hr) ρ))),
      let φ : (⊤ : Submodule ℚ ℚ) →ₗ[ℚ] ℚ := (⊤ : Submodule ℚ ℚ).subtype
      let H1C := categorySelmerH1 C_cat
        (blockGMADiagLeftRep (S := ℚ) Function.injective_id hI
          (fun r hr ↦ (Submodule.mem_bot ℚ).mp hr) ρ)
        (blockGMADiagRightRep (S := ℚ) Function.injective_id hI
          (fun r hr ↦ (Submodule.mem_bot ℚ).mp hr) ρ) h₁ h₂
      gmaCocycleClass ℚ Function.injective_id hI
          (fun r hr ↦ (Submodule.mem_bot ℚ).mp hr) ρ φ ≠ 0 ∧
        gmaCocycleClass ℚ Function.injective_id hI
          (fun r hr ↦ (Submodule.mem_bot ℚ).mp hr) ρ φ ∈ H1C ∧
        H1C < ⊤ := by
  let G := Multiplicative ℚ × Multiplicative ℚ
  let H : Subgroup G :=
    { carrier := {g | g.1 = 1}
      mul_mem' := fun {a b} ha hb ↦ by change a.1 * b.1 = 1; rw [ha, hb, mul_one]
      one_mem' := rfl
      inv_mem' := fun {a} ha ↦ by change a.1⁻¹ = 1; rw [ha, inv_one] }
  let C_cat := trivialOnSubgroupRepCategory.{0} ℚ G H
  let hBC : ∀ b ∈ (⊤ : Submodule ℚ ℚ), ∀ c ∈ (⊥ : Submodule ℚ ℚ),
      b * c ∈ Set.range (algebraMap ℚ ℚ) := fun _ _ c hc ↦
    ⟨0, by simp [(Submodule.mem_bot ℚ).mp hc]⟩
  have hI : reducibilityIdeal (⊤ : Submodule ℚ ℚ) (⊥ : Submodule ℚ ℚ) ≤ ⊥ := by
    intro r hr; rw [mem_reducibilityIdeal_iff, Submodule.mul_bot, Submodule.mem_bot] at hr; exact hr
  have hIk : ∀ r ∈ (⊥ : Ideal ℚ), algebraMap ℚ ℚ r = 0 := fun r hr ↦ (Submodule.mem_bot ℚ).mp hr
  let mkU (q : ℚ) : blockGMA (Fin 1) (Fin 1) (⊤ : Submodule ℚ ℚ) (⊥ : Submodule ℚ ℚ) hBC :=
    blockGMAMk 1 (Matrix.of fun _ _ ↦ ⟨q, trivial⟩) 0 1
  have hmkU_mul (q₁ q₂ : ℚ) : mkU q₁ * mkU q₂ = mkU (q₁ + q₂) := by
    apply Subtype.ext; ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [mkU, Matrix.mul_apply, Fintype.sum_sum_type, add_comm]
  have hmkU_zero : mkU 0 = 1 := by
    apply Subtype.ext; ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [mkU]
  let ρ : G →* (blockGMA (Fin 1) (Fin 1) (⊤ : Submodule ℚ ℚ) (⊥ : Submodule ℚ ℚ) hBC)ˣ :=
    { toFun := fun g ↦
        { val := mkU g.1.toAdd
          inv := mkU (-g.1.toAdd)
          val_inv := by rw [hmkU_mul, add_neg_cancel, hmkU_zero]
          inv_val := by rw [hmkU_mul, neg_add_cancel, hmkU_zero] }
      map_one' := Units.ext hmkU_zero
      map_mul' := fun g₁ g₂ ↦ Units.ext (by
        change mkU (g₁.1 * g₂.1).toAdd = mkU g₁.1.toAdd * mkU g₂.1.toAdd
        rw [hmkU_mul, toAdd_mul]) }
  have hρ₁_eq (g : G) :
      blockGMADiagLeftRep (S := ℚ) Function.injective_id hI hIk ρ g = 1 := by
    apply Units.ext; ext i j; fin_cases i; fin_cases j
    change algebraMap ℚ ℚ (blockGMADiagLeft (mkU g.1.toAdd) 0 0) = 1
    dsimp only [mkU]; rw [blockGMADiagLeft_blockGMAMk Function.injective_id]; simp
  have hρ₂_eq (g : G) :
      blockGMADiagRightRep (S := ℚ) Function.injective_id hI hIk ρ g = 1 := by
    apply Units.ext; ext i j; fin_cases i; fin_cases j
    change algebraMap ℚ ℚ (blockGMADiagRight (mkU g.1.toAdd) 0 0) = 1
    dsimp only [mkU]; rw [blockGMADiagRight_blockGMAMk Function.injective_id]; simp
  have h₁ : C_cat.mem (MatrixRepSpace (blockGMADiagLeftRep (S := ℚ)
      Function.injective_id hI hIk ρ)) := by
    rw [trivialOnSubgroupRepCategory_mem_iff]
    intro h v; apply MatrixRepSpace.ext
    rw [MatrixRepSpace.val_smul_group, hρ₁_eq]; exact Matrix.one_mulVec v.val
  have h₂ : C_cat.mem (MatrixRepSpace (blockGMADiagRightRep (S := ℚ)
      Function.injective_id hI hIk ρ)) := by
    rw [trivialOnSubgroupRepCategory_mem_iff]
    intro h v; apply MatrixRepSpace.ext
    rw [MatrixRepSpace.val_smul_group, hρ₂_eq]; exact Matrix.one_mulVec v.val
  let φ : (⊤ : Submodule ℚ ℚ) →ₗ[ℚ] ℚ := (⊤ : Submodule ℚ ℚ).subtype
  have hQ : C_cat.mem (GMAQuotientRep (k := ℚ) Function.injective_id hI hIk ρ ℚ φ) := by
    rw [trivialOnSubgroupRepCategory_mem_iff]
    intro h x; apply GMAQuotientRep.ext
    · ext i; fin_cases i
      change ∑ j : Fin 1, (blockGMADiagLeftRep (S := ℚ) Function.injective_id hI hIk ρ h.1 :
          Matrix (Fin 1) (Fin 1) ℚ) 0 j • x.fst j +
        ∑ j : Fin 1, x.snd j • (φ (blockGMAUpperRight (ρ h.1 : blockGMA (Fin 1) (Fin 1) _ _ hBC)
          0 j)) = x.fst 0
      have h1 : h.1.1 = 1 := h.2
      simp [hρ₁_eq, ρ, mkU, h1, φ]
    · ext i; fin_cases i
      change ∑ j : Fin 1, (blockGMADiagRightRep (S := ℚ) Function.injective_id hI hIk ρ h.1 :
          Matrix (Fin 1) (Fin 1) ℚ) 0 j • x.snd j = x.snd 0
      simp [hρ₂_eq]
  have hmem : gmaCocycleClass ℚ Function.injective_id hI hIk ρ φ ∈
      categorySelmerH1 C_cat (blockGMADiagLeftRep (S := ℚ) Function.injective_id hI hIk ρ)
        (blockGMADiagRightRep (S := ℚ) Function.injective_id hI hIk ρ) h₁ h₂ :=
    gmaCocycleClass_mem_categorySelmerH1 C_cat Function.injective_id hI hIk ρ h₁ h₂ φ hQ φ
      LinearMap.id (fun _ ↦ rfl)
  have hne : gmaCocycleClass ℚ Function.injective_id hI hIk ρ φ ≠ 0 := by
    intro h0
    rw [gmaCocycleClass_apply, firstCohomologyMk_eq_zero_iff_exists] at h0
    obtain ⟨X, hX⟩ := h0
    have hval := congrArg (fun Z ↦ Z.toMatrix 0 0) (hX (Multiplicative.ofAdd 1, 1))
    rw [toMatrix_gmaCocycle, BlockGMAAdjoint.toMatrix_sub, BlockGMAAdjoint.toMatrix_smul_group,
      hρ₁_eq, hρ₂_eq] at hval
    simp [ρ, mkU, φ] at hval
  have hlt : categorySelmerH1 C_cat (blockGMADiagLeftRep (S := ℚ) Function.injective_id hI hIk ρ)
      (blockGMADiagRightRep (S := ℚ) Function.injective_id hI hIk ρ) h₁ h₂ < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ ?_
    let c₂ : oneCocycleSubmodule ℚ G
        (BlockGMAAdjoint (blockGMADiagLeftRep (S := ℚ) Function.injective_id hI hIk ρ)
          (blockGMADiagRightRep (S := ℚ) Function.injective_id hI hIk ρ) ℚ) :=
      ⟨fun g ↦ ⟨Matrix.of fun _ _ ↦ g.2.toAdd⟩, fun g₁ g₂ ↦ by
        apply BlockGMAAdjoint.ext
        rw [BlockGMAAdjoint.toMatrix_add, BlockGMAAdjoint.toMatrix_smul_group, hρ₁_eq, hρ₂_eq]
        ext i j; fin_cases i; fin_cases j
        change Multiplicative.toAdd (g₁.2 * g₂.2) =
          Multiplicative.toAdd g₁.2 +
            matMulRight (matMulLeft (1 : Matrix (Fin 1) (Fin 1) ℚ)
              (Matrix.of fun _ _ ↦ Multiplicative.toAdd g₂.2))
              (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0
        simp [toAdd_mul]⟩
    have hc₂ : firstCohomologyLinearMk ℚ G _ c₂ ∈
        categorySelmerH1 C_cat (blockGMADiagLeftRep (S := ℚ) Function.injective_id hI hIk ρ)
          (blockGMADiagRightRep (S := ℚ) Function.injective_id hI hIk ρ) h₁ h₂ :=
      htop.symm ▸ Submodule.mem_top
    rw [mem_categorySelmerH1_mk_iff, trivialOnSubgroupRepCategory_mem_iff] at hc₂
    let h₀ : H := ⟨(1, Multiplicative.ofAdd 1), rfl⟩
    let x₀ : CocycleExtSpace (blockGMADiagLeftRep (S := ℚ) Function.injective_id hI hIk ρ)
        (blockGMADiagRightRep (S := ℚ) Function.injective_id hI hIk ρ) c₂ :=
      ⟨fun _ ↦ 0, fun _ ↦ 1⟩
    have hx := congrArg (fun y ↦ y.fst 0) (hc₂ h₀ x₀)
    rw [CocycleExtSpace.fst_smul_group, hρ₁_eq, hρ₂_eq] at hx
    simp [x₀, c₂, h₀, Matrix.mulVec, dotProduct] at hx
  exact ⟨ρ, hI, h₁, h₂, hne, hmem, hlt⟩

end CategorySelmerWitness

end NumberTheory.CrystallineGMASelmerFitting
