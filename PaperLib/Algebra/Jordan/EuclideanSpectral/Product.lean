module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.QuadraticCone

/-!
# Binary Products of Euclidean Jordan Algebras

This module constructs binary (`CommJordan.ProdJordan`) Cartesian products of Euclidean Jordan
algebras over `ℝ` with the $L^2$ inner product and establishes their spectral, trace, determinant,
quadratic-representation, square-root, and symmetric-cone product laws.

## Main declarations

- **Binary product (`CommJordan.ProdJordan`)**: `ProdJordan`, `fst`, `snd`, `mkProd`,
  `instEuclideanJordanAlgebra`, `toLpLinearIsometryEquiv`, `instFiniteDimensional`,
  `instNontrivialLeft`, `instNontrivialRight`, `isPrimitiveIdempotent_iff`,
  `instIsCanonicalTraceInner`, `JordanFrame.prod`, `JordanFrame.prod_def`, `JordanFrame.prod_idem`,
  `jordanRank_prodJordan`, `jordanTrace_eq`, `quadOp_eq`, `mem_symmetricCone_iff`,
  `mem_interior_symmetricCone_iff`, `coneIso`, `maxAbsSpectralVal_eq`,
  `jordanSqrt_mkProd_of_mem`, `jordanInvSqrt_mkProd_of_mem_interior`, `jordanDet_eq`,
  `minEigval_eq`, `maxEigval_eq`.
-/

public section

open scoped InnerProductSpace BigOperators

namespace CommJordan

/-! ### 0. Private spectral helpers -/

section SpectralHelpers

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
  [IsCanonicalTraceInner J]

private lemma minEigval_le_of_jordanFrame {x : J} {r : ℕ} (F : JordanFrame J r)
    (α : Fin r → ℝ) (hx : x = ∑ i, α i • F.idem i) (i : Fin r) : minEigval x ≤ α i := by
  obtain rfl : r = jordanRank J := jordanFrame_card_eq_rank F
  have hxD : x = Diag (WithLp.toLp 2 α) F := by rw [Diag_def]; exact hx
  have heig : eigvals x = WithLp.toLp 2 (TauCeti.decSort α) := by rw [hxD, eigvals_Diag]
  simpa [heig, TauCeti.decSort_eq_comp_sortDesc] using
    minEigval_le_eigvals x ((Tuple.sortDesc α).symm i)

private lemma exists_eq_minEigval_of_jordanFrame {x : J} {r : ℕ} (hr : 0 < r)
    (F : JordanFrame J r) (α : Fin r → ℝ) (hx : x = ∑ i, α i • F.idem i) :
    ∃ i : Fin r, α i = minEigval x := by
  obtain rfl : r = jordanRank J := jordanFrame_card_eq_rank F
  have hxD : x = Diag (WithLp.toLp 2 α) F := by rw [Diag_def]; exact hx
  have heig : eigvals x = WithLp.toLp 2 (TauCeti.decSort α) := by rw [hxD, eigvals_Diag]
  refine ⟨Tuple.sortDesc α ⟨jordanRank J - 1, Nat.sub_lt hr zero_lt_one⟩, ?_⟩
  rw [minEigval_def, dite_eq_left hr, heig]
  simp [TauCeti.decSort_eq_comp_sortDesc]

private lemma le_maxEigval_of_jordanFrame {x : J} {r : ℕ} (F : JordanFrame J r)
    (α : Fin r → ℝ) (hx : x = ∑ i, α i • F.idem i) (i : Fin r) : α i ≤ maxEigval x := by
  obtain rfl : r = jordanRank J := jordanFrame_card_eq_rank F
  have hxD : x = Diag (WithLp.toLp 2 α) F := by rw [Diag_def]; exact hx
  have heig : eigvals x = WithLp.toLp 2 (TauCeti.decSort α) := by rw [hxD, eigvals_Diag]
  simpa [heig, TauCeti.decSort_eq_comp_sortDesc] using
    eigvals_le_maxEigval x ((Tuple.sortDesc α).symm i)

private lemma exists_eq_maxEigval_of_jordanFrame {x : J} {r : ℕ} (hr : 0 < r)
    (F : JordanFrame J r) (α : Fin r → ℝ) (hx : x = ∑ i, α i • F.idem i) :
    ∃ i : Fin r, α i = maxEigval x := by
  obtain rfl : r = jordanRank J := jordanFrame_card_eq_rank F
  have hxD : x = Diag (WithLp.toLp 2 α) F := by rw [Diag_def]; exact hx
  have heig : eigvals x = WithLp.toLp 2 (TauCeti.decSort α) := by rw [hxD, eigvals_Diag]
  refine ⟨Tuple.sortDesc α ⟨0, hr⟩, ?_⟩
  rw [maxEigval_def, dite_eq_left hr, heig]
  simp [TauCeti.decSort_eq_comp_sortDesc]

end SpectralHelpers

/-! ### 1. Binary Cartesian product `ProdJordan` -/

/-- The binary Cartesian product `ProdJordan J₁ J₂` of two Euclidean Jordan algebras, wrapping
`WithLp 2 (J₁ × J₂)` with coordinatewise Jordan multiplication and the $L^2$ inner product. -/
@[ext]
structure ProdJordan (J₁ J₂ : Type*) where
  /-- Underlying vector in `WithLp 2 (J₁ × J₂)`. -/
  toLp : WithLp 2 (J₁ × J₂)

namespace ProdJordan

section Coordinates

variable {J₁ J₂ : Type*}

/-- First coordinate projection of an element of `ProdJordan J₁ J₂`. -/
@[expose] def fst (x : ProdJordan J₁ J₂) : J₁ := x.toLp.fst

/-- Second coordinate projection of an element of `ProdJordan J₁ J₂`. -/
@[expose] def snd (x : ProdJordan J₁ J₂) : J₂ := x.toLp.snd

/-- Construct an element of `ProdJordan J₁ J₂` from a pair of coordinates. -/
@[expose] def mkProd (x₁ : J₁) (x₂ : J₂) : ProdJordan J₁ J₂ := ⟨WithLp.toLp 2 (x₁, x₂)⟩

/-- Definitional unfolding of `ProdJordan.fst`. -/
theorem fst_def (x : ProdJordan J₁ J₂) : x.fst = x.toLp.fst := rfl

/-- Definitional unfolding of `ProdJordan.snd`. -/
theorem snd_def (x : ProdJordan J₁ J₂) : x.snd = x.toLp.snd := rfl

/-- Definitional unfolding of `ProdJordan.mkProd`. -/
theorem mkProd_def (x₁ : J₁) (x₂ : J₂) : mkProd x₁ x₂ = ⟨WithLp.toLp 2 (x₁, x₂)⟩ := rfl

/-- First coordinate of `mkProd x₁ x₂`. -/
@[simp, grind =] theorem fst_mkProd (x₁ : J₁) (x₂ : J₂) : (mkProd x₁ x₂).fst = x₁ := rfl

/-- Second coordinate of `mkProd x₁ x₂`. -/
@[simp, grind =] theorem snd_mkProd (x₁ : J₁) (x₂ : J₂) : (mkProd x₁ x₂).snd = x₂ := rfl

/-- Reconstructing `x : ProdJordan J₁ J₂` from its two coordinates. -/
@[simp, grind =] theorem mkProd_fst_snd (x : ProdJordan J₁ J₂) : mkProd x.fst x.snd = x := rfl

/-- Underlying `WithLp` representation of `mkProd x₁ x₂`. -/
@[simp]
theorem toLp_mkProd (x₁ : J₁) (x₂ : J₂) : (mkProd x₁ x₂).toLp = WithLp.toLp 2 (x₁, x₂) := rfl

/-- Coordinatewise extensionality for `ProdJordan J₁ J₂`. -/
theorem ext_coords {x y : ProdJordan J₁ J₂} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) :
    x = y :=
  ProdJordan.ext ((WithLp.equiv 2 (J₁ × J₂)).injective (Prod.ext h₁ h₂))

end Coordinates

section Instances

variable {J₁ J₂ : Type*} [EuclideanJordanAlgebra J₁] [EuclideanJordanAlgebra J₂]

/-- Zero element of `ProdJordan J₁ J₂`. -/
instance instZero : Zero (ProdJordan J₁ J₂) := ⟨⟨0⟩⟩

/-- Multiplicative identity `(1, 1)` of `ProdJordan J₁ J₂`. -/
instance instOne : One (ProdJordan J₁ J₂) := ⟨mkProd 1 1⟩

/-- Coordinatewise addition on `ProdJordan J₁ J₂`. -/
instance instAdd : Add (ProdJordan J₁ J₂) := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩

/-- Coordinatewise negation on `ProdJordan J₁ J₂`. -/
instance instNeg : Neg (ProdJordan J₁ J₂) := ⟨fun x ↦ ⟨-x.toLp⟩⟩

/-- Coordinatewise subtraction on `ProdJordan J₁ J₂`. -/
instance instSub : Sub (ProdJordan J₁ J₂) := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩

/-- Coordinatewise Jordan multiplication on `ProdJordan J₁ J₂`. -/
instance instMul : Mul (ProdJordan J₁ J₂) :=
  ⟨fun x y ↦ mkProd (x.fst * y.fst) (x.snd * y.snd)⟩

/-- Natural scalar multiplication on `ProdJordan J₁ J₂`. -/
instance instSMulNat : SMul ℕ (ProdJordan J₁ J₂) := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩

/-- Integer scalar multiplication on `ProdJordan J₁ J₂`. -/
instance instSMulInt : SMul ℤ (ProdJordan J₁ J₂) := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩

/-- Real scalar multiplication on `ProdJordan J₁ J₂`. -/
instance instSMulReal : SMul ℝ (ProdJordan J₁ J₂) := ⟨fun a x ↦ ⟨a • x.toLp⟩⟩

/-- Natural cast into `ProdJordan J₁ J₂`. -/
instance instNatCast : NatCast (ProdJordan J₁ J₂) := ⟨fun n ↦ mkProd (n : J₁) (n : J₂)⟩

/-- Integer cast into `ProdJordan J₁ J₂`. -/
instance instIntCast : IntCast (ProdJordan J₁ J₂) := ⟨fun n ↦ mkProd (n : J₁) (n : J₂)⟩

/-- Standard $L^2$ distance on `ProdJordan J₁ J₂`. -/
noncomputable instance instDist : Dist (ProdJordan J₁ J₂) := ⟨fun x y ↦ dist x.toLp y.toLp⟩

/-- Standard $L^2$ norm on `ProdJordan J₁ J₂`. -/
noncomputable instance instNorm : Norm (ProdJordan J₁ J₂) := ⟨fun x ↦ ‖x.toLp‖⟩

/-- Standard $L^2$ inner product on `ProdJordan J₁ J₂`. -/
noncomputable instance instInner : Inner ℝ (ProdJordan J₁ J₂) := ⟨fun x y ↦ ⟪x.toLp, y.toLp⟫_ℝ⟩

@[simp] theorem zero_toLp : (0 : ProdJordan J₁ J₂).toLp = 0 := rfl

@[simp] theorem add_toLp (x y : ProdJordan J₁ J₂) : (x + y).toLp = x.toLp + y.toLp := rfl

@[simp] theorem neg_toLp (x : ProdJordan J₁ J₂) : (-x).toLp = -x.toLp := rfl

@[simp] theorem sub_toLp (x y : ProdJordan J₁ J₂) : (x - y).toLp = x.toLp - y.toLp := rfl

@[simp] theorem smul_toLp (a : ℝ) (x : ProdJordan J₁ J₂) : (a • x).toLp = a • x.toLp := rfl

@[simp, grind =] theorem zero_fst : (0 : ProdJordan J₁ J₂).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : ProdJordan J₁ J₂).snd = 0 := rfl

@[simp, grind =] theorem one_fst : (1 : ProdJordan J₁ J₂).fst = 1 := rfl

@[simp, grind =] theorem one_snd : (1 : ProdJordan J₁ J₂).snd = 1 := rfl

@[simp, grind =] theorem add_fst (x y : ProdJordan J₁ J₂) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =] theorem add_snd (x y : ProdJordan J₁ J₂) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =] theorem neg_fst (x : ProdJordan J₁ J₂) : (-x).fst = -x.fst := rfl

@[simp, grind =] theorem neg_snd (x : ProdJordan J₁ J₂) : (-x).snd = -x.snd := rfl

@[simp, grind =] theorem sub_fst (x y : ProdJordan J₁ J₂) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =] theorem sub_snd (x y : ProdJordan J₁ J₂) : (x - y).snd = x.snd - y.snd := rfl

@[simp, grind =] theorem mul_fst (x y : ProdJordan J₁ J₂) : (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =] theorem mul_snd (x y : ProdJordan J₁ J₂) : (x * y).snd = x.snd * y.snd := rfl

@[simp, grind =] theorem nsmul_fst (n : ℕ) (x : ProdJordan J₁ J₂) : (n • x).fst = n • x.fst := rfl

@[simp, grind =] theorem nsmul_snd (n : ℕ) (x : ProdJordan J₁ J₂) : (n • x).snd = n • x.snd := rfl

@[simp, grind =] theorem zsmul_fst (n : ℤ) (x : ProdJordan J₁ J₂) : (n • x).fst = n • x.fst := rfl

@[simp, grind =] theorem zsmul_snd (n : ℤ) (x : ProdJordan J₁ J₂) : (n • x).snd = n • x.snd := rfl

@[simp, grind =] theorem smul_fst (a : ℝ) (x : ProdJordan J₁ J₂) : (a • x).fst = a • x.fst := rfl

@[simp, grind =] theorem smul_snd (a : ℝ) (x : ProdJordan J₁ J₂) : (a • x).snd = a • x.snd := rfl

@[simp, grind =] theorem natCast_fst (n : ℕ) : ((n : ProdJordan J₁ J₂)).fst = (n : J₁) := rfl

@[simp, grind =] theorem natCast_snd (n : ℕ) : ((n : ProdJordan J₁ J₂)).snd = (n : J₂) := rfl

@[simp, grind =] theorem intCast_fst (n : ℤ) : ((n : ProdJordan J₁ J₂)).fst = (n : J₁) := rfl

@[simp, grind =] theorem intCast_snd (n : ℤ) : ((n : ProdJordan J₁ J₂)).snd = (n : J₂) := rfl

/-- `ProdJordan J₁ J₂` is a Euclidean Jordan algebra over `ℝ`. -/
noncomputable instance instEuclideanJordanAlgebra :
    EuclideanJordanAlgebra (ProdJordan J₁ J₂) where
  nsmul := (· • ·)
  zsmul := (· • ·)
  add_assoc x y z := ProdJordan.ext (add_assoc x.toLp y.toLp z.toLp)
  zero_add x := ProdJordan.ext (zero_add x.toLp)
  add_zero x := ProdJordan.ext (add_zero x.toLp)
  nsmul_zero x := ProdJordan.ext (zero_nsmul x.toLp)
  nsmul_succ n x := ProdJordan.ext (succ_nsmul x.toLp n)
  zsmul_zero' x := ProdJordan.ext (zero_zsmul x.toLp)
  zsmul_succ' n x := ProdJordan.ext (SubNegMonoid.zsmul_succ' n x.toLp)
  zsmul_neg' n x := ProdJordan.ext (SubNegMonoid.zsmul_neg' n x.toLp)
  neg_add_cancel x := ProdJordan.ext (neg_add_cancel x.toLp)
  sub_eq_add_neg x y := ProdJordan.ext (sub_eq_add_neg x.toLp y.toLp)
  add_comm x y := ProdJordan.ext (add_comm x.toLp y.toLp)
  left_distrib x y z := ext_coords (mul_add x.fst y.fst z.fst) (mul_add x.snd y.snd z.snd)
  right_distrib x y z := ext_coords (add_mul x.fst y.fst z.fst) (add_mul x.snd y.snd z.snd)
  zero_mul x := ext_coords (zero_mul x.fst) (zero_mul x.snd)
  mul_zero x := ext_coords (mul_zero x.fst) (mul_zero x.snd)
  one_mul x := ext_coords (one_mul x.fst) (one_mul x.snd)
  mul_one x := ext_coords (mul_one x.fst) (mul_one x.snd)
  mul_comm x y := ext_coords (mul_comm x.fst y.fst) (mul_comm x.snd y.snd)
  natCast_zero := ext_coords Nat.cast_zero Nat.cast_zero
  natCast_succ n := ext_coords (Nat.cast_succ n) (Nat.cast_succ n)
  intCast_ofNat n := ext_coords (Int.cast_natCast n) (Int.cast_natCast n)
  intCast_negSucc n := ext_coords (Int.cast_negSucc n) (Int.cast_negSucc n)
  dist_self x := dist_self x.toLp
  dist_comm x y := dist_comm x.toLp y.toLp
  dist_triangle x y z := dist_triangle x.toLp y.toLp z.toLp
  eq_of_dist_eq_zero h := ProdJordan.ext (eq_of_dist_eq_zero h)
  dist_eq x y := NormedAddCommGroup.dist_eq x.toLp y.toLp
  one_smul x := ProdJordan.ext (_root_.one_smul ℝ x.toLp)
  mul_smul a b x := ProdJordan.ext (mul_smul a b x.toLp)
  smul_zero a := ProdJordan.ext (_root_.smul_zero a)
  smul_add a x y := ProdJordan.ext (_root_.smul_add a x.toLp y.toLp)
  add_smul a b x := ProdJordan.ext (_root_.add_smul a b x.toLp)
  zero_smul x := ProdJordan.ext (_root_.zero_smul ℝ x.toLp)
  norm_smul_le a x := norm_smul_le a x.toLp
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.toLp
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.toLp y.toLp
  add_left x y z := InnerProductSpace.add_left x.toLp y.toLp z.toLp
  smul_left x y a := InnerProductSpace.smul_left x.toLp y.toLp a
  smul_comm a x y := ext_coords (smul_comm a x.fst y.fst) (smul_comm a x.snd y.snd)
  smul_assoc a x y := ext_coords (smul_assoc a x.fst y.fst) (smul_assoc a x.snd y.snd)
  lmul_comm_rmul_rmul x y :=
    ext_coords (IsCommJordan.lmul_comm_rmul_rmul x.fst y.fst)
      (IsCommJordan.lmul_comm_rmul_rmul x.snd y.snd)
  inner_mul_left x y z := by
    change ⟪(x * y).toLp, z.toLp⟫_ℝ = ⟪x.toLp, (y * z).toLp⟫_ℝ
    simp only [WithLp.prod_inner_apply]
    change ⟪x.fst * y.fst, z.fst⟫_ℝ + ⟪x.snd * y.snd, z.snd⟫_ℝ =
      ⟪x.fst, y.fst * z.fst⟫_ℝ + ⟪x.snd, y.snd * z.snd⟫_ℝ
    rw [EuclideanJordanAlgebra.inner_mul_left x.fst y.fst z.fst,
      EuclideanJordanAlgebra.inner_mul_left x.snd y.snd z.snd]

/-- First coordinate of a finite sum in `ProdJordan J₁ J₂`. -/
@[simp]
theorem sum_fst {κ : Type*} (s : Finset κ) (f : κ → ProdJordan J₁ J₂) :
    (∑ k ∈ s, f k).fst = ∑ k ∈ s, (f k).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_fst, ih]

/-- Second coordinate of a finite sum in `ProdJordan J₁ J₂`. -/
@[simp]
theorem sum_snd {κ : Type*} (s : Finset κ) (f : κ → ProdJordan J₁ J₂) :
    (∑ k ∈ s, f k).snd = ∑ k ∈ s, (f k).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_snd, ih]

/-- Inner product formula on `ProdJordan J₁ J₂`. -/
@[simp, grind =]
theorem inner_eq (x y : ProdJordan J₁ J₂) :
    ⟪x, y⟫_ℝ = ⟪x.fst, y.fst⟫_ℝ + ⟪x.snd, y.snd⟫_ℝ := by
  change ⟪x.toLp, y.toLp⟫_ℝ = _
  rw [WithLp.prod_inner_apply]
  rfl

/-- Squared norm formula on `ProdJordan J₁ J₂`. -/
@[simp, grind =]
theorem norm_sq_eq (x : ProdJordan J₁ J₂) : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
  change ‖x.toLp‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Canonical linear isometry equivalence `ProdJordan J₁ J₂ ≃ₗᵢ[ℝ] WithLp 2 (J₁ × J₂)`. -/
def toLpLinearIsometryEquiv : ProdJordan J₁ J₂ ≃ₗᵢ[ℝ] WithLp 2 (J₁ × J₂) where
  toFun := ProdJordan.toLp
  invFun := ProdJordan.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Evaluation of `ProdJordan.toLpLinearIsometryEquiv`. -/
@[simp, grind =]
theorem toLpLinearIsometryEquiv_apply (x : ProdJordan J₁ J₂) :
    toLpLinearIsometryEquiv x = x.toLp := (rfl)

/-- Inverse evaluation of `ProdJordan.toLpLinearIsometryEquiv`. -/
@[simp, grind =]
theorem toLpLinearIsometryEquiv_symm_apply (x : WithLp 2 (J₁ × J₂)) :
    (toLpLinearIsometryEquiv (J₁ := J₁) (J₂ := J₂)).symm x = ⟨x⟩ := (rfl)

/-- `ProdJordan J₁ J₂` is finite-dimensional whenever both factors are. -/
instance instFiniteDimensional [FiniteDimensional ℝ J₁] [FiniteDimensional ℝ J₂] :
    FiniteDimensional ℝ (ProdJordan J₁ J₂) :=
  (toLpLinearIsometryEquiv (J₁ := J₁) (J₂ := J₂)).symm.toLinearEquiv.finiteDimensional

end Instances

section NontrivialInstances

variable {J₁ J₂ : Type*}

/-- `ProdJordan J₁ J₂` is nontrivial when `J₁` is nontrivial and `J₂` is nonempty. -/
instance instNontrivialLeft [Nontrivial J₁] [Nonempty J₂] : Nontrivial (ProdJordan J₁ J₂) :=
  let ⟨a, b, hab⟩ := exists_pair_ne J₁
  ⟨⟨mkProd a (Classical.arbitrary J₂), mkProd b (Classical.arbitrary J₂),
    fun h ↦ hab (congrArg ProdJordan.fst h)⟩⟩

/-- `ProdJordan J₁ J₂` is nontrivial when `J₁` is nonempty and `J₂` is nontrivial. -/
instance instNontrivialRight [Nonempty J₁] [Nontrivial J₂] : Nontrivial (ProdJordan J₁ J₂) :=
  let ⟨a, b, hab⟩ := exists_pair_ne J₂
  ⟨⟨mkProd (Classical.arbitrary J₁) a, mkProd (Classical.arbitrary J₁) b,
    fun h ↦ hab (congrArg ProdJordan.snd h)⟩⟩

end NontrivialInstances

section IdempotentsAndCanonicalInner

variable {J₁ J₂ : Type*} [EuclideanJordanAlgebra J₁] [EuclideanJordanAlgebra J₂]

/-- Primitive idempotents of `ProdJordan J₁ J₂` are precisely pairs `(c₁, 0)` with `c₁` primitive
in `J₁` or `(0, c₂)` with `c₂` primitive in `J₂`. -/
theorem isPrimitiveIdempotent_iff {c : ProdJordan J₁ J₂} :
    IsPrimitiveIdempotent c ↔
      (IsPrimitiveIdempotent c.fst ∧ c.snd = 0) ∨
        (c.fst = 0 ∧ IsPrimitiveIdempotent c.snd) := by
  constructor
  · intro hc
    have hcf : c.fst * c.fst = c.fst := by simpa using congrArg fst hc.1.eq
    have hcs : c.snd * c.snd = c.snd := by simpa using congrArg snd hc.1.eq
    have h1 : IsIdempotentElem (mkProd c.fst (0 : J₂)) :=
      ext_coords (by simpa using hcf) (mul_zero _)
    have h2 : IsIdempotentElem (mkProd (0 : J₁) c.snd) :=
      ext_coords (mul_zero _) (by simpa using hcs)
    rcases hc.2.2 _ _ h1 h2 (ext_coords (mul_zero _) (zero_mul _))
        (ext_coords (add_zero _) (zero_add _)) with h0 | h0
    · right
      have hc1 : c.fst = 0 := congrArg fst h0
      refine ⟨hc1, ⟨hcs, fun hs0 ↦ hc.2.1 (ext_coords hc1 hs0), fun a b ha hb hab hadd ↦ ?_⟩⟩
      rcases hc.2.2 (mkProd 0 a) (mkProd 0 b) (ext_coords (mul_zero _) ha.eq)
          (ext_coords (mul_zero _) hb.eq) (ext_coords (mul_zero _) hab)
          (ext_coords (by simp [hc1]) hadd) with ha0 | hb0
      · exact Or.inl (congrArg snd ha0)
      · exact Or.inr (congrArg snd hb0)
    · left
      have hc2 : c.snd = 0 := congrArg snd h0
      refine ⟨⟨hcf, fun hf0 ↦ hc.2.1 (ext_coords hf0 hc2), fun a b ha hb hab hadd ↦ ?_⟩, hc2⟩
      rcases hc.2.2 (mkProd a 0) (mkProd b 0) (ext_coords ha.eq (mul_zero _))
          (ext_coords hb.eq (mul_zero _)) (ext_coords hab (mul_zero _))
          (ext_coords hadd (by simp [hc2])) with ha0 | hb0
      · exact Or.inl (congrArg fst ha0)
      · exact Or.inr (congrArg fst hb0)
  · rintro (⟨hf, hs⟩ | ⟨hf, hs⟩)
    · refine ⟨ext_coords hf.1.eq (by simp [hs]), fun h0 ↦ hf.2.1 (congrArg fst h0),
        fun a b ha hb hab hadd ↦ ?_⟩
      have h0 := @eq_zero_and_eq_zero_of_isIdempotentElem_add_eq_zero J₂ _
        EuclideanJordanAlgebra.isFormallyReal _ _
        (congrArg snd ha.eq) (congrArg snd hb.eq) (by simpa [hs] using congrArg snd hadd)
      rcases hf.2.2 a.fst b.fst (congrArg fst ha.eq) (congrArg fst hb.eq)
          (congrArg fst hab) (congrArg fst hadd) with ha1 | hb1
      · exact Or.inl (ext_coords ha1 h0.1)
      · exact Or.inr (ext_coords hb1 h0.2)
    · refine ⟨ext_coords (by simp [hf]) hs.1.eq, fun h0 ↦ hs.2.1 (congrArg snd h0),
        fun a b ha hb hab hadd ↦ ?_⟩
      have h0 := @eq_zero_and_eq_zero_of_isIdempotentElem_add_eq_zero J₁ _
        EuclideanJordanAlgebra.isFormallyReal _ _
        (congrArg fst ha.eq) (congrArg fst hb.eq) (by simpa [hf] using congrArg fst hadd)
      rcases hs.2.2 a.snd b.snd (congrArg snd ha.eq) (congrArg snd hb.eq)
          (congrArg snd hab) (congrArg snd hadd) with ha2 | hb2
      · exact Or.inl (ext_coords h0.1 ha2)
      · exact Or.inr (ext_coords h0.2 hb2)

/-- If `J₁` and `J₂` carry their canonical trace inner products, so does `ProdJordan J₁ J₂`. -/
instance instIsCanonicalTraceInner [FiniteDimensional ℝ J₁] [FiniteDimensional ℝ J₂]
    [IsCanonicalTraceInner J₁] [IsCanonicalTraceInner J₂] :
    IsCanonicalTraceInner (ProdJordan J₁ J₂) := by
  rw [isCanonicalTraceInner_iff_norm_primitive]
  intro c hc
  have hsq : ‖c‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    rcases isPrimitiveIdempotent_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [norm_eq_one_of_isPrimitiveIdempotent h1, h2, norm_zero]; norm_num
    · rw [h1, norm_zero, norm_eq_one_of_isPrimitiveIdempotent h2]; norm_num
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg c])

end IdempotentsAndCanonicalInner

end ProdJordan

section ProdFrameAndRank

variable {J₁ J₂ : Type*} [EuclideanJordanAlgebra J₁] [EuclideanJordanAlgebra J₂]

/-- Concatenation of two Jordan frames `F₁` in `J₁` and `F₂` in `J₂` into a Jordan frame of
length `r₁ + r₂` in `ProdJordan J₁ J₂` via `Fin.addCases`. -/
def JordanFrame.prod {r₁ r₂ : ℕ} (F₁ : JordanFrame J₁ r₁) (F₂ : JordanFrame J₂ r₂) :
    JordanFrame (ProdJordan J₁ J₂) (r₁ + r₂) :=
  let idem : Fin (r₁ + r₂) → ProdJordan J₁ J₂ :=
    Fin.addCases (motive := fun _ ↦ ProdJordan J₁ J₂)
      (fun i ↦ ProdJordan.mkProd (F₁.idem i) 0)
      (fun j ↦ ProdJordan.mkProd 0 (F₂.idem j))
  { idem := idem
    isPrimitive := fun k ↦ Fin.addCases (motive := fun k ↦ IsPrimitiveIdempotent (idem k))
      (fun i ↦ by
        dsimp only [idem]; rw [Fin.addCases_left]
        exact ProdJordan.isPrimitiveIdempotent_iff.mpr (Or.inl ⟨F₁.isPrimitive i, rfl⟩))
      (fun j ↦ by
        dsimp only [idem]; rw [Fin.addCases_right]
        exact ProdJordan.isPrimitiveIdempotent_iff.mpr (Or.inr ⟨rfl, F₂.isPrimitive j⟩))
      k
    orthogonal := fun k₁ k₂ hk ↦
      Fin.addCases (motive := fun k₁ ↦ ∀ k₂, k₁ ≠ k₂ → idem k₁ * idem k₂ = 0)
        (fun i k₂ ↦ Fin.addCases
          (motive := fun k₂ ↦ Fin.castAdd r₂ i ≠ k₂ → idem (Fin.castAdd r₂ i) * idem k₂ = 0)
          (fun i' hii' ↦ by
            dsimp only [idem]; simp only [Fin.addCases_left]
            exact ProdJordan.ext_coords
              (by simpa using F₁.orthogonal (fun h ↦ hii' (congrArg (Fin.castAdd r₂) h)))
              (by simp))
          (fun j _ ↦ by
            dsimp only [idem]; simp only [Fin.addCases_left, Fin.addCases_right]
            exact ProdJordan.ext_coords (by simp) (by simp))
          k₂)
        (fun j k₂ ↦ Fin.addCases
          (motive := fun k₂ ↦ Fin.natAdd r₁ j ≠ k₂ → idem (Fin.natAdd r₁ j) * idem k₂ = 0)
          (fun i _ ↦ by
            dsimp only [idem]; simp only [Fin.addCases_left, Fin.addCases_right]
            exact ProdJordan.ext_coords (by simp) (by simp))
          (fun j' hjj' ↦ by
            dsimp only [idem]; simp only [Fin.addCases_right]
            exact ProdJordan.ext_coords (by simp)
              (by simpa using F₂.orthogonal (fun h ↦ hjj' (congrArg (Fin.natAdd r₁) h))))
          k₂)
        k₁ k₂ hk
    sum_eq_one := by
      dsimp only [idem]
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      exact ProdJordan.ext_coords (by simp [F₁.sum_eq_one]) (by simp [F₂.sum_eq_one]) }

/-- Definitional unfolding of `(F₁.prod F₂).idem`. -/
theorem JordanFrame.prod_def {r₁ r₂ : ℕ} (F₁ : JordanFrame J₁ r₁) (F₂ : JordanFrame J₂ r₂) :
    (F₁.prod F₂).idem =
      Fin.addCases (motive := fun _ ↦ ProdJordan J₁ J₂)
        (fun i ↦ ProdJordan.mkProd (F₁.idem i) 0)
        (fun j ↦ ProdJordan.mkProd 0 (F₂.idem j)) := by
  rfl

/-- Pointwise evaluation of `(F₁.prod F₂).idem` at `k : Fin (r₁ + r₂)`. -/
theorem JordanFrame.prod_idem {r₁ r₂ : ℕ} (F₁ : JordanFrame J₁ r₁) (F₂ : JordanFrame J₂ r₂)
    (k : Fin (r₁ + r₂)) :
    (F₁.prod F₂).idem k =
      Fin.addCases (motive := fun _ ↦ ProdJordan J₁ J₂)
        (fun i ↦ ProdJordan.mkProd (F₁.idem i) 0)
        (fun j ↦ ProdJordan.mkProd 0 (F₂.idem j)) k := by
  rfl

/-- Left-block evaluation of `JordanFrame.prod`. -/
@[simp, grind =]
theorem JordanFrame.prod_idem_castAdd {r₁ r₂ : ℕ} (F₁ : JordanFrame J₁ r₁)
    (F₂ : JordanFrame J₂ r₂) (i : Fin r₁) :
    (F₁.prod F₂).idem (Fin.castAdd r₂ i) = ProdJordan.mkProd (F₁.idem i) 0 := by
  dsimp [JordanFrame.prod]
  rw [Fin.addCases_left]

/-- Right-block evaluation of `JordanFrame.prod`. -/
@[simp, grind =]
theorem JordanFrame.prod_idem_natAdd {r₁ r₂ : ℕ} (F₁ : JordanFrame J₁ r₁)
    (F₂ : JordanFrame J₂ r₂) (j : Fin r₂) :
    (F₁.prod F₂).idem (Fin.natAdd r₁ j) = ProdJordan.mkProd 0 (F₂.idem j) := by
  dsimp [JordanFrame.prod]
  rw [Fin.addCases_right]

/-- The Jordan rank of `ProdJordan J₁ J₂` equals `jordanRank J₁ + jordanRank J₂`. -/
@[simp]
theorem jordanRank_prodJordan [FiniteDimensional ℝ J₁] [FiniteDimensional ℝ J₂] :
    jordanRank (ProdJordan J₁ J₂) = jordanRank J₁ + jordanRank J₂ := by
  obtain ⟨F₁⟩ := exists_jordanFrame_rank (J := J₁)
  obtain ⟨F₂⟩ := exists_jordanFrame_rank (J := J₂)
  exact (jordanFrame_card_eq_rank (F₁.prod F₂)).symm

end ProdFrameAndRank

namespace ProdJordan

section QuadraticAndCones

variable {J₁ J₂ : Type*} [EuclideanJordanAlgebra J₁] [EuclideanJordanAlgebra J₂]

/-- First coordinate of `quadOp ℝ v x` on `ProdJordan J₁ J₂`. -/
@[grind =]
theorem quadOp_fst (v x : ProdJordan J₁ J₂) :
    (quadOp ℝ v x).fst = quadOp ℝ v.fst x.fst := by
  rw [quadOp_apply, quadOp_apply, sub_fst, smul_fst, mul_fst, mul_fst, mul_fst, mul_fst]

/-- Second coordinate of `quadOp ℝ v x` on `ProdJordan J₁ J₂`. -/
@[grind =]
theorem quadOp_snd (v x : ProdJordan J₁ J₂) :
    (quadOp ℝ v x).snd = quadOp ℝ v.snd x.snd := by
  rw [quadOp_apply, quadOp_apply, sub_snd, smul_snd, mul_snd, mul_snd, mul_snd, mul_snd]

/-- McCrimmon's quadratic operator on `ProdJordan J₁ J₂` acts coordinatewise. -/
theorem quadOp_eq (v x : ProdJordan J₁ J₂) :
    quadOp ℝ v x = mkProd (quadOp ℝ v.fst x.fst) (quadOp ℝ v.snd x.snd) :=
  ext_coords (quadOp_fst v x) (quadOp_snd v x)

private lemma prod_spectral_decomp_eq {r₁ r₂ : ℕ} (F₁ : JordanFrame J₁ r₁)
    (F₂ : JordanFrame J₂ r₂) (α₁ : Fin r₁ → ℝ) (α₂ : Fin r₂ → ℝ) (x : ProdJordan J₁ J₂)
    (h₁ : x.fst = ∑ i, α₁ i • F₁.idem i) (h₂ : x.snd = ∑ j, α₂ j • F₂.idem j) :
    x = ∑ k : Fin (r₁ + r₂),
      Fin.addCases (motive := fun _ ↦ ℝ) α₁ α₂ k • (F₁.prod F₂).idem k := by
  rw [Fin.sum_univ_add]
  simp_rw [Fin.addCases_left, Fin.addCases_right]
  exact ext_coords (by simp [h₁]) (by simp [h₂])

variable [FiniteDimensional ℝ J₁] [FiniteDimensional ℝ J₂]

/-- Membership in `symmetricCone (ProdJordan J₁ J₂)` splits coordinatewise. -/
theorem mem_symmetricCone_iff {x : ProdJordan J₁ J₂} :
    x ∈ symmetricCone (ProdJordan J₁ J₂) ↔
      x.fst ∈ symmetricCone J₁ ∧ x.snd ∈ symmetricCone J₂ := by
  simp only [CommJordan.mem_symmetricCone_iff]
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨⟨u.fst, rfl⟩, ⟨u.snd, rfl⟩⟩
  · rintro ⟨⟨u₁, h₁⟩, ⟨u₂, h₂⟩⟩
    exact ⟨mkProd u₁ u₂, ext_coords (by simp [h₁]) (by simp [h₂])⟩

/-- Canonical trace on `ProdJordan J₁ J₂` is the sum of the factor traces. -/
theorem jordanTrace_eq (x : ProdJordan J₁ J₂) :
    jordanTrace (ProdJordan J₁ J₂) x = jordanTrace J₁ x.fst + jordanTrace J₂ x.snd := by
  obtain ⟨F₁, α₁, h₁⟩ := exists_jordanFrame_spectral_decomp_rank x.fst
  obtain ⟨F₂, α₂, h₂⟩ := exists_jordanFrame_spectral_decomp_rank x.snd
  have hx := prod_spectral_decomp_eq F₁ F₂ α₁ α₂ x h₁ h₂
  rw [h₁, h₂, jordanTrace_sum_jordanFrame F₁ α₁, jordanTrace_sum_jordanFrame F₂ α₂]
  conv_lhs => rw [hx]
  rw [jordanTrace_sum_jordanFrame (F₁.prod F₂) _, Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

/-- Isometric cone equivalence between `ejaSymmetricProperCone (ProdJordan J₁ J₂)` and the
$L^2$ direct product `(ejaSymmetricProperCone J₁).prodLp (ejaSymmetricProperCone J₂)`. -/
def coneIso :
    ProperCone.ConeIso (ejaSymmetricProperCone (ProdJordan J₁ J₂))
      ((ejaSymmetricProperCone J₁).prodLp (ejaSymmetricProperCone J₂)) where
  toLinearIsometryEquiv := toLpLinearIsometryEquiv
  map_mem_iff' x := by
    rw [ProperCone.mem_prodLp_iff, mem_ejaSymmetricProperCone_iff, mem_ejaSymmetricProperCone_iff,
      mem_ejaSymmetricProperCone_iff, mem_symmetricCone_iff]
    rfl

/-- Evaluation of `ProdJordan.coneIso`. -/
@[simp, grind =]
theorem coneIso_apply (x : ProdJordan J₁ J₂) :
    (coneIso (J₁ := J₁) (J₂ := J₂)) x = x.toLp := (rfl)

/-- Inverse evaluation of `ProdJordan.coneIso`. -/
@[simp, grind =]
theorem coneIso_symm_apply (x : WithLp 2 (J₁ × J₂)) :
    (coneIso (J₁ := J₁) (J₂ := J₂)).symm x = ⟨x⟩ := (rfl)

/-- Membership in the interior of `symmetricCone (ProdJordan J₁ J₂)` splits coordinatewise. -/
@[simp, grind =]
theorem mem_interior_symmetricCone_iff {x : ProdJordan J₁ J₂} :
    x ∈ interior (symmetricCone (ProdJordan J₁ J₂) : Set (ProdJordan J₁ J₂)) ↔
      x.fst ∈ interior (symmetricCone J₁ : Set J₁) ∧
        x.snd ∈ interior (symmetricCone J₂ : Set J₂) := by
  have h0 : (ejaSymmetricProperCone (ProdJordan J₁ J₂) : Set (ProdJordan J₁ J₂)) =
      (symmetricCone (ProdJordan J₁ J₂) : Set (ProdJordan J₁ J₂)) :=
    ejaSymmetricProperCone_def _
  rw [← h0, (coneIso (J₁ := J₁) (J₂ := J₂)).map_mem_interior_iff.symm,
    ProperCone.mem_interior_prodLp_iff, ejaSymmetricProperCone_def, ejaSymmetricProperCone_def,
    coneIso_apply]
  rfl

/-- Spectral radius of `x : ProdJordan J₁ J₂` equals `max (maxAbsSpectralVal x.fst)
(maxAbsSpectralVal x.snd)`. -/
theorem maxAbsSpectralVal_eq (x : ProdJordan J₁ J₂) :
    maxAbsSpectralVal x = max (maxAbsSpectralVal x.fst) (maxAbsSpectralVal x.snd) := by
  obtain ⟨F₁, α₁, h₁⟩ := exists_jordanFrame_spectral_decomp_rank x.fst
  obtain ⟨F₂, α₂, h₂⟩ := exists_jordanFrame_spectral_decomp_rank x.snd
  have hx := prod_spectral_decomp_eq F₁ F₂ α₁ α₂ x h₁ h₂
  rw [maxAbsSpectralVal_eq_fold_of_jordanFrame (F₁.prod F₂)
    (Fin.addCases (motive := fun _ ↦ ℝ) α₁ α₂) hx,
    maxAbsSpectralVal_eq_fold_of_jordanFrame F₁ α₁ h₁,
    maxAbsSpectralVal_eq_fold_of_jordanFrame F₂ α₂ h₂]
  refine le_antisymm ?_ ?_
  · rw [Finset.fold_max_le]
    refine ⟨le_trans ((Finset.le_fold_max _).mpr (Or.inl le_rfl)) (le_max_left _ _),
      fun k _ ↦ Fin.addCases (motive := fun k ↦
        |Fin.addCases (motive := fun _ ↦ ℝ) α₁ α₂ k| ≤ _) ?_ ?_ k⟩
    · intro i; rw [Fin.addCases_left]
      exact le_trans ((Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩))
        (le_max_left _ _)
    · intro j; rw [Fin.addCases_right]
      exact le_trans ((Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩))
        (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [Finset.fold_max_le]
      refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun i _ ↦ ?_⟩
      have hli : |α₁ i| = |Fin.addCases (motive := fun _ ↦ ℝ) α₁ α₂ (Fin.castAdd _ i)| := by
        rw [Fin.addCases_left]
      rw [hli]
      exact (Finset.le_fold_max _).mpr
        (Or.inr ⟨Fin.castAdd (jordanRank J₂) i, Finset.mem_univ _, le_rfl⟩)
    · rw [Finset.fold_max_le]
      refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun j _ ↦ ?_⟩
      have hri : |α₂ j| = |Fin.addCases (motive := fun _ ↦ ℝ) α₁ α₂ (Fin.natAdd _ j)| := by
        rw [Fin.addCases_right]
      rw [hri]
      exact (Finset.le_fold_max _).mpr
        (Or.inr ⟨Fin.natAdd (jordanRank J₁) j, Finset.mem_univ _, le_rfl⟩)

/-- Cone square root on `ProdJordan J₁ J₂` acts coordinatewise on cone elements. -/
theorem jordanSqrt_mkProd_of_mem {x₁ : J₁} {x₂ : J₂}
    (hx₁ : x₁ ∈ symmetricCone J₁) (hx₂ : x₂ ∈ symmetricCone J₂) :
    jordanSqrt (mkProd x₁ x₂) = mkProd (jordanSqrt x₁) (jordanSqrt x₂) := by
  symm
  refine eq_jordanSqrt_of_mem_symmetricCone ?_ ?_
  · exact mem_symmetricCone_iff.mpr
      ⟨jordanSqrt_mem_symmetricCone x₁, jordanSqrt_mem_symmetricCone x₂⟩
  · exact ext_coords (by simpa using jordanSqrt_mul_self hx₁)
      (by simpa using jordanSqrt_mul_self hx₂)

/-- Cone square root on `ProdJordan J₁ J₂` for an element of `symmetricCone`. -/
theorem jordanSqrt_eq_of_mem {x : ProdJordan J₁ J₂}
    (hx : x ∈ symmetricCone (ProdJordan J₁ J₂)) :
    jordanSqrt x = mkProd (jordanSqrt x.fst) (jordanSqrt x.snd) := by
  obtain ⟨hx₁, hx₂⟩ := mem_symmetricCone_iff.mp hx
  conv_lhs => rw [← mkProd_fst_snd x]
  exact jordanSqrt_mkProd_of_mem hx₁ hx₂

/-- Cone inverse square root on `ProdJordan J₁ J₂` acts coordinatewise on interior elements. -/
theorem jordanInvSqrt_mkProd_of_mem_interior {x₁ : J₁} {x₂ : J₂}
    (hx₁ : x₁ ∈ interior (symmetricCone J₁ : Set J₁))
    (hx₂ : x₂ ∈ interior (symmetricCone J₂ : Set J₂)) :
    jordanInvSqrt (mkProd x₁ x₂) = mkProd (jordanInvSqrt x₁) (jordanInvSqrt x₂) := by
  have hx : mkProd x₁ x₂ ∈ interior (symmetricCone (ProdJordan J₁ J₂) : Set (ProdJordan J₁ J₂)) :=
    mem_interior_symmetricCone_iff.mpr ⟨hx₁, hx₂⟩
  have hsq := jordanSqrt_mkProd_of_mem (interior_subset hx₁) (interior_subset hx₂)
  have hinv₁ : IsJordanInverse ℝ (jordanSqrt x₁) (jordanInvSqrt x₁) := by
    rw [jordanInvSqrt_def, dite_eq_left hx₁]
    exact (isJordanInvertible_jordanSqrt_of_mem_interior hx₁).isJordanInverse_inv
  have hinv₂ : IsJordanInverse ℝ (jordanSqrt x₂) (jordanInvSqrt x₂) := by
    rw [jordanInvSqrt_def, dite_eq_left hx₂]
    exact (isJordanInvertible_jordanSqrt_of_mem_interior hx₂).isJordanInverse_inv
  have hinv : IsJordanInverse ℝ (jordanSqrt (mkProd x₁ x₂))
      (mkProd (jordanInvSqrt x₁) (jordanInvSqrt x₂)) := by
    rw [isJordanInverse_iff, hsq]
    rw [isJordanInverse_iff] at hinv₁ hinv₂
    exact ⟨ext_coords (by simpa using hinv₁.1) (by simpa using hinv₂.1),
      ext_coords (by simpa using hinv₁.2) (by simpa using hinv₂.2)⟩
  rw [jordanInvSqrt_def, dite_eq_left hx]
  exact (isJordanInvertible_jordanSqrt_of_mem_interior hx).inv_eq_of_isJordanInverse hinv

/-- Cone inverse square root on `ProdJordan J₁ J₂` for an interior element `x`. -/
theorem jordanInvSqrt_eq_of_mem_interior {x : ProdJordan J₁ J₂}
    (hx : x ∈ interior (symmetricCone (ProdJordan J₁ J₂) : Set (ProdJordan J₁ J₂))) :
    jordanInvSqrt x = mkProd (jordanInvSqrt x.fst) (jordanInvSqrt x.snd) := by
  obtain ⟨hx₁, hx₂⟩ := mem_interior_symmetricCone_iff.mp hx
  conv_lhs => rw [← mkProd_fst_snd x]
  exact jordanInvSqrt_mkProd_of_mem_interior hx₁ hx₂

end QuadraticAndCones

section CanonicalSpectral

variable {J₁ J₂ : Type*} [EuclideanJordanAlgebra J₁] [EuclideanJordanAlgebra J₂]
  [FiniteDimensional ℝ J₁] [FiniteDimensional ℝ J₂]
  [IsCanonicalTraceInner J₁] [IsCanonicalTraceInner J₂]

/-- Jordan determinant on `ProdJordan J₁ J₂` is multiplicative across factors. -/
theorem jordanDet_eq (x : ProdJordan J₁ J₂) :
    jordanDet x = jordanDet x.fst * jordanDet x.snd := by
  obtain ⟨F₁, α₁, h₁⟩ := exists_jordanFrame_spectral_decomp_rank x.fst
  obtain ⟨F₂, α₂, h₂⟩ := exists_jordanFrame_spectral_decomp_rank x.snd
  have hx := prod_spectral_decomp_eq F₁ F₂ α₁ α₂ x h₁ h₂
  rw [h₁, h₂, jordanDet_eq_prod_of_jordanFrame F₁ α₁ rfl,
    jordanDet_eq_prod_of_jordanFrame F₂ α₂ rfl]
  conv_lhs => rw [hx]
  rw [jordanDet_eq_prod_of_jordanFrame (F₁.prod F₂) _ rfl, Fin.prod_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

/-- Minimum eigenvalue of `x : ProdJordan J₁ J₂` equals `min (minEigval x.fst) (minEigval x.snd)`
when both factors are nontrivial. -/
theorem minEigval_eq [Nontrivial J₁] [Nontrivial J₂] (x : ProdJordan J₁ J₂) :
    minEigval x = min (minEigval x.fst) (minEigval x.snd) := by
  obtain ⟨F₁, α₁, h₁⟩ := exists_jordanFrame_spectral_decomp_rank x.fst
  obtain ⟨F₂, α₂, h₂⟩ := exists_jordanFrame_spectral_decomp_rank x.snd
  have hx := prod_spectral_decomp_eq F₁ F₂ α₁ α₂ x h₁ h₂
  have hr₁ : 0 < jordanRank J₁ := jordanRank_pos (J := J₁)
  have hr₂ : 0 < jordanRank J₂ := jordanRank_pos (J := J₂)
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · obtain ⟨i, hi⟩ := exists_eq_minEigval_of_jordanFrame hr₁ F₁ α₁ h₁
      simpa [hi, Fin.addCases_left] using
        minEigval_le_of_jordanFrame (F₁.prod F₂) (Fin.addCases α₁ α₂) hx (Fin.castAdd _ i)
    · obtain ⟨j, hj⟩ := exists_eq_minEigval_of_jordanFrame hr₂ F₂ α₂ h₂
      simpa [hj, Fin.addCases_right] using
        minEigval_le_of_jordanFrame (F₁.prod F₂) (Fin.addCases α₁ α₂) hx (Fin.natAdd _ j)
  · obtain ⟨k, hk⟩ := exists_eq_minEigval_of_jordanFrame (Nat.add_pos_left hr₁ _)
      (F₁.prod F₂) (Fin.addCases α₁ α₂) hx
    rw [← hk]
    refine Fin.addCases (motive := fun k ↦ min (minEigval x.fst) (minEigval x.snd) ≤
        Fin.addCases α₁ α₂ k) ?_ ?_ k
    · intro i; rw [Fin.addCases_left]
      exact (min_le_left _ _).trans (minEigval_le_of_jordanFrame F₁ α₁ h₁ i)
    · intro j; rw [Fin.addCases_right]
      exact (min_le_right _ _).trans (minEigval_le_of_jordanFrame F₂ α₂ h₂ j)

/-- Maximum eigenvalue of `x : ProdJordan J₁ J₂` equals `max (maxEigval x.fst) (maxEigval x.snd)`
when both factors are nontrivial. -/
theorem maxEigval_eq [Nontrivial J₁] [Nontrivial J₂] (x : ProdJordan J₁ J₂) :
    maxEigval x = max (maxEigval x.fst) (maxEigval x.snd) := by
  obtain ⟨F₁, α₁, h₁⟩ := exists_jordanFrame_spectral_decomp_rank x.fst
  obtain ⟨F₂, α₂, h₂⟩ := exists_jordanFrame_spectral_decomp_rank x.snd
  have hx := prod_spectral_decomp_eq F₁ F₂ α₁ α₂ x h₁ h₂
  have hr₁ : 0 < jordanRank J₁ := jordanRank_pos (J := J₁)
  have hr₂ : 0 < jordanRank J₂ := jordanRank_pos (J := J₂)
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := exists_eq_maxEigval_of_jordanFrame (Nat.add_pos_left hr₁ _)
      (F₁.prod F₂) (Fin.addCases α₁ α₂) hx
    rw [← hk]
    refine Fin.addCases (motive := fun k ↦ Fin.addCases α₁ α₂ k ≤
        max (maxEigval x.fst) (maxEigval x.snd)) ?_ ?_ k
    · intro i; rw [Fin.addCases_left]
      exact (le_maxEigval_of_jordanFrame F₁ α₁ h₁ i).trans (le_max_left _ _)
    · intro j; rw [Fin.addCases_right]
      exact (le_maxEigval_of_jordanFrame F₂ α₂ h₂ j).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · obtain ⟨i, hi⟩ := exists_eq_maxEigval_of_jordanFrame hr₁ F₁ α₁ h₁
      simpa [hi, Fin.addCases_left] using
        le_maxEigval_of_jordanFrame (F₁.prod F₂) (Fin.addCases α₁ α₂) hx (Fin.castAdd _ i)
    · obtain ⟨j, hj⟩ := exists_eq_maxEigval_of_jordanFrame hr₂ F₂ α₂ h₂
      simpa [hj, Fin.addCases_right] using
        le_maxEigval_of_jordanFrame (F₁.prod F₂) (Fin.addCases α₁ α₂) hx (Fin.natAdd _ j)

end CanonicalSpectral

end ProdJordan

end CommJordan
