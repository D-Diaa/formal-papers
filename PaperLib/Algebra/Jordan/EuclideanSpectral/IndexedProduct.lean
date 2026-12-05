module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.QuadraticCone

import Mathlib.Tactic.Positivity

/-!
# Finite Indexed Products of Euclidean Jordan Algebras and Block-Diagonal Matrices

This module constructs finite indexed Cartesian products (`CommJordan.PiJordan`) of Euclidean
Jordan algebras over `ℝ` with the $L^2$ inner product, establishes their spectral, trace,
determinant, quadratic-representation, square-root, and symmetric-cone product laws, and specializes
to block-diagonal symmetric matrices (`CommJordan.SymmBlockProduct`) together with the Jordan rank
of `CommJordan.SymmMatrix`.

## Main declarations

- **Finite indexed product (`CommJordan.PiJordan`)**: `PiJordan`, `coord`, `mkPi`, `single`,
  `single_def`, `coord_single_self`, `coord_single_of_ne`, `coord_single`,
  `instEuclideanJordanAlgebra`, `toLpLinearIsometryEquiv`, `instFiniteDimensional`,
  `instNontrivial`, `isPrimitiveIdempotent_iff`, `instIsCanonicalTraceInner`,
  `JordanFrame.piEquiv`, `JordanFrame.piEquiv_def`, `JordanFrame.pi`, `JordanFrame.pi_def`,
  `JordanFrame.pi_idem_apply`, `JordanFrame.pi_idem_symm`, `jordanRank_eq_sum`,
  `jordanTrace_eq_sum`, `quadOp_coord`, `mem_symmetricCone_iff`,
  `mem_interior_symmetricCone_iff`, `coneIso`, `maxAbsSpectralVal_eq_fold`,
  `jordanSqrt_coord_of_mem`, `jordanInvSqrt_coord_of_mem_interior`, `jordanDet_eq_prod`,
  `minEigval_eq_inf'`, `maxEigval_eq_sup'`.
- **Symmetric-matrix block specialization**: `SymmMatrix.jordanRank_eq`, `SymmBlockProduct`,
  `SymmBlockProduct.mem_symmetricCone_iff`, `SymmBlockProduct.mem_interior_symmetricCone_iff`,
  `jordanRank_symmBlockProduct`.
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

/-! ### 1. Finite indexed Cartesian product `PiJordan` -/

/-- The finite indexed Cartesian product `PiJordan ι J` of Euclidean Jordan algebras `J i`,
wrapping `PiLp 2 J` with coordinatewise Jordan multiplication and the $L^2$ inner product. -/
@[ext]
structure PiJordan (ι : Type*) (J : ι → Type*) where
  /-- Underlying element in `PiLp 2 J`. -/
  toLp : PiLp 2 J

namespace PiJordan

section Coordinates

variable {ι : Type*} {J : ι → Type*}

/-- Coordinate evaluation of an element of `PiJordan ι J`. -/
@[expose] def coord (x : PiJordan ι J) (i : ι) : J i := x.toLp.ofLp i

/-- Construct an element of `PiJordan ι J` from a dependent family of coordinates. -/
@[expose] def mkPi (f : ∀ i, J i) : PiJordan ι J := ⟨WithLp.toLp 2 f⟩

/-- Definitional unfolding of `PiJordan.coord`. -/
theorem coord_def (x : PiJordan ι J) (i : ι) : x.coord i = x.toLp.ofLp i := rfl

/-- Definitional unfolding of `PiJordan.mkPi`. -/
theorem mkPi_def (f : ∀ i, J i) : mkPi f = ⟨WithLp.toLp 2 f⟩ := rfl

/-- Coordinate evaluation of `mkPi f`. -/
@[simp, grind =] theorem coord_mkPi (f : ∀ i, J i) (i : ι) : (mkPi f).coord i = f i := rfl

/-- Reconstructing `x : PiJordan ι J` from its coordinates. -/
@[simp, grind =] theorem mkPi_coord (x : PiJordan ι J) : mkPi x.coord = x := rfl

/-- Underlying `PiLp` representation of `mkPi f`. -/
@[simp] theorem toLp_mkPi (f : ∀ i, J i) : (mkPi f).toLp = WithLp.toLp 2 f := rfl

/-- Coordinatewise extensionality for `PiJordan ι J`. -/
theorem ext_coords {x y : PiJordan ι J} (h : ∀ i, x.coord i = y.coord i) : x = y :=
  PiJordan.ext ((WithLp.equiv 2 (∀ i, J i)).injective (funext h))

end Coordinates

section AlgebraicInstances

variable {ι : Type*} {J : ι → Type*} [∀ i, EuclideanJordanAlgebra (J i)]

/-- Zero element of `PiJordan ι J`. -/
instance instZero : Zero (PiJordan ι J) := ⟨⟨0⟩⟩

/-- Multiplicative identity `(1)_{i ∈ ι}` of `PiJordan ι J`. -/
instance instOne : One (PiJordan ι J) := ⟨mkPi fun _ ↦ 1⟩

/-- Coordinatewise addition on `PiJordan ι J`. -/
instance instAdd : Add (PiJordan ι J) := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩

/-- Coordinatewise negation on `PiJordan ι J`. -/
instance instNeg : Neg (PiJordan ι J) := ⟨fun x ↦ ⟨-x.toLp⟩⟩

/-- Coordinatewise subtraction on `PiJordan ι J`. -/
instance instSub : Sub (PiJordan ι J) := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩

/-- Coordinatewise Jordan multiplication on `PiJordan ι J`. -/
instance instMul : Mul (PiJordan ι J) := ⟨fun x y ↦ mkPi fun i ↦ x.coord i * y.coord i⟩

/-- Natural scalar multiplication on `PiJordan ι J`. -/
instance instSMulNat : SMul ℕ (PiJordan ι J) := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩

/-- Integer scalar multiplication on `PiJordan ι J`. -/
instance instSMulInt : SMul ℤ (PiJordan ι J) := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩

/-- Real scalar multiplication on `PiJordan ι J`. -/
instance instSMulReal : SMul ℝ (PiJordan ι J) := ⟨fun a x ↦ ⟨a • x.toLp⟩⟩

/-- Natural cast into `PiJordan ι J`. -/
instance instNatCast : NatCast (PiJordan ι J) := ⟨fun n ↦ mkPi fun i ↦ (n : J i)⟩

/-- Integer cast into `PiJordan ι J`. -/
instance instIntCast : IntCast (PiJordan ι J) := ⟨fun n ↦ mkPi fun i ↦ (n : J i)⟩

@[simp] theorem zero_toLp : (0 : PiJordan ι J).toLp = 0 := rfl

@[simp] theorem add_toLp (x y : PiJordan ι J) : (x + y).toLp = x.toLp + y.toLp := rfl

@[simp] theorem neg_toLp (x : PiJordan ι J) : (-x).toLp = -x.toLp := rfl

@[simp] theorem sub_toLp (x y : PiJordan ι J) : (x - y).toLp = x.toLp - y.toLp := rfl

@[simp] theorem smul_toLp (a : ℝ) (x : PiJordan ι J) : (a • x).toLp = a • x.toLp := rfl

@[simp, grind =] theorem zero_coord (i : ι) : (0 : PiJordan ι J).coord i = 0 := rfl

@[simp, grind =] theorem one_coord (i : ι) : (1 : PiJordan ι J).coord i = 1 := rfl

@[simp, grind =]
theorem add_coord (x y : PiJordan ι J) (i : ι) : (x + y).coord i = x.coord i + y.coord i := rfl

@[simp, grind =]
theorem neg_coord (x : PiJordan ι J) (i : ι) : (-x).coord i = -x.coord i := rfl

@[simp, grind =]
theorem sub_coord (x y : PiJordan ι J) (i : ι) : (x - y).coord i = x.coord i - y.coord i := rfl

@[simp, grind =]
theorem mul_coord (x y : PiJordan ι J) (i : ι) : (x * y).coord i = x.coord i * y.coord i := rfl

@[simp, grind =]
theorem nsmul_coord (n : ℕ) (x : PiJordan ι J) (i : ι) : (n • x).coord i = n • x.coord i := rfl

@[simp, grind =]
theorem zsmul_coord (n : ℤ) (x : PiJordan ι J) (i : ι) : (n • x).coord i = n • x.coord i := rfl

@[simp, grind =]
theorem smul_coord (a : ℝ) (x : PiJordan ι J) (i : ι) : (a • x).coord i = a • x.coord i := rfl

@[simp, grind =]
theorem natCast_coord (n : ℕ) (i : ι) : ((n : PiJordan ι J)).coord i = (n : J i) := rfl

@[simp, grind =]
theorem intCast_coord (n : ℤ) (i : ι) : ((n : PiJordan ι J)).coord i = (n : J i) := rfl

/-- Embedding of `x : J i` into the `i`-th coordinate of `PiJordan ι J` (with `0` elsewhere),
defined without requiring `[DecidableEq ι]`. -/
noncomputable def single (i : ι) (x : J i) : PiJordan ι J :=
  mkPi fun j ↦ @dite (J j) (j = i) (Classical.propDecidable (j = i)) (fun h ↦ h ▸ x) (fun _ ↦ 0)

/-- Definitional unfolding of `PiJordan.single`. -/
theorem single_def (i : ι) (x : J i) :
    single (J := J) i x = mkPi fun j ↦
      @dite (J j) (j = i) (Classical.propDecidable (j = i)) (fun h ↦ h ▸ x) (fun _ ↦ 0) := by
  rfl

/-- The `i`-th coordinate of `single i x` equals `x`. -/
@[simp, grind =]
theorem coord_single_self (i : ι) (x : J i) : (single i x).coord i = x := by
  classical
  simp [single]

/-- Every coordinate `j ≠ i` of `single i x` vanishes. -/
@[simp, grind =]
theorem coord_single_of_ne {i j : ι} (h : j ≠ i) (x : J i) : (single i x).coord j = 0 := by
  classical
  simp [single, h]

/-- Coordinate formula for `single i x` when `[DecidableEq ι]` is available. -/
theorem coord_single [DecidableEq ι] (i j : ι) (x : J i) :
    (single i x).coord j = if h : j = i then h ▸ x else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [coord_single_of_ne h, h]

/-- `single i 0 = 0`. -/
@[simp] theorem single_zero (i : ι) : single (J := J) i 0 = 0 := ext_coords fun j ↦ by
  rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- Additivity of `single i`. -/
theorem single_add (i : ι) (x y : J i) : single i (x + y) = single i x + single i y :=
  ext_coords fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- Real scalar compatibility of `single i`. -/
theorem single_smul (i : ι) (a : ℝ) (x : J i) : single i (a • x) = a • single i x :=
  ext_coords fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- Jordan product of two single-coordinate elements in the same block. -/
@[simp] theorem single_mul_single_self (i : ι) (x y : J i) :
    single i x * single i y = single i (x * y) :=
  ext_coords fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- Distinct single-coordinate elements are Jordan-orthogonal. -/
theorem single_mul_single_of_ne {i j : ι} (h : i ≠ j) (x : J i) (y : J j) :
    single i x * single j y = 0 := ext_coords fun k ↦ by
  rcases eq_or_ne k i with rfl | hki <;> simp [*]

end AlgebraicInstances

section NormedAndEuclideanInstances

variable {ι : Type*} {J : ι → Type*} [Fintype ι] [∀ i, EuclideanJordanAlgebra (J i)]

/-- Standard $L^2$ distance on `PiJordan ι J`. -/
noncomputable instance instDist : Dist (PiJordan ι J) := ⟨fun x y ↦ dist x.toLp y.toLp⟩

/-- Standard $L^2$ norm on `PiJordan ι J`. -/
noncomputable instance instNorm : Norm (PiJordan ι J) := ⟨fun x ↦ ‖x.toLp‖⟩

/-- Standard $L^2$ inner product on `PiJordan ι J`. -/
noncomputable instance instInner : Inner ℝ (PiJordan ι J) := ⟨fun x y ↦ ⟪x.toLp, y.toLp⟫_ℝ⟩

/-- `PiJordan ι J` is a Euclidean Jordan algebra over `ℝ`. -/
noncomputable instance instEuclideanJordanAlgebra : EuclideanJordanAlgebra (PiJordan ι J) where
  nsmul := (· • ·)
  zsmul := (· • ·)
  add_assoc x y z := PiJordan.ext (add_assoc x.toLp y.toLp z.toLp)
  zero_add x := PiJordan.ext (zero_add x.toLp)
  add_zero x := PiJordan.ext (add_zero x.toLp)
  nsmul_zero x := PiJordan.ext (zero_nsmul x.toLp)
  nsmul_succ n x := PiJordan.ext (succ_nsmul x.toLp n)
  zsmul_zero' x := PiJordan.ext (zero_zsmul x.toLp)
  zsmul_succ' n x := PiJordan.ext (SubNegMonoid.zsmul_succ' n x.toLp)
  zsmul_neg' n x := PiJordan.ext (SubNegMonoid.zsmul_neg' n x.toLp)
  neg_add_cancel x := PiJordan.ext (neg_add_cancel x.toLp)
  sub_eq_add_neg x y := PiJordan.ext (sub_eq_add_neg x.toLp y.toLp)
  add_comm x y := PiJordan.ext (add_comm x.toLp y.toLp)
  left_distrib x y z := ext_coords fun i ↦ mul_add (x.coord i) (y.coord i) (z.coord i)
  right_distrib x y z := ext_coords fun i ↦ add_mul (x.coord i) (y.coord i) (z.coord i)
  zero_mul x := ext_coords fun i ↦ zero_mul (x.coord i)
  mul_zero x := ext_coords fun i ↦ mul_zero (x.coord i)
  one_mul x := ext_coords fun i ↦ one_mul (x.coord i)
  mul_one x := ext_coords fun i ↦ mul_one (x.coord i)
  mul_comm x y := ext_coords fun i ↦ mul_comm (x.coord i) (y.coord i)
  natCast_zero := ext_coords fun _ ↦ Nat.cast_zero
  natCast_succ n := ext_coords fun _ ↦ Nat.cast_succ n
  intCast_ofNat n := ext_coords fun _ ↦ Int.cast_natCast n
  intCast_negSucc n := ext_coords fun _ ↦ Int.cast_negSucc n
  dist_self x := dist_self x.toLp
  dist_comm x y := dist_comm x.toLp y.toLp
  dist_triangle x y z := dist_triangle x.toLp y.toLp z.toLp
  eq_of_dist_eq_zero h := PiJordan.ext (eq_of_dist_eq_zero h)
  dist_eq x y := NormedAddCommGroup.dist_eq x.toLp y.toLp
  one_smul x := PiJordan.ext (_root_.one_smul ℝ x.toLp)
  mul_smul a b x := PiJordan.ext (mul_smul a b x.toLp)
  smul_zero a := PiJordan.ext (_root_.smul_zero a)
  smul_add a x y := PiJordan.ext (_root_.smul_add a x.toLp y.toLp)
  add_smul a b x := PiJordan.ext (_root_.add_smul a b x.toLp)
  zero_smul x := PiJordan.ext (_root_.zero_smul ℝ x.toLp)
  norm_smul_le a x := norm_smul_le a x.toLp
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.toLp
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.toLp y.toLp
  add_left x y z := InnerProductSpace.add_left x.toLp y.toLp z.toLp
  smul_left x y a := InnerProductSpace.smul_left x.toLp y.toLp a
  smul_comm a x y := ext_coords fun i ↦ smul_comm a (x.coord i) (y.coord i)
  smul_assoc a x y := ext_coords fun i ↦ smul_assoc a (x.coord i) (y.coord i)
  lmul_comm_rmul_rmul x y :=
    ext_coords fun i ↦ IsCommJordan.lmul_comm_rmul_rmul (x.coord i) (y.coord i)
  inner_mul_left x y z := by
    change ⟪(x * y).toLp, z.toLp⟫_ℝ = ⟪x.toLp, (y * z).toLp⟫_ℝ
    simp only [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      EuclideanJordanAlgebra.inner_mul_left (x.coord i) (y.coord i) (z.coord i)

/-- Coordinate of a finite sum in `PiJordan ι J`. -/
@[simp]
theorem sum_coord {κ : Type*} (s : Finset κ) (f : κ → PiJordan ι J) (i : ι) :
    (∑ k ∈ s, f k).coord i = ∑ k ∈ s, (f k).coord i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_coord, ih]

/-- Inner product formula on `PiJordan ι J`. -/
@[simp, grind =]
theorem inner_eq (x y : PiJordan ι J) : ⟪x, y⟫_ℝ = ∑ i, ⟪x.coord i, y.coord i⟫_ℝ := by
  change ⟪x.toLp, y.toLp⟫_ℝ = _; rw [PiLp.inner_apply]; rfl

/-- Squared norm formula on `PiJordan ι J`. -/
@[simp, grind =]
theorem norm_sq_eq (x : PiJordan ι J) : ‖x‖ ^ 2 = ∑ i, ‖x.coord i‖ ^ 2 := by
  change ‖x.toLp‖ ^ 2 = _; rw [PiLp.norm_sq_eq_of_L2]; rfl

/-- Canonical linear isometry equivalence `PiJordan ι J ≃ₗᵢ[ℝ] PiLp 2 J`. -/
def toLpLinearIsometryEquiv : PiJordan ι J ≃ₗᵢ[ℝ] PiLp 2 J where
  toFun := PiJordan.toLp
  invFun := PiJordan.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Evaluation of `PiJordan.toLpLinearIsometryEquiv`. -/
@[simp, grind =] theorem toLpLinearIsometryEquiv_apply (x : PiJordan ι J) :
    toLpLinearIsometryEquiv x = x.toLp := (rfl)

/-- Inverse evaluation of `PiJordan.toLpLinearIsometryEquiv`. -/
@[simp, grind =] theorem toLpLinearIsometryEquiv_symm_apply (x : PiLp 2 J) :
    (toLpLinearIsometryEquiv (ι := ι) (J := J)).symm x = ⟨x⟩ := (rfl)

/-- `PiJordan ι J` is finite-dimensional whenever each factor `J i` is. -/
instance instFiniteDimensional [∀ i, FiniteDimensional ℝ (J i)] :
    FiniteDimensional ℝ (PiJordan ι J) :=
  (toLpLinearIsometryEquiv (ι := ι) (J := J)).symm.toLinearEquiv.finiteDimensional

/-- Coordinate evaluation of `quadOp ℝ v x` on `PiJordan ι J`. -/
@[grind =]
theorem quadOp_coord (v x : PiJordan ι J) (i : ι) :
    (quadOp ℝ v x).coord i = quadOp ℝ (v.coord i) (x.coord i) := by
  rw [quadOp_apply, quadOp_apply, sub_coord, smul_coord, mul_coord, mul_coord, mul_coord, mul_coord]

/-- McCrimmon's quadratic operator on `PiJordan ι J` acts coordinatewise. -/
theorem quadOp_eq (v x : PiJordan ι J) :
    quadOp ℝ v x = mkPi fun i ↦ quadOp ℝ (v.coord i) (x.coord i) :=
  ext_coords fun i ↦ quadOp_coord v x i

/-- Decomposition of `mkPi f` as a finite sum of single-coordinate elements. -/
theorem sum_single (f : ∀ i, J i) : ∑ i : ι, single i (f i) = mkPi f := by
  classical
  refine ext_coords fun k ↦ ?_
  rw [sum_coord, Finset.sum_eq_single k (fun i _ hik ↦ coord_single_of_ne (Ne.symm hik) (f i))
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  simp

end NormedAndEuclideanInstances

/-- `PiJordan ι J` is nontrivial when `ι` is nonempty and every factor `J i` is nontrivial. -/
instance instNontrivial {ι : Type*} {J : ι → Type*} [Nonempty ι] [∀ i, Nontrivial (J i)] :
    Nontrivial (PiJordan ι J) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨a, b, hab⟩ := exists_pair_ne (J i₀)
  classical
  refine ⟨⟨mkPi fun j ↦ if h : j = i₀ then h ▸ a else Classical.arbitrary (J j),
    mkPi fun j ↦ if h : j = i₀ then h ▸ b else Classical.arbitrary (J j), fun heq ↦ hab ?_⟩⟩
  simpa using congrArg (fun x : PiJordan ι J ↦ x.coord i₀) heq

section IdempotentsAndCanonicalInner

variable {ι : Type*} {J : ι → Type*} [Fintype ι] [∀ i, EuclideanJordanAlgebra (J i)]

/-- Primitive idempotents of `PiJordan ι J` are precisely elements supported on a single index
`i : ι` where `c.coord i` is a primitive idempotent of `J i`. -/
theorem isPrimitiveIdempotent_iff {c : PiJordan ι J} :
    IsPrimitiveIdempotent c ↔
      ∃ i : ι, IsPrimitiveIdempotent (c.coord i) ∧ ∀ j : ι, j ≠ i → c.coord j = 0 := by
  classical
  constructor
  · intro hc
    have hex : ∃ i₀ : ι, c.coord i₀ ≠ 0 := by
      by_contra! hall; exact hc.2.1 (ext_coords hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let a : PiJordan ι J := single i₀ (c.coord i₀)
    let b : PiJordan ι J := c - single i₀ (c.coord i₀)
    have hci : c.coord i₀ * c.coord i₀ = c.coord i₀ := by
      simpa using congrArg (fun z : PiJordan ι J ↦ z.coord i₀) hc.1.eq
    have ha_idem : IsIdempotentElem a := by simp [a, IsIdempotentElem, hci]
    have hb_idem : IsIdempotentElem b := ext_coords fun j ↦ by
      have hcj : c.coord j * c.coord j = c.coord j := by
        simpa using congrArg (fun z : PiJordan ι J ↦ z.coord j) hc.1.eq
      rcases eq_or_ne j i₀ with rfl | hj
      · simp [b]
      · simp [b, hj, hcj]
    have hab : a * b = 0 := ext_coords fun j ↦ by
      rcases eq_or_ne j i₀ with rfl | hj
      · simp [a, b]
      · simp [a, hj]
    have hb0 : b = 0 := (hc.2.2 a b ha_idem hb_idem hab (add_sub_cancel _ _)).resolve_left
      fun h0 ↦ hi₀ (by simpa [a] using congrArg (fun z : PiJordan ι J ↦ z.coord i₀) h0)
    have hzero : ∀ j : ι, j ≠ i₀ → c.coord j = 0 := fun j hj ↦ by
      simpa [b, hj] using congrArg (fun z : PiJordan ι J ↦ z.coord j) hb0
    have hc_eq : c = single i₀ (c.coord i₀) :=
      ext_coords fun j ↦ by rcases eq_or_ne j i₀ with rfl | hj <;> simp [*]
    refine ⟨i₀, ⟨hci, hi₀, fun u v hu hv huv hsum ↦ ?_⟩, hzero⟩
    rcases hc.2.2 (single i₀ u) (single i₀ v)
        (by rw [IsIdempotentElem, single_mul_single_self, hu.eq])
        (by rw [IsIdempotentElem, single_mul_single_self, hv.eq])
        (by rw [single_mul_single_self, huv, single_zero])
        (by rw [← single_add, hsum, ← hc_eq]) with hu0 | hv0
    · exact Or.inl (by simpa using congrArg (fun z : PiJordan ι J ↦ z.coord i₀) hu0)
    · exact Or.inr (by simpa using congrArg (fun z : PiJordan ι J ↦ z.coord i₀) hv0)
  · rintro ⟨i, hi, hzero⟩
    refine ⟨ext_coords fun j ↦ ?_,
      fun h0 ↦ hi.2.1 (by simpa using congrArg (fun z ↦ z.coord i) h0),
      fun a b ha hb hab hadd ↦ ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using hi.1.eq
      · simp [hzero j hj]
    · have hother : ∀ j : ι, j ≠ i → a.coord j = 0 ∧ b.coord j = 0 := fun j hj ↦
        @eq_zero_and_eq_zero_of_isIdempotentElem_add_eq_zero (J j) _
          EuclideanJordanAlgebra.isFormallyReal _ _
          (congrArg (fun z : PiJordan ι J ↦ z.coord j) ha.eq)
          (congrArg (fun z : PiJordan ι J ↦ z.coord j) hb.eq)
          (by simpa [hzero j hj] using congrArg (fun z : PiJordan ι J ↦ z.coord j) hadd)
      rcases hi.2.2 (a.coord i) (b.coord i)
          (congrArg (fun z : PiJordan ι J ↦ z.coord i) ha.eq)
          (congrArg (fun z : PiJordan ι J ↦ z.coord i) hb.eq)
          (congrArg (fun z : PiJordan ι J ↦ z.coord i) hab)
          (congrArg (fun z : PiJordan ι J ↦ z.coord i) hadd) with ha0 | hb0
      · exact Or.inl (ext_coords fun j ↦ by
          rcases eq_or_ne j i with rfl | hj; exacts [ha0, (hother j hj).1])
      · exact Or.inr (ext_coords fun j ↦ by
          rcases eq_or_ne j i with rfl | hj; exacts [hb0, (hother j hj).2])

/-- If every factor `J i` carries its canonical trace inner product, so does `PiJordan ι J`. -/
instance instIsCanonicalTraceInner [∀ i, FiniteDimensional ℝ (J i)]
    [∀ i, IsCanonicalTraceInner (J i)] : IsCanonicalTraceInner (PiJordan ι J) := by
  classical
  rw [isCanonicalTraceInner_iff_norm_primitive]
  intro c hc
  obtain ⟨i, hi, hzero⟩ := isPrimitiveIdempotent_iff.mp hc
  have hsq : ‖c‖ ^ 2 = 1 := by
    rw [norm_sq_eq, Finset.sum_eq_single i]
    · rw [norm_eq_one_of_isPrimitiveIdempotent hi, one_pow]
    · intro j _ hji; rw [hzero j hji, norm_zero, zero_pow two_ne_zero]
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg c])

end IdempotentsAndCanonicalInner

end PiJordan

section PiFrameAndRank

variable {ι : Type*} {J : ι → Type*} [Fintype ι] [∀ i, EuclideanJordanAlgebra (J i)]

/-- Canonical index equivalence `Fin (∑ i, r i) ≃ Σ i, Fin (r i)` used by
`JordanFrame.pi`. -/
noncomputable def JordanFrame.piEquiv (r : ι → ℕ) : Fin (∑ i, r i) ≃ Σ i, Fin (r i) :=
  (finCongr (by simp [Fintype.card_sigma])).trans (Fintype.equivFin (Σ i, Fin (r i))).symm

/-- Definitional unfolding of `JordanFrame.piEquiv`. -/
theorem JordanFrame.piEquiv_def (r : ι → ℕ) :
    JordanFrame.piEquiv r =
      (finCongr (by simp [Fintype.card_sigma])).trans
        (Fintype.equivFin (Σ i, Fin (r i))).symm := by
  rfl

private noncomputable def sigmaEigvals (r : ι → ℕ)
    (α : ∀ i, Fin (r i) → ℝ) : Fin (∑ i, r i) → ℝ :=
  fun k ↦ α (JordanFrame.piEquiv r k).1 (JordanFrame.piEquiv r k).2

private lemma sigmaEigvals_symm (r : ι → ℕ)
    (α : ∀ i, Fin (r i) → ℝ) (i : ι) (a : Fin (r i)) :
    sigmaEigvals r α ((JordanFrame.piEquiv r).symm ⟨i, a⟩) = α i a := by
  dsimp only [sigmaEigvals]
  rw [(JordanFrame.piEquiv r).apply_symm_apply ⟨i, a⟩]

/-- Construct a Jordan frame of length `∑ i, r i` in `PiJordan ι J` from a family of Jordan
frames `F i` in `J i`. -/
noncomputable def JordanFrame.pi {r : ι → ℕ} (F : ∀ i, JordanFrame (J i) (r i)) :
    JordanFrame (PiJordan ι J) (∑ i, r i) where
  idem k :=
    PiJordan.single (JordanFrame.piEquiv r k).1
      ((F (JordanFrame.piEquiv r k).1).idem (JordanFrame.piEquiv r k).2)
  isPrimitive k := by
    refine PiJordan.isPrimitiveIdempotent_iff.mpr ⟨(JordanFrame.piEquiv r k).1, ?_, fun j hj ↦ ?_⟩
    · simpa using (F (JordanFrame.piEquiv r k).1).isPrimitive (JordanFrame.piEquiv r k).2
    · exact PiJordan.coord_single_of_ne hj _
  orthogonal k₁ k₂ hk := by
    dsimp only
    have hp : JordanFrame.piEquiv r k₁ ≠ JordanFrame.piEquiv r k₂ :=
      fun h ↦ hk ((JordanFrame.piEquiv r).injective h)
    generalize hp₁ : JordanFrame.piEquiv r k₁ = p₁
    generalize hp₂ : JordanFrame.piEquiv r k₂ = p₂
    rw [hp₁, hp₂] at hp
    rcases p₁ with ⟨i₁, a₁⟩
    rcases p₂ with ⟨i₂, a₂⟩
    rcases eq_or_ne i₁ i₂ with rfl | hne
    · have ha : a₁ ≠ a₂ := fun h ↦ hp (by subst h; rfl)
      rw [PiJordan.single_mul_single_self, (F i₁).orthogonal ha, PiJordan.single_zero]
    · exact PiJordan.single_mul_single_of_ne hne _ _
  sum_eq_one := by
    rw [Equiv.sum_comp (JordanFrame.piEquiv r)
        (fun p ↦ PiJordan.single p.1 ((F p.1).idem p.2)),
      Fintype.sum_sigma]
    have hterm : ∀ i : ι,
        (∑ a : Fin (r i), PiJordan.single (J := J) i ((F i).idem a)) =
          PiJordan.single (J := J) i (1 : J i) := fun i ↦ by
      refine PiJordan.ext_coords fun j ↦ ?_
      rw [PiJordan.sum_coord]
      rcases eq_or_ne j i with rfl | hj
      · simp [(F j).sum_eq_one]
      · simp [hj]
    simp_rw [hterm, PiJordan.sum_single]
    exact PiJordan.ext_coords fun i ↦ by simp

/-- Definitional unfolding of `(JordanFrame.pi F).idem`. -/
theorem JordanFrame.pi_def {r : ι → ℕ} (F : ∀ i, JordanFrame (J i) (r i)) :
    (JordanFrame.pi F).idem = fun k ↦
      PiJordan.single (JordanFrame.piEquiv r k).1
        ((F (JordanFrame.piEquiv r k).1).idem (JordanFrame.piEquiv r k).2) := by
  rfl

/-- Pointwise evaluation of `(JordanFrame.pi F).idem` at `k : Fin (∑ i, r i)`. -/
@[simp, grind =]
theorem JordanFrame.pi_idem_apply {r : ι → ℕ} (F : ∀ i, JordanFrame (J i) (r i))
    (k : Fin (∑ i, r i)) :
    (JordanFrame.pi F).idem k =
      PiJordan.single (JordanFrame.piEquiv r k).1
        ((F (JordanFrame.piEquiv r k).1).idem (JordanFrame.piEquiv r k).2) := by
  rfl

/-- Evaluation of `(JordanFrame.pi F).idem` at `(JordanFrame.piEquiv r).symm ⟨i, a⟩`. -/
theorem JordanFrame.pi_idem_symm {r : ι → ℕ} (F : ∀ i, JordanFrame (J i) (r i))
    (i : ι) (a : Fin (r i)) :
    (JordanFrame.pi F).idem ((JordanFrame.piEquiv r).symm ⟨i, a⟩) =
      PiJordan.single i ((F i).idem a) := by
  rw [JordanFrame.pi_idem_apply]
  have hp : JordanFrame.piEquiv r ((JordanFrame.piEquiv r).symm ⟨i, a⟩) = ⟨i, a⟩ :=
    (JordanFrame.piEquiv r).apply_symm_apply ⟨i, a⟩
  generalize JordanFrame.piEquiv r ((JordanFrame.piEquiv r).symm ⟨i, a⟩) = p at hp ⊢
  subst hp
  rfl

/-- The Jordan rank of `PiJordan ι J` equals `∑ i, jordanRank (J i)`. -/
@[simp]
theorem PiJordan.jordanRank_eq_sum [∀ i, FiniteDimensional ℝ (J i)] :
    jordanRank (PiJordan ι J) = ∑ i, jordanRank (J i) := by
  let F : ∀ i, JordanFrame (J i) (jordanRank (J i)) :=
    fun i ↦ (exists_jordanFrame_rank (J := J i)).some
  exact (jordanFrame_card_eq_rank (JordanFrame.pi F)).symm

end PiFrameAndRank

namespace PiJordan

section ConesAndSpectral

variable {ι : Type*} {J : ι → Type*} [Fintype ι] [∀ i, EuclideanJordanAlgebra (J i)]

private lemma pi_spectral_decomp_eq {r : ι → ℕ} (F : ∀ i, JordanFrame (J i) (r i))
    (α : ∀ i, Fin (r i) → ℝ) (x : PiJordan ι J)
    (hF : ∀ i, x.coord i = ∑ a, α i a • (F i).idem a) :
    x = ∑ k : Fin (∑ i, r i), sigmaEigvals r α k • (JordanFrame.pi F).idem k := by
  classical
  have hsigma :
      (∑ k : Fin (∑ i, r i), sigmaEigvals r α k • (JordanFrame.pi F).idem k) =
      ∑ p : Σ i, Fin (r i), α p.1 p.2 • single p.1 ((F p.1).idem p.2) := by
    refine Equiv.sum_comp (JordanFrame.piEquiv r)
      (fun p : Σ i, Fin (r i) ↦ α p.1 p.2 • single p.1 ((F p.1).idem p.2))
  rw [hsigma, Fintype.sum_sigma]
  refine ext_coords fun j ↦ ?_
  rw [sum_coord, Finset.sum_eq_single j]
  · rw [sum_coord, hF j]
    exact Finset.sum_congr rfl fun a _ ↦ by simp
  · intro i _ hij
    rw [sum_coord]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [smul_coord, coord_single_of_ne (Ne.symm hij) _, smul_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

variable [∀ i, FiniteDimensional ℝ (J i)]

/-- Membership in `symmetricCone (PiJordan ι J)` holds coordinatewise. -/
theorem mem_symmetricCone_iff {x : PiJordan ι J} :
    x ∈ symmetricCone (PiJordan ι J) ↔ ∀ i, x.coord i ∈ symmetricCone (J i) := by
  simp only [CommJordan.mem_symmetricCone_iff]
  constructor
  · rintro ⟨u, rfl⟩ i; exact ⟨u.coord i, rfl⟩
  · intro h; choose u hu using h; exact ⟨mkPi u, ext_coords fun i ↦ by simpa using hu i⟩

/-- Canonical trace on `PiJordan ι J` equals `∑ i, jordanTrace (J i) (x.coord i)`. -/
theorem jordanTrace_eq_sum (x : PiJordan ι J) :
    jordanTrace (PiJordan ι J) x = ∑ i, jordanTrace (J i) (x.coord i) := by
  choose F α hF using fun i ↦ exists_jordanFrame_spectral_decomp_rank (x.coord i)
  have hx := pi_spectral_decomp_eq F α x hF
  have hrhs : (∑ i, jordanTrace (J i) (x.coord i)) = ∑ i, ∑ a, α i a :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hF i, jordanTrace_sum_jordanFrame (F i) (α i)]
  rw [hrhs]
  conv_lhs => rw [hx]
  rw [jordanTrace_sum_jordanFrame (JordanFrame.pi F) (sigmaEigvals _ α)]
  dsimp only [sigmaEigvals]
  rw [Equiv.sum_comp (JordanFrame.piEquiv fun i ↦ jordanRank (J i))
    (fun p : Σ i, Fin (jordanRank (J i)) ↦ α p.1 p.2), Fintype.sum_sigma]

/-- Isometric cone equivalence between `ejaSymmetricProperCone (PiJordan ι J)` and
`ProperCone.piLp fun i ↦ ejaSymmetricProperCone (J i)`. -/
def coneIso :
    ProperCone.ConeIso (ejaSymmetricProperCone (PiJordan ι J))
      (ProperCone.piLp fun i ↦ ejaSymmetricProperCone (J i)) where
  toLinearIsometryEquiv := toLpLinearIsometryEquiv
  map_mem_iff' x := by
    rw [ProperCone.mem_piLp_iff, mem_ejaSymmetricProperCone_iff, mem_symmetricCone_iff,
      toLpLinearIsometryEquiv_apply]
    exact forall_congr' fun i ↦ mem_ejaSymmetricProperCone_iff

/-- Evaluation of `PiJordan.coneIso`. -/
@[simp, grind =] theorem coneIso_apply (x : PiJordan ι J) :
    (coneIso (ι := ι) (J := J)) x = x.toLp := (rfl)

/-- Inverse evaluation of `PiJordan.coneIso`. -/
@[simp, grind =] theorem coneIso_symm_apply (x : PiLp 2 J) :
    (coneIso (ι := ι) (J := J)).symm x = ⟨x⟩ := (rfl)

/-- Membership in the interior of `symmetricCone (PiJordan ι J)` holds coordinatewise. -/
theorem mem_interior_symmetricCone_iff {x : PiJordan ι J} :
    x ∈ interior (symmetricCone (PiJordan ι J) : Set (PiJordan ι J)) ↔
      ∀ i, x.coord i ∈ interior (symmetricCone (J i) : Set (J i)) := by
  rw [← ejaSymmetricProperCone_def (PiJordan ι J),
    (coneIso (ι := ι) (J := J)).map_mem_interior_iff.symm,
    ProperCone.mem_interior_piLp_iff, coneIso_apply]
  exact forall_congr' fun i ↦ by rw [ejaSymmetricProperCone_def]; rfl

/-- Spectral radius of `x : PiJordan ι J` equals
`Finset.fold max 0 (fun i ↦ maxAbsSpectralVal (x.coord i)) Finset.univ`. -/
theorem maxAbsSpectralVal_eq_fold (x : PiJordan ι J) :
    maxAbsSpectralVal x =
      Finset.fold max 0 (fun i ↦ maxAbsSpectralVal (x.coord i)) Finset.univ := by
  choose F α hF using fun i ↦ exists_jordanFrame_spectral_decomp_rank (x.coord i)
  have hx := pi_spectral_decomp_eq F α x hF
  rw [maxAbsSpectralVal_eq_fold_of_jordanFrame (JordanFrame.pi F) (sigmaEigvals _ α) hx]
  have hfactor : ∀ i : ι,
      maxAbsSpectralVal (x.coord i) = Finset.fold max 0 (fun a ↦ |α i a|) Finset.univ :=
    fun i ↦ maxAbsSpectralVal_eq_fold_of_jordanFrame (F i) (α i) (hF i)
  simp_rw [hfactor]
  refine le_antisymm ?_ ?_
  · rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun k _ ↦ ?_⟩
    let p := JordanFrame.piEquiv (fun i ↦ jordanRank (J i)) k
    have h1 : |α p.1 p.2| ≤ Finset.fold max 0 (fun a ↦ |α p.1 a|) Finset.univ :=
      (Finset.le_fold_max _).mpr (Or.inr ⟨p.2, Finset.mem_univ p.2, le_rfl⟩)
    have h2 : Finset.fold max 0 (fun a ↦ |α p.1 a|) Finset.univ ≤
        Finset.fold max 0 (fun i ↦ Finset.fold max 0 (fun a ↦ |α i a|) Finset.univ)
          Finset.univ :=
      (Finset.le_fold_max _).mpr (Or.inr ⟨p.1, Finset.mem_univ p.1, le_rfl⟩)
    exact h1.trans h2
  · rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun i _ ↦ ?_⟩
    rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun a _ ↦ ?_⟩
    rw [← sigmaEigvals_symm (fun i ↦ jordanRank (J i)) α i a]
    exact (Finset.le_fold_max _).mpr (Or.inr ⟨_, Finset.mem_univ _, le_rfl⟩)

/-- Cone square root on `PiJordan ι J` acts coordinatewise on cone elements. -/
theorem jordanSqrt_coord_of_mem {x : PiJordan ι J}
    (hx : x ∈ symmetricCone (PiJordan ι J)) (i : ι) :
    (jordanSqrt x).coord i = jordanSqrt (x.coord i) := by
  have hx_i := mem_symmetricCone_iff.mp hx
  have hu_eq : mkPi (fun j ↦ jordanSqrt (x.coord j)) = jordanSqrt x :=
    eq_jordanSqrt_of_mem_symmetricCone
      (mem_symmetricCone_iff.mpr fun j ↦ jordanSqrt_mem_symmetricCone (x.coord j))
      (ext_coords fun j ↦ by simpa using jordanSqrt_mul_self (hx_i j))
  rw [← hu_eq, coord_mkPi]

/-- Cone square root on `mkPi f` for coordinatewise cone elements. -/
theorem jordanSqrt_mkPi_of_mem {f : ∀ i, J i} (hf : ∀ i, f i ∈ symmetricCone (J i)) :
    jordanSqrt (mkPi f) = mkPi fun i ↦ jordanSqrt (f i) :=
  ext_coords fun i ↦ jordanSqrt_coord_of_mem (mem_symmetricCone_iff.mpr hf) i

/-- Cone inverse square root on `PiJordan ι J` acts coordinatewise on interior elements. -/
theorem jordanInvSqrt_coord_of_mem_interior {x : PiJordan ι J}
    (hx : x ∈ interior (symmetricCone (PiJordan ι J) : Set (PiJordan ι J))) (i : ι) :
    (jordanInvSqrt x).coord i = jordanInvSqrt (x.coord i) := by
  have hx_i := mem_interior_symmetricCone_iff.mp hx
  let y : PiJordan ι J := mkPi fun j ↦ jordanInvSqrt (x.coord j)
  have hinv_j : ∀ j, IsJordanInverse ℝ (jordanSqrt (x.coord j)) (jordanInvSqrt (x.coord j)) :=
    fun j ↦ by
      rw [jordanInvSqrt_def, dite_eq_left (hx_i j)]
      exact (isJordanInvertible_jordanSqrt_of_mem_interior (hx_i j)).isJordanInverse_inv
  have hinv : IsJordanInverse ℝ (jordanSqrt x) y := by
    rw [isJordanInverse_iff]
    refine ⟨ext_coords fun j ↦ ?_, ext_coords fun j ↦ ?_⟩
    · rw [quadOp_coord, jordanSqrt_coord_of_mem (interior_subset hx)]
      exact ((isJordanInverse_iff ℝ _ _).mp (hinv_j j)).1
    · rw [quadOp_coord, jordanSqrt_coord_of_mem (interior_subset hx)]
      simpa [y] using ((isJordanInverse_iff ℝ _ _).mp (hinv_j j)).2
  have hy_eq : jordanInvSqrt x = y := by
    rw [jordanInvSqrt_def, dite_eq_left hx]
    exact (isJordanInvertible_jordanSqrt_of_mem_interior hx).inv_eq_of_isJordanInverse hinv
  rw [hy_eq, coord_mkPi]

/-- Cone inverse square root on `mkPi f` for coordinatewise interior elements. -/
theorem jordanInvSqrt_mkPi_of_mem_interior {f : ∀ i, J i}
    (hf : ∀ i, f i ∈ interior (symmetricCone (J i) : Set (J i))) :
    jordanInvSqrt (mkPi f) = mkPi fun i ↦ jordanInvSqrt (f i) :=
  ext_coords fun i ↦ jordanInvSqrt_coord_of_mem_interior (mem_interior_symmetricCone_iff.mpr hf) i

end ConesAndSpectral

section CanonicalSpectral

variable {ι : Type*} {J : ι → Type*} [Fintype ι] [∀ i, EuclideanJordanAlgebra (J i)]
  [∀ i, FiniteDimensional ℝ (J i)] [∀ i, IsCanonicalTraceInner (J i)]

/-- Jordan determinant on `PiJordan ι J` equals the product of the coordinate determinants. -/
theorem jordanDet_eq_prod (x : PiJordan ι J) :
    jordanDet x = ∏ i, jordanDet (x.coord i) := by
  choose F α hF using fun i ↦ exists_jordanFrame_spectral_decomp_rank (x.coord i)
  have hx := pi_spectral_decomp_eq F α x hF
  have hrhs : (∏ i, jordanDet (x.coord i)) = ∏ i, ∏ a, α i a :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [hF i, jordanDet_eq_prod_of_jordanFrame (F i) (α i) rfl]
  rw [hrhs]
  conv_lhs => rw [hx]
  rw [jordanDet_eq_prod_of_jordanFrame (JordanFrame.pi F) (sigmaEigvals _ α) rfl]
  dsimp only [sigmaEigvals]
  rw [Equiv.prod_comp (JordanFrame.piEquiv fun i ↦ jordanRank (J i))
    (fun p : Σ i, Fin (jordanRank (J i)) ↦ α p.1 p.2), Fintype.prod_sigma]

/-- Minimum eigenvalue of `x : PiJordan ι J` equals the infimum of coordinate minimum eigenvalues
when `ι` is nonempty and every factor is nontrivial. -/
theorem minEigval_eq_inf' [Nonempty ι] [∀ i, Nontrivial (J i)] (x : PiJordan ι J) :
    minEigval x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ minEigval (x.coord i)) := by
  choose F α hF using fun i ↦ exists_jordanFrame_spectral_decomp_rank (x.coord i)
  have hx := pi_spectral_decomp_eq F α x hF
  have hri : ∀ i, 0 < jordanRank (J i) := fun i ↦ jordanRank_pos (J := J i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr : 0 < ∑ i, jordanRank (J i) := lt_of_lt_of_le (hri i₀)
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (jordanRank (J i))) (Finset.mem_univ i₀))
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro i _
    obtain ⟨a, ha⟩ := exists_eq_minEigval_of_jordanFrame (hri i) (F i) (α i) (hF i)
    rw [← ha, ← sigmaEigvals_symm (fun i ↦ jordanRank (J i)) α i a]
    exact minEigval_le_of_jordanFrame (JordanFrame.pi F) (sigmaEigvals _ α) hx _
  · obtain ⟨k, hk⟩ := exists_eq_minEigval_of_jordanFrame hr (JordanFrame.pi F) (sigmaEigvals _ α) hx
    rw [← hk]
    let p := JordanFrame.piEquiv (fun i ↦ jordanRank (J i)) k
    exact (Finset.inf'_le (fun i ↦ minEigval (x.coord i)) (Finset.mem_univ p.1)).trans
      (minEigval_le_of_jordanFrame (F p.1) (α p.1) (hF p.1) p.2)

/-- Maximum eigenvalue of `x : PiJordan ι J` equals the supremum of coordinate maximum eigenvalues
when `ι` is nonempty and every factor is nontrivial. -/
theorem maxEigval_eq_sup' [Nonempty ι] [∀ i, Nontrivial (J i)] (x : PiJordan ι J) :
    maxEigval x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ maxEigval (x.coord i)) := by
  choose F α hF using fun i ↦ exists_jordanFrame_spectral_decomp_rank (x.coord i)
  have hx := pi_spectral_decomp_eq F α x hF
  have hri : ∀ i, 0 < jordanRank (J i) := fun i ↦ jordanRank_pos (J := J i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr : 0 < ∑ i, jordanRank (J i) := lt_of_lt_of_le (hri i₀)
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (jordanRank (J i))) (Finset.mem_univ i₀))
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := exists_eq_maxEigval_of_jordanFrame hr (JordanFrame.pi F) (sigmaEigvals _ α) hx
    rw [← hk]
    let p := JordanFrame.piEquiv (fun i ↦ jordanRank (J i)) k
    exact (le_maxEigval_of_jordanFrame (F p.1) (α p.1) (hF p.1) p.2).trans
      (Finset.le_sup' (fun i ↦ maxEigval (x.coord i)) (Finset.mem_univ p.1))
  · rw [Finset.sup'_le_iff]
    intro i _
    obtain ⟨a, ha⟩ := exists_eq_maxEigval_of_jordanFrame (hri i) (F i) (α i) (hF i)
    rw [← ha, ← sigmaEigvals_symm (fun i ↦ jordanRank (J i)) α i a]
    exact le_maxEigval_of_jordanFrame (JordanFrame.pi F) (sigmaEigvals _ α) hx _

end CanonicalSpectral

end PiJordan

/-! ### 2. `SymmMatrix` Jordan rank and block-diagonal symmetric-matrix product -/

namespace SymmMatrix

/-- The Jordan rank of `SymmMatrix n` equals `Fintype.card n`. -/
@[simp]
theorem jordanRank_eq {n : Type*} [Fintype n] : jordanRank (SymmMatrix n) = Fintype.card n := by
  classical
  have hreal : (jordanRank (SymmMatrix n) : ℝ) = (Fintype.card n : ℝ) := by
    calc (jordanRank (SymmMatrix n) : ℝ)
        = jordanTrace (SymmMatrix n) 1 := jordanTrace_one.symm
      _ = ⟪(1 : SymmMatrix n), 1⟫_ℝ := (inner_one_eq_jordanTrace (1 : SymmMatrix n)).symm
      _ = ((1 : SymmMatrix n).val * (1 : SymmMatrix n).val).trace := inner_eq 1 1
      _ = (1 : Matrix n n ℝ).trace := by simp [one_val]
      _ = (Fintype.card n : ℝ) := Matrix.trace_one
  exact_mod_cast hreal

end SymmMatrix

/-- The block-diagonal symmetric-matrix Euclidean Jordan algebra with block sizes
`r : Fin p → ℕ`, realized as `PiJordan (Fin p) (fun l ↦ SymmMatrix (Fin (r l)))`. -/
abbrev SymmBlockProduct {p : ℕ} (r : Fin p → ℕ) :=
  PiJordan (Fin p) (fun l ↦ SymmMatrix (Fin (r l)))

namespace SymmBlockProduct

/-- A block-diagonal symmetric matrix lies in `symmetricCone (SymmBlockProduct r)` if and only if
every diagonal block is positive semidefinite. -/
theorem mem_symmetricCone_iff {p : ℕ} {r : Fin p → ℕ} {x : SymmBlockProduct r} :
    x ∈ symmetricCone (SymmBlockProduct r) ↔ ∀ l, (x.coord l).val.PosSemidef := by
  rw [PiJordan.mem_symmetricCone_iff]
  simp_rw [SymmMatrix.mem_symmetricCone_iff]

/-- A block-diagonal symmetric matrix lies in the interior of `symmetricCone (SymmBlockProduct r)`
if and only if every diagonal block is positive definite. -/
theorem mem_interior_symmetricCone_iff {p : ℕ} {r : Fin p → ℕ} {x : SymmBlockProduct r} :
    x ∈ interior (symmetricCone (SymmBlockProduct r) : Set (SymmBlockProduct r)) ↔
      ∀ l, (x.coord l).val.PosDef := by
  rw [PiJordan.mem_interior_symmetricCone_iff]
  simp [SymmMatrix.mem_interior_symmetricCone_iff]

end SymmBlockProduct

/-- The Jordan rank of `SymmBlockProduct r` equals the sum of the block sizes `∑ l, r l`. -/
theorem jordanRank_symmBlockProduct {p : ℕ} (r : Fin p → ℕ) :
    jordanRank (SymmBlockProduct r) = ∑ l, r l := by
  simp

end CommJordan
