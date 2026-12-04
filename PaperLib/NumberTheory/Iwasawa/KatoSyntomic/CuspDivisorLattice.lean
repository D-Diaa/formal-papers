module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Primitive Level-`N` Cusp Vectors, Kato's `c`-Smoothing Operator, and Level-Reduction Fibers

Following V. G. Drinfeld (1973, *Funct. Anal. Appl.* **7**, 155-156), D. Kubert and S. Lang
(1981, *Modular Units*, Ch. 2), and K. Kato (2004, *Astérisque* **295**, §§1.1-2.3), this module
formalizes primitive level-`N` cusp vectors `PrimCuspVec N`, their right `GL(2, ZMod N)` and
`SL(2, ZMod N)` actions and central `(ZMod N)ˣ` scaling, `SL(2, ZMod N)` transitivity via explicit
unimodular lifts `Matrix.of ![![u, v], ![-y, x]]`, prime-level cardinality `p ^ 2 - 1`, the
degree-zero cuspidal divisor lattice `degZeroCuspDivisor N R`, Kato's `c`-smoothing operator
`katoSmoothingOp`, level-reduction surjectivity and pushforward/pullback intertwining along
`N * p → N`, the `p ^ 2` versus `p ^ 2 - 1` fiber dichotomy, and concrete level-`5`, `9 → 3`, and
`6 → 2` producers and sharpness counterexamples (`\label{subsec:ks-cusp-divisor-lattice}`).
-/

@[expose] public section

namespace NumberTheory.Iwasawa.KatoSyntomic.CuspDivisorLattice

section PrimitiveCuspVectors

/-- A pair `v = (v.1, v.2)` in `ZMod N × ZMod N` is primitive modulo `N` if its coordinates
generate the unit ideal of `ZMod N`, i.e., `p.1 * v.1 + p.2 * v.2 = 1` for some pair `p`. -/
def IsPrimitiveModPair {N : ℕ} (v : ZMod N × ZMod N) : Prop :=
  ∃ p : ZMod N × ZMod N, p.1 * v.1 + p.2 * v.2 = 1

/-- Definitional unfolding of `IsPrimitiveModPair`. -/
theorem isPrimitiveModPair_def {N : ℕ} (v : ZMod N × ZMod N) :
    IsPrimitiveModPair v ↔ ∃ p : ZMod N × ZMod N, p.1 * v.1 + p.2 * v.2 = 1 :=
  Iff.rfl

/-- Finite subtype of primitive level-`N` cusp vectors `(v₁, v₂) ∈ (ZMod N)²`. -/
def PrimCuspVec (N : ℕ) [NeZero N] : Type :=
  { v : ZMod N × ZMod N //
    v ∈ (Finset.univ : Finset (ZMod N × ZMod N)) ∧ IsPrimitiveModPair v }

/-- Canonical constructor for `PrimCuspVec N` from a pair and an `IsPrimitiveModPair` proof. -/
def PrimCuspVec.mk {N : ℕ} [NeZero N] (v : ZMod N × ZMod N) (hv : IsPrimitiveModPair v) :
    PrimCuspVec N :=
  ⟨v, ⟨Finset.mem_univ v, hv⟩⟩

/-- Decidable equality on `PrimCuspVec N` inherited from `ZMod N × ZMod N`. -/
scoped instance instDecidableEqPrimCuspVec (N : ℕ) [NeZero N] : DecidableEq (PrimCuspVec N) :=
  fun v w ↦ decidable_of_iff (v.1 = w.1) Subtype.ext_iff.symm

/-- Finite-type structure on `PrimCuspVec N` inherited from the finite ring `ZMod N`. -/
scoped instance instFintypePrimCuspVec (N : ℕ) [NeZero N] : Fintype (PrimCuspVec N) :=
  @Subtype.fintype (ZMod N × ZMod N)
    (fun v ↦ v ∈ (Finset.univ : Finset (ZMod N × ZMod N)) ∧ IsPrimitiveModPair v)
    (fun _ ↦ @instDecidableAnd _ _ (Finset.decidableMem _ _) Fintype.decidableExistsFintype)
    inferInstance

/-- Underlying coordinate pair in `ZMod N × ZMod N` of a primitive cusp vector. -/
def PrimCuspVec.val {N : ℕ} [NeZero N] (v : PrimCuspVec N) : ZMod N × ZMod N := Subtype.val v

/-- First `ZMod N` coordinate of a primitive cusp vector. -/
def PrimCuspVec.fst {N : ℕ} [NeZero N] (v : PrimCuspVec N) : ZMod N := v.val.1

/-- Second `ZMod N` coordinate of a primitive cusp vector. -/
def PrimCuspVec.snd {N : ℕ} [NeZero N] (v : PrimCuspVec N) : ZMod N := v.val.2

/-- Primitivity proof carried by `v : PrimCuspVec N`. -/
theorem PrimCuspVec.property {N : ℕ} [NeZero N] (v : PrimCuspVec N) : IsPrimitiveModPair v.val :=
  v.2.2

/-- Extensionality for primitive cusp vectors via their underlying pairs in `ZMod N × ZMod N`. -/
theorem PrimCuspVec.ext {N : ℕ} [NeZero N] {v w : PrimCuspVec N} (h : v.val = w.val) : v = w :=
  Subtype.ext h

/-- Coordinatewise equality characterization for `PrimCuspVec N`. -/
theorem PrimCuspVec.ext_iff {N : ℕ} [NeZero N] (v w : PrimCuspVec N) : v = w ↔ v.val = w.val :=
  Subtype.ext_iff

/-- Any pair in `ZMod N × ZMod N` whose first coordinate is a unit is primitive modulo `N`. -/
theorem isPrimitiveModPair_unit_fst {N : ℕ} (u : (ZMod N)ˣ) (b : ZMod N) :
    IsPrimitiveModPair ((u : ZMod N), b) :=
  ⟨((↑u⁻¹ : ZMod N), 0), by simp⟩

/-- Any pair in `ZMod N × ZMod N` whose second coordinate is a unit is primitive modulo `N`. -/
theorem isPrimitiveModPair_unit_snd {N : ℕ} (a : ZMod N) (u : (ZMod N)ˣ) :
    IsPrimitiveModPair (a, (u : ZMod N)) :=
  ⟨(0, (↑u⁻¹ : ZMod N)), by simp⟩

/-- The first standard basis pair `(1, 0)` is primitive modulo `N` for every `N : ℕ`. -/
theorem isPrimitiveModPair_one_zero (N : ℕ) : IsPrimitiveModPair ((1, 0) : ZMod N × ZMod N) :=
  isPrimitiveModPair_unit_fst 1 0

/-- The second standard basis pair `(0, 1)` is primitive modulo `N` for every `N : ℕ`. -/
theorem isPrimitiveModPair_zero_one (N : ℕ) : IsPrimitiveModPair ((0, 1) : ZMod N × ZMod N) :=
  isPrimitiveModPair_unit_snd 0 1

/-- Coordinate permutation `(v₁, v₂) ↦ (v₂, v₁)` preserves primitivity modulo `N`. -/
theorem isPrimitiveModPair_swap {N : ℕ} {v : ZMod N × ZMod N} (hv : IsPrimitiveModPair v) :
    IsPrimitiveModPair v.swap := by
  rcases hv with ⟨p, hp⟩
  refine ⟨(p.2, p.1), ?_⟩
  dsimp only [Prod.swap]
  linear_combination hp

/-- When `1 < N`, the zero pair `(0, 0)` is not primitive modulo `N`. -/
theorem not_isPrimitiveModPair_zero (N : ℕ) [Fact (1 < N)] :
    ¬ IsPrimitiveModPair ((0, 0) : ZMod N × ZMod N) := by
  rintro ⟨p, hp⟩
  simp only [mul_zero, add_zero, zero_ne_one] at hp

/-- Every primitive level-`N` cusp vector is nonzero whenever `1 < N`. -/
theorem PrimCuspVec.val_ne_zero {N : ℕ} [Fact (1 < N)] [NeZero N] (v : PrimCuspVec N) :
    v.val ≠ 0 := by
  intro hz
  have h0 : v.val = (0, 0) := hz
  exact not_isPrimitiveModPair_zero N (h0 ▸ v.property)

/-- First standard basis primitive cusp vector `e₁ = (1, 0)` at level `N`. -/
def stdCuspFst (N : ℕ) [NeZero N] : PrimCuspVec N :=
  PrimCuspVec.mk (1, 0) (isPrimitiveModPair_one_zero N)

/-- Second standard basis primitive cusp vector `e₂ = (0, 1)` at level `N`. -/
def stdCuspSnd (N : ℕ) [NeZero N] : PrimCuspVec N :=
  PrimCuspVec.mk (0, 1) (isPrimitiveModPair_zero_one N)

/-- Canonical inhabitedness of `PrimCuspVec N` pointed at `stdCuspFst N = (1, 0)`. -/
scoped instance instInhabitedPrimCuspVec (N : ℕ) [NeZero N] : Inhabited (PrimCuspVec N) :=
  ⟨stdCuspFst N⟩

/-- Underlying coordinate pair of `stdCuspFst N`. -/
@[scoped simp]
theorem stdCuspFst_val (N : ℕ) [NeZero N] : (stdCuspFst N).val = (1, 0) := rfl

/-- Underlying coordinate pair of `stdCuspSnd N`. -/
@[scoped simp]
theorem stdCuspSnd_val (N : ℕ) [NeZero N] : (stdCuspSnd N).val = (0, 1) := rfl

/-- For `1 < N`, the standard basis cusp vectors `e₁ = (1, 0)` and `e₂ = (0, 1)` are distinct. -/
theorem stdCuspFst_ne_stdCuspSnd (N : ℕ) [Fact (1 < N)] [NeZero N] :
    stdCuspFst N ≠ stdCuspSnd N :=
  fun h ↦ one_ne_zero (congrArg (fun v : PrimCuspVec N ↦ v.val.1) h)

/-- Right multiplication of a row pair `v ∈ ZMod N × ZMod N` by a `2 × 2` matrix over `ZMod N`. -/
def rowMulMat {N : ℕ} (v : ZMod N × ZMod N) (M : Matrix (Fin 2) (Fin 2) (ZMod N)) :
    ZMod N × ZMod N :=
  (v.1 * M 0 0 + v.2 * M 1 0, v.1 * M 0 1 + v.2 * M 1 1)

/-- Right multiplication by `1 : Matrix (Fin 2) (Fin 2) (ZMod N)` fixes every pair. -/
@[scoped simp]
theorem rowMulMat_one {N : ℕ} (v : ZMod N × ZMod N) : rowMulMat v 1 = v :=
  Prod.ext (by simp [rowMulMat]) (by simp [rowMulMat])

/-- Right row-matrix multiplication is associative: `(v · M₁) · M₂ = v · (M₁ * M₂)`. -/
theorem rowMulMat_mul {N : ℕ} (v : ZMod N × ZMod N) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod N)) :
    rowMulMat (rowMulMat v M₁) M₂ = rowMulMat v (M₁ * M₂) :=
  Prod.ext (by simp only [rowMulMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
               ring)
    (by simp only [rowMulMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
        ring)

/-- Scalar multiplication commutes with right row-matrix multiplication. -/
theorem rowMulMat_smul {N : ℕ} (c : ZMod N) (v : ZMod N × ZMod N)
    (M : Matrix (Fin 2) (Fin 2) (ZMod N)) :
    rowMulMat (c * v.1, c * v.2) M = (c * (rowMulMat v M).1, c * (rowMulMat v M).2) :=
  Prod.ext (by dsimp only [rowMulMat]
               ring)
    (by dsimp only [rowMulMat]
        ring)

/-- Right multiplication by any `g ∈ GL(2, ZMod N)` preserves `IsPrimitiveModPair`. -/
theorem IsPrimitiveModPair.rowMulGL {N : ℕ} {v : ZMod N × ZMod N} (hv : IsPrimitiveModPair v)
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    IsPrimitiveModPair (rowMulMat v g.val) := by
  rcases hv with ⟨p, hp⟩
  let H : Matrix (Fin 2) (Fin 2) (ZMod N) := (g⁻¹).val
  have hinv : rowMulMat (rowMulMat v g.val) H = v := by
    rw [rowMulMat_mul, Units.mul_inv g, rowMulMat_one]
  have hv1 : (rowMulMat v g.val).1 * H 0 0 + (rowMulMat v g.val).2 * H 1 0 = v.1 :=
    congrArg Prod.fst hinv
  have hv2 : (rowMulMat v g.val).1 * H 0 1 + (rowMulMat v g.val).2 * H 1 1 = v.2 :=
    congrArg Prod.snd hinv
  refine ⟨(p.1 * H 0 0 + p.2 * H 0 1, p.1 * H 1 0 + p.2 * H 1 1), ?_⟩
  linear_combination p.1 * hv1 + p.2 * hv2 + hp

/-- Right action of `GL(2, ZMod N)` on primitive level-`N` cusp vectors. -/
def cuspActGL {N : ℕ} [NeZero N] (v : PrimCuspVec N)
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) : PrimCuspVec N :=
  PrimCuspVec.mk (rowMulMat v.val g.val) (v.property.rowMulGL g)

/-- Underlying coordinate formula for `cuspActGL`. -/
@[scoped simp]
theorem cuspActGL_val {N : ℕ} [NeZero N] (v : PrimCuspVec N)
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    (cuspActGL v g).val = rowMulMat v.val g.val := rfl

/-- Right identity law for `cuspActGL`. -/
@[scoped simp]
theorem cuspActGL_one {N : ℕ} [NeZero N] (v : PrimCuspVec N) : cuspActGL v 1 = v :=
  PrimCuspVec.ext (rowMulMat_one v.val)

/-- Right group action associativity `cuspActGL (cuspActGL v g) h = cuspActGL v (g * h)`. -/
theorem cuspActGL_mul {N : ℕ} [NeZero N] (v : PrimCuspVec N)
    (g h : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    cuspActGL (cuspActGL v g) h = cuspActGL v (g * h) :=
  PrimCuspVec.ext (rowMulMat_mul v.val g.val h.val)

/-- Cancellation law for `cuspActGL` with `g⁻¹`. -/
@[scoped simp]
theorem cuspActGL_inv_cancel {N : ℕ} [NeZero N] (v : PrimCuspVec N)
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    cuspActGL (cuspActGL v g) g⁻¹ = v := by
  rw [cuspActGL_mul, mul_inv_cancel, cuspActGL_one]

/-- Right multiplication by `g ∈ GL(2, ZMod N)` is a bijection on `PrimCuspVec N`. -/
theorem cuspActGL_bijective {N : ℕ} [NeZero N]
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    Function.Bijective (fun v : PrimCuspVec N ↦ cuspActGL v g) :=
  ⟨fun _ _ h ↦ by simpa [cuspActGL_inv_cancel] using congrArg (fun z ↦ cuspActGL z g⁻¹) h,
   fun w ↦ ⟨cuspActGL w g⁻¹, by simp [cuspActGL_mul]⟩⟩

/-- `MulAction` of `(GL(2, ZMod N))ᵐᵒᵖ` encoding the right `GL(2, ZMod N)` action on
`PrimCuspVec N`. -/
scoped instance instMulActionOpGLPrimCuspVec (N : ℕ) [NeZero N] :
    MulAction (Matrix.GeneralLinearGroup (Fin 2) (ZMod N))ᵐᵒᵖ (PrimCuspVec N) where
  smul g v := cuspActGL v (MulOpposite.unop g)
  one_smul v := cuspActGL_one v
  mul_smul g₁ g₂ v := (cuspActGL_mul v (MulOpposite.unop g₂) (MulOpposite.unop g₁)).symm

/-- Definitional bridge between `(GL(2, ZMod N))ᵐᵒᵖ` scalar multiplication and `cuspActGL`. -/
theorem opGL_smul_def {N : ℕ} [NeZero N]
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (v : PrimCuspVec N) :
    MulOpposite.op g • v = cuspActGL v g := rfl

/-- Right action of `SL(2, ZMod N)` on primitive level-`N` cusp vectors. -/
def cuspActSL {N : ℕ} [NeZero N] (v : PrimCuspVec N)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) : PrimCuspVec N :=
  cuspActGL v (Matrix.SpecialLinearGroup.mapGL (ZMod N) g)

/-- Compatibility of `cuspActSL` with `cuspActGL` via `SpecialLinearGroup.mapGL`. -/
theorem cuspActSL_eq_cuspActGL {N : ℕ} [NeZero N] (v : PrimCuspVec N)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) :
    cuspActSL v g = cuspActGL v (Matrix.SpecialLinearGroup.mapGL (ZMod N) g) := rfl

/-- Underlying coordinate formula for `cuspActSL`. -/
@[scoped simp]
theorem cuspActSL_val {N : ℕ} [NeZero N] (v : PrimCuspVec N)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) :
    (cuspActSL v g).val = rowMulMat v.val g.val := by
  simp [cuspActSL, cuspActGL_val, Matrix.SpecialLinearGroup.mapGL_coe_matrix]

/-- Right identity law for `cuspActSL`. -/
@[scoped simp]
theorem cuspActSL_one {N : ℕ} [NeZero N] (v : PrimCuspVec N) : cuspActSL v 1 = v := by
  rw [cuspActSL_eq_cuspActGL, map_one, cuspActGL_one]

/-- Right group action associativity `cuspActSL (cuspActSL v g) h = cuspActSL v (g * h)`. -/
theorem cuspActSL_mul {N : ℕ} [NeZero N] (v : PrimCuspVec N)
    (g h : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) :
    cuspActSL (cuspActSL v g) h = cuspActSL v (g * h) := by
  rw [cuspActSL_eq_cuspActGL, cuspActSL_eq_cuspActGL, cuspActGL_mul, ← map_mul]
  rfl

/-- Cancellation law for `cuspActSL` with `g⁻¹`. -/
@[scoped simp]
theorem cuspActSL_inv_cancel {N : ℕ} [NeZero N] (v : PrimCuspVec N)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) :
    cuspActSL (cuspActSL v g) g⁻¹ = v := by
  rw [cuspActSL_mul, mul_inv_cancel, cuspActSL_one]

/-- `MulAction` of `(SL(2, ZMod N))ᵐᵒᵖ` encoding the right `SL(2, ZMod N)` action on
`PrimCuspVec N`. -/
scoped instance instMulActionOpSLPrimCuspVec (N : ℕ) [NeZero N] :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) (ZMod N))ᵐᵒᵖ (PrimCuspVec N) where
  smul g v := cuspActSL v (MulOpposite.unop g)
  one_smul v := cuspActSL_one v
  mul_smul g₁ g₂ v := (cuspActSL_mul v (MulOpposite.unop g₂) (MulOpposite.unop g₁)).symm

/-- Definitional bridge between `(SL(2, ZMod N))ᵐᵒᵖ` scalar multiplication and `cuspActSL`. -/
theorem opSL_smul_def {N : ℕ} [NeZero N]
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) (v : PrimCuspVec N) :
    MulOpposite.op g • v = cuspActSL v g := rfl

/-- Coordinatewise scaling by a unit `u ∈ (ZMod N)ˣ` preserves `IsPrimitiveModPair`. -/
theorem IsPrimitiveModPair.unitScale {N : ℕ} {v : ZMod N × ZMod N}
    (hv : IsPrimitiveModPair v) (u : (ZMod N)ˣ) :
    IsPrimitiveModPair ((u : ZMod N) * v.1, (u : ZMod N) * v.2) := by
  rcases hv with ⟨p, hp⟩
  refine ⟨((↑u⁻¹ : ZMod N) * p.1, (↑u⁻¹ : ZMod N) * p.2), ?_⟩
  calc
    (↑u⁻¹ : ZMod N) * p.1 * ((u : ZMod N) * v.1) +
        (↑u⁻¹ : ZMod N) * p.2 * ((u : ZMod N) * v.2)
      = ((↑u⁻¹ : ZMod N) * (u : ZMod N)) * (p.1 * v.1 + p.2 * v.2) := by ring
    _ = 1 * 1 := by rw [Units.inv_mul, hp]
    _ = 1 := mul_one 1

/-- Central diamond scaling of a primitive level-`N` cusp vector by `u ∈ (ZMod N)ˣ`. -/
def cuspScale {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (v : PrimCuspVec N) : PrimCuspVec N :=
  PrimCuspVec.mk ((u : ZMod N) * v.val.1, (u : ZMod N) * v.val.2) (v.property.unitScale u)

/-- Central `(ZMod N)ˣ` diamond `MulAction` on `PrimCuspVec N`. -/
scoped instance instMulActionUnitsPrimCuspVec (N : ℕ) [NeZero N] :
    MulAction (ZMod N)ˣ (PrimCuspVec N) where
  smul := cuspScale
  one_smul v := PrimCuspVec.ext (Prod.ext (one_mul v.val.1) (one_mul v.val.2))
  mul_smul _ _ v :=
    PrimCuspVec.ext (Prod.ext (mul_assoc _ _ v.val.1) (mul_assoc _ _ v.val.2))

/-- Coordinate formula for `(ZMod N)ˣ` diamond scaling on `PrimCuspVec N`. -/
theorem units_smul_val {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (v : PrimCuspVec N) :
    (u • v).val = ((u : ZMod N) * v.val.1, (u : ZMod N) * v.val.2) := rfl

/-- Central scalar matrix `diag(u, u)` in `GL(2, ZMod N)` associated to `u ∈ (ZMod N)ˣ`. -/
def scalarGL (N : ℕ) (u : (ZMod N)ˣ) : Matrix.GeneralLinearGroup (Fin 2) (ZMod N) where
  val := Matrix.of ![![(u : ZMod N), 0], ![0, (u : ZMod N)]]
  inv := Matrix.of ![![(↑u⁻¹ : ZMod N), 0], ![0, (↑u⁻¹ : ZMod N)]]
  val_inv := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Right action by the central scalar matrix `scalarGL N u` equals diamond scaling `u • v`. -/
theorem cuspActGL_scalarGL {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (v : PrimCuspVec N) :
    cuspActGL v (scalarGL N u) = u • v := by
  apply PrimCuspVec.ext
  simp only [cuspActGL_val, rowMulMat, scalarGL, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, add_zero, zero_add, units_smul_val]
  exact Prod.ext (mul_comm v.val.1 (u : ZMod N)) (mul_comm v.val.2 (u : ZMod N))

/-- Central diamond scaling commutes with the right `GL(2, ZMod N)` action. -/
theorem units_smul_cuspActGL {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (v : PrimCuspVec N)
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    u • cuspActGL v g = cuspActGL (u • v) g :=
  PrimCuspVec.ext (rowMulMat_smul (u : ZMod N) v.val g.val).symm

/-- Central diamond scaling commutes with the right `SL(2, ZMod N)` action. -/
theorem units_smul_cuspActSL {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (v : PrimCuspVec N)
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) :
    u • cuspActSL v g = cuspActSL (u • v) g :=
  units_smul_cuspActGL u v (Matrix.SpecialLinearGroup.mapGL (ZMod N) g)

/-- Explicit unimodular `2 × 2` matrix `[[u, v], [-y, x]]` in `SL(2, ZMod N)` attached to a pair
`(u, v)` and Bézout coefficients `x * u + y * v = 1`. -/
def unimodularCuspMatrix {N : ℕ} (u v x y : ZMod N) (h : x * u + y * v = 1) :
    Matrix.SpecialLinearGroup (Fin 2) (ZMod N) :=
  ⟨Matrix.of ![![u, v], ![-y, x]], by
    rw [Matrix.det_fin_two_of]
    linear_combination h⟩

/-- Underlying `2 × 2` matrix of `unimodularCuspMatrix`. -/
@[scoped simp]
theorem unimodularCuspMatrix_coe {N : ℕ} (u v x y : ZMod N) (h : x * u + y * v = 1) :
    (unimodularCuspMatrix u v x y h).val = Matrix.of ![![u, v], ![-y, x]] := rfl

/-- Right multiplication of `e₁ = (1, 0)` by `unimodularCuspMatrix w.fst w.snd x y h` yields `w`. -/
theorem cuspActSL_stdCuspFst_unimodular {N : ℕ} [NeZero N] (w : PrimCuspVec N)
    (x y : ZMod N) (h : x * w.fst + y * w.snd = 1) :
    cuspActSL (stdCuspFst N) (unimodularCuspMatrix w.fst w.snd x y h) = w := by
  apply PrimCuspVec.ext
  apply Prod.ext
  · simp [cuspActSL_val, rowMulMat, PrimCuspVec.fst]
  · simp [cuspActSL_val, rowMulMat, PrimCuspVec.snd]

/-- The orbit map `g ↦ cuspActSL (stdCuspFst N) g` from `SL(2, ZMod N)` to `PrimCuspVec N` is
surjective. -/
theorem cuspActSL_stdCuspFst_surjective (N : ℕ) [NeZero N] :
    Function.Surjective
      (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod N) ↦ cuspActSL (stdCuspFst N) g) := by
  intro w
  rcases w.property with ⟨p, hp⟩
  exact ⟨unimodularCuspMatrix w.fst w.snd p.1 p.2 hp,
    cuspActSL_stdCuspFst_unimodular w p.1 p.2 hp⟩

/-- `SL(2, ZMod N)` acts transitively on the right on `PrimCuspVec N`. -/
theorem exists_cuspActSL_eq {N : ℕ} [NeZero N] (w₁ w₂ : PrimCuspVec N) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod N), cuspActSL w₁ g = w₂ := by
  rcases cuspActSL_stdCuspFst_surjective N w₁ with ⟨g₁, rfl⟩
  rcases cuspActSL_stdCuspFst_surjective N w₂ with ⟨g₂, rfl⟩
  refine ⟨g₁⁻¹ * g₂, ?_⟩
  rw [← cuspActSL_mul, cuspActSL_inv_cancel]

/-- `GL(2, ZMod N)` acts transitively on the right on `PrimCuspVec N`. -/
theorem exists_cuspActGL_eq {N : ℕ} [NeZero N] (w₁ w₂ : PrimCuspVec N) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N), cuspActGL w₁ g = w₂ := by
  rcases exists_cuspActSL_eq w₁ w₂ with ⟨g, hg⟩
  exact ⟨Matrix.SpecialLinearGroup.mapGL (ZMod N) g, hg⟩

/-- Pretransitivity of the `(SL(2, ZMod N))ᵐᵒᵖ` action on `PrimCuspVec N`. -/
theorem isPretransitive_opSL_primCuspVec (N : ℕ) [NeZero N] :
    MulAction.IsPretransitive (Matrix.SpecialLinearGroup (Fin 2) (ZMod N))ᵐᵒᵖ (PrimCuspVec N) :=
  ⟨fun w₁ w₂ ↦ by
    rcases exists_cuspActSL_eq w₁ w₂ with ⟨g, hg⟩
    exact ⟨MulOpposite.op g, hg⟩⟩

/-- Pretransitivity of the `(GL(2, ZMod N))ᵐᵒᵖ` action on `PrimCuspVec N`. -/
theorem isPretransitive_opGL_primCuspVec (N : ℕ) [NeZero N] :
    MulAction.IsPretransitive (Matrix.GeneralLinearGroup (Fin 2) (ZMod N))ᵐᵒᵖ (PrimCuspVec N) :=
  ⟨fun w₁ w₂ ↦ by
    rcases exists_cuspActGL_eq w₁ w₂ with ⟨g, hg⟩
    exact ⟨MulOpposite.op g, hg⟩⟩

/-- At prime level `p`, a pair in `ZMod p × ZMod p` is primitive if and only if it is nonzero. -/
theorem isPrimitiveModPair_iff_ne_zero (p : ℕ) [Fact p.Prime] (v : ZMod p × ZMod p) :
    IsPrimitiveModPair v ↔ v ≠ 0 := by
  constructor
  · rintro ⟨q, hq⟩ rfl
    simp only [Prod.fst_zero, mul_zero, Prod.snd_zero, add_zero, zero_ne_one] at hq
  · intro hv
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext hv1 h2)
      exact ⟨(0, v.2⁻¹), by simp [inv_mul_cancel₀ hv2]⟩
    · exact ⟨(v.1⁻¹, 0), by simp [inv_mul_cancel₀ hv1]⟩

/-- Equivalence between `PrimCuspVec p` and nonzero vectors in `(ZMod p)²` for prime `p`. -/
def primCuspPrimeEquivNeZero (p : ℕ) [Fact p.Prime] :
    PrimCuspVec p ≃ { v : ZMod p × ZMod p // v ≠ 0 } where
  toFun v := ⟨v.val, (isPrimitiveModPair_iff_ne_zero p v.val).mp v.property⟩
  invFun v := PrimCuspVec.mk v.1 ((isPrimitiveModPair_iff_ne_zero p v.1).mpr v.2)
  left_inv _ := PrimCuspVec.ext rfl
  right_inv _ := rfl

/-- For every prime `p`, the set of primitive level-`p` cusp vectors has cardinality `p ^ 2 - 1`. -/
theorem card_primCuspVec_prime (p : ℕ) [Fact p.Prime] :
    Fintype.card (PrimCuspVec p) = p ^ 2 - 1 := by
  rw [Fintype.card_congr (primCuspPrimeEquivNeZero p)]
  rw [Fintype.card_subtype_compl (fun v : ZMod p × ZMod p ↦ v = 0)]
  rw [Fintype.card_subtype_eq (0 : ZMod p × ZMod p)]
  rw [Fintype.card_prod, ZMod.card, sq]

end PrimitiveCuspVectors

section CuspidalDivisorLattice

/-- Point-mass (Dirac) cuspidal divisor `δ_v` supported at `v ∈ PrimCuspVec N`. -/
def cuspDelta {N : ℕ} [NeZero N] (R : Type*) [CommRing R] (v : PrimCuspVec N) :
    PrimCuspVec N → R :=
  fun w ↦ if w = v then 1 else 0

/-- Evaluation of `cuspDelta R v` at `v` equals `1`. -/
@[scoped simp]
theorem cuspDelta_apply_self {N : ℕ} [NeZero N] (R : Type*) [CommRing R] (v : PrimCuspVec N) :
    cuspDelta R v v = 1 := by
  simp [cuspDelta]

/-- Evaluation of `cuspDelta R v` away from `v` equals `0`. -/
theorem cuspDelta_apply_of_ne {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    {v w : PrimCuspVec N} (h : w ≠ v) : cuspDelta R v w = 0 := by
  simp [cuspDelta, h]

/-- Basis expansion `D = ∑ v, D v • δ_v` of any formal cuspidal divisor `D : PrimCuspVec N → R`. -/
theorem sum_smul_cuspDelta {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (D : PrimCuspVec N → R) :
    (∑ v : PrimCuspVec N, D v • cuspDelta R v) = D := by
  ext w
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, cuspDelta, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ w (fun v ↦ D v)]
  simp

/-- Total degree `R`-linear form `D ↦ ∑ v, D v` on level-`N` cuspidal divisors. -/
def cuspDivisorDeg (N : ℕ) [NeZero N] (R : Type*) [CommRing R] : (PrimCuspVec N → R) →ₗ[R] R where
  toFun D := ∑ v : PrimCuspVec N, D v
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- Explicit sum formula for `cuspDivisorDeg`. -/
@[scoped simp]
theorem cuspDivisorDeg_apply {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (D : PrimCuspVec N → R) : cuspDivisorDeg N R D = ∑ v : PrimCuspVec N, D v := rfl

/-- Every point-mass divisor `δ_v` has total degree `1`. -/
@[scoped simp]
theorem cuspDivisorDeg_cuspDelta {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (v : PrimCuspVec N) : cuspDivisorDeg N R (cuspDelta R v) = 1 := by
  rw [cuspDivisorDeg_apply]
  simp [cuspDelta]

/-- Submodule `Div⁰_cusp(N, R) = ker(cuspDivisorDeg N R)` of degree-zero cuspidal divisors. -/
def degZeroCuspDivisor (N : ℕ) [NeZero N] (R : Type*) [CommRing R] :
    Submodule R (PrimCuspVec N → R) :=
  LinearMap.ker (cuspDivisorDeg N R)

/-- Membership in `degZeroCuspDivisor N R` is vanishing of `cuspDivisorDeg N R`. -/
theorem mem_degZeroCuspDivisor_iff {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (D : PrimCuspVec N → R) : D ∈ degZeroCuspDivisor N R ↔ cuspDivisorDeg N R D = 0 := Iff.rfl

/-- Every difference of two cusp basis divisors `δ_v - δ_w` has degree zero. -/
theorem cuspDelta_sub_cuspDelta_mem_degZero {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (v w : PrimCuspVec N) : cuspDelta R v - cuspDelta R w ∈ degZeroCuspDivisor N R := by
  rw [mem_degZeroCuspDivisor_iff, map_sub, cuspDivisorDeg_cuspDelta,
    cuspDivisorDeg_cuspDelta, sub_self]

/-- Over any commutative ring `R`, `degZeroCuspDivisor N R` is spanned by `δ_v - δ_{e₁}`. -/
theorem span_cuspDelta_sub_stdCuspFst_eq_degZero (N : ℕ) [NeZero N] (R : Type*) [CommRing R] :
    Submodule.span R
      (Set.range (fun v : PrimCuspVec N ↦ cuspDelta R v - cuspDelta R (stdCuspFst N))) =
      degZeroCuspDivisor N R := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro D ⟨v, rfl⟩
    exact cuspDelta_sub_cuspDelta_mem_degZero R v (stdCuspFst N)
  · intro D hD
    rw [mem_degZeroCuspDivisor_iff, cuspDivisorDeg_apply] at hD
    have hdecomp :
        D = ∑ v : PrimCuspVec N, D v • (cuspDelta R v - cuspDelta R (stdCuspFst N)) := by
      calc
        D = (∑ v : PrimCuspVec N, D v • cuspDelta R v) -
            (∑ v : PrimCuspVec N, D v) • cuspDelta R (stdCuspFst N) := by
              rw [sum_smul_cuspDelta, hD, zero_smul, sub_zero]
        _ = (∑ v : PrimCuspVec N, D v • cuspDelta R v) -
            (∑ v : PrimCuspVec N, D v • cuspDelta R (stdCuspFst N)) := by rw [Finset.sum_smul]
        _ = ∑ v : PrimCuspVec N, D v • (cuspDelta R v - cuspDelta R (stdCuspFst N)) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun v _ ↦ (smul_sub (D v) _ _).symm)
    rw [hdecomp]
    exact Submodule.sum_mem _
      (fun v _ ↦ Submodule.smul_mem _ (D v) (Submodule.subset_span ⟨v, rfl⟩))

/-- Induced `R`-linear endomorphism `(α_g D)(w) = D(cuspActGL w g⁻¹)` for `g ∈ GL(2, ZMod N)`. -/
def cuspDivisorActGL (N : ℕ) [NeZero N] (R : Type*) [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) : Module.End R (PrimCuspVec N → R) where
  toFun D w := D (cuspActGL w g⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation formula for `cuspDivisorActGL`. -/
@[scoped simp]
theorem cuspDivisorActGL_apply {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N))
    (D : PrimCuspVec N → R) (w : PrimCuspVec N) :
    cuspDivisorActGL N R g D w = D (cuspActGL w g⁻¹) := rfl

/-- On point-mass basis divisors, `cuspDivisorActGL N R g (δ_v) = δ_{cuspActGL v g}`. -/
theorem cuspDivisorActGL_cuspDelta {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (v : PrimCuspVec N) :
    cuspDivisorActGL N R g (cuspDelta R v) = cuspDelta R (cuspActGL v g) := by
  ext w
  simp only [cuspDivisorActGL_apply, cuspDelta]
  by_cases hw : w = cuspActGL v g
  · simp [hw]
  · have hne : cuspActGL w g⁻¹ ≠ v :=
      fun h ↦ hw (by simpa [cuspActGL_mul] using congrArg (fun z ↦ cuspActGL z g) h)
    simp [hw, hne]

/-- Identity matrix acts as `LinearMap.id` on cuspidal divisors. -/
@[scoped simp]
theorem cuspDivisorActGL_one (N : ℕ) [NeZero N] (R : Type*) [CommRing R] :
    cuspDivisorActGL N R 1 = LinearMap.id := by
  ext D w
  simp [cuspDivisorActGL_apply]

/-- Right-representation composition law `α_h ∘ₗ α_g = α_{g * h}` on cuspidal divisors. -/
theorem cuspDivisorActGL_mul {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (g h : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    (cuspDivisorActGL N R h).comp (cuspDivisorActGL N R g) = cuspDivisorActGL N R (g * h) := by
  ext D w
  simp [cuspDivisorActGL_apply, cuspActGL_mul, mul_inv_rev]

/-- `cuspDivisorActGL` preserves total degree `cuspDivisorDeg`. -/
theorem cuspDivisorDeg_cuspDivisorActGL {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (D : PrimCuspVec N → R) :
    cuspDivisorDeg N R (cuspDivisorActGL N R g D) = cuspDivisorDeg N R D := by
  simp only [cuspDivisorDeg_apply, cuspDivisorActGL_apply]
  let e : PrimCuspVec N ≃ PrimCuspVec N :=
    { toFun := fun w ↦ cuspActGL w g⁻¹
      invFun := fun w ↦ cuspActGL w g
      left_inv := fun w ↦ by simp [cuspActGL_mul]
      right_inv := fun w ↦ cuspActGL_inv_cancel w g }
  exact Equiv.sum_comp e D

/-- `cuspDivisorActGL` preserves the degree-zero cuspidal divisor submodule. -/
theorem cuspDivisorActGL_mem_degZero {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) {D : PrimCuspVec N → R}
    (hD : D ∈ degZeroCuspDivisor N R) :
    cuspDivisorActGL N R g D ∈ degZeroCuspDivisor N R := by
  rw [mem_degZeroCuspDivisor_iff] at hD ⊢
  rw [cuspDivisorDeg_cuspDivisorActGL, hD]

/-- Central diamond endomorphism `(⟨u⟩ D)(w) = D(u⁻¹ • w)` on level-`N` cuspidal divisors. -/
def diamondDivisor (N : ℕ) [NeZero N] (R : Type*) [CommRing R] (u : (ZMod N)ˣ) :
    Module.End R (PrimCuspVec N → R) where
  toFun D w := D (u⁻¹ • w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation formula for `diamondDivisor`. -/
@[scoped simp]
theorem diamondDivisor_apply {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (u : (ZMod N)ˣ) (D : PrimCuspVec N → R) (w : PrimCuspVec N) :
    diamondDivisor N R u D w = D (u⁻¹ • w) := rfl

/-- Diamond action on point-mass basis divisors: `⟨u⟩ δ_v = δ_{u • v}`. -/
@[scoped simp]
theorem diamondDivisor_cuspDelta {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (u : (ZMod N)ˣ) (v : PrimCuspVec N) :
    diamondDivisor N R u (cuspDelta R v) = cuspDelta R (u • v) := by
  ext w
  simp only [diamondDivisor_apply, cuspDelta]
  by_cases hw : w = u • v
  · simp [hw]
  · have hne : u⁻¹ • w ≠ v := fun h ↦ hw (by rw [← h, smul_inv_smul])
    simp [hw, hne]

/-- `diamondDivisor N R u` coincides with `cuspDivisorActGL N R (scalarGL N u)`. -/
theorem diamondDivisor_eq_cuspDivisorActGL_scalar {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (u : (ZMod N)ˣ) : diamondDivisor N R u = cuspDivisorActGL N R (scalarGL N u) := by
  refine LinearMap.ext (fun D ↦ funext (fun w ↦ ?_))
  have hinv : (scalarGL N u)⁻¹ = scalarGL N u⁻¹ := Units.ext rfl
  rw [diamondDivisor_apply, cuspDivisorActGL_apply, hinv, cuspActGL_scalarGL]

/-- Unit `1 ∈ (ZMod N)ˣ` acts as `LinearMap.id` via `diamondDivisor`. -/
@[scoped simp]
theorem diamondDivisor_one (N : ℕ) [NeZero N] (R : Type*) [CommRing R] :
    diamondDivisor N R 1 = LinearMap.id := by
  ext D w
  simp [diamondDivisor_apply]

/-- Multiplicativity `⟨u₁ * u₂⟩ = ⟨u₁⟩ ∘ₗ ⟨u₂⟩` of diamond operators on cuspidal divisors. -/
theorem diamondDivisor_mul {N : ℕ} [NeZero N] (R : Type*) [CommRing R] (u₁ u₂ : (ZMod N)ˣ) :
    diamondDivisor N R (u₁ * u₂) = (diamondDivisor N R u₁).comp (diamondDivisor N R u₂) := by
  ext D w
  simp only [diamondDivisor_apply, LinearMap.comp_apply, mul_inv_rev, mul_comm u₂⁻¹ u₁⁻¹, mul_smul]
  rw [smul_comm]

/-- Diamond operators `⟨u₁⟩` and `⟨u₂⟩` commute for all `u₁, u₂ ∈ (ZMod N)ˣ`. -/
theorem diamondDivisor_comm {N : ℕ} [NeZero N] (R : Type*) [CommRing R] (u₁ u₂ : (ZMod N)ˣ) :
    (diamondDivisor N R u₁).comp (diamondDivisor N R u₂) =
      (diamondDivisor N R u₂).comp (diamondDivisor N R u₁) := by
  rw [← diamondDivisor_mul, ← diamondDivisor_mul, mul_comm]

/-- `GL(2, ZMod N)`-equivariance of diamond endomorphisms `diamondDivisor`. -/
theorem diamondDivisor_comm_cuspDivisorActGL {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (u : (ZMod N)ˣ) (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    (cuspDivisorActGL N R g).comp (diamondDivisor N R u) =
      (diamondDivisor N R u).comp (cuspDivisorActGL N R g) := by
  ext D w
  simp [cuspDivisorActGL_apply, diamondDivisor_apply, units_smul_cuspActGL]

/-- `diamondDivisor` preserves total degree `cuspDivisorDeg`. -/
theorem cuspDivisorDeg_diamondDivisor {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (u : (ZMod N)ˣ) (D : PrimCuspVec N → R) :
    cuspDivisorDeg N R (diamondDivisor N R u D) = cuspDivisorDeg N R D := by
  rw [diamondDivisor_eq_cuspDivisorActGL_scalar, cuspDivisorDeg_cuspDivisorActGL]

/-- `diamondDivisor` preserves the degree-zero cuspidal divisor submodule. -/
theorem diamondDivisor_mem_degZero {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (u : (ZMod N)ˣ) {D : PrimCuspVec N → R} (hD : D ∈ degZeroCuspDivisor N R) :
    diamondDivisor N R u D ∈ degZeroCuspDivisor N R := by
  rw [mem_degZeroCuspDivisor_iff] at hD ⊢
  rw [cuspDivisorDeg_diamondDivisor, hD]

/-- For every `v ∈ PrimCuspVec N` and `c ∈ (ZMod N)ˣ`, `δ_v - δ_{c • v}` has degree `0`. -/
theorem cuspDelta_sub_diamond_mem_degZero {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (v : PrimCuspVec N) (c : (ZMod N)ˣ) :
    cuspDelta R v - cuspDelta R (c • v) ∈ degZeroCuspDivisor N R :=
  cuspDelta_sub_cuspDelta_mem_degZero R v (c • v)

/-- Kato's `c`-smoothing operator `(c_int : R) ^ 2 • id - ⟨c⟩` on level-`N` cuspidal divisors
(Kato 2004, *Astérisque* **295**, §1.3). -/
def katoSmoothingOp (N : ℕ) [NeZero N] (R : Type*) [CommRing R]
    (c : (ZMod N)ˣ) (c_int : ℤ) : Module.End R (PrimCuspVec N → R) :=
  ((c_int : R) ^ 2) • LinearMap.id - diamondDivisor N R c

/-- Definitional expansion of `katoSmoothingOp`. -/
theorem katoSmoothingOp_def (N : ℕ) [NeZero N] (R : Type*) [CommRing R]
    (c : (ZMod N)ˣ) (c_int : ℤ) :
    katoSmoothingOp N R c c_int = ((c_int : R) ^ 2) • LinearMap.id - diamondDivisor N R c := rfl

/-- Pointwise evaluation formula for `katoSmoothingOp`. -/
@[scoped simp]
theorem katoSmoothingOp_apply {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (c : (ZMod N)ˣ) (c_int : ℤ) (D : PrimCuspVec N → R) (w : PrimCuspVec N) :
    katoSmoothingOp N R c c_int D w = (c_int : R) ^ 2 * D w - D (c⁻¹ • w) := by
  simp [katoSmoothingOp]

/-- Action of Kato's `c`-smoothing operator on a point-mass basis divisor `δ_v`. -/
theorem katoSmoothingOp_cuspDelta {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (c : (ZMod N)ˣ) (c_int : ℤ) (v : PrimCuspVec N) :
    katoSmoothingOp N R c c_int (cuspDelta R v) =
      ((c_int : R) ^ 2) • cuspDelta R v - cuspDelta R (c • v) := by
  simp [katoSmoothingOp, diamondDivisor_cuspDelta]

/-- `GL(2, ZMod N)`-equivariance of Kato's `c`-smoothing operator. -/
theorem katoSmoothingOp_comm_cuspDivisorActGL {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (c : (ZMod N)ˣ) (c_int : ℤ) (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    (cuspDivisorActGL N R g).comp (katoSmoothingOp N R c c_int) =
      (katoSmoothingOp N R c c_int).comp (cuspDivisorActGL N R g) := by
  ext D w
  simp [katoSmoothingOp_apply, cuspDivisorActGL_apply, units_smul_cuspActGL]

/-- Total degree of a `c`-smoothed cuspidal divisor scales by `(c_int : R) ^ 2 - 1`. -/
theorem cuspDivisorDeg_katoSmoothingOp {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (c : (ZMod N)ˣ) (c_int : ℤ) (D : PrimCuspVec N → R) :
    cuspDivisorDeg N R (katoSmoothingOp N R c c_int D) =
      ((c_int : R) ^ 2 - 1) * cuspDivisorDeg N R D := by
  rw [katoSmoothingOp_def, LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul,
    LinearMap.id_apply, cuspDivisorDeg_diamondDivisor, smul_eq_mul]
  ring

/-- Kato's `c`-smoothing operator preserves `degZeroCuspDivisor N R` for all `c` and `c_int`. -/
theorem katoSmoothingOp_mem_degZero {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (c : (ZMod N)ˣ) (c_int : ℤ) {D : PrimCuspVec N → R} (hD : D ∈ degZeroCuspDivisor N R) :
    katoSmoothingOp N R c c_int D ∈ degZeroCuspDivisor N R := by
  rw [mem_degZeroCuspDivisor_iff] at hD ⊢
  rw [cuspDivisorDeg_katoSmoothingOp, hD, mul_zero]

/-- Restricted `R`-linear endomorphism induced by `katoSmoothingOp` on `degZeroCuspDivisor N R`. -/
def katoSmoothingDegZeroEnd (N : ℕ) [NeZero N] (R : Type*) [CommRing R]
    (c : (ZMod N)ˣ) (c_int : ℤ) : Module.End R (degZeroCuspDivisor N R) :=
  (katoSmoothingOp N R c c_int).restrict (fun _ hD ↦ katoSmoothingOp_mem_degZero c c_int hD)

/-- `(c, d)`-commutativity of Kato's smoothing operators (Kato 2004, *Astérisque* **295**, §1.3). -/
theorem katoSmoothingOp_comm {N : ℕ} [NeZero N] (R : Type*) [CommRing R]
    (c d : (ZMod N)ˣ) (c_int d_int : ℤ) :
    (katoSmoothingOp N R c c_int).comp (katoSmoothingOp N R d d_int) =
      (katoSmoothingOp N R d d_int).comp (katoSmoothingOp N R c c_int) := by
  ext D w
  have hcomm : d⁻¹ • (c⁻¹ • w) = c⁻¹ • (d⁻¹ • w) := by rw [← mul_smul, ← mul_smul, mul_comm]
  simp only [LinearMap.comp_apply, katoSmoothingOp_apply, hcomm]
  ring

end CuspidalDivisorLattice

section LevelReductionAndFibers

/-- Coordinatewise modulo-`N` reduction `(ZMod (N * p))² → (ZMod N)²`. -/
def modPairProj (N p : ℕ) (v : ZMod (N * p) × ZMod (N * p)) : ZMod N × ZMod N :=
  (ZMod.castHom (dvd_mul_right N p) (ZMod N) v.1, ZMod.castHom (dvd_mul_right N p) (ZMod N) v.2)

/-- Modulo-`N` coordinate reduction preserves `IsPrimitiveModPair`. -/
theorem IsPrimitiveModPair.modPairProj {N p : ℕ} {v : ZMod (N * p) × ZMod (N * p)}
    (hv : IsPrimitiveModPair v) : IsPrimitiveModPair (CuspDivisorLattice.modPairProj N p v) := by
  rcases hv with ⟨q, hq⟩
  refine ⟨(ZMod.castHom (dvd_mul_right N p) (ZMod N) q.1,
    ZMod.castHom (dvd_mul_right N p) (ZMod N) q.2), ?_⟩
  dsimp only [CuspDivisorLattice.modPairProj]
  rw [← map_mul, ← map_mul, ← map_add, hq, map_one]

/-- Level-reduction map `PrimCuspVec (N * p) → PrimCuspVec N` for `N, p ≥ 1`. -/
def primCuspProj (N p : ℕ) [NeZero N] [NeZero p] (v : PrimCuspVec (N * p)) : PrimCuspVec N :=
  PrimCuspVec.mk (modPairProj N p v.val) v.property.modPairProj

/-- Underlying coordinate formula for `primCuspProj`. -/
@[scoped simp]
theorem primCuspProj_val (N p : ℕ) [NeZero N] [NeZero p] (v : PrimCuspVec (N * p)) :
    (primCuspProj N p v).val = modPairProj N p v.val := rfl

/-- `primCuspProj N p` maps `stdCuspFst (N * p)` to `stdCuspFst N`. -/
@[scoped simp]
theorem primCuspProj_stdCuspFst (N p : ℕ) [NeZero N] [NeZero p] :
    primCuspProj N p (stdCuspFst (N * p)) = stdCuspFst N :=
  PrimCuspVec.ext (Prod.ext (by simp [primCuspProj_val, modPairProj])
    (by simp [primCuspProj_val, modPairProj]))

/-- `primCuspProj N p` maps `stdCuspSnd (N * p)` to `stdCuspSnd N`. -/
@[scoped simp]
theorem primCuspProj_stdCuspSnd (N p : ℕ) [NeZero N] [NeZero p] :
    primCuspProj N p (stdCuspSnd (N * p)) = stdCuspSnd N :=
  PrimCuspVec.ext (Prod.ext (by simp [primCuspProj_val, modPairProj])
    (by simp [primCuspProj_val, modPairProj]))

/-- `primCuspProj` is equivariant under `SpecialLinearGroup.map` along modulo-`N` reduction. -/
theorem primCuspProj_cuspActSL (N p : ℕ) [NeZero N] [NeZero p] (v : PrimCuspVec (N * p))
    (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (N * p))) :
    primCuspProj N p (cuspActSL v g) =
      cuspActSL (primCuspProj N p v)
        (Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_right N p) (ZMod N)) g) :=
  PrimCuspVec.ext (Prod.ext (by simp [primCuspProj_val, modPairProj, cuspActSL_val, rowMulMat])
    (by simp [primCuspProj_val, modPairProj, cuspActSL_val, rowMulMat]))

/-- `primCuspProj` is equivariant under `ZMod.unitsMap` on central diamond scaling. -/
theorem primCuspProj_units_smul (N p : ℕ) [NeZero N] [NeZero p]
    (u : (ZMod (N * p))ˣ) (v : PrimCuspVec (N * p)) :
    primCuspProj N p (u • v) =
      ZMod.unitsMap (dvd_mul_right N p) u • primCuspProj N p v :=
  PrimCuspVec.ext (Prod.ext
    (by simp [primCuspProj_val, modPairProj, units_smul_val, ZMod.unitsMap_val])
    (by simp [primCuspProj_val, modPairProj, units_smul_val, ZMod.unitsMap_val]))

private lemma sl2_map_castHom_surjective (N p : ℕ) :
    Function.Surjective
      (Matrix.SpecialLinearGroup.map (n := Fin 2)
        (ZMod.castHom (dvd_mul_right N p) (ZMod N))) := by
  intro gN
  rcases Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) gN with ⟨gZ, hgZ⟩
  refine ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (N * p))) gZ, ?_⟩
  have hcomp :
      (ZMod.castHom (dvd_mul_right N p) (ZMod N)).comp (Int.castRingHom (ZMod (N * p))) =
        Int.castRingHom (ZMod N) := RingHom.ext_int _ _
  have hc := fun i j ↦ RingHom.congr_fun hcomp (gZ.1 i j)
  exact Subtype.ext (Matrix.ext fun i j ↦ by rw [← hgZ]; exact hc i j)

/-- For ALL `N, p ≥ 1`, `primCuspProj N p : PrimCuspVec (N * p) → PrimCuspVec N` is surjective. -/
theorem primCuspProj_surjective (N p : ℕ) [NeZero N] [NeZero p] :
    Function.Surjective (primCuspProj N p) := by
  intro w
  rcases cuspActSL_stdCuspFst_surjective N w with ⟨gN, rfl⟩
  rcases sl2_map_castHom_surjective N p gN with ⟨gNp, hgNp⟩
  refine ⟨cuspActSL (stdCuspFst (N * p)) gNp, ?_⟩
  rw [primCuspProj_cuspActSL, primCuspProj_stdCuspFst, hgNp]

/-- Finite fiber of `primCuspProj N p` over `w ∈ PrimCuspVec N`. -/
def primCuspFiber (N p : ℕ) [NeZero N] [NeZero p] (w : PrimCuspVec N) :
    Finset (PrimCuspVec (N * p)) :=
  Finset.univ.filter (fun v ↦ primCuspProj N p v = w)

/-- Membership in `primCuspFiber N p w`. -/
@[scoped simp]
theorem mem_primCuspFiber_iff {N p : ℕ} [NeZero N] [NeZero p]
    {w : PrimCuspVec N} {v : PrimCuspVec (N * p)} :
    v ∈ primCuspFiber N p w ↔ primCuspProj N p v = w :=
  Finset.mem_filter_univ v

/-- All fibers of `primCuspProj N p` have the same cardinality as the fiber over `stdCuspFst N`. -/
theorem card_primCuspFiber_eq_std (N p : ℕ) [NeZero N] [NeZero p] (w : PrimCuspVec N) :
    (primCuspFiber N p w).card = (primCuspFiber N p (stdCuspFst N)).card := by
  rcases cuspActSL_stdCuspFst_surjective N w with ⟨gN, rfl⟩
  rcases sl2_map_castHom_surjective N p gN with ⟨gNp, hgNp⟩
  symm
  refine Finset.card_bij (fun v _ ↦ cuspActSL v gNp) ?_ ?_ ?_
  · intro v hv
    rw [mem_primCuspFiber_iff] at hv ⊢
    rw [primCuspProj_cuspActSL, hv, hgNp]
  · intro _ _ _ _ h
    simpa [cuspActSL_inv_cancel] using congrArg (fun z ↦ cuspActSL z gNp⁻¹) h
  · intro v hv
    rw [mem_primCuspFiber_iff] at hv
    refine ⟨cuspActSL v gNp⁻¹, ?_, by simp [cuspActSL_mul]⟩
    rw [mem_primCuspFiber_iff]
    have hproj := primCuspProj_cuspActSL N p v gNp⁻¹
    rw [map_inv, hgNp, hv, cuspActSL_inv_cancel] at hproj
    exact hproj

/-- Proper pushforward `(ϖ_{N, p})_*` of cuspidal divisors from level `N * p` to level `N`. -/
def cuspPushforward (N p : ℕ) [NeZero N] [NeZero p] (R : Type*) [CommRing R] :
    (PrimCuspVec (N * p) → R) →ₗ[R] (PrimCuspVec N → R) where
  toFun D w := ∑ v ∈ primCuspFiber N p w, D v
  map_add' _ _ := funext (fun _ ↦ Finset.sum_add_distrib)
  map_smul' _ _ := funext (fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum])

/-- Pointwise evaluation formula for `cuspPushforward`. -/
@[scoped simp]
theorem cuspPushforward_apply {N p : ℕ} [NeZero N] [NeZero p] {R : Type*} [CommRing R]
    (D : PrimCuspVec (N * p) → R) (w : PrimCuspVec N) :
    cuspPushforward N p R D w = ∑ v ∈ primCuspFiber N p w, D v := rfl

/-- Pushforward of a point-mass divisor `δ_v` equals `δ_{primCuspProj N p v}`. -/
@[scoped simp]
theorem cuspPushforward_cuspDelta (N p : ℕ) [NeZero N] [NeZero p]
    (R : Type*) [CommRing R] (v : PrimCuspVec (N * p)) :
    cuspPushforward N p R (cuspDelta R v) = cuspDelta R (primCuspProj N p v) := by
  ext w
  rw [cuspPushforward_apply]
  simp only [cuspDelta]
  rw [Finset.sum_ite_eq' (primCuspFiber N p w) v (fun _ ↦ (1 : R))]
  by_cases hw : w = primCuspProj N p v
  · simp [hw, mem_primCuspFiber_iff]
  · simp [hw, mem_primCuspFiber_iff, Ne.symm hw]

/-- Pushforward preserves total cuspidal divisor degree. -/
theorem cuspDivisorDeg_cuspPushforward (N p : ℕ) [NeZero N] [NeZero p] {R : Type*} [CommRing R]
    (D : PrimCuspVec (N * p) → R) :
    cuspDivisorDeg N R (cuspPushforward N p R D) = cuspDivisorDeg (N * p) R D := by
  simp only [cuspDivisorDeg_apply, cuspPushforward_apply, primCuspFiber]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) D

/-- Pushforward maps `degZeroCuspDivisor (N * p) R` into `degZeroCuspDivisor N R`. -/
theorem cuspPushforward_mem_degZero (N p : ℕ) [NeZero N] [NeZero p] {R : Type*} [CommRing R]
    {D : PrimCuspVec (N * p) → R} (hD : D ∈ degZeroCuspDivisor (N * p) R) :
    cuspPushforward N p R D ∈ degZeroCuspDivisor N R := by
  rw [mem_degZeroCuspDivisor_iff] at hD ⊢
  rw [cuspDivisorDeg_cuspPushforward, hD]

/-- Pushforward intertwines `diamondDivisor` along `ZMod.unitsMap (dvd_mul_right N p)`. -/
theorem cuspPushforward_comp_diamondDivisor (N p : ℕ) [NeZero N] [NeZero p]
    (R : Type*) [CommRing R] (u : (ZMod (N * p))ˣ) :
    (cuspPushforward N p R).comp (diamondDivisor (N * p) R u) =
      (diamondDivisor N R (ZMod.unitsMap (dvd_mul_right N p) u)).comp (cuspPushforward N p R) := by
  ext D w
  simp only [LinearMap.comp_apply, cuspPushforward_apply, diamondDivisor_apply]
  refine Finset.sum_bij (fun v _ ↦ u⁻¹ • v) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro v hv
    rw [mem_primCuspFiber_iff] at hv ⊢
    rw [primCuspProj_units_smul, map_inv, hv]
  · intro _ _ _ _ h
    simpa [smul_inv_smul] using congrArg (fun z ↦ u • z) h
  · intro y hy
    rw [mem_primCuspFiber_iff] at hy
    refine ⟨u • y, ?_, inv_smul_smul u y⟩
    rw [mem_primCuspFiber_iff, primCuspProj_units_smul, hy, smul_inv_smul]

/-- Pushforward intertwines Kato's `c`-smoothing operator along `ZMod.unitsMap`. -/
theorem cuspPushforward_comp_katoSmoothingOp (N p : ℕ) [NeZero N] [NeZero p]
    (R : Type*) [CommRing R] (u : (ZMod (N * p))ˣ) (c_int : ℤ) :
    (cuspPushforward N p R).comp (katoSmoothingOp (N * p) R u c_int) =
      (katoSmoothingOp N R (ZMod.unitsMap (dvd_mul_right N p) u) c_int).comp
        (cuspPushforward N p R) := by
  rw [katoSmoothingOp_def, katoSmoothingOp_def, LinearMap.comp_sub, LinearMap.sub_comp,
    LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp,
    cuspPushforward_comp_diamondDivisor]

/-- Pullback `(ϖ_{N, p})^*` of cuspidal divisors from level `N` to level `N * p`. -/
def cuspPullback (N p : ℕ) [NeZero N] [NeZero p] (R : Type*) [CommRing R] :
    (PrimCuspVec N → R) →ₗ[R] (PrimCuspVec (N * p) → R) where
  toFun E v := E (primCuspProj N p v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation formula for `cuspPullback`. -/
@[scoped simp]
theorem cuspPullback_apply {N p : ℕ} [NeZero N] [NeZero p] {R : Type*} [CommRing R]
    (E : PrimCuspVec N → R) (v : PrimCuspVec (N * p)) :
    cuspPullback N p R E v = E (primCuspProj N p v) := rfl

/-- Pullback intertwines `diamondDivisor` along `ZMod.unitsMap (dvd_mul_right N p)`. -/
theorem cuspPullback_comp_diamondDivisor (N p : ℕ) [NeZero N] [NeZero p]
    (R : Type*) [CommRing R] (u : (ZMod (N * p))ˣ) :
    (diamondDivisor (N * p) R u).comp (cuspPullback N p R) =
      (cuspPullback N p R).comp (diamondDivisor N R (ZMod.unitsMap (dvd_mul_right N p) u)) := by
  ext E v
  simp [cuspPullback_apply, diamondDivisor_apply, primCuspProj_units_smul]

/-- Pullback intertwines Kato's `c`-smoothing operator along `ZMod.unitsMap`. -/
theorem cuspPullback_comp_katoSmoothingOp (N p : ℕ) [NeZero N] [NeZero p]
    (R : Type*) [CommRing R] (u : (ZMod (N * p))ˣ) (c_int : ℤ) :
    (katoSmoothingOp (N * p) R u c_int).comp (cuspPullback N p R) =
      (cuspPullback N p R).comp
        (katoSmoothingOp N R (ZMod.unitsMap (dvd_mul_right N p) u) c_int) := by
  rw [katoSmoothingOp_def, katoSmoothingOp_def, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id,
    cuspPullback_comp_diamondDivisor]

/-- Pushforward composed with pullback multiplies `E w` by `(primCuspFiber N p w).card`. -/
theorem cuspPushforward_cuspPullback_apply (N p : ℕ) [NeZero N] [NeZero p]
    {R : Type*} [CommRing R] (E : PrimCuspVec N → R) (w : PrimCuspVec N) :
    cuspPushforward N p R (cuspPullback N p R E) w = ((primCuspFiber N p w).card : R) * E w := by
  rw [cuspPushforward_apply]
  have hconst : ∀ v ∈ primCuspFiber N p w, cuspPullback N p R E v = E w :=
    fun v hv ↦ by rw [cuspPullback_apply, mem_primCuspFiber_iff.mp hv]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Total degree of `cuspPullback N p R E` equals fiber size times `cuspDivisorDeg N R E`. -/
theorem cuspDivisorDeg_cuspPullback (N p : ℕ) [NeZero N] [NeZero p] {R : Type*} [CommRing R]
    (E : PrimCuspVec N → R) :
    cuspDivisorDeg (N * p) R (cuspPullback N p R E) =
      ((primCuspFiber N p (stdCuspFst N)).card : R) * cuspDivisorDeg N R E := by
  rw [← cuspDivisorDeg_cuspPushforward N p (cuspPullback N p R E)]
  simp only [cuspDivisorDeg_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  rw [cuspPushforward_cuspPullback_apply, card_primCuspFiber_eq_std N p w]

/-- Pullback preserves degree-zero cuspidal divisors for all `N, p ≥ 1`. -/
theorem cuspPullback_mem_degZero (N p : ℕ) [NeZero N] [NeZero p] {R : Type*} [CommRing R]
    {E : PrimCuspVec N → R} (hE : E ∈ degZeroCuspDivisor N R) :
    cuspPullback N p R E ∈ degZeroCuspDivisor (N * p) R := by
  rw [mem_degZeroCuspDivisor_iff] at hE ⊢
  rw [cuspDivisorDeg_cuspPullback, hE, mul_zero]

private lemma mulCastHom_sq_eq_zero {N p : ℕ} (hdvd : p ∣ N) (x : ZMod p) :
    (ZMod.mulCastHom N (mul_comm p N) x) * (ZMod.mulCastHom N (mul_comm p N) x) = 0 := by
  rw [ZMod.mulCastHom_apply]
  have hNN : ((N * N : ℕ) : ZMod (N * p)) = 0 :=
    (ZMod.natCast_eq_zero_iff (N * N) (N * p)).mpr (mul_dvd_mul_left N hdvd)
  calc
    (x.cast : ZMod (N * p)) * N * ((x.cast : ZMod (N * p)) * N)
      = (x.cast : ZMod (N * p)) * (x.cast : ZMod (N * p)) * ((N * N : ℕ) : ZMod (N * p)) := by
          push_cast
          ring
    _ = 0 := by rw [hNN, mul_zero]

/-- In the ramified case `p ∣ N`, `{ v // primCuspProj N p v = stdCuspFst N }` is in bijection
with `ZMod p × ZMod p` via `(x, y) ↦ (1 + N x̃, N ỹ)`. -/
noncomputable def ramifiedStdFiberEquiv (N p : ℕ) [NeZero N] [NeZero p] (hdvd : p ∣ N) :
    ZMod p × ZMod p ≃ { v : PrimCuspVec (N * p) // primCuspProj N p v = stdCuspFst N } :=
  Equiv.ofBijective
    (fun xy : ZMod p × ZMod p ↦
      let δx := ZMod.mulCastHom N (mul_comm p N) xy.1
      let δy := ZMod.mulCastHom N (mul_comm p N) xy.2
      ⟨PrimCuspVec.mk (1 + δx, δy) ⟨(1 - δx, 0),
          by linear_combination -(mulCastHom_sq_eq_zero hdvd xy.1)⟩,
        PrimCuspVec.ext (Prod.ext
          (by
            change ZMod.castHom (dvd_mul_right N p) (ZMod N) (1 + δx) = 1
            rw [map_add, map_one, ZMod.castHom_mulCastHom N (mul_comm p N) xy.1, add_zero])
          (ZMod.castHom_mulCastHom N (mul_comm p N) xy.2))⟩)
    (by
      have hinj := ZMod.mulCastHom_injective N (mul_comm p N) (NeZero.ne N)
      refine ⟨fun xy₁ xy₂ h ↦ ?_, fun v ↦ ?_⟩
      · have hp := congrArg
          (fun z : { v : PrimCuspVec (N * p) // primCuspProj N p v = stdCuspFst N } ↦ z.1.val) h
        exact Prod.ext (hinj (add_left_cancel (congrArg Prod.fst hp)))
          (hinj (congrArg Prod.snd hp))
      · have hfst : ZMod.castHom (dvd_mul_right N p) (ZMod N) v.1.val.1 = 1 :=
          congrArg (fun z : PrimCuspVec N ↦ z.val.1) v.2
        have hsnd : ZMod.castHom (dvd_mul_right N p) (ZMod N) v.1.val.2 = 0 :=
          congrArg (fun z : PrimCuspVec N ↦ z.val.2) v.2
        have hv1 : ZMod.castHom (dvd_mul_right N p) (ZMod N) (v.1.val.1 - 1) = 0 := by
          rw [map_sub, map_one, hfst, sub_self]
        rcases (ZMod.exact_mulCastHom_castHom N (mul_comm p N) (v.1.val.1 - 1)).mp hv1 with ⟨x, hx⟩
        rcases (ZMod.exact_mulCastHom_castHom N (mul_comm p N) v.1.val.2).mp hsnd with ⟨y, hy⟩
        refine ⟨(x, y), Subtype.ext (PrimCuspVec.ext (Prod.ext ?_ hy))⟩
        change 1 + ZMod.mulCastHom N (mul_comm p N) x = v.1.val.1
        rw [hx]
        ring)

/-- When `p ∣ N`, every fiber of `primCuspProj N p` has exact cardinality `p ^ 2`. -/
theorem card_primCuspFiber_of_dvd {N p : ℕ} [NeZero N] [NeZero p]
    (hdvd : p ∣ N) (w : PrimCuspVec N) : (primCuspFiber N p w).card = p ^ 2 := by
  rw [card_primCuspFiber_eq_std N p w, primCuspFiber, ← Fintype.card_subtype]
  rw [← Fintype.card_congr (ramifiedStdFiberEquiv N p hdvd), Fintype.card_prod, ZMod.card, sq]

/-- When `p ∣ N`, `Fintype.card (PrimCuspVec (N * p)) = p ^ 2 * Fintype.card (PrimCuspVec N)`. -/
theorem card_primCuspVec_mul_of_dvd {N p : ℕ} [NeZero N] [NeZero p] (hdvd : p ∣ N) :
    Fintype.card (PrimCuspVec (N * p)) = p ^ 2 * Fintype.card (PrimCuspVec N) := by
  have hpart :=
    Finset.card_eq_sum_card_fiberwise (f := primCuspProj N p) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hpart
  rw [hpart]
  have hconst :
      ∀ w ∈ (Finset.univ : Finset (PrimCuspVec N)),
        (Finset.univ.filter (fun v ↦ primCuspProj N p v = w)).card = p ^ 2 :=
    fun w _ ↦ card_primCuspFiber_of_dvd hdvd w
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- When `p ∣ N`, pushforward followed by pullback equals `(p ^ 2 : R) • LinearMap.id`. -/
theorem cuspPushforward_comp_cuspPullback_of_dvd {N p : ℕ} [NeZero N] [NeZero p]
    (hdvd : p ∣ N) (R : Type*) [CommRing R] :
    (cuspPushforward N p R).comp (cuspPullback N p R) = (p ^ 2 : R) • LinearMap.id := by
  ext E w
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [cuspPushforward_cuspPullback_apply, card_primCuspFiber_of_dvd hdvd w, Nat.cast_pow]

/-- Chinese Remainder equivalence `PrimCuspVec (N * m) ≃ PrimCuspVec N × PrimCuspVec m` for
coprime moduli `N` and `m`. -/
def coprimePrimCuspEquiv {N m : ℕ} [NeZero N] [NeZero m] (hcop : N.Coprime m) :
    PrimCuspVec (N * m) ≃ PrimCuspVec N × PrimCuspVec m where
  toFun v :=
    let e := ZMod.chineseRemainder hcop
    (PrimCuspVec.mk ((e v.val.1).1, (e v.val.2).1) (by
      rcases v.property with ⟨q, hq⟩
      refine ⟨((e q.1).1, (e q.2).1), ?_⟩
      simpa only [map_add, map_mul, map_one, Prod.fst_add, Prod.fst_mul, Prod.fst_one]
        using congrArg (fun z ↦ (e z).1) hq),
     PrimCuspVec.mk ((e v.val.1).2, (e v.val.2).2) (by
      rcases v.property with ⟨q, hq⟩
      refine ⟨((e q.1).2, (e q.2).2), ?_⟩
      simpa only [map_add, map_mul, map_one, Prod.snd_add, Prod.snd_mul, Prod.snd_one]
        using congrArg (fun z ↦ (e z).2) hq))
  invFun vw :=
    let e := ZMod.chineseRemainder hcop
    PrimCuspVec.mk (e.symm (vw.1.val.1, vw.2.val.1), e.symm (vw.1.val.2, vw.2.val.2)) (by
      rcases vw.1.property with ⟨q₁, hq₁⟩
      rcases vw.2.property with ⟨q₂, hq₂⟩
      refine ⟨(e.symm (q₁.1, q₂.1), e.symm (q₁.2, q₂.2)), e.injective (Prod.ext ?_ ?_)⟩
      · simp only [map_add, map_mul, map_one, RingEquiv.apply_symm_apply, Prod.fst_add,
          Prod.fst_mul, Prod.fst_one]
        exact hq₁
      · simp only [map_add, map_mul, map_one, RingEquiv.apply_symm_apply, Prod.snd_add,
          Prod.snd_mul, Prod.snd_one]
        exact hq₂)
  left_inv v :=
    PrimCuspVec.ext (Prod.ext
      ((ZMod.chineseRemainder hcop).symm_apply_apply v.val.1)
      ((ZMod.chineseRemainder hcop).symm_apply_apply v.val.2))
  right_inv vw := by
    rcases vw with ⟨v₁, v₂⟩
    apply Prod.ext
    · apply PrimCuspVec.ext
      simp only [PrimCuspVec.val, PrimCuspVec.mk, RingEquiv.apply_symm_apply, Prod.mk.eta]
    · apply PrimCuspVec.ext
      simp only [PrimCuspVec.val, PrimCuspVec.mk, RingEquiv.apply_symm_apply, Prod.mk.eta]

/-- Under `coprimePrimCuspEquiv`, the first component coincides with `primCuspProj N m`. -/
theorem coprimePrimCuspEquiv_fst {N m : ℕ} [NeZero N] [NeZero m]
    (hcop : N.Coprime m) (v : PrimCuspVec (N * m)) :
    (coprimePrimCuspEquiv hcop v).1 = primCuspProj N m v := by
  apply PrimCuspVec.ext
  have hhom :
      (RingHom.fst (ZMod N) (ZMod m)).comp (ZMod.chineseRemainder hcop).toRingHom =
        ZMod.castHom (dvd_mul_right N m) (ZMod N) := RingHom.ext_zmod _ _
  exact Prod.ext (RingHom.congr_fun hhom v.val.1) (RingHom.congr_fun hhom v.val.2)

/-- In the unramified prime case (`p` prime, `¬ p ∣ N`), every fiber of `primCuspProj N p` has
exact cardinality `p ^ 2 - 1`. -/
theorem card_primCuspFiber_of_prime_not_dvd {N p : ℕ} [NeZero N] [Fact p.Prime]
    (hndvd : ¬ p ∣ N) (w : PrimCuspVec N) : (primCuspFiber N p w).card = p ^ 2 - 1 := by
  have hcop : N.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd).symm
  rw [primCuspFiber, ← Fintype.card_subtype]
  let efib : { v : PrimCuspVec (N * p) // primCuspProj N p v = w } ≃ PrimCuspVec p :=
    { toFun := fun v ↦ (coprimePrimCuspEquiv hcop v.1).2
      invFun := fun u ↦
        ⟨(coprimePrimCuspEquiv hcop).symm (w, u), by
          rw [← coprimePrimCuspEquiv_fst hcop]
          simp⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        have h1 : (coprimePrimCuspEquiv hcop v.1).1 = w := by
          rw [coprimePrimCuspEquiv_fst hcop, v.2]
        have hp : (w, (coprimePrimCuspEquiv hcop v.1).2) = coprimePrimCuspEquiv hcop v.1 :=
          Prod.ext h1.symm rfl
        exact (congrArg (coprimePrimCuspEquiv hcop).symm hp).trans
          ((coprimePrimCuspEquiv hcop).symm_apply_apply v.1)
      right_inv := fun u ↦ by simp }
  rw [Fintype.card_congr efib]
  exact card_primCuspVec_prime p

/-- When `p` is prime and `¬ p ∣ N`,
`Fintype.card (PrimCuspVec (N * p)) = (p ^ 2 - 1) * Fintype.card (PrimCuspVec N)`. -/
theorem card_primCuspVec_mul_of_prime_not_dvd {N p : ℕ} [NeZero N] [Fact p.Prime]
    (hndvd : ¬ p ∣ N) :
    Fintype.card (PrimCuspVec (N * p)) = (p ^ 2 - 1) * Fintype.card (PrimCuspVec N) := by
  have hcop : N.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd).symm
  rw [Fintype.card_congr (coprimePrimCuspEquiv hcop), Fintype.card_prod,
    card_primCuspVec_prime p, mul_comm]

/-- When `p` is prime and `¬ p ∣ N`, pushforward followed by pullback equals
`((p ^ 2 - 1 : ℕ) : R) • LinearMap.id`. -/
theorem cuspPushforward_comp_cuspPullback_of_prime_not_dvd {N p : ℕ} [NeZero N] [Fact p.Prime]
    (hndvd : ¬ p ∣ N) (R : Type*) [CommRing R] :
    (cuspPushforward N p R).comp (cuspPullback N p R) =
      ((p ^ 2 - 1 : ℕ) : R) • LinearMap.id := by
  ext E w
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [cuspPushforward_cuspPullback_apply, card_primCuspFiber_of_prime_not_dvd hndvd w]

end LevelReductionAndFibers

section ConcreteProducersAndSharpness

/-- Equivalence of `PrimCuspVec` across equal moduli `m = n`. -/
def primCuspCongr {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) : PrimCuspVec m ≃ PrimCuspVec n :=
  h ▸ Equiv.refl (PrimCuspVec m)

/-- At prime level `N = 5`, there are exactly `24` primitive cusp vectors. -/
theorem card_primCuspVec_five : Fintype.card (PrimCuspVec 5) = 24 :=
  @card_primCuspVec_prime 5 ⟨by decide⟩

/-- Explicit Bézout producer witnessing `(2, 3) ∈ PrimCuspVec 5` via `(-1) * 2 + 1 * 3 = 1`. -/
theorem isPrimitiveModPair_five_two_three : IsPrimitiveModPair ((2, 3) : ZMod 5 × ZMod 5) :=
  ⟨(-1, 1), by decide⟩

/-- Concrete primitive cusp vector `(2, 3)` at prime level `5`. -/
def primCuspFiveTwoThree : PrimCuspVec 5 :=
  PrimCuspVec.mk (2, 3) isPrimitiveModPair_five_two_three

/-- Standard inversion generator `S = [[0, -1], [1, 0]]` in `SL(2, ZMod 5)`. -/
def slFiveS : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  unimodularCuspMatrix (0 : ZMod 5) (-1) 0 (-1) (by decide)

/-- Standard translation generator `T = [[1, 1], [0, 1]]` in `SL(2, ZMod 5)`. -/
def slFiveT : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  unimodularCuspMatrix (1 : ZMod 5) 1 1 0 (by decide)

/-- Explicit non-commutativity `S * T ≠ T * S` in `SL(2, ZMod 5)`. -/
theorem slFiveS_mul_slFiveT_ne_comm : slFiveS * slFiveT ≠ slFiveT * slFiveS :=
  fun h ↦ absurd
    (congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) ↦ g.val 0 0) h) (by decide)

/-- Matrix `[[2, 3], [-1, -1]] ∈ SL(2, ZMod 5)` transporting `e₁ = (1, 0)` to `(2, 3)`. -/
def slFiveTransportTwoThree : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) :=
  unimodularCuspMatrix (2 : ZMod 5) 3 (-1) 1 (by decide)

/-- Explicit `SL(2, ZMod 5)` orbit realization transporting `stdCuspFst 5` to `(2, 3)`. -/
theorem cuspActSL_five_transport_two_three :
    cuspActSL (stdCuspFst 5) slFiveTransportTwoThree = primCuspFiveTwoThree :=
  cuspActSL_stdCuspFst_unimodular primCuspFiveTwoThree (-1) 1 (by decide)

/-- Concrete unit `2 ∈ (ZMod 5)ˣ` with inverse `3` modulo `5`. -/
def unitTwoModFive : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- Concrete degree-zero cuspidal divisor `δ_{(1, 0)} - δ_{(0, 1)}` at level `5` over `ℤ`. -/
def concreteDegZeroFive : PrimCuspVec 5 → ℤ :=
  cuspDelta ℤ (stdCuspFst 5) - cuspDelta ℤ (stdCuspSnd 5)

/-- `concreteDegZeroFive` is a nonzero element of `degZeroCuspDivisor 5 ℤ`. -/
theorem concreteDegZeroFive_mem :
    concreteDegZeroFive ∈ degZeroCuspDivisor 5 ℤ ∧ concreteDegZeroFive ≠ 0 := by
  refine ⟨cuspDelta_sub_cuspDelta_mem_degZero ℤ (stdCuspFst 5) (stdCuspSnd 5), fun hz ↦ ?_⟩
  have hval : concreteDegZeroFive (stdCuspFst 5) = 0 := congrFun hz (stdCuspFst 5)
  have hne : stdCuspFst 5 ≠ stdCuspSnd 5 := @stdCuspFst_ne_stdCuspSnd 5 ⟨by decide⟩ _
  simp only [concreteDegZeroFive, Pi.sub_apply, cuspDelta_apply_self,
    cuspDelta_apply_of_ne ℤ hne, sub_zero, one_ne_zero] at hval

/-- Concrete Kato `2`-smoothed cuspidal divisor `S_{2, 2}(δ_{(1, 0)} - δ_{(0, 1)})` at level `5`. -/
def concreteSmoothedFive : PrimCuspVec 5 → ℤ :=
  katoSmoothingOp 5 ℤ unitTwoModFive 2 concreteDegZeroFive

/-- `concreteSmoothedFive` is a nonzero element of `degZeroCuspDivisor 5 ℤ`. -/
theorem concreteSmoothedFive_mem :
    concreteSmoothedFive ∈ degZeroCuspDivisor 5 ℤ ∧ concreteSmoothedFive ≠ 0 := by
  refine ⟨katoSmoothingOp_mem_degZero unitTwoModFive 2 concreteDegZeroFive_mem.1, fun hz ↦ ?_⟩
  have hval : concreteSmoothedFive (stdCuspFst 5) = 0 := congrFun hz (stdCuspFst 5)
  have hne12 : stdCuspFst 5 ≠ stdCuspSnd 5 := @stdCuspFst_ne_stdCuspSnd 5 ⟨by decide⟩ _
  have hne_inv1 : unitTwoModFive⁻¹ • stdCuspFst 5 ≠ stdCuspFst 5 :=
    fun h ↦ absurd (congrArg (fun v : PrimCuspVec 5 ↦ v.val.1) h) (by decide)
  have hne_inv2 : unitTwoModFive⁻¹ • stdCuspFst 5 ≠ stdCuspSnd 5 :=
    fun h ↦ absurd (congrArg (fun v : PrimCuspVec 5 ↦ v.val.1) h) (by decide)
  simp only [concreteSmoothedFive, katoSmoothingOp_apply, concreteDegZeroFive, Pi.sub_apply,
    cuspDelta_apply_self, cuspDelta_apply_of_ne ℤ hne12, cuspDelta_apply_of_ne ℤ hne_inv1,
    cuspDelta_apply_of_ne ℤ hne_inv2] at hval
  exact absurd hval (by decide)

/-- At prime level `N = 3`, there are `8` primitive cusp vectors. -/
theorem card_primCuspVec_three : Fintype.card (PrimCuspVec 3) = 8 :=
  @card_primCuspVec_prime 3 ⟨by decide⟩

/-- At ramified prime-square level `N = 9`, there are `72` primitive cusp vectors. -/
theorem card_primCuspVec_nine : Fintype.card (PrimCuspVec 9) = 72 := by
  rw [Fintype.card_congr (primCuspCongr (rfl : 9 = 3 * 3))]
  rw [card_primCuspVec_mul_of_dvd (dvd_refl 3), card_primCuspVec_three]
  rfl

/-- Every fiber of the ramified level projection `PrimCuspVec (3 * 3) → PrimCuspVec 3` has
cardinality `9`. -/
theorem card_primCuspFiber_three_three (w : PrimCuspVec 3) : (primCuspFiber 3 3 w).card = 9 :=
  card_primCuspFiber_of_dvd (dvd_refl 3) w

/-- At prime level `N = 2`, there are `3` primitive cusp vectors. -/
theorem card_primCuspVec_two : Fintype.card (PrimCuspVec 2) = 3 :=
  @card_primCuspVec_prime 2 ⟨by decide⟩

/-- At composite unramified level `N = 6`, there are `24` primitive cusp vectors. -/
theorem card_primCuspVec_six : Fintype.card (PrimCuspVec 6) = 24 := by
  rw [Fintype.card_congr (primCuspCongr (rfl : 6 = 2 * 3))]
  have hfib := @card_primCuspVec_mul_of_prime_not_dvd 2 3 _ ⟨by decide⟩ (by decide)
  rw [hfib, card_primCuspVec_two]
  rfl

/-- Every fiber of the unramified level projection `PrimCuspVec (2 * 3) → PrimCuspVec 2` has
cardinality `8`. -/
theorem card_primCuspFiber_two_three (w : PrimCuspVec 2) : (primCuspFiber 2 3 w).card = 8 :=
  @card_primCuspFiber_of_prime_not_dvd 2 3 _ ⟨by decide⟩ (by decide) w

/-- At composite level `N = 6`, `(2, 3)` is primitive via `(-1) * 2 + 1 * 3 = 1`. -/
theorem isPrimitiveModPair_six_two_three : IsPrimitiveModPair ((2, 3) : ZMod 6 × ZMod 6) :=
  ⟨(-1, 1), by decide⟩

/-- Concrete composite-level primitive cusp vector `(2, 3) ∈ PrimCuspVec 6`. -/
def primCuspSixTwoThree : PrimCuspVec 6 :=
  PrimCuspVec.mk (2, 3) isPrimitiveModPair_six_two_three

/-- Neither coordinate of `primCuspSixTwoThree = (2, 3) ∈ PrimCuspVec 6` is a unit in `ZMod 6`. -/
theorem not_isUnit_coords_primCuspSixTwoThree :
    ¬ IsUnit primCuspSixTwoThree.fst ∧ ¬ IsUnit primCuspSixTwoThree.snd := by
  have hnot : ∀ a b : ZMod 6, b ≠ 0 → a * b = 0 → ¬ IsUnit a := by
    rintro a b hb hab ⟨u, rfl⟩
    exact hb (by rw [← one_mul b, ← Units.inv_mul u, mul_assoc, hab, mul_zero])
  exact ⟨hnot 2 3 (by decide) (by decide), hnot 3 2 (by decide) (by decide)⟩

/-- **Sharpness 1 (Composite-level failure of the nonzero criterion)**: at composite level
`N = 6`, the pair `(2, 4)` is nonzero in `(ZMod 6)²`, yet `¬ IsPrimitiveModPair (2, 4)`. -/
theorem not_isPrimitiveModPair_six_two_four :
    ((2, 4) : ZMod 6 × ZMod 6) ≠ 0 ∧ ¬ IsPrimitiveModPair ((2, 4) : ZMod 6 × ZMod 6) := by
  refine ⟨by decide, fun ⟨p, hp⟩ ↦ ?_⟩
  have hmul : (3 : ZMod 6) * (p.1 * 2 + p.2 * 4) = 3 := by rw [hp, mul_one]
  have hzero : (3 : ZMod 6) * (p.1 * 2 + p.2 * 4) = 0 := by
    have h6 : (6 : ZMod 6) = 0 := by decide
    calc
      (3 : ZMod 6) * (p.1 * 2 + p.2 * 4) = (p.1 + 2 * p.2) * (6 : ZMod 6) := by ring
      _ = 0 := by rw [h6, mul_zero]
  exact absurd (hmul.symm.trans hzero) (by decide)

/-- **Sharpness 2 (Non-membership of single cusp basis divisors in degree zero)**: over any
nontrivial commutative ring `R`, `δ_{e₁}` does not belong to `degZeroCuspDivisor N R`. -/
theorem cuspDelta_stdCuspFst_not_mem_degZero (N : ℕ) [NeZero N] (R : Type*) [CommRing R]
    [Nontrivial R] : cuspDelta R (stdCuspFst N) ∉ degZeroCuspDivisor N R := by
  rw [mem_degZeroCuspDivisor_iff, cuspDivisorDeg_cuspDelta]
  exact one_ne_zero

/-- Concrete level-`5` integer specialization of `cuspDelta_stdCuspFst_not_mem_degZero`. -/
theorem cuspDelta_stdCuspFst_five_int_not_mem_degZero :
    cuspDelta ℤ (stdCuspFst 5) ∉ degZeroCuspDivisor 5 ℤ :=
  cuspDelta_stdCuspFst_not_mem_degZero 5 ℤ

/-- **Sharpness 3 (Non-vanishing degree of `c`-smoothed single cusp divisor)**: applying Kato's
`2`-smoothing operator `katoSmoothingOp 5 ℤ unitTwoModFive 2` to `δ_{e₁}` lies outside
`degZeroCuspDivisor 5 ℤ`. -/
theorem katoSmoothingOp_cuspDelta_five_not_mem_degZero :
    katoSmoothingOp 5 ℤ unitTwoModFive 2 (cuspDelta ℤ (stdCuspFst 5)) ∉
      degZeroCuspDivisor 5 ℤ := by
  rw [mem_degZeroCuspDivisor_iff, cuspDivisorDeg_katoSmoothingOp, cuspDivisorDeg_cuspDelta]
  decide

end ConcreteProducersAndSharpness

end NumberTheory.Iwasawa.KatoSyntomic.CuspDivisorLattice
