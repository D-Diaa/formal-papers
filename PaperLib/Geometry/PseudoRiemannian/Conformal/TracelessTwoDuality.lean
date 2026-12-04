module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duality and Endomorphism Algebra of Symmetric Trace-Free Two-Tensors in Dimension Two

Algebraic theory of the two-dimensional module `SymmTraceless2 K` of symmetric trace-free `2 × 2`
matrices over a commutative ring or field `K`, together with its planar Hodge rotation `hodgeStar`,
canonical reflection `reflDiag`, Frobenius pairing `frobeniusBilin`, orthonormal basis
`(basisCross, basisDiag)` over `ℝ`, and four-parameter endomorphism family
`endoFour α β γ δ = α • id + β • hodgeStar + γ • reflDiag + δ • (hodgeStar ∘ₗ reflDiag)`.

## Main declarations

- `TracelessTwoPlane.SymmTraceless2`, `TracelessTwoPlane.SymmTraceless2.mkDiagOff`,
  `TracelessTwoPlane.SymmTraceless2.eq_mkDiagOff`, `TracelessTwoPlane.frobeniusBilin`:
  symmetric trace-free `2 × 2` tensors and their Frobenius bilinear pairing.
- `TracelessTwoPlane.hodgeStar`, `TracelessTwoPlane.hodgeStar_hodgeStar`,
  `TracelessTwoPlane.frobeniusBilin_hodgeStar_left`,
  `TracelessTwoPlane.frobeniusBilin_hodgeStar_self`,
  `TracelessTwoPlane.frobeniusBilin_hodgeStar_right_self`:
  planar Hodge duality `⋆`, skew-symmetry, complex-structure identity `⋆² = -id`, and isometry.
- `TracelessTwoPlane.linCombDual`, `TracelessTwoPlane.linCombDualInv`,
  `TracelessTwoPlane.existsUnique_linCombDual`, `TracelessTwoPlane.eq_zero_iff_linCombDual`:
  invertibility and uniqueness of `u • id + v • ⋆` whenever `u ^ 2 + v ^ 2 ≠ 0`.
- `TracelessTwoPlane.reflDiag`, `TracelessTwoPlane.hodgeStar_comp_reflDiag_add`,
  `TracelessTwoPlane.endoFour`, `TracelessTwoPlane.endoFourInv`,
  `TracelessTwoPlane.endoFour_comp_endoFourInv`, `TracelessTwoPlane.endoFourInv_comp_endoFour`,
  `TracelessTwoPlane.isUnit_endoFour_iff`, `TracelessTwoPlane.ker_endoFour_eq_span_pair`,
  `TracelessTwoPlane.ker_endoFour_eq_span_single`,
  `TracelessTwoPlane.range_endoFour_eq_span_single`,
  `TracelessTwoPlane.basisCross`, `TracelessTwoPlane.basisDiag`,
  `TracelessTwoPlane.endoFour_one_zero_one_zero_single_gen_zero`:
  anticommutation `{⋆, σ} = 0`, explicit inverse of `α id + β ⋆ + γ σ + δ (⋆σ)` when
  `α² + β² - γ² - δ² ≠ 0`, kernel/image spans on the null cone `α² + β² = γ² + δ²`, and sharpness
  of the nonvanishing-generator condition at `(α, β, γ, δ) = (1, 0, 1, 0)`.
-/

public section

noncomputable section

namespace TracelessTwoPlane

/-! ### 1. Symmetric Trace-Free `2 × 2` Tensors and Planar Hodge Rotation -/

section CommRing

/-- The module of **symmetric trace-free `2 × 2` matrices** over a commutative ring `K`, modeling
symmetric trace-free bilinear forms on an oriented Euclidean two-plane. -/
@[ext]
structure SymmTraceless2 (K : Type*) [CommRing K] where
  /-- Underlying `2 × 2` matrix of components. -/
  mat : Matrix (Fin 2) (Fin 2) K
  /-- Off-diagonal symmetry `mat 0 1 = mat 1 0`. -/
  symm_off : mat 0 1 = mat 1 0
  /-- Vanishing trace `mat 0 0 + mat 1 1 = 0`. -/
  trace_zero : mat 0 0 + mat 1 1 = 0

variable {K : Type*} [CommRing K]

namespace SymmTraceless2

/-- Coercion from `SymmTraceless2 K` to `Matrix (Fin 2) (Fin 2) K`. -/
instance instCoeOutMatrix : CoeOut (SymmTraceless2 K) (Matrix (Fin 2) (Fin 2) K) where
  coe := SymmTraceless2.mat

/-- Entry `(1, 1)` of a symmetric trace-free `2 × 2` tensor equals `-mat 0 0`. -/
@[simp, grind =]
theorem mat_one_one (q : SymmTraceless2 K) : q.mat 1 1 = -q.mat 0 0 :=
  eq_neg_of_add_eq_zero_right q.trace_zero

/-- Entry `(1, 0)` of a symmetric trace-free `2 × 2` tensor equals `mat 0 1`. -/
@[simp, grind =]
theorem mat_one_zero (q : SymmTraceless2 K) : q.mat 1 0 = q.mat 0 1 :=
  q.symm_off.symm

/-- Two elements of `SymmTraceless2 K` are equal iff their `(0, 0)` and `(0, 1)` entries agree. -/
theorem ext_iff_entries {q q' : SymmTraceless2 K} :
    q = q' ↔ q.mat 0 0 = q'.mat 0 0 ∧ q.mat 0 1 = q'.mat 0 1 := by
  refine ⟨fun h ↦ ⟨by rw [h], by rw [h]⟩, fun ⟨h00, h01⟩ ↦ SymmTraceless2.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01]

/-- Canonical constructor of a symmetric trace-free `2 × 2` tensor from its `(0, 0)` entry `a` and
`(0, 1)` entry `b`. -/
def mkDiagOff (a b : K) : SymmTraceless2 K where
  mat := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else -a)
  symm_off := by simp
  trace_zero := by simp

theorem mkDiagOff_def (a b : K) :
    (mkDiagOff a b).mat = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else -a) := by rfl

@[simp, grind =]
theorem mkDiagOff_zero_zero (a b : K) : (mkDiagOff a b).mat 0 0 = a := by rfl

@[simp, grind =]
theorem mkDiagOff_zero_one (a b : K) : (mkDiagOff a b).mat 0 1 = b := by rfl

/-- Every `q : SymmTraceless2 K` equals `mkDiagOff (q.mat 0 0) (q.mat 0 1)`. -/
theorem eq_mkDiagOff (q : SymmTraceless2 K) : q = mkDiagOff (q.mat 0 0) (q.mat 0 1) := by
  rw [ext_iff_entries]
  exact ⟨(mkDiagOff_zero_zero _ _).symm, (mkDiagOff_zero_one _ _).symm⟩

/-- Zero element of `SymmTraceless2 K`. -/
instance instZero : Zero (SymmTraceless2 K) where
  zero := ⟨0, rfl, add_zero 0⟩

@[simp] theorem zero_mat : (0 : SymmTraceless2 K).mat = 0 := by rfl

/-- Addition on `SymmTraceless2 K`. -/
instance instAdd : Add (SymmTraceless2 K) where
  add p q := ⟨p.mat + q.mat, by
    rw [Matrix.add_apply, Matrix.add_apply, p.symm_off, q.symm_off], by
    rw [Matrix.add_apply, Matrix.add_apply]
    linear_combination p.trace_zero + q.trace_zero⟩

@[simp] theorem add_mat (p q : SymmTraceless2 K) : (p + q).mat = p.mat + q.mat := by rfl

/-- Negation on `SymmTraceless2 K`. -/
instance instNeg : Neg (SymmTraceless2 K) where
  neg p := ⟨-p.mat, by rw [Matrix.neg_apply, Matrix.neg_apply, p.symm_off], by
    rw [Matrix.neg_apply, Matrix.neg_apply]
    linear_combination -p.trace_zero⟩

@[simp] theorem neg_mat (p : SymmTraceless2 K) : (-p).mat = -p.mat := by rfl

/-- Subtraction on `SymmTraceless2 K`. -/
instance instSub : Sub (SymmTraceless2 K) where
  sub p q := ⟨p.mat - q.mat, by
    rw [Matrix.sub_apply, Matrix.sub_apply, p.symm_off, q.symm_off], by
    rw [Matrix.sub_apply, Matrix.sub_apply]
    linear_combination p.trace_zero - q.trace_zero⟩

@[simp] theorem sub_mat (p q : SymmTraceless2 K) : (p - q).mat = p.mat - q.mat := by rfl

/-- Scalar multiplication on `SymmTraceless2 K` over any ring acting compatibly. -/
instance instSMul {R : Type*} [Semiring R] [Module R K] : SMul R (SymmTraceless2 K) where
  smul r p := ⟨r • p.mat, by
    rw [Matrix.smul_apply, Matrix.smul_apply, p.symm_off], by
    rw [Matrix.smul_apply, Matrix.smul_apply, ← smul_add, p.trace_zero, smul_zero]⟩

@[simp] theorem smul_mat {R : Type*} [Semiring R] [Module R K] (r : R) (p : SymmTraceless2 K) :
    (r • p).mat = r • p.mat := by rfl

/-- Additive commutative group structure on `SymmTraceless2 K`. -/
instance instAddCommGroup : AddCommGroup (SymmTraceless2 K) where
  add_assoc a b c := SymmTraceless2.ext (add_assoc a.mat b.mat c.mat)
  zero_add a := SymmTraceless2.ext (zero_add a.mat)
  add_zero a := SymmTraceless2.ext (add_zero a.mat)
  nsmul n a := n • a
  nsmul_zero a := SymmTraceless2.ext (zero_smul ℕ a.mat)
  nsmul_succ n a := SymmTraceless2.ext (succ_nsmul a.mat n)
  zsmul z a := z • a
  zsmul_zero' a := SymmTraceless2.ext (zero_smul ℤ a.mat)
  zsmul_succ' n a := SymmTraceless2.ext (SubNegMonoid.zsmul_succ' n a.mat)
  zsmul_neg' n a := SymmTraceless2.ext (SubNegMonoid.zsmul_neg' n a.mat)
  neg_add_cancel a := SymmTraceless2.ext (neg_add_cancel a.mat)
  add_comm a b := SymmTraceless2.ext (add_comm a.mat b.mat)
  sub_eq_add_neg a b := SymmTraceless2.ext (sub_eq_add_neg a.mat b.mat)

/-- `K`-module structure on `SymmTraceless2 K`. -/
instance instModule : Module K (SymmTraceless2 K) where
  one_smul a := SymmTraceless2.ext (one_smul K a.mat)
  mul_smul r s a := SymmTraceless2.ext (mul_smul r s a.mat)
  smul_zero r := SymmTraceless2.ext (smul_zero r)
  smul_add r a b := SymmTraceless2.ext (smul_add r a.mat b.mat)
  add_smul r s a := SymmTraceless2.ext (add_smul r s a.mat)
  zero_smul a := SymmTraceless2.ext (zero_smul K a.mat)

@[simp]
theorem mkDiagOff_add (a₁ b₁ a₂ b₂ : K) :
    mkDiagOff (a₁ + a₂) (b₁ + b₂) = mkDiagOff a₁ b₁ + mkDiagOff a₂ b₂ := by
  rw [ext_iff_entries]; simp

@[simp]
theorem mkDiagOff_smul (c a b : K) :
    mkDiagOff (c * a) (c * b) = c • mkDiagOff a b := by
  rw [ext_iff_entries]; simp

@[simp]
theorem mkDiagOff_eq_zero_iff (a b : K) : mkDiagOff a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [ext_iff_entries]; simp

end SymmTraceless2

/-- The **Frobenius bilinear form** `⟨p, q⟩ = ∑_{A,B} p_{AB} q_{AB} = 2 (p₀₀ q₀₀ + p₀₁ q₀₁)` on
`SymmTraceless2 K`. -/
def frobeniusBilin : LinearMap.BilinForm K (SymmTraceless2 K) :=
  LinearMap.mk₂ K (fun p q ↦ 2 * (p.mat 0 0 * q.mat 0 0 + p.mat 0 1 * q.mat 0 1))
    (fun p₁ p₂ q ↦ by simp; ring)
    (fun c p q ↦ by simp; ring)
    (fun p q₁ q₂ ↦ by simp; ring)
    (fun c p q ↦ by simp; ring)

theorem frobeniusBilin_def (p q : SymmTraceless2 K) :
    frobeniusBilin p q = 2 * (p.mat 0 0 * q.mat 0 0 + p.mat 0 1 * q.mat 0 1) := by rfl

@[simp, grind =]
theorem frobeniusBilin_apply (p q : SymmTraceless2 K) :
    frobeniusBilin p q = 2 * (p.mat 0 0 * q.mat 0 0 + p.mat 0 1 * q.mat 0 1) := by rfl

/-- `frobeniusBilin` coincides with the full matrix trace `∑_{i,j} p_{ij} q_{ij}`. -/
theorem frobeniusBilin_eq_sum (p q : SymmTraceless2 K) :
    frobeniusBilin p q = ∑ i : Fin 2, ∑ j : Fin 2, p.mat i j * q.mat i j := by
  simp [Fin.sum_univ_two]
  ring

/-- The **planar Hodge dual** `⋆ : SymmTraceless2 K →ₗ[K] SymmTraceless2 K`, given by
`(⋆q)_{AB} = ε_{(A}{}^C q_{B)C}`, sending `mkDiagOff a b` to `mkDiagOff b (-a)`. -/
def hodgeStar : SymmTraceless2 K →ₗ[K] SymmTraceless2 K where
  toFun q := SymmTraceless2.mkDiagOff (q.mat 0 1) (-q.mat 0 0)
  map_add' p q := by rw [SymmTraceless2.ext_iff_entries]; simp; ring
  map_smul' c q := by rw [SymmTraceless2.ext_iff_entries]; simp

theorem hodgeStar_def (q : SymmTraceless2 K) :
    hodgeStar q = SymmTraceless2.mkDiagOff (q.mat 0 1) (-q.mat 0 0) := by rfl

@[simp, grind =]
theorem hodgeStar_mkDiagOff (a b : K) :
    hodgeStar (SymmTraceless2.mkDiagOff a b) = SymmTraceless2.mkDiagOff b (-a) := by
  rw [hodgeStar_def, SymmTraceless2.mkDiagOff_zero_zero, SymmTraceless2.mkDiagOff_zero_one]

@[simp]
theorem hodgeStar_zero_zero (q : SymmTraceless2 K) : (hodgeStar q).mat 0 0 = q.mat 0 1 := by
  rw [hodgeStar_def, SymmTraceless2.mkDiagOff_zero_zero]

@[simp]
theorem hodgeStar_zero_one (q : SymmTraceless2 K) : (hodgeStar q).mat 0 1 = -q.mat 0 0 := by
  rw [hodgeStar_def, SymmTraceless2.mkDiagOff_zero_one]

/-- **Complex-structure identity**: `⋆(⋆q) = -q` (`hodgeStar ∘ₗ hodgeStar = -id`). -/
@[simp]
theorem hodgeStar_hodgeStar (q : SymmTraceless2 K) : hodgeStar (hodgeStar q) = -q := by
  rw [SymmTraceless2.ext_iff_entries]; simp

/-- **Skew-adjointness of `hodgeStar`** with respect to `frobeniusBilin`:
`⟨⋆p, q⟩ = -⟨p, ⋆q⟩`. -/
theorem frobeniusBilin_hodgeStar_left (p q : SymmTraceless2 K) :
    frobeniusBilin (hodgeStar p) q = -frobeniusBilin p (hodgeStar q) := by
  simp; ring

/-- **Isometry of `hodgeStar`** with respect to `frobeniusBilin`: `⟨⋆q, ⋆q⟩ = ⟨q, q⟩`. -/
theorem frobeniusBilin_hodgeStar_self (q : SymmTraceless2 K) :
    frobeniusBilin (hodgeStar q) (hodgeStar q) = frobeniusBilin q q := by
  simp; ring

/-- **Orthogonality of `q` and `⋆q`** over any commutative ring: `⟨⋆q, q⟩ = 0`. -/
theorem frobeniusBilin_hodgeStar_right_self (q : SymmTraceless2 K) :
    frobeniusBilin (hodgeStar q) q = 0 := by
  simp; ring

/-- The **reflection operator** `σ : SymmTraceless2 K →ₗ[K] SymmTraceless2 K` fixing off-diagonal
shears `(0, b)` and negating diagonal stretches `(a, 0)`. -/
def reflDiag : SymmTraceless2 K →ₗ[K] SymmTraceless2 K where
  toFun q := SymmTraceless2.mkDiagOff (-q.mat 0 0) (q.mat 0 1)
  map_add' p q := by rw [SymmTraceless2.ext_iff_entries]; simp; ring
  map_smul' c q := by rw [SymmTraceless2.ext_iff_entries]; simp

theorem reflDiag_def (q : SymmTraceless2 K) :
    reflDiag q = SymmTraceless2.mkDiagOff (-q.mat 0 0) (q.mat 0 1) := by rfl

@[simp, grind =]
theorem reflDiag_mkDiagOff (a b : K) :
    reflDiag (SymmTraceless2.mkDiagOff a b) = SymmTraceless2.mkDiagOff (-a) b := by
  rw [reflDiag_def, SymmTraceless2.mkDiagOff_zero_zero, SymmTraceless2.mkDiagOff_zero_one]

@[simp]
theorem reflDiag_zero_zero (q : SymmTraceless2 K) : (reflDiag q).mat 0 0 = -q.mat 0 0 := by
  rw [reflDiag_def, SymmTraceless2.mkDiagOff_zero_zero]

@[simp]
theorem reflDiag_zero_one (q : SymmTraceless2 K) : (reflDiag q).mat 0 1 = q.mat 0 1 := by
  rw [reflDiag_def, SymmTraceless2.mkDiagOff_zero_one]

@[simp]
theorem reflDiag_reflDiag (q : SymmTraceless2 K) : reflDiag (reflDiag q) = q := by
  rw [SymmTraceless2.ext_iff_entries]; simp

/-- **Anticommutation `{⋆, σ} = 0`**: `hodgeStar ∘ₗ reflDiag + reflDiag ∘ₗ hodgeStar = 0`. -/
theorem hodgeStar_comp_reflDiag_add :
    (hodgeStar (K := K)).comp reflDiag + (reflDiag (K := K)).comp hodgeStar = 0 :=
  LinearMap.ext fun q ↦ by
    rw [SymmTraceless2.ext_iff_entries]
    simp

/-- Linear combination `u • id + v • ⋆` on `SymmTraceless2 K`. -/
def linCombDual (u v : K) : SymmTraceless2 K →ₗ[K] SymmTraceless2 K :=
  u • LinearMap.id + v • hodgeStar

theorem linCombDual_def (u v : K) :
    linCombDual u v = u • LinearMap.id + v • hodgeStar := by rfl

@[simp, grind =]
theorem linCombDual_apply (u v : K) (q : SymmTraceless2 K) :
    linCombDual u v q = u • q + v • hodgeStar q := by rfl

/-- The **four-parameter endomorphism** `L = α • id + β • ⋆ + γ • σ + δ • (⋆ ∘ σ)` spanning
`End_K(SymmTraceless2 K)`. -/
def endoFour (α β γ δ : K) : SymmTraceless2 K →ₗ[K] SymmTraceless2 K :=
  α • LinearMap.id + β • hodgeStar + γ • reflDiag + δ • hodgeStar.comp reflDiag

theorem endoFour_def (α β γ δ : K) :
    endoFour α β γ δ =
      α • LinearMap.id + β • hodgeStar + γ • reflDiag + δ • hodgeStar.comp reflDiag := by rfl

@[simp, grind =]
theorem endoFour_apply (α β γ δ : K) (q : SymmTraceless2 K) :
    endoFour α β γ δ q =
      α • q + β • hodgeStar q + γ • reflDiag q + δ • hodgeStar (reflDiag q) := by rfl

theorem endoFour_zero_zero (α β γ δ : K) (q : SymmTraceless2 K) :
    (endoFour α β γ δ q).mat 0 0 = (α - γ) * q.mat 0 0 + (β + δ) * q.mat 0 1 := by
  simp; ring

theorem endoFour_zero_one (α β γ δ : K) (q : SymmTraceless2 K) :
    (endoFour α β γ δ q).mat 0 1 = (-β + δ) * q.mat 0 0 + (α + γ) * q.mat 0 1 := by
  simp; ring

/-- Adjugate-type conjugate endomorphism `α • id - β • ⋆ - γ • σ - δ • (⋆ ∘ σ)` satisfying
`L ∘ L_adj = (α² + β² - γ² - δ²) • id`. -/
def endoFourConj (α β γ δ : K) : SymmTraceless2 K →ₗ[K] SymmTraceless2 K :=
  endoFour α (-β) (-γ) (-δ)

theorem endoFourConj_def (α β γ δ : K) :
    endoFourConj α β γ δ = endoFour α (-β) (-γ) (-δ) := by rfl

/-- Polynomial identity `endoFour α β γ δ ∘ endoFourConj α β γ δ = (α² + β² - γ² - δ²) • id`. -/
theorem endoFour_comp_endoFourConj (α β γ δ : K) :
    (endoFour α β γ δ).comp (endoFourConj α β γ δ) =
      (α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2) • LinearMap.id :=
  LinearMap.ext fun q ↦ by
    rw [SymmTraceless2.ext_iff_entries, LinearMap.comp_apply, endoFourConj_def]
    simp only [endoFour_zero_zero, endoFour_zero_one, LinearMap.smul_apply, LinearMap.id_apply,
      SymmTraceless2.smul_mat, Matrix.smul_apply, smul_eq_mul]
    constructor <;> ring

/-- Polynomial identity `endoFourConj α β γ δ ∘ endoFour α β γ δ = (α² + β² - γ² - δ²) • id`. -/
theorem endoFourConj_comp_endoFour (α β γ δ : K) :
    (endoFourConj α β γ δ).comp (endoFour α β γ δ) =
      (α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2) • LinearMap.id :=
  LinearMap.ext fun q ↦ by
    rw [SymmTraceless2.ext_iff_entries, LinearMap.comp_apply, endoFourConj_def]
    simp only [endoFour_zero_zero, endoFour_zero_one, LinearMap.smul_apply, LinearMap.id_apply,
      SymmTraceless2.smul_mat, Matrix.smul_apply, smul_eq_mul]
    constructor <;> ring

end CommRing

/-! ### 2. Invertibility, Unique Decomposition, and Null-Cone Kernel/Image over a Field -/

section Field

variable {F : Type*} [Field F]

/-- Explicit inverse of `linCombDual u v` when `u ^ 2 + v ^ 2 ≠ 0`:
`(u / (u² + v²)) • id - (v / (u² + v²)) • ⋆`. -/
def linCombDualInv (u v : F) : SymmTraceless2 F →ₗ[F] SymmTraceless2 F :=
  (u / (u ^ 2 + v ^ 2)) • LinearMap.id - (v / (u ^ 2 + v ^ 2)) • hodgeStar

theorem linCombDualInv_def (u v : F) :
    linCombDualInv u v =
      (u / (u ^ 2 + v ^ 2)) • LinearMap.id - (v / (u ^ 2 + v ^ 2)) • hodgeStar := by rfl

theorem linCombDual_linCombDualInv {u v : F} (huv : u ^ 2 + v ^ 2 ≠ 0)
    (q : SymmTraceless2 F) :
    linCombDual u v (linCombDualInv u v q) = q := by
  rw [SymmTraceless2.ext_iff_entries, linCombDualInv_def]
  simp only [linCombDual_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    SymmTraceless2.add_mat, SymmTraceless2.sub_mat, SymmTraceless2.smul_mat, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, hodgeStar_zero_zero, hodgeStar_zero_one, smul_eq_mul]
  constructor <;> { field_simp; ring }

theorem linCombDualInv_linCombDual {u v : F} (huv : u ^ 2 + v ^ 2 ≠ 0)
    (q : SymmTraceless2 F) :
    linCombDualInv u v (linCombDual u v q) = q := by
  rw [SymmTraceless2.ext_iff_entries, linCombDualInv_def]
  simp only [linCombDual_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    SymmTraceless2.add_mat, SymmTraceless2.sub_mat, SymmTraceless2.smul_mat, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, hodgeStar_zero_zero, hodgeStar_zero_one, smul_eq_mul]
  constructor <;> { field_simp; ring }

/-- **Unique decomposition under `u • id + v • ⋆`**: whenever `u ^ 2 + v ^ 2 ≠ 0`, every
`q : SymmTraceless2 F` admits a unique `q'` with `q = u • q' + v • ⋆q'`. -/
theorem existsUnique_linCombDual {u v : F} (huv : u ^ 2 + v ^ 2 ≠ 0) (q : SymmTraceless2 F) :
    ∃! q' : SymmTraceless2 F, u • q' + v • hodgeStar q' = q := by
  refine ⟨linCombDualInv u v q, linCombDual_linCombDualInv huv q, fun q' hq' ↦ ?_⟩
  calc q' = linCombDualInv u v (linCombDual u v q') := (linCombDualInv_linCombDual huv q').symm
    _ = linCombDualInv u v q := by rw [linCombDual_apply, hq']

/-- Over `ℝ`, `(u, v) ≠ (0, 0)` implies `u ^ 2 + v ^ 2 ≠ 0`, hence `q = 0` iff `u • q + v • ⋆q = 0`
for some nonzero pair `(u, v)`. -/
theorem eq_zero_iff_linCombDual (q : SymmTraceless2 ℝ) :
    (q = 0 ↔ ∀ u v : ℝ, u • q + v • hodgeStar q = 0) ∧
      (q = 0 ↔ ∃ u v : ℝ, (u, v) ≠ (0, 0) ∧ u • q + v • hodgeStar q = 0) := by
  refine ⟨⟨fun h u v ↦ by simp [h], fun h ↦ by simpa using h 1 0⟩, ⟨fun h ↦ ?_, ?_⟩⟩
  · exact ⟨1, 0, by simp, by simp [h]⟩
  · rintro ⟨u, v, huv, hq⟩
    have hpos : u ^ 2 + v ^ 2 ≠ 0 := by
      intro h0
      apply huv
      have hu : u = 0 := by nlinarith
      have hv : v = 0 := by nlinarith
      simp [hu, hv]
    calc q = linCombDualInv u v (linCombDual u v q) := (linCombDualInv_linCombDual hpos q).symm
      _ = 0 := by rw [linCombDual_apply, hq, map_zero]

/-- Explicit inverse `(α² + β² - γ² - δ²)⁻¹ • endoFourConj α β γ δ` of `endoFour α β γ δ`. -/
def endoFourInv (α β γ δ : F) : SymmTraceless2 F →ₗ[F] SymmTraceless2 F :=
  (α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2)⁻¹ • endoFourConj α β γ δ

theorem endoFourInv_def (α β γ δ : F) :
    endoFourInv α β γ δ = (α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2)⁻¹ • endoFourConj α β γ δ := by rfl

theorem endoFour_comp_endoFourInv {α β γ δ : F} (hd : α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2 ≠ 0) :
    (endoFour α β γ δ).comp (endoFourInv α β γ δ) = LinearMap.id := by
  rw [endoFourInv_def, LinearMap.comp_smul, endoFour_comp_endoFourConj, smul_smul,
    inv_mul_cancel₀ hd, one_smul]

theorem endoFourInv_comp_endoFour {α β γ δ : F} (hd : α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2 ≠ 0) :
    (endoFourInv α β γ δ).comp (endoFour α β γ δ) = LinearMap.id := by
  rw [endoFourInv_def, LinearMap.smul_comp, endoFourConj_comp_endoFour, smul_smul,
    inv_mul_cancel₀ hd, one_smul]

/-- **Invertibility criterion for `endoFour`**: `endoFour α β γ δ` has trivial kernel if and only if
`α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2 ≠ 0`. -/
theorem ker_endoFour_eq_bot_iff (α β γ δ : F) :
    LinearMap.ker (endoFour α β γ δ) = ⊥ ↔ α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2 ≠ 0 := by
  refine ⟨fun hker hd ↦ ?_, fun hd ↦ ?_⟩
  · by_cases h1 : α - γ = 0 ∧ β + δ = 0
    · rcases h1 with ⟨hα, hβ⟩
      by_cases h2 : -β + δ = 0
      · let v : SymmTraceless2 F := SymmTraceless2.mkDiagOff 1 0
        have hv_ne : v ≠ 0 := by simp [v]
        have hv_ker : v ∈ LinearMap.ker (endoFour α β γ δ) := by
          rw [LinearMap.mem_ker, SymmTraceless2.ext_iff_entries]
          simp only [v, endoFour_zero_zero, endoFour_zero_one, SymmTraceless2.mkDiagOff_zero_zero,
            SymmTraceless2.mkDiagOff_zero_one, SymmTraceless2.zero_mat, Matrix.zero_apply]
          exact ⟨by linear_combination hα, by linear_combination h2⟩
        rw [hker, Submodule.mem_bot] at hv_ker
        exact hv_ne hv_ker
      · let v : SymmTraceless2 F := SymmTraceless2.mkDiagOff (α + γ) (β - δ)
        have hv_ne : v ≠ 0 := by
          intro hv0
          rw [SymmTraceless2.mkDiagOff_eq_zero_iff] at hv0
          apply h2
          linear_combination -hv0.2
        have hv_ker : v ∈ LinearMap.ker (endoFour α β γ δ) := by
          rw [LinearMap.mem_ker, SymmTraceless2.ext_iff_entries]
          simp only [v, endoFour_zero_zero, endoFour_zero_one, SymmTraceless2.mkDiagOff_zero_zero,
            SymmTraceless2.mkDiagOff_zero_one, SymmTraceless2.zero_mat, Matrix.zero_apply, hα, hβ]
          exact ⟨by ring, by ring⟩
        rw [hker, Submodule.mem_bot] at hv_ker
        exact hv_ne hv_ker
    · let v : SymmTraceless2 F := SymmTraceless2.mkDiagOff (-(β + δ)) (α - γ)
      have hv_ne : v ≠ 0 := by
        intro hv0
        rw [SymmTraceless2.mkDiagOff_eq_zero_iff, neg_eq_zero] at hv0
        exact h1 ⟨hv0.2, hv0.1⟩
      have hv_ker : v ∈ LinearMap.ker (endoFour α β γ δ) := by
        rw [LinearMap.mem_ker, SymmTraceless2.ext_iff_entries]
        simp only [v, endoFour_zero_zero, endoFour_zero_one, SymmTraceless2.mkDiagOff_zero_zero,
          SymmTraceless2.mkDiagOff_zero_one, SymmTraceless2.zero_mat, Matrix.zero_apply]
        exact ⟨by ring, by linear_combination hd⟩
      rw [hker, Submodule.mem_bot] at hv_ker
      exact hv_ne hv_ker
  · rw [Submodule.eq_bot_iff]
    intro q hq
    rw [LinearMap.mem_ker] at hq
    have hinv := congrArg (endoFourInv α β γ δ) hq
    have hcomp := congrFun (congrArg DFunLike.coe (endoFourInv_comp_endoFour hd)) q
    simpa [LinearMap.comp_apply] using hcomp.symm.trans hinv

/-- Equivalent unit characterization `IsUnit (endoFour α β γ δ) ↔ α² + β² - γ² - δ² ≠ 0` in the
endomorphism ring `Module.End F (SymmTraceless2 F)`. -/
theorem isUnit_endoFour_iff (α β γ δ : F) :
    IsUnit (endoFour α β γ δ : Module.End F (SymmTraceless2 F)) ↔
      α ^ 2 + β ^ 2 - γ ^ 2 - δ ^ 2 ≠ 0 := by
  refine ⟨fun hu ↦ (ker_endoFour_eq_bot_iff α β γ δ).mp ?_, fun hd ↦ ?_⟩
  · rcases hu with ⟨u, hu⟩
    rw [Submodule.eq_bot_iff]
    intro q hq
    rw [LinearMap.mem_ker, ← hu] at hq
    have h1 : (u.inv : SymmTraceless2 F →ₗ[F] SymmTraceless2 F) (u.val q) = 0 := by
      rw [hq, map_zero]
    have h2 := congrFun (congrArg DFunLike.coe u.inv_val) q
    simpa [LinearMap.comp_apply] using h2.symm.trans h1
  · exact ⟨⟨endoFour α β γ δ, endoFourInv α β γ δ, endoFour_comp_endoFourInv hd,
      endoFourInv_comp_endoFour hd⟩, rfl⟩

end Field

/-! ### 3. Orthonormal Basis `(basisCross, basisDiag)` over `ℝ` and Null-Cone Spans -/

section RealBasis

/-- Unit off-diagonal basis element `ω = (1 / √2) [[0, 1], [1, 0]]` of `SymmTraceless2 ℝ`. -/
def basisCross : SymmTraceless2 ℝ :=
  SymmTraceless2.mkDiagOff 0 (1 / Real.sqrt 2)

theorem basisCross_def : basisCross = SymmTraceless2.mkDiagOff 0 (1 / Real.sqrt 2) := by rfl

@[simp] theorem basisCross_zero_zero : basisCross.mat 0 0 = 0 := by
  rw [basisCross_def, SymmTraceless2.mkDiagOff_zero_zero]

@[simp] theorem basisCross_zero_one : basisCross.mat 0 1 = 1 / Real.sqrt 2 := by
  rw [basisCross_def, SymmTraceless2.mkDiagOff_zero_one]

/-- Unit diagonal basis element `⋆ω = (1 / √2) [[1, 0], [0, -1]]` of `SymmTraceless2 ℝ`. -/
def basisDiag : SymmTraceless2 ℝ :=
  hodgeStar basisCross

theorem basisDiag_def : basisDiag = hodgeStar basisCross := by rfl

theorem basisDiag_eq_mkDiagOff :
    basisDiag = SymmTraceless2.mkDiagOff (1 / Real.sqrt 2) 0 := by
  rw [basisDiag_def, basisCross_def, hodgeStar_mkDiagOff, neg_zero]

@[simp] theorem basisDiag_zero_zero : basisDiag.mat 0 0 = 1 / Real.sqrt 2 := by
  rw [basisDiag_eq_mkDiagOff, SymmTraceless2.mkDiagOff_zero_zero]

@[simp] theorem basisDiag_zero_one : basisDiag.mat 0 1 = 0 := by
  rw [basisDiag_eq_mkDiagOff, SymmTraceless2.mkDiagOff_zero_one]

/-- `(basisCross, basisDiag)` is `frobeniusBilin`-orthonormal. -/
theorem frobeniusBilin_basisCross_basisDiag :
    frobeniusBilin basisCross basisCross = 1 ∧
      frobeniusBilin basisDiag basisDiag = 1 ∧
      frobeniusBilin basisCross basisDiag = 0 := by
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 1 / 2 := by rw [h2]
  refine ⟨?_, ?_, ?_⟩
  · simp only [frobeniusBilin_apply, basisCross_zero_zero, basisCross_zero_one]
    linarith
  · simp only [frobeniusBilin_apply, basisDiag_zero_zero, basisDiag_zero_one]
    linarith
  · simp only [frobeniusBilin_apply, basisCross_zero_zero, basisCross_zero_one,
      basisDiag_zero_zero, basisDiag_zero_one]
    ring

/-- Every element of `SymmTraceless2 ℝ` expands uniquely in `(basisCross, basisDiag)`. -/
theorem eq_linComb_basisCross_basisDiag (q : SymmTraceless2 ℝ) :
    q = (Real.sqrt 2 * q.mat 0 1) • basisCross + (Real.sqrt 2 * q.mat 0 0) • basisDiag := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [SymmTraceless2.ext_iff_entries]
  simp only [SymmTraceless2.add_mat, SymmTraceless2.smul_mat, Matrix.add_apply, Matrix.smul_apply,
    basisCross_zero_zero, basisCross_zero_one, basisDiag_zero_zero, basisDiag_zero_one,
    smul_eq_mul, mul_zero, zero_add, add_zero]
  exact ⟨by field_simp, by field_simp⟩

/-- Complete two-generator description of `ker (endoFour α β γ δ)` on the null cone
`α ^ 2 + β ^ 2 = γ ^ 2 + δ ^ 2`. -/
theorem ker_endoFour_eq_span_pair {α β γ δ : ℝ} (hcone : α ^ 2 + β ^ 2 = γ ^ 2 + δ ^ 2)
    (hne : ¬(α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0)) :
    LinearMap.ker (endoFour α β γ δ) =
      Submodule.span ℝ
        {(α - γ) • basisCross - (β + δ) • basisDiag,
          (β - δ) • basisCross + (α + γ) • basisDiag} := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply le_antisymm
  · intro q hq
    rw [LinearMap.mem_ker, SymmTraceless2.ext_iff_entries] at hq
    simp only [endoFour_zero_zero, endoFour_zero_one, SymmTraceless2.zero_mat,
      Matrix.zero_apply] at hq
    rcases hq with ⟨hq1, hq2⟩
    by_cases hA : (α - γ) ^ 2 + (β + δ) ^ 2 = 0
    · have hγ : γ = α := by nlinarith
      have hδ : δ = -β := by nlinarith
      have hB : α ^ 2 + β ^ 2 ≠ 0 := by
        intro h0
        apply hne
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      have hq2' : -β * q.mat 0 0 + α * q.mat 0 1 = 0 := by
        rw [hγ, hδ] at hq2
        linarith
      have hcheck : q = ((Real.sqrt 2 / (2 * (α ^ 2 + β ^ 2))) *
          (β * q.mat 0 1 + α * q.mat 0 0)) •
            ((β - δ) • basisCross + (α + γ) • basisDiag) := by
        rw [SymmTraceless2.ext_iff_entries]
        simp only [SymmTraceless2.add_mat, SymmTraceless2.smul_mat, Matrix.add_apply,
          Matrix.smul_apply, basisCross_zero_zero, basisCross_zero_one, basisDiag_zero_zero,
          basisDiag_zero_one, smul_eq_mul, mul_zero, zero_add, add_zero, hγ, hδ]
        constructor
        · field_simp
          linear_combination -2 * β * hq2'
        · field_simp
          linear_combination 2 * α * hq2'
      rw [hcheck]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · have hcheck : q = ((Real.sqrt 2 / ((α - γ) ^ 2 + (β + δ) ^ 2)) *
          ((α - γ) * q.mat 0 1 - (β + δ) * q.mat 0 0)) •
            ((α - γ) • basisCross - (β + δ) • basisDiag) := by
        rw [SymmTraceless2.ext_iff_entries]
        simp only [SymmTraceless2.sub_mat, SymmTraceless2.smul_mat, Matrix.sub_apply,
          Matrix.smul_apply, basisCross_zero_zero, basisCross_zero_one, basisDiag_zero_zero,
          basisDiag_zero_one, smul_eq_mul, mul_zero, zero_sub, sub_zero]
        constructor
        · field_simp
          linear_combination (α - γ) * hq1
        · field_simp
          linear_combination (β + δ) * hq1
      rw [hcheck]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, SymmTraceless2.ext_iff_entries]
      simp only [endoFour_zero_zero, endoFour_zero_one, SymmTraceless2.sub_mat,
        SymmTraceless2.smul_mat, Matrix.sub_apply, Matrix.smul_apply, basisCross_zero_zero,
        basisCross_zero_one, basisDiag_zero_zero, basisDiag_zero_one, smul_eq_mul, mul_zero,
        zero_sub, sub_zero, SymmTraceless2.zero_mat, Matrix.zero_apply]
      exact ⟨by ring, by linear_combination (1 / Real.sqrt 2) * hcone⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, SymmTraceless2.ext_iff_entries]
      simp only [endoFour_zero_zero, endoFour_zero_one, SymmTraceless2.add_mat,
        SymmTraceless2.smul_mat, Matrix.add_apply, Matrix.smul_apply, basisCross_zero_zero,
        basisCross_zero_one, basisDiag_zero_zero, basisDiag_zero_one, smul_eq_mul, mul_zero,
        zero_add, add_zero, SymmTraceless2.zero_mat, Matrix.zero_apply]
      exact ⟨by linear_combination (1 / Real.sqrt 2) * hcone, by ring⟩

/-- Single-generator kernel formula when `(α - γ, β + δ) ≠ (0, 0)` on the null cone
`α ^ 2 + β ^ 2 = γ ^ 2 + δ ^ 2`. -/
theorem ker_endoFour_eq_span_single {α β γ δ : ℝ} (hcone : α ^ 2 + β ^ 2 = γ ^ 2 + δ ^ 2)
    (hgen : (α - γ, β + δ) ≠ (0, 0)) :
    LinearMap.ker (endoFour α β γ δ) =
      Submodule.span ℝ {(α - γ) • basisCross - (β + δ) • basisDiag} := by
  have hne : ¬(α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩; exact hgen (by simp)
  rw [ker_endoFour_eq_span_pair hcone hne]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.subset_span rfl
    · have hden : (α - γ) ^ 2 + (β + δ) ^ 2 ≠ 0 := by
        intro h0; apply hgen
        exact Prod.ext (by nlinarith) (by nlinarith)
      have hprop : (β - δ) • basisCross + (α + γ) • basisDiag =
          (((α - γ) * (β - δ) - (β + δ) * (α + γ)) / ((α - γ) ^ 2 + (β + δ) ^ 2)) •
            ((α - γ) • basisCross - (β + δ) • basisDiag) := by
        rw [SymmTraceless2.ext_iff_entries]
        simp only [SymmTraceless2.add_mat, SymmTraceless2.sub_mat, SymmTraceless2.smul_mat,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, basisCross_zero_zero,
          basisCross_zero_one, basisDiag_zero_zero, basisDiag_zero_one, smul_eq_mul, mul_zero,
          zero_add, add_zero, zero_sub, sub_zero]
        constructor
        · field_simp
          linear_combination (α - γ) * hcone
        · field_simp
          linear_combination (β + δ) * hcone
      rw [hprop]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span (Set.mem_insert _ _)

/-- Single-generator image formula when `(α + γ, β + δ) ≠ (0, 0)` on the null cone
`α ^ 2 + β ^ 2 = γ ^ 2 + δ ^ 2`. -/
theorem range_endoFour_eq_span_single {α β γ δ : ℝ} (hcone : α ^ 2 + β ^ 2 = γ ^ 2 + δ ^ 2)
    (hgen : (α + γ, β + δ) ≠ (0, 0)) :
    LinearMap.range (endoFour α β γ δ) =
      Submodule.span ℝ {(α + γ) • basisCross + (β + δ) • basisDiag} := by
  let w : SymmTraceless2 ℝ := (α + γ) • basisCross + (β + δ) • basisDiag
  have hw_im : endoFour α β γ δ basisCross = w := by
    rw [SymmTraceless2.ext_iff_entries]
    simp only [w, endoFour_zero_zero, endoFour_zero_one, SymmTraceless2.add_mat,
      SymmTraceless2.smul_mat, Matrix.add_apply, Matrix.smul_apply, basisCross_zero_zero,
      basisCross_zero_one, basisDiag_zero_zero, basisDiag_zero_one, smul_eq_mul, mul_zero,
      zero_add, add_zero]
    exact ⟨trivial, trivial⟩
  apply le_antisymm
  · rintro y ⟨q, rfl⟩
    have hden : (α + γ) ^ 2 + (β + δ) ^ 2 ≠ 0 := by
      intro h0; apply hgen
      exact Prod.ext (by nlinarith) (by nlinarith)
    rw [eq_linComb_basisCross_basisDiag q, map_add, map_smul, map_smul, hw_im]
    have hw2 : endoFour α β γ δ basisDiag =
        (((α + γ) * (-β + δ) + (β + δ) * (α - γ)) / ((α + γ) ^ 2 + (β + δ) ^ 2)) • w := by
      rw [SymmTraceless2.ext_iff_entries]
      simp only [w, endoFour_zero_zero, endoFour_zero_one, SymmTraceless2.add_mat,
        SymmTraceless2.smul_mat, Matrix.add_apply, Matrix.smul_apply, basisCross_zero_zero,
        basisCross_zero_one, basisDiag_zero_zero, basisDiag_zero_one, smul_eq_mul, mul_zero,
        zero_add, add_zero]
      constructor
      · field_simp
        linear_combination (α + γ) * hcone
      · field_simp
        linear_combination -(β + δ) * hcone
    rw [hw2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨basisCross, hw_im⟩

/-- **Sharpness counterexample** on the null cone: at `(α, β, γ, δ) = (1, 0, 1, 0)`, we have
`α ^ 2 + β ^ 2 = γ ^ 2 + δ ^ 2` and `(α, β, γ, δ) ≠ (0, 0, 0, 0)`, yet the single-vector candidate
`(α - γ) • basisCross - (β + δ) • basisDiag` vanishes while `basisDiag` is a nonzero element of
`ker (endoFour 1 0 1 0)`. -/
theorem endoFour_one_zero_one_zero_single_gen_zero :
    (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2 + 0 ^ 2 ∧
      ((1 : ℝ) - 1) • basisCross - ((0 : ℝ) + 0) • basisDiag = 0 ∧
      basisDiag ≠ 0 ∧
      basisDiag ∈ LinearMap.ker (endoFour (1 : ℝ) 0 1 0) := by
  refine ⟨by norm_num, by simp, ?_, ?_⟩
  · intro h0
    have hs : 1 / Real.sqrt 2 ≠ 0 := div_ne_zero one_ne_zero
      (Real.sqrt_ne_zero'.mpr (by norm_num))
    rw [basisDiag_eq_mkDiagOff, SymmTraceless2.mkDiagOff_eq_zero_iff] at h0
    exact hs h0.1
  · rw [LinearMap.mem_ker, SymmTraceless2.ext_iff_entries]
    simp

end RealBasis

end TracelessTwoPlane
