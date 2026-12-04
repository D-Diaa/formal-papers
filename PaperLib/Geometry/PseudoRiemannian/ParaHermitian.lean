module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Split-Signature Orthogonal Geometry, Para-Kähler Triples, Generalized Metrics, and Buscher Rules

This module develops the linear-algebraic and matrix foundations of split-signature
`O(n, n)` geometry, para-Hermitian and para-Kähler vector spaces, Born-compatible generalized
metrics, and factorized Buscher duality transformations over commutative rings and fields:

1. **Split-signature metric and `O(n, n)` transformations**: the neutral block matrix
   `ParaHermitian.splitMetric`, its associated bilinear pairing `ParaHermitian.splitBilinear`,
   split-orthogonal transformations `ParaHermitian.IsSplitOrthogonal`, explicit two-sided inverses
   `ParaHermitian.splitOrthogonalInv`, and the Lie algebra condition `ParaHermitian.IsSplitSkew`
   with its `(N, β, b, -Nᵀ)` block decomposition.
2. **Para-complex involutions, para-Kähler forms, and two-out-of-three intersections**: the
   canonical para-complex involution `ParaHermitian.paraComplexJ`, the fundamental two-form
   `ParaHermitian.paraKahlerForm`, diagonal general linear embeddings `ParaHermitian.glEmbed`, and
   the two-out-of-three theorems identifying any pairwise intersection among `O(n, n)`,
   `Sp(2n)`, and `GL(n) × GL(n)` with diagonally embedded `GL(n)`.
3. **`B`-field shifts, generalized metrics, Born compatibility, and universal parametrization**:
   unipotent `B`-shifts `ParaHermitian.bShiftMatrix`, the generalized metric block matrix
   `ParaHermitian.generalizedMetric`, congruence factorization, symmetry, `O(n, n)`-orthogonality,
   Born compatibility, and the converse theorem parametrizing every symmetric `O(n, n)` matrix
   whose lower-right block is invertible.
4. **Factorized duality reflections and Buscher's rules**: coordinate-swapping `O(n, n)`
   involutions `ParaHermitian.factorizedTDualityMatrix`, the Buscher transformed metric
   `ParaHermitian.buscherMetric` and two-form `ParaHermitian.buscherBField`, exact conjugation of
   `ParaHermitian.generalizedMetric` under `ParaHermitian.factorizedTDualityMatrix`, and
   involutivity of Buscher's transformation.

## Main declarations

* `ParaHermitian.splitMetric`, `ParaHermitian.splitBilinear`, `ParaHermitian.IsSplitOrthogonal`,
  `ParaHermitian.splitOrthogonalInv`, `ParaHermitian.IsSplitSkew`.
* `ParaHermitian.paraComplexJ`, `ParaHermitian.paraKahlerForm`, `ParaHermitian.IsParaSymplectic`,
  `ParaHermitian.CommutesWithParaComplex`, `ParaHermitian.glEmbed`,
  `ParaHermitian.commutesWithParaComplex_of_splitOrthogonal_and_paraSymplectic`,
  `ParaHermitian.two_of_three_paraKahler_iff`.
* `ParaHermitian.bShiftMatrix`, `ParaHermitian.generalizedMetric`,
  `ParaHermitian.generalizedMetric_eq_bShift_conj`,
  `ParaHermitian.generalizedMetric_mul_splitMetric_mul_self`,
  `ParaHermitian.eq_generalizedMetric_of_isSymm_of_mul_splitMetric`.
* `ParaHermitian.factorizedTDualityMatrix`, `ParaHermitian.buscherMetric`,
  `ParaHermitian.buscherBField`, `ParaHermitian.buscherMetricInv`,
  `ParaHermitian.conj_factorizedTDuality_generalizedMetric`,
  `ParaHermitian.buscherMetric_involutive`, `ParaHermitian.buscherBField_involutive`.
-/

public section

open Matrix

namespace ParaHermitian

/-! ### Split-signature metric, `O(n, n)` matrices, and `so(n, n)` block matrices -/

section SplitMetricNoFintype

variable (R ι : Type*) [CommRing R] [DecidableEq ι]

/-- Canonical split-signature neutral matrix `η = [[0, I], [I, 0]]` on `ι ⊕ ι` over `R`. -/
def splitMetric : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 1 1 0

theorem splitMetric_def :
    splitMetric R ι = Matrix.fromBlocks (0 : Matrix ι ι R) 1 1 0 := by rfl

/-- Canonical para-complex involution `J = [[I, 0], [0, -I]]` on `ι ⊕ ι` over `R`. -/
def paraComplexJ : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem paraComplexJ_def :
    paraComplexJ R ι = Matrix.fromBlocks (1 : Matrix ι ι R) 0 0 (-1) := by rfl

end SplitMetricNoFintype

section SplitMetricEntries

variable {R ι : Type*} [CommRing R] [DecidableEq ι]

@[simp, grind =]
theorem splitMetric_inl_inl (i j : ι) :
    splitMetric R ι (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem splitMetric_inl_inr (i j : ι) :
    splitMetric R ι (Sum.inl i) (Sum.inr j) = (1 : Matrix ι ι R) i j := by rfl

@[simp, grind =]
theorem splitMetric_inr_inl (i j : ι) :
    splitMetric R ι (Sum.inr i) (Sum.inl j) = (1 : Matrix ι ι R) i j := by rfl

@[simp, grind =]
theorem splitMetric_inr_inr (i j : ι) :
    splitMetric R ι (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- `splitMetric R ι` equals its transpose. -/
@[simp, grind =]
theorem transpose_splitMetric : (splitMetric R ι)ᵀ = splitMetric R ι := by
  simp [splitMetric_def, Matrix.fromBlocks_transpose]

/-- `splitMetric R ι` is symmetric. -/
theorem isSymm_splitMetric : (splitMetric R ι).IsSymm :=
  transpose_splitMetric

/-- `paraComplexJ` is symmetric (`Jᵀ = J`). -/
@[simp, grind =]
theorem transpose_paraComplexJ : (paraComplexJ R ι)ᵀ = paraComplexJ R ι := by
  simp [paraComplexJ_def, Matrix.fromBlocks_transpose]

/-- Upper-triangular `B`-field shift matrix `e^B = [[I, B], [0, I]]` on `ι ⊕ ι`. -/
def bShiftMatrix (B : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 1 B 0 1

theorem bShiftMatrix_def (B : Matrix ι ι R) :
    bShiftMatrix B = Matrix.fromBlocks 1 B 0 1 := by rfl

@[simp, grind =]
theorem bShiftMatrix_zero : bShiftMatrix (0 : Matrix ι ι R) = 1 := by
  simp [bShiftMatrix_def, Matrix.fromBlocks_one]

end SplitMetricEntries

section PureBlockDefs

variable {R ι : Type*} [CommRing R]

/-- Canonical block-diagonal embedding `A ↦ [[A, 0], [0, (A⁻¹)ᵀ]]` of `GL(n)` into `GL(2n)`. -/
def glEmbed (A A_inv : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks A 0 0 A_invᵀ

theorem glEmbed_def (A A_inv : Matrix ι ι R) :
    glEmbed A A_inv = Matrix.fromBlocks A 0 0 A_invᵀ := by rfl

end PureBlockDefs

section GeneralizedMetricDefs

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Generalized metric `𝒢(g, B) = [[g - B g⁻¹ B, B g⁻¹], [-g⁻¹ B, g⁻¹]]` associated with a metric
matrix `g` (with inverse `g_inv`) and two-form matrix `B`. -/
def generalizedMetric (g g_inv B : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks (g - B * g_inv * B) (B * g_inv) (-g_inv * B) g_inv

theorem generalizedMetric_def (g g_inv B : Matrix ι ι R) :
    generalizedMetric g g_inv B =
      Matrix.fromBlocks (g - B * g_inv * B) (B * g_inv) (-g_inv * B) g_inv := by rfl

/-- `generalizedMetric g g_inv B` is symmetric whenever `g` and `g_inv` are symmetric and `B` is
skew-symmetric. -/
theorem isSymm_generalizedMetric {g g_inv B : Matrix ι ι R}
    (hg : g.IsSymm) (hgi : g_inv.IsSymm) (hB : Bᵀ = -B) :
    (generalizedMetric g g_inv B).IsSymm := by
  rw [Matrix.IsSymm, generalizedMetric_def, Matrix.fromBlocks_transpose]
  have hUL : (g - B * g_inv * B)ᵀ = g - B * g_inv * B := by
    rw [Matrix.transpose_sub, hg.eq, Matrix.transpose_mul, Matrix.transpose_mul, hB, hgi.eq]
    simp [Matrix.mul_assoc]
  have hUR : (B * g_inv)ᵀ = -g_inv * B := by
    rw [Matrix.transpose_mul, hgi.eq, hB, Matrix.mul_neg, Matrix.neg_mul]
  have hLL : (-g_inv * B)ᵀ = B * g_inv := by
    rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, hB, hgi.eq, Matrix.neg_mul,
      neg_neg]
  rw [hUL, hUR, hLL, hgi.eq]

end GeneralizedMetricDefs

section ParaKahlerFormDef

variable (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Canonical fundamental two-form matrix `ω = J * η = [[0, I], [-I, 0]]` of a linear para-Kähler
structure on `ι ⊕ ι` over `R`. -/
def paraKahlerForm : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  paraComplexJ R ι * splitMetric R ι

theorem paraKahlerForm_def :
    paraKahlerForm R ι = paraComplexJ R ι * splitMetric R ι := by rfl

end ParaKahlerFormDef

section SplitOrthogonalAPI

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- `splitMetric R ι` is involutive: `η * η = 1`. -/
@[simp, grind =]
theorem splitMetric_mul_self : splitMetric R ι * splitMetric R ι = 1 := by
  simp [splitMetric_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Symmetric split-signature bilinear pairing `⟨u, v⟩_η = u ⬝ᵥ (η *ᵥ v)` on `ι ⊕ ι → R`. -/
def splitBilinear (u v : ι ⊕ ι → R) : R :=
  dotProduct u ((splitMetric R ι).mulVec v)

theorem splitBilinear_def (u v : ι ⊕ ι → R) :
    splitBilinear u v = dotProduct u ((splitMetric R ι).mulVec v) := by rfl

/-- Symmetry `⟨u, v⟩_η = ⟨v, u⟩_η` of `splitBilinear`. -/
theorem splitBilinear_symm (u v : ι ⊕ ι → R) :
    splitBilinear u v = splitBilinear v u := by
  rw [splitBilinear_def, splitBilinear_def, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, transpose_splitMetric, dotProduct_comm]

/-- Explicit formula `⟨(w, n), (w', n')⟩_η = w ⬝ᵥ n' + n ⬝ᵥ w'` on split vectors. -/
@[simp, grind =]
theorem splitBilinear_sum_elim (w n w' n' : ι → R) :
    splitBilinear (Sum.elim w n) (Sum.elim w' n') = dotProduct w n' + dotProduct n w' := by
  rw [splitBilinear_def, splitMetric_def, Matrix.fromBlocks_mulVec]
  simp [dotProduct]

/-- Diagonal evaluation `⟨(w, n), (w, n)⟩_η = 2 * (w ⬝ᵥ n)`. -/
theorem splitBilinear_self_sum_elim (w n : ι → R) :
    splitBilinear (Sum.elim w n) (Sum.elim w n) = 2 * dotProduct w n := by
  rw [splitBilinear_sum_elim, dotProduct_comm n w, two_mul]

/-- A `(ι ⊕ ι) × (ι ⊕ ι)` matrix `M` lies in `O(n, n; R)` if `Mᵀ * η * M = η`. -/
def IsSplitOrthogonal (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Prop :=
  Mᵀ * splitMetric R ι * M = splitMetric R ι

@[simp, grind =]
theorem isSplitOrthogonal_iff (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    IsSplitOrthogonal M ↔ Mᵀ * splitMetric R ι * M = splitMetric R ι := Iff.rfl

/-- Explicit inverse `η * Mᵀ * η` of a split-orthogonal matrix `M`. -/
def splitOrthogonalInv (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  splitMetric R ι * Mᵀ * splitMetric R ι

theorem splitOrthogonalInv_def (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    splitOrthogonalInv M = splitMetric R ι * Mᵀ * splitMetric R ι := by rfl

/-- The identity matrix is split-orthogonal. -/
theorem isSplitOrthogonal_one : IsSplitOrthogonal (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) := by
  simp [IsSplitOrthogonal]

/-- Split-orthogonal matrices are closed under matrix multiplication. -/
theorem IsSplitOrthogonal.mul {M N : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hM : IsSplitOrthogonal M) (hN : IsSplitOrthogonal N) :
    IsSplitOrthogonal (M * N) := by
  rw [isSplitOrthogonal_iff, Matrix.transpose_mul]
  calc
    Nᵀ * Mᵀ * splitMetric R ι * (M * N)
        = Nᵀ * (Mᵀ * splitMetric R ι * M) * N := by simp [Matrix.mul_assoc]
    _ = Nᵀ * splitMetric R ι * N := by rw [hM]
    _ = splitMetric R ι := hN

/-- Left inverse law `(η * Mᵀ * η) * M = 1` for `M ∈ O(n, n; R)`. -/
theorem IsSplitOrthogonal.splitOrthogonalInv_mul {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hM : IsSplitOrthogonal M) : splitOrthogonalInv M * M = 1 := by
  calc
    splitOrthogonalInv M * M
        = splitMetric R ι * (Mᵀ * splitMetric R ι * M) := by
          simp [splitOrthogonalInv_def, Matrix.mul_assoc]
    _ = splitMetric R ι * splitMetric R ι := by rw [hM]
    _ = 1 := splitMetric_mul_self

/-- Right inverse law `M * (η * Mᵀ * η) = 1` over a commutative ring. -/
theorem IsSplitOrthogonal.mul_splitOrthogonalInv {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hM : IsSplitOrthogonal M) : M * splitOrthogonalInv M = 1 :=
  mul_eq_one_comm.mp hM.splitOrthogonalInv_mul

/-- Closure of `IsSplitOrthogonal` under matrix transpose. -/
theorem IsSplitOrthogonal.transpose {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hM : IsSplitOrthogonal M) : IsSplitOrthogonal Mᵀ := by
  rw [isSplitOrthogonal_iff, Matrix.transpose_transpose]
  have hrhs : splitMetric R ι * Mᵀ = splitOrthogonalInv M * splitMetric R ι := by
    simp [splitOrthogonalInv_def, Matrix.mul_assoc, splitMetric_mul_self]
  calc
    M * splitMetric R ι * Mᵀ
        = M * (splitMetric R ι * Mᵀ) := by rw [Matrix.mul_assoc]
    _ = M * (splitOrthogonalInv M * splitMetric R ι) := by rw [hrhs]
    _ = (M * splitOrthogonalInv M) * splitMetric R ι := by rw [Matrix.mul_assoc]
    _ = splitMetric R ι := by rw [hM.mul_splitOrthogonalInv, Matrix.one_mul]

/-- Closure of `IsSplitOrthogonal` under `splitOrthogonalInv`. -/
theorem IsSplitOrthogonal.splitOrthogonalInv {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hM : IsSplitOrthogonal M) : IsSplitOrthogonal (ParaHermitian.splitOrthogonalInv M) := by
  have hη : IsSplitOrthogonal (splitMetric R ι) := by
    simp [IsSplitOrthogonal, splitMetric_mul_self]
  exact (hη.mul hM.transpose).mul hη

/-- Split-orthogonal matrices preserve `splitBilinear`. -/
theorem IsSplitOrthogonal.splitBilinear_mulVec {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hM : IsSplitOrthogonal M) (u v : ι ⊕ ι → R) :
    splitBilinear (M.mulVec u) (M.mulVec v) = splitBilinear u v := by
  rw [splitBilinear_def, splitBilinear_def, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_mulVec, ← Matrix.mul_assoc, hM, ← Matrix.dotProduct_mulVec]

/-- Infinitesimal Lie algebra predicate `A ∈ 𝔰𝔬(n, n; R)`: `Aᵀ * η + η * A = 0`. -/
def IsSplitSkew (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Prop :=
  Aᵀ * splitMetric R ι + splitMetric R ι * A = 0

@[simp, grind =]
theorem isSplitSkew_iff (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    IsSplitSkew A ↔ Aᵀ * splitMetric R ι + splitMetric R ι * A = 0 := Iff.rfl

/-- Block characterization of `𝔰𝔬(n, n; R)`: `[[N, β], [b, -Nᵀ]]` is split-skew iff `b` and `β`
are skew-symmetric (`bᵀ = -b` and `βᵀ = -β`). -/
theorem isSplitSkew_fromBlocks_iff (N β b : Matrix ι ι R) :
    IsSplitSkew (Matrix.fromBlocks N β b (-Nᵀ)) ↔ bᵀ = -b ∧ βᵀ = -β := by
  rw [isSplitSkew_iff, splitMetric_def, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add,
    neg_add_cancel, add_neg_cancel, Matrix.fromBlocks_inj, true_and]
  constructor
  · rintro ⟨hb, hβ⟩
    exact ⟨eq_neg_of_add_eq_zero_left hb, eq_neg_of_add_eq_zero_left hβ⟩
  · rintro ⟨hb, hβ⟩
    exact ⟨by rw [hb, neg_add_cancel], by rw [hβ, neg_add_cancel]⟩

end SplitOrthogonalAPI

/-! ### Para-Kähler triples and the two-out-of-three group intersection theorem -/

section ParaKahler

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- `J² = 1` for the canonical para-complex structure `paraComplexJ`. -/
@[simp, grind =]
theorem paraComplexJ_mul_self : paraComplexJ R ι * paraComplexJ R ι = 1 := by
  simp [paraComplexJ_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Anti-isometry compatibility `Jᵀ * η * J = -η` of a para-Hermitian pair `(J, η)`. -/
theorem paraComplexJ_compat_splitMetric :
    (paraComplexJ R ι)ᵀ * splitMetric R ι * paraComplexJ R ι = -splitMetric R ι := by
  rw [transpose_paraComplexJ, paraComplexJ_def, splitMetric_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  simp

/-- Block-matrix formula `ω = [[0, I], [-I, 0]]` for `paraKahlerForm`. -/
theorem paraKahlerForm_eq_fromBlocks :
    paraKahlerForm R ι = Matrix.fromBlocks (0 : Matrix ι ι R) 1 (-1) 0 := by
  simp [paraKahlerForm_def, paraComplexJ_def, splitMetric_def, Matrix.fromBlocks_multiply]

/-- `paraKahlerForm` is skew-symmetric (`ωᵀ = -ω`). -/
@[simp, grind =]
theorem transpose_paraKahlerForm : (paraKahlerForm R ι)ᵀ = -paraKahlerForm R ι := by
  simp [paraKahlerForm_eq_fromBlocks, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- `ω * ω = -1` for the canonical para-Kähler form `paraKahlerForm`. -/
@[simp, grind =]
theorem paraKahlerForm_mul_self : paraKahlerForm R ι * paraKahlerForm R ι = -1 := by
  rw [paraKahlerForm_eq_fromBlocks, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_neg]
  simp

/-- Symplectic invariance `Mᵀ * ω * M = ω` with respect to `paraKahlerForm`. -/
def IsParaSymplectic (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Prop :=
  Mᵀ * paraKahlerForm R ι * M = paraKahlerForm R ι

@[simp, grind =]
theorem isParaSymplectic_iff (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    IsParaSymplectic M ↔ Mᵀ * paraKahlerForm R ι * M = paraKahlerForm R ι := Iff.rfl

/-- Para-complex linearity `M * J = J * M` (`GL(n) × GL(n)` structure condition). -/
def CommutesWithParaComplex (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Prop :=
  M * paraComplexJ R ι = paraComplexJ R ι * M

@[simp, grind =]
theorem commutesWithParaComplex_iff (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    CommutesWithParaComplex M ↔ M * paraComplexJ R ι = paraComplexJ R ι * M := Iff.rfl

/-- `glEmbed A A_inv` lies in `O(n, n; R)` whenever `A * A_inv = 1`. -/
theorem isSplitOrthogonal_glEmbed {A A_inv : Matrix ι ι R} (hA : A * A_inv = 1) :
    IsSplitOrthogonal (glEmbed A A_inv) := by
  have hA' : A_inv * A = 1 := mul_eq_one_comm.mp hA
  have h1 : Aᵀ * A_invᵀ = 1 := by rw [← Matrix.transpose_mul, hA', Matrix.transpose_one]
  simp [IsSplitOrthogonal, glEmbed_def, splitMetric_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, h1, hA']

/-- `glEmbed A A_inv` preserves `paraKahlerForm` whenever `A * A_inv = 1`. -/
theorem isParaSymplectic_glEmbed {A A_inv : Matrix ι ι R} (hA : A * A_inv = 1) :
    IsParaSymplectic (glEmbed A A_inv) := by
  have hA' : A_inv * A = 1 := mul_eq_one_comm.mp hA
  have h1 : Aᵀ * A_invᵀ = 1 := by rw [← Matrix.transpose_mul, hA', Matrix.transpose_one]
  simp [IsParaSymplectic, glEmbed_def, paraKahlerForm_eq_fromBlocks, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, h1, hA']

/-- `glEmbed A A_inv` commutes with `paraComplexJ` unconditionally. -/
theorem commutesWithParaComplex_glEmbed (A A_inv : Matrix ι ι R) :
    CommutesWithParaComplex (glEmbed A A_inv) := by
  simp [CommutesWithParaComplex, glEmbed_def, paraComplexJ_def, Matrix.fromBlocks_multiply]

/-- Any matrix preserving both `splitMetric` (`O(n, n)`) and `paraKahlerForm` (`Sp(2n)`)
automatically commutes with `paraComplexJ` (`GL(n) × GL(n)`). -/
theorem commutesWithParaComplex_of_splitOrthogonal_and_paraSymplectic
    {M : Matrix (ι ⊕ ι) (ι ⊕ ι) R}
    (hO : IsSplitOrthogonal M) (hS : IsParaSymplectic M) :
    CommutesWithParaComplex M := by
  have hanti : paraKahlerForm R ι = -splitMetric R ι * paraComplexJ R ι := by
    simp [paraKahlerForm_eq_fromBlocks, splitMetric_def, paraComplexJ_def,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  have hMJ : Mᵀ * splitMetric R ι * paraComplexJ R ι * M =
      splitMetric R ι * paraComplexJ R ι := by
    have hS' : Mᵀ * (-splitMetric R ι * paraComplexJ R ι) * M =
        -splitMetric R ι * paraComplexJ R ι := by
      rwa [← hanti]
    simpa [Matrix.mul_assoc] using congrArg Neg.neg hS'
  have hinvJ : splitOrthogonalInv M * paraComplexJ R ι * M = paraComplexJ R ι := by
    calc
      splitOrthogonalInv M * paraComplexJ R ι * M
          = splitMetric R ι * (Mᵀ * splitMetric R ι * paraComplexJ R ι * M) := by
            simp [splitOrthogonalInv_def, Matrix.mul_assoc]
      _ = splitMetric R ι * (splitMetric R ι * paraComplexJ R ι) := by rw [hMJ]
      _ = (splitMetric R ι * splitMetric R ι) * paraComplexJ R ι := by rw [Matrix.mul_assoc]
      _ = paraComplexJ R ι := by rw [splitMetric_mul_self, Matrix.one_mul]
  rw [CommutesWithParaComplex]
  calc
    M * paraComplexJ R ι
        = M * (splitOrthogonalInv M * paraComplexJ R ι * M) :=
          congrArg (M * ·) hinvJ.symm
    _ = (M * splitOrthogonalInv M) * paraComplexJ R ι * M := by simp [Matrix.mul_assoc]
    _ = paraComplexJ R ι * M := by rw [hO.mul_splitOrthogonalInv, Matrix.one_mul]

/-- Over a commutative ring with `Invertible (2 : R)`, a block matrix commutes with `paraComplexJ`
iff its off-diagonal blocks vanish (`GL(n) × GL(n)`). -/
theorem commutesWithParaComplex_fromBlocks_iff [Invertible (2 : R)] (A B C D : Matrix ι ι R) :
    CommutesWithParaComplex (Matrix.fromBlocks A B C D) ↔ B = 0 ∧ C = 0 := by
  rw [CommutesWithParaComplex, paraComplexJ_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul, true_and, and_true]
  constructor
  · rintro ⟨hB, hC⟩
    have h2B : (2 : R) • B = 0 := by
      ext i j
      have hij := congrFun (congrFun hB i) j
      simp only [Matrix.neg_apply] at hij
      rw [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      have hsum : B i j + (-B i j) = B i j + B i j := congrArg (B i j + ·) hij
      rw [add_neg_cancel] at hsum
      calc
        2 * B i j = B i j + B i j := two_mul (B i j)
        _ = 0 := hsum.symm
    have h2C : (2 : R) • C = 0 := by
      ext i j
      have hij := congrFun (congrFun hC i) j
      simp only [Matrix.neg_apply] at hij
      rw [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      have hsum : C i j + C i j = C i j + (-C i j) := congrArg (C i j + ·) hij
      rw [add_neg_cancel] at hsum
      calc
        2 * C i j = C i j + C i j := two_mul (C i j)
        _ = 0 := hsum
    exact ⟨(invOf_smul_smul (2 : R) B).symm.trans (by rw [h2B, smul_zero]),
      (invOf_smul_smul (2 : R) C).symm.trans (by rw [h2C, smul_zero])⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Two-out-of-three theorem for para-Kähler linear groups (`O(n, n)`, `Sp(2n)`, and
`GL(n) × GL(n)`): over `[Invertible (2 : R)]`, each pairwise intersection equals the image of
`GL(n)` under `glEmbed`. -/
theorem two_of_three_paraKahler_iff [Invertible (2 : R)] (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :
    ((IsSplitOrthogonal M ∧ IsParaSymplectic M) ∨
      (IsParaSymplectic M ∧ CommutesWithParaComplex M) ∨
      (CommutesWithParaComplex M ∧ IsSplitOrthogonal M)) ↔
      ∃ A A_inv : Matrix ι ι R, A * A_inv = 1 ∧ A_inv * A = 1 ∧ M = glEmbed A A_inv := by
  constructor
  · intro h
    have hJ : CommutesWithParaComplex M := by
      rcases h with ⟨hO, hS⟩ | ⟨_, hC⟩ | ⟨hC, _⟩
      · exact commutesWithParaComplex_of_splitOrthogonal_and_paraSymplectic hO hS
      · exact hC
      · exact hC
    let A : Matrix ι ι R := M.toBlocks₁₁
    let B : Matrix ι ι R := M.toBlocks₁₂
    let C : Matrix ι ι R := M.toBlocks₂₁
    let D : Matrix ι ι R := M.toBlocks₂₂
    have hM : M = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks M).symm
    rw [hM] at hJ
    obtain ⟨hB, hC⟩ := (commutesWithParaComplex_fromBlocks_iff A B C D).mp hJ
    have hM0 : M = Matrix.fromBlocks A 0 0 D := by rw [hM, hB, hC]
    have hAD : Aᵀ * D = 1 := by
      rcases h with ⟨hO, _⟩ | ⟨hS, _⟩ | ⟨_, hO⟩
      · rw [hM0, isSplitOrthogonal_iff, splitMetric_def, Matrix.fromBlocks_transpose,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hO
        simpa using hO.2.1
      · rw [hM0, isParaSymplectic_iff, paraKahlerForm_eq_fromBlocks, Matrix.fromBlocks_transpose,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hS
        simpa using hS.2.1
      · rw [hM0, isSplitOrthogonal_iff, splitMetric_def, Matrix.fromBlocks_transpose,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hO
        simpa using hO.2.1
    have hAt : Dᵀ * A = 1 := by
      have ht := congrArg Matrix.transpose hAD
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at ht
    refine ⟨A, Dᵀ, mul_eq_one_comm.mp hAt, hAt, ?_⟩
    rw [hM0, glEmbed_def, Matrix.transpose_transpose]
  · rintro ⟨A, A_inv, hA1, _, rfl⟩
    exact Or.inl ⟨isSplitOrthogonal_glEmbed hA1, isParaSymplectic_glEmbed hA1⟩

end ParaKahler

/-! ### `B`-field shifts, generalized metrics, Born compatibility, and universal parametrization -/

section GeneralizedMetric

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Group law `e^{B₁} * e^{B₂} = e^{B₁ + B₂}` for `bShiftMatrix`. -/
@[simp, grind =]
theorem bShiftMatrix_mul (B₁ B₂ : Matrix ι ι R) :
    bShiftMatrix B₁ * bShiftMatrix B₂ = bShiftMatrix (B₁ + B₂) := by
  simp [bShiftMatrix_def, Matrix.fromBlocks_multiply, add_comm]

/-- When `B` is skew-symmetric (`Bᵀ = -B`), `bShiftMatrix B` lies in `O(n, n; R)`. -/
theorem isSplitOrthogonal_bShiftMatrix {B : Matrix ι ι R} (hB : Bᵀ = -B) :
    IsSplitOrthogonal (bShiftMatrix B) := by
  simp [IsSplitOrthogonal, bShiftMatrix_def, splitMetric_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, hB]

/-- Congruence factorization `𝒢(g, B) = e^B * [[g, 0], [0, g⁻¹]] * (e^B)ᵀ` for skew-symmetric
`B`. -/
theorem generalizedMetric_eq_bShift_conj (g g_inv : Matrix ι ι R) {B : Matrix ι ι R}
    (hB : Bᵀ = -B) :
    generalizedMetric g g_inv B =
      bShiftMatrix B * Matrix.fromBlocks g 0 0 g_inv * (bShiftMatrix B)ᵀ := by
  simp [generalizedMetric_def, bShiftMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, hB, sub_eq_add_neg, Matrix.mul_assoc]

/-- Fundamental `O(n, n)` relation `𝒢 * η * 𝒢 = η` for `generalizedMetric g g_inv B` whenever
`g * g_inv = 1`. -/
theorem generalizedMetric_mul_splitMetric_mul_self {g g_inv : Matrix ι ι R}
    (hg : g * g_inv = 1) (B : Matrix ι ι R) :
    generalizedMetric g g_inv B * splitMetric R ι * generalizedMetric g g_inv B =
      splitMetric R ι := by
  have hg' : g_inv * g = 1 := mul_eq_one_comm.mp hg
  rw [generalizedMetric_def, splitMetric_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  congr 1
  · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_neg]
    have h1 : B * g_inv * g = B := by rw [Matrix.mul_assoc, hg', Matrix.mul_one]
    have h2 : g * (g_inv * B) = B := by rw [← Matrix.mul_assoc, hg, Matrix.one_mul]
    have h3 : B * g_inv * (B * g_inv * B) = B * g_inv * B * (g_inv * B) := by
      simp [Matrix.mul_assoc]
    rw [h1, h2, h3]
    abel
  · rw [Matrix.sub_mul]
    have h1 : B * g_inv * B * g_inv = B * g_inv * (B * g_inv) := by simp [Matrix.mul_assoc]
    rw [h1, hg]
    abel
  · rw [Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    have h1 : g_inv * (B * g_inv * B) = g_inv * B * (g_inv * B) := by simp [Matrix.mul_assoc]
    rw [hg', h1]
    abel
  · simp [Matrix.mul_assoc]

/-- Every symmetric `generalizedMetric g g_inv B` with `g * g_inv = 1` and `Bᵀ = -B` lies in
`O(n, n; R)`. -/
theorem isSplitOrthogonal_generalizedMetric {g g_inv B : Matrix ι ι R}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (hinv : g * g_inv = 1) :
    IsSplitOrthogonal (generalizedMetric g g_inv B) := by
  have hgi : g_inv.IsSymm := by
    have hinv' : g_inv * g = 1 := mul_eq_one_comm.mp hinv
    have ht : gᵀ * g_invᵀ = 1 := by rw [← Matrix.transpose_mul, hinv', Matrix.transpose_one]
    rw [hg.eq] at ht
    rw [Matrix.IsSymm]
    calc
      g_invᵀ = (g_inv * g) * g_invᵀ := by rw [hinv', Matrix.one_mul]
      _ = g_inv * (g * g_invᵀ) := by simp [Matrix.mul_assoc]
      _ = g_inv := by rw [ht, Matrix.mul_one]
  rw [isSplitOrthogonal_iff, (isSymm_generalizedMetric hg hgi hB).eq]
  exact generalizedMetric_mul_splitMetric_mul_self hinv B

/-- Born compatibility of the untwisted generalized metric `𝒢(g, 0)` with `paraKahlerForm`:
`ω⁻¹ * 𝒢(g, 0) = -𝒢(g, 0)⁻¹ * ω`, expressed polynomially as `ω * 𝒢(g, 0) = 𝒢(g⁻¹, 0) * ω`. -/
theorem born_paraKahler_generalizedMetric_zero (g g_inv : Matrix ι ι R) :
    paraKahlerForm R ι * generalizedMetric g g_inv 0 =
      generalizedMetric g_inv g 0 * paraKahlerForm R ι := by
  simp [paraKahlerForm_eq_fromBlocks, generalizedMetric_def, Matrix.fromBlocks_multiply]

/-- Universal converse characterization of `generalizedMetric`: every symmetric `(ι ⊕ ι)`-block
matrix `M = [[A, C], [Cᵀ, D]]` satisfying `M * η * M = η` whose lower-right block `D` has inverse
`gt` equals `generalizedMetric gt D (C * gt)` with `gt` symmetric and `C * gt` skew-symmetric. -/
theorem eq_generalizedMetric_of_isSymm_of_mul_splitMetric
    {A C D gt : Matrix ι ι R}
    (hD : D.IsSymm)
    (hM : Matrix.fromBlocks A C Cᵀ D * splitMetric R ι * Matrix.fromBlocks A C Cᵀ D =
      splitMetric R ι)
    (hDgt : D * gt = 1) :
    gt.IsSymm ∧ (C * gt)ᵀ = -(C * gt) ∧
      Matrix.fromBlocks A C Cᵀ D = generalizedMetric gt D (C * gt) := by
  have hgtD : gt * D = 1 := mul_eq_one_comm.mp hDgt
  have hgt_symm : gt.IsSymm := by
    have ht : Dᵀ * gtᵀ = 1 := by rw [← Matrix.transpose_mul, hgtD, Matrix.transpose_one]
    rw [hD.eq] at ht
    rw [Matrix.IsSymm]
    calc
      gtᵀ = (gt * D) * gtᵀ := by rw [hgtD, Matrix.one_mul]
      _ = gt * (D * gtᵀ) := by simp [Matrix.mul_assoc]
      _ = gt := by rw [ht, Matrix.mul_one]
  rw [splitMetric_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj] at hM
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add] at hM
  obtain ⟨_, h12, _, h22⟩ := hM
  have hBt : (C * gt)ᵀ = -(C * gt) := by
    rw [Matrix.transpose_mul, hgt_symm.eq]
    have hmul : gt * (D * C + Cᵀ * D) * gt = 0 := by rw [h22, Matrix.mul_zero, Matrix.zero_mul]
    have hexp : gt * Cᵀ + C * gt = 0 := by
      calc
        gt * Cᵀ + C * gt
            = gt * Cᵀ * (D * gt) + (gt * D) * C * gt := by
              rw [hDgt, hgtD, Matrix.mul_one, Matrix.one_mul]
        _ = (gt * (Cᵀ * D) + gt * (D * C)) * gt := by
              simp [Matrix.add_mul, Matrix.mul_assoc]
        _ = gt * (D * C + Cᵀ * D) * gt := by
              rw [← Matrix.mul_add, add_comm (Cᵀ * D) (D * C)]
        _ = 0 := hmul
    exact eq_neg_of_add_eq_zero_left hexp
  have hUR : C * gt * D = C := by rw [Matrix.mul_assoc, hgtD, Matrix.mul_one]
  have hLL : -D * (C * gt) = Cᵀ := by
    have hmul : (D * C + Cᵀ * D) * gt = 0 := by rw [h22, Matrix.zero_mul]
    have hexp : Cᵀ + D * (C * gt) = 0 := by
      calc
        Cᵀ + D * (C * gt) = Cᵀ * (D * gt) + D * (C * gt) := by
          rw [hDgt, Matrix.mul_one]
        _ = Cᵀ * D * gt + D * C * gt := by simp [Matrix.mul_assoc]
        _ = (Cᵀ * D + D * C) * gt := by rw [Matrix.add_mul]
        _ = (D * C + Cᵀ * D) * gt := by rw [add_comm]
        _ = 0 := hmul
    calc
      -D * (C * gt) = -(D * (C * gt)) := by rw [Matrix.neg_mul]
      _ = Cᵀ := (eq_neg_of_add_eq_zero_left hexp).symm
  have hUL : gt - C * gt * D * (C * gt) = A := by
    rw [hUR]
    have hmul : (C * C + A * D) * gt = gt := by rw [h12, Matrix.one_mul]
    have hexp : C * (C * gt) + A = gt := by
      calc
        C * (C * gt) + A = C * (C * gt) + A * (D * gt) := by
          rw [hDgt, Matrix.mul_one]
        _ = C * C * gt + A * D * gt := by simp [Matrix.mul_assoc]
        _ = (C * C + A * D) * gt := by rw [Matrix.add_mul]
        _ = gt := hmul
    calc
      gt - C * (C * gt) = (C * (C * gt) + A) - C * (C * gt) := by rw [hexp]
      _ = A := by abel
  refine ⟨hgt_symm, hBt, ?_⟩
  rw [generalizedMetric_def, hUL, hUR, hLL]

end GeneralizedMetric

/-! ### Factorized T-duality reflections and Buscher's rules -/

section BuscherRules

/-- Factorized T-duality involution `𝒪_k ∈ O(n, n; R)` swapping the `k`-th primal and dual basis
coordinates while fixing all spectator coordinates `j ≠ k`. -/
def factorizedTDualityMatrix (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] (k : ι) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.of fun a b ↦
    if a = Equiv.swap (Sum.inl k) (Sum.inr k) b then 1 else 0

theorem factorizedTDualityMatrix_def (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]
    (k : ι) :
    factorizedTDualityMatrix R k =
      Matrix.of fun a b ↦ if a = Equiv.swap (Sum.inl k) (Sum.inr k) b then 1 else 0 := by rfl

section FactorizedTranspose

variable {R ι : Type*} [CommRing R] [DecidableEq ι]

/-- `factorizedTDualityMatrix R k` is symmetric (`𝒪_kᵀ = 𝒪_k`). -/
@[simp, grind =]
theorem transpose_factorizedTDualityMatrix (k : ι) :
    (factorizedTDualityMatrix R k)ᵀ = factorizedTDualityMatrix R k := by
  ext a b
  simp only [Matrix.transpose_apply, factorizedTDualityMatrix_def, Matrix.of_apply]
  have hiff : b = Equiv.swap (Sum.inl k) (Sum.inr k) a ↔
      a = Equiv.swap (Sum.inl k) (Sum.inr k) b := by
    constructor <;> (rintro rfl; simp)
  simp [hiff]

end FactorizedTranspose

private lemma swap_inr_apply {ι : Type*} [DecidableEq ι] (k i : ι) :
    Equiv.swap (Sum.inl k) (Sum.inr k) (Sum.inr i) =
      if i = k then Sum.inl k else Sum.inr i := by
  rcases eq_or_ne i k with rfl | hik
  · simp
  · simp only [hik, ↓reduceIte]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hik])

private lemma swap_inl_apply {ι : Type*} [DecidableEq ι] (k i : ι) :
    Equiv.swap (Sum.inl k) (Sum.inr k) (Sum.inl i) =
      if i = k then Sum.inr k else Sum.inl i := by
  rcases eq_or_ne i k with rfl | hik
  · simp
  · simp only [hik, ↓reduceIte]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [hik]) (by simp)

section FactorizedProps

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- MulVec action of `factorizedTDualityMatrix R k`: precomposes by `Equiv.swap (inl k) (inr k)`. -/
@[simp, grind =]
theorem factorizedTDualityMatrix_mulVec (k : ι) (v : ι ⊕ ι → R) :
    (factorizedTDualityMatrix R k).mulVec v = v ∘ Equiv.swap (Sum.inl k) (Sum.inr k) := by
  ext a
  let σ : Equiv.Perm (ι ⊕ ι) := Equiv.swap (Sum.inl k) (Sum.inr k)
  change ∑ b : ι ⊕ ι, (if a = σ b then (1 : R) else 0) * v b = v (σ a)
  have hterm : ∀ b : ι ⊕ ι,
      (if a = σ b then (1 : R) else 0) * v b = if b = σ a then v b else 0 := fun b ↦ by
    have hiff : (a = σ b) ↔ (b = σ a) := by
      dsimp [σ]; constructor <;> (rintro rfl; simp)
    simp only [hiff]
    by_cases hb : b = σ a <;> simp [hb]
  simp [hterm]

/-- `factorizedTDualityMatrix R k` is an involution: `𝒪_k * 𝒪_k = 1`. -/
@[simp, grind =]
theorem factorizedTDualityMatrix_mul_self (k : ι) :
    factorizedTDualityMatrix R k * factorizedTDualityMatrix R k = 1 := by
  ext a b
  let σ : Equiv.Perm (ι ⊕ ι) := Equiv.swap (Sum.inl k) (Sum.inr k)
  change ∑ c : ι ⊕ ι, (if a = σ c then (1 : R) else 0) * (if c = σ b then 1 else 0) =
    (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) a b
  have hterm : ∀ c : ι ⊕ ι,
      (if a = σ c then (1 : R) else 0) * (if c = σ b then 1 else 0) =
        if c = σ a then (if c = σ b then 1 else 0) else 0 := fun c ↦ by
    have hiff : (a = σ c) ↔ (c = σ a) := by
      dsimp [σ]; constructor <;> (rintro rfl; simp)
    simp only [hiff]
    by_cases h1 : c = σ a <;> by_cases h2 : c = σ b <;> simp [h1, h2]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  have hswap : (σ a = σ b) ↔ (a = b) := σ.injective.eq_iff
  simp [hswap]

private lemma mul_factorized_left_right (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (k : ι) (a b : ι ⊕ ι) :
    (factorizedTDualityMatrix R k * M * factorizedTDualityMatrix R k) a b =
      M (Equiv.swap (Sum.inl k) (Sum.inr k) a) (Equiv.swap (Sum.inl k) (Sum.inr k) b) := by
  let σ : Equiv.Perm (ι ⊕ ι) := Equiv.swap (Sum.inl k) (Sum.inr k)
  have hL : ∀ x d : ι ⊕ ι, (factorizedTDualityMatrix R k * M) x d = M (σ x) d := fun x d ↦ by
    change ∑ c : ι ⊕ ι, (if x = σ c then (1 : R) else 0) * M c d = M (σ x) d
    have hterm : ∀ c : ι ⊕ ι,
        (if x = σ c then (1 : R) else 0) * M c d = if c = σ x then M c d else 0 := fun c ↦ by
      have hiff : (x = σ c) ↔ (c = σ x) := by
        dsimp [σ]; constructor <;> (rintro rfl; simp)
      simp only [hiff]
      by_cases hc : c = σ x <;> simp [hc]
    simp [hterm]
  rw [Matrix.mul_apply]
  have hR : ∀ d : ι ⊕ ι,
      (factorizedTDualityMatrix R k * M) a d * factorizedTDualityMatrix R k d b =
        if d = Equiv.swap (Sum.inl k) (Sum.inr k) b then M (σ a) d else 0 := fun d ↦ by
    rw [hL a d, factorizedTDualityMatrix_def, Matrix.of_apply]
    split_ifs <;> simp
  simp [hR, σ]

/-- `factorizedTDualityMatrix R k` belongs to `O(n, n; R)`. -/
theorem isSplitOrthogonal_factorizedTDualityMatrix (k : ι) :
    IsSplitOrthogonal (factorizedTDualityMatrix R k) := by
  rw [isSplitOrthogonal_iff, transpose_factorizedTDualityMatrix]
  ext a b
  rw [mul_factorized_left_right]
  rcases a with i | i <;> rcases b with j | j
  · rw [swap_inl_apply, swap_inl_apply]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · simp [hik, hjk]
    · simp [hik, hjk, Matrix.one_apply_ne (Ne.symm hjk)]
    · simp [hik, hjk, Matrix.one_apply_ne hik]
    · simp [hik, hjk]
  · rw [swap_inl_apply, swap_inr_apply]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · simp [hik, hjk]
    · simp [hik, hjk, Matrix.one_apply_ne (Ne.symm hjk)]
    · simp [hik, hjk, Matrix.one_apply_ne hik]
    · simp [hik, hjk]
  · rw [swap_inr_apply, swap_inl_apply]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · simp [hik, hjk]
    · simp [hik, hjk, Matrix.one_apply_ne (Ne.symm hjk)]
    · simp [hik, hjk, Matrix.one_apply_ne hik]
    · simp [hik, hjk]
  · rw [swap_inr_apply, swap_inr_apply]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · simp [hik, hjk]
    · simp [hik, hjk, Matrix.one_apply_ne (Ne.symm hjk)]
    · simp [hik, hjk, Matrix.one_apply_ne hik]
    · simp [hik, hjk]

end FactorizedProps

section BuscherDefs

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Buscher's transformed metric `g̃` along isometric coordinate `k : ι` for background `(g, B)`. -/
def buscherMetric (g B : Matrix ι ι K) (k : ι) : Matrix ι ι K :=
  Matrix.of fun i j ↦
    if i = k then
      if j = k then (g k k)⁻¹ else B j k / g k k
    else
      if j = k then B i k / g k k
      else g i j - (g i k * g j k - B i k * B j k) / g k k

theorem buscherMetric_def (g B : Matrix ι ι K) (k : ι) :
    buscherMetric g B k = Matrix.of fun i j ↦
      if i = k then
        if j = k then (g k k)⁻¹ else B j k / g k k
      else
        if j = k then B i k / g k k
        else g i j - (g i k * g j k - B i k * B j k) / g k k := by rfl

/-- Buscher's transformed Kalb–Ramond matrix `B̃` along isometric coordinate `k : ι`. -/
def buscherBField (g B : Matrix ι ι K) (k : ι) : Matrix ι ι K :=
  Matrix.of fun i j ↦
    if i = k then
      if j = k then 0 else -(g j k / g k k)
    else
      if j = k then g i k / g k k
      else B i j - (B i k * g j k - g i k * B j k) / g k k

theorem buscherBField_def (g B : Matrix ι ι K) (k : ι) :
    buscherBField g B k = Matrix.of fun i j ↦
      if i = k then
        if j = k then 0 else -(g j k / g k k)
      else
        if j = k then g i k / g k k
        else B i j - (B i k * g j k - g i k * B j k) / g k k := by rfl

/-- `buscherMetric g B k` is symmetric whenever `g` is symmetric. -/
theorem isSymm_buscherMetric {g : Matrix ι ι K} (hg : g.IsSymm) (B : Matrix ι ι K) (k : ι) :
    (buscherMetric g B k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, buscherMetric_def, Matrix.of_apply]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · simp [hik, hjk]
  · simp [hik, hjk]
  · simp [hik, hjk]
  · have hgij : g j i = g i j := congrFun (congrFun hg.eq i) j
    simp [hik, hjk, hgij, mul_comm (g j k) (g i k), mul_comm (B j k) (B i k)]

/-- `buscherBField g B k` is skew-symmetric whenever `B` is skew-symmetric (`Bᵀ = -B`). -/
theorem transpose_buscherBField (g : Matrix ι ι K) {B : Matrix ι ι K} (hB : Bᵀ = -B) (k : ι) :
    (buscherBField g B k)ᵀ = -buscherBField g B k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, buscherBField_def, Matrix.of_apply]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · simp [hik, hjk]
  · simp [hik, hjk]
  · simp [hik, hjk]
  · have hBij : B j i = -B i j := congrFun (congrFun hB i) j
    simp only [hik, hjk, ↓reduceIte, hBij]
    ring

/-- Buscher's metric transformation is an involution whenever `g.IsSymm` and `g k k ≠ 0`. -/
theorem buscherMetric_involutive {g B : Matrix ι ι K} (hg : g.IsSymm)
    {k : ι} (hkk : g k k ≠ 0) :
    buscherMetric (buscherMetric g B k) (buscherBField g B k) k = g := by
  ext i j
  simp only [buscherMetric_def, buscherBField_def, Matrix.of_apply]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · simp [hik, hjk]
  · have hgkj : g j k = g k j := congrFun (congrFun hg.eq k) j
    simp only [hik, hjk, ↓reduceIte, hgkj]
    field_simp [hkk]
  · simp only [hik, hjk, ↓reduceIte]
    field_simp [hkk]
  · simp only [hik, hjk, ↓reduceIte]
    field_simp [hkk]
    ring

/-- Buscher's `B`-field transformation is an involution whenever `Bᵀ = -B`, `g k k ≠ 0`, and
`B k k = 0`. -/
theorem buscherBField_involutive {g B : Matrix ι ι K} (hB : Bᵀ = -B)
    {k : ι} (hkk : g k k ≠ 0) (hBk : B k k = 0) :
    buscherBField (buscherMetric g B k) (buscherBField g B k) k = B := by
  ext i j
  simp only [buscherMetric_def, buscherBField_def, Matrix.of_apply]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · simp [hik, hjk, hBk]
  · have hBkj : B j k = -B k j := congrFun (congrFun hB k) j
    simp only [hik, hjk, ↓reduceIte, hBkj]
    field_simp [hkk]
  · simp only [hik, hjk, ↓reduceIte]
    field_simp [hkk]
  · simp only [hik, hjk, ↓reduceIte]
    field_simp [hkk]
    ring

end BuscherDefs

section BuscherField

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Explicit inverse matrix `g̃⁻¹` of `buscherMetric g B k`, extracted as the lower-right block of
`𝒪_kᵀ * 𝒢(g, B) * 𝒪_k`. -/
def buscherMetricInv (g g_inv B : Matrix ι ι K) (k : ι) : Matrix ι ι K :=
  ((factorizedTDualityMatrix K k)ᵀ * generalizedMetric g g_inv B *
    factorizedTDualityMatrix K k).toBlocks₂₂

theorem buscherMetricInv_def (g g_inv B : Matrix ι ι K) (k : ι) :
    buscherMetricInv g g_inv B k =
      ((factorizedTDualityMatrix K k)ᵀ * generalizedMetric g g_inv B *
        factorizedTDualityMatrix K k).toBlocks₂₂ := by rfl

private lemma conj_factorized_apply (M : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (k : ι) (a b : ι ⊕ ι) :
    ((factorizedTDualityMatrix K k)ᵀ * M * factorizedTDualityMatrix K k) a b =
      M (Equiv.swap (Sum.inl k) (Sum.inr k) a) (Equiv.swap (Sum.inl k) (Sum.inr k) b) := by
  rw [transpose_factorizedTDualityMatrix]
  exact mul_factorized_left_right M k a b

/-- Explicit left-inverse identity `buscherMetricInv g g_inv B k * buscherMetric g B k = 1`
whenever `g` is symmetric with inverse `g_inv`, `Bᵀ = -B`, and `g k k ≠ 0`, `B k k = 0`. -/
theorem buscherMetricInv_mul_buscherMetric {g g_inv B : Matrix ι ι K}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (hinv : g * g_inv = 1)
    {k : ι} (hkk : g k k ≠ 0) (hBk : B k k = 0) :
    buscherMetricInv g g_inv B k * buscherMetric g B k = 1 := by
  have hinv' : g_inv * g = 1 := mul_eq_one_comm.mp hinv
  have hg_symm : ∀ a b, g a b = g b a := fun a b ↦ congrFun (congrFun hg.eq b) a
  have hB_skew : ∀ a b, B a b = -B b a := fun a b ↦ congrFun (congrFun hB b) a
  have hInv_entry : ∀ i l : ι,
      buscherMetricInv g g_inv B k i l =
        if i = k then
          if l = k then g k k - (B * g_inv * B) k k
          else (B * g_inv) k l
        else
          if l = k then (-g_inv * B) i k
          else g_inv i l := fun i l ↦ by
    rw [buscherMetricInv_def, Matrix.toBlocks₂₂, Matrix.of_apply, conj_factorized_apply,
      swap_inr_apply, swap_inr_apply]
    by_cases hi : i = k <;> by_cases hl : l = k <;>
      simp [hi, hl, generalizedMetric_def]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · simp only [hik, hjk, hInv_entry, buscherMetric_def, Matrix.of_apply, ↓reduceIte]
    have hsum' : ∑ x ∈ Finset.univ.erase k,
        (if x = k then g k k - (B * g_inv * B) k k else (B * g_inv) k x) *
          (if x = k then (g k k)⁻¹ else B x k / g k k) =
        ((B * g_inv * B) k k) * (g k k)⁻¹ := by
      calc
        ∑ x ∈ Finset.univ.erase k,
            (if x = k then g k k - (B * g_inv * B) k k else (B * g_inv) k x) *
              (if x = k then (g k k)⁻¹ else B x k / g k k)
            = ∑ x ∈ Finset.univ.erase k, ((B * g_inv) k x * B x k) * (g k k)⁻¹ := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [Finset.mem_erase] at hx
              simp only [hx.1, ↓reduceIte, div_eq_mul_inv, mul_assoc]
        _ = (∑ x ∈ Finset.univ.erase k, (B * g_inv) k x * B x k) * (g k k)⁻¹ := by
              rw [← Finset.sum_mul]
        _ = ((B * g_inv * B) k k) * (g k k)⁻¹ := by
              congr 1
              rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hBk, mul_zero,
                zero_add]
    rw [hsum']
    field_simp [hkk]
    ring
  · simp only [hik, hjk, Ne.symm hjk, hInv_entry, buscherMetric_def, Matrix.of_apply, ↓reduceIte]
    have hterm : ∀ x ∈ Finset.univ.erase k,
        (if x = k then g k k - (B * g_inv * B) k k else (B * g_inv) k x) *
          (if x = k then B j k / g k k else g x j - (g x k * g j k - B x k * B j k) / g k k) =
        (B * g_inv) k x * g x j -
          ((B * g_inv) k x * g x k * g j k - (B * g_inv) k x * B x k * B j k) * (g k k)⁻¹ := by
      intro x hx
      rw [Finset.mem_erase] at hx
      simp only [hx.1, ↓reduceIte, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hs1 : ∑ x ∈ Finset.univ.erase k, (B * g_inv) k x * g x j =
        (B * g_inv * g) k j - (B * g_inv) k k * g k j := by
      have hm : (B * g_inv * g) k j = ∑ x, (B * g_inv) k x * g x j := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hm
      exact eq_sub_of_add_eq' hm.symm
    have hs2 : ∑ x ∈ Finset.univ.erase k,
        ((B * g_inv) k x * g x k * g j k - (B * g_inv) k x * B x k * B j k) * (g k k)⁻¹ =
        (((B * g_inv * g) k k - (B * g_inv) k k * g k k) * g j k -
          ((B * g_inv * B) k k - (B * g_inv) k k * B k k) * B j k) * (g k k)⁻¹ := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      have hm1 : (B * g_inv * g) k k = ∑ x, (B * g_inv) k x * g x k := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hm1
      have hm2 : (B * g_inv * B) k k = ∑ x, (B * g_inv) k x * B x k := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hm2
      congr 1
      · congr 1; exact eq_sub_of_add_eq' hm1.symm
      · congr 1; exact eq_sub_of_add_eq' hm2.symm
    have hBgi_g : B * g_inv * g = B := by rw [Matrix.mul_assoc, hinv', Matrix.mul_one]
    rw [hs1, hs2, hBgi_g, hBk, hg_symm k j, hB_skew k j]
    field_simp [hkk]
    ring
  · simp only [hik, hjk, hInv_entry, buscherMetric_def, Matrix.of_apply, ↓reduceIte]
    have hterm : ∀ x ∈ Finset.univ.erase k,
        (if x = k then (-g_inv * B) i k else g_inv i x) *
          (if x = k then (g k k)⁻¹ else B x k / g k k) =
        (g_inv i x * B x k) * (g k k)⁻¹ := by
      intro x hx
      rw [Finset.mem_erase] at hx
      simp only [hx.1, ↓reduceIte, div_eq_mul_inv, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hm : (g_inv * B) i k = ∑ x, g_inv i x * B x k := Matrix.mul_apply
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hBk, mul_zero, zero_add] at hm
    rw [← hm, Matrix.neg_mul, Matrix.neg_apply]
    field_simp [hkk]
    ring
  · simp only [hInv_entry, buscherMetric_def, Matrix.of_apply, hik, hjk, ↓reduceIte]
    have hterm : ∀ x ∈ Finset.univ.erase k,
        (if x = k then (-g_inv * B) i k else g_inv i x) *
          (if x = k then B j k / g k k else g x j - (g x k * g j k - B x k * B j k) / g k k) =
        g_inv i x * g x j -
          (g_inv i x * g x k * g j k - g_inv i x * B x k * B j k) * (g k k)⁻¹ := by
      intro x hx
      rw [Finset.mem_erase] at hx
      simp only [hx.1, ↓reduceIte, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hm_g : (g_inv * g) i j = ∑ x, g_inv i x * g x j := Matrix.mul_apply
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hm_g
    have hm_gk : (g_inv * g) i k = ∑ x, g_inv i x * g x k := Matrix.mul_apply
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hm_gk
    have hm_Bk : (g_inv * B) i k = ∑ x, g_inv i x * B x k := Matrix.mul_apply
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hBk, mul_zero, zero_add] at hm_Bk
    have hsum2 : ∑ x ∈ Finset.univ.erase k,
        (g_inv i x * g x k * g j k - g_inv i x * B x k * B j k) =
        ((g_inv * g) i k - g_inv i k * g k k) * g j k - (g_inv * B) i k * B j k := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hm_Bk]
      congr 1; congr 1; exact eq_sub_of_add_eq' hm_gk.symm
    have hsum1 : ∑ x ∈ Finset.univ.erase k, g_inv i x * g x j =
        (g_inv * g) i j - g_inv i k * g k j := eq_sub_of_add_eq' hm_g.symm
    rw [hsum1, hsum2, hinv', Matrix.one_apply_ne hik, Matrix.one_apply, Matrix.neg_mul,
      Matrix.neg_apply, hg_symm k j]
    field_simp [hkk]
    ring

/-- Commuted inverse identity `buscherMetric g B k * buscherMetricInv g g_inv B k = 1`. -/
theorem buscherMetric_mul_buscherMetricInv {g g_inv B : Matrix ι ι K}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (hinv : g * g_inv = 1)
    {k : ι} (hkk : g k k ≠ 0) (hBk : B k k = 0) :
    buscherMetric g B k * buscherMetricInv g g_inv B k = 1 :=
  mul_eq_one_comm.mp (buscherMetricInv_mul_buscherMetric hg hB hinv hkk hBk)

/-- Conjugating `generalizedMetric g g_inv B` by the factorized T-duality reflection
`factorizedTDualityMatrix K k` produces `generalizedMetric (buscherMetric g B k)
(buscherMetricInv g g_inv B k) (buscherBField g B k)` (`Buscher's rules`). -/
theorem conj_factorizedTDuality_generalizedMetric {g g_inv B : Matrix ι ι K}
    (hg : g.IsSymm) (hB : Bᵀ = -B) (hinv : g * g_inv = 1)
    {k : ι} (hkk : g k k ≠ 0) (hBk : B k k = 0) :
    (factorizedTDualityMatrix K k)ᵀ * generalizedMetric g g_inv B *
        factorizedTDualityMatrix K k =
      generalizedMetric (buscherMetric g B k) (buscherMetricInv g g_inv B k)
        (buscherBField g B k) := by
  have hinv' : g_inv * g = 1 := mul_eq_one_comm.mp hinv
  have hgi : g_inv.IsSymm := by
    have ht : gᵀ * g_invᵀ = 1 := by rw [← Matrix.transpose_mul, hinv', Matrix.transpose_one]
    rw [hg.eq] at ht
    rw [Matrix.IsSymm]
    calc
      g_invᵀ = (g_inv * g) * g_invᵀ := by rw [hinv', Matrix.one_mul]
      _ = g_inv * (g * g_invᵀ) := by simp [Matrix.mul_assoc]
      _ = g_inv := by rw [ht, Matrix.mul_one]
  let M := (factorizedTDualityMatrix K k)ᵀ * generalizedMetric g g_inv B *
    factorizedTDualityMatrix K k
  have hMsymm : M.IsSymm := by
    rw [Matrix.IsSymm]
    dsimp [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_generalizedMetric hg hgi hB).eq, Matrix.mul_assoc]
  have hMO : IsSplitOrthogonal M :=
    ((isSplitOrthogonal_factorizedTDualityMatrix (R := K) k).transpose.mul
      (isSplitOrthogonal_generalizedMetric hg hB hinv)).mul
      (isSplitOrthogonal_factorizedTDualityMatrix (R := K) k)
  have hMη : M * splitMetric K ι * M = splitMetric K ι := by
    have ht := hMO.transpose
    rwa [isSplitOrthogonal_iff, Matrix.transpose_transpose, hMsymm.eq] at ht
  let A := M.toBlocks₁₁
  let C := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have hCt : M.toBlocks₂₁ = Cᵀ := by
    ext i j
    change M (Sum.inr i) (Sum.inl j) = M (Sum.inl j) (Sum.inr i)
    exact congrFun (congrFun hMsymm.eq (Sum.inl j)) (Sum.inr i)
  have hMblk : M = Matrix.fromBlocks A C Cᵀ D := by
    rw [← hCt]; exact (Matrix.fromBlocks_toBlocks M).symm
  rw [hMblk] at hMη
  have hDsymm : D.IsSymm := by
    ext i j
    change M (Sum.inr j) (Sum.inr i) = M (Sum.inr i) (Sum.inr j)
    exact congrFun (congrFun hMsymm.eq (Sum.inr i)) (Sum.inr j)
  have hDgt : D * buscherMetric g B k = 1 :=
    buscherMetricInv_mul_buscherMetric hg hB hinv hkk hBk
  obtain ⟨_, _, hMeq⟩ := eq_generalizedMetric_of_isSymm_of_mul_splitMetric hDsymm hMη hDgt
  have hCB : C * buscherMetric g B k = buscherBField g B k := by
    have hg_symm : ∀ a b, g a b = g b a := fun a b ↦ congrFun (congrFun hg.eq b) a
    have hC_entry : ∀ i l : ι,
        C i l =
          if i = k then
            if l = k then (-g_inv * B) k k
            else g_inv k l
          else
            if l = k then (g - B * g_inv * B) i k
            else (B * g_inv) i l := fun i l ↦ by
      dsimp [C, M]
      rw [Matrix.toBlocks₁₂, Matrix.of_apply, conj_factorized_apply, swap_inl_apply,
        swap_inr_apply]
      by_cases hi : i = k <;> by_cases hl : l = k <;>
        simp [hi, hl, generalizedMetric_def]
    ext i j
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    by_cases hik : i = k <;> by_cases hjk : j = k
    · simp only [hik, hjk, hC_entry, buscherMetric_def, buscherBField_def, Matrix.of_apply,
        ↓reduceIte]
      have hterm : ∀ x ∈ Finset.univ.erase k,
          (if x = k then (-g_inv * B) k k else g_inv k x) *
            (if x = k then (g k k)⁻¹ else B x k / g k k) =
          (g_inv k x * B x k) * (g k k)⁻¹ := by
        intro x hx
        rw [Finset.mem_erase] at hx
        simp only [hx.1, ↓reduceIte, div_eq_mul_inv, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hm : (g_inv * B) k k = ∑ x, g_inv k x * B x k := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hBk, mul_zero, zero_add] at hm
      rw [← hm, Matrix.neg_mul, Matrix.neg_apply]
      field_simp [hkk]
      ring
    · simp only [hik, hjk, hC_entry, buscherMetric_def, buscherBField_def,
        Matrix.of_apply, ↓reduceIte]
      have hterm : ∀ x ∈ Finset.univ.erase k,
          (if x = k then (-g_inv * B) k k else g_inv k x) *
            (if x = k then B j k / g k k else g x j - (g x k * g j k - B x k * B j k) / g k k) =
          g_inv k x * g x j -
            (g_inv k x * g x k * g j k - g_inv k x * B x k * B j k) * (g k k)⁻¹ := by
        intro x hx
        rw [Finset.mem_erase] at hx
        simp only [hx.1, ↓reduceIte, div_eq_mul_inv]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hm_g : (g_inv * g) k j = ∑ x, g_inv k x * g x j := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hm_g
      have hm_gk : (g_inv * g) k k = ∑ x, g_inv k x * g x k := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hm_gk
      have hm_Bk : (g_inv * B) k k = ∑ x, g_inv k x * B x k := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hBk, mul_zero, zero_add] at hm_Bk
      have hs1 : ∑ x ∈ Finset.univ.erase k, g_inv k x * g x j =
          (g_inv * g) k j - g_inv k k * g k j := eq_sub_of_add_eq' hm_g.symm
      have hs2 : ∑ x ∈ Finset.univ.erase k,
          (g_inv k x * g x k * g j k - g_inv k x * B x k * B j k) =
          ((g_inv * g) k k - g_inv k k * g k k) * g j k - (g_inv * B) k k * B j k := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hm_Bk]
        congr 1; congr 1; exact eq_sub_of_add_eq' hm_gk.symm
      rw [hs1, hs2, hinv', Matrix.one_apply_ne (Ne.symm hjk), Matrix.one_apply_eq,
        Matrix.neg_mul, Matrix.neg_apply, hg_symm k j]
      field_simp [hkk]
      ring
    · simp only [hik, hjk, hC_entry, buscherMetric_def, buscherBField_def, Matrix.of_apply,
        ↓reduceIte]
      have hterm : ∀ x ∈ Finset.univ.erase k,
          (if x = k then (g - B * g_inv * B) i k else (B * g_inv) i x) *
            (if x = k then (g k k)⁻¹ else B x k / g k k) =
          ((B * g_inv) i x * B x k) * (g k k)⁻¹ := by
        intro x hx
        rw [Finset.mem_erase] at hx
        simp only [hx.1, ↓reduceIte, div_eq_mul_inv, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hm : (B * g_inv * B) i k = ∑ x, (B * g_inv) i x * B x k := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hBk, mul_zero, zero_add] at hm
      rw [← hm, Matrix.sub_apply]
      field_simp [hkk]
      ring
    · simp only [hC_entry, buscherMetric_def, buscherBField_def, Matrix.of_apply, hik, hjk,
        ↓reduceIte]
      have hterm : ∀ x ∈ Finset.univ.erase k,
          (if x = k then (g - B * g_inv * B) i k else (B * g_inv) i x) *
            (if x = k then B j k / g k k else g x j - (g x k * g j k - B x k * B j k) / g k k) =
          (B * g_inv) i x * g x j -
            ((B * g_inv) i x * g x k * g j k - (B * g_inv) i x * B x k * B j k) * (g k k)⁻¹ := by
        intro x hx
        rw [Finset.mem_erase] at hx
        simp only [hx.1, ↓reduceIte, div_eq_mul_inv]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hm_g : (B * g_inv * g) i j = ∑ x, (B * g_inv) i x * g x j := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hm_g
      have hm_gk : (B * g_inv * g) i k = ∑ x, (B * g_inv) i x * g x k := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hm_gk
      have hm_Bk : (B * g_inv * B) i k = ∑ x, (B * g_inv) i x * B x k := Matrix.mul_apply
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hBk, mul_zero, zero_add] at hm_Bk
      have hs1 : ∑ x ∈ Finset.univ.erase k, (B * g_inv) i x * g x j =
          (B * g_inv * g) i j - (B * g_inv) i k * g k j := eq_sub_of_add_eq' hm_g.symm
      have hs2 : ∑ x ∈ Finset.univ.erase k,
          ((B * g_inv) i x * g x k * g j k - (B * g_inv) i x * B x k * B j k) =
          ((B * g_inv * g) i k - (B * g_inv) i k * g k k) * g j k -
            (B * g_inv * B) i k * B j k := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hm_Bk]
        congr 1; congr 1; exact eq_sub_of_add_eq' hm_gk.symm
      have hBgi_g : B * g_inv * g = B := by rw [Matrix.mul_assoc, hinv', Matrix.mul_one]
      rw [hs1, hs2, hBgi_g, Matrix.sub_apply, hg_symm k j]
      field_simp [hkk]
      ring
  change M = _
  rw [hMblk, hMeq, hCB]
  rfl

end BuscherField

end BuscherRules

/-! ### Non-degenerate `2 × 2` witness over `ℚ` -/

section Witness

/-- Concrete non-degenerate `2 × 2` rational witness verifying `IsSplitOrthogonal`, Buscher
conjugation, and involutivity with nonzero off-diagonal metric and `B`-field entries. -/
theorem witness_fin2_buscher_duality :
    let g : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 5 else 1
    let g_inv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 5 / 14 else if i = 1 ∧ j = 1 then 3 / 14 else -1 / 14
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then -2 else 0
    g.IsSymm ∧ Bᵀ = -B ∧ g * g_inv = 1 ∧
      IsSplitOrthogonal (generalizedMetric g g_inv B) ∧
      (factorizedTDualityMatrix ℚ (1 : Fin 2))ᵀ * generalizedMetric g g_inv B *
          factorizedTDualityMatrix ℚ (1 : Fin 2) =
        generalizedMetric (buscherMetric g B 1) (buscherMetricInv g g_inv B 1)
          (buscherBField g B 1) ∧
      buscherMetric g B 1 1 1 = 1 / 5 ∧
      buscherBField g B 1 0 1 = 1 / 5 := by
  dsimp only
  have hg : (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (3 : ℚ) else if i = 1 ∧ j = 1 then 5 else 1).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hB : (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (2 : ℚ) else if i = 1 ∧ j = 0 then -2 else 0)ᵀ =
      -(Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (2 : ℚ) else if i = 1 ∧ j = 0 then -2 else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hinv : (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (3 : ℚ) else if i = 1 ∧ j = 1 then 5 else 1) *
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (5 / 14 : ℚ)
        else if i = 1 ∧ j = 1 then 3 / 14 else -1 / 14) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hkk : (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (3 : ℚ) else if i = 1 ∧ j = 1 then 5 else 1) 1 1 ≠ 0 := by
    norm_num
  have hBk : (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (2 : ℚ) else if i = 1 ∧ j = 0 then -2 else 0) 1 1 = 0 := by
    norm_num
  refine ⟨hg, hB, hinv, isSplitOrthogonal_generalizedMetric hg hB hinv,
    conj_factorizedTDuality_generalizedMetric hg hB hinv hkk hBk, ?_, ?_⟩
  · simp [buscherMetric_def]
  · simp [buscherBField_def]

end Witness

end ParaHermitian
