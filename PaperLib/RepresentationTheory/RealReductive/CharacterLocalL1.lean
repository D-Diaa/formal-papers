module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Harish-Chandra Invariant Eigendistributions and Local Integrability on Pseudo-Unitary Groups

Concrete linear-algebraic, spectral, and measure-theoretic foundations for Harish-Chandra's local
integrability theorem and tempered character majorant on the real reductive pseudo-unitary group
$U(p, q)$ (Knapp 1986, Chapter X Theorem 10.25 and Chapter XII Theorem 12.7, following
Harish-Chandra 1956 and 1965).

## Main mathematical components

1. **Split-signature form $I_{p,q}$ and $U(p, q)$**: block signature matrix on
   $\mathrm{Fin}\,p \oplus \mathrm{Fin}\,q$, involution, subgroup $U(p, q)$, unimodular
   determinants, compact block embedding, Cartan commutation, and hyperbolic boosts.
2. **Weyl discriminant $D_G$ and regular Cartan locus**: Vandermonde product and Laurent Weyl
   discriminant, regular injectivity over domains, Weyl invariance, and positivity of $|D_G|^2$.
3. **Admissible $K$-finite trace character and local $L^1$ pairing**: summability-guarded $K$-type
   series, conjugation invariance of matrix traces, and Bochner pairing uniqueness on
   $G_{\mathrm{reg}}$.
4. **Tempered $|D_G|^{-1/2}$ character bound and Casimir regularity**: unit-guarded inverse
   square-root majorant, tempered equivalence, $L$-packet and twist stability, Casimir radial
   eigenfunctions, and local $L^1$ integrability across singular walls.
5. **Ground realizations and sharpness**: closed evaluations in ranks $2$, $3$, and $4$ together
   with sharpness results for singular collisions, unit character growth, constant $K$-type
   divergence, and characteristic two.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Matrix Topology

namespace RepresentationTheory.RealReductive.CharacterLocalL1

/-! ### 1. Split-signature form and the pseudo-unitary group -/

/-- Split-signature block matrix $I_{p,q} = \mathrm{diag}(I_p, -I_q)$ over a commutative ring. -/
def signatureMatrix (p q : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R := Matrix.fromBlocks 1 0 0 (-1)

/-- Top-left positive-definite block entry of $I_{p,q}$. -/
@[scoped simp] theorem signatureMatrix_inl_inl (p q : ℕ) (R : Type*) [CommRing R] (i j : Fin p) :
    signatureMatrix p q R (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin p) (Fin p) R) i j := rfl

/-- Top-right off-diagonal block entry of $I_{p,q}$ vanishes. -/
@[scoped simp] theorem signatureMatrix_inl_inr (p q : ℕ) (R : Type*) [CommRing R]
    (i : Fin p) (j : Fin q) : signatureMatrix p q R (Sum.inl i) (Sum.inr j) = 0 := rfl

/-- Bottom-left off-diagonal block entry of $I_{p,q}$ vanishes. -/
@[scoped simp] theorem signatureMatrix_inr_inl (p q : ℕ) (R : Type*) [CommRing R]
    (i : Fin q) (j : Fin p) : signatureMatrix p q R (Sum.inr i) (Sum.inl j) = 0 := rfl

/-- Bottom-right negative-definite block entry of $I_{p,q}$. -/
@[scoped simp] theorem signatureMatrix_inr_inr (p q : ℕ) (R : Type*) [CommRing R] (i j : Fin q) :
    signatureMatrix p q R (Sum.inr i) (Sum.inr j) = (-1 : Matrix (Fin q) (Fin q) R) i j := rfl

/-- The split-signature matrix $I_{p,q}$ is an involution: $I_{p,q}^2 = I_{p+q}$. -/
@[scoped simp] theorem signatureMatrix_sq (p q : ℕ) (R : Type*) [CommRing R] :
    signatureMatrix p q R * signatureMatrix p q R = 1 := by
  simp [signatureMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- The split-signature matrix $I_{p,q}$ is symmetric under matrix transposition. -/
@[scoped simp] theorem transpose_signatureMatrix (p q : ℕ) (R : Type*) [CommRing R] :
    (signatureMatrix p q R).transpose = signatureMatrix p q R := by
  simp [signatureMatrix, Matrix.fromBlocks_transpose]

/-- Over any commutative star-ring, $I_{p,q}$ is Hermitian: $I_{p,q}^{\mathrm{H}} = I_{p,q}$. -/
@[scoped simp] theorem conjTranspose_signatureMatrix (p q : ℕ) (R : Type*) [CommRing R]
    [StarRing R] : (signatureMatrix p q R)ᴴ = signatureMatrix p q R := by
  simp [signatureMatrix, Matrix.fromBlocks_conjTranspose]

/-- Invertible lift of $I_{p,q}$ to $\mathrm{GL}(\mathrm{Fin}\,p \oplus \mathrm{Fin}\,q, R)$. -/
def signatureGL (p q : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) R :=
  ⟨signatureMatrix p q R, signatureMatrix p q R, signatureMatrix_sq p q R, signatureMatrix_sq p q R⟩

/-- Coercion of `signatureGL` to a raw block matrix recovers `signatureMatrix`. -/
@[scoped simp] theorem coe_signatureGL (p q : ℕ) (R : Type*) [CommRing R] :
    (signatureGL p q R : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R) = signatureMatrix p q R := rfl

/-- In $\mathrm{GL}(\mathrm{Fin}\,p \oplus \mathrm{Fin}\,q, R)$, `signatureGL` squares to $1$. -/
@[scoped simp] theorem signatureGL_sq (p q : ℕ) (R : Type*) [CommRing R] :
    signatureGL p q R * signatureGL p q R = 1 := Units.ext (signatureMatrix_sq p q R)

/-- The group inverse of `signatureGL` equals `signatureGL` itself. -/
@[scoped simp] theorem signatureGL_inv (p q : ℕ) (R : Type*) [CommRing R] :
    (signatureGL p q R)⁻¹ = signatureGL p q R := Units.ext rfl

/-- Membership predicate for $U(p, q)$, requiring $g^{\mathrm{H}} I_{p,q} g = I_{p,q}$. -/
def IsPseudoUnitary (p q : ℕ) (g : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ) : Prop :=
  (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ᴴ * signatureMatrix p q ℂ *
      (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = signatureMatrix p q ℂ

/-- The identity element of $\mathrm{GL}_{p+q}(\mathbb{C})$ lies in $U(p, q)$. -/
theorem isPseudoUnitary_one (p q : ℕ) : IsPseudoUnitary p q 1 := by simp [IsPseudoUnitary]

/-- The split-signature involution `signatureGL` itself lies in $U(p, q)$. -/
theorem isPseudoUnitary_signatureGL (p q : ℕ) : IsPseudoUnitary p q (signatureGL p q ℂ) := by
  rw [IsPseudoUnitary, coe_signatureGL, conjTranspose_signatureMatrix, signatureMatrix_sq, one_mul]

/-- Closure of `IsPseudoUnitary` under group multiplication in $\mathrm{GL}_{p+q}(\mathbb{C})$. -/
theorem isPseudoUnitary_mul {p q : ℕ} {g h : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ}
    (hg : IsPseudoUnitary p q g) (hh : IsPseudoUnitary p q h) : IsPseudoUnitary p q (g * h) := by
  rw [IsPseudoUnitary] at hg hh ⊢
  rw [Units.val_mul, Matrix.conjTranspose_mul]
  have hassoc : h.valᴴ * g.valᴴ * signatureMatrix p q ℂ * (g.val * h.val) =
      h.valᴴ * (g.valᴴ * signatureMatrix p q ℂ * g.val) * h.val := by simp only [Matrix.mul_assoc]
  rw [hassoc, hg, hh]

/-- Closure of `IsPseudoUnitary` under group inversion in $\mathrm{GL}_{p+q}(\mathbb{C})$. -/
theorem isPseudoUnitary_inv {p q : ℕ} {g : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ}
    (hg : IsPseudoUnitary p q g) : IsPseudoUnitary p q g⁻¹ := by
  rw [IsPseudoUnitary] at hg ⊢
  have hAB : g.val * (g⁻¹).val = 1 := g.val_inv
  have hBA : (g⁻¹).valᴴ * g.valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hAB, Matrix.conjTranspose_one]
  have h1 : g.valᴴ * signatureMatrix p q ℂ = signatureMatrix p q ℂ * (g⁻¹).val := by
    calc g.valᴴ * signatureMatrix p q ℂ = (g.valᴴ * signatureMatrix p q ℂ * g.val) * (g⁻¹).val := by
          simp only [Matrix.mul_assoc, hAB, Matrix.mul_one]
      _ = signatureMatrix p q ℂ * (g⁻¹).val := by rw [hg]
  calc (g⁻¹).valᴴ * signatureMatrix p q ℂ * (g⁻¹).val
      = ((g⁻¹).valᴴ * g.valᴴ) * signatureMatrix p q ℂ := by simp only [Matrix.mul_assoc, ← h1]
    _ = signatureMatrix p q ℂ := by rw [hBA, Matrix.one_mul]

/-- The subgroup $U(p, q) \le \mathrm{GL}_{p+q}(\mathbb{C})$ preserving $I_{p,q}$. -/
def pseudoUnitarySubgroup (p q : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ) :=
  ⟨⟨⟨{g | IsPseudoUnitary p q g}, isPseudoUnitary_mul⟩, isPseudoUnitary_one p q⟩,
    isPseudoUnitary_inv⟩

/-- Membership in `pseudoUnitarySubgroup` is equivalent to `IsPseudoUnitary`. -/
@[scoped simp] theorem mem_pseudoUnitarySubgroup_iff (p q : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ) :
    g ∈ pseudoUnitarySubgroup p q ↔ IsPseudoUnitary p q g := Iff.rfl

/-- `signatureGL` is an element of `pseudoUnitarySubgroup`. -/
theorem signatureGL_mem_pseudoUnitary (p q : ℕ) : signatureGL p q ℂ ∈ pseudoUnitarySubgroup p q :=
  isPseudoUnitary_signatureGL p q

/-- Every element of $U(p, q)$ has determinant of complex norm-square equal to $1$. -/
theorem normSq_det_of_isPseudoUnitary {p q : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ} (hg : IsPseudoUnitary p q g) :
    Complex.normSq (Matrix.det (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) = 1 := by
  have hdetJ_sq : Matrix.det (signatureMatrix p q ℂ) * Matrix.det (signatureMatrix p q ℂ) = 1 := by
    rw [← Matrix.det_mul, signatureMatrix_sq, Matrix.det_one]
  have hdetJ_ne : Matrix.det (signatureMatrix p q ℂ) ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, mul_zero] at hdetJ_sq)
  have hdet_eq := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hdet_eq
  have hmul : (star (Matrix.det g.val) * Matrix.det g.val) * Matrix.det (signatureMatrix p q ℂ) =
      1 * Matrix.det (signatureMatrix p q ℂ) := by linear_combination hdet_eq
  refine Complex.ofReal_injective ?_
  rw [← Complex.mul_conj, mul_comm, ← Complex.star_def]
  exact mul_right_cancel₀ hdetJ_ne hmul

/-- Every element of $U(p, q)$ has determinant of complex modulus $1$. -/
theorem norm_det_of_isPseudoUnitary {p q : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ} (hg : IsPseudoUnitary p q g) :
    ‖Matrix.det (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)‖ = 1 := by
  have hsq := normSq_det_of_isPseudoUnitary hg
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (Matrix.det (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ))]

/-- Definite unitarity predicate $u^{\mathrm{H}} u = I_n$ on $\mathrm{GL}_n(\mathbb{C})$. -/
def IsBlockUnitary (n : ℕ) (u : Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  (u : Matrix (Fin n) (Fin n) ℂ)ᴴ * (u : Matrix (Fin n) (Fin n) ℂ) = 1

/-- The identity matrix in $\mathrm{GL}_n(\mathbb{C})$ satisfies `IsBlockUnitary`. -/
theorem isBlockUnitary_one (n : ℕ) : IsBlockUnitary n 1 := by simp [IsBlockUnitary]

/-- Ambient definite unitarity predicate $g^{\mathrm{H}} g = I_{p+q}$. -/
def IsAmbientUnitary (p q : ℕ) (g : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ) : Prop :=
  (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ᴴ *
      (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = 1

/-- The identity matrix in $\mathrm{GL}_{p+q}(\mathbb{C})$ satisfies `IsAmbientUnitary`. -/
theorem isAmbientUnitary_one (p q : ℕ) : IsAmbientUnitary p q 1 := by simp [IsAmbientUnitary]

/-- Block-diagonal embedding realizing $U(p) \times U(q)$ in $\mathrm{GL}_{p+q}(\mathbb{C})$. -/
def compactBlockDiag {p q : ℕ} (u : Matrix.GeneralLinearGroup (Fin p) ℂ)
    (v : Matrix.GeneralLinearGroup (Fin q) ℂ) : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ where
  val := Matrix.fromBlocks u.val 0 0 v.val
  inv := Matrix.fromBlocks u.inv 0 0 v.inv
  val_inv := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  inv_val := by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Matrix coercion of `compactBlockDiag` unfolds to `Matrix.fromBlocks u 0 0 v`. -/
@[scoped simp] theorem coe_compactBlockDiag {p q : ℕ} (u : Matrix.GeneralLinearGroup (Fin p) ℂ)
    (v : Matrix.GeneralLinearGroup (Fin q) ℂ) :
    (compactBlockDiag u v : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) =
      Matrix.fromBlocks (u : Matrix (Fin p) (Fin p) ℂ) 0 0 (v : Matrix (Fin q) (Fin q) ℂ) := rfl

/-- `compactBlockDiag` maps `(1, 1)` to $1 \in \mathrm{GL}_{p+q}(\mathbb{C})$. -/
@[scoped simp] theorem compactBlockDiag_one (p q : ℕ) :
    compactBlockDiag (1 : Matrix.GeneralLinearGroup (Fin p) ℂ)
      (1 : Matrix.GeneralLinearGroup (Fin q) ℂ) = 1 := Units.ext Matrix.fromBlocks_one

/-- `compactBlockDiag` is multiplicative in both block arguments. -/
theorem compactBlockDiag_mul {p q : ℕ} (u₁ u₂ : Matrix.GeneralLinearGroup (Fin p) ℂ)
    (v₁ v₂ : Matrix.GeneralLinearGroup (Fin q) ℂ) :
    compactBlockDiag (u₁ * u₂) (v₁ * v₂) = compactBlockDiag u₁ v₁ * compactBlockDiag u₂ v₂ :=
  Units.ext (by simp [Matrix.fromBlocks_multiply])

/-- `compactBlockDiag` commutes with group inversion. -/
theorem compactBlockDiag_inv {p q : ℕ} (u : Matrix.GeneralLinearGroup (Fin p) ℂ)
    (v : Matrix.GeneralLinearGroup (Fin q) ℂ) :
    (compactBlockDiag u v)⁻¹ = compactBlockDiag u⁻¹ v⁻¹ := Units.ext rfl

/-- Unitary blocks embedded via `compactBlockDiag` preserve $I_{p+q}$. -/
theorem isAmbientUnitary_compactBlockDiag {p q : ℕ}
    {u : Matrix.GeneralLinearGroup (Fin p) ℂ} {v : Matrix.GeneralLinearGroup (Fin q) ℂ}
    (hu : IsBlockUnitary p u) (hv : IsBlockUnitary q v) :
    IsAmbientUnitary p q (compactBlockDiag u v) := by
  rw [IsAmbientUnitary, coe_compactBlockDiag, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply]
  rw [IsBlockUnitary] at hu hv
  simp [hu, hv, Matrix.fromBlocks_one]

/-- Unitary blocks embedded via `compactBlockDiag` preserve $I_{p,q}$. -/
theorem isPseudoUnitary_compactBlockDiag {p q : ℕ}
    {u : Matrix.GeneralLinearGroup (Fin p) ℂ} {v : Matrix.GeneralLinearGroup (Fin q) ℂ}
    (hu : IsBlockUnitary p u) (hv : IsBlockUnitary q v) :
    IsPseudoUnitary p q (compactBlockDiag u v) := by
  rw [IsPseudoUnitary, coe_compactBlockDiag, signatureMatrix, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  rw [IsBlockUnitary] at hu hv
  simp [hu, hv]

/-- Preserving both $I_{p+q}$ and $I_{p,q}$ forces commutation with $I_{p,q}$. -/
theorem commute_signature_of_ambient_pseudo {p q : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ}
    (ha : IsAmbientUnitary p q g) (hp : IsPseudoUnitary p q g) :
    (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * signatureMatrix p q ℂ =
      signatureMatrix p q ℂ * (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) := by
  rw [IsAmbientUnitary] at ha
  rw [IsPseudoUnitary] at hp
  have hAB : g.val * (g⁻¹).val = 1 := g.val_inv
  have hAh : g.valᴴ = (g⁻¹).val := by
    calc g.valᴴ = (g.valᴴ * g.val) * (g⁻¹).val := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
      _ = (g⁻¹).val := by rw [ha, Matrix.one_mul]
  calc g.val * signatureMatrix p q ℂ = g.val * (g.valᴴ * signatureMatrix p q ℂ * g.val) := by
        rw [hp]
    _ = (g.val * (g⁻¹).val) * signatureMatrix p q ℂ * g.val := by simp only [hAh, Matrix.mul_assoc]
    _ = signatureMatrix p q ℂ * g.val := by rw [hAB, Matrix.one_mul]

/-- Paired block-diagonal factors in $\mathrm{GL}_p(\mathbb{C})$ and $\mathrm{GL}_q(\mathbb{C})$. -/
structure CompactBlockPair (p q : ℕ) where
  /-- Positive-definite block factor in $\mathrm{GL}_p(\mathbb{C})$. -/
  posBlock : Matrix.GeneralLinearGroup (Fin p) ℂ
  /-- Negative-definite block factor in $\mathrm{GL}_q(\mathbb{C})$. -/
  negBlock : Matrix.GeneralLinearGroup (Fin q) ℂ

/-- Extensionality for `CompactBlockPair`. -/
@[scoped ext] theorem compactBlockPair_ext {p q : ℕ} {x y : CompactBlockPair p q}
    (hp : x.posBlock = y.posBlock) (hn : x.negBlock = y.negBlock) : x = y :=
  congrArg₂ CompactBlockPair.mk hp hn

/-- Canonical identity inhabitant of `CompactBlockPair p q`. -/
scoped instance instInhabitedCompactBlockPair (p q : ℕ) : Inhabited (CompactBlockPair p q) :=
  ⟨⟨1, 1⟩⟩

/-- Embedding of a `CompactBlockPair` into $\mathrm{GL}_{p+q}(\mathbb{C})$. -/
def compactPairEmbed {p q : ℕ} (P : CompactBlockPair p q) :
    Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) ℂ := compactBlockDiag P.posBlock P.negBlock

/-- Unitary factors of a `CompactBlockPair` preserve both $I_{p+q}$ and $I_{p,q}$. -/
theorem compactPairEmbed_preserves_forms {p q : ℕ} (P : CompactBlockPair p q)
    (hp : IsBlockUnitary p P.posBlock) (hn : IsBlockUnitary q P.negBlock) :
    IsAmbientUnitary p q (compactPairEmbed P) ∧ IsPseudoUnitary p q (compactPairEmbed P) :=
  ⟨isAmbientUnitary_compactBlockDiag hp hn, isPseudoUnitary_compactBlockDiag hp hn⟩

private theorem smul_one_mul_smul_one (a b : ℂ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (b • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

private theorem scalarBlock_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    (Matrix.fromBlocks (a₁ • 1) (b₁ • 1) (c₁ • 1) (d₁ • 1) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      (Matrix.fromBlocks (a₂ • 1) (b₂ • 1) (c₂ • 1) (d₂ • 1) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
    (Matrix.fromBlocks ((a₁ * a₂ + b₁ * c₂) • 1) ((a₁ * b₂ + b₁ * d₂) • 1)
      ((c₁ * a₂ + d₁ * c₂) • 1) ((c₁ * b₂ + d₁ * d₂) • 1) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  rw [Matrix.fromBlocks_multiply]
  simp only [smul_one_mul_smul_one, ← add_smul]

private theorem boost_mul_neg (t : ℝ) :
    (Matrix.fromBlocks ((Real.cosh t : ℂ) • 1) ((Real.sinh t : ℂ) • 1)
        ((Real.sinh t : ℂ) • 1) ((Real.cosh t : ℂ) • 1) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      (Matrix.fromBlocks ((Real.cosh t : ℂ) • 1) ((-(Real.sinh t : ℂ)) • 1)
        ((-(Real.sinh t : ℂ)) • 1) ((Real.cosh t : ℂ) • 1) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = 1 := by
  have hre : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq t
  have hcs : (Real.cosh t : ℂ) * (Real.cosh t : ℂ) -
      (Real.sinh t : ℂ) * (Real.sinh t : ℂ) = 1 := by exact_mod_cast hre
  rw [scalarBlock_mul,
    show (Real.cosh t : ℂ) * (Real.cosh t : ℂ) + (Real.sinh t : ℂ) * -(Real.sinh t : ℂ) = 1 by
      linear_combination hcs,
    show (Real.sinh t : ℂ) * -(Real.sinh t : ℂ) + (Real.cosh t : ℂ) * (Real.cosh t : ℂ) = 1 by
      linear_combination hcs,
    show (Real.cosh t : ℂ) * -(Real.sinh t : ℂ) + (Real.sinh t : ℂ) * (Real.cosh t : ℂ) = 0 by ring,
    show (Real.sinh t : ℂ) * (Real.cosh t : ℂ) + (Real.cosh t : ℂ) * -(Real.sinh t : ℂ) = 0 by ring,
    one_smul, zero_smul, Matrix.fromBlocks_one]

/-- Noncompact hyperbolic boost in $\mathrm{GL}(\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,2, \mathbb{C})$
with rapidity $t \in \mathbb{R}$. -/
noncomputable def hyperbolicBoost (t : ℝ) : Matrix.GeneralLinearGroup (Fin 2 ⊕ Fin 2) ℂ where
  val := Matrix.fromBlocks ((Real.cosh t : ℂ) • 1) ((Real.sinh t : ℂ) • 1)
    ((Real.sinh t : ℂ) • 1) ((Real.cosh t : ℂ) • 1)
  inv := Matrix.fromBlocks ((Real.cosh t : ℂ) • 1) ((-(Real.sinh t : ℂ)) • 1)
    ((-(Real.sinh t : ℂ)) • 1) ((Real.cosh t : ℂ) • 1)
  val_inv := by exact boost_mul_neg t
  inv_val := by
    simpa only [Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_neg] using boost_mul_neg (-t)

/-- Matrix coercion of `hyperbolicBoost t`. -/
@[scoped simp] theorem coe_hyperbolicBoost (t : ℝ) :
    (hyperbolicBoost t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      Matrix.fromBlocks ((Real.cosh t : ℂ) • 1) ((Real.sinh t : ℂ) • 1)
        ((Real.sinh t : ℂ) • 1) ((Real.cosh t : ℂ) • 1) := rfl

/-- Every hyperbolic boost `hyperbolicBoost t` belongs to $U(2, 2)$. -/
theorem isPseudoUnitary_hyperbolicBoost (t : ℝ) : IsPseudoUnitary 2 2 (hyperbolicBoost t) := by
  have hre : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq t
  have hcs : (Real.cosh t : ℂ) * (Real.cosh t : ℂ) -
      (Real.sinh t : ℂ) * (Real.sinh t : ℂ) = 1 := by exact_mod_cast hre
  have hsig : signatureMatrix 2 2 ℂ =
      (Matrix.fromBlocks ((1 : ℂ) • 1) ((0 : ℂ) • 1) ((0 : ℂ) • 1) ((-1 : ℂ) • 1) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by simp [signatureMatrix]
  rw [IsPseudoUnitary, coe_hyperbolicBoost, Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_one]
  rw [hsig, scalarBlock_mul, scalarBlock_mul]
  simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg]
  rw [show (Real.cosh t : ℂ) * (Real.cosh t : ℂ) + -(Real.sinh t : ℂ) * (Real.sinh t : ℂ) = 1 by
        linear_combination hcs,
      show (Real.sinh t : ℂ) * (Real.sinh t : ℂ) + -(Real.cosh t : ℂ) * (Real.cosh t : ℂ) = -1 by
        linear_combination -hcs,
      show (Real.cosh t : ℂ) * (Real.sinh t : ℂ) + -(Real.sinh t : ℂ) * (Real.cosh t : ℂ) = 0 by
        ring,
      show (Real.sinh t : ℂ) * (Real.cosh t : ℂ) + -(Real.cosh t : ℂ) * (Real.sinh t : ℂ) = 0 by
        ring]

/-- For nonzero rapidity $t \ne 0$, `hyperbolicBoost t` fails ambient unitarity $U(4)$. -/
theorem not_ambientUnitary_hyperbolicBoost {t : ℝ} (ht : t ≠ 0) :
    ¬ IsAmbientUnitary 2 2 (hyperbolicBoost t) := by
  rw [IsAmbientUnitary, coe_hyperbolicBoost, Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_one]
  rw [scalarBlock_mul]
  intro h
  have hentry := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at hentry
  have hre : Real.cosh t * Real.cosh t + Real.sinh t * Real.sinh t = 1 := by exact_mod_cast hentry
  have hsinh_zero : Real.sinh t = 0 := by nlinarith [Real.cosh_sq_sub_sinh_sq t]
  rw [Real.sinh_eq] at hsinh_zero
  have ht_neg : t = -t := Real.exp_injective (by linarith)
  exact ht (by linarith)

/-! ### 2. Weyl discriminant and regular semisimple Cartan locus -/

/-- The eigenvalue Vandermonde product $\prod_{i < j} (z_i - z_j)$ over a commutative ring $R$. -/
def eigenVandermonde {n : ℕ} {R : Type*} [CommRing R] (z : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), (z i - z j)

/-- The Laurent unit Weyl discriminant $D_G(u) = \prod_{i < j} (u_i - u_j)(u_i^{-1} - u_j^{-1})$. -/
def weylDiscriminant {n : ℕ} {K : Type*} [CommRing K] (u : Fin n → Kˣ) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j),
    (((u i : K) - (u j : K)) * ((((u i)⁻¹ : Kˣ) : K) - (((u j)⁻¹ : Kˣ) : K)))

/-- Regularity predicate on Cartan eigenvalue tuples, requiring pairwise distinct coordinates. -/
def IsRegularCartan {n : ℕ} {K : Type*} [Monoid K] (u : Fin n → Kˣ) : Prop := Function.Injective u

/-- Real nonnegative norm-square $|D_G(u)|^2$ of the complex Weyl discriminant. -/
noncomputable def discNormSq {n : ℕ} (u : Fin n → ℂˣ) : ℝ := Complex.normSq (weylDiscriminant u)

/-- Any collision $z_i = z_j$ at distinct indices $i \ne j$ annihilates `eigenVandermonde`. -/
theorem eigenVandermonde_eq_zero_of_collision {n : ℕ} {R : Type*} [CommRing R]
    {z : Fin n → R} {i j : Fin n} (hij : i ≠ j) (hcol : z i = z j) : eigenVandermonde z = 0 := by
  rw [eigenVandermonde]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) (by rw [hcol, sub_self]))
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) (by rw [hcol, sub_self]))

/-- Over an integral domain, `eigenVandermonde z` is nonzero if and only if $z$ is injective. -/
theorem eigenVandermonde_ne_zero_iff {n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (z : Fin n → K) : eigenVandermonde z ≠ 0 ↔ Function.Injective z := by
  refine ⟨fun hne i j hij ↦ ?_, fun hinj ↦ ?_⟩
  · by_contra hne_ij
    exact hne (eigenVandermonde_eq_zero_of_collision hne_ij hij)
  · rw [eigenVandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_filter.mp hj).2.ne (hinj heq)

/-- Any collision $u_i = u_j$ at distinct indices $i \ne j$ annihilates `weylDiscriminant`. -/
theorem weylDiscriminant_eq_zero_of_collision {n : ℕ} {K : Type*} [CommRing K]
    {u : Fin n → Kˣ} {i j : Fin n} (hij : i ≠ j) (hcol : u i = u j) : weylDiscriminant u = 0 := by
  rw [weylDiscriminant]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) (by rw [hcol, sub_self, zero_mul]))
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩) (by rw [hcol, sub_self, zero_mul]))

/-- Over an integral domain, `weylDiscriminant u` is nonzero if and only if $u$ is injective. -/
theorem weylDiscriminant_ne_zero_iff {n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (u : Fin n → Kˣ) : weylDiscriminant u ≠ 0 ↔ Function.Injective u := by
  refine ⟨fun hne i j hij ↦ ?_, fun hinj ↦ ?_⟩
  · by_contra hne_ij
    exact hne (weylDiscriminant_eq_zero_of_collision hne_ij hij)
  · rw [weylDiscriminant]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hij_ne : u i ≠ u j := fun heq ↦ (Finset.mem_filter.mp hj).2.ne (hinj heq)
    exact mul_ne_zero (sub_ne_zero.mpr fun hv ↦ hij_ne (Units.ext hv))
      (sub_ne_zero.mpr fun hi ↦ hij_ne (inv_injective (Units.ext hi)))

/-- Nonvanishing of `weylDiscriminant` over an integral domain implies `IsRegularCartan`. -/
theorem isRegularCartan_of_disc_ne_zero {n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    {u : Fin n → Kˣ} (h : weylDiscriminant u ≠ 0) : IsRegularCartan u :=
  (weylDiscriminant_ne_zero_iff u).mp h

/-- Characterization of `IsRegularCartan` by nonvanishing of `weylDiscriminant`. -/
theorem weylDiscriminant_ne_zero_iff_regular {n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    (u : Fin n → Kˣ) : weylDiscriminant u ≠ 0 ↔ IsRegularCartan u :=
  weylDiscriminant_ne_zero_iff u

/-- Regularity of Cartan eigenvalue tuples is preserved under Weyl coordinate permutations. -/
theorem isRegularCartan_comp_equiv {n : ℕ} {K : Type*} [Monoid K] (σ : Equiv.Perm (Fin n))
    {u : Fin n → Kˣ} (hu : IsRegularCartan u) : IsRegularCartan (u ∘ σ) := hu.comp σ.injective

private theorem prod_upper_eq_subtype {n : ℕ} {M : Type*} [CommMonoid M] (F : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), F i j) =
      ∏ p : {q : Fin n × Fin n // q.1 < q.2}, F p.1.1 p.1.2 := by
  have hprod : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), F i j) =
      ∏ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q ↦ q.1 < q.2), F q.1 q.2 := by
    simp only [Finset.prod_filter]
    exact (Fintype.prod_prod_type fun q : Fin n × Fin n ↦ if q.1 < q.2 then F q.1 q.2 else 1).symm
  rw [hprod]
  symm
  exact Finset.prod_bij (fun p _ ↦ p.1)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, p.2⟩)
    (fun _ _ _ _ hab ↦ Subtype.ext hab)
    (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private theorem prod_upper_comp_equiv {n : ℕ} {M : Type*} [CommMonoid M]
    (F : Fin n → Fin n → M) (hsym : ∀ i j : Fin n, F j i = F i j) (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), F (σ i) (σ j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), F i j := by
  rw [prod_upper_eq_subtype, prod_upper_eq_subtype]
  let fwd : ∀ τ : Equiv.Perm (Fin n),
      {q : Fin n × Fin n // q.1 < q.2} → {q : Fin n × Fin n // q.1 < q.2} := fun τ p ↦
    if h : τ p.1.1 < τ p.1.2 then ⟨(τ p.1.1, τ p.1.2), h⟩
    else ⟨(τ p.1.2, τ p.1.1), lt_of_le_of_ne (not_lt.mp h) fun heq ↦ p.2.ne (τ.injective heq.symm)⟩
  have hinv : ∀ (τ : Equiv.Perm (Fin n)) (p : {q : Fin n × Fin n // q.1 < q.2}),
      fwd τ.symm (fwd τ p) = p := fun τ ⟨⟨i, j⟩, hij⟩ ↦ by
    have hij' : i < j := hij
    dsimp only [fwd]
    split_ifs with h₁ h₂ h₃
    · exact Subtype.ext (Prod.ext (τ.symm_apply_apply i) (τ.symm_apply_apply j))
    · exact absurd hij' (by rwa [τ.symm_apply_apply i, τ.symm_apply_apply j] at h₂)
    · exact absurd (by rwa [τ.symm_apply_apply j, τ.symm_apply_apply i] at h₃) (not_lt_of_gt hij')
    · exact Subtype.ext (Prod.ext (τ.symm_apply_apply i) (τ.symm_apply_apply j))
  let e : {q : Fin n × Fin n // q.1 < q.2} ≃ {q : Fin n × Fin n // q.1 < q.2} :=
    ⟨fwd σ, fwd σ.symm, hinv σ, fun p ↦ by simpa using hinv σ.symm p⟩
  symm
  refine (Equiv.prod_comp e fun p ↦ F p.1.1 p.1.2).symm.trans (Finset.prod_congr rfl fun p _ ↦ ?_)
  dsimp only [e, Equiv.coe_fn_mk, fwd]
  split_ifs
  · rfl
  · exact hsym (σ p.1.1) (σ p.1.2)

/-- Exact Weyl-group permutation invariance of `weylDiscriminant` over any commutative ring. -/
theorem weylDiscriminant_comp_equiv {n : ℕ} {K : Type*} [CommRing K]
    (σ : Equiv.Perm (Fin n)) (u : Fin n → Kˣ) : weylDiscriminant (u ∘ σ) = weylDiscriminant u :=
  prod_upper_comp_equiv (fun i j ↦ ((u i : K) - (u j : K)) *
    ((((u i)⁻¹ : Kˣ) : K) - (((u j)⁻¹ : Kˣ) : K))) (fun _ _ ↦ by ring) σ

/-- Permutation invariance of the complex norm `‖weylDiscriminant u‖`. -/
theorem norm_weylDiscriminant_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ℂˣ) :
    ‖weylDiscriminant (u ∘ σ)‖ = ‖weylDiscriminant u‖ := by rw [weylDiscriminant_comp_equiv]

/-- Permutation invariance of `discNormSq` under the symmetric Weyl group. -/
theorem discNormSq_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ℂˣ) :
    discNormSq (u ∘ σ) = discNormSq u := by rw [discNormSq, discNormSq, weylDiscriminant_comp_equiv]

/-- Permutation invariance of the complex Vandermonde modulus `‖eigenVandermonde z‖`. -/
theorem norm_eigenVandermonde_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ) :
    ‖eigenVandermonde (z ∘ σ)‖ = ‖eigenVandermonde z‖ := by
  rw [eigenVandermonde, eigenVandermonde, norm_prod, norm_prod]
  simp only [norm_prod]
  exact prod_upper_comp_equiv (fun i j ↦ ‖z i - z j‖) (fun i j ↦ norm_sub_rev (z j) (z i)) σ

/-- Nonnegativity of `discNormSq` for all Cartan tuples over $\mathbb{C}$. -/
theorem discNormSq_nonneg {n : ℕ} (u : Fin n → ℂˣ) : 0 ≤ discNormSq u :=
  Complex.normSq_nonneg (weylDiscriminant u)

/-- Strict positivity $0 < |D_G(u)|^2$ of `discNormSq` on regular Cartan tuples. -/
theorem discNormSq_pos_of_isRegularCartan {n : ℕ} {u : Fin n → ℂˣ} (hu : IsRegularCartan u) :
    0 < discNormSq u := Complex.normSq_pos.mpr ((weylDiscriminant_ne_zero_iff_regular u).mpr hu)

/-- Exact equivalence between `0 < discNormSq u` and `IsRegularCartan u` over $\mathbb{C}$. -/
theorem discNormSq_pos_iff {n : ℕ} (u : Fin n → ℂˣ) : 0 < discNormSq u ↔ IsRegularCartan u := by
  rw [discNormSq, Complex.normSq_pos, weylDiscriminant_ne_zero_iff_regular]

/-- Spectral Cartan packet pairing invertible eigenvalues with Weyl numerator amplitudes. -/
structure CartanEigenPacket (n : ℕ) where
  /-- Invertible Cartan eigenvalue tuple $u \in (\mathbb{C}^\times)^n$. -/
  eigenUnits : Fin n → ℂˣ
  /-- Complex Weyl numerator coefficients along the Cartan coordinates. -/
  numerWeights : Fin n → ℂ

/-- Extensionality for `CartanEigenPacket`. -/
@[scoped ext] theorem cartanEigenPacket_ext {n : ℕ} {x y : CartanEigenPacket n}
    (he : x.eigenUnits = y.eigenUnits) (hw : x.numerWeights = y.numerWeights) : x = y :=
  congrArg₂ CartanEigenPacket.mk he hw

/-- Canonical inhabitant of `CartanEigenPacket n` with unit eigenvalues and zero weights. -/
scoped instance instInhabitedCartanEigenPacket (n : ℕ) : Inhabited (CartanEigenPacket n) :=
  ⟨⟨fun _ ↦ 1, fun _ ↦ 0⟩⟩

/-- Weyl discriminant associated with the Cartan eigenvalues of a `CartanEigenPacket`. -/
def packetDiscriminant {n : ℕ} (P : CartanEigenPacket n) : ℂ := weylDiscriminant P.eigenUnits

/-- Norm $|D_G(u)|$ of the Weyl discriminant of a `CartanEigenPacket`. -/
noncomputable def packetDiscNorm {n : ℕ} (P : CartanEigenPacket n) : ℝ :=
  ‖weylDiscriminant P.eigenUnits‖

/-- Linear Weyl numerator $\sum_i c_i u_i$ evaluated on a `CartanEigenPacket`. -/
def packetNumerator {n : ℕ} (P : CartanEigenPacket n) : ℂ :=
  ∑ i : Fin n, P.numerWeights i * (P.eigenUnits i : ℂ)

/-! ### 3. Admissible $K$-finite trace character and local $L^1$ integral pairing -/

/-- The $K$-type multiplicity trace functional $\Theta_\pi(f) = \sum_i m(i) \, \mathrm{Tr}_i(f)$. -/
noncomputable def admissibleTrace {ι : Type*} (mult : ι → ℕ) (kTrace : ι → ℂ) : ℂ :=
  ∑' i : ι, (mult i : ℂ) * kTrace i

/-- Summability of weighted $K$-type traces is preserved under pointwise addition. -/
theorem summable_admissible_add {ι : Type*} (mult : ι → ℕ) {f g : ι → ℂ}
    (hf : Summable fun i ↦ (mult i : ℂ) * f i) (hg : Summable fun i ↦ (mult i : ℂ) * g i) :
    Summable fun i ↦ (mult i : ℂ) * (f i + g i) :=
  (funext fun i ↦ mul_add (mult i : ℂ) (f i) (g i)) ▸ hf.add hg

/-- Guarded additivity of `admissibleTrace` under explicit summability of both $K$-type series. -/
theorem admissibleTrace_add {ι : Type*} (mult : ι → ℕ) {f g : ι → ℂ}
    (hf : Summable fun i ↦ (mult i : ℂ) * f i) (hg : Summable fun i ↦ (mult i : ℂ) * g i) :
    admissibleTrace mult (fun i ↦ f i + g i) =
      admissibleTrace mult f + admissibleTrace mult g := by
  rw [admissibleTrace, admissibleTrace, admissibleTrace,
    show (fun i ↦ (mult i : ℂ) * (f i + g i)) =
      fun i ↦ (mult i : ℂ) * f i + (mult i : ℂ) * g i from funext fun i ↦ mul_add _ _ _]
  exact (hf.hasSum.add hg.hasSum).tsum_eq

/-- Guarded complex scalar homogeneity of `admissibleTrace` under explicit summability. -/
theorem admissibleTrace_smul {ι : Type*} (mult : ι → ℕ) (c : ℂ) {f : ι → ℂ}
    (hf : Summable fun i ↦ (mult i : ℂ) * f i) :
    admissibleTrace mult (fun i ↦ c * f i) = c * admissibleTrace mult f := by
  rw [admissibleTrace, admissibleTrace,
    show (fun i ↦ (mult i : ℂ) * (c * f i)) = fun i ↦ c * ((mult i : ℂ) * f i) from
      funext fun _ ↦ by ring]
  exact hf.tsum_mul_left c

/-- Norm summability implies complex summability and the triangle bound for `admissibleTrace`. -/
theorem norm_admissibleTrace_le {ι : Type*} (mult : ι → ℕ) {f : ι → ℂ}
    (hnorm : Summable fun i ↦ (mult i : ℝ) * ‖f i‖) :
    Summable (fun i ↦ (mult i : ℂ) * f i) ∧
      ‖admissibleTrace mult f‖ ≤ ∑' i : ι, (mult i : ℝ) * ‖f i‖ := by
  have hnorm_eq : (fun i ↦ ‖(mult i : ℂ) * f i‖) = fun i ↦ (mult i : ℝ) * ‖f i‖ :=
    funext fun i ↦ by rw [norm_mul, Complex.norm_natCast]
  have hsum_norm : Summable fun i ↦ ‖(mult i : ℂ) * f i‖ := hnorm_eq.symm ▸ hnorm
  refine ⟨Summable.of_norm hsum_norm, ?_⟩
  rw [admissibleTrace, ← hnorm_eq]
  exact norm_tsum_le_tsum_norm hsum_norm

/-- Domination by a summable weight $w$ ensures summability and bounds `‖admissibleTrace‖`. -/
theorem summable_admissible_of_majorant {ι : Type*} (mult : ι → ℕ) {f : ι → ℂ} {w : ι → ℝ}
    (hw : Summable w) (hle : ∀ i : ι, (mult i : ℝ) * ‖f i‖ ≤ w i) :
    Summable (fun i ↦ (mult i : ℂ) * f i) ∧ ‖admissibleTrace mult f‖ ≤ ∑' i : ι, w i := by
  have hnorm_le : ∀ i : ι, ‖(mult i : ℂ) * f i‖ ≤ w i := fun i ↦ by
    rw [norm_mul, Complex.norm_natCast]
    exact hle i
  have hsum_r : Summable fun i ↦ (mult i : ℝ) * ‖f i‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hw
  exact ⟨Summable.of_norm_bounded hw hnorm_le,
    (norm_admissibleTrace_le mult hsum_r).2.trans (Summable.tsum_le_tsum hle hsum_r hw)⟩

/-- On a finite $K$-type index type, `admissibleTrace` reduces to the finite sum. -/
theorem admissibleTrace_fintype {ι : Type*} [Fintype ι] (mult : ι → ℕ) (kTrace : ι → ℂ) :
    admissibleTrace mult kTrace = ∑ i : ι, (mult i : ℂ) * kTrace i := (hasSum_fintype _).tsum_eq

/-- For a $K$-finite operator vanishing outside $s$, `admissibleTrace` equals the finite sum. -/
theorem admissibleTrace_support_finset {ι : Type*} (mult : ι → ℕ) (kTrace : ι → ℂ) (s : Finset ι)
    (hsupp : ∀ i : ι, i ∉ s → kTrace i = 0) : Summable (fun i ↦ (mult i : ℂ) * kTrace i) ∧
      admissibleTrace mult kTrace = ∑ i ∈ s, (mult i : ℂ) * kTrace i := by
  have hhas : HasSum (fun i ↦ (mult i : ℂ) * kTrace i) (∑ i ∈ s, (mult i : ℂ) * kTrace i) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ by rw [hsupp i hi, mul_zero]
  exact ⟨hhas.summable, hhas.tsum_eq⟩

/-- Admissible $K$-type trace packet pairing a multiplicity function with operator traces. -/
structure FiniteTracePacket (ι : Type*) where
  /-- Nonnegative integer $K$-type multiplicity $m_\pi(\tau)$. -/
  mult : ι → ℕ
  /-- Isotypic $K$-type operator trace $\mathrm{Tr}(\pi_\tau(f))$. -/
  kTrace : ι → ℂ

/-- Extensionality for `FiniteTracePacket`. -/
@[scoped ext] theorem finiteTracePacket_ext {ι : Type*} {x y : FiniteTracePacket ι}
    (hm : x.mult = y.mult) (hk : x.kTrace = y.kTrace) : x = y :=
  congrArg₂ FiniteTracePacket.mk hm hk

/-- Canonical zero inhabitant of `FiniteTracePacket ι`. -/
scoped instance instInhabitedFiniteTracePacket (ι : Type*) : Inhabited (FiniteTracePacket ι) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0⟩⟩

/-- Evaluation of the distributional trace series on a `FiniteTracePacket`. -/
noncomputable def packetTraceEval {ι : Type*} (P : FiniteTracePacket ι) : ℂ :=
  admissibleTrace P.mult P.kTrace

/-- On a finite index type, `packetTraceEval` equals the finite sum over all $K$-types. -/
theorem packetTraceEval_fintype {ι : Type*} [Fintype ι] (P : FiniteTracePacket ι) :
    packetTraceEval P = ∑ i : ι, (P.mult i : ℂ) * P.kTrace i :=
  admissibleTrace_fintype P.mult P.kTrace

/-- Conjugation-invariance predicate $\Theta(h g h^{-1}) = \Theta(g)$ on a group $G$. -/
def IsConjInvariant {G : Type*} [Group G] (charFn : G → ℂ) : Prop :=
  ∀ h g : G, charFn (h * g * h⁻¹) = charFn g

/-- Constant functions on any group $G$ satisfy `IsConjInvariant`. -/
theorem isConjInvariant_const {G : Type*} [Group G] (c : ℂ) : IsConjInvariant (fun _ : G ↦ c) :=
  fun _ _ ↦ rfl

/-- Matrix trace conjugated by an element of $\mathrm{GL}_n(\mathbb{C})$. -/
def matrixConjTrace {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.GeneralLinearGroup n ℂ) (X : Matrix n n ℂ) : ℂ := Matrix.trace (g.val * X * g.inv)

/-- Conjugation in $\mathrm{GL}_n(\mathbb{C})$ preserves the matrix trace. -/
@[scoped simp] theorem matrixConjTrace_eq_trace {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.GeneralLinearGroup n ℂ) (X : Matrix n n ℂ) :
    matrixConjTrace g X = Matrix.trace X := by
  rw [matrixConjTrace, Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]

/-- The matrix trace on $\mathrm{GL}_n(\mathbb{C})$ satisfies `IsConjInvariant`. -/
theorem isConjInvariant_trace_on_gl (n : Type*) [Fintype n] [DecidableEq n] :
    IsConjInvariant (fun g : Matrix.GeneralLinearGroup n ℂ ↦ Matrix.trace g.val) :=
  fun h g ↦ matrixConjTrace_eq_trace h g.val

/-- Local $L^1$ integral pairing $\int_{G_{\mathrm{reg}}} \Theta(x) f(x) \, \mathrm{d}\mu(x)$. -/
noncomputable def regularIntegralPairing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (regSet : Set X) (charFn testFn : X → ℂ) : ℂ := ∫ x in regSet, charFn x * testFn x ∂μ

/-- Guarded additivity of `regularIntegralPairing` in the test function. -/
theorem regularIntegralPairing_add {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (regSet : Set X) (charFn : X → ℂ) {f₁ f₂ : X → ℂ}
    (h₁ : IntegrableOn (fun x ↦ charFn x * f₁ x) regSet μ)
    (h₂ : IntegrableOn (fun x ↦ charFn x * f₂ x) regSet μ) :
    regularIntegralPairing μ regSet charFn (fun x ↦ f₁ x + f₂ x) =
      regularIntegralPairing μ regSet charFn f₁ + regularIntegralPairing μ regSet charFn f₂ := by
  rw [regularIntegralPairing, regularIntegralPairing, regularIntegralPairing,
    show (fun x ↦ charFn x * (f₁ x + f₂ x)) = fun x ↦ charFn x * f₁ x + charFn x * f₂ x from
      funext fun x ↦ mul_add (charFn x) _ _]
  exact integral_add h₁ h₂

/-- Complex scalar linearity of `regularIntegralPairing` in the test function. -/
theorem regularIntegralPairing_smul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (regSet : Set X) (charFn : X → ℂ) (c : ℂ) (f : X → ℂ) :
    regularIntegralPairing μ regSet charFn (fun x ↦ c * f x) =
      c * regularIntegralPairing μ regSet charFn f := by
  rw [regularIntegralPairing, regularIntegralPairing,
    show (fun x ↦ charFn x * (c * f x)) = fun x ↦ c * (charFn x * f x) from funext fun _ ↦ by ring,
    integral_const_mul]

/-- Norm bound `‖regularIntegralPairing μ regSet charFn testFn‖ ≤ ∫_{regSet} ‖charFn‖ ‖testFn‖`. -/
theorem norm_regularIntegralPairing_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (regSet : Set X) (charFn testFn : X → ℂ) :
    ‖regularIntegralPairing μ regSet charFn testFn‖ ≤
      ∫ x in regSet, ‖charFn x‖ * ‖testFn x‖ ∂μ := by
  rw [regularIntegralPairing, ← show (fun x ↦ ‖charFn x * testFn x‖) =
    fun x ↦ ‖charFn x‖ * ‖testFn x‖ from funext fun x ↦ norm_mul (charFn x) (testFn x)]
  exact norm_integral_le_integral_norm _

/-- Null singular complement implies `regularIntegralPairing` equals the global integral. -/
theorem regularIntegralPairing_eq_global {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {regSet : Set X} (hnull : μ regSetᶜ = 0) (charFn testFn : X → ℂ) :
    regularIntegralPairing μ regSet charFn testFn = ∫ x, charFn x * testFn x ∂μ := by
  rw [regularIntegralPairing, setIntegral_congr_set (ae_eq_univ.mpr hnull), setIntegral_univ]

private theorem integrableOn_and_sum_setIntegral {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (regSet : Set X) (s : Finset ι) (F : ι → X → ℂ)
    (hint : ∀ i ∈ s, IntegrableOn (F i) regSet μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, F i x) regSet μ ∧
      (∑ i ∈ s, ∫ x in regSet, F i x ∂μ) = ∫ x in regSet, (∑ i ∈ s, F i x) ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
    have ha_int : IntegrableOn (F a) regSet μ := hint a (Finset.mem_insert_self a t)
    have hfun : (fun x ↦ ∑ i ∈ insert a t, F i x) = fun x ↦ F a x + ∑ i ∈ t, F i x :=
      funext fun _ ↦ Finset.sum_insert hat
    refine ⟨hfun ▸ ha_int.add ht_int, ?_⟩
    rw [Finset.sum_insert hat, ht_eq, hfun, integral_add ha_int ht_int]

/-- Agreement of `admissibleTrace` with `regularIntegralPairing` for any finite $K$-packet. -/
theorem admissibleTrace_eq_integralPairing {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : Measure X) (regSet : Set X) (mult : ι → ℕ) (s : Finset ι)
    (modeDensity : ι → X → ℂ) (testFn : X → ℂ)
    (hint : ∀ i ∈ s, IntegrableOn (fun x ↦ modeDensity i x * testFn x) regSet μ) :
    admissibleTrace mult
        (fun i ↦ if i ∈ s then regularIntegralPairing μ regSet (modeDensity i) testFn else 0) =
      regularIntegralPairing μ regSet (fun x ↦ ∑ i ∈ s, (mult i : ℂ) * modeDensity i x) testFn := by
  have hsupp : ∀ i : ι, i ∉ s →
      (if i ∈ s then regularIntegralPairing μ regSet (modeDensity i) testFn else 0) = 0 :=
    fun _ hi ↦ by simp [hi]
  rw [(admissibleTrace_support_finset mult _ s hsupp).2, regularIntegralPairing]
  have hsum_eq : (∑ i ∈ s, (mult i : ℂ) *
        (if i ∈ s then regularIntegralPairing μ regSet (modeDensity i) testFn else 0)) =
      ∑ i ∈ s, ∫ x in regSet, (mult i : ℂ) * (modeDensity i x * testFn x) ∂μ :=
    Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte, regularIntegralPairing,
      ← integral_const_mul]
  rw [hsum_eq, (integrableOn_and_sum_setIntegral μ regSet s _
    (fun i hi ↦ (hint i hi).const_mul (mult i : ℂ))).2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegative integrable real error density with zero integral on `regSet` vanishes a.e. -/
theorem ae_zero_of_nonneg_setIntegral_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (regSet : Set X) {d : X → ℝ} (hnn : ∀ x : X, 0 ≤ d x) (hint : IntegrableOn d regSet μ)
    (hzero : ∫ x in regSet, d x ∂μ = 0) : d =ᵐ[μ.restrict regSet] 0 :=
  (integral_eq_zero_iff_of_nonneg hnn hint).mp hzero

/-- Complex density uniqueness on $G_{\mathrm{reg}}$: agreement against $\overline{\Theta_1 -
\Theta_2}$ forces $\Theta_1 = \Theta_2$ $\mu$-a.e. on `regSet`. -/
theorem regularDensity_ae_unique {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (regSet : Set X) {char₁ char₂ : X → ℂ}
    (h₁ : IntegrableOn (fun x ↦ char₁ x * star (char₁ x - char₂ x)) regSet μ)
    (h₂ : IntegrableOn (fun x ↦ char₂ x * star (char₁ x - char₂ x)) regSet μ)
    (heq : regularIntegralPairing μ regSet char₁ (fun x ↦ star (char₁ x - char₂ x)) =
      regularIntegralPairing μ regSet char₂ (fun x ↦ star (char₁ x - char₂ x))) :
    char₁ =ᵐ[μ.restrict regSet] char₂ := by
  rw [regularIntegralPairing, regularIntegralPairing] at heq
  have hsub_eq : (fun x ↦ char₁ x * star (char₁ x - char₂ x) -
      char₂ x * star (char₁ x - char₂ x)) =
        fun x ↦ (char₁ x - char₂ x) * star (char₁ x - char₂ x) := funext fun _ ↦ by ring
  have hdiff_int :
      Integrable (fun x ↦ (char₁ x - char₂ x) * star (char₁ x - char₂ x)) (μ.restrict regSet) :=
    hsub_eq ▸ h₁.sub h₂
  have hdiff_zero : ∫ x in regSet, (char₁ x - char₂ x) * star (char₁ x - char₂ x) ∂μ = 0 := by
    rw [← hsub_eq, integral_sub h₁ h₂]
    exact sub_eq_zero.mpr heq
  have hre_fun : (fun x ↦ Complex.reCLM ((char₁ x - char₂ x) * star (char₁ x - char₂ x))) =
      fun x ↦ Complex.normSq (char₁ x - char₂ x) := funext fun x ↦ by
    rw [Complex.star_def, Complex.mul_conj]
    exact Complex.ofReal_re _
  have hre_int : IntegrableOn (fun x ↦ Complex.normSq (char₁ x - char₂ x)) regSet μ :=
    hre_fun ▸ Complex.reCLM.integrable_comp hdiff_int
  have hre_zero : ∫ x in regSet, Complex.normSq (char₁ x - char₂ x) ∂μ = 0 := by
    change ∫ x in regSet, (fun y ↦ Complex.normSq (char₁ y - char₂ y)) x ∂μ = 0
    rw [← hre_fun]
    have hcomm := Complex.reCLM.integral_comp_comm hdiff_int
    rwa [hdiff_zero, map_zero] at hcomm
  filter_upwards [ae_zero_of_nonneg_setIntegral_zero μ regSet
    (fun _ ↦ Complex.normSq_nonneg _) hre_int hre_zero] with x hx
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hx)

/-! ### 4. Harish-Chandra tempered $|D_G|^{-1/2}$ character bound and Casimir radial regularity -/

/-- Unit-guarded inverse square-root majorant $d^{-1/2}$ for strictly positive $d > 0$. -/
noncomputable def invSqrtDisc (d : ℝ) (hd : 0 < d) : ℝ :=
  (((Units.mk0 (Real.sqrt d) (ne_of_gt (Real.sqrt_pos.mpr hd)))⁻¹ : ℝˣ) : ℝ)

/-- Strict positivity of `invSqrtDisc d hd` for every $d > 0$. -/
theorem invSqrtDisc_pos (d : ℝ) (hd : 0 < d) : 0 < invSqrtDisc d hd := by
  rw [invSqrtDisc, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact inv_pos.mpr (Real.sqrt_pos.mpr hd)

/-- Cancellation law $\sqrt{d} \cdot d^{-1/2} = 1$ for the guarded inverse square-root. -/
@[scoped simp] theorem sqrt_mul_invSqrtDisc (d : ℝ) (hd : 0 < d) :
    Real.sqrt d * invSqrtDisc d hd = 1 :=
  Units.mul_inv (Units.mk0 (Real.sqrt d) (ne_of_gt (Real.sqrt_pos.mpr hd)))

/-- Commuted cancellation law $d^{-1/2} \cdot \sqrt{d} = 1$. -/
@[scoped simp] theorem invSqrtDisc_mul_sqrt (d : ℝ) (hd : 0 < d) :
    invSqrtDisc d hd * Real.sqrt d = 1 :=
  Units.inv_mul (Units.mk0 (Real.sqrt d) (ne_of_gt (Real.sqrt_pos.mpr hd)))

/-- Square identity $(d^{-1/2})^2 \cdot d = 1$ for every $d > 0$. -/
theorem sq_invSqrtDisc_mul (d : ℝ) (hd : 0 < d) : invSqrtDisc d hd * invSqrtDisc d hd * d = 1 := by
  calc invSqrtDisc d hd * invSqrtDisc d hd * d
      = invSqrtDisc d hd * invSqrtDisc d hd * (Real.sqrt d * Real.sqrt d) := by
        rw [Real.mul_self_sqrt hd.le]
    _ = (invSqrtDisc d hd * Real.sqrt d) * (invSqrtDisc d hd * Real.sqrt d) := by ring
    _ = 1 := by rw [invSqrtDisc_mul_sqrt, mul_one]

/-- Antitonicity of `invSqrtDisc` on $(0, \infty)$. -/
theorem invSqrtDisc_antitone {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) (hle : d₁ ≤ d₂) :
    invSqrtDisc d₂ h₂ ≤ invSqrtDisc d₁ h₁ := by
  calc invSqrtDisc d₂ h₂ = (invSqrtDisc d₂ h₂ * Real.sqrt d₁) * invSqrtDisc d₁ h₁ := by
        rw [mul_assoc, sqrt_mul_invSqrtDisc, mul_one]
    _ ≤ (invSqrtDisc d₂ h₂ * Real.sqrt d₂) * invSqrtDisc d₁ h₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle)
          (invSqrtDisc_pos d₂ h₂).le) (invSqrtDisc_pos d₁ h₁).le
    _ = invSqrtDisc d₁ h₁ := by rw [invSqrtDisc_mul_sqrt, one_mul]

/-- Unbounded divergence of `invSqrtDisc d hd` as $d \to 0^+$. -/
theorem invSqrtDisc_unbounded_near_zero (M : ℝ) :
    ∃ d : ℝ, ∃ hd : 0 < d, d < 1 ∧ M < invSqrtDisc d hd := by
  let K : ℝ := max M 1 + 1
  have hK_pos : 1 < K := by linarith [le_max_right M 1]
  let uK : ℝˣ := Units.mk0 K (by positivity)
  let d : ℝ := ((uK⁻¹ : ℝˣ) : ℝ) * ((uK⁻¹ : ℝˣ) : ℝ)
  have huK_pos : 0 < ((uK⁻¹ : ℝˣ) : ℝ) := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    positivity
  have hd : 0 < d := mul_pos huK_pos huK_pos
  have hmul : Real.sqrt d * K = 1 := (Real.sqrt_mul_self huK_pos.le).symm ▸ Units.inv_mul uK
  have hinv_eq : invSqrtDisc d hd = K := by
    calc invSqrtDisc d hd = (invSqrtDisc d hd * Real.sqrt d) * K := by rw [mul_assoc, hmul, mul_one]
      _ = K := by rw [invSqrtDisc_mul_sqrt, one_mul]
  have hprod : ((uK⁻¹ : ℝˣ) : ℝ) * K = 1 := Units.inv_mul uK
  have huK_lt : ((uK⁻¹ : ℝˣ) : ℝ) < 1 := by nlinarith
  exact ⟨d, hd, by nlinarith, hinv_eq ▸ by linarith [le_max_left M 1]⟩

/-- Harish-Chandra's tempered character bound predicate (Knapp 1986, Theorem 12.7). -/
def IsTemperedCharBound {G : Type*} (discVal : G → ℝ) (charVal : G → ℂ) (C : ℝ) : Prop :=
  ∀ g : G, 0 < discVal g → Real.sqrt (discVal g) * ‖charVal g‖ ≤ C

/-- Equivalence between $|D_G|^{1/2} |\Theta_\pi| \le C$ and $|\Theta_\pi| \le C |D_G|^{-1/2}$. -/
theorem isTemperedCharBound_iff_invSqrt {G : Type*} (discVal : G → ℝ) (charVal : G → ℂ) (C : ℝ) :
    IsTemperedCharBound discVal charVal C ↔
      ∀ (g : G) (hg : 0 < discVal g), ‖charVal g‖ ≤ C * invSqrtDisc (discVal g) hg := by
  refine ⟨fun htemp g hg ↦ ?_, fun hmaj g hg ↦ ?_⟩
  · calc ‖charVal g‖ = Real.sqrt (discVal g) * ‖charVal g‖ * invSqrtDisc (discVal g) hg := by
          rw [mul_right_comm, sqrt_mul_invSqrtDisc, one_mul]
      _ ≤ C * invSqrtDisc (discVal g) hg :=
          mul_le_mul_of_nonneg_right (htemp g hg) (invSqrtDisc_pos (discVal g) hg).le
  · calc Real.sqrt (discVal g) * ‖charVal g‖
        ≤ Real.sqrt (discVal g) * (C * invSqrtDisc (discVal g) hg) :=
          mul_le_mul_of_nonneg_left (hmaj g hg) (Real.sqrt_nonneg (discVal g))
      _ = C := by rw [mul_left_comm, sqrt_mul_invSqrtDisc, mul_one]

/-- The zero character satisfies `IsTemperedCharBound` with any $C \ge 0$. -/
theorem isTemperedCharBound_zero {G : Type*} (discVal : G → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    IsTemperedCharBound discVal (fun _ ↦ 0) C := fun _ _ ↦ by simp [hC]

/-- Stability of `IsTemperedCharBound` under arbitrary finite $L$-packet sums. -/
theorem isTemperedCharBound_finset_sum {ι G : Type*} (s : Finset ι) (discVal : G → ℝ)
    (charFam : ι → G → ℂ) (boundFam : ι → ℝ)
    (hFam : ∀ i ∈ s, IsTemperedCharBound discVal (charFam i) (boundFam i)) :
    IsTemperedCharBound discVal (fun g ↦ ∑ i ∈ s, charFam i g) (∑ i ∈ s, boundFam i) :=
  fun g hg ↦ (mul_le_mul_of_nonneg_left (norm_sum_le s fun i ↦ charFam i g)
    (Real.sqrt_nonneg _)).trans ((Finset.mul_sum _ _ _).le.trans
      (Finset.sum_le_sum fun i hi ↦ hFam i hi g hg))

/-- Stability of `IsTemperedCharBound` under scalar twists by unitary characters (`‖χ g‖ = 1`). -/
theorem isTemperedCharBound_unitary_twist {G : Type*} {discVal : G → ℝ} {charVal χ : G → ℂ}
    {C : ℝ} (hχ : ∀ g : G, ‖χ g‖ = 1) (htemp : IsTemperedCharBound discVal charVal C) :
    IsTemperedCharBound discVal (fun g ↦ χ g * charVal g) C := fun g hg ↦ by
  rw [norm_mul, hχ g, one_mul]
  exact htemp g hg

/-- Exact invariance of `IsTemperedCharBound` under unitary scalar twists (`‖χ g‖ = 1`). -/
theorem isTemperedCharBound_twist_iff {G : Type*} (discVal : G → ℝ) (charVal : G → ℂ)
    {χ : G → ℂ} (hχ : ∀ g : G, ‖χ g‖ = 1) (C : ℝ) :
    IsTemperedCharBound discVal (fun g ↦ χ g * charVal g) C ↔
      IsTemperedCharBound discVal charVal C := by
  refine ⟨fun h g hg ↦ ?_, isTemperedCharBound_unitary_twist hχ⟩
  have h1 := h g hg
  rwa [norm_mul, hχ g, one_mul] at h1

/-- Conjugation pullback stability of `IsTemperedCharBound` when `discVal` is invariant. -/
theorem isTemperedCharBound_conj_pullback {G : Type*} [Group G] {discVal : G → ℝ}
    {charVal : G → ℂ} {C : ℝ} (h : G) (hdisc : ∀ g : G, discVal (h * g * h⁻¹) = discVal g)
    (htemp : IsTemperedCharBound discVal charVal C) :
    IsTemperedCharBound discVal (fun g ↦ charVal (h * g * h⁻¹)) C := fun g hg ↦ by
  have hb := htemp (h * g * h⁻¹) (by rwa [hdisc g])
  rwa [hdisc g] at hb

/-- Guarded character quotient $|D_G(u)|^{-1/2} \sum_i c_i u_i$ on regular packets. -/
noncomputable def packetCharValue {n : ℕ} (P : CartanEigenPacket n) : ℂ :=
  if h : 0 < packetDiscNorm P then (invSqrtDisc (packetDiscNorm P) h : ℂ) * packetNumerator P else 0

/-- Every compact-torus `CartanEigenPacket` (`‖u_i‖ = 1`) satisfies the tempered bound. -/
theorem packetCharValue_tempered_bound {n : ℕ} (P : CartanEigenPacket n)
    (hunit : ∀ i : Fin n, ‖(P.eigenUnits i : ℂ)‖ = 1) (hreg : 0 < packetDiscNorm P) :
    Real.sqrt (packetDiscNorm P) * ‖packetCharValue P‖ ≤ ∑ i : Fin n, ‖P.numerWeights i‖ := by
  simp only [packetCharValue, hreg, ↓reduceDIte, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (invSqrtDisc_pos _ hreg).le]
  calc Real.sqrt (packetDiscNorm P) * (invSqrtDisc (packetDiscNorm P) hreg * ‖packetNumerator P‖)
      = ‖packetNumerator P‖ := by rw [← mul_assoc, sqrt_mul_invSqrtDisc, one_mul]
    _ ≤ ∑ i : Fin n, ‖P.numerWeights i * (P.eigenUnits i : ℂ)‖ := norm_sum_le Finset.univ _
    _ = ∑ i : Fin n, ‖P.numerWeights i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, hunit i, mul_one]

/-- Casimir radial eigenfunction $c_+ e^{\nu t} + c_- e^{-\nu t}$ (Knapp 1986, Theorem 10.25). -/
noncomputable def casimirRadialWave (ν cPos cNeg : ℂ) (t : ℝ) : ℂ :=
  cPos * Complex.exp (ν * (t : ℂ)) + cNeg * Complex.exp (-(ν * (t : ℂ)))

private theorem hasDerivAt_casimirRadialWave (ν cPos cNeg : ℂ) (t : ℝ) :
    HasDerivAt (casimirRadialWave ν cPos cNeg)
      (ν * cPos * Complex.exp (ν * (t : ℂ)) - ν * cNeg * Complex.exp (-(ν * (t : ℂ)))) t := by
  have hlin₁ : HasDerivAt (fun x : ℝ ↦ ν * (x : ℂ)) ν t := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ν
  have hexp₁ := (Complex.hasDerivAt_exp (ν * (t : ℂ))).comp t hlin₁ |>.const_mul cPos
  have hexp₂ := (Complex.hasDerivAt_exp (-(ν * (t : ℂ)))).comp t hlin₁.neg |>.const_mul cNeg
  exact (hexp₁.add hexp₂).congr_deriv (by ring)

/-- `casimirRadialWave ν cPos cNeg` satisfies the Casimir radial ODE $u''(t) = \nu^2 u(t)$. -/
theorem deriv_deriv_casimirRadialWave (ν cPos cNeg : ℂ) (t : ℝ) :
    deriv (deriv (casimirRadialWave ν cPos cNeg)) t =
      ν ^ 2 * casimirRadialWave ν cPos cNeg t := by
  have hd₁_eq : deriv (casimirRadialWave ν cPos cNeg) =
      casimirRadialWave ν (ν * cPos) (-(ν * cNeg)) := funext fun s ↦ by
    rw [(hasDerivAt_casimirRadialWave ν cPos cNeg s).deriv, casimirRadialWave]
    ring
  rw [hd₁_eq, (hasDerivAt_casimirRadialWave ν (ν * cPos) (-(ν * cNeg)) t).deriv, casimirRadialWave]
  ring

/-- Uniform boundedness of `casimirRadialWave` for imaginary spectral parameters $\nu = i \mu$. -/
theorem norm_casimirRadialWave_imag_le (μ : ℝ) (cPos cNeg : ℂ) (t : ℝ) :
    ‖casimirRadialWave (Complex.I * (μ : ℂ)) cPos cNeg t‖ ≤ ‖cPos‖ + ‖cNeg‖ := by
  rw [casimirRadialWave]
  have he₁ : Complex.I * (μ : ℂ) * (t : ℂ) = ((μ * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have he₂ : -(Complex.I * (μ : ℂ) * (t : ℂ)) = ((-(μ * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h₁ : ‖Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))‖ = 1 :=
    he₁ ▸ Complex.norm_exp_ofReal_mul_I (μ * t)
  have h₂ : ‖Complex.exp (-(Complex.I * (μ : ℂ) * (t : ℂ)))‖ = 1 :=
    he₂ ▸ Complex.norm_exp_ofReal_mul_I (-(μ * t))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, h₁, h₂, mul_one, mul_one]

/-- Split hyperbolic Weyl discriminant magnitude $(e^t - e^{-t})^2$ along $U(1, 1)$. -/
noncomputable def hyperbolicDiscVal (t : ℝ) : ℝ := (Real.exp t - Real.exp (-t)) ^ 2

/-- `hyperbolicDiscVal t` is strictly positive if and only if $t \ne 0$. -/
theorem hyperbolicDiscVal_pos_iff (t : ℝ) : 0 < hyperbolicDiscVal t ↔ t ≠ 0 := by
  rw [hyperbolicDiscVal, sq_pos_iff, sub_ne_zero]
  refine ⟨fun h ht ↦ h (by rw [ht, neg_zero]), fun ht h ↦ ?_⟩
  have hlin := Real.exp_injective h
  exact ht (by linarith)

/-- Tempered principal-series character along the split hyperbolic Cartan ray of $U(1, 1)$. -/
noncomputable def temperedPrincipalChar (μ : ℝ) (cPos cNeg : ℂ) (t : ℝ) : ℂ :=
  if ht : 0 < hyperbolicDiscVal t then
    (invSqrtDisc (hyperbolicDiscVal t) ht : ℂ) * casimirRadialWave (Complex.I * (μ : ℂ)) cPos cNeg t
  else 0

/-- `temperedPrincipalChar` satisfies `IsTemperedCharBound` with $\lVert c_+ \rVert +
\lVert c_- \rVert$. -/
theorem isTempered_temperedPrincipalChar (μ : ℝ) (cPos cNeg : ℂ) :
    IsTemperedCharBound hyperbolicDiscVal (temperedPrincipalChar μ cPos cNeg)
      (‖cPos‖ + ‖cNeg‖) := fun t ht ↦ by
  simp only [temperedPrincipalChar, ht, ↓reduceDIte, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (invSqrtDisc_pos _ ht).le, ← mul_assoc, sqrt_mul_invSqrtDisc, one_mul]
  exact norm_casimirRadialWave_imag_le μ cPos cNeg t

/-- Guarded extension of `invSqrtDisc` to $\mathbb{R}$ vanishing on $(-\infty, 0]$. -/
noncomputable def singularWallMajorant (d : ℝ) : ℝ := if hd : 0 < d then invSqrtDisc d hd else 0

/-- On $(0, \infty)$, `singularWallMajorant` coincides with `invSqrtDisc`. -/
@[scoped simp] theorem singularWallMajorant_of_pos {d : ℝ} (hd : 0 < d) :
    singularWallMajorant d = invSqrtDisc d hd := by simp [singularWallMajorant, hd]

/-- Global nonnegativity of `singularWallMajorant` on $\mathbb{R}$. -/
theorem singularWallMajorant_nonneg (d : ℝ) : 0 ≤ singularWallMajorant d := by
  rw [singularWallMajorant]
  split_ifs with hd
  · exact (invSqrtDisc_pos d hd).le
  · exact le_rfl

/-- At every $d > 0$, the derivative of $x \mapsto 2\sqrt{x}$ equals `invSqrtDisc d hd`. -/
theorem hasDerivAt_two_sqrt_invSqrtDisc {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt x) (invSqrtDisc d hd) d := by
  have hsqrt := (Real.hasDerivAt_sqrt (ne_of_gt hd)).const_mul 2
  have hs_ne : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hprod : 2 * (1 / (2 * Real.sqrt d)) * Real.sqrt d = 1 := by field_simp [hs_ne]
  have hval : 2 * (1 / (2 * Real.sqrt d)) = invSqrtDisc d hd := by
    calc 2 * (1 / (2 * Real.sqrt d))
        = (2 * (1 / (2 * Real.sqrt d)) * Real.sqrt d) * invSqrtDisc d hd := by
          rw [mul_assoc, sqrt_mul_invSqrtDisc, mul_one]
      _ = invSqrtDisc d hd := by rw [hprod, one_mul]
  rwa [hval] at hsqrt

/-- Antiderivative $\int_a^b d^{-1/2}\,\mathrm{d}d = 2(\sqrt{b} - \sqrt{a})$ for $0 \le a \le b$. -/
theorem intervalIntegral_invSqrt_sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, singularWallMajorant x = 2 * (Real.sqrt b - Real.sqrt a) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ 2 * Real.sqrt x) (Set.uIcc a b) :=
    (continuous_const.mul Real.continuous_sqrt).continuousOn
  have hderiv_Ioo : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun y : ℝ ↦ 2 * Real.sqrt y) (singularWallMajorant x) x := fun x hx ↦
    (singularWallMajorant_of_pos (lt_of_le_of_lt ha hx.1)).symm ▸
      hasDerivAt_two_sqrt_invSqrtDisc (lt_of_le_of_lt ha hx.1)
  have hderiv_mm : ∀ x ∈ Set.Ioo (min a b) (max a b),
      HasDerivAt (fun y : ℝ ↦ 2 * Real.sqrt y) (singularWallMajorant x) x := by
    rwa [min_eq_left hab, max_eq_right hab]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (Set.uIcc_of_le hab ▸ hcont)
    hderiv_Ioo (intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont hderiv_mm
      fun x _ ↦ singularWallMajorant_nonneg x)]
  ring

/-- Singular-wall bound $\int_a^b d^{-1/2} \, \mathrm{d}d \le 2\sqrt{b}$ for $0 < a \le b$. -/
theorem intervalIntegral_invSqrt_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, singularWallMajorant x ≤ 2 * Real.sqrt b := by
  rw [intervalIntegral_invSqrt_sub a b ha.le hab]
  linarith [Real.sqrt_nonneg a]

/-- Lebesgue `IntegrableOn` of `singularWallMajorant` across the singular wall $(0, b)$. -/
theorem integrableOn_singularWall_Ioo (b : ℝ) :
    IntegrableOn singularWallMajorant (Set.Ioo 0 b) volume := by
  have hderiv : ∀ x ∈ Set.Ioo 0 b,
      HasDerivAt (fun y : ℝ ↦ 2 * Real.sqrt y) (singularWallMajorant x) x := fun x hx ↦
    (singularWallMajorant_of_pos hx.1).symm ▸ hasDerivAt_two_sqrt_invSqrtDisc hx.1
  have hioc : IntegrableOn singularWallMajorant (Set.Ioc 0 b) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg
      (continuous_const.mul Real.continuous_sqrt).continuousOn hderiv
      (fun x _ ↦ singularWallMajorant_nonneg x)
  rwa [integrableOn_Ioc_iff_integrableOn_Ioo] at hioc

/-- Exact Lebesgue integral $\int_{(0, b)} d^{-1/2} \, \mathrm{d}d = 2\sqrt{b}$ across $d = 0$. -/
theorem setIntegral_singularWall_Ioo (b : ℝ) (hb : 0 ≤ b) :
    ∫ x in Set.Ioo 0 b, singularWallMajorant x = 2 * Real.sqrt b := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    intervalIntegral_invSqrt_sub 0 b le_rfl hb, Real.sqrt_zero, sub_zero]

/-- Harish-Chandra local $L^1$ integrability across a rank-$1$ singular wall. -/
theorem integrableOn_of_isTemperedCharBound {charVal : ℝ → ℂ} {C b : ℝ} (hb : 0 ≤ b)
    (hmeas : AEStronglyMeasurable charVal (volume.restrict (Set.Ioo 0 b)))
    (htemp : IsTemperedCharBound id charVal C) :
    IntegrableOn charVal (Set.Ioo 0 b) volume ∧
      ‖∫ x in Set.Ioo 0 b, charVal x‖ ≤ 2 * C * Real.sqrt b := by
  have hmaj_iff := (isTemperedCharBound_iff_invSqrt id charVal C).mp htemp
  have hdom_int : Integrable (fun x ↦ C * singularWallMajorant x)
      (volume.restrict (Set.Ioo 0 b)) := (integrableOn_singularWall_Ioo b).const_mul C
  have hae_le : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 b), ‖charVal x‖ ≤ C * singularWallMajorant x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact singularWallMajorant_of_pos hx.1 ▸ hmaj_iff x hx.1
  have hint : IntegrableOn charVal (Set.Ioo 0 b) volume := Integrable.mono' hdom_int hmeas hae_le
  refine ⟨hint, (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint.norm hdom_int
    hae_le).trans ?_)⟩
  rw [integral_const_mul, setIntegral_singularWall_Ioo b hb]
  exact le_of_eq (by ring)

/-! ### 5. Closed ground realizations and sharpness results -/

/-- Ground `CompactBlockPair` at $(p, q) = (2, 2)$ representing $1 \in U(2) \times U(2)$. -/
def unitBlockPair : CompactBlockPair 2 2 := ⟨1, 1⟩

private theorem matTwo_eq_of_entries {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01]
  · fin_cases j
    exacts [h10, h11]

private theorem swapTwo_mul_self :
    Matrix.of ![![(0 : ℂ), 1], ![1, 0]] * Matrix.of ![![(0 : ℂ), 1], ![1, 0]] = 1 :=
  matTwo_eq_of_entries (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])

private theorem phaseTwo_mul_inv (z : ℂ) (hz : z * (-z) = 1) :
    Matrix.of ![![(-1 : ℂ), 0], ![0, z]] * Matrix.of ![![(-1 : ℂ), 0], ![0, -z]] = 1 :=
  matTwo_eq_of_entries (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hz)

/-- Non-identity ground `CompactBlockPair` at $(p, q) = (2, 2)$ combining a coordinate swap with
a fourth-root-of-unity diagonal block. -/
noncomputable def swapPhasePair : CompactBlockPair 2 2 where
  posBlock := ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]],
    by exact swapTwo_mul_self, by exact swapTwo_mul_self⟩
  negBlock := ⟨Matrix.of ![![-1, 0], ![0, Complex.I]], Matrix.of ![![-1, 0], ![0, -Complex.I]],
    by exact phaseTwo_mul_inv Complex.I (by norm_num),
    by simpa only [neg_neg] using phaseTwo_mul_inv (-Complex.I) (by norm_num)⟩

/-- Ground evaluation of `unitBlockPair` verifying membership in $U(2, 2) \cap U(4)$. -/
theorem unitBlockPair_eval :
    unitBlockPair.posBlock = 1 ∧ unitBlockPair.negBlock = 1 ∧
      IsAmbientUnitary 2 2 (compactPairEmbed unitBlockPair) ∧
      IsPseudoUnitary 2 2 (compactPairEmbed unitBlockPair) :=
  have hf := compactPairEmbed_preserves_forms unitBlockPair (isBlockUnitary_one 2)
    (isBlockUnitary_one 2)
  ⟨rfl, rfl, hf.1, hf.2⟩

/-- Ground evaluation of `swapPhasePair` verifying block unitarity and $U(2, 2) \cap U(4)$. -/
theorem swapPhasePair_eval :
    IsBlockUnitary 2 swapPhasePair.posBlock ∧ IsBlockUnitary 2 swapPhasePair.negBlock ∧
      IsAmbientUnitary 2 2 (compactPairEmbed swapPhasePair) ∧
      IsPseudoUnitary 2 2 (compactPairEmbed swapPhasePair) := by
  have hp : IsBlockUnitary 2 swapPhasePair.posBlock := by
    rw [IsBlockUnitary, swapPhasePair]
    exact matTwo_eq_of_entries (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hn : IsBlockUnitary 2 swapPhasePair.negBlock := by
    rw [IsBlockUnitary, swapPhasePair]
    exact matTwo_eq_of_entries (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]) (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  exact ⟨hp, hn, (compactPairEmbed_preserves_forms swapPhasePair hp hn).1,
    (compactPairEmbed_preserves_forms swapPhasePair hp hn).2⟩

/-- Closed regular Cartan packet for $U(1, 1)$ on $\mathrm{Fin}\,2$ with eigenvalues $(1, -1)$. -/
noncomputable def rankTwoPacket : CartanEigenPacket 2 :=
  ⟨![1, Units.mk0 (-1 : ℂ) (by norm_num)], ![3, -1]⟩

/-- Closed regular Cartan packet for $U(2, 1)$ on $\mathrm{Fin}\,3$ with $(1, -1, i)$. -/
noncomputable def rankThreePacket : CartanEigenPacket 3 :=
  ⟨![1, Units.mk0 (-1 : ℂ) (by norm_num), Units.mk0 Complex.I Complex.I_ne_zero],
    ![2, 1, -Complex.I]⟩

/-- Closed regular Cartan packet for $U(2, 2)$ on $\mathrm{Fin}\,4$ with $(1, i, -1, -i)$. -/
noncomputable def rankFourPacket : CartanEigenPacket 4 :=
  ⟨![1, Units.mk0 Complex.I Complex.I_ne_zero, Units.mk0 (-1 : ℂ) (by norm_num),
      Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)], ![1, -Complex.I, -1, Complex.I]⟩

private theorem eval_cartanPacket_of_sq {n : ℕ} (P : CartanEigenPacket n) (r : ℝ) (hr : 0 < r)
    (hdisc : packetDiscriminant P = ((r * r : ℝ) : ℂ)) (w v : ℂ) (hnum : packetNumerator P = w)
    (hv : (r : ℂ) * v = w) :
    IsRegularCartan P.eigenUnits ∧ packetDiscNorm P = r * r ∧ packetCharValue P = v := by
  have hd_pos : 0 < r * r := mul_pos hr hr
  have hdisc_ne : weylDiscriminant P.eigenUnits ≠ 0 := by
    rw [← packetDiscriminant, hdisc]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hd_pos)
  have hdnorm : packetDiscNorm P = r * r := by
    rw [packetDiscNorm, ← packetDiscriminant, hdisc, Complex.norm_real,
      Real.norm_of_nonneg hd_pos.le]
  have hpos : 0 < packetDiscNorm P := hdnorm ▸ hd_pos
  refine ⟨isRegularCartan_of_disc_ne_zero hdisc_ne, hdnorm, ?_⟩
  simp only [packetCharValue, hpos, ↓reduceDIte, hnum]
  have hs : Real.sqrt (packetDiscNorm P) = r := hdnorm ▸ Real.sqrt_mul_self hr.le
  have hm : ((invSqrtDisc (packetDiscNorm P) hpos : ℝ) : ℂ) * (r : ℂ) = 1 := by
    exact_mod_cast hs ▸ invSqrtDisc_mul_sqrt (packetDiscNorm P) hpos
  calc (invSqrtDisc (packetDiscNorm P) hpos : ℂ) * w
      = ((invSqrtDisc (packetDiscNorm P) hpos : ℂ) * (r : ℂ)) * v := by rw [← hv, mul_assoc]
    _ = v := by rw [hm, one_mul]

/-- Ground evaluation of `rankTwoPacket` in rank $2$: $D_G = 4$, $\Phi = 4$, and value $2$. -/
theorem rankTwoPacket_eval :
    IsRegularCartan rankTwoPacket.eigenUnits ∧ packetDiscriminant rankTwoPacket = 4 ∧
      packetNumerator rankTwoPacket = 4 ∧ packetCharValue rankTwoPacket = 2 := by
  have hdisc : packetDiscriminant rankTwoPacket = 4 := by
    rw [packetDiscriminant, weylDiscriminant, rankTwoPacket, Fin.prod_univ_two,
      show (Finset.univ : Finset (Fin 2)).filter (fun j ↦ (0 : Fin 2) < j) = {1} by decide,
      show (Finset.univ : Finset (Fin 2)).filter (fun j ↦ (1 : Fin 2) < j) = ∅ by decide]
    norm_num
  have hnum : packetNumerator rankTwoPacket = 4 := by
    rw [packetNumerator, rankTwoPacket, Fin.sum_univ_two]
    norm_num
  obtain ⟨hreg, _, hval⟩ := eval_cartanPacket_of_sq rankTwoPacket 2 (by norm_num)
    (hdisc.trans (by norm_num)) 4 2 hnum (by norm_num)
  exact ⟨hreg, hdisc, hnum, hval⟩

/-- Ground evaluation of `rankThreePacket` in rank $3$: $D_G = 16$, $\Phi = 2$, and value $1/2$. -/
theorem rankThreePacket_eval :
    IsRegularCartan rankThreePacket.eigenUnits ∧ packetDiscriminant rankThreePacket = 16 ∧
      packetNumerator rankThreePacket = 2 ∧ packetCharValue rankThreePacket = 1 / 2 := by
  have hdisc : packetDiscriminant rankThreePacket = 16 := by
    rw [packetDiscriminant, weylDiscriminant, rankThreePacket, Fin.prod_univ_three,
      show (Finset.univ : Finset (Fin 3)).filter (fun j ↦ (0 : Fin 3) < j) = {1, 2} by decide,
      show (Finset.univ : Finset (Fin 3)).filter (fun j ↦ (1 : Fin 3) < j) = {2} by decide,
      show (Finset.univ : Finset (Fin 3)).filter (fun j ↦ (2 : Fin 3) < j) = ∅ by decide]
    simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_singleton,
      Finset.prod_empty, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Units.val_one, Units.val_inv_eq_inv_val, Units.val_mk0]
    norm_num [Complex.ext_iff, Complex.I_re, Complex.I_im]
  have hnum : packetNumerator rankThreePacket = 2 := by
    rw [packetNumerator, rankThreePacket, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Units.val_one, Units.val_mk0]
    norm_num [Complex.ext_iff]
  obtain ⟨hreg, _, hval⟩ := eval_cartanPacket_of_sq rankThreePacket 4 (by norm_num)
    (hdisc.trans (by norm_num)) 2 (1 / 2) hnum (by norm_num)
  exact ⟨hreg, hdisc, hnum, hval⟩

/-- Ground evaluation of `rankFourPacket` in rank $4$: $D_G = 256$, $\Phi = 4$, and value $1/4$. -/
theorem rankFourPacket_eval :
    IsRegularCartan rankFourPacket.eigenUnits ∧ packetDiscriminant rankFourPacket = 256 ∧
      packetNumerator rankFourPacket = 4 ∧ packetCharValue rankFourPacket = 1 / 4 := by
  have hdisc : packetDiscriminant rankFourPacket = 256 := by
    rw [packetDiscriminant, weylDiscriminant, rankFourPacket, Fin.prod_univ_four,
      show (Finset.univ : Finset (Fin 4)).filter (fun j ↦ (0 : Fin 4) < j) = {1, 2, 3} by decide,
      show (Finset.univ : Finset (Fin 4)).filter (fun j ↦ (1 : Fin 4) < j) = {2, 3} by decide,
      show (Finset.univ : Finset (Fin 4)).filter (fun j ↦ (2 : Fin 4) < j) = {3} by decide,
      show (Finset.univ : Finset (Fin 4)).filter (fun j ↦ (3 : Fin 4) < j) = ∅ by decide,
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3), Finset.prod_singleton, Finset.prod_empty]
    simp only [Fin.isValue, Matrix.cons_val, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_neg, Complex.inv_I, neg_neg]
    norm_num [Complex.ext_iff, Complex.I_re, Complex.I_im]
  have hnum : packetNumerator rankFourPacket = 4 := by
    rw [packetNumerator, rankFourPacket, Fin.sum_univ_four]
    simp only [Fin.isValue, Matrix.cons_val, Units.val_one, Units.val_mk0]
    norm_num [Complex.ext_iff]
  obtain ⟨hreg, _, hval⟩ := eval_cartanPacket_of_sq rankFourPacket 16 (by norm_num)
    (hdisc.trans (by norm_num)) 4 (1 / 4) hnum (by norm_num)
  exact ⟨hreg, hdisc, hnum, hval⟩

/-- Closed evaluation of `packetDiscNorm` and `discNormSq` across ranks $2$, $3$, and $4$. -/
theorem ground_discriminant_norms :
    packetDiscNorm rankTwoPacket = 4 ∧ packetDiscNorm rankThreePacket = 16 ∧
      packetDiscNorm rankFourPacket = 256 ∧ discNormSq rankFourPacket.eigenUnits = 65536 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [packetDiscNorm, ← packetDiscriminant, rankTwoPacket_eval.2.1]
    norm_num
  · rw [packetDiscNorm, ← packetDiscriminant, rankThreePacket_eval.2.1]
    norm_num
  · rw [packetDiscNorm, ← packetDiscriminant, rankFourPacket_eval.2.1]
    norm_num
  · rw [discNormSq, ← packetDiscriminant, rankFourPacket_eval.2.1]
    norm_num

/-- Finite $3$-mode ground `FiniteTracePacket` on $\mathrm{Fin}\,3$. -/
def threeModePacket : FiniteTracePacket (Fin 3) := ⟨![1, 2, 1], ![2, -1, 3]⟩

/-- Infinite $\mathbb{N}$-indexed ground `FiniteTracePacket` with geometric decay $2^{-n}$. -/
noncomputable def geometricNatPacket : FiniteTracePacket ℕ := ⟨fun _ ↦ 1, fun n ↦ (1 / 2 : ℂ) ^ n⟩

/-- Ground evaluation of `threeModePacket` on $\mathrm{Fin}\,3$. -/
theorem threeModePacket_eval :
    threeModePacket.mult 1 = 2 ∧ threeModePacket.kTrace 2 = 3 ∧
      packetTraceEval threeModePacket = 3 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [packetTraceEval_fintype, threeModePacket, Fin.sum_univ_three]
  norm_num

/-- Ground evaluation of `geometricNatPacket`, proving summability and exact value $2$. -/
theorem geometricNatPacket_eval :
    geometricNatPacket.mult 0 = 1 ∧
      Summable (fun n : ℕ ↦ (geometricNatPacket.mult n : ℂ) * geometricNatPacket.kTrace n) ∧
      packetTraceEval geometricNatPacket = 2 := by
  have hnorm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hfun : (fun n : ℕ ↦ (geometricNatPacket.mult n : ℂ) * geometricNatPacket.kTrace n) =
      fun n : ℕ ↦ (1 / 2 : ℂ) ^ n := funext fun n ↦ by simp [geometricNatPacket]
  refine ⟨rfl, hfun ▸ summable_geometric_of_norm_lt_one hnorm, ?_⟩
  rw [packetTraceEval, admissibleTrace, hfun, tsum_geometric_of_norm_lt_one hnorm]
  norm_num

/-- Ground singular Cartan packet on $\mathrm{Fin}\,2$ with colliding eigenvalues $(1, 1)$. -/
def singularTwoPacket : CartanEigenPacket 2 := ⟨![1, 1], ![1, 1]⟩

/-- Ground evaluation of `singularTwoPacket` at a singular root-wall collision. -/
theorem singularTwoPacket_eval :
    packetDiscriminant singularTwoPacket = 0 ∧ discNormSq singularTwoPacket.eigenUnits = 0 ∧
      packetNumerator singularTwoPacket = 2 := by
  have hdisc : packetDiscriminant singularTwoPacket = 0 :=
    weylDiscriminant_eq_zero_of_collision (by decide : (0 : Fin 2) ≠ 1) rfl
  have hsq : discNormSq singularTwoPacket.eigenUnits = 0 := by
    rw [discNormSq, ← packetDiscriminant, hdisc, map_zero]
  refine ⟨hdisc, hsq, ?_⟩
  rw [packetNumerator, singularTwoPacket, Fin.sum_univ_two]
  norm_num

/-- Sharpness at a singular collision: `singularTwoPacket` is non-regular and $\lVert c \rVert
d^{-1/2}$ is unbounded as $d \to 0^+$. -/
theorem sharpness_singular_collision {c : ℂ} (hc : c ≠ 0) (B : ℝ) :
    ¬ IsRegularCartan singularTwoPacket.eigenUnits ∧
      ∃ d : ℝ, ∃ hd : 0 < d, d < 1 ∧ B < ‖c‖ * invSqrtDisc d hd := by
  have hnot_reg : ¬ IsRegularCartan singularTwoPacket.eigenUnits := fun hreg ↦ by
    have hcol : singularTwoPacket.eigenUnits 0 = singularTwoPacket.eigenUnits 1 := rfl
    exact absurd (hreg hcol) (by decide)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let uc : ℝˣ := Units.mk0 ‖c‖ (ne_of_gt hc_pos)
  obtain ⟨d, hd, hd1, hgt⟩ := invSqrtDisc_unbounded_near_zero (((uc⁻¹ : ℝˣ) : ℝ) * B)
  refine ⟨hnot_reg, d, hd, hd1, ?_⟩
  have hmul := mul_lt_mul_of_pos_left hgt hc_pos
  have hunit : ‖c‖ * ((uc⁻¹ : ℝˣ) : ℝ) = 1 := Units.mul_inv uc
  have hcancel : ‖c‖ * (((uc⁻¹ : ℝˣ) : ℝ) * B) = B := by rw [← mul_assoc, hunit, one_mul]
  rwa [hcancel] at hmul

/-- Concrete split hyperbolic Cartan tuple $(e^t, e^{-t}) \in (\mathbb{C}^\times)^2$ for
$U(1, 1)$. -/
noncomputable def splitHyperbolicUnits (t : ℝ) : Fin 2 → ℂˣ :=
  ![Units.mk0 (Complex.exp t) (Complex.exp_ne_zero _),
    Units.mk0 (Complex.exp (-t)) (Complex.exp_ne_zero _)]

/-- Identification of `‖weylDiscriminant (splitHyperbolicUnits t)‖` with `hyperbolicDiscVal t`. -/
theorem norm_weylDisc_splitHyperbolic (t : ℝ) :
    ‖weylDiscriminant (splitHyperbolicUnits t)‖ = hyperbolicDiscVal t := by
  rw [weylDiscriminant, splitHyperbolicUnits, Fin.prod_univ_two,
    show (Finset.univ : Finset (Fin 2)).filter (fun j ↦ (0 : Fin 2) < j) = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).filter (fun j ↦ (1 : Fin 2) < j) = ∅ by decide,
    Finset.prod_singleton, Finset.prod_empty, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [← Complex.exp_neg, ← Complex.exp_neg, neg_neg]
  have heq : (Complex.exp (t : ℂ) - Complex.exp (-(t : ℂ))) *
        (Complex.exp (-(t : ℂ)) - Complex.exp (t : ℂ)) =
      ((-(Real.exp t - Real.exp (-t)) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [heq, Complex.norm_real, norm_neg, Real.norm_of_nonneg (sq_nonneg _), hyperbolicDiscVal]

/-- Sharpness of temperedness: for the unit character $\Theta_{\mathbf{1}} \equiv 1$, the weighted
value $\sqrt{D_G(a_t)} \cdot |\Theta_{\mathbf{1}}(a_t)| = e^t - e^{-t}$ grows unboundedly. -/
theorem sharpness_unit_char_unbounded (B : ℝ) :
    ∃ t : ℝ, 0 < t ∧ B < Real.sqrt (hyperbolicDiscVal t) * ‖(1 : ℂ)‖ := by
  let t : ℝ := max B 0 + 2
  have ht_pos : 0 < t := by linarith [le_max_right B 0]
  refine ⟨t, ht_pos, ?_⟩
  have hexp_gt : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hexp_neg_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [hyperbolicDiscVal, Real.sqrt_sq (by linarith), norm_one, mul_one]
  linarith [le_max_left B 0]

/-- The unit character $\Theta_{\mathbf{1}} \equiv 1$ violates `IsTemperedCharBound` for all $C$. -/
theorem sharpness_unit_char_not_tempered (C : ℝ) :
    ¬ IsTemperedCharBound hyperbolicDiscVal (fun _ ↦ (1 : ℂ)) C := fun htemp ↦ by
  obtain ⟨t, ht_pos, hgt⟩ := sharpness_unit_char_unbounded C
  exact not_le_of_gt hgt (htemp t ((hyperbolicDiscVal_pos_iff t).mpr (ne_of_gt ht_pos)))

/-- Sharpness of admissibility: constant multiplicity $1$ with constant trace $c \ne 0$ diverges. -/
theorem sharpness_const_mult_not_summable {c : ℂ} (hc : c ≠ 0) :
    ¬ Summable (fun _ : ℕ ↦ ((1 : ℕ) : ℂ) * c) ∧ ¬ Summable (fun _ : ℕ ↦ (1 : ℂ)) := by
  have hnot_c : ¬ Summable (fun _ : ℕ ↦ ((1 : ℕ) : ℂ) * c) := fun hsum ↦ by
    have htend := hsum.tendsto_atTop_zero
    simp only [Nat.cast_one, one_mul] at htend
    exact hc (tendsto_nhds_unique (tendsto_const_nhds (x := c)) htend)
  refine ⟨hnot_c, fun hsum ↦ one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℂ))) hsum.tendsto_atTop_zero)⟩

/-- Sharpness of characteristic $\ne 2$: over $\mathbb{Z}/2\mathbb{Z}$, $I_{p,q}$ equals $1$. -/
theorem sharpness_zmod_two_signature (p q : ℕ) :
    signatureMatrix p q (ZMod 2) = 1 ∧ signatureGL p q (ZMod 2) = 1 := by
  have hneg : (-1 : ZMod 2) = 1 := by decide
  have hneg_mat : (-1 : Matrix (Fin q) (Fin q) (ZMod 2)) = 1 := by
    rw [← neg_one_smul (ZMod 2) (1 : Matrix (Fin q) (Fin q) (ZMod 2)), hneg, one_smul]
  have hmat : signatureMatrix p q (ZMod 2) = 1 := by
    rw [signatureMatrix, hneg_mat, Matrix.fromBlocks_one]
  exact ⟨hmat, Units.ext hmat⟩

/-- Converse block separation: when $q > 0$ and $(2 : R) \ne 0$, `signatureMatrix p q R ≠ 1`. -/
theorem signatureMatrix_ne_one_of_two_ne_zero {p q : ℕ} {R : Type*} [CommRing R]
    (hq : 0 < q) (h2 : (2 : R) ≠ 0) : signatureMatrix p q R ≠ 1 := by
  intro heq
  have hentry := congrFun (congrFun heq (Sum.inr ⟨0, hq⟩)) (Sum.inr ⟨0, hq⟩)
  simp only [signatureMatrix_inr_inr, Matrix.neg_apply, Matrix.one_apply_eq] at hentry
  exact h2 (by linear_combination -hentry)

end RepresentationTheory.RealReductive.CharacterLocalL1
