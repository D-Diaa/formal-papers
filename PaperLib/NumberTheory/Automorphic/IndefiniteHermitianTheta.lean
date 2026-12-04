module
public import PaperLib.NumberTheory.ModularForms.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Kudla-Millson Indefinite Hermitian Theta Kernels, Majorants, and Weil Operators
Archimedean foundations for theta series attached to an indefinite Hermitian space of arbitrary
signature `(p, q)` (`p + q >= 2`) and tuple rank `m >= 1`, following S. S. Kudla and
J. J. Millson (1986), *The theta correspondence and harmonic forms I*, Math. Ann. 274, 353-378,
and S. S. Kudla (1997), *Central derivatives of Eisenstein series and height pairings*,
Ann. of Math. (2) 146, 545-646.
## Main declarations
* `signatureMatrix`, `hermitianInner`, `gramMatrix`: canonical signature-`(p, q)` Hermitian form,
  sesquilinear pairing, `m x m` Gram matrix, `U(p, q)`-invariance, and congruence covariance.
* `graphLift`, `IsContractionDomain`, `cosetMajorant`, `planeMajorant`: contraction coordinates
  for negative-definite `q`-planes, coset and projector majorants, quadratic domination, and
  `U(p, q)`-equivariance.
* `IsHermitianUpperHalf`, `siegelKudlaGaussian`, `maximalCompactSubgroup`, `maximalCompactEquiv`,
  `kudlaMillsonDetSchwartz`, `kudlaMillsonThomSchwartz`, `kudlaMillsonTraceSchwartz`:
  Siegel-Kudla Gaussian and Kudla-Millson Schwartz forms, `U(p) x U(q)` isomorphism, and decay.
* `weilTranslate`, `weilLevi`, `weilUnitary`: archimedean Weil operators on the Siegel parabolic
  of `U(m, m)(R) x U(p, q)(R)`, semidirect conjugation, and Howe dual-pair commutation.
* `isotropicRayVec`, `isotropicTuple`, `SiegelMajorantSpace`, `picardSiegelMajorantSpace`,
  `splitSiegelMajorantSpace`: isotropic-ray sharpness and general-rank ground configurations.
-/
@[expose] public section
open Matrix
open scoped ComplexOrder
namespace NumberTheory.Automorphic.IndefiniteHermitianTheta

private def colVec {α : Type*} (x : α → ℂ) : Matrix α (Fin 1) ℂ := Matrix.of fun i _ ↦ x i
private lemma colVec_quad {α : Type*} [Fintype α] (M : Matrix α α ℂ) (x y : α → ℂ) :
    ((colVec x)ᴴ * M * colVec y) 0 0 = star x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_apply, colVec, Matrix.of_apply, Pi.star_apply, mulVec, dotProduct,
    Matrix.mul_apply]
  rfl
private lemma colVec_mulVec {α β : Type*} [Fintype β] (A : Matrix α β ℂ) (x : β → ℂ) :
    colVec (A *ᵥ x) = A * colVec x := by
  ext i j
  fin_cases j
  simp only [colVec, Matrix.of_apply, mulVec, dotProduct, Matrix.mul_apply]
private lemma sub_mul_inv_val {α : Type*} [Fintype α] [DecidableEq α] {S : Subgroup (GL α ℂ)}
    (g h : S) : ((g * h)⁻¹).1.val = (h⁻¹).1.val * (g⁻¹).1.val :=
  congrArg (fun x : S ↦ x.1.val) (DivisionMonoid.mul_inv_rev g h)

/-! ### 1. Indefinite Signature-`(p, q)` Hermitian Space and Unitary Group `U(p, q)` -/

/-- Canonical diagonal signature-`(p, q)` Hermitian matrix `diag(+I_p, -I_q)` over `ℂ`. -/
def signatureMatrix (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ)
/-- Definitional unfolding of `signatureMatrix`. -/
theorem signatureMatrix_def (p q : ℕ) : signatureMatrix p q =
    Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ) := rfl
/-- Top-left positive block entry of `signatureMatrix p q`. -/
@[scoped simp] theorem signatureMatrix_inl_inl (p q : ℕ) (a₁ a₂ : Fin p) :
    signatureMatrix p q (Sum.inl a₁) (Sum.inl a₂) = (1 : Matrix (Fin p) (Fin p) ℂ) a₁ a₂ := rfl
/-- Top-right off-diagonal block entry of `signatureMatrix p q`. -/
@[scoped simp] theorem signatureMatrix_inl_inr (p q : ℕ) (a : Fin p) (b : Fin q) :
    signatureMatrix p q (Sum.inl a) (Sum.inr b) = 0 := rfl
/-- Bottom-left off-diagonal block entry of `signatureMatrix p q`. -/
@[scoped simp] theorem signatureMatrix_inr_inl (p q : ℕ) (b : Fin q) (a : Fin p) :
    signatureMatrix p q (Sum.inr b) (Sum.inl a) = 0 := rfl
/-- Bottom-right negative block entry of `signatureMatrix p q`. -/
@[scoped simp] theorem signatureMatrix_inr_inr (p q : ℕ) (b₁ b₂ : Fin q) :
    signatureMatrix p q (Sum.inr b₁) (Sum.inr b₂) = -((1 : Matrix (Fin q) (Fin q) ℂ) b₁ b₂) := rfl
/-- Conjugate-transpose symmetry `(signatureMatrix p q)ᴴ = signatureMatrix p q`. -/
@[scoped simp] theorem conjTranspose_signatureMatrix (p q : ℕ) :
    (signatureMatrix p q)ᴴ = signatureMatrix p q := by
  rw [signatureMatrix_def, fromBlocks_conjTranspose]
  simp only [conjTranspose_one, conjTranspose_zero, conjTranspose_neg]
/-- `signatureMatrix p q` is Hermitian. -/
theorem isHermitian_signatureMatrix (p q : ℕ) : (signatureMatrix p q).IsHermitian :=
  conjTranspose_signatureMatrix p q
/-- `signatureMatrix p q` is an involution (`H_{p,q}^2 = I_{p+q}`). -/
@[scoped simp] theorem signatureMatrix_mul_self (p q : ℕ) :
    signatureMatrix p q * signatureMatrix p q = 1 := by
  rw [signatureMatrix_def, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, neg_zero, neg_neg, add_zero, zero_add]
  exact fromBlocks_one
/-- `signatureMatrix p q` realized as an involutive element of `GL (Fin p ⊕ Fin q) ℂ`. -/
def signatureGL (p q : ℕ) : GL (Fin p ⊕ Fin q) ℂ :=
  ⟨signatureMatrix p q, signatureMatrix p q, signatureMatrix_mul_self p q,
    signatureMatrix_mul_self p q⟩
/-- Coercion of `signatureGL p q` back to `Matrix`. -/
@[scoped simp] theorem coe_signatureGL (p q : ℕ) :
    ((signatureGL p q : GL (Fin p ⊕ Fin q) ℂ) :
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = signatureMatrix p q := rfl
/-- `signatureMatrix p q` is invertible as a square matrix over `ℂ`. -/
theorem isUnit_signatureMatrix (p q : ℕ) : IsUnit (signatureMatrix p q) := (signatureGL p q).isUnit
/-- Determinant of `signatureMatrix p q` equals `(-1)^q`. -/
@[scoped simp] theorem det_signatureMatrix (p q : ℕ) :
    (signatureMatrix p q).det = (-1 : ℂ) ^ q := by
  rw [signatureMatrix_def, det_fromBlocks_zero₂₁]
  simp only [det_one, one_mul, det_neg, Fintype.card_fin, mul_one]
/-- Trace of `signatureMatrix p q` equals `p - q`. -/
@[scoped simp] theorem trace_signatureMatrix (p q : ℕ) :
    (signatureMatrix p q).trace = (p : ℂ) - (q : ℂ) := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag_apply, signatureMatrix_inl_inl, signatureMatrix_inr_inr, Matrix.one_apply,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    mul_neg, sub_eq_add_neg]
/-- Faithful scalar multiplication on `signatureMatrix p q` whenever `Fin p ⊕ Fin q` is nonempty. -/
scoped instance instHasFaithfulSMulFormSignatureMatrix (p q : ℕ) [Nonempty (Fin p ⊕ Fin q)] :
    UnitarySimilitude.HasFaithfulSMulForm (signatureMatrix p q) :=
  UnitarySimilitude.HasFaithfulSMulForm.of_isUnit (isUnit_signatureMatrix p q)
/-- Row-unitarity `g * J * gᴴ = J` implies column-unitarity `gᴴ * J * g = J` when `J * J = 1`. -/
theorem conjTranspose_mul_eq_of_mul_self_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [StarRing R] {J : Matrix n n R} (hJ : J * J = 1) (g : GL n R)
    (hg : g.val * J * g.valᴴ = J) : g.valᴴ * J * g.val = J := by
  have h1 : J * g.valᴴ * J = (g⁻¹ : GL n R).val := by
    calc J * g.valᴴ * J = ((g⁻¹ : GL n R).val * g.val) * J * g.valᴴ * J := by
            rw [Units.inv_mul, Matrix.one_mul]
      _ = (g⁻¹ : GL n R).val * (g.val * J * g.valᴴ) * J := by simp only [Matrix.mul_assoc]
      _ = (g⁻¹ : GL n R).val * (J * J) := by rw [hg, Matrix.mul_assoc]
      _ = (g⁻¹ : GL n R).val := by rw [hJ, Matrix.mul_one]
  calc g.valᴴ * J * g.val = J * (J * g.valᴴ * J) * g.val := by
          simp only [← Matrix.mul_assoc, hJ, Matrix.one_mul]
    _ = J * ((g⁻¹ : GL n R).val * g.val) := by rw [h1, Matrix.mul_assoc]
    _ = J := by rw [Units.inv_mul, Matrix.mul_one]
/-- Column-unitarity `gᴴ * H_{p,q} * g = H_{p,q}` characterizes membership in `U(p, q)`. -/
theorem mem_U_signatureMatrix_iff {p q : ℕ} {g : GL (Fin p ⊕ Fin q) ℂ} :
    g ∈ UnitarySimilitude.U (signatureMatrix p q) ↔
      g.valᴴ * signatureMatrix p q * g.val = signatureMatrix p q := by
  rw [UnitarySimilitude.mem_U_iff]
  refine ⟨conjTranspose_mul_eq_of_mul_self_eq_one (signatureMatrix_mul_self p q) g, fun hg ↦ ?_⟩
  have hinv : (g⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val =
      signatureMatrix p q * g.valᴴ * signatureMatrix p q := by
    calc (g⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val
        = signatureMatrix p q * (signatureMatrix p q * (g⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val) := by
            rw [← Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.one_mul]
      _ = signatureMatrix p q *
            ((g.valᴴ * signatureMatrix p q * g.val) * (g⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val) := by
            rw [hg]
      _ = signatureMatrix p q * g.valᴴ * signatureMatrix p q := by
            simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  calc g.val * signatureMatrix p q * g.valᴴ
      = (g.val * (signatureMatrix p q * g.valᴴ * signatureMatrix p q)) * signatureMatrix p q := by
          simp only [Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.mul_one]
    _ = (g.val * (g⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val) * signatureMatrix p q := by rw [← hinv]
    _ = signatureMatrix p q := by rw [Units.mul_inv, Matrix.one_mul]
/-- Every element of `U(p, q)` preserves `signatureMatrix p q` on columns. -/
@[scoped simp] theorem conjTranspose_mul_signatureMatrix_mul {p q : ℕ}
    (h : UnitarySimilitude.U (signatureMatrix p q)) :
    h.1.valᴴ * signatureMatrix p q * h.1.val = signatureMatrix p q :=
  mem_U_signatureMatrix_iff.mp h.2
/-- Indefinite signature-`(p, q)` Hermitian pairing `(x, y)_{p,q} = xᴴ H_{p,q} y` on `ℂ^{p+q}`. -/
def hermitianInner (p q : ℕ) (x y : Fin p ⊕ Fin q → ℂ) : ℂ :=
  star x ⬝ᵥ (signatureMatrix p q *ᵥ y)
/-- Explicit splitting of `hermitianInner` into positive `Fin p` and negative `Fin q` sums. -/
theorem hermitianInner_eq_pos_sub_neg (p q : ℕ) (x y : Fin p ⊕ Fin q → ℂ) :
    hermitianInner p q x y = (∑ a : Fin p, star (x (Sum.inl a)) * y (Sum.inl a)) -
      (∑ b : Fin q, star (x (Sum.inr b)) * y (Sum.inr b)) := by
  unfold hermitianInner
  rw [dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [signatureMatrix_inl_inl, signatureMatrix_inl_inr, zero_mul, Finset.sum_const_zero,
      add_zero, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Pi.star_apply]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [signatureMatrix_inr_inl, signatureMatrix_inr_inr, zero_mul, Finset.sum_const_zero,
      zero_add, Matrix.one_apply, neg_mul, ite_mul, one_mul, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply, mul_neg]
/-- Conjugate symmetry `(y, x)_{p,q} = conj (x, y)_{p,q}`. -/
theorem hermitianInner_conj_symm (p q : ℕ) (x y : Fin p ⊕ Fin q → ℂ) :
    hermitianInner p q y x = star (hermitianInner p q x y) := by
  rw [hermitianInner_eq_pos_sub_neg, hermitianInner_eq_pos_sub_neg, star_sub, star_sum, star_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [star_mul', star_star, mul_comm]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [star_mul', star_star, mul_comm]
/-- Self-pairings `(x, x)_{p,q}` have vanishing imaginary part. -/
@[scoped simp] theorem im_hermitianInner_self (p q : ℕ) (x : Fin p ⊕ Fin q → ℂ) :
    (hermitianInner p q x x).im = 0 := by
  have him := congrArg Complex.im (hermitianInner_conj_symm p q x x)
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith
/-- Real part of `(x, x)_{p,q}` as difference of Euclidean `normSq` sums. -/
theorem re_hermitianInner_self (p q : ℕ) (x : Fin p ⊕ Fin q → ℂ) :
    (hermitianInner p q x x).re = (∑ a : Fin p, Complex.normSq (x (Sum.inl a))) -
      (∑ b : Fin q, Complex.normSq (x (Sum.inr b))) := by
  rw [hermitianInner_eq_pos_sub_neg, Complex.sub_re, Complex.re_sum, Complex.re_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
/-- Signature-`(p, q)` Hermitian Gram matrix `(X, X)_{p,q} = Xᴴ H_{p,q} X` of `X`. -/
def gramMatrix (p q : ℕ) {m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Xᴴ * signatureMatrix p q * X
/-- Entrywise formula relating `gramMatrix` to `hermitianInner` on columns of `X`. -/
theorem gramMatrix_apply (p q : ℕ) {m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) (i j : Fin m) :
    gramMatrix p q X i j = hermitianInner p q (fun k ↦ X k i) (fun k ↦ X k j) := by
  unfold gramMatrix hermitianInner
  rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conjTranspose_apply, Pi.star_apply, mulVec, dotProduct]
  rfl
/-- Gram matrix of the zero tuple vanishes. -/
@[scoped simp] theorem gramMatrix_zero (p q m : ℕ) :
    gramMatrix p q (0 : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) = 0 := by
  unfold gramMatrix
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero]
/-- Conjugate-transpose symmetry `(gramMatrix p q X)ᴴ = gramMatrix p q X`. -/
@[scoped simp] theorem conjTranspose_gramMatrix (p q : ℕ) {m : ℕ}
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : (gramMatrix p q X)ᴴ = gramMatrix p q X := by
  unfold gramMatrix
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_signatureMatrix, Matrix.mul_assoc]
/-- `gramMatrix p q X` is Hermitian. -/
theorem isHermitian_gramMatrix (p q : ℕ) {m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    (gramMatrix p q X).IsHermitian := conjTranspose_gramMatrix p q X
/-- Right congruence covariance `gramMatrix p q (X * A) = Aᴴ * gramMatrix p q X * A`. -/
theorem gramMatrix_mul_right (p q : ℕ) {m r : ℕ}
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) (A : Matrix (Fin m) (Fin r) ℂ) :
    gramMatrix p q (X * A) = Aᴴ * gramMatrix p q X * A := by
  unfold gramMatrix
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
/-- Left `U(p, q)`-invariance `gramMatrix p q (h.1.val * X) = gramMatrix p q X`. -/
@[scoped simp] theorem gramMatrix_unitary_mul (p q : ℕ) {m : ℕ}
    (h : UnitarySimilitude.U (signatureMatrix p q)) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    gramMatrix p q (h.1.val * X) = gramMatrix p q X := by
  unfold gramMatrix
  rw [conjTranspose_mul]
  calc Xᴴ * h.1.valᴴ * signatureMatrix p q * (h.1.val * X)
      = Xᴴ * (h.1.valᴴ * signatureMatrix p q * h.1.val) * X := by simp only [Matrix.mul_assoc]
    _ = Xᴴ * signatureMatrix p q * X := by rw [conjTranspose_mul_signatureMatrix_mul h]
/-- `U(p, q)`-invariance of `hermitianInner`. -/
@[scoped simp] theorem hermitianInner_unitary (p q : ℕ)
    (h : UnitarySimilitude.U (signatureMatrix p q)) (x y : Fin p ⊕ Fin q → ℂ) :
    hermitianInner p q (h.1.val *ᵥ x) (h.1.val *ᵥ y) = hermitianInner p q x y := by
  unfold hermitianInner
  rw [← colVec_quad, ← colVec_quad, colVec_mulVec, colVec_mulVec, conjTranspose_mul]
  have hmat : (colVec x)ᴴ * h.1.valᴴ * signatureMatrix p q * (h.1.val * colVec y) =
      (colVec x)ᴴ * signatureMatrix p q * colVec y := by
    calc (colVec x)ᴴ * h.1.valᴴ * signatureMatrix p q * (h.1.val * colVec y)
        = (colVec x)ᴴ * (h.1.valᴴ * signatureMatrix p q * h.1.val) * colVec y := by
            simp only [Matrix.mul_assoc]
      _ = (colVec x)ᴴ * signatureMatrix p q * colVec y := by
            rw [conjTranspose_mul_signatureMatrix_mul h]
  rw [hmat]

/-! ### 2. Symmetric Domain of Negative-Definite `q`-Planes and Majorant Metrics -/

/-- Graph embedding `W ↦ col(W, I_q) ∈ M_{(p+q) × q}(ℂ)` parametrizing negative `q`-planes. -/
def graphLift {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ) : Matrix (Fin p ⊕ Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ Sum.casesOn i (fun a ↦ W a j) (fun b ↦ (1 : Matrix (Fin q) (Fin q) ℂ) b j)
/-- Top `Fin p` rows of `graphLift W` recover `W`. -/
@[scoped simp] theorem graphLift_inl {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ) (a : Fin p)
    (j : Fin q) : graphLift W (Sum.inl a) j = W a j := rfl
/-- Bottom `Fin q` rows of `graphLift W` form the identity matrix `I_q`. -/
@[scoped simp] theorem graphLift_inr {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ) (b j : Fin q) :
    graphLift W (Sum.inr b) j = (1 : Matrix (Fin q) (Fin q) ℂ) b j := rfl
/-- Bottom coordinates of `graphLift W *ᵥ v` equal `v`, so `graphLift W` is always injective. -/
@[scoped simp] theorem graphLift_mulVec_inr {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ)
    (v : Fin q → ℂ) (b : Fin q) : (graphLift W *ᵥ v) (Sum.inr b) = v b := by
  rw [mulVec, dotProduct]
  simp only [graphLift_inr, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
/-- Induced signature-`(p, q)` Gram matrix on the graph `q`-plane `Z_W` equals `Wᴴ * W - I_q`. -/
@[scoped simp] theorem gramMatrix_graphLift {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ) :
    gramMatrix p q (graphLift W) = Wᴴ * W - 1 := by
  ext i j
  rw [gramMatrix_apply, hermitianInner_eq_pos_sub_neg, Matrix.sub_apply, Matrix.mul_apply]
  simp only [graphLift_inl, graphLift_inr, conjTranspose_apply, Matrix.one_apply]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, star_one]
    · have hji : ¬(j = i) := fun h ↦ hij h.symm
      simp only [hij, hji, ↓reduceIte, star_zero]
  · intro b _ hbj
    simp only [hbj, ↓reduceIte, mul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj
/-- Bounded symmetric domain predicate `I_q - Wᴴ W > 0` for negative-definite `q`-planes `Z_W`. -/
def IsContractionDomain {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ) : Prop := (1 - Wᴴ * W).PosDef
/-- The origin `W = 0` lies in `IsContractionDomain` for all `(p, q)`. -/
theorem isContractionDomain_origin (p q : ℕ) :
    IsContractionDomain (0 : Matrix (Fin p) (Fin q) ℂ) := by
  unfold IsContractionDomain
  simp only [conjTranspose_zero, Matrix.zero_mul, sub_zero]
  exact Matrix.PosDef.one
private lemma posDef_ofReal_smul_one {m : ℕ} {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_one]
  · obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, one_mulVec, dotProduct]
    have hsum : (∑ i : Fin m, (star x) i * x i) =
        ((∑ i : Fin m, Complex.normSq (x i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hsum, ← Complex.ofReal_mul, Complex.lt_def]
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
    exact mul_pos hc (Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩)
/-- Non-zero Picard contraction matrix `col(1/2, 1/2) ∈ M_{2 × 1}(ℂ)` in signature `(2, 1)`. -/
noncomputable def picardHalfContraction : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℂ)
/-- Concrete non-zero contraction matrix in Picard signature `(2, 1)`. -/
theorem isContractionDomain_picardHalf : IsContractionDomain picardHalfContraction := by
  unfold IsContractionDomain picardHalfContraction
  have hmat : (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 / 2 : ℂ))ᴴ *
        (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 / 2 : ℂ)) =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    norm_num [Complex.ext_iff]
  exact hmat ▸ posDef_ofReal_smul_one (by norm_num)
/-- Concrete non-zero rank-`(2, 2)` contraction matrix `(1/2) I_2 ∈ M_{2 × 2}(ℂ)`. -/
theorem isContractionDomain_splitHalf :
    IsContractionDomain ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  unfold IsContractionDomain
  have hmat : (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp only [conjTranspose_smul, conjTranspose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      norm_num [Complex.ext_iff]
    · simp only [hij, ↓reduceIte, mul_zero, sub_zero]
  exact hmat ▸ posDef_ofReal_smul_one (by norm_num)
/-- `W` lies in `IsContractionDomain` iff `hermitianInner p q` is negative on `Z_W \ {0}`. -/
theorem isContractionDomain_iff_neg_on_graphLift {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ) :
    IsContractionDomain W ↔ ∀ v : Fin q → ℂ, v ≠ 0 →
      (hermitianInner p q (graphLift W *ᵥ v) (graphLift W *ᵥ v)).re < 0 := by
  unfold IsContractionDomain
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hH : (1 - Wᴴ * W).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hquad : ∀ v : Fin q → ℂ, star v ⬝ᵥ ((1 - Wᴴ * W) *ᵥ v) =
      -hermitianInner p q (graphLift W *ᵥ v) (graphLift W *ᵥ v) := by
    intro v
    have hgm : star v ⬝ᵥ (gramMatrix p q (graphLift W) *ᵥ v) =
        hermitianInner p q (graphLift W *ᵥ v) (graphLift W *ᵥ v) := by
      unfold hermitianInner gramMatrix
      rw [← colVec_quad, ← colVec_quad, colVec_mulVec, conjTranspose_mul]
      have hassoc : (colVec v)ᴴ * ((graphLift W)ᴴ * signatureMatrix p q * graphLift W) * colVec v =
          (colVec v)ᴴ * (graphLift W)ᴴ * signatureMatrix p q * (graphLift W * colVec v) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc]
    rw [gramMatrix_graphLift] at hgm
    have hneg : 1 - Wᴴ * W = -(Wᴴ * W - 1) := by abel
    rw [hneg, neg_mulVec, dotProduct_neg, hgm]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ ⟨hH, fun v hv ↦ ?_⟩⟩
  · have hpos := h.2 hv
    rw [hquad v, Complex.lt_def] at hpos
    simp only [Complex.zero_re, Complex.neg_re] at hpos
    linarith [hpos.1]
  · rw [hquad v, Complex.lt_def]
    simp only [Complex.zero_re, Complex.neg_re, Complex.zero_im, Complex.neg_im,
      im_hermitianInner_self, neg_zero, and_true]
    linarith [h v hv]
/-- Coset majorant matrix `R_h = (h⁻¹)ᴴ (h⁻¹)` on `ℂ^{p+q}` for `h ∈ U(p, q)`. -/
def cosetMajorant (p q : ℕ) (h : UnitarySimilitude.U (signatureMatrix p q)) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := (h⁻¹).1.valᴴ * (h⁻¹).1.val
/-- At the identity coset `h = 1`, `cosetMajorant` is the Euclidean metric `I_{p+q}`. -/
@[scoped simp] theorem cosetMajorant_one (p q : ℕ) : cosetMajorant p q 1 = 1 := by
  unfold cosetMajorant
  simp only [inv_one, Subgroup.coe_one, Units.val_one, conjTranspose_one, Matrix.mul_one]
/-- `cosetMajorant p q h` is Hermitian. -/
@[scoped simp] theorem conjTranspose_cosetMajorant (p q : ℕ)
    (h : UnitarySimilitude.U (signatureMatrix p q)) :
    (cosetMajorant p q h)ᴴ = cosetMajorant p q h := by
  unfold cosetMajorant
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
/-- `cosetMajorant p q h` satisfies Siegel's majorant involutivity `R_h H_{p,q} R_h = H_{p,q}`. -/
theorem cosetMajorant_mul_signature_mul (p q : ℕ)
    (h : UnitarySimilitude.U (signatureMatrix p q)) :
    cosetMajorant p q h * signatureMatrix p q * cosetMajorant p q h = signatureMatrix p q := by
  unfold cosetMajorant
  have hrow : (h⁻¹).1.val * signatureMatrix p q * (h⁻¹).1.valᴴ = signatureMatrix p q :=
    UnitarySimilitude.mem_U_iff.mp (h⁻¹).2
  calc (h⁻¹).1.valᴴ * (h⁻¹).1.val * signatureMatrix p q * ((h⁻¹).1.valᴴ * (h⁻¹).1.val)
      = (h⁻¹).1.valᴴ * ((h⁻¹).1.val * signatureMatrix p q * (h⁻¹).1.valᴴ) * (h⁻¹).1.val := by
          simp only [Matrix.mul_assoc]
    _ = (h⁻¹).1.valᴴ * signatureMatrix p q * (h⁻¹).1.val := by rw [hrow]
    _ = signatureMatrix p q := conjTranspose_mul_signatureMatrix_mul h⁻¹
/-- Majorant Hermitian inner product `(x, y)_R = xᴴ R y` attached to a majorant matrix `R`. -/
def majorantInner {p q : ℕ} (R : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (x y : Fin p ⊕ Fin q → ℂ) : ℂ := star x ⬝ᵥ (R *ᵥ y)
/-- Explicit `normSq` expansion of `majorantInner (cosetMajorant p q h) x x`. -/
theorem majorantInner_cosetMajorant_self (p q : ℕ)
    (h : UnitarySimilitude.U (signatureMatrix p q)) (x : Fin p ⊕ Fin q → ℂ) :
    majorantInner (cosetMajorant p q h) x x =
      ∑ i : Fin p ⊕ Fin q, (Complex.normSq (((h⁻¹).1.val *ᵥ x) i) : ℂ) := by
  unfold majorantInner cosetMajorant
  rw [← colVec_quad]
  have hm : (colVec x)ᴴ * ((h⁻¹).1.valᴴ * (h⁻¹).1.val) * colVec x =
      (colVec ((h⁻¹).1.val *ᵥ x))ᴴ * (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) *
        colVec ((h⁻¹).1.val *ᵥ x) := by
    rw [colVec_mulVec, conjTranspose_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hm, colVec_quad, one_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
/-- Non-negativity `0 ≤ Re (x, x)_{R_h}` of the Kudla-Millson coset majorant. -/
theorem majorantInner_coset_nonneg (p q : ℕ)
    (h : UnitarySimilitude.U (signatureMatrix p q)) (x : Fin p ⊕ Fin q → ℂ) :
    0 ≤ (majorantInner (cosetMajorant p q h) x x).re := by
  rw [majorantInner_cosetMajorant_self, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Complex.ofReal_re]
  exact Complex.normSq_nonneg _
/-- Strict positivity `0 < Re (x, x)_{R_h}` for every nonzero vector `x ≠ 0`. -/
theorem majorant_pos_of_ne_zero (p q : ℕ)
    (h : UnitarySimilitude.U (signatureMatrix p q)) {x : Fin p ⊕ Fin q → ℂ} (hx : x ≠ 0) :
    0 < (majorantInner (cosetMajorant p q h) x x).re := by
  have hy : (h⁻¹).1.val *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc x = ((h.1 : GL (Fin p ⊕ Fin q) ℂ).val * (h⁻¹).1.val) *ᵥ x := by
            simp only [Subgroup.coe_inv, Units.mul_inv, one_mulVec]
      _ = (h.1 : GL (Fin p ⊕ Fin q) ℂ).val *ᵥ ((h⁻¹).1.val *ᵥ x) := by rw [mulVec_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  obtain ⟨i₀, hi₀⟩ : ∃ i, ((h⁻¹).1.val *ᵥ x) i ≠ 0 := Function.ne_iff.mp hy
  rw [majorantInner_cosetMajorant_self, Complex.re_sum]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · rw [Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hi₀
/-- `cosetMajorant p q h` is a strictly positive-definite Hermitian matrix. -/
theorem posDef_cosetMajorant (p q : ℕ) (h : UnitarySimilitude.U (signatureMatrix p q)) :
    (cosetMajorant p q h).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨conjTranspose_cosetMajorant p q h, fun x hx ↦ ?_⟩
  change 0 < majorantInner (cosetMajorant p q h) x x
  rw [Complex.lt_def]
  refine ⟨majorant_pos_of_ne_zero p q h hx, ?_⟩
  rw [majorantInner_cosetMajorant_self, Complex.im_sum]
  simp only [Complex.zero_im, Complex.ofReal_im, Finset.sum_const_zero]
/-- Quadratic domination `|Re (x, x)_{p,q}| ≤ Re (x, x)_{R_h}` for all `h ∈ U(p, q)` and `x`. -/
theorem abs_hermitianInner_le_cosetMajorant (p q : ℕ)
    (h : UnitarySimilitude.U (signatureMatrix p q)) (x : Fin p ⊕ Fin q → ℂ) :
    |(hermitianInner p q x x).re| ≤ (majorantInner (cosetMajorant p q h) x x).re := by
  have heq : hermitianInner p q x x = hermitianInner p q ((h⁻¹).1.val *ᵥ x) ((h⁻¹).1.val *ᵥ x) :=
    (hermitianInner_unitary p q h⁻¹ x x).symm
  rw [heq, re_hermitianInner_self, majorantInner_cosetMajorant_self, Complex.re_sum,
    Fintype.sum_sum_type]
  simp only [Complex.ofReal_re]
  have hpos : 0 ≤ ∑ a : Fin p, Complex.normSq (((h⁻¹).1.val *ᵥ x) (Sum.inl a)) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hneg : 0 ≤ ∑ b : Fin q, Complex.normSq (((h⁻¹).1.val *ᵥ x) (Sum.inr b)) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩
/-- Exact `U(p, q)`-equivariance `(g x, g y)_{R_{g h}} = (x, y)_{R_h}` on the symmetric space. -/
theorem majorantInner_coset_equivariant (p q : ℕ)
    (g h : UnitarySimilitude.U (signatureMatrix p q)) (x y : Fin p ⊕ Fin q → ℂ) :
    majorantInner (cosetMajorant p q (g * h)) (g.1.val *ᵥ x) (g.1.val *ᵥ y) =
      majorantInner (cosetMajorant p q h) x y := by
  unfold majorantInner cosetMajorant
  have hmul : ((g * h)⁻¹).1.val * g.1.val = (h⁻¹).1.val := by
    have hgg : (g⁻¹).1.val * g.1.val = 1 := Units.inv_mul g.1
    rw [sub_mul_inv_val g h, Matrix.mul_assoc, hgg, Matrix.mul_one]
  rw [← colVec_quad, ← colVec_quad, colVec_mulVec, colVec_mulVec, conjTranspose_mul]
  have hmulH : g.1.valᴴ * ((g * h)⁻¹).1.valᴴ = (h⁻¹).1.valᴴ := by rw [← conjTranspose_mul, hmul]
  have hmat : (colVec x)ᴴ * g.1.valᴴ * (((g * h)⁻¹).1.valᴴ * ((g * h)⁻¹).1.val) *
      (g.1.val * colVec y) = (colVec x)ᴴ * ((h⁻¹).1.valᴴ * (h⁻¹).1.val) * colVec y := by
    calc (colVec x)ᴴ * g.1.valᴴ * (((g * h)⁻¹).1.valᴴ * ((g * h)⁻¹).1.val) * (g.1.val * colVec y)
        = (colVec x)ᴴ * (g.1.valᴴ * ((g * h)⁻¹).1.valᴴ) *
            (((g * h)⁻¹).1.val * g.1.val) * colVec y := by simp only [Matrix.mul_assoc]
      _ = (colVec x)ᴴ * ((h⁻¹).1.valᴴ * (h⁻¹).1.val) * colVec y := by
            rw [hmulH, hmul]
            simp only [Matrix.mul_assoc]
  rw [hmat]
/-- Projector-based negative-`q`-plane majorant
`R(W) = H_{p,q} + 2 H_{p,q} E_W (I_q - Wᴴ W)⁻¹ E_Wᴴ H_{p,q}`. -/
noncomputable def planeMajorant (p q : ℕ) (W : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  signatureMatrix p q + (2 : ℂ) •
    (signatureMatrix p q * graphLift W * (1 - Wᴴ * W)⁻¹ * (graphLift W)ᴴ * signatureMatrix p q)
private lemma signature_mul_graphLift_zero (p q : ℕ) :
    signatureMatrix p q * graphLift (0 : Matrix (Fin p) (Fin q) ℂ) =
      -graphLift (0 : Matrix (Fin p) (Fin q) ℂ) := by
  ext i j
  cases i with
  | inl a =>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, signatureMatrix_inl_inl,
      signatureMatrix_inl_inr, graphLift_inl, Matrix.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.neg_apply, neg_zero]
  | inr b =>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, signatureMatrix_inr_inl,
      signatureMatrix_inr_inr, zero_mul, Finset.sum_const_zero, zero_add, graphLift_inr,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.neg_apply]
private lemma graphLift_zero_mul_conjTranspose (p q : ℕ) :
    graphLift (0 : Matrix (Fin p) (Fin q) ℂ) * (graphLift (0 : Matrix (Fin p) (Fin q) ℂ))ᴴ =
      Matrix.fromBlocks 0 0 0 1 := by
  ext i j
  cases i with
  | inl a₁ =>
    cases j with
    | inl a₂ =>
      simp only [Matrix.mul_apply, conjTranspose_apply, graphLift_inl, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, fromBlocks_apply₁₁]
    | inr b₂ =>
      simp only [Matrix.mul_apply, conjTranspose_apply, graphLift_inl, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, fromBlocks_apply₁₂]
  | inr b₁ =>
    cases j with
    | inl a₂ =>
      simp only [Matrix.mul_apply, conjTranspose_apply, graphLift_inl, Matrix.zero_apply,
        star_zero, mul_zero, Finset.sum_const_zero, fromBlocks_apply₂₁]
    | inr b₂ =>
      simp only [Matrix.mul_apply, conjTranspose_apply, graphLift_inr, fromBlocks_apply₂₂]
      change ((1 : Matrix (Fin q) (Fin q) ℂ) * (1 : Matrix (Fin q) (Fin q) ℂ)ᴴ) b₁ b₂ =
        (1 : Matrix (Fin q) (Fin q) ℂ) b₁ b₂
      rw [conjTranspose_one, Matrix.mul_one]
/-- At the basepoint `W = 0`, `planeMajorant p q 0` coincides with `I_{p+q}`. -/
@[scoped simp] theorem planeMajorant_zero (p q : ℕ) : planeMajorant p q 0 = 1 := by
  unfold planeMajorant
  simp only [conjTranspose_zero, Matrix.zero_mul, sub_zero, inv_one, Matrix.mul_one]
  have hR : (graphLift (0 : Matrix (Fin p) (Fin q) ℂ))ᴴ * signatureMatrix p q =
      -(graphLift (0 : Matrix (Fin p) (Fin q) ℂ))ᴴ := by
    calc (graphLift (0 : Matrix (Fin p) (Fin q) ℂ))ᴴ * signatureMatrix p q
        = (signatureMatrix p q * graphLift (0 : Matrix (Fin p) (Fin q) ℂ))ᴴ := by
            rw [conjTranspose_mul, conjTranspose_signatureMatrix]
      _ = -(graphLift (0 : Matrix (Fin p) (Fin q) ℂ))ᴴ := by
            rw [signature_mul_graphLift_zero, conjTranspose_neg]
  rw [signature_mul_graphLift_zero, Matrix.mul_assoc (-graphLift 0), hR, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, graphLift_zero_mul_conjTranspose, signatureMatrix_def,
    fromBlocks_smul, fromBlocks_add]
  simp only [smul_zero, add_zero]
  have hbot : (-1 : Matrix (Fin q) (Fin q) ℂ) + (2 : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
    ext b₁ b₂
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hbot, fromBlocks_one]
/-- `planeMajorant p q W` is Hermitian for every `W ∈ M_{p × q}(ℂ)`. -/
@[scoped simp] theorem conjTranspose_planeMajorant (p q : ℕ) (W : Matrix (Fin p) (Fin q) ℂ) :
    (planeMajorant p q W)ᴴ = planeMajorant p q W := by
  unfold planeMajorant
  have h1W : (1 - Wᴴ * W)ᴴ = 1 - Wᴴ * W := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hinv : ((1 - Wᴴ * W)⁻¹)ᴴ = (1 - Wᴴ * W)⁻¹ := by rw [conjTranspose_nonsing_inv, h1W]
  rw [conjTranspose_add, conjTranspose_signatureMatrix, conjTranspose_smul, star_ofNat]
  congr 2
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_signatureMatrix,
    hinv, Matrix.mul_assoc]
/-- On `Z_W` (`IsContractionDomain W`), `planeMajorant p q W` flips the sign of `H_{p,q}`. -/
theorem planeMajorant_mul_graphLift {p q : ℕ} {W : Matrix (Fin p) (Fin q) ℂ}
    (hW : IsContractionDomain W) :
    planeMajorant p q W * graphLift W = -(signatureMatrix p q * graphLift W) := by
  unfold planeMajorant
  have hdet : IsUnit (1 - Wᴴ * W).det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have hgram : (graphLift W)ᴴ * signatureMatrix p q * graphLift W = -(1 - Wᴴ * W) := by
    have hg := gramMatrix_graphLift (p := p) W
    unfold gramMatrix at hg
    rw [hg]
    abel
  rw [Matrix.add_mul, Matrix.smul_mul]
  have hprod : signatureMatrix p q * graphLift W * (1 - Wᴴ * W)⁻¹ *
      (graphLift W)ᴴ * signatureMatrix p q * graphLift W = -(signatureMatrix p q * graphLift W) :=
        by
    calc signatureMatrix p q * graphLift W * (1 - Wᴴ * W)⁻¹ *
          (graphLift W)ᴴ * signatureMatrix p q * graphLift W
        = signatureMatrix p q * graphLift W * ((1 - Wᴴ * W)⁻¹ *
            ((graphLift W)ᴴ * signatureMatrix p q * graphLift W)) := by simp only [Matrix.mul_assoc]
      _ = signatureMatrix p q * graphLift W * ((1 - Wᴴ * W)⁻¹ * (-(1 - Wᴴ * W))) := by rw [hgram]
      _ = -(signatureMatrix p q * graphLift W * ((1 - Wᴴ * W)⁻¹ * (1 - Wᴴ * W))) := by
            simp only [Matrix.mul_neg]
      _ = -(signatureMatrix p q * graphLift W) := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [hprod]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring
/-- On the `H_{p,q}`-orthogonal complement `Z_W^⊥`, `planeMajorant p q W` agrees with `H_{p,q}`. -/
theorem planeMajorant_mulVec_of_ortho {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ)
    {v : Fin p ⊕ Fin q → ℂ} (hv : ((graphLift W)ᴴ * signatureMatrix p q) *ᵥ v = 0) :
    planeMajorant p q W *ᵥ v = signatureMatrix p q *ᵥ v := by
  unfold planeMajorant
  rw [add_mulVec, smul_mulVec]
  have hz : (signatureMatrix p q * graphLift W * (1 - Wᴴ * W)⁻¹ *
      (graphLift W)ᴴ * signatureMatrix p q) *ᵥ v = 0 := by
    rw [Matrix.mul_assoc _ (graphLift W)ᴴ, ← mulVec_mulVec, hv, mulVec_zero]
  rw [hz, smul_zero, add_zero]
/-- `planeMajorant p q W` satisfies `R(W) * H_{p,q} * R(W) = H_{p,q}` on `IsContractionDomain W`. -/
theorem planeMajorant_mul_signature_mul {p q : ℕ} {W : Matrix (Fin p) (Fin q) ℂ}
    (hW : IsContractionDomain W) :
    planeMajorant p q W * signatureMatrix p q * planeMajorant p q W = signatureMatrix p q := by
  set E := graphLift W
  set H := signatureMatrix p q
  set D := 1 - Wᴴ * W
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit
  have hHH : H * H = 1 := signatureMatrix_mul_self p q
  have hEHE : Eᴴ * H * E = -D := by
    have hg := gramMatrix_graphLift (p := p) W
    unfold gramMatrix at hg
    change (graphLift W)ᴴ * signatureMatrix p q * graphLift W = -(1 - Wᴴ * W)
    rw [hg]
    abel
  set P := H * E * D⁻¹ * Eᴴ * H
  have hPHP : P * H * P = -P := by
    have hHHH_E : Eᴴ * (H * (H * (H * E))) = -D := by
      rw [← Matrix.mul_assoc H H E, hHH, Matrix.one_mul, ← Matrix.mul_assoc Eᴴ H E]
      exact hEHE
    calc P * H * P = H * E * (D⁻¹ * (Eᴴ * (H * (H * (H * E))))) * D⁻¹ * Eᴴ * H := by
            simp only [P, Matrix.mul_assoc]
      _ = H * E * (D⁻¹ * (-D)) * D⁻¹ * Eᴴ * H := by rw [hHHH_E]
      _ = -(H * E * (D⁻¹ * D) * D⁻¹ * Eᴴ * H) := by simp only [Matrix.mul_neg, Matrix.neg_mul]
      _ = -P := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hHP : H * (H * P) = P := by rw [← Matrix.mul_assoc, hHH, Matrix.one_mul]
  have hPH : P * H * H = P := by rw [Matrix.mul_assoc, hHH, Matrix.mul_one]
  have hHHH : H * H * H = H := by rw [hHH, Matrix.one_mul]
  change (H + (2 : ℂ) • P) * H * (H + (2 : ℂ) • P) = H
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hHHH, hPH,
    Matrix.mul_assoc H H P, hHP, hPHP, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul]
  ring

/-! ### 3. Siegel-Kudla Gaussian and Kudla-Millson Schwartz Test Functions -/

/-- Predicate asserting `τ = U + i V ∈ M_m(ℂ)` lies in the Hermitian upper half-space. -/
def IsHermitianUpperHalf {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  U.IsHermitian ∧ V.PosDef
/-- Concrete non-zero genus-`2` point `τ = I_2 + 2 i I_2` in `IsHermitianUpperHalf`. -/
theorem isHermitianUpperHalf_one_two : IsHermitianUpperHalf
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨Matrix.isHermitian_one, by
    simpa only [Complex.ofReal_ofNat] using posDef_ofReal_smul_one (m := 2) (c := 2) (by norm_num)⟩
/-- Concrete non-zero genus-`2` point `τ = 3 I_2 + i I_2` in `IsHermitianUpperHalf`. -/
theorem isHermitianUpperHalf_three_one : IsHermitianUpperHalf
    ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨by rw [Matrix.IsHermitian, conjTranspose_smul, star_ofNat, conjTranspose_one], Matrix.PosDef.one⟩
/-- Majorant Gram matrix `(X, X)_R = Xᴴ R X ∈ M_m(ℂ)` attached to a majorant matrix `R`. -/
def majorantGram {p q m : ℕ} (R : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ := Xᴴ * R * X
/-- Majorant Gram matrix at `X = 0` vanishes. -/
@[scoped simp] theorem majorantGram_zero {p q m : ℕ}
    (R : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    majorantGram R (0 : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) = 0 := by
  unfold majorantGram
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero]
/-- `majorantGram R X` is Hermitian whenever `R` is Hermitian. -/
theorem isHermitian_majorantGram {p q m : ℕ} {R : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ}
    (hR : R.IsHermitian) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    (majorantGram R X).IsHermitian := by
  unfold majorantGram
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hR.eq, Matrix.mul_assoc]
/-- Right congruence covariance `majorantGram R (X * A) = Aᴴ * majorantGram R X * A`. -/
theorem majorantGram_mul_right {p q m r : ℕ} (R : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) (A : Matrix (Fin m) (Fin r) ℂ) :
    majorantGram R (X * A) = Aᴴ * majorantGram R X * A := by
  unfold majorantGram
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]
/-- Frobenius (squared Euclidean) norm `∑_{i, j} |X_{i,j}|²` of a complex matrix `X`. -/
def frobeniusSq {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) : ℝ :=
  ∑ i : α, ∑ j : β, Complex.normSq (X i j)
/-- `frobeniusSq X` is non-negative. -/
theorem frobeniusSq_nonneg {α β : Type*} [Fintype α] [Fintype β] (X : Matrix α β ℂ) :
    0 ≤ frobeniusSq X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
/-- `frobeniusSq 0 = 0`. -/
@[scoped simp] theorem frobeniusSq_zero (α β : Type*) [Fintype α] [Fintype β] :
    frobeniusSq (0 : Matrix α β ℂ) = 0 := by
  unfold frobeniusSq
  simp only [Matrix.zero_apply, map_zero, Finset.sum_const_zero]
/-- At the Euclidean basepoint `R = 1`, `tr(majorantGram 1 X) = frobeniusSq X`. -/
theorem trace_majorantGram_one {p q m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    Matrix.trace (majorantGram (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) X) =
      (frobeniusSq X : ℂ) := by
  unfold majorantGram frobeniusSq
  rw [Matrix.mul_one, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]
private lemma im_trace_mul_eq_zero_of_isHermitian {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (A * B)).im = 0 := by
  have hstar : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    calc star (Matrix.trace (A * B)) = Matrix.trace (A * B)ᴴ := (Matrix.trace_conjTranspose _).symm
      _ = Matrix.trace (Bᴴ * Aᴴ) := by rw [conjTranspose_mul]
      _ = Matrix.trace (B * A) := by rw [hA.eq, hB.eq]
      _ = Matrix.trace (A * B) := Matrix.trace_mul_comm B A
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith
/-- **Siegel-Kudla Gaussian** `φ₀(X; τ, R) = exp(π i tr(U (X, X)_{p,q}) - π tr(V (X, X)_R))`. -/
noncomputable def siegelKudlaGaussian (p q : ℕ) {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ)
    (R : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi : ℂ) * Matrix.trace (U * gramMatrix p q X) -
    (Real.pi : ℂ) * Matrix.trace (V * majorantGram R X))
/-- Evaluation at the origin: `siegelKudlaGaussian p q U V R 0 = 1`. -/
@[scoped simp] theorem siegelKudlaGaussian_zero (p q : ℕ) {m : ℕ}
    (U V : Matrix (Fin m) (Fin m) ℂ) (R : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    siegelKudlaGaussian p q U V R 0 = 1 := by
  unfold siegelKudlaGaussian
  simp only [gramMatrix_zero, majorantGram_zero, mul_zero, trace_zero, sub_zero, Complex.exp_zero]
/-- Modulus identity `‖siegelKudlaGaussian p q U V R X‖ = exp(-π Re tr(V (X, X)_R))`. -/
theorem norm_siegelKudlaGaussian (p q : ℕ) {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U.IsHermitian) (V : Matrix (Fin m) (Fin m) ℂ)
    (R : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    ‖siegelKudlaGaussian p q U V R X‖ =
      Real.exp (-Real.pi * (Matrix.trace (V * majorantGram R X)).re) := by
  unfold siegelKudlaGaussian
  rw [Complex.norm_exp]
  congr 1
  have him := im_trace_mul_eq_zero_of_isHermitian hU (isHermitian_gramMatrix p q X)
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, him]
  ring
private lemma trace_mul_conjTranspose_mul_ge {α : Type*} [Fintype α] {m : ℕ}
    {V : Matrix (Fin m) (Fin m) ℂ} {c : ℝ}
    (hV : ∀ y : Fin m → ℂ, c * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (V *ᵥ y)).re)
    (Y : Matrix α (Fin m) ℂ) : c * frobeniusSq Y ≤ (Matrix.trace (V * (Yᴴ * Y))).re := by
  have htr : Matrix.trace (V * (Yᴴ * Y)) =
      ∑ i : α, star (fun j ↦ star (Y i j)) ⬝ᵥ (V *ᵥ (fun j ↦ star (Y i j))) := by
    calc Matrix.trace (V * (Yᴴ * Y)) = Matrix.trace ((V * Yᴴ) * Y) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (Y * (V * Yᴴ)) := Matrix.trace_mul_comm (V * Yᴴ) Y
      _ = Matrix.trace ((Y * V) * Yᴴ) := by rw [Matrix.mul_assoc]
      _ = ∑ i : α, ∑ j : Fin m, (∑ k : Fin m, Y i k * V k j) * star (Y i j) := by
            rw [Matrix.trace]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
      _ = ∑ i : α, star (fun j ↦ star (Y i j)) ⬝ᵥ (V *ᵥ (fun j ↦ star (Y i j))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [dotProduct]
            simp only [Pi.star_apply, star_star, mulVec, dotProduct]
            trans ∑ j : Fin m, ∑ k : Fin m, Y i k * V k j * star (Y i j)
            · exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htr, Complex.re_sum]
  have hfb : c * frobeniusSq Y =
      ∑ i : α, c * (star (fun j ↦ star (Y i j)) ⬝ᵥ (fun j ↦ star (Y i j))).re := by
    unfold frobeniusSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.star_apply, star_star, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hfb]
  exact Finset.sum_le_sum fun i _ ↦ hV (fun j ↦ star (Y i j))
/-- Rapid Gaussian decay bound across the symmetric space when `V ≥ c I_m`. -/
theorem norm_siegelKudlaGaussian_coset_le (p q : ℕ) {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℂ}
    (hU : U.IsHermitian) (c : ℝ)
    (hV : ∀ y : Fin m → ℂ, c * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (V *ᵥ y)).re)
    (h : UnitarySimilitude.U (signatureMatrix p q)) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    ‖siegelKudlaGaussian p q U V (cosetMajorant p q h) X‖ ≤
      Real.exp (-Real.pi * c * frobeniusSq ((h⁻¹).1.val * X)) := by
  rw [norm_siegelKudlaGaussian p q hU V (cosetMajorant p q h) X]
  apply Real.exp_le_exp.mpr
  have hmg : majorantGram (cosetMajorant p q h) X =
      ((h⁻¹).1.val * X)ᴴ * ((h⁻¹).1.val * X) := by
    unfold majorantGram cosetMajorant
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hmg]
  have htr := trace_mul_conjTranspose_mul_ge hV ((h⁻¹).1.val * X)
  nlinarith [Real.pi_pos]
/-- Basepoint Gaussian decay `‖siegelKudlaGaussian p q U V 1 X‖ ≤ exp(-π c · frobeniusSq X)`. -/
theorem norm_siegelKudlaGaussian_base_le (p q : ℕ) {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℂ}
    (hU : U.IsHermitian) (c : ℝ)
    (hV : ∀ y : Fin m → ℂ, c * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (V *ᵥ y)).re)
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    ‖siegelKudlaGaussian p q U V 1 X‖ ≤ Real.exp (-Real.pi * c * frobeniusSq X) := by
  simpa only [cosetMajorant_one, inv_one, Subgroup.coe_one, Units.val_one, Matrix.one_mul] using
    norm_siegelKudlaGaussian_coset_le p q hU c hV 1 X
/-- Maximal compact subgroup `K_∞ = U(p, q) ∩ U(p + q) ≤ GL(Fin p ⊕ Fin q, ℂ)`. -/
def maximalCompactSubgroup (p q : ℕ) : Subgroup (GL (Fin p ⊕ Fin q) ℂ) :=
  UnitarySimilitude.U (signatureMatrix p q) ⊓ UnitarySimilitude.U 1
/-- Membership characterization for `maximalCompactSubgroup p q`. -/
theorem mem_maximalCompactSubgroup_iff {p q : ℕ} {k : GL (Fin p ⊕ Fin q) ℂ} :
    k ∈ maximalCompactSubgroup p q ↔
      k ∈ UnitarySimilitude.U (signatureMatrix p q) ∧ k ∈ UnitarySimilitude.U 1 := Iff.rfl
/-- Every `k ∈ maximalCompactSubgroup p q` commutes with `signatureMatrix p q`. -/
theorem maximalCompact_commutes_signatureMatrix {p q : ℕ} (k : maximalCompactSubgroup p q) :
    k.1.val * signatureMatrix p q = signatureMatrix p q * k.1.val := by
  have hkH : k.1.val * signatureMatrix p q * k.1.valᴴ = signatureMatrix p q :=
    UnitarySimilitude.mem_U_iff.mp k.2.1
  have hk1 : k.1.val * k.1.valᴴ = 1 := by
    simpa only [Matrix.mul_one] using UnitarySimilitude.mem_U_iff.mp k.2.2
  have hk1_inv : k.1.valᴴ = (k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val := by
    calc k.1.valᴴ = ((k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val * k.1.val) * k.1.valᴴ := by
            rw [Units.inv_mul, Matrix.one_mul]
      _ = (k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val * (k.1.val * k.1.valᴴ) := by rw [Matrix.mul_assoc]
      _ = (k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val := by rw [hk1, Matrix.mul_one]
  calc k.1.val * signatureMatrix p q
      = (k.1.val * signatureMatrix p q * k.1.valᴴ) * k.1.val := by
          rw [Matrix.mul_assoc, hk1_inv, Units.inv_mul, Matrix.mul_one]
    _ = signatureMatrix p q * k.1.val := by rw [hkH]
/-- Off-diagonal block vanishing of every `k ∈ maximalCompactSubgroup p q`. -/
theorem maximalCompact_offDiag_eq_zero {p q : ℕ} (k : maximalCompactSubgroup p q) :
    (∀ (a : Fin p) (b : Fin q), k.1.val (Sum.inl a) (Sum.inr b) = 0) ∧
      (∀ (b : Fin q) (a : Fin p), k.1.val (Sum.inr b) (Sum.inl a) = 0) := by
  have hcomm := maximalCompact_commutes_signatureMatrix k
  constructor
  · intro a b
    have hentry := congrFun (congrFun hcomm (Sum.inl a)) (Sum.inr b)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, signatureMatrix_inl_inl,
      signatureMatrix_inl_inr, signatureMatrix_inr_inr, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Matrix.one_apply, mul_neg, mul_ite, mul_one,
      ite_mul, one_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hentry
    set z : ℂ := k.1.val (Sum.inl a) (Sum.inr b)
    have h2 : (2 : ℂ) * z = 0 := by
      calc (2 : ℂ) * z = z - (-z) := by ring
        _ = z - z := by rw [hentry]
        _ = 0 := sub_self z
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro b a
    have hentry := congrFun (congrFun hcomm (Sum.inr b)) (Sum.inl a)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, signatureMatrix_inl_inl,
      signatureMatrix_inr_inl, signatureMatrix_inr_inr, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Matrix.one_apply, neg_mul, mul_ite, mul_one,
      ite_mul, one_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hentry
    set z : ℂ := k.1.val (Sum.inr b) (Sum.inl a)
    have h2 : (2 : ℂ) * z = 0 := by
      calc (2 : ℂ) * z = z + z := two_mul z
        _ = z + (-z) := by nth_rw 2 [hentry]
        _ = 0 := add_neg_cancel z
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
/-- Block-diagonal decomposition of elements of `maximalCompactSubgroup p q`. -/
theorem maximalCompact_eq_fromBlocks {p q : ℕ} (k : maximalCompactSubgroup p q) :
    k.1.val = Matrix.fromBlocks
      (Matrix.of fun a₁ a₂ ↦ k.1.val (Sum.inl a₁) (Sum.inl a₂)) 0 0
      (Matrix.of fun b₁ b₂ ↦ k.1.val (Sum.inr b₁) (Sum.inr b₂)) := by
  obtain ⟨h12, h21⟩ := maximalCompact_offDiag_eq_zero k
  ext i j
  cases i with
  | inl a =>
    cases j with
    | inl _ => rfl
    | inr b => exact h12 a b
  | inr b =>
    cases j with
    | inl a => exact h21 b a
    | inr _ => rfl
/-- Exact Lie-group isomorphism `maximalCompactSubgroup p q ≃* U(p) × U(q)`. -/
def maximalCompactEquiv (p q : ℕ) : maximalCompactSubgroup p q ≃*
    UnitarySimilitude.U (1 : Matrix (Fin p) (Fin p) ℂ) ×
      UnitarySimilitude.U (1 : Matrix (Fin q) (Fin q) ℂ) where
  toFun k :=
    let A : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun a₁ a₂ ↦ k.1.val (Sum.inl a₁) (Sum.inl a₂)
    let D : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun b₁ b₂ ↦ k.1.val (Sum.inr b₁) (Sum.inr b₂)
    have hfb : k.1.val = Matrix.fromBlocks A 0 0 D := maximalCompact_eq_fromBlocks k
    have hkU : k.1.val * k.1.valᴴ = 1 := by
      simpa only [Matrix.mul_one] using UnitarySimilitude.mem_U_iff.mp k.2.2
    have hkU' : k.1.valᴴ * k.1.val = 1 := by
      simpa only [Matrix.mul_one] using
        conjTranspose_mul_eq_of_mul_self_eq_one (Matrix.mul_one 1) k.1
          (UnitarySimilitude.mem_U_iff.mp k.2.2)
    have hAD1 : Matrix.fromBlocks (A * Aᴴ) 0 0 (D * Dᴴ) = Matrix.fromBlocks 1 0 0 1 := by
      calc Matrix.fromBlocks (A * Aᴴ) 0 0 (D * Dᴴ)
          = Matrix.fromBlocks A 0 0 D * (Matrix.fromBlocks A 0 0 D)ᴴ := by
              rw [fromBlocks_conjTranspose, fromBlocks_multiply]
              simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        _ = 1 := by rw [← hfb, hkU]
        _ = Matrix.fromBlocks 1 0 0 1 := fromBlocks_one.symm
    have hAD2 : Matrix.fromBlocks (Aᴴ * A) 0 0 (Dᴴ * D) = Matrix.fromBlocks 1 0 0 1 := by
      calc Matrix.fromBlocks (Aᴴ * A) 0 0 (Dᴴ * D)
          = (Matrix.fromBlocks A 0 0 D)ᴴ * Matrix.fromBlocks A 0 0 D := by
              rw [fromBlocks_conjTranspose, fromBlocks_multiply]
              simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        _ = 1 := by rw [← hfb, hkU']
        _ = Matrix.fromBlocks 1 0 0 1 := fromBlocks_one.symm
    (⟨⟨A, Aᴴ, (fromBlocks_inj.mp hAD1).1, (fromBlocks_inj.mp hAD2).1⟩,
        UnitarySimilitude.mem_U_iff.mpr (by
          rw [Matrix.mul_one]
          exact (fromBlocks_inj.mp hAD1).1)⟩,
     ⟨⟨D, Dᴴ, (fromBlocks_inj.mp hAD1).2.2.2, (fromBlocks_inj.mp hAD2).2.2.2⟩,
        UnitarySimilitude.mem_U_iff.mpr (by
          rw [Matrix.mul_one]
          exact (fromBlocks_inj.mp hAD1).2.2.2)⟩)
  invFun kd :=
    ⟨⟨Matrix.fromBlocks kd.1.1.val 0 0 kd.2.1.val,
      Matrix.fromBlocks (kd.1.1⁻¹ : GL (Fin p) ℂ).val 0 0 (kd.2.1⁻¹ : GL (Fin q) ℂ).val,
      by
        rw [fromBlocks_multiply]
        simp only [Units.mul_inv, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        exact fromBlocks_one,
      by
        rw [fromBlocks_multiply]
        simp only [Units.inv_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
        exact fromBlocks_one⟩,
      ⟨UnitarySimilitude.mem_U_iff.mpr (by
          have h1 : kd.1.1.val * kd.1.1.valᴴ = 1 := by
            simpa only [Matrix.mul_one] using UnitarySimilitude.mem_U_iff.mp kd.1.2
          have h2 : kd.2.1.val * kd.2.1.valᴴ = 1 := by
            simpa only [Matrix.mul_one] using UnitarySimilitude.mem_U_iff.mp kd.2.2
          rw [signatureMatrix_def, fromBlocks_conjTranspose, fromBlocks_multiply,
            fromBlocks_multiply]
          simp only [conjTranspose_zero, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
            Matrix.mul_neg, Matrix.neg_mul, neg_zero, add_zero, zero_add, h1, h2]),
       UnitarySimilitude.mem_U_iff.mpr (by
          have h1 : kd.1.1.val * kd.1.1.valᴴ = 1 := by
            simpa only [Matrix.mul_one] using UnitarySimilitude.mem_U_iff.mp kd.1.2
          have h2 : kd.2.1.val * kd.2.1.valᴴ = 1 := by
            simpa only [Matrix.mul_one] using UnitarySimilitude.mem_U_iff.mp kd.2.2
          rw [Matrix.mul_one, fromBlocks_conjTranspose, fromBlocks_multiply, h1, h2]
          simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
          exact fromBlocks_one)⟩⟩
  left_inv k := Subtype.ext <| Units.ext <| (maximalCompact_eq_fromBlocks k).symm
  right_inv kd := Prod.ext (Subtype.ext <| Units.ext <| Matrix.ext fun _ _ ↦ rfl)
    (Subtype.ext <| Units.ext <| Matrix.ext fun _ _ ↦ rfl)
  map_mul' x y := by
    have hxy : (x * y).1.val = x.1.val * y.1.val := rfl
    rw [maximalCompact_eq_fromBlocks x, maximalCompact_eq_fromBlocks y, fromBlocks_multiply] at hxy
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hxy
    exact Prod.ext
      (Subtype.ext <| Units.ext <| Matrix.ext fun a₁ a₂ ↦
        congrFun (congrFun hxy (Sum.inl a₁)) (Sum.inl a₂))
      (Subtype.ext <| Units.ext <| Matrix.ext fun b₁ b₂ ↦
        congrFun (congrFun hxy (Sum.inr b₁)) (Sum.inr b₂))
/-- Right `K_∞ = U(p) × U(q)`-invariance of `cosetMajorant`. -/
@[scoped simp] theorem cosetMajorant_mul_maximalCompact (p q : ℕ)
    (h : UnitarySimilitude.U (signatureMatrix p q)) (k : maximalCompactSubgroup p q) :
    cosetMajorant p q (h * ⟨k.1, k.2.1⟩) = cosetMajorant p q h := by
  unfold cosetMajorant
  have hk_inv :
      (k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).valᴴ * (k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val = 1 := by
    have hmem := (UnitarySimilitude.U (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)).inv_mem k.2.2
    simpa only [Matrix.mul_one] using
      conjTranspose_mul_eq_of_mul_self_eq_one (Matrix.mul_one 1) k.1⁻¹
        (UnitarySimilitude.mem_U_iff.mp hmem)
  have hcoe : ((h * ⟨k.1, k.2.1⟩)⁻¹).1.val =
      (k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val * (h⁻¹).1.val := sub_mul_inv_val h ⟨k.1, k.2.1⟩
  rw [hcoe, conjTranspose_mul]
  calc (h⁻¹).1.valᴴ * (k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).valᴴ *
        ((k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val * (h⁻¹).1.val)
      = (h⁻¹).1.valᴴ *
          ((k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).valᴴ * (k.1⁻¹ : GL (Fin p ⊕ Fin q) ℂ).val) *
          (h⁻¹).1.val := by simp only [Matrix.mul_assoc]
    _ = (h⁻¹).1.valᴴ * (h⁻¹).1.val := by rw [hk_inv, Matrix.mul_one]
/-- Basepoint `K_∞`-invariance of `siegelKudlaGaussian p q U V 1`. -/
@[scoped simp] theorem siegelKudlaGaussian_maximalCompact_mul (p q : ℕ) {m : ℕ}
    (U V : Matrix (Fin m) (Fin m) ℂ) (k : maximalCompactSubgroup p q)
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    siegelKudlaGaussian p q U V 1 (k.1.val * X) = siegelKudlaGaussian p q U V 1 X := by
  unfold siegelKudlaGaussian
  have hkU : k.1.valᴴ * k.1.val = 1 := by
    simpa only [Matrix.mul_one] using
      conjTranspose_mul_eq_of_mul_self_eq_one (Matrix.mul_one 1) k.1
        (UnitarySimilitude.mem_U_iff.mp k.2.2)
  have hmg : majorantGram 1 (k.1.val * X) = majorantGram 1 X := by
    unfold majorantGram
    rw [conjTranspose_mul, Matrix.mul_one, Matrix.mul_one]
    calc Xᴴ * k.1.valᴴ * (k.1.val * X) = Xᴴ * (k.1.valᴴ * k.1.val) * X := by
            simp only [Matrix.mul_assoc]
      _ = Xᴴ * X := by rw [hkU, Matrix.mul_one]
  rw [gramMatrix_unitary_mul p q ⟨k.1, k.2.1⟩ X, hmg]
/-- Positive `p`-plane coordinate block `X_+ ∈ M_{p × m}(ℂ)` of a tuple `X`. -/
def posBlock {p q m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : Matrix (Fin p) (Fin m) ℂ :=
  Matrix.of fun a j ↦ X (Sum.inl a) j
/-- Negative `q`-plane coordinate block `X_- ∈ M_{q × m}(ℂ)` of a tuple `X`. -/
def negBlock {p q m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : Matrix (Fin q) (Fin m) ℂ :=
  Matrix.of fun b j ↦ X (Sum.inr b) j
/-- Exact splitting `gramMatrix p q X = (posBlock X)ᴴ * posBlock X - (negBlock X)ᴴ * negBlock X`. -/
theorem gramMatrix_eq_posBlock_sub_negBlock {p q m : ℕ}
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    gramMatrix p q X = (posBlock X)ᴴ * posBlock X - (negBlock X)ᴴ * negBlock X := by
  ext i j
  rw [gramMatrix_apply, hermitianInner_eq_pos_sub_neg, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.mul_apply]
  rfl
/-- Negative-subspace Gram matrix `X_-ᴴ X_- ∈ M_m(ℂ)` entering the Kudla-Millson weights. -/
def negGram {p q m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (negBlock X)ᴴ * negBlock X
/-- Right `GL_m(ℂ)` congruence covariance `negGram (X * A) = Aᴴ * negGram X * A`. -/
theorem negGram_mul_right {p q m r : ℕ}
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) (A : Matrix (Fin m) (Fin r) ℂ) :
    negGram (X * A) = Aᴴ * negGram X * A := by
  have hnb : negBlock (X * A) = negBlock X * A :=
    Matrix.ext fun _ _ ↦ by simp only [negBlock, Matrix.of_apply, Matrix.mul_apply]
  unfold negGram
  rw [hnb, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
/-- Left `K_∞ = U(p) × U(q)`-invariance `negGram (k.1.val * X) = negGram X`. -/
@[scoped simp] theorem negGram_maximalCompact_mul {p q m : ℕ}
    (k : maximalCompactSubgroup p q) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    negGram (k.1.val * X) = negGram X := by
  set D : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun b₁ b₂ ↦ k.1.val (Sum.inr b₁) (Sum.inr b₂)
  have hnb : negBlock (k.1.val * X) = D * negBlock X := by
    ext b j
    obtain ⟨_, h21⟩ := maximalCompact_offDiag_eq_zero k
    simp only [negBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, h21, zero_mul,
      Finset.sum_const_zero, zero_add, D]
  have hDD : Dᴴ * D = 1 := by
    have hkU : k.1.valᴴ * k.1.val = 1 := by
      simpa only [Matrix.mul_one] using
        conjTranspose_mul_eq_of_mul_self_eq_one (Matrix.mul_one 1) k.1
          (UnitarySimilitude.mem_U_iff.mp k.2.2)
    rw [maximalCompact_eq_fromBlocks k, fromBlocks_conjTranspose, fromBlocks_multiply] at hkU
    simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hkU
    rw [← fromBlocks_one] at hkU
    exact (fromBlocks_inj.mp hkU).2.2.2
  unfold negGram
  rw [hnb, conjTranspose_mul]
  calc (negBlock X)ᴴ * Dᴴ * (D * negBlock X)
      = (negBlock X)ᴴ * (Dᴴ * D) * negBlock X := by simp only [Matrix.mul_assoc]
    _ = (negBlock X)ᴴ * negBlock X := by rw [hDD, Matrix.mul_one]
/-- Trace of `negGram X` equals `frobeniusSq (negBlock X)`. -/
theorem trace_negGram_eq_frobeniusSq {p q m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    Matrix.trace (negGram X) = (frobeniusSq (negBlock X) : ℂ) := by
  unfold negGram frobeniusSq
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]
/-- `frobeniusSq (negBlock X)` is bounded above by `frobeniusSq X`. -/
theorem frobeniusSq_negBlock_le {p q m : ℕ} (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    frobeniusSq (negBlock X) ≤ frobeniusSq X := by
  unfold frobeniusSq negBlock
  rw [Fintype.sum_sum_type]
  simp only [Matrix.of_apply]
  have hpos : 0 ≤ ∑ a : Fin p, ∑ j : Fin m, Complex.normSq (X (Sum.inl a) j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  linarith
/-- **Kudla-Millson determinant Schwartz function** `(2π)^m det(X_-ᴴ X_-) φ₀(X; τ, I_{p+q})`. -/
noncomputable def kudlaMillsonDetSchwartz (p q m : ℕ) (U V : Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : ℂ :=
  ((2 : ℂ) * Real.pi) ^ m * (negGram X).det * siegelKudlaGaussian p q U V 1 X
/-- **Kudla-Millson Thom-Laguerre Schwartz function** `det(2π X_-ᴴ X_- - I_m) φ₀(X; τ, I_{p+q})`. -/
noncomputable def kudlaMillsonThomSchwartz (p q m : ℕ) (U V : Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : ℂ :=
  (((2 : ℂ) * Real.pi) • negGram X - 1).det * siegelKudlaGaussian p q U V 1 X
/-- **Kudla-Millson degree-`2d` trace-weighted Schwartz function** `(tr(X_-ᴴ X_-))^d φ₀`. -/
noncomputable def kudlaMillsonTraceSchwartz (p q d : ℕ) {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : ℂ :=
  Matrix.trace (negGram X) ^ d * siegelKudlaGaussian p q U V 1 X
/-- Exact `K_∞ = U(p) × U(q)`-invariance of all three Kudla-Millson Schwartz test functions. -/
theorem kudlaMillson_maximalCompact_invariant (p q m d : ℕ) (U V : Matrix (Fin m) (Fin m) ℂ)
    (k : maximalCompactSubgroup p q) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    kudlaMillsonDetSchwartz p q m U V (k.1.val * X) = kudlaMillsonDetSchwartz p q m U V X ∧
      kudlaMillsonThomSchwartz p q m U V (k.1.val * X) = kudlaMillsonThomSchwartz p q m U V X ∧
      kudlaMillsonTraceSchwartz p q d U V (k.1.val * X) = kudlaMillsonTraceSchwartz p q d U V X :=
        by
  refine ⟨?_, ?_, ?_⟩
  · unfold kudlaMillsonDetSchwartz
    rw [negGram_maximalCompact_mul, siegelKudlaGaussian_maximalCompact_mul]
  · unfold kudlaMillsonThomSchwartz
    rw [negGram_maximalCompact_mul, siegelKudlaGaussian_maximalCompact_mul]
  · unfold kudlaMillsonTraceSchwartz
    rw [negGram_maximalCompact_mul, siegelKudlaGaussian_maximalCompact_mul]
/-- Right `GL_m(ℂ)` weight transformation `det(negGram (X * A)) = |det A|² det(negGram X)`. -/
theorem det_negGram_mul_right {p q m : ℕ}
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    (negGram (X * A)).det = (Complex.normSq A.det : ℂ) * (negGram X).det := by
  rw [negGram_mul_right, det_mul, det_mul, det_conjTranspose, Complex.star_def]
  calc starRingEnd ℂ A.det * (negGram X).det * A.det
      = (A.det * starRingEnd ℂ A.det) * (negGram X).det := by ring
    _ = (Complex.normSq A.det : ℂ) * (negGram X).det := by rw [Complex.mul_conj]
/-- Evaluation of `kudlaMillsonDetSchwartz` and `kudlaMillsonThomSchwartz` when `negBlock X = 0`. -/
theorem kudlaMillson_on_positive_subspace (p q m : ℕ)
    (U V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    {X : Matrix (Fin p ⊕ Fin q) (Fin (m + 1)) ℂ} (hX : negBlock X = 0) :
    kudlaMillsonDetSchwartz p q (m + 1) U V X = 0 ∧
      kudlaMillsonThomSchwartz p q (m + 1) U V X =
        (-1 : ℂ) ^ (m + 1) * siegelKudlaGaussian p q U V 1 X := by
  have hng : negGram X = 0 := by
    unfold negGram
    rw [hX, conjTranspose_zero, Matrix.zero_mul]
  refine ⟨?_, ?_⟩
  · unfold kudlaMillsonDetSchwartz
    rw [hng, det_zero, mul_zero, zero_mul]
  · unfold kudlaMillsonThomSchwartz
    rw [hng, smul_zero, zero_sub, det_neg, det_one, Fintype.card_fin, mul_one]
/-- Rapid polynomial-times-Gaussian Schwartz decay of `kudlaMillsonTraceSchwartz`. -/
theorem norm_kudlaMillsonTraceSchwartz_le (p q d : ℕ) {m : ℕ}
    {U V : Matrix (Fin m) (Fin m) ℂ} (hU : U.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hV : ∀ y : Fin m → ℂ, c * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (V *ᵥ y)).re)
    (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    ‖kudlaMillsonTraceSchwartz p q d U V X‖ ≤
      (d.factorial : ℝ) * ((Real.pi * c / 2)⁻¹) ^ d *
        Real.exp (-(Real.pi * c / 2) * frobeniusSq X) := by
  unfold kudlaMillsonTraceSchwartz
  rw [norm_mul, norm_pow, trace_negGram_eq_frobeniusSq, Complex.norm_real,
    Real.norm_of_nonneg (frobeniusSq_nonneg _)]
  have hgauss := norm_siegelKudlaGaussian_base_le p q hU c hV X
  have ht_nonneg : 0 ≤ frobeniusSq X := frobeniusSq_nonneg X
  set α : ℝ := Real.pi * c / 2
  have hα : 0 < α := by
    dsimp only [α]
    positivity
  have hpow1 : frobeniusSq (negBlock X) ^ d ≤ frobeniusSq X ^ d :=
    pow_le_pow_left₀ (frobeniusSq_nonneg _) (frobeniusSq_negBlock_le X) d
  have hfact_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hexp_bound :=
    Real.pow_div_factorial_le_exp (α * frobeniusSq X) (mul_nonneg hα.le ht_nonneg) d
  have hpoly : frobeniusSq X ^ d ≤ (d.factorial : ℝ) * (α⁻¹) ^ d * Real.exp (α * frobeniusSq X) :=
    by
    have hmul1 : (α * frobeniusSq X) ^ d ≤ (d.factorial : ℝ) * Real.exp (α * frobeniusSq X) := by
      linarith [(div_le_iff₀ hfact_pos).mp hexp_bound]
    have hα_inv : (α⁻¹) ^ d * α ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ hα.ne', one_pow]
    calc frobeniusSq X ^ d = ((α⁻¹) ^ d * α ^ d) * frobeniusSq X ^ d := by rw [hα_inv, one_mul]
      _ = (α⁻¹) ^ d * (α * frobeniusSq X) ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ (α⁻¹) ^ d * ((d.factorial : ℝ) * Real.exp (α * frobeniusSq X)) :=
          mul_le_mul_of_nonneg_left hmul1 (pow_nonneg (inv_nonneg.mpr hα.le) d)
      _ = (d.factorial : ℝ) * (α⁻¹) ^ d * Real.exp (α * frobeniusSq X) := by ring
  calc frobeniusSq (negBlock X) ^ d * ‖siegelKudlaGaussian p q U V 1 X‖
      ≤ frobeniusSq X ^ d * Real.exp (-Real.pi * c * frobeniusSq X) :=
          mul_le_mul hpow1 hgauss (norm_nonneg _) (pow_nonneg ht_nonneg d)
    _ ≤ ((d.factorial : ℝ) * (α⁻¹) ^ d * Real.exp (α * frobeniusSq X)) *
          Real.exp (-Real.pi * c * frobeniusSq X) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = (d.factorial : ℝ) * (α⁻¹) ^ d *
          (Real.exp (α * frobeniusSq X) * Real.exp (-Real.pi * c * frobeniusSq X)) := by ring
    _ = (d.factorial : ℝ) * (α⁻¹) ^ d * Real.exp (-α * frobeniusSq X) := by
          rw [← Real.exp_add]
          congr 2
          dsimp only [α]
          ring

/-! ### 4. Archimedean Weil Representation on the Siegel Parabolic of `U(m, m) × U(p, q)` -/

/-- Archimedean Weil unipotent translation `ω(n(B)) Φ(X) = exp(π i tr(B (X, X)_{p,q})) Φ(X)`. -/
noncomputable def weilTranslate (p q : ℕ) {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi : ℂ) * Matrix.trace (B * gramMatrix p q X)) * Φ X
/-- Identity law `weilTranslate p q 0 Φ = Φ`. -/
@[scoped simp] theorem weilTranslate_zero (p q : ℕ) {m : ℕ}
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) : weilTranslate p q 0 Φ = Φ := by
  ext X
  unfold weilTranslate
  simp only [Matrix.zero_mul, trace_zero, mul_zero, Complex.exp_zero, one_mul]
/-- Additive cocycle law `weilTranslate (B₁ + B₂) Φ = weilTranslate B₁ (weilTranslate B₂ Φ)`. -/
theorem weilTranslate_add (p q : ℕ) {m : ℕ} (B₁ B₂ : Matrix (Fin m) (Fin m) ℂ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) :
    weilTranslate p q (B₁ + B₂) Φ = weilTranslate p q B₁ (weilTranslate p q B₂ Φ) := by
  ext X
  unfold weilTranslate
  rw [Matrix.add_mul, trace_add, mul_add, Complex.exp_add, mul_assoc]
/-- Pointwise isometric norm preservation `‖weilTranslate p q B Φ X‖ = ‖Φ X‖` for Hermitian `B`. -/
theorem norm_weilTranslate (p q : ℕ) {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    ‖weilTranslate p q B Φ X‖ = ‖Φ X‖ := by
  unfold weilTranslate
  rw [norm_mul, Complex.norm_exp]
  have him := im_trace_mul_eq_zero_of_isHermitian hB (isHermitian_gramMatrix p q X)
  have hre : (Complex.I * (Real.pi : ℂ) * Matrix.trace (B * gramMatrix p q X)).re = 0 := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, him]
    ring
  rw [hre, Real.exp_zero, one_mul]
/-- Archimedean Weil Levi scaling `ω(m(A)) Φ(X) = χ(A) ‖det A‖^{p+q} Φ(X A)`. -/
noncomputable def weilLevi (p q : ℕ) {m : ℕ} (χ : GL (Fin m) ℂ →* ℂˣ) (A : GL (Fin m) ℂ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : ℂ :=
  (χ A : ℂ) * (‖A.val.det‖ : ℂ) ^ (p + q) * Φ (X * A.val)
/-- Real-exponent identity `‖det A‖^{p+q} = (‖det A‖ ^ (p + q : ℝ) : ℂ)` in `weilLevi`. -/
theorem weilLevi_eq_rpow (p q : ℕ) {m : ℕ} (χ : GL (Fin m) ℂ →* ℂˣ) (A : GL (Fin m) ℂ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) :
    weilLevi p q χ A Φ X =
      (χ A : ℂ) * ((‖A.val.det‖ ^ ((p + q : ℕ) : ℝ) : ℝ) : ℂ) * Φ (X * A.val) := by
  unfold weilLevi
  rw [Real.rpow_natCast, Complex.ofReal_pow]
/-- Identity law `weilLevi p q χ 1 Φ = Φ`. -/
@[scoped simp] theorem weilLevi_one (p q : ℕ) {m : ℕ} (χ : GL (Fin m) ℂ →* ℂˣ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) : weilLevi p q χ 1 Φ = Φ := by
  ext X
  unfold weilLevi
  simp only [map_one, Units.val_one, det_one, norm_one, Complex.ofReal_one, one_pow, mul_one,
    Matrix.mul_one, one_mul]
/-- Multiplicative cocycle law `weilLevi (A₁ * A₂) Φ = weilLevi A₁ (weilLevi A₂ Φ)`. -/
theorem weilLevi_mul (p q : ℕ) {m : ℕ} (χ : GL (Fin m) ℂ →* ℂˣ) (A₁ A₂ : GL (Fin m) ℂ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) :
    weilLevi p q χ (A₁ * A₂) Φ = weilLevi p q χ A₁ (weilLevi p q χ A₂ Φ) := by
  ext X
  unfold weilLevi
  simp only [map_mul, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul, mul_pow,
    Matrix.mul_assoc]
  ring
private lemma trace_conj_cycle {m : ℕ} (A B G : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.trace (B * (Aᴴ * G * A)) = Matrix.trace (A * B * Aᴴ * G) := by
  calc Matrix.trace (B * (Aᴴ * G * A))
      = Matrix.trace ((B * (Aᴴ * G)) * A) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (A * (B * (Aᴴ * G))) := Matrix.trace_mul_comm _ A
    _ = Matrix.trace (A * B * Aᴴ * G) := by simp only [Matrix.mul_assoc]
/-- Exact semidirect Siegel-parabolic conjugation law
`weilLevi A (weilTranslate B (weilLevi A⁻¹ Φ)) = weilTranslate (A * B * Aᴴ) Φ`. -/
theorem weilLevi_weilTranslate_conj (p q : ℕ) {m : ℕ} (χ : GL (Fin m) ℂ →* ℂˣ)
    (A : GL (Fin m) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) :
    weilLevi p q χ A (weilTranslate p q B (weilLevi p q χ A⁻¹ Φ)) =
      weilTranslate p q (A.val * B * A.valᴴ) Φ := by
  ext X
  change (χ A : ℂ) * (‖A.val.det‖ : ℂ) ^ (p + q) *
      (Complex.exp (Complex.I * (Real.pi : ℂ) * Matrix.trace (B * gramMatrix p q (X * A.val))) *
        ((χ A⁻¹ : ℂ) * (‖(A⁻¹ : GL (Fin m) ℂ).val.det‖ : ℂ) ^ (p + q) *
          Φ (X * A.val * (A⁻¹ : GL (Fin m) ℂ).val))) =
    Complex.exp (Complex.I * (Real.pi : ℂ) *
      Matrix.trace (A.val * B * A.valᴴ * gramMatrix p q X)) * Φ X
  have hXA : X * A.val * (A⁻¹ : GL (Fin m) ℂ).val = X := by
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hchi : (χ A : ℂ) * (χ A⁻¹ : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hdet1 : A.val.det * (A⁻¹ : GL (Fin m) ℂ).val.det = 1 := by
    rw [← det_mul, Units.mul_inv, det_one]
  have hnorm : ((‖A.val.det‖ : ℂ) ^ (p + q)) *
      ((‖(A⁻¹ : GL (Fin m) ℂ).val.det‖ : ℂ) ^ (p + q)) = 1 := by
    rw [← mul_pow, ← Complex.ofReal_mul, ← norm_mul, hdet1, norm_one, Complex.ofReal_one, one_pow]
  rw [hXA, gramMatrix_mul_right, trace_conj_cycle]
  calc (χ A : ℂ) * (‖A.val.det‖ : ℂ) ^ (p + q) *
        (Complex.exp (Complex.I * (Real.pi : ℂ) *
          Matrix.trace (A.val * B * A.valᴴ * gramMatrix p q X)) *
          ((χ A⁻¹ : ℂ) * (‖(A⁻¹ : GL (Fin m) ℂ).val.det‖ : ℂ) ^ (p + q) * Φ X))
      = ((χ A : ℂ) * (χ A⁻¹ : ℂ)) *
          (((‖A.val.det‖ : ℂ) ^ (p + q)) * ((‖(A⁻¹ : GL (Fin m) ℂ).val.det‖ : ℂ) ^ (p + q))) *
          (Complex.exp (Complex.I * (Real.pi : ℂ) *
            Matrix.trace (A.val * B * A.valᴴ * gramMatrix p q X)) * Φ X) := by ring
    _ = Complex.exp (Complex.I * (Real.pi : ℂ) *
          Matrix.trace (A.val * B * A.valᴴ * gramMatrix p q X)) * Φ X := by
          rw [hchi, hnorm, one_mul, one_mul]
/-- Dual-pair unitary action `(ω(h) Φ)(X) = Φ(h⁻¹ X)` for `h ∈ U(p, q)`. -/
def weilUnitary (p q : ℕ) {m : ℕ} (h : UnitarySimilitude.U (signatureMatrix p q))
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : ℂ :=
  Φ ((h⁻¹).1.val * X)
/-- Identity law `weilUnitary p q 1 Φ = Φ`. -/
@[scoped simp] theorem weilUnitary_one (p q : ℕ) {m : ℕ}
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) : weilUnitary p q 1 Φ = Φ := by
  ext X
  unfold weilUnitary
  simp only [inv_one, Subgroup.coe_one, Units.val_one, Matrix.one_mul]
/-- Left group action law `weilUnitary (h₁ * h₂) Φ = weilUnitary h₁ (weilUnitary h₂ Φ)`. -/
theorem weilUnitary_mul (p q : ℕ) {m : ℕ} (h₁ h₂ : UnitarySimilitude.U (signatureMatrix p q))
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) :
    weilUnitary p q (h₁ * h₂) Φ = weilUnitary p q h₁ (weilUnitary p q h₂ Φ) := by
  ext X
  unfold weilUnitary
  rw [sub_mul_inv_val h₁ h₂, Matrix.mul_assoc]
/-- **Howe dual-pair commutation**: `weilUnitary p q h` commutes with `weilTranslate` and
`weilLevi`. -/
theorem weilUnitary_commutes_parabolic (p q : ℕ) {m : ℕ}
    (h : UnitarySimilitude.U (signatureMatrix p q))
    (χ : GL (Fin m) ℂ →* ℂˣ) (A : GL (Fin m) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (Φ : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ → ℂ) :
    weilUnitary p q h (weilTranslate p q B Φ) = weilTranslate p q B (weilUnitary p q h Φ) ∧
      weilUnitary p q h (weilLevi p q χ A Φ) = weilLevi p q χ A (weilUnitary p q h Φ) := by
  refine ⟨?_, ?_⟩
  · ext X
    unfold weilUnitary weilTranslate
    rw [gramMatrix_unitary_mul p q h⁻¹ X]
  · ext X
    unfold weilUnitary weilLevi
    rw [Matrix.mul_assoc]
/-- Action of `weilTranslate`, `weilLevi`, and `weilUnitary` on `siegelKudlaGaussian`. -/
theorem weil_siegelKudlaGaussian_laws (p q : ℕ) {m : ℕ}
    (χ : GL (Fin m) ℂ →* ℂˣ) (A : GL (Fin m) ℂ) (B U V : Matrix (Fin m) (Fin m) ℂ)
    (g h : UnitarySimilitude.U (signatureMatrix p q)) :
    weilTranslate p q B (siegelKudlaGaussian p q U V (cosetMajorant p q h)) =
        siegelKudlaGaussian p q (B + U) V (cosetMajorant p q h) ∧
      weilLevi p q χ A (siegelKudlaGaussian p q U V (cosetMajorant p q h)) =
        (fun X ↦ (χ A : ℂ) * (‖A.val.det‖ : ℂ) ^ (p + q) *
          siegelKudlaGaussian p q (A.val * U * A.valᴴ) (A.val * V * A.valᴴ)
            (cosetMajorant p q h) X) ∧
      weilUnitary p q g (siegelKudlaGaussian p q U V (cosetMajorant p q h)) =
        siegelKudlaGaussian p q U V (cosetMajorant p q (g * h)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext X
    unfold weilTranslate siegelKudlaGaussian
    rw [← Complex.exp_add, Matrix.add_mul, trace_add]
    congr 1
    ring
  · ext X
    unfold weilLevi siegelKudlaGaussian
    congr 1
    congr 1
    rw [gramMatrix_mul_right, majorantGram_mul_right, trace_conj_cycle, trace_conj_cycle]
  · ext X
    unfold weilUnitary siegelKudlaGaussian
    rw [gramMatrix_unitary_mul p q g⁻¹ X]
    have hmg : majorantGram (cosetMajorant p q h) ((g⁻¹).1.val * X) =
        majorantGram (cosetMajorant p q (g * h)) X := by
      unfold majorantGram cosetMajorant
      rw [sub_mul_inv_val g h, conjTranspose_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hmg]

/-! ### 5. Isotropic-Ray Sharpness and Concrete General-Rank Kernel Points -/

/-- Canonical non-zero isotropic vector `v₀ = e_{+,0} + e_{-,0}` in signature `(p + 1, q + 1)`. -/
def isotropicRayVec (p q : ℕ) : Fin (p + 1) ⊕ Fin (q + 1) → ℂ := fun i ↦
  match i with
  | Sum.inl a => if a = 0 then 1 else 0
  | Sum.inr b => if b = 0 then 1 else 0
/-- Scaled rank-`1` isotropic `(m + 1)`-tuple `X(t) = [t · v₀, 0, …, 0]`. -/
def isotropicTuple (p q m : ℕ) (t : ℝ) :
    Matrix (Fin (p + 1) ⊕ Fin (q + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then (t : ℂ) * isotropicRayVec p q i else 0
private lemma sum_col0_normSq {r m : ℕ} (t : ℝ) :
    (∑ a : Fin (r + 1), ∑ j : Fin (m + 1),
      Complex.normSq (if j = 0 then (t : ℂ) * (if a = 0 then (1 : ℂ) else 0) else 0)) = t ^ 2 := by
  have hcol : ∀ a : Fin (r + 1),
      (∑ j : Fin (m + 1),
        Complex.normSq (if j = 0 then (t : ℂ) * (if a = 0 then (1 : ℂ) else 0) else 0)) =
      if a = 0 then t ^ 2 else 0 := by
    intro a
    rw [Finset.sum_eq_single 0]
    · by_cases ha : a = 0
      · subst ha
        simp only [↓reduceIte, mul_one, Complex.normSq_ofReal]
        ring
      · simp only [ha, ↓reduceIte, mul_zero, map_zero]
    · intro j _ hj
      simp only [hj, ↓reduceIte, map_zero]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  simp only [hcol, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- `isotropicTuple p q m t` satisfies `frobeniusSq (isotropicTuple p q m t) = 2 t²`. -/
theorem frobeniusSq_isotropicTuple (p q m : ℕ) (t : ℝ) :
    frobeniusSq (isotropicTuple p q m t) = 2 * t ^ 2 := by
  unfold frobeniusSq isotropicTuple isotropicRayVec
  rw [Fintype.sum_sum_type]
  simp only [Matrix.of_apply, sum_col0_normSq]
  ring
/-- `isotropicTuple p q m t` has identically zero indefinite Gram matrix `(X(t), X(t)) = 0`. -/
@[scoped simp] theorem gramMatrix_isotropicTuple (p q m : ℕ) (t : ℝ) :
    gramMatrix (p + 1) (q + 1) (isotropicTuple p q m t) = 0 := by
  ext j₁ j₂
  rw [gramMatrix_apply, hermitianInner_eq_pos_sub_neg, Matrix.zero_apply]
  unfold isotropicTuple isotropicRayVec
  simp only [Matrix.of_apply]
  by_cases hj₁ : j₁ = 0
  · subst hj₁
    by_cases hj₂ : j₂ = 0
    · subst hj₂
      simp only [↓reduceIte]
      have hpos : (∑ a : Fin (p + 1),
          star ((t : ℂ) * if a = 0 then 1 else 0) * ((t : ℂ) * if a = 0 then 1 else 0)) =
          star (t : ℂ) * (t : ℂ) := by
        rw [Finset.sum_eq_single 0]
        · simp only [↓reduceIte, mul_one]
        · intro a _ ha
          simp only [ha, ↓reduceIte, mul_zero]
        · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
      have hneg : (∑ b : Fin (q + 1),
          star ((t : ℂ) * if b = 0 then 1 else 0) * ((t : ℂ) * if b = 0 then 1 else 0)) =
          star (t : ℂ) * (t : ℂ) := by
        rw [Finset.sum_eq_single 0]
        · simp only [↓reduceIte, mul_one]
        · intro b _ hb
          simp only [hb, ↓reduceIte, mul_zero]
        · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
      rw [hpos, hneg, sub_self]
    · simp only [↓reduceIte, hj₂, mul_zero, Finset.sum_const_zero, sub_self]
  · simp only [hj₁, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero, sub_self]
/-- **Sharpness of majorant decay in indefinite signature `(p + 1, q + 1)`**: along the isotropic
ray `isotropicTuple p q m t`, the unmajorized oscillatory factor is identically `1` for all
`t ∈ ℝ`, whereas `siegelKudlaGaussian` equals `exp(-2 π v t²)` and is `< 1` for all `t ≠ 0`. -/
theorem sharpness_isotropicRay_oscillatory_vs_majorant (p q m : ℕ)
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hU : U.IsHermitian)
    {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) *
        Matrix.trace (U * gramMatrix (p + 1) (q + 1) (isotropicTuple p q m t))) = 1 ∧
      ‖siegelKudlaGaussian (p + 1) (q + 1) U
          ((v : ℂ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) 1
          (isotropicTuple p q m t)‖ = Real.exp (-2 * Real.pi * v * t ^ 2) ∧
      (t ≠ 0 →
        ‖siegelKudlaGaussian (p + 1) (q + 1) U
          ((v : ℂ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) 1
          (isotropicTuple p q m t)‖ < 1) := by
  have hosc : Complex.exp (Complex.I * (Real.pi : ℂ) *
      Matrix.trace (U * gramMatrix (p + 1) (q + 1) (isotropicTuple p q m t))) = 1 := by
    rw [gramMatrix_isotropicTuple, Matrix.mul_zero, trace_zero, mul_zero, Complex.exp_zero]
  have hnorm : ‖siegelKudlaGaussian (p + 1) (q + 1) U
      ((v : ℂ) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) 1
      (isotropicTuple p q m t)‖ = Real.exp (-2 * Real.pi * v * t ^ 2) := by
    rw [norm_siegelKudlaGaussian (p + 1) (q + 1) hU _ 1 (isotropicTuple p q m t),
      Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_majorantGram_one,
      frobeniusSq_isotropicTuple]
    congr 1
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    ring
  refine ⟨hosc, hnorm, fun ht ↦ ?_⟩
  rw [hnorm, Real.exp_lt_one_iff]
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hpos : 0 < 2 * Real.pi * v * t ^ 2 := by positivity
  linarith
/-- Archimedean Siegel-majorant configuration recording period components `(U, V) ∈ M_m(ℂ)²`
and a symmetric-space majorant matrix `R ∈ M_{p+q}(ℂ)`. -/
structure SiegelMajorantSpace (p q m : ℕ) where
  /-- Hermitian real part `U ∈ M_m(ℂ)` of the period matrix `τ = U + i V`. -/
  realPeriod : Matrix (Fin m) (Fin m) ℂ
  /-- Positive-definite imaginary part `V ∈ M_m(ℂ)` of `τ = U + i V`. -/
  imagPeriod : Matrix (Fin m) (Fin m) ℂ
  /-- Symmetric-space majorant matrix `R ∈ M_{p+q}(ℂ)`. -/
  majorant : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ
/-- Evaluate `siegelKudlaGaussian` at a `SiegelMajorantSpace p q m` configuration. -/
noncomputable def evalSiegelMajorantGaussian {p q m : ℕ}
    (S : SiegelMajorantSpace p q m) (X : Matrix (Fin p ⊕ Fin q) (Fin m) ℂ) : ℂ :=
  siegelKudlaGaussian p q S.realPeriod S.imagPeriod S.majorant X
/-- Closed `0`-binder Picard-rank `(p, q) = (2, 1)`, genus `m = 2` kernel configuration. -/
def picardSiegelMajorantSpace : SiegelMajorantSpace 2 1 2 where
  realPeriod := 1
  imagPeriod := (2 : ℂ) • 1
  majorant := 1
/-- Closed `0`-binder split-signature `(p, q) = (2, 2)`, genus `m = 2` kernel configuration. -/
def splitSiegelMajorantSpace : SiegelMajorantSpace 2 2 2 where
  realPeriod := (3 : ℂ) • 1
  imagPeriod := 1
  majorant := 1
/-- Both ground configurations satisfy `IsHermitianUpperHalf` and normalize to `1` at `0`. -/
theorem ground_siegelMajorantSpace_properties :
    IsHermitianUpperHalf picardSiegelMajorantSpace.realPeriod
        picardSiegelMajorantSpace.imagPeriod ∧
      IsHermitianUpperHalf splitSiegelMajorantSpace.realPeriod
        splitSiegelMajorantSpace.imagPeriod ∧
      evalSiegelMajorantGaussian picardSiegelMajorantSpace 0 = 1 ∧
      evalSiegelMajorantGaussian splitSiegelMajorantSpace 0 = 1 :=
  ⟨isHermitianUpperHalf_one_two, isHermitianUpperHalf_three_one,
    siegelKudlaGaussian_zero 2 1 _ _ _, siegelKudlaGaussian_zero 2 2 _ _ _⟩

end NumberTheory.Automorphic.IndefiniteHermitianTheta
