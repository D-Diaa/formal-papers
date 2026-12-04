module

public import PaperLib.NumberTheory.Automorphic.LocalRepresentationDensity
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Hermitian Siegel Tube Domain, Unitary Automorphy, and Shimura Fourier Coefficients

Classical Braun-Shimura-Ikeda theory of the degree-`m` (`m ≥ 2`) Hermitian Siegel tube domain
`ℋ_m = {Z = X + i Y ∈ M_m(ℂ) : Xᴴ = X, Yᴴ = Y, PosDef Y}` for `U(m, m)` and the Fourier expansion
of Hermitian Siegel Eisenstein series: Cartesian decomposition, Cayley bijection onto the bounded
Hermitian matrix ball, `U(m, m)` automorphy cocycle and determinant power laws, dual Hermitian
lattice characters and orthogonality, Shimura archimedean Gamma factors, holomorphic
Whittaker-Shimura collapse, Koecher Siegel-set decay, and sharpness counterexamples.

## References
* G. Shimura (1997), *Euler Products and Eisenstein Series*, CBMS Reg. Conf. Ser. Math. 93,
  American Mathematical Society, Chapters 16-19.
* T. Ikeda (2008), *On the lifting of Hermitian modular forms*, Compos. Math. 144, 1107-1154.
* H. Braun (1949), *Hermitian modular functions*, Amer. J. Math. 71, 809-844.
-/
@[expose] public section

open Complex Finset Matrix
open scoped ComplexOrder

namespace NumberTheory.Automorphic

/-! ### 1. Hermitian Cartesian Decomposition and the Unitary Tube Domain -/

/-- Hermitian real part `(1 / 2) • (Z + Zᴴ)` of a complex `m × m` matrix `Z`. -/
noncomputable def hermitianRealPart {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  ((2 : ℂ)⁻¹) • (Z + Zᴴ)
/-- Hermitian imaginary part `(-I / 2) • (Z - Zᴴ)` of a complex `m × m` matrix `Z`. -/
noncomputable def hermitianImagPart {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  (-Complex.I / 2) • (Z - Zᴴ)
private lemma two_I_mul_neg_I_div_two : (2 * Complex.I) * (-Complex.I / 2) = 1 := by
  linear_combination -Complex.I_sq
/-- For every complex matrix `Z`, `hermitianRealPart Z` is Hermitian. -/
theorem isHermitian_hermitianRealPart {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    (hermitianRealPart Z).IsHermitian := by
  rw [Matrix.IsHermitian, hermitianRealPart, conjTranspose_smul, conjTranspose_add,
    conjTranspose_conjTranspose, add_comm, show star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ by simp]
/-- For every complex matrix `Z`, `hermitianImagPart Z` is Hermitian. -/
theorem isHermitian_hermitianImagPart {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    (hermitianImagPart Z).IsHermitian := by
  have hstar : star (-Complex.I / 2) = Complex.I / 2 := by simp [div_eq_mul_inv]
  rw [Matrix.IsHermitian, hermitianImagPart, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose, hstar]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring
/-- Cartesian reconstruction `Z = hermitianRealPart Z + I • hermitianImagPart Z`. -/
@[scoped simp] theorem hermitianRealPart_add_I_smul_hermitianImagPart {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    hermitianRealPart Z + Complex.I • hermitianImagPart Z = Z := by
  have hI : Complex.I * (-Complex.I / 2) = (2 : ℂ)⁻¹ := by
    linear_combination -(2 : ℂ)⁻¹ * Complex.I_sq
  ext i j
  simp only [hermitianRealPart, hermitianImagPart, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, ← mul_assoc, hI]
  ring
/-- Recovery of `X` as `hermitianRealPart (X + I • Y)` when `X` and `Y` are Hermitian. -/
theorem hermitianRealPart_of_isHermitian {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hermitianRealPart (X + Complex.I • Y) = X := by
  rw [hermitianRealPart, conjTranspose_add, conjTranspose_smul, hX.eq, hY.eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Complex.star_def, Complex.conj_I, smul_eq_mul]
  ring
/-- Recovery of `Y` as `hermitianImagPart (X + I • Y)` when `X` and `Y` are Hermitian. -/
theorem hermitianImagPart_of_isHermitian {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hermitianImagPart (X + Complex.I • Y) = Y := by
  rw [hermitianImagPart, conjTranspose_add, conjTranspose_smul, hX.eq, hY.eq]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Complex.star_def,
    Complex.conj_I, smul_eq_mul]
  linear_combination -Y i j * Complex.I_sq
/-- The Hermitian imaginary part of `I • 1` is the identity matrix `1`. -/
@[scoped simp] theorem hermitianImagPart_I_smul_one (m : ℕ) :
    hermitianImagPart (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 := by
  simpa using hermitianImagPart_of_isHermitian
    (Matrix.isHermitian_zero : (0 : Matrix (Fin m) (Fin m) ℂ).IsHermitian) Matrix.isHermitian_one
/-- Linearity of `hermitianImagPart` under matrix addition. -/
theorem hermitianImagPart_add {m : ℕ} (Z₁ Z₂ : Matrix (Fin m) (Fin m) ℂ) :
    hermitianImagPart (Z₁ + Z₂) = hermitianImagPart Z₁ + hermitianImagPart Z₂ := by
  ext i j
  simp only [hermitianImagPart, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    conjTranspose_apply, star_add, smul_eq_mul]
  ring
/-- Shifting `Z` by a Hermitian matrix `S` leaves `hermitianImagPart` unchanged. -/
theorem hermitianImagPart_add_of_isHermitian {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ)
    {S : Matrix (Fin m) (Fin m) ℂ} (hS : S.IsHermitian) :
    hermitianImagPart (Z + S) = hermitianImagPart Z := by
  have hS0 : hermitianImagPart S = 0 := by rw [hermitianImagPart, hS.eq, sub_self, smul_zero]
  rw [hermitianImagPart_add, hS0, add_zero]
/-- Shifting `Z` by a Hermitian matrix `S` translates `hermitianRealPart` by `S`. -/
theorem hermitianRealPart_add_of_isHermitian {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ)
    {S : Matrix (Fin m) (Fin m) ℂ} (hS : S.IsHermitian) :
    hermitianRealPart (Z + S) = hermitianRealPart Z + S := by
  ext i j
  have hSij : (Sᴴ) i j = S i j := congrFun (congrFun hS.eq i) j
  simp only [hermitianRealPart, Matrix.add_apply, Matrix.smul_apply, conjTranspose_add,
    hSij, smul_eq_mul]
  ring
/-- Equivariance of `hermitianImagPart` under `gᴴ * Z * g` congruence. -/
theorem hermitianImagPart_conjTranspose_mul_mul {m : ℕ} (g Z : Matrix (Fin m) (Fin m) ℂ) :
    hermitianImagPart (gᴴ * Z * g) = gᴴ * hermitianImagPart Z * g := by
  have hconj : (gᴴ * Z * g)ᴴ = gᴴ * Zᴴ * g := by simp [Matrix.mul_assoc]
  rw [hermitianImagPart, hermitianImagPart, hconj, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Matrix.mul_smul, Matrix.smul_mul]
/-- Degree-`m` Hermitian Siegel upper half-space `ℋ_m = {Z ∈ M_m(ℂ) | PosDef (Im Z)}`. -/
def hermitianTubeDomain (m : ℕ) : Set (Matrix (Fin m) (Fin m) ℂ) :=
  {Z | (hermitianImagPart Z).PosDef}
/-- Membership characterization for `hermitianTubeDomain`. -/
@[scoped simp] theorem mem_hermitianTubeDomain_iff {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ} :
    Z ∈ hermitianTubeDomain m ↔ (hermitianImagPart Z).PosDef :=
  Iff.rfl
/-- Cartesian characterization of `ℋ_m` as `Z = X + i Y` with `X, Y` Hermitian and `PosDef Y`. -/
theorem mem_hermitianTubeDomain_iff_exists_decomp {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ} :
    Z ∈ hermitianTubeDomain m ↔ ∃ X Y : Matrix (Fin m) (Fin m) ℂ,
      X.IsHermitian ∧ Y.IsHermitian ∧ Y.PosDef ∧ Z = X + Complex.I • Y := by
  refine ⟨fun hZ ↦ ⟨hermitianRealPart Z, hermitianImagPart Z, isHermitian_hermitianRealPart Z,
    isHermitian_hermitianImagPart Z, hZ,
    (hermitianRealPart_add_I_smul_hermitianImagPart Z).symm⟩, ?_⟩
  rintro ⟨X, Y, hX, hY, hYpos, rfl⟩
  rwa [mem_hermitianTubeDomain_iff, hermitianImagPart_of_isHermitian hX hY]
/-- The base point `i I_m` lies in the Hermitian Siegel tube domain `ℋ_m`. -/
theorem I_smul_one_mem_hermitianTubeDomain (m : ℕ) :
    Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ) ∈ hermitianTubeDomain m := by
  rw [mem_hermitianTubeDomain_iff, hermitianImagPart_I_smul_one]
  exact Matrix.PosDef.one
/-- General-rank diagonal tube-domain point `X + i diag(d)` for Hermitian `X` and positive `d`. -/
theorem add_I_smul_diagonal_mem_hermitianTubeDomain {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.IsHermitian) {d : Fin m → ℝ} (hd : ∀ j, 0 < d j) :
    X + Complex.I • Matrix.diagonal (fun j ↦ (d j : ℂ)) ∈ hermitianTubeDomain m := by
  have hY : (Matrix.diagonal (fun j ↦ (d j : ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, diagonal_conjTranspose]
    exact congrArg Matrix.diagonal (funext fun j ↦ Complex.conj_ofReal (d j))
  rw [mem_hermitianTubeDomain_iff, hermitianImagPart_of_isHermitian hX hY]
  exact Matrix.PosDef.diagonal fun j ↦ Complex.zero_lt_real.mpr (hd j)
/-- Translation of `ℋ_m` by any Hermitian matrix `S` preserves `ℋ_m`. -/
theorem add_mem_hermitianTubeDomain_of_isHermitian {m : ℕ}
    {Z S : Matrix (Fin m) (Fin m) ℂ} (hZ : Z ∈ hermitianTubeDomain m) (hS : S.IsHermitian) :
    Z + S ∈ hermitianTubeDomain m := by
  rwa [mem_hermitianTubeDomain_iff, hermitianImagPart_add_of_isHermitian Z hS]
/-- Additive convexity cone closure of `ℋ_m`: if `Z₁, Z₂ ∈ ℋ_m`, then `Z₁ + Z₂ ∈ ℋ_m`. -/
theorem add_mem_hermitianTubeDomain {m : ℕ} {Z₁ Z₂ : Matrix (Fin m) (Fin m) ℂ}
    (hZ₁ : Z₁ ∈ hermitianTubeDomain m) (hZ₂ : Z₂ ∈ hermitianTubeDomain m) :
    Z₁ + Z₂ ∈ hermitianTubeDomain m := by
  rw [mem_hermitianTubeDomain_iff, hermitianImagPart_add]
  exact hZ₁.add hZ₂
/-- Congruence `gᴴ * Z * g` by an invertible matrix `g` preserves `ℋ_m`. -/
theorem conjTranspose_mul_mul_mem_hermitianTubeDomain {m : ℕ}
    {Z g : Matrix (Fin m) (Fin m) ℂ} (hZ : Z ∈ hermitianTubeDomain m) (hg : IsUnit g.det) :
    gᴴ * Z * g ∈ hermitianTubeDomain m := by
  rw [mem_hermitianTubeDomain_iff, hermitianImagPart_conjTranspose_mul_mul]
  refine hZ.conjTranspose_mul_mul_same fun u v huv ↦ ?_
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hg] using congrArg g⁻¹.mulVec huv
/-- The determinant of a Hermitian complex matrix equals the complex cast of its real part. -/
theorem det_eq_ofReal_re_of_isHermitian {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) : H.det = (H.det.re : ℂ) := by
  refine Complex.ext rfl ?_
  rw [hH.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_prod, Complex.ofReal_im]
/-- The real part of the determinant of a positive-definite complex matrix is strictly positive. -/
theorem re_det_pos_of_posDef {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.PosDef) :
    0 < Y.det.re := by
  rw [hY.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hY.eigenvalues_pos i
/-- A positive-definite complex matrix has nonzero determinant. -/
theorem det_ne_zero_of_posDef {m : ℕ} {Y : Matrix (Fin m) (Fin m) ℂ} (hY : Y.PosDef) :
    Y.det ≠ 0 := by
  intro hzero
  have hpos := re_det_pos_of_posDef hY
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-! ### 2. Bounded Symmetric Hermitian Matrix Ball and Cayley Transform -/

/-- The bounded symmetric Hermitian matrix ball `ℬ_m = {W ∈ M_m(ℂ) | PosDef (1 - Wᴴ * W)}`. -/
def hermitianMatrixBall (m : ℕ) : Set (Matrix (Fin m) (Fin m) ℂ) :=
  {W | (1 - Wᴴ * W).PosDef}
/-- Membership characterization for `hermitianMatrixBall`. -/
@[scoped simp] theorem mem_hermitianMatrixBall_iff {m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ} :
    W ∈ hermitianMatrixBall m ↔ (1 - Wᴴ * W).PosDef :=
  Iff.rfl
private lemma im_dotProduct_hermitian_eq_zero {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (v : Fin m → ℂ) : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
    conv_lhs =>
      rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hH.eq]
  exact Complex.conj_eq_iff_im.mp hconj
private lemma isUnit_det_of_mulVec_injective {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hinj : Function.Injective M.mulVec) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv0⟩
  exact hv_ne (hinj (by rw [hv0, Matrix.mulVec_zero]))
private lemma posDef_conj_nonsing_inv {m : ℕ} {Y M : Matrix (Fin m) (Fin m) ℂ}
    (hY : Y.PosDef) (hu : IsUnit M.det) : ((M⁻¹)ᴴ * Y * M⁻¹).PosDef := by
  refine hY.conjTranspose_mul_mul_same fun u v huv ↦ ?_
  simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu] using congrArg M.mulVec huv
/-- For `Z ∈ ℋ_m`, multiplication by `Z + i I_m` on `ℂ^m` is injective. -/
theorem mulVec_add_I_smul_one_injective {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) :
    Function.Injective (Z + Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec := by
  intro u w huw
  by_contra hne
  set v := u - w
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hzero : (Z + Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v = 0 := by
    rw [Matrix.mulVec_sub, huw, sub_self]
  have hZeq : Z + Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ) =
      hermitianRealPart Z + Complex.I • (hermitianImagPart Z + 1) := by
    conv_lhs => rw [← hermitianRealPart_add_I_smul_hermitianImagPart Z]
    rw [smul_add, add_assoc]
  have hdot : star v ⬝ᵥ ((hermitianRealPart Z +
      Complex.I • (hermitianImagPart Z + 1)) *ᵥ v) = 0 := by
    rw [← hZeq, hzero, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  have him := congrArg Complex.im hdot
  rw [Complex.add_im, im_dotProduct_hermitian_eq_zero (isHermitian_hermitianRealPart Z) v,
    zero_add, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.zero_im] at him
  have hpos : 0 < RCLike.re (star v ⬝ᵥ ((hermitianImagPart Z + 1) *ᵥ v)) :=
    (hZ.add Matrix.PosDef.one).re_dotProduct_pos hv_ne
  change 0 < (star v ⬝ᵥ ((hermitianImagPart Z + 1) *ᵥ v)).re at hpos
  linarith
/-- For `Z ∈ ℋ_m`, `det(Z + i I_m)` is a unit in `ℂ` (nonzero). -/
theorem isUnit_det_add_I_smul_one {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) :
    IsUnit (Z + Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)).det :=
  isUnit_det_of_mulVec_injective (mulVec_add_I_smul_one_injective hZ)
/-- Cayley transform `W = (Z - i I_m)(Z + i I_m)⁻¹` mapping `ℋ_m` into `ℬ_m`. -/
noncomputable def hermitianCayley {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  (Z - Complex.I • 1) * (Z + Complex.I • 1)⁻¹
/-- Inverse Cayley transform `Z = i (1 + W)(1 - W)⁻¹` mapping `ℬ_m` onto `ℋ_m`. -/
noncomputable def hermitianCayleyInv {m : ℕ} (W : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Complex.I • ((1 + W) * (1 - W)⁻¹)
private lemma hermitianCayley_eq_one_sub {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) :
    hermitianCayley Z = 1 - (2 * Complex.I) • (Z + Complex.I • 1)⁻¹ := by
  have hu := isUnit_det_add_I_smul_one hZ
  have hsplit : Z - Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ) =
      (Z + Complex.I • 1) - (2 * Complex.I) • 1 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hermitianCayley, hsplit, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hu,
    Matrix.smul_mul, Matrix.one_mul]
/-- Fundamental Cayley defect identity
`1 - Wᴴ * W = 4 • (((Z + i I_m)⁻¹)ᴴ * hermitianImagPart Z * (Z + i I_m)⁻¹)` for `Z ∈ ℋ_m`. -/
theorem one_sub_conjTranspose_mul_hermitianCayley {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) :
    1 - (hermitianCayley Z)ᴴ * hermitianCayley Z =
      (4 : ℂ) • (((Z + Complex.I • 1)⁻¹)ᴴ * hermitianImagPart Z * (Z + Complex.I • 1)⁻¹) := by
  have hu := isUnit_det_add_I_smul_one hZ
  set A := Z + Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)
  set R := A⁻¹
  have hAR : A * R = 1 := Matrix.mul_nonsing_inv A hu
  have hRAstar : Rᴴ * Aᴴ = 1 := by simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose hAR
  rw [hermitianCayley_eq_one_sub hZ]
  have hWstar : (1 - (2 * Complex.I) • R)ᴴ = 1 + (2 * Complex.I) • Rᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul]
    ext i j
    simp [Complex.conj_I, sub_eq_add_neg]
  rw [hWstar]
  have hLHS : 1 - (1 + (2 * Complex.I) • Rᴴ) * (1 - (2 * Complex.I) • R) =
      (2 * Complex.I) • R - (2 * Complex.I) • Rᴴ - (4 : ℂ) • (Rᴴ * R) := by
    ext i j
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination 4 * (Rᴴ * R) i j * Complex.I_sq
  have h4Y : (4 : ℂ) • hermitianImagPart Z =
      (2 * Complex.I) • Aᴴ - (2 * Complex.I) • A - (4 : ℂ) • 1 := by
    ext i j
    simp only [hermitianImagPart, A, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
      Complex.star_def, Complex.conj_I, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      smul_eq_mul]
    linear_combination (4 * (1 : Matrix (Fin m) (Fin m) ℂ) i j) * Complex.I_sq
  rw [hLHS]
  symm
  calc
    (4 : ℂ) • (Rᴴ * hermitianImagPart Z * R) = Rᴴ * ((4 : ℂ) • hermitianImagPart Z) * R := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = Rᴴ * ((2 * Complex.I) • Aᴴ - (2 * Complex.I) • A - (4 : ℂ) • 1) * R := by rw [h4Y]
    _ = (2 * Complex.I) • ((Rᴴ * Aᴴ) * R) - (2 * Complex.I) • (Rᴴ * (A * R)) -
          (4 : ℂ) • (Rᴴ * R) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [hRAstar, hAR, Matrix.one_mul, Matrix.mul_one]
/-- The Cayley transform maps `ℋ_m` into the bounded Hermitian matrix ball `ℬ_m`. -/
theorem hermitianCayley_mem_hermitianMatrixBall {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) : hermitianCayley Z ∈ hermitianMatrixBall m := by
  rw [mem_hermitianMatrixBall_iff, one_sub_conjTranspose_mul_hermitianCayley hZ]
  have h4 : ∀ M : Matrix (Fin m) (Fin m) ℂ, (4 : ℂ) • M = (4 : ℝ) • M := fun M ↦ by
    ext i j
    simp [Complex.real_smul]
  rw [h4]
  exact (posDef_conj_nonsing_inv hZ (isUnit_det_add_I_smul_one hZ)).smul (by positivity)
private lemma mulVec_one_sub_injective_of_mem_ball {m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ}
    (hW : W ∈ hermitianMatrixBall m) : Function.Injective (1 - W).mulVec := by
  intro u w huw
  by_contra hne
  set v := u - w
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hv0 : (1 - W) *ᵥ v = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
  have hWv : W *ᵥ v = v := (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using hv0)).symm
  have hdot : star v ⬝ᵥ ((1 - Wᴴ * W) *ᵥ v) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hWv,
      dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hWv, sub_self]
  have hpos : 0 < RCLike.re (star v ⬝ᵥ ((1 - Wᴴ * W) *ᵥ v)) := hW.re_dotProduct_pos hv_ne
  rw [hdot, map_zero] at hpos
  exact lt_irrefl 0 hpos
/-- For `W ∈ ℬ_m`, `det(1 - W)` is a unit in `ℂ` (nonzero). -/
theorem isUnit_det_one_sub_of_mem_ball {m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ}
    (hW : W ∈ hermitianMatrixBall m) : IsUnit (1 - W).det :=
  isUnit_det_of_mulVec_injective (mulVec_one_sub_injective_of_mem_ball hW)
private lemma one_add_mul_inv_one_sub {m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ}
    (hu : IsUnit (1 - W).det) : (1 + W) * (1 - W)⁻¹ = (2 : ℂ) • (1 - W)⁻¹ - 1 := by
  have hsplit : (1 + W : Matrix (Fin m) (Fin m) ℂ) = (2 : ℂ) • 1 - (1 - W) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsplit, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_nonsing_inv (1 - W) hu]
/-- Imaginary-part formula `Im(hermitianCayleyInv W) = ((1 - W)⁻¹)ᴴ * (1 - Wᴴ * W) * (1 - W)⁻¹`. -/
theorem hermitianImagPart_hermitianCayleyInv {m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ}
    (hW : W ∈ hermitianMatrixBall m) :
    hermitianImagPart (hermitianCayleyInv W) =
      ((1 - W)⁻¹)ᴴ * (1 - Wᴴ * W) * (1 - W)⁻¹ := by
  have hu := isUnit_det_one_sub_of_mem_ball hW
  set Q := (1 - W)⁻¹
  have hWQ : (1 - W) * Q = 1 := Matrix.mul_nonsing_inv (1 - W) hu
  have hQWstar : Qᴴ * (1 - Wᴴ) = 1 := by
    simpa [conjTranspose_mul, conjTranspose_sub] using congrArg Matrix.conjTranspose hWQ
  have hZ : hermitianCayleyInv W = Complex.I • ((2 : ℂ) • Q - 1) := by
    rw [hermitianCayleyInv, one_add_mul_inv_one_sub hu]
  have him : hermitianImagPart (hermitianCayleyInv W) = Q + Qᴴ - 1 := by
    rw [hZ, hermitianImagPart]
    ext i j
    have hst2 : star (2 : ℂ) = 2 := by simp
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, conjTranspose_smul,
      conjTranspose_sub, conjTranspose_one, hst2, Complex.star_def, Complex.conj_I, smul_eq_mul]
    linear_combination -(Q i j + (Qᴴ) i j - (1 : Matrix (Fin m) (Fin m) ℂ) i j) * Complex.I_sq
  have hdefect : (1 : Matrix (Fin m) (Fin m) ℂ) - Wᴴ * W =
      (1 - Wᴴ) + (1 - W) - (1 - Wᴴ) * (1 - W) := by
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [him, hdefect]
  calc
    Q + Qᴴ - 1 = (Qᴴ * (1 - Wᴴ)) * Q + Qᴴ * ((1 - W) * Q) - (Qᴴ * (1 - Wᴴ)) * ((1 - W) * Q) := by
      rw [hQWstar, hWQ, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    _ = Qᴴ * ((1 - Wᴴ) + (1 - W) - (1 - Wᴴ) * (1 - W)) * Q := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
/-- The inverse Cayley transform maps `ℬ_m` into the Hermitian Siegel tube domain `ℋ_m`. -/
theorem hermitianCayleyInv_mem_hermitianTubeDomain {m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ}
    (hW : W ∈ hermitianMatrixBall m) : hermitianCayleyInv W ∈ hermitianTubeDomain m := by
  rw [mem_hermitianTubeDomain_iff, hermitianImagPart_hermitianCayleyInv hW]
  exact posDef_conj_nonsing_inv hW (isUnit_det_one_sub_of_mem_ball hW)
private lemma inv_two_I_smul {m : ℕ} {M N : Matrix (Fin m) (Fin m) ℂ} (hMN : M * N = 1) :
    ((2 * Complex.I) • M)⁻¹ = (-Complex.I / 2) • N := by
  have hmul : ((2 * Complex.I) • M) * ((-Complex.I / 2) • N) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMN, two_I_mul_neg_I_div_two, one_smul]
  have hdet : IsUnit ((2 * Complex.I) • M).det := by
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact IsUnit.of_mul_eq_one _ hd
  calc
    ((2 * Complex.I) • M)⁻¹ =
        ((2 * Complex.I) • M)⁻¹ * (((2 * Complex.I) • M) * ((-Complex.I / 2) • N)) := by
      rw [hmul, Matrix.mul_one]
    _ = (-Complex.I / 2) • N := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
/-- Left inverse identity `hermitianCayleyInv (hermitianCayley Z) = Z` for `Z ∈ ℋ_m`. -/
theorem hermitianCayleyInv_hermitianCayley {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) :
    hermitianCayleyInv (hermitianCayley Z) = Z := by
  have hu := isUnit_det_add_I_smul_one hZ
  set A := Z + Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)
  set R := A⁻¹
  have hAR : A * R = 1 := Matrix.mul_nonsing_inv A hu
  have hRA : R * A = 1 := Matrix.nonsing_inv_mul A hu
  have hW : hermitianCayley Z = 1 - (2 * Complex.I) • R := hermitianCayley_eq_one_sub hZ
  have h1sub : (1 : Matrix (Fin m) (Fin m) ℂ) - hermitianCayley Z = (2 * Complex.I) • R := by
    rw [hW, sub_sub_cancel]
  have h1add : (1 : Matrix (Fin m) (Fin m) ℂ) + hermitianCayley Z = (2 : ℂ) • (Z * R) := by
    have hsplit : (2 : ℂ) • Z * R = ((2 : ℂ) • A - (2 * Complex.I) • 1) * R := by
      congr 1
      ext i j
      simp only [A, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hW, ← Matrix.smul_mul, hsplit, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, hAR]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsc : Complex.I * 2 * (-Complex.I / 2) = (1 : ℂ) := by
    simpa [mul_comm] using two_I_mul_neg_I_div_two
  rw [hermitianCayleyInv, h1sub, inv_two_I_smul hRA, h1add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, Matrix.mul_assoc, hRA, Matrix.mul_one, hsc, one_smul]
/-- Right inverse identity `hermitianCayley (hermitianCayleyInv W) = W` for `W ∈ ℬ_m`. -/
theorem hermitianCayley_hermitianCayleyInv {m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ}
    (hW : W ∈ hermitianMatrixBall m) :
    hermitianCayley (hermitianCayleyInv W) = W := by
  have hu := isUnit_det_one_sub_of_mem_ball hW
  set Q := (1 - W)⁻¹
  have hWQ : (1 - W) * Q = 1 := Matrix.mul_nonsing_inv (1 - W) hu
  have hQW : Q * (1 - W) = 1 := Matrix.nonsing_inv_mul (1 - W) hu
  have hZ : hermitianCayleyInv W = (2 * Complex.I) • Q - Complex.I • 1 := by
    have h1W : (1 + W) * Q = (2 : ℂ) • Q - 1 := one_add_mul_inv_one_sub hu
    rw [hermitianCayleyInv, h1W, smul_sub, smul_smul, mul_comm]
  have hZadd : hermitianCayleyInv W + Complex.I • 1 = (2 * Complex.I) • Q := by
    rw [hZ, sub_add_cancel]
  have hZsub : hermitianCayleyInv W - Complex.I • 1 = (2 * Complex.I) • (W * Q) := by
    have hWQ_sub : Q - (1 : Matrix (Fin m) (Fin m) ℂ) = W * Q := by
      calc
        Q - 1 = 1 * Q - (1 - W) * Q := by rw [Matrix.one_mul, hWQ]
        _ = W * Q := by rw [← Matrix.sub_mul, sub_sub_cancel]
    have hsub2 : (2 * Complex.I) • Q - Complex.I • 1 - Complex.I • 1 =
        (2 * Complex.I) • (Q - 1) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hZ, hsub2, hWQ_sub]
  rw [hermitianCayley, hZadd, inv_two_I_smul hQW, hZsub, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.mul_assoc, hQW, Matrix.mul_one, two_I_mul_neg_I_div_two, one_smul]

/-! ### 3. Block Unitary Group `U(m, m)`, Automorphy Cocycle, and Determinant Power Laws -/

/-- Type alias for `(m ⊕ m) × (m ⊕ m)` block matrices acting on `ℋ_m`. -/
abbrev SiegelBlockMat (m : ℕ) : Type :=
  Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ
/-- Skew-Hermitian standard symplectic form `J_m = [[0, -I_m], [I_m, 0]]` defining `U(m, m)`. -/
def hermitianSymplecticJ (m : ℕ) : SiegelBlockMat m :=
  Matrix.fromBlocks 0 (-1) 1 0
/-- Conjugate-transpose skew-symmetry `(J_m)ᴴ = -J_m`. -/
@[scoped simp] theorem conjTranspose_hermitianSymplecticJ (m : ℕ) :
    (hermitianSymplecticJ m)ᴴ = -hermitianSymplecticJ m := by
  simp [hermitianSymplecticJ, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
/-- Complex-involution square `(J_m) * (J_m) = -1`. -/
@[scoped simp] theorem hermitianSymplecticJ_mul_self (m : ℕ) :
    hermitianSymplecticJ m * hermitianSymplecticJ m = -1 := by
  rw [hermitianSymplecticJ, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, add_zero, zero_add]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
/-- Predicate `γᴴ * J_m * γ = J_m` characterizing elements `γ ∈ U(m, m)`. -/
def IsHermitianUnitary (m : ℕ) (γ : SiegelBlockMat m) : Prop :=
  γᴴ * hermitianSymplecticJ m * γ = hermitianSymplecticJ m
/-- Explicit `2 × 2` block equations characterizing `fromBlocks A B C D ∈ U(m, m)`. -/
theorem isHermitianUnitary_fromBlocks_iff {m : ℕ} (A B C D : Matrix (Fin m) (Fin m) ℂ) :
    IsHermitianUnitary m (Matrix.fromBlocks A B C D) ↔
      Cᴴ * A - Aᴴ * C = 0 ∧ Dᴴ * B - Bᴴ * D = 0 ∧ Dᴴ * A - Bᴴ * C = 1 := by
  rw [IsHermitianUnitary, hermitianSymplecticJ, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, add_zero, zero_add]
  rw [Matrix.fromBlocks_inj]
  have hsub : ∀ X Y : Matrix (Fin m) (Fin m) ℂ, X + -Y = X - Y := fun X Y ↦ rfl
  simp only [hsub]
  refine ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h4, h3⟩, fun ⟨h1, h4, h3⟩ ↦ ⟨h1, ?_, h3, h4⟩⟩
  have hc := congrArg Matrix.conjTranspose h3
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_one] at hc
  rwa [← neg_sub (Aᴴ * D) (Cᴴ * B), neg_inj]
/-- The identity block matrix belongs to `U(m, m)`. -/
theorem isHermitianUnitary_one (m : ℕ) : IsHermitianUnitary m 1 := by
  simp [IsHermitianUnitary]
/-- Closure of `U(m, m)` under matrix multiplication. -/
theorem isHermitianUnitary_mul {m : ℕ} {γ₁ γ₂ : SiegelBlockMat m}
    (hγ₁ : IsHermitianUnitary m γ₁) (hγ₂ : IsHermitianUnitary m γ₂) :
    IsHermitianUnitary m (γ₁ * γ₂) := by
  rw [IsHermitianUnitary, conjTranspose_mul]
  calc
    γ₂ᴴ * γ₁ᴴ * hermitianSymplecticJ m * (γ₁ * γ₂)
      = γ₂ᴴ * (γ₁ᴴ * hermitianSymplecticJ m * γ₁) * γ₂ := by simp only [Matrix.mul_assoc]
    _ = hermitianSymplecticJ m := by rw [hγ₁, hγ₂]
/-- Explicit symplectic-adjoint inverse `-J_m * γᴴ * J_m` on `U(m, m)`. -/
def hermitianUnitaryInv {m : ℕ} (γ : SiegelBlockMat m) : SiegelBlockMat m :=
  -(hermitianSymplecticJ m * γᴴ * hermitianSymplecticJ m)
/-- Left inverse identity `hermitianUnitaryInv γ * γ = 1` for `γ ∈ U(m, m)`. -/
theorem hermitianUnitaryInv_mul_self {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) : hermitianUnitaryInv γ * γ = 1 := by
  rw [hermitianUnitaryInv, Matrix.neg_mul]
  calc
    -(hermitianSymplecticJ m * γᴴ * hermitianSymplecticJ m * γ)
      = -(hermitianSymplecticJ m * (γᴴ * hermitianSymplecticJ m * γ)) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hγ, hermitianSymplecticJ_mul_self, neg_neg]
/-- Right inverse identity `γ * hermitianUnitaryInv γ = 1` for `γ ∈ U(m, m)`. -/
theorem mul_hermitianUnitaryInv_self {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) : γ * hermitianUnitaryInv γ = 1 := by
  have hleft := hermitianUnitaryInv_mul_self hγ
  have hdet : IsUnit γ.det := by
    have hd := congrArg Matrix.det hleft
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at hd
    exact IsUnit.of_mul_eq_one _ hd
  calc
    γ * hermitianUnitaryInv γ = γ * ((hermitianUnitaryInv γ * γ) * γ⁻¹) := by
      rw [Matrix.mul_assoc (hermitianUnitaryInv γ) γ γ⁻¹, Matrix.mul_nonsing_inv γ hdet,
        Matrix.mul_one]
    _ = 1 := by rw [hleft, Matrix.one_mul, Matrix.mul_nonsing_inv γ hdet]
/-- Closure of `U(m, m)` under `hermitianUnitaryInv`. -/
theorem isHermitianUnitary_inv {m : ℕ} {γ : SiegelBlockMat m} (hγ : IsHermitianUnitary m γ) :
    IsHermitianUnitary m (hermitianUnitaryInv γ) := by
  rw [IsHermitianUnitary]
  have hmul := mul_hermitianUnitaryInv_self hγ
  calc
    (hermitianUnitaryInv γ)ᴴ * hermitianSymplecticJ m * hermitianUnitaryInv γ
      = (hermitianUnitaryInv γ)ᴴ * (γᴴ * hermitianSymplecticJ m * γ) * hermitianUnitaryInv γ := by
        rw [hγ]
    _ = (γ * hermitianUnitaryInv γ)ᴴ * hermitianSymplecticJ m * (γ * hermitianUnitaryInv γ) := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = hermitianSymplecticJ m := by rw [hmul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
/-- Upper-triangular Hermitian translation block `[[1, S], [0, 1]]`. -/
def unitaryTranslation {m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) : SiegelBlockMat m :=
  Matrix.fromBlocks 1 S 0 1
/-- Any Hermitian matrix `S` induces a unitary translation `unitaryTranslation S ∈ U(m, m)`. -/
theorem isHermitianUnitary_translation {m : ℕ} {S : Matrix (Fin m) (Fin m) ℂ}
    (hS : S.IsHermitian) : IsHermitianUnitary m (unitaryTranslation S) := by
  rw [unitaryTranslation, isHermitianUnitary_fromBlocks_iff]
  simp [hS.eq]
/-- The skew-Hermitian symplectic involution `J_m` belongs to `U(m, m)`. -/
theorem isHermitianUnitary_symplecticJ (m : ℕ) :
    IsHermitianUnitary m (hermitianSymplecticJ m) := by
  rw [IsHermitianUnitary, conjTranspose_hermitianSymplecticJ, Matrix.neg_mul,
    hermitianSymplecticJ_mul_self, neg_neg, Matrix.one_mul]
/-- Ground rank-`2` modular inversion element `J_2 ∈ U(2, 2)`. -/
def siegelInversionTwo : SiegelBlockMat 2 := hermitianSymplecticJ 2
/-- Closed higher-rank verification `siegelInversionTwo ∈ U(2, 2)`. -/
theorem isHermitianUnitary_siegelInversionTwo : IsHermitianUnitary 2 siegelInversionTwo :=
  isHermitianUnitary_symplecticJ 2
/-- Ground rank-`3` Siegel parabolic identity-shift element `T(I_3) ∈ U(3, 3)`. -/
def siegelUnitShiftThree : SiegelBlockMat 3 := unitaryTranslation (1 : Matrix (Fin 3) (Fin 3) ℂ)
/-- Closed higher-rank verification `siegelUnitShiftThree ∈ U(3, 3)`. -/
theorem isHermitianUnitary_siegelUnitShiftThree : IsHermitianUnitary 3 siegelUnitShiftThree :=
  isHermitianUnitary_translation Matrix.isHermitian_one
/-- Fractional-linear numerator `A Z + B` of `γ ∈ M_{2m}(ℂ)` acting on `Z ∈ M_m(ℂ)`. -/
def unitaryNumer {m : ℕ} (γ : SiegelBlockMat m) (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  γ.toBlocks₁₁ * Z + γ.toBlocks₁₂
/-- Fractional-linear denominator `C Z + D` of `γ ∈ M_{2m}(ℂ)` acting on `Z ∈ M_m(ℂ)`. -/
def unitaryDenom {m : ℕ} (γ : SiegelBlockMat m) (Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  γ.toBlocks₂₁ * Z + γ.toBlocks₂₂
/-- Canonical `U(m, m)` scalar automorphy factor `j(γ, Z) = det(C Z + D)`. -/
noncomputable def unitaryAutomorphyFactor {m : ℕ} (γ : SiegelBlockMat m)
    (Z : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  (unitaryDenom γ Z).det
/-- Fractional-linear action `γ · Z = (A Z + B)(C Z + D)⁻¹` on `M_m(ℂ)`. -/
noncomputable def unitaryAct {m : ℕ} (γ : SiegelBlockMat m)
    (Z : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  unitaryNumer γ Z * (unitaryDenom γ Z)⁻¹
/-- Denominator at the identity element `1` equals `1`. -/
@[scoped simp] theorem unitaryDenom_one {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    unitaryDenom 1 Z = 1 := by
  have h1 : (1 : SiegelBlockMat m) = Matrix.fromBlocks 1 0 0 1 := Matrix.fromBlocks_one.symm
  rw [unitaryDenom, h1, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.zero_mul, zero_add]
/-- Fractional-linear action of `1` fixes every matrix `Z`. -/
@[scoped simp] theorem unitaryAct_one {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    unitaryAct 1 Z = Z := by
  have h1 : (1 : SiegelBlockMat m) = Matrix.fromBlocks 1 0 0 1 := Matrix.fromBlocks_one.symm
  rw [unitaryAct, unitaryDenom_one, inv_one, Matrix.mul_one, unitaryNumer, h1,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.one_mul, add_zero]
/-- Action of `unitaryTranslation S` translates `Z` to `Z + S`. -/
@[scoped simp] theorem unitaryAct_translation {m : ℕ} (S Z : Matrix (Fin m) (Fin m) ℂ) :
    unitaryAct (unitaryTranslation S) Z = Z + S := by
  have hden : unitaryDenom (unitaryTranslation S) Z = 1 := by
    simp [unitaryDenom, unitaryTranslation]
  rw [unitaryAct, hden, inv_one, Matrix.mul_one]
  simp [unitaryNumer, unitaryTranslation]
private def blockColLift {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) : SiegelBlockMat m :=
  Matrix.fromBlocks Z 0 1 0
private lemma mul_blockColLift {m : ℕ} (γ : SiegelBlockMat m) (Z : Matrix (Fin m) (Fin m) ℂ) :
    γ * blockColLift Z = Matrix.fromBlocks (unitaryNumer γ Z) 0 (unitaryDenom γ Z) 0 := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks γ]
  simp [blockColLift, Matrix.fromBlocks_multiply, unitaryNumer, unitaryDenom]
/-- Skew-Hermitian identity `(C Z + D)ᴴ (A Z + B) - (A Z + B)ᴴ (C Z + D) = (2 i) • Im Z`. -/
theorem conjTranspose_unitaryDenom_mul_numer_sub {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    (unitaryDenom γ Z)ᴴ * unitaryNumer γ Z - (unitaryNumer γ Z)ᴴ * unitaryDenom γ Z =
      (2 * Complex.I) • hermitianImagPart Z := by
  have hpres : (γ * blockColLift Z)ᴴ * hermitianSymplecticJ m * (γ * blockColLift Z) =
      (blockColLift Z)ᴴ * hermitianSymplecticJ m * blockColLift Z := by
    calc
      (γ * blockColLift Z)ᴴ * hermitianSymplecticJ m * (γ * blockColLift Z)
        = (blockColLift Z)ᴴ * (γᴴ * hermitianSymplecticJ m * γ) * blockColLift Z := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (blockColLift Z)ᴴ * hermitianSymplecticJ m * blockColLift Z := by rw [hγ]
  rw [mul_blockColLift] at hpres
  simp only [blockColLift, hermitianSymplecticJ, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, conjTranspose_zero, conjTranspose_one, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add] at hpres
  have h11 : (unitaryDenom γ Z)ᴴ * unitaryNumer γ Z - (unitaryNumer γ Z)ᴴ * unitaryDenom γ Z =
      Z - Zᴴ := (Matrix.fromBlocks_inj.mp hpres).1
  rw [h11, hermitianImagPart, smul_smul, two_I_mul_neg_I_div_two, one_smul]
private lemma mulVec_unitaryDenom_injective {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) : Function.Injective (unitaryDenom γ Z).mulVec := by
  intro u w huw
  by_contra hne
  set v := u - w
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hv0 : unitaryDenom γ Z *ᵥ v = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
  have hid := conjTranspose_unitaryDenom_mul_numer_sub hγ Z
  have hdot : star v ⬝ᵥ (((2 * Complex.I) • hermitianImagPart Z) *ᵥ v) = 0 := by
    rw [← hid, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero, dotProduct_zero,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hv0, star_zero, zero_dotProduct, sub_self]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hdot
  rcases hdot with hbad | hY0
  · exact mul_ne_zero two_ne_zero Complex.I_ne_zero hbad
  · have hpos : 0 < RCLike.re (star v ⬝ᵥ (hermitianImagPart Z *ᵥ v)) := hZ.re_dotProduct_pos hv_ne
    rw [hY0, map_zero] at hpos
    exact lt_irrefl 0 hpos
/-- For `γ ∈ U(m, m)` and `Z ∈ ℋ_m`, `det(C Z + D)` is a unit in `ℂ`. -/
theorem isUnit_det_unitaryDenom {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) : IsUnit (unitaryDenom γ Z).det :=
  isUnit_det_of_mulVec_injective (mulVec_unitaryDenom_injective hγ hZ)
/-- Nonvanishing of the automorphy factor `j(γ, Z) = det(C Z + D)` on `U(m, m) × ℋ_m`. -/
theorem unitaryAutomorphyFactor_ne_zero {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) : unitaryAutomorphyFactor γ Z ≠ 0 :=
  isUnit_iff_ne_zero.mp (isUnit_det_unitaryDenom hγ hZ)
/-- Imaginary-part transformation `Im(γ · Z) = ((C Z + D)⁻¹)ᴴ * Im Z * (C Z + D)⁻¹`. -/
theorem hermitianImagPart_unitaryAct {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) :
    hermitianImagPart (unitaryAct γ Z) =
      ((unitaryDenom γ Z)⁻¹)ᴴ * hermitianImagPart Z * (unitaryDenom γ Z)⁻¹ := by
  have hu := isUnit_det_unitaryDenom hγ hZ
  set N := unitaryNumer γ Z
  set D := unitaryDenom γ Z
  set R := D⁻¹
  have hDR : D * R = 1 := Matrix.mul_nonsing_inv D hu
  have hRDstar : Rᴴ * Dᴴ = 1 := by simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose hDR
  have hdiff : N * R - (N * R)ᴴ = (2 * Complex.I) • (Rᴴ * hermitianImagPart Z * R) := by
    calc
      N * R - (N * R)ᴴ = (Rᴴ * Dᴴ) * (N * R) - (Rᴴ * Nᴴ) * (D * R) := by
        rw [hRDstar, hDR, Matrix.one_mul, Matrix.mul_one, conjTranspose_mul]
      _ = Rᴴ * (Dᴴ * N - Nᴴ * D) * R := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (2 * Complex.I) • (Rᴴ * hermitianImagPart Z * R) := by
        rw [conjTranspose_unitaryDenom_mul_numer_sub hγ Z, Matrix.mul_smul, Matrix.smul_mul]
  have hsc : (-Complex.I / 2) * (2 * Complex.I) = 1 := by
    simpa [mul_comm] using two_I_mul_neg_I_div_two
  rw [unitaryAct, hermitianImagPart, hdiff, smul_smul, hsc, one_smul]
/-- The fractional-linear action of `U(m, m)` preserves `hermitianTubeDomain m`. -/
theorem unitaryAct_mem_hermitianTubeDomain {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) : unitaryAct γ Z ∈ hermitianTubeDomain m := by
  rw [mem_hermitianTubeDomain_iff, hermitianImagPart_unitaryAct hγ hZ]
  exact posDef_conj_nonsing_inv hZ (isUnit_det_unitaryDenom hγ hZ)
private lemma unitaryNumer_denom_mul {m : ℕ} (γ₁ : SiegelBlockMat m) {γ₂ : SiegelBlockMat m}
    (hγ₂ : IsHermitianUnitary m γ₂) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) :
    unitaryNumer (γ₁ * γ₂) Z = unitaryNumer γ₁ (unitaryAct γ₂ Z) * unitaryDenom γ₂ Z ∧
      unitaryDenom (γ₁ * γ₂) Z = unitaryDenom γ₁ (unitaryAct γ₂ Z) * unitaryDenom γ₂ Z := by
  have hu₂ := isUnit_det_unitaryDenom hγ₂ hZ
  have hcol : γ₂ * blockColLift Z =
      blockColLift (unitaryAct γ₂ Z) * Matrix.fromBlocks (unitaryDenom γ₂ Z) 0 0 0 := by
    rw [mul_blockColLift, blockColLift, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.one_mul, unitaryAct,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₂, Matrix.mul_one]
  have hassoc : (γ₁ * γ₂) * blockColLift Z =
      (γ₁ * blockColLift (unitaryAct γ₂ Z)) * Matrix.fromBlocks (unitaryDenom γ₂ Z) 0 0 0 := by
    rw [Matrix.mul_assoc, hcol, ← Matrix.mul_assoc]
  rw [mul_blockColLift, mul_blockColLift, Matrix.fromBlocks_multiply] at hassoc
  simp only [Matrix.mul_zero, add_zero] at hassoc
  exact ⟨(Matrix.fromBlocks_inj.mp hassoc).1, (Matrix.fromBlocks_inj.mp hassoc).2.2.1⟩
/-- Matrix cocycle `unitaryDenom (γ₁ * γ₂) Z = unitaryDenom γ₁ (γ₂ · Z) * unitaryDenom γ₂ Z`. -/
theorem unitaryDenom_mul {m : ℕ} (γ₁ : SiegelBlockMat m) {γ₂ : SiegelBlockMat m}
    (hγ₂ : IsHermitianUnitary m γ₂) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) :
    unitaryDenom (γ₁ * γ₂) Z = unitaryDenom γ₁ (unitaryAct γ₂ Z) * unitaryDenom γ₂ Z :=
  (unitaryNumer_denom_mul γ₁ hγ₂ hZ).2
/-- Scalar automorphy cocycle identity `j(γ₁ γ₂, Z) = j(γ₁, γ₂ · Z) * j(γ₂, Z)`. -/
theorem unitaryAutomorphyFactor_mul {m : ℕ} (γ₁ : SiegelBlockMat m) {γ₂ : SiegelBlockMat m}
    (hγ₂ : IsHermitianUnitary m γ₂) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) :
    unitaryAutomorphyFactor (γ₁ * γ₂) Z =
      unitaryAutomorphyFactor γ₁ (unitaryAct γ₂ Z) * unitaryAutomorphyFactor γ₂ Z := by
  rw [unitaryAutomorphyFactor, unitaryAutomorphyFactor, unitaryAutomorphyFactor,
    unitaryDenom_mul γ₁ hγ₂ hZ, Matrix.det_mul]
/-- Group action associativity `(γ₁ * γ₂) · Z = γ₁ · (γ₂ · Z)` on `U(m, m) × ℋ_m`. -/
theorem unitaryAct_mul {m : ℕ} {γ₁ γ₂ : SiegelBlockMat m}
    (hγ₁ : IsHermitianUnitary m γ₁) (hγ₂ : IsHermitianUnitary m γ₂)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hZ : Z ∈ hermitianTubeDomain m) :
    unitaryAct (γ₁ * γ₂) Z = unitaryAct γ₁ (unitaryAct γ₂ Z) := by
  have hu₂ := isUnit_det_unitaryDenom hγ₂ hZ
  have hu₁ := isUnit_det_unitaryDenom hγ₁ (unitaryAct_mem_hermitianTubeDomain hγ₂ hZ)
  rcases unitaryNumer_denom_mul γ₁ hγ₂ hZ with ⟨hnum, hden⟩
  set D₁ := unitaryDenom γ₁ (unitaryAct γ₂ Z)
  set D₂ := unitaryDenom γ₂ Z
  have hprod_unit : IsUnit (D₁ * D₂).det := by
    rw [Matrix.det_mul]
    exact hu₁.mul hu₂
  have hmul : (D₁ * D₂) * (D₂⁻¹ * D₁⁻¹) = 1 := by
    calc
      (D₁ * D₂) * (D₂⁻¹ * D₁⁻¹) = D₁ * (D₂ * D₂⁻¹) * D₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv D₂ hu₂, Matrix.mul_one, Matrix.mul_nonsing_inv D₁ hu₁]
  have hinv : (D₁ * D₂)⁻¹ = D₂⁻¹ * D₁⁻¹ := by
    calc
      (D₁ * D₂)⁻¹ = (D₁ * D₂)⁻¹ * ((D₁ * D₂) * (D₂⁻¹ * D₁⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = D₂⁻¹ * D₁⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hprod_unit, Matrix.one_mul]
  rw [unitaryAct, hnum, hden, hinv]
  calc
    unitaryNumer γ₁ (unitaryAct γ₂ Z) * D₂ * (D₂⁻¹ * D₁⁻¹)
      = unitaryNumer γ₁ (unitaryAct γ₂ Z) * (D₂ * D₂⁻¹) * D₁⁻¹ := by simp only [Matrix.mul_assoc]
    _ = unitaryAct γ₁ (unitaryAct γ₂ Z) := by
      rw [Matrix.mul_nonsing_inv D₂ hu₂, Matrix.mul_one]
      rfl
/-- Determinant law `‖j(γ, Z)‖² * det(Y(γ · Z)).re = det(Y).re` on `U(m, m) × ℋ_m`. -/
theorem norm_sq_automorphy_mul_re_det_imagPart {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) :
    ‖unitaryAutomorphyFactor γ Z‖ ^ 2 * (hermitianImagPart (unitaryAct γ Z)).det.re =
      (hermitianImagPart Z).det.re := by
  have hj_ne := unitaryAutomorphyFactor_ne_zero hγ hZ
  have hdet_eq := congrArg Matrix.det (hermitianImagPart_unitaryAct hγ hZ)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv'] at hdet_eq
  change (hermitianImagPart (unitaryAct γ Z)).det =
    star (unitaryAutomorphyFactor γ Z)⁻¹ * (hermitianImagPart Z).det *
      (unitaryAutomorphyFactor γ Z)⁻¹ at hdet_eq
  rw [det_eq_ofReal_re_of_isHermitian (unitaryAct_mem_hermitianTubeDomain hγ hZ).isHermitian,
    det_eq_ofReal_re_of_isHermitian hZ.isHermitian] at hdet_eq
  have hmul_j : ((‖unitaryAutomorphyFactor γ Z‖ ^ 2 : ℝ) : ℂ) *
      ((hermitianImagPart (unitaryAct γ Z)).det.re : ℂ) =
      ((hermitianImagPart Z).det.re : ℂ) := by
    rw [hdet_eq]
    set j := unitaryAutomorphyFactor γ Z
    have hnorm : ((‖j‖ ^ 2 : ℝ) : ℂ) = star j * j := by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hnorm, star_inv₀]
    field_simp [hj_ne, star_ne_zero.mpr hj_ne]
  exact_mod_cast hmul_j
/-- Real-exponent transformation `(det Y(γ · Z)).re ^ s = ‖j(γ, Z)‖^(-2s) * (det Y).re ^ s`. -/
theorem rpow_automorphy_det_imagPart {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) (s : ℝ) :
    (hermitianImagPart (unitaryAct γ Z)).det.re ^ s =
      ‖unitaryAutomorphyFactor γ Z‖ ^ (-(2 * s)) * (hermitianImagPart Z).det.re ^ s := by
  have hj_pos : 0 < ‖unitaryAutomorphyFactor γ Z‖ :=
    norm_pos_iff.mpr (unitaryAutomorphyFactor_ne_zero hγ hZ)
  have hY_act_pos : 0 < (hermitianImagPart (unitaryAct γ Z)).det.re :=
    re_det_pos_of_posDef (unitaryAct_mem_hermitianTubeDomain hγ hZ)
  have hrpow : (hermitianImagPart Z).det.re ^ s =
      ‖unitaryAutomorphyFactor γ Z‖ ^ (2 * s) *
        (hermitianImagPart (unitaryAct γ Z)).det.re ^ s := by
    rw [← norm_sq_automorphy_mul_re_det_imagPart hγ hZ, Real.mul_rpow (sq_nonneg _) hY_act_pos.le,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hj_pos.le]
    ring_nf
  rw [hrpow, Real.rpow_neg hj_pos.le, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hj_pos (2 * s)).ne', one_mul]
/-- Complex-exponent transformation `(det Y(γ · Z)).re ^ s = ‖j(γ, Z)‖^(-2s) * (det Y).re ^ s`. -/
theorem cpow_automorphy_det_imagPart {m : ℕ} {γ : SiegelBlockMat m}
    (hγ : IsHermitianUnitary m γ) {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z ∈ hermitianTubeDomain m) (s : ℂ) :
    ((hermitianImagPart (unitaryAct γ Z)).det.re : ℂ) ^ s =
      (‖unitaryAutomorphyFactor γ Z‖ : ℂ) ^ (-((2 : ℂ) * s)) *
        ((hermitianImagPart Z).det.re : ℂ) ^ s := by
  have hj_pos : 0 < ‖unitaryAutomorphyFactor γ Z‖ :=
    norm_pos_iff.mpr (unitaryAutomorphyFactor_ne_zero hγ hZ)
  have hY_act_pos : 0 < (hermitianImagPart (unitaryAct γ Z)).det.re :=
    re_det_pos_of_posDef (unitaryAct_mem_hermitianTubeDomain hγ hZ)
  have hcpow2 : (‖unitaryAutomorphyFactor γ Z‖ : ℂ) ^ ((2 : ℂ) * s) =
      ((‖unitaryAutomorphyFactor γ Z‖ ^ 2 : ℝ) : ℂ) ^ s := by
    rw [← show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num,
      Complex.cpow_mul_ofReal_nonneg hj_pos.le (2 : ℝ) s, Real.rpow_two]
  have hprod : ((hermitianImagPart Z).det.re : ℂ) ^ s =
      (‖unitaryAutomorphyFactor γ Z‖ : ℂ) ^ ((2 : ℂ) * s) *
        ((hermitianImagPart (unitaryAct γ Z)).det.re : ℂ) ^ s := by
    rw [← norm_sq_automorphy_mul_re_det_imagPart hγ hZ, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (sq_nonneg _) hY_act_pos.le s, hcpow2]
  have hne : (‖unitaryAutomorphyFactor γ Z‖ : ℂ) ^ ((2 : ℂ) * s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hj_pos.ne'))
  rw [hprod, Complex.cpow_neg, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-! ### 4. Dual Hermitian Lattice Fourier Characters, Periodicity, and Orthogonality -/

/-- Real trace pairing `Re Tr(B X)` on `m × m` complex matrices. -/
def hermitianTracePairing {m : ℕ} (B X : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  (Matrix.trace (B * X)).re
/-- For Hermitian matrices `B` and `X`, `Tr(B X)` equals `(hermitianTracePairing B X : ℂ)`. -/
theorem trace_mul_eq_ofReal_hermitianTracePairing {m : ℕ} {B X : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.IsHermitian) (hX : X.IsHermitian) :
    Matrix.trace (B * X) = (hermitianTracePairing B X : ℂ) := by
  have hconj : star (Matrix.trace (B * X)) = Matrix.trace (B * X) := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hB.eq, hX.eq, Matrix.trace_mul_comm]
  exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hconj])
/-- Left additivity of `hermitianTracePairing`. -/
theorem hermitianTracePairing_add_left {m : ℕ} (B₁ B₂ X : Matrix (Fin m) (Fin m) ℂ) :
    hermitianTracePairing (B₁ + B₂) X =
      hermitianTracePairing B₁ X + hermitianTracePairing B₂ X := by
  simp [hermitianTracePairing, Matrix.add_mul]
/-- Right additivity of `hermitianTracePairing`. -/
theorem hermitianTracePairing_add_right {m : ℕ} (B X₁ X₂ : Matrix (Fin m) (Fin m) ℂ) :
    hermitianTracePairing B (X₁ + X₂) =
      hermitianTracePairing B X₁ + hermitianTracePairing B X₂ := by
  simp [hermitianTracePairing, Matrix.mul_add]
/-- Left negation of `hermitianTracePairing`. -/
@[scoped simp] theorem hermitianTracePairing_neg_left {m : ℕ} (B X : Matrix (Fin m) (Fin m) ℂ) :
    hermitianTracePairing (-B) X = -hermitianTracePairing B X := by
  simp [hermitianTracePairing]
/-- Unitary additive Fourier character `χ_B(X) = exp(2 π i Re Tr(B X))`. -/
noncomputable def hermitianFourierChar {m : ℕ} (B X : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (hermitianTracePairing B X : ℂ))
/-- Fourier character at index `B = 0` is identically `1`. -/
@[scoped simp] theorem hermitianFourierChar_zero_left {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    hermitianFourierChar 0 X = 1 := by
  simp [hermitianFourierChar, hermitianTracePairing]
/-- On Hermitian matrices `B` and `X`, `χ_B(X) = exp(2 π i Tr(B X))`. -/
theorem hermitianFourierChar_eq_exp_trace {m : ℕ} {B X : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.IsHermitian) (hX : X.IsHermitian) :
    hermitianFourierChar B X =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Matrix.trace (B * X)) := by
  rw [hermitianFourierChar, trace_mul_eq_ofReal_hermitianTracePairing hB hX]
/-- Character homomorphism in the dual index `B`: `χ_{B₁ + B₂}(X) = χ_{B₁}(X) χ_{B₂}(X)`. -/
theorem hermitianFourierChar_add_left {m : ℕ} (B₁ B₂ X : Matrix (Fin m) (Fin m) ℂ) :
    hermitianFourierChar (B₁ + B₂) X =
      hermitianFourierChar B₁ X * hermitianFourierChar B₂ X := by
  rw [hermitianFourierChar, hermitianTracePairing_add_left, Complex.ofReal_add, mul_add,
    Complex.exp_add, hermitianFourierChar, hermitianFourierChar]
/-- Character homomorphism in the variable `X`: `χ_B(X₁ + X₂) = χ_B(X₁) χ_B(X₂)`. -/
theorem hermitianFourierChar_add_right {m : ℕ} (B X₁ X₂ : Matrix (Fin m) (Fin m) ℂ) :
    hermitianFourierChar B (X₁ + X₂) =
      hermitianFourierChar B X₁ * hermitianFourierChar B X₂ := by
  rw [hermitianFourierChar, hermitianTracePairing_add_right, Complex.ofReal_add, mul_add,
    Complex.exp_add, hermitianFourierChar, hermitianFourierChar]
/-- Complex conjugation inverts the Fourier index: `conj(χ_B(X)) = χ_{-B}(X)`. -/
theorem star_hermitianFourierChar {m : ℕ} (B X : Matrix (Fin m) (Fin m) ℂ) :
    star (hermitianFourierChar B X) = hermitianFourierChar (-B) X := by
  rw [hermitianFourierChar, hermitianFourierChar, hermitianTracePairing_neg_left,
    Complex.ofReal_neg, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring
/-- Unit-circle unimodularity `‖χ_B(X)‖ = 1`. -/
@[scoped simp] theorem norm_hermitianFourierChar {m : ℕ} (B X : Matrix (Fin m) (Fin m) ℂ) :
    ‖hermitianFourierChar B X‖ = 1 := by
  rw [hermitianFourierChar, Complex.norm_exp]
  simp
/-- Dual Hermitian lattice `L^∨ = {B ∈ Herm_m(ℂ) | ∀ Λ ∈ L, Re Tr(B Λ) ∈ ℤ}`. -/
def dualHermitianLattice {m : ℕ} (L : Set (Matrix (Fin m) (Fin m) ℂ)) :
    Set (Matrix (Fin m) (Fin m) ℂ) :=
  {B | B.IsHermitian ∧ ∀ Λ ∈ L, ∃ n : ℤ, hermitianTracePairing B Λ = n}
/-- Membership characterization for `dualHermitianLattice`. -/
@[scoped simp] theorem mem_dualHermitianLattice_iff {m : ℕ} {L : Set (Matrix (Fin m) (Fin m) ℂ)}
    {B : Matrix (Fin m) (Fin m) ℂ} :
    B ∈ dualHermitianLattice L ↔
      B.IsHermitian ∧ ∀ Λ ∈ L, ∃ n : ℤ, hermitianTracePairing B Λ = n :=
  Iff.rfl
/-- Periodicity of `χ_B` under translations `X ↦ X + Λ` for `B ∈ L^∨` and `Λ ∈ L`. -/
theorem hermitianFourierChar_periodic_of_mem_dual {m : ℕ}
    {L : Set (Matrix (Fin m) (Fin m) ℂ)} {B X Λ : Matrix (Fin m) (Fin m) ℂ}
    (hB : B ∈ dualHermitianLattice L) (hΛ : Λ ∈ L) :
    hermitianFourierChar B (X + Λ) = hermitianFourierChar B X := by
  rcases hB.2 Λ hΛ with ⟨n, hn⟩
  have h1 : hermitianFourierChar B Λ = 1 := by
    have hone : (1 : ℂ) ^ n = 1 := by simp
    rw [hermitianFourierChar, hn, Complex.ofReal_intCast,
      show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        by ring,
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, hone]
  rw [hermitianFourierChar_add_right, h1, mul_one]
/-- Discrete character sum `∑_{r = 0}^{N - 1} exp(2 π i k r / N)` along `N`-torsion cosets. -/
noncomputable def discreteHermitianCharSum (N k : ℕ) : ℂ :=
  ∑ r ∈ Finset.range N,
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ))
/-- Exact orthogonality evaluation of `discreteHermitianCharSum N k` for `N ≠ 0`. -/
theorem discreteHermitianCharSum_eq {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    discreteHermitianCharSum N k = if N ∣ k then (N : ℂ) else 0 := by
  rw [discreteHermitianCharSum]
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ))
  have hpow : ∀ r : ℕ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / (N : ℂ)) = ζ ^ r := by
    intro r
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with hdvd
  · have hζ1 : ζ = 1 := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN).mpr hdvd
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := fun h1 ↦ hdvd ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN).mp h1)
    have hζN : ζ ^ N = 1 := by
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      rw [← Complex.exp_nat_mul,
        show (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp [hN_ne],
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have hgeom := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-! ### 5. Shimura Gamma Factor, Whittaker-Shimura Collapse, Koecher Decay, and Sharpness -/

/-- Shimura's archimedean Gamma factor `Γ_{ℋ_m}(s) = π^{m(m-1)/2} ∏_{j=0}^{m-1} Γ(s - j)`. -/
noncomputable def shimuraHermitianGamma (m : ℕ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (m * (m - 1) / 2) * ∏ j ∈ Finset.range m, Complex.Gamma (s - (j : ℂ))
/-- Rank-`0` normalization `Γ_{ℋ_0}(s) = 1`. -/
@[scoped simp] theorem shimuraHermitianGamma_zero (s : ℂ) : shimuraHermitianGamma 0 s = 1 := by
  simp [shimuraHermitianGamma]
/-- Rank-`1` normalization `Γ_{ℋ_1}(s) = Γ(s)`. -/
@[scoped simp] theorem shimuraHermitianGamma_one (s : ℂ) :
    shimuraHermitianGamma 1 s = Complex.Gamma s := by
  simp [shimuraHermitianGamma]
private lemma hermitianGammaExp_succ (m : ℕ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  rcases m with _ | k
  · simp
  · rw [Nat.add_sub_cancel, show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
/-- Rank-inductive factorization `Γ_{ℋ_{m+1}}(s) = π^m Γ(s - m) Γ_{ℋ_m}(s)`. -/
theorem shimuraHermitianGamma_succ (m : ℕ) (s : ℂ) : shimuraHermitianGamma (m + 1) s =
      (Real.pi : ℂ) ^ m * Complex.Gamma (s - (m : ℂ)) * shimuraHermitianGamma m s := by
  rw [shimuraHermitianGamma, shimuraHermitianGamma, Nat.add_sub_cancel,
    hermitianGammaExp_succ, pow_add, Finset.prod_range_succ]
  ring
/-- Functional shift recurrence `Γ_{ℋ_m}(s + 1) = (∏_{j=0}^{m-1} (s - j)) * Γ_{ℋ_m}(s)`. -/
theorem shimuraHermitianGamma_add_one (m : ℕ) {s : ℂ} (hs : ∀ j < m, s ≠ (j : ℂ)) :
    shimuraHermitianGamma m (s + 1) =
      (∏ j ∈ Finset.range m, (s - (j : ℂ))) * shimuraHermitianGamma m s := by
  rw [shimuraHermitianGamma, shimuraHermitianGamma]
  have hstep : (∏ j ∈ Finset.range m, Complex.Gamma (s + 1 - (j : ℂ))) =
      (∏ j ∈ Finset.range m, (s - (j : ℂ))) *
        ∏ j ∈ Finset.range m, Complex.Gamma (s - (j : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [show s + 1 - (j : ℂ) = (s - (j : ℂ)) + 1 by ring,
      Complex.Gamma_add_one (s - (j : ℂ)) (sub_ne_zero.mpr (hs j (Finset.mem_range.mp hj)))]
  rw [hstep]
  ring
/-- Nonvanishing of `shimuraHermitianGamma m s` in the Shimura half-plane `Re(s) > m - 1`. -/
theorem shimuraHermitianGamma_ne_zero_of_re_gt {m : ℕ} {s : ℂ} (hs : (m : ℝ) - 1 < s.re) :
    shimuraHermitianGamma m s ≠ 0 := by
  rw [shimuraHermitianGamma]
  refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) ?_
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hj_lt : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj : j + 1 ≤ m)
  apply Complex.Gamma_ne_zero_of_re_pos
  simp only [Complex.sub_re, Complex.natCast_re]
  linarith
/-- Recurrence ratio `Γ_{ℋ_m}(s + 1) / Γ_{ℋ_m}(s) = ∏_{j=0}^{m-1} (s - j)` for `Re(s) > m - 1`. -/
theorem shimuraHermitianGamma_add_one_div {m : ℕ} {s : ℂ} (hs : (m : ℝ) - 1 < s.re) :
    shimuraHermitianGamma m (s + 1) / shimuraHermitianGamma m s =
      ∏ j ∈ Finset.range m, (s - (j : ℂ)) := by
  have hne : ∀ j < m, s ≠ (j : ℂ) := by
    intro j hj heq
    have hre := congrArg Complex.re heq
    simp only [Complex.natCast_re] at hre
    have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (hj : j + 1 ≤ m)
    linarith
  rw [shimuraHermitianGamma_add_one m hne,
    mul_div_cancel_right₀ _ (shimuraHermitianGamma_ne_zero_of_re_gt hs)]
/-- Archimedean Whittaker-Shimura normalization constant `(2 π)^{m k} / Γ_{ℋ_m}(k)`. -/
noncomputable def shimuraArchimedeanNorm (m k : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (m * k) / shimuraHermitianGamma m (k : ℂ)
/-- Nonvanishing of `shimuraArchimedeanNorm m k` for integer weights `k ≥ m`. -/
theorem shimuraArchimedeanNorm_ne_zero {m k : ℕ} (hmk : m ≤ k) :
    shimuraArchimedeanNorm m k ≠ 0 := by
  refine div_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (shimuraHermitianGamma_ne_zero_of_re_gt ?_)
  simp only [Complex.natCast_re]
  have hle : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
  linarith
/-- Holomorphic weight-`k` archimedean Whittaker-Shimura factor supported on `PosDef B`. -/
noncomputable def hermitianWhittakerHolomorphic (m k : ℕ)
    (B Y : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  @ite ℂ B.PosDef (Classical.propDecidable B.PosDef)
    (shimuraArchimedeanNorm m k * Y.det ^ k * B.det ^ ((k : ℤ) - (m : ℤ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * (hermitianTracePairing B Y : ℂ)))
    0
/-- Evaluation of `hermitianWhittakerHolomorphic` for holomorphic weights `k ≥ m` on `B > 0`. -/
theorem hermitianWhittakerHolomorphic_of_posDef {m k : ℕ} (hmk : m ≤ k)
    {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.PosDef) (Y : Matrix (Fin m) (Fin m) ℂ) :
    hermitianWhittakerHolomorphic m k B Y =
      shimuraArchimedeanNorm m k * Y.det ^ k * B.det ^ (k - m) *
        Complex.exp (-2 * (Real.pi : ℂ) * (hermitianTracePairing B Y : ℂ)) := by
  simp only [hermitianWhittakerHolomorphic, ite_eq_left hB, ← Nat.cast_sub hmk, zpow_natCast]
/-- Vanishing of `hermitianWhittakerHolomorphic` outside the positive-definite cone. -/
theorem hermitianWhittakerHolomorphic_of_not_posDef {m k : ℕ}
    {B : Matrix (Fin m) (Fin m) ℂ} (hB : ¬ B.PosDef) (Y : Matrix (Fin m) (Fin m) ℂ) :
    hermitianWhittakerHolomorphic m k B Y = 0 := by
  simp [hermitianWhittakerHolomorphic, hB]
/-- Strict nonvanishing of `hermitianWhittakerHolomorphic` for `k ≥ m`, `B > 0`, and `Y > 0`. -/
theorem hermitianWhittakerHolomorphic_ne_zero {m k : ℕ} (hmk : m ≤ k)
    {B Y : Matrix (Fin m) (Fin m) ℂ} (hB : B.PosDef) (hY : Y.PosDef) :
    hermitianWhittakerHolomorphic m k B Y ≠ 0 := by
  rw [hermitianWhittakerHolomorphic_of_posDef hmk hB]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (shimuraArchimedeanNorm_ne_zero hmk)
    (pow_ne_zero _ (det_ne_zero_of_posDef hY))) (pow_ne_zero _ (det_ne_zero_of_posDef hB)))
    (Complex.exp_ne_zero _)
/-- Holomorphic collapse of `W_{∞, m, k}(B, Im Z) * χ_B(Re Z)` to `exp(2 π i Tr(B Z))` (`k ≥ m`). -/
theorem hermitianWhittakerHolomorphic_mul_fourierChar {m k : ℕ} (hmk : m ≤ k)
    {B Z : Matrix (Fin m) (Fin m) ℂ} (hB : B.PosDef) :
    hermitianWhittakerHolomorphic m k B (hermitianImagPart Z) *
        hermitianFourierChar B (hermitianRealPart Z) =
      shimuraArchimedeanNorm m k * (hermitianImagPart Z).det ^ k * B.det ^ (k - m) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Matrix.trace (B * Z)) := by
  rw [hermitianWhittakerHolomorphic_of_posDef hmk hB, hermitianFourierChar, mul_assoc,
    ← Complex.exp_add]
  congr 2
  rw [← trace_mul_eq_ofReal_hermitianTracePairing hB.isHermitian (isHermitian_hermitianRealPart Z),
    ← trace_mul_eq_ofReal_hermitianTracePairing hB.isHermitian (isHermitian_hermitianImagPart Z)]
  conv_rhs => rw [← hermitianRealPart_add_I_smul_hermitianImagPart Z]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  linear_combination (-2 * (Real.pi : ℂ) * (B * hermitianImagPart Z).trace) * Complex.I_sq
/-- Global Euler-factored nonsingular Fourier coefficient `c_∞(B, Y, s) * ∏_{v ∈ S} b_v(B, s)`. -/
noncomputable def hermitianFourierCoeff {m : ℕ} {ι : Type*}
    (cInf : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ → ℂ → ℂ)
    (S : Finset ι) (bLoc : ι → Matrix (Fin m) (Fin m) ℂ → ℂ → ℂ)
    (B Y : Matrix (Fin m) (Fin m) ℂ) (s : ℂ) : ℂ :=
  cInf B Y s * ∏ v ∈ S, bLoc v B s
/-- Euler product multiplicativity over disjoint finite sets of non-archimedean places. -/
theorem hermitianFourierCoeff_union {m : ℕ} {ι : Type*} [DecidableEq ι]
    (cInf : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ → ℂ → ℂ)
    {S₁ S₂ : Finset ι} (hdisj : Disjoint S₁ S₂)
    (bLoc : ι → Matrix (Fin m) (Fin m) ℂ → ℂ → ℂ)
    (B Y : Matrix (Fin m) (Fin m) ℂ) (s : ℂ) :
    hermitianFourierCoeff cInf (S₁ ∪ S₂) bLoc B Y s =
      hermitianFourierCoeff cInf S₁ bLoc B Y s * ∏ v ∈ S₂, bLoc v B s := by
  rw [hermitianFourierCoeff, hermitianFourierCoeff, Finset.prod_union hdisj, mul_assoc]
/-- Specialized holomorphic weight-`k` Hermitian Eisenstein Fourier coefficient. -/
noncomputable def hermitianEisensteinHolomorphicCoeff {m : ℕ} (k : ℕ) {ι : Type*}
    (S : Finset ι) (bLoc : ι → Matrix (Fin m) (Fin m) ℂ → ℂ → ℂ)
    (B Y : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  hermitianFourierCoeff (fun B' Y' _ ↦ hermitianWhittakerHolomorphic m k B' Y') S bLoc B Y (k : ℂ)
/-- Nonvanishing of `hermitianEisensteinHolomorphicCoeff` on `B > 0` for nonzero local factors. -/
theorem hermitianEisensteinHolomorphicCoeff_ne_zero {m k : ℕ} {ι : Type*}
    (hmk : m ≤ k) {S : Finset ι} {bLoc : ι → Matrix (Fin m) (Fin m) ℂ → ℂ → ℂ}
    {B Y : Matrix (Fin m) (Fin m) ℂ} (hB : B.PosDef) (hY : Y.PosDef)
    (hLoc : ∀ v ∈ S, bLoc v B (k : ℂ) ≠ 0) :
    hermitianEisensteinHolomorphicCoeff k S bLoc B Y ≠ 0 := by
  rw [hermitianEisensteinHolomorphicCoeff, hermitianFourierCoeff]
  exact mul_ne_zero (hermitianWhittakerHolomorphic_ne_zero hmk hB hY)
    (Finset.prod_ne_zero_iff.mpr hLoc)
/-- Global holomorphic weight-`k` Shimura-Siegel-Weil Fourier coefficient specialized to
`localUnimodularDensity` across a finite set `S` of split, inert, and ramified places. -/
noncomputable def shimuraUnimodularCoeff {m : ℕ} (n k : ℕ) {ι : Type*}
    (S : Finset ι) (pk : ι → LocalPlaceKind) (q : ι → ℕ) (epsL epsW : ι → ℤ)
    (B Y : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  hermitianEisensteinHolomorphicCoeff k S
    (fun v _ _ ↦ (localUnimodularDensity (pk v) (q v) n m (epsL v) (epsW v) : ℂ)) B Y
/-- Exact factorization of `shimuraUnimodularCoeff` into `hermitianWhittakerHolomorphic` times
the rational Eulerian `genusDensityProduct` of `localUnimodularDensity`. -/
theorem shimuraUnimodularCoeff_eq_arch_mul_genus {m : ℕ} (n k : ℕ) {ι : Type*}
    (S : Finset ι) (pk : ι → LocalPlaceKind) (q : ι → ℕ) (epsL epsW : ι → ℤ)
    (B Y : Matrix (Fin m) (Fin m) ℂ) :
    shimuraUnimodularCoeff n k S pk q epsL epsW B Y =
      hermitianWhittakerHolomorphic m k B Y *
        (genusDensityProduct S
          (fun v ↦ localUnimodularDensity (pk v) (q v) n m (epsL v) (epsW v)) : ℂ) := by
  rw [shimuraUnimodularCoeff, hermitianEisensteinHolomorphicCoeff, hermitianFourierCoeff,
    genusDensityProduct_def, Rat.cast_prod]
/-- Global Shimura-Siegel-Weil strict nonvanishing of `shimuraUnimodularCoeff` on `B > 0, Y > 0`
whenever `m ≤ k`, `m < n`, and every place `v ∈ S` has `2 ≤ q v` and unit signs in `{±1}`. -/
theorem shimuraUnimodularCoeff_ne_zero_of_lt {m n k : ℕ} {ι : Type*}
    (hmk : m ≤ k) (hmn : m < n) {S : Finset ι}
    {pk : ι → LocalPlaceKind} {q : ι → ℕ} {epsL epsW : ι → ℤ}
    (hq : ∀ v ∈ S, 2 ≤ q v) (hepsL : ∀ v ∈ S, epsL v = 1 ∨ epsL v = -1)
    (hepsW : ∀ v ∈ S, epsW v = 1 ∨ epsW v = -1)
    {B Y : Matrix (Fin m) (Fin m) ℂ} (hB : B.PosDef) (hY : Y.PosDef) :
    shimuraUnimodularCoeff n k S pk q epsL epsW B Y ≠ 0 := by
  rw [shimuraUnimodularCoeff_eq_arch_mul_genus]
  refine mul_ne_zero (hermitianWhittakerHolomorphic_ne_zero hmk hB hY) ?_
  exact_mod_cast (genusDensityProduct_pos fun v hv ↦
    localUnimodularDensity_pos_of_lt (pk v) (hq v hv) hmn (hepsL v hv) (hepsW v hv)).ne'
/-- Unramified Hironaka-Ikeda specialization: for even ambient rank `2r ≥ m` and unramified places
`S`, evaluating `hermitianEisensteinHolomorphicCoeff` on `localSingularSeriesPoly` and
`ikedaDiagPoly` at `e = 0` and `X = q_v^{-2r}` equals `shimuraUnimodularCoeff`. -/
theorem shimuraIkedaUnramified_eq_unimodular {m r k : ℕ} {ι : Type*} (hm : m ≤ 2 * r)
    {S : Finset ι} {pk : ι → LocalPlaceKind} {q : ι → ℕ} (epsL epsW : ι → ℤ)
    (hunram : ∀ v ∈ S, pk v ≠ .ramified) (hq : ∀ v ∈ S, 0 < q v)
    (B Y : Matrix (Fin m) (Fin m) ℂ) :
    hermitianEisensteinHolomorphicCoeff k S
      (fun v _ _ ↦ (localSingularSeriesPoly (pk v) (q v) m
        (ikedaDiagPoly (quadUniformizerSign (pk v)) (q v) (0 : Fin m → ℕ))
        (((q v : ℚ) ^ (2 * r))⁻¹) : ℂ)) B Y =
      shimuraUnimodularCoeff (2 * r) k S pk q epsL epsW B Y := by
  rw [shimuraUnimodularCoeff, hermitianEisensteinHolomorphicCoeff,
    hermitianEisensteinHolomorphicCoeff, hermitianFourierCoeff, hermitianFourierCoeff]
  refine congrArg (hermitianWhittakerHolomorphic m k B Y * ·)
    (Finset.prod_congr rfl fun v hv ↦ ?_)
  exact congrArg Rat.cast
    (localSingularSeriesPoly_unramified_unimodular (hunram v hv) (hq v hv) hm (epsL v) (epsW v))
/-- Truncated Hermitian Fourier series partial sum over a finite set `ℱ` of dual indices. -/
noncomputable def hermitianFourierPartialSum {m : ℕ} (ℱ : Finset (Matrix (Fin m) (Fin m) ℂ))
    (coeff : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ → ℂ → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (s : ℂ) : ℂ :=
  ∑ B ∈ ℱ, coeff B (hermitianImagPart Z) s * hermitianFourierChar B (hermitianRealPart Z)
/-- Invariance of `hermitianFourierPartialSum` under dual-lattice translations `Z ↦ Z + Λ`. -/
theorem hermitianFourierPartialSum_add_of_mem_dual {m : ℕ}
    {L : Set (Matrix (Fin m) (Fin m) ℂ)} {ℱ : Finset (Matrix (Fin m) (Fin m) ℂ)}
    (hℱ : ∀ B ∈ ℱ, B ∈ dualHermitianLattice L)
    (coeff : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ → ℂ → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) {Λ : Matrix (Fin m) (Fin m) ℂ}
    (hΛ_mem : Λ ∈ L) (hΛ_herm : Λ.IsHermitian) (s : ℂ) :
    hermitianFourierPartialSum ℱ coeff (Z + Λ) s = hermitianFourierPartialSum ℱ coeff Z s := by
  rw [hermitianFourierPartialSum, hermitianFourierPartialSum,
    hermitianImagPart_add_of_isHermitian Z hΛ_herm,
    hermitianRealPart_add_of_isHermitian Z hΛ_herm]
  exact Finset.sum_congr rfl fun B hB ↦ by
    rw [hermitianFourierChar_periodic_of_mem_dual (hℱ B hB) hΛ_mem]
/-- Nonnegativity of `Re Tr(B A)` when `B` and `A` are positive semidefinite. -/
theorem re_trace_mul_nonneg_of_posSemidef {m : ℕ} {B A : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (Matrix.trace (B * A)).re := by
  set U : Matrix (Fin m) (Fin m) ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  set D : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues)
  have hspec : B = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hB.isHermitian.spectral_theorem
  have htr : Matrix.trace (B * A) = Matrix.trace (D * (Uᴴ * A * U)) := by
    rw [hspec, Matrix.mul_assoc U D Uᴴ, Matrix.trace_mul_cycle U (D * Uᴴ) A]
    calc
      Matrix.trace (A * U * (D * Uᴴ)) = Matrix.trace ((A * U) * D * Uᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (A * U) * D) := Matrix.trace_mul_cycle (A * U) D Uᴴ
      _ = Matrix.trace (D * (Uᴴ * A * U)) := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
  set M := Uᴴ * A * U
  have hM : M.PosSemidef := hA.conjTranspose_mul_mul_same U
  have hdiag : Matrix.trace (D * M) = ∑ i : Fin m, (hB.isHermitian.eigenvalues i : ℂ) * M i i := by
    simp [Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul]
  rw [htr, hdiag, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hMii_le : (0 : ℂ) ≤ M i i := hM.diag_nonneg
  rw [Complex.le_def] at hMii_le
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hB.eigenvalues_nonneg i) hMii_le.1
/-- Koecher decay `‖exp(2 π i Tr(B Z))‖ ≤ exp(-2 π c Re(Tr B))` on `Im Z - c I_m ≥ 0`. -/
theorem norm_holomorphicMode_le_of_siegelLowerBound {m : ℕ}
    {B Z : Matrix (Fin m) (Fin m) ℂ} (hB : B.PosDef) {c : ℝ}
    (hY : (hermitianImagPart Z - (c : ℂ) • 1).PosSemidef) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Matrix.trace (B * Z))‖ ≤
      Real.exp (-2 * Real.pi * c * (Matrix.trace B).re) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  conv_lhs => rw [← hermitianRealPart_add_I_smul_hermitianImagPart Z]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_mul_eq_ofReal_hermitianTracePairing hB.isHermitian (isHermitian_hermitianRealPart Z),
    trace_mul_eq_ofReal_hermitianTracePairing hB.isHermitian (isHermitian_hermitianImagPart Z)]
  have hexp_alg : 2 * (Real.pi : ℂ) * Complex.I *
      ((hermitianTracePairing B (hermitianRealPart Z) : ℂ) +
        Complex.I * (hermitianTracePairing B (hermitianImagPart Z) : ℂ)) =
      ((-2 * Real.pi * hermitianTracePairing B (hermitianImagPart Z) : ℝ) : ℂ) +
        ((2 * Real.pi * hermitianTracePairing B (hermitianRealPart Z) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (2 * (Real.pi : ℂ) *
      (hermitianTracePairing B (hermitianImagPart Z) : ℂ)) * Complex.I_sq
  rw [hexp_alg]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hdiff_nonneg := re_trace_mul_nonneg_of_posSemidef hB.posSemidef hY
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hdiff_nonneg
  change 0 ≤ hermitianTracePairing B (hermitianImagPart Z) - c * (Matrix.trace B).re at hdiff_nonneg
  nlinarith [Real.pi_pos]
/-- Vanishing of `hermitianWhittakerHolomorphic` whenever `B` has a strictly negative eigenvalue. -/
theorem hermitianWhittakerHolomorphic_eq_zero_of_neg_eigenvalue {m k : ℕ}
    {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian)
    (hneg : ∃ i : Fin m, hB.eigenvalues i < 0) (Y : Matrix (Fin m) (Fin m) ℂ) :
    hermitianWhittakerHolomorphic m k B Y = 0 := by
  refine hermitianWhittakerHolomorphic_of_not_posDef (fun hpos ↦ ?_) Y
  rcases hneg with ⟨i, hi⟩
  have hpos_i : 0 < hB.eigenvalues i := hpos.eigenvalues_pos i
  linarith
/-- Vanishing of `hermitianEisensteinHolomorphicCoeff` whenever `B` has a negative eigenvalue. -/
theorem hermitianEisensteinHolomorphicCoeff_eq_zero_of_neg_eigenvalue {m : ℕ} (k : ℕ) {ι : Type*}
    (S : Finset ι) (bLoc : ι → Matrix (Fin m) (Fin m) ℂ → ℂ → ℂ)
    {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian)
    (hneg : ∃ i : Fin m, hB.eigenvalues i < 0) (Y : Matrix (Fin m) (Fin m) ℂ) :
    hermitianEisensteinHolomorphicCoeff k S bLoc B Y = 0 := by
  rw [hermitianEisensteinHolomorphicCoeff, hermitianFourierCoeff,
    hermitianWhittakerHolomorphic_eq_zero_of_neg_eigenvalue hB hneg, zero_mul]
/-- Simple-pole factorization at the Shimura convergence barrier `s = (m - 1) + ε` (`ε ≠ 0`),
identifying the nonzero residue factor `π^{m - 1} Γ_{ℋ_{m - 1}}(m - 1) ≠ 0`. -/
theorem mul_shimuraHermitianGamma_barrier_shift {m : ℕ} (hm : 1 ≤ m) {ε : ℂ} (hε : ε ≠ 0) :
    ε * shimuraHermitianGamma m (((m - 1 : ℕ) : ℂ) + ε) =
        (Real.pi : ℂ) ^ (m - 1) * Complex.Gamma (ε + 1) *
          shimuraHermitianGamma (m - 1) (((m - 1 : ℕ) : ℂ) + ε) ∧
      (Real.pi : ℂ) ^ (m - 1) * shimuraHermitianGamma (m - 1) ((m - 1 : ℕ) : ℂ) ≠ 0 := by
  set d := m - 1
  have hmd : d + 1 = m := Nat.sub_add_cancel hm
  refine ⟨?_, mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (shimuraHermitianGamma_ne_zero_of_re_gt (by simp))⟩
  rw [← hmd, shimuraHermitianGamma_succ, add_sub_cancel_left]
  calc
    ε * ((Real.pi : ℂ) ^ d * Complex.Gamma ε * shimuraHermitianGamma d ((d : ℂ) + ε))
      = (Real.pi : ℂ) ^ d * (ε * Complex.Gamma ε) * shimuraHermitianGamma d ((d : ℂ) + ε) := by
        ring
    _ = (Real.pi : ℂ) ^ d * Complex.Gamma (ε + 1) * shimuraHermitianGamma d ((d : ℂ) + ε) := by
        rw [(Complex.Gamma_add_one ε hε).symm]
private lemma norm_Gamma_one_add_le_nat_add {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ‖Complex.Gamma (1 + (ε : ℂ))‖ ≤ ‖Complex.Gamma (((d + 1 : ℕ) : ℂ) + (ε : ℂ))‖ := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hre : 1 ≤ (((k + 1 : ℕ) : ℂ) + (ε : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hstep := Complex.norm_Gamma_le_norm_Gamma_add_one
      (hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    have hadd : (((k + 1 : ℕ) : ℂ) + (ε : ℂ)) + 1 = ((k + 2 : ℕ) : ℂ) + (ε : ℂ) := by
      push_cast
      ring
    rw [hadd] at hstep
    exact ih.trans hstep
/-- Sharpness of `Re(s) > m - 1`: `‖shimuraHermitianGamma m s‖` blows up near `m - 1`. -/
theorem exists_shimuraHermitianGamma_norm_gt_near_barrier {m : ℕ} (hm : 1 ≤ m)
    (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℂ, (m : ℝ) - 1 < s.re ∧ s.re < (m : ℝ) - 1 + δ ∧
      M < ‖shimuraHermitianGamma m s‖ := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp
    Complex.differentiableAt_Gamma_one.continuousAt (1 / 2) (by positivity)
  set Bnd : ℝ := max M 0 + 1
  have hBnd_pos : 0 < Bnd := by positivity
  set ε : ℝ := min (min (δ / 2) (δ₀ / 2)) (1 / (2 ^ m * Bnd))
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hδ) (half_pos hδ₀_pos)) (by positivity)
  have hε_lt_δ : ε < δ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hε_lt_δ₀ : ε < δ₀ :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀_pos))
  have hε_le_inv : ε ≤ 1 / (2 ^ m * Bnd) := min_le_right _ _
  have hG1 : 1 / 2 ≤ ‖Complex.Gamma (1 + (ε : ℂ))‖ := by
    have hdist : dist (1 + (ε : ℂ)) 1 < δ₀ := by
      simpa [dist_eq_norm, Real.norm_of_nonneg hε_pos.le] using hε_lt_δ₀
    have hnear := hδ₀ hdist
    rw [Complex.Gamma_one, dist_eq_norm] at hnear
    have htri : (1 : ℝ) - ‖Complex.Gamma (1 + (ε : ℂ))‖ ≤ ‖Complex.Gamma (1 + (ε : ℂ)) - 1‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) (Complex.Gamma (1 + (ε : ℂ)))
    linarith
  set k := m - 1
  have hmk : k + 1 = m := Nat.sub_add_cancel hm
  have hk_cast : (k : ℝ) = (m : ℝ) - 1 := by
    have hm_eq : ((k + 1 : ℕ) : ℝ) = (m : ℝ) := congrArg Nat.cast hmk
    push_cast at hm_eq
    linarith
  set s : ℂ := (k : ℂ) + (ε : ℂ)
  refine ⟨s, ?_, ?_, ?_⟩
  · simp only [s, Complex.add_re, Complex.natCast_re, Complex.ofReal_re, hk_cast]
    linarith
  · simp only [s, Complex.add_re, Complex.natCast_re, Complex.ofReal_re, hk_cast]
    linarith
  · rw [shimuraHermitianGamma, ← hmk, Finset.prod_range_succ, norm_mul, norm_mul, norm_prod]
    have hpi_ge : 1 ≤ ‖(Real.pi : ℂ) ^ ((k + 1) * (k + 1 - 1) / 2)‖ := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      exact one_le_pow₀ (by linarith [Real.two_le_pi])
    have hlast : 1 / (2 * ε) ≤ ‖Complex.Gamma (s - (k : ℂ))‖ := by
      rw [show s - (k : ℂ) = (ε : ℂ) by simp [s]]
      have hnrec := congrArg norm
        (Complex.Gamma_add_one (ε : ℂ) (Complex.ofReal_ne_zero.mpr hε_pos.ne'))
      rw [add_comm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le] at hnrec
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hrest : ∀ r ≤ k,
        (1 / 2 : ℝ) ^ r ≤ ∏ j ∈ Finset.range r, ‖Complex.Gamma (s - (j : ℂ))‖ := by
      intro r hr
      induction r with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, Finset.prod_range_succ]
        have hn_lt : n < k := Nat.lt_of_succ_le hr
        set d := k - 1 - n
        have hd_eq : s - (n : ℂ) = ((d + 1 : ℕ) : ℂ) + (ε : ℂ) := by
          have hkn : (k : ℂ) - (n : ℂ) = ((d + 1 : ℕ) : ℂ) := by
            rw [← Nat.cast_sub hn_lt.le, show k - n = d + 1 by omega]
          simpa [s, sub_eq_add_neg, add_right_comm] using congrArg (· + (ε : ℂ)) hkn
        have hterm : 1 / 2 ≤ ‖Complex.Gamma (s - (n : ℂ))‖ := by
          rw [hd_eq]
          exact hG1.trans (norm_Gamma_one_add_le_nat_add hε_pos d)
        exact mul_le_mul (ihn (Nat.le_of_succ_le hr)) hterm (by positivity) (by positivity)
    have inner_ge := mul_le_mul (hrest k le_rfl) hlast (by positivity) (by positivity)
    have hpow_eq : (1 / 2 : ℝ) ^ k * (1 / (2 * ε)) = 1 / (2 ^ m * ε) := by
      have hk2 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
        rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
      rw [← hmk, pow_succ]
      field_simp [hε_pos.ne']
      nlinarith [hk2]
    have hprod_ge : 1 / (2 ^ m * ε) ≤ ‖(Real.pi : ℂ) ^ ((k + 1) * (k + 1 - 1) / 2)‖ *
        ((∏ j ∈ Finset.range k, ‖Complex.Gamma (s - (j : ℂ))‖) *
          ‖Complex.Gamma (s - (k : ℂ))‖) := by
      calc
        1 / (2 ^ m * ε) = 1 * ((1 / 2 : ℝ) ^ k * (1 / (2 * ε))) := by rw [one_mul, hpow_eq]
        _ ≤ _ := mul_le_mul hpi_ge inner_ge (by positivity) (by positivity)
    have hBnd_le : Bnd ≤ 1 / (2 ^ m * ε) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        Bnd * (2 ^ m * ε) = (2 ^ m * Bnd) * ε := by ring
        _ ≤ (2 ^ m * Bnd) * (1 / (2 ^ m * Bnd)) :=
          mul_le_mul_of_nonneg_left hε_le_inv (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    linarith [le_max_left M 0]
/-- Explicit nonsingular indefinite rank-`m` Hermitian matrix `diag(-1, 1, ..., 1)`. -/
def indefiniteHermitianDiag (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then (-1 : ℂ) else 1)
/-- `indefiniteHermitianDiag m` is Hermitian for every `m`. -/
theorem isHermitian_indefiniteHermitianDiag (m : ℕ) :
    (indefiniteHermitianDiag m).IsHermitian := by
  rw [indefiniteHermitianDiag, Matrix.IsHermitian, diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  by_cases hi : i.val = 0
  · simp [hi]
  · simp [hi]
/-- For `m ≥ 1`, `indefiniteHermitianDiag m` is nonsingular with determinant `-1`. -/
theorem det_indefiniteHermitianDiag {m : ℕ} (hm : 1 ≤ m) :
    (indefiniteHermitianDiag m).det = -1 := by
  rw [indefiniteHermitianDiag, Matrix.det_diagonal]
  set i₀ : Fin m := ⟨0, hm⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : ∏ j ∈ Finset.univ.erase i₀, (if j.val = 0 then (-1 : ℂ) else 1) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj_val : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    simp [hj_val]
  simp [i₀, hrest]
/-- For `m ≥ 1`, `indefiniteHermitianDiag m` is not positive definite. -/
theorem not_posDef_indefiniteHermitianDiag {m : ℕ} (hm : 1 ≤ m) :
    ¬ (indefiniteHermitianDiag m).PosDef := by
  intro hpos
  let i₀ : Fin m := ⟨0, hm⟩
  have hdiag : (0 : ℂ) ≤ indefiniteHermitianDiag m i₀ i₀ := hpos.posSemidef.diag_nonneg
  have hval : indefiniteHermitianDiag m i₀ i₀ = -1 := by simp [indefiniteHermitianDiag, i₀]
  rw [hval, Complex.le_def] at hdiag
  norm_num at hdiag
/-- Compiled Koecher sharpness in rank `m ≥ 2`: `indefiniteHermitianDiag m` produces unbounded
holomorphic modes `exp(2 π i Tr(B Z))` on the Siegel region `Im Z - I_m ≥ 0`. -/
theorem exists_siegelRay_norm_gt_indefiniteHermitianDiag {m : ℕ} (hm : 2 ≤ m) (M : ℝ) :
    ∃ Z ∈ hermitianTubeDomain m, (hermitianImagPart Z - 1).PosSemidef ∧
      M < ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        Matrix.trace (indefiniteHermitianDiag m * Z))‖ := by
  set t : ℝ := max 1 ((m : ℝ) + max M 0)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set d : Fin m → ℝ := fun i ↦ if i.val = 0 then 1 + t else 1
  have hd_pos : ∀ i : Fin m, 0 < d i := fun i ↦ by
    dsimp only [d]
    split_ifs
    · linarith
    · exact zero_lt_one
  set Y : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  set Z : Matrix (Fin m) (Fin m) ℂ := Complex.I • Y
  have hY_herm : Y.IsHermitian := by
    rw [Matrix.IsHermitian, diagonal_conjTranspose]
    exact congrArg Matrix.diagonal (funext fun i ↦ Complex.conj_ofReal (d i))
  have hZ_mem : Z ∈ hermitianTubeDomain m := by
    simpa [Z, Y] using add_I_smul_diagonal_mem_hermitianTubeDomain
      (Matrix.isHermitian_zero : (0 : Matrix (Fin m) (Fin m) ℂ).IsHermitian) hd_pos
  have hZ_im : hermitianImagPart Z = Y := by
    simpa [Z] using hermitianImagPart_of_isHermitian
      (Matrix.isHermitian_zero : (0 : Matrix (Fin m) (Fin m) ℂ).IsHermitian) hY_herm
  refine ⟨Z, hZ_mem, ?_, ?_⟩
  · rw [hZ_im]
    have hsub : Y - 1 = Matrix.diagonal (fun i : Fin m ↦
        ((if i.val = 0 then t else 0 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Y, d, Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        split_ifs
        · push_cast
          ring
        · push_cast
          ring
      · simp [Y, hij]
    rw [hsub]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    rw [Pi.zero_apply, Complex.zero_le_real]
    split_ifs
    · exact ht_pos.le
    · exact le_rfl
  · rw [Complex.norm_exp]
    have hprod : indefiniteHermitianDiag m * Z = Matrix.diagonal (fun i : Fin m ↦
        if i.val = 0 then -Complex.I * (1 + (t : ℂ)) else Complex.I) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [indefiniteHermitianDiag, Z, Y, d, Matrix.mul_smul, Matrix.diagonal_mul_diagonal,
          Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        split_ifs
        · push_cast
          ring
        · push_cast
          ring
      · simp [indefiniteHermitianDiag, Z, Y, hij]
    have htr : Matrix.trace (indefiniteHermitianDiag m * Z) =
        -Complex.I * (1 + (t : ℂ)) + ((m - 1 : ℕ) : ℂ) * Complex.I := by
      rw [hprod, Matrix.trace_diagonal]
      let i₀ : Fin m := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hcongr : ∑ j ∈ Finset.univ.erase i₀,
          (if j.val = 0 then -Complex.I * (1 + (t : ℂ)) else Complex.I) =
          (Finset.univ.erase i₀).sum (fun _ ↦ Complex.I) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_val : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        simp [hj_val]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    have halg : 2 * (Real.pi : ℂ) * Complex.I *
        (-Complex.I * (1 + (t : ℂ)) + ((m - 1 : ℕ) : ℂ) * Complex.I) =
        ((2 * Real.pi * (1 + t - ((m - 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      linear_combination (-2 * (Real.pi : ℂ) * (1 + (t : ℂ) - ((m - 1 : ℕ) : ℂ))) * Complex.I_sq
    rw [htr, halg, Complex.ofReal_re, Nat.cast_sub (by omega), Nat.cast_one]
    have ht_ge : (m : ℝ) + max M 0 ≤ t := le_max_right _ _
    have h1 : max M 0 + 2 ≤ 1 + t - ((m : ℝ) - 1) := by linarith
    have hexp_arg : max M 0 + 1 < 2 * Real.pi * (1 + t - ((m : ℝ) - 1)) := by
      nlinarith [Real.two_le_pi, le_max_right M 0]
    linarith [Real.add_one_le_exp (2 * Real.pi * (1 + t - ((m : ℝ) - 1))), le_max_left M 0]

end NumberTheory.Automorphic
