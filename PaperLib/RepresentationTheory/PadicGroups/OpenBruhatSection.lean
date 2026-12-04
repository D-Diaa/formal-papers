module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Open Doubling Bruhat Cell and Entire Siegel Section Pushforward

Following S. Rallis (1987, *Lecture Notes in Math.* 1245, Springer), E. M. Lapid and S. Rallis
(2005, *Ohio State Univ. Math. Res. Inst. Publ.* 11, de Gruyter, 309-359, Proposition 2), and
S. Yamana (2014, *Invent. Math.* 196, 651-732, Section 4.1), we formalize the unitary doubling
embedding into the polarized doubled Hermitian group, the exact diagonal stabilizer of the Siegel
parabolic subgroup, the Zariski-open big Bruhat cell with unique Cayley-ratio orbit recovery, the
complex-linear pushforward of Cayley-open test functions to entire Siegel sections, indefinite
unitary ground producers in ranks two and three, and antipodal and characteristic-two sharpness
counterexamples.

## Main declarations

* Non-degenerate Hermitian and unitary matrix predicates together with doubled Gram forms.
* Polarization change-of-basis matrices and the polarized doubling ring homomorphism.
* Siegel parabolic stabilizer, Zariski-open cell, and unique Bruhat-Cayley orbit recovery.
* Local determinant norms, entire Siegel section pushforward, and parameter-independent integrals.
* Rank-two and rank-three indefinite unitary ground producers and sharpness counterexamples.

## Source correspondence

* S. Rallis, *L-Functions and the Oscillator Representation*, LNM 1245, Springer, 1987.
* E. M. Lapid and S. Rallis, Ohio State Univ. Math. Res. Inst. Publ. 11, 2005, 309-359, Prop. 2.
* S. Yamana, *Invent. Math.* 196 (2014), 651-732, Section 4.1. -/

@[expose] public section

namespace RepresentationTheory.PadicGroups.OpenBruhatSection
open Matrix

/-! ### Section 1: Unitary Group and Doubled Hermitian Gram Forms -/
section UnitaryAndGram
/-- Non-degenerate Hermitian form predicate requiring conjugate-symmetry and unit determinant. -/
def IsHermitianForm {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [StarRing R] (Φ
    : Matrix ι ι R) : Prop := Φᴴ = Φ ∧ IsUnit Φ.det
@[scoped simp] theorem isHermitianForm_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
    [CommRing R] [StarRing R] (Φ : Matrix ι ι R) : IsHermitianForm Φ ↔ Φᴴ = Φ ∧ IsUnit Φ.det :=
    Iff.rfl
/-- The identity matrix defines a non-degenerate Hermitian form over every commutative star-ring. -/
theorem isHermitianForm_one {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [StarRing R] : IsHermitianForm (1 : Matrix ι ι R) := by
  refine ⟨conjTranspose_one, ?_⟩
  rw [det_one]
  exact isUnit_one
/-- Negating a non-degenerate Hermitian form preserves non-degeneracy and conjugate-symmetry. -/
theorem isHermitianForm_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [StarRing R] {Φ : Matrix ι ι R} (hΦ : IsHermitianForm Φ) : IsHermitianForm (-Φ) := by
  refine ⟨by rw [conjTranspose_neg, hΦ.1], ?_⟩
  rw [det_neg]
  exact IsUnit.mul (IsUnit.pow (Fintype.card ι) isUnit_one.neg) hΦ.2
/-- Unitary group membership predicate requiring congruence invariance of the Gram matrix. -/
def IsUnitaryElem {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [StarRing R]
    (Φ g : Matrix ι ι R) : Prop := gᴴ * Φ * g = Φ
@[scoped simp] theorem isUnitaryElem_iff {ι : Type*} [Fintype ι] {R : Type*}
    [CommRing R] [StarRing R] (Φ g : Matrix ι ι R) : IsUnitaryElem Φ g ↔ gᴴ * Φ * g = Φ := Iff.rfl
/-- The identity matrix preserves every Hermitian Gram matrix. -/
theorem isUnitaryElem_one {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [StarRing
    R] (Φ : Matrix ι ι R) : IsUnitaryElem Φ 1 := by simp [IsUnitaryElem]
/-- The negative identity matrix preserves every Hermitian Gram matrix. -/
theorem isUnitaryElem_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [StarRing R] (Φ : Matrix ι ι R) : IsUnitaryElem Φ (-1) := by simp [IsUnitaryElem]
/-- The unitary locus of a Gram matrix is closed under matrix multiplication. -/
theorem IsUnitaryElem.mul {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [StarRing
    R] {Φ g h : Matrix ι ι R} (hg : IsUnitaryElem Φ g) (hh : IsUnitaryElem Φ h) : IsUnitaryElem Φ (g
    * h) := by
  unfold IsUnitaryElem at hg hh ⊢
  calc
    (g * h)ᴴ * Φ * (g * h) = hᴴ * (gᴴ * Φ * g) * h := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = hᴴ * Φ * h := by rw [hg]
    _ = Φ := hh
/-- Preserving the negated Gram form is equivalent to preserving the original Gram form. -/
theorem isUnitaryElem_neg_form_iff {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    [StarRing R] (Φ g : Matrix ι ι R) : IsUnitaryElem (-Φ) g ↔ IsUnitaryElem Φ g := by
  unfold IsUnitaryElem
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]
/-- Every matrix preserving a Gram form of invertible determinant has invertible determinant. -/
theorem IsUnitaryElem.isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [StarRing R] {Φ g : Matrix ι ι R} (hΦ : IsUnit Φ.det) (hg : IsUnitaryElem Φ g) : IsUnit g.det :=
    by
  have hprod : IsUnit (gᴴ.det * (Φ.det * g.det)) := by
    rw [← mul_assoc, ← det_mul, ← det_mul, hg]
    exact hΦ
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hprod)
/-- The nonsingular inverse of a unitary matrix with invertible determinant is again unitary. -/
theorem IsUnitaryElem.inv {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [StarRing
    R] {Φ g : Matrix ι ι R} (hg : IsUnitaryElem Φ g) (hdet : IsUnit g.det) : IsUnitaryElem Φ g⁻¹ :=
    by
  have hmul : g * g⁻¹ = 1 := mul_nonsing_inv g hdet
  have hconj : (g⁻¹)ᴴ * gᴴ = 1 := by
    simpa [conjTranspose_mul, conjTranspose_one] using congr_arg conjTranspose hmul
  unfold IsUnitaryElem at hg ⊢
  calc
    (g⁻¹)ᴴ * Φ * g⁻¹ = (g⁻¹)ᴴ * (gᴴ * Φ * g) * g⁻¹ := by rw [hg]
    _ = ((g⁻¹)ᴴ * gᴴ) * Φ * (g * g⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Φ := by simp [hconj, hmul]
/-- Unitary matrices of a non-degenerate Hermitian form preserve the inverse Gram matrix. -/
theorem IsUnitaryElem.dual_inv_rel {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    [StarRing R] {Φ g : Matrix ι ι R} (hΦ : IsHermitianForm Φ) (hg : IsUnitaryElem Φ g) : g * Φ⁻¹ *
    gᴴ = Φ⁻¹ := by
  have hdet : IsUnit g.det := hg.isUnit_det hΦ.2
  have hginv : (g⁻¹)ᴴ * Φ * g⁻¹ = Φ := hg.inv hdet
  have hΦmul : Φ * Φ⁻¹ = 1 := mul_nonsing_inv Φ hΦ.2
  have hΦmul' : Φ⁻¹ * Φ = 1 := nonsing_inv_mul Φ hΦ.2
  have hgmul : g * g⁻¹ = 1 := mul_nonsing_inv g hdet
  have hgconj : gᴴ * (g⁻¹)ᴴ = 1 := by
    simpa [conjTranspose_mul, conjTranspose_one] using
      congr_arg conjTranspose (nonsing_inv_mul g hdet)
  have hprod : (g * Φ⁻¹ * gᴴ) * Φ = 1 := by
    calc
      (g * Φ⁻¹ * gᴴ) * Φ = (g * Φ⁻¹ * gᴴ) * ((g⁻¹)ᴴ * Φ * g⁻¹) := by rw [hginv]
      _ = g * Φ⁻¹ * (gᴴ * (g⁻¹)ᴴ) * Φ * g⁻¹ := by simp only [Matrix.mul_assoc]
      _ = g * (Φ⁻¹ * Φ) * g⁻¹ := by simp [hgconj, Matrix.mul_assoc]
      _ = 1 := by simp [hΦmul', hgmul]
  calc
    g * Φ⁻¹ * gᴴ = (g * Φ⁻¹ * gᴴ) * (Φ * Φ⁻¹) := by simp [hΦmul]
    _ = ((g * Φ⁻¹ * gᴴ) * Φ) * Φ⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Φ⁻¹ := by simp [hprod]
/-- Unpolarized block-diagonal doubled Gram matrix on a Hermitian space and its opposite. -/
def doubledDiagForm {n : ℕ} {R : Type*} [CommRing R] (Φ : Matrix (Fin n) (Fin n) R) : Matrix (Fin n
    ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks Φ 0 0 (-Φ)
/-- The split Hermitian Gram matrix on the doubled space in polarized isotropic coordinates. -/
def doubledSplitForm {n : ℕ} {R : Type*} [CommRing R] (Φ : Matrix (Fin n) (Fin n) R) : Matrix (Fin n
    ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks 0 Φ Φ 0
/-- The polarized split doubled Gram form of a non-degenerate Hermitian form is non-degenerate. -/
theorem isHermitianForm_doubledSplitForm {n : ℕ} {R : Type*} [CommRing R] [StarRing R] {Φ : Matrix
    (Fin n) (Fin n) R} (hΦ : IsHermitianForm Φ) : IsHermitianForm (doubledSplitForm Φ) := by
  refine ⟨by simp [doubledSplitForm, fromBlocks_conjTranspose, hΦ.1], ?_⟩
  let S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks 0 1 1 0
  have hswap_sq : S * S = 1 := by simp [S, fromBlocks_multiply, fromBlocks_one]
  have hswap_unit : IsUnit S.det := by
    have hdet : IsUnit (S.det * S.det) := by
      rw [← det_mul, hswap_sq, det_one]
      exact isUnit_one
    exact isUnit_of_mul_isUnit_left hdet
  have hfac : doubledSplitForm Φ = S * fromBlocks Φ 0 0 Φ := by
    simp [S, doubledSplitForm, fromBlocks_multiply]
  rw [hfac, det_mul, det_fromBlocks_zero₂₁]
  exact IsUnit.mul hswap_unit (IsUnit.mul hΦ.2 hΦ.2)
/-- Nonsingular inverse of the split doubled Gram form equals the split form of the inverse. -/
theorem doubledSplitForm_inv {n : ℕ} {R : Type*} [CommRing R] {Φ : Matrix (Fin n) (Fin n) R} (hΦ :
    IsUnit Φ.det) : (doubledSplitForm Φ)⁻¹ = doubledSplitForm Φ⁻¹ := by
  apply inv_eq_right_inv
  simp [doubledSplitForm, fromBlocks_multiply, mul_nonsing_inv Φ hΦ, fromBlocks_one]
end UnitaryAndGram

/-! ### Section 2: Polarization Change-of-Basis and Polarized Doubling Embedding -/
section PolarizedDoubling
/-- Integral polarization matrix mapping diagonal and anti-diagonal blocks to direct-sum form. -/
def polarizerMat (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    fromBlocks 1 1 1 (-1)
/-- The unnormalized polarized doubling block matrix over an arbitrary commutative ring. -/
def rawDoublingBlock {n : ℕ} {R : Type*} [CommRing R] (g₁ g₂ : Matrix (Fin n) (Fin n) R) : Matrix
    (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks (g₁ + g₂) (g₁ - g₂) (g₁ - g₂) (g₁ + g₂)
/-- The polarization change-of-basis matrix is conjugate-symmetric over any star-ring. -/
theorem polarizerMat_conjTranspose (n : ℕ) (R : Type*) [CommRing R] [StarRing R] : (polarizerMat n
    R)ᴴ = polarizerMat n R := by simp [polarizerMat, fromBlocks_conjTranspose]
/-- Squaring the polarization change-of-basis matrix yields twice the doubled identity matrix. -/
theorem polarizerMat_sq (n : ℕ) (R : Type*) [CommRing R] : polarizerMat n R * polarizerMat n R = (2
    : R) • 1 := by
  calc
    polarizerMat n R * polarizerMat n R
        = fromBlocks ((1 : Matrix (Fin n) (Fin n) R) + 1) 0 0 (1 + 1) := by
      simp [polarizerMat, fromBlocks_multiply]
    _ = fromBlocks ((2 : R) • (1 : Matrix (Fin n) (Fin n) R))
          ((2 : R) • (0 : Matrix (Fin n) (Fin n) R))
          ((2 : R) • (0 : Matrix (Fin n) (Fin n) R))
          ((2 : R) • (1 : Matrix (Fin n) (Fin n) R)) := by rw [two_smul, smul_zero]
    _ = (2 : R) • fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0 1 := by rw [← fromBlocks_smul]
    _ = (2 : R) • 1 := by rw [fromBlocks_one]
/-- Conjugating a block-diagonal pair by the polarization matrix gives the raw doubling block. -/
theorem polarizerMat_conj_fromBlocks {n : ℕ} {R : Type*} [CommRing R] (g₁ g₂ : Matrix (Fin n) (Fin
    n) R) : polarizerMat n R * fromBlocks g₁ 0 0 g₂ * polarizerMat n R = rawDoublingBlock g₁ g₂ :=
    by
  simp [polarizerMat, rawDoublingBlock, fromBlocks_multiply, sub_eq_add_neg]
/-- Congruence of the block-diagonal doubled Gram form gives twice the split Gram form. -/
theorem polarizerMat_conj_doubledDiagForm {n : ℕ} {R : Type*} [CommRing R] [StarRing R] (Φ : Matrix
    (Fin n) (Fin n) R) : (polarizerMat n R)ᴴ * doubledDiagForm Φ * polarizerMat n R = (2 : R) •
    doubledSplitForm Φ := by
  rw [polarizerMat_conjTranspose]
  calc
    polarizerMat n R * doubledDiagForm Φ * polarizerMat n R
        = fromBlocks 0 (Φ + Φ) (Φ + Φ) 0 := by
      simp [polarizerMat, doubledDiagForm, fromBlocks_multiply]
    _ = fromBlocks 0 ((2 : R) • Φ) ((2 : R) • Φ) 0 := by rw [two_smul]
    _ = (2 : R) • doubledSplitForm Φ := by simp [doubledSplitForm, fromBlocks_smul]
/-- The half-scaled polarization matrix over a field. -/
noncomputable def polarizerInv (n : ℕ) (E : Type*) [Field E] : Matrix (Fin n ⊕ Fin n)
    (Fin n ⊕ Fin n) E := (2 : E)⁻¹ • polarizerMat n E
/-- Polarized doubling embedding of matrix pairs into diagonal Siegel coordinates. -/
noncomputable def polarizedDoubling {n : ℕ} {E : Type*} [Field E] (g₁ g₂ : Matrix (Fin n) (Fin n)
    E) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E :=
  (2 : E)⁻¹ • fromBlocks (g₁ + g₂) (g₁ - g₂) (g₁ - g₂) (g₁ + g₂)
/-- Right-multiplying the polarization matrix by its scaled counterpart gives the identity. -/
@[scoped simp] theorem polarizerMat_mul_polarizerInv (n : ℕ) (E : Type*) [Field E] [CharZero E] :
    polarizerMat n E * polarizerInv n E = 1 := by
  unfold polarizerInv
  rw [Matrix.mul_smul, polarizerMat_sq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
/-- Left-multiplying the polarization matrix by its scaled counterpart gives the identity. -/
@[scoped simp] theorem polarizerInv_mul_polarizerMat (n : ℕ) (E : Type*) [Field E] [CharZero E] :
    polarizerInv n E * polarizerMat n E = 1 := by
  unfold polarizerInv
  rw [Matrix.smul_mul, polarizerMat_sq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
/-- Over a field of characteristic zero, the polarization matrix has invertible determinant. -/
theorem isUnit_det_polarizerMat (n : ℕ) (E : Type*) [Field E] [CharZero E] : IsUnit (polarizerMat n
    E).det := by
  have hdet : IsUnit ((polarizerMat n E).det * (polarizerInv n E).det) := by
    rw [← det_mul, polarizerMat_mul_polarizerInv, det_one]
    exact isUnit_one
  exact isUnit_of_mul_isUnit_left hdet
private theorem polarizerInv_conjTranspose (n : ℕ) (E : Type*) [Field E] [StarRing E] :
    (polarizerInv n E)ᴴ = polarizerInv n E := by
  unfold polarizerInv
  rw [conjTranspose_smul, polarizerMat_conjTranspose, star_inv₀, star_ofNat]
/-- Polarized doubling equals conjugation of the block-diagonal pair by the polarizer matrix. -/
theorem polarizedDoubling_eq_conj {n : ℕ} {E : Type*} [Field E] (g₁ g₂ : Matrix (Fin n) (Fin n) E) :
    polarizedDoubling g₁ g₂ = polarizerMat n E * fromBlocks g₁ 0 0 g₂ * polarizerInv n E := by
  unfold polarizerInv polarizedDoubling
  rw [Matrix.mul_smul, polarizerMat_conj_fromBlocks, rawDoublingBlock]
private theorem polarizedDoubling_eq_inv_conj {n : ℕ} {E : Type*} [Field E] (g₁ g₂ : Matrix (Fin n)
    (Fin n) E) : polarizedDoubling g₁ g₂ = polarizerInv n E * fromBlocks g₁ 0 0 g₂ * polarizerMat n
    E := by
  unfold polarizerInv polarizedDoubling
  rw [Matrix.smul_mul, Matrix.smul_mul, polarizerMat_conj_fromBlocks, rawDoublingBlock]
/-- The polarized doubling embedding maps the zero pair to the zero matrix. -/
@[scoped simp] theorem polarizedDoubling_zero {n : ℕ} {E : Type*} [Field E] :
    polarizedDoubling (0 : Matrix (Fin n) (Fin n) E) 0 = 0 := by
  unfold polarizedDoubling
  simp [fromBlocks_zero]
/-- The polarized doubling embedding maps the identity pair to the doubled identity matrix. -/
@[scoped simp] theorem polarizedDoubling_one {n : ℕ} {E : Type*} [Field E] [CharZero E] :
    polarizedDoubling (1 : Matrix (Fin n) (Fin n) E) 1 = 1 := by
  rw [polarizedDoubling_eq_conj, fromBlocks_one, Matrix.mul_one, polarizerMat_mul_polarizerInv]
/-- The polarized doubling embedding is additive in both matrix arguments. -/
theorem polarizedDoubling_add {n : ℕ} {E : Type*} [Field E] (g₁ g₂ h₁ h₂ : Matrix (Fin n) (Fin n)
    E) : polarizedDoubling (g₁ + h₁) (g₂ + h₂) = polarizedDoubling g₁ g₂ + polarizedDoubling h₁ h₂
    := by
  rw [polarizedDoubling_eq_conj, polarizedDoubling_eq_conj, polarizedDoubling_eq_conj]
  have hadd : fromBlocks (g₁ + h₁) 0 0 (g₂ + h₂) = fromBlocks g₁ 0 0 g₂ + fromBlocks h₁ 0 0 h₂ := by
    simp [fromBlocks_add]
  rw [hadd, Matrix.mul_add, Matrix.add_mul]
/-- Multiplicativity of the polarized doubling embedding on pairs of matrices. -/
theorem polarizedDoubling_mul {n : ℕ} {E : Type*} [Field E] [CharZero E] (g₁ g₂ h₁ h₂ : Matrix (Fin
    n) (Fin n) E) : polarizedDoubling (g₁ * h₁) (g₂ * h₂) = polarizedDoubling g₁ g₂ *
    polarizedDoubling h₁ h₂ := by
  rw [polarizedDoubling_eq_conj, polarizedDoubling_eq_conj, polarizedDoubling_eq_conj]
  have hmul : fromBlocks (g₁ * h₁) 0 0 (g₂ * h₂) = fromBlocks g₁ 0 0 g₂ * fromBlocks h₁ 0 0 h₂ := by
    simp [fromBlocks_multiply]
  calc
    polarizerMat n E * fromBlocks (g₁ * h₁) 0 0 (g₂ * h₂) * polarizerInv n E
        = polarizerMat n E * (fromBlocks g₁ 0 0 g₂ * fromBlocks h₁ 0 0 h₂) * polarizerInv n E := by
      rw [hmul]
    _ = polarizerMat n E * fromBlocks g₁ 0 0 g₂ * (polarizerInv n E * polarizerMat n E) *
          fromBlocks h₁ 0 0 h₂ * polarizerInv n E := by
      simp [polarizerInv_mul_polarizerMat, Matrix.mul_assoc]
    _ = (polarizerMat n E * fromBlocks g₁ 0 0 g₂ * polarizerInv n E) *
          (polarizerMat n E * fromBlocks h₁ 0 0 h₂ * polarizerInv n E) := by
      simp only [Matrix.mul_assoc]
/-- The polarized doubling embedding packaged as a ring homomorphism on pairs of matrices. -/
noncomputable def polarizedDoublingRingHom (n : ℕ) (E : Type*) [Field E] [CharZero E] :
    Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E →+*
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E where
  toFun p := polarizedDoubling p.1 p.2
  map_one' := polarizedDoubling_one
  map_mul' p q := polarizedDoubling_mul p.1 p.2 q.1 q.2
  map_zero' := polarizedDoubling_zero
  map_add' p q := polarizedDoubling_add p.1 p.2 q.1 q.2
@[scoped simp] theorem polarizedDoublingRingHom_apply {n : ℕ} {E : Type*} [Field E] [CharZero E] (p
    : Matrix (Fin n) (Fin n) E × Matrix (Fin n) (Fin n) E) : polarizedDoublingRingHom n E p =
    polarizedDoubling p.1 p.2 := rfl
/-- Determinant of a polarized doubling matrix equals the product of component determinants. -/
theorem polarizedDoubling_det {n : ℕ} {E : Type*} [Field E] [CharZero E] (g₁ g₂ : Matrix (Fin n)
    (Fin n) E) : (polarizedDoubling g₁ g₂).det = g₁.det * g₂.det := by
  rw [polarizedDoubling_eq_conj, det_mul, det_mul, det_fromBlocks_zero₂₁]
  have hdet_inv : (polarizerMat n E).det * (polarizerInv n E).det = 1 := by
    rw [← det_mul, polarizerMat_mul_polarizerInv, det_one]
  calc
    (polarizerMat n E).det * (g₁.det * g₂.det) * (polarizerInv n E).det
        = ((polarizerMat n E).det * (polarizerInv n E).det) * (g₁.det * g₂.det) := by ring
    _ = g₁.det * g₂.det := by rw [hdet_inv, one_mul]
/-- Nonsingular matrix inversion commutes with polarized doubling on invertible components. -/
theorem polarizedDoubling_inv {n : ℕ} {E : Type*} [Field E] [CharZero E] {g₁ g₂ : Matrix (Fin n)
    (Fin n) E} (hg₁ : IsUnit g₁.det) (hg₂ : IsUnit g₂.det) : (polarizedDoubling g₁ g₂)⁻¹ =
    polarizedDoubling g₁⁻¹ g₂⁻¹ := by
  apply inv_eq_right_inv
  rw [← polarizedDoubling_mul, mul_nonsing_inv g₁ hg₁, mul_nonsing_inv g₂ hg₂,
    polarizedDoubling_one]
/-- The polarized doubling embedding is injective in both factors simultaneously. -/
theorem polarizedDoubling_injective {n : ℕ} {E : Type*} [Field E] [CharZero E] (g₁ g₂ h₁ h₂ : Matrix
    (Fin n) (Fin n) E) : polarizedDoubling g₁ g₂ = polarizedDoubling h₁ h₂ ↔ g₁ = h₁ ∧ g₂ = h₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have hconj :
      polarizerInv n E * polarizedDoubling g₁ g₂ * polarizerMat n E =
        polarizerInv n E * polarizedDoubling h₁ h₂ * polarizerMat n E := by rw [heq]
  rw [polarizedDoubling_eq_conj, polarizedDoubling_eq_conj] at hconj
  have hunpack (a b : Matrix (Fin n) (Fin n) E) :
      polarizerInv n E * (polarizerMat n E * fromBlocks a 0 0 b * polarizerInv n E) *
        polarizerMat n E = fromBlocks a 0 0 b := by
    calc
      polarizerInv n E * (polarizerMat n E * fromBlocks a 0 0 b * polarizerInv n E) *
          polarizerMat n E
          = (polarizerInv n E * polarizerMat n E) * fromBlocks a 0 0 b *
              (polarizerInv n E * polarizerMat n E) := by simp only [Matrix.mul_assoc]
      _ = fromBlocks a 0 0 b := by simp
  rw [hunpack g₁ g₂, hunpack h₁ h₂] at hconj
  exact ⟨congr_arg toBlocks₁₁ hconj, congr_arg toBlocks₂₂ hconj⟩
/-- Polarized doubling carries pairs of unitary matrices into the split doubled unitary group. -/
theorem polarizedDoubling_preserves_splitForm {n : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero
    E] {Φ g₁ g₂ : Matrix (Fin n) (Fin n) E} (hg₁ : IsUnitaryElem Φ g₁) (hg₂ : IsUnitaryElem Φ g₂) :
    IsUnitaryElem (doubledSplitForm Φ) (polarizedDoubling g₁ g₂) := by
  have hsplit :
      doubledSplitForm Φ =
        (2 : E)⁻¹ • ((polarizerMat n E)ᴴ * doubledDiagForm Φ * polarizerMat n E) := by
    rw [polarizerMat_conj_doubledDiagForm, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hdiag :
      (fromBlocks g₁ 0 0 g₂)ᴴ * doubledDiagForm Φ * fromBlocks g₁ 0 0 g₂ = doubledDiagForm Φ := by
    unfold IsUnitaryElem at hg₁ hg₂
    simp [doubledDiagForm, fromBlocks_conjTranspose, fromBlocks_multiply, hg₁, hg₂]
  unfold IsUnitaryElem
  rw [polarizedDoubling_eq_inv_conj, hsplit]
  have hconj_prod :
      (polarizerInv n E * fromBlocks g₁ 0 0 g₂ * polarizerMat n E)ᴴ =
        polarizerMat n E * (fromBlocks g₁ 0 0 g₂)ᴴ * polarizerInv n E := by
    simp only [conjTranspose_mul, polarizerMat_conjTranspose, polarizerInv_conjTranspose,
      Matrix.mul_assoc]
  rw [hconj_prod, polarizerMat_conjTranspose]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    polarizerMat n E * (fromBlocks g₁ 0 0 g₂)ᴴ * polarizerInv n E *
        (polarizerMat n E * doubledDiagForm Φ * polarizerMat n E) *
        (polarizerInv n E * fromBlocks g₁ 0 0 g₂ * polarizerMat n E)
        = polarizerMat n E * (fromBlocks g₁ 0 0 g₂)ᴴ *
            (polarizerInv n E * polarizerMat n E) * doubledDiagForm Φ *
            (polarizerMat n E * polarizerInv n E) * fromBlocks g₁ 0 0 g₂ *
            polarizerMat n E := by simp only [Matrix.mul_assoc]
    _ = polarizerMat n E *
          ((fromBlocks g₁ 0 0 g₂)ᴴ * doubledDiagForm Φ * fromBlocks g₁ 0 0 g₂) *
          polarizerMat n E := by
      simp [polarizerInv_mul_polarizerMat, polarizerMat_mul_polarizerInv, Matrix.mul_assoc]
    _ = polarizerMat n E * doubledDiagForm Φ * polarizerMat n E := by rw [hdiag]
end PolarizedDoubling

/-! ### Section 3: Siegel Parabolic, Diagonal Stabilizer, and Open Doubling Bruhat Cell -/
section BruhatCell
/-- Siegel parabolic membership predicate requiring vanishing of the lower-left block. -/
def IsSiegelParabolic {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)
    R) : Prop := M.toBlocks₂₁ = 0
@[scoped simp] theorem isSiegelParabolic_iff {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n ⊕
    Fin n) (Fin n ⊕ Fin n) R) : IsSiegelParabolic M ↔ M.toBlocks₂₁ = 0 := Iff.rfl
private theorem toBlocks21_mul_of_parabolic {n : ℕ} {R : Type*} [CommRing R] {P M : Matrix (Fin n ⊕
    Fin n) (Fin n ⊕ Fin n) R} (hP : IsSiegelParabolic P) : (P * M).toBlocks₂₁ = P.toBlocks₂₂ *
    M.toBlocks₂₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks P, ← fromBlocks_toBlocks M]
  rw [hP]
  simp [fromBlocks_multiply]
private theorem toBlocks22_mul_of_parabolic {n : ℕ} {R : Type*} [CommRing R] {P M : Matrix (Fin n ⊕
    Fin n) (Fin n ⊕ Fin n) R} (hP : IsSiegelParabolic P) : (P * M).toBlocks₂₂ = P.toBlocks₂₂ *
    M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks P, ← fromBlocks_toBlocks M]
  rw [hP]
  simp [fromBlocks_multiply]
/-- The doubled identity matrix belongs to the Siegel parabolic subgroup. -/
theorem isSiegelParabolic_one {n : ℕ} {R : Type*} [CommRing R] : IsSiegelParabolic (1 : Matrix (Fin
    n ⊕ Fin n) (Fin n ⊕ Fin n) R) := by
  rw [IsSiegelParabolic, ← fromBlocks_one]
  rfl
/-- The Siegel parabolic locus is closed under matrix multiplication. -/
theorem IsSiegelParabolic.mul {n : ℕ} {R : Type*} [CommRing R] {P Q : Matrix (Fin n ⊕ Fin n) (Fin n
    ⊕ Fin n) R} (hP : IsSiegelParabolic P) (hQ : IsSiegelParabolic Q) : IsSiegelParabolic (P * Q) :=
    by
  rw [IsSiegelParabolic, toBlocks21_mul_of_parabolic hP, hQ, Matrix.mul_zero]
/-- Determinant of a Siegel parabolic matrix factors as the product of its two Levi blocks. -/
theorem IsSiegelParabolic.det_eq {n : ℕ} {R : Type*} [CommRing R] {P : Matrix (Fin n ⊕ Fin n) (Fin n
    ⊕ Fin n) R} (hP : IsSiegelParabolic P) : P.det = P.toBlocks₁₁.det * P.toBlocks₂₂.det := by
  conv_lhs => rw [← fromBlocks_toBlocks P]
  rw [hP, det_fromBlocks_zero₂₁]
/-- Invertible Siegel parabolic matrices are closed under nonsingular matrix inversion. -/
theorem IsSiegelParabolic.inv {n : ℕ} {R : Type*} [CommRing R] {P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕
    Fin n) R} (hP : IsSiegelParabolic P) (hdet : IsUnit P.det) : IsSiegelParabolic P⁻¹ := by
  have hprod : IsUnit (P.toBlocks₁₁.det * P.toBlocks₂₂.det) := by rwa [← hP.det_eq]
  have h11 : IsUnit P.toBlocks₁₁.det := isUnit_of_mul_isUnit_left hprod
  have h22 : IsUnit P.toBlocks₂₂.det := isUnit_of_mul_isUnit_right hprod
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    fromBlocks P.toBlocks₁₁⁻¹ (-P.toBlocks₁₁⁻¹ * P.toBlocks₁₂ * P.toBlocks₂₂⁻¹) 0 P.toBlocks₂₂⁻¹
  have hPQ : P * Q = 1 := by
    conv_lhs => rw [← fromBlocks_toBlocks P]
    rw [hP]
    dsimp only [Q]
    rw [fromBlocks_multiply]
    have h12 :
        P.toBlocks₁₁ * (-P.toBlocks₁₁⁻¹ * P.toBlocks₁₂ * P.toBlocks₂₂⁻¹) +
          P.toBlocks₁₂ * P.toBlocks₂₂⁻¹ = 0 := by
      calc
        P.toBlocks₁₁ * (-P.toBlocks₁₁⁻¹ * P.toBlocks₁₂ * P.toBlocks₂₂⁻¹) +
            P.toBlocks₁₂ * P.toBlocks₂₂⁻¹
            = -(P.toBlocks₁₁ * P.toBlocks₁₁⁻¹) * P.toBlocks₁₂ * P.toBlocks₂₂⁻¹ +
                P.toBlocks₁₂ * P.toBlocks₂₂⁻¹ := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = 0 := by simp [mul_nonsing_inv _ h11]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      mul_nonsing_inv _ h11, mul_nonsing_inv _ h22, h12, fromBlocks_one]
  rw [inv_eq_right_inv hPQ]
  rfl
/-- Exact stabilizer: a polarized doubling image is Siegel parabolic iff its factors agree. -/
theorem isSiegelParabolic_polarizedDoubling_iff {n : ℕ} {E : Type*} [Field E] [CharZero E] (g₁ g₂ :
    Matrix (Fin n) (Fin n) E) : IsSiegelParabolic (polarizedDoubling g₁ g₂) ↔ g₁ = g₂ := by
  unfold IsSiegelParabolic polarizedDoubling
  rw [fromBlocks_smul]
  change (2 : E)⁻¹ • (g₁ - g₂) = 0 ↔ g₁ = g₂
  rw [smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_eq_zero]
/-- The Siegel parabolic stabilizer inside the unitary product is the diagonal subgroup. -/
theorem isSiegelParabolic_unitary_stabilizer_iff {n : ℕ} {E : Type*} [Field E] [StarRing E]
    [CharZero E] (Φ g₁ g₂ : Matrix (Fin n) (Fin n) E) : (IsUnitaryElem Φ g₁ ∧ IsUnitaryElem Φ g₂ ∧
    IsSiegelParabolic (polarizedDoubling g₁ g₂)) ↔ (IsUnitaryElem Φ g₁ ∧ g₁ = g₂) := by
  rw [isSiegelParabolic_polarizedDoubling_iff]
  exact ⟨fun ⟨hg₁, _, heq⟩ ↦ ⟨hg₁, heq⟩, fun ⟨hg₁, heq⟩ ↦ ⟨hg₁, heq ▸ hg₁, heq⟩⟩
/-- The right-identity doubling slice meets the Siegel parabolic solely at the identity. -/
theorem isSiegelParabolic_rightOne_iff {n : ℕ} {E : Type*} [Field E] [CharZero E] (g : Matrix (Fin
    n) (Fin n) E) : IsSiegelParabolic (polarizedDoubling g 1) ↔ g = 1 :=
    isSiegelParabolic_polarizedDoubling_iff g 1
/-- Principal Zariski-open Siegel Bruhat cell where the lower-right block is invertible. -/
def InOpenSiegelCell {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    : Prop := IsUnit M.toBlocks₂₂.det
@[scoped simp] theorem inOpenSiegelCell_iff {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n ⊕
    Fin n) (Fin n ⊕ Fin n) R) : InOpenSiegelCell M ↔ IsUnit M.toBlocks₂₂.det := Iff.rfl
/-- The doubled identity matrix lies in the open Siegel cell over every commutative ring. -/
theorem inOpenSiegelCell_one {n : ℕ} {R : Type*} [CommRing R] : InOpenSiegelCell (1 : Matrix (Fin n
    ⊕ Fin n) (Fin n ⊕ Fin n) R) := by
  rw [InOpenSiegelCell, ← fromBlocks_one]
  change IsUnit (1 : Matrix (Fin n) (Fin n) R).det
  rw [det_one]
  exact isUnit_one
/-- Left multiplication by an invertible Siegel parabolic element preserves the open cell. -/
theorem inOpenSiegelCell_parabolic_mul_iff {n : ℕ} {R : Type*} [CommRing R] {P M : Matrix (Fin n ⊕
    Fin n) (Fin n ⊕ Fin n) R} (hP : IsSiegelParabolic P) (hP22 : IsUnit P.toBlocks₂₂.det) :
    InOpenSiegelCell (P * M) ↔ InOpenSiegelCell M := by
  unfold InOpenSiegelCell
  rw [toBlocks22_mul_of_parabolic hP, det_mul]
  exact hP22.mul_left_iff
/-- Cayley locus: right-identity doubling lies in the open cell iff adding one is invertible. -/
theorem inOpenSiegelCell_rightOne_iff {n : ℕ} {E : Type*} [Field E] [CharZero E] (g : Matrix (Fin n)
    (Fin n) E) : InOpenSiegelCell (polarizedDoubling g 1) ↔ IsUnit (g + 1).det := by
  have htwo_unit : IsUnit (((2 : E)⁻¹) ^ n) := IsUnit.pow n (Ne.isUnit (inv_ne_zero two_ne_zero))
  unfold InOpenSiegelCell polarizedDoubling
  rw [fromBlocks_smul]
  change IsUnit ((2 : E)⁻¹ • (g + 1)).det ↔ IsUnit (g + 1).det
  rw [det_smul, Fintype.card_fin]
  exact htwo_unit.mul_left_iff
/-- In characteristic zero, the identity pair lies unconditionally in the open Siegel cell. -/
theorem inOpenSiegelCell_doubling_one {n : ℕ} {E : Type*} [Field E] [CharZero E] : InOpenSiegelCell
    (polarizedDoubling (1 : Matrix (Fin n) (Fin n) E) 1) ∧ IsUnit (1 + 1 : Matrix (Fin n) (Fin n)
    E).det := by
  have hcell : InOpenSiegelCell (polarizedDoubling (1 : Matrix (Fin n) (Fin n) E) 1) := by
    rw [polarizedDoubling_one]
    exact inOpenSiegelCell_one
  exact ⟨hcell, (inOpenSiegelCell_rightOne_iff 1).mp hcell⟩
/-- Rational Bruhat-Cayley ratio left-dividing the lower-left block by the lower-right block. -/
noncomputable def bruhatCayleyRatio {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n ⊕ Fin n)
    (Fin n ⊕ Fin n) R) : Matrix (Fin n) (Fin n) R := M.toBlocks₂₂⁻¹ * M.toBlocks₂₁
/-- The lower parabolic Levi difference block along a doubling coset. -/
def bruhatParabolicBlock {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin
    n) R) : Matrix (Fin n) (Fin n) R := M.toBlocks₂₂ - M.toBlocks₂₁
/-- Fractional-linear inverse Cayley map recovering the unitary orbit coordinate. -/
noncomputable def bruhatOrbitElem {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n ⊕ Fin n) (Fin
    n ⊕ Fin n) R) : Matrix (Fin n) (Fin n) R := (1 + bruhatCayleyRatio M) * (1 - bruhatCayleyRatio
    M)⁻¹
/-- Open doubling Bruhat orbit where both lower-right and parabolic blocks are invertible. -/
def InOpenDoublingOrbit {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)
    R) : Prop := InOpenSiegelCell M ∧ IsUnit (bruhatParabolicBlock M).det
/-- Left invariance of the Bruhat-Cayley ratio under invertible Siegel parabolic elements. -/
theorem bruhatCayleyRatio_parabolic_mul {n : ℕ} {R : Type*} [CommRing R] {P M : Matrix (Fin n ⊕ Fin
    n) (Fin n ⊕ Fin n) R} (hP : IsSiegelParabolic P) (hP22 : IsUnit P.toBlocks₂₂.det)
    (hM : InOpenSiegelCell M) : bruhatCayleyRatio (P * M) = bruhatCayleyRatio M := by
  have hinv : (P.toBlocks₂₂ * M.toBlocks₂₂)⁻¹ = M.toBlocks₂₂⁻¹ * P.toBlocks₂₂⁻¹ := by
    apply inv_eq_left_inv
    calc
      (M.toBlocks₂₂⁻¹ * P.toBlocks₂₂⁻¹) * (P.toBlocks₂₂ * M.toBlocks₂₂)
          = M.toBlocks₂₂⁻¹ * (P.toBlocks₂₂⁻¹ * P.toBlocks₂₂) * M.toBlocks₂₂ := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hP22, Matrix.mul_one, nonsing_inv_mul _ hM]
  unfold bruhatCayleyRatio
  rw [toBlocks21_mul_of_parabolic hP, toBlocks22_mul_of_parabolic hP, hinv]
  calc
    M.toBlocks₂₂⁻¹ * P.toBlocks₂₂⁻¹ * (P.toBlocks₂₂ * M.toBlocks₂₁)
        = M.toBlocks₂₂⁻¹ * (P.toBlocks₂₂⁻¹ * P.toBlocks₂₂) * M.toBlocks₂₁ := by
      simp only [Matrix.mul_assoc]
    _ = M.toBlocks₂₂⁻¹ * M.toBlocks₂₁ := by rw [nonsing_inv_mul _ hP22, Matrix.mul_one]
/-- On the right-identity doubling slice, the Bruhat-Cayley ratio equals the Cayley transform. -/
theorem bruhatCayleyRatio_rightOne {n : ℕ} {E : Type*} [Field E] [CharZero E] {g : Matrix (Fin n)
    (Fin n) E} (hg : IsUnit (g + 1).det) : bruhatCayleyRatio (polarizedDoubling g 1) = (g + 1)⁻¹ *
    (g - 1) := by
  have hinv_smul : ((2 : E)⁻¹ • (g + 1))⁻¹ = (2 : E) • (g + 1)⁻¹ := by
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      nonsing_inv_mul _ hg]
  unfold bruhatCayleyRatio polarizedDoubling
  rw [fromBlocks_smul]
  change ((2 : E)⁻¹ • (g + 1))⁻¹ * ((2 : E)⁻¹ • (g - 1)) = (g + 1)⁻¹ * (g - 1)
  rw [hinv_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
/-- Left Siegel parabolic translates on the open cell share the same Cayley transform. -/
theorem bruhatCayleyRatio_parabolic_rightOne {n : ℕ} {E : Type*} [Field E] [CharZero E] {P : Matrix
    (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} {g : Matrix (Fin n) (Fin n) E} (hP : IsSiegelParabolic P)
    (hP22 : IsUnit P.toBlocks₂₂.det) (hg : IsUnit (g + 1).det) : bruhatCayleyRatio (P *
    polarizedDoubling g 1) = (g + 1)⁻¹ * (g - 1) := by
  rw [bruhatCayleyRatio_parabolic_mul hP hP22 ((inOpenSiegelCell_rightOne_iff g).mpr hg),
    bruhatCayleyRatio_rightOne hg]
/-- Exact Cayley inversion recovering a matrix from its rational Cayley transform. -/
theorem cayley_recovery_formula {n : ℕ} {E : Type*} [Field E] [CharZero E] {g : Matrix (Fin n) (Fin
    n) E} (hg : IsUnit (g + 1).det) : IsUnit (1 - (g + 1)⁻¹ * (g - 1)).det ∧ (1 + (g + 1)⁻¹ * (g -
    1)) * (1 - (g + 1)⁻¹ * (g - 1))⁻¹ = g := by
  have htwo : (2 : E) ≠ 0 := two_ne_zero
  have hsub : 1 - (g + 1)⁻¹ * (g - 1) = (2 : E) • (g + 1)⁻¹ := by
    calc
      1 - (g + 1)⁻¹ * (g - 1) = (g + 1)⁻¹ * (g + 1) - (g + 1)⁻¹ * (g - 1) := by
        rw [nonsing_inv_mul _ hg]
      _ = (g + 1)⁻¹ * ((g + 1) - (g - 1)) := by rw [← Matrix.mul_sub]
      _ = (g + 1)⁻¹ * (1 + 1) := by
        congr 1
        abel
      _ = (g + 1)⁻¹ * ((2 : E) • 1) := by rw [two_smul]
      _ = (2 : E) • (g + 1)⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hadd : 1 + (g + 1)⁻¹ * (g - 1) = (2 : E) • ((g + 1)⁻¹ * g) := by
    calc
      1 + (g + 1)⁻¹ * (g - 1) = (g + 1)⁻¹ * (g + 1) + (g + 1)⁻¹ * (g - 1) := by
        rw [nonsing_inv_mul _ hg]
      _ = (g + 1)⁻¹ * ((g + 1) + (g - 1)) := by rw [← Matrix.mul_add]
      _ = (g + 1)⁻¹ * (g + g) := by
        congr 1
        abel
      _ = (g + 1)⁻¹ * ((2 : E) • g) := by rw [two_smul]
      _ = (2 : E) • ((g + 1)⁻¹ * g) := by rw [Matrix.mul_smul]
  have hinv : ((2 : E) • (g + 1)⁻¹)⁻¹ = (2 : E)⁻¹ • (g + 1) := by
    apply inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ htwo, one_smul,
      nonsing_inv_mul _ hg]
  have hunit : IsUnit (1 - (g + 1)⁻¹ * (g - 1)).det := by
    rw [hsub, det_smul, Fintype.card_fin]
    exact IsUnit.mul (IsUnit.pow n (Ne.isUnit htwo)) (isUnit_nonsing_inv_det _ hg)
  have hcomm : (g + 1)⁻¹ * g * (g + 1) = g := by
    have hgcomm : g * (g + 1) = (g + 1) * g := by simp [Matrix.mul_add, Matrix.add_mul]
    calc
      (g + 1)⁻¹ * g * (g + 1) = (g + 1)⁻¹ * (g * (g + 1)) := by rw [Matrix.mul_assoc]
      _ = (g + 1)⁻¹ * ((g + 1) * g) := by rw [hgcomm]
      _ = ((g + 1)⁻¹ * (g + 1)) * g := by rw [← Matrix.mul_assoc]
      _ = g := by rw [nonsing_inv_mul _ hg, Matrix.one_mul]
  refine ⟨hunit, ?_⟩
  rw [hadd, hsub, hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ htwo,
    one_smul, hcomm]
/-- Inverse Cayley recovery on the right-identity open slice returns the original matrix. -/
theorem bruhatOrbitElem_rightOne {n : ℕ} {E : Type*} [Field E] [CharZero E] {g : Matrix (Fin n) (Fin
    n) E} (hg : IsUnit (g + 1).det) : bruhatOrbitElem (polarizedDoubling g 1) = g := by
  unfold bruhatOrbitElem
  rw [bruhatCayleyRatio_rightOne hg]
  exact (cayley_recovery_formula hg).2
/-- Left Siegel parabolic invariance of the recovered unitary orbit coordinate. -/
theorem bruhatOrbitElem_parabolic_mul {n : ℕ} {R : Type*} [CommRing R] {P M : Matrix (Fin n ⊕ Fin n)
    (Fin n ⊕ Fin n) R} (hP : IsSiegelParabolic P) (hP22 : IsUnit P.toBlocks₂₂.det)
    (hM : InOpenSiegelCell M) : bruhatOrbitElem (P * M) = bruhatOrbitElem M := by
  unfold bruhatOrbitElem
  rw [bruhatCayleyRatio_parabolic_mul hP hP22 hM]
/-- Left equivariance of the parabolic difference block under Siegel parabolic multiplication. -/
theorem bruhatParabolicBlock_parabolic_mul {n : ℕ} {R : Type*} [CommRing R] {P M : Matrix (Fin n ⊕
    Fin n) (Fin n ⊕ Fin n) R} (hP : IsSiegelParabolic P) : bruhatParabolicBlock (P * M) =
    P.toBlocks₂₂ * bruhatParabolicBlock M := by
  unfold bruhatParabolicBlock
  rw [toBlocks22_mul_of_parabolic hP, toBlocks21_mul_of_parabolic hP, ← Matrix.mul_sub]
/-- On the right-identity doubling slice, the parabolic difference block equals the identity. -/
@[scoped simp] theorem bruhatParabolicBlock_rightOne {n : ℕ} {E : Type*} [Field E] [CharZero E] (g :
    Matrix (Fin n) (Fin n) E) : bruhatParabolicBlock (polarizedDoubling g 1) = 1 := by
  unfold bruhatParabolicBlock polarizedDoubling
  rw [fromBlocks_smul]
  change (2 : E)⁻¹ • (g + 1) - (2 : E)⁻¹ • (g - 1) = 1
  rw [← smul_sub]
  have hdiff : (g + 1) - (g - 1) = (2 : E) • 1 := by
    rw [two_smul]
    abel
  rw [hdiff, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
/-- Left Siegel parabolic invariance of the open doubling Bruhat orbit. -/
theorem inOpenDoublingOrbit_parabolic_mul_iff {n : ℕ} {R : Type*} [CommRing R] {P M : Matrix (Fin n
    ⊕ Fin n) (Fin n ⊕ Fin n) R} (hP : IsSiegelParabolic P) (hP22 : IsUnit P.toBlocks₂₂.det) :
    InOpenDoublingOrbit (P * M) ↔ InOpenDoublingOrbit M := by
  unfold InOpenDoublingOrbit
  rw [inOpenSiegelCell_parabolic_mul_iff hP hP22, bruhatParabolicBlock_parabolic_mul hP, det_mul,
    hP22.mul_left_iff]
/-- Right-identity doubling belongs to the open doubling orbit iff adding one is invertible. -/
theorem inOpenDoublingOrbit_rightOne_iff {n : ℕ} {E : Type*} [Field E] [CharZero E] (g : Matrix (Fin
    n) (Fin n) E) : InOpenDoublingOrbit (polarizedDoubling g 1) ↔ IsUnit (g + 1).det := by
  unfold InOpenDoublingOrbit
  rw [inOpenSiegelCell_rightOne_iff, bruhatParabolicBlock_rightOne, det_one]
  exact and_iff_left isUnit_one
/-- Unique Bruhat factorization recovering both group coordinate and Siegel parabolic factor. -/
theorem open_cell_bruhat_unique {n : ℕ} {E : Type*} [Field E] [CharZero E] {P₁ P₂ : Matrix (Fin n ⊕
    Fin n) (Fin n ⊕ Fin n) E} {g₁ g₂ : Matrix (Fin n) (Fin n) E} (hP₁ : IsSiegelParabolic P₁)
    (hP₁_det : IsUnit P₁.toBlocks₂₂.det) (hP₂ : IsSiegelParabolic P₂) (hP₂_det : IsUnit
    P₂.toBlocks₂₂.det) (hg₁ : IsUnit (g₁ + 1).det) (hg₂ : IsUnit (g₂ + 1).det) (hg₁_det : IsUnit
    g₁.det) (heq : P₁ * polarizedDoubling g₁ 1 = P₂ * polarizedDoubling g₂ 1) : g₁ = g₂ ∧ P₁ = P₂ :=
    by
  have horb := congr_arg bruhatOrbitElem heq
  rw [bruhatOrbitElem_parabolic_mul hP₁ hP₁_det ((inOpenSiegelCell_rightOne_iff g₁).mpr hg₁),
    bruhatOrbitElem_rightOne hg₁,
    bruhatOrbitElem_parabolic_mul hP₂ hP₂_det ((inOpenSiegelCell_rightOne_iff g₂).mpr hg₂),
    bruhatOrbitElem_rightOne hg₂] at horb
  subst horb
  refine ⟨rfl, ?_⟩
  have hmul :
      P₁ * polarizedDoubling g₁ 1 * polarizedDoubling g₁⁻¹ 1 =
        P₂ * polarizedDoubling g₁ 1 * polarizedDoubling g₁⁻¹ 1 :=
    congr_arg (fun X ↦ X * polarizedDoubling g₁⁻¹ 1) heq
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← polarizedDoubling_mul,
    mul_nonsing_inv g₁ hg₁_det, Matrix.mul_one, polarizedDoubling_one, Matrix.mul_one,
    Matrix.mul_one] at hmul
  exact hmul
/-- Unitary Bruhat uniqueness on the Cayley-open cell of a non-degenerate Hermitian form. -/
theorem open_cell_unitary_bruhat_unique {n : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero E] {Φ
    g₁ g₂ : Matrix (Fin n) (Fin n) E} {P₁ P₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} (hΦ :
    IsHermitianForm Φ) (hu₁ : IsUnitaryElem Φ g₁) (hP₁ : IsSiegelParabolic P₁) (hP₁_det : IsUnit
    P₁.toBlocks₂₂.det) (hP₂ : IsSiegelParabolic P₂) (hP₂_det : IsUnit P₂.toBlocks₂₂.det) (hg₁ :
    IsUnit (g₁ + 1).det) (hg₂ : IsUnit (g₂ + 1).det) (heq : P₁ * polarizedDoubling g₁ 1 = P₂ *
    polarizedDoubling g₂ 1) : g₁ = g₂ ∧ P₁ = P₂ := open_cell_bruhat_unique hP₁ hP₁_det hP₂ hP₂_det
    hg₁ hg₂ (hu₁.isUnit_det hΦ.2) heq
private theorem cayleyRatio_skew_of_unitary {n : ℕ} {E : Type*} [Field E] [StarRing E] {Φ : Matrix
    (Fin n) (Fin n) E} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} (hΦ : IsHermitianForm Φ) (hM :
    IsUnitaryElem (doubledSplitForm Φ) M) (hM22 : IsUnit M.toBlocks₂₂.det) : (bruhatCayleyRatio M)ᴴ
    * Φ = -(Φ * bruhatCayleyRatio M) := by
  let C := bruhatCayleyRatio M
  have hdual : M * doubledSplitForm Φ⁻¹ * Mᴴ = doubledSplitForm Φ⁻¹ := by
    rw [← doubledSplitForm_inv hΦ.2]
    exact hM.dual_inv_rel (isHermitianForm_doubledSplitForm hΦ)
  have hblock22 :
      M.toBlocks₂₂ * Φ⁻¹ * M.toBlocks₂₁ᴴ + M.toBlocks₂₁ * Φ⁻¹ * M.toBlocks₂₂ᴴ = 0 := by
    have hcongr := congr_arg toBlocks₂₂ hdual
    conv_lhs at hcongr => rw [← fromBlocks_toBlocks M]
    simpa [doubledSplitForm, fromBlocks_conjTranspose, fromBlocks_multiply] using hcongr
  have hskew_inv : C * Φ⁻¹ + Φ⁻¹ * Cᴴ = 0 := by
    have hmul :
        M.toBlocks₂₂⁻¹ *
            (M.toBlocks₂₂ * Φ⁻¹ * M.toBlocks₂₁ᴴ + M.toBlocks₂₁ * Φ⁻¹ * M.toBlocks₂₂ᴴ) *
            (M.toBlocks₂₂⁻¹)ᴴ = M.toBlocks₂₂⁻¹ * 0 * (M.toBlocks₂₂⁻¹)ᴴ :=
      congr_arg (fun X ↦ M.toBlocks₂₂⁻¹ * X * (M.toBlocks₂₂⁻¹)ᴴ) hblock22
    rw [Matrix.mul_zero, Matrix.zero_mul] at hmul
    have hM22_inv : M.toBlocks₂₂⁻¹ * M.toBlocks₂₂ = 1 := nonsing_inv_mul _ hM22
    have hM22_conj : M.toBlocks₂₂ᴴ * (M.toBlocks₂₂⁻¹)ᴴ = 1 := by
      simpa [conjTranspose_mul, conjTranspose_one] using congr_arg conjTranspose hM22_inv
    have hC_conj : M.toBlocks₂₁ᴴ * (M.toBlocks₂₂⁻¹)ᴴ = Cᴴ := by
      dsimp only [C]
      unfold bruhatCayleyRatio
      rw [conjTranspose_mul]
    calc
      C * Φ⁻¹ + Φ⁻¹ * Cᴴ = Φ⁻¹ * Cᴴ + C * Φ⁻¹ := by rw [add_comm]
      _ = (M.toBlocks₂₂⁻¹ * M.toBlocks₂₂) * Φ⁻¹ * (M.toBlocks₂₁ᴴ * (M.toBlocks₂₂⁻¹)ᴴ) +
            (M.toBlocks₂₂⁻¹ * M.toBlocks₂₁) * Φ⁻¹ * (M.toBlocks₂₂ᴴ * (M.toBlocks₂₂⁻¹)ᴴ) := by
        rw [hM22_conj, hM22_inv, hC_conj, Matrix.mul_one, Matrix.one_mul]
        rfl
      _ = M.toBlocks₂₂⁻¹ *
            (M.toBlocks₂₂ * Φ⁻¹ * M.toBlocks₂₁ᴴ + M.toBlocks₂₁ * Φ⁻¹ * M.toBlocks₂₂ᴴ) *
            (M.toBlocks₂₂⁻¹)ᴴ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := hmul
  have hmul : Φ * (C * Φ⁻¹ + Φ⁻¹ * Cᴴ) * Φ = Φ * 0 * Φ :=
    congr_arg (fun X ↦ Φ * X * Φ) hskew_inv
  rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul] at hmul
  have hterm1 : Φ * (C * Φ⁻¹) * Φ = Φ * C := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc C Φ⁻¹ Φ, nonsing_inv_mul _ hΦ.2, Matrix.mul_one]
  have hterm2 : Φ * (Φ⁻¹ * Cᴴ) * Φ = Cᴴ * Φ := by
    rw [← Matrix.mul_assoc Φ Φ⁻¹, mul_nonsing_inv _ hΦ.2, Matrix.one_mul]
  rw [hterm1, hterm2] at hmul
  exact eq_neg_of_add_eq_zero_right hmul
/-- Constructive unitary Bruhat decomposition on the open doubling orbit. -/
theorem unitary_open_orbit_decomposition {n : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero E] {Φ
    : Matrix (Fin n) (Fin n) E} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} (hΦ : IsHermitianForm
    Φ) (hM : IsUnitaryElem (doubledSplitForm Φ) M) (hOrb : InOpenDoublingOrbit M) : IsUnitaryElem Φ
    (bruhatOrbitElem M) ∧ IsUnit (bruhatOrbitElem M + 1).det ∧ IsSiegelParabolic (M *
    polarizedDoubling (bruhatOrbitElem M)⁻¹ 1) ∧ IsUnitaryElem (doubledSplitForm Φ) (M *
    polarizedDoubling (bruhatOrbitElem M)⁻¹ 1) := by
  have htwo : (2 : E) ≠ 0 := two_ne_zero
  let C := bruhatCayleyRatio M
  have hM22 : IsUnit M.toBlocks₂₂.det := hOrb.1
  have hpar_eq : M.toBlocks₂₂ * (1 - C) = bruhatParabolicBlock M := by
    dsimp only [C]
    unfold bruhatCayleyRatio bruhatParabolicBlock
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hM22, Matrix.one_mul]
  have h1C : IsUnit (1 - C).det := by
    have hdet : IsUnit (M.toBlocks₂₂.det * (1 - C).det) := by
      rw [← det_mul, hpar_eq]
      exact hOrb.2
    exact isUnit_of_mul_isUnit_right hdet
  have hskew : Cᴴ * Φ = -(Φ * C) := cayleyRatio_skew_of_unitary hΦ hM hM22
  let g := bruhatOrbitElem M
  have hg1C : g * (1 - C) = 1 + C := by
    dsimp only [g, bruhatOrbitElem]
    change (1 + C) * (1 - C)⁻¹ * (1 - C) = 1 + C
    rw [Matrix.mul_assoc, nonsing_inv_mul _ h1C, Matrix.mul_one]
  have hg1C_conj : (1 - Cᴴ) * gᴴ = 1 + Cᴴ := by
    simpa [conjTranspose_mul, conjTranspose_add, conjTranspose_sub, conjTranspose_one] using
      congr_arg conjTranspose hg1C
  have hg_unitary : IsUnitaryElem Φ g := by
    unfold IsUnitaryElem
    have hprod_eq : (1 - Cᴴ) * (gᴴ * Φ * g) * (1 - C) = (1 - Cᴴ) * Φ * (1 - C) := by
      have hcommC : (1 - C) * (1 + C) = (1 + C) * (1 - C) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
          Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
        abel
      calc
        (1 - Cᴴ) * (gᴴ * Φ * g) * (1 - C)
            = ((1 - Cᴴ) * gᴴ) * Φ * (g * (1 - C)) := by simp only [Matrix.mul_assoc]
        _ = (1 + Cᴴ) * Φ * (1 + C) := by rw [hg1C_conj, hg1C]
        _ = (Φ + Cᴴ * Φ) * (1 + C) := by simp [Matrix.add_mul]
        _ = (Φ - Φ * C) * (1 + C) := by rw [hskew, sub_eq_add_neg]
        _ = Φ * ((1 - C) * (1 + C)) := by rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
        _ = Φ * ((1 + C) * (1 - C)) := by rw [hcommC]
        _ = (Φ + Φ * C) * (1 - C) := by rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one]
        _ = (Φ - Cᴴ * Φ) * (1 - C) := by rw [hskew, sub_neg_eq_add]
        _ = (1 - Cᴴ) * Φ * (1 - C) := by simp [Matrix.sub_mul]
    have hleft_inv : ((1 - C)⁻¹)ᴴ * (1 - Cᴴ) = 1 := by
      simpa [conjTranspose_mul, conjTranspose_sub, conjTranspose_one] using
        congr_arg conjTranspose (mul_nonsing_inv (1 - C) h1C)
    calc
      gᴴ * Φ * g = (((1 - C)⁻¹)ᴴ * (1 - Cᴴ)) * (gᴴ * Φ * g) * ((1 - C) * (1 - C)⁻¹) := by
        rw [hleft_inv, mul_nonsing_inv _ h1C, Matrix.one_mul, Matrix.mul_one]
      _ = ((1 - C)⁻¹)ᴴ * ((1 - Cᴴ) * (gᴴ * Φ * g) * (1 - C)) * (1 - C)⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = ((1 - C)⁻¹)ᴴ * ((1 - Cᴴ) * Φ * (1 - C)) * (1 - C)⁻¹ := by rw [hprod_eq]
      _ = (((1 - C)⁻¹)ᴴ * (1 - Cᴴ)) * Φ * ((1 - C) * (1 - C)⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = Φ := by rw [hleft_inv, mul_nonsing_inv _ h1C, Matrix.one_mul, Matrix.mul_one]
  have hg_plus : (g + 1) * (1 - C) = (2 : E) • 1 := by
    calc
      (g + 1) * (1 - C) = g * (1 - C) + (1 - C) := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = (1 + C) + (1 - C) := by rw [hg1C]
      _ = 1 + 1 := by abel
      _ = (2 : E) • 1 := by rw [two_smul]
  have hg_plus_unit : IsUnit (g + 1).det := by
    have hdet : IsUnit ((g + 1).det * (1 - C).det) := by
      rw [← det_mul, hg_plus, det_smul, Fintype.card_fin, det_one, mul_one]
      exact IsUnit.pow n (Ne.isUnit htwo)
    exact isUnit_of_mul_isUnit_left hdet
  have hg_det : IsUnit g.det := hg_unitary.isUnit_det hΦ.2
  have hP_unitary : IsUnitaryElem (doubledSplitForm Φ) (M * polarizedDoubling g⁻¹ 1) :=
    hM.mul (polarizedDoubling_preserves_splitForm (hg_unitary.inv hg_det) (isUnitaryElem_one Φ))
  have hP_par : IsSiegelParabolic (M * polarizedDoubling g⁻¹ 1) := by
    unfold IsSiegelParabolic
    have hblock21 :
        (M * polarizedDoubling g⁻¹ 1).toBlocks₂₁ =
          (2 : E)⁻¹ • (M.toBlocks₂₁ * (g⁻¹ + 1) + M.toBlocks₂₂ * (g⁻¹ - 1)) := by
      conv_lhs => rw [← fromBlocks_toBlocks M]
      unfold polarizedDoubling
      rw [Matrix.mul_smul, fromBlocks_multiply, fromBlocks_smul]
      rfl
    have hkill : (M * polarizedDoubling g⁻¹ 1).toBlocks₂₁ * g * (1 - C) = 0 := by
      have hg_minus : (g - 1) * (1 - C) = (2 : E) • C := by
        calc
          (g - 1) * (1 - C) = g * (1 - C) - (1 - C) := by rw [Matrix.sub_mul, Matrix.one_mul]
          _ = (1 + C) - (1 - C) := by rw [hg1C]
          _ = C + C := by abel
          _ = (2 : E) • C := by rw [two_smul]
      have hmul_g :
          (M.toBlocks₂₁ * (g⁻¹ + 1) + M.toBlocks₂₂ * (g⁻¹ - 1)) * g =
            M.toBlocks₂₁ * (g + 1) - M.toBlocks₂₂ * (g - 1) := by
        rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul,
          nonsing_inv_mul _ hg_det, Matrix.one_mul, add_comm 1 g]
        have h1 : M.toBlocks₂₂ * (1 - g) = -(M.toBlocks₂₂ * (g - 1)) := by
          rw [← Matrix.mul_neg, neg_sub]
        rw [h1, ← sub_eq_add_neg]
      rw [hblock21, Matrix.smul_mul, Matrix.smul_mul, hmul_g, Matrix.sub_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, hg_plus, hg_minus, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, ← smul_sub, smul_smul, inv_mul_cancel₀ htwo, one_smul]
      dsimp only [C]
      unfold bruhatCayleyRatio
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hM22, Matrix.one_mul, sub_self]
    calc
      (M * polarizedDoubling g⁻¹ 1).toBlocks₂₁
          = (M * polarizedDoubling g⁻¹ 1).toBlocks₂₁ * (g * g⁻¹) := by
        rw [mul_nonsing_inv _ hg_det, Matrix.mul_one]
      _ = ((M * polarizedDoubling g⁻¹ 1).toBlocks₂₁ * g * ((1 - C) * (1 - C)⁻¹)) * g⁻¹ := by
        rw [mul_nonsing_inv _ h1C, Matrix.mul_one, Matrix.mul_assoc]
      _ = (((M * polarizedDoubling g⁻¹ 1).toBlocks₂₁ * g * (1 - C)) * (1 - C)⁻¹) * g⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hkill, Matrix.zero_mul, Matrix.zero_mul]
  exact ⟨hg_unitary, hg_plus_unit, hP_par, hP_unitary⟩
end BruhatCell

/-! ### Section 4: Pushforward of Test Functions on the Unitary Group to Entire Siegel Sections -/
section SiegelPushforward
/-- Positive multiplicative determinant norm on nonzero elements of a field. -/
def IsLocalDetNorm {E : Type*} [Field E] (N : E → ℝ) : Prop := N 1 = 1 ∧ (∀ x y : E, x ≠ 0 → y ≠ 0 →
    N (x * y) = N x * N y) ∧ ∀ x : E, x ≠ 0 → 0 < N x
/-- Non-archimedean local determinant norm attached to an additive valuation and base scale. -/
noncomputable def qAdicDetNorm {E : Type*} [DecidableEq E] [Zero E] (q : ℕ) (ord : E → ℤ) (x : E) :
    ℝ := if x = 0 then 0 else (q : ℝ) ^ (-ord x)
/-- Congruence-coset volume weight at given level and residue cardinality. -/
noncomputable def congruenceCosetWeight (q level : ℕ) : ℝ := ((q : ℝ) ^ level)⁻¹
/-- Strict positivity of congruence-coset weights for residue cardinality at least two. -/
theorem congruenceCosetWeight_pos {q : ℕ} (hq : 2 ≤ q) (level : ℕ) : 0 < congruenceCosetWeight q
    level := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  exact inv_pos.mpr (pow_pos hq_pos level)
/-- Every additive valuation yields a valid local determinant norm when base is at least two. -/
theorem isLocalDetNorm_qAdicDetNorm {E : Type*} [Field E] [DecidableEq E] {q : ℕ} (hq : 2 ≤ q) {ord
    : E → ℤ} (h1 : ord 1 = 0) (hmul : ∀ x y : E, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y) :
    IsLocalDetNorm (qAdicDetNorm q ord) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine ⟨by simp [qAdicDetNorm, one_ne_zero, h1], fun x y hx hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [qAdicDetNorm, hx, hy, hxy, ↓reduceIte, hmul x y hx hy]
    rw [neg_add, zpow_add₀ hq_pos.ne']
  · simp only [qAdicDetNorm, hx, ↓reduceIte]
    exact zpow_pos hq_pos (-ord x)
/-- The normalized complex local absolute value defines a valid local determinant norm. -/
theorem isLocalDetNorm_complexNormSq : IsLocalDetNorm Complex.normSq := ⟨Complex.normSq_one, fun x y
    _ _ ↦ Complex.normSq_mul x y, fun _ hx ↦ Complex.normSq_pos.mpr hx⟩
/-- Section-pushforward package pairing Gram form, local norm, and open-cell quadrature data. -/
structure OpenCellPushforward (n : ℕ) (E : Type*) where
  /-- The Hermitian Gram matrix defining the unitary group. -/
  gramForm : Matrix (Fin n) (Fin n) E
  /-- Local residue cardinality parameter at a non-archimedean place or base scale. -/
  residueCard : ℕ
  /-- Multiplicative positive scalar norm on nonzero field elements. -/
  scalarNorm : E → ℝ
  /-- Sample nodes supporting a compactly supported open-cell measure on the unitary group. -/
  supportNodes : List (Matrix (Fin n) (Fin n) E)
  /-- Positive Haar or congruence-coset weights attached to unitary group elements. -/
  haarWeight : Matrix (Fin n) (Fin n) E → ℝ
/-- Cayley-open unitary node predicate requiring unitarity and invertibility after adding one. -/
def IsCayleyUnitaryNode {n : ℕ} {E : Type*} [Field E] [StarRing E] (Φ g : Matrix (Fin n) (Fin n)
    E) : Prop := IsUnitaryElem Φ g ∧ IsUnit (g + 1).det
/-- Admissibility of the finite open-cell quadrature measure carried by a pushforward package. -/
def IsOpenCellQuadrature {n : ℕ} {E : Type*} [Field E] [StarRing E] (D : OpenCellPushforward n E) :
    Prop := D.supportNodes ≠ [] ∧ D.supportNodes.Nodup ∧ ∀ g ∈ D.supportNodes, IsCayleyUnitaryNode
    D.gramForm g ∧ 0 < D.haarWeight g
/-- Full admissibility of an open-cell pushforward package with positive quadrature weights. -/
def IsAdmissiblePushforward {n : ℕ} {E : Type*} [Field E] [StarRing E] (D : OpenCellPushforward n
    E) : Prop := 2 ≤ D.residueCard ∧ IsHermitianForm D.gramForm ∧ IsLocalDetNorm D.scalarNorm ∧
    IsOpenCellQuadrature D
/-- Support predicate for test functions vanishing outside the Cayley-open determinant locus. -/
def SupportedOnCayleyCell {n : ℕ} {E : Type*} [Field E] (φ : Matrix (Fin n) (Fin n) E → ℂ) : Prop :=
    ∀ g : Matrix (Fin n) (Fin n) E, ¬ IsUnit (g + 1).det → φ g = 0
/-- Complex analytic Levi block modulus factor parameterized by a complex variable. -/
noncomputable def blockModulus {n : ℕ} {E : Type*} [CommRing E] (D : OpenCellPushforward n E)
    (B : Matrix (Fin n) (Fin n) E) (s : ℂ) : ℂ :=
  Complex.exp (s * (Real.log (D.scalarNorm B.det) : ℂ))
/-- Complex analytic Siegel modulus factor determined by the lower-right Levi block. -/
noncomputable def siegelModulus {n : ℕ} {E : Type*} [CommRing E] (D : OpenCellPushforward n E) (P :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) (s : ℂ) : ℂ := blockModulus D P.toBlocks₂₂ s
/-- At the identity matrix, the Levi block modulus equals one for every complex parameter. -/
theorem blockModulus_one {n : ℕ} {E : Type*} [CommRing E] {D : OpenCellPushforward n E}
    (h1 : D.scalarNorm 1 = 1) (s : ℂ) : blockModulus D 1 s = 1 := by
  unfold blockModulus
  rw [det_one, h1, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
private theorem blockModulus_mul {n : ℕ} {E : Type*} [Field E] {D : OpenCellPushforward n E} (hN :
    IsLocalDetNorm D.scalarNorm) {A B : Matrix (Fin n) (Fin n) E} (hA : IsUnit A.det) (hB : IsUnit
    B.det) (s : ℂ) : blockModulus D (A * B) s = blockModulus D A s * blockModulus D B s := by
  unfold blockModulus
  have hAnz : A.det ≠ 0 := hA.ne_zero
  have hBnz : B.det ≠ 0 := hB.ne_zero
  have hApos : 0 < D.scalarNorm A.det := hN.2.2 A.det hAnz
  have hBpos : 0 < D.scalarNorm B.det := hN.2.2 B.det hBnz
  rw [det_mul, hN.2.1 A.det B.det hAnz hBnz, Real.log_mul hApos.ne' hBpos.ne',
    Complex.ofReal_add, mul_add, Complex.exp_add]
/-- At the doubled identity matrix, the Siegel modulus equals one for every complex parameter. -/
theorem siegelModulus_one {n : ℕ} {E : Type*} [CommRing E] {D : OpenCellPushforward n E} (h1 :
    D.scalarNorm 1 = 1) (s : ℂ) : siegelModulus D 1 s = 1 := by
  unfold siegelModulus
  rw [← fromBlocks_one]
  exact blockModulus_one h1 s
/-- Multiplicativity of the Siegel modulus along invertible Siegel parabolic factors. -/
theorem siegelModulus_parabolic_mul {n : ℕ} {E : Type*} [Field E] {D : OpenCellPushforward n E} (hN
    : IsLocalDetNorm D.scalarNorm) {P Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} (hP :
    IsSiegelParabolic P) (hP22 : IsUnit P.toBlocks₂₂.det) (hQ22 : IsUnit Q.toBlocks₂₂.det) (s : ℂ) :
    siegelModulus D (P * Q) s = siegelModulus D P s * siegelModulus D Q s := by
  unfold siegelModulus
  rw [toBlocks22_mul_of_parabolic hP]
  exact blockModulus_mul hN hP22 hQ22 s
/-- The Siegel modulus factor is nowhere vanishing on the complex plane. -/
theorem siegelModulus_ne_zero {n : ℕ} {E : Type*} [CommRing E] (D : OpenCellPushforward n E) (P :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) (s : ℂ) : siegelModulus D P s ≠ 0 :=
    Complex.exp_ne_zero _
/-- Pointwise evaluation of a pushed-forward Siegel section extended by zero off the open orbit. -/
noncomputable def pushforwardEval {n : ℕ} {E : Type*} [Field E]
    (D : OpenCellPushforward n E) (s : ℂ) (φ : Matrix (Fin n) (Fin n) E → ℂ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) : ℂ := by
  classical
  exact if InOpenDoublingOrbit M then
    blockModulus D (bruhatParabolicBlock M) s * φ (bruhatOrbitElem M)
  else 0
/-- Complex-linear pushforward mapping test functions on the unitary group to Siegel sections. -/
noncomputable def pushforwardSectionLinear {n : ℕ} {E : Type*} [Field E]
    (D : OpenCellPushforward n E) (s : ℂ) :
    (Matrix (Fin n) (Fin n) E → ℂ) →ₗ[ℂ] (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E → ℂ) where
  toFun φ := pushforwardEval D s φ
  map_add' φ₁ φ₂ := by
    funext M
    by_cases h : InOpenDoublingOrbit M
    · simp [pushforwardEval, h, mul_add]
    · simp [pushforwardEval, h]
  map_smul' c φ := by
    funext M
    by_cases h : InOpenDoublingOrbit M
    · simp [pushforwardEval, h]
      ring
    · simp [pushforwardEval, h]
/-- Pointwise unfolding of the linear pushforward map into `pushforwardEval`. -/
theorem pushforwardSectionLinear_apply {n : ℕ} {E : Type*} [Field E]
    (D : OpenCellPushforward n E) (s : ℂ) (φ : Matrix (Fin n) (Fin n) E → ℂ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) :
    pushforwardSectionLinear D s φ M = pushforwardEval D s φ M := rfl
/-- Every pushed-forward Siegel section vanishes identically outside the open Siegel cell. -/
theorem pushforward_zero_outside_openCell {n : ℕ} {E : Type*} [Field E] (D : OpenCellPushforward n
    E) (s : ℂ) (φ : Matrix (Fin n) (Fin n) E → ℂ) {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E}
    (hM : ¬ InOpenSiegelCell M) : pushforwardSectionLinear D s φ M = 0 := by
  have hnot : ¬ InOpenDoublingOrbit M := fun horb ↦ hM horb.1
  change pushforwardEval D s φ M = 0
  simp [pushforwardEval, hnot]
/-- Siegel parabolic transformation law for pushed-forward open-cell sections. -/
theorem pushforward_siegel_equivariance {n : ℕ} {E : Type*} [Field E] {D : OpenCellPushforward n E}
    (hN : IsLocalDetNorm D.scalarNorm) {P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E} (hP :
    IsSiegelParabolic P) (hP22 : IsUnit P.toBlocks₂₂.det) (s : ℂ) (φ : Matrix (Fin n) (Fin n) E → ℂ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) : pushforwardSectionLinear D s φ (P * M) =
    siegelModulus D P s * pushforwardSectionLinear D s φ M := by
  change pushforwardEval D s φ (P * M) = siegelModulus D P s * pushforwardEval D s φ M
  by_cases hM : InOpenDoublingOrbit M
  · have hPM : InOpenDoublingOrbit (P * M) :=
      (inOpenDoublingOrbit_parabolic_mul_iff hP hP22).mpr hM
    simp only [pushforwardEval, hM, hPM, ↓reduceIte]
    rw [bruhatParabolicBlock_parabolic_mul hP, bruhatOrbitElem_parabolic_mul hP hP22 hM.1,
      blockModulus_mul hN hP22 hM.2 s]
    unfold siegelModulus
    ring
  · have hPM : ¬ InOpenDoublingOrbit (P * M) :=
      fun h ↦ hM ((inOpenDoublingOrbit_parabolic_mul_iff hP hP22).mp h)
    simp [pushforwardEval, hM, hPM]
/-- Parameter-independent restriction of pushed-forward sections on the Cayley-open slice. -/
theorem pushforward_eval_rightOne_of_isUnit {n : ℕ} {E : Type*} [Field E] [CharZero E] {D :
    OpenCellPushforward n E} (h1 : D.scalarNorm 1 = 1) (s : ℂ) (φ : Matrix (Fin n) (Fin n) E → ℂ) {g
    : Matrix (Fin n) (Fin n) E} (hg : IsUnit (g + 1).det) : pushforwardSectionLinear D s φ
    (polarizedDoubling g 1) = φ g := by
  have horb : InOpenDoublingOrbit (polarizedDoubling g 1) :=
    (inOpenDoublingOrbit_rightOne_iff g).mpr hg
  change pushforwardEval D s φ (polarizedDoubling g 1) = φ g
  simp only [pushforwardEval, horb, ↓reduceIte, bruhatParabolicBlock_rightOne,
    blockModulus_one h1 s, bruhatOrbitElem_rightOne hg, one_mul]
/-- Global slice restriction identity for test functions supported on the Cayley-open cell. -/
theorem pushforward_eval_rightOne {n : ℕ} {E : Type*} [Field E] [CharZero E] {D :
    OpenCellPushforward n E} (h1 : D.scalarNorm 1 = 1) (s : ℂ) {φ : Matrix (Fin n) (Fin n) E → ℂ}
    (hφ : SupportedOnCayleyCell φ) (g : Matrix (Fin n) (Fin n) E) : pushforwardSectionLinear D s φ
    (polarizedDoubling g 1) = φ g := by
  by_cases hg : IsUnit (g + 1).det
  · exact pushforward_eval_rightOne_of_isUnit h1 s φ hg
  · have hnot : ¬ InOpenSiegelCell (polarizedDoubling g 1) :=
      fun hc ↦ hg ((inOpenSiegelCell_rightOne_iff g).mp hc)
    rw [pushforward_zero_outside_openCell D s φ hnot, hφ g hg]
/-- Injectivity of section pushforward on test functions supported in the Cayley-open cell. -/
theorem pushforward_eq_zero_iff {n : ℕ} {E : Type*} [Field E] [CharZero E] {D : OpenCellPushforward
    n E} (h1 : D.scalarNorm 1 = 1) (s : ℂ) {φ : Matrix (Fin n) (Fin n) E → ℂ} (hφ :
    SupportedOnCayleyCell φ) : pushforwardSectionLinear D s φ = 0 ↔ φ = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hzero ↦ by rw [hzero, map_zero]⟩
  funext g
  rw [← pushforward_eval_rightOne h1 s hφ g, hzero]
  rfl
/-- Pointwise holomorphy of pushed-forward Siegel sections across the entire complex plane. -/
theorem differentiable_pushforward_eval {n : ℕ} {E : Type*} [Field E] (D : OpenCellPushforward n E)
    (φ : Matrix (Fin n) (Fin n) E → ℂ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) :
    Differentiable ℂ (fun s ↦ pushforwardSectionLinear D s φ M) := by
  by_cases hM : InOpenDoublingOrbit M
  · have heq :
        (fun s ↦ pushforwardSectionLinear D s φ M) =
          fun s ↦
            Complex.exp (s * (Real.log (D.scalarNorm (bruhatParabolicBlock M).det) : ℂ)) *
              φ (bruhatOrbitElem M) := by
      funext s
      change pushforwardEval D s φ M = _
      simp [pushforwardEval, hM, blockModulus]
    rw [heq]
    exact ((differentiable_id.mul (differentiable_const _)).cexp).mul (differentiable_const _)
  · have heq : (fun s ↦ pushforwardSectionLinear D s φ M) = fun _ ↦ (0 : ℂ) := by
      funext s
      change pushforwardEval D s φ M = 0
      simp [pushforwardEval, hM]
    rw [heq]
    exact differentiable_const 0
/-- The indicator test function of the Cayley-open determinant locus. -/
noncomputable def cayleyCellIndicator {n : ℕ} {E : Type*} [Field E] (g : Matrix (Fin n) (Fin n) E) :
    ℂ := by
  classical
  exact if IsUnit (g + 1).det then 1 else 0
/-- The Cayley-cell indicator function is supported on the Cayley-open cell. -/
theorem supportedOnCayleyCell_indicator {n : ℕ} {E : Type*} [Field E] :
    SupportedOnCayleyCell (cayleyCellIndicator (n := n) (E := E)) := by
  intro g hg
  unfold cayleyCellIndicator
  split_ifs
  rfl
/-- Weighted Haar quadrature integral of a test function over open-cell unitary nodes. -/
noncomputable def cayleyHaarIntegral {n : ℕ} {E : Type*} (D : OpenCellPushforward n E) (φ : Matrix
    (Fin n) (Fin n) E → ℂ) : ℂ := (D.supportNodes.map fun g ↦ (D.haarWeight g : ℂ) * φ g).sum
/-- Orbital integral of a pushed-forward Siegel section over the open-cell unitary slice. -/
noncomputable def openCellSectionIntegral {n : ℕ} {E : Type*} [Field E] (D : OpenCellPushforward n
    E) (s : ℂ) (φ : Matrix (Fin n) (Fin n) E → ℂ) : ℂ := (D.supportNodes.map fun g ↦ (D.haarWeight g
    : ℂ) * pushforwardSectionLinear D s φ (polarizedDoubling g 1)).sum
/-- Reduction of the open-cell section orbital integral to the parameter-free Haar integral. -/
theorem openCellSectionIntegral_eq_haar {n : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero E] {D :
    OpenCellPushforward n E} (hD : IsAdmissiblePushforward D) (s : ℂ) (φ : Matrix (Fin n) (Fin n) E
    → ℂ) : openCellSectionIntegral D s φ = cayleyHaarIntegral D φ := by
  unfold openCellSectionIntegral cayleyHaarIntegral
  congr 1
  apply List.map_congr_left
  intro g hg
  have hg_unit : IsUnit (g + 1).det := (hD.2.2.2.2.2 g hg).1.2
  rw [pushforward_eval_rightOne_of_isUnit hD.2.2.1.1 s φ hg_unit]
/-- Independence of the open-cell orbital integral from the complex Siegel parameter. -/
theorem openCellSectionIntegral_indep_s {n : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero E] {D :
    OpenCellPushforward n E} (hD : IsAdmissiblePushforward D) (s₁ s₂ : ℂ) (φ : Matrix (Fin n) (Fin
    n) E → ℂ) : openCellSectionIntegral D s₁ φ = openCellSectionIntegral D s₂ φ := by
  rw [openCellSectionIntegral_eq_haar hD s₁ φ, openCellSectionIntegral_eq_haar hD s₂ φ]
/-- Entireness of the open-cell orbital integral across the whole complex plane. -/
theorem differentiable_openCellSectionIntegral {n : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero
    E] {D : OpenCellPushforward n E} (hD : IsAdmissiblePushforward D) (φ : Matrix (Fin n) (Fin n) E
    → ℂ) : Differentiable ℂ (fun s ↦ openCellSectionIntegral D s φ) := by
  have heq : (fun s ↦ openCellSectionIntegral D s φ) = fun _ ↦ cayleyHaarIntegral D φ := by
    funext s
    exact openCellSectionIntegral_eq_haar hD s φ
  rw [heq]
  exact differentiable_const _
private theorem list_sum_ofReal_pos {α : Type*} {L : List α} {w : α → ℝ} (hne : L ≠ []) (hpos : ∀ x
    ∈ L, 0 < w x) : 0 < ((L.map fun x ↦ (w x : ℂ)).sum).re := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons a tail ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_re, Complex.ofReal_re]
    have ha : 0 < w a := hpos a List.mem_cons_self
    cases tail with
    | nil =>
      simp only [List.map_nil, List.sum_nil, Complex.zero_re, add_zero]
      exact ha
    | cons b rest =>
      have htail : 0 < (((b :: rest).map fun x ↦ (w x : ℂ)).sum).re :=
        ih (List.cons_ne_nil b rest) (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx))
      linarith
/-- Strict nonvanishing of the open-cell orbital integral of the Cayley-cell indicator. -/
theorem openCellSectionIntegral_ne_zero {n : ℕ} {E : Type*} [Field E] [StarRing E] [CharZero E] {D :
    OpenCellPushforward n E} (hD : IsAdmissiblePushforward D) (s : ℂ) : openCellSectionIntegral D s
    cayleyCellIndicator ≠ 0 := by
  rw [openCellSectionIntegral_eq_haar hD s]
  have heq :
      cayleyHaarIntegral D cayleyCellIndicator =
        (D.supportNodes.map fun g ↦ (D.haarWeight g : ℂ)).sum := by
    unfold cayleyHaarIntegral
    congr 1
    apply List.map_congr_left
    intro g hg
    have hg_unit : IsUnit (g + 1).det := (hD.2.2.2.2.2 g hg).1.2
    have hind : cayleyCellIndicator g = 1 := by
      unfold cayleyCellIndicator
      split_ifs
      rfl
    rw [hind, mul_one]
  rw [heq]
  intro hzero
  have hpos : 0 < ((D.supportNodes.map fun g ↦ (D.haarWeight g : ℂ)).sum).re :=
    list_sum_ofReal_pos hD.2.2.2.1 (fun g hg ↦ (hD.2.2.2.2.2 g hg).2)
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos
end SiegelPushforward

/-! ### Section 5: Rank-Two and Rank-Three Indefinite Unitary Ground Producers -/
section GroundProducers
/-- First Pythagorean unit-circle eigenvalue corresponding to the primitive triple (3, 4, 5). -/
noncomputable def pythagUnit1 : ℂ := (3 + 4 * Complex.I) / 5
/-- Second Pythagorean unit-circle eigenvalue corresponding to the primitive triple (5, 12, 13). -/
noncomputable def pythagUnit2 : ℂ := (5 + 12 * Complex.I) / 13
/-- Third Pythagorean unit-circle eigenvalue corresponding to the primitive triple (8, 15, 17). -/
noncomputable def pythagUnit3 : ℂ := (8 + 15 * Complex.I) / 17
private theorem star_mul_self_eq_one {z : ℂ} (h : z.re * z.re + z.im * z.im = 1) : star z * z = 1 :=
    by
  apply Complex.ext
  · simpa [Complex.mul_re, sub_neg_eq_add] using h
  · simp [Complex.mul_im]
    ring
private theorem complex_ne_of_re_ne {z w : ℂ} (h : z.re ≠ w.re) : z ≠ w := fun heq ↦ h (congr_arg
    Complex.re heq)
private theorem pythagUnit1_unit : star pythagUnit1 * pythagUnit1 = 1 := star_mul_self_eq_one (by
    norm_num [pythagUnit1])
private theorem pythagUnit2_unit : star pythagUnit2 * pythagUnit2 = 1 := star_mul_self_eq_one (by
    norm_num [pythagUnit2])
private theorem pythagUnit3_unit : star pythagUnit3 * pythagUnit3 = 1 := star_mul_self_eq_one (by
    norm_num [pythagUnit3])
private theorem pythagUnit1_add_one_ne_zero : pythagUnit1 + 1 ≠ 0 := complex_ne_of_re_ne (by
    norm_num [pythagUnit1])
private theorem pythagUnit2_add_one_ne_zero : pythagUnit2 + 1 ≠ 0 := complex_ne_of_re_ne (by
    norm_num [pythagUnit2])
private theorem pythagUnit3_add_one_ne_zero : pythagUnit3 + 1 ≠ 0 := complex_ne_of_re_ne (by
    norm_num [pythagUnit3])
/-- The three Pythagorean unit-circle eigenvalues are pairwise distinct complex numbers. -/
theorem pythagUnit_pairwise_distinct : pythagUnit1 ≠ pythagUnit2 ∧ pythagUnit2 ≠ pythagUnit3 ∧
    pythagUnit1 ≠ pythagUnit3 := ⟨complex_ne_of_re_ne (by norm_num [pythagUnit1, pythagUnit2]),
    complex_ne_of_re_ne (by norm_num [pythagUnit2, pythagUnit3]), complex_ne_of_re_ne (by norm_num
    [pythagUnit1, pythagUnit3])⟩
/-- Indefinite signature (1, 1) Hermitian Gram matrix in rank two over the complex numbers. -/
noncomputable def indefFormRank2 : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
/-- Indefinite signature (2, 1) Hermitian Gram matrix in rank three over the complex numbers. -/
noncomputable def indefFormRank3 : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 1, -1]
/-- Rank-two unitary matrix with distinct complex Pythagorean eigenvalues in U(1, 1). -/
noncomputable def rank2PythagUnitary : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![pythagUnit1,
    pythagUnit2]
/-- Non-diagonal hyperbolic Lorentz boost in the indefinite unitary group U(1, 1). -/
noncomputable def rank2BoostUnitary : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![5 / 4, 3 / 4], ![3 /
    4, 5 / 4]]
/-- Rank-three unitary matrix with three distinct complex Pythagorean eigenvalues in U(2, 1). -/
noncomputable def rank3PythagUnitary : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![pythagUnit1,
    pythagUnit2, pythagUnit3]
/-- Mixed complex-phase and hyperbolic boost element in the rank-three indefinite unitary group. -/
noncomputable def rank3BoostUnitary : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![pythagUnit1, 0, 0],
    ![0, 5 / 4, 3 / 4], ![0, 3 / 4, 5 / 4]]
/-- Non-identity Siegel parabolic scaling matrix in the split doubled rank-two unitary group. -/
noncomputable def rank2ScalingParabolic : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks
    (diagonal ![(2 : ℂ)⁻¹, 1]) 0 0 (diagonal ![2, 1])
private theorem diagonal_conjTranspose {n : ℕ} (d : Fin n → ℂ) : (diagonal d)ᴴ = diagonal (fun i ↦
    star (d i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
private theorem diagonal_add_one {n : ℕ} (d : Fin n → ℂ) : diagonal d + 1 = diagonal (fun i ↦ d i +
    1) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
private theorem isHermitianForm_diagonal {n : ℕ} {d : Fin n → ℂ} (hd : ∀ i, star (d i) = d i) (hdet
    : (∏ i, d i) ≠ 0) : IsHermitianForm (diagonal d) := by
  refine ⟨by rw [diagonal_conjTranspose, funext hd], ?_⟩
  rw [det_diagonal]
  exact Ne.isUnit hdet
/-- Ground witness: the rank-two signature (1, 1) form is a non-degenerate Hermitian form. -/
theorem isHermitianForm_indefFormRank2 : IsHermitianForm indefFormRank2 := by
  refine isHermitianForm_diagonal (fun i ↦ ?_) ?_
  · fin_cases i
    · simp
    · simp
  · rw [Fin.prod_univ_two]
    norm_num
/-- Ground witness: the rank-three signature (2, 1) form is a non-degenerate Hermitian form. -/
theorem isHermitianForm_indefFormRank3 : IsHermitianForm indefFormRank3 := by
  refine isHermitianForm_diagonal (fun i ↦ ?_) ?_
  · fin_cases i
    · simp
    · simp
    · simp
  · rw [Fin.prod_univ_three]
    norm_num
/-- Ground witness: the rank-two Pythagorean matrix lies in the indefinite unitary group. -/
theorem isUnitaryElem_rank2Pythag : IsUnitaryElem indefFormRank2 rank2PythagUnitary := by
  unfold IsUnitaryElem rank2PythagUnitary indefFormRank2
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · simpa [mul_assoc] using pythagUnit1_unit
  · change star pythagUnit2 * -1 * pythagUnit2 = -1
    calc
      star pythagUnit2 * -1 * pythagUnit2 = -(star pythagUnit2 * pythagUnit2) := by ring
      _ = -1 := by rw [pythagUnit2_unit]
/-- Ground witness: the hyperbolic Lorentz boost lies in the rank-two indefinite unitary group. -/
theorem isUnitaryElem_rank2Boost : IsUnitaryElem indefFormRank2 rank2BoostUnitary := by
  unfold IsUnitaryElem
  ext i j
  fin_cases i
  · fin_cases j
    · simp [rank2BoostUnitary, indefFormRank2, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
    · simp [rank2BoostUnitary, indefFormRank2, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
  · fin_cases j
    · simp [rank2BoostUnitary, indefFormRank2, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
    · simp [rank2BoostUnitary, indefFormRank2, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
/-- Ground witness: the rank-three Pythagorean matrix preserves the signature (2, 1) form. -/
theorem isUnitaryElem_rank3Pythag : IsUnitaryElem indefFormRank3 rank3PythagUnitary := by
  unfold IsUnitaryElem rank3PythagUnitary indefFormRank3
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · simpa [mul_assoc] using pythagUnit1_unit
  · simpa [mul_assoc] using pythagUnit2_unit
  · change star pythagUnit3 * -1 * pythagUnit3 = -1
    calc
      star pythagUnit3 * -1 * pythagUnit3 = -(star pythagUnit3 * pythagUnit3) := by ring
      _ = -1 := by rw [pythagUnit3_unit]
/-- Ground witness: the mixed phase-boost matrix preserves the rank-three signature (2, 1) form. -/
theorem isUnitaryElem_rank3Boost : IsUnitaryElem indefFormRank3 rank3BoostUnitary := by
  unfold IsUnitaryElem
  ext i j
  fin_cases i
  · fin_cases j
    · have h00 : star pythagUnit1 * pythagUnit1 = 1 := pythagUnit1_unit
      simpa [rank3BoostUnitary, indefFormRank3, Matrix.mul_apply, Fin.sum_univ_three] using h00
    · simp [rank3BoostUnitary, indefFormRank3, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [rank3BoostUnitary, indefFormRank3, Matrix.mul_apply, Fin.sum_univ_three]
  · fin_cases j
    · simp [rank3BoostUnitary, indefFormRank3, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [rank3BoostUnitary, indefFormRank3, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
      norm_num
    · simp [rank3BoostUnitary, indefFormRank3, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
      norm_num
  · fin_cases j
    · simp [rank3BoostUnitary, indefFormRank3, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [rank3BoostUnitary, indefFormRank3, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
      norm_num
    · simp [rank3BoostUnitary, indefFormRank3, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
      norm_num
/-- Ground witness: the rank-two Pythagorean unitary matrix lies in the Cayley-open cell. -/
theorem isCayleyUnitaryNode_rank2Pythag : IsCayleyUnitaryNode indefFormRank2 rank2PythagUnitary :=
    by
  refine ⟨isUnitaryElem_rank2Pythag, ?_⟩
  rw [rank2PythagUnitary, diagonal_add_one, det_diagonal, Fin.prod_univ_two]
  exact Ne.isUnit (mul_ne_zero pythagUnit1_add_one_ne_zero pythagUnit2_add_one_ne_zero)
private theorem isCayleyUnitaryNode_rank2Boost : IsCayleyUnitaryNode indefFormRank2
    rank2BoostUnitary := by
  refine ⟨isUnitaryElem_rank2Boost, ?_⟩
  rw [det_fin_two]
  exact Ne.isUnit (complex_ne_of_re_ne (by norm_num [rank2BoostUnitary]))
/-- Ground witness: the rank-three Pythagorean unitary matrix lies in the Cayley-open cell. -/
theorem isCayleyUnitaryNode_rank3Pythag : IsCayleyUnitaryNode indefFormRank3 rank3PythagUnitary :=
    by
  refine ⟨isUnitaryElem_rank3Pythag, ?_⟩
  rw [rank3PythagUnitary, diagonal_add_one, det_diagonal, Fin.prod_univ_three]
  exact Ne.isUnit (mul_ne_zero
    (mul_ne_zero pythagUnit1_add_one_ne_zero pythagUnit2_add_one_ne_zero)
    pythagUnit3_add_one_ne_zero)
private theorem isCayleyUnitaryNode_rank3Boost : IsCayleyUnitaryNode indefFormRank3
    rank3BoostUnitary := by
  refine ⟨isUnitaryElem_rank3Boost, ?_⟩
  have hdet : (rank3BoostUnitary + 1).det = (pythagUnit1 + 1) * (9 / 2 : ℂ) := by
    rw [det_fin_three]
    simp [rank3BoostUnitary]
    ring
  rw [hdet]
  exact Ne.isUnit (mul_ne_zero pythagUnit1_add_one_ne_zero (by norm_num))
private theorem rank2Pythag_ne_boost : rank2PythagUnitary ≠ rank2BoostUnitary :=
  fun h ↦ complex_ne_of_re_ne (by norm_num [rank2PythagUnitary, rank2BoostUnitary])
    (congr_fun (congr_fun h 0) 1)
private theorem rank3Pythag_ne_boost : rank3PythagUnitary ≠ rank3BoostUnitary :=
  fun h ↦ complex_ne_of_re_ne (by norm_num [rank3PythagUnitary, rank3BoostUnitary])
    (congr_fun (congr_fun h 1) 2)
/-- Ground witness: the rank-two scaling matrix lies in the Siegel parabolic subgroup. -/
theorem isSiegelParabolic_rank2Scaling : IsSiegelParabolic rank2ScalingParabolic := rfl
private theorem isUnit_rank2Scaling_toBlocks22 : IsUnit rank2ScalingParabolic.toBlocks₂₂.det := by
  change IsUnit (diagonal ![(2 : ℂ), 1]).det
  rw [det_diagonal, Fin.prod_univ_two]
  exact Ne.isUnit (by norm_num)
/-- Ground witness: the rank-two Pythagorean doubling image lies in the open Siegel cell. -/
theorem inOpenSiegelCell_rank2Ground : InOpenSiegelCell (polarizedDoubling rank2PythagUnitary 1) :=
    (inOpenSiegelCell_rightOne_iff rank2PythagUnitary).mpr isCayleyUnitaryNode_rank2Pythag.2
/-- Ground witness: scaling-parabolic translation produces an open doubling orbit element. -/
theorem inOpenDoublingOrbit_rank2Ground : InOpenDoublingOrbit (rank2ScalingParabolic *
    polarizedDoubling rank2PythagUnitary 1) := by
  rw [inOpenDoublingOrbit_parabolic_mul_iff isSiegelParabolic_rank2Scaling
    isUnit_rank2Scaling_toBlocks22]
  exact (inOpenDoublingOrbit_rightOne_iff rank2PythagUnitary).mpr isCayleyUnitaryNode_rank2Pythag.2
/-- Primary closed rank-two open-cell pushforward producer at residue cardinality five. -/
noncomputable def rank2GroundPushforward : OpenCellPushforward 2 ℂ where
  gramForm := indefFormRank2
  residueCard := 5
  scalarNorm := Complex.normSq
  supportNodes := [rank2PythagUnitary, rank2BoostUnitary]
  haarWeight := fun _ ↦ congruenceCosetWeight 5 1
/-- Secondary closed rank-two open-cell pushforward producer at residue cardinality three. -/
noncomputable def rank2RamifiedPushforward : OpenCellPushforward 2 ℂ where
  gramForm := indefFormRank2
  residueCard := 3
  scalarNorm := Complex.normSq
  supportNodes := [rank2PythagUnitary, rank2BoostUnitary]
  haarWeight := fun _ ↦ congruenceCosetWeight 3 2
/-- Closed rank-three open-cell pushforward producer on U(2, 1) at residue cardinality seven. -/
noncomputable def rank3GroundPushforward : OpenCellPushforward 3 ℂ where
  gramForm := indefFormRank3
  residueCard := 7
  scalarNorm := Complex.normSq
  supportNodes := [rank3PythagUnitary, rank3BoostUnitary]
  haarWeight := fun _ ↦ congruenceCosetWeight 7 1
/-- The primary and ramified rank-two ground pushforward producers are distinct closed objects. -/
theorem rank2GroundPushforward_ne_ramified : rank2GroundPushforward ≠ rank2RamifiedPushforward := by
  intro h
  have hcard : rank2GroundPushforward.residueCard = rank2RamifiedPushforward.residueCard :=
    congr_arg OpenCellPushforward.residueCard h
  norm_num [rank2GroundPushforward, rank2RamifiedPushforward] at hcard
private theorem isOpenCellQuadrature_pair {n : ℕ} {Φ g₁ g₂ : Matrix (Fin n) (Fin n) ℂ} {q lvl : ℕ}
    (hne : g₁ ≠ g₂) (hg₁ : IsCayleyUnitaryNode Φ g₁) (hg₂ : IsCayleyUnitaryNode Φ g₂) (hq : 2 ≤ q) :
    IsOpenCellQuadrature ⟨Φ, q, Complex.normSq, [g₁, g₂], fun _ ↦ congruenceCosetWeight q lvl⟩ := by
  refine ⟨List.cons_ne_nil _ _, by simp [hne], fun g hg ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact ⟨hg₁, congruenceCosetWeight_pos hq lvl⟩
  · exact ⟨hg₂, congruenceCosetWeight_pos hq lvl⟩
/-- Ground witness: the primary rank-two producer carries an admissible open-cell quadrature. -/
theorem isOpenCellQuadrature_rank2Ground : IsOpenCellQuadrature rank2GroundPushforward :=
  isOpenCellQuadrature_pair rank2Pythag_ne_boost isCayleyUnitaryNode_rank2Pythag
    isCayleyUnitaryNode_rank2Boost (by decide)
/-- Ground witness: the primary rank-two pushforward producer is fully admissible. -/
theorem isAdmissiblePushforward_rank2Ground : IsAdmissiblePushforward rank2GroundPushforward :=
  ⟨by decide, isHermitianForm_indefFormRank2, isLocalDetNorm_complexNormSq,
    isOpenCellQuadrature_rank2Ground⟩
/-- Ground witness: the secondary ramified rank-two pushforward producer is fully admissible. -/
theorem isAdmissiblePushforward_rank2Ramified : IsAdmissiblePushforward rank2RamifiedPushforward :=
  ⟨by decide, isHermitianForm_indefFormRank2, isLocalDetNorm_complexNormSq,
    isOpenCellQuadrature_pair rank2Pythag_ne_boost isCayleyUnitaryNode_rank2Pythag
      isCayleyUnitaryNode_rank2Boost (by decide)⟩
/-- Ground witness: the rank-three U(2, 1) pushforward producer is fully admissible. -/
theorem isAdmissiblePushforward_rank3Ground : IsAdmissiblePushforward rank3GroundPushforward :=
  ⟨by decide, isHermitianForm_indefFormRank3, isLocalDetNorm_complexNormSq,
    isOpenCellQuadrature_pair rank3Pythag_ne_boost isCayleyUnitaryNode_rank3Pythag
      isCayleyUnitaryNode_rank3Boost (by decide)⟩
/-- Ground witness: the rank-two complex Cayley-cell indicator is Cayley-cell supported. -/
theorem supportedOnCayleyCell_ground : SupportedOnCayleyCell (cayleyCellIndicator (n := 2) (E := ℂ))
    := supportedOnCayleyCell_indicator
/-- Orbit recovery and nonvanishing entire section integrals on rank-two and rank-three grounds. -/
theorem ground_producers_orbit_and_nonvanishing (s : ℂ) : bruhatOrbitElem (rank2ScalingParabolic *
    polarizedDoubling rank2PythagUnitary 1) = rank2PythagUnitary ∧ bruhatOrbitElem
    (polarizedDoubling rank3PythagUnitary 1) = rank3PythagUnitary ∧ openCellSectionIntegral
    rank2GroundPushforward s cayleyCellIndicator ≠ 0 ∧ openCellSectionIntegral
    rank3GroundPushforward s cayleyCellIndicator ≠ 0 := by
  refine ⟨?_, bruhatOrbitElem_rightOne isCayleyUnitaryNode_rank3Pythag.2,
    openCellSectionIntegral_ne_zero isAdmissiblePushforward_rank2Ground s,
    openCellSectionIntegral_ne_zero isAdmissiblePushforward_rank3Ground s⟩
  rw [bruhatOrbitElem_parabolic_mul isSiegelParabolic_rank2Scaling isUnit_rank2Scaling_toBlocks22
    inOpenSiegelCell_rank2Ground]
  exact bruhatOrbitElem_rightOne isCayleyUnitaryNode_rank2Pythag.2
end GroundProducers

/-! ### Section 6: Sharpness Counterexamples at the Antipodal Boundary and in Characteristic Two -/
section SharpnessCounterexamples
/-- The antipodal negative-identity unitary matrix in rank two over the complex numbers. -/
def antipodalRank2 : Matrix (Fin 2) (Fin 2) ℂ := -1
/-- The antipodal matrix preserves both definite and indefinite rank-two Hermitian forms. -/
theorem antipodal_isUnitary_rank2 : IsUnitaryElem (1 : Matrix (Fin 2) (Fin 2) ℂ) antipodalRank2 ∧
    IsUnitaryElem indefFormRank2 antipodalRank2 := ⟨isUnitaryElem_neg_one 1, isUnitaryElem_neg_one
    indefFormRank2⟩
/-- Antipodal boundary obstruction: negative identity doubling lies outside the open cell. -/
theorem antipodal_not_inOpenSiegelCell : ¬ InOpenSiegelCell (polarizedDoubling antipodalRank2 1) :=
    by
  rw [inOpenSiegelCell_rightOne_iff, antipodalRank2, neg_add_cancel, det_zero]
  exact not_isUnit_zero
/-- Every left Siegel parabolic translate of the antipodal doubling lies outside the open cell. -/
theorem antipodal_coset_not_inOpenSiegelCell {P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hP :
    IsSiegelParabolic P) : ¬ InOpenSiegelCell (P * polarizedDoubling antipodalRank2 1) := by
  unfold InOpenSiegelCell
  rw [toBlocks22_mul_of_parabolic hP]
  have hzero : (polarizedDoubling antipodalRank2 1).toBlocks₂₂ = 0 := by
    unfold polarizedDoubling antipodalRank2
    rw [fromBlocks_smul]
    change (2 : ℂ)⁻¹ • ((-1 : Matrix (Fin 2) (Fin 2) ℂ) + 1) = 0
    rw [neg_add_cancel, smul_zero]
  rw [hzero, Matrix.mul_zero, det_zero]
  exact not_isUnit_zero
/-- Rank-two identity matrix over the field of two elements for characteristic-two sharpness. -/
def char2IdentityRank2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
/-- In characteristic two, adding the rank-two identity matrix to itself gives zero. -/
theorem char2_one_add_one_eq_zero : char2IdentityRank2 + char2IdentityRank2 = 0 := by
  unfold char2IdentityRank2
  rw [← two_smul (ZMod 2) (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))]
  have htwo : (2 : ZMod 2) = 0 := rfl
  rw [htwo, zero_smul]
/-- Characteristic-two open-cell collapse of the unnormalized doubling block at the identity. -/
theorem char2_rawDoubling_not_inOpenSiegelCell : (rawDoublingBlock char2IdentityRank2
    char2IdentityRank2).toBlocks₂₂ = 0 ∧ (rawDoublingBlock char2IdentityRank2
    char2IdentityRank2).toBlocks₂₂.det = 0 ∧ ¬ InOpenSiegelCell (rawDoublingBlock char2IdentityRank2
    char2IdentityRank2) := by
  have h22 : (rawDoublingBlock char2IdentityRank2 char2IdentityRank2).toBlocks₂₂ = 0 :=
    char2_one_add_one_eq_zero
  have hdet : (rawDoublingBlock char2IdentityRank2 char2IdentityRank2).toBlocks₂₂.det = 0 := by
    rw [h22, det_zero]
  refine ⟨h22, hdet, ?_⟩
  rw [InOpenSiegelCell, hdet]
  exact not_isUnit_zero
/-- In characteristic two, the polarization matrix squares to zero and has zero determinant. -/
theorem char2_polarizerMat_det_eq_zero : polarizerMat 2 (ZMod 2) * polarizerMat 2 (ZMod 2) = 0 ∧
    (polarizerMat 2 (ZMod 2)).det = 0 ∧ ¬ IsUnit (polarizerMat 2 (ZMod 2)).det := by
  have hsq : polarizerMat 2 (ZMod 2) * polarizerMat 2 (ZMod 2) = 0 := by
    rw [polarizerMat_sq]
    have htwo : (2 : ZMod 2) = 0 := rfl
    rw [htwo, zero_smul]
  have hdet_sq : (polarizerMat 2 (ZMod 2)).det * (polarizerMat 2 (ZMod 2)).det = 0 := by
    rw [← det_mul, hsq, det_zero]
  have hdet : (polarizerMat 2 (ZMod 2)).det = 0 := by
    generalize (polarizerMat 2 (ZMod 2)).det = d at hdet_sq ⊢
    fin_cases d
    · rfl
    · contradiction
  refine ⟨hsq, hdet, ?_⟩
  rw [hdet]
  exact not_isUnit_zero
end SharpnessCounterexamples

end RepresentationTheory.PadicGroups.OpenBruhatSection
