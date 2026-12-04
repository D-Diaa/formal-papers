module

public import PaperLib.Geometry.Lie.SymmetricPair
public import PaperLib.RepresentationTheory.Lie.IndefiniteSymplectic.Group
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.Lie.Symplectic.Killing

import Mathlib.Tactic.NoncommRing

/-!
# Real Form $\mathfrak{sp}(p, q)$ and Cartan Decomposition of $\mathfrak{sp}(p + q, \mathbb{C})$

This module constructs the real Lie algebra $\mathfrak{sp}(p, q) \le
\mathfrak{sp}(p + q, \mathbb{C})$, the involutive $\mathbb{C}$-Lie automorphism
$\theta(X) = \Sigma_{p,q} X \Sigma_{p,q}$, the symmetric Cartan decomposition
$\mathfrak{sp}(p + q, \mathbb{C}) = \mathfrak{k}_{\mathbb{C}} \oplus \mathfrak{p}_{\mathbb{C}}$,
and the positivity of the Cartan-twisted Killing form $-\kappa(X, \theta X)$ on
$\mathfrak{sp}(p, q)$.

## Main declarations

- `PaperLib.LieAlgebra.IndefiniteSymplectic.instLieAlgebraRealSp`: real Lie algebra instance on
  `LieAlgebra.Symplectic.sp l ℂ`.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.indefiniteSp`: $\mathfrak{sp}(p, q)$ as a real Lie
  subalgebra of `sp (Fin p ⊕ Fin q) ℂ`, with `eq_add_I_smul_of_sp`.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.cartanInvolution`: the Cartan involution
  `θ(X) = Σ X Σ`.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.compactSubalgebra`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.noncompactSubmodule`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.isSymmetricDecomposition_cartan`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.compactSubalgebraEquivProd`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.center_compactSubalgebra_eq_bot`.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.killingForm_cartanInvolution_self_im_eq_zero`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.killingForm_cartanInvolution_self_re`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.killingForm_cartanInvolution_self_neg`, and
  `cartanInvolution_eq_neg_conjTranspose_of_mem_indefiniteSp`.
-/

public section

namespace PaperLib.LieAlgebra.IndefiniteSymplectic

open Matrix LieAlgebra.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev spMatrix {p q : ℕ} (X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
    Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
      ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ :=
  X.val

/-- Real Lie algebra structure on `LieAlgebra.Symplectic.sp l ℂ`, inheriting the existing real
module structure via `ℂ`. -/
noncomputable scoped instance instLieAlgebraRealSp (l : Type*) [DecidableEq l] [Fintype l] :
    LieAlgebra ℝ (LieAlgebra.Symplectic.sp l ℂ) where
  lie_smul t X Y := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket]
    exact LieAlgebra.lie_smul t (X : Matrix (l ⊕ l) (l ⊕ l) ℂ) (Y : Matrix (l ⊕ l) (l ⊕ l) ℂ)

private lemma real_smul_coe_sp {l : Type*} [DecidableEq l] [Fintype l] (r : ℝ) (X : sp l ℂ) :
    ((r • X : sp l ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ) =
      (r : ℂ) • (X : Matrix (l ⊕ l) (l ⊕ l) ℂ) := by
  ext i j
  simp [Complex.real_smul]

/-- The real Lie subalgebra $\mathfrak{sp}(p, q) \le \mathfrak{sp}(p + q, \mathbb{C})$ of
complex symplectic matrices satisfying `Xᴴ * signatureMatrix p q + signatureMatrix p q * X = 0`. -/
def indefiniteSp (p q : ℕ) :
    LieSubalgebra ℝ (LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) where
  carrier := {X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ |
    (spMatrix X)ᴴ * signatureMatrix p q + signatureMatrix p q * spMatrix X = 0}
  zero_mem' := by simp [spMatrix]
  add_mem' {X Y} hX hY := by
    have hX' : (spMatrix X)ᴴ * signatureMatrix p q +
        signatureMatrix p q * spMatrix X = 0 := hX
    have hY' : (spMatrix Y)ᴴ * signatureMatrix p q +
        signatureMatrix p q * spMatrix Y = 0 := hY
    change (spMatrix (X + Y))ᴴ * signatureMatrix p q +
        signatureMatrix p q * spMatrix (X + Y) = 0
    have hadd : spMatrix (X + Y) = spMatrix X + spMatrix Y := rfl
    rw [hadd, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    calc
      (spMatrix X)ᴴ * signatureMatrix p q + (spMatrix Y)ᴴ * signatureMatrix p q +
          (signatureMatrix p q * spMatrix X + signatureMatrix p q * spMatrix Y)
        = ((spMatrix X)ᴴ * signatureMatrix p q + signatureMatrix p q * spMatrix X) +
          ((spMatrix Y)ᴴ * signatureMatrix p q + signatureMatrix p q * spMatrix Y) := by abel
      _ = 0 := by rw [hX', hY', add_zero]
  smul_mem' r {X} hX := by
    have hX' : (spMatrix X)ᴴ * signatureMatrix p q +
        signatureMatrix p q * spMatrix X = 0 := hX
    change (spMatrix (r • X))ᴴ * signatureMatrix p q +
        signatureMatrix p q * spMatrix (r • X) = 0
    have hsmul : spMatrix (r • X) = (r : ℂ) • spMatrix X := real_smul_coe_sp r X
    rw [hsmul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX', smul_zero]
  lie_mem' {X Y} hX hY := by
    have hX' : (spMatrix X)ᴴ * signatureMatrix p q =
        -(signatureMatrix p q * spMatrix X) := eq_neg_of_add_eq_zero_left hX
    have hY' : (spMatrix Y)ᴴ * signatureMatrix p q =
        -(signatureMatrix p q * spMatrix Y) := eq_neg_of_add_eq_zero_left hY
    change (spMatrix ⁅X, Y⁆)ᴴ * signatureMatrix p q +
        signatureMatrix p q * spMatrix ⁅X, Y⁆ = 0
    have hbr : spMatrix ⁅X, Y⁆ = spMatrix X * spMatrix Y - spMatrix Y * spMatrix X := rfl
    rw [hbr, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      ((spMatrix Y)ᴴ * (spMatrix X)ᴴ - (spMatrix X)ᴴ * (spMatrix Y)ᴴ) * signatureMatrix p q +
          signatureMatrix p q * (spMatrix X * spMatrix Y - spMatrix Y * spMatrix X)
        = (spMatrix Y)ᴴ * ((spMatrix X)ᴴ * signatureMatrix p q) -
          (spMatrix X)ᴴ * ((spMatrix Y)ᴴ * signatureMatrix p q) +
          signatureMatrix p q * spMatrix X * spMatrix Y -
          signatureMatrix p q * spMatrix Y * spMatrix X := by noncomm_ring
      _ = -((spMatrix Y)ᴴ * (signatureMatrix p q * spMatrix X)) +
          (spMatrix X)ᴴ * (signatureMatrix p q * spMatrix Y) +
          signatureMatrix p q * spMatrix X * spMatrix Y -
          signatureMatrix p q * spMatrix Y * spMatrix X := by
          rw [hX', hY', Matrix.mul_neg, Matrix.mul_neg, sub_neg_eq_add]
      _ = -(((spMatrix Y)ᴴ * signatureMatrix p q) * spMatrix X) +
          ((spMatrix X)ᴴ * signatureMatrix p q) * spMatrix Y +
          signatureMatrix p q * spMatrix X * spMatrix Y -
          signatureMatrix p q * spMatrix Y * spMatrix X := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hX', hY']; noncomm_ring

/-- Definitional carrier characterization of `indefiniteSp`. -/
theorem indefiniteSp_def (p q : ℕ) :
    (indefiniteSp p q : Set (LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ)) =
      {X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ |
        (X : Matrix _ _ ℂ)ᴴ * signatureMatrix p q +
          signatureMatrix p q * (X : Matrix _ _ ℂ) = 0} := by
  rfl

@[simp, grind =]
theorem mem_indefiniteSp_iff (p q : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
    X ∈ indefiniteSp p q ↔
      (X : Matrix _ _ ℂ)ᴴ * signatureMatrix p q +
        signatureMatrix p q * (X : Matrix _ _ ℂ) = 0 := by
  rfl

private lemma sig_conj_mem_sp (p q : ℕ) {A : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) _ ℂ}
    (hA : A ∈ sp (Fin p ⊕ Fin q) ℂ) :
    signatureMatrix p q * A * signatureMatrix p q ∈ sp (Fin p ⊕ Fin q) ℂ := by
  rw [mem_sp] at hA ⊢
  rw [Matrix.transpose_mul, Matrix.transpose_mul, signatureMatrix_transpose]
  calc
    signatureMatrix p q * (Aᵀ * signatureMatrix p q) * Matrix.J (Fin p ⊕ Fin q) ℂ
      = signatureMatrix p q * (Aᵀ * (signatureMatrix p q * Matrix.J (Fin p ⊕ Fin q) ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = signatureMatrix p q * (Aᵀ * Matrix.J (Fin p ⊕ Fin q) ℂ) * signatureMatrix p q := by
        rw [signatureMatrix_mul_J]; simp only [Matrix.mul_assoc]
    _ = signatureMatrix p q * (-(Matrix.J (Fin p ⊕ Fin q) ℂ * A)) * signatureMatrix p q := by
        rw [hA]
    _ = -(Matrix.J (Fin p ⊕ Fin q) ℂ * (signatureMatrix p q * A * signatureMatrix p q)) := by
        rw [Matrix.mul_neg, Matrix.neg_mul]
        congr 1
        simp only [← Matrix.mul_assoc, signatureMatrix_mul_J]

/-- The involutive Cartan automorphism `θ(X) = Σ X Σ` of `sp (Fin p ⊕ Fin q) ℂ`. -/
def cartanInvolution (p q : ℕ) :
    LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ ≃ₗ⁅ℂ⁆
      LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ where
  toFun X := ⟨signatureMatrix p q * spMatrix X * signatureMatrix p q,
    sig_conj_mem_sp p q X.2⟩
  invFun X := ⟨signatureMatrix p q * spMatrix X * signatureMatrix p q,
    sig_conj_mem_sp p q X.2⟩
  left_inv X := by
    apply Subtype.ext
    change signatureMatrix p q *
        (signatureMatrix p q * spMatrix X * signatureMatrix p q) *
        signatureMatrix p q = spMatrix X
    simp only [Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.mul_one]
    rw [← Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.one_mul]
  right_inv X := by
    apply Subtype.ext
    change signatureMatrix p q *
        (signatureMatrix p q * spMatrix X * signatureMatrix p q) *
        signatureMatrix p q = spMatrix X
    simp only [Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.mul_one]
    rw [← Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.one_mul]
  map_add' X Y := by
    apply Subtype.ext
    change signatureMatrix p q * (spMatrix X + spMatrix Y) * signatureMatrix p q =
      signatureMatrix p q * spMatrix X * signatureMatrix p q +
        signatureMatrix p q * spMatrix Y * signatureMatrix p q
    simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    apply Subtype.ext
    change signatureMatrix p q * (c • spMatrix X) * signatureMatrix p q =
      c • (signatureMatrix p q * spMatrix X * signatureMatrix p q)
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {X Y} := by
    apply Subtype.ext
    change signatureMatrix p q *
        (spMatrix X * spMatrix Y - spMatrix Y * spMatrix X) *
        signatureMatrix p q =
      (signatureMatrix p q * spMatrix X * signatureMatrix p q) *
          (signatureMatrix p q * spMatrix Y * signatureMatrix p q) -
        (signatureMatrix p q * spMatrix Y * signatureMatrix p q) *
          (signatureMatrix p q * spMatrix X * signatureMatrix p q)
    have h1 : (signatureMatrix p q * spMatrix X * signatureMatrix p q) *
        (signatureMatrix p q * spMatrix Y * signatureMatrix p q) =
        signatureMatrix p q * (spMatrix X * spMatrix Y) * signatureMatrix p q := by
      calc
        _ = signatureMatrix p q * spMatrix X *
            (signatureMatrix p q * signatureMatrix p q) *
            spMatrix Y * signatureMatrix p q := by simp only [Matrix.mul_assoc]
        _ = signatureMatrix p q * (spMatrix X * spMatrix Y) * signatureMatrix p q := by
            rw [signatureMatrix_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : (signatureMatrix p q * spMatrix Y * signatureMatrix p q) *
        (signatureMatrix p q * spMatrix X * signatureMatrix p q) =
        signatureMatrix p q * (spMatrix Y * spMatrix X) * signatureMatrix p q := by
      calc
        _ = signatureMatrix p q * spMatrix Y *
            (signatureMatrix p q * signatureMatrix p q) *
            spMatrix X * signatureMatrix p q := by simp only [Matrix.mul_assoc]
        _ = signatureMatrix p q * (spMatrix Y * spMatrix X) * signatureMatrix p q := by
            rw [signatureMatrix_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]

/-- Definitional formula for `cartanInvolution`. -/
theorem cartanInvolution_def (p q : ℕ) (X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
    ((cartanInvolution p q X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
      Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) _ ℂ) =
      signatureMatrix p q * (X : Matrix _ _ ℂ) * signatureMatrix p q := by
  rfl

@[simp, grind =]
theorem coe_cartanInvolution (p q : ℕ) (X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
    ((cartanInvolution p q X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
      Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) _ ℂ) =
      signatureMatrix p q * (X : Matrix _ _ ℂ) * signatureMatrix p q := by
  rfl

@[simp]
theorem cartanInvolution_symm (p q : ℕ) :
    (cartanInvolution p q).symm = cartanInvolution p q := by
  rfl

/-- `cartanInvolution p q` is an involutive Lie algebra automorphism. -/
theorem isInvolutive_cartanInvolution (p q : ℕ) :
    (cartanInvolution p q).IsInvolutive := by
  intro X
  apply Subtype.ext
  rw [coe_cartanInvolution, coe_cartanInvolution]
  simp only [Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.mul_one]
  rw [← Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.one_mul]

/-- The complexified compact subalgebra $\mathfrak{k}_{\mathbb{C}}$, fixed by
`cartanInvolution p q`. -/
def compactSubalgebra (p q : ℕ) :
    LieSubalgebra ℂ (LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :=
  (cartanInvolution p q).toLieHom.fixedSubalgebra

/-- The complexified noncompact subspace $\mathfrak{p}_{\mathbb{C}}$, negated by
`cartanInvolution p q`. -/
def noncompactSubmodule (p q : ℕ) :
    Submodule ℂ (LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :=
  (cartanInvolution p q).antiFixedSubmodule

/-- Definitional expansion of `compactSubalgebra`. -/
theorem compactSubalgebra_def (p q : ℕ) :
    compactSubalgebra p q = (cartanInvolution p q).toLieHom.fixedSubalgebra := by
  rfl

/-- Definitional expansion of `noncompactSubmodule`. -/
theorem noncompactSubmodule_def (p q : ℕ) :
    noncompactSubmodule p q = (cartanInvolution p q).antiFixedSubmodule := by
  rfl

@[simp, grind =]
theorem mem_compactSubalgebra_iff (p q : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
    X ∈ compactSubalgebra p q ↔ cartanInvolution p q X = X := by
  rw [compactSubalgebra_def, LieHom.mem_fixedSubalgebra]
  rfl

@[simp, grind =]
theorem mem_noncompactSubmodule_iff (p q : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
    X ∈ noncompactSubmodule p q ↔ cartanInvolution p q X = -X := by
  rw [noncompactSubmodule_def, LieEquiv.mem_antiFixedSubmodule_iff]

/-- Membership in `compactSubalgebra p q` is equivalent to commuting with `signatureMatrix p q`. -/
theorem mem_compactSubalgebra_iff_commute (p q : ℕ)
    (X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
    X ∈ compactSubalgebra p q ↔ Commute (X : Matrix _ _ ℂ) (signatureMatrix p q) := by
  rw [mem_compactSubalgebra_iff, Subtype.ext_iff, coe_cartanInvolution, commute_iff_eq]
  constructor
  · intro h
    calc
      (X : Matrix _ _ ℂ) * signatureMatrix p q
        = (signatureMatrix p q * (X : Matrix _ _ ℂ) * signatureMatrix p q) *
            signatureMatrix p q := by rw [h]
      _ = signatureMatrix p q * (X : Matrix _ _ ℂ) := by
          rw [Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.mul_one]
  · intro h
    rw [← h, Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.mul_one]

/-- `(compactSubalgebra p q, noncompactSubmodule p q)` forms a Cartan symmetric decomposition
of `sp (Fin p ⊕ Fin q) ℂ`. -/
theorem isSymmetricDecomposition_cartan (p q : ℕ) :
    LieAlgebra.IsSymmetricDecomposition (compactSubalgebra p q) (noncompactSubmodule p q) :=
  (isInvolutive_cartanInvolution p q).isSymmetricDecomposition
    (IsUnit.mk0 (2 : ℂ) two_ne_zero)

/-- Block-diagonal Lie algebra isomorphism identifying `compactSubalgebra p q` with
`sp (Fin p) ℂ × sp (Fin q) ℂ`. -/
noncomputable def compactSubalgebraEquivProd (p q : ℕ) :
    compactSubalgebra p q ≃ₗ⁅ℂ⁆
      (LieAlgebra.Symplectic.sp (Fin p) ℂ × LieAlgebra.Symplectic.sp (Fin q) ℂ) where
  toFun X :=
    let e := Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)
    let M := spMatrix X.1
    let A := (M.submatrix e.symm e.symm).toBlocks₁₁
    let B := (M.submatrix e.symm e.symm).toBlocks₂₂
    have hcomm : Commute M (signatureMatrix p q) :=
      (mem_compactSubalgebra_iff_commute p q X.1).mp X.2
    have hMsum : M = Matrix.symplecticSum A B := by
      obtain ⟨A₀, B₀, hAB₀⟩ := exists_symplecticSum_of_commute_signatureMatrix hcomm
      have hblocks : M.submatrix e.symm e.symm = fromBlocks A₀ 0 0 B₀ := by
        rw [hAB₀, submatrix_symplecticSum_symm]
      have hA : A = A₀ := by dsimp [A]; rw [hblocks, Matrix.toBlocks_fromBlocks₁₁]
      have hB : B = B₀ := by dsimp [B]; rw [hblocks, Matrix.toBlocks_fromBlocks₂₂]
      rw [hA, hB]; exact hAB₀
    have hsp : A ∈ sp (Fin p) ℂ ∧ B ∈ sp (Fin q) ℂ := by
      have hXsp : M ∈ sp (Fin p ⊕ Fin q) ℂ := X.1.2
      rw [hMsum] at hXsp
      exact symplecticSum_mem_sp_iff.mp hXsp
    (⟨A, hsp.1⟩, ⟨B, hsp.2⟩)
  invFun AB :=
    let MA : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := AB.1.val
    let MB : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ := AB.2.val
    let M := Matrix.symplecticSum MA MB
    have hsp : M ∈ sp (Fin p ⊕ Fin q) ℂ :=
      symplecticSum_mem_sp_iff.mpr ⟨AB.1.2, AB.2.2⟩
    have hcomm : Commute M (signatureMatrix p q) :=
      symplecticSum_commute_signatureMatrix p q MA MB
    ⟨⟨M, hsp⟩, (mem_compactSubalgebra_iff_commute p q ⟨M, hsp⟩).mpr hcomm⟩
  map_add' X Y := by ext i j <;> rfl
  map_smul' c X := by ext i j <;> rfl
  map_lie' {X Y} := by
    let e := Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)
    let MX := spMatrix X.1
    let MY := spMatrix Y.1
    obtain ⟨AX, BX, hMX⟩ := exists_symplecticSum_of_commute_signatureMatrix
      ((mem_compactSubalgebra_iff_commute p q X.1).mp X.2)
    obtain ⟨AY, BY, hMY⟩ := exists_symplecticSum_of_commute_signatureMatrix
      ((mem_compactSubalgebra_iff_commute p q Y.1).mp Y.2)
    have hMX' : MX = Matrix.symplecticSum AX BX := hMX
    have hMY' : MY = Matrix.symplecticSum AY BY := hMY
    have hMXY : MX * MY - MY * MX =
        Matrix.symplecticSum (AX * AY - AY * AX) (BX * BY - BY * BX) := by
      rw [hMX', hMY', ← Matrix.symplecticSum_mul, ← Matrix.symplecticSum_mul, symplecticSum_sub]
    have hbx : MX.submatrix e.symm e.symm = fromBlocks AX 0 0 BX := by
      rw [hMX', submatrix_symplecticSum_symm]
    have hby : MY.submatrix e.symm e.symm = fromBlocks AY 0 0 BY := by
      rw [hMY', submatrix_symplecticSum_symm]
    have hbxy : (MX * MY - MY * MX).submatrix e.symm e.symm =
        fromBlocks (AX * AY - AY * AX) 0 0 (BX * BY - BY * BX) := by
      rw [hMXY, submatrix_symplecticSum_symm]
    have hbr : spMatrix ⁅X, Y⁆.1 = MX * MY - MY * MX := rfl
    ext a b
    · change ((spMatrix ⁅X, Y⁆.1).submatrix e.symm e.symm).toBlocks₁₁ a b =
        ((MX.submatrix e.symm e.symm).toBlocks₁₁ * (MY.submatrix e.symm e.symm).toBlocks₁₁ -
          (MY.submatrix e.symm e.symm).toBlocks₁₁ *
            (MX.submatrix e.symm e.symm).toBlocks₁₁) a b
      rw [hbr, hbxy, hbx, hby]; simp
    · change ((spMatrix ⁅X, Y⁆.1).submatrix e.symm e.symm).toBlocks₂₂ a b =
        ((MX.submatrix e.symm e.symm).toBlocks₂₂ * (MY.submatrix e.symm e.symm).toBlocks₂₂ -
          (MY.submatrix e.symm e.symm).toBlocks₂₂ *
            (MX.submatrix e.symm e.symm).toBlocks₂₂) a b
      rw [hbr, hbxy, hbx, hby]; simp
  left_inv X := by
    let e := Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)
    let M := spMatrix X.1
    obtain ⟨A, B, hM⟩ := exists_symplecticSum_of_commute_signatureMatrix
      ((mem_compactSubalgebra_iff_commute p q X.1).mp X.2)
    have hM' : M = Matrix.symplecticSum A B := hM
    have hblocks : M.submatrix e.symm e.symm = fromBlocks A 0 0 B := by
      rw [hM', submatrix_symplecticSum_symm]
    apply Subtype.ext; apply Subtype.ext
    change Matrix.symplecticSum ((M.submatrix e.symm e.symm).toBlocks₁₁)
      ((M.submatrix e.symm e.symm).toBlocks₂₂) = M
    rw [hblocks, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂, ← hM']
  right_inv AB := by
    let MA : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := AB.1.val
    let MB : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ := AB.2.val
    have hblocks :
        (Matrix.symplecticSum MA MB).submatrix
          (Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)).symm
          (Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)).symm =
          fromBlocks MA 0 0 MB :=
      submatrix_symplecticSum_symm MA MB
    ext a b
    · change ((Matrix.symplecticSum MA MB).submatrix
          (Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)).symm
          (Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)).symm).toBlocks₁₁ a b = MA a b
      rw [hblocks]; simp
    · change ((Matrix.symplecticSum MA MB).submatrix
          (Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)).symm
          (Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)).symm).toBlocks₂₂ a b = MB a b
      rw [hblocks]; simp

/-- The center of `compactSubalgebra p q` is trivial. -/
theorem center_compactSubalgebra_eq_bot (p q : ℕ) :
    LieAlgebra.center ℂ (compactSubalgebra p q) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro X hX
  let e := compactSubalgebraEquivProd p q
  have h1 : (e X).1 ∈ LieAlgebra.center ℂ (sp (Fin p) ℂ) := by
    intro A
    have hx := congrArg (fun z ↦ (e z).1) (hX (e.symm (A, 0)))
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero] at hx
    exact hx
  have h2 : (e X).2 ∈ LieAlgebra.center ℂ (sp (Fin q) ℂ) := by
    intro B
    have hx := congrArg (fun z ↦ (e z).2) (hX (e.symm (0, B)))
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero] at hx
    exact hx
  rw [LieAlgebra.center_eq_bot ℂ (sp (Fin p) ℂ), LieSubmodule.mem_bot] at h1
  rw [LieAlgebra.center_eq_bot ℂ (sp (Fin q) ℂ), LieSubmodule.mem_bot] at h2
  apply e.injective
  rw [map_zero]
  exact Prod.ext h1 h2

/-- On the real form `indefiniteSp p q`, the Cartan involution `θ(X) = Σ X Σ` acts as
negative conjugate transpose `-Xᴴ`. -/
theorem cartanInvolution_eq_neg_conjTranspose_of_mem_indefiniteSp (p q : ℕ)
    {X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ} (hX : X ∈ indefiniteSp p q) :
    ((cartanInvolution p q X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
      Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
        ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) =
      -((X : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
        ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ)ᴴ) := by
  rw [coe_cartanInvolution]
  have hX' : signatureMatrix p q * spMatrix X = -((spMatrix X)ᴴ * signatureMatrix p q) :=
    eq_neg_of_add_eq_zero_right ((mem_indefiniteSp_iff p q X).mp hX)
  calc
    signatureMatrix p q * spMatrix X * signatureMatrix p q
      = -((spMatrix X)ᴴ * signatureMatrix p q) * signatureMatrix p q := by rw [hX']
    _ = -((spMatrix X)ᴴ * (signatureMatrix p q * signatureMatrix p q)) := by
        rw [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(spMatrix X)ᴴ := by rw [signatureMatrix_mul_self, Matrix.mul_one]

/-- Positive definiteness of `-κ(X, θ X)` on `indefiniteSp p q`: for every `X ∈ indefiniteSp p q`,
`κ(X, θ X)` has zero imaginary part. -/
theorem killingForm_cartanInvolution_self_im_eq_zero {p q : ℕ}
    {X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ} (hX : X ∈ indefiniteSp p q) :
    (killingForm ℂ (LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) X
      (cartanInvolution p q X)).im = 0 := by
  rw [LieAlgebra.Symplectic.killingForm_apply,
    cartanInvolution_eq_neg_conjTranspose_of_mem_indefiniteSp p q hX, Matrix.mul_neg,
    Matrix.trace_neg, mul_neg, Complex.neg_im, neg_eq_zero]
  have htr : (spMatrix X * (spMatrix X)ᴴ).trace =
      ((∑ i, ∑ j, Complex.normSq (spMatrix X i j) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]
  have hre : ((2 * (Fintype.card (Fin p ⊕ Fin q) : ℂ) + 2) : ℂ) *
      (spMatrix X * (spMatrix X)ᴴ).trace =
      (((2 * (Fintype.card (Fin p ⊕ Fin q) : ℝ) + 2) *
        ∑ i, ∑ j, Complex.normSq (spMatrix X i j) : ℝ) : ℂ) := by
    rw [htr]; push_cast; ring
  change (((2 * (Fintype.card (Fin p ⊕ Fin q) : ℂ) + 2) *
      (spMatrix X * (spMatrix X)ᴴ).trace).im = 0)
  rw [hre, Complex.ofReal_im]

/-- On `indefiniteSp p q`, `κ(X, θ X)` has real part `-((2(p + q) + 2) ∑ |X_{ij}|²)`. -/
theorem killingForm_cartanInvolution_self_re {p q : ℕ}
    {X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ} (hX : X ∈ indefiniteSp p q) :
    (killingForm ℂ (LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) X
      (cartanInvolution p q X)).re =
      -((2 * ((p + q : ℕ) : ℝ) + 2) *
        ∑ i, ∑ j, Complex.normSq
          ((X : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
            ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) i j)) := by
  rw [LieAlgebra.Symplectic.killingForm_apply,
    cartanInvolution_eq_neg_conjTranspose_of_mem_indefiniteSp p q hX, Matrix.mul_neg,
    Matrix.trace_neg, mul_neg, Complex.neg_re]
  have htr : (spMatrix X * (spMatrix X)ᴴ).trace =
      ((∑ i, ∑ j, Complex.normSq (spMatrix X i j) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]
  have hcard : (Fintype.card (Fin p ⊕ Fin q) : ℂ) = ((p + q : ℕ) : ℂ) := by
    simp [Fintype.card_sum]
  change -((2 * (Fintype.card (Fin p ⊕ Fin q) : ℂ) + 2) *
      (spMatrix X * (spMatrix X)ᴴ).trace).re = _
  rw [htr, hcard]
  have hcast : (2 * ((p + q : ℕ) : ℂ) + 2) *
      ((∑ i, ∑ j, Complex.normSq (spMatrix X i j) : ℝ) : ℂ) =
      (((2 * ((p + q : ℕ) : ℝ) + 2) *
        ∑ i, ∑ j, Complex.normSq (spMatrix X i j) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- For every nonzero `X ∈ indefiniteSp p q`, `(κ(X, θ X)).re < 0`. -/
theorem killingForm_cartanInvolution_self_neg {p q : ℕ}
    {X : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ} (hX : X ∈ indefiniteSp p q)
    (hX0 : X ≠ 0) :
    (killingForm ℂ (LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) X
      (cartanInvolution p q X)).re < 0 := by
  rw [killingForm_cartanInvolution_self_re hX, neg_lt_zero]
  obtain ⟨i, j, hij⟩ : ∃ i j, spMatrix X i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hX0 (Subtype.ext (Matrix.ext h))
  have hsum : 0 < ∑ a, ∑ b, Complex.normSq (spMatrix X a b) :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
        ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hij⟩⟩
  positivity

/-- Real-form complexification decomposition: every `Z ∈ sp (Fin p ⊕ Fin q) ℂ` decomposes uniquely
as `X + I • Y` with `X, Y ∈ indefiniteSp p q`. -/
theorem eq_add_I_smul_of_sp (p q : ℕ) (Z : LieAlgebra.Symplectic.sp (Fin p ⊕ Fin q) ℂ) :
    ∃! pXY : indefiniteSp p q × indefiniteSp p q,
      Z = (pXY.1 : sp (Fin p ⊕ Fin q) ℂ) +
        Complex.I • (pXY.2 : sp (Fin p ⊕ Fin q) ℂ) := by
  let Z' : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) _ ℂ :=
    -(signatureMatrix p q * (spMatrix Z)ᴴ * signatureMatrix p q)
  have hZ' : Z' ∈ sp (Fin p ⊕ Fin q) ℂ :=
    (sp _ ℂ).neg_mem (sig_conj_mem_sp p q (LieAlgebra.Symplectic.conjTranspose_mem_sp Z.2))
  let W : sp (Fin p ⊕ Fin q) ℂ := ⟨Z', hZ'⟩
  let X : sp (Fin p ⊕ Fin q) ℂ := ((1 / 2 : ℂ)) • (Z + W)
  let Y : sp (Fin p ⊕ Fin q) ℂ := ((-Complex.I / 2 : ℂ)) • (Z - W)
  have hW_conj : (spMatrix W)ᴴ = -(signatureMatrix p q * spMatrix Z * signatureMatrix p q) := by
    change Z'ᴴ = _
    dsimp [Z']
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      signatureMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hXmem : X ∈ indefiniteSp p q := by
    rw [mem_indefiniteSp_iff]
    have hXcoe : spMatrix X = (1 / 2 : ℂ) • (spMatrix Z + Z') := rfl
    change (spMatrix X)ᴴ * signatureMatrix p q + signatureMatrix p q * spMatrix X = 0
    rw [hXcoe, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp,
      show Z'ᴴ = -(signatureMatrix p q * spMatrix Z * signatureMatrix p q) from hW_conj,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    have hinner : ((spMatrix Z)ᴴ + -(signatureMatrix p q * spMatrix Z * signatureMatrix p q)) *
        signatureMatrix p q + signatureMatrix p q * (spMatrix Z + Z') = 0 := by
      dsimp [Z']
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.mul_one]
      rw [← Matrix.mul_assoc (signatureMatrix p q) (signatureMatrix p q) _,
        signatureMatrix_mul_self, Matrix.one_mul]
      abel
    rw [hinner, smul_zero]
  have hYmem : Y ∈ indefiniteSp p q := by
    rw [mem_indefiniteSp_iff]
    have hYcoe : spMatrix Y = (-Complex.I / 2 : ℂ) • (spMatrix Z - Z') := rfl
    change (spMatrix Y)ᴴ * signatureMatrix p q + signatureMatrix p q * spMatrix Y = 0
    rw [hYcoe, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      show star (-Complex.I / 2 : ℂ) = (Complex.I / 2 : ℂ) by
        rw [Complex.star_def, map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat],
      show Z'ᴴ = -(signatureMatrix p q * spMatrix Z * signatureMatrix p q) from hW_conj,
      Matrix.smul_mul, Matrix.mul_smul, show (-Complex.I / 2 : ℂ) = -(Complex.I / 2) by ring,
      neg_smul, ← sub_eq_add_neg, ← smul_sub]
    have hinner : ((spMatrix Z)ᴴ - -(signatureMatrix p q * spMatrix Z * signatureMatrix p q)) *
        signatureMatrix p q - signatureMatrix p q * (spMatrix Z - Z') = 0 := by
      dsimp [Z']
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc, signatureMatrix_mul_self, Matrix.mul_one]
      rw [← Matrix.mul_assoc (signatureMatrix p q) (signatureMatrix p q) _,
        signatureMatrix_mul_self, Matrix.one_mul]
      abel
    rw [hinner, smul_zero]
  refine ⟨(⟨X, hXmem⟩, ⟨Y, hYmem⟩), ?_, ?_⟩
  · apply Subtype.ext
    change spMatrix Z = (1 / 2 : ℂ) • (spMatrix Z + Z') +
      Complex.I • ((-Complex.I / 2 : ℂ) • (spMatrix Z - Z'))
    rw [smul_smul, show Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) by
      calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_mul_I]; ring]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨⟨X₁, hX₁⟩, ⟨Y₁, hY₁⟩⟩ hZ
    have hsig_eq {M : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) _ ℂ}
        (hM : Mᴴ * signatureMatrix p q + signatureMatrix p q * M = 0) :
        -(signatureMatrix p q * Mᴴ * signatureMatrix p q) = M := by
      have hM' : Mᴴ * signatureMatrix p q = -(signatureMatrix p q * M) :=
        eq_neg_of_add_eq_zero_left hM
      calc -(signatureMatrix p q * Mᴴ * signatureMatrix p q)
          = -(signatureMatrix p q * (Mᴴ * signatureMatrix p q)) := by rw [Matrix.mul_assoc]
        _ = -(signatureMatrix p q * -(signatureMatrix p q * M)) := by rw [hM']
        _ = (signatureMatrix p q * signatureMatrix p q) * M := by
            rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
        _ = M := by rw [signatureMatrix_mul_self, Matrix.one_mul]
    have hZmat : spMatrix Z = spMatrix X₁ + Complex.I • spMatrix Y₁ := congrArg Subtype.val hZ
    have hY₁' : signatureMatrix p q * (spMatrix Y₁)ᴴ * signatureMatrix p q = -spMatrix Y₁ := by
      calc signatureMatrix p q * (spMatrix Y₁)ᴴ * signatureMatrix p q
          = -(-(signatureMatrix p q * (spMatrix Y₁)ᴴ * signatureMatrix p q)) :=
            (neg_neg _).symm
        _ = -spMatrix Y₁ := congrArg Neg.neg (hsig_eq hY₁)
    have hZ'eq : Z' = spMatrix X₁ - Complex.I • spMatrix Y₁ := by
      dsimp [Z']
      rw [hZmat, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_I, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        neg_add, hsig_eq hX₁, hY₁', smul_neg, neg_smul, neg_neg, ← sub_eq_add_neg]
    have hXeq : X = X₁ := by
      apply Subtype.ext
      change (1 / 2 : ℂ) • (spMatrix Z + Z') = spMatrix X₁
      rw [hZmat, hZ'eq]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hYeq : Y = Y₁ := by
      apply Subtype.ext
      change (-Complex.I / 2 : ℂ) • (spMatrix Z - Z') = spMatrix Y₁
      rw [hZmat, hZ'eq]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      calc (-Complex.I / 2) * (spMatrix X₁ a b + Complex.I * spMatrix Y₁ a b -
              (spMatrix X₁ a b - Complex.I * spMatrix Y₁ a b))
          = -(Complex.I * Complex.I) * spMatrix Y₁ a b := by ring
        _ = spMatrix Y₁ a b := by rw [Complex.I_mul_I]; ring
    apply Prod.ext <;> apply Subtype.ext <;> [exact hXeq.symm; exact hYeq.symm]

end PaperLib.LieAlgebra.IndefiniteSymplectic
