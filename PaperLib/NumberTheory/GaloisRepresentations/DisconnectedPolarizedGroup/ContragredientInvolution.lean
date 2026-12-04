module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.DualNumber
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Clozel–Harris–Taylor Contragredient Outer Involution and Infinitesimal Tangent Theory

Algebraic and Lie-theoretic foundations of the Clozel–Harris–Taylor outer involution
$\theta_{n, R}(g, \mu) = (\mu (g^{\top})^{-1}, \mu)$ on the connected group
$\mathcal{G}_n^0(R) = \mathrm{GL}_n(R) \times R^\times$ over an arbitrary commutative ring $R$
(Clozel, Harris, and Taylor 2008, Sections 1.1 and 2.2, and Barnet-Lamb, Gee, Geraghty, and Taylor
2014, Section 2.1). We construct `scalarUnitEmb`, `diagonalUnitEmb`, `permUnitEmb`,
`contragredientAut`, and `chtOuterAut`, prove the rank-$2$ symplectic conjugation law
$\det(g)\,(g^{\top})^{-1} = J_2 g J_2^{-1}$, identify fixed points with the orthogonal similitude
group $\mathrm{GO}_n(R)$ (`IsSimilitudeOrthogonalPair`, `similitudeOrthogonalSubgroup`), establish
ring functoriality `mapConnectedPair`, build integral, rational, and $2$-adic similitudes in ranks
$1, 2, 3$, formalize the Lie differential `chtLieInvolution` with dual-number Zariski tangent
equivariance and $\pm 1$-eigenspace projectors, and prove sharpness counterexamples and a joint
non-vacuity witness under standard Lean axioms.

## Main declarations

- `scalarUnitEmb`, `diagonalUnitEmb`, `permUnitEmb`, `contragredientAut`, `chtOuterAut`
- `symplecticSL2`, `symplecticJ2`, `det_eq_sim_iff_chtOuterAut_SL2`
- `IsSimilitudeOrthogonalPair`, `similitudeOrthogonalSubgroup`, `mapConnectedPair`
- `chtLieInvolution`, `chtLieLinearEquiv`, `chtLieEquiv`, `dualNumberTangentPair`,
  `IsSimilitudeLiePair`, `chtLiePlusProj`, `chtLieMinusProj`, `skewSymmPart`, `symmPart`
- `naiveInvPair`, `not_forall_mul_naiveInv`, `untwistedContragredientPair`,
  `exists_contragredientInvolution_witness`
-/

@[expose] public section

open Matrix (GeneralLinearGroup SpecialLinearGroup)
open scoped Padic

namespace GaloisRepresentations.DisconnectedPolarizedGroup.ContragredientInvolution

/-! ### 1. Central Scalar Embedding, Diagonal/Permutation Units, and Contragredient Automorphism -/

/-- Central scalar unit embedding $R^\times \to \mathrm{GL}_n(R)$ sending $\mu \mapsto \mu I_n$. -/
def scalarUnitEmb (n : ℕ) (R : Type*) [CommRing R] : Rˣ →* GeneralLinearGroup (Fin n) R :=
  Units.map (Matrix.scalar (Fin n)).toMonoidHom
/-- Definitional equality unfolding `scalarUnitEmb`. -/
theorem scalarUnitEmb_def (n : ℕ) (R : Type*) [CommRing R] :
    scalarUnitEmb n R = Units.map (Matrix.scalar (Fin n)).toMonoidHom := rfl
/-- Compatibility between `scalarUnitEmb` and `Matrix.GeneralLinearGroup.scalar`. -/
theorem scalarUnitEmb_eq_generalLinearGroup_scalar (n : ℕ) (R : Type*) [CommRing R] :
    scalarUnitEmb n R = GeneralLinearGroup.scalar (Fin n) := rfl
@[scoped simp] theorem val_scalarUnitEmb (n : ℕ) (R : Type*) [CommRing R] (μ : Rˣ) :
    (scalarUnitEmb n R μ).1 = Matrix.scalar (Fin n) (μ : R) := rfl
@[scoped simp] theorem val_inv_scalarUnitEmb (n : ℕ) (R : Type*) [CommRing R] (μ : Rˣ) :
    ((scalarUnitEmb n R μ)⁻¹).1 = Matrix.scalar (Fin n) ((μ⁻¹ : Rˣ) : R) := rfl
/-- Matrix entry formula for `scalarUnitEmb n R μ`. -/
theorem scalarUnitEmb_entry (n : ℕ) (R : Type*) [CommRing R] (μ : Rˣ) (i j : Fin n) :
    (scalarUnitEmb n R μ).1 i j = if i = j then (μ : R) else 0 := by
  rw [val_scalarUnitEmb, Matrix.scalar_apply, Matrix.diagonal_apply]
/-- Centrality of `scalarUnitEmb`: scalar matrices commute with all of $\mathrm{GL}_n(R)$. -/
theorem scalarUnitEmb_comm (n : ℕ) (R : Type*) [CommRing R] (μ : Rˣ)
    (g : GeneralLinearGroup (Fin n) R) :
    scalarUnitEmb n R μ * g = g * scalarUnitEmb n R μ := GeneralLinearGroup.scalar_commute μ g
/-- Bundled `Commute` predicate for `scalarUnitEmb`. -/
theorem commute_scalarUnitEmb (n : ℕ) (R : Type*) [CommRing R] (μ : Rˣ)
    (g : GeneralLinearGroup (Fin n) R) : Commute (scalarUnitEmb n R μ) g :=
  scalarUnitEmb_comm n R μ g
/-- Every central scalar unit lies in the center of $\mathrm{GL}_n(R)$. -/
theorem scalarUnitEmb_mem_center (n : ℕ) (R : Type*) [CommRing R] (μ : Rˣ) :
    scalarUnitEmb n R μ ∈ Subgroup.center (GeneralLinearGroup (Fin n) R) :=
  Subgroup.mem_center_iff.mpr fun g ↦ (scalarUnitEmb_comm n R μ g).symm
/-- The image of `scalarUnitEmb n R` equals the full center of $\mathrm{GL}_n(R)$. -/
theorem range_scalarUnitEmb_eq_center (n : ℕ) (R : Type*) [CommRing R] :
    (scalarUnitEmb n R).range = Subgroup.center (GeneralLinearGroup (Fin n) R) :=
  (GeneralLinearGroup.center_eq_range_scalar (R := R) (n := Fin n)).symm
/-- When $0 < n$, `scalarUnitEmb n R` is injective. -/
theorem scalarUnitEmb_injective {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    Function.Injective (scalarUnitEmb n R) := by
  intro μ₁ μ₂ hEq
  ext
  have h0 : (scalarUnitEmb n R μ₁).1 ⟨0, hn⟩ ⟨0, hn⟩ = (scalarUnitEmb n R μ₂).1 ⟨0, hn⟩ ⟨0, hn⟩ :=
    by rw [hEq]
  simpa only [scalarUnitEmb_entry, ↓reduceIte] using h0
/-- Injectivity equivalence for `scalarUnitEmb` when $0 < n$. -/
theorem scalarUnitEmb_inj {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R] {μ₁ μ₂ : Rˣ} :
    scalarUnitEmb n R μ₁ = scalarUnitEmb n R μ₂ ↔ μ₁ = μ₂ := (scalarUnitEmb_injective hn R).eq_iff
/-- In rank $n = 0$, `scalarUnitEmb 0 R` collapses every unit to $1$. -/
@[scoped simp] theorem scalarUnitEmb_zero_eq_one (R : Type*) [CommRing R] (μ : Rˣ) :
    scalarUnitEmb 0 R μ = 1 := Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)
/-- Determinant of a central scalar matrix in $\mathrm{GL}_n(R)$: $\det(\mu I_n) = \mu^n$. -/
@[scoped simp] theorem det_scalarUnitEmb (n : ℕ) (R : Type*) [CommRing R] (μ : Rˣ) :
    (scalarUnitEmb n R μ).det = μ ^ n := by
  rw [scalarUnitEmb_eq_generalLinearGroup_scalar, GeneralLinearGroup.det_scalar, Fintype.card_fin]
/-- Underlying ring determinant of `scalarUnitEmb n R μ`. -/
theorem det_val_scalarUnitEmb (n : ℕ) (R : Type*) [CommRing R] (μ : Rˣ) :
    (scalarUnitEmb n R μ).1.det = (μ : R) ^ n := by
  simpa only [GeneralLinearGroup.val_det_apply, Units.val_pow_eq_pow_val] using
    congr_arg Units.val (det_scalarUnitEmb n R μ)
/-- Concrete integral rank-$2$ central scalar producer $-I_2 \in \mathrm{GL}_2(\mathbb{Z})$. -/
def negOneScalarGL2Int : GeneralLinearGroup (Fin 2) ℤ := scalarUnitEmb 2 ℤ (-1)
/-- Concrete rational rank-$3$ central scalar producer $2 I_3 \in \mathrm{GL}_3(\mathbb{Q})$. -/
def twoScalarGL3Rat : GeneralLinearGroup (Fin 3) ℚ :=
  scalarUnitEmb 3 ℚ (Units.mk0 (2 : ℚ) (by norm_num))
/-- Diagonal unit embedding $((Fin\ n) \to R^\times) \to \mathrm{GL}_n(R)$. -/
def diagonalUnitEmb (n : ℕ) (R : Type*) [CommRing R] :
    (Fin n → Rˣ) →* GeneralLinearGroup (Fin n) R where
  toFun d :=
    { val := Matrix.diagonal fun i ↦ (d i : R)
      inv := Matrix.diagonal fun i ↦ (((d i)⁻¹ : Rˣ) : R)
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one (n := Fin n) (α := R) with i
        exact Units.mul_inv (d i)
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one (n := Fin n) (α := R) with i
        exact Units.inv_mul (d i) }
  map_one' := Units.ext Matrix.diagonal_one
  map_mul' _ _ := Units.ext ((Matrix.diagonal_mul_diagonal _ _).symm)
@[scoped simp] theorem val_diagonalUnitEmb (n : ℕ) (R : Type*) [CommRing R] (d : Fin n → Rˣ) :
    (diagonalUnitEmb n R d).1 = Matrix.diagonal fun i ↦ (d i : R) := rfl
@[scoped simp] theorem val_inv_diagonalUnitEmb (n : ℕ) (R : Type*) [CommRing R] (d : Fin n → Rˣ) :
    ((diagonalUnitEmb n R d)⁻¹).1 = Matrix.diagonal fun i ↦ (((d i)⁻¹ : Rˣ) : R) := rfl
/-- Constant diagonal unit tuples recover `scalarUnitEmb`. -/
theorem diagonalUnitEmb_const (n : ℕ) (R : Type*) [CommRing R] (μ : Rˣ) :
    diagonalUnitEmb n R (fun _ ↦ μ) = scalarUnitEmb n R μ := Units.ext rfl
/-- Concrete integral rank-$2$ diagonal producer in $\mathrm{GL}_2(\mathbb{Z})$. -/
def altSignDiagGL2Int : GeneralLinearGroup (Fin 2) ℤ :=
  diagonalUnitEmb 2 ℤ (fun i ↦ if i = 0 then 1 else -1)
/-- Concrete rational rank-$2$ diagonal producer in $\mathrm{GL}_2(\mathbb{Q})$. -/
def twoThreeDiagGL2Rat : GeneralLinearGroup (Fin 2) ℚ :=
  diagonalUnitEmb 2 ℚ
    (fun i ↦ if i = 0 then Units.mk0 (2 : ℚ) (by norm_num) else Units.mk0 (3 : ℚ) (by norm_num))
/-- Permutation matrix embedding $\mathfrak{S}_n \to \mathrm{GL}_n(R)$. -/
def permUnitEmb (n : ℕ) (R : Type*) [CommRing R] :
    Equiv.Perm (Fin n) →* GeneralLinearGroup (Fin n) R where
  toFun σ :=
    { val := (σ⁻¹).permMatrix R
      inv := σ.permMatrix R
      val_inv := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
      inv_val := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one] }
  map_one' := Units.ext (by simp)
  map_mul' σ τ := by
    apply Units.ext
    change ((σ * τ)⁻¹).permMatrix R = (σ⁻¹).permMatrix R * (τ⁻¹).permMatrix R
    rw [mul_inv_rev, Matrix.permMatrix_mul]
@[scoped simp] theorem val_permUnitEmb (n : ℕ) (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin n)) :
    (permUnitEmb n R σ).1 = (σ⁻¹).permMatrix R := rfl
@[scoped simp]
theorem val_inv_permUnitEmb (n : ℕ) (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin n)) :
    ((permUnitEmb n R σ)⁻¹).1 = σ.permMatrix R := rfl
/-- Every permutation unit matrix is orthogonal: $P_\sigma P_\sigma^{\top} = I_n$. -/
theorem permUnitEmb_mul_transpose (n : ℕ) (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin n)) :
    (permUnitEmb n R σ).1 * (permUnitEmb n R σ).1.transpose = 1 := by
  rw [val_permUnitEmb, Matrix.transpose_permMatrix, inv_inv, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]
/-- Concrete rank-$2$ swap permutation producer in $\mathrm{GL}_2(\mathbb{Z})$. -/
def swapPermGL2Int : GeneralLinearGroup (Fin 2) ℤ := permUnitEmb 2 ℤ (Equiv.swap 0 1)
/-- Concrete rank-$3$ transposition permutation producer in $\mathrm{GL}_3(\mathbb{Z})$. -/
def swapPermGL3Int : GeneralLinearGroup (Fin 3) ℤ := permUnitEmb 3 ℤ (Equiv.swap 0 2)
/-- The contragredient group automorphism $g \mapsto (g^{\top})^{-1}$ on $\mathrm{GL}_n(R)$. -/
def contragredientAut (n : ℕ) (R : Type*) [CommRing R] :
    GeneralLinearGroup (Fin n) R ≃* GeneralLinearGroup (Fin n) R where
  toFun g :=
    { val := (g⁻¹).1.transpose
      inv := g.1.transpose
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  invFun g :=
    { val := (g⁻¹).1.transpose
      inv := g.1.transpose
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  left_inv _ := Units.ext rfl
  right_inv _ := Units.ext rfl
  map_mul' g h := by
    apply Units.ext
    change (((g * h)⁻¹).1).transpose = (g⁻¹).1.transpose * (h⁻¹).1.transpose
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
@[scoped simp] theorem val_contragredientAut (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) : (contragredientAut n R g).1 = (g⁻¹).1.transpose := rfl
@[scoped simp] theorem val_inv_contragredientAut (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) : ((contragredientAut n R g)⁻¹).1 = g.1.transpose := rfl
/-- Matrix entry formula for `contragredientAut`. -/
theorem contragredientAut_entry (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    (contragredientAut n R g).1 i j = (g⁻¹).1 j i := rfl
/-- Expression of `contragredientAut` in terms of nonsingular matrix inversion `(g.1ᵀ)⁻¹`. -/
theorem val_contragredientAut_eq_nonsing_inv_transpose (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) : (contragredientAut n R g).1 = (g.1.transpose)⁻¹ := by
  rw [val_contragredientAut, GeneralLinearGroup.coe_inv, Matrix.transpose_nonsing_inv]
/-- Involutivity of `contragredientAut` on $\mathrm{GL}_n(R)$. -/
@[scoped simp] theorem contragredientAut_apply_apply (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) : contragredientAut n R (contragredientAut n R g) = g :=
  Units.ext rfl
/-- Symmetry of `contragredientAut`: it equals its own inverse equivalence. -/
@[scoped simp] theorem contragredientAut_symm_eq (n : ℕ) (R : Type*) [CommRing R] :
    (contragredientAut n R).symm = contragredientAut n R := rfl
/-- Order-$2$ identity `contragredientAut * contragredientAut = 1` in `MulAut`. -/
theorem contragredientAut_mul_self (n : ℕ) (R : Type*) [CommRing R] :
    contragredientAut n R * contragredientAut n R = 1 :=
  MulEquiv.ext (contragredientAut_apply_apply n R)
/-- Determinant under `contragredientAut`: $\det((g^{\top})^{-1}) = (\det g)^{-1}$. -/
@[scoped simp] theorem det_contragredientAut (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) : (contragredientAut n R g).det = g.det⁻¹ := by
  ext
  rw [GeneralLinearGroup.val_det_apply, val_contragredientAut, Matrix.det_transpose,
    ← GeneralLinearGroup.val_det_apply, map_inv]
/-- Action of `contragredientAut` on central scalars: $(\mu I_n)^{-\top} = \mu^{-1} I_n$. -/
@[scoped simp] theorem contragredientAut_scalarUnitEmb (n : ℕ) (R : Type*) [CommRing R] (μ : Rˣ) :
    contragredientAut n R (scalarUnitEmb n R μ) = scalarUnitEmb n R μ⁻¹ := by
  apply Units.ext
  rw [val_contragredientAut, val_inv_scalarUnitEmb, val_scalarUnitEmb, Matrix.scalar_apply,
    Matrix.diagonal_transpose]
/-- Action of `contragredientAut` on diagonal matrices. -/
@[scoped simp] theorem contragredientAut_diagonalUnitEmb (n : ℕ) (R : Type*) [CommRing R]
    (d : Fin n → Rˣ) : contragredientAut n R (diagonalUnitEmb n R d) = diagonalUnitEmb n R d⁻¹ := by
  apply Units.ext
  rw [val_contragredientAut, val_inv_diagonalUnitEmb, val_diagonalUnitEmb,
    Matrix.diagonal_transpose]
  rfl
/-- Orthogonal fixed-point characterization: $(g^{\top})^{-1} = g \iff g g^{\top} = I_n$. -/
theorem contragredientAut_eq_self_iff (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) : contragredientAut n R g = g ↔ g.1 * g.1.transpose = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hT : (g⁻¹).1 = g.1.transpose := by
      rw [← congr_arg Units.val h, val_contragredientAut, Matrix.transpose_transpose]
    rw [← hT, Units.mul_inv]
  · have hInv : (g⁻¹).1 = g.1.transpose := by
      calc
        (g⁻¹).1 = (g⁻¹).1 * (g.1 * g.1.transpose) := by rw [h, mul_one]
        _ = ((g⁻¹).1 * g.1) * g.1.transpose := by rw [Matrix.mul_assoc]
        _ = g.1.transpose := by rw [Units.inv_mul, one_mul]
    apply Units.ext
    rw [val_contragredientAut, hInv, Matrix.transpose_transpose]
/-- Membership in `Matrix.orthogonalGroup` characterizes fixed points of `contragredientAut`. -/
theorem contragredientAut_eq_self_iff_mem_orthogonalGroup (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) :
    contragredientAut n R g = g ↔ g.1 ∈ Matrix.orthogonalGroup (Fin n) R := by
  rw [contragredientAut_eq_self_iff, Matrix.mem_orthogonalGroup_iff]
/-- Permutation matrices are fixed by `contragredientAut`. -/
@[scoped simp] theorem contragredientAut_permUnitEmb (n : ℕ) (R : Type*) [CommRing R]
    (σ : Equiv.Perm (Fin n)) : contragredientAut n R (permUnitEmb n R σ) = permUnitEmb n R σ :=
  (contragredientAut_eq_self_iff n R (permUnitEmb n R σ)).mpr (permUnitEmb_mul_transpose n R σ)

/-! ### 2. The Clozel–Harris–Taylor Connected-Component Outer Involution $\theta_{n, R}$ -/

/-- The Clozel–Harris–Taylor connected-component outer involution
$\theta_{n, R}(g, \mu) = (\mu (g^{\top})^{-1}, \mu)$ on $\mathrm{GL}_n(R) \times R^\times$. -/
def chtOuterAut (n : ℕ) (R : Type*) [CommRing R] :
    (GeneralLinearGroup (Fin n) R × Rˣ) ≃* (GeneralLinearGroup (Fin n) R × Rˣ) where
  toFun x := (scalarUnitEmb n R x.2 * contragredientAut n R x.1, x.2)
  invFun x := (scalarUnitEmb n R x.2 * contragredientAut n R x.1, x.2)
  left_inv x := by
    refine Prod.ext ?_ rfl
    dsimp only
    rw [map_mul, contragredientAut_scalarUnitEmb, contragredientAut_apply_apply, ← mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, one_mul]
  right_inv x := by
    refine Prod.ext ?_ rfl
    dsimp only
    rw [map_mul, contragredientAut_scalarUnitEmb, contragredientAut_apply_apply, ← mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, one_mul]
  map_mul' x y := by
    refine Prod.ext ?_ rfl
    change scalarUnitEmb n R (x.2 * y.2) * contragredientAut n R (x.1 * y.1) =
      (scalarUnitEmb n R x.2 * contragredientAut n R x.1) *
        (scalarUnitEmb n R y.2 * contragredientAut n R y.1)
    rw [map_mul, map_mul, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, scalarUnitEmb_comm n R y.2 (contragredientAut n R x.1), mul_assoc]
/-- Explicit pair formula for `chtOuterAut`. -/
theorem chtOuterAut_apply (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) (μ : Rˣ) :
    chtOuterAut n R (g, μ) = (scalarUnitEmb n R μ * contragredientAut n R g, μ) := rfl
@[scoped simp] theorem chtOuterAut_fst (n : ℕ) (R : Type*) [CommRing R]
    (x : GeneralLinearGroup (Fin n) R × Rˣ) :
    (chtOuterAut n R x).1 = scalarUnitEmb n R x.2 * contragredientAut n R x.1 := rfl
@[scoped simp] theorem chtOuterAut_snd (n : ℕ) (R : Type*) [CommRing R]
    (x : GeneralLinearGroup (Fin n) R × Rˣ) : (chtOuterAut n R x).2 = x.2 := rfl
/-- Underlying matrix formula for the first component of `chtOuterAut`. -/
theorem val_fst_chtOuterAut (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) (μ : Rˣ) :
    ((chtOuterAut n R (g, μ)).1).1 = Matrix.scalar (Fin n) (μ : R) * (g⁻¹).1.transpose := rfl
/-- Exact involutivity $\theta_{n, R}(\theta_{n, R}(x)) = x$. -/
@[scoped simp] theorem chtOuterAut_apply_apply (n : ℕ) (R : Type*) [CommRing R]
    (x : GeneralLinearGroup (Fin n) R × Rˣ) : chtOuterAut n R (chtOuterAut n R x) = x :=
  (chtOuterAut n R).left_inv x
/-- Symmetry of `chtOuterAut`: it equals its own inverse equivalence. -/
@[scoped simp] theorem chtOuterAut_symm_eq (n : ℕ) (R : Type*) [CommRing R] :
    (chtOuterAut n R).symm = chtOuterAut n R := rfl
/-- Order-$2$ identity `chtOuterAut n R * chtOuterAut n R = 1` in `MulAut`. -/
theorem chtOuterAut_mul_self (n : ℕ) (R : Type*) [CommRing R] :
    chtOuterAut n R * chtOuterAut n R = 1 := MulEquiv.ext (chtOuterAut_apply_apply n R)
/-- Restriction of `chtOuterAut` to $\mathrm{GL}_n(R) \times \{1\}$ recovers `contragredientAut`. -/
theorem chtOuterAut_one_right (n : ℕ) (R : Type*) [CommRing R] (g : GeneralLinearGroup (Fin n) R) :
    chtOuterAut n R (g, 1) = (contragredientAut n R g, 1) := by
  rw [chtOuterAut_apply, map_one, one_mul]
/-- Action of `chtOuterAut` on central scalar pairs `(scalarUnitEmb n R c, μ)`. -/
theorem chtOuterAut_scalarUnitEmb_left (n : ℕ) (R : Type*) [CommRing R] (c μ : Rˣ) :
    chtOuterAut n R (scalarUnitEmb n R c, μ) = (scalarUnitEmb n R (μ * c⁻¹), μ) := by
  rw [chtOuterAut_apply, contragredientAut_scalarUnitEmb, ← map_mul]
/-- Determinant law for `chtOuterAut`: $\det(\mu (g^{\top})^{-1}) = \mu^n (\det g)^{-1}$. -/
theorem det_fst_chtOuterAut (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) (μ : Rˣ) :
    ((chtOuterAut n R (g, μ)).1).det = μ ^ n * g.det⁻¹ := by
  rw [chtOuterAut_fst, map_mul, det_scalarUnitEmb, det_contragredientAut]
/-- In rank $n = 2$, $\det(\theta_{2, R}(g, \mu)_1) = \mu \iff \det(g) = \mu$. -/
theorem det_fst_chtOuterAut_two_eq_iff (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin 2) R) (μ : Rˣ) :
    ((chtOuterAut 2 R (g, μ)).1).det = μ ↔ g.det = μ := by
  rw [det_fst_chtOuterAut, sq, mul_assoc]
  refine ⟨fun h ↦ (eq_of_mul_inv_eq_one (mul_left_cancel (h.trans (mul_one μ).symm))).symm,
    fun h ↦ ?_⟩
  rw [h, mul_inv_cancel, mul_one]
/-- The standard symplectic matrix $J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def symplecticMat2 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
@[simp] theorem symplecticMat2_apply (R : Type*) [CommRing R] (i j : Fin 2) : symplecticMat2 R i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0) := rfl
private lemma fin2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11
/-- Square of $J_2$: $J_2^2 = -I_2$. -/
theorem symplecticMat2_mul_self (R : Type*) [CommRing R] :
    symplecticMat2 R * symplecticMat2 R = -1 :=
  fin2_ext (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
    (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
/-- Determinant of $J_2$: $\det(J_2) = 1$. -/
theorem det_symplecticMat2 (R : Type*) [CommRing R] : (symplecticMat2 R).det = 1 := by
  rw [Matrix.det_fin_two]
  simp
/-- The standard symplectic element $J_2 \in \mathrm{SL}_2(R)$. -/
def symplecticSL2 (R : Type*) [CommRing R] : SpecialLinearGroup (Fin 2) R :=
  ⟨symplecticMat2 R, det_symplecticMat2 R⟩
/-- Concrete integral $\mathrm{SL}_2(\mathbb{Z})$ symplectic producer. -/
def symplecticSL2Int : SpecialLinearGroup (Fin 2) ℤ := symplecticSL2 ℤ
/-- Concrete rational $\mathrm{SL}_2(\mathbb{Q})$ symplectic producer. -/
def symplecticSL2Rat : SpecialLinearGroup (Fin 2) ℚ := symplecticSL2 ℚ
/-- The standard symplectic element $J_2 \in \mathrm{GL}_2(R)$, coerced from `symplecticSL2 R`. -/
def symplecticJ2 (R : Type*) [CommRing R] : GeneralLinearGroup (Fin 2) R :=
  SpecialLinearGroup.toGL (symplecticSL2 R)
/-- Concrete integral $\mathrm{GL}_2(\mathbb{Z})$ symplectic producer. -/
def symplecticJ2Int : GeneralLinearGroup (Fin 2) ℤ := symplecticJ2 ℤ
/-- Concrete rational $\mathrm{GL}_2(\mathbb{Q})$ symplectic producer. -/
def symplecticJ2Rat : GeneralLinearGroup (Fin 2) ℚ := symplecticJ2 ℚ
@[scoped simp] theorem val_symplecticJ2 (R : Type*) [CommRing R] :
    (symplecticJ2 R).1 = symplecticMat2 R := rfl
theorem val_inv_symplecticJ2 (R : Type*) [CommRing R] :
    ((symplecticJ2 R)⁻¹).1 = -symplecticMat2 R := by
  have hMul : symplecticMat2 R * (-symplecticMat2 R) = 1 := by
    rw [mul_neg, symplecticMat2_mul_self, neg_neg]
  calc
    ((symplecticJ2 R)⁻¹).1
      = ((symplecticJ2 R)⁻¹).1 * (symplecticMat2 R * (-symplecticMat2 R)) := by rw [hMul, mul_one]
    _ = (((symplecticJ2 R)⁻¹).1 * (symplecticJ2 R).1) * (-symplecticMat2 R) := by
          rw [val_symplecticJ2, Matrix.mul_assoc]
    _ = -symplecticMat2 R := by rw [Units.inv_mul, one_mul]
/-- Transpose of $J_2$ equals $-J_2$. -/
theorem transpose_symplecticMat2 (R : Type*) [CommRing R] :
    (symplecticMat2 R).transpose = -symplecticMat2 R :=
  fin2_ext (by simp) (by simp) (by simp) (by simp)
/-- $J_2$ is orthogonal ($J_2 J_2^{\top} = I_2$), hence fixed by `contragredientAut`. -/
@[scoped simp] theorem contragredientAut_symplecticJ2 (R : Type*) [CommRing R] :
    contragredientAut 2 R (symplecticJ2 R) = symplecticJ2 R := by
  rw [contragredientAut_eq_self_iff, val_symplecticJ2, transpose_symplecticMat2, mul_neg,
    symplecticMat2_mul_self, neg_neg]
private lemma fin2_conj_symplectic_entries {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    symplecticMat2 R * A * (-symplecticMat2 R) = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then A 1 1 else -A 1 0) else (if j = 0 then -A 0 1 else A 0 0) :=
  fin2_ext (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
    (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
private lemma fin2_transpose_mul_conj_symplectic {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    A.transpose * (symplecticMat2 R * A * (-symplecticMat2 R)) = Matrix.scalar (Fin 2) A.det := by
  rw [fin2_conj_symplectic_entries]
  refine fin2_ext ?_ ?_ ?_ ?_
  · simp [Matrix.mul_apply, Matrix.det_fin_two]
    ring
  · simp [Matrix.mul_apply]
    ring
  · simp [Matrix.mul_apply]
    ring
  · simp [Matrix.mul_apply, Matrix.det_fin_two]
    ring
/-- Classical $\mathrm{GL}_2$ adjugate-transpose identity: $(\det g)\,(g^{\top})^{-1}$ has matrix
$\begin{pmatrix} d & -c \\ -b & a \end{pmatrix}$ in rank $2$. -/
theorem val_chtOuterAut_two_det (R : Type*) [CommRing R] (g : GeneralLinearGroup (Fin 2) R) :
    ((chtOuterAut 2 R (g, g.det)).1).1 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then g.1 1 1 else -g.1 1 0)
      else (if j = 0 then -g.1 0 1 else g.1 0 0) := by
  rw [← fin2_conj_symplectic_entries g.1]
  let C : Matrix (Fin 2) (Fin 2) R := symplecticMat2 R * g.1 * (-symplecticMat2 R)
  have hCramer : g.1.transpose * C = Matrix.scalar (Fin 2) (g.det : R) :=
    fin2_transpose_mul_conj_symplectic g.1
  calc
    ((chtOuterAut 2 R (g, g.det)).1).1
      = (g⁻¹).1.transpose * Matrix.scalar (Fin 2) (g.det : R) :=
        Matrix.scalar_comm (g.det : R) (Commute.all _) (g⁻¹).1.transpose
    _ = (g⁻¹).1.transpose * (g.1.transpose * C) := by rw [← hCramer]
    _ = (g.1 * (g⁻¹).1).transpose * C := by rw [← Matrix.mul_assoc, Matrix.transpose_mul]
    _ = C := by rw [Units.mul_inv, Matrix.transpose_one, one_mul]
/-- Classical $\mathrm{GL}_2$ symplectic innerness: $(\det g)\,(g^{\top})^{-1} = J_2 g J_2^{-1}$. -/
theorem chtOuterAut_two_det_eq_conj (R : Type*) [CommRing R] (g : GeneralLinearGroup (Fin 2) R) :
    (chtOuterAut 2 R (g, g.det)).1 = symplecticJ2 R * g * (symplecticJ2 R)⁻¹ := by
  apply Units.ext
  rw [val_chtOuterAut_two_det, ← fin2_conj_symplectic_entries g.1, GeneralLinearGroup.coe_mul,
    GeneralLinearGroup.coe_mul, val_symplecticJ2, val_inv_symplecticJ2]
/-- General rank-$2$ factorization of `chtOuterAut 2 R (g, μ)` via $J_2$-conjugation. -/
theorem chtOuterAut_two_fst_eq_scalar_mul_conj (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin 2) R) (μ : Rˣ) : (chtOuterAut 2 R (g, μ)).1 =
      scalarUnitEmb 2 R (μ * g.det⁻¹) * (symplecticJ2 R * g * (symplecticJ2 R)⁻¹) := by
  rw [← chtOuterAut_two_det_eq_conj, chtOuterAut_fst, chtOuterAut_fst, ← mul_assoc, ← map_mul,
    mul_assoc, inv_mul_cancel, mul_one]
/-- `chtOuterAut 2 R (g, μ)` acts by $J_2$-conjugation iff $\det(g) = \mu$. -/
theorem det_eq_sim_iff_chtOuterAut_SL2 (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin 2) R) (μ : Rˣ) : g.det = μ ↔ (chtOuterAut 2 R (g, μ)).1 =
      SpecialLinearGroup.toGL (symplecticSL2 R) * g *
        (SpecialLinearGroup.toGL (symplecticSL2 R))⁻¹ := by
  change g.det = μ ↔ (chtOuterAut 2 R (g, μ)).1 = symplecticJ2 R * g * (symplecticJ2 R)⁻¹
  rw [chtOuterAut_two_fst_eq_scalar_mul_conj]
  refine ⟨fun h ↦ by rw [h, mul_inv_cancel, map_one, one_mul], fun h ↦ ?_⟩
  have hMul : scalarUnitEmb 2 R (μ * g.det⁻¹) * (symplecticJ2 R * g * (symplecticJ2 R)⁻¹) =
      1 * (symplecticJ2 R * g * (symplecticJ2 R)⁻¹) := by
    rw [one_mul]
    exact h
  have hEqOne : scalarUnitEmb 2 R (μ * g.det⁻¹) = scalarUnitEmb 2 R 1 :=
    (mul_right_cancel hMul).trans (map_one (scalarUnitEmb 2 R)).symm
  exact (eq_of_mul_inv_eq_one (scalarUnitEmb_injective (by decide : 0 < 2) R hEqOne)).symm

/-! ### 3. Orthogonal Similitude Fixed-Point Subgroup $\mathrm{GO}_n(R)$ & Ring Functoriality -/

/-- Orthogonal similitude predicate $\mathrm{GO}_n(R)$: $g g^{\top} = \mu I_n$. -/
def IsSimilitudeOrthogonalPair (n : ℕ) (R : Type*) [CommRing R]
    (p : GeneralLinearGroup (Fin n) R × Rˣ) : Prop :=
  p.1.1 * p.1.1.transpose = Matrix.scalar (Fin n) (p.2 : R)
/-- Definitional unfolding of `IsSimilitudeOrthogonalPair`. -/
theorem isSimilitudeOrthogonalPair_def (n : ℕ) (R : Type*) [CommRing R]
    (p : GeneralLinearGroup (Fin n) R × Rˣ) : IsSimilitudeOrthogonalPair n R p =
      (p.1.1 * p.1.1.transpose = Matrix.scalar (Fin n) (p.2 : R)) := rfl
@[simp] theorem isSimilitudeOrthogonalPair_iff (n : ℕ) (R : Type*) [CommRing R]
    {p : GeneralLinearGroup (Fin n) R × Rˣ} : IsSimilitudeOrthogonalPair n R p ↔
      p.1.1 * p.1.1.transpose = Matrix.scalar (Fin n) (p.2 : R) := Iff.rfl
/-- Fixed-point characterization: $\theta_{n, R}(g, \mu) = (g, \mu) \iff g g^{\top} = \mu I_n$. -/
theorem chtOuterAut_pair_eq_self_iff (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) (μ : Rˣ) :
    chtOuterAut n R (g, μ) = (g, μ) ↔ g.1 * g.1.transpose = Matrix.scalar (Fin n) (μ : R) := by
  rw [chtOuterAut_apply, Prod.mk.injEq, and_iff_left rfl, Units.ext_iff,
    GeneralLinearGroup.coe_mul, val_scalarUnitEmb, val_contragredientAut]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      g.1 * g.1.transpose
        = (Matrix.scalar (Fin n) (μ : R) * (g⁻¹).1.transpose) * g.1.transpose := by rw [← h]
      _ = Matrix.scalar (Fin n) (μ : R) * (g.1 * (g⁻¹).1).transpose := by
          rw [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = Matrix.scalar (Fin n) (μ : R) := by rw [Units.mul_inv, Matrix.transpose_one, mul_one]
  · have hInvT : g.1.transpose = Matrix.scalar (Fin n) (μ : R) * (g⁻¹).1 := by
      calc
        g.1.transpose = ((g⁻¹).1 * g.1) * g.1.transpose := by rw [Units.inv_mul, one_mul]
        _ = (g⁻¹).1 * Matrix.scalar (Fin n) (μ : R) := by rw [Matrix.mul_assoc, h]
        _ = Matrix.scalar (Fin n) (μ : R) * (g⁻¹).1 :=
            (Matrix.scalar_comm (μ : R) (Commute.all _) (g⁻¹).1).symm
    have hStep : (Matrix.scalar (Fin n) (μ : R) * (g⁻¹).1).transpose =
        (g⁻¹).1.transpose * Matrix.scalar (Fin n) (μ : R) := by
      rw [Matrix.transpose_mul, Matrix.scalar_apply, Matrix.diagonal_transpose]
    calc
      Matrix.scalar (Fin n) (μ : R) * (g⁻¹).1.transpose
        = (g⁻¹).1.transpose * Matrix.scalar (Fin n) (μ : R) :=
            Matrix.scalar_comm (μ : R) (Commute.all _) (g⁻¹).1.transpose
      _ = (Matrix.scalar (Fin n) (μ : R) * (g⁻¹).1).transpose := hStep.symm
      _ = g.1 := by rw [← hInvT, Matrix.transpose_transpose]
/-- Bundled fixed-point equivalence `chtOuterAut n R p = p ↔ IsSimilitudeOrthogonalPair n R p`. -/
theorem chtOuterAut_eq_self_iff (n : ℕ) (R : Type*) [CommRing R]
    (p : GeneralLinearGroup (Fin n) R × Rˣ) :
    chtOuterAut n R p = p ↔ IsSimilitudeOrthogonalPair n R p :=
  chtOuterAut_pair_eq_self_iff n R p.1 p.2
/-- Left-right transpose symmetry $g g^{\top} = \mu I_n \iff g^{\top} g = \mu I_n$. -/
theorem isSimilitudeOrthogonalPair_iff_transpose_mul (n : ℕ) (R : Type*) [CommRing R]
    (g : GeneralLinearGroup (Fin n) R) (μ : Rˣ) : IsSimilitudeOrthogonalPair n R (g, μ) ↔
      g.1.transpose * g.1 = Matrix.scalar (Fin n) (μ : R) := by
  rw [isSimilitudeOrthogonalPair_iff]
  dsimp only
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hLeft : g.1.transpose = (g⁻¹).1 * Matrix.scalar (Fin n) (μ : R) := by
      calc
        g.1.transpose = ((g⁻¹).1 * g.1) * g.1.transpose := by rw [Units.inv_mul, one_mul]
        _ = (g⁻¹).1 * Matrix.scalar (Fin n) (μ : R) := by rw [Matrix.mul_assoc, h]
    calc
      g.1.transpose * g.1 = ((g⁻¹).1 * Matrix.scalar (Fin n) (μ : R)) * g.1 := by rw [hLeft]
      _ = Matrix.scalar (Fin n) (μ : R) * ((g⁻¹).1 * g.1) := by
          rw [← Matrix.scalar_comm (μ : R) (Commute.all _) (g⁻¹).1, Matrix.mul_assoc]
      _ = Matrix.scalar (Fin n) (μ : R) := by rw [Units.inv_mul, mul_one]
  · have hInvT : (g⁻¹).1.transpose * g.1.transpose = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    have hRight : g.1 = Matrix.scalar (Fin n) (μ : R) * (g⁻¹).1.transpose := by
      calc
        g.1 = ((g⁻¹).1.transpose * g.1.transpose) * g.1 := by rw [hInvT, one_mul]
        _ = (g⁻¹).1.transpose * Matrix.scalar (Fin n) (μ : R) := by rw [Matrix.mul_assoc, h]
        _ = Matrix.scalar (Fin n) (μ : R) * (g⁻¹).1.transpose :=
            (Matrix.scalar_comm (μ : R) (Commute.all _) (g⁻¹).1.transpose).symm
    calc
      g.1 * g.1.transpose
        = (Matrix.scalar (Fin n) (μ : R) * (g⁻¹).1.transpose) * g.1.transpose := by
            nth_rw 1 [hRight]
      _ = Matrix.scalar (Fin n) (μ : R) := by rw [Matrix.mul_assoc, hInvT, mul_one]
/-- Determinant relation $(\det g)^2 = \mu^n$ on $\mathrm{GO}_n(R)$. -/
theorem IsSimilitudeOrthogonalPair.det_sq_eq {n : ℕ} {R : Type*} [CommRing R]
    {g : GeneralLinearGroup (Fin n) R} {μ : Rˣ} (h : IsSimilitudeOrthogonalPair n R (g, μ)) :
    g.det ^ 2 = μ ^ n := by
  have hDet : ((chtOuterAut n R (g, μ)).1).det = g.det :=
    congr_arg (fun p ↦ p.1.det) ((chtOuterAut_pair_eq_self_iff n R g μ).mpr h)
  rw [det_fst_chtOuterAut] at hDet
  calc
    g.det ^ 2 = g.det * g.det := sq g.det
    _ = (μ ^ n * g.det⁻¹) * g.det := by nth_rw 1 [← hDet]
    _ = μ ^ n := by rw [mul_assoc, inv_mul_cancel, mul_one]
/-- Over a strictly ordered ring in rank $0 < n$, orthogonal similitudes satisfy $\mu > 0$. -/
theorem IsSimilitudeOrthogonalPair.similitude_pos {n : ℕ} (hn : 0 < n) {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {g : GeneralLinearGroup (Fin n) R} {μ : Rˣ} (h : IsSimilitudeOrthogonalPair n R (g, μ)) :
    0 < (μ : R) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hDiag : (g.1 * g.1.transpose) i₀ i₀ = Matrix.scalar (Fin n) (μ : R) i₀ i₀ := by rw [h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] at hDiag
  have hNonneg : 0 ≤ (μ : R) := by
    rw [← hDiag]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (g.1 i₀ j)
  exact lt_of_le_of_ne hNonneg μ.ne_zero.symm
/-- The orthogonal similitude subgroup $\mathrm{GO}_n(R) \le \mathrm{GL}_n(R) \times R^\times$. -/
def similitudeOrthogonalSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (GeneralLinearGroup (Fin n) R × Rˣ) where
  carrier := {p | IsSimilitudeOrthogonalPair n R p}
  one_mem' := by
    change IsSimilitudeOrthogonalPair n R 1
    rw [← chtOuterAut_eq_self_iff, map_one]
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, ← chtOuterAut_eq_self_iff] at hx hy ⊢
    rw [map_mul, hx, hy]
  inv_mem' {x} hx := by
    rw [Set.mem_ofPred_eq, ← chtOuterAut_eq_self_iff] at hx ⊢
    rw [map_inv, hx]
@[scoped simp] theorem mem_similitudeOrthogonalSubgroup_iff (n : ℕ) (R : Type*) [CommRing R]
    {p : GeneralLinearGroup (Fin n) R × Rˣ} :
    p ∈ similitudeOrthogonalSubgroup n R ↔ IsSimilitudeOrthogonalPair n R p := Iff.rfl
/-- Identification of `similitudeOrthogonalSubgroup` with the equalizer locus of `chtOuterAut`. -/
theorem similitudeOrthogonalSubgroup_eq_eqLocus (n : ℕ) (R : Type*) [CommRing R] :
    similitudeOrthogonalSubgroup n R = MonoidHom.eqLocus (chtOuterAut n R).toMonoidHom
        (MonoidHom.id (GeneralLinearGroup (Fin n) R × Rˣ)) :=
  Subgroup.ext fun p ↦ (chtOuterAut_eq_self_iff n R p).symm
/-- Every central scalar pair `(scalarUnitEmb n R c, c ^ 2)` belongs to $\mathrm{GO}_n(R)$. -/
theorem isSimilitudeOrthogonalPair_scalarUnitEmb_sq (n : ℕ) (R : Type*) [CommRing R] (c : Rˣ) :
    IsSimilitudeOrthogonalPair n R (scalarUnitEmb n R c, c ^ 2) := by
  rw [← chtOuterAut_eq_self_iff, chtOuterAut_scalarUnitEmb_left]
  congr 2
  rw [sq, mul_assoc, mul_inv_cancel, mul_one]
/-- Every permutation matrix with multiplier $1$ belongs to $\mathrm{GO}_n(R)$. -/
theorem isSimilitudeOrthogonalPair_permUnitEmb (n : ℕ) (R : Type*) [CommRing R]
    (σ : Equiv.Perm (Fin n)) : IsSimilitudeOrthogonalPair n R (permUnitEmb n R σ, 1) := by
  rw [isSimilitudeOrthogonalPair_iff, permUnitEmb_mul_transpose, Units.val_one, map_one]
/-- Covariant functoriality on $\mathcal{G}_n^0(R) = \mathrm{GL}_n(R) \times R^\times$ along $f$. -/
def mapConnectedPair (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (GeneralLinearGroup (Fin n) R × Rˣ) →* (GeneralLinearGroup (Fin n) S × Sˣ) :=
  (GeneralLinearGroup.map f).prodMap (Units.map (f : R →* S))
@[scoped simp]
theorem mapConnectedPair_fst (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : GeneralLinearGroup (Fin n) R × Rˣ) :
    (mapConnectedPair n f x).1 = GeneralLinearGroup.map f x.1 := rfl
@[scoped simp]
theorem mapConnectedPair_snd (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : GeneralLinearGroup (Fin n) R × Rˣ) :
    (mapConnectedPair n f x).2 = Units.map (f : R →* S) x.2 := rfl
/-- Identity functoriality law for `mapConnectedPair`. -/
@[simp] theorem mapConnectedPair_id (n : ℕ) (R : Type*) [CommRing R] :
    mapConnectedPair n (RingHom.id R) = MonoidHom.id (GeneralLinearGroup (Fin n) R × Rˣ) := by
  ext x : 2
  · simp
  · exact Units.ext rfl
/-- Composition law for `mapConnectedPair`. -/
theorem mapConnectedPair_comp (n : ℕ) {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    mapConnectedPair n (g.comp f) = (mapConnectedPair n g).comp (mapConnectedPair n f) := by
  ext x : 2
  · simp
  · exact Units.ext rfl
/-- `Matrix.GeneralLinearGroup.map` commutes with `scalarUnitEmb`. -/
theorem map_scalarUnitEmb (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (μ : Rˣ) :
    GeneralLinearGroup.map f (scalarUnitEmb n R μ) =
      scalarUnitEmb n S (Units.map (f : R →* S) μ) := GeneralLinearGroup.map_scalar f μ
/-- `Matrix.GeneralLinearGroup.map` commutes with `contragredientAut`. -/
theorem map_contragredientAut (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : GeneralLinearGroup (Fin n) R) : GeneralLinearGroup.map f (contragredientAut n R g) =
      contragredientAut n S (GeneralLinearGroup.map f g) := by
  apply Units.ext
  ext i j
  have hInv : GeneralLinearGroup.map f g⁻¹ = (GeneralLinearGroup.map f g)⁻¹ :=
    map_inv (GeneralLinearGroup.map f) g
  change f ((g⁻¹).1 j i) = (((GeneralLinearGroup.map f g)⁻¹).1) j i
  rw [← hInv]
  rfl
/-- Naturality of `chtOuterAut` under any ring homomorphism $f : R \to+* S$. -/
theorem chtOuterAut_mapConnectedPair (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : GeneralLinearGroup (Fin n) R × Rˣ) :
    chtOuterAut n S (mapConnectedPair n f x) = mapConnectedPair n f (chtOuterAut n R x) := by
  refine Prod.ext ?_ rfl
  simp only [chtOuterAut_fst, mapConnectedPair_fst, mapConnectedPair_snd, map_mul,
    map_scalarUnitEmb, map_contragredientAut]
/-- Bundled homomorphism naturality `(chtOuterAut n S).comp (mapConnectedPair n f) = ...`. -/
theorem chtOuterAut_comp_mapConnectedPair (n : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) : (chtOuterAut n S).toMonoidHom.comp (mapConnectedPair n f) =
      (mapConnectedPair n f).comp (chtOuterAut n R).toMonoidHom :=
  MonoidHom.ext (chtOuterAut_mapConnectedPair n f)
/-- Ring homomorphisms preserve orthogonal similitude pairs. -/
theorem IsSimilitudeOrthogonalPair.map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {p : GeneralLinearGroup (Fin n) R × Rˣ} (hp : IsSimilitudeOrthogonalPair n R p) :
    IsSimilitudeOrthogonalPair n S (mapConnectedPair n f p) := by
  rw [← chtOuterAut_eq_self_iff] at hp ⊢
  rw [chtOuterAut_mapConnectedPair, hp]
/-- Concrete producer pushing `(symplecticJ2 ℤ, 1)` to $\mathbb{Q}$ via `mapConnectedPair`. -/
def mappedSymplecticPairRat : GeneralLinearGroup (Fin 2) ℚ × ℚˣ :=
  mapConnectedPair 2 (Int.castRingHom ℚ) (symplecticJ2 ℤ, 1)
/-- Concrete producer reducing `(symplecticJ2 ℤ, 1)` modulo $5$ via `mapConnectedPair`. -/
def mappedSymplecticPairMod5 : GeneralLinearGroup (Fin 2) (ZMod 5) × (ZMod 5)ˣ :=
  mapConnectedPair 2 (Int.castRingHom (ZMod 5)) (symplecticJ2 ℤ, 1)

/-! #### Concrete integral, rational, and $2$-adic similitude producers ($n = 1, 2, 3$) -/

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
/-- An integer $k \in \mathbb{Z}$ coprime to $p$ casts to a $p$-adic unit in $\mathbb{Z}_p$. -/
theorem isUnit_intCast_padicInt_iff {p : ℕ} [Fact p.Prime] (k : ℤ) :
    IsUnit ((k : ℤ) : ℤ_[p]) ↔ ¬ (p : ℤ) ∣ k :=
  (not_iff_comm.mp (PadicInt.not_isUnit_iff.trans (PadicInt.norm_int_lt_one_iff_dvd k))).symm
/-- Concrete rank-$1$ integral orthogonal similitude $(-I_1, 1) \in \mathrm{GO}_1(\mathbb{Z})$. -/
def rankOneSimilitudeInt : GeneralLinearGroup (Fin 1) ℤ × ℤˣ := (scalarUnitEmb 1 ℤ (-1), 1)
theorem isSimilitudeOrthogonalPair_rankOneInt :
    IsSimilitudeOrthogonalPair 1 ℤ rankOneSimilitudeInt := by
  simpa only [rankOneSimilitudeInt, neg_sq, one_pow] using
    isSimilitudeOrthogonalPair_scalarUnitEmb_sq 1 ℤ (-1)
/-- Concrete rank-$1$ rational orthogonal similitude $(3 I_1, 9) \in \mathrm{GO}_1(\mathbb{Q})$. -/
def rankOneSimilitudeRat : GeneralLinearGroup (Fin 1) ℚ × ℚˣ :=
  (scalarUnitEmb 1 ℚ (Units.mk0 (3 : ℚ) (by norm_num)), Units.mk0 (9 : ℚ) (by norm_num))
theorem isSimilitudeOrthogonalPair_rankOneRat :
    IsSimilitudeOrthogonalPair 1 ℚ rankOneSimilitudeRat := by
  have hSq : (Units.mk0 (3 : ℚ) (by norm_num)) ^ 2 = Units.mk0 (9 : ℚ) (by norm_num) :=
    Units.ext (by norm_num)
  rw [rankOneSimilitudeRat, ← hSq]
  exact isSimilitudeOrthogonalPair_scalarUnitEmb_sq 1 ℚ (Units.mk0 (3 : ℚ) (by norm_num))
/-- Concrete rank-$2$ integral orthogonal similitude $(J_2, 1) \in \mathrm{GO}_2(\mathbb{Z})$. -/
theorem isSimilitudeOrthogonalPair_symplecticInt :
    IsSimilitudeOrthogonalPair 2 ℤ (symplecticJ2 ℤ, 1) := by
  rw [← chtOuterAut_eq_self_iff, chtOuterAut_one_right, contragredientAut_symplecticJ2]
/-- Upgrade of a matrix satisfying $A A^{\top} = A^{\top} A = \mu I_n$ to $\mathrm{GO}_n(R)$. -/
def mkSimilitudePair {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (μ : Rˣ)
    (hR : A * A.transpose = Matrix.scalar (Fin n) (μ : R))
    (hL : A.transpose * A = Matrix.scalar (Fin n) (μ : R)) : GeneralLinearGroup (Fin n) R × Rˣ :=
  ({ val := A
     inv := ((μ⁻¹ : Rˣ) : R) • A.transpose
     val_inv := by
       rw [Matrix.mul_smul, hR]
       ext i j
       simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, mul_ite, Units.inv_mul]
     inv_val := by
       rw [Matrix.smul_mul, hL]
       ext i j
       simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, mul_ite,
         Units.inv_mul] }, μ)
/-- The Pythagorean matrix $\begin{pmatrix} 3 & 4 \\ -4 & 3 \end{pmatrix}$ over $R$. -/
def pythagoreanMat (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 3 else 4) else (if j = 0 then -4 else 3)
/-- Right matrix similitude law $A A^{\top} = 25 I_2$ for `pythagoreanMat`. -/
theorem pythagoreanMat_mul_transpose (R : Type*) [CommRing R] :
    pythagoreanMat R * (pythagoreanMat R).transpose = Matrix.scalar (Fin 2) (25 : R) :=
  fin2_ext (by norm_num [pythagoreanMat, Matrix.mul_apply, Matrix.scalar_apply])
    (by norm_num [pythagoreanMat, Matrix.mul_apply, Matrix.scalar_apply])
    (by norm_num [pythagoreanMat, Matrix.mul_apply, Matrix.scalar_apply])
    (by norm_num [pythagoreanMat, Matrix.mul_apply, Matrix.scalar_apply])
/-- Left matrix similitude law $A^{\top} A = 25 I_2$ for `pythagoreanMat`. -/
theorem transpose_mul_pythagoreanMat (R : Type*) [CommRing R] :
    (pythagoreanMat R).transpose * pythagoreanMat R = Matrix.scalar (Fin 2) (25 : R) :=
  fin2_ext (by norm_num [pythagoreanMat, Matrix.mul_apply, Matrix.scalar_apply])
    (by norm_num [pythagoreanMat, Matrix.mul_apply, Matrix.scalar_apply])
    (by norm_num [pythagoreanMat, Matrix.mul_apply, Matrix.scalar_apply])
    (by norm_num [pythagoreanMat, Matrix.mul_apply, Matrix.scalar_apply])
/-- Concrete non-scalar rational rank-$2$ orthogonal similitude in $\mathrm{GO}_2(\mathbb{Q})$. -/
def pythagoreanSimilitudeRat : GeneralLinearGroup (Fin 2) ℚ × ℚˣ :=
  mkSimilitudePair (pythagoreanMat ℚ) (Units.mk0 (25 : ℚ) (by norm_num))
    (pythagoreanMat_mul_transpose ℚ) (transpose_mul_pythagoreanMat ℚ)
theorem isSimilitudeOrthogonalPair_pythagoreanRat :
    IsSimilitudeOrthogonalPair 2 ℚ pythagoreanSimilitudeRat := pythagoreanMat_mul_transpose ℚ
/-- Concrete non-scalar $2$-adic rank-$2$ orthogonal similitude in $\mathrm{GO}_2(\mathbb{Z}_2)$. -/
noncomputable def pythagoreanSimilitudePadic : GeneralLinearGroup (Fin 2) ℤ_[2] × ℤ_[2]ˣ :=
  let μ25 : ℤ_[2]ˣ := IsUnit.unit ((isUnit_intCast_padicInt_iff (p := 2) 25).mpr (by decide))
  mkSimilitudePair (pythagoreanMat ℤ_[2]) μ25
    (by simpa [μ25] using pythagoreanMat_mul_transpose ℤ_[2])
    (by simpa [μ25] using transpose_mul_pythagoreanMat ℤ_[2])
theorem isSimilitudeOrthogonalPair_pythagoreanPadic :
    IsSimilitudeOrthogonalPair 2 ℤ_[2] pythagoreanSimilitudePadic := by
  rw [isSimilitudeOrthogonalPair_iff]
  simpa [pythagoreanSimilitudePadic, mkSimilitudePair] using pythagoreanMat_mul_transpose ℤ_[2]
/-- Symmetric $3 \times 3$ Householder–Euler–Rodrigues matrix with $E E^{\top} = 9 I_3$. -/
def eulerRodriguesMat (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else if j = 1 then 2 else 2)
    else if i = 1 then (if j = 0 then 2 else if j = 1 then -2 else 1)
    else (if j = 0 then 2 else if j = 1 then 1 else -2)
private lemma fin3_ext {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
    · exact h02
  · fin_cases j
    · exact h10
    · exact h11
    · exact h12
  · fin_cases j
    · exact h20
    · exact h21
    · exact h22
private lemma eulerRodriguesMat_transpose (R : Type*) [CommRing R] :
    (eulerRodriguesMat R).transpose = eulerRodriguesMat R :=
  fin3_ext (by simp [eulerRodriguesMat]) (by simp [eulerRodriguesMat])
    (by simp [eulerRodriguesMat]) (by simp [eulerRodriguesMat]) (by simp [eulerRodriguesMat])
    (by simp [eulerRodriguesMat]) (by simp [eulerRodriguesMat]) (by simp [eulerRodriguesMat])
    (by simp [eulerRodriguesMat])
/-- Right matrix similitude law $E E^{\top} = 9 I_3$ for `eulerRodriguesMat`. -/
theorem eulerRodriguesMat_mul_transpose (R : Type*) [CommRing R] :
    eulerRodriguesMat R * (eulerRodriguesMat R).transpose = Matrix.scalar (Fin 3) (9 : R) :=
  fin3_ext
    (by norm_num [eulerRodriguesMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply])
    (by norm_num [eulerRodriguesMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply])
    (by norm_num [eulerRodriguesMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply])
    (by norm_num [eulerRodriguesMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply])
    (by norm_num [eulerRodriguesMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply])
    (by norm_num [eulerRodriguesMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply])
    (by norm_num [eulerRodriguesMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply])
    (by norm_num [eulerRodriguesMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply])
    (by norm_num [eulerRodriguesMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.scalar_apply])
/-- Left matrix similitude law $E^{\top} E = 9 I_3$ for `eulerRodriguesMat`. -/
theorem transpose_mul_eulerRodriguesMat (R : Type*) [CommRing R] :
    (eulerRodriguesMat R).transpose * eulerRodriguesMat R = Matrix.scalar (Fin 3) (9 : R) := by
  nth_rw 1 [eulerRodriguesMat_transpose]
  nth_rw 2 [← eulerRodriguesMat_transpose]
  exact eulerRodriguesMat_mul_transpose R
/-- Concrete non-scalar rational rank-$3$ orthogonal similitude in $\mathrm{GO}_3(\mathbb{Q})$. -/
def eulerRodriguesSimilitudeRat : GeneralLinearGroup (Fin 3) ℚ × ℚˣ :=
  mkSimilitudePair (eulerRodriguesMat ℚ) (Units.mk0 (9 : ℚ) (by norm_num))
    (eulerRodriguesMat_mul_transpose ℚ) (transpose_mul_eulerRodriguesMat ℚ)
theorem isSimilitudeOrthogonalPair_eulerRodriguesRat :
    IsSimilitudeOrthogonalPair 3 ℚ eulerRodriguesSimilitudeRat := eulerRodriguesMat_mul_transpose ℚ
/-- Concrete non-scalar $2$-adic rank-$3$ orthogonal similitude in $\mathrm{GO}_3(\mathbb{Z}_2)$. -/
noncomputable def eulerRodriguesSimilitudePadic : GeneralLinearGroup (Fin 3) ℤ_[2] × ℤ_[2]ˣ :=
  let μ9 : ℤ_[2]ˣ := IsUnit.unit ((isUnit_intCast_padicInt_iff (p := 2) 9).mpr (by decide))
  mkSimilitudePair (eulerRodriguesMat ℤ_[2]) μ9
    (by simpa [μ9] using eulerRodriguesMat_mul_transpose ℤ_[2])
    (by simpa [μ9] using transpose_mul_eulerRodriguesMat ℤ_[2])
theorem isSimilitudeOrthogonalPair_eulerRodriguesPadic :
    IsSimilitudeOrthogonalPair 3 ℤ_[2] eulerRodriguesSimilitudePadic := by
  rw [isSimilitudeOrthogonalPair_iff]
  simpa [eulerRodriguesSimilitudePadic, mkSimilitudePair] using
    eulerRodriguesMat_mul_transpose ℤ_[2]

/-! ### 4. Lie-Algebraic Infinitesimal Differential (`§2.2` CHT Deformation Tangent Involution) -/

/-- Local associative commutator Lie ring structure on $\mathrm{M}_n(R) \times R$. -/
local instance instLieRingConnectedLie (n : ℕ) (R : Type*) [CommRing R] :
    LieRing (Matrix (Fin n) (Fin n) R × R) := LieRing.ofAssociativeRing
private lemma connectedLie_bracket_mk {n : ℕ} {R : Type*} [CommRing R]
    (X Y : Matrix (Fin n) (Fin n) R) (a b : R) : ⁅(X, a), (Y, b)⁆ = (X * Y - Y * X, 0) := by
  rw [Ring.lie_def]
  exact Prod.ext rfl (sub_eq_zero.mpr (mul_comm a b))
/-- CHT Lie-algebraic tangent involution $(X, a) \mapsto (a I_n - X^{\top}, a)$. -/
def chtLieInvolution (n : ℕ) (R : Type*) [CommRing R]
    (p : Matrix (Fin n) (Fin n) R × R) : Matrix (Fin n) (Fin n) R × R :=
  (Matrix.scalar (Fin n) p.2 - p.1.transpose, p.2)
/-- Explicit pair formula for `chtLieInvolution`. -/
theorem chtLieInvolution_mk (n : ℕ) (R : Type*) [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) (a : R) :
    chtLieInvolution n R (X, a) = (Matrix.scalar (Fin n) a - X.transpose, a) := rfl
@[scoped simp] theorem chtLieInvolution_fst (n : ℕ) (R : Type*) [CommRing R]
    (p : Matrix (Fin n) (Fin n) R × R) :
    (chtLieInvolution n R p).1 = Matrix.scalar (Fin n) p.2 - p.1.transpose := rfl
@[scoped simp] theorem chtLieInvolution_snd (n : ℕ) (R : Type*) [CommRing R]
    (p : Matrix (Fin n) (Fin n) R × R) : (chtLieInvolution n R p).2 = p.2 := rfl
/-- Restriction of `chtLieInvolution` to $\ker(d\nu) = \mathfrak{gl}_n(R) \times \{0\}$. -/
@[simp] theorem chtLieInvolution_zero_right (n : ℕ) (R : Type*) [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : chtLieInvolution n R (X, 0) = (-X.transpose, 0) := by
  rw [chtLieInvolution_mk, map_zero, zero_sub]
@[simp] theorem chtLieInvolution_zero (n : ℕ) (R : Type*) [CommRing R] :
    chtLieInvolution n R 0 = 0 := Prod.ext (by simp) rfl
/-- Additivity of `chtLieInvolution`. -/
theorem chtLieInvolution_add (n : ℕ) (R : Type*) [CommRing R] (p q : Matrix (Fin n) (Fin n) R × R) :
    chtLieInvolution n R (p + q) = chtLieInvolution n R p + chtLieInvolution n R q := by
  refine Prod.ext ?_ rfl
  dsimp only [chtLieInvolution_fst, Prod.fst_add, Prod.snd_add]
  rw [map_add, Matrix.transpose_add, sub_add_sub_comm]
/-- Negation equivariance of `chtLieInvolution`. -/
theorem chtLieInvolution_neg (n : ℕ) (R : Type*) [CommRing R]
    (p : Matrix (Fin n) (Fin n) R × R) : chtLieInvolution n R (-p) = -chtLieInvolution n R p := by
  refine Prod.ext ?_ rfl
  dsimp only [chtLieInvolution_fst, Prod.fst_neg, Prod.snd_neg]
  rw [map_neg, Matrix.transpose_neg, neg_sub_neg, ← neg_sub]
/-- Subtraction equivariance of `chtLieInvolution`. -/
theorem chtLieInvolution_sub (n : ℕ) (R : Type*) [CommRing R] (p q : Matrix (Fin n) (Fin n) R × R) :
    chtLieInvolution n R (p - q) = chtLieInvolution n R p - chtLieInvolution n R q := by
  rw [sub_eq_add_neg, chtLieInvolution_add, chtLieInvolution_neg, ← sub_eq_add_neg]
/-- $R$-scalar linearity of `chtLieInvolution`. -/
theorem chtLieInvolution_smul (n : ℕ) (R : Type*) [CommRing R] (c : R)
    (p : Matrix (Fin n) (Fin n) R × R) :
    chtLieInvolution n R (c • p) = c • chtLieInvolution n R p := by
  refine Prod.ext ?_ rfl
  dsimp only [chtLieInvolution_fst, Prod.smul_fst, Prod.smul_snd]
  have hSc : Matrix.scalar (Fin n) (c • p.2) = c • Matrix.scalar (Fin n) p.2 := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, mul_ite]
  rw [hSc, Matrix.transpose_smul, smul_sub]
/-- Involutivity $d\theta_{n, R}(d\theta_{n, R}(p)) = p$. -/
@[simp] theorem chtLieInvolution_apply_apply (n : ℕ) (R : Type*) [CommRing R]
    (p : Matrix (Fin n) (Fin n) R × R) : chtLieInvolution n R (chtLieInvolution n R p) = p := by
  refine Prod.ext ?_ rfl
  dsimp only [chtLieInvolution_fst, chtLieInvolution_snd]
  rw [Matrix.transpose_sub, Matrix.scalar_apply, Matrix.diagonal_transpose,
    ← Matrix.scalar_apply, Matrix.transpose_transpose, sub_sub_cancel]
/-- Bundled $R$-linear equivalence for `chtLieInvolution`. -/
def chtLieLinearEquiv (n : ℕ) (R : Type*) [CommRing R] :
    (Matrix (Fin n) (Fin n) R × R) ≃ₗ[R] (Matrix (Fin n) (Fin n) R × R) where
  toFun := chtLieInvolution n R
  invFun := chtLieInvolution n R
  left_inv := chtLieInvolution_apply_apply n R
  right_inv := chtLieInvolution_apply_apply n R
  map_add' := chtLieInvolution_add n R
  map_smul' := chtLieInvolution_smul n R
@[scoped simp] theorem chtLieLinearEquiv_apply (n : ℕ) (R : Type*) [CommRing R]
    (p : Matrix (Fin n) (Fin n) R × R) : chtLieLinearEquiv n R p = chtLieInvolution n R p := rfl
/-- Concrete integral producer for `chtLieLinearEquiv`. -/
def sampleChtLieLinearInt : Matrix (Fin 2) (Fin 2) ℤ × ℤ :=
  chtLieLinearEquiv 2 ℤ (symplecticMat2 ℤ, 3)
/-- Concrete rational producer for `chtLieLinearEquiv`. -/
def sampleChtLieLinearRat : Matrix (Fin 2) (Fin 2) ℚ × ℚ :=
  chtLieLinearEquiv 2 ℚ (pythagoreanMat ℚ, 5)
/-- Lie bracket preservation $d\theta_{n, R}[p, q] = [d\theta_{n, R}(p), d\theta_{n, R}(q)]$. -/
theorem chtLieInvolution_lie (n : ℕ) (R : Type*) [CommRing R] (p q : Matrix (Fin n) (Fin n) R × R) :
    chtLieInvolution n R ⁅p, q⁆ = ⁅chtLieInvolution n R p, chtLieInvolution n R q⁆ := by
  rcases p with ⟨X, a⟩
  rcases q with ⟨Y, b⟩
  rw [connectedLie_bracket_mk, chtLieInvolution_zero_right, chtLieInvolution_mk,
    chtLieInvolution_mk, connectedLie_bracket_mk, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, neg_sub]
  refine Prod.ext ?_ rfl
  dsimp only
  have haY := Matrix.scalar_comm a (Commute.all _) Y.transpose
  have hbX := Matrix.scalar_comm b (Commute.all _) X.transpose
  have hab := Matrix.scalar_comm a (Commute.all _) (Matrix.scalar (Fin n) b)
  rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, hab, haY, hbX]
  abel
/-- Explicit matrix-commutator formulation of Lie bracket preservation on pairs. -/
theorem chtLieInvolution_commutator_mk (n : ℕ) (R : Type*) [CommRing R]
    (X Y : Matrix (Fin n) (Fin n) R) (a b : R) : chtLieInvolution n R (X * Y - Y * X, 0) =
      ⁅chtLieInvolution n R (X, a), chtLieInvolution n R (Y, b)⁆ := by
  rw [← connectedLie_bracket_mk X Y a b, chtLieInvolution_lie]
/-- Bundled Lie algebra automorphism `chtLieEquiv` on $\mathfrak{g}_n^0(R)$. -/
def chtLieEquiv (n : ℕ) (R : Type*) [CommRing R] :
    (Matrix (Fin n) (Fin n) R × R) ≃ₗ⁅R⁆ (Matrix (Fin n) (Fin n) R × R) :=
  { chtLieLinearEquiv n R with map_lie' := fun {p q} ↦ chtLieInvolution_lie n R p q }
@[scoped simp] theorem chtLieEquiv_apply (n : ℕ) (R : Type*) [CommRing R]
    (p : Matrix (Fin n) (Fin n) R × R) : chtLieEquiv n R p = chtLieInvolution n R p := rfl
/-- Concrete integral producer for `chtLieEquiv`. -/
def sampleChtLieEquivInt : Matrix (Fin 2) (Fin 2) ℤ × ℤ := chtLieEquiv 2 ℤ (symplecticMat2 ℤ, 1)
/-- Concrete rational producer for `chtLieEquiv`. -/
def sampleChtLieEquivRat : Matrix (Fin 3) (Fin 3) ℚ × ℚ := chtLieEquiv 3 ℚ (eulerRodriguesMat ℚ, 2)
/-- Trace formula: $\mathrm{tr}((d\theta_{n, R}(X, a))_1) = n a - \mathrm{tr}(X)$. -/
theorem trace_fst_chtLieInvolution (n : ℕ) (R : Type*) [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) (a : R) :
    Matrix.trace (chtLieInvolution n R (X, a)).1 = (n : R) * a - Matrix.trace X := by
  rw [chtLieInvolution_fst, Matrix.trace_sub, Matrix.trace_transpose, Matrix.scalar_apply,
    Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-- In rank $2$, $\mathrm{tr}((d\theta_{2, R}(X, a))_1) = a \iff \mathrm{tr}(X) = a$. -/
theorem trace_fst_chtLieInvolution_two_eq_iff (R : Type*) [CommRing R]
    (X : Matrix (Fin 2) (Fin 2) R) (a : R) :
    Matrix.trace (chtLieInvolution 2 R (X, a)).1 = a ↔ Matrix.trace X = a := by
  rw [trace_fst_chtLieInvolution]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      Matrix.trace X = ((2 : ℕ) : R) * a - (((2 : ℕ) : R) * a - Matrix.trace X) := by ring
      _ = ((2 : ℕ) : R) * a - a := by rw [h]
      _ = a := by
        push_cast
        ring
  · rw [h]
    push_cast
    ring

/-! #### Zariski tangent differential over $R[\varepsilon]/(\varepsilon^2)$ (`DualNumber R`) -/

/-- Dual-number Zariski tangent vector $(I_n + \varepsilon X, 1 + \varepsilon a)$. -/
def dualNumberTangentPair (n : ℕ) (R : Type*) [CommRing R] (p : Matrix (Fin n) (Fin n) R × R) :
    GeneralLinearGroup (Fin n) (DualNumber R) × (DualNumber R)ˣ :=
  let e := (Matrix.dualNumberEquiv (R := R) (n := Fin n)).symm
  ({ val := e (1 + TrivSqZeroExt.inr p.1)
     inv := e (1 - TrivSqZeroExt.inr p.1)
     val_inv := by
       rw [← map_mul, mul_sub, mul_one, add_mul, one_mul, TrivSqZeroExt.inr_mul_inr, add_zero,
         add_sub_cancel_right, map_one]
     inv_val := by
       rw [← map_mul, sub_mul, one_mul, mul_add, mul_one, TrivSqZeroExt.inr_mul_inr, add_zero,
         add_sub_cancel_right, map_one] },
   { val := 1 + TrivSqZeroExt.inr p.2
     inv := 1 - TrivSqZeroExt.inr p.2
     val_inv := by
       rw [mul_sub, mul_one, add_mul, one_mul, TrivSqZeroExt.inr_mul_inr, add_zero,
         add_sub_cancel_right]
     inv_val := by
       rw [sub_mul, one_mul, mul_add, mul_one, TrivSqZeroExt.inr_mul_inr, add_zero,
         add_sub_cancel_right] })
/-- Concrete integral dual-number tangent producer. -/
def sampleDualTangentInt : GeneralLinearGroup (Fin 2) (DualNumber ℤ) × (DualNumber ℤ)ˣ :=
  dualNumberTangentPair 2 ℤ (symplecticMat2 ℤ, 1)
/-- Concrete rational dual-number tangent producer. -/
def sampleDualTangentRat : GeneralLinearGroup (Fin 2) (DualNumber ℚ) × (DualNumber ℚ)ˣ :=
  dualNumberTangentPair 2 ℚ (pythagoreanMat ℚ, 4)
/-- Exact Zariski tangent equivariance over $R[\varepsilon]/(\varepsilon^2)$:
$\theta_{n, R[\varepsilon]}(I_n + \varepsilon X, 1 + \varepsilon a) =
(I_n + \varepsilon(a I_n - X^{\top}), 1 + \varepsilon a)$. -/
theorem chtOuterAut_dualNumberTangentPair (n : ℕ) (R : Type*) [CommRing R]
    (p : Matrix (Fin n) (Fin n) R × R) :
    chtOuterAut n (DualNumber R) (dualNumberTangentPair n R p) =
      dualNumberTangentPair n R (chtLieInvolution n R p) := by
  refine Prod.ext (Units.ext ?_) rfl
  apply (Matrix.dualNumberEquiv (R := R) (n := Fin n)).injective
  have hL : ((chtOuterAut n (DualNumber R) (dualNumberTangentPair n R p)).1).1 =
      Matrix.scalar (Fin n) (1 + TrivSqZeroExt.inr p.2) *
        ((Matrix.dualNumberEquiv (R := R) (n := Fin n)).symm
          (1 - TrivSqZeroExt.inr p.1)).transpose := rfl
  have hR : ((dualNumberTangentPair n R (chtLieInvolution n R p)).1).1 =
      (Matrix.dualNumberEquiv (R := R) (n := Fin n)).symm
        (1 + TrivSqZeroExt.inr (Matrix.scalar (Fin n) p.2 - p.1.transpose)) := rfl
  rw [hL, hR, map_mul, AlgEquiv.apply_symm_apply]
  have hSc : Matrix.dualNumberEquiv (Matrix.scalar (Fin n) (1 + TrivSqZeroExt.inr p.2)) =
      1 + TrivSqZeroExt.inr (Matrix.scalar (Fin n) p.2) := by
    rw [map_add, map_one, map_add, map_one]
    congr 1
    refine TrivSqZeroExt.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
    · by_cases hij : i = j
      · subst hij
        simp [Matrix.scalar_apply]
      · simp [Matrix.scalar_apply, hij]
    · by_cases hij : i = j
      · subst hij
        simp [Matrix.scalar_apply]
      · simp [Matrix.scalar_apply, hij]
  have hTr : Matrix.dualNumberEquiv
      ((Matrix.dualNumberEquiv (R := R) (n := Fin n)).symm
        (1 - TrivSqZeroExt.inr p.1)).transpose = 1 - TrivSqZeroExt.inr p.1.transpose := by
    rw [map_sub, map_one, Matrix.transpose_sub, Matrix.transpose_one, map_sub, map_one]
    congr 1
  rw [hSc, hTr, mul_sub, mul_one, add_mul, one_mul, TrivSqZeroExt.inr_mul_inr, add_zero,
    add_sub_assoc, ← TrivSqZeroExt.inr_sub]

/-! #### Orthogonal similitude Lie algebra $\mathfrak{go}_n$ and $\pm 1$-eigenspaces -/

/-- Orthogonal similitude Lie predicate $\mathfrak{go}_n(R)$: $X + X^{\top} = a I_n$. -/
def IsSimilitudeLiePair (n : ℕ) (R : Type*) [CommRing R]
    (p : Matrix (Fin n) (Fin n) R × R) : Prop := p.1 + p.1.transpose = Matrix.scalar (Fin n) p.2
@[simp] theorem isSimilitudeLiePair_iff (n : ℕ) (R : Type*) [CommRing R]
    {p : Matrix (Fin n) (Fin n) R × R} :
    IsSimilitudeLiePair n R p ↔ p.1 + p.1.transpose = Matrix.scalar (Fin n) p.2 := Iff.rfl
/-- Fixed-point characterization: $d\theta_{n, R}(X, a) = (X, a) \iff X + X^{\top} = a I_n$. -/
theorem chtLieInvolution_eq_self_iff (n : ℕ) (R : Type*) [CommRing R]
    (p : Matrix (Fin n) (Fin n) R × R) :
    chtLieInvolution n R p = p ↔ IsSimilitudeLiePair n R p := by
  rw [isSimilitudeLiePair_iff, Prod.ext_iff, chtLieInvolution_fst, chtLieInvolution_snd,
    and_iff_left rfl, sub_eq_iff_eq_add, add_comm]
  exact eq_comm
/-- Closure of $\mathfrak{go}_n(R)$ under the Lie bracket. -/
theorem IsSimilitudeLiePair.lie {n : ℕ} {R : Type*} [CommRing R]
    {p q : Matrix (Fin n) (Fin n) R × R}
    (hp : IsSimilitudeLiePair n R p) (hq : IsSimilitudeLiePair n R q) :
    IsSimilitudeLiePair n R ⁅p, q⁆ := by
  rw [← chtLieInvolution_eq_self_iff] at hp hq ⊢
  rw [chtLieInvolution_lie, hp, hq]
/-- Concrete integral producer in $\mathfrak{go}_2(\mathbb{Z})$: $(J_2, 0)$ is skew-symmetric. -/
theorem isSimilitudeLiePair_symplecticInt : IsSimilitudeLiePair 2 ℤ (symplecticMat2 ℤ, 0) := by
  rw [isSimilitudeLiePair_iff, transpose_symplecticMat2, add_neg_cancel, map_zero]
/-- Concrete rational producer in $\mathfrak{go}_2(\mathbb{Q})$ with nonzero multiplier $6$. -/
theorem isSimilitudeLiePair_pythagoreanRat : IsSimilitudeLiePair 2 ℚ (pythagoreanMat ℚ, 6) :=
  fin2_ext (by norm_num [pythagoreanMat, Matrix.scalar_apply, Function.swap])
    (by norm_num [pythagoreanMat, Matrix.scalar_apply, Function.swap])
    (by norm_num [pythagoreanMat, Matrix.scalar_apply, Function.swap])
    (by norm_num [pythagoreanMat, Matrix.scalar_apply, Function.swap])
/-- $+1$-eigenspace projector $\frac{1}{2}(p + d\theta_{n, R}(p))$ when $2 \in R^\times$. -/
def chtLiePlusProj (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (p : Matrix (Fin n) (Fin n) R × R) : Matrix (Fin n) (Fin n) R × R :=
  ⅟(2 : R) • (p + chtLieInvolution n R p)
/-- $-1$-eigenspace projector $\frac{1}{2}(p - d\theta_{n, R}(p))$ when $2 \in R^\times$. -/
def chtLieMinusProj (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (p : Matrix (Fin n) (Fin n) R × R) : Matrix (Fin n) (Fin n) R × R :=
  ⅟(2 : R) • (p - chtLieInvolution n R p)
/-- Skew-symmetric matrix projector $\frac{1}{2}(X - X^{\top})$ (`+1`-eigenspace on $\ker d\nu$). -/
def skewSymmPart (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := ⅟(2 : R) • (X - X.transpose)
/-- Symmetric matrix projector $\frac{1}{2}(X + X^{\top})$ (`-1`-eigenspace on $\ker d\nu$). -/
def symmPart (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := ⅟(2 : R) • (X + X.transpose)
/-- Concrete rational producer for `chtLiePlusProj`. -/
def samplePlusProjRat : Matrix (Fin 2) (Fin 2) ℚ × ℚ := chtLiePlusProj 2 ℚ (pythagoreanMat ℚ, 2)
/-- Concrete $2$-adic producer for `chtLiePlusProj`. -/
noncomputable def samplePlusProjPadic : Matrix (Fin 2) (Fin 2) ℚ_[2] × ℚ_[2] :=
  chtLiePlusProj 2 ℚ_[2] (pythagoreanMat ℚ_[2], 2)
/-- Concrete rational producer for `chtLieMinusProj`. -/
def sampleMinusProjRat : Matrix (Fin 2) (Fin 2) ℚ × ℚ := chtLieMinusProj 2 ℚ (pythagoreanMat ℚ, 2)
/-- Concrete $2$-adic producer for `chtLieMinusProj`. -/
noncomputable def sampleMinusProjPadic : Matrix (Fin 2) (Fin 2) ℚ_[2] × ℚ_[2] :=
  chtLieMinusProj 2 ℚ_[2] (pythagoreanMat ℚ_[2], 2)
/-- Concrete rational producer for `skewSymmPart`. -/
def sampleSkewSymmRat : Matrix (Fin 2) (Fin 2) ℚ := skewSymmPart 2 ℚ (pythagoreanMat ℚ)
/-- Concrete $2$-adic producer for `skewSymmPart`. -/
noncomputable def sampleSkewSymmPadic : Matrix (Fin 2) (Fin 2) ℚ_[2] :=
  skewSymmPart 2 ℚ_[2] (pythagoreanMat ℚ_[2])
/-- Concrete rational producer for `symmPart`. -/
def sampleSymmRat : Matrix (Fin 2) (Fin 2) ℚ := symmPart 2 ℚ (pythagoreanMat ℚ)
/-- Concrete $2$-adic producer for `symmPart`. -/
noncomputable def sampleSymmPadic : Matrix (Fin 2) (Fin 2) ℚ_[2] :=
  symmPart 2 ℚ_[2] (pythagoreanMat ℚ_[2])
/-- `chtLiePlusProj` lands in the $+1$-eigenspace of `chtLieInvolution`. -/
theorem chtLieInvolution_chtLiePlusProj (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (p : Matrix (Fin n) (Fin n) R × R) :
    chtLieInvolution n R (chtLiePlusProj n R p) = chtLiePlusProj n R p := by
  rw [chtLiePlusProj, chtLieInvolution_smul, chtLieInvolution_add, chtLieInvolution_apply_apply,
    add_comm]
/-- `chtLieMinusProj` lands in the $-1$-eigenspace of `chtLieInvolution`. -/
theorem chtLieInvolution_chtLieMinusProj (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (p : Matrix (Fin n) (Fin n) R × R) :
    chtLieInvolution n R (chtLieMinusProj n R p) = -chtLieMinusProj n R p := by
  rw [chtLieMinusProj, chtLieInvolution_smul, chtLieInvolution_sub, chtLieInvolution_apply_apply,
    ← smul_neg, neg_sub]
/-- Exact $+1 / -1$ eigenspace sum decomposition on $\mathfrak{g}_n^0(R)$ when $2 \in R^\times$. -/
theorem chtLiePlusProj_add_chtLieMinusProj (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (p : Matrix (Fin n) (Fin n) R × R) : chtLiePlusProj n R p + chtLieMinusProj n R p = p := by
  rw [chtLiePlusProj, chtLieMinusProj, ← smul_add, add_add_sub_cancel, ← two_smul R p,
    smul_smul, invOf_mul_self, one_smul]
/-- Uniqueness of the $\pm 1$-eigenspace decomposition for `chtLieInvolution` ($2 \in R^\times$). -/
theorem eq_chtLieProj_of_eigen_decomp (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    {p pPlus pMinus : Matrix (Fin n) (Fin n) R × R}
    (hPlus : chtLieInvolution n R pPlus = pPlus) (hMinus : chtLieInvolution n R pMinus = -pMinus)
    (hSum : pPlus + pMinus = p) :
    pPlus = chtLiePlusProj n R p ∧ pMinus = chtLieMinusProj n R p := by
  have hImg : chtLieInvolution n R p = pPlus - pMinus := by
    rw [← hSum, chtLieInvolution_add, hPlus, hMinus, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [chtLiePlusProj, hImg, ← hSum, add_assoc, add_sub_cancel, ← two_smul R pPlus, smul_smul,
      invOf_mul_self, one_smul]
  · rw [chtLieMinusProj, hImg, ← hSum, add_sub_sub_cancel, ← two_smul R pMinus, smul_smul,
      invOf_mul_self, one_smul]
/-- Characterization of $-1$-eigenvectors when $2 \in R^\times$:
$d\theta_{n, R}(X, a) = -(X, a) \iff X^{\top} = X \wedge a = 0$. -/
theorem chtLieInvolution_eq_neg_self_iff (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (X : Matrix (Fin n) (Fin n) R) (a : R) :
    chtLieInvolution n R (X, a) = -(X, a) ↔ X.transpose = X ∧ a = 0 := by
  rw [chtLieInvolution_mk, Prod.neg_mk, Prod.mk.injEq]
  refine ⟨fun ⟨hX, ha⟩ ↦ ?_, fun ⟨hX, ha⟩ ↦ ?_⟩
  · have haTwo : (2 : R) * a = 0 := by
      calc
        (2 : R) * a = a + a := two_mul a
        _ = -a + a := by nth_rw 1 [ha]
        _ = 0 := neg_add_cancel a
    have haZero : a = 0 := by
      calc
        a = ⅟(2 : R) * ((2 : R) * a) := by rw [← mul_assoc, invOf_mul_self, one_mul]
        _ = 0 := by rw [haTwo, mul_zero]
    rw [haZero, map_zero, zero_sub, neg_inj] at hX
    exact ⟨hX, haZero⟩
  · rw [ha, map_zero, zero_sub, hX, neg_zero]
    exact ⟨rfl, rfl⟩
/-- On $\ker(d\nu)$, `chtLiePlusProj` and `chtLieMinusProj` project onto `(skewSymmPart, 0)` and
`(symmPart, 0)`. -/
theorem chtLieProj_zero_right (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (X : Matrix (Fin n) (Fin n) R) : chtLiePlusProj n R (X, 0) = (skewSymmPart n R X, 0) ∧
      chtLieMinusProj n R (X, 0) = (symmPart n R X, 0) := by
  refine ⟨?_, ?_⟩
  · rw [chtLiePlusProj, chtLieInvolution_zero_right, Prod.mk_add_mk, add_zero, Prod.smul_mk,
      smul_zero, ← sub_eq_add_neg, skewSymmPart]
  · rw [chtLieMinusProj, chtLieInvolution_zero_right, Prod.mk_sub_mk, sub_neg_eq_add, sub_zero,
      Prod.smul_mk, smul_zero, symmPart]
/-- `skewSymmPart n R X` is skew-symmetric and $+1$-fixed on $\ker(d\nu)$. -/
theorem skewSymmPart_transpose_and_lieFixed (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (X : Matrix (Fin n) (Fin n) R) : (skewSymmPart n R X).transpose = -skewSymmPart n R X ∧
      chtLieInvolution n R (skewSymmPart n R X, 0) = (skewSymmPart n R X, 0) := by
  have hT : (skewSymmPart n R X).transpose = -skewSymmPart n R X := by
    rw [skewSymmPart, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
      ← smul_neg, neg_sub]
  refine ⟨hT, ?_⟩
  rw [chtLieInvolution_zero_right, hT, neg_neg]
/-- `symmPart n R X` is symmetric and $-1$-anti-fixed on $\ker(d\nu)$. -/
theorem symmPart_transpose_and_lieAntiFixed (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (X : Matrix (Fin n) (Fin n) R) : (symmPart n R X).transpose = symmPart n R X ∧
      chtLieInvolution n R (symmPart n R X, 0) = -(symmPart n R X, 0) := by
  have hT : (symmPart n R X).transpose = symmPart n R X := by
    rw [symmPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  refine ⟨hT, ?_⟩
  rw [chtLieInvolution_zero_right, hT, Prod.neg_mk, neg_zero]
/-- Exact matrix decomposition $X = \frac{1}{2}(X - X^{\top}) + \frac{1}{2}(X + X^{\top})$. -/
theorem skewSymmPart_add_symmPart (n : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (X : Matrix (Fin n) (Fin n) R) : skewSymmPart n R X + symmPart n R X = X := by
  have h := congr_arg Prod.fst (chtLiePlusProj_add_chtLieMinusProj n R (X, 0))
  rw [(chtLieProj_zero_right n R X).1, (chtLieProj_zero_right n R X).2] at h
  exact h
/-- Symmetric Lie algebra $\mathbb{Z}/2\mathbb{Z}$-grading of $\mathfrak{g}_n^0(R)$. -/
theorem chtLieInvolution_lie_grading (n : ℕ) (R : Type*) [CommRing R]
    {p q : Matrix (Fin n) (Fin n) R × R} (hq : chtLieInvolution n R q = -q) :
    (chtLieInvolution n R p = p → chtLieInvolution n R ⁅p, q⁆ = -⁅p, q⁆) ∧
      (chtLieInvolution n R p = -p → chtLieInvolution n R ⁅p, q⁆ = ⁅p, q⁆) :=
  ⟨fun hp ↦ by rw [chtLieInvolution_lie, hp, hq, lie_neg],
   fun hp ↦ by rw [chtLieInvolution_lie, hp, hq, neg_lie, lie_neg, neg_neg]⟩

/-! ### 5. Sharpness Counterexamples and Unconditional Joint Non-Vacuity Witness -/

/-- Naive matrix inversion `(g, μ) ↦ (g⁻¹, μ)` on $\mathrm{GL}_n(R) \times R^\times$. -/
def naiveInvPair (n : ℕ) (R : Type*) [CommRing R]
    (p : GeneralLinearGroup (Fin n) R × Rˣ) : GeneralLinearGroup (Fin n) R × Rˣ := (p.1⁻¹, p.2)
@[scoped simp] theorem naiveInvPair_fst (n : ℕ) (R : Type*) [CommRing R]
    (p : GeneralLinearGroup (Fin n) R × Rˣ) : (naiveInvPair n R p).1 = p.1⁻¹ := rfl
@[scoped simp] theorem naiveInvPair_snd (n : ℕ) (R : Type*) [CommRing R]
    (p : GeneralLinearGroup (Fin n) R × Rˣ) : (naiveInvPair n R p).2 = p.2 := rfl
/-- Unipotent upper shear matrix $I_2 + E_{0, 1} \in \mathrm{GL}_2(\mathbb{Z})$. -/
def upperShearGL2Int : GeneralLinearGroup (Fin 2) ℤ :=
  SpecialLinearGroup.toGL ⟨Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 1, by
      rw [Matrix.det_fin_two]
      rfl⟩
/-- Unipotent lower shear matrix $I_2 + E_{1, 0} \in \mathrm{GL}_2(\mathbb{Z})$. -/
def lowerShearGL2Int : GeneralLinearGroup (Fin 2) ℤ :=
  SpecialLinearGroup.toGL ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 1, by
      rw [Matrix.det_fin_two]
      rfl⟩
/-- Concrete upper-shear producer for `naiveInvPair`. -/
def sampleNaiveInvUpperInt : GeneralLinearGroup (Fin 2) ℤ × ℤˣ :=
  naiveInvPair 2 ℤ (upperShearGL2Int, 1)
/-- Concrete lower-shear producer for `naiveInvPair`. -/
def sampleNaiveInvLowerInt : GeneralLinearGroup (Fin 2) ℤ × ℤˣ :=
  naiveInvPair 2 ℤ (lowerShearGL2Int, -1)
/-- Sharpness counterexample: naive matrix inversion `(g, μ) ↦ (g⁻¹, μ)` is NOT a multiplicative
homomorphism on $\mathrm{GL}_2(\mathbb{Z}) \times \mathbb{Z}^\times$. -/
theorem not_forall_mul_naiveInv : ¬ ∀ x y : GeneralLinearGroup (Fin 2) ℤ × ℤˣ,
      naiveInvPair 2 ℤ (x * y) = naiveInvPair 2 ℤ x * naiveInvPair 2 ℤ y := by
  intro hMul
  have hInvEq : (upperShearGL2Int * lowerShearGL2Int)⁻¹ =
      upperShearGL2Int⁻¹ * lowerShearGL2Int⁻¹ :=
    congr_arg Prod.fst (hMul (upperShearGL2Int, 1) (lowerShearGL2Int, 1))
  have hComm : upperShearGL2Int * lowerShearGL2Int = lowerShearGL2Int * upperShearGL2Int := by
    simpa only [inv_inv, mul_inv_rev] using congr_arg Inv.inv hInvEq
  have hMat : (upperShearGL2Int * lowerShearGL2Int).1 =
      (lowerShearGL2Int * upperShearGL2Int).1 := congr_arg Units.val hComm
  have h00 := congr_fun (congr_fun hMat 0) 0
  have hL : (upperShearGL2Int * lowerShearGL2Int).1 0 0 = 2 := by
    simp [upperShearGL2Int, lowerShearGL2Int, SpecialLinearGroup.toGL, Matrix.mul_apply]
  have hR : (lowerShearGL2Int * upperShearGL2Int).1 0 0 = 1 := by
    simp [upperShearGL2Int, lowerShearGL2Int, SpecialLinearGroup.toGL, Matrix.mul_apply]
  rw [hL, hR] at h00
  omega
/-- Rank-$1$ contrast: `naiveInvPair 1 R` IS multiplicative since $\mathrm{GL}_1(R)$ is abelian. -/
theorem naiveInvPair_one_mul (R : Type*) [CommRing R] (x y : GeneralLinearGroup (Fin 1) R × Rˣ) :
    naiveInvPair 1 R (x * y) = naiveInvPair 1 R x * naiveInvPair 1 R y := by
  refine Prod.ext (Units.ext ?_) rfl
  ext i j
  fin_cases i
  fin_cases j
  change ((y.1⁻¹ * x.1⁻¹).1) 0 0 = ((x.1⁻¹ * y.1⁻¹).1) 0 0
  simp only [GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  exact mul_comm _ _
/-- Untwisted contragredient `(g, μ) ↦ ((gᵀ)⁻¹, μ)` on $\mathrm{GL}_n(R) \times R^\times$. -/
def untwistedContragredientPair (n : ℕ) (R : Type*) [CommRing R] :
    (GeneralLinearGroup (Fin n) R × Rˣ) ≃* (GeneralLinearGroup (Fin n) R × Rˣ) :=
  (contragredientAut n R).prodCongr (MulEquiv.refl Rˣ)
@[scoped simp] theorem untwistedContragredientPair_fst (n : ℕ) (R : Type*) [CommRing R]
    (p : GeneralLinearGroup (Fin n) R × Rˣ) :
    (untwistedContragredientPair n R p).1 = contragredientAut n R p.1 := rfl
@[scoped simp] theorem untwistedContragredientPair_snd (n : ℕ) (R : Type*) [CommRing R]
    (p : GeneralLinearGroup (Fin n) R × Rˣ) : (untwistedContragredientPair n R p).2 = p.2 := rfl
/-- Concrete integral producer for `untwistedContragredientPair`. -/
def sampleUntwistedInt : GeneralLinearGroup (Fin 2) ℤ × ℤˣ :=
  untwistedContragredientPair 2 ℤ (upperShearGL2Int, -1)
/-- Concrete rational producer for `untwistedContragredientPair`. -/
def sampleUntwistedRat : GeneralLinearGroup (Fin 2) ℚ × ℚˣ :=
  untwistedContragredientPair 2 ℚ pythagoreanSimilitudeRat
/-- When $0 < n$, `untwistedContragredientPair` fixes `(c I_n, c²)` if and only if $c^2 = 1$. -/
theorem untwistedContragredientPair_scalarSimilitude_eq_self_iff {n : ℕ} (hn : 0 < n)
    (R : Type*) [CommRing R] (c : Rˣ) :
    untwistedContragredientPair n R (scalarUnitEmb n R c, c ^ 2) =
      (scalarUnitEmb n R c, c ^ 2) ↔ c ^ 2 = 1 := by
  rw [Prod.ext_iff, untwistedContragredientPair_fst, untwistedContragredientPair_snd,
    and_iff_left rfl, contragredientAut_scalarUnitEmb, scalarUnitEmb_inj hn, sq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      c * c = c⁻¹ * c := by nth_rw 1 [← h]
      _ = 1 := inv_mul_cancel c
  · calc
      c⁻¹ = c⁻¹ * (c * c) := by rw [h, mul_one]
      _ = c := by rw [← mul_assoc, inv_mul_cancel, one_mul]
/-- Whenever $0 < n$ and $c^2 \neq 1$, omitting the $\mu$-twist fails to fix `(c I_n, c²)`. -/
theorem untwistedContragredientPair_ne_self_of_sq_ne_one {n : ℕ} (hn : 0 < n)
    {R : Type*} [CommRing R] {c : Rˣ} (hc : c ^ 2 ≠ 1) :
    chtOuterAut n R (scalarUnitEmb n R c, c ^ 2) = (scalarUnitEmb n R c, c ^ 2) ∧
      untwistedContragredientPair n R (scalarUnitEmb n R c, c ^ 2) ≠ (scalarUnitEmb n R c, c ^ 2) :=
  ⟨(chtOuterAut_eq_self_iff n R _).mpr (isSimilitudeOrthogonalPair_scalarUnitEmb_sq n R c),
   mt (untwistedContragredientPair_scalarSimilitude_eq_self_iff hn R c).mp hc⟩
/-- Over $\mathbb{Q}$, `untwistedContragredientPair n ℚ` fails at $c = 2$ for every $0 < n$. -/
theorem not_forall_untwistedContragredientPair_fix_scalarSimilitude {n : ℕ} (hn : 0 < n) :
    ¬ ∀ c : ℚˣ, untwistedContragredientPair n ℚ (scalarUnitEmb n ℚ c, c ^ 2) =
        (scalarUnitEmb n ℚ c, c ^ 2) := by
  intro hAll
  let c₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have hc₂ : c₂ ^ 2 ≠ 1 := by
    intro hEq
    have hVal : ((c₂ ^ 2 : ℚˣ) : ℚ) = ((1 : ℚˣ) : ℚ) := congr_arg Units.val hEq
    norm_num [c₂] at hVal
  exact (untwistedContragredientPair_ne_self_of_sq_ne_one hn hc₂).2 (hAll c₂)
/-- Characteristic-$2$ sharpness: over $\mathbb{Z}/2\mathbb{Z}$, $(E_{0, 1}, 0)$ admits no
$\pm 1$-eigenspace decomposition under `chtLieInvolution`. -/
theorem not_forall_lie_eigen_decomp_zmod2 : ¬ ∀ p : Matrix (Fin 2) (Fin 2) (ZMod 2) × ZMod 2,
      ∃ pPlus pMinus : Matrix (Fin 2) (Fin 2) (ZMod 2) × ZMod 2,
        chtLieInvolution 2 (ZMod 2) pPlus = pPlus ∧
          chtLieInvolution 2 (ZMod 2) pMinus = -pMinus ∧ pPlus + pMinus = p := by
  intro hDecomp
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  obtain ⟨pPlus, pMinus, hPlus, hMinus, hSum⟩ := hDecomp (E01, 0)
  have hChar2 : ∀ z : ZMod 2, -z = z := by decide
  have hPlus01 : pPlus.1 0 1 = pPlus.1 1 0 := by
    have hEntry := congr_fun (congr_fun (congr_arg Prod.fst hPlus) 0) 1
    have hOff : Matrix.scalar (Fin 2) pPlus.2 0 1 = 0 := by simp [Matrix.scalar_apply]
    simp only [chtLieInvolution_fst, Matrix.sub_apply, hOff, zero_sub, Matrix.transpose_apply,
      hChar2] at hEntry
    exact hEntry.symm
  have hMinus01 : pMinus.1 0 1 = pMinus.1 1 0 := by
    have hEntry := congr_fun (congr_fun (congr_arg Prod.fst hMinus) 0) 1
    have hOff : Matrix.scalar (Fin 2) pMinus.2 0 1 = 0 := by simp [Matrix.scalar_apply]
    simp only [chtLieInvolution_fst, Prod.fst_neg, Matrix.sub_apply, Matrix.neg_apply, hOff,
      zero_sub, Matrix.transpose_apply, hChar2] at hEntry
    exact hEntry.symm
  have hSum01 := congr_fun (congr_fun (congr_arg Prod.fst hSum) 0) 1
  have hSum10 := congr_fun (congr_fun (congr_arg Prod.fst hSum) 1) 0
  simp only [Prod.fst_add, Matrix.add_apply] at hSum01 hSum10
  rw [hPlus01, hMinus01, hSum10] at hSum01
  have hE01 : E01 0 1 = 1 := by simp [E01]
  have hE10 : E01 1 0 = 0 := by simp [E01]
  rw [hE01, hE10] at hSum01
  exact zero_ne_one hSum01
/-- Joint unconditional non-vacuity theorem exhibiting non-scalar elements of
$\mathrm{GO}_2(\mathbb{Q})$, $\mathrm{GO}_2(\mathbb{Z}_2)$, and $\mathrm{GO}_3(\mathbb{Q})$,
non-commuting Lie elements in $\mathfrak{g}_2^0(\mathbb{Q})$, non-multiplicativity of
`naiveInvPair 2 ℤ`, and failure of `untwistedContragredientPair 2 ℚ` on scalar similitudes. -/
theorem exists_contragredientInvolution_witness : (∃ g₂ : GeneralLinearGroup (Fin 2) ℚ, ∃ μ₂ : ℚˣ,
      μ₂ ≠ 1 ∧ g₂ ∉ (scalarUnitEmb 2 ℚ).range ∧ chtOuterAut 2 ℚ (g₂, μ₂) = (g₂, μ₂) ∧
        (chtOuterAut 2 ℚ (g₂, g₂.det)).1 = symplecticJ2 ℚ * g₂ * (symplecticJ2 ℚ)⁻¹) ∧
    (∃ pPadic : GeneralLinearGroup (Fin 2) ℤ_[2] × ℤ_[2]ˣ,
      pPadic.2 ≠ 1 ∧ IsSimilitudeOrthogonalPair 2 ℤ_[2] pPadic) ∧
    (∃ p₃ : GeneralLinearGroup (Fin 3) ℚ × ℚˣ, p₃.2 ≠ 1 ∧ IsSimilitudeOrthogonalPair 3 ℚ p₃) ∧
    (∃ X Y : Matrix (Fin 2) (Fin 2) ℚ × ℚ, ⁅X, Y⁆ ≠ 0 ∧
        chtLieInvolution 2 ℚ ⁅X, Y⁆ = ⁅chtLieInvolution 2 ℚ X, chtLieInvolution 2 ℚ Y⁆ ∧
        chtLiePlusProj 2 ℚ X + chtLieMinusProj 2 ℚ X = X) ∧
    (∃ u v : GeneralLinearGroup (Fin 2) ℤ × ℤˣ,
      naiveInvPair 2 ℤ (u * v) ≠ naiveInvPair 2 ℤ u * naiveInvPair 2 ℤ v) ∧ (∃ c : ℚˣ,
      chtOuterAut 2 ℚ (scalarUnitEmb 2 ℚ c, c ^ 2) = (scalarUnitEmb 2 ℚ c, c ^ 2) ∧
        untwistedContragredientPair 2 ℚ (scalarUnitEmb 2 ℚ c, c ^ 2) ≠
          (scalarUnitEmb 2 ℚ c, c ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨pythagoreanSimilitudeRat.1, pythagoreanSimilitudeRat.2, ?_, ?_, ?_,
      chtOuterAut_two_det_eq_conj ℚ pythagoreanSimilitudeRat.1⟩
    · intro hEq
      have hVal : (pythagoreanSimilitudeRat.2 : ℚ) = 1 := congr_arg Units.val hEq
      norm_num [pythagoreanSimilitudeRat, mkSimilitudePair] at hVal
    · rintro ⟨μ, hμ⟩
      have hMat : (scalarUnitEmb 2 ℚ μ).1 = pythagoreanSimilitudeRat.1.1 := congr_arg Units.val hμ
      have h01 := congr_fun (congr_fun hMat 0) 1
      have hZero : (scalarUnitEmb 2 ℚ μ).1 0 1 = 0 := by simp [scalarUnitEmb_entry]
      have hFour : pythagoreanSimilitudeRat.1.1 0 1 = 4 := by
        simp [pythagoreanSimilitudeRat, mkSimilitudePair, pythagoreanMat]
      rw [hZero, hFour] at h01
      norm_num at h01
    · exact (chtOuterAut_eq_self_iff 2 ℚ pythagoreanSimilitudeRat).mpr
        isSimilitudeOrthogonalPair_pythagoreanRat
  · refine ⟨pythagoreanSimilitudePadic, ?_, isSimilitudeOrthogonalPair_pythagoreanPadic⟩
    intro hEq
    have hCast : ((25 : ℤ) : ℤ_[2]) = ((1 : ℤ) : ℤ_[2]) := by
      simpa only [pythagoreanSimilitudePadic, mkSimilitudePair, IsUnit.unit_spec, Units.val_one,
        Int.cast_one] using Units.ext_iff.mp hEq
    have hInt : (25 : ℤ) = 1 := Int.cast_inj.mp hCast
    omega
  · refine ⟨eulerRodriguesSimilitudeRat, ?_, isSimilitudeOrthogonalPair_eulerRodriguesRat⟩
    intro hEq
    have hVal : (eulerRodriguesSimilitudeRat.2 : ℚ) = 1 := congr_arg Units.val hEq
    norm_num [eulerRodriguesSimilitudeRat, mkSimilitudePair] at hVal
  · let X0 : Matrix (Fin 2) (Fin 2) ℚ × ℚ := (symplecticMat2 ℚ, 1)
    let Y0 : Matrix (Fin 2) (Fin 2) ℚ × ℚ :=
      (Matrix.of (fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0), 0)
    refine ⟨X0, Y0, ?_, chtLieInvolution_lie 2 ℚ X0 Y0, chtLiePlusProj_add_chtLieMinusProj 2 ℚ X0⟩
    intro hZero
    have h10 : ⁅X0, Y0⁆.1 1 0 = 0 := congr_fun (congr_fun (congr_arg Prod.fst hZero) 1) 0
    rw [connectedLie_bracket_mk] at h10
    dsimp only at h10
    have hVal : ((symplecticMat2 ℚ * Y0.1 - Y0.1 * symplecticMat2 ℚ) 1 0 : ℚ) = -1 := by
      simp [Y0, Matrix.mul_apply]
    rw [hVal] at h10
    norm_num at h10
  · by_contra hAll
    push Not at hAll
    exact not_forall_mul_naiveInv fun u v ↦ hAll u v
  · let c₂ : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    have hc₂ : c₂ ^ 2 ≠ 1 := by
      intro hEq
      have hVal : ((c₂ ^ 2 : ℚˣ) : ℚ) = 1 := congr_arg Units.val hEq
      norm_num [c₂] at hVal
    exact ⟨c₂, untwistedContragredientPair_ne_self_of_sq_ne_one (by decide : 0 < 2) hc₂⟩

end GaloisRepresentations.DisconnectedPolarizedGroup.ContragredientInvolution
