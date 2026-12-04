module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic

/-!
# Seesaw Duality Between Unitary Fourier-Jacobi and Codimension-One Bessel Branching

Unitary seesaw dual pairs, split Hermitian/skew-Hermitian Weil polarizations, Howe big-theta
coinvariant quotients, seesaw reciprocity between equal-rank skew-Hermitian Fourier-Jacobi and
codimension-one Hermitian Bessel branching models, hyperbolic unipotent stage descent, concrete
rank-at-least-two ground realizations over `ℚ` and `ℂ`, and sharpness obstructions.

## References
* W. T. Gan, B. H. Gross, and D. Prasad (2012), *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346, Soc. Math. France, 1–109, Sections 15–16 and Conjectures 17.1–17.3.
* W. T. Gan and A. Ichino (2016), *The Gross-Prasad conjecture and local theta correspondence*,
  Invent. Math. 206, 705–799, Theorems 1.1 and 1.3, and Section 3.
-/
@[expose] public section
namespace RepresentationTheory.PAdicGroups.SeesawBranchDual
open scoped Matrix TensorProduct Kronecker
open Module
/-! ## 1. Orthogonal-Line Hermitian Splits and Unitary Seesaw Dual Pairs -/
/-- Orthogonal-line extension `diag(H', δ₀)` on `Fin (n + 1)` modeling `V = V' ⊥ E · e₀`. -/
def splitHermitianGram {n : ℕ} {E : Type*} [Zero E] (H' : Matrix (Fin n) (Fin n) E) (δ₀ : E) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
  Fin.lastCases (Fin.lastCases δ₀ (fun _ => 0)) (fun i => Fin.lastCases 0 (fun j => H' i j))
/-- Top-left hyperplane entries of `splitHermitianGram` recover `H'`. -/
@[scoped simp] theorem splitHermitianGram_cast_cast {n : ℕ} {E : Type*} [Zero E]
    (H' : Matrix (Fin n) (Fin n) E) (δ₀ : E) (i j : Fin n) :
    splitHermitianGram H' δ₀ i.castSucc j.castSucc = H' i j := by simp [splitHermitianGram]
/-- Orthogonal-line entry of `splitHermitianGram` at `(Fin.last n, Fin.last n)`. -/
@[scoped simp] theorem splitHermitianGram_last_last {n : ℕ} {E : Type*} [Zero E]
    (H' : Matrix (Fin n) (Fin n) E) (δ₀ : E) :
    splitHermitianGram H' δ₀ (Fin.last n) (Fin.last n) = δ₀ := by simp [splitHermitianGram]
@[scoped simp] private theorem splitHermitianGram_cast_last {n : ℕ} {E : Type*} [Zero E]
    (H' : Matrix (Fin n) (Fin n) E) (δ₀ : E) (i : Fin n) :
    splitHermitianGram H' δ₀ i.castSucc (Fin.last n) = 0 := by simp [splitHermitianGram]
@[scoped simp] private theorem splitHermitianGram_last_cast {n : ℕ} {E : Type*} [Zero E]
    (H' : Matrix (Fin n) (Fin n) E) (δ₀ : E) (j : Fin n) :
    splitHermitianGram H' δ₀ (Fin.last n) j.castSucc = 0 := by simp [splitHermitianGram]
/-- Conjugate transpose commutes with `splitHermitianGram`. -/
theorem splitHermitianGram_conjTranspose {n : ℕ} {E : Type*} [AddMonoid E] [StarAddMonoid E]
    (H' : Matrix (Fin n) (Fin n) E) (δ₀ : E) :
    (splitHermitianGram H' δ₀)ᴴ = splitHermitianGram H'ᴴ (star δ₀) := Matrix.ext fun i j => by
  refine Fin.lastCases (Fin.lastCases ?_ fun _ => ?_) (fun _ => Fin.lastCases ?_ fun _ => ?_) i j
  all_goals simp [Matrix.conjTranspose_apply]
/-- Block-diagonal multiplication law for `splitHermitianGram`. -/
theorem splitHermitianGram_mul {n : ℕ} {E : Type*} [NonUnitalNonAssocSemiring E]
    (A₁ A₂ : Matrix (Fin n) (Fin n) E) (d₁ d₂ : E) :
    splitHermitianGram A₁ d₁ * splitHermitianGram A₂ d₂ =
      splitHermitianGram (A₁ * A₂) (d₁ * d₂) := Matrix.ext fun i j => by
  refine Fin.lastCases (Fin.lastCases ?_ fun _ => ?_) (fun _ => Fin.lastCases ?_ fun _ => ?_) i j
  all_goals rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  all_goals simp [Matrix.mul_apply]
/-- Determinant factorization `det(diag(H', δ₀)) = det(H') * δ₀`. -/
theorem splitHermitianGram_det {n : ℕ} {E : Type*} [CommRing E]
    (H' : Matrix (Fin n) (Fin n) E) (δ₀ : E) : (splitHermitianGram H' δ₀).det = H'.det * δ₀ := by
  rw [Matrix.det_succ_row (splitHermitianGram H' δ₀) (Fin.last n), Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun _ _ => by simp, zero_add,
    show (splitHermitianGram H' δ₀).submatrix (Fin.last n).succAbove (Fin.last n).succAbove = H'
      from Matrix.ext fun _ _ => by simp [Fin.succAbove_last]]
  have hsign : (-1 : E) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hsign, one_mul, splitHermitianGram_last_last, mul_comm]
/-- Nondegenerate Hermitian Gram matrix predicate (`Hᴴ = H` with invertible determinant). -/
def IsHermitianGram {ι E : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] [StarRing E]
    (H : Matrix ι ι E) : Prop := Hᴴ = H ∧ IsUnit H.det
/-- Nondegenerate skew-Hermitian Gram matrix predicate (`Jᴴ = -J` with invertible determinant). -/
def IsSkewHermitianGram {ι E : Type*} [Fintype ι] [DecidableEq ι] [CommRing E] [StarRing E]
    (J : Matrix ι ι E) : Prop := Jᴴ = -J ∧ IsUnit J.det
/-- Unitary or skew-unitary isometry predicate `gᴴ * Gram * g = Gram`. -/
def IsUnitaryIsometry {ι E : Type*} [Fintype ι] [CommRing E] [StarRing E]
    (Gram g : Matrix ι ι E) : Prop := gᴴ * Gram * g = Gram
/-- Distinguished anisotropic basis vector `e₀ = e_{last}` in `Fin (n + 1) → E`. -/
def anisotropicLineVec (n : ℕ) (E : Type*) [Zero E] [One E] : Fin (n + 1) → E :=
  Pi.single (Fin.last n) 1
/-- Stabilizer embedding `U(V') ↪ U(V)` sending `g'` to `diag(g', 1)`. -/
def stabilizerEmbed {n : ℕ} {E : Type*} [Zero E] [One E] (g' : Matrix (Fin n) (Fin n) E) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) E := splitHermitianGram g' 1
/-- Restriction to the top-left hyperplane block `Fin n × Fin n`. -/
def restrictSubblock {n : ℕ} {E : Type*} (g : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    Matrix (Fin n) (Fin n) E := fun i j => g i.castSucc j.castSucc
/-- Pure-data seesaw split storing `subGram`, `lineNorm`, and `skewGram`. -/
structure SeesawOrthogonalSplit (n m : ℕ) (E : Type*) where
  /-- Hyperplane Hermitian Gram matrix on `V' ≅ E^n`. -/
  subGram : Matrix (Fin n) (Fin n) E
  /-- Norm `<e₀, e₀>_V = δ₀` of the orthogonal complement line `E · e₀`. -/
  lineNorm : E
  /-- Skew-Hermitian Gram matrix on `W ≅ E^m`. -/
  skewGram : Matrix (Fin m) (Fin m) E
section UnitarySplit
variable {n m : ℕ} {E : Type*} [CommRing E]
/-- Orthogonal-line extension preserves nondegenerate Hermitian Gram structure. -/
theorem splitHermitianGram_isHermitianGram [StarRing E] {H' : Matrix (Fin n) (Fin n) E} {δ₀ : E}
    (hH' : IsHermitianGram H') (hstar : star δ₀ = δ₀) (hunit : IsUnit δ₀) :
    IsHermitianGram (splitHermitianGram H' δ₀) :=
  ⟨by rw [splitHermitianGram_conjTranspose, hH'.1, hstar],
    (splitHermitianGram_det H' δ₀).symm ▸ hH'.2.mul hunit⟩
/-- Unitary isometries of a fixed Gram matrix are closed under matrix multiplication. -/
theorem mul_isUnitaryIsometry [StarRing E] {ι : Type*} [Fintype ι]
    {Gram g₁ g₂ : Matrix ι ι E} (hg₁ : IsUnitaryIsometry Gram g₁)
    (hg₂ : IsUnitaryIsometry Gram g₂) : IsUnitaryIsometry Gram (g₁ * g₂) := by
  unfold IsUnitaryIsometry at hg₁ hg₂ ⊢
  calc (g₁ * g₂)ᴴ * Gram * (g₁ * g₂) = g₂ᴴ * (g₁ᴴ * Gram * g₁) * g₂ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = g₂ᴴ * Gram * g₂ := by rw [hg₁]
    _ = Gram := hg₂
/-- Every unitary isometry of a nondegenerate Gram matrix has unit determinant. -/
theorem isUnit_det_of_isUnitaryIsometry [StarRing E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Gram g : Matrix ι ι E} (hdet : IsUnit Gram.det) (hg : IsUnitaryIsometry Gram g) :
    IsUnit g.det := by
  have hmul : (gᴴ * Gram * g).det = Gram.det := congrArg Matrix.det hg
  rcases hdet with ⟨u, hu⟩
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, ← hu] at hmul
  refine isUnit_iff_exists_inv.mpr ⟨star g.det, ?_⟩
  calc g.det * star g.det = (g.det * star g.det) * ((u : E) * (↑(Inv.inv u) : E)) := by
        rw [u.mul_inv, mul_one]
    _ = (star g.det * (u : E) * g.det) * (↑(Inv.inv u) : E) := by ring
    _ = 1 := by rw [hmul, u.mul_inv]
/-- Every embedded matrix `stabilizerEmbed g'` fixes the anisotropic line vector `e₀`. -/
theorem stabilizerEmbed_fixes_lineVec (g' : Matrix (Fin n) (Fin n) E) :
    stabilizerEmbed g' *ᵥ anisotropicLineVec n E = anisotropicLineVec n E := funext fun i => by
  refine Fin.lastCases ?_ (fun _ => ?_) i
  all_goals rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  all_goals simp [stabilizerEmbed, anisotropicLineVec]
/-- `stabilizerEmbed g'` is a unitary isometry of `diag(H', δ₀)` iff `g'` preserves `H'`. -/
theorem stabilizerEmbed_isometry_iff [StarRing E] (H' : Matrix (Fin n) (Fin n) E) (δ₀ : E)
    (g' : Matrix (Fin n) (Fin n) E) :
    IsUnitaryIsometry (splitHermitianGram H' δ₀) (stabilizerEmbed g') ↔
      IsUnitaryIsometry H' g' := by
  unfold IsUnitaryIsometry stabilizerEmbed
  rw [splitHermitianGram_conjTranspose, star_one, splitHermitianGram_mul,
    splitHermitianGram_mul, one_mul, mul_one]
  exact ⟨fun h => Matrix.ext fun i j => by simpa using congrFun (congrFun h i.castSucc) j.castSucc,
    fun h => by rw [h]⟩
/-- Exact characterization `Stab_{U(V)}(e₀) = U(V')` for invertible `δ₀`. -/
theorem stabilizer_of_lineVec_eq_embed [StarRing E] {H' : Matrix (Fin n) (Fin n) E} {δ₀ : E}
    {g : Matrix (Fin (n + 1)) (Fin (n + 1)) E} (hδ : IsUnit δ₀)
    (hg : IsUnitaryIsometry (splitHermitianGram H' δ₀) g)
    (hfix : g *ᵥ anisotropicLineVec n E = anisotropicLineVec n E) :
    g = stabilizerEmbed (restrictSubblock g) ∧ IsUnitaryIsometry H' (restrictSubblock g) := by
  have hcol_cast : ∀ i : Fin n, g i.castSucc (Fin.last n) = 0 := fun i => by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, anisotropicLineVec] using
      congrFun hfix i.castSucc
  have hcol_last : g (Fin.last n) (Fin.last n) = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, anisotropicLineVec] using
      congrFun hfix (Fin.last n)
  have hrow : ∀ j : Fin n, g (Fin.last n) j.castSucc = 0 := fun j => by
    have hij := congrFun (congrFun hg (Fin.last n)) j.castSucc
    rw [splitHermitianGram_last_cast, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_castSucc,
      Finset.sum_eq_zero fun x _ => by simp [Matrix.conjTranspose_apply, hcol_cast x],
      zero_add] at hij
    have hlast : (splitHermitianGram H' δ₀ * g) (Fin.last n) j.castSucc =
        δ₀ * g (Fin.last n) j.castSucc := by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp
    rw [hlast, Matrix.conjTranspose_apply, hcol_last, star_one, one_mul] at hij
    rcases hδ with ⟨u, rfl⟩
    exact u.mul_right_inj.mp (by simpa using hij)
  have heq : g = stabilizerEmbed (restrictSubblock g) := Matrix.ext fun i j =>
    Fin.lastCases (Fin.lastCases (by simp [stabilizerEmbed, hcol_last])
      (fun j' => by simp [stabilizerEmbed, hrow j']) j)
      (fun i' => Fin.lastCases (by simp [stabilizerEmbed, hcol_cast i'])
        (fun _ => by simp [stabilizerEmbed, restrictSubblock]) j) i
  exact ⟨heq, (stabilizerEmbed_isometry_iff H' δ₀ (restrictSubblock g)).mp (heq ▸ hg)⟩
/-- Admissibility predicate for `SeesawOrthogonalSplit`, exercising all three fields. -/
def IsAdmissibleSeesawSplit [StarRing E] (S : SeesawOrthogonalSplit n m E) : Prop :=
  IsHermitianGram S.subGram ∧ star S.lineNorm = S.lineNorm ∧
    IsUnit S.lineNorm ∧ IsSkewHermitianGram S.skewGram
/-- Ambient rescaled skew-Hermitian Gram matrix `H_V ⊗ₖ J_W` on `(Fin (n + 1) × Fin m)`. -/
def weilAmbientGram (S : SeesawOrthogonalSplit n m E) :
    Matrix (Fin (n + 1) × Fin m) (Fin (n + 1) × Fin m) E :=
  splitHermitianGram S.subGram S.lineNorm ⊗ₖ S.skewGram
/-- Left seesaw embedding `g_V ↦ g_V ⊗ₖ I_m` of `U(V)` into `End(V ⊗ W)`. -/
def weilLeftEmbed (m : ℕ) (gV : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    Matrix (Fin (n + 1) × Fin m) (Fin (n + 1) × Fin m) E := gV ⊗ₖ (1 : Matrix (Fin m) (Fin m) E)
/-- Diagonal right seesaw embedding `g_W ↦ I_{n+1} ⊗ₖ g_W` of `U(W)` into `End(V ⊗ W)`. -/
def weilDiagRightEmbed (n : ℕ) (gW : Matrix (Fin m) (Fin m) E) :
    Matrix (Fin (n + 1) × Fin m) (Fin (n + 1) × Fin m) E :=
  (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) E) ⊗ₖ gW
/-- Split-branch seesaw embedding `(g', u₀) ↦ diag(g', u₀) ⊗ₖ I_m` of `U(V') × U(1)`. -/
def weilSplitBranchEmbed (m : ℕ) (g' : Matrix (Fin n) (Fin n) E) (u₀ : E) :
    Matrix (Fin (n + 1) × Fin m) (Fin (n + 1) × Fin m) E :=
  splitHermitianGram g' u₀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) E)
/-- For any admissible seesaw split, `weilAmbientGram S` is skew-Hermitian. -/
theorem weilAmbientGram_skewHermitian [StarRing E] {S : SeesawOrthogonalSplit n m E}
    (hS : IsAdmissibleSeesawSplit S) : (weilAmbientGram S)ᴴ = -weilAmbientGram S := by
  rcases hS with ⟨hsub, hline, _, hskew⟩
  unfold weilAmbientGram
  rw [Matrix.conjTranspose_kronecker, splitHermitianGram_conjTranspose, hsub.1, hline, hskew.1]
  exact Matrix.ext fun _ _ => by simp [Matrix.kroneckerMap_apply]
/-- Seesaw dual-pair commutativity and ambient skew-Hermitian isometry preservation. -/
theorem weilSeesaw_comm_and_isometry [StarRing E] (S : SeesawOrthogonalSplit n m E)
    {g' : Matrix (Fin n) (Fin n) E} {u₀ : E} {gW : Matrix (Fin m) (Fin m) E}
    (hg' : IsUnitaryIsometry S.subGram g') (hu₀ : star u₀ * u₀ = 1)
    (hgW : IsUnitaryIsometry S.skewGram gW) :
    weilSplitBranchEmbed m g' u₀ * weilDiagRightEmbed n gW =
        weilDiagRightEmbed n gW * weilSplitBranchEmbed m g' u₀ ∧
      IsUnitaryIsometry (weilAmbientGram S)
        (weilSplitBranchEmbed m g' u₀ * weilDiagRightEmbed n gW) := by
  refine ⟨by
    unfold weilSplitBranchEmbed weilDiagRightEmbed
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one,
      one_mul], ?_⟩
  unfold IsUnitaryIsometry weilSplitBranchEmbed weilDiagRightEmbed weilAmbientGram
  rw [← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, splitHermitianGram_conjTranspose,
    splitHermitianGram_mul, splitHermitianGram_mul, hg', mul_right_comm (star u₀), hu₀, one_mul,
    hgW]
/-- Full left `U(V)` embedding commutes with diagonal right `U(W)` embedding. -/
theorem weilLeft_comm_diagRight
    (gV : Matrix (Fin (n + 1)) (Fin (n + 1)) E) (gW : Matrix (Fin m) (Fin m) E) :
    weilLeftEmbed m gV * weilDiagRightEmbed n gW =
      weilDiagRightEmbed n gW * weilLeftEmbed m gV := by
  unfold weilLeftEmbed weilDiagRightEmbed
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]
/-- Doubled skew-Hermitian Gram matrix `diag(J, -J)` on `W ⊕ W⁻ = Fin m ⊕ Fin m`. -/
def doubledSkewGram (J : Matrix (Fin m) (Fin m) E) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E := Matrix.fromBlocks J 0 0 (-J)
/-- Diagonal embedding `Δ : U(W) ↪ U(W ⊕ W⁻)` sending `g_W` to `diag(g_W, g_W)`. -/
def diagSkewEmbed (gW : Matrix (Fin m) (Fin m) E) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E := Matrix.fromBlocks gW 0 0 gW
/-- Doubling `W ⊕ W⁻` preserves nondegenerate skew-Hermitian Gram structure. -/
theorem doubledSkewGram_isSkewHermitian [StarRing E] {J : Matrix (Fin m) (Fin m) E}
    (hJ : IsSkewHermitianGram J) : IsSkewHermitianGram (doubledSkewGram J) := by
  refine ⟨?_, ?_⟩
  · unfold doubledSkewGram
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg, hJ.1, neg_neg]
    simp [Matrix.fromBlocks_neg]
  · unfold doubledSkewGram
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Fintype.card_fin]
    exact hJ.2.mul ((IsUnit.pow m isUnit_one.neg).mul hJ.2)
/-- Diagonal embedding `diagSkewEmbed` maps `U(W)` into `U(W ⊕ W⁻)`. -/
theorem diagSkewEmbed_isUnitaryIsometry [StarRing E] {J gW : Matrix (Fin m) (Fin m) E}
    (hgW : IsUnitaryIsometry J gW) : IsUnitaryIsometry (doubledSkewGram J) (diagSkewEmbed gW) := by
  unfold IsUnitaryIsometry doubledSkewGram diagSkewEmbed
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, mul_zero, zero_mul, add_zero, zero_add,
    Matrix.mul_neg, Matrix.neg_mul]
  rw [hgW]
end UnitarySplit
/-- Characteristic-zero half-sum/half-difference Lagrangian polarization on `Fin m ⊕ Fin m`. -/
def halfDiagPolarization (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    (Fin m ⊕ Fin m → K) ≃ₗ[K] (Fin m → K) × (Fin m → K) where
  toFun w := (fun i => (w (Sum.inl i) + w (Sum.inr i)) / 2,
    fun i => (w (Sum.inl i) - w (Sum.inr i)) / 2)
  map_add' _ _ := Prod.ext (funext fun _ => by
      simp only [Prod.fst_add, Pi.add_apply]
      ring) (funext fun _ => by
      simp only [Prod.snd_add, Pi.add_apply]
      ring)
  map_smul' _ _ := Prod.ext (funext fun _ => by
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring) (funext fun _ => by
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring)
  invFun uv := Sum.elim (uv.1 + uv.2) (uv.1 - uv.2)
  left_inv w := funext fun s => by
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    refine Sum.casesOn s (fun _ => ?_) (fun _ => ?_)
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply]
    all_goals field_simp [htwo]
    all_goals ring
  right_inv _ := by
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply]
    all_goals field_simp [htwo]
    all_goals ring
/-- Inverse of `halfDiagPolarization` embeds `(u, 0)` onto the diagonal `Δ(W) ⊂ W ⊕ W⁻`. -/
@[scoped simp] theorem halfDiagPolarization_symm_diag {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (u : Fin m → K) (i : Fin m) : (halfDiagPolarization K m).symm (u, 0) (Sum.inl i) = u i ∧
      (halfDiagPolarization K m).symm (u, 0) (Sum.inr i) = u i := by simp [halfDiagPolarization]
/-- Diagonal vectors `(u, u)` in `W ⊕ W⁻` are isotropic for `doubledSkewGram J`. -/
theorem halfDiagPolarization_diag_isotropic {K : Type*} [Field K] [CharZero K] [StarRing K]
    {m : ℕ} (J : Matrix (Fin m) (Fin m) K) (u : Fin m → K) :
    dotProduct (star ((halfDiagPolarization K m).symm (u, 0)))
      (doubledSkewGram J *ᵥ (halfDiagPolarization K m).symm (u, 0)) = 0 := by
  rw [show (halfDiagPolarization K m).symm (u, 0) = Sum.elim u u from
    funext fun s => Sum.casesOn s (fun _ => by simp) (fun _ => by simp)]
  simp [doubledSkewGram, dotProduct, Fintype.sum_sum_type, Matrix.mulVec]
/-- Ambient Weil space polarization equivalence splitting `(Fin (n + 1) × Fin m) → E`. -/
def seesawPolarizationEquiv (E : Type*) [Semiring E] (n m : ℕ) :
    ((Fin (n + 1) × Fin m) → E) ≃ₗ[E] ((Fin n × Fin m) → E) × (Fin m → E) where
  toFun f := (fun pq => f (pq.1.castSucc, pq.2), fun q => f (Fin.last n, q))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun gh pq := Fin.lastCases (gh.2 pq.2) (fun i => gh.1 (i, pq.2)) pq.1
  left_inv _ := funext fun ⟨p, _⟩ => Fin.lastCases (by simp) (fun _ => by simp) p
  right_inv _ := Prod.ext (funext fun ⟨_, _⟩ => by simp) (funext fun _ => by simp)
/-- `seesawPolarizationEquiv` intertwines the split seesaw action on `V ⊗ W`. -/
theorem seesawPolarizationEquiv_intertwines {n m : ℕ} {E : Type*} [CommRing E]
    (g' : Matrix (Fin n) (Fin n) E) (u₀ : E) (gW : Matrix (Fin m) (Fin m) E)
    (v : (Fin (n + 1) × Fin m) → E) : seesawPolarizationEquiv E n m
        ((weilSplitBranchEmbed m g' u₀ * weilDiagRightEmbed n gW) *ᵥ v) =
      ((g' ⊗ₖ gW) *ᵥ (seesawPolarizationEquiv E n m v).1,
        (u₀ • gW) *ᵥ (seesawPolarizationEquiv E n m v).2) := by
  have hprod : weilSplitBranchEmbed m g' u₀ * weilDiagRightEmbed n gW =
      splitHermitianGram g' u₀ ⊗ₖ gW := by
    unfold weilSplitBranchEmbed weilDiagRightEmbed
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  rw [hprod]
  refine Prod.ext (funext fun ⟨i, q⟩ => ?_) (funext fun q => ?_)
  · change ∑ pq : Fin (n + 1) × Fin m,
        (splitHermitianGram g' u₀ ⊗ₖ gW) (i.castSucc, q) pq * v pq =
      ∑ jq : Fin n × Fin m, (g' ⊗ₖ gW) (i, q) jq * v (jq.1.castSucc, jq.2)
    rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    have hlast : ∑ x : Fin m, (splitHermitianGram g' u₀ ⊗ₖ gW) (i.castSucc, q) (Fin.last n, x) *
        v (Fin.last n, x) = 0 := Finset.sum_eq_zero fun _ _ => by simp [Matrix.kroneckerMap_apply]
    rw [hlast, add_zero, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp [Matrix.kroneckerMap_apply]
  · change ∑ pq : Fin (n + 1) × Fin m,
        (splitHermitianGram g' u₀ ⊗ₖ gW) (Fin.last n, q) pq * v pq =
      ∑ x : Fin m, (u₀ • gW) q x * v (Fin.last n, x)
    rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [Matrix.kroneckerMap_apply], zero_add]
    exact Finset.sum_congr rfl fun _ _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]

/-! ## 2. Howe Big-Theta Coinvariants, Seesaw Reciprocity, and Stage Descent -/

/-- Contragredient (algebraic dual) representation `g ↦ (ρ(inv(g)))^*` on `Module.Dual K M`. -/
def contragredientRep {K G M : Type*} [CommSemiring K] [Group G] [AddCommMonoid M] [Module K M]
    (ρ : G →* (M →ₗ[K] M)) : G →* (Module.Dual K M →ₗ[K] Module.Dual K M) where
  toFun g := (ρ (Inv.inv g)).dualMap
  map_one' := LinearMap.ext fun _ => LinearMap.ext fun _ => by simp
  map_mul' g₁ g₂ := LinearMap.ext fun φ => LinearMap.ext fun m => by
    change φ (ρ (Inv.inv (g₁ * g₂)) m) = φ (ρ (Inv.inv g₂) (ρ (Inv.inv g₁) m))
    rw [mul_inv_rev, map_mul]
    rfl
/-- Pairing invariance `(ρ^∨(g) φ)(ρ(g) m) = φ(m)` characterizing the contragredient. -/
@[scoped simp] theorem contragredientRep_apply_self {K G M : Type*} [CommSemiring K] [Group G]
    [AddCommMonoid M] [Module K M] (ρ : G →* (M →ₗ[K] M)) (g : G) (φ : Module.Dual K M) (m : M) :
    contragredientRep ρ g φ (ρ g m) = φ m := by
  change φ ((ρ (Inv.inv g) * ρ g) m) = φ m
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl
/-- Diagonal tensor product of two `K`-linear representations of a monoid `H`. -/
def tensorRep (K : Type*) {H A B : Type*} [CommSemiring K] [Monoid H]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    (σA : H →* (A →ₗ[K] A)) (σB : H →* (B →ₗ[K] B)) : H →* ((A ⊗[K] B) →ₗ[K] (A ⊗[K] B)) where
  toFun h := TensorProduct.map (σA h) (σB h)
  map_one' := by
    rw [map_one, map_one, End.one_eq_id, End.one_eq_id, TensorProduct.map_id]
    rfl
  map_mul' _ _ := by
    rw [map_mul, map_mul, End.mul_eq_comp, End.mul_eq_comp, TensorProduct.map_comp]
    rfl
/-- Action of `tensorRep` on pure tensors. -/
@[scoped simp] theorem tensorRep_tmul {K H A B : Type*} [CommSemiring K] [Monoid H]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    (σA : H →* (A →ₗ[K] A)) (σB : H →* (B →ₗ[K] B)) (h : H) (a : A) (b : B) :
    tensorRep K σA σB h (a ⊗ₜ[K] b) = σA h a ⊗ₜ[K] σB h b := rfl
/-- Factor-swapped joint representation `(g₂, g₁) ↦ ω(g₁, g₂)` for dual Howe quotients. -/
def swappedJointRep {G₁ G₂ Ω R : Type*} [Group G₁] [Group G₂] [Semiring R] [AddCommMonoid Ω]
    [Module R Ω] (ω : G₁ × G₂ →* (Ω →ₗ[R] Ω)) : G₂ × G₁ →* (Ω →ₗ[R] Ω) where
  toFun p := ω (p.2, p.1)
  map_one' := ω.map_one
  map_mul' p q := ω.map_mul (p.2, p.1) (q.2, q.1)
/-- Submodule `Hom_H(A, B)` of `H`-equivariant `K`-linear maps from `A` to `B`. -/
def equivariantHomSubmodule (K : Type*) {H A B : Type*} [CommSemiring K] [Monoid H]
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    (σA : H →* (A →ₗ[K] A)) (σB : H →* (B →ₗ[K] B)) : Submodule K (A →ₗ[K] B) where
  carrier := { f : A →ₗ[K] B | ∀ (h : H) (a : A), f (σA h a) = σB h (f a) }
  add_mem' {f₁ f₂} hf₁ hf₂ h a := by simp [hf₁ h a, hf₂ h a]
  zero_mem' _ _ := by simp
  smul_mem' _ {f} hf h a := by simp [hf h a]
/-- The identity linear map belongs to `equivariantHomSubmodule K σ σ`. -/
theorem id_mem_equivariantHomSubmodule {K H A : Type*} [CommSemiring K] [Monoid H]
    [AddCommMonoid A] [Module K A] (σ : H →* (A →ₗ[K] A)) :
    LinearMap.id ∈ equivariantHomSubmodule K σ σ := fun _ _ => by simp
section HoweQuotientAndSeesaw
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]
section SemiringPredicates
variable {K : Type*} [CommSemiring K]
/-- `G₂`-equivariant contragredient duality predicate for `κ₂ : Pi₂ ≃ₗ[K] Dual K Pi₂Dual`. -/
def IsDualContragredientPair {Pi₂ Pi₂Dual : Type*} [AddCommMonoid Pi₂] [Module K Pi₂]
    [AddCommMonoid Pi₂Dual] [Module K Pi₂Dual] (κ₂ : Pi₂ ≃ₗ[K] Module.Dual K Pi₂Dual)
    (ρ₂ : G₂ →* (Pi₂ →ₗ[K] Pi₂)) (ρ₂Dual : G₂ →* (Pi₂Dual →ₗ[K] Pi₂Dual)) : Prop :=
  ∀ (g₂ : G₂) (v : Pi₂), κ₂ (ρ₂ g₂ v) = contragredientRep ρ₂Dual g₂ (κ₂ v)
/-- Double-dual evaluation `Module.evalEquiv K Pi₂` satisfies `IsDualContragredientPair`. -/
theorem evalEquiv_isDualContragredient {Pi₂ : Type*} [AddCommMonoid Pi₂] [Module K Pi₂]
    [IsReflexive K Pi₂] (ρ₂ : G₂ →* (Pi₂ →ₗ[K] Pi₂)) :
    IsDualContragredientPair (Module.evalEquiv K Pi₂) ρ₂ (contragredientRep ρ₂) := fun g₂ v =>
  LinearMap.ext fun φ => by
    change φ (ρ₂ g₂ v) = φ (ρ₂ (Inv.inv (Inv.inv g₂)) v)
    rw [inv_inv]
/-- Equivariant seesaw oscillator splitting predicate `Φ : ΩAmb ⊗_K Ω'_L ≃ₗ[K] Ω₁₂ ⊗_K Ω_L`. -/
def IsSeesawOscillatorSplitting {ΩAmb ΩL' Ω₁₂ ΩL : Type*}
    [AddCommMonoid ΩAmb] [Module K ΩAmb] [AddCommMonoid ΩL'] [Module K ΩL']
    [AddCommMonoid Ω₁₂] [Module K Ω₁₂] [AddCommMonoid ΩL] [Module K ΩL]
    (Φ : (ΩAmb ⊗[K] ΩL') ≃ₗ[K] (Ω₁₂ ⊗[K] ΩL))
    (ωAmb : G₁ × G₂ →* (ΩAmb →ₗ[K] ΩAmb)) (ωL' : G₁ →* (ΩL' →ₗ[K] ΩL'))
    (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)) (ωL : G₂ →* (ΩL →ₗ[K] ΩL)) : Prop :=
  ∀ (g₁ : G₁) (g₂ : G₂) (z : ΩAmb ⊗[K] ΩL'),
    Φ (TensorProduct.map (ωAmb (g₁, g₂)) (ωL' g₁) z) =
      TensorProduct.map (ω₁₂ (g₁, g₂)) (ωL g₂) (Φ z)
end SemiringPredicates
section Carriers
variable {ΩAmb ΩL' Ω₁₂ ΩL Pi₁' Pi₂ Pi₂Dual : Type*}
variable [AddCommGroup ΩAmb] [AddCommGroup ΩL'] [AddCommGroup Ω₁₂] [AddCommGroup ΩL]
variable [AddCommGroup Pi₁'] [AddCommGroup Pi₂] [AddCommGroup Pi₂Dual]
section CommRingDefs
variable (K : Type*) [CommRing K] [Module K ΩAmb] [Module K ΩL'] [Module K Ω₁₂] [Module K ΩL]
variable [Module K Pi₁'] [Module K Pi₂] [Module K Pi₂Dual]
/-- Howe `G₁`-coinvariant augmentation submodule inside `Ω₁₂ ⊗_K Pi₁'`. -/
def howeAugmentationSubmodule (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) : Submodule K (Ω₁₂ ⊗[K] Pi₁') :=
  Submodule.span K { z : Ω₁₂ ⊗[K] Pi₁' | ∃ (g₁ : G₁) (x : Ω₁₂) (m₁ : Pi₁'),
      z = ω₁₂ (g₁, 1) x ⊗ₜ[K] ρ₁ g₁ m₁ - x ⊗ₜ[K] m₁ }
/-- Big-theta coinvariant quotient `(Ω₁₂ ⊗_K Pi₁') / I_{G₁}(Ω₁₂, Pi₁')`. -/
def bigThetaQuotient (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)) (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) : Type _ :=
  (Ω₁₂ ⊗[K] Pi₁') ⧸ howeAugmentationSubmodule K ω₁₂ ρ₁
/-- Scoped `AddCommGroup` structure on `bigThetaQuotient`. -/
scoped instance bigThetaAddCommGroup (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) : AddCommGroup (bigThetaQuotient K ω₁₂ ρ₁) :=
  Submodule.Quotient.addCommGroup (howeAugmentationSubmodule K ω₁₂ ρ₁)
/-- Scoped `Module K` structure on `bigThetaQuotient`. -/
scoped instance bigThetaModule (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) : Module K (bigThetaQuotient K ω₁₂ ρ₁) :=
  Submodule.Quotient.module (howeAugmentationSubmodule K ω₁₂ ρ₁)
/-- Canonical `K`-linear quotient projection `Ω₁₂ ⊗_K Pi₁' →ₗ[K] bigThetaQuotient K ω₁₂ ρ₁`. -/
def bigThetaMk (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)) (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) :
    (Ω₁₂ ⊗[K] Pi₁') →ₗ[K] bigThetaQuotient K ω₁₂ ρ₁ := (howeAugmentationSubmodule K ω₁₂ ρ₁).mkQ
/-- Diagonal `G₁`-coinvariance relation inside `bigThetaQuotient`. -/
theorem bigThetaMk_coinvariant (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) (g₁ : G₁) (x : Ω₁₂) (m₁ : Pi₁') :
    bigThetaMk K ω₁₂ ρ₁ (ω₁₂ (g₁, 1) x ⊗ₜ[K] ρ₁ g₁ m₁) = bigThetaMk K ω₁₂ ρ₁ (x ⊗ₜ[K] m₁) := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨g₁, x, m₁, rfl⟩)
/-- Induced `K`-linear representation of `G₂` on Howe's big-theta module. -/
def bigThetaBranchRep (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)) (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) :
    G₂ →* (bigThetaQuotient K ω₁₂ ρ₁ →ₗ[K] bigThetaQuotient K ω₁₂ ρ₁) where
  toFun g₂ := Submodule.mapQ
    (howeAugmentationSubmodule K ω₁₂ ρ₁) (howeAugmentationSubmodule K ω₁₂ ρ₁)
    (TensorProduct.map (ω₁₂ (1, g₂)) LinearMap.id) (by
      unfold howeAugmentationSubmodule
      rw [Submodule.span_le]
      rintro z ⟨g₁, x, m₁, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, TensorProduct.map_tmul,
        LinearMap.id_apply]
      have hcomm : ω₁₂ (1, g₂) (ω₁₂ (g₁, 1) x) = ω₁₂ (g₁, 1) (ω₁₂ (1, g₂) x) := by
        simpa only [map_mul, End.mul_eq_comp, LinearMap.comp_apply] using
          congrArg (fun f : Ω₁₂ →ₗ[K] Ω₁₂ => f x) (congrArg ω₁₂ (Prod.ext (by simp) (by simp) :
            ((1 : G₁), g₂) * (g₁, (1 : G₂)) = (g₁, (1 : G₂)) * ((1 : G₁), g₂)))
      exact hcomm ▸ Submodule.subset_span ⟨g₁, ω₁₂ (1, g₂) x, m₁, rfl⟩)
  map_one' := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun z => by
    change Submodule.Quotient.mk (TensorProduct.map (ω₁₂ (1, 1)) LinearMap.id z) =
      Submodule.Quotient.mk z
    rw [show ((1 : G₁), (1 : G₂)) = 1 from rfl, map_one, End.one_eq_id, TensorProduct.map_id,
      LinearMap.id_apply]
  map_mul' g₂ h₂ := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun z => by
    change Submodule.Quotient.mk (TensorProduct.map (ω₁₂ (1, g₂ * h₂)) LinearMap.id z) =
      Submodule.Quotient.mk (TensorProduct.map (ω₁₂ (1, g₂)) LinearMap.id
        (TensorProduct.map (ω₁₂ (1, h₂)) LinearMap.id z))
    rw [show ((1 : G₁), g₂ * h₂) = ((1 : G₁), g₂) * ((1 : G₁), h₂) from
      Prod.ext (by simp) (by simp), map_mul, End.mul_eq_comp, ← LinearMap.comp_apply,
      ← TensorProduct.map_comp, LinearMap.id_comp]
/-- Action of `bigThetaBranchRep` on classes of pure tensors. -/
@[scoped simp] theorem bigThetaBranchRep_mk (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) (g₂ : G₂) (x : Ω₁₂) (m₁ : Pi₁') :
    bigThetaBranchRep K ω₁₂ ρ₁ g₂ (bigThetaMk K ω₁₂ ρ₁ (x ⊗ₜ[K] m₁)) =
      bigThetaMk K ω₁₂ ρ₁ (ω₁₂ (1, g₂) x ⊗ₜ[K] m₁) := rfl
/-- Equal-rank skew-Hermitian Fourier-Jacobi Hom submodule `Hom_{G₂}(Θ_{G₁} ⊗_K Ω_L, Π₂)`. -/
def fourierJacobiHomSubmodule (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)) (ωL : G₂ →* (ΩL →ₗ[K] ΩL))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) (ρ₂ : G₂ →* (Pi₂ →ₗ[K] Pi₂)) :
    Submodule K ((bigThetaQuotient K ω₁₂ ρ₁ ⊗[K] ΩL) →ₗ[K] Pi₂) :=
  equivariantHomSubmodule K (tensorRep K (bigThetaBranchRep K ω₁₂ ρ₁) ωL) ρ₂
/-- Codimension-one unitary Bessel Hom submodule `Hom_{G₁}(Θ_{G₂}(Π₂^∨) ⊗_K Ω'_L, (Π₁')^∨)`. -/
def besselBranchHomSubmodule (ωAmb : G₁ × G₂ →* (ΩAmb →ₗ[K] ΩAmb))
    (ωL' : G₁ →* (ΩL' →ₗ[K] ΩL')) (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁'))
    (ρ₂Dual : G₂ →* (Pi₂Dual →ₗ[K] Pi₂Dual)) :
    Submodule K ((bigThetaQuotient K (swappedJointRep ωAmb) ρ₂Dual ⊗[K] ΩL') →ₗ[K]
      Module.Dual K Pi₁') := equivariantHomSubmodule K
    (tensorRep K (bigThetaBranchRep K (swappedJointRep ωAmb) ρ₂Dual) ωL') (contragredientRep ρ₁)
/-- Submodule of `G₁ × G₂`-invariant `K`-linear forms on `(Ω₁₂ ⊗_K Ω_L) ⊗_K (Π₁' ⊗_K Π₂^∨)`. -/
def invariantSeesawForms (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)) (ωL : G₂ →* (ΩL →ₗ[K] ΩL))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) (ρ₂Dual : G₂ →* (Pi₂Dual →ₗ[K] Pi₂Dual)) :
    Submodule K (((Ω₁₂ ⊗[K] ΩL) ⊗[K] (Pi₁' ⊗[K] Pi₂Dual)) →ₗ[K] K) where
  carrier := { Λ | ∀ (g₁ : G₁) (g₂ : G₂) (w : (Ω₁₂ ⊗[K] ΩL) ⊗[K] (Pi₁' ⊗[K] Pi₂Dual)),
      Λ (TensorProduct.map (TensorProduct.map (ω₁₂ (g₁, g₂)) (ωL g₂))
          (TensorProduct.map (ρ₁ g₁) (ρ₂Dual g₂)) w) = Λ w }
  add_mem' {Λ₁ Λ₂} h₁ h₂ g₁ g₂ w := by simp [h₁ g₁ g₂ w, h₂ g₁ g₂ w]
  zero_mem' _ _ _ := by simp
  smul_mem' _ {Λ} hΛ g₁ g₂ w := by simp [hΛ g₁ g₂ w]
/-- Ambient tensor-hom currying equivalence into `(A₁ ⊗_K B₁) →ₗ[K] A₂ →ₗ[K] Dual K B₂`. -/
def seesawUncurryEquiv (A₁ A₂ B₁ B₂ : Type*)
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂] :
    (((A₁ ⊗[K] A₂) ⊗[K] (B₁ ⊗[K] B₂)) →ₗ[K] K) ≃ₗ[K]
      ((A₁ ⊗[K] B₁) →ₗ[K] (A₂ →ₗ[K] Module.Dual K B₂)) :=
  (LinearEquiv.arrowCongr (TensorProduct.tensorTensorTensorComm K A₁ A₂ B₁ B₂)
      (LinearEquiv.refl K K)).trans
    ((TensorProduct.lift.equiv (RingHom.id K) (A₁ ⊗[K] B₁) (A₂ ⊗[K] B₂) K).symm.trans
      (LinearEquiv.arrowCongr (LinearEquiv.refl K (A₁ ⊗[K] B₁))
        (TensorProduct.lift.equiv (RingHom.id K) A₂ B₂ K).symm))
/-- Pure-tensor evaluation of `seesawUncurryEquiv`. -/
@[scoped simp] theorem seesawUncurryEquiv_apply
    {A₁ A₂ B₁ B₂ : Type*} [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂]
    (Λ : ((A₁ ⊗[K] A₂) ⊗[K] (B₁ ⊗[K] B₂)) →ₗ[K] K) (x : A₁) (m₁ : B₁) (l : A₂) (m₂ : B₂) :
    seesawUncurryEquiv K A₁ A₂ B₁ B₂ Λ (x ⊗ₜ[K] m₁) l m₂ =
      Λ ((x ⊗ₜ[K] l) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂)) := by simp [seesawUncurryEquiv]
@[scoped simp] private theorem seesawUncurryEquiv_symm_apply
    {A₁ A₂ B₁ B₂ : Type*} [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂]
    (F : (A₁ ⊗[K] B₁) →ₗ[K] (A₂ →ₗ[K] Module.Dual K B₂)) (x : A₁) (l : A₂) (m₁ : B₁) (m₂ : B₂) :
    (seesawUncurryEquiv K A₁ A₂ B₁ B₂).symm F ((x ⊗ₜ[K] l) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂)) =
      F (x ⊗ₜ[K] m₁) l m₂ := by simp [seesawUncurryEquiv]
/-- Quotient-descended Fourier-Jacobi linear map attached to an invariant seesaw form. -/
def liftedFourierJacobiRaw (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)) (ωL : G₂ →* (ΩL →ₗ[K] ΩL))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) (ρ₂Dual : G₂ →* (Pi₂Dual →ₗ[K] Pi₂Dual))
    (Λ : invariantSeesawForms K ω₁₂ ωL ρ₁ ρ₂Dual) :
    (bigThetaQuotient K ω₁₂ ρ₁ ⊗[K] ΩL) →ₗ[K] Module.Dual K Pi₂Dual :=
  let slice (l : ΩL) (m₂ : Pi₂Dual) := (howeAugmentationSubmodule K ω₁₂ ρ₁).liftQ
    (((seesawUncurryEquiv K Ω₁₂ ΩL Pi₁' Pi₂Dual Λ.1).flip l).flip m₂) (by
      unfold howeAugmentationSubmodule
      rw [Submodule.span_le]
      rintro z ⟨g₁, x, m₁, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      simpa [map_one] using Λ.2 g₁ 1 ((x ⊗ₜ[K] l) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂)))
  TensorProduct.uncurry (RingHom.id K) (bigThetaQuotient K ω₁₂ ρ₁) ΩL (Module.Dual K Pi₂Dual)
    { toFun := fun q =>
        { toFun := fun l =>
            { toFun := fun m₂ => slice l m₂ q
              map_add' := fun _ _ => Submodule.Quotient.induction_on _ q fun _ => by simp [slice]
              map_smul' := fun _ _ => Submodule.Quotient.induction_on _ q fun _ => by simp [slice] }
          map_add' := fun _ _ => LinearMap.ext fun _ =>
            Submodule.Quotient.induction_on _ q fun _ => by simp [slice]
          map_smul' := fun _ _ => LinearMap.ext fun _ =>
            Submodule.Quotient.induction_on _ q fun _ => by simp [slice] }
      map_add' := fun _ _ => LinearMap.ext fun l => LinearMap.ext fun m₂ =>
        map_add (slice l m₂) _ _
      map_smul' := fun c q => LinearMap.ext fun l => LinearMap.ext fun m₂ =>
        map_smul (slice l m₂) c q }
/-- Pure-tensor evaluation of `liftedFourierJacobiRaw`. -/
@[scoped simp] theorem liftedFourierJacobiRaw_mk
    (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)) (ωL : G₂ →* (ΩL →ₗ[K] ΩL))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) (ρ₂Dual : G₂ →* (Pi₂Dual →ₗ[K] Pi₂Dual))
    (Λ : invariantSeesawForms K ω₁₂ ωL ρ₁ ρ₂Dual) (x : Ω₁₂) (m₁ : Pi₁') (l : ΩL) (m₂ : Pi₂Dual) :
    liftedFourierJacobiRaw K ω₁₂ ωL ρ₁ ρ₂Dual Λ (bigThetaMk K ω₁₂ ρ₁ (x ⊗ₜ[K] m₁) ⊗ₜ[K] l) m₂ =
      Λ.1 ((x ⊗ₜ[K] l) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂)) := rfl
/-- Universal Frobenius–Howe currying `LinearEquiv` onto `fourierJacobiHomSubmodule`. -/
def howeBranchCurryingEquiv (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)) (ωL : G₂ →* (ΩL →ₗ[K] ΩL))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) (ρ₂Dual : G₂ →* (Pi₂Dual →ₗ[K] Pi₂Dual)) :
    invariantSeesawForms K ω₁₂ ωL ρ₁ ρ₂Dual ≃ₗ[K]
      fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ (contragredientRep ρ₂Dual) :=
  let rawOfHom (f : fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ (contragredientRep ρ₂Dual)) :=
    (seesawUncurryEquiv K Ω₁₂ ΩL Pi₁' Pi₂Dual).symm
      ((TensorProduct.lcurry (RingHom.id K) (bigThetaQuotient K ω₁₂ ρ₁) ΩL
          (Module.Dual K Pi₂Dual) f.1).comp (bigThetaMk K ω₁₂ ρ₁))
  LinearEquiv.symm
    { toFun := fun f => ⟨rawOfHom f, fun g₁ g₂ w => by
        suffices hmap : (rawOfHom f).comp (TensorProduct.map
            (TensorProduct.map (ω₁₂ (g₁, g₂)) (ωL g₂))
            (TensorProduct.map (ρ₁ g₁) (ρ₂Dual g₂))) = rawOfHom f from DFunLike.congr_fun hmap w
        apply (seesawUncurryEquiv K Ω₁₂ ΩL Pi₁' Pi₂Dual).injective
        refine TensorProduct.ext' fun x m₁ => LinearMap.ext fun l => LinearMap.ext fun m₂ => ?_
        change rawOfHom f ((ω₁₂ (g₁, g₂) x ⊗ₜ[K] ωL g₂ l) ⊗ₜ[K] (ρ₁ g₁ m₁ ⊗ₜ[K] ρ₂Dual g₂ m₂)) =
          rawOfHom f ((x ⊗ₜ[K] l) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂))
        simp only [rawOfHom, seesawUncurryEquiv_symm_apply, LinearMap.comp_apply,
          TensorProduct.lcurry_apply]
        rw [show (g₁, g₂) = (g₁, (1 : G₂)) * ((1 : G₁), g₂) from Prod.ext (by simp) (by simp),
          map_mul, End.mul_eq_comp, LinearMap.comp_apply, bigThetaMk_coinvariant]
        simpa [tensorRep_tmul, bigThetaBranchRep_mk, contragredientRep_apply_self] using
          congrArg (fun φ : Module.Dual K Pi₂Dual => φ (ρ₂Dual g₂ m₂))
            (f.2 g₂ (bigThetaMk K ω₁₂ ρ₁ (x ⊗ₜ[K] m₁) ⊗ₜ[K] l))⟩
      map_add' := fun _ _ => Subtype.ext (by
        simp only [rawOfHom, Submodule.coe_add, map_add, LinearMap.add_comp])
      map_smul' := fun _ _ => Subtype.ext (by
        simp only [rawOfHom, SetLike.val_smul, map_smul, LinearMap.smul_comp, RingHom.id_apply])
      invFun := fun Λ => ⟨liftedFourierJacobiRaw K ω₁₂ ωL ρ₁ ρ₂Dual Λ, fun g₂ ql => by
        suffices hmap : (liftedFourierJacobiRaw K ω₁₂ ωL ρ₁ ρ₂Dual Λ).comp
            (tensorRep K (bigThetaBranchRep K ω₁₂ ρ₁) ωL g₂) = (contragredientRep ρ₂Dual g₂).comp
            (liftedFourierJacobiRaw K ω₁₂ ωL ρ₁ ρ₂Dual Λ) from DFunLike.congr_fun hmap ql
        refine TensorProduct.ext' fun q l => Submodule.Quotient.induction_on _ q fun z => ?_
        let B₁ := ((TensorProduct.lcurry (RingHom.id K) _ _ _
          ((liftedFourierJacobiRaw K ω₁₂ ωL ρ₁ ρ₂Dual Λ).comp
            (tensorRep K (bigThetaBranchRep K ω₁₂ ρ₁) ωL g₂))).flip l).comp (bigThetaMk K ω₁₂ ρ₁)
        let B₂ := ((TensorProduct.lcurry (RingHom.id K) _ _ _ ((contragredientRep ρ₂Dual g₂).comp
          (liftedFourierJacobiRaw K ω₁₂ ωL ρ₁ ρ₂Dual Λ))).flip l).comp (bigThetaMk K ω₁₂ ρ₁)
        change B₁ z = B₂ z
        refine DFunLike.congr_fun (TensorProduct.ext' fun x m₁ => LinearMap.ext fun m₂ => ?_) z
        change liftedFourierJacobiRaw K ω₁₂ ωL ρ₁ ρ₂Dual Λ
            (bigThetaMk K ω₁₂ ρ₁ (ω₁₂ (1, g₂) x ⊗ₜ[K] m₁) ⊗ₜ[K] ωL g₂ l) m₂ =
          liftedFourierJacobiRaw K ω₁₂ ωL ρ₁ ρ₂Dual Λ
            (bigThetaMk K ω₁₂ ρ₁ (x ⊗ₜ[K] m₁) ⊗ₜ[K] l) (ρ₂Dual (Inv.inv g₂) m₂)
        rw [liftedFourierJacobiRaw_mk, liftedFourierJacobiRaw_mk]
        have hinv := Λ.2 1 g₂ ((x ⊗ₜ[K] l) ⊗ₜ[K] (m₁ ⊗ₜ[K] ρ₂Dual (Inv.inv g₂) m₂))
        have hcancel : ρ₂Dual g₂ (ρ₂Dual (Inv.inv g₂) m₂) = m₂ := by
          change (ρ₂Dual g₂ * ρ₂Dual (Inv.inv g₂)) m₂ = m₂
          rw [← map_mul, mul_inv_cancel, map_one]
          rfl
        simpa [map_one, hcancel] using hinv⟩
      left_inv := fun f => Subtype.ext <| TensorProduct.ext' fun q l =>
        Submodule.Quotient.induction_on _ q fun z => LinearMap.ext fun m₂ => by
          change (seesawUncurryEquiv K Ω₁₂ ΩL Pi₁' Pi₂Dual (rawOfHom f)) z l m₂ =
            f.1 (Submodule.Quotient.mk z ⊗ₜ[K] l) m₂
          simp only [rawOfHom, LinearEquiv.apply_symm_apply]
          rfl
      right_inv := fun Λ => Subtype.ext <| (seesawUncurryEquiv K Ω₁₂ ΩL Pi₁' Pi₂Dual).injective <|
        TensorProduct.ext' fun x m₁ => LinearMap.ext fun l => LinearMap.ext fun m₂ => by
          change (seesawUncurryEquiv K Ω₁₂ ΩL Pi₁' Pi₂Dual
              ((seesawUncurryEquiv K Ω₁₂ ΩL Pi₁' Pi₂Dual).symm
                ((TensorProduct.lcurry (RingHom.id K) (bigThetaQuotient K ω₁₂ ρ₁) ΩL
                    (Module.Dual K Pi₂Dual) (liftedFourierJacobiRaw K ω₁₂ ωL ρ₁ ρ₂Dual Λ)).comp
                  (bigThetaMk K ω₁₂ ρ₁)))) (x ⊗ₜ[K] m₁) l m₂ =
            seesawUncurryEquiv K Ω₁₂ ΩL Pi₁' Pi₂Dual Λ.1 (x ⊗ₜ[K] m₁) l m₂
          rw [LinearEquiv.apply_symm_apply, seesawUncurryEquiv_apply]
          rfl
    }
end CommRingDefs
section SeesawReciprocity
variable {K : Type*} [CommRing K] [Module K ΩAmb] [Module K ΩL'] [Module K Ω₁₂] [Module K ΩL]
variable [Module K Pi₁'] [Module K Pi₂] [Module K Pi₂Dual]
variable {Φ : (ΩAmb ⊗[K] ΩL') ≃ₗ[K] (Ω₁₂ ⊗[K] ΩL)}
variable {ωAmb : G₁ × G₂ →* (ΩAmb →ₗ[K] ΩAmb)} {ωL' : G₁ →* (ΩL' →ₗ[K] ΩL')}
variable {ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)} {ωL : G₂ →* (ΩL →ₗ[K] ΩL)}
variable {ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')} {ρ₂ : G₂ →* (Pi₂ →ₗ[K] Pi₂)}
variable {ρ₂Dual : G₂ →* (Pi₂Dual →ₗ[K] Pi₂Dual)} {κ₂ : Pi₂ ≃ₗ[K] Module.Dual K Pi₂Dual}
/-- Pure-tensor evaluation of `howeBranchCurryingEquiv`. -/
@[scoped simp] theorem howeBranchCurryingEquiv_eval
    (ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)) (ωL : G₂ →* (ΩL →ₗ[K] ΩL))
    (ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')) (ρ₂Dual : G₂ →* (Pi₂Dual →ₗ[K] Pi₂Dual))
    (Λ : invariantSeesawForms K ω₁₂ ωL ρ₁ ρ₂Dual) (x : Ω₁₂) (m₁ : Pi₁') (l : ΩL) (m₂ : Pi₂Dual) :
    (howeBranchCurryingEquiv K ω₁₂ ωL ρ₁ ρ₂Dual Λ).1 (bigThetaMk K ω₁₂ ρ₁ (x ⊗ₜ[K] m₁) ⊗ₜ[K] l) m₂ =
      Λ.1 ((x ⊗ₜ[K] l) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂)) := rfl
/-- Canonical `K`-linear **Seesaw Reciprocity Isomorphism** (Gan–Gross–Prasad 2012, Sections
15–16, and Gan–Ichino 2016, Section 3.2). -/
def seesawReciprocityEquiv (hΦ : IsSeesawOscillatorSplitting Φ ωAmb ωL' ω₁₂ ωL)
    (hκ₂ : IsDualContragredientPair κ₂ ρ₂ ρ₂Dual) : fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂ ≃ₗ[K]
      besselBranchHomSubmodule K ωAmb ωL' ρ₁ ρ₂Dual :=
  let cEq := TensorProduct.congr Φ (TensorProduct.comm K Pi₂Dual Pi₁')
  let postComp : fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂ ≃ₗ[K]
      fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ (contragredientRep ρ₂Dual) :=
    { toFun := fun f => ⟨κ₂.toLinearMap ∘ₗ f.1, fun g₂ a => by
        simp [LinearMap.comp_apply, f.2 g₂ a, hκ₂ g₂]⟩
      map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => by simp)
      map_smul' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => by simp)
      invFun := fun f => ⟨κ₂.symm.toLinearMap ∘ₗ f.1, fun g₂ a =>
        κ₂.injective (by simp [f.2 g₂ a, hκ₂ g₂])⟩
      left_inv := fun _ => Subtype.ext (LinearMap.ext fun _ => by simp)
      right_inv := fun _ => Subtype.ext (LinearMap.ext fun _ => by simp) }
  let swapEquiv : invariantSeesawForms K ω₁₂ ωL ρ₁ ρ₂Dual ≃ₗ[K]
      invariantSeesawForms K (swappedJointRep ωAmb) ωL' ρ₂Dual ρ₁ :=
    { toFun := fun Λ => ⟨Λ.1 ∘ₗ cEq.toLinearMap, fun g₂ g₁ w => by
        suffices hmap : (Λ.1 ∘ₗ cEq.toLinearMap).comp
            (TensorProduct.map (TensorProduct.map (swappedJointRep ωAmb (g₂, g₁)) (ωL' g₁))
              (TensorProduct.map (ρ₂Dual g₂) (ρ₁ g₁))) =
          Λ.1 ∘ₗ cEq.toLinearMap from DFunLike.congr_fun hmap w
        apply (seesawUncurryEquiv K ΩAmb ΩL' Pi₂Dual Pi₁').injective
        refine TensorProduct.ext' fun z m₂ => LinearMap.ext fun l' => LinearMap.ext fun m₁ => ?_
        change Λ.1 (Φ (TensorProduct.map (ωAmb (g₁, g₂)) (ωL' g₁) (z ⊗ₜ[K] l')) ⊗ₜ[K]
            (ρ₁ g₁ m₁ ⊗ₜ[K] ρ₂Dual g₂ m₂)) = Λ.1 (Φ (z ⊗ₜ[K] l') ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂))
        rw [hΦ g₁ g₂ (z ⊗ₜ[K] l')]
        exact Λ.2 g₁ g₂ (Φ (z ⊗ₜ[K] l') ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂))⟩
      map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => by simp)
      map_smul' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => by simp)
      invFun := fun Λ' => ⟨Λ'.1 ∘ₗ cEq.symm.toLinearMap, fun g₁ g₂ w => by
        have hsymm : ∀ z : Ω₁₂ ⊗[K] ΩL, Φ.symm (TensorProduct.map (ω₁₂ (g₁, g₂)) (ωL g₂) z) =
            TensorProduct.map (ωAmb (g₁, g₂)) (ωL' g₁) (Φ.symm z) := fun z =>
          Φ.injective (by rw [Φ.apply_symm_apply, hΦ g₁ g₂ (Φ.symm z), Φ.apply_symm_apply])
        suffices hmap : (Λ'.1 ∘ₗ cEq.symm.toLinearMap).comp
            (TensorProduct.map (TensorProduct.map (ω₁₂ (g₁, g₂)) (ωL g₂))
              (TensorProduct.map (ρ₁ g₁) (ρ₂Dual g₂))) =
          Λ'.1 ∘ₗ cEq.symm.toLinearMap from DFunLike.congr_fun hmap w
        apply (seesawUncurryEquiv K Ω₁₂ ΩL Pi₁' Pi₂Dual).injective
        refine TensorProduct.ext' fun x m₁ => LinearMap.ext fun l => LinearMap.ext fun m₂ => ?_
        change Λ'.1 (Φ.symm (TensorProduct.map (ω₁₂ (g₁, g₂)) (ωL g₂) (x ⊗ₜ[K] l)) ⊗ₜ[K]
            (ρ₂Dual g₂ m₂ ⊗ₜ[K] ρ₁ g₁ m₁)) = Λ'.1 (Φ.symm (x ⊗ₜ[K] l) ⊗ₜ[K] (m₂ ⊗ₜ[K] m₁))
        rw [hsymm (x ⊗ₜ[K] l)]
        exact Λ'.2 g₂ g₁ (Φ.symm (x ⊗ₜ[K] l) ⊗ₜ[K] (m₂ ⊗ₜ[K] m₁))⟩
      left_inv := fun Λ => Subtype.ext (LinearMap.ext fun y =>
        congrArg Λ.1 (cEq.apply_symm_apply y))
      right_inv := fun Λ' => Subtype.ext (LinearMap.ext fun x =>
        congrArg Λ'.1 (cEq.symm_apply_apply x)) }
  postComp.trans ((howeBranchCurryingEquiv K ω₁₂ ωL ρ₁ ρ₂Dual).symm.trans
    (swapEquiv.trans (howeBranchCurryingEquiv K (swappedJointRep ωAmb) ωL' ρ₂Dual ρ₁)))
/-- Explicit pure-tensor evaluation formula for `seesawReciprocityEquiv`. -/
theorem seesawReciprocityEquiv_eval (hΦ : IsSeesawOscillatorSplitting Φ ωAmb ωL' ω₁₂ ωL)
    (hκ₂ : IsDualContragredientPair κ₂ ρ₂ ρ₂Dual) (f : fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂)
    (z : ΩAmb) (l' : ΩL') (x : Ω₁₂) (l : ΩL) (hsplit : Φ (z ⊗ₜ[K] l') = x ⊗ₜ[K] l)
    (m₁ : Pi₁') (m₂ : Pi₂Dual) : (seesawReciprocityEquiv hΦ hκ₂ f).1
        (bigThetaMk K (swappedJointRep ωAmb) ρ₂Dual (z ⊗ₜ[K] m₂) ⊗ₜ[K] l') m₁ =
      κ₂ (f.1 (bigThetaMk K ω₁₂ ρ₁ (x ⊗ₜ[K] m₁) ⊗ₜ[K] l)) m₂ := by
  change ((howeBranchCurryingEquiv K ω₁₂ ωL ρ₁ ρ₂Dual).symm
      ⟨κ₂.toLinearMap ∘ₗ f.1, _⟩).1 (Φ (z ⊗ₜ[K] l') ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂)) =
    κ₂ (f.1 (bigThetaMk K ω₁₂ ρ₁ (x ⊗ₜ[K] m₁) ⊗ₜ[K] l)) m₂
  rw [hsplit]
  simp [howeBranchCurryingEquiv]
/-- Multiplicity-at-most-one (`Subsingleton`) transfer across seesaw reciprocity. -/
theorem seesaw_subsingleton_iff (hΦ : IsSeesawOscillatorSplitting Φ ωAmb ωL' ω₁₂ ωL)
    (hκ₂ : IsDualContragredientPair κ₂ ρ₂ ρ₂Dual) :
    Subsingleton (fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂) ↔
      Subsingleton (besselBranchHomSubmodule K ωAmb ωL' ρ₁ ρ₂Dual) :=
  (seesawReciprocityEquiv hΦ hκ₂).toEquiv.subsingleton_congr
/-- **Anisotropic Witt-Tower Theta-Vanishing Obstruction**: when `bigThetaQuotient K ω₁₂ ρ₁` is
subsingleton, both Fourier-Jacobi and codimension-one Bessel Hom submodules vanish. -/
theorem theta_vanishing_obstruction (hΦ : IsSeesawOscillatorSplitting Φ ωAmb ωL' ω₁₂ ωL)
    (hκ₂ : IsDualContragredientPair κ₂ ρ₂ ρ₂Dual)
    (hvan : Subsingleton (bigThetaQuotient K ω₁₂ ρ₁)) :
    fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂ = ⊥ ∧
      besselBranchHomSubmodule K ωAmb ωL' ρ₁ ρ₂Dual = ⊥ := by
  have hfj : fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂ = ⊥ := eq_bot_iff.mpr fun _ _ =>
    TensorProduct.ext' fun q _ => by
      rw [hvan.elim q 0, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
  have hsub : Subsingleton (fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂) := ⟨fun a b => Subtype.ext
    (((Submodule.mem_bot K).mp (hfj ▸ a.2)).trans ((Submodule.mem_bot K).mp (hfj ▸ b.2)).symm)⟩
  have hb := (seesaw_subsingleton_iff hΦ hκ₂).mp hsub
  exact ⟨hfj, eq_bot_iff.mpr fun B hB => congrArg Subtype.val (hb.elim ⟨B, hB⟩ 0)⟩
end SeesawReciprocity
section FieldSeesaw
variable {K : Type*} [Field K] [Module K ΩAmb] [Module K ΩL'] [Module K Ω₁₂] [Module K ΩL]
variable [Module K Pi₁'] [Module K Pi₂] [Module K Pi₂Dual]
variable {Φ : (ΩAmb ⊗[K] ΩL') ≃ₗ[K] (Ω₁₂ ⊗[K] ΩL)}
variable {ωAmb : G₁ × G₂ →* (ΩAmb →ₗ[K] ΩAmb)} {ωL' ωLAlt : G₁ →* (ΩL' →ₗ[K] ΩL')}
variable {ω₁₂ : G₁ × G₂ →* (Ω₁₂ →ₗ[K] Ω₁₂)} {ωL : G₂ →* (ΩL →ₗ[K] ΩL)}
variable {ρ₁ : G₁ →* (Pi₁' →ₗ[K] Pi₁')} {ρ₂ : G₂ →* (Pi₂ →ₗ[K] Pi₂)}
variable {ρ₂Dual : G₂ →* (Pi₂Dual →ₗ[K] Pi₂Dual)} {κ₂ : Pi₂ ≃ₗ[K] Module.Dual K Pi₂Dual}
/-- Finiteness transfer and exactness of dimension preservation across seesaw reciprocity. -/
theorem seesawReciprocity_finrank_eq [Module.Finite K (fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂)]
    (hΦ : IsSeesawOscillatorSplitting Φ ωAmb ωL' ω₁₂ ωL)
    (hκ₂ : IsDualContragredientPair κ₂ ρ₂ ρ₂Dual) :
    Module.Finite K (besselBranchHomSubmodule K ωAmb ωL' ρ₁ ρ₂Dual) ∧
      finrank K (fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂) =
        finrank K (besselBranchHomSubmodule K ωAmb ωL' ρ₁ ρ₂Dual) :=
  ⟨Module.Finite.equiv (seesawReciprocityEquiv hΦ hκ₂), (seesawReciprocityEquiv hΦ hκ₂).finrank_eq⟩
/-- Numerical multiplicity-one transfer (`finrank ≤ 1` iff `finrank ≤ 1`). -/
theorem seesaw_multiplicity_one_iff [Module.Finite K (fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂)]
    (hΦ : IsSeesawOscillatorSplitting Φ ωAmb ωL' ω₁₂ ωL)
    (hκ₂ : IsDualContragredientPair κ₂ ρ₂ ρ₂Dual) :
    finrank K (fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂) ≤ 1 ↔
      finrank K (besselBranchHomSubmodule K ωAmb ωL' ρ₁ ρ₂Dual) ≤ 1 := by
  rw [(seesawReciprocity_finrank_eq hΦ hκ₂).2]
/-- Iterated `r`-stage unipotent Bessel reduction isomorphism down to Fourier-Jacobi. -/
def codimOddBesselToFJEquiv (hΦ : IsSeesawOscillatorSplitting Φ ωAmb ωL' ω₁₂ ωL)
    (hκ₂ : IsDualContragredientPair κ₂ ρ₂ ρ₂Dual)
    (MStage : ℕ → Type _) [∀ r, AddCommGroup (MStage r)] [∀ r, Module K (MStage r)]
    (σStage : ∀ r, G₁ →* (MStage r →ₗ[K] MStage r))
    (hBase : equivariantHomSubmodule K (σStage 0) (contragredientRep ρ₁) ≃ₗ[K]
      besselBranchHomSubmodule K ωAmb ωL' ρ₁ ρ₂Dual)
    (hStep : ∀ k, equivariantHomSubmodule K (σStage (k + 1)) (contragredientRep ρ₁) ≃ₗ[K]
      equivariantHomSubmodule K (σStage k) (contragredientRep ρ₁)) :
    ∀ r : ℕ, equivariantHomSubmodule K (σStage r) (contragredientRep ρ₁) ≃ₗ[K]
      fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂
  | 0 => hBase.trans (seesawReciprocityEquiv hΦ hκ₂).symm
  | r + 1 => (hStep r).trans (codimOddBesselToFJEquiv hΦ hκ₂ MStage σStage hBase hStep r)
/-- Finiteness, dimension, multiplicity-one, and base-stage preservation across `(2r + 1)`. -/
theorem codimOddBessel_multOne_iff (hΦ : IsSeesawOscillatorSplitting Φ ωAmb ωL' ω₁₂ ωL)
    (hκ₂ : IsDualContragredientPair κ₂ ρ₂ ρ₂Dual)
    (MStage : ℕ → Type _) [∀ r, AddCommGroup (MStage r)] [∀ r, Module K (MStage r)]
    (σStage : ∀ r, G₁ →* (MStage r →ₗ[K] MStage r))
    (hBase : equivariantHomSubmodule K (σStage 0) (contragredientRep ρ₁) ≃ₗ[K]
      besselBranchHomSubmodule K ωAmb ωL' ρ₁ ρ₂Dual)
    (hStep : ∀ k, equivariantHomSubmodule K (σStage (k + 1)) (contragredientRep ρ₁) ≃ₗ[K]
      equivariantHomSubmodule K (σStage k) (contragredientRep ρ₁)) (r : ℕ)
    [Module.Finite K (equivariantHomSubmodule K (σStage r) (contragredientRep ρ₁))] :
    Module.Finite K (fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂) ∧
      codimOddBesselToFJEquiv hΦ hκ₂ MStage σStage hBase hStep 0 =
        hBase.trans (seesawReciprocityEquiv hΦ hκ₂).symm ∧
      finrank K (equivariantHomSubmodule K (σStage r) (contragredientRep ρ₁)) =
        finrank K (fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂) ∧
      (finrank K (equivariantHomSubmodule K (σStage r) (contragredientRep ρ₁)) ≤ 1 ↔
        finrank K (fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂) ≤ 1) := by
  let e := codimOddBesselToFJEquiv hΦ hκ₂ MStage σStage hBase hStep r
  exact ⟨Module.Finite.equiv e, rfl, e.finrank_eq, by rw [e.finrank_eq]⟩
/-- **Central Character Mismatch Obstruction**: over a characteristic-zero field, if `z₂ ∈ G₂`
acts trivially on `Ω₁₂` and `Ω_L` while negating `Π₂`, both FJ and Bessel Hom spaces vanish. -/
theorem central_char_mismatch_obstruction [CharZero K]
    (hΦ : IsSeesawOscillatorSplitting Φ ωAmb ωL' ω₁₂ ωL)
    (hκ₂ : IsDualContragredientPair κ₂ ρ₂ ρ₂Dual) (z₂ : G₂)
    (hω₁₂ : ∀ x, ω₁₂ (1, z₂) x = x) (hωL : ∀ l, ωL z₂ l = l) (hρ₂ : ∀ v, ρ₂ z₂ v = -v) :
    fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂ = ⊥ ∧
      besselBranchHomSubmodule K ωAmb ωL' ρ₁ ρ₂Dual = ⊥ := by
  have hfj : fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂ = ⊥ := eq_bot_iff.mpr fun f hf =>
    TensorProduct.ext' fun q l => by
      have hq : bigThetaBranchRep K ω₁₂ ρ₁ z₂ q = q :=
        Submodule.Quotient.induction_on _ q fun z => by
          have hid : ω₁₂ (1, z₂) = LinearMap.id := LinearMap.ext hω₁₂
          change Submodule.Quotient.mk (TensorProduct.map (ω₁₂ (1, z₂)) LinearMap.id z) =
            Submodule.Quotient.mk z
          rw [hid, TensorProduct.map_id, LinearMap.id_apply]
      have heq : f (q ⊗ₜ[K] l) = -f (q ⊗ₜ[K] l) := by
        simpa [tensorRep_tmul, hq, hωL l, hρ₂] using hf z₂ (q ⊗ₜ[K] l)
      exact (smul_eq_zero.mp (two_smul K (f (q ⊗ₜ[K] l)) ▸
        add_eq_zero_iff_eq_neg.mpr heq)).resolve_left two_ne_zero
  have hsub : Subsingleton (fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂) := ⟨fun a b => Subtype.ext
    (((Submodule.mem_bot K).mp (hfj ▸ a.2)).trans ((Submodule.mem_bot K).mp (hfj ▸ b.2)).symm)⟩
  have hb := (seesaw_subsingleton_iff hΦ hκ₂).mp hsub
  exact ⟨hfj, eq_bot_iff.mpr fun B hB => congrArg Subtype.val (hb.elim ⟨B, hB⟩ 0)⟩
/-- **Kudla Splitting Twist Omission Obstruction**: over a characteristic-zero field, negating
`ωL' g₁ l'` at a nonzero evaluation point breaks `G₁`-equivariance on the Bessel side. -/
theorem splitting_twist_obstruction [CharZero K]
    (hΦ : IsSeesawOscillatorSplitting Φ ωAmb ωL' ω₁₂ ωL)
    (hκ₂ : IsDualContragredientPair κ₂ ρ₂ ρ₂Dual)
    (f : fourierJacobiHomSubmodule K ω₁₂ ωL ρ₁ ρ₂) (g₁ : G₁)
    (q : bigThetaQuotient K (swappedJointRep ωAmb) ρ₂Dual) (l' : ΩL') (m₁ : Pi₁')
    (hneg : ωLAlt g₁ l' = -ωL' g₁ l')
    (hnz : (seesawReciprocityEquiv hΦ hκ₂ f).1 (q ⊗ₜ[K] l') m₁ ≠ 0) :
    (seesawReciprocityEquiv hΦ hκ₂ f).1 ∉ besselBranchHomSubmodule K ωAmb ωLAlt ρ₁ ρ₂Dual := by
  intro hmem
  let B := seesawReciprocityEquiv hΦ hκ₂ f
  have htrue := congrArg (fun φ : Module.Dual K Pi₁' => φ (ρ₁ g₁ m₁)) (B.2 g₁ (q ⊗ₜ[K] l'))
  have halt := congrArg (fun φ : Module.Dual K Pi₁' => φ (ρ₁ g₁ m₁)) (hmem g₁ (q ⊗ₜ[K] l'))
  simp only [tensorRep_tmul, contragredientRep_apply_self] at htrue halt
  rw [hneg, TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply, htrue] at halt
  exact hnz ((mul_eq_zero.mp (two_mul (B.1 (q ⊗ₜ[K] l') m₁) ▸
    add_eq_zero_iff_eq_neg.mpr halt.symm)).resolve_left two_ne_zero)
end FieldSeesaw
end Carriers
end HoweQuotientAndSeesaw
/-- Inductive seesaw descent ladder `(n + 1, n) ↔ (n, n) ↔ (n, n - 1)` for `2 ≤ n`. -/
theorem seesaw_descent_ladder_finrank {K G₁ G₂ G₃ PiMid : Type*} [Field K] [Group G₁] [Group G₂]
    [Group G₃] [AddCommGroup PiMid] [Module K PiMid] {n : ℕ} (hn : 2 ≤ n)
    {ΩAmbUp ΩLUp' ΩMid₁ ΩLMid ΩMid₂ ΩAmbLow ΩLLow' : Type*}
    [AddCommGroup ΩAmbUp] [Module K ΩAmbUp] [AddCommGroup ΩLUp'] [Module K ΩLUp']
    [AddCommGroup ΩMid₁] [Module K ΩMid₁] [AddCommGroup ΩLMid] [Module K ΩLMid]
    [AddCommGroup ΩMid₂] [Module K ΩMid₂] [AddCommGroup ΩAmbLow] [Module K ΩAmbLow]
    [AddCommGroup ΩLLow'] [Module K ΩLLow'] {ΦUp : (ΩAmbUp ⊗[K] ΩLUp') ≃ₗ[K] (ΩMid₁ ⊗[K] ΩLMid)}
    {ωAmbUp : G₁ × G₂ →* (ΩAmbUp →ₗ[K] ΩAmbUp)} {ωLUp' : G₁ →* (ΩLUp' →ₗ[K] ΩLUp')}
    {ωMid₁ : G₁ × G₂ →* (ΩMid₁ →ₗ[K] ΩMid₁)} {ωLMid : G₂ →* (ΩLMid →ₗ[K] ΩLMid)}
    {ΦLow : (ΩAmbLow ⊗[K] ΩLLow') ≃ₗ[K] (ΩMid₂ ⊗[K] ΩLMid)}
    {ωAmbLow : G₃ × G₂ →* (ΩAmbLow →ₗ[K] ΩAmbLow)} {ωLLow' : G₃ →* (ΩLLow' →ₗ[K] ΩLLow')}
    {ωMid₂ : G₃ × G₂ →* (ΩMid₂ →ₗ[K] ΩMid₂)}
    {ρUp : G₁ →* ((Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K))} {ρMid : G₂ →* (PiMid →ₗ[K] PiMid)}
    {ρMidDual : G₂ →* ((Fin n → K) →ₗ[K] (Fin n → K))}
    {ρLow : G₃ →* ((Fin (n - 1) → K) →ₗ[K] (Fin (n - 1) → K))}
    {κMid : PiMid ≃ₗ[K] Module.Dual K (Fin n → K)}
    [Module.Finite K (fourierJacobiHomSubmodule K ωMid₁ ωLMid ρUp ρMid)]
    [Module.Finite K (fourierJacobiHomSubmodule K ωMid₂ ωLMid ρLow ρMid)]
    (hΦUp : IsSeesawOscillatorSplitting ΦUp ωAmbUp ωLUp' ωMid₁ ωLMid)
    (hΦLow : IsSeesawOscillatorSplitting ΦLow ωAmbLow ωLLow' ωMid₂ ωLMid)
    (hκMid : IsDualContragredientPair κMid ρMid ρMidDual)
    (hFJBridge : fourierJacobiHomSubmodule K ωMid₁ ωLMid ρUp ρMid ≃ₗ[K]
      fourierJacobiHomSubmodule K ωMid₂ ωLMid ρLow ρMid) :
    1 ≤ n - 1 ∧ finrank K (besselBranchHomSubmodule K ωAmbUp ωLUp' ρUp ρMidDual) =
      finrank K (besselBranchHomSubmodule K ωAmbLow ωLLow' ρLow ρMidDual) := by
  refine ⟨by omega, ?_⟩
  rw [← (seesawReciprocity_finrank_eq hΦUp hκMid).2, hFJBridge.finrank_eq,
    (seesawReciprocity_finrank_eq hΦLow hκMid).2]
/-! ## 3. Hyperbolic Witt-Tower Gram Matrices and Unipotent Stage Quotients -/
/-- Rank-2 hyperbolic plane Hermitian Gram matrix `[[0, 1], [1, 0]]` on `Fin 2`. -/
def hyperbolicPlaneGram (E : Type*) [Zero E] [One E] : Matrix (Fin 2) (Fin 2) E :=
  Matrix.of ![![0, 1], ![1, 0]]
/-- `hyperbolicPlaneGram E` is Hermitian with invertible determinant `-1`. -/
theorem hyperbolicPlaneGram_isHermitian (E : Type*) [CommRing E] [StarRing E] :
    IsHermitianGram (hyperbolicPlaneGram E) := ⟨Matrix.ext fun i j => by
  fin_cases i
  all_goals fin_cases j
  all_goals simp [hyperbolicPlaneGram, Matrix.conjTranspose_apply], by
  rw [Matrix.det_fin_two]
  simp [hyperbolicPlaneGram]⟩
/-- Dimension sequence `k + 2 * r` of an `r`-step hyperbolic Witt tower over base rank `k`. -/
def hyperbolicTowerDim (k : ℕ) : ℕ → ℕ
  | 0 => k
  | r + 1 => hyperbolicTowerDim k r + 2
/-- Closed formula `hyperbolicTowerDim k r = k + 2 * r`. -/
@[scoped simp] theorem hyperbolicTowerDim_eq (k r : ℕ) : hyperbolicTowerDim k r = k + 2 * r := by
  induction r with
  | zero => simp [hyperbolicTowerDim]
  | succ r ih =>
    simp only [hyperbolicTowerDim, ih]
    ring
/-- Single hyperbolic plane orthogonal attachment `H₀ ⊥ H` on `Fin (k + 2)`. -/
def attachHyperbolicPlane {k : ℕ} {E : Type*} [Zero E] [One E] (H₀ : Matrix (Fin k) (Fin k) E) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) E :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks H₀ 0 0 (hyperbolicPlaneGram E))
/-- Attaching one hyperbolic plane negates the determinant (`det(H₀ ⊥ H) = -det(H₀)`). -/
theorem attachHyperbolicPlane_det {k : ℕ} {E : Type*} [CommRing E]
    (H₀ : Matrix (Fin k) (Fin k) E) : (attachHyperbolicPlane H₀).det = -H₀.det := by
  unfold attachHyperbolicPlane
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two]
  simp [hyperbolicPlaneGram]
/-- Attaching a hyperbolic plane preserves nondegenerate Hermitian Gram structure. -/
theorem attachHyperbolicPlane_isHermitian {k : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H₀ : Matrix (Fin k) (Fin k) E} (hH₀ : IsHermitianGram H₀) :
    IsHermitianGram (attachHyperbolicPlane H₀) := by
  have hblock : (Matrix.fromBlocks H₀ 0 0 (hyperbolicPlaneGram E))ᴴ =
      Matrix.fromBlocks H₀ 0 0 (hyperbolicPlaneGram E) := by
    rw [Matrix.fromBlocks_conjTranspose, hH₀.1, (hyperbolicPlaneGram_isHermitian E).1]
    simp
  refine ⟨Matrix.ext fun i j => ?_, (attachHyperbolicPlane_det H₀).symm ▸ hH₀.2.neg⟩
  simpa [attachHyperbolicPlane, Matrix.conjTranspose_apply] using
    congrFun (congrFun hblock (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
/-- Iterated `r`-plane hyperbolic Witt tower Gram matrix `H₀ ⊥ H^r`. -/
def iteratedHyperbolicGram {k : ℕ} {E : Type*} [Zero E] [One E] (H₀ : Matrix (Fin k) (Fin k) E) :
    (r : ℕ) → Matrix (Fin (hyperbolicTowerDim k r)) (Fin (hyperbolicTowerDim k r)) E
  | 0 => H₀
  | r + 1 => attachHyperbolicPlane (iteratedHyperbolicGram H₀ r)
/-- Every stage `r` of `iteratedHyperbolicGram` is a nondegenerate Hermitian Gram matrix. -/
theorem iteratedHyperbolicGram_isHermitian {k : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {H₀ : Matrix (Fin k) (Fin k) E} (hH₀ : IsHermitianGram H₀) (r : ℕ) :
    IsHermitianGram (iteratedHyperbolicGram H₀ r) := by
  induction r with
  | zero => exact hH₀
  | succ _ ih => exact attachHyperbolicPlane_isHermitian ih
section UnipotentStage
variable {K G₁ N MUp : Type*} [CommRing K] [Group G₁] [Group N] [AddCommGroup MUp] [Module K MUp]
/-- Twisted unipotent Bessel-Whittaker coinvariant submodule spanned by `σ(1, u) m - ψ_N(u) • m`. -/
def unipotentStageSubmodule (σ : G₁ × N →* (MUp →ₗ[K] MUp)) (ψN : N →* Kˣ) : Submodule K MUp :=
  Submodule.span K { w : MUp | ∃ (u : N) (m : MUp), w = σ (1, u) m - (ψN u : K) • m }
/-- Twisted unipotent coinvariant quotient `MUp / I_{N, ψ_N}` for Bessel stage reduction. -/
def unipotentStageQuotient (σ : G₁ × N →* (MUp →ₗ[K] MUp)) (ψN : N →* Kˣ) : Type _ :=
  MUp ⧸ unipotentStageSubmodule (K := K) σ ψN
/-- Scoped `AddCommGroup` structure on `unipotentStageQuotient`. -/
scoped instance unipotentStageAddGroup (σ : G₁ × N →* (MUp →ₗ[K] MUp)) (ψN : N →* Kˣ) :
    AddCommGroup (unipotentStageQuotient (K := K) σ ψN) :=
  Submodule.Quotient.addCommGroup (unipotentStageSubmodule (K := K) σ ψN)
/-- Scoped `Module K` structure on `unipotentStageQuotient`. -/
scoped instance unipotentStageModule (σ : G₁ × N →* (MUp →ₗ[K] MUp)) (ψN : N →* Kˣ) :
    Module K (unipotentStageQuotient (K := K) σ ψN) :=
  Submodule.Quotient.module (unipotentStageSubmodule (K := K) σ ψN)
end UnipotentStage
/-- Induced `G₁`-representation on the twisted unipotent stage quotient `MUp_{N, ψ_N}`. -/
def unipotentStageRep (K : Type*) [CommRing K] {G₁ N MUp : Type*} [Group G₁] [Group N]
    [AddCommGroup MUp] [Module K MUp] (σ : G₁ × N →* (MUp →ₗ[K] MUp)) (ψN : N →* Kˣ) :
    G₁ →* (unipotentStageQuotient (K := K) σ ψN →ₗ[K] unipotentStageQuotient (K := K) σ ψN) where
  toFun g₁ := Submodule.mapQ
    (unipotentStageSubmodule (K := K) σ ψN) (unipotentStageSubmodule (K := K) σ ψN)
    (σ (g₁, 1)) (by
      unfold unipotentStageSubmodule
      rw [Submodule.span_le]
      rintro w ⟨u, m, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul]
      have hcomm : σ (g₁, 1) (σ (1, u) m) = σ (1, u) (σ (g₁, 1) m) := by
        simpa only [map_mul, End.mul_eq_comp, LinearMap.comp_apply] using
          congrArg (fun f : MUp →ₗ[K] MUp => f m) (congrArg σ (Prod.ext (by simp) (by simp) :
            (g₁, (1 : N)) * ((1 : G₁), u) = ((1 : G₁), u) * (g₁, (1 : N))))
      exact hcomm ▸ Submodule.subset_span ⟨u, σ (g₁, 1) m, rfl⟩)
  map_one' := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun m => by
    change Submodule.Quotient.mk (σ (1, 1) m) = Submodule.Quotient.mk m
    rw [show ((1 : G₁), (1 : N)) = 1 from rfl, map_one, End.one_eq_id, LinearMap.id_apply]
  map_mul' g₁ h₁ := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun m => by
    change Submodule.Quotient.mk (σ (g₁ * h₁, 1) m) =
      Submodule.Quotient.mk (σ (g₁, 1) (σ (h₁, 1) m))
    rw [show (g₁ * h₁, (1 : N)) = (g₁, (1 : N)) * (h₁, (1 : N)) from Prod.ext (by simp) (by simp),
      map_mul, End.mul_eq_comp, LinearMap.comp_apply]
/-- Levi `G₁`-equivariance and twisted `N`-coinvariance on `unipotentStageQuotient`. -/
theorem unipotentStageRep_coinvariant {K G₁ N MUp : Type*} [CommRing K] [Group G₁] [Group N]
    [AddCommGroup MUp] [Module K MUp] (σ : G₁ × N →* (MUp →ₗ[K] MUp)) (ψN : N →* Kˣ)
    (g₁ : G₁) (u : N) (m : MUp) :
    unipotentStageRep K σ ψN g₁ ((unipotentStageSubmodule (K := K) σ ψN).mkQ m) =
        (unipotentStageSubmodule (K := K) σ ψN).mkQ (σ (g₁, 1) m) ∧
      (unipotentStageSubmodule (K := K) σ ψN).mkQ (σ (1, u) m) =
        (ψN u : K) • (unipotentStageSubmodule (K := K) σ ψN).mkQ m := by
  refine ⟨rfl, ?_⟩
  rw [← sub_eq_zero, ← map_smul, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨u, m, rfl⟩)
/-! ## 4. Concrete Rank-At-Least-Two Ground Realizations and Sharpness Witnesses -/
private theorem fin2_mat_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext fun i j => by
  fin_cases i
  all_goals fin_cases j
  exacts [h00, h01, h10, h11]
private theorem fin3_funext {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := funext fun i => by
  fin_cases i
  exacts [h0, h1, h2]
/-- Concrete `(3, 2)` seesaw split over `ℚ`: `subGram = I₂`, `lineNorm = 3`, `skewGram = J₂`. -/
def ratSeesawSplit32 : SeesawOrthogonalSplit 2 2 ℚ :=
  ⟨Matrix.diagonal ![1, 1], 3, Matrix.of ![![0, 1], ![-1, 0]]⟩
/-- Non-scalar Pythagorean rational unitary matrix `[[3/5, -4/5], [4/5, 3/5]]` in `U(2, ℚ)`. -/
def ratPythagoreanUnitary2 : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![3 / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
/-- Non-scalar unipotent symplectic matrix `[[1, 2], [0, 1]]` in `U(J₂, ℚ)`. -/
def ratShearSkewUnitary2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 2], ![0, 1]]
/-- `ratSeesawSplit32` is an admissible `(3, 2)` seesaw orthogonal split over `ℚ`. -/
theorem ratSeesawSplit32_isAdmissible : IsAdmissibleSeesawSplit ratSeesawSplit32 :=
  ⟨⟨fin2_mat_ext (by simp [ratSeesawSplit32]) (by simp [ratSeesawSplit32])
      (by simp [ratSeesawSplit32]) (by simp [ratSeesawSplit32]), by simp [ratSeesawSplit32]⟩,
    rfl, isUnit_iff_ne_zero.mpr (by norm_num [ratSeesawSplit32]),
    ⟨fin2_mat_ext (by simp [ratSeesawSplit32]) (by simp [ratSeesawSplit32])
      (by simp [ratSeesawSplit32]) (by simp [ratSeesawSplit32]), by
      rw [Matrix.det_fin_two]
      simp [ratSeesawSplit32]⟩⟩
/-- Ground skew-Hermitian witness on `Fin 2` over `ℚ`. -/
theorem ratSeesawSplit32_skewGram_isSkew : IsSkewHermitianGram ratSeesawSplit32.skewGram :=
  ratSeesawSplit32_isAdmissible.2.2.2
/-- Non-scalar rational unitary and skew-unitary isometry witnesses on `Fin 2`. -/
theorem ratSeesaw32_isometries : IsUnitaryIsometry ratSeesawSplit32.subGram ratPythagoreanUnitary2 ∧
      IsUnitaryIsometry ratSeesawSplit32.skewGram ratShearSkewUnitary2 := by
  refine ⟨fin2_mat_ext ?_ ?_ ?_ ?_, fin2_mat_ext ?_ ?_ ?_ ?_⟩
  all_goals norm_num [ratSeesawSplit32, ratPythagoreanUnitary2, ratShearSkewUnitary2,
    Matrix.mul_apply, Fin.sum_univ_two]
/-- Seesaw dual-pair commutativity and ambient skew-unitary invariance on `(3, 2)` over `ℚ`. -/
theorem ratSeesaw32_comm_and_ambient : weilSplitBranchEmbed 2 ratPythagoreanUnitary2 (-1 : ℚ) *
        weilDiagRightEmbed 2 ratShearSkewUnitary2 = weilDiagRightEmbed 2 ratShearSkewUnitary2 *
        weilSplitBranchEmbed 2 ratPythagoreanUnitary2 (-1 : ℚ) ∧
      IsUnitaryIsometry (weilAmbientGram ratSeesawSplit32)
        (weilSplitBranchEmbed 2 ratPythagoreanUnitary2 (-1 : ℚ) *
          weilDiagRightEmbed 2 ratShearSkewUnitary2) :=
  weilSeesaw_comm_and_isometry ratSeesawSplit32 ratSeesaw32_isometries.1
    (u₀ := (-1 : ℚ)) (by norm_num) ratSeesaw32_isometries.2
/-- Concrete `(4, 3)` seesaw split over `ℂ`: `diag(1, -1, 1)`, `δ₀ = 2`, `diag(i, -i, i)`. -/
def complexSeesawSplit43 : SeesawOrthogonalSplit 3 3 ℂ :=
  ⟨Matrix.diagonal ![1, -1, 1], 2, Matrix.diagonal ![Complex.I, -Complex.I, Complex.I]⟩
/-- Non-scalar reflection unitary matrix `diag(1, -1, -1)` in `U(3, ℂ)`. -/
def complexReflUnitary3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, -1, -1]
/-- `complexSeesawSplit43` is an admissible `(4, 3)` seesaw split over `ℂ`. -/
theorem complexSeesawSplit43_isAdmissible : IsAdmissibleSeesawSplit complexSeesawSplit43 := by
  refine ⟨⟨?_, isUnit_iff_ne_zero.mpr ?_⟩, by simp [complexSeesawSplit43],
    isUnit_iff_ne_zero.mpr (by norm_num [complexSeesawSplit43]), ⟨?_, isUnit_iff_ne_zero.mpr ?_⟩⟩
  · change (Matrix.diagonal ![1, -1, 1] : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = _
    rw [Matrix.diagonal_conjTranspose]
    exact congrArg Matrix.diagonal (fin3_funext (by simp) (by simp) (by simp))
  · rw [show complexSeesawSplit43.subGram = Matrix.diagonal ![1, -1, 1] from rfl,
      Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  · change (Matrix.diagonal ![Complex.I, -Complex.I, Complex.I])ᴴ =
      -Matrix.diagonal ![Complex.I, -Complex.I, Complex.I]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_neg]
    exact congrArg Matrix.diagonal (fin3_funext (by simp) (by simp) (by simp))
  · rw [show complexSeesawSplit43.skewGram = Matrix.diagonal ![Complex.I, -Complex.I, Complex.I]
      from rfl, Matrix.det_diagonal, Fin.prod_univ_three]
    simp [Complex.I_ne_zero]
/-- Ground verification of `(4, 3)` seesaw commutativity and ambient isometry over `ℂ`. -/
theorem complexSeesaw43_comm_and_isometry :
    IsUnitaryIsometry complexSeesawSplit43.subGram complexReflUnitary3 ∧
      IsUnitaryIsometry complexSeesawSplit43.skewGram complexReflUnitary3 ∧
      weilSplitBranchEmbed 3 complexReflUnitary3 Complex.I *
          weilDiagRightEmbed 3 complexReflUnitary3 = weilDiagRightEmbed 3 complexReflUnitary3 *
          weilSplitBranchEmbed 3 complexReflUnitary3 Complex.I ∧
      IsUnitaryIsometry (weilAmbientGram complexSeesawSplit43)
        (weilSplitBranchEmbed 3 complexReflUnitary3 Complex.I *
          weilDiagRightEmbed 3 complexReflUnitary3) := by
  have hdiag : ∀ (d : Fin 3 → ℂ), IsUnitaryIsometry (Matrix.diagonal d) complexReflUnitary3 :=
    fun d => by
      unfold IsUnitaryIsometry complexReflUnitary3
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (fin3_funext (by simp) (by simp) (by simp))
  have hmain := weilSeesaw_comm_and_isometry complexSeesawSplit43 (hdiag _)
    (u₀ := Complex.I) (by simp) (hdiag _)
  exact ⟨hdiag _, hdiag _, hmain.1, hmain.2⟩
/-- Two-eigenvalue reflection torus representation `p ↦ diag(c₀(p), c₁(p), ..., c₁(p))`. -/
def diagSignRep (K : Type*) [CommRing K] {S : Type*} [Monoid S] (d : ℕ) (c₀ c₁ : S →* ℤˣ) :
    S →* ((Fin (d + 2) → K) →ₗ[K] (Fin (d + 2) → K)) where
  toFun p :=
    { toFun := fun v i => if i = 0 then (c₀ p : ℤ) • v i else (c₁ p : ℤ) • v i
      map_add' := fun _ _ => funext fun i => by
        by_cases hi : i = 0
        all_goals simp [hi, smul_add]
      map_smul' := fun c v => funext fun i => by
        by_cases hi : i = 0
        · subst hi
          exact smul_comm (c₀ p : ℤ) c (v 0)
        · simp only [Pi.smul_apply, hi, ↓reduceIte, RingHom.id_apply]
          exact smul_comm (c₁ p : ℤ) c (v i) }
  map_one' := LinearMap.ext fun _ => funext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => funext fun i => by
    by_cases hi : i = 0
    all_goals simp [hi, End.mul_eq_comp, mul_smul]
/-- Pointwise coordinate evaluation of `diagSignRep`. -/
@[scoped simp] theorem diagSignRep_apply (K : Type*) [CommRing K] {S : Type*} [Monoid S] (d : ℕ)
    (c₀ c₁ : S →* ℤˣ) (p : S) (v : Fin (d + 2) → K) (i : Fin (d + 2)) :
    diagSignRep K d c₀ c₁ p v i = if i = 0 then (c₀ p : ℤ) • v i else (c₁ p : ℤ) • v i := rfl
/-- Hyperplane reflection representation of `Equiv.Perm (Fin 2)` on `Fin (d + 2) → K`. -/
def coordReflRep (K : Type*) [CommRing K] (d : ℕ) :
    Equiv.Perm (Fin 2) →* ((Fin (d + 2) → K) →ₗ[K] (Fin (d + 2) → K)) :=
  diagSignRep K d 1 Equiv.Perm.sign
/-- Coordinate `0` is invariant under `coordReflRep`, and `swap 0 1` negates `v - v 0 • e₀`. -/
theorem coordReflRep_swap_decomp {K : Type*} [CommRing K] (d : ℕ) (v : Fin (d + 2) → K) :
    (∀ s, coordReflRep K d s v 0 = v 0) ∧
      coordReflRep K d (Equiv.swap 0 1) (v - v 0 • Pi.single 0 1) = -(v - v 0 • Pi.single 0 1) := by
  refine ⟨fun _ => by simp [coordReflRep], funext fun i => ?_⟩
  by_cases hi : i = 0
  all_goals simp [coordReflRep, hi]
private theorem coord_swap_eval {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (F : (Fin (d + 2) → K) → K) (hsub : ∀ u v, F (u - v) = F u - F v)
    (hsmul : ∀ (r : K) u, F (r • u) = r * F u)
    (hswap : ∀ u, F (coordReflRep K d (Equiv.swap 0 1) u) = F u)
    (v : Fin (d + 2) → K) : F v = v 0 * F (Pi.single 0 1) := by
  let w := v - v 0 • Pi.single 0 1
  have hneg : F w = -F w := by
    calc F w = F (coordReflRep K d (Equiv.swap 0 1) w) := (hswap w).symm
      _ = F (0 - w) := by rw [(coordReflRep_swap_decomp d v).2, zero_sub]
      _ = -F w := by rw [hsub, show F 0 = 0 by simpa using hsub 0 0, zero_sub]
  have hw0 := (mul_eq_zero.mp (two_mul (F w) ▸ add_eq_zero_iff_eq_neg.mpr hneg)).resolve_left
    two_ne_zero
  exact sub_eq_zero.mp (by simpa [w, hsub, hsmul] using hw0)
/-- Tensor product of two `K`-linear functionals `(u ⊗ₜ v) ↦ φ u * ψ v`. -/
def tensorLinearForm {K U V : Type*} [CommRing K] [AddCommGroup U] [Module K U] [AddCommGroup V]
    [Module K V] (φ : U →ₗ[K] K) (ψ : V →ₗ[K] K) : (U ⊗[K] V) →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map φ ψ)
/-- Pure-tensor evaluation of `tensorLinearForm`. -/
@[scoped simp] theorem tensorLinearForm_tmul {K U V : Type*} [CommRing K] [AddCommGroup U]
    [Module K U] [AddCommGroup V] [Module K V] (φ : U →ₗ[K] K) (ψ : V →ₗ[K] K) (u : U) (v : V) :
    tensorLinearForm φ ψ (u ⊗ₜ[K] v) = φ u * ψ v := by simp [tensorLinearForm]
/-- Concrete oscillator representation of `S₂ × S₂` on `Fin (d + 2) → K` via `p.1`. -/
def concreteOscRep (K : Type*) [CommRing K] (d : ℕ) :
    Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) →* ((Fin (d + 2) → K) →ₗ[K] (Fin (d + 2) → K)) :=
  { toFun := fun p => coordReflRep K d p.1, map_one' := map_one _,
    map_mul' := fun _ _ => map_mul _ _ _ }
/-- Concrete branching representation of `S₂ × S₂` on `Fin (d + 2) → K` via `p.2`. -/
def concreteBranchRep (K : Type*) [CommRing K] (d : ℕ) :
    Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) →* ((Fin (d + 2) → K) →ₗ[K] (Fin (d + 2) → K)) :=
  { toFun := fun p => coordReflRep K d p.2, map_one' := map_one _,
    map_mul' := fun _ _ => map_mul _ _ _ }
/-- Concrete sub-Weil representation `ω₁₂` on `Fin (d₁ + 2) → K` driven by the left factor. -/
def concreteSubWeilRep (K : Type*) [CommRing K] (d₁ : ℕ) :
    (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) × (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) →*
      ((Fin (d₁ + 2) → K) →ₗ[K] (Fin (d₁ + 2) → K)) :=
  { toFun := fun pq => coordReflRep K d₁ pq.1.1, map_one' := map_one _,
    map_mul' := fun _ _ => map_mul _ _ _ }
/-- Concrete ambient Weil representation `ω_{amb}` on `Fin (d₂ + 2) → K` driven by the right. -/
def concreteAmbWeilRep (K : Type*) [CommRing K] (d₂ : ℕ) :
    (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) × (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) →*
      ((Fin (d₂ + 2) → K) →ₗ[K] (Fin (d₂ + 2) → K)) :=
  { toFun := fun pq => coordReflRep K d₂ pq.2.1, map_one' := map_one _,
    map_mul' := fun _ _ => map_mul _ _ _ }
/-- `TensorProduct.comm` realizes `IsSeesawOscillatorSplitting` across all ranks `(d₁+2, d₂+2)`. -/
theorem concreteComm_isOscSplitting (K : Type*) [CommRing K] (d₁ d₂ : ℕ) :
    IsSeesawOscillatorSplitting (TensorProduct.comm K (Fin (d₂ + 2) → K) (Fin (d₁ + 2) → K))
      (concreteAmbWeilRep K d₂) (concreteOscRep K d₁)
      (concreteSubWeilRep K d₁) (concreteOscRep K d₂) := fun _ _ z =>
  TensorProduct.inductionOn z (fun _ _ => rfl) (fun _ _ hx hy => by simp [map_add, hx, hy])
/-- Basis invariant form `(a ⊗ₜ b) ⊗ₜ (m₁ ⊗ₜ m₂) ↦ (a 0 * b 0) * (m₁ 0 * m₂ 0)`. -/
def concreteSeesawBasisForm (K : Type*) [CommRing K] (d₁ d₂ : ℕ) :
    invariantSeesawForms K (concreteSubWeilRep K d₁) (concreteOscRep K d₂)
      (concreteBranchRep K d₁) (concreteBranchRep K d₂) where
  val := tensorLinearForm (tensorLinearForm (LinearMap.proj 0) (LinearMap.proj 0))
    (tensorLinearForm (LinearMap.proj 0) (LinearMap.proj 0))
  property g₁ g₂ w := by
    let F : (((Fin (d₁ + 2) → K) ⊗[K] (Fin (d₂ + 2) → K)) ⊗[K]
        ((Fin (d₁ + 2) → K) ⊗[K] (Fin (d₂ + 2) → K))) →ₗ[K] K :=
      tensorLinearForm (tensorLinearForm (LinearMap.proj 0) (LinearMap.proj 0))
        (tensorLinearForm (LinearMap.proj 0) (LinearMap.proj 0))
    suffices hmap : F.comp (TensorProduct.map
        (TensorProduct.map (concreteSubWeilRep K d₁ (g₁, g₂)) (concreteOscRep K d₂ g₂))
        (TensorProduct.map (concreteBranchRep K d₁ g₁) (concreteBranchRep K d₂ g₂))) = F from
      DFunLike.congr_fun hmap w
    apply (seesawUncurryEquiv K _ _ _ _).injective
    refine TensorProduct.ext' fun a m₁ => LinearMap.ext fun b => LinearMap.ext fun m₂ => ?_
    change F ((coordReflRep K d₁ g₁.1 a ⊗ₜ[K] coordReflRep K d₂ g₂.1 b) ⊗ₜ[K]
        (coordReflRep K d₁ g₁.2 m₁ ⊗ₜ[K] coordReflRep K d₂ g₂.2 m₂)) =
      F ((a ⊗ₜ[K] b) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂))
    simp [F, (coordReflRep_swap_decomp _ _).1]
/-- Explicit 1-dimensional `LinearEquiv` from `K` onto the concrete Fourier-Jacobi Hom submodule. -/
def concreteFJOneDimEquiv (K : Type*) [Field K] [CharZero K] (d₁ d₂ : ℕ) :
    K ≃ₗ[K] fourierJacobiHomSubmodule K (concreteSubWeilRep K d₁) (concreteOscRep K d₂)
      (concreteBranchRep K d₁) (contragredientRep (concreteBranchRep K d₂)) :=
  let e1 : Fin (d₁ + 2) → K := Pi.single 0 1
  let e2 : Fin (d₂ + 2) → K := Pi.single 0 1
  let baseVec := (e1 ⊗ₜ[K] e2) ⊗ₜ[K] (e1 ⊗ₜ[K] e2)
  ({ toFun := fun r => r • concreteSeesawBasisForm K d₁ d₂
     map_add' := fun r s => add_smul r s _
     map_smul' := fun _ _ => by simp [mul_smul]
     invFun := fun Λ => Λ.1 baseVec
     left_inv := fun _ => by simp [concreteSeesawBasisForm, baseVec, e1, e2]
     right_inv := fun Λ => Subtype.ext <| (seesawUncurryEquiv K _ _ _ _).injective <|
       TensorProduct.ext' fun a m₁ => LinearMap.ext fun b => LinearMap.ext fun m₂ => by
         change (Λ.1 baseVec • (concreteSeesawBasisForm K d₁ d₂).1)
             ((a ⊗ₜ[K] b) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂)) = Λ.1 ((a ⊗ₜ[K] b) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂))
         have h1 := coord_swap_eval (fun x => Λ.1 ((x ⊗ₜ[K] b) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂)))
           (fun _ _ => by simp [TensorProduct.sub_tmul, map_sub])
           (fun _ _ => by simp [TensorProduct.smul_tmul, map_smul, smul_eq_mul]) (fun u => by
             simpa [concreteSubWeilRep, concreteOscRep, concreteBranchRep] using
               Λ.2 (Equiv.swap 0 1, 1) (1, 1) ((u ⊗ₜ[K] b) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂))) a
         have h2 := coord_swap_eval (fun x => Λ.1 ((e1 ⊗ₜ[K] x) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂)))
           (fun _ _ => by simp [TensorProduct.tmul_sub, TensorProduct.sub_tmul, map_sub])
           (fun _ _ => by simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul, map_smul])
           (fun u => by
             simpa [concreteSubWeilRep, concreteOscRep, concreteBranchRep] using
               Λ.2 (1, 1) (Equiv.swap 0 1, 1) ((e1 ⊗ₜ[K] u) ⊗ₜ[K] (m₁ ⊗ₜ[K] m₂))) b
         have h3 := coord_swap_eval (fun x => Λ.1 ((e1 ⊗ₜ[K] e2) ⊗ₜ[K] (x ⊗ₜ[K] m₂)))
           (fun _ _ => by simp [TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub])
           (fun _ _ => by simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul])
           (fun u => by
             simpa [concreteSubWeilRep, concreteOscRep, concreteBranchRep] using
               Λ.2 (1, Equiv.swap 0 1) (1, 1) ((e1 ⊗ₜ[K] e2) ⊗ₜ[K] (u ⊗ₜ[K] m₂))) m₁
         have h4 := coord_swap_eval (fun x => Λ.1 ((e1 ⊗ₜ[K] e2) ⊗ₜ[K] (e1 ⊗ₜ[K] x)))
           (fun _ _ => by simp [TensorProduct.tmul_sub, map_sub])
           (fun _ _ => by simp [TensorProduct.tmul_smul, map_smul]) (fun u => by
             simpa [concreteSubWeilRep, concreteOscRep, concreteBranchRep] using
               Λ.2 (1, 1) (1, Equiv.swap 0 1) ((e1 ⊗ₜ[K] e2) ⊗ₜ[K] (e1 ⊗ₜ[K] u))) m₂
         rw [h1, h2, h3, h4]
         simp only [concreteSeesawBasisForm, LinearMap.smul_apply, tensorLinearForm_tmul,
           LinearMap.proj_apply, smul_eq_mul]
         ring
     } : K ≃ₗ[K] _).trans
    (howeBranchCurryingEquiv K (concreteSubWeilRep K d₁) (concreteOscRep K d₂)
      (concreteBranchRep K d₁) (concreteBranchRep K d₂))
/-- `concreteFJOneDimEquiv` sends `1 : K` to the curried `concreteSeesawBasisForm`. -/
theorem concreteFJOneDimEquiv_one (K : Type*) [Field K] [CharZero K] (d₁ d₂ : ℕ) :
    concreteFJOneDimEquiv K d₁ d₂ 1 =
      howeBranchCurryingEquiv K (concreteSubWeilRep K d₁) (concreteOscRep K d₂)
        (concreteBranchRep K d₁) (concreteBranchRep K d₂) (concreteSeesawBasisForm K d₁ d₂) := by
  simp [concreteFJOneDimEquiv]
/-- Scoped `Module.Finite` instance for the concrete Fourier-Jacobi Hom submodule. -/
scoped instance concreteFJFinite (K : Type*) [Field K] [CharZero K] (d₁ d₂ : ℕ) :
    Module.Finite K (fourierJacobiHomSubmodule K (concreteSubWeilRep K d₁) (concreteOscRep K d₂)
      (concreteBranchRep K d₁) (contragredientRep (concreteBranchRep K d₂))) :=
  Module.Finite.equiv (concreteFJOneDimEquiv K d₁ d₂)
/-- Scoped `Module.Finite` instance for the concrete codimension-one Bessel Hom submodule. -/
scoped instance concreteBesselFinite (K : Type*) [Field K] [CharZero K] (d₁ d₂ : ℕ) :
    Module.Finite K (besselBranchHomSubmodule K (concreteAmbWeilRep K d₂) (concreteOscRep K d₁)
      (concreteBranchRep K d₁) (concreteBranchRep K d₂)) :=
  Module.Finite.equiv ((concreteFJOneDimEquiv K d₁ d₂).trans
    (seesawReciprocityEquiv (concreteComm_isOscSplitting K d₁ d₂)
      (κ₂ := LinearEquiv.refl K _) (fun _ _ => rfl)))
/-- Concrete basis Fourier-Jacobi intertwiner over `ℚ` on rank-2 carriers (`Fin 2 → ℚ`). -/
def ratGroundFJBasis : fourierJacobiHomSubmodule ℚ (concreteSubWeilRep ℚ 0) (concreteOscRep ℚ 0)
      (concreteBranchRep ℚ 0) (contragredientRep (concreteBranchRep ℚ 0)) :=
  concreteFJOneDimEquiv ℚ 0 0 1
/-- Ground witness over `ℚ`: both Fourier-Jacobi and Bessel Hom spaces have `finrank = 1`. -/
theorem ratGroundSeesaw_finrank_and_eval :
    finrank ℚ (fourierJacobiHomSubmodule ℚ (concreteSubWeilRep ℚ 0) (concreteOscRep ℚ 0)
        (concreteBranchRep ℚ 0) (contragredientRep (concreteBranchRep ℚ 0))) = 1 ∧
      finrank ℚ (besselBranchHomSubmodule ℚ (concreteAmbWeilRep ℚ 0) (concreteOscRep ℚ 0)
        (concreteBranchRep ℚ 0) (concreteBranchRep ℚ 0)) = 1 ∧
      (seesawReciprocityEquiv (concreteComm_isOscSplitting ℚ 0 0)
          (κ₂ := LinearEquiv.refl ℚ _) (fun _ _ => rfl) ratGroundFJBasis).1
        (bigThetaMk ℚ (swappedJointRep (concreteAmbWeilRep ℚ 0)) (concreteBranchRep ℚ 0)
          (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 0 1) ⊗ₜ[ℚ] Pi.single 0 1) (Pi.single 0 1) = 1 := by
  have hfj := (concreteFJOneDimEquiv ℚ 0 0).finrank_eq.symm.trans (finrank_self ℚ)
  refine ⟨hfj, (seesawReciprocity_finrank_eq (concreteComm_isOscSplitting ℚ 0 0)
    (κ₂ := LinearEquiv.refl ℚ _) (fun _ _ => rfl)).2.symm.trans hfj, ?_⟩
  rw [seesawReciprocityEquiv_eval (concreteComm_isOscSplitting ℚ 0 0)
    (κ₂ := LinearEquiv.refl ℚ _) (fun _ _ => rfl) ratGroundFJBasis
    (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1) rfl]
  simp [ratGroundFJBasis, concreteFJOneDimEquiv_one, concreteSeesawBasisForm]
/-- Concrete `(4, 3)` codimension-one Bessel basis functional over `ℂ`. -/
noncomputable def complexBessel43Basis :
    besselBranchHomSubmodule ℂ (concreteAmbWeilRep ℂ 1) (concreteOscRep ℂ 2)
      (concreteBranchRep ℂ 2) (concreteBranchRep ℂ 1) :=
  seesawReciprocityEquiv (concreteComm_isOscSplitting ℂ 2 1)
    (κ₂ := LinearEquiv.refl ℂ _) (fun _ _ => rfl) (concreteFJOneDimEquiv ℂ 2 1 1)
/-- Concrete `(3, 2)` codimension-one Bessel basis functional over `ℂ`. -/
noncomputable def complexBessel32Basis :
    besselBranchHomSubmodule ℂ (concreteAmbWeilRep ℂ 1) (concreteOscRep ℂ 0)
      (concreteBranchRep ℂ 0) (concreteBranchRep ℂ 1) :=
  seesawReciprocityEquiv (concreteComm_isOscSplitting ℂ 0 1)
    (κ₂ := LinearEquiv.refl ℂ _) (fun _ _ => rfl) (concreteFJOneDimEquiv ℂ 0 1 1)
/-- Ground inductive descent `(4, 3) → (3, 3) → (3, 2)` over `ℂ` at `n = 3`. -/
theorem complexDescent43To32_spec :
    finrank ℂ (besselBranchHomSubmodule ℂ (concreteAmbWeilRep ℂ 1) (concreteOscRep ℂ 2)
        (concreteBranchRep ℂ 2) (concreteBranchRep ℂ 1)) =
      finrank ℂ (besselBranchHomSubmodule ℂ (concreteAmbWeilRep ℂ 1) (concreteOscRep ℂ 0)
        (concreteBranchRep ℂ 0) (concreteBranchRep ℂ 1)) ∧
      finrank ℂ (besselBranchHomSubmodule ℂ (concreteAmbWeilRep ℂ 1) (concreteOscRep ℂ 0)
        (concreteBranchRep ℂ 0) (concreteBranchRep ℂ 1)) = 1 ∧ complexBessel43Basis.1
        (bigThetaMk ℂ (swappedJointRep (concreteAmbWeilRep ℂ 1)) (concreteBranchRep ℂ 1)
          (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) ⊗ₜ[ℂ] Pi.single 0 1) (Pi.single 0 1) = 1 ∧
      complexBessel32Basis.1
        (bigThetaMk ℂ (swappedJointRep (concreteAmbWeilRep ℂ 1)) (concreteBranchRep ℂ 1)
          (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) ⊗ₜ[ℂ] Pi.single 0 1) (Pi.single 0 1) = 1 := by
  have hladder := (seesaw_descent_ladder_finrank (K := ℂ) (n := 3) (by norm_num)
    (concreteComm_isOscSplitting ℂ 2 1) (concreteComm_isOscSplitting ℂ 0 1)
    (κMid := LinearEquiv.refl ℂ _) (fun _ _ => rfl)
    ((concreteFJOneDimEquiv ℂ 2 1).symm.trans (concreteFJOneDimEquiv ℂ 0 1))).2
  have heval : ∀ (d₁ : ℕ), (seesawReciprocityEquiv (concreteComm_isOscSplitting ℂ d₁ 1)
      (κ₂ := LinearEquiv.refl ℂ _) (fun _ _ => rfl) (concreteFJOneDimEquiv ℂ d₁ 1 1)).1
        (bigThetaMk ℂ (swappedJointRep (concreteAmbWeilRep ℂ 1)) (concreteBranchRep ℂ 1)
          (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) ⊗ₜ[ℂ] Pi.single 0 1) (Pi.single 0 1) = 1 :=
    fun d₁ => by
      rw [seesawReciprocityEquiv_eval (concreteComm_isOscSplitting ℂ d₁ 1)
        (κ₂ := LinearEquiv.refl ℂ _) (fun _ _ => rfl) _
        (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1) rfl]
      simp [concreteFJOneDimEquiv_one, concreteSeesawBasisForm]
  exact ⟨hladder, (seesawReciprocity_finrank_eq (concreteComm_isOscSplitting ℂ 0 1)
    (κ₂ := LinearEquiv.refl ℂ _) (fun _ _ => rfl)).2.symm.trans
      ((concreteFJOneDimEquiv ℂ 0 1).finrank_eq.symm.trans (finrank_self ℂ)), heval 2, heval 0⟩
/-- Torus reflection representation on `Fin 2 → ℚ` acting as `diag(1, -1)` at `(swap 0 1, 1)`
and `-I₂` at `(1, swap 0 1)`. -/
def ratTorusMismatchRep :
    Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) →* ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) :=
  diagSignRep ℚ 0
    ({ toFun := fun p => Equiv.Perm.sign p.2
       map_one' := map_one _
       map_mul' := fun _ _ => map_mul _ _ _ })
    ({ toFun := fun p => Equiv.Perm.sign p.1 * Equiv.Perm.sign p.2
       map_one' := by simp
       map_mul' := fun p q => by
         change Equiv.Perm.sign (p.1 * q.1) * Equiv.Perm.sign (p.2 * q.2) = _
         rw [map_mul, map_mul]
         exact mul_mul_mul_comm _ _ _ _ })
/-- Ground central-character mismatch sharpness over `ℚ` on `Fin 2 → ℚ`. -/
theorem rat_central_mismatch_sharpness :
    ratTorusMismatchRep (Equiv.swap 0 1, 1) ![1, 1] = ![1, -1] ∧
      fourierJacobiHomSubmodule ℚ (concreteSubWeilRep ℚ 0) (concreteOscRep ℚ 0)
        (concreteBranchRep ℚ 0) (contragredientRep ratTorusMismatchRep) = ⊥ ∧
      besselBranchHomSubmodule ℚ (concreteAmbWeilRep ℚ 0) (concreteOscRep ℚ 0)
        (concreteBranchRep ℚ 0) ratTorusMismatchRep = ⊥ := by
  refine ⟨funext fun i => ?_, central_char_mismatch_obstruction (concreteComm_isOscSplitting ℚ 0 0)
    (κ₂ := LinearEquiv.refl ℚ _) (fun _ _ => rfl) (1, Equiv.swap 0 1)
    (fun _ => by simp [concreteSubWeilRep, coordReflRep])
    (fun _ => by simp [concreteOscRep, coordReflRep]) (fun φ => LinearMap.ext fun m₂ => ?_)⟩
  · fin_cases i
    all_goals simp [ratTorusMismatchRep]
  · change φ (ratTorusMismatchRep (1, Inv.inv (Equiv.swap 0 1)) m₂) = -φ m₂
    have hneg : ratTorusMismatchRep (1, Inv.inv (Equiv.swap 0 1)) m₂ = -m₂ := funext fun i => by
      change diagSignRep ℚ 0 _ _ (1, Inv.inv (Equiv.swap 0 1)) m₂ i = -m₂ i
      by_cases hi : i = 0
      all_goals simp [hi, Equiv.swap_inv]
    rw [hneg, map_neg]
/-- First-coordinate reflection representation on `Fin 3 → ℂ` omitting the Kudla twist on `e₀`. -/
def complexAltOscRep :
    Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) →* ((Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :=
  diagSignRep ℂ 1
    ({ toFun := fun p => Equiv.Perm.sign p.1
       map_one' := map_one _
       map_mul' := fun _ _ => map_mul _ _ _ }) 1
/-- Ground splitting-twist omission sharpness over `ℂ` in rank `(3, 3)`. -/
theorem complex_twist_omission_sharpness :
    complexAltOscRep (Equiv.swap 0 1, 1) (Pi.single 0 1) = -Pi.single 0 1 ∧
      (seesawReciprocityEquiv (concreteComm_isOscSplitting ℂ 1 1)
          (κ₂ := LinearEquiv.refl ℂ _) (fun _ _ => rfl) (concreteFJOneDimEquiv ℂ 1 1 1)).1 ∉
        besselBranchHomSubmodule ℂ (concreteAmbWeilRep ℂ 1) complexAltOscRep
          (concreteBranchRep ℂ 1) (concreteBranchRep ℂ 1) := by
  have he0 : complexAltOscRep (Equiv.swap 0 1, 1) (Pi.single 0 1) = -Pi.single 0 1 :=
    funext fun i => by
      by_cases hi : i = 0
      all_goals simp [complexAltOscRep, hi]
  refine ⟨he0, splitting_twist_obstruction (concreteComm_isOscSplitting ℂ 1 1)
    (κ₂ := LinearEquiv.refl ℂ _) (fun _ _ => rfl) (concreteFJOneDimEquiv ℂ 1 1 1)
    (Equiv.swap 0 1, 1)
    (bigThetaMk ℂ (swappedJointRep (concreteAmbWeilRep ℂ 1)) (concreteBranchRep ℂ 1)
      (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1)) (Pi.single 0 1) (Pi.single 0 1) ?_ ?_⟩
  · have hleft : concreteOscRep ℂ 1 (Equiv.swap 0 1, 1) (Pi.single 0 1) = Pi.single 0 1 :=
      funext fun i => by
        change coordReflRep ℂ 1 (Equiv.swap 0 1) (Pi.single 0 1) i = (Pi.single 0 1 : Fin 3 → ℂ) i
        by_cases hi : i = 0
        all_goals simp [coordReflRep, hi]
    rw [he0, hleft]
  · rw [seesawReciprocityEquiv_eval (concreteComm_isOscSplitting ℂ 1 1)
      (κ₂ := LinearEquiv.refl ℂ _) (fun _ _ => rfl) _
      (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1) rfl]
    simp [concreteFJOneDimEquiv_one, concreteSeesawBasisForm]
/-- Ground theta-vanishing sharpness over `ℚ`: `howeAugmentationSubmodule = ⊤`. -/
theorem rat_theta_vanishing_sharpness :
    howeAugmentationSubmodule ℚ (concreteSubWeilRep ℚ 0) ratTorusMismatchRep = ⊤ ∧
      fourierJacobiHomSubmodule ℚ (concreteSubWeilRep ℚ 0) (concreteOscRep ℚ 0)
        ratTorusMismatchRep (contragredientRep (concreteBranchRep ℚ 0)) = ⊥ ∧
      besselBranchHomSubmodule ℚ (concreteAmbWeilRep ℚ 0) (concreteOscRep ℚ 0)
        ratTorusMismatchRep (concreteBranchRep ℚ 0) = ⊥ := by
  have htop : howeAugmentationSubmodule ℚ (concreteSubWeilRep ℚ 0) ratTorusMismatchRep = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine TensorProduct.inductionOn z (fun x m₁ => ?_) (fun _ _ hx hm => add_mem hx hm)
    have hgen : (-2 : ℚ) • (x ⊗ₜ[ℚ] m₁) ∈
        howeAugmentationSubmodule ℚ (concreteSubWeilRep ℚ 0) ratTorusMismatchRep := by
      refine Submodule.subset_span ⟨(1, Equiv.swap 0 1), x, m₁, ?_⟩
      have hx : concreteSubWeilRep ℚ 0 ((1, Equiv.swap 0 1), 1) x = x := by
        simp [concreteSubWeilRep, coordReflRep]
      have hm : ratTorusMismatchRep (1, Equiv.swap 0 1) m₁ = -m₁ := funext fun i => by
        by_cases hi : i = 0
        all_goals simp [ratTorusMismatchRep, hi]
      have hvec : (-2 : ℚ) • (x ⊗ₜ[ℚ] m₁) = -(x ⊗ₜ[ℚ] m₁) - (x ⊗ₜ[ℚ] m₁) :=
        (neg_smul 2 (x ⊗ₜ[ℚ] m₁)).trans (by rw [two_smul, neg_add, sub_eq_add_neg])
      rw [hx, hm, TensorProduct.tmul_neg, hvec]
    simpa [smul_smul] using Submodule.smul_mem _ (-(1 / 2 : ℚ)) hgen
  exact ⟨htop, theta_vanishing_obstruction (concreteComm_isOscSplitting ℚ 0 0)
    (κ₂ := LinearEquiv.refl ℚ _) (fun _ _ => rfl) (Submodule.Quotient.subsingleton_iff.mpr htop)⟩
end RepresentationTheory.PAdicGroups.SeesawBranchDual
