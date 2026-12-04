module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.PSeries
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Fourier-Jacobi Matrix-Coefficient Integrals and Nonvanishing Criterion

Concrete algebraic and analytic theory of local Fourier-Jacobi matrix-coefficient integrals
for unitary groups and skew-Hermitian Heisenberg-Weil representations, following Y. Liu
(J. Reine Angew. Math. 717, 133-194, Def. 2.1 and Thm. 2.2) and H. Xue (Israel J. Math. 212,
547-633, Section 2 and Thm. 1.1):
1. Skew-Hermitian pairings, unitary invariance `hᴴ * J * h = J`, and Heisenberg groups.
2. Monomial Schrodinger-Weil operators and tempered Harish-Chandra `Summable` convergence.
3. Haar spectral projection, Hermitian positivity, Cauchy-Schwarz, central-character
   obstruction, and Liu's invariant-trilinear nonvanishing criterion (Theorem 2.2).
4. Closed ground realizations over `Fin 2`, `Fin 3`, `ℚ`, `ℂ`, and sharpness counterexamples.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace NumberTheory.Automorphic.JacobiMatrixInt

/-! ### Part 1: Skew-Hermitian Forms, Unitary Invariance, and Heisenberg Groups -/

/-- Matrix pair `(J, J⁻¹)` representing a skew-Hermitian form and its explicit inverse. -/
structure SkewHermitianForm (n : Type*) (K : Type*) where
  /-- Primary form matrix `J` on `n → K`. -/
  mat : Matrix n n K
  /-- Explicit inverse matrix candidate `J⁻¹` on `n → K`. -/
  invMat : Matrix n n K
/-- Extensionality for `SkewHermitianForm`. -/
@[scoped ext] theorem skewForm_ext {n K : Type*} {F₁ F₂ : SkewHermitianForm n K}
    (hmat : F₁.mat = F₂.mat) (hinv : F₁.invMat = F₂.invMat) : F₁ = F₂ :=
  congrArg₂ SkewHermitianForm.mk hmat hinv
section SkewPairingSection
variable {n : Type*} [Fintype n] {K : Type*} [CommRing K] [StarRing K]
/-- Predicate asserting `Jᴴ = -J` and two-sided invertibility via `F.invMat`. -/
def IsSkewHermitianForm [DecidableEq n] (F : SkewHermitianForm n K) : Prop :=
  F.matᴴ = -F.mat ∧ F.mat * F.invMat = 1 ∧ F.invMat * F.mat = 1
/-- Under `IsSkewHermitianForm`, the primary matrix `F.mat` is a ring unit. -/
theorem skewForm_isUnit_mat [DecidableEq n] {F : SkewHermitianForm n K} (hF :
    IsSkewHermitianForm F) : IsUnit F.mat := ⟨⟨F.mat, F.invMat, hF.2.1, hF.2.2⟩, rfl⟩
/-- Under `IsSkewHermitianForm`, the determinant `F.mat.det` is a unit in `K`. -/
theorem skewForm_isUnit_det [DecidableEq n] {F : SkewHermitianForm n K} (hF :
    IsSkewHermitianForm F) : IsUnit F.mat.det := by
  refine ⟨⟨F.mat.det, F.invMat.det, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.det_mul, hF.2.1, Matrix.det_one]
  · rw [← Matrix.det_mul, hF.2.2, Matrix.det_one]
/-- Under `IsSkewHermitianForm`, the explicit inverse `F.invMat` is also skew-Hermitian. -/
theorem skewForm_conjTranspose_invMat [DecidableEq n] {F : SkewHermitianForm n K} (hF
    : IsSkewHermitianForm F) : F.invMatᴴ = -F.invMat := by
  have h1 : F.invMatᴴ * (-F.mat) = 1 := by
    rw [← hF.1, ← Matrix.conjTranspose_mul, hF.2.1, Matrix.conjTranspose_one]
  calc
    F.invMatᴴ = F.invMatᴴ * (F.mat * F.invMat) := by rw [hF.2.1, Matrix.mul_one]
    _ = (F.invMatᴴ * (-F.mat)) * (-F.invMat) := by simp [Matrix.mul_assoc]
    _ = -F.invMat := by rw [h1, Matrix.one_mul]
/-- Sesquilinear pairing `⟨w₁, w₂⟩_J = star w₁ ⬝ᵥ (F.mat *ᵥ w₂)` associated to `F`. -/
def skewPairing (F : SkewHermitianForm n K) (w₁ w₂ : n → K) : K :=
  dotProduct (star w₁) (F.mat.mulVec w₂)
/-- Evaluation of `skewPairing` at zero in the left slot. -/
@[scoped simp] theorem skewPairing_zero_left (F : SkewHermitianForm n K) (w : n → K) :
    skewPairing F 0 w = 0 := by simp [skewPairing]
/-- Evaluation of `skewPairing` at zero in the right slot. -/
@[scoped simp] theorem skewPairing_zero_right (F : SkewHermitianForm n K) (w : n → K) :
    skewPairing F w 0 = 0 := by simp [skewPairing]
/-- Additivity of `skewPairing` in the first vector argument. -/
theorem skewPairing_add_left (F : SkewHermitianForm n K) (u v w : n → K) : skewPairing F (u + v)
    w = skewPairing F u w + skewPairing F v w := by simp [skewPairing, star_add, add_dotProduct]
/-- Additivity of `skewPairing` in the second vector argument. -/
theorem skewPairing_add_right (F : SkewHermitianForm n K) (u v w : n → K) : skewPairing F u (v +
    w) = skewPairing F u v + skewPairing F u w := by
  simp [skewPairing, Matrix.mulVec_add, dotProduct_add]
/-- Conjugate-homogeneity of `skewPairing` in the first argument. -/
theorem skewPairing_smul_left (F : SkewHermitianForm n K) (c : K) (u v : n → K) : skewPairing F
    (c • u) v = star c * skewPairing F u v := by
  simp [skewPairing, star_smul, smul_dotProduct, smul_eq_mul]
/-- Homogeneity of `skewPairing` in the second argument. -/
theorem skewPairing_smul_right (F : SkewHermitianForm n K) (c : K) (u v : n → K) : skewPairing F
    u (c • v) = c * skewPairing F u v := by
  simp [skewPairing, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
/-- Negation in the first slot of `skewPairing`. -/
@[scoped simp] theorem skewPairing_neg_left (F : SkewHermitianForm n K) (u v : n → K) :
    skewPairing F (-u) v = -skewPairing F u v := by simp [skewPairing]
/-- Negation in the second slot of `skewPairing`. -/
@[scoped simp] theorem skewPairing_neg_right (F : SkewHermitianForm n K) (u v : n → K) :
    skewPairing F u (-v) = -skewPairing F u v := by simp [skewPairing, Matrix.mulVec_neg]
/-- Skew-Hermitian conjugate-symmetry `star ⟨w₁, w₂⟩_J = -⟨w₂, w₁⟩_J` whenever `Jᴴ = -J`. -/
theorem star_skewPairing {F : SkewHermitianForm n K} (hJ : F.matᴴ = -F.mat) (w₁ w₂ : n → K) :
    star (skewPairing F w₁ w₂) = -skewPairing F w₂ w₁ := by
  calc
    star (skewPairing F w₁ w₂) = dotProduct (star (F.mat.mulVec w₂)) w₁ := by
      rw [skewPairing, Matrix.star_dotProduct, star_star]
    _ = dotProduct (F.matᴴ.vecMul (star w₂)) w₁ := by rw [Matrix.star_mulVec]
    _ = dotProduct (star w₂) (F.matᴴ.mulVec w₁) := by rw [Matrix.dotProduct_mulVec]
    _ = -skewPairing F w₂ w₁ := by rw [hJ, Matrix.neg_mulVec, dotProduct_neg, skewPairing]
private theorem star_single_one {m : Type*} [DecidableEq m] (i : m) : star (Pi.single i (1 : K)
    : m → K) = Pi.single i (1 : K) := by
  funext j
  by_cases hij : j = i
  · subst hij
    simp
  · simp [Pi.single_eq_of_ne hij]
/-- Left nondegeneracy of `skewPairing` for any `IsSkewHermitianForm`. -/
theorem skewForm_eq_zero_right [DecidableEq n] {F :
    SkewHermitianForm n K} (hF : IsSkewHermitianForm F) {u : n → K} (hu : ∀ v : n → K,
    skewPairing F u v = 0) : u = 0 := by
  funext i
  have hi := hu (F.invMat.mulVec (Pi.single i 1))
  rw [skewPairing, Matrix.mulVec_mulVec, hF.2.1, Matrix.one_mulVec] at hi
  rw [dotProduct_single, mul_one, Pi.star_apply, star_eq_zero] at hi
  exact hi
/-- Right nondegeneracy of `skewPairing` for any `IsSkewHermitianForm`. -/
theorem skewForm_eq_zero_left [DecidableEq n] {F :
    SkewHermitianForm n K} (hF : IsSkewHermitianForm F) {v : n → K} (hv : ∀ u : n → K,
    skewPairing F u v = 0) : v = 0 := by
  have hJv : F.mat.mulVec v = 0 := by
    funext i
    have hi := hv (Pi.single i 1)
    rw [skewPairing, star_single_one, single_dotProduct, one_mul] at hi
    exact hi
  calc
    v = (F.invMat * F.mat).mulVec v := by rw [hF.2.2, Matrix.one_mulVec]
    _ = F.invMat.mulVec (F.mat.mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hJv, Matrix.mulVec_zero]
/-- Unitary invariance predicate `hᴴ * J * h = J` for `h : Matrix n n K`. -/
def PreservesSkewForm (F : SkewHermitianForm n K) (h : Matrix n n K) : Prop :=
  hᴴ * F.mat * h = F.mat
/-- The identity matrix preserves any `SkewHermitianForm`. -/
@[scoped simp] theorem preservesSkewForm_one [DecidableEq n] (F : SkewHermitianForm n K) :
    PreservesSkewForm F 1 := by simp [PreservesSkewForm]
/-- Product closure of `PreservesSkewForm`. -/
theorem preservesSkew_mul {F : SkewHermitianForm n K} {h₁ h₂ : Matrix n n K} (hh₁ :
    PreservesSkewForm F h₁) (hh₂ : PreservesSkewForm F h₂) : PreservesSkewForm F (h₁ * h₂) := by
  unfold PreservesSkewForm at hh₁ hh₂ ⊢
  calc
    (h₁ * h₂)ᴴ * F.mat * (h₁ * h₂) = h₂ᴴ * (h₁ᴴ * F.mat * h₁) * h₂ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = F.mat := by rw [hh₁, hh₂]
/-- Right-inverse closure of `PreservesSkewForm`. -/
theorem preservesSkew_of_mul_eq_one [DecidableEq n] {F : SkewHermitianForm n K} {h g :
    Matrix n n K} (hh : PreservesSkewForm F h) (hhg : h * g = 1) : PreservesSkewForm F g := by
  unfold PreservesSkewForm at hh ⊢
  have hghH : gᴴ * hᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hhg, Matrix.conjTranspose_one]
  calc
    gᴴ * F.mat * g = gᴴ * (hᴴ * F.mat * h) * g := by rw [hh]
    _ = (gᴴ * hᴴ) * F.mat * (h * g) := by simp only [Matrix.mul_assoc]
    _ = F.mat := by rw [hghH, hhg, Matrix.one_mul, Matrix.mul_one]
/-- Equivalence between `hᴴ * J * h = J` and invariance of `skewPairing F` under `mulVec h`. -/
theorem preservesSkewForm_iff_skewPairing (F : SkewHermitianForm n K) (h :
    Matrix n n K) : PreservesSkewForm F h ↔ ∀ w₁ w₂ : n → K, skewPairing F (h.mulVec w₁)
    (h.mulVec w₂) = skewPairing F w₁ w₂ := by
  classical
  have hcalc : ∀ w₁ w₂ : n → K, skewPairing F (h.mulVec w₁) (h.mulVec w₂) = dotProduct (star w₁)
    ((hᴴ * F.mat * h).mulVec w₂) := by
    intro w₁ w₂
    calc
      skewPairing F (h.mulVec w₁) (h.mulVec w₂)
          = dotProduct (hᴴ.vecMul (star w₁)) ((F.mat * h).mulVec w₂) := by
        rw [skewPairing, Matrix.star_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct (star w₁) (hᴴ.mulVec ((F.mat * h).mulVec w₂)) := by
        rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct (star w₁) ((hᴴ * F.mat * h).mulVec w₂) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro hh w₁ w₂
    rw [hcalc, hh, skewPairing]
  · intro hpair
    ext i j
    have hij := hpair (Pi.single i 1) (Pi.single j 1)
    rw [hcalc, skewPairing, star_single_one, single_dotProduct, single_dotProduct] at hij
    simpa [Matrix.mulVec_single] using hij
end SkewPairingSection
/-- Element `(w, t)` of the Heisenberg group `H(W)` over `(n → K) × K`. -/
structure HeisenbergElem (n : Type*) (K : Type*) where
  /-- Underlying vector component in `W = (n → K)`. -/
  vec : n → K
  /-- Central coordinate in `K`. -/
  center : K
/-- Extensionality for `HeisenbergElem`. -/
@[scoped ext] theorem heisenbergElem_ext {n K : Type*} {x y : HeisenbergElem n K}
    (hvec : x.vec = y.vec) (hcenter : x.center = y.center) : x = y :=
  congrArg₂ HeisenbergElem.mk hvec hcenter
/-- Inhabited instance on `HeisenbergElem` centered at the origin `(0, 0)`. -/
scoped instance instInhabitedHeisenbergElem {n K : Type*} [Zero K] :
    Inhabited (HeisenbergElem n K) := ⟨⟨0, 0⟩⟩
/-- Identity element `(0, 0)` of the Heisenberg group. -/
def heisenbergOne {n K : Type*} [Zero K] : HeisenbergElem n K := ⟨0, 0⟩
/-- Inversion map `(w, t) ↦ (-w, -t)` on `HeisenbergElem`. -/
def heisenbergInv {n K : Type*} [Neg K] (x : HeisenbergElem n K) : HeisenbergElem n K :=
  ⟨-x.vec, -x.center⟩
/-- Vector projection of `heisenbergOne`. -/
@[scoped simp] theorem heisenbergOne_vec {n K : Type*} [Zero K] : (heisenbergOne :
    HeisenbergElem n K).vec = 0 := rfl
/-- Center projection of `heisenbergOne`. -/
@[scoped simp] theorem heisenbergOne_center {n K : Type*} [Zero K] : (heisenbergOne :
    HeisenbergElem n K).center = 0 := rfl
section HeisenbergFieldSection
variable {n : Type*} [Fintype n] {K : Type*} [Field K] [StarRing K]
/-- Reduced trace cocycle `(⟨w₁, w₂⟩_J + star ⟨w₁, w₂⟩_J) / 2` governing the Heisenberg central
extension over a characteristic-zero field `K` with involution. -/
def heisenbergCocycle [CharZero K] (F : SkewHermitianForm n K) (w₁ w₂ : n → K) : K :=
  (skewPairing F w₁ w₂ + star (skewPairing F w₁ w₂)) / (Units.mk0 (2 : K) two_ne_zero : K)
/-- The Heisenberg cocycle is invariant under `star`. -/
theorem star_heisenbergCocycle [CharZero K] (F : SkewHermitianForm n K) (w₁ w₂ : n → K) : star
    (heisenbergCocycle F w₁ w₂) = heisenbergCocycle F w₁ w₂ := by
  have hstar2 : star (2 : K) = 2 := by simp
  calc
    star (heisenbergCocycle F w₁ w₂)
        = (star (2 : K))⁻¹ * (star (skewPairing F w₁ w₂) + skewPairing F w₁ w₂) := by
      simp [heisenbergCocycle, div_eq_mul_inv, star_mul, star_add]
    _ = heisenbergCocycle F w₁ w₂ := by
      rw [hstar2, heisenbergCocycle, Units.val_mk0, div_eq_mul_inv]
      ring
/-- Left additivity of `heisenbergCocycle`. -/
theorem heisenbergCocycle_add_left [CharZero K] (F : SkewHermitianForm n K) (u v w : n → K) :
    heisenbergCocycle F (u + v) w = heisenbergCocycle F u w + heisenbergCocycle F v w := by
  simp only [heisenbergCocycle, Units.val_mk0, skewPairing_add_left, star_add]
  ring
/-- Right additivity of `heisenbergCocycle`. -/
theorem heisenbergCocycle_add_right [CharZero K] (F : SkewHermitianForm n K) (u v w : n → K) :
    heisenbergCocycle F u (v + w) = heisenbergCocycle F u v + heisenbergCocycle F u w := by
  simp only [heisenbergCocycle, Units.val_mk0, skewPairing_add_right, star_add]
  ring
/-- Vanishing of `heisenbergCocycle` at `0` on the left. -/
@[scoped simp]
theorem heisenbergCocycle_zero_left [CharZero K] (F : SkewHermitianForm n K) (w : n → K) :
    heisenbergCocycle F 0 w = 0 := by simp [heisenbergCocycle]
/-- Vanishing of `heisenbergCocycle` at `0` on the right. -/
@[scoped simp]
theorem heisenbergCocycle_zero_right [CharZero K] (F : SkewHermitianForm n K) (w : n → K) :
    heisenbergCocycle F w 0 = 0 := by simp [heisenbergCocycle]
/-- Under `F.matᴴ = -F.mat`, the Heisenberg cocycle equals `(⟨w₁, w₂⟩_J - ⟨w₂, w₁⟩_J) / 2`. -/
theorem heisenbergCocycle_eq_sub_div_two [CharZero K] {F : SkewHermitianForm n K} (hJ : F.matᴴ =
    -F.mat) (w₁ w₂ : n → K) : heisenbergCocycle F w₁ w₂ = (skewPairing F w₁ w₂ - skewPairing F
    w₂ w₁) / 2 := by rw [heisenbergCocycle, Units.val_mk0, star_skewPairing hJ, sub_eq_add_neg]
/-- Under `F.matᴴ = -F.mat`, the Heisenberg cocycle is alternating (`c(w, w) = 0`). -/
theorem heisenbergCocycle_self [CharZero K] {F : SkewHermitianForm n K} (hJ : F.matᴴ = -F.mat)
    (w : n → K) : heisenbergCocycle F w w = 0 := by
  rw [heisenbergCocycle_eq_sub_div_two hJ, sub_self, zero_div]
/-- Under `F.matᴴ = -F.mat`, the Heisenberg cocycle is skew-symmetric. -/
theorem heisenbergCocycle_swap [CharZero K] {F : SkewHermitianForm n K} (hJ : F.matᴴ = -F.mat)
    (w₁ w₂ : n → K) : heisenbergCocycle F w₂ w₁ = -heisenbergCocycle F w₁ w₂ := by
  rw [heisenbergCocycle_eq_sub_div_two hJ, heisenbergCocycle_eq_sub_div_two hJ]
  ring
/-- Heisenberg group multiplication `(w₁, t₁) · (w₂, t₂) = (w₁ + w₂, t₁ + t₂ + heisenbergCocycle
F w₁ w₂)`. -/
def heisenbergMul [CharZero K] (F : SkewHermitianForm n K) (x y : HeisenbergElem n K) :
    HeisenbergElem n K := ⟨x.vec + y.vec, x.center + y.center + heisenbergCocycle F x.vec y.vec⟩
/-- Vector projection of `heisenbergMul`. -/
@[scoped simp] theorem heisenbergMul_vec [CharZero K] (F : SkewHermitianForm n K) (x y :
    HeisenbergElem n K) : (heisenbergMul F x y).vec = x.vec + y.vec := rfl
/-- Center projection of `heisenbergMul`. -/
@[scoped simp] theorem heisenbergMul_center [CharZero K] (F : SkewHermitianForm n K) (x y :
    HeisenbergElem n K) : (heisenbergMul F x y).center = x.center + y.center + heisenbergCocycle
    F x.vec y.vec := rfl
/-- Exact associativity of Heisenberg multiplication. -/
theorem heisenbergMul_assoc [CharZero K] (F : SkewHermitianForm n K) (x y z : HeisenbergElem n
    K) : heisenbergMul F (heisenbergMul F x y) z = heisenbergMul F x (heisenbergMul F y z) := by
  apply heisenbergElem_ext
  · simp [add_assoc]
  · simp only [heisenbergMul_center, heisenbergMul_vec,
      heisenbergCocycle_add_left, heisenbergCocycle_add_right]
    ring
/-- Left identity law for `heisenbergMul`. -/
@[scoped simp] theorem heisenbergOne_mul [CharZero K] (F : SkewHermitianForm n K) (x :
    HeisenbergElem n K) : heisenbergMul F heisenbergOne x = x :=
  heisenbergElem_ext (by simp) (by simp)
/-- Right identity law for `heisenbergMul`. -/
@[scoped simp] theorem heisenbergMul_one [CharZero K] (F : SkewHermitianForm n K) (x :
    HeisenbergElem n K) : heisenbergMul F x heisenbergOne = x :=
  heisenbergElem_ext (by simp) (by simp)
/-- Exact right inverse law `x · (-x) = 1` when `F.matᴴ = -F.mat`. -/
theorem heisenbergMul_inv_right [CharZero K] {F : SkewHermitianForm n K} (hJ : F.matᴴ = -F.mat)
    (x : HeisenbergElem n K) : heisenbergMul F x (heisenbergInv x) = heisenbergOne := by
  apply heisenbergElem_ext
  · simp [heisenbergInv]
  · have hc : heisenbergCocycle F x.vec (-x.vec) = 0 := by
      rw [heisenbergCocycle, skewPairing_neg_right, star_neg, ← neg_add,
        neg_div, ← heisenbergCocycle, heisenbergCocycle_self hJ, neg_zero]
    simp [heisenbergInv, hc]
/-- Exact left inverse law `(-x) · x = 1` when `F.matᴴ = -F.mat`. -/
theorem heisenbergMul_inv_left [CharZero K] {F : SkewHermitianForm n K} (hJ : F.matᴴ = -F.mat)
    (x : HeisenbergElem n K) : heisenbergMul F (heisenbergInv x) x = heisenbergOne := by
  apply heisenbergElem_ext
  · simp [heisenbergInv]
  · have hc : heisenbergCocycle F (-x.vec) x.vec = 0 := by
      rw [heisenbergCocycle, skewPairing_neg_left, star_neg, ← neg_add,
        neg_div, ← heisenbergCocycle, heisenbergCocycle_self hJ, neg_zero]
    simp [heisenbergInv, hc]
/-- Group commutator `[x, y] = x · y · x⁻¹ · y⁻¹` in the Heisenberg group. -/
def heisenbergComm [CharZero K] (F : SkewHermitianForm n K) (x y : HeisenbergElem n K) :
    HeisenbergElem n K :=
  heisenbergMul F (heisenbergMul F (heisenbergMul F x y) (heisenbergInv x)) (heisenbergInv y)
/-- Exact commutator cocycle formula `[x, y] = (0, ⟨w₁, w₂⟩_J - ⟨w₂, w₁⟩_J)` when `Jᴴ = -J`. -/
theorem heisenbergComm_eq_center [CharZero K] {F : SkewHermitianForm n K} (hJ : F.matᴴ = -F.mat)
    (x y : HeisenbergElem n K) : heisenbergComm F x y = ⟨0, skewPairing F x.vec y.vec -
    skewPairing F y.vec x.vec⟩ := by
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  apply heisenbergElem_ext
  · simp [heisenbergComm, heisenbergInv]
  · have hnegR : ∀ u v : n → K, heisenbergCocycle F u (-v) = -heisenbergCocycle F u v := by
      intro u v
      simp only [heisenbergCocycle, Units.val_mk0, skewPairing_neg_right, star_neg]
      ring
    have hnegL : ∀ u v : n → K, heisenbergCocycle F (-u) v = -heisenbergCocycle F u v := by
      intro u v
      simp only [heisenbergCocycle, Units.val_mk0, skewPairing_neg_left, star_neg]
      ring
    simp only [heisenbergComm, heisenbergMul_center, heisenbergMul_vec, heisenbergInv,
      heisenbergCocycle_add_left, hnegR, hnegL, heisenbergCocycle_self hJ]
    rw [heisenbergCocycle_swap hJ y.vec x.vec, heisenbergCocycle_eq_sub_div_two hJ]
    field_simp [htwo]
    ring
end HeisenbergFieldSection

/-- Action `h · (w, t) = (h *ᵥ w, t)` of a matrix `h : Matrix n n K` on `HeisenbergElem`. -/
def heisenbergAct {n : Type*} [Fintype n] {K : Type*} [CommRing K] (h : Matrix n n K) (x :
    HeisenbergElem n K) : HeisenbergElem n K := ⟨h.mulVec x.vec, x.center⟩
/-- Identity matrix acts trivially on `HeisenbergElem`. -/
@[scoped simp] theorem heisenbergAct_one {n : Type*} [Fintype n] [DecidableEq n] {K : Type*}
    [CommRing K] (x : HeisenbergElem n K) : heisenbergAct (1 : Matrix n n K) x = x :=
  heisenbergElem_ext (by simp [heisenbergAct]) rfl
/-- Associativity `(h₁ * h₂) · x = h₁ · (h₂ · x)` of `heisenbergAct`. -/
theorem heisenbergAct_mul_mat {n : Type*} [Fintype n] {K : Type*} [CommRing K] (h₁ h₂ : Matrix n
    n K) (x : HeisenbergElem n K) : heisenbergAct (h₁ * h₂) x = heisenbergAct h₁ (heisenbergAct
    h₂ x) := heisenbergElem_ext (by simp [heisenbergAct, Matrix.mulVec_mulVec]) rfl
/-- Unitary operators preserving `F` act on `HeisenbergElem` by group endomorphisms. -/
theorem preservesSkew_heisenbergAct_mul {n : Type*} [Fintype n] {K : Type*}
    [Field K] [StarRing K] [CharZero K] {F : SkewHermitianForm n K} {h : Matrix n n K} (hh :
    PreservesSkewForm F h) (x y : HeisenbergElem n K) : heisenbergAct h (heisenbergMul F x y) =
    heisenbergMul F (heisenbergAct h x) (heisenbergAct h y) :=
  have hpair := (preservesSkewForm_iff_skewPairing F h).mp hh x.vec y.vec
  heisenbergElem_ext (by simp [heisenbergAct, Matrix.mulVec_add])
    (by simp [heisenbergAct, heisenbergCocycle, hpair])

/-! ### Part 2: Oscillator Matrix Coefficients and Tempered Harish-Chandra Convergence -/

section InnerAndOscillatorSection
variable {ι : Type*} [Fintype ι]
/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ i, u i * star (v i)` on `ι → ℂ`, linear in `u`
and conjugate-linear in `v`. -/
def vecInner (u v : ι → ℂ) : ℂ := ∑ i : ι, u i * star (v i)
/-- Squared Euclidean norm `∑ i, Complex.normSq (u i)` on `ι → ℂ`. -/
def vecNormSq (u : ι → ℂ) : ℝ := ∑ i : ι, Complex.normSq (u i)
/-- Left zero law for `vecInner`. -/
@[scoped simp] theorem vecInner_zero_left (v : ι → ℂ) : vecInner 0 v = 0 := by simp [vecInner]
/-- Right zero law for `vecInner`. -/
@[scoped simp] theorem vecInner_zero_right (u : ι → ℂ) : vecInner u 0 = 0 := by simp [vecInner]
/-- Linearity of `vecInner` in the first slot. -/
theorem vecInner_linear_left (a b : ℂ) (u₁ u₂ v : ι → ℂ) : vecInner (a • u₁ + b • u₂) v = a *
    vecInner u₁ v + b * vecInner u₂ v := by
  simp only [vecInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ←
    Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)
/-- Conjugate-linearity of `vecInner` in the second slot. -/
theorem vecInner_conjLinear_right (a b : ℂ) (u v₁ v₂ : ι → ℂ) : vecInner u (a • v₁ + b • v₂) =
    star a * vecInner u v₁ + star b * vecInner u v₂ := by
  simp only [vecInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul',
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)
/-- Hermitian conjugate symmetry `star ⟨u, v⟩ = ⟨v, u⟩` of `vecInner`. -/
theorem star_vecInner (u v : ι → ℂ) : star (vecInner u v) = vecInner v u := by
  simp only [vecInner, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl (fun i _ => by ring)
/-- Diagonal `vecInner u u` equals `(vecNormSq u : ℂ)`. -/
theorem vecInner_self_eq_normSq (u : ι → ℂ) : vecInner u u = (vecNormSq u : ℂ) := by
  rw [vecInner, vecNormSq]
  push_cast
  exact Finset.sum_congr rfl (fun i _ => by simpa [mul_comm] using (Complex.mul_conj (u i)))
/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg (u : ι → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (u i))
/-- Strict definiteness `vecNormSq u = 0 ↔ u = 0`. -/
theorem vecNormSq_eq_zero_iff (u : ι → ℂ) : vecNormSq u = 0 ↔ u = 0 := by
  refine ⟨fun h => funext (fun i => Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (u j))).mp h i (Finset.mem_univ i))), ?_⟩
  rintro rfl
  simp [vecNormSq]
/-- Hermitian Cauchy-Schwarz inequality `Complex.normSq ⟨u, v⟩ ≤ vecNormSq u * vecNormSq v`. -/
theorem normSq_vecInner_le (u v : ι → ℂ) : Complex.normSq (vecInner u v) ≤ vecNormSq u *
    vecNormSq v := by
  rw [Complex.normSq_eq_norm_sq]
  have htri : ‖vecInner u v‖ ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ :=
    (norm_sum_le Finset.univ _).trans_eq
      (Finset.sum_congr rfl (fun i _ => by rw [norm_mul, norm_star]))
  have hsq : ‖vecInner u v‖ ^ 2 ≤ (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  simpa only [vecNormSq, Complex.normSq_eq_norm_sq] using hsq.trans hcs
/-- Matrix coefficient `⟨ρ(h) u, u'⟩` of a family of `ℂ`-linear operators `ρ`. -/
def matrixCoeff {G : Type*} (ρ : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (h : G) (u u' : ι → ℂ) : ℂ :=
  vecInner (ρ h u) u'
/-- Predicate asserting that `ρ : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)` is a unitary group representation
with respect to `vecInner`. -/
def IsUnitaryRep {G : Type*} [Group G] (ρ : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) : Prop :=
  ρ 1 = LinearMap.id ∧
    (∀ g h : G, ρ (g * h) = (ρ g).comp (ρ h)) ∧
    ∀ (g : G) (u v : ι → ℂ), vecInner (ρ g u) (ρ g v) = vecInner u v
/-- Matrix coefficient of `IsUnitaryRep` at `g₁⁻¹ * g₂` separates `g₁` and `g₂`. -/
theorem unitaryRep_coeff_inv_mul {G : Type*} [Group G] {ρ : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hρ : IsUnitaryRep ρ) (g₁ g₂ : G) (u u' : ι → ℂ) : matrixCoeff ρ (g₁⁻¹ * g₂) u u' = vecInner
    (ρ g₂ u) (ρ g₁ u') := by
  have hact : ρ g₁ (ρ (g₁⁻¹ * g₂) u) = ρ g₂ u := by
    have hcomp := LinearMap.congr_fun (hρ.2.1 g₁ (g₁⁻¹ * g₂)) u
    rw [mul_inv_cancel_left] at hcomp
    exact hcomp.symm
  calc
    matrixCoeff ρ (g₁⁻¹ * g₂) u u' = vecInner (ρ g₁ (ρ (g₁⁻¹ * g₂) u)) (ρ g₁ u') :=
      (hρ.2.2 g₁ (ρ (g₁⁻¹ * g₂) u) u').symm
    _ = vecInner (ρ g₂ u) (ρ g₁ u') := by rw [hact]
/-- Adjoint inversion symmetry `⟨ρ(h⁻¹) u, u'⟩ = star ⟨ρ(h) u', u⟩` for `IsUnitaryRep`. -/
theorem unitaryRep_coeff_inv {G : Type*} [Group G] {ρ : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} (hρ :
    IsUnitaryRep ρ) (h : G) (u u' : ι → ℂ) : matrixCoeff ρ h⁻¹ u u' = star (matrixCoeff ρ h u'
    u) := by
  have h1 : h⁻¹ = h⁻¹ * 1 := (mul_one h⁻¹).symm
  rw [h1, unitaryRep_coeff_inv_mul hρ h 1 u u', hρ.1, LinearMap.id_apply, matrixCoeff,
    star_vecInner]
/-- Uniform Cauchy-Schwarz bound on unitary matrix coefficients. -/
theorem unitaryRep_normSq_coeff_le {G : Type*} [Group G] {ρ : G → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (hρ : IsUnitaryRep ρ) (h : G) (u u' : ι → ℂ) : Complex.normSq (matrixCoeff ρ h u u') ≤
    vecNormSq u * vecNormSq u' := by
  have hnorm : vecNormSq (ρ h u) = vecNormSq u := by
    have heq : (vecNormSq (ρ h u) : ℂ) = (vecNormSq u : ℂ) := by
      rw [← vecInner_self_eq_normSq, ← vecInner_self_eq_normSq, hρ.2.2 h u u]
    exact Complex.ofReal_injective heq
  simpa [matrixCoeff, hnorm] using normSq_vecInner_le (ρ h u) u'
end InnerAndOscillatorSection

/-- Monomial Schrodinger-Weil kernel on a lattice `L` with action `act` and cocycle `phase`. -/
structure OscillatorKernel (G L : Type*) where
  /-- Lattice transport action `(g, ℓ) ↦ g⁻¹ · ℓ`. -/
  act : G → L → L
  /-- Weil multiplier phase cocycle `(g, ℓ) ↦ μ_g(ℓ) ∈ ℂ`. -/
  phase : G → L → ℂ
/-- Extensionality for `OscillatorKernel`. -/
@[scoped ext] theorem oscillatorKernel_ext {G L : Type*} {K₁ K₂ : OscillatorKernel G L}
    (hact : K₁.act = K₂.act) (hphase : K₁.phase = K₂.phase) : K₁ = K₂ :=
  congrArg₂ OscillatorKernel.mk hact hphase
/-- Concrete `ℂ`-linear Schrodinger-Weil operator `(ω(g) φ)(ℓ) = phase g ℓ * φ (act g ℓ)`. -/
def oscillatorOp {G L : Type*} (K : OscillatorKernel G L) (g : G) : (L → ℂ) →ₗ[ℂ] (L → ℂ) where
  toFun φ ℓ := K.phase g ℓ * φ (K.act g ℓ)
  map_add' φ ψ := by
    funext ℓ
    simp only [Pi.add_apply]
    ring
  map_smul' c φ := by
    funext ℓ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Pointwise evaluation of `oscillatorOp`. -/
@[scoped simp] theorem oscillatorOp_apply {G L : Type*} (K : OscillatorKernel G L) (g : G) (φ :
    L → ℂ) (ℓ : L) : oscillatorOp K g φ ℓ = K.phase g ℓ * φ (K.act g ℓ) := rfl
/-- Cocycle, bijectivity, and unit-modulus laws making `OscillatorKernel` a unitary oscillator
representation of `G` on `L → ℂ`. -/
def IsOscillatorKernel {G L : Type*} [Group G] (K : OscillatorKernel G L) : Prop :=
  (∀ ℓ : L, K.act 1 ℓ = ℓ ∧ K.phase 1 ℓ = 1) ∧
    (∀ (g h : G) (ℓ : L), K.act (g * h) ℓ = K.act h (K.act g ℓ) ∧
      K.phase (g * h) ℓ = K.phase g ℓ * K.phase h (K.act g ℓ)) ∧
    (∀ g : G, Function.Bijective (K.act g)) ∧
    ∀ (g : G) (ℓ : L), Complex.normSq (K.phase g ℓ) = 1
/-- Every `IsOscillatorKernel` induces a genuine `IsUnitaryRep` via `oscillatorOp`. -/
theorem oscillator_isUnitaryRep {G L : Type*} [Group G] [Fintype L] {K :
    OscillatorKernel G L} (hK : IsOscillatorKernel K) : IsUnitaryRep (oscillatorOp K) := by
  refine ⟨?_, ?_, ?_⟩
  · ext φ ℓ
    rcases hK.1 ℓ with ⟨ha, hp⟩
    simp [ha, hp]
  · intro g h
    ext φ ℓ
    rcases hK.2.1 g h ℓ with ⟨ha, hp⟩
    simp [LinearMap.comp_apply, ha, hp, mul_assoc]
  · intro g φ ψ
    let e : L ≃ L := Equiv.ofBijective (K.act g) (hK.2.2.1 g)
    have hmod : ∀ ℓ : L, K.phase g ℓ * star (K.phase g ℓ) = 1 := by
      intro ℓ
      rw [RCLike.star_def, Complex.mul_conj, hK.2.2.2 g ℓ, Complex.ofReal_one]
    calc
      vecInner (oscillatorOp K g φ) (oscillatorOp K g ψ)
          = ∑ ℓ : L, (K.phase g ℓ * star (K.phase g ℓ)) * (φ (e ℓ) * star (ψ (e ℓ))) := by
        simp only [vecInner, oscillatorOp_apply, star_mul']
        refine Finset.sum_congr rfl ?_
        intro ℓ _
        change K.phase g ℓ * φ (e ℓ) * (star (K.phase g ℓ) * star (ψ (e ℓ))) = _
        ring
      _ = ∑ ℓ : L, φ (e ℓ) * star (ψ (e ℓ)) := by
        refine Finset.sum_congr rfl ?_
        intro ℓ _
        rw [hmod ℓ, one_mul]
      _ = vecInner φ ψ := by
        simpa [vecInner] using Equiv.sum_comp e (fun x => φ x * star (ψ x))
/-- Central character equivariance of oscillator matrix coefficients when `z` acts trivially on
the lattice `L` with constant multiplier `χ`. -/
theorem oscillator_matrixCoeff_central {G L : Type*} [Group G] [Fintype L] {K : OscillatorKernel
    G L} (hK : IsOscillatorKernel K) {z : G} {χ : ℂ} (hz_act : ∀ ℓ : L, K.act z ℓ = ℓ) (hz_phase
    : ∀ ℓ : L, K.phase z ℓ = χ) (h : G) (φ φ' : L → ℂ) : matrixCoeff (oscillatorOp K) (z * h) φ
    φ' = χ * matrixCoeff (oscillatorOp K) h φ φ' := by
  have hcomp : oscillatorOp K (z * h) φ = χ • oscillatorOp K h φ := by
    funext ℓ
    rcases hK.2.1 z h ℓ with ⟨ha, hp⟩
    rw [oscillatorOp_apply, ha, hp, hz_act ℓ, hz_phase ℓ, Pi.smul_apply,
      oscillatorOp_apply, smul_eq_mul, mul_assoc]
  calc
    matrixCoeff (oscillatorOp K) (z * h) φ φ'
        = vecInner (χ • oscillatorOp K h φ + (0 : ℂ) • (0 : L → ℂ)) φ' := by
      simp [matrixCoeff, hcomp]
    _ = χ * matrixCoeff (oscillatorOp K) h φ φ' := by
      rw [vecInner_linear_left]
      simp [matrixCoeff]
/-- Tempered Harish-Chandra growth envelope `(weight, spherical, height, baseExp)` on `α`. -/
structure TemperedEnvelope (α : Type*) where
  /-- Haar shell measure weight `w(h)`. -/
  weight : α → ℝ
  /-- Harish-Chandra spherical function `Ξ_v(h)`. -/
  spherical : α → ℝ
  /-- Logarithmic height function `σ(h)`. -/
  height : α → ℝ
  /-- Baseline polynomial exponent `M₀` for spherical `Ξ²` summability. -/
  baseExp : ℕ
/-- Extensionality for `TemperedEnvelope`. -/
@[scoped ext] theorem temperedEnvelope_ext {α : Type*} {E₁ E₂ : TemperedEnvelope α}
    (hw : E₁.weight = E₂.weight) (hs : E₁.spherical = E₂.spherical)
    (hh : E₁.height = E₂.height) (hb : E₁.baseExp = E₂.baseExp) : E₁ = E₂ :=
  congr (congr (congr (congrArg TemperedEnvelope.mk hw) hs) hh) hb
/-- Positivity and spherical `L²`-integrability laws for `TemperedEnvelope`. -/
def IsTemperedEnvelope {α : Type*} (E : TemperedEnvelope α) : Prop :=
  (∀ h : α, 0 ≤ E.weight h) ∧ (∀ h : α, 0 ≤ E.spherical h) ∧ (∀ h : α, 0 ≤ E.height h) ∧
    Summable (fun h : α => E.weight h * E.spherical h ^ 2 * ((1 + E.height h) ^ E.baseExp)⁻¹)
/-- Local matrix-coefficient triple `(coeff₁, coeff₂, oscCoeff, deg₁, deg₂, decayOrder)`. -/
structure MatrixCoeffTriple (α : Type*) where
  /-- First unitary representation matrix coefficient `⟨π₁(h) u₁, u₁'⟩`. -/
  coeff₁ : α → ℂ
  /-- Second unitary representation matrix coefficient `⟨π₂(h) u₂, u₂'⟩`. -/
  coeff₂ : α → ℂ
  /-- Oscillator representation matrix coefficient `⟨ω_ψ(h) φ, φ'⟩`. -/
  oscCoeff : α → ℂ
  /-- Weak Harish-Chandra polynomial exponent `d₁` for `coeff₁`. -/
  deg₁ : ℕ
  /-- Weak Harish-Chandra polynomial exponent `d₂` for `coeff₂`. -/
  deg₂ : ℕ
  /-- Schwartz-Weil rapid-decay exponent `N` for `oscCoeff`. -/
  decayOrder : ℕ
/-- Extensionality for `MatrixCoeffTriple`. -/
@[scoped ext] theorem coeffTriple_ext {α : Type*} {M₁ M₂ : MatrixCoeffTriple α}
    (hc₁ : M₁.coeff₁ = M₂.coeff₁) (hc₂ : M₁.coeff₂ = M₂.coeff₂)
    (ho : M₁.oscCoeff = M₂.oscCoeff) (hd₁ : M₁.deg₁ = M₂.deg₁)
    (hd₂ : M₁.deg₂ = M₂.deg₂) (hN : M₁.decayOrder = M₂.decayOrder) : M₁ = M₂ :=
  congr (congr (congr (congr (congr (congrArg MatrixCoeffTriple.mk hc₁) hc₂) ho) hd₁) hd₂) hN
/-- Weak Harish-Chandra bounds `‖Φ_i(h)‖ ≤ C_i Ξ(h)(1 + σ(h))^{d_i}` paired with Schwartz-Weil
decay `‖Φ₃(h)‖ ≤ C₃ ((1 + σ(h))^N)⁻¹`. -/
def IsTemperedCoeffTriple {α : Type*} (E : TemperedEnvelope α) (M : MatrixCoeffTriple α) (C₁ C₂
    C₃ : ℝ) : Prop :=
  0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
    ∀ h : α,
      ‖M.coeff₁ h‖ ≤ C₁ * E.spherical h * (1 + E.height h) ^ M.deg₁ ∧
      ‖M.coeff₂ h‖ ≤ C₂ * E.spherical h * (1 + E.height h) ^ M.deg₂ ∧
      ‖M.oscCoeff h‖ ≤ C₃ * ((1 + E.height h) ^ M.decayOrder)⁻¹
/-- Pointwise weighted Fourier-Jacobi integrand `w(h) Φ₁(h) Φ₂(h) Φ₃(h)` in `ℂ`. -/
def fourierJacobiIntegrand {α : Type*} (E : TemperedEnvelope α) (M : MatrixCoeffTriple α) (h :
    α) : ℂ := (E.weight h : ℂ) * M.coeff₁ h * M.coeff₂ h * M.oscCoeff h
/-- Regularized infinite Fourier-Jacobi matrix-coefficient integral via `tsum`. -/
noncomputable def fourierJacobiSeries {α : Type*} (E : TemperedEnvelope α) (M :
    MatrixCoeffTriple α) : ℂ := ∑' h : α, fourierJacobiIntegrand E M h
/-- Pointwise majorant inequality bounding `‖fourierJacobiIntegrand E M h‖` by the spherical
`Ξ²` envelope whenever `deg₁ + deg₂ + baseExp ≤ decayOrder`. -/
theorem norm_fourierJacobiIntegrand_le {α : Type*} {E : TemperedEnvelope α} {M :
    MatrixCoeffTriple α} {C₁ C₂ C₃ : ℝ} (hE : IsTemperedEnvelope E) (hM : IsTemperedCoeffTriple
    E M C₁ C₂ C₃) (hdeg : M.deg₁ + M.deg₂ + E.baseExp ≤ M.decayOrder) (h : α) :
    ‖fourierJacobiIntegrand E M h‖ ≤ (C₁ * C₂ * C₃) * (E.weight h * E.spherical h ^ 2 * ((1 +
    E.height h) ^ E.baseExp)⁻¹) := by
  rcases hE with ⟨hw, hxi, hht, _⟩
  rcases hM with ⟨hC₁, hC₂, hC₃, hbd⟩
  rcases hbd h with ⟨hb₁, hb₂, hb₃⟩
  set s : ℝ := 1 + E.height h
  have hs_one : 1 ≤ s := by linarith [hht h]
  have hs_pos : 0 < s := by linarith
  have hw_h : 0 ≤ E.weight h := hw h
  have hxi_h : 0 ≤ E.spherical h := hxi h
  have hpow_le : s ^ (M.deg₁ + M.deg₂ + E.baseExp) ≤ s ^ M.decayOrder :=
    pow_le_pow_right₀ hs_one hdeg
  have hpow_decay : s ^ M.deg₁ * s ^ M.deg₂ * (s ^ M.decayOrder)⁻¹ ≤ (s ^ E.baseExp)⁻¹ := by
    have hneN : s ^ M.decayOrder ≠ 0 := ne_of_gt (pow_pos hs_pos M.decayOrder)
    have hneB : s ^ E.baseExp ≠ 0 := ne_of_gt (pow_pos hs_pos E.baseExp)
    have hmul : (s ^ M.deg₁ * s ^ M.deg₂ * s ^ E.baseExp) * ((s ^ M.decayOrder)⁻¹ * (s ^
      E.baseExp)⁻¹) ≤ s ^ M.decayOrder * ((s ^ M.decayOrder)⁻¹ * (s ^ E.baseExp)⁻¹) :=
      mul_le_mul_of_nonneg_right (by simpa [pow_add, mul_assoc] using hpow_le) (by positivity)
    have hlhs : (s ^ M.deg₁ * s ^ M.deg₂ * s ^ E.baseExp) * ((s ^ M.decayOrder)⁻¹ * (s ^
      E.baseExp)⁻¹) = s ^ M.deg₁ * s ^ M.deg₂ * (s ^ M.decayOrder)⁻¹ := by field_simp [hneN, hneB]
    have hrhs : s ^ M.decayOrder * ((s ^ M.decayOrder)⁻¹ * (s ^ E.baseExp)⁻¹) =
      (s ^ E.baseExp)⁻¹ := by field_simp [hneN, hneB]
    linarith
  have h123 : ‖M.coeff₁ h‖ * ‖M.coeff₂ h‖ * ‖M.oscCoeff h‖ ≤ (C₁ * E.spherical h * s ^ M.deg₁) *
      (C₂ * E.spherical h * s ^ M.deg₂) * (C₃ * (s ^ M.decayOrder)⁻¹) :=
    mul_le_mul (mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)) hb₃
      (norm_nonneg _) (by positivity)
  have hw_norm : ‖(E.weight h : ℂ)‖ = E.weight h := by
    rw [Complex.norm_real, Real.norm_of_nonneg hw_h]
  calc
    ‖fourierJacobiIntegrand E M h‖ = E.weight h * (‖M.coeff₁ h‖ * ‖M.coeff₂ h‖ * ‖M.oscCoeff h‖) :=
      by simp only [fourierJacobiIntegrand, norm_mul, hw_norm]
         ring
    _ ≤ E.weight h * ((C₁ * E.spherical h * s ^ M.deg₁) * (C₂ * E.spherical h * s ^ M.deg₂) *
          (C₃ * (s ^ M.decayOrder)⁻¹)) := mul_le_mul_of_nonneg_left h123 hw_h
    _ = (C₁ * C₂ * C₃ * E.weight h * E.spherical h ^ 2) * (s ^ M.deg₁ * s ^ M.deg₂ *
          (s ^ M.decayOrder)⁻¹) := by ring
    _ ≤ (C₁ * C₂ * C₃ * E.weight h * E.spherical h ^ 2) * (s ^ E.baseExp)⁻¹ :=
      mul_le_mul_of_nonneg_left hpow_decay (by positivity)
    _ = (C₁ * C₂ * C₃) * (E.weight h * E.spherical h ^ 2 * ((1 + E.height h) ^ E.baseExp)⁻¹) := by
      dsimp [s]
      ring
/-- Absolute real-norm `Summable` convergence of `fourierJacobiIntegrand` under tempered
Harish-Chandra growth and Schwartz-Weil decay `deg₁ + deg₂ + baseExp ≤ decayOrder`. -/
theorem summable_norm_fourierJacobiIntegrand {α : Type*} {E : TemperedEnvelope α} {M :
    MatrixCoeffTriple α} {C₁ C₂ C₃ : ℝ} (hE : IsTemperedEnvelope E) (hM : IsTemperedCoeffTriple
    E M C₁ C₂ C₃) (hdeg : M.deg₁ + M.deg₂ + E.baseExp ≤ M.decayOrder) : Summable (fun h : α =>
    ‖fourierJacobiIntegrand E M h‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_fourierJacobiIntegrand_le hE hM hdeg) (hE.2.2.2.mul_left (C₁ * C₂ * C₃))
/-- Genuine `ℂ`-valued `Summable` convergence of `fourierJacobiIntegrand` under tempered
Harish-Chandra growth and Schwartz-Weil decay `deg₁ + deg₂ + baseExp ≤ decayOrder`. -/
theorem summable_fourierJacobiIntegrand {α : Type*} {E : TemperedEnvelope α} {M :
    MatrixCoeffTriple α} {C₁ C₂ C₃ : ℝ} (hE : IsTemperedEnvelope E) (hM : IsTemperedCoeffTriple
    E M C₁ C₂ C₃) (hdeg : M.deg₁ + M.deg₂ + E.baseExp ≤ M.decayOrder) : Summable
    (fourierJacobiIntegrand E M) :=
  Summable.of_norm_bounded (hE.2.2.2.mul_left (C₁ * C₂ * C₃))
    (norm_fourierJacobiIntegrand_le hE hM hdeg)
/-- Explicit `L¹` majorant bound on the norm of `fourierJacobiSeries E M`. -/
theorem norm_fourierJacobiSeries_le {α : Type*} {E : TemperedEnvelope α} {M : MatrixCoeffTriple
    α} {C₁ C₂ C₃ : ℝ} (hE : IsTemperedEnvelope E) (hM : IsTemperedCoeffTriple E M C₁ C₂ C₃)
    (hdeg : M.deg₁ + M.deg₂ + E.baseExp ≤ M.decayOrder) : ‖fourierJacobiSeries E M‖ ≤ (C₁ * C₂ *
    C₃) * ∑' h : α, E.weight h * E.spherical h ^ 2 * ((1 + E.height h) ^ E.baseExp)⁻¹ := by
  have hsum_norm := summable_norm_fourierJacobiIntegrand hE hM hdeg
  have hmaj := hE.2.2.2.mul_left (C₁ * C₂ * C₃)
  calc
    ‖fourierJacobiSeries E M‖ ≤ ∑' h : α, ‖fourierJacobiIntegrand E M h‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' h : α, (C₁ * C₂ * C₃) *
          (E.weight h * E.spherical h ^ 2 * ((1 + E.height h) ^ E.baseExp)⁻¹) :=
      Summable.tsum_le_tsum (norm_fourierJacobiIntegrand_le hE hM hdeg) hsum_norm hmaj
    _ = (C₁ * C₂ * C₃) *
          ∑' h : α, E.weight h * E.spherical h ^ 2 * ((1 + E.height h) ^ E.baseExp)⁻¹ :=
      tsum_mul_left

/-! ### Part 3: Equivariance, Positivity, Cauchy-Schwarz, and Liu's Criterion -/

/-- Triple of `ℂ`-linear group actions `(rep₁, rep₂, osc)` on finite-dimensional models. -/
structure UnitaryTriple (G ι₁ ι₂ ι₃ : Type*) where
  /-- First complex linear representation `π₁` of `G` on `ι₁ → ℂ`. -/
  rep₁ : G → (ι₁ → ℂ) →ₗ[ℂ] (ι₁ → ℂ)
  /-- Second complex linear representation `π₂` of `G` on `ι₂ → ℂ`. -/
  rep₂ : G → (ι₂ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)
  /-- Oscillator representation `ω_ψ` of `G` on `ι₃ → ℂ`. -/
  osc : G → (ι₃ → ℂ) →ₗ[ℂ] (ι₃ → ℂ)
/-- Extensionality for `UnitaryTriple`. -/
@[scoped ext] theorem unitaryTriple_ext {G ι₁ ι₂ ι₃ : Type*} {T₁ T₂ : UnitaryTriple G ι₁ ι₂ ι₃}
    (h₁ : T₁.rep₁ = T₂.rep₁) (h₂ : T₁.rep₂ = T₂.rep₂) (h₃ : T₁.osc = T₂.osc) : T₁ = T₂ :=
  congr (congr (congrArg UnitaryTriple.mk h₁) h₂) h₃
/-- Predicate asserting that all three factors of `UnitaryTriple` are unitary group
representations with respect to `vecInner`. -/
def IsUnitaryTriple {G ι₁ ι₂ ι₃ : Type*} [Group G] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] (T :
    UnitaryTriple G ι₁ ι₂ ι₃) : Prop :=
  IsUnitaryRep T.rep₁ ∧ IsUnitaryRep T.rep₂ ∧ IsUnitaryRep T.osc
/-- Normalized Haar Fourier-Jacobi matrix-coefficient integral on a finite group `G`: `|G|⁻¹
∑_{h ∈ G} ⟨π₁(h) u₁, u₁'⟩ ⟨π₂(h) u₂, u₂'⟩ ⟨ω_ψ(h) φ, φ'⟩`. -/
noncomputable def fourierJacobiHaar {G ι₁ ι₂ ι₃ : Type*} [Fintype G] [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] (T : UnitaryTriple G ι₁ ι₂ ι₃) (u₁ u₁' : ι₁ → ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ →
    ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ *
    ∑ h : G, matrixCoeff T.rep₁ h u₁ u₁' *
      matrixCoeff T.rep₂ h u₂ u₂' * matrixCoeff T.osc h φ φ'
/-- `G`-averaged tensor vector `P(u₁, u₂, φ)(i₁, i₂, i₃) = |G|⁻¹ ∑_{g ∈ G} (π₁(g)u₁)(i₁)
(π₂(g)u₂)(i₂) (ω(g)φ)(i₃)`. -/
noncomputable def averagingTensor {G ι₁ ι₂ ι₃ : Type*} [Fintype G] (T : UnitaryTriple G ι₁ ι₂
    ι₃) (u₁ : ι₁ → ℂ) (u₂ : ι₂ → ℂ) (φ : ι₃ → ℂ) : ι₁ × ι₂ × ι₃ → ℂ :=
  fun p => (Fintype.card G : ℂ)⁻¹ *
    ∑ g : G, T.rep₁ g u₁ p.1 * T.rep₂ g u₂ p.2.1 * T.osc g φ p.2.2
section HaarLinearitySection
variable {G ι₁ ι₂ ι₃ : Type*} [Fintype G] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
/-- Evaluation of `fourierJacobiHaar` at `u₁ = 0`. -/
@[scoped simp] theorem fourierJacobiHaar_zero_first (T : UnitaryTriple G ι₁ ι₂ ι₃) (u₁' : ι₁ →
    ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ) : fourierJacobiHaar T 0 u₁' u₂ u₂' φ φ' = 0 := by
  simp [fourierJacobiHaar, matrixCoeff]
/-- Linearity of `fourierJacobiHaar` in the first vector argument `u₁`. -/
theorem fourierJacobiHaar_linear_first (T : UnitaryTriple G ι₁ ι₂ ι₃) (a b : ℂ) (u₁ v₁ u₁' : ι₁
    → ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ) : fourierJacobiHaar T (a • u₁ + b • v₁) u₁' u₂ u₂' φ
    φ' = a * fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ' + b * fourierJacobiHaar T v₁ u₁' u₂ u₂' φ φ'
    := by
  simp only [fourierJacobiHaar, matrixCoeff, map_add, map_smul, vecInner_linear_left,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun h _ => by ring)
/-- Conjugate-linearity of `fourierJacobiHaar` in the second vector argument `u₁'`. -/
theorem fourierJacobiHaar_conjLinear_second (T : UnitaryTriple G ι₁ ι₂ ι₃) (a b : ℂ) (u₁ u₁' v₁'
    : ι₁ → ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ) : fourierJacobiHaar T u₁ (a • u₁' + b • v₁') u₂
    u₂' φ φ' = star a * fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ' + star b * fourierJacobiHaar T u₁
    v₁' u₂ u₂' φ φ' := by
  simp only [fourierJacobiHaar, matrixCoeff, vecInner_conjLinear_right, Finset.mul_sum, ←
    Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun h _ => by ring)
/-- Linearity of `fourierJacobiHaar` in `u₂`. -/
theorem fourierJacobiHaar_linear_third (T : UnitaryTriple G ι₁ ι₂ ι₃) (a b : ℂ) (u₁ u₁' : ι₁ →
    ℂ) (u₂ v₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ) : fourierJacobiHaar T u₁ u₁' (a • u₂ + b • v₂) u₂' φ
    φ' = a * fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ' + b * fourierJacobiHaar T u₁ u₁' v₂ u₂' φ φ'
    := by
  simp only [fourierJacobiHaar, matrixCoeff, map_add, map_smul, vecInner_linear_left,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun h _ => by ring)
/-- Linearity of `fourierJacobiHaar` in the oscillator vector `φ`. -/
theorem fourierJacobiHaar_linear_fifth (T : UnitaryTriple G ι₁ ι₂ ι₃) (a b : ℂ) (u₁ u₁' : ι₁ →
    ℂ) (u₂ u₂' : ι₂ → ℂ) (φ ψ φ' : ι₃ → ℂ) : fourierJacobiHaar T u₁ u₁' u₂ u₂' (a • φ + b • ψ)
    φ' = a * fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ' + b * fourierJacobiHaar T u₁ u₁' u₂ u₂' ψ φ'
    := by
  simp only [fourierJacobiHaar, matrixCoeff, map_add, map_smul, vecInner_linear_left,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun h _ => by ring)
end HaarLinearitySection
section HaarGroupSection
variable {G ι₁ ι₂ ι₃ : Type*} [Group G] [Fintype G]
  [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
/-- Diagonal `G`-invariance of `fourierJacobiHaar` in the unprimed slots `(u₁, u₂, φ)`. -/
theorem fourierJacobiHaar_translate_right {T : UnitaryTriple G ι₁ ι₂ ι₃} (hT : IsUnitaryTriple
    T) (g : G) (u₁ u₁' : ι₁ → ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ) : fourierJacobiHaar T (T.rep₁
    g u₁) u₁' (T.rep₂ g u₂) u₂' (T.osc g φ) φ' = fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ' := by
  rcases hT with ⟨h₁, h₂, h₃⟩
  have hm₁ : ∀ h : G, matrixCoeff T.rep₁ h (T.rep₁ g u₁) u₁' = matrixCoeff T.rep₁ (h * g) u₁ u₁'
    := fun h => by simp [matrixCoeff, h₁.2.1 h g]
  have hm₂ : ∀ h : G, matrixCoeff T.rep₂ h (T.rep₂ g u₂) u₂' = matrixCoeff T.rep₂ (h * g) u₂ u₂'
    := fun h => by simp [matrixCoeff, h₂.2.1 h g]
  have hm₃ : ∀ h : G, matrixCoeff T.osc h (T.osc g φ) φ' = matrixCoeff T.osc (h * g) φ φ' := fun
    h => by simp [matrixCoeff, h₃.2.1 h g]
  unfold fourierJacobiHaar
  congr 1
  simp only [hm₁, hm₂, hm₃]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun x =>
    matrixCoeff T.rep₁ x u₁ u₁' * matrixCoeff T.rep₂ x u₂ u₂' * matrixCoeff T.osc x φ φ')
/-- Diagonal `G`-invariance of `fourierJacobiHaar` in the primed slots `(u₁', u₂', φ')`. -/
theorem fourierJacobiHaar_translate_left {T : UnitaryTriple G ι₁ ι₂ ι₃} (hT : IsUnitaryTriple T)
    (g : G) (u₁ u₁' : ι₁ → ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ) : fourierJacobiHaar T u₁ (T.rep₁
    g u₁') u₂ (T.rep₂ g u₂') φ (T.osc g φ') = fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ' := by
  rcases hT with ⟨h₁, h₂, h₃⟩
  have hl₁ : ∀ h : G, matrixCoeff T.rep₁ h u₁ (T.rep₁ g u₁') = matrixCoeff T.rep₁ (g⁻¹ * h) u₁
    u₁' := fun h => by
    simpa [matrixCoeff, mul_assoc] using ((unitaryRep_coeff_inv_mul h₁) g h u₁ u₁').symm
  have hl₂ : ∀ h : G, matrixCoeff T.rep₂ h u₂ (T.rep₂ g u₂') = matrixCoeff T.rep₂ (g⁻¹ * h) u₂
    u₂' := fun h => by
    simpa [matrixCoeff, mul_assoc] using ((unitaryRep_coeff_inv_mul h₂) g h u₂ u₂').symm
  have hl₃ : ∀ h : G, matrixCoeff T.osc h φ (T.osc g φ') = matrixCoeff T.osc (g⁻¹ * h) φ φ' :=
    fun h => by
    simpa [matrixCoeff, mul_assoc] using ((unitaryRep_coeff_inv_mul h₃) g h φ φ').symm
  unfold fourierJacobiHaar
  congr 1
  simp only [hl₁, hl₂, hl₃]
  exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x =>
    matrixCoeff T.rep₁ x u₁ u₁' * matrixCoeff T.rep₂ x u₂ u₂' * matrixCoeff T.osc x φ φ')
/-- Hermitian conjugate symmetry of `fourierJacobiHaar` under swapping primed and unprimed
vectors. -/
theorem star_fourierJacobiHaar {T : UnitaryTriple G ι₁ ι₂ ι₃} (hT : IsUnitaryTriple T) (u₁ u₁' :
    ι₁ → ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ) : star (fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ') =
    fourierJacobiHaar T u₁' u₁ u₂' u₂ φ' φ := by
  rcases hT with ⟨h₁, h₂, h₃⟩
  have hcard_star : star ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by simp
  have hterm : ∀ h : G, star (matrixCoeff T.rep₁ h u₁ u₁' * matrixCoeff T.rep₂ h u₂ u₂' *
    matrixCoeff T.osc h φ φ') = matrixCoeff T.rep₁ h⁻¹ u₁' u₁ * matrixCoeff T.rep₂ h⁻¹ u₂' u₂ *
    matrixCoeff T.osc h⁻¹ φ' φ := by
    intro h
    simp only [star_mul]
    rw [← (unitaryRep_coeff_inv h₁), ← (unitaryRep_coeff_inv h₂), ← (unitaryRep_coeff_inv h₃)]
    ring
  unfold fourierJacobiHaar
  rw [star_mul, hcard_star, mul_comm _ ((Fintype.card G : ℂ)⁻¹), star_sum]
  congr 1
  simp only [hterm]
  exact Equiv.sum_comp (Equiv.inv G) (fun x =>
    matrixCoeff T.rep₁ x u₁' u₁ * matrixCoeff T.rep₂ x u₂' u₂ * matrixCoeff T.osc x φ' φ)
private theorem card_complex_ne_zero : (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
private theorem vecInner_mul_three (a₁ b₁ : ι₁ → ℂ) (a₂ b₂ : ι₂ → ℂ) (a₃ b₃ : ι₃ → ℂ) : vecInner
    a₁ b₁ * vecInner a₂ b₂ * vecInner a₃ b₃ = ∑ p : ι₁ × ι₂ × ι₃, (a₁ p.1 * a₂ p.2.1 * a₃ p.2.2)
    * star (b₁ p.1 * b₂ p.2.1 * b₃ p.2.2) := by
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [vecInner, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i₁ _
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [vecInner, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i₂ _
  rw [vecInner, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i₃ _
  simp only [star_mul]
  ring
/-- Spectral projector factorization: `fourierJacobiHaar` equals the Hermitian inner product
`vecInner (averagingTensor T u₁ u₂ φ) (averagingTensor T u₁' u₂' φ')`. -/
theorem fourierJacobiHaar_eq_vecInner_averagingTensor {T : UnitaryTriple G ι₁ ι₂ ι₃} (hT :
    IsUnitaryTriple T) (u₁ u₁' : ι₁ → ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ) : fourierJacobiHaar T
    u₁ u₁' u₂ u₂' φ φ' = vecInner (averagingTensor T u₁ u₂ φ) (averagingTensor T u₁' u₂' φ') :=
    by
  rcases hT with ⟨h₁, h₂, h₃⟩
  have hcard : (Fintype.card G : ℂ) ≠ 0 := card_complex_ne_zero
  have hcard_star : star ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by simp
  let F : G → ℂ := fun h =>
    matrixCoeff T.rep₁ h u₁ u₁' * matrixCoeff T.rep₂ h u₂ u₂' * matrixCoeff T.osc h φ φ'
  have hshift : ∀ g₁ : G, (∑ g₂ : G, F (g₁⁻¹ * g₂)) = ∑ h : G, F h := fun g₁ =>
    Equiv.sum_comp (Equiv.mulLeft g₁⁻¹) F
  have hdouble : (∑ g₁ : G, ∑ g₂ : G, F (g₁⁻¹ * g₂)) = (Fintype.card G : ℂ) * ∑ h : G, F h := by
    simp [hshift]
  have hexpand : ∀ g₁ g₂ : G, F (g₁⁻¹ * g₂) = ∑ p : ι₁ × ι₂ × ι₃, (T.rep₁ g₂ u₁ p.1 * T.rep₂ g₂
    u₂ p.2.1 * T.osc g₂ φ p.2.2) * star (T.rep₁ g₁ u₁' p.1 * T.rep₂ g₁ u₂' p.2.1 * T.osc g₁ φ'
    p.2.2) := by
    intro g₁ g₂
    dsimp [F]
    rw [(unitaryRep_coeff_inv_mul h₁), (unitaryRep_coeff_inv_mul h₂), (unitaryRep_coeff_inv_mul h₃)]
    exact vecInner_mul_three _ _ _ _ _ _
  have hswap1 : (∑ g₁ : G, ∑ g₂ : G, F (g₁⁻¹ * g₂)) = ∑ g₁ : G, ∑ p : ι₁ × ι₂ × ι₃, ∑ g₂ : G,
    (T.rep₁ g₂ u₁ p.1 * T.rep₂ g₂ u₂ p.2.1 * T.osc g₂ φ p.2.2) * star (T.rep₁ g₁ u₁' p.1 *
    T.rep₂ g₁ u₂' p.2.1 * T.osc g₁ φ' p.2.2) := by
    apply Finset.sum_congr rfl
    intro g₁ _
    simp only [hexpand]
    exact Finset.sum_comm
  have hswap2 : (∑ g₁ : G, ∑ g₂ : G, F (g₁⁻¹ * g₂)) = ∑ p : ι₁ × ι₂ × ι₃, (∑ g₂ : G, T.rep₁ g₂
    u₁ p.1 * T.rep₂ g₂ u₂ p.2.1 * T.osc g₂ φ p.2.2) * star (∑ g₁ : G, T.rep₁ g₁ u₁' p.1 * T.rep₂
    g₁ u₂' p.2.1 * T.osc g₁ φ' p.2.2) := by
    rw [hswap1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g₁ _
    rw [Finset.sum_mul]
  have hvec : vecInner (averagingTensor T u₁ u₂ φ) (averagingTensor T u₁' u₂' φ') =
    ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) * ∑ g₁ : G, ∑ g₂ : G, F (g₁⁻¹ * g₂) := by
    rw [hswap2, Finset.mul_sum, vecInner]
    apply Finset.sum_congr rfl
    intro p _
    simp only [averagingTensor, star_mul, hcard_star]
    ring
  rw [hvec, hdouble]
  dsimp [fourierJacobiHaar, F]
  field_simp [hcard]
/-- Diagonal `fourierJacobiHaar` equals `(vecNormSq (averagingTensor T u₁ u₂ φ) : ℂ)`. -/
theorem fourierJacobiHaar_diag_eq_normSq {T : UnitaryTriple G ι₁ ι₂ ι₃} (hT : IsUnitaryTriple T)
    (u₁ : ι₁ → ℂ) (u₂ : ι₂ → ℂ) (φ : ι₃ → ℂ) : fourierJacobiHaar T u₁ u₁ u₂ u₂ φ φ = (vecNormSq
    (averagingTensor T u₁ u₂ φ) : ℂ) := by
  rw [fourierJacobiHaar_eq_vecInner_averagingTensor hT, vecInner_self_eq_normSq]
/-- Diagonal Hermitian reality: `(fourierJacobiHaar T u₁ u₁ u₂ u₂ φ φ).im = 0`. -/
theorem fourierJacobiHaar_diag_im_eq_zero {T : UnitaryTriple G ι₁ ι₂ ι₃} (hT : IsUnitaryTriple
    T) (u₁ : ι₁ → ℂ) (u₂ : ι₂ → ℂ) (φ : ι₃ → ℂ) : (fourierJacobiHaar T u₁ u₁ u₂ u₂ φ φ).im = 0
    := by rw [fourierJacobiHaar_diag_eq_normSq hT, Complex.ofReal_im]
/-- Diagonal Hermitian nonnegativity: `0 ≤ (fourierJacobiHaar T u₁ u₁ u₂ u₂ φ φ).re`. -/
theorem fourierJacobiHaar_diag_re_nonneg {T : UnitaryTriple G ι₁ ι₂ ι₃} (hT : IsUnitaryTriple T)
    (u₁ : ι₁ → ℂ) (u₂ : ι₂ → ℂ) (φ : ι₃ → ℂ) : 0 ≤ (fourierJacobiHaar T u₁ u₁ u₂ u₂ φ φ).re :=
    by
  rw [fourierJacobiHaar_diag_eq_normSq hT, Complex.ofReal_re]
  exact vecNormSq_nonneg _
/-- Diagonal vanishing characterization `fourierJacobiHaar = 0 ↔ averagingTensor = 0`. -/
theorem fourierJacobiHaar_diag_eq_zero_iff {T : UnitaryTriple G ι₁ ι₂ ι₃} (hT : IsUnitaryTriple
    T) (u₁ : ι₁ → ℂ) (u₂ : ι₂ → ℂ) (φ : ι₃ → ℂ) : fourierJacobiHaar T u₁ u₁ u₂ u₂ φ φ = 0 ↔
    averagingTensor T u₁ u₂ φ = 0 := by
  rw [fourierJacobiHaar_diag_eq_normSq hT, Complex.ofReal_eq_zero, vecNormSq_eq_zero_iff]
/-- Cauchy-Schwarz inequality bounding `Complex.normSq (fourierJacobiHaar T ...)` by the product
of the two diagonal real values. -/
theorem normSq_fourierJacobiHaar_le {T : UnitaryTriple G ι₁ ι₂ ι₃} (hT : IsUnitaryTriple T) (u₁
    u₁' : ι₁ → ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ) : Complex.normSq (fourierJacobiHaar T u₁ u₁'
    u₂ u₂' φ φ') ≤ (fourierJacobiHaar T u₁ u₁ u₂ u₂ φ φ).re * (fourierJacobiHaar T u₁' u₁' u₂'
    u₂' φ' φ').re := by
  rw [fourierJacobiHaar_eq_vecInner_averagingTensor hT u₁ u₁' u₂ u₂' φ φ',
    fourierJacobiHaar_diag_eq_normSq hT u₁ u₂ φ, fourierJacobiHaar_diag_eq_normSq hT u₁' u₂' φ',
    Complex.ofReal_re, Complex.ofReal_re]
  exact normSq_vecInner_le _ _
/-- Predicate asserting that `z : G` acts on `ι → ℂ` via `ρ` by scalar eigenvalue `χ : ℂ`. -/
def ActsByScalar {H κ : Type*} (ρ : H → (κ → ℂ) →ₗ[ℂ] (κ → ℂ)) (z : H) (χ : ℂ) : Prop :=
  ∀ u : κ → ℂ, ρ z u = χ • u
/-- Central character obstruction: if `z : G` acts on `(rep₁, rep₂, osc)` by scalars `(χ₁, χ₂,
χ₃)` with `χ₁ * χ₂ * χ₃ ≠ 1`, then `fourierJacobiHaar` vanishes identically. -/
theorem fourierJacobiHaar_eq_zero_of_central_mismatch {T : UnitaryTriple G ι₁ ι₂ ι₃}
    (hT : IsUnitaryTriple T) {z : G} {χ₁ χ₂ χ₃ : ℂ} (hz₁ : ActsByScalar T.rep₁ z χ₁)
    (hz₂ : ActsByScalar T.rep₂ z χ₂) (hz₃ : ActsByScalar T.osc z χ₃) (hne : χ₁ * χ₂ * χ₃ ≠ 1)
    (u₁ u₁' : ι₁ → ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ) :
    fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ' = 0 := by
  have hshift := fourierJacobiHaar_translate_right hT z u₁ u₁' u₂ u₂' φ φ'
  rw [hz₁ u₁, hz₂ u₂, hz₃ φ] at hshift
  have hlin₁ := fourierJacobiHaar_linear_first T χ₁ 0 u₁ 0 u₁' (χ₂ • u₂) u₂' (χ₃ • φ) φ'
  have hlin₂ := fourierJacobiHaar_linear_third T χ₂ 0 u₁ u₁' u₂ 0 u₂' (χ₃ • φ) φ'
  have hlin₃ := fourierJacobiHaar_linear_fifth T χ₃ 0 u₁ u₁' u₂ u₂' φ 0 φ'
  simp only [zero_smul, add_zero, zero_mul] at hlin₁ hlin₂ hlin₃
  rw [hlin₁, hlin₂, hlin₃, ← mul_assoc, ← mul_assoc] at hshift
  have hzero : (χ₁ * χ₂ * χ₃ - 1) * fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ' = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
end HaarGroupSection

/-- Predicate asserting `ℂ`-trilinearity and diagonal `G`-invariance of `ℓ` under `T`. -/
def IsInvariantTrilinear {G ι₁ ι₂ ι₃ : Type*} (T : UnitaryTriple G ι₁ ι₂ ι₃)
    (ℓ : (ι₁ → ℂ) → (ι₂ → ℂ) → (ι₃ → ℂ) → ℂ) : Prop :=
  (∀ (a b : ℂ) (u₁ v₁ : ι₁ → ℂ) (u₂ : ι₂ → ℂ) (φ : ι₃ → ℂ),
      ℓ (a • u₁ + b • v₁) u₂ φ = a * ℓ u₁ u₂ φ + b * ℓ v₁ u₂ φ) ∧
    (∀ (a b : ℂ) (u₁ : ι₁ → ℂ) (u₂ v₂ : ι₂ → ℂ) (φ : ι₃ → ℂ),
      ℓ u₁ (a • u₂ + b • v₂) φ = a * ℓ u₁ u₂ φ + b * ℓ u₁ v₂ φ) ∧
    (∀ (a b : ℂ) (u₁ : ι₁ → ℂ) (u₂ : ι₂ → ℂ) (φ ψ : ι₃ → ℂ),
      ℓ u₁ u₂ (a • φ + b • ψ) = a * ℓ u₁ u₂ φ + b * ℓ u₁ u₂ ψ) ∧
    ∀ (g : G) (u₁ : ι₁ → ℂ) (u₂ : ι₂ → ℂ) (φ : ι₃ → ℂ),
      ℓ (T.rep₁ g u₁) (T.rep₂ g u₂) (T.osc g φ) = ℓ u₁ u₂ φ
/-- Associated trilinear functional `(u₁, u₂, φ) ↦ fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ'`. -/
noncomputable def associatedTrilinear {G ι₁ ι₂ ι₃ : Type*} [Fintype G] [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] (T : UnitaryTriple G ι₁ ι₂ ι₃) (u₁' : ι₁ → ℂ) (u₂' : ι₂ → ℂ) (φ' : ι₃ → ℂ) :
    (ι₁ → ℂ) → (ι₂ → ℂ) → (ι₃ → ℂ) → ℂ := fun u₁ u₂ φ => fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ'
/-- Every `associatedTrilinear T u₁' u₂' φ'` is a `G`-invariant trilinear functional. -/
theorem isInvariantTrilinear_associatedTrilinear {G ι₁ ι₂ ι₃ : Type*} [Group G] [Fintype G]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] {T : UnitaryTriple G ι₁ ι₂ ι₃} (hT : IsUnitaryTriple
    T) (u₁' : ι₁ → ℂ) (u₂' : ι₂ → ℂ) (φ' : ι₃ → ℂ) : IsInvariantTrilinear T (associatedTrilinear
    T u₁' u₂' φ') :=
  ⟨fun a b u₁ v₁ u₂ φ => fourierJacobiHaar_linear_first T a b u₁ v₁ u₁' u₂ u₂' φ φ',
   fun a b u₁ u₂ v₂ φ => fourierJacobiHaar_linear_third T a b u₁ u₁' u₂ v₂ u₂' φ φ',
   fun a b u₁ u₂ φ ψ => fourierJacobiHaar_linear_fifth T a b u₁ u₁' u₂ u₂' φ ψ φ',
   fun g u₁ u₂ φ => fourierJacobiHaar_translate_right hT g u₁ u₁' u₂ u₂' φ φ'⟩
private theorem linear_finset_sum {ι α : Type*} (L : (ι → ℂ) → ℂ) (hlin : ∀ (a b
    : ℂ) (x y : ι → ℂ), L (a • x + b • y) = a * L x + b * L y) (s : Finset α) (c : α → ℂ) (v : α
    → ι → ℂ) : L (∑ k ∈ s, c k • v k) = ∑ k ∈ s, c k * L (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hlin 0 0 0 0
  | @insert a s ha ih =>
    have hstep := hlin (c a) 1 (v a) (∑ x ∈ s, c x • v x)
    rw [one_smul, one_mul] at hstep
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hstep, ih]
private theorem vec_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℂ) : u = ∑ i
    : ι, u i • (Pi.single i (1 : ℂ) : ι → ℂ) :=
  funext (fun j => by simp [Finset.sum_apply, Pi.single_apply])

section LiuCriterionSection
variable {G ι₁ ι₂ ι₃ : Type*} [Group G] [Fintype G] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
/-- Canonical factorization of any `G`-invariant trilinear functional through `averagingTensor`. -/
theorem invariantTrilinear_eq_averaging [DecidableEq ι₁] [DecidableEq ι₂]
    [DecidableEq ι₃] {T : UnitaryTriple G ι₁ ι₂ ι₃}
    {ℓ : (ι₁ → ℂ) → (ι₂ → ℂ) → (ι₃ → ℂ) → ℂ} (hℓ : IsInvariantTrilinear T ℓ)
    (u₁ : ι₁ → ℂ) (u₂ : ι₂ → ℂ) (φ : ι₃ → ℂ) : ℓ u₁ u₂ φ = ∑ p : ι₁ × ι₂ × ι₃,
      averagingTensor T u₁ u₂ φ p * ℓ (Pi.single p.1 1) (Pi.single p.2.1 1) (Pi.single p.2.2 1) :=
    by
  rcases hℓ with ⟨hl₁, hl₂, hl₃, hinv⟩
  have hcard : (Fintype.card G : ℂ) ≠ 0 := card_complex_ne_zero
  have hexp : ∀ (x₁ : ι₁ → ℂ) (x₂ : ι₂ → ℂ) (x₃ : ι₃ → ℂ), ℓ x₁ x₂ x₃ = ∑ p : ι₁ × ι₂ × ι₃, (x₁
    p.1 * x₂ p.2.1 * x₃ p.2.2) * ℓ (Pi.single p.1 1) (Pi.single p.2.1 1) (Pi.single p.2.2 1) :=
    by
    intro x₁ x₂ x₃
    conv_rhs => rw [Fintype.sum_prod_type]
    conv_lhs => rw [vec_eq_sum_single x₁]
    rw [linear_finset_sum (fun z => ℓ z x₂ x₃) (fun a b x y => hl₁ a b x y x₂ x₃)]
    apply Finset.sum_congr rfl
    intro i₁ _
    conv_rhs => rw [Fintype.sum_prod_type]
    conv_lhs => rw [vec_eq_sum_single x₂]
    rw [linear_finset_sum (fun z => ℓ (Pi.single i₁ 1) z x₃)
      (fun a b x y => hl₂ a b (Pi.single i₁ 1) x y x₃), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i₂ _
    conv_lhs => rw [vec_eq_sum_single x₃]
    rw [linear_finset_sum (fun z => ℓ (Pi.single i₁ 1) (Pi.single i₂ 1) z)
      (fun a b x y => hl₃ a b (Pi.single i₁ 1) (Pi.single i₂ 1) x y),
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i₃ _ => by ring)
  have havg : ℓ u₁ u₂ φ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ℓ (T.rep₁ g u₁) (T.rep₂ g u₂) (T.osc
    g φ) := by
    simp only [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
  have hsum_g : (∑ g : G, ℓ (T.rep₁ g u₁) (T.rep₂ g u₂) (T.osc g φ)) = ∑ g : G, ∑ p : ι₁ × ι₂ ×
    ι₃, (T.rep₁ g u₁ p.1 * T.rep₂ g u₂ p.2.1 * T.osc g φ p.2.2) * ℓ (Pi.single p.1 1) (Pi.single
    p.2.1 1) (Pi.single p.2.2 1) := Finset.sum_congr rfl (fun g _ => hexp _ _ _)
  rw [havg, hsum_g, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp only [averagingTensor, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun g _ => by ring)
/-- **Liu's Local Fourier-Jacobi Nonvanishing Criterion (Theorem 2.2)**: `fourierJacobiHaar T` is
not identically zero iff a nonzero `G`-invariant trilinear functional exists. -/
theorem fourierJacobiHaar_exists_ne_zero_iff {T : UnitaryTriple G ι₁ ι₂ ι₃}
    (hT : IsUnitaryTriple T) : (∃ (u₁ u₁' : ι₁ → ℂ) (u₂ u₂' : ι₂ → ℂ) (φ φ' : ι₃ → ℂ),
      fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ' ≠ 0) ↔
    ∃ ℓ : (ι₁ → ℂ) → (ι₂ → ℂ) → (ι₃ → ℂ) → ℂ, IsInvariantTrilinear T ℓ ∧
      ∃ u₁ u₂ φ, ℓ u₁ u₂ φ ≠ 0 := by
  classical
  refine ⟨fun ⟨u₁, u₁', u₂, u₂', φ, φ', hne⟩ => ⟨associatedTrilinear T u₁' u₂' φ',
    isInvariantTrilinear_associatedTrilinear hT u₁' u₂' φ', u₁, u₂, φ, hne⟩, ?_⟩
  rintro ⟨ℓ, hℓ, u₁, u₂, φ, hne⟩
  refine ⟨u₁, u₁, u₂, u₂, φ, φ, fun hzero => hne ?_⟩
  have hP := (fourierJacobiHaar_diag_eq_zero_iff hT u₁ u₂ φ).mp hzero
  simpa [hP] using (invariantTrilinear_eq_averaging hℓ) u₁ u₂ φ
/-- Diagonal positivity refinement of Liu's Theorem 2.2. -/
theorem fourierJacobiHaar_exists_diag_pos_iff {T : UnitaryTriple G ι₁ ι₂ ι₃}
    (hT : IsUnitaryTriple T) : (∃ (u₁ : ι₁ → ℂ) (u₂ : ι₂ → ℂ) (φ : ι₃ → ℂ),
      0 < (fourierJacobiHaar T u₁ u₁ u₂ u₂ φ φ).re) ↔
    ∃ ℓ : (ι₁ → ℂ) → (ι₂ → ℂ) → (ι₃ → ℂ) → ℂ, IsInvariantTrilinear T ℓ ∧
      ∃ u₁ u₂ φ, ℓ u₁ u₂ φ ≠ 0 := by
  rw [← fourierJacobiHaar_exists_ne_zero_iff hT]
  refine ⟨fun ⟨u₁, u₂, φ, hpos⟩ => ⟨u₁, u₁, u₂, u₂, φ, φ, fun hz => ?_⟩,
    fun ⟨u₁, u₁', u₂, u₂', φ, φ', hne⟩ => ⟨u₁, u₂, φ, ?_⟩⟩
  · rw [hz, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · have hcs := normSq_fourierJacobiHaar_le hT u₁ u₁' u₂ u₂' φ φ'
    have hpos_lhs : 0 < Complex.normSq (fourierJacobiHaar T u₁ u₁' u₂ u₂' φ φ') :=
      Complex.normSq_pos.mpr hne
    by_contra hle
    have hre0 : (fourierJacobiHaar T u₁ u₁ u₂ u₂ φ φ).re = 0 :=
      le_antisymm (not_lt.mp hle) (fourierJacobiHaar_diag_re_nonneg hT u₁ u₂ φ)
    rw [hre0, zero_mul] at hcs
    linarith
end LiuCriterionSection

/-! ### Part 4: Concrete Ground Realizations and Sharpness Counterexamples -/

/-- Non-scalar `2 × 2` skew-Hermitian form `Matrix.of ![![2i, 1], ![-1, i]]` over `ℂ`. -/
def splitSkewForm2 : SkewHermitianForm (Fin 2) ℂ :=
  ⟨Matrix.of ![![2 * Complex.I, 1], ![-1, Complex.I]],
   Matrix.of ![![-Complex.I, 1], ![-1, -2 * Complex.I]]⟩
/-- Rational `2 × 2` symplectic/skew-Hermitian form `Matrix.of ![![0, 1], ![-1, 0]]` over `ℚ`. -/
def ratSymplecticForm2 : SkewHermitianForm (Fin 2) ℚ :=
  ⟨Matrix.of ![![0, 1], ![-1, 0]], Matrix.of ![![0, -1], ![1, 0]]⟩
/-- Signature-`(2, 1)` `3 × 3` skew-Hermitian form over `ℂ`. -/
def anisotropicSkewForm3 : SkewHermitianForm (Fin 3) ℂ :=
  ⟨Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, Complex.I]],
   Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, -Complex.I]]⟩
/-- Verification that `splitSkewForm2` satisfies `IsSkewHermitianForm`. -/
theorem isSkewHermitianForm_splitSkewForm2 : IsSkewHermitianForm splitSkewForm2 := by
  refine ⟨Matrix.ext ?_, Matrix.ext ?_, Matrix.ext ?_⟩
  · simp only [Fin.forall_fin_two, Fin.isValue, splitSkewForm2, Matrix.conjTranspose_apply,
      Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · simp only [Fin.forall_fin_two, Fin.isValue, splitSkewForm2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
    ring_nf
    norm_num [Complex.I_sq]
  · simp only [Fin.forall_fin_two, Fin.isValue, splitSkewForm2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
    ring_nf
    norm_num [Complex.I_sq]
/-- Verification that `ratSymplecticForm2` satisfies `IsSkewHermitianForm`. -/
theorem isSkewHermitianForm_ratSymplecticForm2 : IsSkewHermitianForm ratSymplecticForm2 :=
  ⟨Matrix.ext (by simp [Fin.forall_fin_succ, ratSymplecticForm2]),
   Matrix.ext (by simp [Fin.forall_fin_succ, ratSymplecticForm2,
     Matrix.mul_apply, Fin.sum_univ_two]),
   Matrix.ext (by simp [Fin.forall_fin_succ, ratSymplecticForm2,
     Matrix.mul_apply, Fin.sum_univ_two])⟩
/-- Verification that `anisotropicSkewForm3` satisfies `IsSkewHermitianForm`. -/
theorem isSkewHermitianForm_anisotropicSkewForm3 : IsSkewHermitianForm anisotropicSkewForm3 :=
  ⟨Matrix.ext (by simp [Fin.forall_fin_succ, anisotropicSkewForm3]),
   Matrix.ext (by simp [Fin.forall_fin_succ, anisotropicSkewForm3,
     Matrix.mul_apply, Fin.sum_univ_three]),
   Matrix.ext (by simp [Fin.forall_fin_succ, anisotropicSkewForm3,
     Matrix.mul_apply, Fin.sum_univ_three])⟩
/-- Non-scalar symplectic rotation `Matrix.of ![![0, -1], ![1, 0]]` over `ℚ`. -/
def ratSymplecticRot2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -1], ![1, 0]]
/-- Ground verification of `PreservesSkewForm` and default `HeisenbergElem` origin over `ℚ`. -/
theorem preservesSkewForm_ratSymplecticRot2 :
    PreservesSkewForm ratSymplecticForm2 ratSymplecticRot2 ∧
      (default : HeisenbergElem (Fin 2) ℚ) = heisenbergOne :=
  ⟨Matrix.ext (by simp [Fin.forall_fin_succ, ratSymplecticForm2, ratSymplecticRot2,
     Matrix.mul_apply, Fin.sum_univ_two]), rfl⟩
/-- First closed Heisenberg generator `([1, i], 1 / 2)` over `Fin 2` and `ℂ`. -/
noncomputable def heisenbergGenA : HeisenbergElem (Fin 2) ℂ := ⟨![1, Complex.I], 1 / 2⟩
/-- Second closed Heisenberg generator `([i, 2], -1)` over `Fin 2` and `ℂ`. -/
def heisenbergGenB : HeisenbergElem (Fin 2) ℂ := ⟨![Complex.I, 2], -1⟩
/-- Closed rational Heisenberg generator `([2, -3], 5 / 2)` over `Fin 2` and `ℚ`. -/
def ratHeisenbergGen : HeisenbergElem (Fin 2) ℚ := ⟨![2, -3], 5 / 2⟩
/-- Ground Heisenberg product, commutator, and action verification on closed generators. -/
theorem heisenberg_ground_commutator_ne_one : (heisenbergMul splitSkewForm2 heisenbergGenA
    heisenbergGenB).vec = ![1 + Complex.I, Complex.I + 2] ∧ heisenbergComm splitSkewForm2
    heisenbergGenA heisenbergGenB ≠ heisenbergOne ∧ (heisenbergAct ratSymplecticRot2
    ratHeisenbergGen).vec = ![3, 2] ∧ (heisenbergInv ratHeisenbergGen).center = -5 / 2 := by
  refine ⟨funext_iff.mpr (by simp [Fin.forall_fin_succ, heisenbergGenA, heisenbergGenB]), ?_,
    funext_iff.mpr (by simp [Fin.forall_fin_succ, heisenbergAct, ratSymplecticRot2,
      ratHeisenbergGen]), by norm_num [heisenbergInv, ratHeisenbergGen]⟩
  intro hcomm
  have hc := congrArg HeisenbergElem.center hcomm
  rw [heisenbergComm_eq_center isSkewHermitianForm_splitSkewForm2.1] at hc
  simp only [heisenbergOne_center, skewPairing, splitSkewForm2, heisenbergGenA, heisenbergGenB,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hre := congrArg Complex.re hc
  norm_num at hre
/-- Non-skew-Hermitian matrix `Matrix.of ![![1, i], ![-i, 2]]` counterexample form over `ℂ`. -/
def hermitianCounterForm2 : SkewHermitianForm (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, Complex.I], ![-Complex.I, 2]],
   Matrix.of ![![2, -Complex.I], ![Complex.I, 1]]⟩
/-- Sharpness Counterexample 1: `hermitianCounterForm2` violates Heisenberg inversion. -/
theorem heisenbergMul_inv_ne_one_hermitianCounterForm2 : hermitianCounterForm2.matᴴ ≠
    -hermitianCounterForm2.mat ∧ heisenbergMul hermitianCounterForm2 heisenbergGenA
    (heisenbergInv heisenbergGenA) ≠ heisenbergOne := by
  refine ⟨fun hskew => ?_, fun hinv => ?_⟩
  · have h00 := congrFun (congrFun hskew 0) 0
    simp only [hermitianCounterForm2, Matrix.conjTranspose_apply, Matrix.neg_apply,
      Matrix.of_apply, Matrix.cons_val_zero, RCLike.star_def, map_one] at h00
    norm_num at h00
  · have hc := congrArg HeisenbergElem.center hinv
    simp only [heisenbergMul_center, heisenbergInv, heisenbergOne_center, heisenbergCocycle,
      Units.val_mk0, skewPairing, hermitianCounterForm2, heisenbergGenA, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, Pi.neg_apply, Pi.star_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hre := congrArg Complex.re hc
    norm_num at hre
/-- Weil coboundary `OscillatorKernel` on `Equiv.Perm L` twisted by `χ` and gauge `η`. -/
def weilCoboundaryKernel {L : Type*} (χ : Equiv.Perm L →* ℤˣ) (η : L → ℂ) :
    OscillatorKernel (Equiv.Perm L) L :=
  ⟨fun g i => (g⁻¹ : Equiv.Perm L) i,
   fun g i => ((χ g : ℤ) : ℂ) * (η i * star (η ((g⁻¹ : Equiv.Perm L) i)))⟩
private theorem normSq_intUnit_complex (u : ℤˣ) : Complex.normSq ((u : ℤ) : ℂ) = 1 :=
  (Int.units_eq_one_or u).elim (fun h => by simp [h]) (fun h => by simp [h])
/-- Any `weilCoboundaryKernel χ η` with unit-modulus `η` satisfies `IsOscillatorKernel`. -/
theorem isOscillatorKernel_weilCoboundaryKernel {L : Type*} (χ : Equiv.Perm L →* ℤˣ)
    (η : L → ℂ) (hη : ∀ j : L, Complex.normSq (η j) = 1) :
    IsOscillatorKernel (weilCoboundaryKernel χ η) := by
  have hconj : ∀ j : L, η j * star (η j) = 1 := fun j => by
    rw [RCLike.star_def, Complex.mul_conj, hη j, Complex.ofReal_one]
  refine ⟨fun i => ?_, fun g h i => ?_,
    fun g => (g⁻¹ : Equiv.Perm L).bijective, fun g i => ?_⟩
  · have hone : ((1 : Equiv.Perm L)⁻¹ : Equiv.Perm L) i = i := by simp
    refine ⟨hone, ?_⟩
    simp only [weilCoboundaryKernel, hone, map_one, Units.val_one, Int.cast_one, one_mul]
    exact hconj i
  · have hact : ((g * h)⁻¹ : Equiv.Perm L) i = (h⁻¹ : Equiv.Perm L) ((g⁻¹ : Equiv.Perm L) i) :=
      by rw [mul_inv_rev, Equiv.Perm.mul_apply]
    refine ⟨hact, ?_⟩
    have hmid : star (η ((g⁻¹ : Equiv.Perm L) i)) * η ((g⁻¹ : Equiv.Perm L) i) = 1 := by
      simpa [mul_comm] using hconj ((g⁻¹ : Equiv.Perm L) i)
    simp only [weilCoboundaryKernel, hact, map_mul, Units.val_mul, Int.cast_mul]
    linear_combination (((χ g : ℤ) : ℂ) * ((χ h : ℤ) : ℂ) * η i *
      star (η ((h⁻¹ : Equiv.Perm L) ((g⁻¹ : Equiv.Perm L) i)))) * hmid.symm
  · simp only [weilCoboundaryKernel, map_mul, RCLike.star_def, Complex.normSq_conj]
    rw [normSq_intUnit_complex (χ g), hη i, hη ((g⁻¹ : Equiv.Perm L) i)]
    norm_num
/-- Ground `OscillatorKernel` on `Equiv.Perm (Fin 2)` realizing the Pauli-`y` Weil operator. -/
def pauliOscKernel2 : OscillatorKernel (Equiv.Perm (Fin 2)) (Fin 2) :=
  weilCoboundaryKernel Equiv.Perm.sign ![1, Complex.I]
/-- Conjugate Pauli-`y` `OscillatorKernel` on `Equiv.Perm (Fin 2)`. -/
def conjPauliOscKernel2 : OscillatorKernel (Equiv.Perm (Fin 2)) (Fin 2) :=
  weilCoboundaryKernel Equiv.Perm.sign ![1, -Complex.I]
/-- Ground `OscillatorKernel` on `Equiv.Perm (Fin 3)` with phases from `![1, i, -1]`. -/
def permOscKernel3 : OscillatorKernel (Equiv.Perm (Fin 3)) (Fin 3) :=
  weilCoboundaryKernel (1 : Equiv.Perm (Fin 3) →* ℤˣ) ![1, Complex.I, -1]
/-- Ground proof that `pauliOscKernel2` satisfies `IsOscillatorKernel`. -/
theorem isOscillatorKernel_pauliOscKernel2 : IsOscillatorKernel pauliOscKernel2 :=
  isOscillatorKernel_weilCoboundaryKernel Equiv.Perm.sign ![1, Complex.I]
    (by simp [Fin.forall_fin_succ])
/-- Ground proof that `conjPauliOscKernel2` satisfies `IsOscillatorKernel`. -/
theorem isOscillatorKernel_conjPauliOscKernel2 : IsOscillatorKernel conjPauliOscKernel2 :=
  isOscillatorKernel_weilCoboundaryKernel Equiv.Perm.sign ![1, -Complex.I]
    (by simp [Fin.forall_fin_succ])
/-- Ground proof that `permOscKernel3` satisfies `IsOscillatorKernel`. -/
theorem isOscillatorKernel_permOscKernel3 : IsOscillatorKernel permOscKernel3 :=
  isOscillatorKernel_weilCoboundaryKernel _ ![1, Complex.I, -1] (by simp [Fin.forall_fin_succ])
/-- Ground `IsUnitaryRep` producer for `oscillatorOp pauliOscKernel2`. -/
theorem isUnitaryRep_pauliOscKernel2 : IsUnitaryRep (oscillatorOp pauliOscKernel2) :=
  (oscillator_isUnitaryRep isOscillatorKernel_pauliOscKernel2)
/-- Cartan shell `TemperedEnvelope` on `ℕ` with volume `1 + k` and spherical `(1 + k)⁻¹`. -/
noncomputable def cartanShellEnvelope : TemperedEnvelope ℕ :=
  ⟨fun k => 1 + (k : ℝ), fun k => (1 + (k : ℝ))⁻¹, fun k => (k : ℝ), 1⟩
/-- Finite `2`-shell `TemperedEnvelope` on `Fin 2` with distinct non-constant entries. -/
noncomputable def anisotropicShellEnvelope : TemperedEnvelope (Fin 2) :=
  ⟨![1, 2], ![1, (2 : ℝ)⁻¹], ![0, 1], 1⟩
/-- Ground verification that `cartanShellEnvelope` satisfies `IsTemperedEnvelope`. -/
theorem isTemperedEnvelope_cartanShellEnvelope : IsTemperedEnvelope cartanShellEnvelope := by
  refine ⟨fun k => le_of_lt (by positivity : (0 : ℝ) < 1 + (k : ℝ)),
    fun k => inv_nonneg.mpr (le_of_lt (by positivity : (0 : ℝ) < 1 + (k : ℝ))),
    fun k => Nat.cast_nonneg k, ?_⟩
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine ((summable_nat_add_iff 1).mpr hp).congr (fun k => ?_)
  have hk : (1 : ℝ) + (k : ℝ) ≠ 0 := by positivity
  simp only [cartanShellEnvelope, pow_one, Nat.cast_add, Nat.cast_one]
  field_simp [hk]
  ring
/-- Ground verification that `anisotropicShellEnvelope` satisfies `IsTemperedEnvelope`. -/
theorem isTemperedEnvelope_anisotropicShellEnvelope :
    IsTemperedEnvelope anisotropicShellEnvelope :=
  ⟨by simp [Fin.forall_fin_succ, anisotropicShellEnvelope],
   by simp [Fin.forall_fin_succ, anisotropicShellEnvelope],
   by simp [Fin.forall_fin_succ, anisotropicShellEnvelope],
   (hasSum_fintype _).summable⟩
/-- Ground `MatrixCoeffTriple` on Cartan shells `ℕ` with `decayOrder = 2`. -/
noncomputable def cartanCoeffTriple : MatrixCoeffTriple ℕ :=
  ⟨fun k => (1 + (k : ℂ))⁻¹, fun k => Complex.I * (1 + (k : ℂ))⁻¹,
   fun k => ((1 + (k : ℂ)) ^ 2)⁻¹, 0, 0, 2⟩
/-- Ground `MatrixCoeffTriple` on `Fin 2` with non-constant complex entries. -/
noncomputable def anisotropicCoeffTriple : MatrixCoeffTriple (Fin 2) :=
  ⟨![1, Complex.I], ![1, -Complex.I], ![1, (2 : ℂ)⁻¹], 1, 1, 3⟩
private theorem norm_one_add_natCast_complex (k : ℕ) : ‖(1 : ℂ) + (k : ℂ)‖ = 1 + (k : ℝ) := by
  have hcast : ((1 : ℂ) + (k : ℂ)) = ((1 + (k : ℝ) : ℝ) : ℂ) := by simp
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
/-- Ground proof that `cartanCoeffTriple` satisfies `IsTemperedCoeffTriple`. -/
theorem isTemperedCoeffTriple_cartanCoeffTriple :
    IsTemperedCoeffTriple cartanShellEnvelope cartanCoeffTriple 1 1 1 :=
  ⟨by norm_num, by norm_num, by norm_num, fun k =>
    ⟨by simp [cartanCoeffTriple, cartanShellEnvelope, norm_one_add_natCast_complex k],
     by simp [cartanCoeffTriple, cartanShellEnvelope, norm_one_add_natCast_complex k],
     by simp [cartanCoeffTriple, cartanShellEnvelope, norm_one_add_natCast_complex k]⟩⟩
/-- Ground `Summable` and exact finite evaluation theorem for `fourierJacobiSeries`. -/
theorem summable_and_eval_fourierJacobiSeries_ground : Summable (fourierJacobiIntegrand
    cartanShellEnvelope cartanCoeffTriple) ∧ fourierJacobiSeries anisotropicShellEnvelope
    anisotropicCoeffTriple = 2 := by
  refine ⟨summable_fourierJacobiIntegrand isTemperedEnvelope_cartanShellEnvelope
    isTemperedCoeffTriple_cartanCoeffTriple (by decide), ?_⟩
  rw [fourierJacobiSeries, tsum_fintype, Fin.sum_univ_two]
  simp only [fourierJacobiIntegrand, anisotropicShellEnvelope, anisotropicCoeffTriple,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring_nf
  norm_num [Complex.I_sq]
/-- Subcritical `MatrixCoeffTriple` on `ℕ` with `deg₁ = 0`, `deg₂ = 1`, `decayOrder = 1`. -/
noncomputable def subcriticalCoeffTriple : MatrixCoeffTriple ℕ :=
  ⟨fun k => (1 + (k : ℂ))⁻¹, fun k => 1 + (1 + (k : ℂ))⁻¹, fun k => (1 + (k : ℂ))⁻¹, 0, 1, 1⟩
/-- Sharpness Counterexample 2: at `decayOrder = 1 < deg₁ + deg₂ + baseExp = 2`,
`subcriticalCoeffTriple` satisfies `IsTemperedCoeffTriple` yet diverges in `L¹`. -/
theorem subcriticalCoeffTriple_tempered_and_not_summable : IsTemperedCoeffTriple
    cartanShellEnvelope subcriticalCoeffTriple 1 2 1 ∧ ¬ Summable (fun k : ℕ =>
    ‖fourierJacobiIntegrand cartanShellEnvelope subcriticalCoeffTriple k‖) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, fun k => ?_⟩, fun hsum => ?_⟩
  · have hk_ne : (1 : ℝ) + (k : ℝ) ≠ 0 := by positivity
    refine ⟨by simp [subcriticalCoeffTriple, cartanShellEnvelope, norm_one_add_natCast_complex k],
      ?_, by simp [subcriticalCoeffTriple, cartanShellEnvelope, norm_one_add_natCast_complex k]⟩
    have htri : ‖(1 : ℂ) + ((1 : ℂ) + (k : ℂ))⁻¹‖ ≤ 1 + (1 + (k : ℝ))⁻¹ := by
      simpa [norm_one_add_natCast_complex k] using norm_add_le (1 : ℂ) (((1 : ℂ) + (k : ℂ))⁻¹)
    have hinv_le : (1 + (k : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hrhs : 2 * cartanShellEnvelope.spherical k * (1 + cartanShellEnvelope.height k) ^ 1 =
      2 := by
      simp only [cartanShellEnvelope, pow_one]
      field_simp [hk_ne]
    dsimp [subcriticalCoeffTriple]
    linarith
  · have hlow : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ))⁻¹ ≤ ‖fourierJacobiIntegrand cartanShellEnvelope
      subcriticalCoeffTriple k‖ := fun k => by
      have hk_ne : (1 : ℝ) + (k : ℝ) ≠ 0 := by positivity
      have hc₂ : ‖(1 : ℂ) + ((1 : ℂ) + (k : ℂ))⁻¹‖ = 1 + (1 + (k : ℝ))⁻¹ := by
        have hcast : (1 : ℂ) + ((1 : ℂ) + (k : ℂ))⁻¹ = ((1 + (1 + (k : ℝ))⁻¹ : ℝ) : ℂ) := by
          push_cast
          rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [fourierJacobiIntegrand, cartanShellEnvelope, subcriticalCoeffTriple, norm_mul,
        norm_inv, norm_one_add_natCast_complex k, hc₂, Nat.cast_add, Nat.cast_one]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsimp : (1 + (k : ℝ)) * (1 + (k : ℝ))⁻¹ * (1 + (1 + (k : ℝ))⁻¹) * (1 + (k : ℝ))⁻¹ =
        (1 + (k : ℝ))⁻¹ + ((1 + (k : ℝ))⁻¹) ^ 2 := by field_simp [hk_ne]
      have hsq_nn : 0 ≤ ((1 + (k : ℝ))⁻¹) ^ 2 := sq_nonneg _
      have hcast_eq : (((k : ℝ) + 1))⁻¹ = (1 + (k : ℝ))⁻¹ := by ring
      linarith
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp
      (Summable.of_nonneg_of_le (fun _ => by positivity) hlow hsum))
/-- Distinguished ground `UnitaryTriple` on `Equiv.Perm (Fin 2)` from Pauli-`y` operators. -/
def distinguishedTriple2 : UnitaryTriple (Equiv.Perm (Fin 2)) (Fin 2) (Fin 2) (Fin 2) :=
  ⟨oscillatorOp (weilCoboundaryKernel (1 : Equiv.Perm (Fin 2) →* ℤˣ) ![1, -1]),
   oscillatorOp pauliOscKernel2, oscillatorOp conjPauliOscKernel2⟩
/-- Ground `UnitaryTriple` on `Equiv.Perm (Fin 3)` acting on `Fin 3 → ℂ`. -/
def permTriple3 : UnitaryTriple (Equiv.Perm (Fin 3)) (Fin 3) (Fin 3) (Fin 3) :=
  ⟨oscillatorOp permOscKernel3, oscillatorOp permOscKernel3, oscillatorOp permOscKernel3⟩
/-- Central-character obstructed `UnitaryTriple` on `Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)`. -/
def obstructedTriple2 : UnitaryTriple (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) (Fin 2) (Fin 2)
    (Fin 2) :=
  ⟨fun p => ((Equiv.Perm.sign p.2 : ℤ) : ℂ) • oscillatorOp pauliOscKernel2 p.1,
   fun p => oscillatorOp pauliOscKernel2 p.1, fun p => oscillatorOp conjPauliOscKernel2 p.1⟩
/-- Ground verification that `distinguishedTriple2` satisfies `IsUnitaryTriple`. -/
theorem isUnitaryTriple_distinguishedTriple2 : IsUnitaryTriple distinguishedTriple2 :=
  ⟨oscillator_isUnitaryRep (isOscillatorKernel_weilCoboundaryKernel _ ![1, -1]
      (by simp [Fin.forall_fin_succ])),
   (oscillator_isUnitaryRep isOscillatorKernel_pauliOscKernel2),
   (oscillator_isUnitaryRep isOscillatorKernel_conjPauliOscKernel2)⟩
/-- Ground verification that `permTriple3` satisfies `IsUnitaryTriple`. -/
theorem isUnitaryTriple_permTriple3 : IsUnitaryTriple permTriple3 :=
  ⟨(oscillator_isUnitaryRep isOscillatorKernel_permOscKernel3),
   (oscillator_isUnitaryRep isOscillatorKernel_permOscKernel3),
   (oscillator_isUnitaryRep isOscillatorKernel_permOscKernel3)⟩
/-- Ground verification that `obstructedTriple2` satisfies `IsUnitaryTriple`. -/
theorem isUnitaryTriple_obstructedTriple2 : IsUnitaryTriple obstructedTriple2 := by
  have hp := (oscillator_isUnitaryRep isOscillatorKernel_pauliOscKernel2)
  have hcp := (oscillator_isUnitaryRep isOscillatorKernel_conjPauliOscKernel2)
  refine ⟨⟨by simp [obstructedTriple2, hp.1], fun g h => ?_, fun g u v => ?_⟩,
    ⟨hp.1, fun g h => hp.2.1 g.1 h.1, fun g u v => hp.2.2 g.1 u v⟩,
    ⟨hcp.1, fun g h => hcp.2.1 g.1 h.1, fun g u v => hcp.2.2 g.1 u v⟩⟩
  · ext u i
    simp [obstructedTriple2, hp.2.1 g.1 h.1, mul_assoc]
  · have hss : ((Equiv.Perm.sign g.2 : ℤ) : ℂ) * star ((Equiv.Perm.sign g.2 : ℤ) : ℂ) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, normSq_intUnit_complex, Complex.ofReal_one]
    calc
      vecInner (obstructedTriple2.rep₁ g u) (obstructedTriple2.rep₁ g v)
          = (((Equiv.Perm.sign g.2 : ℤ) : ℂ) * star ((Equiv.Perm.sign g.2 : ℤ) : ℂ)) *
            vecInner (oscillatorOp pauliOscKernel2 g.1 u)
              (oscillatorOp pauliOscKernel2 g.1 v) := by
        simp only [obstructedTriple2, LinearMap.smul_apply, vecInner, Pi.smul_apply,
          smul_eq_mul, star_mul', Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = vecInner u v := by rw [hss, one_mul, hp.2.2 g.1 u v]
/-- Closed nonzero invariant trilinear functional on `distinguishedTriple2`. -/
noncomputable def distinguishedTrilinear2 : (Fin 2 → ℂ) → (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ :=
  associatedTrilinear distinguishedTriple2 ![1, 0] ![1, 0] ![1, 0]
/-- Ground `IsInvariantTrilinear` producer for `distinguishedTrilinear2`. -/
theorem isInvariantTrilinear_distinguishedTrilinear2 : IsInvariantTrilinear distinguishedTriple2
    distinguishedTrilinear2 :=
  isInvariantTrilinear_associatedTrilinear isUnitaryTriple_distinguishedTriple2
    ![1, 0] ![1, 0] ![1, 0]
/-- Ground evaluation of `fourierJacobiHaar`, `associatedTrilinear`, `averagingTensor`,
and `skewPairing` on closed witnesses. -/
theorem distinguishedTriple2_haar_eq_half : fourierJacobiHaar distinguishedTriple2 ![1, 0] ![1,
    0] ![1, 0] ![1, 0] ![1, 0] ![1, 0] = (1 : ℂ) / 2 ∧ associatedTrilinear distinguishedTriple2
    ![1, 0] ![1, 0] ![1, 0] ![1, 0] ![1, 0] ![1, 0] = distinguishedTrilinear2 ![1, 0] ![1, 0]
    ![1, 0] ∧ averagingTensor distinguishedTriple2 ![1, 0] ![1, 0] ![1, 0] (0, 0, 0) = (1 : ℂ) /
    2 ∧ skewPairing splitSkewForm2 ![1, 0] ![0, 1] = 1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  have hs1 : Equiv.symm (1 : Equiv.Perm (Fin 2)) = 1 := rfl
  have heval : fourierJacobiHaar distinguishedTriple2 ![1, 0] ![1, 0] ![1, 0] ![1, 0] ![1, 0]
    ![1, 0] = (1 : ℂ) / 2 := by
    rw [fourierJacobiHaar, hcard, huniv, Finset.sum_pair hne]
    simp [distinguishedTriple2, matrixCoeff, vecInner, Fin.sum_univ_two,
      oscillatorOp_apply, pauliOscKernel2, conjPauliOscKernel2, weilCoboundaryKernel, hs1]
  have havg : averagingTensor distinguishedTriple2 ![1, 0] ![1, 0] ![1, 0] (0, 0, 0) = (1 : ℂ) /
    2 := by
    rw [averagingTensor, hcard, huniv, Finset.sum_pair hne]
    simp [distinguishedTriple2, oscillatorOp_apply, pauliOscKernel2, conjPauliOscKernel2,
      weilCoboundaryKernel, hs1]
  exact ⟨heval, rfl, havg,
    by simp [skewPairing, splitSkewForm2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]⟩
/-- Ground evaluations of `heisenbergCocycle`, `vecInner`, `vecNormSq`, and `matrixCoeff`. -/
theorem ground_cocycle_and_inner_eval : heisenbergCocycle splitSkewForm2 ![1, 0] ![0, 1] = 1 ∧
    vecInner (![1, Complex.I] : Fin 2 → ℂ) ![1, Complex.I] = 2 ∧ vecNormSq (![1, Complex.I] :
    Fin 2 → ℂ) = 2 ∧ matrixCoeff permTriple3.osc 1 ![1, 0, 0] ![1, 0, 0] = 1 := by
  have hs1 : Equiv.symm (1 : Equiv.Perm (Fin 3)) = 1 := rfl
  exact ⟨by simp [heisenbergCocycle, skewPairing, splitSkewForm2, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two],
    by norm_num [vecInner, Fin.sum_univ_two],
    by norm_num [vecNormSq, Fin.sum_univ_two],
    by simp [permTriple3, permOscKernel3, weilCoboundaryKernel, matrixCoeff, vecInner,
      Fin.sum_univ_three, hs1]⟩
/-- Ground `ActsByScalar` producer on `obstructedTriple2` at `(1, swap 0 1)`. -/
theorem actsByScalar_obstructedTriple2_first : ActsByScalar obstructedTriple2.rep₁ (1,
    Equiv.swap (0 : Fin 2) 1) (-1 : ℂ) := fun u => by
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  ext i
  simp [obstructedTriple2, hsign, (oscillator_isUnitaryRep isOscillatorKernel_pauliOscKernel2).1]
/-- Sharpness Counterexample 3: central character mismatch forces `fourierJacobiHaar = 0` and
trivial invariant trilinear space on `obstructedTriple2`. -/
theorem obstructedTriple2_haar_and_hom_eq_zero : (∀ u₁ u₁' u₂ u₂' φ φ' : Fin 2 → ℂ,
    fourierJacobiHaar obstructedTriple2 u₁ u₁' u₂ u₂' φ φ' = 0) ∧ ∀ ℓ : (Fin 2 → ℂ) → (Fin 2 →
    ℂ) → (Fin 2 → ℂ) → ℂ, IsInvariantTrilinear obstructedTriple2 ℓ → ∀ u₁ u₂ φ : Fin 2 → ℂ, ℓ u₁
    u₂ φ = 0 := by
  have hz₂ : ActsByScalar obstructedTriple2.rep₂ (1, Equiv.swap (0 : Fin 2) 1) (1 : ℂ) :=
    fun u => funext (fun i =>
      by simp [obstructedTriple2, (oscillator_isUnitaryRep isOscillatorKernel_pauliOscKernel2).1])
  have hz₃ : ActsByScalar obstructedTriple2.osc (1, Equiv.swap (0 : Fin 2) 1) (1 : ℂ) :=
    fun φ => funext (fun i =>
      by simp [obstructedTriple2, (oscillator_isUnitaryRep
        isOscillatorKernel_conjPauliOscKernel2).1])
  have hall : ∀ u₁ u₁' u₂ u₂' φ φ' : Fin 2 → ℂ, fourierJacobiHaar obstructedTriple2 u₁ u₁' u₂
    u₂' φ φ' = 0 := fun u₁ u₁' u₂ u₂' φ φ' =>
    fourierJacobiHaar_eq_zero_of_central_mismatch isUnitaryTriple_obstructedTriple2
      actsByScalar_obstructedTriple2_first hz₂ hz₃ (by norm_num) u₁ u₁' u₂ u₂' φ φ'
  refine ⟨hall, fun ℓ hℓ u₁ u₂ φ => ?_⟩
  by_contra hne
  rcases (fourierJacobiHaar_exists_ne_zero_iff isUnitaryTriple_obstructedTriple2).mpr
      ⟨ℓ, hℓ, u₁, u₂, φ, hne⟩ with ⟨x₁, x₁', x₂, x₂', x₃, x₃', hbad⟩
  exact hbad (hall x₁ x₁' x₂ x₂' x₃ x₃')

end NumberTheory.Automorphic.JacobiMatrixInt
