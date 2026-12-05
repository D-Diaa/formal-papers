module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Unitary Matrix Groups, Transvection Lifting, and Abstract Double-Coset Genus Partitions

Algebraic theory of unitary and special unitary matrix groups of involution-Hermitian forms over
commutative rings, ring-level transvection lifting, and abstract double-coset bijections modeled
on Shimura's genus-to-ray-class partition:

1. Involution-Hermitian Gram matrices, `unitaryUnitSubgroup`, `specialUnitaryUnitSubgroup`, the
   determinant-norm law `normElem σ g.det = 1`, and diagonal semidirect decompositions.
2. Hyperbolic swap Gram matrices, unitary transvections, the split-ring isomorphism
   `GL_n(R) ≃ U_n(1, R × R)`, and ring-level lifting of transvections along surjective ring
   homomorphisms and coprime ideals.
3. Abstract group-theoretic double-coset spaces `Γ \ G_A / K` and bijections to ray-class
   quotients `A_norm1 ⧸ (detHom(Γ) ⊔ detHom(K))` under a conjugate-stabilizer factorization
   hypothesis, together with spinor-type quotients and uniform fiber divisibility.
4. Concrete realizations over `ℤ[i]`, `ℤ[√-3]`, `ℚ[√-3]`, `ℚ[i]`, and `ZMod 3`, including a
   definite `SU_2(I_2, ℤ[i])` mod-3 lifting obstruction.
-/

@[expose] public section

namespace QuadraticForms.StrongApproximationGenus

open Matrix BigOperators nonZeroDivisors
open scoped QuadraticAlgebra

/-! ### 1. Involution-Hermitian Gram matrices, unitary groups, and Shimura's norm-one law -/

/-- The involution norm `x * σ x` associated with a ring endomorphism `σ : E →+* E`. -/
def normElem {E : Type*} [CommSemiring E] (σ : E →+* E) (x : E) : E := x * σ x

/-- Definitional unfolding of `normElem`. -/
theorem normElem_def {E : Type*} [CommSemiring E] (σ : E →+* E) (x : E) :
    normElem σ x = x * σ x := rfl

/-- The involution norm of `1` is `1`. -/
@[scoped simp]
theorem normElem_one {E : Type*} [CommSemiring E] (σ : E →+* E) : normElem σ 1 = 1 := by
  simp [normElem]

/-- Multiplicativity of `normElem` over a commutative semiring. -/
theorem normElem_mul {E : Type*} [CommSemiring E] (σ : E →+* E) (x y : E) :
    normElem σ (x * y) = normElem σ x * normElem σ y := by
  simp only [normElem, map_mul]
  ac_rfl

/-- When `σ` is involutive, `normElem σ x` is fixed by `σ` and equals `normElem σ (σ x)`. -/
theorem normElem_sigma {E : Type*} [CommSemiring E] {σ : E →+* E}
    (hσ : Function.Involutive σ) (x : E) :
    σ (normElem σ x) = normElem σ x ∧ normElem σ (σ x) = normElem σ x :=
  ⟨by simp only [normElem, map_mul, hσ x, mul_comm], by simp only [normElem, hσ x, mul_comm]⟩

/-- Degree `2 * [F : ℚ]` and involutivity of `starRingEnd` on `QuadraticAlgebra F d 0`. -/
theorem finrank_quadraticAlgebra_of_numberField (F : Type*) [Field F] [NumberField F] (d : F) :
    Module.finrank ℚ (QuadraticAlgebra F d 0) = 2 * Module.finrank ℚ F ∧
      Function.Involutive (starRingEnd (QuadraticAlgebra F d 0)) := by
  refine ⟨?_, star_involutive⟩
  have hmul := Module.finrank_mul_finrank ℚ F (QuadraticAlgebra F d 0)
  rw [QuadraticAlgebra.finrank_eq_two d 0, mul_comm] at hmul
  exact hmul.symm

/-- Multiplicative norm homomorphism `Eˣ →* Eˣ` sending `u` to `u * σ(u)`. -/
def normUnitHom {E : Type*} [CommRing E] (σ : E →+* E) : Eˣ →* Eˣ where
  toFun u := u * Units.map σ.toMonoidHom u
  map_one' := by simp
  map_mul' _ _ := by
    simp only [map_mul]
    ac_rfl

/-- Subgroup of norm-one units `{u ∈ Eˣ | normElem σ u = 1}`. -/
def normOneSubgroup {E : Type*} [CommRing E] (σ : E →+* E) : Subgroup Eˣ := (normUnitHom σ).ker

/-- Membership in `normOneSubgroup σ` is equivalent to `normElem σ u = 1`. -/
theorem mem_normOneSubgroup_iff {E : Type*} [CommRing E] (σ : E →+* E) (u : Eˣ) :
    u ∈ normOneSubgroup σ ↔ normElem σ (u : E) = 1 := by
  rw [normOneSubgroup, MonoidHom.mem_ker, Units.ext_iff]
  rfl

/-- The `σ`-conjugate transpose `Mᵀ.map σ` of a matrix `M`. -/
def conjTransposeMap {m n E : Type*} [CommSemiring E] (σ : E →+* E) (M : Matrix m n E) :
    Matrix n m E := M.transpose.map σ

/-- Definitional unfolding of `conjTransposeMap`. -/
theorem conjTransposeMap_def {m n E : Type*} [CommSemiring E] (σ : E →+* E) (M : Matrix m n E) :
    conjTransposeMap σ M = M.transpose.map σ := rfl

/-- Entrywise evaluation of `conjTransposeMap`. -/
@[scoped simp]
theorem conjTransposeMap_apply {m n E : Type*} [CommSemiring E] (σ : E →+* E)
    (M : Matrix m n E) (i : n) (j : m) : conjTransposeMap σ M i j = σ (M j i) := rfl

/-- The `σ`-conjugate transpose of the zero matrix is zero. -/
@[scoped simp]
theorem conjTransposeMap_zero {m n E : Type*} [CommSemiring E] (σ : E →+* E) :
    conjTransposeMap σ (0 : Matrix m n E) = 0 :=
  Matrix.ext fun _ _ => map_zero σ

/-- The `σ`-conjugate transpose of the identity matrix is the identity matrix. -/
@[scoped simp]
theorem conjTransposeMap_one {n E : Type*} [DecidableEq n] [CommSemiring E] (σ : E →+* E) :
    conjTransposeMap σ (1 : Matrix n n E) = 1 :=
  Matrix.ext fun i j => by
    rcases eq_or_ne j i with rfl | hij
    · simp
    · rw [conjTransposeMap_apply, Matrix.one_apply_ne hij, map_zero, Matrix.one_apply_ne hij.symm]

/-- Anti-multiplicativity `(A * B)^† = B^† * A^†` of `conjTransposeMap`. -/
theorem conjTransposeMap_mul {l m n E : Type*} [Fintype m] [CommSemiring E] (σ : E →+* E)
    (A : Matrix l m E) (B : Matrix m n E) :
    conjTransposeMap σ (A * B) = conjTransposeMap σ B * conjTransposeMap σ A :=
  Matrix.ext fun i k => by
    rw [conjTransposeMap_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_mul, conjTransposeMap_apply, conjTransposeMap_apply, mul_comm]

/-- Involutivity of `conjTransposeMap` when `σ` is involutive. -/
theorem conjTransposeMap_conjTransposeMap {m n E : Type*} [CommSemiring E] {σ : E →+* E}
    (hσ : Function.Involutive σ) (M : Matrix m n E) :
    conjTransposeMap σ (conjTransposeMap σ M) = M :=
  Matrix.ext fun i j => hσ (M i j)

/-- Determinant of the `σ`-conjugate transpose equals `σ M.det`. -/
theorem det_conjTransposeMap {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E]
    (σ : E →+* E) (M : Matrix n n E) : (conjTransposeMap σ M).det = σ M.det := by
  change (σ.mapMatrix M.transpose).det = σ M.det
  rw [← RingHom.map_det, Matrix.det_transpose]

/-- A square matrix `H` is `σ`-Hermitian if `conjTransposeMap σ H = H`. -/
def IsHermitianGram {n E : Type*} [CommSemiring E] (σ : E →+* E) (H : Matrix n n E) : Prop :=
  conjTransposeMap σ H = H

/-- Definitional unfolding of `IsHermitianGram`. -/
theorem isHermitianGram_def {n E : Type*} [CommSemiring E] (σ : E →+* E) (H : Matrix n n E) :
    IsHermitianGram σ H ↔ conjTransposeMap σ H = H := Iff.rfl

/-- Congruence `P^† * H * P` preserves `IsHermitianGram` when `σ` is involutive. -/
theorem isHermitianGram_congr {n E : Type*} [Fintype n] [CommSemiring E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {H : Matrix n n E} (hH : IsHermitianGram σ H)
    (P : Matrix n n E) : IsHermitianGram σ (conjTransposeMap σ P * H * P) := by
  rw [isHermitianGram_def] at hH ⊢
  rw [conjTransposeMap_mul, conjTransposeMap_mul, conjTransposeMap_conjTransposeMap hσ, hH,
    Matrix.mul_assoc]

/-- A diagonal matrix is `σ`-Hermitian iff each diagonal entry is fixed by `σ`. -/
theorem isHermitianGram_diagonal_iff {n E : Type*} [DecidableEq n] [CommSemiring E]
    (σ : E →+* E) (d : n → E) :
    IsHermitianGram σ (Matrix.diagonal d) ↔ ∀ i, σ (d i) = d i := by
  refine ⟨fun h i => by simpa [conjTransposeMap_apply] using congr_fun (congr_fun h i) i,
    fun hd => Matrix.ext fun i j => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · simpa [conjTransposeMap_apply] using hd i
  · rw [conjTransposeMap_apply, Matrix.diagonal_apply_ne _ hij.symm, map_zero,
      Matrix.diagonal_apply_ne _ hij]

/-- The `σ`-sesquilinear pairing `∑ i, ∑ j, σ (v i) * H i j * w j` of a Gram matrix `H`. -/
def hermitianPairing {n E : Type*} [Fintype n] [CommSemiring E] (σ : E →+* E)
    (H : Matrix n n E) (v w : n → E) : E := ∑ i, ∑ j, σ (v i) * H i j * w j

/-- Sesquilinearity (`σ`-semilinear on the left, linear on the right) of `hermitianPairing`. -/
theorem hermitianPairing_sesquilinear {n E : Type*} [Fintype n] [CommSemiring E] (σ : E →+* E)
    (H : Matrix n n E) (a b : E) (v w₁ w₂ : n → E) :
    hermitianPairing σ H (a • v) (b • w₁ + w₂) =
      σ a * (b * hermitianPairing σ H v w₁ + hermitianPairing σ H v w₂) := by
  simp only [hermitianPairing, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl)
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl)

/-- Conjugate symmetry `σ ⟨v, w⟩_H = ⟨w, v⟩_H` of `hermitianPairing` for Hermitian `H`. -/
theorem hermitianPairing_conj_symm {n E : Type*} [Fintype n] [CommSemiring E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {H : Matrix n n E} (hH : IsHermitianGram σ H) (v w : n → E) :
    σ (hermitianPairing σ H v w) = hermitianPairing σ H w v := by
  simp only [hermitianPairing, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : σ (H i j) = H j i := congr_fun (congr_fun hH j) i
  rw [hij, hσ (v i)]
  ac_rfl

/-- A square matrix `g` is unitary with respect to `(σ, H)` if `g^† * H * g = H`. -/
def IsUnitaryMatrix {n E : Type*} [Fintype n] [CommSemiring E] (σ : E →+* E)
    (H g : Matrix n n E) : Prop := conjTransposeMap σ g * H * g = H

/-- Definitional unfolding of `IsUnitaryMatrix`. -/
theorem isUnitaryMatrix_def {n E : Type*} [Fintype n] [CommSemiring E] (σ : E →+* E)
    (H g : Matrix n n E) : IsUnitaryMatrix σ H g ↔ conjTransposeMap σ g * H * g = H := Iff.rfl

/-- A square matrix `g` is special unitary with respect to `(σ, H)` if unitary with `det g = 1`. -/
def IsSpecialUnitaryMatrix {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E]
    (σ : E →+* E) (H g : Matrix n n E) : Prop := IsUnitaryMatrix σ H g ∧ g.det = 1

/-- Definitional unfolding of `IsSpecialUnitaryMatrix`. -/
theorem isSpecialUnitaryMatrix_def {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E]
    (σ : E →+* E) (H g : Matrix n n E) :
    IsSpecialUnitaryMatrix σ H g ↔ IsUnitaryMatrix σ H g ∧ g.det = 1 := Iff.rfl

/-- Action of `g` on `hermitianPairing` pulls back the Gram matrix to `g^† * H * g`. -/
theorem hermitianPairing_mulVec {n E : Type*} [Fintype n] [CommSemiring E] (σ : E →+* E)
    (H g : Matrix n n E) (v w : n → E) :
    hermitianPairing σ H (g.mulVec v) (g.mulVec w) =
      hermitianPairing σ (conjTransposeMap σ g * H * g) v w := by
  have hdot : ∀ (M : Matrix n n E) (x y : n → E),
      hermitianPairing σ M x y = dotProduct (fun i => σ (x i)) (M.mulVec y) := fun _ _ _ => by
    simp only [hermitianPairing, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hdot, hdot]
  have hbar : (fun a => σ (g.mulVec v a)) = (conjTransposeMap σ g).vecMul (fun i => σ (v i)) :=
    funext fun a => by
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, map_mul, conjTransposeMap_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hbar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- `g` is `(σ, H)`-unitary iff its action preserves `hermitianPairing σ H` on all vectors. -/
theorem isUnitaryMatrix_iff_forall_hermitianPairing {n E : Type*} [Fintype n]
    [CommSemiring E] (σ : E →+* E) (H g : Matrix n n E) :
    IsUnitaryMatrix σ H g ↔
      ∀ v w : n → E, hermitianPairing σ H (g.mulVec v) (g.mulVec w) = hermitianPairing σ H v w := by
  classical
  refine ⟨fun hg v w => by rw [hermitianPairing_mulVec, hg], fun h => Matrix.ext fun i j => ?_⟩
  have hbasis : ∀ (M : Matrix n n E) (a b : n),
      hermitianPairing σ M (Pi.single a 1) (Pi.single b 1) = M a b := fun M a b => by
    rw [hermitianPairing, Finset.sum_eq_single a
      (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne hx])
      (fun habs => absurd (Finset.mem_univ a) habs),
      Finset.sum_eq_single b (fun y _ hy => by simp [Pi.single_eq_of_ne hy])
      (fun habs => absurd (Finset.mem_univ b) habs)]
    simp
  rw [← hbasis (conjTransposeMap σ g * H * g) i j, ← hermitianPairing_mulVec,
    h (Pi.single i 1) (Pi.single j 1), hbasis H i j]

/-- Product closure for `IsUnitaryMatrix`. -/
theorem isUnitaryMatrix_mul {n E : Type*} [Fintype n] [CommSemiring E] {σ : E →+* E}
    {H g₁ g₂ : Matrix n n E} (hg₁ : IsUnitaryMatrix σ H g₁) (hg₂ : IsUnitaryMatrix σ H g₂) :
    IsUnitaryMatrix σ H (g₁ * g₂) := by
  rw [IsUnitaryMatrix, conjTransposeMap_mul]
  calc
    (conjTransposeMap σ g₂ * conjTransposeMap σ g₁) * H * (g₁ * g₂)
      = conjTransposeMap σ g₂ * (conjTransposeMap σ g₁ * H * g₁) * g₂ := by
          simp only [Matrix.mul_assoc]
    _ = H := by rw [hg₁, hg₂]

/-- Inverse stability for invertible unitary matrices over an arbitrary commutative ring. -/
theorem isUnitaryMatrix_units_inv {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E]
    {σ : E →+* E} {H : Matrix n n E} (u : (Matrix n n E)ˣ)
    (hu : IsUnitaryMatrix σ H (u : Matrix n n E)) :
    IsUnitaryMatrix σ H (↑u⁻¹ : Matrix n n E) := by
  rw [IsUnitaryMatrix] at hu ⊢
  have hleft : conjTransposeMap σ (↑u⁻¹ : Matrix n n E) *
      conjTransposeMap σ (u : Matrix n n E) = 1 := by
    rw [← conjTransposeMap_mul, Units.mul_inv, conjTransposeMap_one]
  calc
    conjTransposeMap σ (↑u⁻¹ : Matrix n n E) * H * (↑u⁻¹ : Matrix n n E)
      = (conjTransposeMap σ (↑u⁻¹ : Matrix n n E) * conjTransposeMap σ (u : Matrix n n E)) *
          H * ((u : Matrix n n E) * (↑u⁻¹ : Matrix n n E)) := by
          conv_lhs => rw [← hu]
          simp only [Matrix.mul_assoc]
    _ = H := by rw [hleft, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

/-- The unitary subgroup `U(H) ≤ GL_n(E)` of invertible matrices preserving `H`. -/
def unitaryUnitSubgroup {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin n) (Fin n) E) : Subgroup (Matrix (Fin n) (Fin n) E)ˣ :=
  ⟨⟨⟨{u | IsUnitaryMatrix σ H (u : Matrix (Fin n) (Fin n) E)},
      fun {u v} hu hv => isUnitaryMatrix_mul (σ := σ) hu hv⟩,
    by simp [IsUnitaryMatrix]⟩,
    fun {u} hu => isUnitaryMatrix_units_inv (σ := σ) u hu⟩

/-- Membership characterization for `unitaryUnitSubgroup`. -/
theorem mem_unitaryUnitSubgroup_iff {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin n) (Fin n) E) (u : (Matrix (Fin n) (Fin n) E)ˣ) :
    u ∈ unitaryUnitSubgroup σ H ↔ IsUnitaryMatrix σ H (u : Matrix (Fin n) (Fin n) E) := Iff.rfl

/-- The special unitary subgroup `SU(H) ≤ GL_n(E)` of invertible unitary matrices of `det = 1`. -/
def specialUnitaryUnitSubgroup {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin n) (Fin n) E) : Subgroup (Matrix (Fin n) (Fin n) E)ˣ :=
  ⟨⟨⟨{u | IsSpecialUnitaryMatrix σ H (u : Matrix (Fin n) (Fin n) E)},
      fun {u v} hu hv =>
        ⟨isUnitaryMatrix_mul (σ := σ) hu.1 hv.1,
         by rw [Units.val_mul, Matrix.det_mul, hu.2, hv.2, mul_one]⟩⟩,
    ⟨by simp [IsUnitaryMatrix], Matrix.det_one⟩⟩,
    fun {u} hu => by
      refine ⟨isUnitaryMatrix_units_inv (σ := σ) u hu.1, ?_⟩
      have hm : (↑u⁻¹ : Matrix (Fin n) (Fin n) E).det *
          (u : Matrix (Fin n) (Fin n) E).det = 1 := by
        rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
      rw [hu.2, mul_one] at hm
      exact hm⟩

/-- Membership characterization for `specialUnitaryUnitSubgroup`. -/
theorem mem_specialUnitaryUnitSubgroup_iff {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin n) (Fin n) E) (u : (Matrix (Fin n) (Fin n) E)ˣ) :
    u ∈ specialUnitaryUnitSubgroup σ H ↔
      IsSpecialUnitaryMatrix σ H (u : Matrix (Fin n) (Fin n) E) := Iff.rfl

/-- Conjugation stability of `SU(H)` under elements of `U(H)`. -/
theorem conj_mem_specialUnitaryUnitSubgroup {n : ℕ} {E : Type*} [CommRing E] {σ : E →+* E}
    {H : Matrix (Fin n) (Fin n) E} {u s : (Matrix (Fin n) (Fin n) E)ˣ}
    (hu : u ∈ unitaryUnitSubgroup σ H) (hs : s ∈ specialUnitaryUnitSubgroup σ H) :
    u * s * u⁻¹ ∈ specialUnitaryUnitSubgroup σ H := by
  refine ⟨(unitaryUnitSubgroup σ H).mul_mem ((unitaryUnitSubgroup σ H).mul_mem hu hs.1)
    ((unitaryUnitSubgroup σ H).inv_mem hu), ?_⟩
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hs.2, mul_one,
    mul_comm (u : Matrix (Fin n) (Fin n) E).det, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one]

/-- **Shimura's Determinant Norm Theorem** (Shimura 1964, §5.2): when `H.det ∈ E⁰`, every `(σ, H)`-
unitary matrix `g` satisfies `normElem σ g.det = 1` and `IsUnit g`. -/
theorem normElem_det_eq_one_of_isUnitaryMatrix {n E : Type*} [Fintype n] [DecidableEq n]
    [CommRing E] {σ : E →+* E} {H g : Matrix n n E}
    (hHdet : H.det ∈ E⁰) (hg : IsUnitaryMatrix σ H g) :
    normElem σ g.det = 1 ∧ IsUnit g := by
  have hdet : (conjTransposeMap σ g * H * g).det = H.det := congr_arg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, det_conjTransposeMap] at hdet
  have hzero : (normElem σ g.det - 1) * H.det = 0 := by
    calc
      (normElem σ g.det - 1) * H.det = σ g.det * H.det * g.det - H.det := by
        simp only [normElem]
        ring
      _ = 0 := sub_eq_zero.mpr hdet
  have hnorm : normElem σ g.det = 1 :=
    sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hHdet).2 (normElem σ g.det - 1) hzero)
  refine ⟨hnorm, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  exact ⟨⟨g.det, σ g.det, hnorm, (mul_comm (σ g.det) g.det).trans hnorm⟩, rfl⟩

/-- Over an integral domain `E`, `H.det ≠ 0` and `IsUnitaryMatrix σ H g` imply `normElem = 1`. -/
theorem normElem_det_eq_one_of_det_ne_zero {n E : Type*} [Fintype n] [DecidableEq n]
    [CommRing E] [IsDomain E] {σ : E →+* E} {H g : Matrix n n E}
    (hHdet : H.det ≠ 0) (hg : IsUnitaryMatrix σ H g) : normElem σ g.det = 1 :=
  (normElem_det_eq_one_of_isUnitaryMatrix (mem_nonZeroDivisors_of_ne_zero hHdet) hg).1

/-- The canonical determinant homomorphism `U(H) →* normOneSubgroup σ` when `H.det ∈ E⁰`. -/
def unitaryDetHom {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin n) (Fin n) E) (hHdet : H.det ∈ E⁰) :
    unitaryUnitSubgroup σ H →* normOneSubgroup σ where
  toFun u :=
    let hnorm := (normElem_det_eq_one_of_isUnitaryMatrix hHdet u.2).1
    ⟨⟨(u.1 : Matrix (Fin n) (Fin n) E).det, σ (u.1 : Matrix (Fin n) (Fin n) E).det,
      hnorm, (mul_comm _ _).trans hnorm⟩, (mem_normOneSubgroup_iff σ _).mpr hnorm⟩
  map_one' := Subtype.ext (Units.ext Matrix.det_one)
  map_mul' _ _ := Subtype.ext (Units.ext (Matrix.det_mul _ _))

/-- Kernel characterization: `(unitaryDetHom σ H hHdet).ker` maps onto `SU(H)`. -/
theorem map_subtype_ker_unitaryDetHom {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin n) (Fin n) E) (hHdet : H.det ∈ E⁰) :
    (unitaryDetHom σ H hHdet).ker.map (unitaryUnitSubgroup σ H).subtype =
      specialUnitaryUnitSubgroup σ H := by
  ext u
  simp only [Subgroup.mem_map, Subgroup.coe_subtype]
  refine ⟨?_, fun hsu => ⟨⟨u, hsu.1⟩, ?_, rfl⟩⟩
  · rintro ⟨⟨v, hv⟩, hker, rfl⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff, Units.ext_iff] at hker
    exact ⟨hv, hker⟩
  · rw [MonoidHom.mem_ker, Subtype.ext_iff, Units.ext_iff]
    exact hsu.2

/-- Diagonal coordinate scaling matrix scaling index `i₀` by `u` and keeping `1` elsewhere. -/
def diagNormLift {E : Type*} [CommRing E] (n : ℕ) (i₀ : Fin n) (u : E) :
    Matrix (Fin n) (Fin n) E :=
  Matrix.diagonal (Function.update (1 : Fin n → E) i₀ u)

/-- Scaling index `i₀` by `1` gives the identity matrix. -/
@[scoped simp]
theorem diagNormLift_one {E : Type*} [CommRing E] (n : ℕ) (i₀ : Fin n) :
    diagNormLift n i₀ (1 : E) = 1 := by
  simp [diagNormLift]

/-- Multiplicativity and determinant of `diagNormLift` at coordinate `i₀`. -/
theorem diagNormLift_mul_and_det {E : Type*} [CommRing E] (n : ℕ) (i₀ : Fin n) (u v : E) :
    diagNormLift n i₀ u * diagNormLift n i₀ v = diagNormLift n i₀ (u * v) ∧
      (diagNormLift n i₀ u).det = u := by
  refine ⟨?_, by simp [diagNormLift, Finset.prod_update_of_mem (Finset.mem_univ i₀)]⟩
  simp only [diagNormLift, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  rcases eq_or_ne i i₀ with rfl | hi
  · simp
  · simp [Function.update_of_ne hi]

/-- Whenever `normElem σ u = 1`, `diagNormLift n i₀ u` is unitary for `Matrix.diagonal d`. -/
theorem isUnitaryMatrix_diagNormLift_diagonal {E : Type*} [CommRing E] {σ : E →+* E}
    (n : ℕ) (d : Fin n → E) (i₀ : Fin n) {u : E} (hu : normElem σ u = 1) :
    IsUnitaryMatrix σ (Matrix.diagonal d) (diagNormLift n i₀ u) := by
  have hconj : conjTransposeMap σ (diagNormLift n i₀ u) = diagNormLift n i₀ (σ u) :=
    Matrix.ext fun i j => by
      simp only [conjTransposeMap_apply, diagNormLift]
      rcases eq_or_ne i j with rfl | hij
      · rcases eq_or_ne i i₀ with rfl | hi
        · simp
        · simp [Function.update_of_ne hi]
      · rw [Matrix.diagonal_apply_ne _ hij.symm, map_zero, Matrix.diagonal_apply_ne _ hij]
  rw [IsUnitaryMatrix, hconj]
  simp only [diagNormLift, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  rcases eq_or_ne i i₀ with rfl | hi
  · simp only [Function.update_self]
    calc
      σ u * d i * u = normElem σ u * d i := by
        simp only [normElem]
        ring
      _ = d i := by rw [hu, one_mul]
  · simp [Function.update_of_ne hi]

/-- Homomorphic section `normOneSubgroup σ →* unitaryUnitSubgroup σ (Matrix.diagonal d)`. -/
def diagNormUnitLift {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E) (d : Fin n → E)
    (i₀ : Fin n) : normOneSubgroup σ →* unitaryUnitSubgroup σ (Matrix.diagonal d) where
  toFun u :=
    ⟨⟨diagNormLift n i₀ (u.1 : E), diagNormLift n i₀ (↑u.1⁻¹ : E),
        by rw [(diagNormLift_mul_and_det n i₀ _ _).1, Units.mul_inv, diagNormLift_one],
        by rw [(diagNormLift_mul_and_det n i₀ _ _).1, Units.inv_mul, diagNormLift_one]⟩,
      isUnitaryMatrix_diagNormLift_diagonal n d i₀ ((mem_normOneSubgroup_iff σ u.1).mp u.2)⟩
  map_one' := Subtype.ext (Units.ext (diagNormLift_one n i₀))
  map_mul' u v :=
    Subtype.ext (Units.ext (diagNormLift_mul_and_det n i₀ (u.1 : E) (v.1 : E)).1.symm)

/-- Exact surjectivity of `unitaryDetHom` onto `normOneSubgroup σ` on diagonal Gram forms. -/
theorem surjective_unitaryDetHom_diagonal {n : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (d : Fin n → E) (i₀ : Fin n) (hdet : (Matrix.diagonal d).det ∈ E⁰) :
    Function.Surjective (unitaryDetHom σ (Matrix.diagonal d) hdet) :=
  fun u => ⟨diagNormUnitLift σ d i₀ u,
    Subtype.ext (Units.ext (diagNormLift_mul_and_det n i₀ (u.1 : E) 1).2)⟩

/-- Semidirect decomposition `g = s * diagNormLift n i₀ g.det` with `s ∈ SU(diagonal d)`. -/
theorem exists_specialUnitary_mul_diagNormLift {n : ℕ} {E : Type*} [CommRing E] {σ : E →+* E}
    (hσ : Function.Involutive σ) (d : Fin n → E) (i₀ : Fin n)
    (hdet : (Matrix.diagonal d).det ∈ E⁰) {g : Matrix (Fin n) (Fin n) E}
    (hg : IsUnitaryMatrix σ (Matrix.diagonal d) g) :
    ∃ s : Matrix (Fin n) (Fin n) E,
      IsSpecialUnitaryMatrix σ (Matrix.diagonal d) s ∧ g = s * diagNormLift n i₀ g.det := by
  have hnorm : normElem σ g.det = 1 := (normElem_det_eq_one_of_isUnitaryMatrix hdet hg).1
  have hnorm_c : normElem σ (σ g.det) = 1 := ((normElem_sigma hσ g.det).2).trans hnorm
  refine ⟨g * diagNormLift n i₀ (σ g.det),
    ⟨isUnitaryMatrix_mul hg (isUnitaryMatrix_diagNormLift_diagonal n d i₀ hnorm_c), ?_⟩, ?_⟩
  · rw [Matrix.det_mul, (diagNormLift_mul_and_det n i₀ (σ g.det) 1).2, ← normElem_def, hnorm]
  · rw [Matrix.mul_assoc, (diagNormLift_mul_and_det n i₀ (σ g.det) g.det).1, mul_comm,
      ← normElem_def, hnorm, diagNormLift_one, Matrix.mul_one]

/-! ### 2. Unitary transvections, hyperbolic planes, split rings, and transvection lifting -/

/-- Skew-trace (`σ`-anti-invariant) predicate `c + σ c = 0` parameterizing unitary shears. -/
def IsSkewTrace {E : Type*} [CommRing E] (σ : E →+* E) (c : E) : Prop := c + σ c = 0

/-- For involutive `σ`, every alternating difference `x - σ x` is `σ`-skew-trace. -/
theorem isSkewTrace_sub_sigma {E : Type*} [CommRing E] {σ : E →+* E}
    (hσ : Function.Involutive σ) (x : E) : IsSkewTrace σ (x - σ x) := by
  rw [IsSkewTrace, map_sub, hσ x]
  ring

/-- Additive and negation closure of `IsSkewTrace`. -/
theorem isSkewTrace_sub_sigma_and_add {E : Type*} [CommRing E] {σ : E →+* E} {a b : E}
    (ha : IsSkewTrace σ a) (hb : IsSkewTrace σ b) :
    IsSkewTrace σ (a + b) ∧ IsSkewTrace σ (-a) := by
  refine ⟨?_, by rw [IsSkewTrace, map_neg, ← neg_add, ha, neg_zero]⟩
  rw [IsSkewTrace, map_add]
  calc
    a + b + (σ a + σ b) = (a + σ a) + (b + σ b) := by ring
    _ = 0 := by rw [ha, hb, add_zero]

/-- Standard split hyperbolic-plane Gram matrix in rank `n` exchanging `i` and `j`. -/
def hyperbolicSwapGram {E : Type*} [CommRing E] (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) E := fun r s => if Equiv.swap i j r = s then 1 else 0

/-- Entrywise evaluation of `hyperbolicSwapGram`. -/
@[scoped simp]
theorem hyperbolicSwapGram_apply {E : Type*} [CommRing E] (n : ℕ) (i j r s : Fin n) :
    hyperbolicSwapGram (E := E) n i j r s = if Equiv.swap i j r = s then 1 else 0 := rfl

/-- Standard rank-2 hyperbolic plane Gram matrix exchanging coordinates `0` and `1`. -/
def stdHyperbolicPlaneGram {E : Type*} [CommRing E] : Matrix (Fin 2) (Fin 2) E :=
  hyperbolicSwapGram 2 0 1

/-- `hyperbolicSwapGram n i j` is Hermitian, involutive, and has `det = -1` (`i ≠ j`). -/
theorem isHermitianGram_and_det_hyperbolicSwapGram {E : Type*} [CommRing E] (σ : E →+* E)
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsHermitianGram σ (hyperbolicSwapGram n i j) ∧
      hyperbolicSwapGram (E := E) n i j * hyperbolicSwapGram n i j = 1 ∧
      (hyperbolicSwapGram (E := E) n i j).det = -1 := by
  refine ⟨Matrix.ext fun r s => ?_, Matrix.ext fun r s => ?_, ?_⟩
  · rw [conjTransposeMap_apply]
    simp only [hyperbolicSwapGram]
    by_cases h : Equiv.swap i j s = r
    · have hs : Equiv.swap i j r = s := by rw [← h, Equiv.swap_apply_self]
      simp only [h, hs, ↓reduceIte, map_one]
    · have hs : Equiv.swap i j r ≠ s := fun h' => h (by rw [← h', Equiv.swap_apply_self])
      simp only [h, hs, ↓reduceIte, map_zero]
  · simp only [Matrix.mul_apply, hyperbolicSwapGram, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (Equiv.swap i j r)
      (fun b _ hb => by simp [Ne.symm hb]) (fun habs => absurd (Finset.mem_univ _) habs)]
    rcases eq_or_ne r s with rfl | hrs
    · simp [Equiv.swap_apply_self]
    · simp [hrs]
  · have hsub : hyperbolicSwapGram (E := E) n i j =
        (1 : Matrix (Fin n) (Fin n) E).submatrix (Equiv.swap i j) id := Matrix.ext fun _ _ => rfl
    rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hij, Matrix.det_one]
    simp

/-- `stdHyperbolicPlaneGram` is `σ`-Hermitian. -/
theorem isHermitianGram_stdHyperbolicPlaneGram {E : Type*} [CommRing E] (σ : E →+* E) :
    IsHermitianGram σ (stdHyperbolicPlaneGram (E := E)) :=
  (isHermitianGram_and_det_hyperbolicSwapGram σ (by decide : (0 : Fin 2) ≠ 1)).1

/-- Elementary transvection `I_n + c E_{i,j}` on `Fin n` (alias for `Matrix.transvection`); it is
unitary with respect to `hyperbolicSwapGram n i j` iff `c` is `σ`-skew-trace. -/
def unitaryTransvection {E : Type*} [CommRing E] {n : ℕ} (i j : Fin n) (c : E) :
    Matrix (Fin n) (Fin n) E := Matrix.transvection i j c

/-- Trivial transvection at parameter `0` is the identity matrix. -/
@[scoped simp]
theorem unitaryTransvection_zero {E : Type*} [CommRing E] {n : ℕ} (i j : Fin n) :
    unitaryTransvection i j (0 : E) = 1 := by
  simp [unitaryTransvection]

/-- Additive 1-parameter subgroup law and `det = 1` for `unitaryTransvection`. -/
theorem unitaryTransvection_mul_same {E : Type*} [CommRing E] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (a b : E) :
    unitaryTransvection i j a * unitaryTransvection i j b = unitaryTransvection i j (a + b) ∧
      (unitaryTransvection i j a).det = 1 :=
  ⟨Matrix.transvection_mul_transvection_same i j hij a b,
    Matrix.det_transvection_of_ne i j hij a⟩

private def transvectionUnit {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) (c : R) : (Matrix (Fin n) (Fin n) R)ˣ :=
  ⟨unitaryTransvection i j c, unitaryTransvection i j (-c),
    by rw [(unitaryTransvection_mul_same hij c (-c)).1, add_neg_cancel, unitaryTransvection_zero],
    by rw [(unitaryTransvection_mul_same hij (-c) c).1, neg_add_cancel, unitaryTransvection_zero]⟩

/-- Ring homomorphisms map `unitaryTransvection i j c` to `unitaryTransvection i j (f c)`. -/
theorem map_unitaryTransvection {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (i j : Fin n) (c : R) :
    (unitaryTransvection i j c).map f = unitaryTransvection i j (f c) :=
  Matrix.ext fun r s => by
    simp only [Matrix.map_apply, unitaryTransvection, Matrix.transvection, Matrix.add_apply,
      map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rcases eq_or_ne r s with rfl | hr
      · simp
      · simp [Matrix.one_apply_ne hr]
    · by_cases hrs : i = r ∧ j = s
      · rcases hrs with ⟨rfl, rfl⟩
        simp
      · simp only [Matrix.single_apply, hrs, ↓reduceIte, map_zero]

/-- Exact Hermitian defect `(c + σ c) E_{j,j}` of `unitaryTransvection` on `hyperbolicSwapGram`. -/
theorem conjTransposeMap_transvection_mul_swapGram {E : Type*} [CommRing E]
    (σ : E →+* E) {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : E) :
    conjTransposeMap σ (unitaryTransvection i j c) * hyperbolicSwapGram n i j *
        unitaryTransvection i j c =
      hyperbolicSwapGram n i j + Matrix.single j j (c + σ c) := by
  have hconj : conjTransposeMap σ (unitaryTransvection i j c) = 1 + Matrix.single j i (σ c) :=
    Matrix.ext fun r s => by
      rw [unitaryTransvection, Matrix.transvection, conjTransposeMap_apply, Matrix.add_apply,
        Matrix.add_apply, map_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · rcases eq_or_ne r s with rfl | hrs
        · simp
        · rw [Matrix.one_apply_ne hrs.symm, map_zero, Matrix.one_apply_ne hrs]
      · simp only [Matrix.single_apply]
        by_cases hrs : j = r ∧ i = s
        · simp [hrs.1, hrs.2]
        · have hsr : ¬(i = s ∧ j = r) := fun h => hrs ⟨h.2, h.1⟩
          simp [hsr, hrs]
  have hs_left : Matrix.single j i (σ c) * hyperbolicSwapGram n i j = Matrix.single j j (σ c) :=
    Matrix.ext fun r s => by
      simp only [Matrix.mul_apply, hyperbolicSwapGram]
      rw [Finset.sum_eq_single i (fun b _ hbi => by simp [hbi.symm])
        (fun habs => absurd (Finset.mem_univ i) habs)]
      by_cases hrj : j = r
      · rw [← hrj, Matrix.single_apply_same]
        rcases eq_or_ne j s with rfl | hsj
        · simp
        · have hswap : Equiv.swap i j i ≠ s := by simpa [Equiv.swap_apply_left] using hsj
          simp only [hswap, ↓reduceIte, mul_zero, Matrix.single_apply, hsj, and_false]
      · simp [hrj]
  have hs_right : hyperbolicSwapGram n i j * Matrix.single i j c = Matrix.single j j c :=
    Matrix.ext fun r s => by
      simp only [Matrix.mul_apply, hyperbolicSwapGram]
      rw [Finset.sum_eq_single i (fun b _ hbi => by simp [hbi.symm])
        (fun habs => absurd (Finset.mem_univ i) habs)]
      by_cases hsj : j = s
      · rw [← hsj, Matrix.single_apply_same]
        rcases eq_or_ne j r with rfl | hrj
        · simp
        · have hsw : Equiv.swap i j r ≠ i := fun h => hrj (by
            simpa [Equiv.swap_apply_self, Equiv.swap_apply_left] using
              (congr_arg (Equiv.swap i j) h).symm)
          simp [hsw, hrj]
      · simp [hsj]
  rw [hconj, unitaryTransvection, Matrix.transvection]
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hs_left, hs_right,
    Matrix.single_mul_single_of_ne (σ c) j j i hij.symm c, add_zero]
  rw [add_assoc, ← Matrix.single_add, add_comm (σ c) c]

/-- `unitaryTransvection i j c` preserves `hyperbolicSwapGram n i j` iff `c` is skew-trace. -/
theorem isUnitaryMatrix_unitaryTransvection_iff {E : Type*} [CommRing E] (σ : E →+* E)
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : E) :
    IsUnitaryMatrix σ (hyperbolicSwapGram n i j) (unitaryTransvection i j c) ↔
      IsSkewTrace σ c := by
  rw [IsUnitaryMatrix, conjTransposeMap_transvection_mul_swapGram σ hij c,
    IsSkewTrace]
  refine ⟨fun h => by simpa using congr_fun (congr_fun h j) j, fun hc => ?_⟩
  rw [hc, Matrix.single_zero, add_zero]

/-- Skew-trace `unitaryTransvection i j c` (`i ≠ j`) is special unitary on `hyperbolicSwapGram`. -/
theorem isSpecialUnitaryMatrix_unitaryTransvection {E : Type*} [CommRing E] {σ : E →+* E}
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c : E} (hc : IsSkewTrace σ c) :
    IsSpecialUnitaryMatrix σ (hyperbolicSwapGram n i j) (unitaryTransvection i j c) :=
  ⟨(isUnitaryMatrix_unitaryTransvection_iff σ hij c).mpr hc,
    (unitaryTransvection_mul_same hij c 0).2⟩

/-- Steinberg commutator `[T_{ij}(a), T_{jk}(b)] = T_{ik}(a * b)` for pairwise distinct indices. -/
theorem unitaryTransvection_commutator {E : Type*} [CommRing E] {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : E) :
    unitaryTransvection i j a * unitaryTransvection j k b *
        unitaryTransvection i j (-a) * unitaryTransvection j k (-b) =
      unitaryTransvection i k (a * b) := by
  simp only [unitaryTransvection, Matrix.transvection]
  have h12 : (1 + Matrix.single i j a) * (1 + Matrix.single j k b) =
      1 + Matrix.single i j a + Matrix.single j k b + Matrix.single i k (a * b) := by
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.single_mul_single_same]
    abel_nf
  have hz1 : Matrix.single i j a * Matrix.single i j (-a) = 0 :=
    Matrix.single_mul_single_of_ne a i j i hij.symm (-a)
  have hz2 : Matrix.single j k b * Matrix.single i j (-a) = 0 :=
    Matrix.single_mul_single_of_ne b j k i hik.symm (-a)
  have hz3 : Matrix.single i k (a * b) * Matrix.single i j (-a) = 0 :=
    Matrix.single_mul_single_of_ne (a * b) i k i hik.symm (-a)
  have hstep1 : (1 + Matrix.single i j a + Matrix.single j k b + Matrix.single i k (a * b)) *
      (1 + Matrix.single i j (-a)) = 1 + Matrix.single j k b + Matrix.single i k (a * b) := by
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hz1, hz2, hz3,
      add_zero]
    rw [← Matrix.single_neg i j a]
    abel
  have hz4 : Matrix.single j k b * Matrix.single j k (-b) = 0 :=
    Matrix.single_mul_single_of_ne b j k j hjk.symm (-b)
  have hz5 : Matrix.single i k (a * b) * Matrix.single j k (-b) = 0 :=
    Matrix.single_mul_single_of_ne (a * b) i k j hjk.symm (-b)
  rw [h12, hstep1]
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hz4, hz5, add_zero]
  rw [← Matrix.single_neg j k b]
  abel

/-- Coordinate-swap ring endomorphism `(x, y) ↦ (y, x)` representing a split quadratic place. -/
def swapInvolution {R : Type*} [CommSemiring R] : R × R →+* R × R where
  toFun x := (x.2, x.1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation of `swapInvolution`. -/
@[scoped simp]
theorem swapInvolution_apply {R : Type*} [CommSemiring R] (x : R × R) :
    swapInvolution x = (x.2, x.1) := rfl

/-- `swapInvolution` is involutive and its `normElem` embeds `x.1 * x.2` diagonally. -/
theorem involutive_and_norm_swapInvolution {R : Type*} [CommSemiring R] (x : R × R) :
    Function.Involutive (swapInvolution (R := R)) ∧
      normElem swapInvolution x = (x.1 * x.2, x.1 * x.2) :=
  ⟨fun _ => Prod.ext rfl rfl, Prod.ext rfl (mul_comm x.2 x.1)⟩

/-- Entrywise pairing of two matrices over `R` into a single matrix over `R × R`. -/
def splitMatrixPair {m n R : Type*} (A B : Matrix m n R) : Matrix m n (R × R) :=
  fun i j => (A i j, B i j)

/-- Identity, product, swap-conjugate-transpose, and determinant laws for `splitMatrixPair`. -/
theorem splitMatrixPair_identities {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A₁ B₁ A₂ B₂ : Matrix n n R) :
    splitMatrixPair (1 : Matrix n n R) 1 = 1 ∧
      splitMatrixPair A₁ B₁ * splitMatrixPair A₂ B₂ = splitMatrixPair (A₁ * A₂) (B₁ * B₂) ∧
      conjTransposeMap swapInvolution (splitMatrixPair A₁ B₁) =
        splitMatrixPair B₁.transpose A₁.transpose ∧
      (splitMatrixPair A₁ B₁).det = (A₁.det, B₁.det) := by
  refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i k => Prod.ext
      (by simp [splitMatrixPair, Matrix.mul_apply, Prod.fst_sum])
      (by simp [splitMatrixPair, Matrix.mul_apply, Prod.snd_sum]),
    Matrix.ext fun _ _ => Prod.ext rfl rfl,
    Prod.ext ((RingHom.fst R R).map_det (splitMatrixPair A₁ B₁))
      ((RingHom.snd R R).map_det (splitMatrixPair A₁ B₁))⟩
  rcases eq_or_ne i j with rfl | hij
  · simp [splitMatrixPair]
  · simp [splitMatrixPair, Matrix.one_apply_ne hij]

/-- Swap-Hermitian and swap-unitary characterizations on `R × R`. -/
theorem isHermitian_and_isUnitary_splitMatrixPair_iff {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (H₁ H₂ g₁ g₂ : Matrix n n R) :
    (IsHermitianGram swapInvolution (splitMatrixPair H₁ H₂) ↔ H₂ = H₁.transpose) ∧
      (IsUnitaryMatrix swapInvolution 1 (splitMatrixPair g₁ g₂) ↔
        g₂.transpose * g₁ = 1 ∧ g₁.transpose * g₂ = 1) := by
  have hid := splitMatrixPair_identities g₂.transpose g₁.transpose g₁ g₂
  refine ⟨?_, ?_⟩
  · rw [IsHermitianGram, (splitMatrixPair_identities H₁ H₂ 1 1).2.2.1]
    refine ⟨fun h => Matrix.ext fun i j => (Prod.mk.inj (congr_fun (congr_fun h i) j)).2.symm, ?_⟩
    rintro rfl
    rfl
  · rw [IsUnitaryMatrix, (splitMatrixPair_identities g₁ g₂ 1 1).2.2.1, Matrix.mul_one,
      hid.2.1, ← hid.1]
    exact ⟨fun h =>
        ⟨Matrix.ext fun i j => (Prod.mk.inj (congr_fun (congr_fun h i) j)).1,
         Matrix.ext fun i j => (Prod.mk.inj (congr_fun (congr_fun h i) j)).2⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Split-place group homomorphism `GL_n(R) →* U_n(1, R × R)` sending `u` to `(u, (u⁻¹)ᵀ)`. -/
def splitGLToUnitary {n : ℕ} {R : Type*} [CommRing R] :
    (Matrix (Fin n) (Fin n) R)ˣ →*
      unitaryUnitSubgroup (swapInvolution (R := R)) (1 : Matrix (Fin n) (Fin n) (R × R)) where
  toFun u :=
    ⟨⟨splitMatrixPair (u : Matrix (Fin n) (Fin n) R) (↑u⁻¹ : Matrix (Fin n) (Fin n) R).transpose,
      splitMatrixPair (↑u⁻¹ : Matrix (Fin n) (Fin n) R) (u : Matrix (Fin n) (Fin n) R).transpose,
      by
        rw [(splitMatrixPair_identities _ _ _ _).2.1, Units.mul_inv, ← Matrix.transpose_mul,
          Units.mul_inv, Matrix.transpose_one,
          (splitMatrixPair_identities (1 : Matrix (Fin n) (Fin n) R) 1 1 1).1],
      by
        rw [(splitMatrixPair_identities _ _ _ _).2.1, Units.inv_mul, ← Matrix.transpose_mul,
          Units.inv_mul, Matrix.transpose_one,
          (splitMatrixPair_identities (1 : Matrix (Fin n) (Fin n) R) 1 1 1).1]⟩,
      by
        rw [mem_unitaryUnitSubgroup_iff,
          (isHermitian_and_isUnitary_splitMatrixPair_iff (1 : Matrix (Fin n) (Fin n) R) 1 _ _).2,
          Matrix.transpose_transpose, Units.inv_mul, ← Matrix.transpose_mul, Units.inv_mul,
          Matrix.transpose_one]
        exact ⟨rfl, rfl⟩⟩
  map_one' := Subtype.ext (Units.ext (by
    change splitMatrixPair (1 : Matrix (Fin n) (Fin n) R)
      (↑(1 : (Matrix (Fin n) (Fin n) R)ˣ)⁻¹ : Matrix (Fin n) (Fin n) R).transpose = 1
    rw [inv_one, Units.val_one, Matrix.transpose_one]
    exact (splitMatrixPair_identities (1 : Matrix (Fin n) (Fin n) R) 1 1 1).1))
  map_mul' u v := Subtype.ext (Units.ext (by
    change splitMatrixPair (↑(u * v) : Matrix (Fin n) (Fin n) R)
        (↑(u * v)⁻¹ : Matrix (Fin n) (Fin n) R).transpose =
      splitMatrixPair (u : Matrix (Fin n) (Fin n) R) (↑u⁻¹ : Matrix (Fin n) (Fin n) R).transpose *
        splitMatrixPair (v : Matrix (Fin n) (Fin n) R) (↑v⁻¹ : Matrix (Fin n) (Fin n) R).transpose
    rw [Units.val_mul, DivisionMonoid.mul_inv_rev, Units.val_mul, Matrix.transpose_mul,
      (splitMatrixPair_identities _ _ _ _).2.1]))

/-- Exact bijectivity `GL_n(R) ≃ U_n(1, R × R)` and `SL_n(R)` correspondence at a split place. -/
theorem bijective_splitGLToUnitary_and_mem_su {n : ℕ} {R : Type*} [CommRing R]
    (u : (Matrix (Fin n) (Fin n) R)ˣ) :
    Function.Bijective (splitGLToUnitary (n := n) (R := R)) ∧
      ((splitGLToUnitary u).1 ∈
          specialUnitaryUnitSubgroup (swapInvolution (R := R)) 1 ↔
        (u : Matrix (Fin n) (Fin n) R).det = 1) := by
  refine ⟨⟨fun u₁ u₂ huv => Units.ext (Matrix.ext fun i j =>
      (Prod.mk.inj (congr_fun (congr_fun
        (congr_arg (fun x => (x.1 : Matrix (Fin n) (Fin n) (R × R))) huv) i) j)).1),
    fun w => ?_⟩, ?_⟩
  · let u₀ : (Matrix (Fin n) (Fin n) R)ˣ :=
      Units.map (RingHom.mapMatrix (RingHom.fst R R)).toMonoidHom w.1
    let g₂ : Matrix (Fin n) (Fin n) R := (w.1 : Matrix (Fin n) (Fin n) (R × R)).map Prod.snd
    have hpair : (w.1 : Matrix (Fin n) (Fin n) (R × R)) =
        splitMatrixPair (u₀ : Matrix (Fin n) (Fin n) R) g₂ := Matrix.ext fun _ _ => rfl
    have hw : IsUnitaryMatrix swapInvolution 1 (w.1 : Matrix (Fin n) (Fin n) (R × R)) := w.2
    rw [hpair, (isHermitian_and_isUnitary_splitMatrixPair_iff 1 1 _ _).2] at hw
    have hg2T : g₂.transpose = (↑u₀⁻¹ : Matrix (Fin n) (Fin n) R) := by
      calc
        g₂.transpose = g₂.transpose *
            ((u₀ : Matrix (Fin n) (Fin n) R) * (↑u₀⁻¹ : Matrix (Fin n) (Fin n) R)) := by
            rw [Units.mul_inv, Matrix.mul_one]
        _ = (g₂.transpose * (u₀ : Matrix (Fin n) (Fin n) R)) *
            (↑u₀⁻¹ : Matrix (Fin n) (Fin n) R) := by rw [Matrix.mul_assoc]
        _ = (↑u₀⁻¹ : Matrix (Fin n) (Fin n) R) := by rw [hw.1, Matrix.one_mul]
    refine ⟨u₀, Subtype.ext (Units.ext ?_)⟩
    change splitMatrixPair (u₀ : Matrix (Fin n) (Fin n) R)
      (↑u₀⁻¹ : Matrix (Fin n) (Fin n) R).transpose = (w.1 : Matrix (Fin n) (Fin n) (R × R))
    rw [hpair, ← hg2T, Matrix.transpose_transpose]
  · rw [mem_specialUnitaryUnitSubgroup_iff, IsSpecialUnitaryMatrix]
    refine ⟨fun h => ?_, fun hdet => ⟨(splitGLToUnitary u).2, ?_⟩⟩
    · have hd := h.2
      change (splitMatrixPair (u : Matrix (Fin n) (Fin n) R)
        (↑u⁻¹ : Matrix (Fin n) (Fin n) R).transpose).det = 1 at hd
      rw [(splitMatrixPair_identities _ _ 1 1).2.2.2] at hd
      exact (Prod.mk.inj hd).1
    · change (splitMatrixPair (u : Matrix (Fin n) (Fin n) R)
        (↑u⁻¹ : Matrix (Fin n) (Fin n) R).transpose).det = 1
      rw [(splitMatrixPair_identities _ _ 1 1).2.2.2, Matrix.det_transpose]
      have hm : (↑u⁻¹ : Matrix (Fin n) (Fin n) R).det * (u : Matrix (Fin n) (Fin n) R).det = 1 := by
        rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
      rw [hdet, mul_one] at hm
      rw [hdet, hm]
      rfl

/-- Split-place elementary special-unitary transvection `(T_{ij}(c), T_{ji}(-c))`. -/
def splitUnitaryTransvection {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (c : R) :
    Matrix (Fin n) (Fin n) (R × R) :=
  splitMatrixPair (Matrix.transvection i j c) (Matrix.transvection j i (-c))

/-- Every `splitUnitaryTransvection i j c` (`i ≠ j`) is special unitary on `(R × R, swap)`. -/
theorem isSpecialUnitaryMatrix_splitUnitaryTransvection {R : Type*} [CommRing R] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (c : R) :
    IsSpecialUnitaryMatrix swapInvolution 1 (splitUnitaryTransvection i j c) := by
  have htr : ∀ (a b : Fin n) (x : R),
      (Matrix.transvection a b x).transpose = Matrix.transvection b a x := fun a b x =>
    Matrix.ext fun r s => by
      rw [Matrix.transvection, Matrix.transvection, Matrix.transpose_apply, Matrix.add_apply,
        Matrix.add_apply]
      refine congrArg₂ (· + ·) ?_ (by simp only [Matrix.single_apply, and_comm])
      rcases eq_or_ne r s with rfl | hrs
      · rfl
      · rw [Matrix.one_apply_ne hrs.symm, Matrix.one_apply_ne hrs]
  refine ⟨?_, ?_⟩
  · rw [splitUnitaryTransvection, (isHermitian_and_isUnitary_splitMatrixPair_iff 1 1 _ _).2,
      htr j i (-c), htr i j c, Matrix.transvection_mul_transvection_same i j hij (-c) c,
      Matrix.transvection_mul_transvection_same j i hij.symm c (-c), neg_add_cancel,
      add_neg_cancel, Matrix.transvection_zero, Matrix.transvection_zero]
    exact ⟨rfl, rfl⟩
  · rw [splitUnitaryTransvection, (splitMatrixPair_identities _ _ 1 1).2.2.2,
      Matrix.det_transvection_of_ne i j hij c, Matrix.det_transvection_of_ne j i hij.symm (-c)]
    rfl

/-- Along a surjective equivariant ring homomorphism `π : O_E →+* Q` with `IsUnit (2 : Q)`, any
skew-trace transvection over `Q` lifts to a special-unitary matrix for `hyperbolicSwapGram` over
`O_E`. -/
theorem exists_lift_unitaryTransvection_of_surjective {O_E Q : Type*} [CommRing O_E] [CommRing Q]
    {σ_O : O_E →+* O_E} (hσ_O : Function.Involutive σ_O) (σ_Q : Q →+* Q)
    {π : O_E →+* Q} (hπ : Function.Surjective π) (heq : ∀ x, π (σ_O x) = σ_Q (π x))
    (hu2 : IsUnit (2 : Q)) {n : ℕ} {i j : Fin n} (hij : i ≠ j) {q : Q}
    (hq : IsSkewTrace σ_Q q) :
    ∃ g : Matrix (Fin n) (Fin n) O_E,
      IsSpecialUnitaryMatrix σ_O (hyperbolicSwapGram n i j) g ∧
        g.map π = unitaryTransvection i j q := by
  rcases hu2 with ⟨u2, hu2_val⟩
  have hsigma2 : σ_Q (u2 : Q) = (u2 : Q) := by rw [hu2_val, map_ofNat]
  have hsigma_inv : σ_Q (↑u2⁻¹ : Q) = (↑u2⁻¹ : Q) := by
    have hmul : (u2 : Q) * σ_Q (↑u2⁻¹ : Q) = 1 := by
      rw [← hsigma2, ← map_mul, Units.mul_inv, map_one]
    calc
      σ_Q (↑u2⁻¹ : Q) = (↑u2⁻¹ : Q) * ((u2 : Q) * σ_Q (↑u2⁻¹ : Q)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑u2⁻¹ : Q) := by rw [hmul, mul_one]
  obtain ⟨x, hx⟩ := hπ ((↑u2⁻¹ : Q) * q)
  have hc : IsSkewTrace σ_O (x - σ_O x) := isSkewTrace_sub_sigma hσ_O x
  have hπc : π (x - σ_O x) = q := by
    rw [map_sub, heq, hx, map_mul, hsigma_inv, eq_neg_of_add_eq_zero_right hq]
    calc
      (↑u2⁻¹ : Q) * q - (↑u2⁻¹ : Q) * (-q) = ((↑u2⁻¹ : Q) * 2) * q := by ring
      _ = ((↑u2⁻¹ : Q) * (u2 : Q)) * q := by rw [hu2_val]
      _ = q := by rw [Units.inv_mul, one_mul]
  exact ⟨unitaryTransvection i j (x - σ_O x), isSpecialUnitaryMatrix_unitaryTransvection hij hc,
    (map_unitaryTransvection π i j (x - σ_O x)).trans (by rw [hπc])⟩

/-- Chinese Remainder lifting of two elementary transvections modulo coprime ideals `I, J` of
`O_E` to a matrix over `O_E` with determinant `1`. -/
theorem exists_simultaneous_transvection_lift_of_coprime {O_E : Type*} [CommRing O_E]
    {I J : Ideal O_E} (hcop : IsCoprime I J) {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (q₁ : O_E ⧸ I) (q₂ : O_E ⧸ J) :
    ∃ g : Matrix (Fin n) (Fin n) O_E,
      g.det = 1 ∧ g.map (Ideal.Quotient.mk I) = unitaryTransvection i j q₁ ∧
        g.map (Ideal.Quotient.mk J) = unitaryTransvection i j q₂ := by
  obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop
  obtain ⟨c₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨c₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  let c : O_E := u * c₂ + v * c₁
  have hc1 : Ideal.Quotient.mk I c = Ideal.Quotient.mk I c₁ := by
    have hu0 : Ideal.Quotient.mk I u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
    have hv1 := congr_arg (Ideal.Quotient.mk I) huv
    rw [map_add, hu0, zero_add, map_one] at hv1
    simp [c, map_add, map_mul, hu0, hv1]
  have hc2 : Ideal.Quotient.mk J c = Ideal.Quotient.mk J c₂ := by
    have hv0 : Ideal.Quotient.mk J v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
    have hu1 := congr_arg (Ideal.Quotient.mk J) huv
    rw [map_add, hv0, add_zero, map_one] at hu1
    simp [c, map_add, map_mul, hu1, hv0]
  exact ⟨unitaryTransvection i j c, (unitaryTransvection_mul_same hij c 0).2,
    (map_unitaryTransvection (Ideal.Quotient.mk I) i j c).trans (by rw [hc1]),
    (map_unitaryTransvection (Ideal.Quotient.mk J) i j c).trans (by rw [hc2])⟩

/-- Subgroup of `GL_n(R)` generated by elementary off-diagonal transvections. -/
def elementaryTransvectionSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix (Fin n) (Fin n) R)ˣ :=
  Subgroup.closure
    {u | ∃ i j : Fin n, i ≠ j ∧ ∃ c : R,
      (u : Matrix (Fin n) (Fin n) R) = unitaryTransvection i j c}

/-- Along a surjective ring homomorphism `π : O_E →+* Q`, every element of
`elementaryTransvectionSubgroup n Q` has `det = 1` and lifts to
`elementaryTransvectionSubgroup n O_E`. -/
theorem surjective_on_transvection_closure {O_E Q : Type*} [CommRing O_E] [CommRing Q]
    {π : O_E →+* Q} (hπ : Function.Surjective π) (n : ℕ)
    {u : (Matrix (Fin n) (Fin n) Q)ˣ} (hu : u ∈ elementaryTransvectionSubgroup n Q) :
    (u : Matrix (Fin n) (Fin n) Q).det = 1 ∧
      ∃ g ∈ elementaryTransvectionSubgroup n O_E,
        Units.map (RingHom.mapMatrix π).toMonoidHom g = u := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
  · rintro v ⟨i, j, hij, q, hv⟩
    obtain ⟨c, rfl⟩ := hπ q
    refine ⟨by rw [hv, (unitaryTransvection_mul_same hij _ 0).2],
      transvectionUnit hij c, Subgroup.subset_closure ⟨i, j, hij, c, rfl⟩, Units.ext ?_⟩
    change (unitaryTransvection i j c).map π = (v : Matrix (Fin n) (Fin n) Q)
    rw [hv, map_unitaryTransvection]
  · exact ⟨Matrix.det_one, 1, Subgroup.one_mem _, map_one _⟩
  · rintro x y _ _ ⟨hdx, gx, hgx, rfl⟩ ⟨hdy, gy, hgy, rfl⟩
    exact ⟨by rw [Units.val_mul, Matrix.det_mul, hdx, hdy, mul_one],
      gx * gy, Subgroup.mul_mem _ hgx hgy, map_mul _ gx gy⟩
  · rintro x _ ⟨hdx, gx, hgx, hmapx⟩
    have hm : (↑x⁻¹ : Matrix (Fin n) (Fin n) Q).det * (x : Matrix (Fin n) (Fin n) Q).det = 1 := by
      rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    rw [hdx, mul_one] at hm
    exact ⟨hm, gx⁻¹, Subgroup.inv_mem _ hgx, by rw [map_inv, hmapx]⟩

/-- Abstract double-coset collapse criterion on an arbitrary group `G_A`: if every `s ∈ S_A`
factors as `γ * (g₁ * k * g₁⁻¹)` with `γ ∈ Γ ⊓ S_A` and `k ∈ K ⊓ S_A`, then any element of the
form `γ₀ * s * g₁ * k₀` lies in the same `(Γ, K)`-double coset as `g₁`. -/
theorem doubleCoset_eq_of_strongApprox {G_A : Type*} [Group G_A]
    (Γ K S_A : Subgroup G_A) {g₁ g₂ : G_A}
    (hSA : ∀ s ∈ S_A, ∃ γ ∈ Γ ⊓ S_A, ∃ k ∈ K ⊓ S_A, s = γ * (g₁ * k * g₁⁻¹))
    (hspin : ∃ γ₀ ∈ Γ, ∃ s ∈ S_A, ∃ k₀ ∈ K, g₂ = γ₀ * s * g₁ * k₀) :
    DoubleCoset.doubleCoset g₂ Γ K = DoubleCoset.doubleCoset g₁ Γ K := by
  rcases hspin with ⟨γ₀, hγ₀, s, hs, k₀, hk₀, rfl⟩
  obtain ⟨γ₁, hγ₁, k₁, hk₁, hs_eq⟩ := hSA s hs
  refine DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.mpr ?_)
  refine ⟨γ₀ * γ₁, Γ.mul_mem hγ₀ hγ₁.1, k₁ * k₀, K.mul_mem hk₁.1 hk₀, ?_⟩
  rw [hs_eq]
  group

/-! ### 3. Abstract double-coset genus partition, spinor-type quotients, and fiber divisibility -/

/-- The left-right `(Γ, K)`-double-coset equivalence relation on `G_A`. -/
def genusRel {G_A : Type*} [Group G_A] (Γ K : Subgroup G_A) (g₁ g₂ : G_A) : Prop :=
  ∃ γ ∈ Γ, ∃ k ∈ K, g₂ = γ * g₁ * k

/-- Reflexivity of `genusRel`. -/
@[scoped simp]
theorem genusRel_refl {G_A : Type*} [Group G_A] (Γ K : Subgroup G_A) (g : G_A) :
    genusRel Γ K g g := ⟨1, Γ.one_mem, 1, K.one_mem, by group⟩

/-- Explicit `Setoid` packaging the `(Γ, K)`-double-coset genus equivalence relation. -/
def genusSetoid {G_A : Type*} [Group G_A] (Γ K : Subgroup G_A) : Setoid G_A where
  r := genusRel Γ K
  iseqv := by
    refine ⟨genusRel_refl Γ K, ?_, ?_⟩
    · rintro _ _ ⟨γ, hγ, k, hk, rfl⟩
      exact ⟨γ⁻¹, Γ.inv_mem hγ, k⁻¹, K.inv_mem hk, by group⟩
    · rintro _ _ _ ⟨γ₁, hγ₁, k₁, hk₁, rfl⟩ ⟨γ₂, hγ₂, k₂, hk₂, rfl⟩
      exact ⟨γ₂ * γ₁, Γ.mul_mem hγ₂ hγ₁, k₁ * k₂, K.mul_mem hk₁ hk₂, by group⟩

/-- The abstract double-coset quotient `Γ \ G_A / K` for subgroups `Γ, K ≤ G_A`. -/
abbrev GenusClass {G_A : Type*} [Group G_A] (Γ K : Subgroup G_A) : Type _ :=
  Quotient (genusSetoid Γ K)

/-- Canonical quotient map `G_A → GenusClass Γ K`. -/
def genusMk {G_A : Type*} [Group G_A] (Γ K : Subgroup G_A) (g : G_A) : GenusClass Γ K :=
  Quotient.mk (genusSetoid Γ K) g

/-- Quotient exactness and surjectivity of `genusMk`. -/
theorem genusMk_eq_iff {G_A : Type*} [Group G_A] (Γ K : Subgroup G_A) (g₁ g₂ : G_A) :
    (genusMk Γ K g₁ = genusMk Γ K g₂ ↔ genusRel Γ K g₁ g₂) ∧ Function.Surjective (genusMk Γ K) :=
  ⟨Quotient.eq (r := genusSetoid Γ K), Quotient.mk_surjective⟩

/-- Image subgroup `detHom(Γ) ⊔ detHom(K)` inside the codomain commutative group `A_norm1`. -/
def rayDenomSubgroup {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) : Subgroup A_norm1 :=
  Γ.map detHom ⊔ K.map detHom

/-- Elementwise characterization of `rayDenomSubgroup`. -/
theorem mem_rayDenomSubgroup_iff {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) (x : A_norm1) :
    x ∈ rayDenomSubgroup detHom Γ K ↔ ∃ γ ∈ Γ, ∃ k ∈ K, detHom γ * detHom k = x := by
  rw [rayDenomSubgroup, Subgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨γ, hγ, k, hk, rfl⟩
  · rintro ⟨γ, hγ, k, hk, rfl⟩
    exact ⟨detHom γ, ⟨γ, hγ, rfl⟩, detHom k, ⟨k, hk, rfl⟩, rfl⟩

/-- Abstract ray-class quotient `A_norm1 ⧸ (detHom(Γ) ⊔ detHom(K))` for a homomorphism
`detHom : G_A →* A_norm1`. -/
abbrev UnitaryRayClass {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) : Type _ :=
  A_norm1 ⧸ rayDenomSubgroup detHom Γ K

/-- Induced determinant ray-class map `GenusClass Γ K → UnitaryRayClass detHom Γ K`. -/
def genusDetMap {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) :
    GenusClass Γ K → UnitaryRayClass detHom Γ K :=
  Quotient.lift
    (fun g => QuotientGroup.mk (s := rayDenomSubgroup detHom Γ K) (detHom g))
    (fun g₁ g₂ ⟨γ, hγ, k, hk, h⟩ => by
      rw [h, QuotientGroup.eq, mem_rayDenomSubgroup_iff]
      refine ⟨γ, hγ, k, hk, ?_⟩
      have hcomm : detHom γ * detHom g₁ * detHom k = detHom g₁ * (detHom γ * detHom k) := by
        ac_rfl
      rw [map_mul, map_mul, hcomm]
      group)

/-- Evaluation of `genusDetMap` on `genusMk` and surjectivity when `detHom` is surjective. -/
theorem surjective_genusDetMap {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    {detHom : G_A →* A_norm1} (hsurj : Function.Surjective detHom) (Γ K : Subgroup G_A)
    (g : G_A) :
    genusDetMap detHom Γ K (genusMk Γ K g) =
        QuotientGroup.mk (s := rayDenomSubgroup detHom Γ K) (detHom g) ∧
      Function.Surjective (genusDetMap detHom Γ K) := by
  refine ⟨rfl, fun r => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective r
  obtain ⟨x, rfl⟩ := hsurj a
  exact ⟨genusMk Γ K x, rfl⟩

/-- Exact group-theoretic criterion for injectivity of `genusDetMap`. -/
theorem injective_genusDetMap_iff {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) :
    Function.Injective (genusDetMap detHom Γ K) ↔
      ∀ g : G_A, ∀ s ∈ detHom.ker, ∃ γ ∈ Γ, ∃ k ∈ K, s * g = γ * g * k := by
  refine ⟨fun hinj g s hs => ?_, fun habs c₁ c₂ hdet => ?_⟩
  · refine (genusMk_eq_iff Γ K g (s * g)).1.mp (hinj ?_)
    change QuotientGroup.mk (s := rayDenomSubgroup detHom Γ K) (detHom g) =
      QuotientGroup.mk (s := rayDenomSubgroup detHom Γ K) (detHom (s * g))
    rw [map_mul, MonoidHom.mem_ker.mp hs, one_mul]
  · obtain ⟨g₁, rfl⟩ := (genusMk_eq_iff Γ K 1 1).2 c₁
    obtain ⟨g₂, rfl⟩ := (genusMk_eq_iff Γ K 1 1).2 c₂
    change QuotientGroup.mk (s := rayDenomSubgroup detHom Γ K) (detHom g₁) =
      QuotientGroup.mk (s := rayDenomSubgroup detHom Γ K) (detHom g₂) at hdet
    rw [QuotientGroup.eq, mem_rayDenomSubgroup_iff] at hdet
    rcases hdet with ⟨γ₀, hγ₀, k₀, hk₀, hprod⟩
    have hg2 : detHom g₂ = detHom γ₀ * detHom g₁ * detHom k₀ :=
      (eq_mul_of_inv_mul_eq hprod.symm).trans (by ac_rfl)
    have hs : γ₀⁻¹ * g₂ * k₀⁻¹ * g₁⁻¹ ∈ detHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, hg2]
      group
    obtain ⟨γ₁, hγ₁, k₁, hk₁, hsg⟩ := habs g₁ (γ₀⁻¹ * g₂ * k₀⁻¹ * g₁⁻¹) hs
    refine (genusMk_eq_iff Γ K g₁ g₂).1.mpr
      ⟨γ₀ * γ₁, Γ.mul_mem hγ₀ hγ₁, k₁ * k₀, K.mul_mem hk₁ hk₀, ?_⟩
    have hmid : γ₀⁻¹ * g₂ * k₀⁻¹ = γ₁ * g₁ * k₁ :=
      (by group : γ₀⁻¹ * g₂ * k₀⁻¹ = (γ₀⁻¹ * g₂ * k₀⁻¹ * g₁⁻¹) * g₁).trans hsg
    calc
      g₂ = γ₀ * (γ₀⁻¹ * g₂ * k₀⁻¹) * k₀ := by group
      _ = γ₀ * (γ₁ * g₁ * k₁) * k₀ := by rw [hmid]
      _ = (γ₀ * γ₁) * g₁ * (k₁ * k₀) := by group

/-- Abstract injectivity criterion for `genusDetMap`: if every `s ∈ detHom.ker` factors as
`γ * (g * k * g⁻¹)` with `γ ∈ Γ ⊓ detHom.ker` and `k ∈ K ⊓ detHom.ker` for each `g : G_A`, then
`genusDetMap detHom Γ K` is injective. -/
theorem injective_genusDetMap_of_strongApprox {G_A A_norm1 : Type*} [Group G_A]
    [CommGroup A_norm1] (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A)
    (hSA : ∀ g : G_A, ∀ s ∈ detHom.ker,
      ∃ γ ∈ Γ ⊓ detHom.ker, ∃ k ∈ K ⊓ detHom.ker, s = γ * (g * k * g⁻¹)) :
    Function.Injective (genusDetMap detHom Γ K) := by
  rw [injective_genusDetMap_iff]
  intro g s hs
  obtain ⟨γ, hγ, k, hk, rfl⟩ := hSA g s hs
  exact ⟨γ, hγ.1, k, hk.1, by group⟩

/-- When `K` is normal in `G_A`, the factorization hypothesis
`detHom.ker ⊆ (Γ ⊓ detHom.ker) * (K ⊓ detHom.ker)` implies injectivity of `genusDetMap`. -/
theorem injective_genusDetMap_of_normal {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) [hK : K.Normal]
    (hSA : ∀ s ∈ detHom.ker, ∃ γ ∈ Γ ⊓ detHom.ker, ∃ k ∈ K ⊓ detHom.ker, s = γ * k) :
    Function.Injective (genusDetMap detHom Γ K) := by
  refine injective_genusDetMap_of_strongApprox detHom Γ K fun g s hs => ?_
  obtain ⟨γ, hγ, k, hk, rfl⟩ := hSA s hs
  exact ⟨γ, hγ, g⁻¹ * k * g,
    ⟨by simpa [mul_assoc] using hK.conj_mem k hk.1 g⁻¹,
     by simpa [mul_assoc] using (inferInstance : detHom.ker.Normal).conj_mem k hk.2 g⁻¹⟩,
    by group⟩

/-- Abstract double-coset bijection `GenusClass Γ K ≃ UnitaryRayClass detHom Γ K` for an
arbitrary group `G_A`, assuming `detHom` is surjective and the conjugate-stabilizer factorization
hypothesis `hSA` holds on `detHom.ker`. -/
noncomputable def genusRayClassEquiv {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    {detHom : G_A →* A_norm1} (hsurj : Function.Surjective detHom) (Γ K : Subgroup G_A)
    (hSA : ∀ g : G_A, ∀ s ∈ detHom.ker,
      ∃ γ ∈ Γ ⊓ detHom.ker, ∃ k ∈ K ⊓ detHom.ker, s = γ * (g * k * g⁻¹)) :
    GenusClass Γ K ≃ UnitaryRayClass detHom Γ K :=
  Equiv.ofBijective (genusDetMap detHom Γ K)
    ⟨injective_genusDetMap_of_strongApprox detHom Γ K hSA,
      (surjective_genusDetMap hsurj Γ K 1).2⟩

/-- Evaluation and `Nat.card` identity for `genusRayClassEquiv`. -/
theorem natCard_genusClass_eq_rayClass {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    {detHom : G_A →* A_norm1} (hsurj : Function.Surjective detHom) (Γ K : Subgroup G_A)
    (hSA : ∀ g : G_A, ∀ s ∈ detHom.ker,
      ∃ γ ∈ Γ ⊓ detHom.ker, ∃ k ∈ K ⊓ detHom.ker, s = γ * (g * k * g⁻¹))
    (c : GenusClass Γ K) :
    genusRayClassEquiv hsurj Γ K hSA c = genusDetMap detHom Γ K c ∧
      Nat.card (GenusClass Γ K) = Nat.card (UnitaryRayClass detHom Γ K) :=
  ⟨rfl, Nat.card_congr (genusRayClassEquiv hsurj Γ K hSA)⟩

/-- The `ker detHom`-spinor genus equivalence relation `g₂ = γ * s * g₁ * k`. -/
def spinorGenusRel {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) (g₁ g₂ : G_A) : Prop :=
  ∃ γ ∈ Γ, ∃ s ∈ detHom.ker, ∃ k ∈ K, g₂ = γ * s * g₁ * k

/-- `genusRel` refines `spinorGenusRel`, and `spinorGenusRel` matches ray-class equality. -/
theorem spinorGenusRel_iff_det_eq {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) (g₁ g₂ : G_A) :
    (genusRel Γ K g₁ g₂ → spinorGenusRel detHom Γ K g₁ g₂) ∧
      (spinorGenusRel detHom Γ K g₁ g₂ ↔
        QuotientGroup.mk (s := rayDenomSubgroup detHom Γ K) (detHom g₁) =
          QuotientGroup.mk (s := rayDenomSubgroup detHom Γ K) (detHom g₂)) := by
  refine ⟨fun ⟨γ, hγ, k, hk, h⟩ => ⟨γ, hγ, 1, detHom.ker.one_mem, k, hk, by rw [h, mul_one]⟩,
    ⟨fun ⟨γ, hγ, s, hs, k, hk, h⟩ => ?_, fun hdet => ?_⟩⟩
  · rw [h, QuotientGroup.eq, mem_rayDenomSubgroup_iff]
    refine ⟨γ, hγ, k, hk, ?_⟩
    have hcomm : detHom γ * 1 * detHom g₁ * detHom k = detHom g₁ * (detHom γ * detHom k) := by
      ac_rfl
    rw [map_mul, map_mul, map_mul, MonoidHom.mem_ker.mp hs, hcomm]
    group
  · rw [QuotientGroup.eq, mem_rayDenomSubgroup_iff] at hdet
    rcases hdet with ⟨γ, hγ, k, hk, hprod⟩
    have hg2 : detHom g₂ = detHom γ * detHom g₁ * detHom k :=
      (eq_mul_of_inv_mul_eq hprod.symm).trans (by ac_rfl)
    refine ⟨γ, hγ, γ⁻¹ * g₂ * k⁻¹ * g₁⁻¹, ?_, k, hk, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, hg2]
    group

/-- Explicit `Setoid` for `spinorGenusRel`. -/
def spinorGenusSetoid {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) : Setoid G_A where
  r := spinorGenusRel detHom Γ K
  iseqv := ⟨fun g => (spinorGenusRel_iff_det_eq detHom Γ K g g).2.mpr rfl,
    fun h => (spinorGenusRel_iff_det_eq detHom Γ K _ _).2.mpr
      ((spinorGenusRel_iff_det_eq detHom Γ K _ _).2.mp h).symm,
    fun h₁ h₂ => (spinorGenusRel_iff_det_eq detHom Γ K _ _).2.mpr
      (((spinorGenusRel_iff_det_eq detHom Γ K _ _).2.mp h₁).trans
        ((spinorGenusRel_iff_det_eq detHom Γ K _ _).2.mp h₂))⟩

/-- The quotient `SpinorGenusClass detHom Γ K` of `ker detHom`-spinor genera inside a genus. -/
abbrev SpinorGenusClass {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) : Type _ :=
  Quotient (spinorGenusSetoid detHom Γ K)

/-- Determinant projection `SpinorGenusClass detHom Γ K → UnitaryRayClass detHom Γ K`. -/
def spinorDetMap {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A) :
    SpinorGenusClass detHom Γ K → UnitaryRayClass detHom Γ K :=
  Quotient.lift (fun g => QuotientGroup.mk (s := rayDenomSubgroup detHom Γ K) (detHom g))
    (fun g₁ g₂ h => (spinorGenusRel_iff_det_eq detHom Γ K g₁ g₂).2.mp h)

/-- **Unconditional Spinor-to-Ray-Class Bijection** whenever `detHom` is surjective. -/
noncomputable def spinorRayClassEquiv {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    {detHom : G_A →* A_norm1} (hsurj : Function.Surjective detHom) (Γ K : Subgroup G_A) :
    SpinorGenusClass detHom Γ K ≃ UnitaryRayClass detHom Γ K :=
  Equiv.ofBijective (spinorDetMap detHom Γ K)
    ⟨fun c₁ c₂ heq => Quotient.inductionOn₂ c₁ c₂
        (fun g₁ g₂ h => Quotient.sound ((spinorGenusRel_iff_det_eq detHom Γ K g₁ g₂).2.mpr h)) heq,
      fun r => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective r
        obtain ⟨g, rfl⟩ := hsurj a
        exact ⟨Quotient.mk (spinorGenusSetoid detHom Γ K) g, rfl⟩⟩

/-- **Uniform Fiber Cardinality & Divisibility** for determinant fibers of size `m`. -/
theorem card_genusClass_eq_mul_and_dvd {G_A A_norm1 : Type*} [Group G_A] [CommGroup A_norm1]
    (detHom : G_A →* A_norm1) (Γ K : Subgroup G_A)
    [Fintype (GenusClass Γ K)] [Fintype (UnitaryRayClass detHom Γ K)]
    [DecidableEq (UnitaryRayClass detHom Γ K)] (m : ℕ)
    (hfiber : ∀ r : UnitaryRayClass detHom Γ K,
      (Finset.univ.filter (fun c : GenusClass Γ K => genusDetMap detHom Γ K c = r)).card = m) :
    Fintype.card (GenusClass Γ K) = m * Fintype.card (UnitaryRayClass detHom Γ K) ∧
      Fintype.card (UnitaryRayClass detHom Γ K) ∣ Fintype.card (GenusClass Γ K) ∧
      (Fintype.card (GenusClass Γ K) = 1 ↔
        m = 1 ∧ Fintype.card (UnitaryRayClass detHom Γ K) = 1) := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := genusDetMap detHom Γ K)
    (s := Finset.univ) (t := Finset.univ) (fun c _ => Finset.mem_univ (genusDetMap detHom Γ K c))
  rw [Finset.card_univ] at hsum
  have hmul : Fintype.card (GenusClass Γ K) = m * Fintype.card (UnitaryRayClass detHom Γ K) := by
    rw [hsum]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  refine ⟨hmul, ⟨m, hmul.trans (mul_comm _ _)⟩, ?_⟩
  rw [hmul, mul_eq_one]

/-! ### 4. Closed higher-rank ground realizations and boundary counterexamples -/
/-- Parameterized standard identity Gram matrix `I_n` in arbitrary rank `n`. -/
def stdIdentityGram {E : Type*} [CommRing E] (n : ℕ) : Matrix (Fin n) (Fin n) E := 1

/-- `stdIdentityGram n` is `σ`-Hermitian in every rank `n`. -/
theorem isHermitianGram_stdIdentityGram {E : Type*} [CommRing E] (σ : E →+* E) (n : ℕ) :
    IsHermitianGram σ (stdIdentityGram (E := E) n) := conjTransposeMap_one σ

/-- Gaussian integer conjugation `z ↦ star z` on `ℤ[i] = QuadraticAlgebra ℤ (-1) 0`. -/
def gaussianConj : QuadraticAlgebra ℤ (-1) 0 →+* QuadraticAlgebra ℤ (-1) 0 :=
  starRingEnd (QuadraticAlgebra ℤ (-1) 0)

/-- Reduction homomorphism `ℤ[i] →+* (ℤ/3ℤ)[i]` modulo `3`. -/
def gaussianMod3Hom : QuadraticAlgebra ℤ (-1) 0 →+* QuadraticAlgebra (ZMod 3) (-1) 0 :=
  QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod 3)) (-1) 0

/-- Non-diagonal positive-definite rank-2 Gaussian Hermitian Gram matrix `[[2, i], [-i, 2]]`. -/
def gaussianRank2Gram : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) 0) :=
  Matrix.of ![![⟨2, 0⟩, ⟨0, 1⟩], ![⟨0, -1⟩, ⟨2, 0⟩]]

/-- Non-identity special-unitary symmetry `[[0, 1], [-1, 0]]` of `gaussianRank2Gram`. -/
def gaussianSpecialUnitarySwap : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) 0) :=
  Matrix.of ![![0, ⟨1, 0⟩], ![⟨-1, 0⟩, 0]]

/-- Ground verification for `gaussianRank2Gram` (`det = 3`) and `gaussianSpecialUnitarySwap`. -/
theorem isSpecialUnitaryMatrix_gaussianSpecialUnitarySwap :
    IsHermitianGram gaussianConj gaussianRank2Gram ∧ gaussianRank2Gram.det = ⟨3, 0⟩ ∧
      IsSpecialUnitaryMatrix gaussianConj gaussianRank2Gram gaussianSpecialUnitarySwap ∧
      gaussianSpecialUnitarySwap ≠ 1 := by
  refine ⟨?_, by decide, ⟨?_, by decide⟩, by decide⟩
  · rw [IsHermitianGram]
    decide
  · rw [IsUnitaryMatrix]
    decide

/-- Closed rank-2 Hermitian Gram realization on `gaussianRank2Gram`. -/
theorem isHermitianGram_gaussianRank2Gram : IsHermitianGram gaussianConj gaussianRank2Gram :=
  isSpecialUnitaryMatrix_gaussianSpecialUnitarySwap.1

/-- Closed rank-2 special-unitary realization on `gaussianSpecialUnitarySwap`. -/
theorem isSpecialUnitaryMatrix_gaussianRank2Swap :
    IsSpecialUnitaryMatrix gaussianConj gaussianRank2Gram gaussianSpecialUnitarySwap :=
  isSpecialUnitaryMatrix_gaussianSpecialUnitarySwap.2.2.1

/-- Purely imaginary Gaussian skew-trace parameter `3i` in `ℤ[i]`. -/
def gaussianSkewElem : QuadraticAlgebra ℤ (-1) 0 := ⟨0, 3⟩

/-- Closed ground verification that `gaussianSkewElem` satisfies `IsSkewTrace`. -/
theorem isSkewTrace_gaussianSkewElem : IsSkewTrace gaussianConj gaussianSkewElem := by
  rw [IsSkewTrace]
  decide

/-- Purely imaginary Eisenstein skew-trace parameter `2√-3` in `ℤ[√-3]`. -/
def eisensteinSkewElem : QuadraticAlgebra ℤ (-3) 0 := ⟨0, 2⟩

/-- Closed ground verification that `eisensteinSkewElem` satisfies `IsSkewTrace`. -/
theorem isSkewTrace_eisensteinSkewElem :
    IsSkewTrace (starRingEnd (QuadraticAlgebra ℤ (-3) 0)) eisensteinSkewElem := by
  rw [IsSkewTrace]
  decide

/-- Indefinite rank-3 Gaussian Hermitian Gram matrix with hyperbolic plane on `(0, 2)`. -/
def gaussianRank3Gram : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra ℤ (-1) 0) :=
  hyperbolicSwapGram 3 0 2

/-- Rank-3 infinite-order Gaussian special-unitary transvection with skew-trace parameter `3i`. -/
def gaussianHyperbolicTransvection : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra ℤ (-1) 0) :=
  unitaryTransvection (0 : Fin 3) (2 : Fin 3) gaussianSkewElem

/-- `gaussianRank3Gram` (`det = -1`) and the infinite family generated by `3i` in `SU_3`. -/
theorem isSpecialUnitaryMatrix_gaussianHyperbolicTransvection :
    IsHermitianGram gaussianConj gaussianRank3Gram ∧ gaussianRank3Gram.det = -1 ∧
      IsSpecialUnitaryMatrix gaussianConj gaussianRank3Gram gaussianHyperbolicTransvection ∧
      ∀ m k : ℤ, m ≠ k →
        unitaryTransvection (0 : Fin 3) (2 : Fin 3) (m • gaussianSkewElem) ≠
          unitaryTransvection (0 : Fin 3) (2 : Fin 3) (k • gaussianSkewElem) := by
  have h02 : (0 : Fin 3) ≠ (2 : Fin 3) := by decide
  have hgram := isHermitianGram_and_det_hyperbolicSwapGram gaussianConj h02
  refine ⟨hgram.1, hgram.2.2,
    isSpecialUnitaryMatrix_unitaryTransvection h02 isSkewTrace_gaussianSkewElem, ?_⟩
  intro m k hmk heq
  apply hmk
  simpa [unitaryTransvection, Matrix.transvection, Matrix.one_apply_ne h02, gaussianSkewElem] using
    congr_arg QuadraticAlgebra.im (congr_fun (congr_fun heq 0) 2)

/-- Closed rank-3 Hermitian Gram realization on `gaussianRank3Gram`. -/
theorem isHermitianGram_gaussianRank3Gram : IsHermitianGram gaussianConj gaussianRank3Gram :=
  isSpecialUnitaryMatrix_gaussianHyperbolicTransvection.1

/-- Closed rank-3 special-unitary realization on `gaussianHyperbolicTransvection`. -/
theorem isSpecialUnitaryMatrix_gaussianRank3Transvection :
    IsSpecialUnitaryMatrix gaussianConj gaussianRank3Gram gaussianHyperbolicTransvection :=
  isSpecialUnitaryMatrix_gaussianHyperbolicTransvection.2.2.1

/-- Primitive Eisenstein cube root of unity `(-1 + √-3)/2` in `QuadraticAlgebra ℚ (-3) 0`. -/
def eisensteinNormOneElem : QuadraticAlgebra ℚ (-3) 0 := ⟨-1 / 2, 1 / 2⟩

/-- Rational Pythagorean norm-one element `(3 + 4i)/5` in `QuadraticAlgebra ℚ (-1) 0`. -/
def pythagoreanNormOneElem : QuadraticAlgebra ℚ (-1) 0 := ⟨3 / 5, 4 / 5⟩

/-- Ground verification for `eisensteinNormOneElem` (rank-3 lift) and `pythagoreanNormOneElem`. -/
theorem isUnitaryMatrix_eisenstein_and_pythagorean :
    normElem (starRingEnd (QuadraticAlgebra ℚ (-3) 0)) eisensteinNormOneElem = 1 ∧
      eisensteinNormOneElem ≠ 1 ∧
      IsUnitaryMatrix (starRingEnd (QuadraticAlgebra ℚ (-3) 0)) 1
        (diagNormLift 3 0 eisensteinNormOneElem) ∧
      normElem (starRingEnd (QuadraticAlgebra ℚ (-1) 0)) pythagoreanNormOneElem = 1 ∧
      pythagoreanNormOneElem ≠ 1 := by
  have hnorm_e : normElem (starRingEnd (QuadraticAlgebra ℚ (-3) 0)) eisensteinNormOneElem = 1 := by
    rw [normElem_def, starRingEnd_apply, eisensteinNormOneElem]
    exact QuadraticAlgebra.ext
      (by norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star])
      (by norm_num [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star])
  have hnorm_p : normElem (starRingEnd (QuadraticAlgebra ℚ (-1) 0)) pythagoreanNormOneElem = 1 := by
    rw [normElem_def, starRingEnd_apply, pythagoreanNormOneElem]
    exact QuadraticAlgebra.ext
      (by norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star])
      (by norm_num [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star])
  refine ⟨hnorm_e, fun h => ?_, ?_, hnorm_p, fun h => ?_⟩
  · have hre := congr_arg QuadraticAlgebra.re h
    norm_num [eisensteinNormOneElem] at hre
  · simpa [Matrix.diagonal_one] using isUnitaryMatrix_diagNormLift_diagonal 3
      (1 : Fin 3 → QuadraticAlgebra ℚ (-3) 0) 0 hnorm_e
  · have him := congr_arg QuadraticAlgebra.im h
    norm_num [pythagoreanNormOneElem] at him

/-- Closed rank-3 unitary realization on `diagNormLift 3 0 eisensteinNormOneElem`. -/
theorem isUnitaryMatrix_eisensteinRank3 :
    IsUnitaryMatrix (starRingEnd (QuadraticAlgebra ℚ (-3) 0)) 1
      (diagNormLift 3 0 eisensteinNormOneElem) :=
  isUnitaryMatrix_eisenstein_and_pythagorean.2.2.1

/-- Closed rank-2 unitary realization on `diagNormLift 2 0 pythagoreanNormOneElem`. -/
theorem isUnitaryMatrix_pythagoreanRank2 :
    IsUnitaryMatrix (starRingEnd (QuadraticAlgebra ℚ (-1) 0)) 1
      (diagNormLift 2 0 pythagoreanNormOneElem) := by
  simpa [Matrix.diagonal_one] using isUnitaryMatrix_diagNormLift_diagonal 2
    (1 : Fin 2 → QuadraticAlgebra ℚ (-1) 0) 0
    isUnitaryMatrix_eisenstein_and_pythagorean.2.2.2.1

/-- Rank-one boundary: `SU_1(1, ℤ[i]) = {1}`, so no map onto `normOneSubgroup gaussianConj`
is surjective. -/
theorem not_surjective_specialUnitary_det_rank_one :
    (∀ u : specialUnitaryUnitSubgroup gaussianConj
        (1 : Matrix (Fin 1) (Fin 1) (QuadraticAlgebra ℤ (-1) 0)), u = 1) ∧
      ¬ ∃ f : specialUnitaryUnitSubgroup gaussianConj
          (1 : Matrix (Fin 1) (Fin 1) (QuadraticAlgebra ℤ (-1) 0)) →
            normOneSubgroup gaussianConj,
        Function.Surjective f := by
  have htriv : ∀ u : specialUnitaryUnitSubgroup gaussianConj
      (1 : Matrix (Fin 1) (Fin 1) (QuadraticAlgebra ℤ (-1) 0)), u = 1 := fun u =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => by
      have hdet : (u.1 : Matrix (Fin 1) (Fin 1) (QuadraticAlgebra ℤ (-1) 0)) 0 0 = 1 := by
        simpa [Matrix.det_unique] using u.2.2
      rw [Fin.eq_zero i, Fin.eq_zero j]
      exact hdet))
  refine ⟨htriv, fun ⟨f, hf⟩ => ?_⟩
  let ui : normOneSubgroup gaussianConj :=
    ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩, (mem_normOneSubgroup_iff gaussianConj _).mpr
      (by decide)⟩
  obtain ⟨u1, hu1⟩ := hf 1
  obtain ⟨u2, hu2⟩ := hf ui
  rw [htriv u1] at hu1
  rw [htriv u2, hu1] at hu2
  have him := congr_arg QuadraticAlgebra.im
    (congr_arg (fun w : normOneSubgroup gaussianConj =>
      ((w : (QuadraticAlgebra ℤ (-1) 0)ˣ) : QuadraticAlgebra ℤ (-1) 0)) hu2)
  simp [ui] at him

/-- Target special-unitary matrix over `(ℤ/3ℤ)[i]` with two non-zero entries in column `0`. -/
def gaussianMod3Target : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0) :=
  Matrix.of ![![⟨1, 1⟩, ⟨-1, 1⟩], ![⟨1, 1⟩, ⟨1, -1⟩]]

/-- Definite obstruction: `gaussianMod3Target ∈ SU_2(I_2)` modulo `3` admits no global lift
in `SU_2(I_2, ℤ[i])`. -/
theorem not_strongApprox_definite_gaussian_rank_two :
    IsSpecialUnitaryMatrix (starRingEnd (QuadraticAlgebra (ZMod 3) (-1) 0)) 1 gaussianMod3Target ∧
      ¬ ∃ g : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℤ (-1) 0),
        IsSpecialUnitaryMatrix gaussianConj 1 g ∧
          g.map gaussianMod3Hom = gaussianMod3Target := by
  have hsu : IsUnitaryMatrix (starRingEnd (QuadraticAlgebra (ZMod 3) (-1) 0)) 1
      gaussianMod3Target := by
    rw [IsUnitaryMatrix]
    decide
  refine ⟨⟨hsu, by decide⟩, fun ⟨g, hg, hmap⟩ => ?_⟩
  have hmonom : g 0 0 = 0 ∨ g 1 0 = 0 := by
    rw [Classical.or_iff_not_imp_left]
    intro h0
    by_contra h1
    have hcol := congr_arg QuadraticAlgebra.re (congr_fun (congr_fun hg.1 0) 0)
    simp only [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two, conjTransposeMap_apply,
      gaussianConj, starRingEnd_apply, Matrix.one_apply_eq, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      QuadraticAlgebra.re_one] at hcol
    have hpos : ∀ z : QuadraticAlgebra ℤ (-1) 0, z ≠ 0 → 1 ≤ z.re * z.re + z.im * z.im := by
      intro z hz
      have hre_nn := mul_self_nonneg z.re
      have him_nn := mul_self_nonneg z.im
      by_cases hre : z.re = 0
      · have him_pos := mul_self_pos.mpr (fun him0 => hz (QuadraticAlgebra.ext hre him0))
        omega
      · have hre_pos := mul_self_pos.mpr hre
        omega
    have hp0 := hpos (g 0 0) h0
    have hp1 := hpos (g 1 0) h1
    linarith
  rcases hmonom with h00 | h10
  · have hm := congr_arg QuadraticAlgebra.re (congr_fun (congr_fun hmap 0) 0)
    simp only [Matrix.map_apply, h00, map_zero] at hm
    revert hm
    decide
  · have hm := congr_arg QuadraticAlgebra.re (congr_fun (congr_fun hmap 1) 0)
    simp only [Matrix.map_apply, h10, map_zero] at hm
    revert hm
    decide

/-- Determinant homomorphism `GL_2(ZMod 3) →* (ZMod 3)ˣ` and kernel `SL_2(ZMod 3)`. -/
def mod3GL2DetHom : (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ →* (ZMod 3)ˣ :=
  Units.map Matrix.detMonoidHom

/-- Special linear subgroup `SL_2(ZMod 3) = ker mod3GL2DetHom`. -/
def mod3SL2Subgroup : Subgroup (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ := mod3GL2DetHom.ker

/-- Determinant homomorphism `GL_3(ZMod 3) →* (ZMod 3)ˣ` in rank `3`. -/
def mod3GL3DetHom : (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ →* (ZMod 3)ˣ :=
  Units.map Matrix.detMonoidHom

/-- Special linear subgroup `SL_3(ZMod 3) = ker mod3GL3DetHom`. -/
def mod3SL3Subgroup : Subgroup (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ := mod3GL3DetHom.ker

/-- Non-identity elementary shear unit in `GL_2(ZMod 3)`. -/
def mod3Rank2Shear : (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ :=
  ⟨unitaryTransvection 0 1 1, unitaryTransvection 0 1 (-1),
    by rw [(unitaryTransvection_mul_same (by decide : (0 : Fin 2) ≠ 1) 1 (-1)).1,
      add_neg_cancel, unitaryTransvection_zero],
    by rw [(unitaryTransvection_mul_same (by decide : (0 : Fin 2) ≠ 1) (-1) 1).1,
      neg_add_cancel, unitaryTransvection_zero]⟩

/-- Non-identity elementary shear unit in `GL_3(ZMod 3)`. -/
def mod3Rank3Shear : (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ :=
  ⟨unitaryTransvection 0 2 1, unitaryTransvection 0 2 (-1),
    by rw [(unitaryTransvection_mul_same (by decide : (0 : Fin 3) ≠ 2) 1 (-1)).1,
      add_neg_cancel, unitaryTransvection_zero],
    by rw [(unitaryTransvection_mul_same (by decide : (0 : Fin 3) ≠ 2) (-1) 1).1,
      neg_add_cancel, unitaryTransvection_zero]⟩

private theorem mem_ker_mod3Rank2Shear : mod3Rank2Shear ∈ mod3GL2DetHom.ker :=
  MonoidHom.mem_ker.mpr (Units.ext (by
    simpa [mod3GL2DetHom, mod3Rank2Shear] using
      (unitaryTransvection_mul_same (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 3) 0).2))

private theorem mem_ker_mod3Rank3Shear : mod3Rank3Shear ∈ mod3GL3DetHom.ker :=
  MonoidHom.mem_ker.mpr (Units.ext (by
    simpa [mod3GL3DetHom, mod3Rank3Shear] using
      (unitaryTransvection_mul_same (by decide : (0 : Fin 3) ≠ 2) (1 : ZMod 3) 0).2))

/-- Closed rank-2 genus equivalence between `1` and `mod3Rank2Shear`. -/
theorem genusRel_mod3Rank2Shear : genusRel mod3SL2Subgroup mod3SL2Subgroup 1 mod3Rank2Shear :=
  ⟨mod3Rank2Shear, mem_ker_mod3Rank2Shear, 1, Subgroup.one_mem _, by group⟩

/-- Closed rank-3 genus equivalence between `1` and `mod3Rank3Shear`. -/
theorem genusRel_mod3Rank3Shear : genusRel mod3SL3Subgroup mod3SL3Subgroup 1 mod3Rank3Shear :=
  ⟨mod3Rank3Shear, mem_ker_mod3Rank3Shear, 1, Subgroup.one_mem _, by group⟩

/-- Closed rank-2 spinor-genus equivalence between `1` and `mod3Rank2Shear` at trivial level. -/
theorem spinorGenusRel_mod3Rank2Shear : spinorGenusRel mod3GL2DetHom ⊥ ⊥ 1 mod3Rank2Shear :=
  ⟨1, Subgroup.one_mem _, mod3Rank2Shear, mem_ker_mod3Rank2Shear, 1, Subgroup.one_mem _, by group⟩

/-- Closed rank-3 spinor-genus equivalence between `1` and `mod3Rank3Shear` at trivial level. -/
theorem spinorGenusRel_mod3Rank3Shear : spinorGenusRel mod3GL3DetHom ⊥ ⊥ 1 mod3Rank3Shear :=
  ⟨1, Subgroup.one_mem _, mod3Rank3Shear, mem_ker_mod3Rank3Shear, 1, Subgroup.one_mem _, by group⟩

/-- Finite-group example with `Nat.card (GenusClass ...) = 2 > 1`: for `G_A = GL_2(ZMod 3)` and
`Γ = K = SL_2(ZMod 3)`, there exists `g_neg` with a distinct `genusDetMap` image and not
`spinorGenusRel`-equivalent to `1`. -/
theorem not_single_genus_fiber_of_nontrivial_ray_quotient :
    Nat.card (GenusClass mod3SL2Subgroup mod3SL2Subgroup) = 2 ∧
      ∃ g_neg : (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ,
        genusDetMap mod3GL2DetHom mod3SL2Subgroup mod3SL2Subgroup
            (genusMk mod3SL2Subgroup mod3SL2Subgroup 1) ≠
          genusDetMap mod3GL2DetHom mod3SL2Subgroup mod3SL2Subgroup
            (genusMk mod3SL2Subgroup mod3SL2Subgroup g_neg) ∧
        ¬ spinorGenusRel mod3GL2DetHom mod3SL2Subgroup mod3SL2Subgroup 1 g_neg := by
  have hneg_sq : (-1 : ZMod 3) * (-1) = 1 := by decide
  let g_neg : (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ :=
    ⟨diagNormLift 2 0 (-1 : ZMod 3), diagNormLift 2 0 (-1 : ZMod 3),
      by rw [(diagNormLift_mul_and_det 2 0 (-1 : ZMod 3) (-1)).1, hneg_sq, diagNormLift_one],
      by rw [(diagNormLift_mul_and_det 2 0 (-1 : ZMod 3) (-1)).1, hneg_sq, diagNormLift_one]⟩
  have hsurj : Function.Surjective mod3GL2DetHom := fun u =>
    ⟨⟨diagNormLift 2 0 (u : ZMod 3), diagNormLift 2 0 (↑u⁻¹ : ZMod 3),
        by rw [(diagNormLift_mul_and_det 2 0 _ _).1, Units.mul_inv, diagNormLift_one],
        by rw [(diagNormLift_mul_and_det 2 0 _ _).1, Units.inv_mul, diagNormLift_one]⟩,
      Units.ext (by simpa [mod3GL2DetHom] using (diagNormLift_mul_and_det 2 0 (u : ZMod 3) 1).2)⟩
  have hSA : ∀ g : (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ, ∀ s ∈ mod3GL2DetHom.ker,
      ∃ γ ∈ mod3SL2Subgroup ⊓ mod3GL2DetHom.ker,
        ∃ k ∈ mod3SL2Subgroup ⊓ mod3GL2DetHom.ker, s = γ * (g * k * g⁻¹) :=
    fun _ s hs => ⟨s, ⟨hs, hs⟩, 1, ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩, by group⟩
  have hdenom_bot : rayDenomSubgroup mod3GL2DetHom mod3SL2Subgroup mod3SL2Subgroup = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases (mem_rayDenomSubgroup_iff mod3GL2DetHom _ _ x).mp hx with ⟨γ, hγ, k, hk, rfl⟩
    rw [MonoidHom.mem_ker.mp hγ, MonoidHom.mem_ker.mp hk, mul_one]
    exact Subgroup.one_mem ⊥
  have hcard : Nat.card (GenusClass mod3SL2Subgroup mod3SL2Subgroup) = 2 := by
    rw [(natCard_genusClass_eq_rayClass hsurj mod3SL2Subgroup mod3SL2Subgroup hSA
      (genusMk mod3SL2Subgroup mod3SL2Subgroup 1)).2, UnitaryRayClass, hdenom_bot,
      Nat.card_congr (QuotientGroup.quotientBot (G := (ZMod 3)ˣ)).toEquiv,
      Nat.card_eq_fintype_card]
    decide
  have hne_ray : QuotientGroup.mk (s := rayDenomSubgroup mod3GL2DetHom mod3SL2Subgroup
      mod3SL2Subgroup) (mod3GL2DetHom 1) ≠
      QuotientGroup.mk (s := rayDenomSubgroup mod3GL2DetHom mod3SL2Subgroup mod3SL2Subgroup)
        (mod3GL2DetHom g_neg) := by
    intro heq
    rw [QuotientGroup.eq, hdenom_bot, Subgroup.mem_bot, map_one, inv_one, one_mul] at heq
    have hval := congr_arg Units.val heq
    simp only [mod3GL2DetHom, Units.coe_map, Matrix.coe_detMonoidHom, g_neg,
      (diagNormLift_mul_and_det 2 0 (-1 : ZMod 3) 1).2] at hval
    revert hval
    decide
  exact ⟨hcard, g_neg, hne_ray, fun hsp =>
    hne_ray ((spinorGenusRel_iff_det_eq mod3GL2DetHom _ _ 1 g_neg).2.mp hsp)⟩

end QuadraticForms.StrongApproximationGenus
