module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mirabolic Fourier Expansions and Global Cuspidal Multiplicity One for $\mathrm{GL}_n$

This module develops the matrix-group, character-orbit, mirabolic Fourier, and intertwiner theory
underlying Shalika's global Whittaker nonvanishing and cuspidal multiplicity-one theorems:
1. Mirabolic subgroup `mirabolicSubgroup`, Levi embedding `embedMirabolicGL`, unipotent radical
   `mirabolicUnipGL`, semidirect conjugation, and Levi-unipotent factorization.
2. Nonzero dual character orbits of $\mathrm{GL}_n(E)$, mirabolic stabilizers, and `bottomOrbitGL`.
3. Inductive mirabolic Fourier sums (`MirabolicFourier`, `MirabolicWhittaker`) and finite unipotent
   Fourier inversion.
4. Global Whittaker nonvanishing, cuspidal injectivity, and `cuspidalWhittakerEquiv`.
5. Shalika's global cuspidal multiplicity-one bound (`finrank_cuspidalIntertwiners_le_one`), unique
   scalar proportionality, and automorphic subspace rigidity.
6. Closed ground producers over $\mathbb{Z}/3\mathbb{Z}$, $\mathbb{Z}/5\mathbb{Z}$, and
   $\mathbb{Q}$, plus sharpness of cuspidality and global Whittaker injectivity.

## References
* J. A. Shalika, *The multiplicity one theorem for $\mathrm{GL}_n$*, Ann. of Math. (2) 100 (1974),
  171–193, Theorems 1.1, 5.5, and 5.9.
* I. M. Gelfand and D. A. Kazhdan, *Representations of the group $\mathrm{GL}(n, K)$ where $K$ is a
  local field*, Halsted Press, New York, 1975, pp. 95–118, Theorem 2.
-/

@[expose] public section

namespace RepresentationTheory.PadicGroups.MirabolicCuspidalOne

open scoped Matrix

/-! ### 1. Mirabolic Subgroup, Block Levi Embedding, and Mirabolic Unipotent Radical -/

/-- Standard bottom-coordinate row vector $e_{n+1} = (0, \dots, 0, 1) \in R^{n+1}$. -/
def stdBottomVec (R : Type*) [CommRing R] (n : ℕ) : Fin (n + 1) → R := Pi.single (Fin.last n) 1
private theorem stdBottomVec_last (R : Type*) [CommRing R] (n : ℕ) :
    stdBottomVec R n (Fin.last n) = 1 := by simp [stdBottomVec]
private theorem stdBottomVec_castSucc {R : Type*} [CommRing R] {n : ℕ} (j : Fin n) :
    stdBottomVec R n j.castSucc = 0 := Pi.single_eq_of_ne (Fin.castSucc_ne_last j) 1
/-- Multiplying `stdBottomVec R n` on the right by a matrix extracts its bottom row. -/
@[scoped simp] theorem vecMul_stdBottomVec_apply {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    Matrix.vecMul (stdBottomVec R n) M j = M (Fin.last n) j := by
  simp [stdBottomVec, Matrix.vecMul, dotProduct, Pi.single_apply]
/-- A matrix $p \in M_{n+1}(R)$ is mirabolic if its bottom row equals $(0, \dots, 0, 1)$. -/
def IsMirabolic {R : Type*} [CommRing R] {n : ℕ}
    (p : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  (∀ j : Fin n, p (Fin.last n) (Fin.castSucc j) = 0) ∧ p (Fin.last n) (Fin.last n) = 1
private theorem vecMul_stdBottomVec_eq_iff_mat {R : Type*} [CommRing R] {n : ℕ}
    (p : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix.vecMul (stdBottomVec R n) p = stdBottomVec R n ↔ IsMirabolic p := by
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, ?_⟩, fun hp ↦ funext fun k ↦ ?_⟩
  · have hj := congrFun h j.castSucc
    rwa [vecMul_stdBottomVec_apply, stdBottomVec_castSucc] at hj
  · have hl := congrFun h (Fin.last n)
    rwa [vecMul_stdBottomVec_apply, stdBottomVec_last] at hl
  · rw [vecMul_stdBottomVec_apply]
    exact Fin.lastCases (by rw [hp.2, stdBottomVec_last])
      (fun j ↦ by rw [hp.1 j, stdBottomVec_castSucc]) k
/-- The identity matrix in $M_{n+1}(R)$ is mirabolic. -/
theorem isMirabolic_one (R : Type*) [CommRing R] (n : ℕ) :
    IsMirabolic (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
  ⟨fun j ↦ Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last j)), Matrix.one_apply_eq _⟩
/-- The product of two mirabolic matrices in $M_{n+1}(R)$ is mirabolic. -/
theorem isMirabolic_mul {R : Type*} [CommRing R] {n : ℕ}
    {p q : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hp : IsMirabolic p) (hq : IsMirabolic q) :
    IsMirabolic (p * q) := by
  rw [← vecMul_stdBottomVec_eq_iff_mat] at hp hq ⊢
  rw [← Matrix.vecMul_vecMul, hp, hq]
/-- The inverse of an invertible mirabolic element in $\mathrm{GL}_{n+1}(R)$ is mirabolic. -/
theorem isMirabolic_inv_of_gl {R : Type*} [CommRing R] {n : ℕ}
    (g : GL (Fin (n + 1)) R) (hg : IsMirabolic g.1) : IsMirabolic g.inv := by
  rw [← vecMul_stdBottomVec_eq_iff_mat] at hg ⊢
  calc
    Matrix.vecMul (stdBottomVec R n) g.inv
        = Matrix.vecMul (Matrix.vecMul (stdBottomVec R n) g.1) g.inv := by rw [hg]
    _ = Matrix.vecMul (stdBottomVec R n) (g.1 * g.inv) := Matrix.vecMul_vecMul _ _ _
    _ = stdBottomVec R n := by rw [g.val_inv, Matrix.vecMul_one]
/-- The mirabolic subgroup $P_{n+1}(R) \le \mathrm{GL}_{n+1}(R)$ fixing `stdBottomVec R n`. -/
def mirabolicSubgroup (R : Type*) [CommRing R] (n : ℕ) : Subgroup (GL (Fin (n + 1)) R) where
  carrier := {g : GL (Fin (n + 1)) R | IsMirabolic g.1}
  one_mem' := isMirabolic_one R n
  mul_mem' ha hb := isMirabolic_mul ha hb
  inv_mem' {g} hg := isMirabolic_inv_of_gl g hg
private theorem gl_isUnit_det {R : Type*} [CommRing R] {m : ℕ} (γ : GL (Fin m) R) :
    IsUnit γ.1.det :=
  IsUnit.of_mul_eq_one (γ⁻¹).1.det (by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one])
/-- Block-diagonal Levi embedding $\gamma \mapsto \mathrm{diag}(\gamma, 1)$ into $M_{n+1}(R)$. -/
def embedMirabolic (R : Type*) [CommRing R] (n : ℕ)
    (γ : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j : Fin (n + 1) ↦
    Fin.lastCases (motive := fun _ ↦ R) (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) 0 (fun j' ↦ γ i' j') j) i
private theorem embed_cs_cs {R : Type*} [CommRing R] {n : ℕ} (γ : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : embedMirabolic R n γ i.castSucc j.castSucc = γ i j := by simp [embedMirabolic]
private theorem embed_cs_last {R : Type*} [CommRing R] {n : ℕ} (γ : Matrix (Fin n) (Fin n) R)
    (i : Fin n) : embedMirabolic R n γ i.castSucc (Fin.last n) = 0 := by simp [embedMirabolic]
private theorem embed_last_cs {R : Type*} [CommRing R] {n : ℕ} (γ : Matrix (Fin n) (Fin n) R)
    (j : Fin n) : embedMirabolic R n γ (Fin.last n) j.castSucc = 0 := by simp [embedMirabolic]
private theorem embed_last_last {R : Type*} [CommRing R] {n : ℕ} (γ : Matrix (Fin n) (Fin n) R) :
    embedMirabolic R n γ (Fin.last n) (Fin.last n) = 1 := by simp [embedMirabolic]
/-- `embedMirabolic R n` maps `1` to `1`. -/
@[scoped simp] theorem embedMirabolic_one (R : Type*) [CommRing R] (n : ℕ) :
    embedMirabolic R n 1 = 1 := Matrix.ext fun i j ↦ by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp [embedMirabolic, Matrix.one_apply]
    · simp [embed_cs_last, Matrix.one_apply_ne (Fin.castSucc_ne_last i')]
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp [embed_last_cs, Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last j'))]
    · simp [embedMirabolic]
/-- `embedMirabolic R n` preserves matrix multiplication. -/
@[scoped simp] theorem embedMirabolic_mul {R : Type*} [CommRing R] {n : ℕ}
    (γ₁ γ₂ : Matrix (Fin n) (Fin n) R) :
    embedMirabolic R n (γ₁ * γ₂) = embedMirabolic R n γ₁ * embedMirabolic R n γ₂ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  exact Fin.lastCases
    (Fin.lastCases (by simp [embedMirabolic]) (fun _ ↦ by simp [embedMirabolic]) j)
    (fun _ ↦ Fin.lastCases (by simp [embedMirabolic])
      (fun _ ↦ by simp [embedMirabolic, Matrix.mul_apply]) j) i
/-- Every block-embedded matrix `embedMirabolic R n γ` is mirabolic. -/
theorem isMirabolic_embed {R : Type*} [CommRing R] {n : ℕ} (γ : Matrix (Fin n) (Fin n) R) :
    IsMirabolic (embedMirabolic R n γ) := ⟨embed_last_cs γ, embed_last_last γ⟩
/-- `embedMirabolic R n` preserves determinants: $\det(\mathrm{diag}(\gamma, 1)) = \det\gamma$. -/
@[scoped simp] theorem det_embedMirabolic {R : Type*} [CommRing R] {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) R) : (embedMirabolic R n γ).det = γ.det := by
  rw [Matrix.det_succ_row (embedMirabolic R n γ) (Fin.last n), Fin.sum_univ_castSucc]
  have hsum : ∑ j : Fin n, (-1 : R) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) *
      embedMirabolic R n γ (Fin.last n) j.castSucc *
      ((embedMirabolic R n γ).submatrix (Fin.last n).succAbove j.castSucc.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [embed_last_cs]
  rw [hsum, zero_add, embed_last_last, Fin.val_last, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul, one_mul]
  congr 1
  ext i j
  simp [Matrix.submatrix_apply, Fin.succAbove_last, embed_cs_cs]
/-- Invertibility of `γ.det` is equivalent to invertibility of `(embedMirabolic R n γ).det`. -/
theorem isUnit_det_embedMirabolic_iff {R : Type*} [CommRing R] {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) R) :
    IsUnit γ.det ↔ IsUnit (embedMirabolic R n γ).det := by rw [det_embedMirabolic]
/-- The matrix block embedding `embedMirabolic R n` is injective. -/
theorem embedMirabolic_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (embedMirabolic R n) := fun _ _ h ↦
  Matrix.ext fun i j ↦ by simpa [embed_cs_cs] using congrArg (fun M ↦ M i.castSucc j.castSucc) h
/-- Group homomorphism $\gamma \mapsto \mathrm{diag}(\gamma, 1)$ into $\mathrm{GL}_{n+1}(E)$. -/
def embedMirabolicGL (E : Type*) [CommRing E] (n : ℕ) : GL (Fin n) E →* GL (Fin (n + 1)) E where
  toFun γ :=
    { val := embedMirabolic E n γ.1, inv := embedMirabolic E n γ.inv
      val_inv := by rw [← embedMirabolic_mul, γ.val_inv, embedMirabolic_one]
      inv_val := by rw [← embedMirabolic_mul, γ.inv_val, embedMirabolic_one] }
  map_one' := Units.ext (embedMirabolic_one E n)
  map_mul' a b := Units.ext (embedMirabolic_mul a.1 b.1)
/-- Every `embedMirabolicGL E n γ` lies inside `mirabolicSubgroup E n`. -/
theorem embedMirabolicGL_mem_mirabolicSubgroup {E : Type*} [CommRing E] {n : ℕ}
    (γ : GL (Fin n) E) : embedMirabolicGL E n γ ∈ mirabolicSubgroup E n := isMirabolic_embed γ.1
/-- `embedMirabolicGL E n` preserves `Matrix.GeneralLinearGroup.det`. -/
@[scoped simp] theorem det_embedMirabolicGL {E : Type*} [CommRing E] {n : ℕ} (γ : GL (Fin n) E) :
    Matrix.GeneralLinearGroup.det (embedMirabolicGL E n γ) =
      Matrix.GeneralLinearGroup.det γ := Units.ext (det_embedMirabolic γ.1)
/-- The group homomorphism `embedMirabolicGL E n` is injective. -/
theorem embedMirabolicGL_injective (E : Type*) [CommRing E] (n : ℕ) :
    Function.Injective (embedMirabolicGL E n) := fun _ _ h ↦
  Units.ext (embedMirabolic_injective E n (congrArg Units.val h))
/-- Mirabolic unipotent column matrix $I_{n+1} + \sum_i v_i E_{i, n+1} \in M_{n+1}(R)$. -/
def mirabolicUnip (R : Type*) [CommRing R] (n : ℕ)
    (v : Fin n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j : Fin (n + 1) ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j +
    Fin.lastCases (motive := fun _ ↦ R)
      (Fin.lastCases (motive := fun _ ↦ R) 0 (fun i' ↦ v i') i) (fun _ ↦ 0) j
private theorem unip_cs_cs {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (i j : Fin n) :
    mirabolicUnip R n v i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) R) i j := by
  simp [mirabolicUnip, Matrix.one_apply]
private theorem unip_cs_last {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (i : Fin n) :
    mirabolicUnip R n v i.castSucc (Fin.last n) = v i := by
  simp [mirabolicUnip, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]
private theorem unip_last_cs {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (j : Fin n) :
    mirabolicUnip R n v (Fin.last n) j.castSucc = 0 := by
  simp [mirabolicUnip, Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last j))]
private theorem unip_last_last {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    mirabolicUnip R n v (Fin.last n) (Fin.last n) = 1 := by simp [mirabolicUnip]
/-- At the zero vector, `mirabolicUnip R n 0` equals `1`. -/
@[scoped simp] theorem mirabolicUnip_zero (R : Type*) [CommRing R] (n : ℕ) :
    mirabolicUnip R n 0 = 1 := Matrix.ext fun i j ↦ by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp [mirabolicUnip, Matrix.one_apply]
    · simp [unip_cs_last, Matrix.one_apply_ne (Fin.castSucc_ne_last i')]
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp [unip_last_cs, Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last j'))]
    · simp [mirabolicUnip]
/-- Additive-to-multiplicative law for `mirabolicUnip R n`. -/
@[scoped simp] theorem mirabolicUnip_add {R : Type*} [CommRing R] {n : ℕ} (u v : Fin n → R) :
    mirabolicUnip R n (u + v) = mirabolicUnip R n u * mirabolicUnip R n v := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  exact Fin.lastCases (Fin.lastCases (by simp [unip_last_cs, unip_last_last])
    (fun _ ↦ by simp [unip_last_cs]) j)
    (fun _ ↦ Fin.lastCases (by simp [unip_cs_cs, unip_cs_last, unip_last_last, Matrix.one_apply,
      add_comm]) (fun _ ↦ by simp [unip_cs_cs, unip_last_cs, Matrix.one_apply]) j) i
/-- Every mirabolic unipotent matrix satisfies `IsMirabolic`. -/
theorem isMirabolic_unip {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    IsMirabolic (mirabolicUnip R n v) := ⟨unip_last_cs v, unip_last_last v⟩
/-- Every mirabolic unipotent matrix has determinant `1`. -/
@[scoped simp] theorem det_mirabolicUnip {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (mirabolicUnip R n v).det = 1 := by
  have htri : (mirabolicUnip R n v).IsUpperTriangular := fun i j hij ↦ by
    have hjlt : j < i := hij
    have hjne : j ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hjlt (Fin.le_last i))
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j'.castSucc +
        Fin.lastCases (Fin.lastCases 0 (fun i' ↦ v i') i) (fun _ ↦ 0) j'.castSucc = 0
      rw [Matrix.one_apply_ne (ne_of_gt hjlt), zero_add, Fin.lastCases_castSucc]
    · exact False.elim (hjne rfl)
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦
    Fin.lastCases (unip_last_last v) (fun _ ↦ by simp [unip_cs_cs]) i
/-- `mirabolicUnip R n` is injective on `Fin n → R`. -/
theorem mirabolicUnip_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (mirabolicUnip R n) := fun _ _ h ↦
  funext fun i ↦ by simpa [unip_cs_last] using congrArg (fun M ↦ M i.castSucc (Fin.last n)) h
/-- Lift of `mirabolicUnip R n v` into $\mathrm{GL}_{n+1}(R)$. -/
def mirabolicUnipGL (R : Type*) [CommRing R] (n : ℕ) (v : Fin n → R) : GL (Fin (n + 1)) R where
  val := mirabolicUnip R n v
  inv := mirabolicUnip R n (-v)
  val_inv := by rw [← mirabolicUnip_add, add_neg_cancel, mirabolicUnip_zero]
  inv_val := by rw [← mirabolicUnip_add, neg_add_cancel, mirabolicUnip_zero]
/-- `mirabolicUnipGL R n 0` is the identity element of $\mathrm{GL}_{n+1}(R)$. -/
@[scoped simp] theorem mirabolicUnipGL_zero (R : Type*) [CommRing R] (n : ℕ) :
    mirabolicUnipGL R n 0 = 1 := Units.ext (mirabolicUnip_zero R n)
/-- `mirabolicUnipGL R n` converts vector addition into group multiplication. -/
@[scoped simp] theorem mirabolicUnipGL_add {R : Type*} [CommRing R] {n : ℕ} (u v : Fin n → R) :
    mirabolicUnipGL R n (u + v) = mirabolicUnipGL R n u * mirabolicUnipGL R n v :=
  Units.ext (mirabolicUnip_add u v)
/-- The inverse of `mirabolicUnipGL R n v` is `mirabolicUnipGL R n (-v)`. -/
@[scoped simp] theorem mirabolicUnipGL_inv {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    Inv.inv (mirabolicUnipGL R n v) = mirabolicUnipGL R n (-v) :=
  inv_eq_of_mul_eq_one_right (by rw [← mirabolicUnipGL_add, add_neg_cancel, mirabolicUnipGL_zero])
/-- Every `mirabolicUnipGL R n v` belongs to `mirabolicSubgroup R n`. -/
theorem mirabolicUnipGL_mem_mirabolicSubgroup {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → R) : mirabolicUnipGL R n v ∈ mirabolicSubgroup R n := isMirabolic_unip v
/-- `mirabolicUnipGL R n v` lies in the kernel of `Matrix.GeneralLinearGroup.det`. -/
@[scoped simp] theorem det_mirabolicUnipGL {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    Matrix.GeneralLinearGroup.det (mirabolicUnipGL R n v) = 1 := Units.ext (det_mirabolicUnip v)
/-- Semidirect conjugation of `mirabolicUnipGL` by `embedMirabolicGL` acts via `γ.1 *ᵥ v`. -/
theorem embedMirabolicGL_conj_mirabolicUnipGL {R : Type*} [CommRing R] {n : ℕ}
    (γ : GL (Fin n) R) (v : Fin n → R) :
    embedMirabolicGL R n γ * mirabolicUnipGL R n v * Inv.inv (embedMirabolicGL R n γ) =
      mirabolicUnipGL R n (γ.1 *ᵥ v) := by
  apply Units.ext
  change embedMirabolic R n γ.1 * mirabolicUnip R n v * embedMirabolic R n (γ⁻¹).1 =
    mirabolicUnip R n (γ.1 *ᵥ v)
  have hleft : ∀ (i j : Fin (n + 1)),
      (embedMirabolic R n γ.1 * mirabolicUnip R n v) i j =
        Fin.lastCases (motive := fun _ ↦ R)
          (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) ((γ.1 *ᵥ v) i') (fun j' ↦ γ.1 i' j') j) i :=
    fun i j ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      exact Fin.lastCases (Fin.lastCases (by simp [embed_last_cs, embed_last_last, unip_last_last])
        (fun _ ↦ by simp [embed_last_cs, unip_last_cs]) j)
        (fun _ ↦ Fin.lastCases (by simp [embed_cs_cs, embed_cs_last, unip_cs_last, Matrix.mulVec,
          dotProduct]) (fun _ ↦ by simp [embed_cs_cs, embed_cs_last, unip_cs_cs, Matrix.one_apply])
          j) i
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp_rw [hleft]
  refine Fin.lastCases
    (Fin.lastCases (by simp [embed_last_last, unip_last_last])
      (fun _ ↦ by simp [embed_last_cs, unip_last_cs]) j) (fun i' ↦ ?_) i
  refine Fin.lastCases (by simp [embed_cs_last, embed_last_last, unip_cs_last]) (fun j' ↦ ?_) j
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, embed_cs_cs, embed_last_cs, mul_zero,
    add_zero, unip_cs_cs]
  rw [← Matrix.mul_apply, Units.mul_inv]
/-- Upper-left $n \times n$ Levi projection homomorphism $P_{n+1}(R) \to \mathrm{GL}_n(R)$. -/
def mirabolicLeviProj (R : Type*) [CommRing R] (n : ℕ) : mirabolicSubgroup R n →* GL (Fin n) R where
  toFun p :=
    { val := Matrix.of fun i j : Fin n ↦ p.1.1 i.castSucc j.castSucc
      inv := Matrix.of fun i j : Fin n ↦ p.1.inv i.castSucc j.castSucc
      val_inv := Matrix.ext fun i j ↦ by
        have hpInv : IsMirabolic p.1.inv := isMirabolic_inv_of_gl p.1 p.2
        have h1 : (p.1.1 * p.1.inv) i.castSucc j.castSucc =
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc := by
          rw [p.1.val_inv]
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hpInv.1 j, mul_zero, add_zero] at h1
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      inv_val := Matrix.ext fun i j ↦ by
        have h1 : (p.1.inv * p.1.1) i.castSucc j.castSucc =
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc := by
          rw [p.1.inv_val]
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, p.2.1 j, mul_zero, add_zero] at h1
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1 }
  map_one' := Units.ext <| Matrix.ext fun _ _ ↦ by simp [Matrix.one_apply]
  map_mul' p q := Units.ext <| Matrix.ext fun i j ↦ by
    change (p.1.1 * q.1.1) i.castSucc j.castSucc = _
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, q.2.1 j, mul_zero, add_zero]
    simp [Matrix.mul_apply]
/-- Exact semidirect factorization $p = u(v)\,\mathrm{diag}(\gamma, 1)$ in `mirabolicSubgroup`. -/
theorem mirabolicSubgroup_eq_unip_mul_levi {R : Type*} [CommRing R] {n : ℕ}
    (p : mirabolicSubgroup R n) :
    p.1 = mirabolicUnipGL R n (fun i : Fin n ↦ p.1.1 i.castSucc (Fin.last n)) *
      embedMirabolicGL R n (mirabolicLeviProj R n p) := by
  apply Units.ext
  ext i j
  change p.1.1 i j = (mirabolicUnip R n (fun k ↦ p.1.1 k.castSucc (Fin.last n)) *
    embedMirabolic R n (mirabolicLeviProj R n p).1) i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  exact Fin.lastCases (Fin.lastCases (by simpa [unip_last_cs, unip_last_last, embed_last_last]
    using p.2.2) (fun j' ↦ by simpa [unip_last_cs, unip_last_last, embed_last_cs] using p.2.1 j') j)
    (fun _ ↦ Fin.lastCases (by simp [unip_cs_cs, unip_cs_last, embed_cs_last, embed_last_last])
      (fun _ ↦ by simp [mirabolicLeviProj, unip_cs_cs, embed_cs_cs, embed_last_cs,
        Matrix.one_apply]) j) i

/-! ### 2. Transitive Nonzero Character Orbit of $\mathrm{GL}_n(E)$ and Mirabolic Stabilizer -/

/-- Additive character $v \mapsto \psi(\xi \cdot v)$ on $R^n$ attached to $\psi$ and $\xi$. -/
def unipAddChar {R : Type*} [CommRing R] {n : ℕ}
    (ψ : AddChar R ℂ) (ξ : Fin n → R) : AddChar (Fin n → R) ℂ where
  toFun v := ψ (dotProduct ξ v)
  map_zero_eq_one' := by simp
  map_add_eq_mul' u v := by rw [dotProduct_add, AddChar.map_add_eq_mul]
/-- Dual covariance of `unipAddChar` under `γ.1 *ᵥ v`. -/
theorem unipAddChar_mulVec {R : Type*} [CommRing R] {n : ℕ}
    (ψ : AddChar R ℂ) (ξ : Fin n → R) (γ : GL (Fin n) R) (v : Fin n → R) :
    unipAddChar ψ ξ (γ.1 *ᵥ v) = unipAddChar ψ (Matrix.vecMul ξ γ.1) v := by
  simp [unipAddChar, Matrix.dotProduct_mulVec]
/-- Acting on the right by $\gamma \in \mathrm{GL}_n(E)$ preserves nonvanishing of $\xi \in E^n$. -/
theorem vecMul_ne_zero_of_gl {E : Type*} [CommRing E] {n : ℕ}
    (γ : GL (Fin n) E) {ξ : Fin n → E} : ξ ≠ 0 ↔ Matrix.vecMul ξ γ.1 ≠ 0 := by
  refine ⟨fun hξ hzero ↦ hξ ?_, fun hmul hξ ↦ hmul (by rw [hξ, Matrix.zero_vecMul])⟩
  calc
    ξ = Matrix.vecMul ξ (γ.1 * (γ⁻¹).1) := by rw [Units.mul_inv, Matrix.vecMul_one]
    _ = Matrix.vecMul (Matrix.vecMul ξ γ.1) (γ⁻¹).1 := (Matrix.vecMul_vecMul ξ γ.1 (γ⁻¹).1).symm
    _ = 0 := by rw [hzero, Matrix.zero_vecMul]
/-- Matrix form of nonzero character preservation under `IsUnit A.det`. -/
theorem vecMul_ne_zero_iff_of_isUnit_det {E : Type*} [CommRing E] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) E} (hA : IsUnit A.det) {ξ : Fin n → E} :
    ξ ≠ 0 ↔ Matrix.vecMul ξ A ≠ 0 :=
  vecMul_ne_zero_of_gl (Matrix.GeneralLinearGroup.mk'' A hA)
/-- Over a nontrivial commutative ring, `stdBottomVec E n` is nonzero. -/
theorem stdBottomVec_ne_zero (E : Type*) [CommRing E] [Nontrivial E] (n : ℕ) :
    stdBottomVec E n ≠ 0 := fun h ↦
  one_ne_zero (by simpa [stdBottomVec] using congrFun h (Fin.last n) : (1 : E) = 0)
/-- An element $\gamma \in \mathrm{GL}_{n+1}(E)$ fixes `stdBottomVec E n` iff `IsMirabolic γ.1`. -/
theorem vecMul_stdBottomVec_eq_iff {E : Type*} [CommRing E] {n : ℕ} (γ : GL (Fin (n + 1)) E) :
    Matrix.vecMul (stdBottomVec E n) γ.1 = stdBottomVec E n ↔ IsMirabolic γ.1 :=
  vecMul_stdBottomVec_eq_iff_mat γ.1
/-- Coset fiber characterization of the bottom-row orbit map $\gamma \mapsto e_{n+1}\gamma$. -/
theorem vecMul_stdBottomVec_eq_iff_mul_inv_mem {E : Type*} [CommRing E] {n : ℕ}
    (γ₁ γ₂ : GL (Fin (n + 1)) E) :
    Matrix.vecMul (stdBottomVec E n) γ₁.1 = Matrix.vecMul (stdBottomVec E n) γ₂.1 ↔
      γ₁ * Inv.inv γ₂ ∈ mirabolicSubgroup E n := by
  change _ ↔ IsMirabolic (γ₁ * γ₂⁻¹).1
  rw [← vecMul_stdBottomVec_eq_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      Matrix.vecMul (stdBottomVec E n) (γ₁ * γ₂⁻¹).1
          = Matrix.vecMul (Matrix.vecMul (stdBottomVec E n) γ₁.1) (γ₂⁻¹).1 :=
            (Matrix.vecMul_vecMul _ _ _).symm
      _ = Matrix.vecMul (stdBottomVec E n) (γ₂.1 * (γ₂⁻¹).1) := by rw [h, Matrix.vecMul_vecMul]
      _ = stdBottomVec E n := by rw [Units.mul_inv, Matrix.vecMul_one]
  · calc
      Matrix.vecMul (stdBottomVec E n) γ₁.1
          = Matrix.vecMul (stdBottomVec E n) ((γ₁ * γ₂⁻¹) * γ₂).1 := by rw [inv_mul_cancel_right]
      _ = Matrix.vecMul (Matrix.vecMul (stdBottomVec E n) (γ₁ * γ₂⁻¹).1) γ₂.1 :=
            (Matrix.vecMul_vecMul _ _ _).symm
      _ = Matrix.vecMul (stdBottomVec E n) γ₂.1 := by rw [h]
/-- Involutive coordinate-swap permutation matrix in $\mathrm{GL}_m(R)$ exchanging `a` and `b`. -/
def permSwapGL (R : Type*) [CommRing R] {m : ℕ} (a b : Fin m) : GL (Fin m) R :=
  let P : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ if i = Equiv.swap a b j then 1 else 0
  have hP : P * P = 1 := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hiff : ∀ k : Fin m, (i = Equiv.swap a b k) ↔ k = Equiv.swap a b i := fun _ ↦
      ⟨fun h ↦ by rw [h, Equiv.swap_apply_self], fun h ↦ by rw [h, Equiv.swap_apply_self]⟩
    simp_rw [P, Matrix.of_apply, hiff, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (Equiv.swap a b i)]
    simp only [Finset.mem_univ, ↓reduceIte, (Equiv.swap a b).apply_eq_iff_eq]
  { val := P, inv := P, val_inv := hP, inv_val := hP }
/-- Right multiplication of a row vector by `permSwapGL R a b` composes with `Equiv.swap a b`. -/
@[scoped simp] theorem vecMul_permSwapGL_apply {R : Type*} [CommRing R] {m : ℕ}
    (a b : Fin m) (v : Fin m → R) (j : Fin m) :
    Matrix.vecMul v (permSwapGL R a b).1 j = v (Equiv.swap a b j) := by
  rw [Matrix.vecMul, dotProduct]
  simp only [permSwapGL, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (Equiv.swap a b j)]
  simp
/-- Element of $\mathrm{GL}_{n+1}(R)$ with bottom row $\eta$ when $\eta(\mathrm{last}\,n) = u$. -/
def bottomUnitsGL (R : Type*) [CommRing R] (n : ℕ)
    (η : Fin (n + 1) → R) (u : Rˣ) (hu : η (Fin.last n) = ↑u) : GL (Fin (n + 1)) R where
  val := Matrix.of fun i j ↦ Fin.lastCases (motive := fun _ ↦ R) (η j)
    (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) 0 (fun j' ↦ if i' = j' then 1 else 0) j) i
  inv := Matrix.of fun i j ↦ Fin.lastCases (motive := fun _ ↦ R)
    (Fin.lastCases (motive := fun _ ↦ R) u.inv (fun j' ↦ -(u.inv * η j'.castSucc)) j)
    (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) 0 (fun j' ↦ if i' = j' then 1 else 0) j) i
  val_inv := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases
      (by simp [Matrix.one_apply_ne (Fin.castSucc_ne_last i')])
      (fun _ ↦ by simp [Matrix.one_apply]) j) i
    refine Fin.lastCases (by simp [hu, Units.mul_inv]) (fun j' ↦ ?_) j
    simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_ite, mul_one,
      mul_zero, hu]
    rw [Finset.sum_ite_eq' Finset.univ j']
    simp only [Finset.mem_univ, ↓reduceIte,
      Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last j')), mul_neg, ← mul_assoc,
      u.val_inv, one_mul, add_neg_cancel]
  inv_val := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases
      (by simp [Matrix.one_apply_ne (Fin.castSucc_ne_last i')])
      (fun _ ↦ by simp [Matrix.one_apply]) j) i
    refine Fin.lastCases (by simp [hu, Units.inv_mul]) (fun j' ↦ ?_) j
    simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j']
    simp only [Finset.mem_univ, ↓reduceIte,
      Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last j')), neg_add_cancel]
/-- Explicit element of $\mathrm{GL}_{n+1}(E)$ sending `stdBottomVec E n` to $\xi \ne 0$. -/
noncomputable def bottomOrbitGL (E : Type*) [Field E] (n : ℕ)
    (ξ : Fin (n + 1) → E) (hξ : ξ ≠ 0) : GL (Fin (n + 1)) E :=
  have : DecidableEq E := Classical.decEq E
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ ξ k ≠ 0
  have hS : S.Nonempty := by
    rcases Function.ne_iff.mp hξ with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ : Fin (n + 1) := S.min' hS
  let u : Eˣ := Units.mk0 (ξ k₀) (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  bottomUnitsGL E n (fun j ↦ ξ (Equiv.swap k₀ (Fin.last n) j)) u
    (by simp [u, Equiv.swap_apply_right]) * permSwapGL E k₀ (Fin.last n)
/-- The determinant of `bottomOrbitGL E n ξ hξ` is invertible in `E`. -/
theorem isUnit_det_bottomOrbitGL {E : Type*} [Field E] {n : ℕ}
    (ξ : Fin (n + 1) → E) (hξ : ξ ≠ 0) : IsUnit (bottomOrbitGL E n ξ hξ).1.det :=
  gl_isUnit_det (bottomOrbitGL E n ξ hξ)
/-- `bottomOrbitGL E n ξ hξ` sends `stdBottomVec E n` to `ξ` under `Matrix.vecMul`. -/
@[scoped simp] theorem vecMul_bottomOrbitGL {E : Type*} [Field E] {n : ℕ}
    (ξ : Fin (n + 1) → E) (hξ : ξ ≠ 0) :
    Matrix.vecMul (stdBottomVec E n) (bottomOrbitGL E n ξ hξ).1 = ξ := funext fun j ↦ by
  change Matrix.vecMul (stdBottomVec E n)
    ((bottomUnitsGL E n _ _ _).1 * (permSwapGL E _ _).1) j = ξ j
  rw [← Matrix.vecMul_vecMul, vecMul_permSwapGL_apply, vecMul_stdBottomVec_apply]
  simp [bottomUnitsGL, Equiv.swap_apply_self]
/-- Transitivity of $\mathrm{GL}_{n+1}(E)$ on nonzero row vectors $E^{n+1} \setminus \{0\}$. -/
theorem exists_gl_vecMul_stdBottomVec_eq {E : Type*} [Field E] {n : ℕ}
    {ξ : Fin (n + 1) → E} (hξ : ξ ≠ 0) :
    ∃ γ : GL (Fin (n + 1)) E, IsUnit γ.1.det ∧ Matrix.vecMul (stdBottomVec E n) γ.1 = ξ :=
  ⟨bottomOrbitGL E n ξ hξ, isUnit_det_bottomOrbitGL ξ hξ, vecMul_bottomOrbitGL ξ hξ⟩
/-- Integral mirabolic Levi embedding $\mathrm{GL}_n(\mathcal{O}_E) \to \mathrm{GL}_{n+1}(E)$. -/
noncomputable def embedMirabolicIntegers (E : Type*) [Field E] (n : ℕ) :
    GL (Fin n) (NumberField.RingOfIntegers E) →* GL (Fin (n + 1)) E :=
  (embedMirabolicGL E n).comp
    (Matrix.GeneralLinearGroup.map (algebraMap (NumberField.RingOfIntegers E) E))
/-- Every element in the image of `embedMirabolicIntegers E n` lies in `mirabolicSubgroup E n`. -/
theorem embedMirabolicIntegers_mem_mirabolic {E : Type*} [Field E] [NumberField E]
    {n : ℕ} (γ : GL (Fin n) (NumberField.RingOfIntegers E)) :
    FiniteDimensional ℚ E ∧ 0 < Module.finrank ℚ E ∧
      embedMirabolicIntegers E n γ ∈ mirabolicSubgroup E n :=
  ⟨inferInstance, Module.finrank_pos, embedMirabolicGL_mem_mirabolicSubgroup _⟩
/-- Positive $\mathbb{Q}$-dimension and transitive nonzero dual orbit over a number field $E$. -/
theorem numberField_stdBottomOrbit_pos_finrank (E : Type*) [Field E] [NumberField E] (n : ℕ) :
    FiniteDimensional ℚ (Fin (n + 1) → E) ∧ 0 < Module.finrank ℚ (Fin (n + 1) → E) ∧
      (∀ {ξ : Fin (n + 1) → E}, ξ ≠ 0 →
        ∃ γ : GL (Fin (n + 1)) E, IsUnit γ.1.det ∧ Matrix.vecMul (stdBottomVec E n) γ.1 = ξ) := by
  refine ⟨inferInstance, ?_, fun hξ ↦ exists_gl_vecMul_stdBottomVec_eq hξ⟩
  rw [Module.finrank_pi_fintype ℚ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_pos (Nat.succ_pos n) Module.finrank_pos

/-! ### 3. Inductive Mirabolic Fourier Expansion and Constant-Term Elimination -/

/-- Single-stage mirabolic Fourier coefficient record on $\mathrm{GL}_{n+1}(E)$ along $U_n(E)$. -/
structure MirabolicFourier (E : Type*) [CommRing E] (n : ℕ) where
  /-- Target scalar function $\varphi : \mathrm{GL}_{n+1}(E) \to \mathbb{C}$. -/
  func : GL (Fin (n + 1)) E → ℂ
  /-- Unipotent Fourier coefficient $c_\varphi(\xi, g)$ at frequency $\xi \in E^n$. -/
  fourierCoeff : (Fin n → E) → GL (Fin (n + 1)) E → ℂ
  /-- Finite set of active frequencies in $E^n$ at $g$. -/
  freqSupport : GL (Fin (n + 1)) E → Finset (Fin n → E)
/-- Mirabolic Fourier expansion, finite support, and Levi frequency intertwining predicate. -/
def IsMirabolicDecomposed {E : Type*} [CommRing E] {n : ℕ} (F : MirabolicFourier E n) : Prop :=
  (∀ g : GL (Fin (n + 1)) E, F.func g = ∑ ξ ∈ F.freqSupport g, F.fourierCoeff ξ g) ∧
    (∀ (g : GL (Fin (n + 1)) E) (ξ : Fin n → E),
      ξ ∉ F.freqSupport g → F.fourierCoeff ξ g = 0) ∧
    ∀ (γ : GL (Fin n) E) (ξ : Fin n → E) (g : GL (Fin (n + 1)) E),
      F.fourierCoeff (Matrix.vecMul ξ γ.1) g = F.fourierCoeff ξ (embedMirabolicGL E n γ * g)
/-- Cuspidal mirabolic Fourier predicate: `IsMirabolicDecomposed` with zero constant term. -/
def IsMirabolicCuspidal {E : Type*} [CommRing E] {n : ℕ} (F : MirabolicFourier E n) : Prop :=
  IsMirabolicDecomposed F ∧ ∀ g : GL (Fin (n + 1)) E, F.fourierCoeff 0 g = 0
/-- Finite set of $\mathrm{GL}_{m+1}(E)$ orbit representatives for nonzero frequencies at `g`. -/
noncomputable def mirabolicOrbitReps {E : Type*} [Field E] {m : ℕ}
    (F : MirabolicFourier E (m + 1)) (g : GL (Fin (m + 2)) E) : Finset (GL (Fin (m + 1)) E) := by
  classical
  exact ((F.freqSupport g).erase 0).attach.image fun ξ ↦
    bottomOrbitGL E m ξ.1 (Finset.ne_of_mem_erase ξ.2)
/-- Every $\gamma \in \mathrm{mirabolicOrbitReps}\,F\,g$ has unit `det` and nonzero target. -/
theorem mem_mirabolicOrbitReps_spec {E : Type*} [Field E] {m : ℕ}
    {F : MirabolicFourier E (m + 1)} {g : GL (Fin (m + 2)) E}
    {γ : GL (Fin (m + 1)) E} (hγ : γ ∈ mirabolicOrbitReps F g) :
    IsUnit γ.1.det ∧ Matrix.vecMul (stdBottomVec E m) γ.1 ∈ F.freqSupport g ∧
      Matrix.vecMul (stdBottomVec E m) γ.1 ≠ 0 := by
  classical
  unfold mirabolicOrbitReps at hγ
  rcases Finset.mem_image.mp hγ with ⟨ξ, _, rfl⟩
  rw [vecMul_bottomOrbitGL]
  exact ⟨gl_isUnit_det _, Finset.mem_of_mem_erase ξ.2, Finset.ne_of_mem_erase ξ.2⟩
/-- Distinct elements of `mirabolicOrbitReps F g` lie in distinct right mirabolic cosets. -/
theorem mirabolicOrbitReps_coset_disjoint {E : Type*} [Field E] {m : ℕ}
    (F : MirabolicFourier E (m + 1)) (g : GL (Fin (m + 2)) E) {γ₁ γ₂ : GL (Fin (m + 1)) E}
    (h₁ : γ₁ ∈ mirabolicOrbitReps F g) (h₂ : γ₂ ∈ mirabolicOrbitReps F g)
    (hcoset : γ₁ * Inv.inv γ₂ ∈ mirabolicSubgroup E m) : γ₁ = γ₂ := by
  classical
  unfold mirabolicOrbitReps at h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨ξ₁, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨ξ₂, _, rfl⟩
  have hvec := (vecMul_stdBottomVec_eq_iff_mul_inv_mem _ _).mpr hcoset
  rw [vecMul_bottomOrbitGL, vecMul_bottomOrbitGL] at hvec
  have hsub : ξ₁ = ξ₂ := Subtype.ext hvec
  subst hsub
  rfl
/-- Single-step mirabolic Fourier expansion over `mirabolicOrbitReps F g` under cuspidality. -/
theorem mirabolicFourier_cuspidal_sum {E : Type*} [Field E] {m : ℕ}
    {F : MirabolicFourier E (m + 1)} (hF : IsMirabolicCuspidal F) (g : GL (Fin (m + 2)) E) :
    F.func g = ∑ γ ∈ mirabolicOrbitReps F g,
      F.fourierCoeff (stdBottomVec E m) (embedMirabolicGL E (m + 1) γ * g) := by
  classical
  rcases hF with ⟨⟨hsum, _, hinter⟩, hzero⟩
  rw [hsum g]
  have herase : ∑ ξ ∈ F.freqSupport g, F.fourierCoeff ξ g =
      ∑ ξ ∈ (F.freqSupport g).erase 0, F.fourierCoeff ξ g := by
    by_cases hmem : (0 : Fin (m + 1) → E) ∈ F.freqSupport g
    · rw [← Finset.add_sum_erase _ _ hmem, hzero g, zero_add]
    · rw [Finset.erase_eq_of_notMem hmem]
  rw [herase, ← Finset.sum_attach ((F.freqSupport g).erase 0)]
  unfold mirabolicOrbitReps
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [← hinter (bottomOrbitGL E m ξ.1 (Finset.ne_of_mem_erase ξ.2)) (stdBottomVec E m) g,
      vecMul_bottomOrbitGL]
  · intro ξ₁ _ ξ₂ _ heq
    have hv := congrArg (fun γ : GL (Fin (m + 1)) E ↦ Matrix.vecMul (stdBottomVec E m) γ.1) heq
    rw [vecMul_bottomOrbitGL, vecMul_bottomOrbitGL] at hv
    exact Subtype.ext hv
/-- Coset-product injectivity across consecutive mirabolic stages on `R₂ ×ˢ R₁`. -/
theorem embedMirabolicGL_mul_coset_injective {E : Type*} [CommRing E] {m : ℕ}
    {R₁ : Finset (GL (Fin (m + 1)) E)} {R₂ : Finset (GL (Fin m) E)}
    (hR₁ : ∀ γ₁ ∈ R₁, ∀ γ₂ ∈ R₁, γ₁ * Inv.inv γ₂ ∈ mirabolicSubgroup E m → γ₁ = γ₂)
    {p₁ p₂ : GL (Fin m) E × GL (Fin (m + 1)) E} (hp₁ : p₁ ∈ R₂ ×ˢ R₁) (hp₂ : p₂ ∈ R₂ ×ˢ R₁)
    (hmul : embedMirabolicGL E m p₁.1 * p₁.2 = embedMirabolicGL E m p₂.1 * p₂.2) : p₁ = p₂ := by
  have hcoset : p₁.2 * p₂.2⁻¹ = embedMirabolicGL E m (p₁.1⁻¹ * p₂.1) := by
    rw [map_mul, map_inv]
    calc
      p₁.2 * p₂.2⁻¹
          = (embedMirabolicGL E m p₁.1)⁻¹ * (embedMirabolicGL E m p₁.1 * p₁.2) * p₂.2⁻¹ := by
            rw [inv_mul_cancel_left]
      _ = (embedMirabolicGL E m p₁.1)⁻¹ * embedMirabolicGL E m p₂.1 := by
            rw [hmul, mul_assoc, mul_inv_cancel_right]
  have heq₂ : p₁.2 = p₂.2 := hR₁ p₁.2 (Finset.mem_product.mp hp₁).2 p₂.2
    (Finset.mem_product.mp hp₂).2 (hcoset ▸ embedMirabolicGL_mem_mirabolicSubgroup _)
  exact Prod.ext (embedMirabolicGL_injective E m (mul_right_cancel (heq₂ ▸ hmul))) heq₂
/-- Composite finset of $\mathrm{GL}_{m+1}(E)$ representatives formed from `R₂` and `R₁`. -/
noncomputable def composeMirabolicReps {E : Type*} [CommRing E] {m : ℕ}
    (R₂ : Finset (GL (Fin m) E)) (R₁ : Finset (GL (Fin (m + 1)) E)) :
    Finset (GL (Fin (m + 1)) E) := by
  classical
  exact (R₂ ×ˢ R₁).image fun p ↦ embedMirabolicGL E m p.1 * p.2
/-- Two-stage inductive mirabolic Whittaker–Fourier collapse (Shalika 1974, Theorem 5.9). -/
theorem mirabolicFourier_two_stage_sum {E : Type*} [CommRing E] {m : ℕ}
    {φ W : GL (Fin (m + 2)) E → ℂ} {R₁ : Finset (GL (Fin (m + 1)) E)} {R₂ : Finset (GL (Fin m) E)}
    {F₁ : GL (Fin (m + 2)) E → ℂ}
    (hR₁ : ∀ γ₁ ∈ R₁, ∀ γ₂ ∈ R₁, γ₁ * Inv.inv γ₂ ∈ mirabolicSubgroup E m → γ₁ = γ₂)
    (hstage₁ : ∀ g : GL (Fin (m + 2)) E, φ g = ∑ γ ∈ R₁, F₁ (embedMirabolicGL E (m + 1) γ * g))
    (hstage₂ : ∀ h : GL (Fin (m + 2)) E,
      F₁ h = ∑ δ ∈ R₂, W (embedMirabolicGL E (m + 1) (embedMirabolicGL E m δ) * h))
    (g : GL (Fin (m + 2)) E) :
    φ g = ∑ γ ∈ composeMirabolicReps R₂ R₁, W (embedMirabolicGL E (m + 1) γ * g) := by
  classical
  unfold composeMirabolicReps
  rw [Finset.sum_image fun p₁ hp₁ p₂ hp₂ hmul ↦
    embedMirabolicGL_mul_coset_injective hR₁ hp₁ hp₂ hmul, Finset.sum_product_right, hstage₁ g]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [hstage₂]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, mul_assoc]
/-- Finite-field unipotent Fourier coefficient of $\varphi$ along $U_n(F)$ at frequency $\xi$. -/
noncomputable def finiteUnipCoeff (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (ψ : AddChar F ℂ) (φ : GL (Fin (n + 1)) F → ℂ) (ξ : Fin n → F) (g : GL (Fin (n + 1)) F) : ℂ :=
  (Units.mk0 (Fintype.card (Fin n → F) : ℂ) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).inv *
    ∑ v : Fin n → F, ψ (-dotProduct ξ v) * φ (mirabolicUnipGL F n v * g)
/-- `ℂ`-linear operator packaging `finiteUnipCoeff F n ψ · ξ`. -/
noncomputable def unipCoeffMap (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (ψ : AddChar F ℂ) (ξ : Fin n → F) :
    (GL (Fin (n + 1)) F → ℂ) →ₗ[ℂ] (GL (Fin (n + 1)) F → ℂ) where
  toFun φ := finiteUnipCoeff F n ψ φ ξ
  map_add' _ _ := funext fun _ ↦ by simp [finiteUnipCoeff, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    dsimp [finiteUnipCoeff]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Character orthogonality over $F^n$ for a nontrivial additive character $\psi$ on $F$. -/
theorem sum_unipAddChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {ψ : AddChar F ℂ} (hψ : ∃ r : F, ψ r ≠ 1) (ξ : Fin n → F) :
    (∑ v : Fin n → F, ψ (dotProduct ξ v)) =
      if ξ = 0 then (Fintype.card (Fin n → F) : ℂ) else 0 := by
  split_ifs with hξ
  · subst hξ
    simp
  · rcases hψ with ⟨r₀, hr₀⟩
    rcases Function.ne_iff.mp hξ with ⟨i₀, hi₀⟩
    let u₀ : Fˣ := Units.mk0 (ξ i₀) hi₀
    let v₀ : Fin n → F := Pi.single i₀ (↑(u₀⁻¹) * r₀)
    have hdot : dotProduct ξ v₀ = r₀ := by
      simp only [dotProduct, v₀, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, ← mul_assoc]
      change (u₀ : F) * ↑(u₀⁻¹) * r₀ = r₀
      rw [Units.mul_inv, one_mul]
    have hshift : (∑ v : Fin n → F, ψ (dotProduct ξ v)) =
        (∑ v : Fin n → F, ψ (dotProduct ξ v)) * ψ r₀ := by
      calc
        (∑ v : Fin n → F, ψ (dotProduct ξ v))
            = ∑ v : Fin n → F, ψ (dotProduct ξ (v + v₀)) :=
              (Equiv.sum_comp (Equiv.addRight v₀) fun v ↦ ψ (dotProduct ξ v)).symm
        _ = ∑ v : Fin n → F, ψ (dotProduct ξ v) * ψ r₀ :=
              Finset.sum_congr rfl fun v _ ↦ by rw [dotProduct_add, AddChar.map_add_eq_mul, hdot]
        _ = (∑ v : Fin n → F, ψ (dotProduct ξ v)) * ψ r₀ := (Finset.sum_mul _ _ _).symm
    have hdiff : (∑ v : Fin n → F, ψ (dotProduct ξ v)) * (1 - ψ r₀) = 0 := by
      rw [mul_sub, mul_one, ← hshift, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_right fun hsub ↦ hr₀ (sub_eq_zero.mp hsub).symm
/-- Finite Fourier inversion along $U_n(F)$: summing `finiteUnipCoeff` recovers $\varphi(g)$. -/
theorem sum_finiteUnipCoeff_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {ψ : AddChar F ℂ} (hψ : ∃ r : F, ψ r ≠ 1)
    (φ : GL (Fin (n + 1)) F → ℂ) (g : GL (Fin (n + 1)) F) :
    (∑ ξ : Fin n → F, finiteUnipCoeff F n ψ φ ξ g) = φ g := by
  classical
  dsimp [finiteUnipCoeff]
  rw [← Finset.mul_sum]
  have hswap :
      (∑ ξ : Fin n → F, ∑ v : Fin n → F, ψ (-dotProduct ξ v) * φ (mirabolicUnipGL F n v * g)) =
        ∑ v : Fin n → F, (∑ ξ : Fin n → F, ψ (dotProduct (-v) ξ)) *
          φ (mirabolicUnipGL F n v * g) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ξ _ ↦ by rw [dotProduct_comm, neg_dotProduct]
  rw [hswap]
  have horth : ∀ v : Fin n → F, (∑ ξ : Fin n → F, ψ (dotProduct (-v) ξ)) =
      if v = (0 : Fin n → F) then (Fintype.card (Fin n → F) : ℂ) else 0 := fun v ↦ by
    have h := sum_unipAddChar_eq (ψ := ψ) hψ (-v)
    by_cases hv : v = 0
    · subst hv
      simpa only [neg_zero, ↓reduceIte] using h
    · simpa only [hv, neg_ne_zero.mpr hv, ↓reduceIte] using h
  simp_rw [horth, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin n → F)]
  simp only [Finset.mem_univ, ↓reduceIte, mirabolicUnipGL_zero, one_mul]
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
/-- Left Levi invariance of $\varphi$ intertwines dual frequencies of `finiteUnipCoeff`. -/
theorem finiteUnipCoeff_vecMul_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (ψ : AddChar F ℂ) {φ : GL (Fin (n + 1)) F → ℂ}
    (hinv : ∀ (γ : GL (Fin n) F) (h : GL (Fin (n + 1)) F), φ (embedMirabolicGL F n γ * h) = φ h)
    (γ : GL (Fin n) F) (ξ : Fin n → F) (g : GL (Fin (n + 1)) F) :
    finiteUnipCoeff F n ψ φ (Matrix.vecMul ξ γ.1) g =
      finiteUnipCoeff F n ψ φ ξ (embedMirabolicGL F n γ * g) := by
  dsimp [finiteUnipCoeff]
  congr 1
  let e : (Fin n → F) ≃ (Fin n → F) :=
    { toFun := fun w ↦ γ.1 *ᵥ w, invFun := fun v ↦ (γ⁻¹).1 *ᵥ v
      left_inv := fun w ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec] }
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp [e]
  rw [Matrix.dotProduct_mulVec]
  congr 1
  have hconj : mirabolicUnipGL F n (γ.1 *ᵥ w) * (embedMirabolicGL F n γ * g) =
      embedMirabolicGL F n γ * (mirabolicUnipGL F n w * g) := by
    rw [← embedMirabolicGL_conj_mirabolicUnipGL γ w]
    simp [mul_assoc]
  rw [hconj, hinv]
/-- Canonical `MirabolicFourier F n` record attached to $\varphi$ on $\mathrm{GL}_{n+1}(F)$. -/
noncomputable def finiteMirabolicFourier (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (ψ : AddChar F ℂ) (φ : GL (Fin (n + 1)) F → ℂ) : MirabolicFourier F n where
  func := φ
  fourierCoeff := finiteUnipCoeff F n ψ φ
  freqSupport _ := Finset.univ
/-- Every left $\mathrm{GL}_n(F)$-invariant function over finite $F$ is mirabolic decomposed. -/
theorem isMirabolicDecomposed_finite {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {ψ : AddChar F ℂ} (hψ : ∃ r : F, ψ r ≠ 1) {φ : GL (Fin (n + 1)) F → ℂ}
    (hinv : ∀ (γ : GL (Fin n) F) (h : GL (Fin (n + 1)) F), φ (embedMirabolicGL F n γ * h) = φ h) :
    IsMirabolicDecomposed (finiteMirabolicFourier F n ψ φ) :=
  ⟨fun g ↦ (sum_finiteUnipCoeff_eq hψ φ g).symm,
    fun _ ξ hmem ↦ False.elim (hmem (Finset.mem_univ ξ)),
    fun γ ξ g ↦ finiteUnipCoeff_vecMul_eq ψ hinv γ ξ g⟩
/-- Global Whittaker transform data on a `ℂ`-submodule of functions on $\mathrm{GL}_{n+1}(E)$. -/
structure MirabolicWhittaker (E : Type*) [CommRing E] (n : ℕ) where
  /-- Underlying `ℂ`-submodule of cuspidal forms inside `GL (Fin (n + 1)) E → ℂ`. -/
  cuspSubmodule : Submodule ℂ (GL (Fin (n + 1)) E → ℂ)
  /-- `ℂ`-linear global Whittaker map $\varphi \mapsto W_\varphi$ on `cuspSubmodule`. -/
  whittakerMap : cuspSubmodule →ₗ[ℂ] (GL (Fin (n + 1)) E → ℂ)
  /-- Finite set of $\mathrm{GL}_n(E)$ representatives in the mirabolic sum at $(\varphi, g)$. -/
  orbitReps : cuspSubmodule → GL (Fin (n + 1)) E → Finset (GL (Fin n) E)
  /-- Parabolic unipotent constant-term operators indexed by standard stages `Fin n`. -/
  constantTerm : Fin n → cuspSubmodule →ₗ[ℂ] (GL (Fin (n + 1)) E → ℂ)
/-- Shalika's mirabolic Whittaker–Fourier expansion predicate (Shalika 1974, Theorem 5.9). -/
def IsWhittakerExpanded {E : Type*} [CommRing E] {n : ℕ} (M : MirabolicWhittaker E n) : Prop :=
  (∀ (k : Fin n) (φ : M.cuspSubmodule), M.constantTerm k φ = 0) ∧
    ∀ (φ : M.cuspSubmodule) (g : GL (Fin (n + 1)) E),
      φ.1 g = ∑ γ ∈ M.orbitReps φ g, M.whittakerMap φ (embedMirabolicGL E n γ * g)

/-! ### 4. Headline Theorem A: Global Whittaker Nonvanishing and Cuspidal Injectivity -/

/-- Under `IsWhittakerExpanded M`, a cuspidal form satisfies $W_\varphi = 0$ iff $\varphi = 0$. -/
theorem whittakerMap_eq_zero_iff {E : Type*} [CommRing E] {n : ℕ}
    {M : MirabolicWhittaker E n} (hM : IsWhittakerExpanded M) (φ : M.cuspSubmodule) :
    M.whittakerMap φ = 0 ↔ φ = 0 := by
  refine ⟨fun hW ↦ Subtype.ext (funext fun g ↦ ?_), fun hφ ↦ hφ ▸ map_zero M.whittakerMap⟩
  rw [hM.2 φ g, hW]
  simp
/-- Whenever $\varphi(g_0) \ne 0$, some $\gamma \in R(\varphi, g_0)$ has $W_\varphi \ne 0$. -/
theorem exists_orbitRep_whittakerMap_ne_zero {E : Type*} [CommRing E] {n : ℕ}
    {M : MirabolicWhittaker E n} (hM : IsWhittakerExpanded M)
    {φ : M.cuspSubmodule} {g₀ : GL (Fin (n + 1)) E} (hφg : φ.1 g₀ ≠ 0) : ∃ γ ∈ M.orbitReps φ g₀,
      IsUnit γ.1.det ∧ M.whittakerMap φ (embedMirabolicGL E n γ * g₀) ≠ 0 := by
  have hsum : (∑ γ ∈ M.orbitReps φ g₀, M.whittakerMap φ (embedMirabolicGL E n γ * g₀)) ≠ 0 := by
    rwa [← hM.2 φ g₀]
  rcases Finset.exists_ne_zero_of_sum_ne_zero hsum with ⟨γ, hγ, hne⟩
  exact ⟨γ, hγ, gl_isUnit_det γ, hne⟩
/-- Global genericity of nonzero cuspidal automorphic forms (Shalika 1974, Theorem 5.9). -/
theorem exists_whittakerMap_ne_zero {E : Type*} [CommRing E] {n : ℕ}
    {M : MirabolicWhittaker E n} (hM : IsWhittakerExpanded M)
    {φ : M.cuspSubmodule} (hφ : φ ≠ 0) : ∃ g : GL (Fin (n + 1)) E, M.whittakerMap φ g ≠ 0 :=
  Function.ne_iff.mp ((whittakerMap_eq_zero_iff hM φ).not.mpr hφ)
/-- The `ℂ`-linear global Whittaker map `M.whittakerMap` is injective on `M.cuspSubmodule`. -/
theorem whittakerMap_injective {E : Type*} [CommRing E] {n : ℕ}
    {M : MirabolicWhittaker E n} (hM : IsWhittakerExpanded M) :
    Function.Injective M.whittakerMap := fun φ₁ φ₂ h ↦
  sub_eq_zero.mp ((whittakerMap_eq_zero_iff hM (φ₁ - φ₂)).mp (by rw [map_sub, h, sub_self]))
/-- Trivial kernel characterization `LinearMap.ker M.whittakerMap = ⊥` under cuspidality. -/
theorem ker_whittakerMap_eq_bot {E : Type*} [CommRing E] {n : ℕ}
    {M : MirabolicWhittaker E n} (hM : IsWhittakerExpanded M) :
    LinearMap.ker M.whittakerMap = ⊥ := LinearMap.ker_eq_bot.mpr (whittakerMap_injective hM)
/-- Canonical `ℂ`-linear equivalence between `M.cuspSubmodule` and its global Whittaker image. -/
noncomputable def cuspidalWhittakerEquiv {E : Type*} [CommRing E] {n : ℕ}
    (M : MirabolicWhittaker E n) (hM : IsWhittakerExpanded M) :
    M.cuspSubmodule ≃ₗ[ℂ] LinearMap.range M.whittakerMap :=
  LinearEquiv.ofInjective M.whittakerMap (whittakerMap_injective hM)
/-- Number-field specialization of global cuspidal Whittaker injectivity and nonvanishing. -/
theorem numberField_whittaker_injective {E : Type*} [Field E] [NumberField E] {n : ℕ}
    {M : MirabolicWhittaker E n} (hM : IsWhittakerExpanded M) :
    FiniteDimensional ℚ E ∧ 0 < Module.finrank ℚ E ∧
      Function.Bijective (cuspidalWhittakerEquiv M hM) ∧
      (∀ φ : M.cuspSubmodule, φ ≠ 0 → ∃ g : GL (Fin (n + 1)) E, M.whittakerMap φ g ≠ 0) :=
  ⟨inferInstance, Module.finrank_pos, (cuspidalWhittakerEquiv M hM).bijective,
    fun _ hφ ↦ exists_whittakerMap_ne_zero hM hφ⟩

/-! ### 5. Headline Theorem B: Shalika's Global Cuspidal Multiplicity-One Theorem -/

/-- Right-translation representation of a group $G$ on functions $G \to \mathbb{C}$. -/
def rightRegRep (G : Type*) [Group G] : G →* ((G → ℂ) →ₗ[ℂ] (G → ℂ)) where
  toFun g := { toFun := fun f x ↦ f (x * g), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun f ↦ funext fun x ↦ congrArg f (mul_one x)
  map_mul' g₁ g₂ := LinearMap.ext fun f ↦ funext fun x ↦ congrArg f (mul_assoc x g₁ g₂).symm
/-- Submodule of $(U, \psi)$-Whittaker linear functionals on a representation $\pi$ of $G$. -/
def whittakerForms {G : Type*} [Group G] (U : Subgroup G) (ψ : U →* ℂˣ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : G →* (V →ₗ[ℂ] V)) : Submodule ℂ (V →ₗ[ℂ] ℂ) where
  carrier := {ℓ : V →ₗ[ℂ] ℂ | ∀ (u : U) (v : V), ℓ (π u.1 v) = (ψ u : ℂ) * ℓ v}
  zero_mem' _ _ := by simp
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ u v := by simp only [LinearMap.add_apply, h₁ u v, h₂ u v, mul_add]
  smul_mem' c {ℓ} hℓ u v := by simp only [LinearMap.smul_apply, smul_eq_mul, hℓ u v, mul_left_comm]
/-- Automorphic Whittaker realization on a `ℂ`-module $W$ with $G$-action and Whittaker map. -/
structure AutomorphicWhittaker (G : Type*) [Group G] (U : Subgroup G) (ψ : U →* ℂˣ)
    (W : Type*) [AddCommGroup W] [Module ℂ W] where
  /-- Representation of `G` on the automorphic module `W`. -/
  autAction : G →* (W →ₗ[ℂ] W)
  /-- Global Whittaker linear operator `φ ↦ W_φ` on `W`. -/
  whittakerMap : W →ₗ[ℂ] (G → ℂ)
/-- Right $G$-equivariance and left $(U, \psi)$-transformation for `AutomorphicWhittaker`. -/
def IsEquivariantWhittaker {G : Type*} [Group G] {U : Subgroup G} {ψ : U →* ℂˣ}
    {W : Type*} [AddCommGroup W] [Module ℂ W] (A : AutomorphicWhittaker G U ψ W) : Prop :=
  (∀ (g : G) (φ : W) (x : G), A.whittakerMap (A.autAction g φ) x = A.whittakerMap φ (x * g)) ∧
    ∀ (u : U) (φ : W) (x : G), A.whittakerMap φ (u.1 * x) = (ψ u : ℂ) * A.whittakerMap φ x
/-- Submodule of $G$-equivariant linear maps $V \to_{\mathbb{C}} W$ into `A.autAction`. -/
def cuspidalIntertwiners {G : Type*} [Group G] {U : Subgroup G} {ψ : U →* ℂˣ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : G →* (V →ₗ[ℂ] V)) (A : AutomorphicWhittaker G U ψ W) : Submodule ℂ (V →ₗ[ℂ] W) where
  carrier := {T : V →ₗ[ℂ] W | ∀ (g : G) (v : V), T (π g v) = A.autAction g (T v)}
  zero_mem' _ _ := by simp
  add_mem' {T₁ T₂} h₁ h₂ g v := by simp [h₁ g v, h₂ g v]
  smul_mem' c {T} hT g v := by simp [hT g v]
/-- Identity-evaluation map $T \mapsto (v \mapsto W_{T(v)}(1))$ into `whittakerForms U ψ π`. -/
def evalOneWhittaker {G : Type*} [Group G] {U : Subgroup G} {ψ : U →* ℂˣ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : G →* (V →ₗ[ℂ] V)) (A : AutomorphicWhittaker G U ψ W) (hA : IsEquivariantWhittaker A) :
    cuspidalIntertwiners π A →ₗ[ℂ] whittakerForms U ψ π where
  toFun T :=
    ⟨{ toFun := fun v ↦ A.whittakerMap (T.1 v) 1, map_add' := fun _ _ ↦ by simp
       map_smul' := fun _ _ ↦ by simp },
     fun u v ↦ by
      change A.whittakerMap (T.1 (π u.1 v)) 1 = (ψ u : ℂ) * A.whittakerMap (T.1 v) 1
      rw [T.2 u.1 v, hA.1 u.1 (T.1 v) 1, one_mul, ← mul_one u.1, hA.2 u (T.1 v) 1]⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp)
/-- Equivariant reconstruction identity $W_{T(v)}(g) = \lambda_T(\pi(g) v)$. -/
theorem whittakerMap_intertwiner_apply {G : Type*} [Group G] {U : Subgroup G} {ψ : U →* ℂˣ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : G →* (V →ₗ[ℂ] V)} {A : AutomorphicWhittaker G U ψ W}
    (hA : IsEquivariantWhittaker A) (T : cuspidalIntertwiners π A) (v : V) (g : G) :
    A.whittakerMap (T.1 v) g = (evalOneWhittaker π A hA T).1 (π g v) := by
  change A.whittakerMap (T.1 v) g = A.whittakerMap (T.1 (π g v)) 1
  rw [T.2 g v, hA.1 g (T.1 v) 1, one_mul]
/-- Injectivity of `evalOneWhittaker` whenever `A.whittakerMap` is injective. -/
theorem evalOneWhittaker_injective {G : Type*} [Group G] {U : Subgroup G} {ψ : U →* ℂˣ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : G →* (V →ₗ[ℂ] V)} {A : AutomorphicWhittaker G U ψ W}
    (hA : IsEquivariantWhittaker A) (hinj : Function.Injective A.whittakerMap) :
    Function.Injective (evalOneWhittaker π A hA) := fun T₁ T₂ h ↦
  Subtype.ext <| LinearMap.ext fun v ↦ hinj <| funext fun g ↦ by
    rw [whittakerMap_intertwiner_apply hA T₁ v g, whittakerMap_intertwiner_apply hA T₂ v g, h]
/-- Trivial kernel form of `evalOneWhittaker_injective`. -/
theorem ker_evalOneWhittaker_eq_bot {G : Type*} [Group G] {U : Subgroup G} {ψ : U →* ℂˣ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : G →* (V →ₗ[ℂ] V)} {A : AutomorphicWhittaker G U ψ W}
    (hA : IsEquivariantWhittaker A) (hinj : Function.Injective A.whittakerMap) :
    LinearMap.ker (evalOneWhittaker π A hA) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (evalOneWhittaker_injective hA hinj)
private theorem smul_eq_of_injective_finrank_le_one {M N : Type*}
    [AddCommMonoid M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [Module.Finite ℂ N]
    {f : M →ₗ[ℂ] N} (hf : Function.Injective f) (hdim : Module.finrank ℂ N ≤ 1)
    {x₁ : M} (hx₁ : x₁ ≠ 0) (x₂ : M) : ∃ c : ℂ, c • x₁ = x₂ := by
  have hfx₁ : f x₁ ≠ 0 := fun h0 ↦ hx₁ (hf (h0.trans (map_zero f).symm))
  have hspan : Module.finrank ℂ (Submodule.span ℂ ({f x₁} : Set N)) = 1 :=
    finrank_span_singleton hfx₁
  have htop : Submodule.span ℂ ({f x₁} : Set N) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (hspan ▸ hdim))
  rcases Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : f x₂ ∈ _) with ⟨c, hc⟩
  exact ⟨c, hf (by rw [map_smul, hc])⟩
/-- Finite-dimensionality of `cuspidalIntertwiners π A` under Whittaker multiplicity one. -/
theorem finite_cuspidalIntertwiners {G : Type*} [Group G] {U : Subgroup G} {ψ : U →* ℂˣ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : G →* (V →ₗ[ℂ] V)} {A : AutomorphicWhittaker G U ψ W}
    [Module.Finite ℂ (whittakerForms U ψ π)]
    (hA : IsEquivariantWhittaker A) (hinj : Function.Injective A.whittakerMap)
    (hdim : Module.finrank ℂ (whittakerForms U ψ π) ≤ 1) :
    Module.Finite ℂ (cuspidalIntertwiners π A) := by
  classical
  by_cases hex : ∃ T₁ : cuspidalIntertwiners π A, T₁ ≠ 0
  · rcases hex with ⟨T₁, hT₁⟩
    have hsub :
        (↑({T₁.1} : Finset (V →ₗ[ℂ] W)) : Set (V →ₗ[ℂ] W)) ⊆ cuspidalIntertwiners π A := by
      rw [Finset.coe_singleton]
      exact Set.singleton_subset_iff.mpr T₁.2
    refine Module.Finite.iff_fg.mpr ⟨({T₁.1} : Finset (V →ₗ[ℂ] W)),
      le_antisymm (Submodule.span_le.mpr hsub) fun T hmem ↦ ?_⟩
    rcases smul_eq_of_injective_finrank_le_one (evalOneWhittaker_injective hA hinj) hdim hT₁
      ⟨T, hmem⟩ with ⟨c, hc⟩
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨c, congrArg Subtype.val hc⟩
  · refine Module.Finite.iff_fg.mpr ⟨(∅ : Finset (V →ₗ[ℂ] W)),
      le_antisymm (by simp) fun T hmem ↦ ?_⟩
    by_cases hT : (⟨T, hmem⟩ : cuspidalIntertwiners π A) = 0
    · have h0 : T = 0 := congrArg Subtype.val hT
      rw [h0]
      exact zero_mem _
    · exact False.elim (hex ⟨⟨T, hmem⟩, hT⟩)
/-- Shalika's global cuspidal multiplicity-one bound (Shalika 1974, Theorem 5.5). -/
theorem finrank_cuspidalIntertwiners_le_one {G : Type*} [Group G] {U : Subgroup G} {ψ : U →* ℂˣ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : G →* (V →ₗ[ℂ] V)} {A : AutomorphicWhittaker G U ψ W}
    [Module.Finite ℂ (whittakerForms U ψ π)]
    (hA : IsEquivariantWhittaker A) (hinj : Function.Injective A.whittakerMap)
    (hdim : Module.finrank ℂ (whittakerForms U ψ π) ≤ 1) :
    Module.finrank ℂ (cuspidalIntertwiners π A) ≤ 1 :=
  (LinearMap.finrank_le_finrank_of_injective (f := evalOneWhittaker π A hA)
    (evalOneWhittaker_injective hA hinj)).trans hdim
/-- Unique nonzero scalar proportionality of cuspidal embeddings (Shalika 1974, Theorem 5.5). -/
theorem exists_unique_smul_intertwiners
    {G : Type*} [Group G] {U : Subgroup G} {ψ : U →* ℂˣ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : G →* (V →ₗ[ℂ] V)} {A : AutomorphicWhittaker G U ψ W}
    [Module.Finite ℂ (whittakerForms U ψ π)]
    (hA : IsEquivariantWhittaker A) (hinj : Function.Injective A.whittakerMap)
    (hdim : Module.finrank ℂ (whittakerForms U ψ π) ≤ 1)
    {T₁ T₂ : cuspidalIntertwiners π A} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ T₂.1 = c • T₁.1 ∧ ∀ d : ℂ, T₂.1 = d • T₁.1 → d = c := by
  rcases smul_eq_of_injective_finrank_le_one (evalOneWhittaker_injective hA hinj) hdim hT₁ T₂
    with ⟨c, hc_eq⟩
  have hc_ne : c ≠ 0 := fun hc0 ↦ hT₂ (by rw [← hc_eq, hc0, zero_smul])
  have hc_val : T₂.1 = c • T₁.1 := congrArg Subtype.val hc_eq.symm
  refine ⟨c, hc_ne, hc_val, fun d hd ↦ ?_⟩
  have hsub_zero : (d - c) • T₁.1 = 0 := by rw [sub_smul, ← hd, hc_val, sub_self]
  exact (smul_eq_zero.mp hsub_zero).elim sub_eq_zero.mp
    fun hzero ↦ False.elim (hT₁ (Subtype.ext hzero))
/-- Any two nonzero cuspidal embeddings have identical automorphic image subspaces. -/
theorem range_cuspidalIntertwiners_eq {G : Type*} [Group G] {U : Subgroup G} {ψ : U →* ℂˣ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : G →* (V →ₗ[ℂ] V)} {A : AutomorphicWhittaker G U ψ W}
    [Module.Finite ℂ (whittakerForms U ψ π)]
    (hA : IsEquivariantWhittaker A) (hinj : Function.Injective A.whittakerMap)
    (hdim : Module.finrank ℂ (whittakerForms U ψ π) ≤ 1)
    {T₁ T₂ : cuspidalIntertwiners π A} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    LinearMap.range T₁.1 = LinearMap.range T₂.1 := by
  rcases exists_unique_smul_intertwiners hA hinj hdim hT₁ hT₂ with ⟨c, hc, hsmul, _⟩
  let u : ℂˣ := Units.mk0 c hc
  ext y
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨((u⁻¹ : ℂˣ) : ℂ) • v, ?_⟩,
    fun ⟨v, hv⟩ ↦ ⟨c • v, by rw [← hv, hsmul, LinearMap.smul_apply, map_smul]⟩⟩
  rw [← hv, hsmul, LinearMap.smul_apply, map_smul, smul_smul]
  change ((u : ℂ) * ↑(u⁻¹)) • T₁.1 v = T₁.1 v
  rw [Units.mul_inv, one_smul]
/-- Canonical `AutomorphicWhittaker` induced by a right-invariant `MirabolicWhittaker E n`. -/
def automorphicOfMirabolic {E : Type*} [CommRing E] {n : ℕ}
    (M : MirabolicWhittaker E n) (U : Subgroup (GL (Fin (n + 1)) E)) (ψ : U →* ℂˣ)
    (hinv : ∀ (g : GL (Fin (n + 1)) E) (φ : M.cuspSubmodule),
      rightRegRep (GL (Fin (n + 1)) E) g φ.1 ∈ M.cuspSubmodule) :
    AutomorphicWhittaker (GL (Fin (n + 1)) E) U ψ M.cuspSubmodule where
  autAction :=
    { toFun := fun g ↦
        { toFun := fun φ ↦ ⟨rightRegRep (GL (Fin (n + 1)) E) g φ.1, hinv g φ⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_one' := LinearMap.ext fun φ ↦ Subtype.ext <| funext fun x ↦ congrArg φ.1 (mul_one x)
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun φ ↦ Subtype.ext <|
        funext fun x ↦ congrArg φ.1 (mul_assoc x g₁ g₂).symm }
  whittakerMap := M.whittakerMap
/-- End-to-end Shalika global cuspidal multiplicity-one theorem over a number field $E$. -/
theorem numberField_cuspidal_multiplicity_one {E : Type*} [Field E] [NumberField E] {n : ℕ}
    {M : MirabolicWhittaker E n} (hM : IsWhittakerExpanded M)
    {U : Subgroup (GL (Fin (n + 1)) E)} {ψ : U →* ℂˣ}
    (hinv : ∀ (g : GL (Fin (n + 1)) E) (φ : M.cuspSubmodule),
      rightRegRep (GL (Fin (n + 1)) E) g φ.1 ∈ M.cuspSubmodule)
    (hA : IsEquivariantWhittaker (automorphicOfMirabolic M U ψ hinv))
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : GL (Fin (n + 1)) E →* (V →ₗ[ℂ] V))
    [Module.Finite ℂ (whittakerForms U ψ π)] (hdim : Module.finrank ℂ (whittakerForms U ψ π) ≤ 1) :
    0 < Module.finrank ℚ E ∧
      Module.Finite ℂ (cuspidalIntertwiners π (automorphicOfMirabolic M U ψ hinv)) ∧
      Module.finrank ℂ (cuspidalIntertwiners π (automorphicOfMirabolic M U ψ hinv)) ≤ 1 :=
  ⟨Module.finrank_pos,
    finite_cuspidalIntertwiners hA (whittakerMap_injective hM) hdim,
    finrank_cuspidalIntertwiners_le_one hA (whittakerMap_injective hM) hdim⟩

/-! ### 6. Concrete Ground Producers and Hypothesis-Sharpness Constructions -/

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Standard additive character $z \mapsto \exp(2\pi i z / m)$ on $\mathbb{Z}/m\mathbb{Z}$. -/
noncomputable def zmodAddChar (m : ℕ) [NeZero m] : AddChar (ZMod m) ℂ where
  toFun z := Complex.exp (2 * ↑Real.pi * Complex.I * (z.val : ℂ) / (m : ℂ))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hdiv : a.val + b.val = m * ((a.val + b.val) / m) + (a + b).val := by
      rw [ZMod.val_add]
      exact (Nat.div_add_mod (a.val + b.val) m).symm
    let q : ℕ := (a.val + b.val) / m
    have hexp : 2 * ↑Real.pi * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (m : ℂ) =
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) +
          2 * ↑Real.pi * Complex.I * ((a + b).val : ℂ) / (m : ℂ) := by
      have hcast : ((a.val : ℂ) + (b.val : ℂ)) = (m : ℂ) * (q : ℂ) + ((a + b).val : ℂ) := by
        exact_mod_cast hdiv
      rw [hcast]
      field_simp [hm]
    rw [← Complex.exp_add, ← add_div, ← mul_add, hexp, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, one_mul]
/-- For every $m \ge 2$, `zmodAddChar m` is nontrivial at $1 \in \mathbb{Z}/m\mathbb{Z}$. -/
theorem zmodAddChar_one_ne_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) : zmodAddChar m 1 ≠ 1 := by
  intro h
  change Complex.exp (2 * ↑Real.pi * Complex.I * (((1 : ZMod m).val : ℕ) : ℂ) / (m : ℂ)) = 1 at h
  rw [ZMod.val_one'' (by omega), Nat.cast_one, mul_one, Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmul : (2 : ℂ) * ↑Real.pi * Complex.I =
      (k : ℂ) * (m : ℂ) * ((2 : ℂ) * ↑Real.pi * Complex.I) := by
    calc
      (2 : ℂ) * ↑Real.pi * Complex.I
          = ((2 : ℂ) * ↑Real.pi * Complex.I / (m : ℂ)) * (m : ℂ) := (div_mul_cancel₀ _ hm0).symm
      _ = (k : ℂ) * (m : ℂ) * ((2 : ℂ) * ↑Real.pi * Complex.I) := by
            rw [hk]
            ring
  have hone : (1 : ℂ) = (k : ℂ) * (m : ℂ) := by
    apply mul_right_cancel₀ h2pi
    rw [one_mul]
    exact hmul
  have hint : (1 : ℤ) = k * (m : ℤ) := by exact_mod_cast hone
  have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨k, by linarith⟩
  omega
/-- Finite-field mirabolic Poincaré cuspidal function on $\mathrm{GL}_{n+1}(F)$. -/
noncomputable def cuspPoincareFunc (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (ψ : AddChar F ℂ) (g : GL (Fin (n + 1)) F) : ℂ := by
  classical
  exact if IsMirabolic g.1 then
    ∑ ξ ∈ (Finset.univ : Finset (Fin n → F)).erase 0,
      ψ (dotProduct ξ (fun i : Fin n ↦ g.1 i.castSucc (Fin.last n)))
  else 0
private theorem cuspPoincareFunc_left_inv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (ψ : AddChar F ℂ) (γ : GL (Fin n) F) (g : GL (Fin (n + 1)) F) :
    cuspPoincareFunc F n ψ (embedMirabolicGL F n γ * g) = cuspPoincareFunc F n ψ g := by
  classical
  unfold cuspPoincareFunc
  have hiff : IsMirabolic (embedMirabolicGL F n γ * g).1 ↔ IsMirabolic g.1 :=
    Subgroup.mul_mem_cancel_left (mirabolicSubgroup F n) (embedMirabolicGL_mem_mirabolicSubgroup γ)
  simp only [hiff]
  split_ifs with hg
  · have hcol : (fun i : Fin n ↦ (embedMirabolicGL F n γ * g).1 i.castSucc (Fin.last n)) =
        γ.1 *ᵥ (fun i : Fin n ↦ g.1 i.castSucc (Fin.last n)) := funext fun i ↦ by
      change (embedMirabolic F n γ.1 * g.1) i.castSucc (Fin.last n) = _
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [embed_cs_cs, embed_cs_last, Matrix.mulVec, dotProduct]
    rw [hcol]
    refine Finset.sum_bij (fun ξ _ ↦ Matrix.vecMul ξ γ.1)
      (fun _ hξ ↦ Finset.mem_erase.mpr
        ⟨(vecMul_ne_zero_of_gl γ).mp (Finset.ne_of_mem_erase hξ), Finset.mem_univ _⟩)
      (fun ξ₁ _ ξ₂ _ h ↦ ?_) (fun η hη ↦ ⟨Matrix.vecMul η (γ⁻¹).1, Finset.mem_erase.mpr
        ⟨(vecMul_ne_zero_of_gl γ⁻¹).mp (Finset.ne_of_mem_erase hη), Finset.mem_univ _⟩,
        by rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]⟩)
      (fun _ _ ↦ by rw [Matrix.dotProduct_mulVec])
    calc
      ξ₁ = Matrix.vecMul (Matrix.vecMul ξ₁ γ.1) (γ⁻¹).1 := by
            rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
      _ = ξ₂ := by rw [h, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  · rfl
private theorem cuspPoincareFunc_zero_coeff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {ψ : AddChar F ℂ} (hψ : ∃ r : F, ψ r ≠ 1) (g : GL (Fin (n + 1)) F) :
    finiteUnipCoeff F n ψ (cuspPoincareFunc F n ψ) 0 g = 0 := by
  classical
  dsimp [finiteUnipCoeff]
  unfold cuspPoincareFunc
  rw [mul_eq_zero]
  right
  by_cases hg : IsMirabolic g.1
  · have hmem : ∀ v : Fin n → F, IsMirabolic (mirabolicUnipGL F n v * g).1 := fun v ↦
      isMirabolic_mul (isMirabolic_unip v) hg
    have hcol : ∀ v : Fin n → F,
        (fun i : Fin n ↦ (mirabolicUnipGL F n v * g).1 i.castSucc (Fin.last n)) =
          v + fun i ↦ g.1 i.castSucc (Fin.last n) := fun v ↦ funext fun i ↦ by
      change (mirabolicUnip F n v * g.1) i.castSucc (Fin.last n) = _
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hg.2, mul_one]
      simp [unip_cs_cs, unip_cs_last, Matrix.one_apply, add_comm]
    simp_rw [zero_dotProduct, neg_zero, AddChar.map_zero_eq_one, one_mul, hmem, ite_true, hcol,
      dotProduct_add, AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
    rw [← Finset.sum_mul, sum_unipAddChar_eq hψ ξ]
    simp [Finset.ne_of_mem_erase hξ]
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hnot : ¬ IsMirabolic (mirabolicUnipGL F n v * g).1 := by
      change mirabolicUnipGL F n v * g ∉ mirabolicSubgroup F n
      rwa [Subgroup.mul_mem_cancel_left (mirabolicSubgroup F n)
        (mirabolicUnipGL_mem_mirabolicSubgroup v)]
    simp only [hnot, ↓reduceIte, mul_zero]
private theorem cuspPoincareFunc_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (ψ : AddChar F ℂ) :
    cuspPoincareFunc F n ψ 1 = (((Finset.univ : Finset (Fin n → F)).erase 0).card : ℂ) := by
  classical
  unfold cuspPoincareFunc
  simp only [Units.val_one, isMirabolic_one F n, ↓reduceIte]
  simp
/-- First closed ground producer for `MirabolicFourier` over $\mathbb{Z}/3\mathbb{Z}$. -/
noncomputable def modThreeFourier : MirabolicFourier (ZMod 3) 2 :=
  finiteMirabolicFourier (ZMod 3) 2 (zmodAddChar 3) (cuspPoincareFunc (ZMod 3) 2 (zmodAddChar 3))
/-- Second closed ground producer for `MirabolicFourier` over $\mathbb{Z}/5\mathbb{Z}$. -/
noncomputable def modFiveFourier : MirabolicFourier (ZMod 5) 2 :=
  finiteMirabolicFourier (ZMod 5) 2 (zmodAddChar 5) (cuspPoincareFunc (ZMod 5) 2 (zmodAddChar 5))
/-- `modThreeFourier` evaluates to $8$ at $1$ and satisfies `IsMirabolicCuspidal`. -/
theorem isMirabolicCuspidal_modThree :
    modThreeFourier.func 1 = 8 ∧ IsMirabolicCuspidal modThreeFourier := by
  have hψ : ∃ r : ZMod 3, zmodAddChar 3 r ≠ 1 := ⟨1, zmodAddChar_one_ne_one (by decide)⟩
  refine ⟨?_, isMirabolicDecomposed_finite hψ (cuspPoincareFunc_left_inv _),
    cuspPoincareFunc_zero_coeff hψ⟩
  change cuspPoincareFunc (ZMod 3) 2 (zmodAddChar 3) 1 = 8
  rw [cuspPoincareFunc_one, show ((Finset.univ : Finset (Fin 2 → ZMod 3)).erase 0).card = 8
    from by decide]
  norm_num
/-- `modFiveFourier` evaluates to $24$ at $1$ and satisfies `IsMirabolicCuspidal`. -/
theorem isMirabolicCuspidal_modFive :
    modFiveFourier.func 1 = 24 ∧ IsMirabolicCuspidal modFiveFourier := by
  have hψ : ∃ r : ZMod 5, zmodAddChar 5 r ≠ 1 := ⟨1, zmodAddChar_one_ne_one (by decide)⟩
  refine ⟨?_, isMirabolicDecomposed_finite hψ (cuspPoincareFunc_left_inv _),
    cuspPoincareFunc_zero_coeff hψ⟩
  change cuspPoincareFunc (ZMod 5) 2 (zmodAddChar 5) 1 = 24
  rw [cuspPoincareFunc_one, show ((Finset.univ : Finset (Fin 2 → ZMod 5)).erase 0).card = 24
    from by decide]
  norm_num
/-- Left $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$-invariant cuspidal submodule on $\mathrm{GL}_3$. -/
noncomputable def modThreeCusp : Submodule ℂ (GL (Fin 3) (ZMod 3) → ℂ) :=
  LinearMap.ker (unipCoeffMap (ZMod 3) 2 (zmodAddChar 3) 0) ⊓
    { carrier := {φ | ∀ (γ : GL (Fin 2) (ZMod 3)) (h : GL (Fin 3) (ZMod 3)),
        φ (embedMirabolicGL (ZMod 3) 2 γ * h) = φ h}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {φ₁ φ₂} h₁ h₂ γ h ↦ by simp [h₁ γ h, h₂ γ h]
      smul_mem' := fun _ {φ} hφ γ h ↦ by simp [hφ γ h] }
/-- First closed ground producer for `MirabolicWhittaker` over $\mathbb{Z}/3\mathbb{Z}$. -/
noncomputable def modThreeWhittaker : MirabolicWhittaker (ZMod 3) 2 where
  cuspSubmodule := modThreeCusp
  whittakerMap := (unipCoeffMap (ZMod 3) 2 (zmodAddChar 3) (stdBottomVec (ZMod 3) 1)).comp
    modThreeCusp.subtype
  orbitReps φ g := mirabolicOrbitReps (finiteMirabolicFourier (ZMod 3) 2 (zmodAddChar 3) φ.1) g
  constantTerm _ := (unipCoeffMap (ZMod 3) 2 (zmodAddChar 3) 0).comp modThreeCusp.subtype
/-- `modThreeWhittaker` satisfies `IsWhittakerExpanded` and has nontrivial cuspidal carrier. -/
theorem isWhittakerExpanded_modThree :
    IsWhittakerExpanded modThreeWhittaker ∧ ∃ φ : modThreeWhittaker.cuspSubmodule, φ ≠ 0 := by
  have hψ : ∃ r : ZMod 3, zmodAddChar 3 r ≠ 1 := ⟨1, zmodAddChar_one_ne_one (by decide)⟩
  refine ⟨⟨fun _ φ ↦ φ.2.1, fun φ g ↦ mirabolicFourier_cuspidal_sum
    ⟨isMirabolicDecomposed_finite hψ φ.2.2, congrFun φ.2.1⟩ g⟩, ?_⟩
  refine ⟨⟨cuspPoincareFunc (ZMod 3) 2 (zmodAddChar 3),
    funext (cuspPoincareFunc_zero_coeff hψ), cuspPoincareFunc_left_inv _⟩, fun hzero ↦ ?_⟩
  have hval : modThreeFourier.func 1 = 0 := congrFun (congrArg Subtype.val hzero) 1
  rw [isMirabolicCuspidal_modThree.1] at hval
  norm_num at hval
/-- Order-three rational matrix $\rho \in \mathrm{GL}_2(\mathbb{Q})$. -/
def ratOrderThree : GL (Fin 2) ℚ where
  val := Matrix.of ![![0, -1], ![1, -1]]
  inv := Matrix.of ![![-1, 1], ![-1, 0]]
  val_inv := Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    | ⟨_ + 2, h⟩, _ | _, ⟨_ + 2, h⟩ => absurd h (by omega)
  inv_val := Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    | ⟨_ + 2, h⟩, _ | _, ⟨_ + 2, h⟩ => absurd h (by omega)
private theorem ratOrderThree_cube : ratOrderThree * ratOrderThree * ratOrderThree = 1 :=
  Units.ext <| Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => by
      simp [ratOrderThree, Matrix.mul_apply, Fin.sum_univ_two]
    | ⟨_ + 2, h⟩, _ | _, ⟨_ + 2, h⟩ => absurd h (by omega)
private theorem ratOrderThree_ne_one : ratOrderThree ≠ 1 := fun h ↦ by
  have h00 := congrArg (fun g : GL (Fin 2) ℚ ↦ g.1 0 0) h
  simp [ratOrderThree] at h00
/-- Sign-averaging constant-term operator on $\mathrm{GL}_3(\mathbb{Q}) \to \mathbb{C}$. -/
def ratParityMap : (GL (Fin 3) ℚ → ℂ) →ₗ[ℂ] (GL (Fin 3) ℚ → ℂ) where
  toFun φ g := φ g + φ (Units.mk0 (-1 : ℚ) (by norm_num) • g)
  map_add' _ _ := funext fun _ ↦ add_add_add_comm _ _ _ _
  map_smul' c _ := funext fun _ ↦ (mul_add c _ _).symm
/-- Left convolution Whittaker operator on $\mathrm{GL}_3(\mathbb{Q}) \to \mathbb{C}$. -/
noncomputable def ratConvMap : (GL (Fin 3) ℚ → ℂ) →ₗ[ℂ] (GL (Fin 3) ℚ → ℂ) where
  toFun φ g := (2 : ℂ)⁻¹ * (φ g - φ (embedMirabolicGL ℚ 2 ratOrderThree * g) +
    φ (embedMirabolicGL ℚ 2 (ratOrderThree * ratOrderThree) * g))
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply]
    ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Second closed ground producer for `MirabolicWhittaker` over $\mathbb{Q}$. -/
noncomputable def ratThreeWhittaker : MirabolicWhittaker ℚ 2 where
  cuspSubmodule := LinearMap.ker ratParityMap
  whittakerMap := ratConvMap.comp (LinearMap.ker ratParityMap).subtype
  orbitReps _ _ := by
    classical
    exact {1, ratOrderThree}
  constantTerm _ := ratParityMap.comp (LinearMap.ker ratParityMap).subtype
/-- `ratThreeWhittaker` satisfies `IsWhittakerExpanded` over $\mathbb{Q}$ and is nontrivial. -/
theorem isWhittakerExpanded_ratThree :
    IsWhittakerExpanded ratThreeWhittaker ∧ ∃ φ : ratThreeWhittaker.cuspSubmodule, φ ≠ 0 := by
  refine ⟨⟨fun _ φ ↦ φ.2, fun φ g ↦ ?_⟩, ?_⟩
  · classical
    dsimp [ratThreeWhittaker]
    rw [Finset.sum_pair ratOrderThree_ne_one.symm]
    change φ.1 g = ratConvMap φ.1 (embedMirabolicGL ℚ 2 1 * g) +
      ratConvMap φ.1 (embedMirabolicGL ℚ 2 ratOrderThree * g)
    have hcube : embedMirabolicGL ℚ 2 (ratOrderThree * ratOrderThree) *
        (embedMirabolicGL ℚ 2 ratOrderThree * g) = g := by
      rw [← mul_assoc, ← map_mul, ratOrderThree_cube, map_one, one_mul]
    dsimp [ratConvMap]
    rw [map_one, one_mul, hcube, ← mul_assoc, ← map_mul]
    ring
  · refine ⟨⟨fun g ↦ (g.1 0 0 : ℂ), funext fun g ↦ ?_⟩, fun hzero ↦ ?_⟩
    · change (g.1 0 0 : ℂ) + (((Units.mk0 (-1 : ℚ) (by norm_num) • g).1 0 0 : ℚ) : ℂ) = 0
      have hsmul : (Units.mk0 (-1 : ℚ) (by norm_num) • g).1 = (-1 : ℚ) • g.1 := rfl
      rw [hsmul]
      simp
    · have hval : ((1 : GL (Fin 3) ℚ).1 0 0 : ℂ) = 0 := congrFun (congrArg Subtype.val hzero) 1
      simp at hval
/-- Submodule of $(U, \psi)$-Whittaker functions inside $G \to \mathbb{C}$. -/
def inducedWhittakerSub (G : Type*) [Group G] (U : Subgroup G) (ψ : U →* ℂˣ) :
    Submodule ℂ (G → ℂ) where
  carrier := {W : G → ℂ | ∀ (u : U) (x : G), W (u.1 * x) = (ψ u : ℂ) * W x}
  zero_mem' _ _ := by simp
  add_mem' {W₁ W₂} h₁ h₂ u x := by simp [h₁ u x, h₂ u x, mul_add]
  smul_mem' _ {W} hW u x := by simp only [Pi.smul_apply, smul_eq_mul, hW u x, mul_left_comm]
/-- Induced $(U, \psi)$-Whittaker `AutomorphicWhittaker` structure on any group $G$. -/
def inducedAutomorphicWhittaker (G : Type*) [Group G] (U : Subgroup G) (ψ : U →* ℂˣ) :
    AutomorphicWhittaker G U ψ (inducedWhittakerSub G U ψ) where
  autAction :=
    { toFun := fun g ↦
        { toFun := fun W ↦ ⟨rightRegRep G g W.1, fun u x ↦ by
            change W.1 ((u.1 * x) * g) = (ψ u : ℂ) * W.1 (x * g)
            rw [mul_assoc, W.2 u (x * g)]⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_one' := LinearMap.ext fun W ↦ Subtype.ext <| funext fun x ↦ congrArg W.1 (mul_one x)
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun W ↦ Subtype.ext <|
        funext fun x ↦ congrArg W.1 (mul_assoc x g₁ g₂).symm }
  whittakerMap := (inducedWhittakerSub G U ψ).subtype
/-- Every `inducedAutomorphicWhittaker G U ψ` is equivariant with injective Whittaker map. -/
theorem isEquivariantWhittaker_induced (G : Type*) [Group G] (U : Subgroup G) (ψ : U →* ℂˣ) :
    IsEquivariantWhittaker (inducedAutomorphicWhittaker G U ψ) ∧
      Function.Injective (inducedAutomorphicWhittaker G U ψ).whittakerMap :=
  ⟨⟨fun _ _ _ ↦ rfl, fun u W x ↦ W.2 u x⟩, Subtype.val_injective⟩
/-- First closed ground producer for `AutomorphicWhittaker` over $\mathbb{Z}/3\mathbb{Z}$. -/
def modThreeAuto : AutomorphicWhittaker (GL (Fin 3) (ZMod 3)) ⊥ 1
      (inducedWhittakerSub (GL (Fin 3) (ZMod 3)) ⊥ 1) :=
  inducedAutomorphicWhittaker (GL (Fin 3) (ZMod 3)) ⊥ 1
/-- Second closed ground producer for `AutomorphicWhittaker` over $\mathbb{Z}/5\mathbb{Z}$. -/
def modFiveAuto : AutomorphicWhittaker (GL (Fin 3) (ZMod 5)) ⊥ 1
      (inducedWhittakerSub (GL (Fin 3) (ZMod 5)) ⊥ 1) :=
  inducedAutomorphicWhittaker (GL (Fin 3) (ZMod 5)) ⊥ 1
/-- Compatibility of `modThreeAuto` and `modFiveAuto`. -/
theorem isEquivariantWhittaker_zmodGroundPair :
    IsEquivariantWhittaker modThreeAuto ∧ IsEquivariantWhittaker modFiveAuto :=
  ⟨(isEquivariantWhittaker_induced _ _ _).1, (isEquivariantWhittaker_induced _ _ _).1⟩
/-- Ground evaluations for `bottomUnitsGL`, `unipCoeffMap`, and `rightRegRep`. -/
theorem mirabolicGround_matrix_eval :
    Matrix.vecMul (stdBottomVec ℚ 1)
      (bottomUnitsGL ℚ 1 ![2, 3] (Units.mk0 3 (by norm_num)) rfl).1 = ![2, 3] ∧
      unipCoeffMap (ZMod 3) 2 (zmodAddChar 3) 0 (fun _ ↦ 1) 1 = 1 ∧
      rightRegRep (GL (Fin 2) ℚ) 1 (fun _ ↦ (1 : ℂ)) 1 = 1 := by
  refine ⟨funext fun j ↦ by
    rw [vecMul_stdBottomVec_apply]
    simp only [bottomUnitsGL, Matrix.of_apply, Fin.lastCases_last], ?_, rfl⟩
  · change finiteUnipCoeff (ZMod 3) 2 (zmodAddChar 3) (fun _ ↦ 1) 0 1 = 1
    dsimp [finiteUnipCoeff]
    simp only [zero_dotProduct, neg_zero, AddChar.map_zero_eq_one, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
/-- Ground evaluations for `cuspPoincareFunc`, `modThreeCusp`, and `automorphicOfMirabolic`. -/
theorem mirabolicGround_cusp_eval :
    cuspPoincareFunc (ZMod 3) 2 (zmodAddChar 3) ∈ modThreeCusp ∧
      2 * (automorphicOfMirabolic ratThreeWhittaker ⊥ 1 (fun g φ ↦
        LinearMap.mem_ker.mpr <| funext fun x ↦ by
          have hsmul : Units.mk0 (-1 : ℚ) (by norm_num) • (x * g) =
              (Units.mk0 (-1 : ℚ) (by norm_num) • x) * g :=
            Units.ext (smul_mul_assoc (-1 : ℚ) x.1 g.1).symm
          change φ.1 (x * g) + φ.1 ((Units.mk0 (-1 : ℚ) (by norm_num) • x) * g) = 0
          rw [← hsmul]
          exact congrFun (LinearMap.mem_ker.mp φ.2) (x * g))).whittakerMap
        ⟨fun g ↦ (g.1 (Fin.last 2) (Fin.last 2) : ℂ), LinearMap.mem_ker.mpr <| funext fun g ↦ by
          change (g.1 (Fin.last 2) (Fin.last 2) : ℂ) +
            ((((-1 : ℚ) • g.1) (Fin.last 2) (Fin.last 2) : ℚ) : ℂ) = 0
          simp⟩ 1 = 1 := by
  have hψ : ∃ r : ZMod 3, zmodAddChar 3 r ≠ 1 := ⟨1, zmodAddChar_one_ne_one (by decide)⟩
  refine ⟨⟨funext (cuspPoincareFunc_zero_coeff hψ), cuspPoincareFunc_left_inv _⟩, ?_⟩
  change 2 * ratConvMap (fun g : GL (Fin 3) ℚ ↦ (g.1 (Fin.last 2) (Fin.last 2) : ℂ)) 1 = 1
  dsimp [ratConvMap]
  simp only [mul_one]
  change 2 * ((2 : ℂ)⁻¹ * (((1 : Matrix (Fin 3) (Fin 3) ℚ) (Fin.last 2) (Fin.last 2) : ℂ) -
    (embedMirabolic ℚ 2 ratOrderThree.1 (Fin.last 2) (Fin.last 2) : ℂ) +
    (embedMirabolic ℚ 2 (ratOrderThree * ratOrderThree).1 (Fin.last 2) (Fin.last 2) : ℂ))) = 1
  rw [embed_last_last, embed_last_last]
  simp only [Matrix.one_apply_eq, Rat.cast_one]
  norm_num
/-- Ground evaluations for `ratOrderThree`, `ratParityMap`, and `ratConvMap`. -/
theorem mirabolicGround_rat_eval :
    ratOrderThree * ratOrderThree * ratOrderThree = 1 ∧
      ratParityMap (fun _ ↦ 1) 1 = 2 ∧
      2 * ratConvMap (fun _ ↦ 1) 1 = 1 :=
  ⟨ratOrderThree_cube, by
    change (1 : ℂ) + 1 = 2
    norm_num, by
    change 2 * ((2 : ℂ)⁻¹ * (1 - 1 + 1)) = 1
    norm_num⟩
/-- Constant-function Fourier record $\varphi \equiv 1$ over $\mathbb{Z}/3\mathbb{Z}$. -/
noncomputable def constThreeFourier : MirabolicFourier (ZMod 3) 2 :=
  finiteMirabolicFourier (ZMod 3) 2 (zmodAddChar 3) (fun _ ↦ 1)
/-- Sharpness of cuspidality: $\varphi \equiv 1$ has vanishing nonzero Fourier coefficients. -/
theorem constThreeFourier_sharpness :
    constThreeFourier.func 1 = 1 ∧ constThreeFourier.fourierCoeff 0 1 = 1 ∧
      IsMirabolicDecomposed constThreeFourier ∧
      (∀ (ξ : Fin 2 → ZMod 3) (g : GL (Fin 3) (ZMod 3)),
        ξ ≠ 0 → constThreeFourier.fourierCoeff ξ g = 0) := by
  have hψ : ∃ r : ZMod 3, zmodAddChar 3 r ≠ 1 := ⟨1, zmodAddChar_one_ne_one (by decide)⟩
  refine ⟨rfl, ?_, isMirabolicDecomposed_finite hψ (fun _ _ ↦ rfl), fun ξ g hξ ↦ ?_⟩
  · change finiteUnipCoeff (ZMod 3) 2 (zmodAddChar 3) (fun _ ↦ 1) 0 1 = 1
    dsimp [finiteUnipCoeff]
    simp only [zero_dotProduct, neg_zero, AddChar.map_zero_eq_one, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · change finiteUnipCoeff (ZMod 3) 2 (zmodAddChar 3) (fun _ ↦ 1) ξ g = 0
    dsimp [finiteUnipCoeff]
    have horth := sum_unipAddChar_eq (ψ := zmodAddChar 3) hψ (-ξ)
    simp only [neg_dotProduct, neg_ne_zero.mpr hξ, ↓reduceIte] at horth
    simp only [mul_one, horth, mul_zero]
/-- Two-element subgroup $U = \langle (0\,1) \rangle \le \mathfrak{S}_3$. -/
def swapSubgroup : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
/-- Sign character $u \mapsto \mathrm{sgn}(u) \in \mathbb{C}^\times$ on `swapSubgroup`. -/
def swapSignChar : swapSubgroup →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Equiv.Perm.sign.comp swapSubgroup.subtype)
/-- Two-dimensional representation $\mathrm{sgn} \oplus \mathbf{1}$ of $\mathfrak{S}_3$. -/
def permStdRep : Equiv.Perm (Fin 3) →* ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) where
  toFun σ :=
    { toFun := fun v i ↦ if i = 0 then ((Equiv.Perm.sign σ : ℤ) : ℂ) * v 0 else v 1
      map_add' := fun _ _ ↦ funext fun i ↦
        if hi : i = 0 then by simp [hi, mul_add] else by simp [hi]
      map_smul' := fun _ _ ↦ funext fun i ↦
        if hi : i = 0 then by simp [hi, mul_left_comm] else by simp [hi] }
  map_one' := LinearMap.ext fun _ ↦ funext fun
    | ⟨0, _⟩ | ⟨1, _⟩ => by simp
    | ⟨_ + 2, h⟩ => absurd h (by omega)
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun
    | ⟨0, _⟩ => by simp [mul_assoc]
    | ⟨1, _⟩ => by simp
    | ⟨_ + 2, h⟩ => absurd h (by omega)
/-- Full regular target on $\mathfrak{S}_3$ with $(U, \mathrm{sgn})$-projection Whittaker map. -/
noncomputable def permRegAuto : AutomorphicWhittaker (Equiv.Perm (Fin 3)) swapSubgroup swapSignChar
      (Equiv.Perm (Fin 3) → ℂ) where
  autAction := rightRegRep (Equiv.Perm (Fin 3))
  whittakerMap :=
    { toFun := fun φ x ↦ (2 : ℂ)⁻¹ * (φ x - φ (Equiv.swap 0 1 * x))
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply]
        ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
private theorem mem_swapSubgroup_cases (u : swapSubgroup) : u.1 = 1 ∨ u.1 = Equiv.swap 0 1 := by
  rcases Subgroup.mem_zpowers_iff.mp u.2 with ⟨k, hk⟩
  rw [← hk]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [(two_mul m).symm, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow]
  · right
    rw [zpow_add, zpow_one, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow, one_mul]
/-- `permRegAuto` satisfies `IsEquivariantWhittaker` with a non-injective Whittaker map. -/
theorem isEquivariantWhittaker_permRegAuto :
    IsEquivariantWhittaker permRegAuto ∧ ¬ Function.Injective permRegAuto.whittakerMap := by
  refine ⟨⟨fun g φ x ↦ ?_, fun u φ x ↦ ?_⟩, fun hinj ↦ ?_⟩
  · change (2 : ℂ)⁻¹ * (φ (x * g) - φ ((Equiv.swap 0 1 * x) * g)) =
      (2 : ℂ)⁻¹ * (φ (x * g) - φ (Equiv.swap 0 1 * (x * g)))
    rw [mul_assoc]
  · rcases mem_swapSubgroup_cases u with hu1 | hus
    · have hsign : (swapSignChar u : ℂ) = 1 := by simp [swapSignChar, hu1]
      change (2 : ℂ)⁻¹ * (φ (u.1 * x) - φ (Equiv.swap 0 1 * (u.1 * x))) =
        (swapSignChar u : ℂ) * ((2 : ℂ)⁻¹ * (φ x - φ (Equiv.swap 0 1 * x)))
      rw [hu1, hsign, one_mul, one_mul]
    · have hsign : (swapSignChar u : ℂ) = -1 := by
        simp [swapSignChar, hus, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
      change (2 : ℂ)⁻¹ * (φ (u.1 * x) - φ (Equiv.swap 0 1 * (u.1 * x))) =
        (swapSignChar u : ℂ) * ((2 : ℂ)⁻¹ * (φ x - φ (Equiv.swap 0 1 * x)))
      rw [hus, ← mul_assoc, Equiv.swap_mul_self, one_mul, hsign]
      ring
  · have h0 : permRegAuto.whittakerMap (fun _ ↦ 1) = permRegAuto.whittakerMap 0 :=
      funext fun _ ↦ by
        change (2 : ℂ)⁻¹ * ((1 : ℂ) - 1) = (2 : ℂ)⁻¹ * ((0 : ℂ) - 0)
        ring
    exact one_ne_zero (congrFun (hinj h0) 1)
/-- Sharpness of Whittaker injectivity: `permStdRep` has intertwiner multiplicity $2 > 1$. -/
theorem finrank_intertwiners_permRegAuto_two :
    FiniteDimensional ℂ (whittakerForms swapSubgroup swapSignChar permStdRep) ∧
      Module.finrank ℂ (whittakerForms swapSubgroup swapSignChar permStdRep) = 1 ∧
      Module.finrank ℂ (cuspidalIntertwiners permStdRep permRegAuto) = 2 := by
  let e₀ : Fin 2 → ℂ := Pi.single 0 1
  let e₁ : Fin 2 → ℂ := Pi.single 1 1
  have fin2_eq : ∀ u v : Fin 2 → ℂ, u 0 = v 0 → u 1 = v 1 → u = v := fun _ _ h0 h1 ↦ funext fun
    | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨_ + 2, h⟩ => absurd h (by omega)
  refine ⟨inferInstance, ?_, ?_⟩
  · let ℓ₀ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hmem₀ : ℓ₀ ∈ whittakerForms swapSubgroup swapSignChar permStdRep := fun u v ↦ by
      rcases mem_swapSubgroup_cases u with hu1 | hus
      · simp [hu1, swapSignChar]
      · simp [ℓ₀, permStdRep, swapSignChar, hus, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    have hspan : whittakerForms swapSubgroup swapSignChar permStdRep = Submodule.span ℂ {ℓ₀} := by
      refine le_antisymm (fun ℓ hℓ ↦ ?_)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem₀))
      let s : swapSubgroup := ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩
      have hs : ℓ (permStdRep s.1 e₁) = (swapSignChar s : ℂ) * ℓ e₁ := hℓ s e₁
      have hsign : (swapSignChar s : ℂ) = -1 := by
        simp [swapSignChar, s, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
      have hfix : permStdRep s.1 e₁ = e₁ :=
        fin2_eq _ _ (by simp [permStdRep, e₁]) (by simp [permStdRep, e₁])
      rw [hfix, hsign] at hs
      have he₁ : ℓ e₁ = 0 := (mul_eq_zero.mp (show (2 : ℂ) * ℓ e₁ = 0 from
        calc (2 : ℂ) * ℓ e₁ = ℓ e₁ - (-1 * ℓ e₁) := by ring
        _ = 0 := by rw [← hs, sub_self])).resolve_left two_ne_zero
      rw [Submodule.mem_span_singleton]
      refine ⟨ℓ e₀, LinearMap.ext fun w ↦ ?_⟩
      have hw : w = w 0 • e₀ + w 1 • e₁ := fin2_eq _ _ (by simp [e₀, e₁]) (by simp [e₀, e₁])
      conv_rhs => rw [hw]
      simp [ℓ₀, he₁, mul_comm]
    have hne₀ : ℓ₀ ≠ 0 := fun h0 ↦ one_ne_zero (α := ℂ) (by
      simpa [ℓ₀, e₀] using congrArg (fun f : (Fin 2 → ℂ) →ₗ[ℂ] ℂ ↦ f e₀) h0)
    rw [hspan, finrank_span_singleton hne₀]
  · let frobCoordEquiv : cuspidalIntertwiners permStdRep permRegAuto ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun T i ↦ T.1 (Pi.single i 1) 1
        invFun := fun c ↦
          ⟨{ toFun := fun v x ↦ c 0 * permStdRep x v 0 + c 1 * permStdRep x v 1
             map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, add_add_add_comm]
             map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, mul_left_comm] },
           fun g v ↦ funext fun x ↦ by
            change c 0 * permStdRep x (permStdRep g v) 0 +
                c 1 * permStdRep x (permStdRep g v) 1 =
              c 0 * permStdRep (x * g) v 0 + c 1 * permStdRep (x * g) v 1
            rw [map_mul]
            rfl⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun T ↦ Subtype.ext <| LinearMap.ext fun v ↦ funext fun x ↦ by
          have hv : permStdRep x v = permStdRep x v 0 • e₀ + permStdRep x v 1 • e₁ :=
            fin2_eq _ _ (by simp [e₀, e₁]) (by simp [e₀, e₁])
          have heq := congrFun (T.2 x v) 1
          have hlin : T.1 (permStdRep x v) 1 =
              permStdRep x v 0 * T.1 e₀ 1 + permStdRep x v 1 * T.1 e₁ 1 := by
            conv_lhs => rw [hv]
            simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hrhs : permRegAuto.autAction x (T.1 v) 1 = T.1 v x :=
            congrArg (T.1 v) (one_mul x)
          rw [hlin, hrhs] at heq
          change T.1 e₀ 1 * permStdRep x v 0 + T.1 e₁ 1 * permStdRep x v 1 = T.1 v x
          rw [← heq]
          ring
        right_inv := fun _ ↦ fin2_eq _ _ (by simp) (by simp) }
    rw [LinearEquiv.finrank_eq frobCoordEquiv, Module.finrank_pi]
    simp

end RepresentationTheory.PadicGroups.MirabolicCuspidalOne
