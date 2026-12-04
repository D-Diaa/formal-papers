/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mirabolic Subgroups, Levi Decomposition, and Bottom-Row Coset Geometry

Algebraic and coset-geometric foundations of the mirabolic subgroup
$P_n(R) \le \mathrm{GL}_{n+1}(R)$ following H. Jacquet and J. A. Shalika (1981, §1.1–1.2) and
H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika (1983, §1.1):

1. **Bottom-row geometry and unimodularity** over an arbitrary commutative ring $R$:
   `stdBottomVec`, `bottomRow`, right-multiplication equivariance (`bottomRow_mul`), unimodularity
   (`exists_dotProduct_bottomRow_eq_one`), and nonvanishing over nontrivial rings
   (`bottomRow_ne_zero`).
2. **Mirabolic subgroup, unipotent radical, and Levi semidirect decomposition**:
   `mirabolicSubgroup`, `mirabolicUnipotentMat`, `mirabolicUnipotentHom`,
   `mirabolicUnipotentSubgroup`, `mirabolicLeviHom`, `mirabolicLeviProj`, determinant and
   injectivity laws, the Levi conjugation formula (`mirabolicLeviHom_conj_mirabolicUnipotentHom`),
   normality of the unipotent radical inside $P_n(R)$
   (`normal_mirabolicUnipotentSubgroup_subgroupOf`), and exact unique Levi factorizations in both
   orders (`existsUnique_levi_mul_unipotent`, `existsUnique_unipotent_mul_levi`).
3. **Transitive right action, coset bijection, and projective stabilizer over fields**:
   right-coset orbit-stabilizer criterion (`bottomRow_eq_iff_mul_inv_mem_mirabolicSubgroup`),
   constructive transitivity on $F^{n+1} \setminus \{0\}$ (`exists_bottomRow_eq`,
   `exists_vecMul_eq_of_ne_zero`), explicit coset bijections (`mirabolicRightCosetEquiv`,
   `mirabolicQuotientEquiv`), the center-mirabolic subgroup (`centerMirabolicSubgroup`) as
   $Z(\mathrm{GL}_{n+1}(F)) \vee P_n(F)$ parameterizing $\mathbb{P}(F^{n+1})$
   (`centerMirabolicRightCosetEquiv`), and finite-field coset/index cardinality $q^{n+1} - 1$
   (`card_mirabolicRightCosets`, `index_mirabolicSubgroup`).
4. **Classical witnesses and sharpness**:
   explicit $\mathrm{GL}_2(\mathbb{Q})$ and $\mathrm{GL}_3(\mathbb{Q})$ Levi factorizations,
   exact indices $3$ and $7$ over $\mathbb{F}_2 = \mathrm{ZMod}\,2$, rank-$1$ degeneracy
   $P_0(R) = \bot$, and non-normality $\neg (P_n(R)).\mathrm{Normal}$ for all $n \ge 1$ over any
   nontrivial commutative ring $R$ (in particular $R = \mathbb{Q}$).

## Main declarations

- Bottom-row geometry: `stdBottomVec`, `bottomRow`, `bottomRow_eq_vecMul_stdBottomVec`,
  `bottomRow_one`, `bottomRow_mul`, `exists_dotProduct_bottomRow_eq_one`, `bottomRow_ne_zero`.
- Mirabolic subgroup and Levi decomposition: `mirabolicSubgroup`, `mirabolicUnipotentMat`,
  `mirabolicUnipotentHom`, `mirabolicUnipotentSubgroup`, `mirabolicLeviHom`, `mirabolicLeviProj`,
  `mirabolicLeviHom_conj_mirabolicUnipotentHom`, `normal_mirabolicUnipotentSubgroup_subgroupOf`,
  `existsUnique_levi_mul_unipotent`, `existsUnique_unipotent_mul_levi`.
- Coset geometry and projective stabilizer over fields:
  `bottomRow_eq_iff_mul_inv_mem_mirabolicSubgroup`, `exists_bottomRow_eq`,
  `mirabolicRightCosetEquiv`, `mirabolicQuotientEquiv`, `centerMirabolicSubgroup`,
  `centerMirabolicSubgroup_eq_center_sup_mirabolic`, `centerMirabolicRightCosetEquiv`,
  `card_mirabolicRightCosets`, `index_mirabolicSubgroup`.
- Classical witnesses and non-normality sharpness: `gl2RatMirabolicWitness_levi_decomp`,
  `gl3RatMirabolicWitness_levi_decomp`, `index_mirabolicSubgroup_one_zmod_two`,
  `index_mirabolicSubgroup_two_zmod_two`, `not_normal_mirabolicSubgroup`,
  `not_normal_mirabolicSubgroup_rat`.
-/

public section

namespace PaperLib.RankinSelbergConvolution.Mirabolic

/-! ### 1. Bottom-Row Geometry and Unimodularity over Commutative Rings -/

/-- Standard bottom basis row vector $e_{n+1} = (0, \dots, 0, 1) \in R^{n+1}$. -/
@[expose]
def stdBottomVec (n : ℕ) (R : Type*) [Zero R] [One R] : Fin (n + 1) → R :=
  Fin.lastCases 1 (fun _ ↦ 0)

/-- Last coordinate of `stdBottomVec` equals `1`. -/
@[simp]
theorem stdBottomVec_last (n : ℕ) (R : Type*) [Zero R] [One R] :
    stdBottomVec n R (Fin.last n) = 1 := by
  simp [stdBottomVec]

/-- Each initial coordinate `i.castSucc` of `stdBottomVec` equals `0`. -/
@[simp]
theorem stdBottomVec_castSucc (n : ℕ) (R : Type*) [Zero R] [One R] (i : Fin n) :
    stdBottomVec n R i.castSucc = 0 := by
  simp [stdBottomVec]

/-- Pointwise Kronecker-delta formula for `stdBottomVec`. -/
theorem stdBottomVec_apply (n : ℕ) (R : Type*) [Zero R] [One R] (j : Fin (n + 1)) :
    stdBottomVec n R j = if j = Fin.last n then 1 else 0 := by
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp [Fin.castSucc_ne_last]

/-- Over a nontrivial semiring `R`, `stdBottomVec n R` is nonzero. -/
theorem stdBottomVec_ne_zero (n : ℕ) (R : Type*) [Semiring R] [Nontrivial R] :
    stdBottomVec n R ≠ 0 := by
  intro h
  have hlast : stdBottomVec n R (Fin.last n) = (0 : Fin (n + 1) → R) (Fin.last n) :=
    congrFun h (Fin.last n)
  rw [stdBottomVec_last] at hlast
  exact one_ne_zero hlast

/-- Bottom row $(g_{n, 0}, \dots, g_{n, n}) \in R^{n+1}$ of $g \in \mathrm{GL}_{n+1}(R)$. -/
@[expose]
def bottomRow {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) R) : Fin (n + 1) → R :=
  fun j ↦ g.val (Fin.last n) j

/-- Pointwise evaluation of `bottomRow`. -/
@[simp]
theorem bottomRow_apply {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) R) (j : Fin (n + 1)) :
    bottomRow g j = g.val (Fin.last n) j :=
  rfl

/-- Representation of `bottomRow g` as the vector-matrix product `e_{n+1} * g`. -/
theorem bottomRow_eq_vecMul_stdBottomVec {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
    bottomRow g = Matrix.vecMul (stdBottomVec n R) g.val := by
  ext j
  rw [bottomRow_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc]
  simp

/-- The bottom row of the identity element of $\mathrm{GL}_{n+1}(R)$ is `stdBottomVec n R`. -/
@[simp]
theorem bottomRow_one {n : ℕ} {R : Type*} [CommRing R] :
    bottomRow (1 : Matrix.GeneralLinearGroup (Fin (n + 1)) R) = stdBottomVec n R := by
  ext j
  induction j using Fin.lastCases with
  | last => simp
  | cast i =>
    simp [Ne.symm (Fin.castSucc_ne_last i)]

/-- Right-equivariance of `bottomRow`: $\mathrm{bottomRow}(g h) = \mathrm{bottomRow}(g) \, h$. -/
theorem bottomRow_mul {n : ℕ} {R : Type*} [CommRing R]
    (g h : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
    bottomRow (g * h) = Matrix.vecMul (bottomRow g) h.val := by
  rw [bottomRow_eq_vecMul_stdBottomVec, bottomRow_eq_vecMul_stdBottomVec]
  exact (Matrix.vecMul_vecMul (stdBottomVec n R) g.val h.val).symm

/-- Bottom row of a scalar matrix $c \cdot I_{n+1}$ in $\mathrm{GL}_{n+1}(R)$. -/
@[simp]
theorem bottomRow_scalar {n : ℕ} {R : Type*} [CommRing R] (c : Rˣ) :
    bottomRow (Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) c) = (c : R) • stdBottomVec n R := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [Matrix.scalar_apply]
  | cast i =>
    simp [Matrix.scalar_apply, Ne.symm (Fin.castSucc_ne_last i)]

/-- Dot product of `bottomRow g` with the last column of `g⁻¹` equals `1`. -/
theorem dotProduct_bottomRow_inv_col_last {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
    dotProduct (bottomRow g) (fun k ↦ (g⁻¹).val k (Fin.last n)) = 1 := by
  have hmul : (g.val * (g⁻¹).val) (Fin.last n) (Fin.last n) = 1 := by
    rw [Units.mul_inv, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hmul
  exact hmul

/-- Unimodularity of `bottomRow g`: there exists a column vector `w` with
`dotProduct (bottomRow g) w = 1`. -/
theorem exists_dotProduct_bottomRow_eq_one {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
    ∃ w : Fin (n + 1) → R, dotProduct (bottomRow g) w = 1 :=
  ⟨fun k ↦ (g⁻¹).val k (Fin.last n), dotProduct_bottomRow_inv_col_last g⟩

/-- Over any nontrivial commutative ring, the bottom row of $g \in \mathrm{GL}_{n+1}(R)$ is
nonzero. -/
theorem bottomRow_ne_zero {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) R) :
    bottomRow g ≠ 0 := by
  intro hzero
  obtain ⟨w, hw⟩ := exists_dotProduct_bottomRow_eq_one g
  rw [hzero, zero_dotProduct] at hw
  exact zero_ne_one hw

/-! ### 2. Mirabolic Subgroup, Unipotent Radical, and Levi Semidirect Decomposition -/

private lemma blockUpper_one (n : ℕ) (R : Type*) [CommRing R] :
    (Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R)
        (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) 0
          (fun j' ↦ (1 : Matrix (Fin n) (Fin n) R) i' j') j) i) = 1 := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j' => simp [Ne.symm (Fin.castSucc_ne_last j')]
  | cast i' =>
    induction j using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last]
    | cast j' => simp [Matrix.one_apply]

private lemma blockUpper_mul {n : ℕ} {R : Type*} [CommRing R]
    (A₁ A₂ : Matrix (Fin n) (Fin n) R) (v₁ v₂ : Fin n → R) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R)
        (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (v₁ i') (fun j' ↦ A₁ i' j') j) i) *
    (Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R)
        (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (v₂ i') (fun j' ↦ A₂ i' j') j) i) =
    Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R)
        (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) ((Matrix.mulVec A₁ v₂ + v₁) i')
          (fun j' ↦ (A₁ * A₂) i' j') j) i := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j' => simp
  | cast i' =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.mulVec, dotProduct]
    | cast j' => simp [Matrix.mul_apply]

private lemma det_blockUpper {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    (Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R)
        (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (v i') (fun j' ↦ A i' j') j) i).det =
      A.det := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R)
        (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (v i') (fun j' ↦ A i' j') j) i
  rw [Matrix.det_succ_row M (Fin.last n), Fin.sum_univ_castSucc]
  have hsum : ∑ j : Fin n,
      (-1 : R) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) * M (Fin.last n) j.castSucc *
        (M.submatrix (Fin.last n).succAbove j.castSucc.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [M]
  have hlast : M (Fin.last n) (Fin.last n) = 1 := by
    simp [M]
  rw [hsum, zero_add, hlast, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    one_mul]
  congr 1
  ext i j
  simp [M, Matrix.submatrix_apply, Fin.succAbove_last]

/-- Mirabolic subgroup
$P_n(R) = \{p \in \mathrm{GL}_{n+1}(R) \mid \mathrm{bottomRow}(p) = e_{n+1}\}$ fixing the
standard bottom row vector under right multiplication. -/
@[expose]
def mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) R) where
  carrier := {p | bottomRow p = stdBottomVec n R}
  one_mem' := bottomRow_one
  mul_mem' {p q} hp hq := by
    change bottomRow (p * q) = stdBottomVec n R
    rw [bottomRow_mul, hp, ← bottomRow_eq_vecMul_stdBottomVec, hq]
  inv_mem' {p} hp := by
    have hp' : bottomRow p = stdBottomVec n R := hp
    calc
      bottomRow p⁻¹ = Matrix.vecMul (stdBottomVec n R) (p⁻¹).val :=
        bottomRow_eq_vecMul_stdBottomVec p⁻¹
      _ = Matrix.vecMul (bottomRow p) (p⁻¹).val := by rw [hp']
      _ = bottomRow (p * p⁻¹) := (bottomRow_mul p p⁻¹).symm
      _ = stdBottomVec n R := by rw [mul_inv_cancel, bottomRow_one]

/-- Membership criterion for `mirabolicSubgroup` in terms of `bottomRow`. -/
@[simp]
theorem mem_mirabolicSubgroup_iff {n : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin (n + 1)) R} :
    p ∈ mirabolicSubgroup n R ↔ bottomRow p = stdBottomVec n R :=
  Iff.rfl

/-- Coordinate characterization of membership in `mirabolicSubgroup`. -/
theorem mem_mirabolicSubgroup_iff_entries {n : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin (n + 1)) R} :
    p ∈ mirabolicSubgroup n R ↔
      (∀ j : Fin n, p.val (Fin.last n) j.castSucc = 0) ∧
        p.val (Fin.last n) (Fin.last n) = 1 := by
  rw [mem_mirabolicSubgroup_iff]
  constructor
  · intro hp
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := congrFun hp j.castSucc
      simpa using hj
    · have hlast := congrFun hp (Fin.last n)
      simpa using hlast
  · rintro ⟨hcast, hlast⟩
    ext j
    induction j using Fin.lastCases with
    | last => simpa using hlast
    | cast j' => simpa using hcast j'

/-- Decidable membership in `mirabolicSubgroup n R` whenever equality on `R` is decidable. -/
instance instDecidablePredMemMirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] [DecidableEq R] :
    DecidablePred (· ∈ mirabolicSubgroup n R) :=
  fun p ↦ decidable_of_iff (bottomRow p = stdBottomVec n R) Iff.rfl

/-- Upper-right unipotent matrix $\begin{psmallmatrix} I_n & v \\ 0 & 1 \end{psmallmatrix}$ in
$\mathrm{M}_{n+1}(R)$ associated to a column vector $v \in R^n$. -/
@[expose]
def mirabolicUnipotentMat {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases (motive := fun _ ↦ R)
      (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (v i')
        (fun j' ↦ (1 : Matrix (Fin n) (Fin n) R) i' j') j) i

/-- Upper-left $n \times n$ block of `mirabolicUnipotentMat v` is the identity matrix. -/
@[simp]
theorem mirabolicUnipotentMat_castSucc_castSucc {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) (i j : Fin n) :
    mirabolicUnipotentMat v i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) R) i j := by
  simp [mirabolicUnipotentMat]

/-- Upper-right column `(i.castSucc, Fin.last n)` entry of `mirabolicUnipotentMat v` is `v i`. -/
@[simp]
theorem mirabolicUnipotentMat_castSucc_last {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) (i : Fin n) :
    mirabolicUnipotentMat v i.castSucc (Fin.last n) = v i := by
  simp [mirabolicUnipotentMat]

/-- Bottom-left row entry `(Fin.last n, j.castSucc)` of `mirabolicUnipotentMat v` equals `0`. -/
@[simp]
theorem mirabolicUnipotentMat_last_castSucc {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) (j : Fin n) :
    mirabolicUnipotentMat v (Fin.last n) j.castSucc = 0 := by
  simp [mirabolicUnipotentMat]

/-- Bottom-right corner entry `(Fin.last n, Fin.last n)` of `mirabolicUnipotentMat v` equals `1`. -/
@[simp]
theorem mirabolicUnipotentMat_last_last {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → R) :
    mirabolicUnipotentMat v (Fin.last n) (Fin.last n) = 1 := by
  simp [mirabolicUnipotentMat]

private lemma mirabolicUnipotentMat_zero (n : ℕ) (R : Type*) [CommRing R] :
    mirabolicUnipotentMat (0 : Fin n → R) = 1 :=
  blockUpper_one n R

private lemma mirabolicUnipotentMat_mul {n : ℕ} {R : Type*} [CommRing R]
    (v₁ v₂ : Fin n → R) :
    mirabolicUnipotentMat v₁ * mirabolicUnipotentMat v₂ = mirabolicUnipotentMat (v₁ + v₂) := by
  have hm := blockUpper_mul (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n) (Fin n) R) v₁ v₂
  rw [mul_one, Matrix.one_mulVec, add_comm v₂ v₁] at hm
  exact hm

/-- Group homomorphism $u : \mathrm{Multiplicative}(R^n) \to \mathrm{GL}_{n+1}(R)$ embedding
$v \in R^n$ as the upper-right unipotent matrix
$\begin{psmallmatrix} I_n & v \\ 0 & 1 \end{psmallmatrix}$. -/
@[expose]
def mirabolicUnipotentHom (n : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (Fin n → R) →* Matrix.GeneralLinearGroup (Fin (n + 1)) R where
  toFun x :=
    { val := mirabolicUnipotentMat (Multiplicative.toAdd x)
      inv := mirabolicUnipotentMat (-Multiplicative.toAdd x)
      val_inv := by
        rw [mirabolicUnipotentMat_mul, add_neg_cancel]
        exact mirabolicUnipotentMat_zero n R
      inv_val := by
        rw [mirabolicUnipotentMat_mul, neg_add_cancel]
        exact mirabolicUnipotentMat_zero n R }
  map_one' := Units.ext (by exact mirabolicUnipotentMat_zero n R)
  map_mul' x y := Units.ext <| by
    change mirabolicUnipotentMat (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      mirabolicUnipotentMat (Multiplicative.toAdd x) *
        mirabolicUnipotentMat (Multiplicative.toAdd y)
    exact (mirabolicUnipotentMat_mul _ _).symm

/-- Underlying matrix of `mirabolicUnipotentHom n R x` is `mirabolicUnipotentMat x.toAdd`. -/
@[simp]
theorem mirabolicUnipotentHom_val (n : ℕ) (R : Type*) [CommRing R]
    (x : Multiplicative (Fin n → R)) :
    (mirabolicUnipotentHom n R x).val = mirabolicUnipotentMat (Multiplicative.toAdd x) :=
  rfl

/-- Mirabolic unipotent radical subgroup $N_n(R) \le \mathrm{GL}_{n+1}(R)$, defined as the range of
`mirabolicUnipotentHom n R`. -/
@[expose]
def mirabolicUnipotentSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) R) :=
  (mirabolicUnipotentHom n R).range

/-- Mirabolic Levi block embedding $\ell : \mathrm{GL}_n(R) \to \mathrm{GL}_{n+1}(R)$ sending $h$
to $\mathrm{diag}(h, 1)$. -/
@[expose]
def mirabolicLeviHom (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin (n + 1)) R where
  toFun h :=
    { val := Matrix.of fun i j ↦
        Fin.lastCases (motive := fun _ ↦ R)
          (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) 0 (fun j' ↦ h.val i' j') j) i
      inv := Matrix.of fun i j ↦
        Fin.lastCases (motive := fun _ ↦ R)
          (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) 0 (fun j' ↦ (h⁻¹).val i' j') j) i
      val_inv := by
        have hm := blockUpper_mul h.val (h⁻¹).val 0 0
        rw [Units.mul_inv, Matrix.mulVec_zero, add_zero] at hm
        exact hm.trans (blockUpper_one n R)
      inv_val := by
        have hm := blockUpper_mul (h⁻¹).val h.val 0 0
        rw [Units.inv_mul, Matrix.mulVec_zero, add_zero] at hm
        exact hm.trans (blockUpper_one n R) }
  map_one' := Units.ext (by exact blockUpper_one n R)
  map_mul' h₁ h₂ := Units.ext <| by
    have hm := blockUpper_mul h₁.val h₂.val 0 0
    rw [Matrix.mulVec_zero, add_zero] at hm
    exact hm.symm

/-- Upper-left `(i.castSucc, j.castSucc)` entry of `mirabolicLeviHom n R h`. -/
@[simp]
theorem mirabolicLeviHom_val_castSucc_castSucc {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix.GeneralLinearGroup (Fin n) R) (i j : Fin n) :
    (mirabolicLeviHom n R h).val i.castSucc j.castSucc = h.val i j := by
  simp [mirabolicLeviHom]

/-- Upper-right `(i.castSucc, Fin.last n)` entry of `mirabolicLeviHom n R h` is `0`. -/
@[simp]
theorem mirabolicLeviHom_val_castSucc_last {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix.GeneralLinearGroup (Fin n) R) (i : Fin n) :
    (mirabolicLeviHom n R h).val i.castSucc (Fin.last n) = 0 := by
  simp [mirabolicLeviHom]

/-- Bottom-left `(Fin.last n, j.castSucc)` entry of `mirabolicLeviHom n R h` is `0`. -/
@[simp]
theorem mirabolicLeviHom_val_last_castSucc {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix.GeneralLinearGroup (Fin n) R) (j : Fin n) :
    (mirabolicLeviHom n R h).val (Fin.last n) j.castSucc = 0 := by
  simp [mirabolicLeviHom]

/-- Bottom-right `(Fin.last n, Fin.last n)` entry of `mirabolicLeviHom n R h` is `1`. -/
@[simp]
theorem mirabolicLeviHom_val_last_last {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix.GeneralLinearGroup (Fin n) R) :
    (mirabolicLeviHom n R h).val (Fin.last n) (Fin.last n) = 1 := by
  simp [mirabolicLeviHom]

private lemma mirabolic_eq_blockUpper {n : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin (n + 1)) R} (hp : p ∈ mirabolicSubgroup n R) :
    p.val = Matrix.of fun i j : Fin (n + 1) ↦
      Fin.lastCases (motive := fun _ ↦ R)
        (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (p.val i'.castSucc (Fin.last n))
          (fun j' ↦ p.val i'.castSucc j'.castSucc) j) i := by
  obtain ⟨hcast, hlast⟩ := mem_mirabolicSubgroup_iff_entries.mp hp
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [hlast]
    | cast j' => simp [hcast j']
  | cast i' =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j' => simp

/-- Group homomorphism $\pi_L : P_n(R) \to \mathrm{GL}_n(R)$ projecting a mirabolic matrix onto its
upper-left $n \times n$ block. -/
@[expose]
def mirabolicLeviProj (n : ℕ) (R : Type*) [CommRing R] :
    mirabolicSubgroup n R →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun p :=
    { val := Matrix.of fun i j ↦ p.1.val i.castSucc j.castSucc
      inv := Matrix.of fun i j ↦ (p.1⁻¹).val i.castSucc j.castSucc
      val_inv := by
        have hp_inv := (mirabolicSubgroup n R).inv_mem p.2
        obtain ⟨hcast_inv, _⟩ := mem_mirabolicSubgroup_iff_entries.mp hp_inv
        ext i j
        have hm := congrArg (fun M : Matrix _ _ R ↦ M i.castSucc j.castSucc) p.1.mul_inv
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hcast_inv j, mul_zero, add_zero] at hm
        simpa [Matrix.mul_apply, Matrix.one_apply] using hm
      inv_val := by
        obtain ⟨hcast, _⟩ := mem_mirabolicSubgroup_iff_entries.mp p.2
        ext i j
        have hm := congrArg (fun M : Matrix _ _ R ↦ M i.castSucc j.castSucc) p.1.inv_mul
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hcast j, mul_zero, add_zero] at hm
        simpa [Matrix.mul_apply, Matrix.one_apply] using hm }
  map_one' := Units.ext <| Matrix.ext fun i j ↦ by simp [Matrix.one_apply]
  map_mul' p q := Units.ext <| Matrix.ext fun i j ↦ by
    obtain ⟨hq_cast, _⟩ := mem_mirabolicSubgroup_iff_entries.mp q.2
    change (p.1.val * q.1.val) i.castSucc j.castSucc = _
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hq_cast j, mul_zero, add_zero]
    simp [Matrix.mul_apply]

/-- Matrix entries of `mirabolicLeviProj n R p`. -/
@[simp]
theorem mirabolicLeviProj_val_apply {n : ℕ} {R : Type*} [CommRing R]
    (p : mirabolicSubgroup n R) (i j : Fin n) :
    (mirabolicLeviProj n R p).val i j = p.1.val i.castSucc j.castSucc :=
  rfl

/-- Every unipotent matrix `mirabolicUnipotentHom n R x` lies in `mirabolicSubgroup n R`. -/
theorem mirabolicUnipotentHom_mem_mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R]
    (x : Multiplicative (Fin n → R)) :
    mirabolicUnipotentHom n R x ∈ mirabolicSubgroup n R := by
  rw [mem_mirabolicSubgroup_iff_entries]
  exact ⟨fun j ↦ mirabolicUnipotentMat_last_castSucc (Multiplicative.toAdd x) j,
    mirabolicUnipotentMat_last_last (Multiplicative.toAdd x)⟩

/-- The unipotent radical `mirabolicUnipotentSubgroup n R` lies inside `mirabolicSubgroup n R`. -/
theorem mirabolicUnipotentSubgroup_le_mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    mirabolicUnipotentSubgroup n R ≤ mirabolicSubgroup n R := by
  rintro _ ⟨x, rfl⟩
  exact mirabolicUnipotentHom_mem_mirabolicSubgroup n R x

/-- Determinant of `mirabolicUnipotentMat v` equals `1`. -/
@[simp]
theorem det_mirabolicUnipotentMat {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → R) :
    (mirabolicUnipotentMat v).det = 1 := by
  rw [mirabolicUnipotentMat, det_blockUpper, Matrix.det_one]

/-- Determinant in $R^\times$ of `mirabolicUnipotentHom n R x` equals `1`. -/
@[simp]
theorem det_mirabolicUnipotentHom (n : ℕ) (R : Type*) [CommRing R]
    (x : Multiplicative (Fin n → R)) :
    Matrix.GeneralLinearGroup.det (mirabolicUnipotentHom n R x) = 1 := by
  apply Units.ext
  exact det_mirabolicUnipotentMat (Multiplicative.toAdd x)

/-- Injectivity of `mirabolicUnipotentHom n R`. -/
theorem mirabolicUnipotentHom_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (mirabolicUnipotentHom n R) := by
  intro x y hxy
  apply Multiplicative.toAdd.injective
  ext i
  have hi := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (n + 1)) R ↦
    g.val i.castSucc (Fin.last n)) hxy
  simpa using hi

/-- Every Levi matrix `mirabolicLeviHom n R h` lies in `mirabolicSubgroup n R`. -/
theorem mirabolicLeviHom_mem_mirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R]
    (h : Matrix.GeneralLinearGroup (Fin n) R) :
    mirabolicLeviHom n R h ∈ mirabolicSubgroup n R := by
  rw [mem_mirabolicSubgroup_iff_entries]
  exact ⟨mirabolicLeviHom_val_last_castSucc h, mirabolicLeviHom_val_last_last h⟩

/-- `mirabolicLeviHom` preserves the `GeneralLinearGroup.det` character. -/
@[simp]
theorem det_mirabolicLeviHom (n : ℕ) (R : Type*) [CommRing R]
    (h : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.det (mirabolicLeviHom n R h) = Matrix.GeneralLinearGroup.det h := by
  apply Units.ext
  exact det_blockUpper h.val 0

/-- Injectivity of `mirabolicLeviHom n R`. -/
theorem mirabolicLeviHom_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (mirabolicLeviHom n R) := by
  intro h₁ h₂ heq
  ext i j
  have hij := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (n + 1)) R ↦
    g.val i.castSucc j.castSucc) heq
  simpa using hij

/-- `mirabolicLeviProj` splits the Levi inclusion `mirabolicLeviHom`. -/
@[simp]
theorem mirabolicLeviProj_mirabolicLeviHom (n : ℕ) (R : Type*) [CommRing R]
    (h : Matrix.GeneralLinearGroup (Fin n) R) :
    mirabolicLeviProj n R ⟨mirabolicLeviHom n R h, mirabolicLeviHom_mem_mirabolicSubgroup n R h⟩ =
      h := by
  ext i j
  simp

private lemma levi_mul_unipotent_val {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    (mirabolicLeviHom n R h * mirabolicUnipotentHom n R (Multiplicative.ofAdd v)).val =
      Matrix.of fun i j : Fin (n + 1) ↦
        Fin.lastCases (motive := fun _ ↦ R)
          (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (Matrix.mulVec h.val v i')
            (fun j' ↦ h.val i' j') j) i := by
  have hm := blockUpper_mul h.val (1 : Matrix (Fin n) (Fin n) R) 0 v
  rw [mul_one, add_zero] at hm
  exact hm

private lemma unipotent_mul_levi_val {n : ℕ} {R : Type*} [CommRing R]
    (w : Fin n → R) (h : Matrix.GeneralLinearGroup (Fin n) R) :
    (mirabolicUnipotentHom n R (Multiplicative.ofAdd w) * mirabolicLeviHom n R h).val =
      Matrix.of fun i j : Fin (n + 1) ↦
        Fin.lastCases (motive := fun _ ↦ R)
          (Fin.lastCases (motive := fun _ ↦ R) 1 (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (motive := fun _ ↦ R) (w i')
            (fun j' ↦ h.val i' j') j) i := by
  have hm := blockUpper_mul (1 : Matrix (Fin n) (Fin n) R) h.val w 0
  rw [one_mul, Matrix.mulVec_zero, zero_add] at hm
  exact hm

/-- Levi conjugation identity $\mathrm{diag}(h, 1) \, u(v) \, \mathrm{diag}(h, 1)^{-1} = u(h v)$. -/
theorem mirabolicLeviHom_conj_mirabolicUnipotentHom {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    mirabolicLeviHom n R h * mirabolicUnipotentHom n R (Multiplicative.ofAdd v) *
        (mirabolicLeviHom n R h)⁻¹ =
      mirabolicUnipotentHom n R (Multiplicative.ofAdd (Matrix.mulVec h.val v)) := by
  apply Units.ext
  rw [Units.val_mul, levi_mul_unipotent_val]
  have hm := blockUpper_mul h.val (h⁻¹).val (Matrix.mulVec h.val v) 0
  rw [Units.mul_inv, Matrix.mulVec_zero, zero_add] at hm
  exact hm

/-- As a subgroup of `mirabolicSubgroup n R`, the unipotent radical coincides with the kernel of
`mirabolicLeviProj n R`. -/
theorem subgroupOf_mirabolicUnipotentSubgroup_eq_ker (n : ℕ) (R : Type*) [CommRing R] :
    (mirabolicUnipotentSubgroup n R).subgroupOf (mirabolicSubgroup n R) =
      (mirabolicLeviProj n R).ker := by
  ext p
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
  constructor
  · rintro ⟨x, hx⟩
    ext i j
    have hij := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (n + 1)) R ↦
      g.val i.castSucc j.castSucc) hx.symm
    simpa [Matrix.one_apply] using hij
  · intro hker
    refine ⟨Multiplicative.ofAdd (fun i ↦ p.1.val i.castSucc (Fin.last n)), ?_⟩
    apply Units.ext
    rw [mirabolicUnipotentHom_val, toAdd_ofAdd, mirabolic_eq_blockUpper p.2]
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j' => simp
    | cast i' =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j' =>
        have hij := congrArg (fun h : Matrix.GeneralLinearGroup (Fin n) R ↦ h.val i' j') hker
        simpa [mirabolicUnipotentMat, Matrix.one_apply] using hij.symm

/-- Normality of the unipotent radical inside the mirabolic subgroup `mirabolicSubgroup n R`. -/
theorem normal_mirabolicUnipotentSubgroup_subgroupOf (n : ℕ) (R : Type*) [CommRing R] :
    ((mirabolicUnipotentSubgroup n R).subgroupOf (mirabolicSubgroup n R)).Normal := by
  rw [subgroupOf_mirabolicUnipotentSubgroup_eq_ker]
  exact (mirabolicLeviProj n R).normal_ker

/-- Explicit conjugation stability of `mirabolicUnipotentSubgroup n R` under elements of
`mirabolicSubgroup n R`. -/
theorem mirabolic_conj_mem_mirabolicUnipotentSubgroup {n : ℕ} {R : Type*} [CommRing R]
    {p u : Matrix.GeneralLinearGroup (Fin (n + 1)) R}
    (hp : p ∈ mirabolicSubgroup n R) (hu : u ∈ mirabolicUnipotentSubgroup n R) :
    p * u * p⁻¹ ∈ mirabolicUnipotentSubgroup n R := by
  have hnorm := normal_mirabolicUnipotentSubgroup_subgroupOf n R
  have hu' : (⟨u, mirabolicUnipotentSubgroup_le_mirabolicSubgroup n R hu⟩ : mirabolicSubgroup n R) ∈
      (mirabolicUnipotentSubgroup n R).subgroupOf (mirabolicSubgroup n R) := hu
  exact hnorm.conj_mem _ hu' ⟨p, hp⟩

/-- The Levi subgroup and unipotent radical intersect trivially inside $\mathrm{GL}_{n+1}(R)$. -/
theorem mirabolicLeviRange_inf_mirabolicUnipotentSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    (mirabolicLeviHom n R).range ⊓ mirabolicUnipotentSubgroup n R = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨⟨h, rfl⟩, ⟨x, hx⟩⟩
  have hh1 : h = 1 := by
    ext i j
    have hij := congrArg (fun m : Matrix.GeneralLinearGroup (Fin (n + 1)) R ↦
      m.val i.castSucc j.castSucc) hx
    simpa [Matrix.one_apply] using hij.symm
  rw [hh1, map_one]
  exact Subgroup.one_mem ⊥

/-- Explicit closed-form factorization $p = \mathrm{diag}(h, 1) \, u(h^{-1} w)$ for
$p \in P_n(R)$. -/
theorem eq_levi_mul_unipotent_of_mem_mirabolicSubgroup {n : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin (n + 1)) R} (hp : p ∈ mirabolicSubgroup n R) :
    mirabolicLeviHom n R (mirabolicLeviProj n R ⟨p, hp⟩) *
      mirabolicUnipotentHom n R (Multiplicative.ofAdd
        (Matrix.mulVec (mirabolicLeviProj n R ⟨p, hp⟩)⁻¹.val
          (fun i ↦ p.val i.castSucc (Fin.last n)))) = p := by
  apply Units.ext
  rw [levi_mul_unipotent_val, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  exact (mirabolic_eq_blockUpper hp).symm

/-- Explicit closed-form factorization $p = u(w) \, \mathrm{diag}(h, 1)$ for $p \in P_n(R)$. -/
theorem eq_unipotent_mul_levi_of_mem_mirabolicSubgroup {n : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin (n + 1)) R} (hp : p ∈ mirabolicSubgroup n R) :
    mirabolicUnipotentHom n R (Multiplicative.ofAdd (fun i ↦ p.val i.castSucc (Fin.last n))) *
      mirabolicLeviHom n R (mirabolicLeviProj n R ⟨p, hp⟩) = p := by
  apply Units.ext
  rw [unipotent_mul_levi_val]
  exact (mirabolic_eq_blockUpper hp).symm

/-- Unique Levi factorization in order $\mathrm{diag}(h, 1) \cdot u(v)$ for every element of
`mirabolicSubgroup n R`. -/
theorem existsUnique_levi_mul_unipotent {n : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin (n + 1)) R} (hp : p ∈ mirabolicSubgroup n R) :
    ∃! hv : Matrix.GeneralLinearGroup (Fin n) R × (Fin n → R),
      mirabolicLeviHom n R hv.1 * mirabolicUnipotentHom n R (Multiplicative.ofAdd hv.2) = p := by
  set h₀ := mirabolicLeviProj n R ⟨p, hp⟩
  set w₀ : Fin n → R := fun i ↦ p.val i.castSucc (Fin.last n)
  refine ⟨(h₀, Matrix.mulVec (h₀⁻¹).val w₀), eq_levi_mul_unipotent_of_mem_mirabolicSubgroup hp, ?_⟩
  rintro ⟨h', v'⟩ hfac
  have hval := congrArg Units.val hfac
  dsimp only at hval
  rw [levi_mul_unipotent_val] at hval
  have hh' : h' = h₀ := by
    ext i j
    have hij := congrArg (fun M : Matrix _ _ R ↦ M i.castSucc j.castSucc) hval
    simpa [h₀] using hij
  have hw' : Matrix.mulVec h₀.val v' = w₀ := by
    rw [← hh']
    ext i
    have hi := congrArg (fun M : Matrix _ _ R ↦ M i.castSucc (Fin.last n)) hval
    simpa [w₀] using hi
  have hv' : v' = Matrix.mulVec (h₀⁻¹).val w₀ := by
    rw [← hw', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  exact Prod.ext hh' hv'

/-- Unique Levi factorization in order $u(w) \cdot \mathrm{diag}(h, 1)$ for every element of
`mirabolicSubgroup n R`. -/
theorem existsUnique_unipotent_mul_levi {n : ℕ} {R : Type*} [CommRing R]
    {p : Matrix.GeneralLinearGroup (Fin (n + 1)) R} (hp : p ∈ mirabolicSubgroup n R) :
    ∃! wh : (Fin n → R) × Matrix.GeneralLinearGroup (Fin n) R,
      mirabolicUnipotentHom n R (Multiplicative.ofAdd wh.1) * mirabolicLeviHom n R wh.2 = p := by
  set h₀ := mirabolicLeviProj n R ⟨p, hp⟩
  set w₀ : Fin n → R := fun i ↦ p.val i.castSucc (Fin.last n)
  refine ⟨(w₀, h₀), eq_unipotent_mul_levi_of_mem_mirabolicSubgroup hp, ?_⟩
  rintro ⟨w', h'⟩ hfac
  have hval := congrArg Units.val hfac
  dsimp only at hval
  rw [unipotent_mul_levi_val] at hval
  have hw' : w' = w₀ := by
    ext i
    have hi := congrArg (fun M : Matrix _ _ R ↦ M i.castSucc (Fin.last n)) hval
    simpa [w₀] using hi
  have hh' : h' = h₀ := by
    ext i j
    have hij := congrArg (fun M : Matrix _ _ R ↦ M i.castSucc j.castSucc) hval
    simpa [h₀] using hij
  exact Prod.ext hw' hh'

/-! ### 3. Transitive Right Action, Coset Bijection, and Projective Stabilizer over Fields -/

private def involPermGL {m : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i, σ (σ i) = i) : Matrix.GeneralLinearGroup (Fin m) R where
  val := Matrix.of fun i j ↦ if j = σ i then 1 else 0
  inv := Matrix.of fun i j ↦ if j = σ i then 1 else 0
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (σ i)]
    simp [hσ, eq_comm]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (σ i)]
    simp [hσ, eq_comm]

private lemma mul_involPermGL_apply {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (σ : Equiv.Perm (Fin m)) (hσ : ∀ i, σ (σ i) = i)
    (i j : Fin m) :
    (M * (involPermGL (R := R) σ hσ).val) i j = M i (σ j) := by
  rw [Matrix.mul_apply]
  have hiff : ∀ k : Fin m, (j = σ k) ↔ k = σ j := fun k ↦
    ⟨fun h ↦ by rw [h, hσ], fun h ↦ by rw [h, hσ]⟩
  simp_rw [involPermGL, Matrix.of_apply, mul_ite, mul_one, mul_zero, hiff]
  rw [Finset.sum_ite_eq' Finset.univ (σ j)]
  simp

private lemma involPermGL_mul_apply {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (σ : Equiv.Perm (Fin m)) (hσ : ∀ i, σ (σ i) = i)
    (i j : Fin m) :
    ((involPermGL (R := R) σ hσ).val * M) i j = M (σ i) j := by
  rw [Matrix.mul_apply]
  simp only [involPermGL, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (σ i)]
  simp

private lemma involPermGL_conj_val_apply {m : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin m) R) (σ : Equiv.Perm (Fin m)) (hσ : ∀ i, σ (σ i) = i)
    (i j : Fin m) :
    (involPermGL (R := R) σ hσ * g * (involPermGL (R := R) σ hσ)⁻¹).val i j =
      g.val (σ i) (σ j) := by
  change (((involPermGL (R := R) σ hσ).val * g.val) * (involPermGL (R := R) σ hσ).val) i j = _
  rw [mul_involPermGL_apply, involPermGL_mul_apply]

/-- Orbit-stabilizer right-coset criterion over any commutative ring: two elements of
$\mathrm{GL}_{n+1}(R)$ have the same bottom row if and only if $g_1 g_2^{-1} \in P_n(R)$. -/
theorem bottomRow_eq_iff_mul_inv_mem_mirabolicSubgroup {n : ℕ} {R : Type*} [CommRing R]
    {g₁ g₂ : Matrix.GeneralLinearGroup (Fin (n + 1)) R} :
    bottomRow g₁ = bottomRow g₂ ↔ g₁ * g₂⁻¹ ∈ mirabolicSubgroup n R := by
  rw [mem_mirabolicSubgroup_iff, bottomRow_mul]
  constructor
  · intro heq
    rw [heq, ← bottomRow_mul, mul_inv_cancel, bottomRow_one]
  · intro hmem
    have hmul : Matrix.vecMul (Matrix.vecMul (bottomRow g₁) (g₂⁻¹).val) g₂.val =
        Matrix.vecMul (stdBottomVec n R) g₂.val :=
      congrArg (fun u ↦ Matrix.vecMul u g₂.val) hmem
    rwa [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one,
      ← bottomRow_eq_vecMul_stdBottomVec] at hmul

/-- Decidability of the right-coset equivalence relation for `mirabolicSubgroup n R` when equality
on `R` is decidable. -/
instance instDecidableRelRightRelMirabolicSubgroup (n : ℕ) (R : Type*) [CommRing R]
    [DecidableEq R] : DecidableRel (QuotientGroup.rightRel (mirabolicSubgroup n R)).r :=
  fun g₁ g₂ ↦ decidable_of_iff (g₂ * g₁⁻¹ ∈ mirabolicSubgroup n R)
    QuotientGroup.rightRel_apply.symm

private def lowerRowShearMat {n : ℕ} {F : Type*} [Field F] (w : Fin (n + 1) → F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j ↦
    Fin.lastCases (motive := fun _ ↦ F) (w j)
      (fun i' ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i'.castSucc j) i

private lemma lowerRowShearMat_mul {n : ℕ} {F : Type*} [Field F] (w₁ w₂ : Fin (n + 1) → F)
    (i j : Fin (n + 1)) :
    (lowerRowShearMat w₁ * lowerRowShearMat w₂) i j =
      Fin.lastCases (motive := fun _ ↦ F)
        (Fin.lastCases (motive := fun _ ↦ F) (w₁ (Fin.last n) * w₂ (Fin.last n))
          (fun j' ↦ w₁ j'.castSucc + w₁ (Fin.last n) * w₂ j'.castSucc) j)
        (fun i' ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i'.castSucc j) i := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [lowerRowShearMat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hzero : ∑ x : Fin n, w₁ x.castSucc *
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) x.castSucc (Fin.last n) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [Fin.castSucc_ne_last]
      rw [hzero, zero_add]
    | cast j' =>
      simp only [lowerRowShearMat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hsum : ∑ x : Fin n, w₁ x.castSucc *
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) x.castSucc j'.castSucc = w₁ j'.castSucc := by
        simp only [Matrix.one_apply, Fin.castSucc_inj, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq' Finset.univ j']
        simp
      rw [hsum]
  | cast i' =>
    simp only [lowerRowShearMat, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      Matrix.one_apply, Fin.castSucc_inj, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ i']
    simp [Fin.castSucc_ne_last]

private def lowerRowShearGL {n : ℕ} {F : Type*} [Field F] (w : Fin (n + 1) → F)
    (hw : w (Fin.last n) ≠ 0) : Matrix.GeneralLinearGroup (Fin (n + 1)) F :=
  let wInv : Fin (n + 1) → F :=
    Fin.lastCases (w (Fin.last n))⁻¹ (fun j' ↦ -(w (Fin.last n))⁻¹ * w j'.castSucc)
  { val := lowerRowShearMat w
    inv := lowerRowShearMat wInv
    val_inv := by
      ext i j
      rw [lowerRowShearMat_mul]
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          simp [wInv, mul_inv_cancel₀ hw]
        | cast j' =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc, wInv,
            Matrix.one_apply_ne (Ne.symm (Fin.castSucc_ne_last j'))]
          rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hw, neg_one_mul, add_neg_cancel]
      | cast i' =>
        simp
    inv_val := by
      ext i j
      rw [lowerRowShearMat_mul]
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          simp [wInv, inv_mul_cancel₀ hw]
        | cast j' =>
          simp [wInv, neg_add_cancel, Ne.symm (Fin.castSucc_ne_last j')]
      | cast i' =>
        simp }

/-- Over a field $F$, every nonzero vector $v \in F^{n+1} \setminus \{0\}$ arises constructively as
the bottom row of an element $g \in \mathrm{GL}_{n+1}(F)$. -/
theorem exists_bottomRow_eq {n : ℕ} {F : Type*} [Field F] {v : Fin (n + 1) → F} (hv : v ≠ 0) :
    ∃ g : Matrix.GeneralLinearGroup (Fin (n + 1)) F, bottomRow g = v := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j₀ (Fin.last n)
  have hσ : ∀ i, σ (σ i) = i := fun i ↦ Equiv.swap_apply_self j₀ (Fin.last n) i
  set w : Fin (n + 1) → F := fun j ↦ v (σ j)
  have hw : w (Fin.last n) ≠ 0 := by
    simpa [w, σ] using hj₀
  refine ⟨lowerRowShearGL w hw * involPermGL (R := F) σ hσ, ?_⟩
  ext j
  change ((lowerRowShearGL w hw).val * (involPermGL (R := F) σ hσ).val) (Fin.last n) j = v j
  rw [mul_involPermGL_apply]
  change lowerRowShearMat w (Fin.last n) (σ j) = v j
  simp [lowerRowShearMat, w, hσ]

/-- Exact characterization of the image of `bottomRow` over a field $F$. -/
theorem exists_bottomRow_eq_iff {n : ℕ} {F : Type*} [Field F] (v : Fin (n + 1) → F) :
    (∃ g : Matrix.GeneralLinearGroup (Fin (n + 1)) F, bottomRow g = v) ↔ v ≠ 0 :=
  ⟨fun ⟨g, hg⟩ ↦ hg ▸ bottomRow_ne_zero g, exists_bottomRow_eq⟩

/-- Transitivity of the right $\mathrm{GL}_{n+1}(F)$-action on nonzero row vectors
$F^{n+1} \setminus \{0\}$. -/
theorem exists_vecMul_eq_of_ne_zero {n : ℕ} {F : Type*} [Field F]
    {v₁ v₂ : Fin (n + 1) → F} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∃ g : Matrix.GeneralLinearGroup (Fin (n + 1)) F, Matrix.vecMul v₁ g.val = v₂ := by
  obtain ⟨g₁, rfl⟩ := exists_bottomRow_eq hv₁
  obtain ⟨g₂, rfl⟩ := exists_bottomRow_eq hv₂
  refine ⟨g₁⁻¹ * g₂, ?_⟩
  rw [← bottomRow_mul, mul_inv_cancel_left]

/-- Canonical bijection $P_n(F) \backslash \mathrm{GL}_{n+1}(F) \xrightarrow{\sim}
F^{n+1} \setminus \{0\}$ induced by `bottomRow` on right cosets of `mirabolicSubgroup n F`. -/
@[expose]
noncomputable def mirabolicRightCosetEquiv (n : ℕ) (F : Type*) [Field F] :
    Quotient (QuotientGroup.rightRel (mirabolicSubgroup n F)) ≃ {v : Fin (n + 1) → F // v ≠ 0} :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ ⟨bottomRow g, bottomRow_ne_zero g⟩) fun g₁ g₂ hrel ↦ by
      apply Subtype.ext
      exact (bottomRow_eq_iff_mul_inv_mem_mirabolicSubgroup.mpr
        (QuotientGroup.rightRel_apply.mp hrel)).symm)
    ⟨by
        refine Quotient.ind₂ fun g₁ g₂ heq ↦ Quotient.sound ?_
        dsimp only [Quotient.lift_mk] at heq
        exact QuotientGroup.rightRel_apply.mpr
          (bottomRow_eq_iff_mul_inv_mem_mirabolicSubgroup.mp (congrArg Subtype.val heq).symm),
      fun ⟨v, hv⟩ ↦ by
        obtain ⟨g, hg⟩ := exists_bottomRow_eq hv
        exact ⟨Quotient.mk'' g, Subtype.ext hg⟩⟩

/-- Evaluation formula for `mirabolicRightCosetEquiv` on a right-coset representative. -/
@[simp]
theorem mirabolicRightCosetEquiv_mk {n : ℕ} {F : Type*} [Field F]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) F) :
    (mirabolicRightCosetEquiv n F (Quotient.mk'' g)).val = bottomRow g :=
  rfl

/-- Bijection $\mathrm{GL}_{n+1}(F) / P_n(F) \xrightarrow{\sim} F^{n+1} \setminus \{0\}$ sending a
left coset $g P_n(F)$ to `bottomRow g⁻¹`. -/
@[expose]
noncomputable def mirabolicQuotientEquiv (n : ℕ) (F : Type*) [Field F] :
    (Matrix.GeneralLinearGroup (Fin (n + 1)) F ⧸ mirabolicSubgroup n F) ≃
      {v : Fin (n + 1) → F // v ≠ 0} :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ ⟨bottomRow g⁻¹, bottomRow_ne_zero g⁻¹⟩) fun g₁ g₂ hrel ↦ by
      apply Subtype.ext
      have hmem : g₁⁻¹ * (g₂⁻¹)⁻¹ ∈ mirabolicSubgroup n F := by
        simpa using (QuotientGroup.leftRel_apply.mp hrel)
      exact bottomRow_eq_iff_mul_inv_mem_mirabolicSubgroup.mpr hmem)
    ⟨by
        refine Quotient.ind₂ fun g₁ g₂ heq ↦ ?_
        dsimp only [Quotient.lift_mk] at heq
        rw [QuotientGroup.eq]
        have hrow : bottomRow g₁⁻¹ = bottomRow g₂⁻¹ := congrArg Subtype.val heq
        have hmem := bottomRow_eq_iff_mul_inv_mem_mirabolicSubgroup.mp hrow
        simpa using hmem,
      fun ⟨v, hv⟩ ↦ by
        obtain ⟨g, hg⟩ := exists_bottomRow_eq hv
        refine ⟨QuotientGroup.mk g⁻¹, ?_⟩
        apply Subtype.ext
        simpa using hg⟩

/-- Evaluation formula for `mirabolicQuotientEquiv` on a left-coset representative. -/
@[simp]
theorem mirabolicQuotientEquiv_mk {n : ℕ} {F : Type*} [Field F]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) F) :
    (mirabolicQuotientEquiv n F
      (g : Matrix.GeneralLinearGroup (Fin (n + 1)) F ⧸ mirabolicSubgroup n F)).val =
      bottomRow g⁻¹ :=
  rfl

/-- Center-mirabolic subgroup $Q_n(F) = Z_{n+1}(F) P_n(F) \le \mathrm{GL}_{n+1}(F)$ stabilizing the
line $F \cdot e_{n+1}$ under right multiplication. -/
@[expose]
def centerMirabolicSubgroup (n : ℕ) (F : Type*) [Field F] :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) F) where
  carrier := {g | ∃ c : Fˣ, bottomRow g = (c : F) • stdBottomVec n F}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    refine ⟨c₁ * c₂, ?_⟩
    change bottomRow (g₁ * g₂) = ((c₁ * c₂ : Fˣ) : F) • stdBottomVec n F
    rw [bottomRow_mul, hc₁, Matrix.smul_vecMul, ← bottomRow_eq_vecMul_stdBottomVec, hc₂,
      smul_smul, Units.val_mul]
  inv_mem' := by
    rintro g ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have hsmul : stdBottomVec n F = ((c⁻¹ : Fˣ) : F) • bottomRow g := by
      rw [hc, smul_smul, Units.inv_mul, one_smul]
    calc
      bottomRow g⁻¹ = Matrix.vecMul (stdBottomVec n F) (g⁻¹).val :=
        bottomRow_eq_vecMul_stdBottomVec g⁻¹
      _ = Matrix.vecMul (((c⁻¹ : Fˣ) : F) • bottomRow g) (g⁻¹).val := by rw [hsmul]
      _ = ((c⁻¹ : Fˣ) : F) • bottomRow (g * g⁻¹) := by rw [Matrix.smul_vecMul, bottomRow_mul]
      _ = ((c⁻¹ : Fˣ) : F) • stdBottomVec n F := by rw [mul_inv_cancel, bottomRow_one]

/-- Membership criterion for `centerMirabolicSubgroup`. -/
theorem mem_centerMirabolicSubgroup_iff {n : ℕ} {F : Type*} [Field F]
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) F} :
    g ∈ centerMirabolicSubgroup n F ↔ ∃ c : Fˣ, bottomRow g = (c : F) • stdBottomVec n F :=
  Iff.rfl

/-- `centerMirabolicSubgroup n F` equals the join of the center $Z(\mathrm{GL}_{n+1}(F))$ and
`mirabolicSubgroup n F`. -/
theorem centerMirabolicSubgroup_eq_center_sup_mirabolic (n : ℕ) (F : Type*) [Field F] :
    centerMirabolicSubgroup n F =
      Subgroup.center (Matrix.GeneralLinearGroup (Fin (n + 1)) F) ⊔ mirabolicSubgroup n F := by
  apply le_antisymm
  · rintro g ⟨c, hc⟩
    set z := Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) c
    have hz : z ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin (n + 1)) F) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨c, rfl⟩
    have hp : z⁻¹ * g ∈ mirabolicSubgroup n F := by
      rw [mem_mirabolicSubgroup_iff, bottomRow_mul]
      have hz_inv : z⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) c⁻¹ :=
        (map_inv (Matrix.GeneralLinearGroup.scalar (Fin (n + 1))) c).symm
      rw [hz_inv, bottomRow_scalar, Matrix.smul_vecMul, ← bottomRow_eq_vecMul_stdBottomVec, hc,
        smul_smul, Units.inv_mul, one_smul]
    have hmul : z * (z⁻¹ * g) ∈
        Subgroup.center (Matrix.GeneralLinearGroup (Fin (n + 1)) F) ⊔ mirabolicSubgroup n F :=
      Subgroup.mul_mem_sup hz hp
    simpa using hmul
  · refine sup_le ?_ ?_
    · intro z hz
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
      obtain ⟨c, rfl⟩ := hz
      exact ⟨c, bottomRow_scalar c⟩
    · intro p hp
      refine ⟨1, ?_⟩
      simpa using hp

/-- The center $Z(\mathrm{GL}_{n+1}(F))$ and `mirabolicSubgroup n F` intersect trivially. -/
theorem center_inf_mirabolicSubgroup_eq_bot (n : ℕ) (F : Type*) [Field F] :
    Subgroup.center (Matrix.GeneralLinearGroup (Fin (n + 1)) F) ⊓ mirabolicSubgroup n F = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨hz, hp⟩
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨c, rfl⟩ := hz
  have hp' : Matrix.GeneralLinearGroup.scalar (Fin (n + 1)) c ∈ mirabolicSubgroup n F := hp
  rw [mem_mirabolicSubgroup_iff, bottomRow_scalar] at hp'
  have hc1 : c = 1 := by
    ext
    have hlast := congrFun hp' (Fin.last n)
    simpa using hlast
  rw [hc1, map_one]
  exact Subgroup.one_mem ⊥

/-- Right-coset collinearity characterization for `centerMirabolicSubgroup n F`. -/
theorem mul_inv_mem_centerMirabolicSubgroup_iff {n : ℕ} {F : Type*} [Field F]
    {g₁ g₂ : Matrix.GeneralLinearGroup (Fin (n + 1)) F} :
    g₁ * g₂⁻¹ ∈ centerMirabolicSubgroup n F ↔
      ∃ c : Fˣ, bottomRow g₁ = (c : F) • bottomRow g₂ := by
  rw [mem_centerMirabolicSubgroup_iff, bottomRow_mul]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hmul := congrArg (fun u ↦ Matrix.vecMul u g₂.val) hc
    simpa [Matrix.vecMul_vecMul, Matrix.smul_vecMul, ← bottomRow_eq_vecMul_stdBottomVec] using hmul
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc, Matrix.smul_vecMul, ← bottomRow_mul, mul_inv_cancel, bottomRow_one]

/-- Canonical bijection $Q_n(F) \backslash \mathrm{GL}_{n+1}(F) \xrightarrow{\sim}
\mathbb{P}(F^{n+1})$ from right cosets of `centerMirabolicSubgroup n F` to projective space. -/
@[expose]
noncomputable def centerMirabolicRightCosetEquiv (n : ℕ) (F : Type*) [Field F] :
    Quotient (QuotientGroup.rightRel (centerMirabolicSubgroup n F)) ≃
      Projectivization F (Fin (n + 1) → F) :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ Projectivization.mk F (bottomRow g) (bottomRow_ne_zero g))
      fun g₁ g₂ hrel ↦ by
        rw [Projectivization.mk_eq_mk_iff]
        obtain ⟨c, hc⟩ := mul_inv_mem_centerMirabolicSubgroup_iff.mp
          (QuotientGroup.rightRel_apply.mp hrel)
        exact ⟨c⁻¹, by rw [Units.smul_def, hc, smul_smul, Units.inv_mul, one_smul]⟩)
    ⟨by
        refine Quotient.ind₂ fun g₁ g₂ heq ↦ Quotient.sound ?_
        dsimp only [Quotient.lift_mk] at heq
        rw [Projectivization.mk_eq_mk_iff] at heq
        obtain ⟨c, hc⟩ := heq
        exact QuotientGroup.rightRel_apply.mpr
          (mul_inv_mem_centerMirabolicSubgroup_iff.mpr
            ⟨c⁻¹, by rw [← hc, Units.smul_def, smul_smul, Units.inv_mul, one_smul]⟩),
      fun p ↦ by
        refine Projectivization.ind (fun v hv ↦ ?_) p
        obtain ⟨g, hg⟩ := exists_bottomRow_eq hv
        refine ⟨Quotient.mk'' g, ?_⟩
        change Projectivization.mk F (bottomRow g) (bottomRow_ne_zero g) =
          Projectivization.mk F v hv
        congr 1⟩

/-- Evaluation formula for `centerMirabolicRightCosetEquiv` on a right-coset representative. -/
@[simp]
theorem centerMirabolicRightCosetEquiv_mk {n : ℕ} {F : Type*} [Field F]
    (g : Matrix.GeneralLinearGroup (Fin (n + 1)) F) :
    centerMirabolicRightCosetEquiv n F (Quotient.mk'' g) =
      Projectivization.mk F (bottomRow g) (bottomRow_ne_zero g) :=
  rfl

/-- Bijection $\mathrm{GL}_{n+1}(F) / Q_n(F) \xrightarrow{\sim} \mathbb{P}(F^{n+1})$ sending a
left coset $g Q_n(F)$ to $[\mathrm{bottomRow}(g^{-1})]$. -/
@[expose]
noncomputable def centerMirabolicQuotientEquiv (n : ℕ) (F : Type*) [Field F] :
    (Matrix.GeneralLinearGroup (Fin (n + 1)) F ⧸ centerMirabolicSubgroup n F) ≃
      Projectivization F (Fin (n + 1) → F) :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ Projectivization.mk F (bottomRow g⁻¹) (bottomRow_ne_zero g⁻¹))
      fun g₁ g₂ hrel ↦ by
        rw [Projectivization.mk_eq_mk_iff]
        have hmem : g₁⁻¹ * (g₂⁻¹)⁻¹ ∈ centerMirabolicSubgroup n F := by
          simpa using (QuotientGroup.leftRel_apply.mp hrel)
        obtain ⟨c, hc⟩ := mul_inv_mem_centerMirabolicSubgroup_iff.mp hmem
        exact ⟨c, by rw [Units.smul_def, hc]⟩)
    ⟨by
        refine Quotient.ind₂ fun g₁ g₂ heq ↦ ?_
        dsimp only [Quotient.lift_mk] at heq
        rw [QuotientGroup.eq]
        rw [Projectivization.mk_eq_mk_iff] at heq
        obtain ⟨c, hc⟩ := heq
        have hmem : g₁⁻¹ * (g₂⁻¹)⁻¹ ∈ centerMirabolicSubgroup n F :=
          mul_inv_mem_centerMirabolicSubgroup_iff.mpr ⟨c, by rw [← hc, Units.smul_def]⟩
        simpa using hmem,
      fun p ↦ by
        refine Projectivization.ind (fun v hv ↦ ?_) p
        obtain ⟨g, hg⟩ := exists_bottomRow_eq hv
        refine ⟨QuotientGroup.mk g⁻¹, ?_⟩
        change Projectivization.mk F (bottomRow (g⁻¹)⁻¹) _ = Projectivization.mk F v hv
        simp only [inv_inv]
        congr 1⟩

private lemma card_nonzero_vec (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {v : Fin (n + 1) → F // v ≠ 0} = Fintype.card F ^ (n + 1) - 1 := by
  have heq : Fintype.card {v : Fin (n + 1) → F // v ≠ 0} =
      (Finset.univ.erase (0 : Fin (n + 1) → F)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ v.1⟩⟩
        invFun := fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

/-- Over a finite field $F$ with decidable equality, the number of right cosets of
`mirabolicSubgroup n F` in $\mathrm{GL}_{n+1}(F)$ equals $|F|^{n+1} - 1$. -/
theorem card_mirabolicRightCosets (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Quotient (QuotientGroup.rightRel (mirabolicSubgroup n F))) =
      Fintype.card F ^ (n + 1) - 1 := by
  rw [Fintype.card_congr (mirabolicRightCosetEquiv n F), card_nonzero_vec]

/-- Over a finite field $F$, the index $[\mathrm{GL}_{n+1}(F) : P_n(F)]$ equals $|F|^{n+1} - 1$. -/
theorem index_mirabolicSubgroup (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    (mirabolicSubgroup n F).index = Fintype.card F ^ (n + 1) - 1 := by
  classical
  rw [Subgroup.index_eq_card, Nat.card_congr (mirabolicQuotientEquiv n F),
    Nat.card_eq_fintype_card, card_nonzero_vec]

/-! ### 4. Classical Rank-2 and Rank-3 Witnesses and Non-Normality Sharpness -/

private lemma levi_mul_unipotent_eq_unipotent_mul_levi {n : ℕ} {R : Type*} [CommRing R]
    (h : Matrix.GeneralLinearGroup (Fin n) R) (v : Fin n → R) :
    mirabolicLeviHom n R h * mirabolicUnipotentHom n R (Multiplicative.ofAdd v) =
      mirabolicUnipotentHom n R (Multiplicative.ofAdd (Matrix.mulVec h.val v)) *
        mirabolicLeviHom n R h := by
  exact mul_inv_eq_iff_eq_mul.mp (mirabolicLeviHom_conj_mirabolicUnipotentHom h v)

/-- Levi factor $(2) \in \mathrm{GL}_1(\mathbb{Q})$ of `gl2RatMirabolicWitness`. -/
@[expose]
def gl2RatLeviFactor : Matrix.GeneralLinearGroup (Fin 1) ℚ :=
  Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 2 (by norm_num))

/-- Explicit rank-$2$ mirabolic witness $\begin{psmallmatrix} 2 & 3 \\ 0 & 1 \end{psmallmatrix}
\in P_1(\mathbb{Q}) \le \mathrm{GL}_2(\mathbb{Q})$. -/
@[expose]
def gl2RatMirabolicWitness : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![2, 3], ![0, 1]])
    (by norm_num [Matrix.det_fin_two])

private lemma gl2RatMirabolicWitness_eq_unipotent_mul_levi :
    gl2RatMirabolicWitness =
      mirabolicUnipotentHom 1 ℚ (Multiplicative.ofAdd ![3]) *
        mirabolicLeviHom 1 ℚ gl2RatLeviFactor := by
  apply Units.ext
  rw [unipotent_mul_levi_val]
  ext i j
  fin_cases i
  · fin_cases j
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl

/-- Verification of both left and right Levi--unipotent factorizations of
`gl2RatMirabolicWitness` in $\mathrm{GL}_2(\mathbb{Q})$. -/
theorem gl2RatMirabolicWitness_levi_decomp :
    gl2RatMirabolicWitness ∈ mirabolicSubgroup 1 ℚ ∧
      gl2RatMirabolicWitness =
        mirabolicLeviHom 1 ℚ gl2RatLeviFactor *
          mirabolicUnipotentHom 1 ℚ (Multiplicative.ofAdd ![3 / 2]) ∧
      gl2RatMirabolicWitness =
        mirabolicUnipotentHom 1 ℚ (Multiplicative.ofAdd ![3]) *
          mirabolicLeviHom 1 ℚ gl2RatLeviFactor := by
  have hrhs := gl2RatMirabolicWitness_eq_unipotent_mul_levi
  have hmv : Matrix.mulVec gl2RatLeviFactor.val ![3 / 2] = ![3] := by
    ext i
    fin_cases i
    norm_num [gl2RatLeviFactor, Matrix.mulVec, dotProduct, Matrix.scalar_apply]
  refine ⟨?_, ?_, hrhs⟩
  · rw [hrhs]
    exact Subgroup.mul_mem _ (mirabolicUnipotentHom_mem_mirabolicSubgroup 1 ℚ _)
      (mirabolicLeviHom_mem_mirabolicSubgroup 1 ℚ _)
  · rw [levi_mul_unipotent_eq_unipotent_mul_levi, hmv, hrhs]

/-- Unimodular Levi factor $\begin{psmallmatrix} 2 & 1 \\ 1 & 1 \end{psmallmatrix} \in
\mathrm{GL}_2(\mathbb{Q})$. -/
@[expose]
def gl3RatLeviFactor : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![2, 1], ![1, 1]])
    (by norm_num [Matrix.det_fin_two])

/-- Explicit rank-$3$ mirabolic witness $\begin{psmallmatrix} 2 & 1 & 11 \\ 1 & 1 & 8 \\
0 & 0 & 1 \end{psmallmatrix} \in P_2(\mathbb{Q}) \le \mathrm{GL}_3(\mathbb{Q})$. -/
@[expose]
def gl3RatMirabolicWitness : Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![2, 1, 11], ![1, 1, 8], ![0, 0, 1]])
    (by norm_num [Matrix.det_fin_three])

private lemma gl3RatMirabolicWitness_eq_unipotent_mul_levi :
    gl3RatMirabolicWitness =
      mirabolicUnipotentHom 2 ℚ (Multiplicative.ofAdd ![11, 8]) *
        mirabolicLeviHom 2 ℚ gl3RatLeviFactor := by
  apply Units.ext
  rw [unipotent_mul_levi_val]
  ext i j
  fin_cases i
  · fin_cases j
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl

/-- Verification of both left and right Levi--unipotent factorizations of
`gl3RatMirabolicWitness` in $\mathrm{GL}_3(\mathbb{Q})$. -/
theorem gl3RatMirabolicWitness_levi_decomp :
    gl3RatMirabolicWitness ∈ mirabolicSubgroup 2 ℚ ∧
      gl3RatMirabolicWitness =
        mirabolicLeviHom 2 ℚ gl3RatLeviFactor *
          mirabolicUnipotentHom 2 ℚ (Multiplicative.ofAdd ![3, 5]) ∧
      gl3RatMirabolicWitness =
        mirabolicUnipotentHom 2 ℚ (Multiplicative.ofAdd ![11, 8]) *
          mirabolicLeviHom 2 ℚ gl3RatLeviFactor := by
  have hrhs := gl3RatMirabolicWitness_eq_unipotent_mul_levi
  have hmv : Matrix.mulVec gl3RatLeviFactor.val ![3, 5] = ![11, 8] := by
    ext i
    fin_cases i
    · norm_num [gl3RatLeviFactor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · norm_num [gl3RatLeviFactor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, hrhs⟩
  · rw [hrhs]
    exact Subgroup.mul_mem _ (mirabolicUnipotentHom_mem_mirabolicSubgroup 2 ℚ _)
      (mirabolicLeviHom_mem_mirabolicSubgroup 2 ℚ _)
  · rw [levi_mul_unipotent_eq_unipotent_mul_levi, hmv, hrhs]

/-- Exact index $[\mathrm{GL}_2(\mathbb{F}_2) : P_1(\mathbb{F}_2)] = 2^2 - 1 = 3$. -/
theorem index_mirabolicSubgroup_one_zmod_two :
    (mirabolicSubgroup 1 (ZMod 2)).index = 3 := by
  rw [index_mirabolicSubgroup 1 (ZMod 2), ZMod.card 2]
  norm_num

/-- Exact right-coset count $|P_1(\mathbb{F}_2) \backslash \mathrm{GL}_2(\mathbb{F}_2)| = 3$. -/
theorem card_mirabolicRightCosets_one_zmod_two :
    Fintype.card (Quotient (QuotientGroup.rightRel (mirabolicSubgroup 1 (ZMod 2)))) = 3 := by
  rw [card_mirabolicRightCosets 1 (ZMod 2), ZMod.card 2]
  norm_num

/-- Exact index $[\mathrm{GL}_3(\mathbb{F}_2) : P_2(\mathbb{F}_2)] = 2^3 - 1 = 7$. -/
theorem index_mirabolicSubgroup_two_zmod_two :
    (mirabolicSubgroup 2 (ZMod 2)).index = 7 := by
  rw [index_mirabolicSubgroup 2 (ZMod 2), ZMod.card 2]
  norm_num

/-- Exact right-coset count $|P_2(\mathbb{F}_2) \backslash \mathrm{GL}_3(\mathbb{F}_2)| = 7$. -/
theorem card_mirabolicRightCosets_two_zmod_two :
    Fintype.card (Quotient (QuotientGroup.rightRel (mirabolicSubgroup 2 (ZMod 2)))) = 7 := by
  rw [card_mirabolicRightCosets 2 (ZMod 2), ZMod.card 2]
  norm_num

/-- In rank $1$ ($n = 0$), `mirabolicSubgroup 0 R` is the trivial subgroup $\bot$ of
$\mathrm{GL}_1(R)$. -/
theorem mirabolicSubgroup_zero_eq_bot (R : Type*) [CommRing R] :
    mirabolicSubgroup 0 R = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Subgroup.mem_bot]
  have hlast : bottomRow p (Fin.last 0) = stdBottomVec 0 R (Fin.last 0) :=
    congrFun hp (Fin.last 0)
  rw [bottomRow_apply, stdBottomVec_last] at hlast
  ext i j
  fin_cases i
  fin_cases j
  exact hlast

/-- Degenerate $n = 0$ case: `mirabolicSubgroup 0 R` is normal in $\mathrm{GL}_1(R)$. -/
theorem normal_mirabolicSubgroup_zero (R : Type*) [CommRing R] :
    (mirabolicSubgroup 0 R).Normal := by
  rw [mirabolicSubgroup_zero_eq_bot]
  exact Subgroup.normal_bot

/-- Sharpness of non-normality: for every $n \ge 1$ and every nontrivial commutative ring $R$,
`mirabolicSubgroup n R` is not normal in $\mathrm{GL}_{n+1}(R)$. -/
theorem not_normal_mirabolicSubgroup {n : ℕ} (R : Type*) [CommRing R] [Nontrivial R]
    (hn : 1 ≤ n) : ¬ (mirabolicSubgroup n R).Normal := by
  intro hnorm
  set i₀ : Fin n := ⟨0, hn⟩
  set u := mirabolicUnipotentHom n R (Multiplicative.ofAdd (fun _ ↦ (1 : R)))
  have hu : u ∈ mirabolicSubgroup n R :=
    mirabolicUnipotentHom_mem_mirabolicSubgroup n R _
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀.castSucc (Fin.last n)
  have hσ : ∀ i, σ (σ i) = i := fun i ↦ Equiv.swap_apply_self i₀.castSucc (Fin.last n) i
  set w := involPermGL (R := R) σ hσ
  have hconj : w * u * w⁻¹ ∈ mirabolicSubgroup n R :=
    hnorm.conj_mem u hu w
  have hentry_zero : (w * u * w⁻¹).val (Fin.last n) i₀.castSucc = 0 :=
    (mem_mirabolicSubgroup_iff_entries.mp hconj).1 i₀
  have hentry_one : (w * u * w⁻¹).val (Fin.last n) i₀.castSucc = 1 := by
    rw [involPermGL_conj_val_apply]
    have h1 : σ (Fin.last n) = i₀.castSucc := Equiv.swap_apply_right i₀.castSucc (Fin.last n)
    have h2 : σ i₀.castSucc = Fin.last n := Equiv.swap_apply_left i₀.castSucc (Fin.last n)
    rw [h1, h2]
    simp [u]
  exact one_ne_zero (hentry_one.symm.trans hentry_zero)

/-- Over $\mathbb{Q}$, the mirabolic subgroup $P_n(\mathbb{Q})$ is not normal in
$\mathrm{GL}_{n+1}(\mathbb{Q})$ for every $n \ge 1$. -/
theorem not_normal_mirabolicSubgroup_rat {n : ℕ} (hn : 1 ≤ n) :
    ¬ (mirabolicSubgroup n ℚ).Normal :=
  not_normal_mirabolicSubgroup ℚ hn

end PaperLib.RankinSelbergConvolution.Mirabolic
