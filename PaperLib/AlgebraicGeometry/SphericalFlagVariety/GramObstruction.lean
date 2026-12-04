module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.DoubleFlagCriterion
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ClassicalPoints

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Gram-Invariant Framework and Type `C_l` Obstructions

This module proves non-sphericity of the symmetric double flag for every proper non-spherical
parabolic subset `J` in type `C_l` (`l ≥ 3`), and exports shared Gram-invariant and root-count
helpers reused for types `B_l` and `D_l`:

- For intermediate maximal parabolics (`2 ≤ m ≤ l - 1` in `B_l, C_l` and `2 ≤ m ≤ l - 2` in `D_l`),
  we construct an explicit `B`-invariant rational function `P / Q` from the `2 × 2` adjugate Gram
  matrix `Y(g₀, g₁) = S(g₀) * adj(U(g₀)ᵀ Ω U(g₁))ᵀ * S(g₁)ᵀ` and separate two explicit pairs.
- For the remaining non-maximal pairs `{0, l - 1}ᶜ` (in `B_l, C_l, D_l`), `{l - 2, l - 1}ᶜ` (in
  `D_l`), and `{0, l - 2}ᶜ` (via `graphPermD`), we derive a contradiction from the root-count bound
  `4 * finrank(parabolicNilradical J) ≤ numRoots + 2 * rank`.

## Main declarations

Under `TauCeti.DynkinType`:
- General Gram-invariant API: `gramU`, `gramS`, `gramM`, `gramY`, `gramP`, `gramQ`, `topSub`,
  `botTwo` (with `_def` lemmas), `gramY_transform`, `gramPQ_congruence`, and
  `not_isLieSphericalDoubleFlag_of_gramWitness` (general `(B × P_J × P_J)`-invariant obstruction).
- `not_isLieSphericalDoubleFlag_of_antiDiag_upperId`: specialized Gram-invariant obstruction from an
  anti-diagonal `±1` witness `g0` and two upper-identity witnesses `g1_0, g1_1` separating `P / Q`.
- `upperId_mul`: closure under matrix multiplication of agreement with the identity on rows `< m`.
- `single_mulVec_eq`: action of `Matrix.single p q a` on a vector `v`.
- `mat_apply_eq_mulVec`: extracting entry `M r c` via `M *ᵥ Pi.single c 1`.
- `not_isLieSphericalDoubleFlag_of_nilradical_indep`: nilradical rank obstruction from a linearly
  independent family in `D.matrixRep K` exceeding `(numRoots + 2 * rank) / 4`.
- `two_mul_card_strictPairs`: counting identity
  `2 * |{(a, b) : Fin n × Fin n | a < b}| + n = n * n`.
- `not_isLieSphericalDoubleFlag_C`: non-sphericity of every proper parabolic `J` in type `C_l`
  (`l ≥ 3`) other than `{0}ᶜ` and `{l - 1}ᶜ`.
-/

public section

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.DynkinType

universe u

section GramHelpers

/-- First `m` columns `U(X) ∈ Mat_{n × m}(R)` of a square matrix `X ∈ Mat_{n × n}(R)`. -/
def gramU {R : Type*} {n m : ℕ} (hm : m ≤ n) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin m) R :=
  Matrix.of fun r c ↦ X r ⟨c.1, by omega⟩

/-- Definitional entry formula for `gramU`. -/
@[simp] theorem gramU_apply {R : Type*} {n m : ℕ} (hm : m ≤ n) (X : Matrix (Fin n) (Fin n) R)
    (r : Fin n) (c : Fin m) : gramU hm X r c = X r ⟨c.1, by omega⟩ := by rfl

/-- Last two rows `S(X) ∈ Mat_{2 × m}(R)` of the first `m` columns of `X ∈ Mat_{n × n}(R)`. -/
def gramS {R : Type*} {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin 2) (Fin m) R :=
  Matrix.of fun r c ↦ X ⟨n - 2 + r.1, by omega⟩ ⟨c.1, by omega⟩

/-- Definitional entry formula for `gramS`. -/
@[simp] theorem gramS_apply {R : Type*} {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    (X : Matrix (Fin n) (Fin n) R) (r : Fin 2) (c : Fin m) :
    gramS hn hm X r c = X ⟨n - 2 + r.1, by omega⟩ ⟨c.1, by omega⟩ := by rfl

/-- The `m × m` Gram matrix `U(X0)ᵀ * Ω * U(X1)` with respect to the bilinear form `Ω`. -/
def gramM {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n)
    (Ω X0 X1 : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  (gramU hm X0)ᵀ * Ω * gramU hm X1

/-- Definitional formula for `gramM`. -/
theorem gramM_def {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n)
    (Ω X0 X1 : Matrix (Fin n) (Fin n) R) :
    gramM hm Ω X0 X1 = (gramU hm X0)ᵀ * Ω * gramU hm X1 := by rfl

/-- The `2 × 2` adjugate Gram matrix `S(X0) * adj(U(X0)ᵀ * Ω * U(X1))ᵀ * S(X1)ᵀ`. -/
def gramY {R : Type*} [CommRing R] {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    (Ω X0 X1 : Matrix (Fin n) (Fin n) R) : Matrix (Fin 2) (Fin 2) R :=
  gramS hn hm X0 * (gramM hm Ω X0 X1).adjugateᵀ * (gramS hn hm X1)ᵀ

/-- Definitional formula for `gramY`. -/
theorem gramY_def {R : Type*} [CommRing R] {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    (Ω X0 X1 : Matrix (Fin n) (Fin n) R) :
    gramY hn hm Ω X0 X1 = gramS hn hm X0 * (gramM hm Ω X0 X1).adjugateᵀ * (gramS hn hm X1)ᵀ := by
  rfl

/-- Numerator polynomial `P(Y) = (Y 0 1 - Y 1 0) ^ 2` of the Gram rational invariant. -/
def gramP {R : Type*} [CommRing R] (Y : Matrix (Fin 2) (Fin 2) R) : R :=
  (Y 0 1 - Y 1 0) ^ 2

/-- Definitional formula for `gramP`. -/
theorem gramP_def {R : Type*} [CommRing R] (Y : Matrix (Fin 2) (Fin 2) R) :
    gramP Y = (Y 0 1 - Y 1 0) ^ 2 := by rfl

/-- Denominator polynomial `Q(Y) = Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0` (determinant of `Y`). -/
def gramQ {R : Type*} [CommRing R] (Y : Matrix (Fin 2) (Fin 2) R) : R :=
  Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0

/-- Definitional formula for `gramQ`. -/
theorem gramQ_def {R : Type*} [CommRing R] (Y : Matrix (Fin 2) (Fin 2) R) :
    gramQ Y = Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 := by rfl

/-- Leading `m × m` principal submatrix of `P ∈ Mat_{n × n}(R)`. -/
def topSub {R : Type*} {n m : ℕ} (hm : m ≤ n) (P : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c ↦ P ⟨r.1, by omega⟩ ⟨c.1, by omega⟩

/-- Definitional entry formula for `topSub`. -/
@[simp] theorem topSub_apply {R : Type*} {n m : ℕ} (hm : m ≤ n) (P : Matrix (Fin n) (Fin n) R)
    (r c : Fin m) : topSub hm P r c = P ⟨r.1, by omega⟩ ⟨c.1, by omega⟩ := by rfl

/-- Bottom-right `2 × 2` principal submatrix of `B ∈ Mat_{n × n}(R)`. -/
def botTwo {R : Type*} {n : ℕ} (hn : 2 ≤ n) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun r c ↦ B ⟨n - 2 + r.1, by omega⟩ ⟨n - 2 + c.1, by omega⟩

/-- Definitional entry formula for `botTwo`. -/
@[simp] theorem botTwo_apply {R : Type*} {n : ℕ} (hn : 2 ≤ n) (B : Matrix (Fin n) (Fin n) R)
    (r c : Fin 2) : botTwo hn B r c = B ⟨n - 2 + r.1, by omega⟩ ⟨n - 2 + c.1, by omega⟩ := by rfl

private theorem gramU_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n m : ℕ}
    (hm : m ≤ n) (X : Matrix (Fin n) (Fin n) R) :
    (gramU hm X).map f = gramU hm (X.map f) := by
  ext r c; rfl

private theorem gramS_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n m : ℕ}
    (hn : 2 ≤ n) (hm : m ≤ n) (X : Matrix (Fin n) (Fin n) R) :
    (gramS hn hm X).map f = gramS hn hm (X.map f) := by
  ext r c; rfl

private theorem gramM_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n m : ℕ}
    (hm : m ≤ n) (Ω X0 X1 : Matrix (Fin n) (Fin n) R) :
    (gramM hm Ω X0 X1).map f = gramM hm (Ω.map f) (X0.map f) (X1.map f) := by
  simp only [gramM, Matrix.map_mul, Matrix.transpose_map, gramU_map]

private theorem gramY_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n m : ℕ}
    (hn : 2 ≤ n) (hm : m ≤ n) (Ω X0 X1 : Matrix (Fin n) (Fin n) R) :
    (gramY hn hm Ω X0 X1).map f = gramY hn hm (Ω.map f) (X0.map f) (X1.map f) := by
  have hadj : ((gramM hm Ω X0 X1).adjugate).map f = ((gramM hm Ω X0 X1).map f).adjugate := by
    simpa only [RingHom.mapMatrix_apply] using RingHom.map_adjugate f (gramM hm Ω X0 X1)
  simp only [gramY, Matrix.map_mul, Matrix.transpose_map, hadj, gramM_map, gramS_map]

private theorem map_gramP {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Y : Matrix (Fin 2) (Fin 2) R) : f (gramP Y) = gramP (Y.map f) := by
  simp only [gramP, map_pow, map_sub, Matrix.map_apply]

private theorem map_gramQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Y : Matrix (Fin 2) (Fin 2) R) : f (gramQ Y) = gramQ (Y.map f) := by
  simp only [gramQ, map_sub, map_mul, Matrix.map_apply]

private theorem gramU_mul {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n)
    (B X P : Matrix (Fin n) (Fin n) R)
    (hP : ∀ r s : Fin n, s.1 < m → m ≤ r.1 → P r s = 0) :
    gramU hm (B * X * P) = B * gramU hm X * topSub hm P := by
  ext r c
  rw [gramU, Matrix.of_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hsub : (∑ k : Fin n, (B * X) r k * P k ⟨c.1, by omega⟩) =
      ∑ k ∈ Finset.image (fun j : Fin m ↦ (⟨j.1, by omega⟩ : Fin n)) Finset.univ,
        (B * X) r k * P k ⟨c.1, by omega⟩ := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hge : m ≤ k.1 := by
      by_contra hlt
      exact hk (Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    rw [hP k ⟨c.1, by omega⟩ c.2 hge, mul_zero]
  rw [hsub, Finset.sum_image (f := fun k ↦ (B * X) r k * P k ⟨c.1, by omega⟩)
    (g := fun j : Fin m ↦ (⟨j.1, by omega⟩ : Fin n))
    (fun x _ y _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

private theorem gramS_mul {R : Type*} [CommRing R] {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    (B X P : Matrix (Fin n) (Fin n) R)
    (hB : ∀ r s : Fin n, s < r → B r s = 0)
    (hP : ∀ r s : Fin n, s.1 < m → m ≤ r.1 → P r s = 0) :
    gramS hn hm (B * X * P) = botTwo hn B * gramS hn hm X * topSub hm P := by
  ext r c
  rw [gramS, Matrix.of_apply, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_assoc,
    Matrix.mul_apply]
  have hsub : (∑ k : Fin n, B ⟨n - 2 + r.1, by omega⟩ k * (X * P) k ⟨c.1, by omega⟩) =
      ∑ k ∈ Finset.image (fun j : Fin 2 ↦ (⟨n - 2 + j.1, by omega⟩ : Fin n)) Finset.univ,
        B ⟨n - 2 + r.1, by omega⟩ k * (X * P) k ⟨c.1, by omega⟩ := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hlt : k.1 < n - 2 := by
      by_contra hge
      exact hk (Finset.mem_image.mpr ⟨⟨k.1 - (n - 2), by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp; omega)⟩)
    rw [hB _ k (Fin.lt_def.mpr (by dsimp; omega)), zero_mul]
  rw [hsub, Finset.sum_image (f := fun k ↦ B ⟨n - 2 + r.1, by omega⟩ k * (X * P) k ⟨c.1, by omega⟩)
    (g := fun j : Fin 2 ↦ (⟨n - 2 + j.1, by omega⟩ : Fin n))
    (fun x _ y _ h ↦ Fin.ext (by
      have hv : n - 2 + x.1 = n - 2 + y.1 := congrArg (Fin.val : Fin n → ℕ) h; omega))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsubP : (∑ k : Fin n, X ⟨n - 2 + j.1, by omega⟩ k * P k ⟨c.1, by omega⟩) =
      ∑ k ∈ Finset.image (fun t : Fin m ↦ (⟨t.1, by omega⟩ : Fin n)) Finset.univ,
        X ⟨n - 2 + j.1, by omega⟩ k * P k ⟨c.1, by omega⟩ := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hge : m ≤ k.1 := by
      by_contra hlt
      exact hk (Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    rw [hP k ⟨c.1, by omega⟩ c.2 hge, mul_zero]
  rw [hsubP, Finset.sum_image (f := fun k ↦ X ⟨n - 2 + j.1, by omega⟩ k * P k ⟨c.1, by omega⟩)
    (g := fun t : Fin m ↦ (⟨t.1, by omega⟩ : Fin n))
    (fun x _ y _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))]
  rfl

/-- Covariance of `gramY` under left multiplication by an upper-triangular `Ω`-preserving matrix `B`
and right multiplication by block-upper-triangular matrices `P0, P1` stabilizing the first `m`
coordinate vectors. -/
theorem gramY_transform {R : Type*} [CommRing R] {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    (Ω B P0 P1 X0 X1 : Matrix (Fin n) (Fin n) R)
    (hBΩ : Bᵀ * Ω * B = Ω)
    (hB : ∀ r s : Fin n, s < r → B r s = 0)
    (hP0 : ∀ r s : Fin n, s.1 < m → m ≤ r.1 → P0 r s = 0)
    (hP1 : ∀ r s : Fin n, s.1 < m → m ≤ r.1 → P1 r s = 0) :
    gramY hn hm Ω (B * X0 * P0) (B * X1 * P1) =
      ((topSub hm P0).det * (topSub hm P1).det) •
        (botTwo hn B * gramY hn hm Ω X0 X1 * (botTwo hn B)ᵀ) := by
  let P0t := topSub hm P0
  let P1t := topSub hm P1
  let B2 := botTwo hn B
  have hM : gramM hm Ω (B * X0 * P0) (B * X1 * P1) = P0tᵀ * gramM hm Ω X0 X1 * P1t := by
    change (gramU hm (B * X0 * P0))ᵀ * Ω * gramU hm (B * X1 * P1) = _
    rw [gramU_mul hm B X0 P0 hP0, gramU_mul hm B X1 P1 hP1]
    calc (B * gramU hm X0 * P0t)ᵀ * Ω * (B * gramU hm X1 * P1t)
        = P0tᵀ * (gramU hm X0)ᵀ * (Bᵀ * Ω * B) * gramU hm X1 * P1t := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P0tᵀ * gramM hm Ω X0 X1 * P1t := by
            rw [hBΩ]; simp only [gramM, Matrix.mul_assoc]
  have hadj : (gramM hm Ω (B * X0 * P0) (B * X1 * P1)).adjugateᵀ =
      P0t.adjugate * (gramM hm Ω X0 X1).adjugateᵀ * P1t.adjugateᵀ := by
    rw [hM, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.transpose_mul,
      Matrix.transpose_mul,
      Matrix.adjugate_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hP0_mul : P0t * P0t.adjugate = P0t.det • (1 : Matrix (Fin m) (Fin m) R) :=
    Matrix.mul_adjugate P0t
  have hP1_mul : P1t.adjugateᵀ * P1tᵀ = P1t.det • (1 : Matrix (Fin m) (Fin m) R) := by
    rw [← Matrix.transpose_mul, Matrix.mul_adjugate, Matrix.transpose_smul, Matrix.transpose_one]
  change gramS hn hm (B * X0 * P0) * (gramM hm Ω (B * X0 * P0) (B * X1 * P1)).adjugateᵀ *
      (gramS hn hm (B * X1 * P1))ᵀ = _
  rw [gramS_mul hn hm B X0 P0 hB hP0, gramS_mul hn hm B X1 P1 hB hP1, hadj, Matrix.transpose_mul,
    Matrix.transpose_mul]
  calc B2 * gramS hn hm X0 * P0t * (P0t.adjugate * (gramM hm Ω X0 X1).adjugateᵀ * P1t.adjugateᵀ) *
        (P1tᵀ * ((gramS hn hm X1)ᵀ * B2ᵀ))
      = B2 * gramS hn hm X0 * (P0t * P0t.adjugate) * (gramM hm Ω X0 X1).adjugateᵀ *
          (P1t.adjugateᵀ * P1tᵀ) * (gramS hn hm X1)ᵀ * B2ᵀ := by simp only [Matrix.mul_assoc]
    _ = B2 * gramS hn hm X0 * (P0t.det • (1 : Matrix (Fin m) (Fin m) R)) *
          (gramM hm Ω X0 X1).adjugateᵀ * (P1t.det • (1 : Matrix (Fin m) (Fin m) R)) *
          (gramS hn hm X1)ᵀ * B2ᵀ := by rw [hP0_mul, hP1_mul]
    _ = (P0t.det * P1t.det) • (B2 * gramY hn hm Ω X0 X1 * B2ᵀ) := by
          simp only [gramY, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
            Matrix.mul_assoc, mul_comm P1t.det P0t.det]

/-- Cross-multiplied congruence invariance of the ratio `gramP / gramQ` under scalar scaling and
congruence `Y ↦ c • (B2 * Y * B2ᵀ)` on `2 × 2` matrices. -/
theorem gramPQ_congruence {R : Type*} [CommRing R] (c : R)
    (B2 Y : Matrix (Fin 2) (Fin 2) R) :
    let Y' := c • (B2 * Y * B2ᵀ)
    gramP Y' * gramQ Y = gramP Y * gramQ Y' := by
  intro Y'
  have hY' : ∀ i j : Fin 2, Y' i j = c *
      ((B2 i 0 * Y 0 0 + B2 i 1 * Y 1 0) * B2 j 0 +
       (B2 i 0 * Y 0 1 + B2 i 1 * Y 1 1) * B2 j 1) := fun i j ↦ by
    simp only [Y', Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      smul_eq_mul]
  simp only [gramP, gramQ, hY']
  ring

/-- **General Gram-invariant obstruction**: over an algebraically closed field `K` of characteristic
zero, if `G_D(K)` preserves a bilinear form `Ω`, `B_D(K)` is upper-triangular, `P_{D,J}(K)`
stabilizes the first `m` coordinate vectors, and `(g0, g1_0), (g0, g1_1)` separate the rational
invariant `gramP / gramQ` with `gramQ (gramY hn hm Ω g0 g1_0) ≠ 0`, then `J` is not Lie-spherical
for the symmetric double flag. -/
theorem not_isLieSphericalDoubleFlag_of_gramWitness
    {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin t.rank)} {m : ℕ} (hn : 2 ≤ D.dim) (hm : m ≤ D.dim)
    (Ω : Matrix (Fin D.dim) (Fin D.dim) K)
    (hΩ : ∀ g : D.points K,
      ((g : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)ᵀ * Ω *
        ((g : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) = Ω)
    (hB : ∀ (b : D.borelSubgroup K) (r s : Fin D.dim), s < r →
      ((b.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r s = 0)
    (hP : ∀ (p : D.standardParabolic K J) (r s : Fin D.dim), s.1 < m → m ≤ r.1 →
      ((p.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r s = 0)
    (g0 g1_0 g1_1 : D.points K)
    (hQ0 : gramQ (gramY hn hm Ω
      ((g0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
      ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) ≠ 0)
    (hsep : gramP (gramY hn hm Ω
        ((g0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
        ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) *
      gramQ (gramY hn hm Ω
        ((g0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
        ((g1_1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) ≠
      gramP (gramY hn hm Ω
        ((g0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
        ((g1_1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)) *
      gramQ (gramY hn hm Ω
        ((g0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
        ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K))) :
    ¬ t.IsLieSphericalDoubleFlag ht K J := by
  let R := MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K
  let X0 : Matrix (Fin D.dim) (Fin D.dim) R := Matrix.of fun r c ↦ MvPolynomial.X (0, r, c)
  let X1 : Matrix (Fin D.dim) (Fin D.dim) R := Matrix.of fun r c ↦ MvPolynomial.X (1, r, c)
  let ΩR : Matrix (Fin D.dim) (Fin D.dim) R := Ω.map MvPolynomial.C
  let P : R := gramP (gramY hn hm ΩR X0 X1)
  let Q : R := gramQ (gramY hn hm ΩR X0 X1)
  let toM (g : D.points K) : Matrix (Fin D.dim) (Fin D.dim) K := (g : GL (Fin D.dim) K)
  have hevalY : ∀ h : Fin 2 → D.points K,
      (gramY hn hm ΩR X0 X1).map (MvPolynomial.eval fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        toM (h q.1) q.2.1 q.2.2) = gramY hn hm Ω (toM (h 0)) (toM (h 1)) := fun h ↦ by
    let ev := MvPolynomial.eval fun q : Fin 2 × Fin D.dim × Fin D.dim ↦ toM (h q.1) q.2.1 q.2.2
    have hΩmap : ΩR.map ev = Ω := by
      ext r c; simp only [Matrix.map_apply, ΩR, ev, MvPolynomial.eval_C]
    have hX0 : X0.map ev = toM (h 0) := by
      ext r c; simp only [Matrix.map_apply, X0, Matrix.of_apply, ev, MvPolynomial.eval_X]
    have hX1 : X1.map ev = toM (h 1) := by
      ext r c; simp only [Matrix.map_apply, X1, Matrix.of_apply, ev, MvPolynomial.eval_X]
    change (gramY hn hm ΩR X0 X1).map ev = _
    rw [gramY_map, hΩmap, hX0, hX1]
  have hevalP : ∀ h : Fin 2 → D.points K,
      MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦ toM (h q.1) q.2.1 q.2.2) P =
        gramP (gramY hn hm Ω (toM (h 0)) (toM (h 1))) := fun h ↦ by
    change (MvPolynomial.eval _) (gramP (gramY hn hm ΩR X0 X1)) = _
    rw [map_gramP, hevalY]
  have hevalQ : ∀ h : Fin 2 → D.points K,
      MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦ toM (h q.1) q.2.1 q.2.2) Q =
        gramQ (gramY hn hm Ω (toM (h 0)) (toM (h 1))) := fun h ↦ by
    change (MvPolynomial.eval _) (gramQ (gramY hn hm ΩR X0 X1)) = _
    rw [map_gramQ, hevalY]
  refine D.not_isLieSphericalDoubleFlag_of_rationalInvariant K J P Q ?_ ![g0, g1_0] ![g0, g1_1]
    ?_ ?_
  · intro g B p0 p1 evalM g' _ _
    change MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        toM (g' q.1) q.2.1 q.2.2) P *
      MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦ toM (g q.1) q.2.1 q.2.2) Q =
      MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦ toM (g q.1) q.2.1 q.2.2) P *
      MvPolynomial.eval (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
        toM (g' q.1) q.2.1 q.2.2) Q
    rw [hevalP, hevalQ, hevalP, hevalQ]
    simp only [g', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hg0 : toM ((B : D.points K) * g 0 * p0) = toM B.1 * toM (g 0) * toM p0.1 := rfl
    have hg1 : toM ((B : D.points K) * g 1 * p1) = toM B.1 * toM (g 1) * toM p1.1 := rfl
    rw [hg0, hg1, gramY_transform hn hm Ω (toM B.1) (toM p0.1) (toM p1.1) (toM (g 0)) (toM (g 1))
      (hΩ B.1) (hB B) (hP p0) (hP p1)]
    exact gramPQ_congruence _ _ _
  · rw [hevalQ]; simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hQ0
  · rw [hevalP, hevalQ, hevalP, hevalQ]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hsep

private theorem gramPQ_of_antiDiag_upperId {K : Type u} [Field K] {n m : ℕ}
    (hm2 : 2 ≤ m) (hmn : m + 2 ≤ n) (hn : 2 ≤ n) (hm : m ≤ n)
    (Ω X0 X1 : Matrix (Fin n) (Fin n) K) (ε : Fin n → K) (hε : ∀ c, ε c * ε c = 1)
    (s0 : K) (hs0 : s0 * s0 = 1)
    (hΩ : ∀ (i : Fin m) (k : Fin n), Ω ⟨n - 1 - i.1, by omega⟩ k = if k.1 = i.1 then s0 else 0)
    (hX0 : ∀ r c : Fin n, c.1 < m → X0 r c = if r.1 = n - 1 - c.1 then ε c else 0)
    (hX1 : ∀ r c : Fin n, r.1 < m → X1 r c = if r = c then 1 else 0) :
    gramP (gramY hn hm Ω X0 X1) =
        (X1 ⟨n - 1, by omega⟩ ⟨1, by omega⟩ - X1 ⟨n - 2, by omega⟩ ⟨0, by omega⟩) ^ 2 ∧
      gramQ (gramY hn hm Ω X0 X1) =
        X1 ⟨n - 2, by omega⟩ ⟨1, by omega⟩ * X1 ⟨n - 1, by omega⟩ ⟨0, by omega⟩ -
          X1 ⟨n - 2, by omega⟩ ⟨0, by omega⟩ * X1 ⟨n - 1, by omega⟩ ⟨1, by omega⟩ := by
  let d : Fin m → K := fun i ↦ ε ⟨i.1, by omega⟩ * s0
  have hd_sq : ∀ i : Fin m, d i * d i = 1 := fun i ↦ by
    dsimp only [d]; linear_combination s0 * s0 * hε ⟨i.1, by omega⟩ + hs0
  have hM : gramM hm Ω X0 X1 = Matrix.diagonal d := by
    ext i j
    rw [gramM, Matrix.mul_apply, Matrix.diagonal_apply]
    have h1 : ∀ k : Fin n, ((gramU hm X0)ᵀ * Ω) i k =
        if k.1 = i.1 then d i else 0 := fun k ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨n - 1 - i.1, by omega⟩]
      · simp only [Matrix.transpose_apply, gramU, Matrix.of_apply,
          hX0 ⟨n - 1 - i.1, by omega⟩ ⟨i.1, by omega⟩ i.2, ↓reduceIte, hΩ i k, mul_ite, mul_zero,
          d]
      · intro r _ hr
        have hne : r.1 ≠ n - 1 - i.1 := fun h ↦ hr (Fin.ext h)
        simp only [Matrix.transpose_apply, gramU, Matrix.of_apply,
          hX0 r ⟨i.1, by omega⟩ i.2, eq_false hne, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [h1]
    rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
    · simp only [↓reduceIte, gramU, Matrix.of_apply, hX1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ i.2]
      have hiff : ((⟨i.1, by omega⟩ : Fin n) = ⟨j.1, by omega⟩) ↔ i = j := by
        simp only [Fin.ext_iff]
      simp only [hiff, mul_ite, mul_one, mul_zero]
    · intro k _ hk
      have hne : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
      simp only [eq_false hne, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hM_sq : (gramM hm Ω X0 X1) * (gramM hm Ω X0 X1) = 1 := by
    rw [hM, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply, hd_sq]
  have hdet_sq : (gramM hm Ω X0 X1).det * (gramM hm Ω X0 X1).det = 1 := by
    rw [← Matrix.det_mul, hM_sq, Matrix.det_one]
  have hadj : (gramM hm Ω X0 X1).adjugateᵀ =
      (gramM hm Ω X0 X1).det • Matrix.diagonal d := by
    have h1 : (gramM hm Ω X0 X1).adjugate =
        (gramM hm Ω X0 X1).det • Matrix.diagonal d := by
      calc (gramM hm Ω X0 X1).adjugate
          = 1 * (gramM hm Ω X0 X1).adjugate := (Matrix.one_mul _).symm
        _ = (gramM hm Ω X0 X1 * gramM hm Ω X0 X1) *
              (gramM hm Ω X0 X1).adjugate := by rw [hM_sq]
        _ = gramM hm Ω X0 X1 *
              (gramM hm Ω X0 X1 * (gramM hm Ω X0 X1).adjugate) :=
              Matrix.mul_assoc _ _ _
        _ = gramM hm Ω X0 X1 * ((gramM hm Ω X0 X1).det • 1) := by
              rw [Matrix.mul_adjugate]
        _ = (gramM hm Ω X0 X1).det • Matrix.diagonal d := by
              rw [Matrix.mul_smul, Matrix.mul_one, hM]
    rw [h1, Matrix.transpose_smul, Matrix.diagonal_transpose]
  let c : K := (gramM hm Ω X0 X1).det * s0
  have hc_sq : c * c = 1 := by
    dsimp only [c]; linear_combination s0 * s0 * hdet_sq + hs0
  have hY : ∀ r q : Fin 2, gramY hn hm Ω X0 X1 r q =
      c * X1 ⟨n - 2 + q.1, by omega⟩ ⟨1 - r.1, by omega⟩ := fun r q ↦ by
    rw [gramY, hadj, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply]
    let k0 : Fin m := ⟨1 - r.1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · rw [Matrix.mul_apply, Finset.sum_eq_single k0]
      · simp only [gramS, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply_eq, d, c,
          k0, hX0 ⟨n - 2 + r.1, by omega⟩ ⟨1 - r.1, by omega⟩ (by dsimp; omega),
          eq_true (show n - 2 + r.1 = n - 1 - (1 - r.1) by omega), ↓reduceIte]
        have hεk := hε ⟨1 - r.1, by omega⟩
        linear_combination (gramM hm Ω X0 X1).det * s0 *
          X1 ⟨n - 2 + q.1, by omega⟩ ⟨1 - r.1, by omega⟩ * hεk
      · intro j _ hj; simp only [Matrix.diagonal_apply_ne _ hj, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      have h0 : (gramS hn hm X0 * Matrix.diagonal d) r k = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k]
        · have hne : n - 2 + r.1 ≠ n - 1 - k.1 := by
            intro heq; exact hk (Fin.ext (by dsimp [k0]; omega))
          simp only [gramS, Matrix.of_apply, hX0 ⟨n - 2 + r.1, by omega⟩ ⟨k.1, by omega⟩ k.2,
            eq_false hne, ↓reduceIte, zero_mul]
        · intro j _ hj; simp only [Matrix.diagonal_apply_ne _ hj, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hY00 : gramY hn hm Ω X0 X1 0 0 =
      c * X1 ⟨n - 2, by omega⟩ ⟨1, by omega⟩ :=
    hY 0 0
  have hY01 : gramY hn hm Ω X0 X1 0 1 =
      c * X1 ⟨n - 1, by omega⟩ ⟨1, by omega⟩ := by
    rw [hY 0 1]; congr 1
    exact congrArg₂ X1 (Fin.ext (by dsimp; omega)) rfl
  have hY10 : gramY hn hm Ω X0 X1 1 0 =
      c * X1 ⟨n - 2, by omega⟩ ⟨0, by omega⟩ := by
    simpa only [Fin.val_zero, Fin.val_one, Nat.sub_self, Nat.add_zero] using hY 1 0
  have hY11 : gramY hn hm Ω X0 X1 1 1 =
      c * X1 ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
    rw [hY 1 1]; congr 1
    exact congrArg₂ X1 (Fin.ext (by dsimp; omega)) rfl
  constructor
  · rw [gramP, hY01, hY10]
    linear_combination
      (X1 ⟨n - 1, by omega⟩ ⟨1, by omega⟩ - X1 ⟨n - 2, by omega⟩ ⟨0, by omega⟩) ^ 2 * hc_sq
  · rw [gramQ, hY00, hY01, hY10, hY11]
    linear_combination
      (X1 ⟨n - 2, by omega⟩ ⟨1, by omega⟩ * X1 ⟨n - 1, by omega⟩ ⟨0, by omega⟩ -
        X1 ⟨n - 2, by omega⟩ ⟨0, by omega⟩ * X1 ⟨n - 1, by omega⟩ ⟨1, by omega⟩) * hc_sq

/-- Gram-invariant obstruction to Lie-level double-flag sphericity over an algebraically closed
field `K` of characteristic zero (`[Field K] [IsAlgClosed K] [CharZero K]`).

Given a Chevalley datum `D : t.ChevalleyDatum ht` of dimension `D.dim` preserving a bilinear form
`Ω` (`gᵀ * Ω * g = Ω` for all `g : D.points K`), an integer `m` with `2 ≤ m` and
`m + 2 ≤ D.dim`, an upper-triangular Borel subgroup (`hB`), and a standard parabolic
`D.standardParabolic K J` stabilizing the first `m` coordinate vectors (`hP`), suppose `Ω` has
single nonzero entry `s0` (`s0 * s0 = 1`) at `(D.dim - 1 - j, j)` in rows `D.dim - 1 - j`
(`j < m`), `g0 : D.points K` is anti-diagonal on its first `m` columns with entries `ε c`
(`ε c * ε c = 1`), and `g1_0, g1_1 : D.points K` agree with the identity on their first `m` rows.
If the lower-left `2 × 2` blocks (rows `D.dim - 2, D.dim - 1`, columns `0, 1`) of `g1_0` and
`g1_1` satisfy the nonvanishing condition `hQ0` and separate the `B`-invariant rational function
`P / Q` (`hsep`), then `¬ t.IsLieSphericalDoubleFlag ht K J`. -/
theorem not_isLieSphericalDoubleFlag_of_antiDiag_upperId
    {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin t.rank)} {m : ℕ} (hm2 : 2 ≤ m) (hmn : m + 2 ≤ D.dim)
    (Ω : Matrix (Fin D.dim) (Fin D.dim) K)
    (hΩ : ∀ g : D.points K,
      ((g : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)ᵀ * Ω *
        ((g : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) = Ω)
    (hB : ∀ (b : D.borelSubgroup K) (r s : Fin D.dim), s < r →
      ((b.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r s = 0)
    (hP : ∀ (p : D.standardParabolic K J) (r s : Fin D.dim), s.1 < m → m ≤ r.1 →
      ((p.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r s = 0)
    (g0 g1_0 g1_1 : D.points K) (ε : Fin D.dim → K) (hε : ∀ c, ε c * ε c = 1)
    (s0 : K) (hs0 : s0 * s0 = 1)
    (hΩ_row : ∀ (j : Fin m) (k : Fin D.dim),
      Ω ⟨D.dim - 1 - j.1, by omega⟩ k = if k.1 = j.1 then s0 else 0)
    (hg0 : ∀ r c : Fin D.dim, c.1 < m →
      ((g0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r c =
        if r.1 = D.dim - 1 - c.1 then ε c else 0)
    (hg1_0 : ∀ r c : Fin D.dim, r.1 < m →
      ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r c =
        if r = c then 1 else 0)
    (hg1_1 : ∀ r c : Fin D.dim, r.1 < m →
      ((g1_1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r c =
        if r = c then 1 else 0)
    (hQ0 :
      ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 2, by omega⟩
          ⟨1, by omega⟩ *
        ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 1, by omega⟩
          ⟨0, by omega⟩ -
      ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 2, by omega⟩
          ⟨0, by omega⟩ *
        ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 1, by omega⟩
          ⟨1, by omega⟩ ≠ 0)
    (hsep :
      (((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 1, by omega⟩
          ⟨1, by omega⟩ -
        ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 2, by omega⟩
          ⟨0, by omega⟩) ^ 2 *
      (((g1_1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 2, by omega⟩
          ⟨1, by omega⟩ *
        ((g1_1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 1, by omega⟩
          ⟨0, by omega⟩ -
       ((g1_1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 2, by omega⟩
          ⟨0, by omega⟩ *
        ((g1_1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 1, by omega⟩
          ⟨1, by omega⟩) ≠
      (((g1_1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 1, by omega⟩
          ⟨1, by omega⟩ -
        ((g1_1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 2, by omega⟩
          ⟨0, by omega⟩) ^ 2 *
      (((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 2, by omega⟩
          ⟨1, by omega⟩ *
        ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 1, by omega⟩
          ⟨0, by omega⟩ -
       ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 2, by omega⟩
          ⟨0, by omega⟩ *
        ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ⟨D.dim - 1, by omega⟩
          ⟨1, by omega⟩)) :
    ¬ t.IsLieSphericalDoubleFlag ht K J := by
  have hn : 2 ≤ D.dim := by omega
  have hm : m ≤ D.dim := by omega
  have hpq0 := gramPQ_of_antiDiag_upperId hm2 hmn hn hm Ω
    ((g0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
    ((g1_0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ε hε s0 hs0 hΩ_row hg0 hg1_0
  have hpq1 := gramPQ_of_antiDiag_upperId hm2 hmn hn hm Ω
    ((g0 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)
    ((g1_1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) ε hε s0 hs0 hΩ_row hg0 hg1_1
  refine not_isLieSphericalDoubleFlag_of_gramWitness D K (J := J) (m := m) hn hm
    Ω hΩ hB hP g0 g1_0 g1_1 ?_ ?_
  · rw [hpq0.2]; exact hQ0
  · rw [hpq0.1, hpq0.2, hpq1.1, hpq1.2]; exact hsep

/-- Over any field `K`, if two `n × n` matrices `A` and `B` both agree with the identity matrix
on their first `m` rows (`r < m`), then so does their product `A * B`. -/
theorem upperId_mul {K : Type u} [Field K] {n m : ℕ}
    {A B : Matrix (Fin n) (Fin n) K}
    (hA : ∀ r c : Fin n, r.1 < m → A r c = if r = c then 1 else 0)
    (hB : ∀ r c : Fin n, r.1 < m → B r c = if r = c then 1 else 0) :
    ∀ r c : Fin n, r.1 < m → (A * B) r c = if r = c then 1 else 0 := fun r c hr ↦ by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · simp only [hA r r hr, ↓reduceIte, one_mul, hB r c hr]
  · intro k _ hk; simp only [hA r k hr, eq_false hk.symm, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Over any field `K`, left multiplication by a single-entry matrix `Matrix.single p q a` maps
a vector `v : Fin n → K` to `(a * v q) • Pi.single p 1`. -/
theorem single_mulVec_eq {K : Type u} [Field K] {n : ℕ}
    (p q : Fin n) (a : K) (v : Fin n → K) :
    Matrix.single p q a *ᵥ v = (a * v q) • Pi.single p 1 := by
  ext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q]
  · simp only [Matrix.single_apply, and_true, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    by_cases hr : p = r
    · subst hr; simp
    · simp [hr, Ne.symm hr]
  · intro k _ hk; simp only [Matrix.single_apply, eq_false hk.symm, and_false, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Over any field `K`, the `(r, c)` entry of an `n × n` matrix `M` equals the `r`-th coordinate
of `M *ᵥ Pi.single c 1`. -/
theorem mat_apply_eq_mulVec {K : Type u} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (r c : Fin n) :
    M r c = (M *ᵥ Pi.single c 1) r := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
  · simp only [Pi.single_eq_same, mul_one]
  · intro k _ hk; simp only [Pi.single_eq_of_ne hk, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

end GramHelpers

section RootCountHelpers

/-- Nilradical dimension obstruction to Lie-level double-flag sphericity over any field `K` of
characteristic zero (`[Field K] [CharZero K]`; algebraic closure is not required).

If a finite family `v : ι → Matrix (Fin D.dim) (Fin D.dim) K` of `K`-linearly independent
matrices lies in the image of `t.parabolicNilradical ht K J` under `D.matrixRep K` and satisfies
`t.numRoots + 2 * t.rank < 4 * Fintype.card ι`, then `¬ t.IsLieSphericalDoubleFlag ht K J`. -/
theorem not_isLieSphericalDoubleFlag_of_nilradical_indep
    {t : DynkinType} {ht : t.Valid} (D : t.ChevalleyDatum ht)
    (K : Type u) [Field K] [CharZero K] {J : Set (Fin t.rank)}
    {ι : Type*} [Fintype ι] (v : ι → Matrix (Fin D.dim) (Fin D.dim) K)
    (hmem : ∀ x : ι, ∃ y ∈ t.parabolicNilradical ht K J, D.matrixRep K y = v x)
    (hind : LinearIndependent K v)
    (hcard : t.numRoots + 2 * t.rank < 4 * Fintype.card ι) :
    ¬ t.IsLieSphericalDoubleFlag ht K J := by
  intro h
  have hbound :=
    t.ncard_posRoots_le_two_mul_ncard_leviPosRootSet_add_rank_of_isLieSphericalDoubleFlag ht K h
  have hnum := t.two_mul_ncard_posRoots ht
  have hpar := t.ncard_parabolicRootSet ht J
  have hadd := t.ncard_parabolicRootSet_add_ncard_parabolicNilradicalRootSet ht J
  have hfin := t.finrank_parabolicNilradical ht K J
  let U : Submodule K (Matrix (Fin D.dim) (Fin D.dim) K) :=
    (t.parabolicNilradical ht K J).toSubmodule.map (D.matrixRep K).toLinearMap
  let w : ι → U := fun x ↦ ⟨v x, Submodule.mem_map.mpr (hmem x)⟩
  have hindW : LinearIndependent K w := LinearIndependent.of_comp U.subtype hind
  have hle1 : Fintype.card ι ≤ Module.finrank K U := hindW.fintype_card_le_finrank
  have hle2 : Module.finrank K U ≤ Module.finrank K (t.parabolicNilradical ht K J) :=
    Submodule.finrank_map_le (D.matrixRep K).toLinearMap (t.parabolicNilradical ht K J).toSubmodule
  omega

/-- Counting identity for strictly ordered pairs in `Fin n × Fin n`:
`2 * |{(a, b) : Fin n × Fin n | a < b}| + n = n * n`. -/
theorem two_mul_card_strictPairs (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} + n = n * n := by
  classical
  let A : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let B : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  let C : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, C] at h1 h2
    rcases h1 with h1 | h1 <;> exact ne_of_lt h1 (by omega)
  have hunion : A ∪ B ∪ C = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B, C]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hcardB : B.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      exact ⟨(q.2, q.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hq ⊢
                            exact hq, rfl⟩
  have hcardC : C.card = n := by
    have hbij : C.card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, C] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂)))
        (fun a _ ↦ ⟨(a, a), by simp [C], rfl⟩)
    simpa only [Finset.card_fin] using hbij
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB, hcardB, hcardC,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  have hA : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = A.card := by
    rw [Fintype.card_subtype]
  omega

end RootCountHelpers

section TypeCObstruction

private theorem sgnC_apply (l : ℕ) (R : Type*) [Ring R] (a : Fin (2 * l)) :
    sgnC l R a = if a.1 < l then 1 else -1 :=
  rfl

private theorem degC_apply (l : ℕ) (J : Set (Fin (DynkinType.C l).rank))
    (a : Fin (2 * l)) :
    degC l J a =
      if a.1 < l then
        ∑ i : Fin (DynkinType.C l).rank,
          @ite ℤ (a.1 ≤ i.1 ∧ i ∉ J) (Classical.propDecidable _)
            (if i.1 + 1 < l then 2 else 1) 0
      else
        -(∑ i : Fin (DynkinType.C l).rank,
          @ite ℤ ((revC l a).1 ≤ i.1 ∧ i ∉ J) (Classical.propDecidable _)
            (if i.1 + 1 < l then 2 else 1) 0) :=
  rfl

private theorem degC_compl_singleton_mid (l : ℕ) {i : Fin (DynkinType.C l).rank}
    (hi : i.1 + 1 < l) (a : Fin (2 * l)) :
    (a.1 ≤ i.1 → degC l ({i}ᶜ) a = 2) ∧ (i.1 < a.1 → degC l ({i}ᶜ) a ≤ 0) := by
  have hsum : ∀ n : ℕ, n < l →
      (∑ k : Fin (DynkinType.C l).rank,
        @ite ℤ (n ≤ k.1 ∧ k ∉ ({i}ᶜ : Set (Fin (DynkinType.C l).rank)))
          (Classical.propDecidable _) (if k.1 + 1 < l then 2 else 1) 0) =
        if n ≤ i.1 then 2 else 0 := fun n _ ↦ by
    rw [Finset.sum_eq_single i]
    · have hnot : i ∉ ({i}ᶜ : Set (Fin (DynkinType.C l).rank)) := fun h ↦ h rfl
      simp only [eq_true hnot, and_true, eq_true hi, ↓reduceIte]
    · intro k _ hk
      have hnot : ¬(n ≤ k.1 ∧ k ∉ ({i}ᶜ : Set (Fin (DynkinType.C l).rank))) := fun ⟨_, h⟩ ↦ h hk
      simp only [eq_false hnot, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ _)).elim
  constructor
  · intro ha
    rw [degC_apply]
    have halt : a.1 < l := by omega
    simp only [eq_true halt, ↓reduceIte]
    rw [hsum a.1 halt]; simp only [eq_true ha, ↓reduceIte]
  · intro ha
    rw [degC_apply]
    by_cases h1 : a.1 < l
    · simp only [eq_true h1, ↓reduceIte]
      rw [hsum a.1 h1]; simp only [eq_false (show ¬(a.1 ≤ i.1) by omega), ↓reduceIte, le_refl]
    · have hrev : (revC l a).1 < l := by simp only [revC_val]; omega
      simp only [eq_false h1, ↓reduceIte]
      rw [hsum (revC l a).1 hrev]; split_ifs <;> omega

private theorem not_isLieSphericalDoubleFlag_C_mid (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {i : Fin (DynkinType.C l).rank} (hi0 : 1 ≤ i.1) (hi1 : i.1 + 1 < l) :
    ¬ (DynkinType.C l).IsLieSphericalDoubleFlag hl K ({i}ᶜ) := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  let m : ℕ := i.1 + 1
  let n : ℕ := 2 * l
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmn : m + 2 ≤ n := by dsimp [m, n]; omega
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let pm : Fin n := ⟨m, by omega⟩
  let prm : Fin n := ⟨n - 1 - m, by omega⟩
  let pn2 : Fin n := ⟨n - 2, by omega⟩
  let pn1 : Fin n := ⟨n - 1, by omega⟩
  have hrev0 : revC l p0 = pn1 := Fin.ext (by simp only [revC_val, p0, pn1, n]; omega)
  have hrev1 : revC l p1 = pn2 := Fin.ext (by simp only [revC_val, p1, pn2, n]; omega)
  have hrevm : revC l pm = prm := Fin.ext (by simp only [revC_val, pm, prm, n])
  have hrevrm : revC l prm = pm := Fin.ext (by simp only [revC_val, pm, prm, n]; omega)
  have hrevn1 : revC l pn1 = p0 := Fin.ext (by simp only [revC_val, pn1, p0, n]; omega)
  have hrevn2 : revC l pn2 = p1 := Fin.ext (by simp only [revC_val, pn2, p1, n]; omega)
  have hsgn_m : sgnC l K pm = 1 := by
    rw [sgnC_apply]; simp only [eq_true (show pm.1 < l by dsimp [pm, m]; omega), ↓reduceIte]
  have hsgn_0 : sgnC l K p0 = 1 := by
    rw [sgnC_apply]; simp only [eq_true (show p0.1 < l by dsimp [p0]; omega), ↓reduceIte]
  have hsgn_1 : sgnC l K p1 = 1 := by
    rw [sgnC_apply]; simp only [eq_true (show p1.1 < l by dsimp [p1]; omega), ↓reduceIte]
  have hsgn_rm : sgnC l K prm = -1 := by
    rw [sgnC_apply]
    simp only [eq_false (show ¬(prm.1 < l) by dsimp [prm, m, n]; omega), ↓reduceIte]
  obtain ⟨g0, ε, hε, hg0, _⟩ := exists_w0C l hl K
  have hg0_entry : ∀ r c : Fin n, c.1 < m →
      toMatC g0 r c = if r.1 = n - 1 - c.1 then ε c else 0 := fun r c _ ↦ by
    have h := hg0 r c
    rw [toMatCHom_apply] at h
    rw [h, involPerm_apply]
    have hiff : (r = revC l c) ↔ r.1 = n - 1 - c.1 := by
      simp only [Fin.ext_iff, revC_val, n]
    simp only [hiff]
  obtain ⟨a1, ha1⟩ := exists_longRootExpC l hl K pn1 1
  obtain ⟨a2, ha2⟩ := exists_longRootExpC l hl K pn2 1
  obtain ⟨a3, ha3⟩ := exists_shortRootExpC l hl K prm p1
    (Fin.ne_of_val_ne (by dsimp [prm, p1, m, n]; omega))
    (Fin.ne_of_val_ne (by simp only [revC_val, prm, p1, m, n]; omega)) 1
  obtain ⟨a4_0, ha4_0⟩ := exists_shortRootExpC l hl K pm p0
    (Fin.ne_of_val_ne (by dsimp [pm, p0, m]; omega))
    (Fin.ne_of_val_ne (by simp only [revC_val, pm, p0, m]; omega)) 0
  obtain ⟨a4_1, ha4_1⟩ := exists_shortRootExpC l hl K pm p0
    (Fin.ne_of_val_ne (by dsimp [pm, p0, m]; omega))
    (Fin.ne_of_val_ne (by simp only [revC_val, pm, p0, m]; omega)) 1
  have hlong_top : ∀ (p : Fin n) (u : K), m ≤ p.1 →
      ∀ r c : Fin n, r.1 < m →
        ((1 : Matrix (Fin n) (Fin n) K) + u • Matrix.single p (revC l p) (1 : K)) r c =
          if r = c then 1 else 0 :=
    fun p u hp r c hr ↦ by
      have h1 : p ≠ r := Fin.ne_of_val_ne (by omega)
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply,
        eq_false h1, false_and, ↓reduceIte, smul_zero, add_zero]
  have hshort_top : ∀ (p q : Fin n) (u : K), m ≤ p.1 → m ≤ (revC l q).1 →
      ∀ r c : Fin n, r.1 < m →
        ((1 : Matrix (Fin n) (Fin n) K) + u • (Matrix.single p q (1 : K) -
          (sgnC l K p * sgnC l K q) • Matrix.single (revC l q) (revC l p) (1 : K))) r c =
          if r = c then 1 else 0 := fun p q u hp hq r c hr ↦ by
    have h1 : p ≠ r := Fin.ne_of_val_ne (by omega)
    have h2 : revC l q ≠ r := Fin.ne_of_val_ne (by omega)
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, eq_false h1, eq_false h2, false_and, ↓reduceIte, smul_zero, sub_self,
      add_zero]
  have ha_top : ∀ (a4 : (classicalDatumC l hl).points K) (t : K),
      toMatC a4 = 1 + t • (Matrix.single pm p0 (1 : K) -
        (sgnC l K pm * sgnC l K p0) • Matrix.single (revC l p0) (revC l pm) (1 : K)) →
      ∀ r c : Fin n, r.1 < m → toMatC (a1 * a2 * a3 * a4) r c = if r = c then 1 else 0 := by
    intro a4 t ha4
    change ∀ r c : Fin n, r.1 < m →
      (toMatC a1 * toMatC a2 * toMatC a3 * toMatC a4) r c = if r = c then 1 else 0
    refine upperId_mul (upperId_mul (upperId_mul ?_ ?_) ?_) ?_
    · rw [ha1]; exact hlong_top pn1 1 (by dsimp [pn1, m, n]; omega)
    · rw [ha2]; exact hlong_top pn2 1 (by dsimp [pn2, m, n]; omega)
    · rw [ha3]
      exact hshort_top prm p1 1 (by dsimp [prm, m, n]; omega)
        (by rw [hrev1]; dsimp [pn2, m, n]; omega)
    · rw [ha4]
      exact hshort_top pm p0 t (by dsimp [pm, m]; omega)
        (by rw [hrev0]; dsimp [pn1, m, n]; omega)
  have hcol : ∀ (a4 : (classicalDatumC l hl).points K) (t : K),
      toMatC a4 = 1 + t • (Matrix.single pm p0 (1 : K) -
        (sgnC l K pm * sgnC l K p0) • Matrix.single (revC l p0) (revC l pm) (1 : K)) →
      toMatC (a1 * a2 * a3 * a4) pn2 p0 = t ∧
      toMatC (a1 * a2 * a3 * a4) pn1 p0 = 1 ∧
      toMatC (a1 * a2 * a3 * a4) pn2 p1 = 1 ∧
      toMatC (a1 * a2 * a3 * a4) pn1 p1 = 0 := by
    intro a4 t ha4
    have hv0 : toMatC (a1 * a2 * a3 * a4) *ᵥ Pi.single p0 (1 : K) =
        Pi.single p0 1 + t • Pi.single pm 1 + t • Pi.single pn2 1 + Pi.single pn1 1 := by
      change (toMatC a1 * toMatC a2 * toMatC a3 * toMatC a4) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h4 : toMatC a4 *ᵥ Pi.single p0 (1 : K) = Pi.single p0 1 + t • Pi.single pm 1 := by
        rw [ha4, hrev0, hrevm, hsgn_m, hsgn_0, mul_one, one_smul, Matrix.add_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, single_mulVec_eq,
          single_mulVec_eq]
        have hne : prm ≠ p0 := Fin.ne_of_val_ne (by dsimp [prm, p0, m, n]; omega)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_one, mul_zero, one_smul,
          zero_smul, sub_zero]
      have h3 : toMatC a3 *ᵥ (Pi.single p0 (1 : K) + t • Pi.single pm 1) =
          Pi.single p0 1 + t • Pi.single pm 1 + t • Pi.single pn2 1 := by
        rw [ha3, hrev1, hrevrm, hsgn_rm, hsgn_1, mul_one, one_smul, neg_smul, one_smul,
          sub_neg_eq_add, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.add_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have h10 : p1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [p1, p0]; omega)
        have h1m : p1 ≠ pm := Fin.ne_of_val_ne (by dsimp [p1, pm, m]; omega)
        have hm0 : pm ≠ p0 := Fin.ne_of_val_ne (by dsimp [pm, p0, m]; omega)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne h10, Pi.single_eq_of_ne h1m, Pi.single_eq_of_ne hm0,
          mul_zero, add_zero, zero_add, mul_one, one_mul, zero_smul]
      have h2 : toMatC a2 *ᵥ (Pi.single p0 (1 : K) + t • Pi.single pm 1 + t • Pi.single pn2 1) =
          Pi.single p0 1 + t • Pi.single pm 1 + t • Pi.single pn2 1 := by
        rw [ha2, hrevn2, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, single_mulVec_eq]
        have h10 : p1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [p1, p0]; omega)
        have h1m : p1 ≠ pm := Fin.ne_of_val_ne (by dsimp [p1, pm, m]; omega)
        have h12 : p1 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p1, pn2, n]; omega)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne h10,
          Pi.single_eq_of_ne h1m, Pi.single_eq_of_ne h12, mul_zero, add_zero, zero_smul]
      rw [h4, h3, h2, ha1, hrevn1, one_smul, Matrix.add_mulVec, Matrix.one_mulVec,
        single_mulVec_eq]
      have h0m : p0 ≠ pm := Fin.ne_of_val_ne (by dsimp [p0, pm, m]; omega)
      have h02 : p0 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p0, pn2, n]; omega)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne h0m, Pi.single_eq_of_ne h02, mul_zero, add_zero, mul_one, one_smul]
    have hv1 : toMatC (a1 * a2 * a3 * a4) *ᵥ Pi.single p1 (1 : K) =
        Pi.single p1 1 + Pi.single prm 1 + Pi.single pn2 1 := by
      change (toMatC a1 * toMatC a2 * toMatC a3 * toMatC a4) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h4 : toMatC a4 *ᵥ Pi.single p1 (1 : K) = Pi.single p1 1 := by
        rw [ha4, hrev0, hrevm, hsgn_m, hsgn_0, mul_one, one_smul, Matrix.add_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, single_mulVec_eq,
          single_mulVec_eq]
        have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
        have hr1 : prm ≠ p1 := Fin.ne_of_val_ne (by dsimp [prm, p1, m, n]; omega)
        simp only [Pi.single_eq_of_ne h01, Pi.single_eq_of_ne hr1, mul_zero, zero_smul, sub_zero,
          smul_zero, add_zero]
      have h3 : toMatC a3 *ᵥ Pi.single p1 (1 : K) = Pi.single p1 1 + Pi.single prm 1 := by
        rw [ha3, hrev1, hrevrm, hsgn_rm, hsgn_1, mul_one, one_smul, neg_smul, one_smul,
          sub_neg_eq_add, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.add_mulVec,
          single_mulVec_eq, single_mulVec_eq]
        have hm1 : pm ≠ p1 := Fin.ne_of_val_ne (by dsimp [pm, p1, m]; omega)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hm1, mul_one, mul_zero, one_smul,
          zero_smul, add_zero]
      have h2 : toMatC a2 *ᵥ (Pi.single p1 (1 : K) + Pi.single prm 1) =
          Pi.single p1 1 + Pi.single prm 1 + Pi.single pn2 1 := by
        rw [ha2, hrevn2, one_smul, Matrix.add_mulVec, Matrix.one_mulVec, single_mulVec_eq]
        have h1r : p1 ≠ prm := Fin.ne_of_val_ne (by dsimp [p1, prm, m, n]; omega)
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1r, add_zero, mul_one,
          one_smul]
      rw [h4, h3, h2, ha1, hrevn1, one_smul, Matrix.add_mulVec, Matrix.one_mulVec,
        single_mulVec_eq]
      have h01 : p0 ≠ p1 := Fin.ne_of_val_ne (by dsimp [p0, p1]; omega)
      have h0r : p0 ≠ prm := Fin.ne_of_val_ne (by dsimp [p0, prm, m, n]; omega)
      have h02 : p0 ≠ pn2 := Fin.ne_of_val_ne (by dsimp [p0, pn2, n]; omega)
      simp only [Pi.add_apply, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h0r,
        Pi.single_eq_of_ne h02, add_zero, mul_zero, zero_smul]
    have hn20 : pn2 ≠ p0 := Fin.ne_of_val_ne (by dsimp [pn2, p0, n]; omega)
    have hn21 : pn2 ≠ p1 := Fin.ne_of_val_ne (by dsimp [pn2, p1, n]; omega)
    have hn2m : pn2 ≠ pm := Fin.ne_of_val_ne (by dsimp [pn2, pm, m, n]; omega)
    have hn2r : pn2 ≠ prm := Fin.ne_of_val_ne (by dsimp [pn2, prm, m, n]; omega)
    have hn2n1 : pn2 ≠ pn1 := Fin.ne_of_val_ne (by dsimp [pn2, pn1, n]; omega)
    have hn10 : pn1 ≠ p0 := Fin.ne_of_val_ne (by dsimp [pn1, p0, n]; omega)
    have hn11 : pn1 ≠ p1 := Fin.ne_of_val_ne (by dsimp [pn1, p1, n]; omega)
    have hn1m : pn1 ≠ pm := Fin.ne_of_val_ne (by dsimp [pn1, pm, m, n]; omega)
    have hn1r : pn1 ≠ prm := Fin.ne_of_val_ne (by dsimp [pn1, prm, m, n]; omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mat_apply_eq_mulVec (toMatC _), hv0]
      simp [Pi.single_eq_of_ne hn20, Pi.single_eq_of_ne hn2m, Pi.single_eq_of_ne hn2n1]
    · rw [mat_apply_eq_mulVec (toMatC _), hv0]
      simp [Pi.single_eq_of_ne hn10, Pi.single_eq_of_ne hn1m, Pi.single_eq_of_ne hn2n1.symm]
    · rw [mat_apply_eq_mulVec (toMatC _), hv1]
      simp [Pi.single_eq_of_ne hn21, Pi.single_eq_of_ne hn2r]
    · rw [mat_apply_eq_mulVec (toMatC _), hv1]
      simp [Pi.single_eq_of_ne hn11, Pi.single_eq_of_ne hn1r, Pi.single_eq_of_ne hn2n1.symm]
  have hΩ_row : ∀ (j : Fin m) (k : Fin n),
      omegaC l K ⟨n - 1 - j.1, by omega⟩ k = if k.1 = j.1 then (-1 : K) else 0 := fun j k ↦ by
    rw [omegaC_apply]
    have hiff : ((⟨n - 1 - j.1, by omega⟩ : Fin n) = revC l k) ↔ k.1 = j.1 := by
      simp only [Fin.ext_iff, revC_val, n]; omega
    have hsgn : sgnC l K ⟨n - 1 - j.1, by omega⟩ = -1 := by
      rw [sgnC_apply]
      have hlt : ¬((⟨n - 1 - j.1, by omega⟩ : Fin n).1 < l) := by dsimp [m, n]; omega
      simp only [eq_false hlt, ↓reduceIte]
    simp only [hiff, hsgn]
  obtain ⟨h0_20, h0_10, h0_21, h0_11⟩ := hcol a4_0 0 ha4_0
  obtain ⟨h1_20, h1_10, h1_21, h1_11⟩ := hcol a4_1 1 ha4_1
  refine not_isLieSphericalDoubleFlag_of_antiDiag_upperId (classicalDatumC l hl) K (J := {i}ᶜ)
    (m := m) hm2 hmn (omegaC l K)
    (fun g ↦ points_preserve_omegaC l hl K g)
    (fun b r s hrs ↦ borelSubgroup_C_apply_eq_zero l hl K b hrs)
    (fun p r s hs hr ↦ standardParabolic_C_apply_eq_zero l hl K ({i}ᶜ) p (by
      have h1 := (degC_compl_singleton_mid l hi1 s).1 (by dsimp [m] at hs; omega)
      have h2 := (degC_compl_singleton_mid l hi1 r).2 (by dsimp [m] at hr; omega)
      omega))
    g0 (a1 * a2 * a3 * a4_0) (a1 * a2 * a3 * a4_1) ε hε (-1) (by ring) hΩ_row hg0_entry
    (ha_top a4_0 0 ha4_0) (ha_top a4_1 1 ha4_1) ?_ ?_
  · change toMatC (a1 * a2 * a3 * a4_0) pn2 p1 * toMatC (a1 * a2 * a3 * a4_0) pn1 p0 -
      toMatC (a1 * a2 * a3 * a4_0) pn2 p0 * toMatC (a1 * a2 * a3 * a4_0) pn1 p1 ≠ 0
    rw [h0_20, h0_10, h0_21, h0_11]; norm_num
  · change (toMatC (a1 * a2 * a3 * a4_0) pn1 p1 - toMatC (a1 * a2 * a3 * a4_0) pn2 p0) ^ 2 *
      (toMatC (a1 * a2 * a3 * a4_1) pn2 p1 * toMatC (a1 * a2 * a3 * a4_1) pn1 p0 -
       toMatC (a1 * a2 * a3 * a4_1) pn2 p0 * toMatC (a1 * a2 * a3 * a4_1) pn1 p1) ≠
      (toMatC (a1 * a2 * a3 * a4_1) pn1 p1 - toMatC (a1 * a2 * a3 * a4_1) pn2 p0) ^ 2 *
      (toMatC (a1 * a2 * a3 * a4_0) pn2 p1 * toMatC (a1 * a2 * a3 * a4_0) pn1 p0 -
       toMatC (a1 * a2 * a3 * a4_0) pn2 p0 * toMatC (a1 * a2 * a3 * a4_0) pn1 p1)
    rw [h0_20, h0_10, h0_21, h0_11, h1_20, h1_10, h1_21, h1_11]; norm_num

private theorem not_isLieSphericalDoubleFlag_C_zero_last (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [CharZero K] :
    let i0 : Fin (DynkinType.C l).rank :=
      ⟨0, by have := DynkinType.valid_C.mp hl; change 0 < l; omega⟩
    let il : Fin (DynkinType.C l).rank :=
      ⟨l - 1, by have := DynkinType.valid_C.mp hl; change l - 1 < l; omega⟩
    ¬ (DynkinType.C l).IsLieSphericalDoubleFlag hl K ({i0, il}ᶜ) := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  intro i0 il
  let J : Set (Fin (DynkinType.C l).rank) := {i0, il}ᶜ
  have hdegJ : ∀ a : Fin (2 * l), degC l J a =
      if a.1 = 0 then 3 else if a.1 < l then 1 else if a.1 < 2 * l - 1 then -1 else -3 := fun a ↦ by
    have hsum : ∀ n : ℕ, n < l →
        (∑ k : Fin (DynkinType.C l).rank,
          @ite ℤ (n ≤ k.1 ∧ k ∉ J) (Classical.propDecidable _) (if k.1 + 1 < l then 2 else 1) 0) =
          if n = 0 then 3 else 1 := fun n hn ↦ by
      have hne : i0 ≠ il := Fin.ne_of_val_ne (by dsimp [i0, il]; omega)
      have hmem : ∀ k : Fin (DynkinType.C l).rank, k ∉ ({i0, il} : Finset _) →
          @ite ℤ (n ≤ k.1 ∧ k ∉ J) (Classical.propDecidable _)
            (if k.1 + 1 < l then 2 else 1) 0 = 0 := fun k hk ↦ by
        have hnot : ¬(n ≤ k.1 ∧ k ∉ J) := fun ⟨_, hj⟩ ↦ hj (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rintro (rfl | rfl)
          · exact hk.1 rfl
          · exact hk.2 rfl)
        simp only [eq_false hnot, ↓reduceIte]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, il} : Finset _)) (fun k _ hk ↦ hmem k hk),
        Finset.sum_pair hne]
      have hi0_not : i0 ∉ J := fun h ↦ h (Or.inl rfl)
      have hil_not : il ∉ J := fun h ↦ h (Or.inr rfl)
      have hle_il : n ≤ il.1 := by dsimp [il]; omega
      have h0lt : i0.1 + 1 < l := by dsimp [i0]; omega
      have hllt : ¬(il.1 + 1 < l) := by dsimp [il]; omega
      simp only [eq_true hi0_not, eq_true hil_not, eq_true hle_il, eq_true h0lt, eq_false hllt,
        and_true, ↓reduceIte, i0]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have : ¬(n ≤ 0) := by omega
        simp [hn0, this]
    rw [degC_apply]
    by_cases h1 : a.1 < l
    · simp only [eq_true h1, ↓reduceIte]; rw [hsum a.1 h1]
    · have hrev : (revC l a).1 < l := by simp only [revC_val]; omega
      have h0 : a.1 ≠ 0 := by omega
      simp only [eq_false h1, eq_false h0, ↓reduceIte]
      rw [hsum (revC l a).1 hrev]
      have hiff : ((revC l a).1 = 0) ↔ ¬(a.1 < 2 * l - 1) := by simp only [revC_val]; omega
      by_cases hlt2 : a.1 < 2 * l - 1
      · have hne0 : (revC l a).1 ≠ 0 := fun h ↦ (hiff.mp h) hlt2
        simp only [eq_true hlt2, eq_false hne0, ↓reduceIte]
      · have heq0 : (revC l a).1 = 0 := hiff.mpr hlt2
        simp only [eq_false hlt2, eq_true heq0, ↓reduceIte]
  let ι := Fin (2 * l - 1) ⊕ {p : Fin l × Fin l // p.1 < p.2}
  let pair : ι → Fin (2 * l) × Fin (2 * l) := fun x ↦ match x with
    | Sum.inl k => (⟨0, by omega⟩, ⟨k.1 + 1, by omega⟩)
    | Sum.inr p => (⟨p.1.1.1 + 1, by omega⟩, ⟨2 * l - 1 - p.1.2.1, by omega⟩)
  have hpair_sum : ∀ x : ι, (pair x).1.1 + (pair x).2.1 ≤ 2 * l - 1 := fun x ↦ by
    rcases x with k | ⟨⟨a, b⟩, hab⟩
    · dsimp [pair]; omega
    · have hab' : a.1 < b.1 := hab; dsimp only [pair]; omega
  have hpair_deg : ∀ x : ι, degC l J (pair x).2 < degC l J (pair x).1 := fun x ↦ by
    rcases x with k | ⟨⟨a, b⟩, hab⟩
    · change degC l J ⟨k.1 + 1, by omega⟩ < degC l J ⟨0, by omega⟩
      rw [hdegJ, hdegJ]; dsimp; split_ifs <;> omega
    · have : a.1 < b.1 := hab
      change degC l J ⟨2 * l - 1 - b.1, by omega⟩ < degC l J ⟨a.1 + 1, by omega⟩
      rw [hdegJ, hdegJ]; dsimp; split_ifs <;> omega
  have hpair_inj : Function.Injective pair := by
    intro x y h
    rcases x with k₁ | ⟨⟨a₁, b₁⟩, h₁⟩ <;> rcases y with k₂ | ⟨⟨a₂, b₂⟩, h₂⟩
    · have h2 : k₁.1 + 1 = k₂.1 + 1 := congrArg (fun p ↦ p.2.1) h
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have h1 : 0 = a₂.1 + 1 := congrArg (fun p ↦ p.1.1) h; omega
    · have h1 : a₁.1 + 1 = 0 := congrArg (fun p ↦ p.1.1) h; omega
    · have hb1 : b₁.1 < l := b₁.2; have hb2 : b₂.1 < l := b₂.2
      have h1 : a₁.1 + 1 = a₂.1 + 1 := congrArg (fun p ↦ p.1.1) h
      have h2 : 2 * l - 1 - b₁.1 = 2 * l - 1 - b₂.1 := congrArg (fun p ↦ p.2.1) h
      have ha : a₁ = a₂ := Fin.ext (by omega)
      have hb : b₁ = b₂ := Fin.ext (by omega)
      subst ha hb; rfl
  let v : ι → Matrix (Fin (2 * l)) (Fin (2 * l)) K := fun x ↦
    if (pair x).1.1 + (pair x).2.1 < 2 * l - 1 then
      Matrix.single (pair x).1 (pair x).2 (sgnC l K (pair x).2) -
        Matrix.single (revC l (pair x).2) (revC l (pair x).1) (sgnC l K (pair x).1)
    else
      Matrix.single (pair x).1 (revC l (pair x).1) 1
  refine not_isLieSphericalDoubleFlag_of_nilradical_indep (classicalDatumC l hl) K v ?_ ?_ ?_
  · intro x
    suffices hv : v x ∈ ((DynkinType.C l).parabolicNilradical hl K J).map
        ((classicalDatumC l hl).matrixRep K) by
      rcases hv with ⟨y, hy, heq⟩; exact ⟨y, hy, heq⟩
    rw [mem_map_parabolicNilradical_C_iff]
    dsimp only [v]
    split_ifs with hlt
    · refine ⟨single_sub_rev_mem_spCSubalgebra l K _ _, fun r s hrs ↦ ?_⟩
      have h1 : ¬((pair x).1 = r ∧ (pair x).2 = s) := by
        rintro ⟨rfl, rfl⟩; exact not_le_of_gt (hpair_deg x) hrs
      have h2 : ¬(revC l (pair x).2 = r ∧ revC l (pair x).1 = s) := by
        rintro ⟨rfl, rfl⟩
        rw [degC_revC, degC_revC] at hrs
        exact not_le_of_gt (hpair_deg x) (by omega)
      simp only [Matrix.sub_apply, Matrix.single_apply, eq_false h1, eq_false h2, ↓reduceIte,
        sub_self]
    · have hrev : revC l (pair x).1 = (pair x).2 := by
        have hle := hpair_sum x
        exact Fin.ext (by simp only [revC_val]; omega)
      refine ⟨single_antiDiag_mem_spCSubalgebra l K _, fun r s hrs ↦ ?_⟩
      have h1 : ¬((pair x).1 = r ∧ revC l (pair x).1 = s) := by
        rw [hrev]; rintro ⟨rfl, rfl⟩; exact not_le_of_gt (hpair_deg x) hrs
      simp only [Matrix.single_apply, eq_false h1, ↓reduceIte]
  · change LinearIndependent K v; rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hent := congrFun (congrFun hg (pair x).1) (pair x).2
    rw [Matrix.zero_apply, Matrix.sum_apply] at hent
    rw [Finset.sum_eq_single x] at hent
    · dsimp only [v] at hent
      split_ifs at hent with hlt
      · have hne : ¬(revC l (pair x).2 = (pair x).1 ∧ revC l (pair x).1 = (pair x).2) := by
          rintro ⟨h1, _⟩
          have hv1 : 2 * l - 1 - (pair x).2.1 = (pair x).1.1 := congrArg Fin.val h1
          omega
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.single_apply,
          and_self, eq_false hne, ↓reduceIte, sub_zero] at hent
        exact (mul_eq_zero.mp hent).resolve_right (sgnC_ne_zero l K _)
      · have hrev : revC l (pair x).1 = (pair x).2 := by
          have hle := hpair_sum x
          exact Fin.ext (by simp only [revC_val]; omega)
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, hrev, and_self,
          ↓reduceIte, mul_one] at hent
        exact hent
    · intro y _ hy
      dsimp only [v]
      split_ifs with hlt
      · have h1 : ¬((pair y).1 = (pair x).1 ∧ (pair y).2 = (pair x).2) :=
          fun ⟨ha, hb⟩ ↦ hy (hpair_inj (Prod.ext ha hb))
        have h2 : ¬(revC l (pair y).2 = (pair x).1 ∧ revC l (pair y).1 = (pair x).2) := by
          rintro ⟨ha, hb⟩
          have hva : 2 * l - 1 - (pair y).2.1 = (pair x).1.1 := congrArg Fin.val ha
          have hvb : 2 * l - 1 - (pair y).1.1 = (pair x).2.1 := congrArg Fin.val hb
          have hx := hpair_sum x; omega
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.single_apply,
          eq_false h1, eq_false h2, ↓reduceIte, sub_self, mul_zero]
      · have hrev : revC l (pair y).1 = (pair y).2 := by
          have hle := hpair_sum y
          exact Fin.ext (by simp only [revC_val]; omega)
        have h1 : ¬((pair y).1 = (pair x).1 ∧ revC l (pair y).1 = (pair x).2) := by
          rw [hrev]; exact fun ⟨ha, hb⟩ ↦ hy (hpair_inj (Prod.ext ha hb))
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, eq_false h1, ↓reduceIte,
          mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have htri := two_mul_card_strictPairs l
    have hcard : Fintype.card ι = (2 * l - 1) + Fintype.card {p : Fin l × Fin l // p.1 < p.2} := by
      simp only [ι, Fintype.card_sum, Fintype.card_fin]
    have hnum : (DynkinType.C l).numRoots = 2 * l ^ 2 := rfl
    have hrk : (DynkinType.C l).rank = l := rfl
    rw [hnum, hrk, hcard]
    have hsq : l ^ 2 = l * l := sq l
    omega

/-- In type `C_l` (`l ≥ 3`) over an algebraically closed field `K` of characteristic zero
(`[Field K] [IsAlgClosed K] [CharZero K]`), every proper parabolic subset `J ≠ Set.univ` other
than `{0}ᶜ` and `{l - 1}ᶜ` is not Lie-spherical for the symmetric double flag. -/
theorem not_isLieSphericalDoubleFlag_C (l : ℕ) (hl : (DynkinType.C l).Valid)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    {J : Set (Fin (DynkinType.C l).rank)} (hJ : J ≠ Set.univ)
    (h0 : J ≠ ({⟨0, by have := DynkinType.valid_C.mp hl; change 0 < l; omega⟩}ᶜ))
    (hlast : J ≠ ({⟨l - 1, by have := DynkinType.valid_C.mp hl; change l - 1 < l; omega⟩}ᶜ)) :
    ¬ (DynkinType.C l).IsLieSphericalDoubleFlag hl K J := by
  have hl3 : 3 ≤ l := DynkinType.valid_C.mp hl
  let i0 : Fin (DynkinType.C l).rank := ⟨0, by change 0 < l; omega⟩
  let il : Fin (DynkinType.C l).rank := ⟨l - 1, by change l - 1 < l; omega⟩
  have hex : ∃ i : Fin (DynkinType.C l).rank, i ∉ J := by
    by_contra hall
    exact hJ (Set.eq_univ_iff_forall.mpr fun i ↦ by by_contra hi; exact hall ⟨i, hi⟩)
  by_cases hmid : ∃ i : Fin (DynkinType.C l).rank, i ∉ J ∧ 1 ≤ i.1 ∧ i.1 + 1 < l
  · obtain ⟨i, hi, hi0, hi1⟩ := hmid
    intro hsph
    have hsub : J ⊆ {i}ᶜ := fun k hk hki ↦ hi (by rwa [Set.mem_singleton_iff.mp hki] at hk)
    exact not_isLieSphericalDoubleFlag_C_mid l hl K hi0 hi1
      ((DynkinType.C l).isLieSphericalDoubleFlag_mono hl K hsub hsph)
  · have hi0_not : i0 ∉ J := by
      intro hmem
      apply hlast
      ext k
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun hk hkl ↦ ?_, fun hk ↦ ?_⟩
      · subst hkl
        obtain ⟨i, hi⟩ := hex
        have hlt : i.1 < l := i.2
        by_cases h0i : i.1 = 0
        · exact hi (by convert hmem; exact Fin.ext h0i)
        · by_cases hli : i.1 + 1 < l
          · exact hmid ⟨i, hi, by omega, hli⟩
          · exact hi (by rwa [show i = il from Fin.ext (by dsimp [il]; omega)])
      · by_contra hkn
        have hlt : k.1 < l := k.2
        by_cases h0k : k.1 = 0
        · exact hkn (by convert hmem; exact Fin.ext h0k)
        · by_cases hlk : k.1 + 1 < l
          · exact hmid ⟨k, hkn, by omega, hlk⟩
          · exact hk (Fin.ext (by dsimp [il]; omega))
    have hil_not : il ∉ J := by
      intro hmem
      apply h0
      ext k
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      refine ⟨fun hk hk0 ↦ hi0_not (by rwa [hk0] at hk), fun hk ↦ ?_⟩
      by_contra hkn
      have hlt : k.1 < l := k.2
      by_cases h0k : k.1 = 0
      · exact hk (Fin.ext h0k)
      · by_cases hlk : k.1 + 1 < l
        · exact hmid ⟨k, hkn, by omega, hlk⟩
        · exact hkn (by convert hmem; exact Fin.ext (by dsimp [il]; omega))
    intro hsph
    have hsub : J ⊆ ({i0, il}ᶜ : Set (Fin (DynkinType.C l).rank)) := by
      intro k hk hmem
      rcases hmem with rfl | rfl
      · exact hi0_not hk
      · exact hil_not hk
    exact not_isLieSphericalDoubleFlag_C_zero_last l hl K
      ((DynkinType.C l).isLieSphericalDoubleFlag_mono hl K hsub hsph)

end TypeCObstruction

end TauCeti.DynkinType
