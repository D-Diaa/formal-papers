module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unitary Doubling Embeddings, Siegel Parabolic Orbits, and Open Dense Cells

Algebraic and geometric foundations of Piatetski-Shapiro and Rallis's doubling construction for
unitary groups of nonsingular $\sigma$-Hermitian forms (M. Harris, S. S. Kudla, and W. J. Sweet,
1996, §§1--2 and Proposition 3.2, and E. M. Lapid and S. Rallis, 2005, §2):
1. Involutive automorphisms, `udeDagger`, $\sigma$-Hermitian/skew-Hermitian forms, `udeHermPairing`,
   `IsInUnitaryGroup`, `IsInOppUnitaryGroup`, and explicit unitary inverse `udeInv`.
2. Block-diagonal doubling `doubledHermitianForm` and `doublingBlockEmbed` on $V \oplus (-V)$.
3. Diagonal/anti-diagonal isotropic subspaces, Cayley polarization `udeCayleyPol`, split hyperbolic
   form `splitHyperbolicForm`, `doublingPolEmbed`, Siegel intersection (`g₁ = g₂`), Levi action,
   and Garrett right-coset parameterization `garrett_coset_eq_iff`.
4. Siegel Bruhat rank `doublingCosetRank`, involutive orbit representatives `doublingOrbitRep`
   ($0 \le r \le m$), pairwise distinctness of all $m + 1$ double cosets, open dense cell criterion
   `IsUnit (g₁ - g₂).det`, and unipotent stabilizer triviality at $r = m$.
5. Base-field $F$-linear Lie algebra equivalences ($4 m^2$, $3 m^2$, $m^2$, $(m - r)^2$) and
   Cayley norm-one torus embeddings `udeCayleyTorus` over `[NumberField F]`.
6. Non-diagonal anisotropic ground examples over $\mathbb{C}$ at $m = 2$ and $m = 3$.
-/

@[expose] public section
noncomputable section
open Matrix

namespace NumberTheory.Automorphic.UnitaryDoublingEmbed

/-! ### 1. Involutive Automorphisms, $\sigma$-Hermitian Forms, and Unitary Groups -/

section HermitianForms

/-- Predicate asserting that a ring endomorphism $\sigma : E \to E$ is involutive. -/
def IsInvolutiveAuto {E : Type*} [CommRing E] (σ : E →+* E) : Prop := ∀ x : E, σ (σ x) = x

/-- The identity ring endomorphism and complex conjugation are involutive automorphisms. -/
theorem isInvolutiveAuto_examples (E : Type*) [CommRing E] :
    IsInvolutiveAuto (RingHom.id E) ∧ IsInvolutiveAuto (starRingEnd ℂ) :=
  ⟨fun _ => rfl, fun z => star_star z⟩

/-- The $\sigma$-conjugate transpose $X^\dagger$ of an $n \times k$ matrix $X$ over $E$. -/
def udeDagger {n k E : Type*} [CommRing E] (σ : E →+* E) (X : Matrix n k E) : Matrix k n E :=
  X.transpose.map σ

/-- Entrywise evaluation of `udeDagger`. -/
@[scoped simp]
theorem udeDagger_apply {n k E : Type*} [CommRing E] (σ : E →+* E) (X : Matrix n k E) (i : k)
    (j : n) : udeDagger σ X i j = σ (X j i) := rfl

/-- `udeDagger` maps the zero matrix to zero. -/
@[scoped simp] theorem udeDagger_zero {n k E : Type*} [CommRing E] (σ : E →+* E) :
    udeDagger σ (0 : Matrix n k E) = 0 := Matrix.ext fun _ _ => map_zero σ

/-- `udeDagger` fixes the identity matrix. -/
@[scoped simp] theorem udeDagger_one {n E : Type*} [DecidableEq n] [CommRing E] (σ : E →+* E) :
    udeDagger σ (1 : Matrix n n E) = 1 := Matrix.ext fun i j => by
  by_cases hij : i = j
  · subst hij
    simp [udeDagger]
  · simp [udeDagger, Matrix.one_apply_ne hij]

/-- Compatibility of `udeDagger` with matrix negation. -/
@[scoped simp]
theorem udeDagger_neg {n k E : Type*} [CommRing E] (σ : E →+* E) (X : Matrix n k E) :
    udeDagger σ (-X) = -udeDagger σ X := Matrix.ext fun i j => map_neg σ (X j i)

/-- Additivity, subtraction compatibility, and $\sigma$-semilinearity of `udeDagger`. -/
theorem udeDagger_linear {n k E : Type*} [CommRing E] (σ : E →+* E) (c : E) (X Y : Matrix n k E) :
    udeDagger σ (X + Y) = udeDagger σ X + udeDagger σ Y ∧
      udeDagger σ (X - Y) = udeDagger σ X - udeDagger σ Y ∧
      udeDagger σ (c • X) = σ c • udeDagger σ X :=
  ⟨Matrix.ext fun i j => map_add σ (X j i) (Y j i), Matrix.ext fun i j => map_sub σ (X j i) (Y j i),
    Matrix.ext fun i j => map_mul σ c (X j i)⟩

/-- Anti-multiplicativity of `udeDagger`: $(X Y)^\dagger = Y^\dagger X^\dagger$. -/
theorem udeDagger_mul {n k l E : Type*} [Fintype k] [CommRing E] (σ : E →+* E)
    (X : Matrix n k E) (Y : Matrix k l E) :
    udeDagger σ (X * Y) = udeDagger σ Y * udeDagger σ X := Matrix.ext fun i j => by
  simp only [udeDagger_apply, Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm (σ (X j a)) (σ (Y a i))

/-- Involutive property $(X^\dagger)^\dagger = X$ when $\sigma$ is involutive. -/
theorem udeDagger_udeDagger {n k E : Type*} [CommRing E] {σ : E →+* E}
    (hσ : IsInvolutiveAuto σ) (X : Matrix n k E) : udeDagger σ (udeDagger σ X) = X :=
  Matrix.ext fun i j => hσ (X i j)

/-- Determinant identity $\det(A^\dagger) = \sigma(\det A)$. -/
theorem det_udeDagger {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E]
    (σ : E →+* E) (A : Matrix n n E) : (udeDagger σ A).det = σ A.det :=
  (σ.map_det A.transpose).symm.trans (congr_arg σ A.det_transpose)

/-- Block transpose formula for `udeDagger` on $2 \times 2$ block matrices. -/
theorem udeDagger_fromBlocks {n₁ n₂ k₁ k₂ E : Type*} [CommRing E] (σ : E →+* E)
    (A : Matrix n₁ k₁ E) (B : Matrix n₁ k₂ E) (C : Matrix n₂ k₁ E) (D : Matrix n₂ k₂ E) :
    udeDagger σ (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (udeDagger σ A) (udeDagger σ C) (udeDagger σ B) (udeDagger σ D) := by
  rw [udeDagger, Matrix.fromBlocks_transpose, Matrix.fromBlocks_map]
  rfl

/-- Predicate asserting that a square matrix $H$ is $\sigma$-Hermitian ($H^\dagger = H$). -/
def IsUdeHermitian {n E : Type*} [CommRing E] (σ : E →+* E) (H : Matrix n n E) : Prop :=
  udeDagger σ H = H

/-- Predicate asserting that $X$ is $\sigma$-skew-Hermitian ($X^\dagger = -X$). -/
def IsUdeSkewHermitian {n E : Type*} [CommRing E] (σ : E →+* E) (X : Matrix n n E) : Prop :=
  udeDagger σ X = -X

/-- Negating a matrix preserves `IsUdeHermitian`. -/
@[scoped simp]
theorem isUdeHermitian_neg_iff {n E : Type*} [CommRing E] (σ : E →+* E) (H : Matrix n n E) :
    IsUdeHermitian σ (-H) ↔ IsUdeHermitian σ H := by
  simp only [IsUdeHermitian, udeDagger_neg, neg_inj]

/-- Canonical $\sigma$-Hermitian and skew-Hermitian matrices: $I_n$, $0$, and $X - X^\dagger$. -/
theorem udeHermitian_basic {n E : Type*} [DecidableEq n] [CommRing E] {σ : E →+* E}
    (hσ : IsInvolutiveAuto σ) (X : Matrix n n E) :
    IsUdeHermitian σ (1 : Matrix n n E) ∧ IsUdeSkewHermitian σ (0 : Matrix n n E) ∧
      IsUdeSkewHermitian σ (X - udeDagger σ X) :=
  ⟨udeDagger_one σ, by rw [IsUdeSkewHermitian, udeDagger_zero, neg_zero], by
    rw [IsUdeSkewHermitian, (udeDagger_linear σ 0 X (udeDagger σ X)).2.1,
      udeDagger_udeDagger hσ, neg_sub]⟩

/-- The $\sigma$-sesquilinear pairing $\langle v, w \rangle_H = \sum_i \sigma(v_i) (H w)_i$. -/
def udeHermPairing {n E : Type*} [Fintype n] [CommRing E] (σ : E →+* E)
    (H : Matrix n n E) (v w : n → E) : E := dotProduct (σ ∘ v) (H.mulVec w)

/-- Conjugate symmetry $\sigma(\langle v, w \rangle_H) = \langle w, v \rangle_H$. -/
theorem udeHermPairing_symm {n E : Type*} [Fintype n] [CommRing E] {σ : E →+* E}
    (hσ : IsInvolutiveAuto σ) {H : Matrix n n E} (hH : IsUdeHermitian σ H) (v w : n → E) :
    σ (udeHermPairing σ H v w) = udeHermPairing σ H w v := by
  simp only [udeHermPairing, dotProduct, Function.comp_apply, Matrix.mulVec, map_sum, map_mul]
  have he : ∀ i j : n, σ (H i j) = H j i := fun i j => by
    simpa [udeDagger_apply] using congr_fun (congr_fun hH j) i
  calc
    ∑ i : n, σ (σ (v i)) * ∑ j : n, σ (H i j) * σ (w j)
        = ∑ i : n, ∑ j : n, v i * (H j i * σ (w j)) := Finset.sum_congr rfl fun i _ => by
          rw [hσ (v i), Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [he i j]
    _ = ∑ j : n, ∑ i : n, v i * (H j i * σ (w j)) := Finset.sum_comm
    _ = ∑ j : n, σ (w j) * ∑ i : n, H j i * v i := Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring

/-- Predicate asserting that $g$ lies in the unitary group $U(H)$ ($g^\dagger H g = H$). -/
def IsInUnitaryGroup {n E : Type*} [Fintype n] [CommRing E] (σ : E →+* E)
    (H g : Matrix n n E) : Prop := udeDagger σ g * H * g = H

/-- Predicate asserting that $g$ preserves the opposite $\sigma$-Hermitian form $-H$. -/
def IsInOppUnitaryGroup {n E : Type*} [Fintype n] [CommRing E] (σ : E →+* E)
    (H g : Matrix n n E) : Prop := IsInUnitaryGroup σ (-H) g

/-- Equality of unitary groups for $-H$ and $H$. -/
@[scoped simp]
theorem isInOppUnitaryGroup_iff {n E : Type*} [Fintype n] [CommRing E] (σ : E →+* E)
    (H g : Matrix n n E) : IsInOppUnitaryGroup σ H g ↔ IsInUnitaryGroup σ H g := by
  simp only [IsInOppUnitaryGroup, IsInUnitaryGroup, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- The identity matrix preserves any form $H$. -/
theorem isInUnitaryGroup_one {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E]
    (σ : E →+* E) (H : Matrix n n E) : IsInUnitaryGroup σ H 1 := by
  rw [IsInUnitaryGroup, udeDagger_one, Matrix.one_mul, Matrix.mul_one]

/-- Multiplication closure of `IsInUnitaryGroup`. -/
theorem isInUnitaryGroup_mul {n E : Type*} [Fintype n] [CommRing E] {σ : E →+* E}
    {H g₁ g₂ : Matrix n n E} (hg₁ : IsInUnitaryGroup σ H g₁) (hg₂ : IsInUnitaryGroup σ H g₂) :
    IsInUnitaryGroup σ H (g₁ * g₂) := by
  rw [IsInUnitaryGroup] at hg₁ hg₂ ⊢
  calc
    udeDagger σ (g₁ * g₂) * H * (g₁ * g₂)
        = udeDagger σ g₂ * (udeDagger σ g₁ * H * g₁) * g₂ := by
          rw [udeDagger_mul]
          simp only [Matrix.mul_assoc]
    _ = H := by rw [hg₁, hg₂]

/-- Unitary matrices act isometrically with respect to `udeHermPairing`. -/
theorem udeHermPairing_unitary {n E : Type*} [Fintype n] [CommRing E] {σ : E →+* E}
    {H g : Matrix n n E} (hg : IsInUnitaryGroup σ H g) (v w : n → E) :
    udeHermPairing σ H (g.mulVec v) (g.mulVec w) = udeHermPairing σ H v w := by
  have hcomp : σ ∘ g.mulVec v = (udeDagger σ g).vecMul (σ ∘ v) := funext fun j => by
    simp only [Function.comp_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, udeDagger_apply,
      map_sum, map_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm (σ (g j i)) (σ (v i))
  rw [udeHermPairing, hcomp, Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hg, udeHermPairing]

/-- Norm-one determinant identity and invertibility of $\det g$ for $g \in U(H)$. -/
theorem det_norm_of_isInUnitaryGroup {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E]
    {σ : E →+* E} {H g : Matrix n n E} (hH : IsUnit H.det) (hg : IsInUnitaryGroup σ H g) :
    σ g.det * g.det = 1 ∧ IsUnit g.det := by
  have hdet := congr_arg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, det_udeDagger] at hdet
  have hmul : (σ g.det * g.det) * H.det = 1 * H.det := by
    rw [one_mul]
    linear_combination hdet
  rcases hH with ⟨u, hu⟩
  rw [← hu] at hmul
  have hnorm : σ g.det * g.det = 1 := by simpa [mul_assoc] using congr_arg (· * (↑u⁻¹ : E)) hmul
  exact ⟨hnorm, ⟨⟨g.det, σ g.det, mul_comm (σ g.det) g.det ▸ hnorm, hnorm⟩, rfl⟩⟩

/-- Explicit unitary inverse $H^{-1} g^\dagger H$ associated to a nonsingular form $H$. -/
def udeInv {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E] (σ : E →+* E)
    (H g : Matrix n n E) : Matrix n n E := H⁻¹ * udeDagger σ g * H

/-- Left/right inverse laws and equality `udeInv σ H g = g⁻¹` for $g \in U(H)$. -/
theorem udeInv_mul_cancel {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E]
    {σ : E →+* E} {H g : Matrix n n E} (hH : IsUnit H.det) (hg : IsInUnitaryGroup σ H g) :
    udeInv σ H g * g = 1 ∧ udeInv σ H g = g⁻¹ ∧ g * udeInv σ H g = 1 := by
  have hL : udeInv σ H g * g = 1 := by
    rw [udeInv, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (udeDagger σ g), hg,
      Matrix.nonsing_inv_mul H hH]
  have heq : udeInv σ H g = g⁻¹ := (Matrix.inv_eq_left_inv hL).symm
  exact ⟨hL, heq, heq ▸ Matrix.mul_nonsing_inv g (det_norm_of_isInUnitaryGroup hH hg).2⟩

/-- Inverse closure of $U(H)$ under `udeInv` when $\sigma$ is involutive and $H$ is nonsingular. -/
theorem isInUnitaryGroup_udeInv {n E : Type*} [Fintype n] [DecidableEq n] [CommRing E]
    {σ : E →+* E} (hσ : IsInvolutiveAuto σ) {H g : Matrix n n E}
    (hHerm : IsUdeHermitian σ H) (hH : IsUnit H.det) (hg : IsInUnitaryGroup σ H g) :
    IsInUnitaryGroup σ H (udeInv σ H g) := by
  have hmul : H * udeDagger σ H⁻¹ = 1 := by
    nth_rw 1 [← hHerm]
    rw [← udeDagger_mul, Matrix.nonsing_inv_mul H hH, udeDagger_one]
  have hHinv : udeDagger σ H⁻¹ * H = 1 := by
    rw [← Matrix.inv_eq_right_inv hmul, Matrix.nonsing_inv_mul H hH]
  have hLeft : udeDagger σ (udeInv σ H g) * H = H * g := by
    simp only [udeInv, udeDagger_mul, udeDagger_udeDagger hσ, Matrix.mul_assoc, hHinv,
      Matrix.mul_one]
    rw [hHerm]
  rw [IsInUnitaryGroup, hLeft, Matrix.mul_assoc, (udeInv_mul_cancel hH hg).2.2, Matrix.mul_one]

end HermitianForms

/-! ### 2. Block-Diagonal Doubling Embedding $U(V) \times U(-V) \hookrightarrow U(V \oplus (-V))$ -/

section BlockDoubling

/-- The doubled $\sigma$-Hermitian form $\mathrm{diag}(H, -H)$ on $E^m \oplus E^m$. -/
def doubledHermitianForm {m : ℕ} {E : Type*} [CommRing E]
    (H : Matrix (Fin m) (Fin m) E) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E :=
  Matrix.fromBlocks H 0 0 (-H)

/-- Hermitian equivalence, determinant, and nonsingularity of `doubledHermitianForm H`. -/
theorem doubledHermitianForm_props {m : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin m) (Fin m) E) :
    (IsUdeHermitian σ (doubledHermitianForm H) ↔ IsUdeHermitian σ H) ∧
      (doubledHermitianForm H).det = (-1 : E) ^ m * (H.det * H.det) ∧
      (IsUnit (doubledHermitianForm H).det ↔ IsUnit H.det) := by
  have hdet : (doubledHermitianForm H).det = (-1 : E) ^ m * (H.det * H.det) := by
    rw [doubledHermitianForm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Fintype.card_fin]
    ring
  refine ⟨⟨fun h => Matrix.ext fun i j => ?_, fun h => ?_⟩, hdet, ?_⟩
  · simpa [doubledHermitianForm, IsUdeHermitian, udeDagger_fromBlocks] using
      congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)
  · rw [IsUdeHermitian, doubledHermitianForm, udeDagger_fromBlocks, udeDagger_zero,
      udeDagger_neg, h]
  · rw [hdet, IsUnit.mul_iff]
    exact ⟨fun ⟨_, hsq⟩ => (IsUnit.mul_iff.mp hsq).1,
      fun hH => ⟨IsUnit.pow m isUnit_neg_one, IsUnit.mul hH hH⟩⟩

/-- Block-diagonal doubling map $\iota_{\mathrm{diag}}(g_1, g_2) = \mathrm{diag}(g_1, g_2)$. -/
def doublingBlockEmbed {m : ℕ} {E : Type*} [CommRing E]
    (g₁ g₂ : Matrix (Fin m) (Fin m) E) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E :=
  Matrix.fromBlocks g₁ 0 0 g₂

/-- `doublingBlockEmbed` maps $(1, 1)$ to $I_{2 m}$. -/
@[scoped simp] theorem doublingBlockEmbed_one {m : ℕ} {E : Type*} [CommRing E] :
    doublingBlockEmbed (1 : Matrix (Fin m) (Fin m) E) 1 = 1 := Matrix.fromBlocks_one

/-- Multiplicativity, injectivity, and determinant factorization of `doublingBlockEmbed`. -/
theorem doublingBlockEmbed_algebraic {m : ℕ} {E : Type*} [CommRing E]
    (g₁ g₂ h₁ h₂ : Matrix (Fin m) (Fin m) E) : doublingBlockEmbed (g₁ * h₁) (g₂ * h₂) =
        doublingBlockEmbed g₁ g₂ * doublingBlockEmbed h₁ h₂ ∧
      (doublingBlockEmbed g₁ g₂ = doublingBlockEmbed h₁ h₂ ↔ g₁ = h₁ ∧ g₂ = h₂) ∧
      (doublingBlockEmbed g₁ g₂).det = g₁.det * g₂.det :=
  ⟨by simp [doublingBlockEmbed, Matrix.fromBlocks_multiply],
    ⟨fun h => ⟨Matrix.ext fun i j => congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j),
      Matrix.ext fun i j => congr_fun (congr_fun h (Sum.inr i)) (Sum.inr j)⟩,
      fun ⟨e₁, e₂⟩ => by rw [e₁, e₂]⟩, Matrix.det_fromBlocks_zero₂₁ g₁ 0 g₂⟩

/-- Unitary characterization: $\iota_{\mathrm{diag}}(g_1, g_2)$ preserves $\mathrm{diag}(H, -H)$
iff $g_1 \in U(H)$ and $g_2 \in U(-H)$. -/
theorem doublingBlockEmbed_unitary_iff {m : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H g₁ g₂ : Matrix (Fin m) (Fin m) E) :
    IsInUnitaryGroup σ (doubledHermitianForm H) (doublingBlockEmbed g₁ g₂) ↔
      IsInUnitaryGroup σ H g₁ ∧ IsInOppUnitaryGroup σ H g₂ := by
  have hprod : udeDagger σ (doublingBlockEmbed g₁ g₂) * doubledHermitianForm H *
      doublingBlockEmbed g₁ g₂ =
      Matrix.fromBlocks (udeDagger σ g₁ * H * g₁) 0 0 (-(udeDagger σ g₂ * H * g₂)) := by
    simp only [doublingBlockEmbed, doubledHermitianForm, udeDagger_fromBlocks, udeDagger_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero]
  rw [IsInUnitaryGroup, hprod, doubledHermitianForm, isInOppUnitaryGroup_iff, IsInUnitaryGroup,
    IsInUnitaryGroup]
  exact ⟨fun h => ⟨Matrix.ext fun i j => congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j),
    Matrix.ext fun i j => neg_inj.mp (congr_fun (congr_fun h (Sum.inr i)) (Sum.inr j))⟩,
    fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩

end BlockDoubling

/-! ### 3. Diagonal Isotropic Subspace, Cayley Polarization, and Siegel Intersection -/

section PolarizationAndSiegel

/-- Upper-left $m \times m$ block of a $2 m \times 2 m$ matrix on `Fin m ⊕ Fin m`. -/
def udeUpperLeft {m : ℕ} {E : Type*}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Matrix (Fin m) (Fin m) E := M.toBlocks₁₁

/-- Upper-right $m \times m$ block of a $2 m \times 2 m$ matrix on `Fin m ⊕ Fin m`. -/
def udeUpperRight {m : ℕ} {E : Type*}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Matrix (Fin m) (Fin m) E := M.toBlocks₁₂

/-- Lower-left $m \times m$ block of a $2 m \times 2 m$ matrix on `Fin m ⊕ Fin m`. -/
def udeLowerLeft {m : ℕ} {E : Type*}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Matrix (Fin m) (Fin m) E := M.toBlocks₂₁

/-- Lower-right $m \times m$ block of a $2 m \times 2 m$ matrix on `Fin m ⊕ Fin m`. -/
def udeLowerRight {m : ℕ} {E : Type*}
    (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Matrix (Fin m) (Fin m) E := M.toBlocks₂₂

/-- `udeLowerLeft` extracts the $(2, 1)$-block of `Matrix.fromBlocks`. -/
@[scoped simp]
theorem udeLowerLeft_fromBlocks {m : ℕ} {E : Type*} (A B C D : Matrix (Fin m) (Fin m) E) :
    udeLowerLeft (Matrix.fromBlocks A B C D) = C := rfl

/-- Reassembling a $2 m \times 2 m$ matrix from its four $m \times m$ blocks. -/
theorem fromBlocks_udeBlocks {m : ℕ} {E : Type*} (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    Matrix.fromBlocks (udeUpperLeft M) (udeUpperRight M) (udeLowerLeft M) (udeLowerRight M) = M :=
  Matrix.fromBlocks_toBlocks M

/-- Diagonal vector $v^\triangle = (v, v) \in E^m \oplus E^m$. -/
def udeDiagVec {m : ℕ} {E : Type*} (v : Fin m → E) : Fin m ⊕ Fin m → E := Sum.elim v v

/-- Anti-diagonal vector $v^\nabla = (v, -v) \in E^m \oplus E^m$. -/
def udeAntiDiagVec {m : ℕ} {E : Type*} [Neg E] (v : Fin m → E) : Fin m ⊕ Fin m → E :=
  Sum.elim v (-v)

private lemma pairing_sum_elim {m : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin m) (Fin m) E) (v₁ v₂ w₁ w₂ : Fin m → E) :
    udeHermPairing σ (doubledHermitianForm H) (Sum.elim v₁ v₂) (Sum.elim w₁ w₂) =
      udeHermPairing σ H v₁ w₁ - udeHermPairing σ H v₂ w₂ := by
  simp only [udeHermPairing, doubledHermitianForm, dotProduct, Fintype.sum_sum_type,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, zero_mul, neg_mul, Finset.sum_const_zero, add_zero,
    zero_add, Finset.sum_neg_distrib, mul_neg]
  ring

/-- Isotropy of $V^\triangle$ and $V^\nabla$ under $\mathrm{diag}(H, -H)$ and cross-pairing
$2 \langle v, w \rangle_H$. -/
theorem udeDiag_isotropic_pairing {m : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin m) (Fin m) E) (v w : Fin m → E) :
    udeHermPairing σ (doubledHermitianForm H) (udeDiagVec v) (udeDiagVec w) = 0 ∧
      udeHermPairing σ (doubledHermitianForm H) (udeAntiDiagVec v) (udeAntiDiagVec w) = 0 ∧
      udeHermPairing σ (doubledHermitianForm H) (udeDiagVec v) (udeAntiDiagVec w) =
        (2 : E) * udeHermPairing σ H v w := by
  refine ⟨by rw [udeDiagVec, udeDiagVec, pairing_sum_elim, sub_self], ?_, ?_⟩
  · rw [udeAntiDiagVec, udeAntiDiagVec, pairing_sum_elim]
    have hneg : udeHermPairing σ H (-v) (-w) = udeHermPairing σ H v w := by
      simp only [udeHermPairing, dotProduct, Function.comp_apply, Pi.neg_apply, map_neg,
        Matrix.mulVec_neg, neg_mul_neg]
    rw [hneg, sub_self]
  · rw [udeDiagVec, udeAntiDiagVec, pairing_sum_elim]
    have hneg : udeHermPairing σ H v (-w) = -udeHermPairing σ H v w := by
      simp [udeHermPairing, Matrix.mulVec_neg]
    rw [hneg]
    ring

/-- Cayley polarization matrix $C_{\mathrm{pol}} = \mathrm{fromBlocks}\,1\,1\,1\,(-1)$. -/
def udeCayleyPol (E : Type*) [CommRing E] (m : ℕ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E := Matrix.fromBlocks 1 1 1 (-1)

/-- Explicit inverse $C_{\mathrm{pol}}^{-1} = 2^{-1} C_{\mathrm{pol}}$ over a field. -/
def udeCayleyPolInv (E : Type*) [Field E] (m : ℕ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E := (2 : E)⁻¹ • Matrix.fromBlocks 1 1 1 (-1)

private lemma cayley_sq {E : Type*} [CommRing E] (m : ℕ) : udeCayleyPol E m * udeCayleyPol E m =
      (2 : E) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) := by
  rw [udeCayleyPol, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_neg, neg_neg, add_neg_cancel]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  have htwo : (1 : Matrix (Fin m) (Fin m) E) + 1 = (2 : E) • 1 :=
    Matrix.ext fun _ _ => by simp [two_mul]
  rw [htwo]

/-- Inverse laws for `udeCayleyPol` and basis action $(v, w) \mapsto v^\triangle + w^\nabla$. -/
theorem udeCayleyPol_inv_and_action (E : Type*) [Field E] [CharZero E] (m : ℕ) (v w : Fin m → E) :
    udeCayleyPol E m * udeCayleyPolInv E m = 1 ∧ udeCayleyPolInv E m * udeCayleyPol E m = 1 ∧
      (udeCayleyPol E m).mulVec (Sum.elim v w) = udeDiagVec v + udeAntiDiagVec w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [udeCayleyPolInv, ← udeCayleyPol, Matrix.mul_smul, cayley_sq, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : E) ≠ 0), one_smul]
  · rw [udeCayleyPolInv, ← udeCayleyPol, Matrix.smul_mul, cayley_sq, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : E) ≠ 0), one_smul]
  · rw [udeCayleyPol, Matrix.fromBlocks_mulVec]
    ext x
    cases x with
    | inl _ => simp [udeDiagVec, udeAntiDiagVec]
    | inr _ => simp [udeDiagVec, udeAntiDiagVec, Matrix.neg_mulVec]

private lemma mul_cayley_cancel {E : Type*} [Field E] [CharZero E] {m : ℕ}
    (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    A * udeCayleyPol E m * udeCayleyPolInv E m = A := by
  rw [Matrix.mul_assoc, (udeCayleyPol_inv_and_action E m 0 0).1, Matrix.mul_one]

private lemma mul_cayley_inv {E : Type*} [Field E] [CharZero E] {m : ℕ}
    (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    A * udeCayleyPolInv E m * udeCayleyPol E m = A := by
  rw [Matrix.mul_assoc, (udeCayleyPol_inv_and_action E m 0 0).2.1, Matrix.mul_one]

/-- The split hyperbolic form $\mathrm{fromBlocks}\,0\,H\,H\,0$ on $E^m \oplus E^m$. -/
def splitHyperbolicForm {m : ℕ} {E : Type*} [CommRing E]
    (H : Matrix (Fin m) (Fin m) E) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E :=
  Matrix.fromBlocks 0 H H 0

/-- Hermitian criterion for `splitHyperbolicForm H` and Cayley pullback identity. -/
theorem udeCayleyPol_pullback_form {m : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin m) (Fin m) E) :
    (IsUdeHermitian σ (splitHyperbolicForm H) ↔ IsUdeHermitian σ H) ∧
      udeDagger σ (udeCayleyPol E m) * doubledHermitianForm H * udeCayleyPol E m =
        (2 : E) • splitHyperbolicForm H := by
  refine ⟨⟨fun h => Matrix.ext fun i j => ?_, fun h => ?_⟩, ?_⟩
  · simpa [splitHyperbolicForm, IsUdeHermitian, udeDagger_fromBlocks] using
      congr_fun (congr_fun h (Sum.inl i)) (Sum.inr j)
  · rw [IsUdeHermitian, splitHyperbolicForm, udeDagger_fromBlocks, udeDagger_zero, h]
  · have hdagg : udeDagger σ (udeCayleyPol E m) = udeCayleyPol E m := by
      simp [udeCayleyPol, udeDagger_fromBlocks]
    have htwo : H + H = (2 : E) • H := Matrix.ext fun _ _ => by simp [two_mul]
    rw [hdagg, udeCayleyPol, doubledHermitianForm, splitHyperbolicForm, Matrix.fromBlocks_smul,
      smul_zero]
    simp [Matrix.fromBlocks_multiply, htwo]

/-- Polarized doubling embedding $\iota_{\mathrm{pol}}(g_1, g_2)$ into $2 m \times 2 m$ matrices. -/
def doublingPolEmbed {m : ℕ} {E : Type*} [Field E]
    (g₁ g₂ : Matrix (Fin m) (Fin m) E) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E :=
  (2 : E)⁻¹ • Matrix.fromBlocks (g₁ + g₂) (g₁ - g₂) (g₁ - g₂) (g₁ + g₂)

/-- Conjugation formula expressing `doublingPolEmbed` via `udeCayleyPolInv` and `udeCayleyPol`. -/
theorem doublingPolEmbed_eq_conj {m : ℕ} {E : Type*} [Field E]
    (g₁ g₂ : Matrix (Fin m) (Fin m) E) :
    doublingPolEmbed g₁ g₂ = udeCayleyPolInv E m * doublingBlockEmbed g₁ g₂ * udeCayleyPol E m := by
  rw [doublingPolEmbed, udeCayleyPolInv, doublingBlockEmbed, udeCayleyPol,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [sub_eq_add_neg]

/-- Polarized doubling maps $(1, 1)$ to $I_{2 m}$. -/
@[scoped simp] theorem doublingPolEmbed_one {m : ℕ} {E : Type*} [Field E] [CharZero E] :
    doublingPolEmbed (1 : Matrix (Fin m) (Fin m) E) 1 = 1 := by
  rw [doublingPolEmbed_eq_conj, doublingBlockEmbed_one, Matrix.mul_one,
    (udeCayleyPol_inv_and_action E m 0 0).2.1]

/-- Diagonal pairs $(g, g)$ remain block-diagonal $\mathrm{diag}(g, g)$ in polarized coordinates. -/
theorem doublingPolEmbed_diag {m : ℕ} {E : Type*} [Field E] [CharZero E]
    (g : Matrix (Fin m) (Fin m) E) : doublingPolEmbed g g = doublingBlockEmbed g g := by
  rw [doublingPolEmbed, sub_self, Matrix.fromBlocks_smul, smul_zero, doublingBlockEmbed,
    ← two_smul E g, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : E) ≠ 0), one_smul]

/-- Multiplicativity of `doublingPolEmbed` in characteristic zero. -/
theorem doublingPolEmbed_mul {m : ℕ} {E : Type*} [Field E] [CharZero E]
    (g₁ g₂ h₁ h₂ : Matrix (Fin m) (Fin m) E) :
    doublingPolEmbed (g₁ * h₁) (g₂ * h₂) = doublingPolEmbed g₁ g₂ * doublingPolEmbed h₁ h₂ := by
  rw [doublingPolEmbed_eq_conj, doublingPolEmbed_eq_conj, doublingPolEmbed_eq_conj,
    (doublingBlockEmbed_algebraic g₁ g₂ h₁ h₂).1]
  simp only [← Matrix.mul_assoc, mul_cayley_cancel]

/-- Bilateral injectivity and determinant factorization of `doublingPolEmbed`. -/
theorem doublingPolEmbed_inj_and_det {m : ℕ} {E : Type*} [Field E] [CharZero E]
    (g₁ g₂ h₁ h₂ : Matrix (Fin m) (Fin m) E) :
    (doublingPolEmbed g₁ g₂ = doublingPolEmbed h₁ h₂ ↔ g₁ = h₁ ∧ g₂ = h₂) ∧
      (doublingPolEmbed g₁ g₂).det = g₁.det * g₂.det := by
  refine ⟨⟨fun h => ?_, fun ⟨e₁, e₂⟩ => by rw [e₁, e₂]⟩, ?_⟩
  · have hconj := congr_arg (fun X => udeCayleyPol E m * X * udeCayleyPolInv E m) h
    simp only [doublingPolEmbed_eq_conj, ← Matrix.mul_assoc,
      (udeCayleyPol_inv_and_action E m 0 0).1, Matrix.one_mul, mul_cayley_cancel] at hconj
    exact (doublingBlockEmbed_algebraic g₁ g₂ h₁ h₂).2.1.mp hconj
  · rw [doublingPolEmbed_eq_conj, Matrix.det_mul, Matrix.det_mul]
    have hdet_inv : (udeCayleyPolInv E m).det * (udeCayleyPol E m).det = 1 := by
      rw [← Matrix.det_mul, (udeCayleyPol_inv_and_action E m 0 0).2.1, Matrix.det_one]
    calc
      (udeCayleyPolInv E m).det * (doublingBlockEmbed g₁ g₂).det * (udeCayleyPol E m).det
          = ((udeCayleyPolInv E m).det * (udeCayleyPol E m).det) *
              (doublingBlockEmbed g₁ g₂).det := by ring
      _ = g₁.det * g₂.det := by rw [hdet_inv, one_mul, (doublingBlockEmbed_algebraic g₁ g₂ 1 1).2.2]

/-- Unitary characterization: $\iota_{\mathrm{pol}}(g_1, g_2)$ preserves `splitHyperbolicForm H`
iff $g_1 \in U(H)$ and $g_2 \in U(-H)$. -/
theorem doublingPolEmbed_unitary_iff {m : ℕ} {E : Type*} [Field E] [CharZero E]
    (σ : E →+* E) (H g₁ g₂ : Matrix (Fin m) (Fin m) E) :
    IsInUnitaryGroup σ (splitHyperbolicForm H) (doublingPolEmbed g₁ g₂) ↔
      IsInUnitaryGroup σ H g₁ ∧ IsInOppUnitaryGroup σ H g₂ := by
  have hdagg_pol : udeDagger σ (udeCayleyPol E m) = udeCayleyPol E m := by
    simp [udeCayleyPol, udeDagger_fromBlocks]
  have hdagg_inv : udeDagger σ (udeCayleyPolInv E m) = udeCayleyPolInv E m := by
    have hmap : σ (2 : E)⁻¹ = (2 : E)⁻¹ := by rw [map_inv₀, map_ofNat]
    rw [udeCayleyPolInv, ← udeCayleyPol,
      (udeDagger_linear σ (2 : E)⁻¹ (udeCayleyPol E m) 0).2.2, hdagg_pol, hmap]
  have hsplit : splitHyperbolicForm H =
      (2 : E)⁻¹ • (udeCayleyPol E m * doubledHermitianForm H * udeCayleyPol E m) := by
    have hp := (udeCayleyPol_pullback_form σ H).2
    rw [hdagg_pol] at hp
    rw [hp, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : E) ≠ 0), one_smul]
  have lhs_calc :
      udeDagger σ (doublingPolEmbed g₁ g₂) * splitHyperbolicForm H * doublingPolEmbed g₁ g₂ =
        (2 : E)⁻¹ • (udeCayleyPol E m * (udeDagger σ (doublingBlockEmbed g₁ g₂) *
          doubledHermitianForm H * doublingBlockEmbed g₁ g₂) * udeCayleyPol E m) := by
    rw [doublingPolEmbed_eq_conj, udeDagger_mul, udeDagger_mul, hdagg_pol, hdagg_inv, hsplit]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, mul_cayley_inv,
      mul_cayley_cancel]
  rw [← doublingBlockEmbed_unitary_iff σ H g₁ g₂, IsInUnitaryGroup, IsInUnitaryGroup, lhs_calc]
  refine ⟨fun h => ?_, fun h => by rw [h, ← hsplit]⟩
  rw [hsplit] at h
  have hsmul : udeCayleyPol E m * (udeDagger σ (doublingBlockEmbed g₁ g₂) *
      doubledHermitianForm H * doublingBlockEmbed g₁ g₂) * udeCayleyPol E m =
      udeCayleyPol E m * doubledHermitianForm H * udeCayleyPol E m := by
    simpa [smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : E) ≠ 0)] using congr_arg ((2 : E) • ·) h
  have hconj := congr_arg (fun X => udeCayleyPolInv E m * X * udeCayleyPolInv E m) hsmul
  simpa only [← Matrix.mul_assoc, (udeCayleyPol_inv_and_action E m 0 0).2.1, Matrix.one_mul,
    mul_cayley_cancel] using hconj

/-- Membership in the Siegel parabolic stabilizing $E^m \oplus 0$: vanishing of `udeLowerLeft`. -/
def IsInSiegelParabolic {m : ℕ} {E : Type*} [Zero E]
    (p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Prop := udeLowerLeft p = 0

/-- Membership in the hyperbolic Siegel parabolic subgroup $P(V^\triangle) \le U(W)$. -/
def IsInHyperbolicSiegel {m : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (H : Matrix (Fin m) (Fin m) E) (p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : Prop :=
  IsInUnitaryGroup σ (splitHyperbolicForm H) p ∧ IsInSiegelParabolic p

/-- Fundamental Siegel parabolic intersection theorem: $\iota_{\mathrm{pol}}(g_1, g_2)$ lies in
`IsInSiegelParabolic` iff $g_1 = g_2$, and in `IsInHyperbolicSiegel` iff $g_1 = g_2 \in U(H)$. -/
theorem doublingPolEmbed_mem_siegel_iff {m : ℕ} {E : Type*} [Field E] [CharZero E]
    (σ : E →+* E) (H g₁ g₂ : Matrix (Fin m) (Fin m) E) :
    (IsInSiegelParabolic (doublingPolEmbed g₁ g₂) ↔ g₁ = g₂) ∧
      (IsInHyperbolicSiegel σ H (doublingPolEmbed g₁ g₂) ↔
        g₁ = g₂ ∧ IsInUnitaryGroup σ H g₁) := by
  have hsieg : IsInSiegelParabolic (doublingPolEmbed g₁ g₂) ↔ g₁ = g₂ := by
    rw [IsInSiegelParabolic, doublingPolEmbed, Matrix.fromBlocks_smul, udeLowerLeft_fromBlocks]
    refine ⟨fun h => sub_eq_zero.mp ?_, fun h => by rw [h, sub_self, smul_zero]⟩
    simpa [smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : E) ≠ 0)] using congr_arg ((2 : E) • ·) h
  refine ⟨hsieg, ?_⟩
  rw [IsInHyperbolicSiegel, doublingPolEmbed_unitary_iff, isInOppUnitaryGroup_iff, hsieg]
  exact ⟨fun ⟨⟨hg₁, _⟩, heq⟩ => ⟨heq, hg₁⟩, fun ⟨heq, hg₁⟩ => ⟨⟨hg₁, heq ▸ hg₁⟩, heq⟩⟩

/-- Levi action of $g \in U(H)$: $g = H^{-1} (g^\dagger)^{-1} H$, and $\iota_{\mathrm{diag}}(g, g)$
acts as $g$ on both $V^\triangle$ and $V^\nabla$. -/
theorem doublingPolEmbed_diag_levi {m : ℕ} {E : Type*} [Field E] [CharZero E]
    {σ : E →+* E} {H g : Matrix (Fin m) (Fin m) E}
    (hH : IsUnit H.det) (hg : IsInUnitaryGroup σ H g) (v : Fin m → E) :
    doublingPolEmbed g g = Matrix.fromBlocks g 0 0 (H⁻¹ * (udeDagger σ g)⁻¹ * H) ∧
      (doublingBlockEmbed g g).mulVec (udeDiagVec v) = udeDiagVec (g.mulVec v) ∧
      (doublingBlockEmbed g g).mulVec (udeAntiDiagVec v) = udeAntiDiagVec (g.mulVec v) := by
  have hdagg_unit : IsUnit (udeDagger σ g).det := by
    have hnorm := (det_norm_of_isInUnitaryGroup hH hg).1
    rw [det_udeDagger]
    exact ⟨⟨σ g.det, g.det, hnorm, mul_comm (σ g.det) g.det ▸ hnorm⟩, rfl⟩
  have hg_levi : g = H⁻¹ * (udeDagger σ g)⁻¹ * H := by
    calc
      g = H⁻¹ * ((udeDagger σ g)⁻¹ * (udeDagger σ g * H * g)) := by
        rw [← Matrix.mul_assoc (udeDagger σ g)⁻¹, ← Matrix.mul_assoc (udeDagger σ g)⁻¹,
          Matrix.nonsing_inv_mul (udeDagger σ g) hdagg_unit, Matrix.one_mul,
          ← Matrix.mul_assoc, Matrix.nonsing_inv_mul H hH, Matrix.one_mul]
      _ = H⁻¹ * (udeDagger σ g)⁻¹ * H := by rw [hg, Matrix.mul_assoc]
  exact ⟨by rw [doublingPolEmbed_diag, doublingBlockEmbed, ← hg_levi],
    by simp [doublingBlockEmbed, udeDiagVec, Matrix.fromBlocks_mulVec],
    by simp [doublingBlockEmbed, udeAntiDiagVec, Matrix.fromBlocks_mulVec, Matrix.mulVec_neg]⟩

/-- The diagonal subgroup $\Delta(G) = \{(g, g) : g \in G\} \le G \times G$ of any group $G$. -/
def udeGroupDiag (G : Type*) [Group G] : Subgroup (G × G) where
  carrier := {p | p.1 = p.2}
  one_mem' := rfl
  mul_mem' ha hb := congr_arg₂ (· * ·) ha hb
  inv_mem' ha := congr_arg Inv.inv ha

/-- Abstract Garrett right-coset parameterization: whenever $\iota(x, y) \in P \iff x = y$,
two pairs define the same right $P$-coset iff $g_2^{-1} g_1 = h_2^{-1} h_1$, and
$\iota^{-1}(P) = \Delta(G)$. -/
theorem garrett_coset_eq_iff {G W : Type*} [Group G] [Group W] (ι : G × G →* W) (P : Subgroup W)
    (hInt : ∀ x y : G, ι (x, y) ∈ P ↔ x = y) (g₁ g₂ h₁ h₂ : G) :
    (ι (h₁, h₂) * (ι (g₁, g₂))⁻¹ ∈ P ↔ g₂⁻¹ * g₁ = h₂⁻¹ * h₁) ∧ P.comap ι = udeGroupDiag G := by
  have hprod : ι (h₁, h₂) * (ι (g₁, g₂))⁻¹ = ι (h₁ * g₁⁻¹, h₂ * g₂⁻¹) := by
    rw [← map_inv, ← map_mul]
    rfl
  rw [hprod, hInt]
  exact ⟨⟨fun heq => by simpa [mul_assoc] using congr_arg (fun x => h₂⁻¹ * x * g₁) heq.symm,
    fun heq => by simpa [mul_assoc] using congr_arg (fun x => h₂ * x * g₁⁻¹) heq.symm⟩,
    Subgroup.ext fun ⟨x, y⟩ => hInt x y⟩

end PolarizationAndSiegel

/-! ### 4. Double-Coset Rank Invariant, $(m + 1)$ Orbit Representatives, and Open Dense Cell -/

section CosetOrbits

/-- Block characterization of `IsInHyperbolicSiegel` on upper-triangular block matrices. -/
theorem isInHyperbolicSiegel_blocks_iff {m : ℕ} {E : Type*} [CommRing E]
    (σ : E →+* E) (H A B D : Matrix (Fin m) (Fin m) E) :
    IsInHyperbolicSiegel σ H (Matrix.fromBlocks A B 0 D) ↔
      udeDagger σ A * H * D = H ∧ udeDagger σ D * H * A = H ∧
        udeDagger σ D * H * B + udeDagger σ B * H * D = 0 := by
  have hprod : udeDagger σ (Matrix.fromBlocks A B 0 D) * splitHyperbolicForm H *
      Matrix.fromBlocks A B 0 D = Matrix.fromBlocks 0 (udeDagger σ A * H * D)
        (udeDagger σ D * H * A) (udeDagger σ D * H * B + udeDagger σ B * H * D) := by
    rw [udeDagger_fromBlocks, udeDagger_zero, splitHyperbolicForm]
    simp [Matrix.fromBlocks_multiply, add_comm]
  rw [IsInHyperbolicSiegel, IsInSiegelParabolic, udeLowerLeft_fromBlocks, IsInUnitaryGroup,
    hprod, splitHyperbolicForm]
  exact ⟨fun ⟨h, _⟩ => ⟨Matrix.ext fun i j => congr_fun (congr_fun h (Sum.inl i)) (Sum.inr j),
    Matrix.ext fun i j => congr_fun (congr_fun h (Sum.inr i)) (Sum.inl j),
    Matrix.ext fun i j => congr_fun (congr_fun h (Sum.inr i)) (Sum.inr j)⟩,
    fun ⟨hAD, hDA, hB⟩ => ⟨by rw [hAD, hDA, hB], rfl⟩⟩

/-- Every element $p \in P(V^\triangle)$ over nonsingular $H$ with involutive $\sigma$ has
invertible upper-left and lower-right blocks. -/
theorem isUnit_blocks_of_siegel {m : ℕ} {E : Type*} [CommRing E] {σ : E →+* E}
    (hσ : IsInvolutiveAuto σ) {H : Matrix (Fin m) (Fin m) E} (hH : IsUnit H.det)
    {p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E} (hp : IsInHyperbolicSiegel σ H p) :
    IsUnit (udeUpperLeft p).det ∧ IsUnit (udeLowerRight p).det ∧
      IsUnit (udeUpperLeft p) ∧ IsUnit (udeLowerRight p) := by
  have hp_eq : Matrix.fromBlocks (udeUpperLeft p) (udeUpperRight p) 0 (udeLowerRight p) = p := by
    have hblk := fromBlocks_udeBlocks p
    rwa [hp.2] at hblk
  obtain ⟨hAD, _, _⟩ := (isInHyperbolicSiegel_blocks_iff σ H _ _ _).mp (hp_eq.symm ▸ hp)
  have hdet : IsUnit ((udeDagger σ (udeUpperLeft p)).det * H.det * (udeLowerRight p).det) := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hAD]
    exact hH
  have hD : IsUnit (udeLowerRight p).det := (IsUnit.mul_iff.mp hdet).2
  have hAdag : IsUnit (udeDagger σ (udeUpperLeft p)).det :=
    (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hdet).1).1
  rw [det_udeDagger] at hAdag
  have hA : IsUnit (udeUpperLeft p).det := hσ (udeUpperLeft p).det ▸ RingHom.isUnit_map σ hAdag
  exact ⟨hA, hD, (Matrix.isUnit_iff_isUnit_det _).mpr hA, (Matrix.isUnit_iff_isUnit_det _).mpr hD⟩

/-- Siegel Bruhat rank invariant `doublingCosetRank k = (udeLowerLeft k).rank`. -/
def doublingCosetRank {m : ℕ} {E : Type*} [CommRing E]
    (k : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) : ℕ := (udeLowerLeft k).rank

/-- Upper bound `doublingCosetRank k ≤ m` and strict bound `< Fintype.card (Fin (m + 1))`. -/
theorem doublingCosetRank_le {m : ℕ} {E : Type*} [Field E]
    (k : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    doublingCosetRank k ≤ m ∧ doublingCosetRank k < Fintype.card (Fin (m + 1)) := by
  have hle : doublingCosetRank k ≤ m := Matrix.rank_le_width (udeLowerLeft k)
  refine ⟨hle, ?_⟩
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le hle

/-- Bilateral $P(V^\triangle)$-invariance of `doublingCosetRank`. -/
theorem doublingCosetRank_siegel_inv {m : ℕ} {E : Type*} [Field E] {σ : E →+* E}
    (hσ : IsInvolutiveAuto σ) {H : Matrix (Fin m) (Fin m) E} (hH : IsUnit H.det)
    {p q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E}
    (hp : IsInHyperbolicSiegel σ H p) (hq : IsInHyperbolicSiegel σ H q)
    (k : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    doublingCosetRank (p * k) = doublingCosetRank k ∧
      doublingCosetRank (k * q) = doublingCosetRank k := by
  refine ⟨?_, ?_⟩
  · have hll : udeLowerLeft (p * k) = udeLowerRight p * udeLowerLeft k := by
      conv_lhs => rw [← fromBlocks_udeBlocks p, ← fromBlocks_udeBlocks k]
      rw [hp.2, Matrix.fromBlocks_multiply, udeLowerLeft_fromBlocks, Matrix.zero_mul, zero_add]
    rw [doublingCosetRank, hll,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_blocks_of_siegel hσ hH hp).2.1,
      doublingCosetRank]
  · have hll : udeLowerLeft (k * q) = udeLowerLeft k * udeUpperLeft q := by
      conv_lhs => rw [← fromBlocks_udeBlocks k, ← fromBlocks_udeBlocks q]
      rw [hq.2, Matrix.fromBlocks_multiply, udeLowerLeft_fromBlocks, Matrix.mul_zero, add_zero]
    rw [doublingCosetRank, hll,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_blocks_of_siegel hσ hH hq).1,
      doublingCosetRank]

/-- Double-coset invariance of `doublingCosetRank` under left $P(V^\triangle)$ and
right $\iota_{\mathrm{pol}}(g, g)$ ($g \in U(H)$). -/
theorem doublingCosetRank_double_coset {m : ℕ} {E : Type*} [Field E] [CharZero E]
    {σ : E →+* E} (hσ : IsInvolutiveAuto σ) {H g : Matrix (Fin m) (Fin m) E}
    (hH : IsUnit H.det) {p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E}
    (hp : IsInHyperbolicSiegel σ H p) (hg : IsInUnitaryGroup σ H g)
    (k : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E) :
    doublingCosetRank (p * k * doublingPolEmbed g g) = doublingCosetRank k := by
  have hdiag : IsInHyperbolicSiegel σ H (doublingPolEmbed g g) :=
    (doublingPolEmbed_mem_siegel_iff σ H g g).2.mpr ⟨rfl, hg⟩
  rw [(doublingCosetRank_siegel_inv hσ hH hp hdiag (p * k)).2,
    (doublingCosetRank_siegel_inv hσ hH hp hdiag k).1]

/-- Rank-$r$ coordinate diagonal projector $D_r = \mathrm{diag}(1, \dots, 1, 0, \dots, 0)$. -/
def udeProjDiag (E : Type*) [CommRing E] (m r : ℕ) : Matrix (Fin m) (Fin m) E :=
  Matrix.diagonal fun i : Fin m => if (i : ℕ) < r then 1 else 0

private lemma proj_sq {E : Type*} [CommRing E] (m r : ℕ) :
    udeProjDiag E m r * udeProjDiag E m r = udeProjDiag E m r := by
  rw [udeProjDiag, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hi : (i : ℕ) < r
  · simp [hi]
  · simp [hi]

private lemma proj_compl_left {E : Type*} [CommRing E] (m r : ℕ) :
    (1 - udeProjDiag E m r) * udeProjDiag E m r = 0 := by
  rw [sub_mul, Matrix.one_mul, proj_sq, sub_self]

private lemma proj_compl_right {E : Type*} [CommRing E] (m r : ℕ) :
    udeProjDiag E m r * (1 - udeProjDiag E m r) = 0 := by
  rw [mul_sub, Matrix.mul_one, proj_sq, sub_self]

private lemma proj_compl_sq {E : Type*} [CommRing E] (m r : ℕ) :
    (1 - udeProjDiag E m r) * (1 - udeProjDiag E m r) = 1 - udeProjDiag E m r := by
  rw [sub_mul, Matrix.one_mul, proj_compl_right, sub_zero]

private lemma proj_diag_max {E : Type*} [CommRing E] (m : ℕ) : udeProjDiag E m m = 1 :=
  Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij
      simp [udeProjDiag]
    · simp [udeProjDiag, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma dagger_proj {E : Type*} [CommRing E] (σ : E →+* E) (m r : ℕ) :
    udeDagger σ (udeProjDiag E m r) = udeProjDiag E m r := Matrix.ext fun i j => by
  by_cases hij : i = j
  · subst hij
    by_cases hi : (i : ℕ) < r
    · simp [udeProjDiag, udeDagger_apply, hi]
    · simp [udeProjDiag, udeDagger_apply, hi]
  · have hji : j ≠ i := fun h => hij h.symm
    simp [udeProjDiag, udeDagger_apply, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ hji]

/-- Partial-Weyl orbit representative built from `udeProjDiag E m r` and its complement. -/
def doublingOrbitRep (E : Type*) [CommRing E] (m r : ℕ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E :=
  Matrix.fromBlocks (1 - udeProjDiag E m r) (udeProjDiag E m r)
    (udeProjDiag E m r) (1 - udeProjDiag E m r)

/-- At $r = 0$, `doublingOrbitRep E m 0` is $I_{2 m}$. -/
@[scoped simp] theorem doublingOrbitRep_zero (E : Type*) [CommRing E] (m : ℕ) :
    doublingOrbitRep E m 0 = 1 := by
  have hzero : udeProjDiag E m 0 = 0 := Matrix.ext fun _ _ => by simp [udeProjDiag]
  rw [doublingOrbitRep, hzero, sub_zero, Matrix.fromBlocks_one]

/-- Involutive property $w_r^2 = I_{2 m}$ of every orbit representative `doublingOrbitRep`. -/
@[scoped simp] theorem doublingOrbitRep_mul_self (E : Type*) [CommRing E] (m r : ℕ) :
    doublingOrbitRep E m r * doublingOrbitRep E m r = 1 := by
  rw [doublingOrbitRep, Matrix.fromBlocks_multiply, proj_compl_sq, proj_sq,
    proj_compl_left, proj_compl_right, add_zero, sub_add_cancel, add_sub_cancel,
    Matrix.fromBlocks_one]

/-- Endpoint evaluation $w_m = \mathrm{splitHyperbolicForm}\,1$ and unitary preservation of
`splitHyperbolicForm 1` by every `doublingOrbitRep E m r`. -/
theorem doublingOrbitRep_unitary {E : Type*} [CommRing E] (σ : E →+* E) (m r : ℕ) :
    doublingOrbitRep E m m = splitHyperbolicForm 1 ∧
      IsInUnitaryGroup σ (splitHyperbolicForm (1 : Matrix (Fin m) (Fin m) E))
        (doublingOrbitRep E m r) := by
  refine ⟨by rw [doublingOrbitRep, proj_diag_max, sub_self, splitHyperbolicForm], ?_⟩
  have hdagg : udeDagger σ (doublingOrbitRep E m r) = doublingOrbitRep E m r := by
    rw [doublingOrbitRep, udeDagger_fromBlocks, (udeDagger_linear σ 0 1 _).2.1,
      udeDagger_one, dagger_proj]
  rw [IsInUnitaryGroup, hdagg, doublingOrbitRep, splitHyperbolicForm,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  rw [proj_compl_left, proj_compl_right, proj_compl_sq, proj_sq,
    add_zero, sub_add_cancel, add_sub_cancel]

/-- Realization of `doublingOrbitRep E m r` as $\iota_{\mathrm{pol}}(I_m, I_m - 2 D_r)$ with
$I_m - 2 D_r \in U(I_m)$. -/
theorem doublingOrbitRep_eq_polEmbed {E : Type*} [Field E] [CharZero E] (m r : ℕ) :
    doublingOrbitRep E m r = doublingPolEmbed 1 (1 - (2 : E) • udeProjDiag E m r) ∧
      IsInUnitaryGroup (RingHom.id E) (1 : Matrix (Fin m) (Fin m) E)
        (1 - (2 : E) • udeProjDiag E m r) := by
  refine ⟨?_, ?_⟩
  · have hsum : (1 : Matrix (Fin m) (Fin m) E) + (1 - (2 : E) • udeProjDiag E m r) =
        (2 : E) • (1 - udeProjDiag E m r) := by
      rw [smul_sub, two_smul, two_smul]
      abel
    rw [doublingPolEmbed, doublingOrbitRep, Matrix.fromBlocks_smul, sub_sub_cancel, hsum]
    simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : E) ≠ 0), one_smul]
  · rw [IsInUnitaryGroup, (udeDagger_linear _ 0 1 _).2.1, udeDagger_one,
      (udeDagger_linear (RingHom.id E) (2 : E) (udeProjDiag E m r) 0).2.2, dagger_proj]
    simp only [RingHom.id_apply, Matrix.mul_one, sub_mul, mul_sub, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, proj_sq, smul_smul]
    have h4 : ((2 : E) * 2) • udeProjDiag E m r =
        (2 : E) • udeProjDiag E m r + (2 : E) • udeProjDiag E m r := by
      rw [← add_smul]
      norm_num
    rw [h4]
    abel

/-- Exact rank evaluation `doublingCosetRank (doublingOrbitRep E m r) = r` for all $r \le m$. -/
theorem doublingCosetRank_orbitRep {E : Type*} [Field E] {m r : ℕ} (hr : r ≤ m) :
    doublingCosetRank (doublingOrbitRep E m r) = r := by
  classical
  rw [doublingCosetRank, doublingOrbitRep, udeLowerLeft_fromBlocks, udeProjDiag,
    Matrix.rank_diagonal]
  let e : {i : Fin m // (if (i : ℕ) < r then (1 : E) else 0) ≠ 0} ≃ Fin r :=
    { toFun := fun x => ⟨x.1.1, by
        by_contra hge
        exact x.2 (by simp [hge])⟩
      invFun := fun j => ⟨⟨j.1, lt_of_lt_of_le j.2 hr⟩, by simp [j.2]⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Pairwise distinctness of the $(m + 1)$ double cosets under $P(V^\triangle) \times \Delta(U)$
and $P(V^\triangle) \times P(V^\triangle)$ for $0 \le r_1 \ne r_2 \le m$. -/
theorem doublingOrbitRep_double_ne {E : Type*} [Field E] [CharZero E] {σ : E →+* E}
    (hσ : IsInvolutiveAuto σ) {m r₁ r₂ : ℕ} (hr₁ : r₁ ≤ m) (hr₂ : r₂ ≤ m) (hne : r₁ ≠ r₂)
    {p q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E}
    (hp : IsInHyperbolicSiegel σ 1 p) (hq : IsInHyperbolicSiegel σ 1 q)
    {g : Matrix (Fin m) (Fin m) E} (hg : IsInUnitaryGroup σ 1 g) :
    p * doublingOrbitRep E m r₁ * doublingPolEmbed g g ≠ doublingOrbitRep E m r₂ ∧
      p * doublingOrbitRep E m r₁ * q ≠ doublingOrbitRep E m r₂ := by
  have h1 : IsUnit (1 : Matrix (Fin m) (Fin m) E).det := by simp
  refine ⟨fun heq => hne ?_, fun heq => hne ?_⟩
  · have hrank := congr_arg doublingCosetRank heq
    rwa [doublingCosetRank_double_coset hσ h1 hp hg, doublingCosetRank_orbitRep hr₁,
      doublingCosetRank_orbitRep hr₂] at hrank
  · have hrank := congr_arg doublingCosetRank heq
    rwa [(doublingCosetRank_siegel_inv hσ h1 hp hq _).2,
      (doublingCosetRank_siegel_inv hσ h1 hp hq _).1,
      doublingCosetRank_orbitRep hr₁, doublingCosetRank_orbitRep hr₂] at hrank

private lemma rank_zero_iff {m : ℕ} {E : Type*} [Field E] (M : Matrix (Fin m) (Fin m) E) :
    M.rank = 0 ↔ M = 0 := by
  refine ⟨fun hr => Matrix.ext fun i j => ?_, fun h => h ▸ Matrix.rank_zero⟩
  have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  have hmem : M.mulVecLin (fun k => if k = j then 1 else 0) ∈ LinearMap.range M.mulVecLin :=
    LinearMap.mem_range_self M.mulVecLin _
  rw [hbot, Submodule.mem_bot] at hmem
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using congr_fun hmem i

private lemma rank_max_iff {m : ℕ} {E : Type*} [Field E] (M : Matrix (Fin m) (Fin m) E) :
    M.rank = m ↔ IsUnit M.det := by
  refine ⟨fun hr => ?_, fun hdet => ?_⟩
  · have hsurj : Function.Surjective M.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by rw [hr, Fintype.card_fin])
    have hcol : ∀ j : Fin m, ∃ v : Fin m → E,
        M.mulVec v = fun i => (1 : Matrix (Fin m) (Fin m) E) i j := fun j => hsurj _
    let B : Matrix (Fin m) (Fin m) E := Matrix.of fun i j => Classical.choose (hcol j) i
    have hMB : M * B = 1 := Matrix.ext fun i j => by
      simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congr_fun (Classical.choose_spec (hcol j)) i
    exact Matrix.isUnit_det_of_right_inverse hMB
  · rw [Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).mpr hdet), Fintype.card_fin]

/-- Closed-orbit ($r = 0 \iff g_1 = g_2$) and open dense cell ($r = m \iff
\mathrm{IsUnit}\,\det(g_1 - g_2)$) characterizations on polarized pairs `doublingPolEmbed g₁ g₂`. -/
theorem doublingCosetRank_pol_cells {m : ℕ} {E : Type*} [Field E] [CharZero E]
    (g₁ g₂ : Matrix (Fin m) (Fin m) E) :
    (doublingCosetRank (doublingPolEmbed g₁ g₂) = 0 ↔ g₁ = g₂) ∧
      (doublingCosetRank (doublingPolEmbed g₁ g₂) = m ↔ IsUnit (g₁ - g₂).det) := by
  have hmem : (2 : E)⁻¹ ∈ nonZeroDivisors E :=
    mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (two_ne_zero : (2 : E) ≠ 0))
  exact ⟨by
    rw [doublingCosetRank, doublingPolEmbed, Matrix.fromBlocks_smul, udeLowerLeft_fromBlocks,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ hmem, rank_zero_iff, sub_eq_zero],
    by rw [doublingCosetRank, doublingPolEmbed, Matrix.fromBlocks_smul, udeLowerLeft_fromBlocks,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ hmem, rank_max_iff]⟩

/-- Upper-triangular Siegel unipotent matrix $n(S) = \mathrm{fromBlocks}\,1\,S\,0\,1$. -/
def udeSiegelUnipotent {m : ℕ} {E : Type*} [CommRing E]
    (S : Matrix (Fin m) (Fin m) E) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) E :=
  Matrix.fromBlocks 1 S 0 1

/-- Additive law $n(S_1 + S_2) = n(S_1) n(S_2)$ and $\sigma$-skew-Hermitian parabolic criterion. -/
theorem udeSiegelUnipotent_props {m : ℕ} {E : Type*} [CommRing E] (σ : E →+* E)
    (S₁ S₂ : Matrix (Fin m) (Fin m) E) :
    udeSiegelUnipotent (S₁ + S₂) = udeSiegelUnipotent S₁ * udeSiegelUnipotent S₂ ∧
      (IsInHyperbolicSiegel σ (1 : Matrix (Fin m) (Fin m) E) (udeSiegelUnipotent S₁) ↔
        IsUdeSkewHermitian σ S₁) := by
  refine ⟨by simp [udeSiegelUnipotent, Matrix.fromBlocks_multiply, add_comm], ?_⟩
  rw [udeSiegelUnipotent, isInHyperbolicSiegel_blocks_iff, IsUdeSkewHermitian]
  simp only [udeDagger_one, Matrix.one_mul, Matrix.mul_one, true_and]
  exact ⟨eq_neg_of_add_eq_zero_right, fun h => by rw [h, add_neg_cancel]⟩

/-- Conjugation criterion for $N(V^\triangle) \cap w_r N(V^\triangle) w_r^{-1}$ ($D_r S = 0$ and
$S D_r = 0$), and triviality ($S = 0$) on the open dense cell $r = m$. -/
theorem orbitRep_conj_unipotent_iff {m r : ℕ} {E : Type*} [CommRing E]
    (S : Matrix (Fin m) (Fin m) E) : ((∃ S' : Matrix (Fin m) (Fin m) E,
        doublingOrbitRep E m r * udeSiegelUnipotent S * doublingOrbitRep E m r =
          udeSiegelUnipotent S') ↔ udeProjDiag E m r * S = 0 ∧ S * udeProjDiag E m r = 0) ∧
      ((∃ S' : Matrix (Fin m) (Fin m) E,
          doublingOrbitRep E m m * udeSiegelUnipotent S * doublingOrbitRep E m m =
            udeSiegelUnipotent S') ↔ S = 0) := by
  have hiff : ∀ k : ℕ, (∃ S' : Matrix (Fin m) (Fin m) E,
      doublingOrbitRep E m k * udeSiegelUnipotent S * doublingOrbitRep E m k =
        udeSiegelUnipotent S') ↔
      udeProjDiag E m k * S = 0 ∧ S * udeProjDiag E m k = 0 := fun k => by
    refine ⟨fun ⟨S', hS'⟩ => ?_, fun ⟨hL, hR⟩ => ⟨S, ?_⟩⟩
    · have hR_eq : udeSiegelUnipotent S * doublingOrbitRep E m k =
          doublingOrbitRep E m k * udeSiegelUnipotent S' := by
        rw [← hS']
        simp only [← Matrix.mul_assoc, doublingOrbitRep_mul_self, Matrix.one_mul]
      have hL_eq : doublingOrbitRep E m k * udeSiegelUnipotent S =
          udeSiegelUnipotent S' * doublingOrbitRep E m k := by
        rw [← hS', Matrix.mul_assoc, doublingOrbitRep_mul_self, Matrix.mul_one]
      have hSD := congr_arg udeUpperLeft hR_eq
      simp only [udeSiegelUnipotent, doublingOrbitRep, Matrix.fromBlocks_multiply, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_zero, add_zero, udeUpperLeft,
        Matrix.toBlocks_fromBlocks₁₁] at hSD
      have hDS := congr_arg udeLowerRight hL_eq
      simp only [udeSiegelUnipotent, doublingOrbitRep, Matrix.fromBlocks_multiply, Matrix.mul_one,
        Matrix.one_mul, Matrix.zero_mul, zero_add, udeLowerRight,
        Matrix.toBlocks_fromBlocks₂₂] at hDS
      exact ⟨add_right_cancel (hDS.trans (zero_add _).symm),
        add_left_cancel (hSD.trans (add_zero _).symm)⟩
    · have hcomm : doublingOrbitRep E m k * udeSiegelUnipotent S =
          udeSiegelUnipotent S * doublingOrbitRep E m k := by
        simp only [doublingOrbitRep, udeSiegelUnipotent, Matrix.fromBlocks_multiply,
          Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
          sub_mul, mul_sub, hL, hR, sub_zero]
        congr 1
        exact add_comm _ _
      rw [hcomm, Matrix.mul_assoc, doublingOrbitRep_mul_self, Matrix.mul_one]
  exact ⟨hiff r, by rw [hiff m, proj_diag_max, Matrix.one_mul, Matrix.mul_one, and_self]⟩

end CosetOrbits

/-! ### 5. Lie-Algebraic $F$-Dimension Isomorphisms and Quadratic Number-Field Tori -/

section DimensionAndTorus
private lemma dagger_quad_smul {F : Type*} [CommRing F] {d : F} {n k : Type*}
    (c : F) (X : Matrix n k (QuadraticAlgebra F d 0)) :
    udeDagger (starRingEnd (QuadraticAlgebra F d 0)) (c • X) =
      c • udeDagger (starRingEnd (QuadraticAlgebra F d 0)) X :=
  Matrix.ext fun i j =>
    (QuadraticAlgebra.starAlgEquiv (R := F) (a := d) (b := 0)).toLinearEquiv.map_smul c (X j i)

/-- Flattening $F$-linear isomorphism $M_k(F) \simeq_F F^{k^2}$. -/
def udeMatVecEquiv (F : Type*) [CommRing F] (k : ℕ) :
    Matrix (Fin k) (Fin k) F ≃ₗ[F] (Fin (k ^ 2) → F) where
  toEquiv := (Matrix.of.symm.trans (Equiv.curry (Fin k) (Fin k) F).symm).trans
    (Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (sq k).symm)) (Equiv.refl F))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Direct-sum concatenation $F$-linear isomorphism $(F^a \times F^b) \simeq_F F^c$. -/
def udeFinAddEquiv (F : Type*) [CommRing F] {a b c : ℕ} (h : a + b = c) :
    ((Fin a → F) × (Fin b → F)) ≃ₗ[F] (Fin c → F) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) F F).symm.trans
    { toEquiv := Equiv.arrowCongr (finSumFinEquiv.trans (finCongr h)) (Equiv.refl F)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The $F$-submodule of $\sigma$-skew-Hermitian $k \times k$ matrices over
`QuadraticAlgebra F d 0`. -/
def udeSkewHermSubmodule (F : Type*) [CommRing F] (d : F) (k : ℕ) :
    Submodule F (Matrix (Fin k) (Fin k) (QuadraticAlgebra F d 0)) where
  carrier := {S | IsUdeSkewHermitian (starRingEnd (QuadraticAlgebra F d 0)) S}
  zero_mem' := (udeHermitian_basic (fun z => star_star z) 0).2.1
  add_mem' {S T} hS hT := by
    change udeDagger _ (S + T) = -(S + T)
    rw [(udeDagger_linear _ 0 S T).1, hS, hT, neg_add]
  smul_mem' c {S} hS := by
    change udeDagger _ (c • S) = -(c • S)
    rw [dagger_quad_smul, hS, smul_neg]

/-- Cartan $F$-linear isomorphism $\mathrm{SkewHerm}_k(E, \sigma) \simeq_F F^{k^2}$ via
$S \mapsto \mathrm{Re}(S) + \mathrm{Im}(S)$ for $E = \mathrm{QuadraticAlgebra}\,F\,d\,0$. -/
def udeSkewHermEquiv (F : Type*) [Field F] [CharZero F] (d : F) (k : ℕ) :
    udeSkewHermSubmodule F d k ≃ₗ[F] (Fin (k ^ 2) → F) :=
  ({ toFun := fun S => Matrix.of fun i j => (S.1 i j).re + (S.1 i j).im
     map_add' := fun _ _ => Matrix.ext fun _ _ => add_add_add_comm _ _ _ _
     map_smul' := fun _ _ => Matrix.ext fun _ _ => by
        simp only [Matrix.of_apply, Submodule.coe_smul, Matrix.smul_apply, QuadraticAlgebra.re_smul,
          QuadraticAlgebra.im_smul, RingHom.id_apply, smul_eq_mul, mul_add]
     invFun := fun M =>
        ⟨Matrix.of fun i j => ⟨(2 : F)⁻¹ * (M i j - M j i), (2 : F)⁻¹ * (M i j + M j i)⟩,
          Matrix.ext fun i j => QuadraticAlgebra.ext
            (by
              simp only [udeDagger_apply, starRingEnd_apply, Matrix.of_apply, Matrix.neg_apply,
                QuadraticAlgebra.re_star, QuadraticAlgebra.re_neg, zero_mul, add_zero]
              ring)
            (by
              simp only [udeDagger_apply, starRingEnd_apply, Matrix.of_apply, Matrix.neg_apply,
                QuadraticAlgebra.im_star, QuadraticAlgebra.im_neg]
              ring)⟩
     left_inv := fun S => Subtype.ext <| Matrix.ext fun i j => by
        have hskew := congr_fun (congr_fun S.2 i) j
        simp only [udeDagger_apply, starRingEnd_apply, Matrix.neg_apply] at hskew
        have hre : (S.1 j i).re = -(S.1 i j).re := by
          simpa using congr_arg QuadraticAlgebra.re hskew
        have him : (S.1 j i).im = (S.1 i j).im :=
          neg_inj.mp (by simpa using congr_arg QuadraticAlgebra.im hskew)
        refine QuadraticAlgebra.ext ?_ ?_
        · simp only [Matrix.of_apply, hre, him]
          calc
            (2 : F)⁻¹ * ((S.1 i j).re + (S.1 i j).im - (-(S.1 i j).re + (S.1 i j).im))
                = (2 : F)⁻¹ * (2 * (S.1 i j).re) := by ring
            _ = (S.1 i j).re := inv_mul_cancel_left₀ two_ne_zero _
        · simp only [Matrix.of_apply, hre, him]
          calc
            (2 : F)⁻¹ * ((S.1 i j).re + (S.1 i j).im + (-(S.1 i j).re + (S.1 i j).im))
                = (2 : F)⁻¹ * (2 * (S.1 i j).im) := by ring
            _ = (S.1 i j).im := inv_mul_cancel_left₀ two_ne_zero _
     right_inv := fun M => Matrix.ext fun i j => by
        simp only [Matrix.of_apply]
        calc
          (2 : F)⁻¹ * (M i j - M j i) + (2 : F)⁻¹ * (M i j + M j i)
              = (2 : F)⁻¹ * (2 * M i j) := by ring
          _ = M i j := inv_mul_cancel_left₀ two_ne_zero _ } :
    udeSkewHermSubmodule F d k ≃ₗ[F] Matrix (Fin k) (Fin k) F).trans (udeMatVecEquiv F k)

/-- Constructive $F$-linear isomorphism $M_m(E) \simeq_F F^{2 m^2}$ for
$E = \mathrm{QuadraticAlgebra}\,F\,d\,0$. -/
def udeQuadMatEquiv (F : Type*) [CommRing F] (d : F) (m : ℕ) :
    Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0) ≃ₗ[F] (Fin (2 * m ^ 2) → F) :=
  (({ toFun := fun A => (Matrix.of fun i j => (A i j).re, Matrix.of fun i j => (A i j).im)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => Matrix.of fun i j => ⟨p.1 i j, p.2 i j⟩
      left_inv := fun _ => Matrix.ext fun _ _ => QuadraticAlgebra.ext rfl rfl
      right_inv := fun _ => Prod.ext (Matrix.ext fun _ _ => rfl) (Matrix.ext fun _ _ => rfl) } :
    Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0) ≃ₗ[F]
      (Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F)).trans
    (LinearEquiv.prodCongr (udeMatVecEquiv F m) (udeMatVecEquiv F m))).trans
    (udeFinAddEquiv F (two_mul (m ^ 2)).symm)

/-- The Lie algebra $F$-submodule $\mathfrak{u}(W)$ defined by $X^\dagger J + J X = 0$. -/
def udeLieAlgebraU (F : Type*) [CommRing F] (d : F) (m : ℕ) :
    Submodule F (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (QuadraticAlgebra F d 0)) where
  carrier := {X |
    udeDagger (starRingEnd (QuadraticAlgebra F d 0)) X *
        splitHyperbolicForm (1 : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)) +
      splitHyperbolicForm (1 : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)) * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change udeDagger _ (X + Y) * _ + _ * (X + Y) = 0
    change udeDagger _ X * _ + _ * X = 0 at hX
    change udeDagger _ Y * _ + _ * Y = 0 at hY
    rw [(udeDagger_linear _ 0 X Y).1, add_mul, mul_add, add_add_add_comm, hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change udeDagger _ (c • X) * _ + _ * (c • X) = 0
    change udeDagger _ X * _ + _ * X = 0 at hX
    rw [dagger_quad_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

/-- Block characterization of membership in `udeLieAlgebraU`. -/
theorem mem_udeLieAlgebraU_iff {F : Type*} [CommRing F] {d : F} {m : ℕ}
    (X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (QuadraticAlgebra F d 0)) :
    X ∈ udeLieAlgebraU F d m ↔ udeLowerRight X = -udeDagger (starRingEnd _) (udeUpperLeft X) ∧
        IsUdeSkewHermitian (starRingEnd _) (udeUpperRight X) ∧
        IsUdeSkewHermitian (starRingEnd _) (udeLowerLeft X) := by
  have hinv : IsInvolutiveAuto (starRingEnd (QuadraticAlgebra F d 0)) := fun z => star_star z
  have hsum : udeDagger (starRingEnd _) X * splitHyperbolicForm 1 + splitHyperbolicForm 1 * X =
      Matrix.fromBlocks (udeDagger (starRingEnd _) (udeLowerLeft X) + udeLowerLeft X)
        (udeDagger (starRingEnd _) (udeUpperLeft X) + udeLowerRight X)
        (udeDagger (starRingEnd _) (udeLowerRight X) + udeUpperLeft X)
        (udeDagger (starRingEnd _) (udeUpperRight X) + udeUpperRight X) := by
    conv_lhs => rw [← fromBlocks_udeBlocks X]
    rw [udeDagger_fromBlocks, splitHyperbolicForm, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp
  change udeDagger (starRingEnd _) X * splitHyperbolicForm 1 + splitHyperbolicForm 1 * X = 0 ↔ _
  rw [hsum]
  refine ⟨fun h => ⟨eq_neg_of_add_eq_zero_right (congr_arg udeUpperRight h),
    eq_neg_of_add_eq_zero_left (congr_arg udeLowerRight h),
    eq_neg_of_add_eq_zero_left (congr_arg udeUpperLeft h)⟩, fun ⟨hD, hB, hC⟩ => ?_⟩
  have hA0 : udeDagger (starRingEnd _) (udeLowerRight X) + udeUpperLeft X = 0 := by
    rw [hD, udeDagger_neg, udeDagger_udeDagger hinv, neg_add_cancel]
  rw [hC, hA0, hD, hB, neg_add_cancel, add_neg_cancel, neg_add_cancel, Matrix.fromBlocks_zero]

/-- The Siegel parabolic Lie $F$-subalgebra $\mathfrak{p}(V^\triangle) \le \mathfrak{u}(W)$. -/
def udeLieSiegel (F : Type*) [CommRing F] (d : F) (m : ℕ) :
    Submodule F (Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (QuadraticAlgebra F d 0)) where
  carrier := {X | X ∈ udeLieAlgebraU F d m ∧ IsInSiegelParabolic X}
  zero_mem' := ⟨(udeLieAlgebraU F d m).zero_mem, rfl⟩
  add_mem' {X Y} ha hb := ⟨(udeLieAlgebraU F d m).add_mem ha.1 hb.1, by
    change udeLowerLeft X + udeLowerLeft Y = 0
    rw [ha.2, hb.2, add_zero]⟩
  smul_mem' c {X} hX := ⟨(udeLieAlgebraU F d m).smul_mem c hX.1, by
    change c • udeLowerLeft X = 0
    rw [hX.2, smul_zero]⟩

/-- Constructive $F$-linear isomorphism $\mathfrak{u}(W) \simeq_F F^{4 m^2}$. -/
def udeLieAlgebraUEquiv (F : Type*) [Field F] [CharZero F] (d : F) (m : ℕ) :
    udeLieAlgebraU F d m ≃ₗ[F] (Fin (4 * m ^ 2) → F) :=
  ((({ toFun := fun X =>
          (udeUpperLeft X.1, (⟨udeUpperRight X.1, ((mem_udeLieAlgebraU_iff X.1).mp X.2).2.1⟩,
            ⟨udeLowerLeft X.1, ((mem_udeLieAlgebraU_iff X.1).mp X.2).2.2⟩))
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       invFun := fun t =>
          ⟨Matrix.fromBlocks t.1 t.2.1.1 t.2.2.1 (-udeDagger (starRingEnd _) t.1),
            (mem_udeLieAlgebraU_iff _).mpr ⟨rfl, t.2.1.2, t.2.2.2⟩⟩
       left_inv := fun X => Subtype.ext <| by
          obtain ⟨hD, _, _⟩ := (mem_udeLieAlgebraU_iff X.1).mp X.2
          simp only [← hD, fromBlocks_udeBlocks]
       right_inv := fun _ => rfl } :
      udeLieAlgebraU F d m ≃ₗ[F] (Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0) ×
        (udeSkewHermSubmodule F d m × udeSkewHermSubmodule F d m))).trans
      (LinearEquiv.prodCongr (udeQuadMatEquiv F d m)
        (LinearEquiv.prodCongr (udeSkewHermEquiv F d m) (udeSkewHermEquiv F d m)))).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl F _) (udeFinAddEquiv F (two_mul (m ^ 2)).symm))).trans
    (udeFinAddEquiv F (by ring))

/-- Constructive $F$-linear isomorphism $\mathfrak{p}(V^\triangle) \simeq_F F^{3 m^2}$. -/
def udeLieSiegelEquiv (F : Type*) [Field F] [CharZero F] (d : F) (m : ℕ) :
    udeLieSiegel F d m ≃ₗ[F] (Fin (3 * m ^ 2) → F) :=
  (({ toFun := fun X =>
        (udeUpperLeft X.1, ⟨udeUpperRight X.1, ((mem_udeLieAlgebraU_iff X.1).mp X.2.1).2.1⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun t =>
        ⟨Matrix.fromBlocks t.1 t.2.1 0 (-udeDagger (starRingEnd _) t.1),
          ⟨(mem_udeLieAlgebraU_iff _).mpr
              ⟨rfl, t.2.2, (udeHermitian_basic (fun z => star_star z) 0).2.1⟩, rfl⟩⟩
      left_inv := fun X => Subtype.ext <| by
        obtain ⟨hD, _, _⟩ := (mem_udeLieAlgebraU_iff X.1).mp X.2.1
        have hC : udeLowerLeft X.1 = 0 := X.2.2
        simp only [← hD, ← hC, fromBlocks_udeBlocks]
      right_inv := fun _ => rfl } :
    udeLieSiegel F d m ≃ₗ[F]
      (Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0) × udeSkewHermSubmodule F d m)).trans
    (LinearEquiv.prodCongr (udeQuadMatEquiv F d m) (udeSkewHermEquiv F d m))).trans
    (udeFinAddEquiv F (by ring))

/-- Tangent space $F$-linear isomorphism
$\mathfrak{u}(W) / \mathfrak{p}(V^\triangle) \simeq_F F^{m^2}$ of the isotropic Grassmannian. -/
def udeGrassmannTangentEquiv (F : Type*) [Field F] [CharZero F] (d : F) (m : ℕ) :
    (udeLieAlgebraU F d m ⧸
      (udeLieSiegel F d m).comap (udeLieAlgebraU F d m).subtype) ≃ₗ[F] (Fin (m ^ 2) → F) := by
  let proj : udeLieAlgebraU F d m →ₗ[F] udeSkewHermSubmodule F d m :=
    { toFun := fun X => ⟨udeLowerLeft X.1, ((mem_udeLieAlgebraU_iff X.1).mp X.2).2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj := fun C =>
    ⟨⟨Matrix.fromBlocks 0 0 C.1 0, (mem_udeLieAlgebraU_iff _).mpr
        ⟨by
          change (0 : Matrix _ _ _) = -udeDagger (starRingEnd _) 0
          rw [udeDagger_zero, neg_zero],
        (udeHermitian_basic (fun z => star_star z) 0).2.1, C.2⟩⟩, Subtype.ext rfl⟩
  have hker :
      (udeLieSiegel F d m).comap (udeLieAlgebraU F d m).subtype = LinearMap.ker proj := by
    ext X
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, Subtype.ext_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change IsInSiegelParabolic X.1
      exact (@And.right (X.1 ∈ udeLieAlgebraU F d m) (IsInSiegelParabolic X.1) h)
    · change X.1 ∈ udeLieAlgebraU F d m ∧ IsInSiegelParabolic X.1
      exact ⟨X.2, h⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    ((proj.quotKerEquivOfSurjective hsurj).trans (udeSkewHermEquiv F d m))

/-- The $F$-submodule of unipotent stabilizer matrices at orbit rank $r$. -/
def udeUnipStabSubmodule (F : Type*) [CommRing F] (d : F) (m r : ℕ) :
    Submodule F (Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)) where
  carrier := {S | IsUdeSkewHermitian (starRingEnd (QuadraticAlgebra F d 0)) S ∧
    udeProjDiag (QuadraticAlgebra F d 0) m r * S = 0 ∧
    S * udeProjDiag (QuadraticAlgebra F d 0) m r = 0}
  zero_mem' := ⟨(udeHermitian_basic (fun z => star_star z) 0).2.1,
    Matrix.mul_zero _, Matrix.zero_mul _⟩
  add_mem' {S T} hS hT := ⟨(udeSkewHermSubmodule F d m).add_mem hS.1 hT.1,
    by rw [mul_add, hS.2.1, hT.2.1, add_zero], by rw [add_mul, hS.2.2, hT.2.2, add_zero]⟩
  smul_mem' c {S} hS := ⟨(udeSkewHermSubmodule F d m).smul_mem c hS.1,
    by rw [Matrix.mul_smul, hS.2.1, smul_zero], by rw [Matrix.smul_mul, hS.2.2, smul_zero]⟩

private lemma unip_vanish_iff {F : Type*} [CommRing F] {d : F} {m r : ℕ}
    (S : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)) :
    (udeProjDiag (QuadraticAlgebra F d 0) m r * S = 0 ∧
        S * udeProjDiag (QuadraticAlgebra F d 0) m r = 0) ↔
      (∀ i j : Fin m, (i : ℕ) < r → S i j = 0) ∧ (∀ i j : Fin m, (j : ℕ) < r → S i j = 0) := by
  refine ⟨fun ⟨hL, hR⟩ => ⟨fun i j hi => ?_, fun i j hj => ?_⟩,
    fun ⟨hL, hR⟩ => ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩⟩
  · simpa [udeProjDiag, Matrix.diagonal_mul, hi] using congr_fun (congr_fun hL i) j
  · simpa [udeProjDiag, Matrix.mul_diagonal, hj] using congr_fun (congr_fun hR i) j
  · by_cases hi : (i : ℕ) < r
    · simp [udeProjDiag, Matrix.diagonal_mul, hi, hL i j hi]
    · simp [udeProjDiag, Matrix.diagonal_mul, hi]
  · by_cases hj : (j : ℕ) < r
    · simp [udeProjDiag, Matrix.mul_diagonal, hj, hR i j hj]
    · simp [udeProjDiag, Matrix.mul_diagonal, hj]

/-- Constructive $F$-linear isomorphism
$\mathfrak{n}(V^\triangle) \cap \mathrm{Ad}(w_r)\,\mathfrak{n}(V^\triangle) \simeq_F F^{(m - r)^2}$
for every $r \le m$. -/
def udeUnipStabEquiv (F : Type*) [Field F] [CharZero F] (d : F) {m r : ℕ} (hr : r ≤ m) :
    udeUnipStabSubmodule F d m r ≃ₗ[F] (Fin ((m - r) ^ 2) → F) :=
  ({ toFun := fun S =>
        ⟨Matrix.of fun i j : Fin (m - r) => S.1 ⟨r + i.1, by omega⟩ ⟨r + j.1, by omega⟩,
          Matrix.ext fun i j => by
            simpa [udeDagger_apply] using
              congr_fun (congr_fun S.2.1 ⟨r + i.1, by omega⟩) ⟨r + j.1, by omega⟩⟩
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := fun T =>
        ⟨Matrix.of fun i j : Fin m =>
            if hi : r ≤ i.1 then
              if hj : r ≤ j.1 then T.1 ⟨i.1 - r, by omega⟩ ⟨j.1 - r, by omega⟩ else 0
            else 0, by
          refine ⟨Matrix.ext fun i j => ?_, (unip_vanish_iff _).mpr ⟨fun i j hi => by
            simp [not_le.mpr hi], fun i j hj => ?_⟩⟩
          · by_cases hi : r ≤ i.1
            · by_cases hj : r ≤ j.1
              · simpa [udeDagger_apply, hi, hj] using
                  congr_fun (congr_fun T.2 ⟨i.1 - r, by omega⟩) ⟨j.1 - r, by omega⟩
              · simp [udeDagger_apply, hi, hj]
            · simp [udeDagger_apply, hi]
          · by_cases hi : r ≤ i.1
            · simp [hi, not_le.mpr hj]
            · simp [hi]⟩
     left_inv := fun S => Subtype.ext <| Matrix.ext fun i j => by
        obtain ⟨hL, hR⟩ := (unip_vanish_iff S.1).mp ⟨S.2.2.1, S.2.2.2⟩
        by_cases hi : r ≤ i.1
        · by_cases hj : r ≤ j.1
          · simp only [Matrix.of_apply, hi, hj, ↓reduceDIte]
            have hi' : (⟨r + (i.1 - r), by omega⟩ : Fin m) = i := Fin.ext (Nat.add_sub_of_le hi)
            have hj' : (⟨r + (j.1 - r), by omega⟩ : Fin m) = j := Fin.ext (Nat.add_sub_of_le hj)
            rw [hi', hj']
          · simp only [Matrix.of_apply, hi, hj, ↓reduceDIte]
            exact (hR i j (not_le.mp hj)).symm
        · simp only [Matrix.of_apply, hi, ↓reduceDIte]
          exact (hL i j (not_le.mp hi)).symm
     right_inv := fun T => Subtype.ext <| Matrix.ext fun i j => by
        have hi : r ≤ r + i.1 := Nat.le_add_right r i.1
        have hj : r ≤ r + j.1 := Nat.le_add_right r j.1
        simp only [Matrix.of_apply, hi, hj, ↓reduceDIte]
        have hi' : (⟨r + i.1 - r, by omega⟩ : Fin (m - r)) = i :=
          Fin.ext (Nat.add_sub_cancel_left r i.1)
        have hj' : (⟨r + j.1 - r, by omega⟩ : Fin (m - r)) = j :=
          Fin.ext (Nat.add_sub_cancel_left r j.1)
        rw [hi', hj'] } :
    udeUnipStabSubmodule F d m r ≃ₗ[F] udeSkewHermSubmodule F d (m - r)).trans
    (udeSkewHermEquiv F d (m - r))

/-- Coordinate flattening and direct-sum equivalences are bijective, and `udeSkewHermSubmodule`
characterizes skew-Hermitian matrices over `QuadraticAlgebra F d 0`. -/
theorem udeCoordEquiv_bijective (F : Type*) [Field F] [CharZero F] (d : F) (m : ℕ)
    (S : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)) : (S ∈ udeSkewHermSubmodule F d m ↔
        IsUdeSkewHermitian (starRingEnd (QuadraticAlgebra F d 0)) S) ∧
      Function.Bijective (udeMatVecEquiv F m) ∧
      Function.Bijective (udeFinAddEquiv F (two_mul (m ^ 2)).symm) ∧
      Function.Bijective (udeQuadMatEquiv F d m) ∧ Function.Bijective (udeSkewHermEquiv F d m) :=
  ⟨Iff.rfl, (udeMatVecEquiv F m).bijective, (udeFinAddEquiv F _).bijective,
    (udeQuadMatEquiv F d m).bijective, (udeSkewHermEquiv F d m).bijective⟩

/-- Subalgebra inclusion $\mathfrak{p}(V^\triangle) \le \mathfrak{u}(W)$, bijectivity of the
Lie algebra and Grassmannian tangent equivalences, and $3 m^2 + m^2 = 4 m^2$. -/
theorem udeLieEquiv_dimensions (F : Type*) [Field F] [CharZero F] (d : F) (m : ℕ) :
    udeLieSiegel F d m ≤ udeLieAlgebraU F d m ∧ Function.Bijective (udeLieAlgebraUEquiv F d m) ∧
      Function.Bijective (udeLieSiegelEquiv F d m) ∧
      Function.Bijective (udeGrassmannTangentEquiv F d m) ∧ 3 * m ^ 2 + m ^ 2 = 4 * m ^ 2 :=
  ⟨fun _ hX => hX.1, (udeLieAlgebraUEquiv F d m).bijective,
    (udeLieSiegelEquiv F d m).bijective, (udeGrassmannTangentEquiv F d m).bijective, by ring⟩

/-- Strict positivity $(m - r)^2 \ge 1$ on every boundary orbit $r < m$, and unique vanishing
$(m - r)^2 = 0 \iff r = m$ on the open dense cell. -/
theorem udeUnipStab_pos_and_zero (F : Type*) [Field F] [CharZero F] (d : F)
    {m r : ℕ} (hlt : r < m) : 1 ≤ (m - r) ^ 2 ∧
      (∃ x : udeUnipStabSubmodule F d m r, udeUnipStabEquiv F d (le_of_lt hlt) x ≠ 0) ∧
      ((m - r) ^ 2 = 0 ↔ r = m) ∧ udeUnipStabSubmodule F d m m = ⊥ := by
  have hpos : 1 ≤ (m - r) ^ 2 := by
    have hsub : 1 ≤ m - r := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt)
    nlinarith
  let v : Fin ((m - r) ^ 2) → F := fun _ => 1
  have hv : v ≠ 0 := fun h0 => one_ne_zero (congr_fun h0 ⟨0, hpos⟩)
  refine ⟨hpos, ⟨(udeUnipStabEquiv F d (le_of_lt hlt)).symm v, by simpa using hv⟩, ?_, ?_⟩
  · rw [sq_eq_zero_iff, Nat.sub_eq_zero_iff_le]
    exact ⟨fun h => le_antisymm (le_of_lt hlt) h, fun h => h ▸ le_rfl⟩
  · rw [Submodule.eq_bot_iff]
    intro S hS
    have hL := hS.2.1
    rwa [proj_diag_max, Matrix.one_mul] at hL

/-- Cayley norm-one torus parameterization in `QuadraticAlgebra F d 0`. -/
def udeCayleyTorus {F : Type*} [Field F] (d t : F) : QuadraticAlgebra F d 0 :=
  ⟨(1 + d * t ^ 2) / (1 - d * t ^ 2), (2 * t) / (1 - d * t ^ 2)⟩

/-- Over `[NumberField F]` with non-square $d$, `QuadraticAlgebra F d 0` is a quadratic number
field and `udeCayleyTorus d t` ($t \ne 0$) is a non-identity norm-one scalar in $U(H)$. -/
theorem udeCayleyTorus_unitary {F : Type*} [Field F] [NumberField F]
    {d : F} [Fact (¬ IsSquare d)] {m : ℕ}
    (H : Matrix (Fin m) (Fin m) (QuadraticAlgebra F d 0)) {t : F} (ht : t ≠ 0) :
    NumberField (QuadraticAlgebra F d 0) ∧ (udeCayleyTorus d t).norm = 1 ∧
      udeCayleyTorus d t ≠ 1 ∧
      IsInUnitaryGroup (starRingEnd (QuadraticAlgebra F d 0)) H (udeCayleyTorus d t • 1) := by
  have hfin : Module.Finite F (QuadraticAlgebra F d 0) :=
    Module.Finite.of_basis (QuadraticAlgebra.basis d 0)
  have hnf : NumberField (QuadraticAlgebra F d 0) :=
    @NumberField.of_module_finite F (QuadraticAlgebra F d 0) _ _ _ _ hfin
  have hden : 1 - d * t ^ 2 ≠ 0 := fun h0 => by
    have hd_eq : d = t⁻¹ * t⁻¹ := by
      have hdt : d * t ^ 2 = 1 := (sub_eq_zero.mp h0).symm
      field_simp [ht]
      linear_combination hdt
    exact (Fact.out : ¬ IsSquare d) ⟨t⁻¹, hd_eq⟩
  have hnorm : (udeCayleyTorus d t).norm = 1 := by
    rw [QuadraticAlgebra.norm_def, udeCayleyTorus]
    simp only [zero_mul, add_zero]
    field_simp [hden]
    ring
  have hne1 : udeCayleyTorus d t ≠ 1 := fun heq => by
    have him := congr_arg QuadraticAlgebra.im heq
    simp only [udeCayleyTorus, QuadraticAlgebra.im_one, div_eq_zero_iff] at him
    exact him.elim (mul_ne_zero two_ne_zero ht) hden
  have hunit : IsInUnitaryGroup (starRingEnd (QuadraticAlgebra F d 0)) H
      (udeCayleyTorus d t • 1) := by
    rw [IsInUnitaryGroup,
      (udeDagger_linear (starRingEnd (QuadraticAlgebra F d 0)) (udeCayleyTorus d t) 1 0).2.2,
      udeDagger_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      starRingEnd_apply]
    have hmul : udeCayleyTorus d t * star (udeCayleyTorus d t) = 1 := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_one]
    rw [hmul, one_smul]
  exact ⟨hnf, hnorm, hne1, hunit⟩

end DimensionAndTorus

/-! ### 6. Non-Degenerate Ground Examples ($m = 2$ and $m = 3$) and Boundary Sharpness -/

section GroundExamples
private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := fun i => by
  fin_cases i
  · exact h0
  · exact h1

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i => by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma mat_ext_fin2 {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h : (M 0 0 = N 0 0 ∧ M 0 1 = N 0 1) ∧ (M 1 0 = N 1 0 ∧ M 1 1 = N 1 1)) : M = N :=
  Matrix.ext (forall_fin2 (forall_fin2 h.1.1 h.1.2) (forall_fin2 h.2.1 h.2.2))

private lemma mat_ext_fin3 {M N : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ((M 0 0, M 0 1, M 0 2), (M 1 0, M 1 1, M 1 2), (M 2 0, M 2 1, M 2 2)) =
         ((N 0 0, N 0 1, N 0 2), (N 1 0, N 1 1, N 1 2), (N 2 0, N 2 1, N 2 2))) : M = N := by
  injection h with h0 h12
  injection h12 with h1 h2
  injection h0 with h00 h012
  injection h012 with h01 h02
  injection h1 with h10 h112
  injection h112 with h11 h12'
  injection h2 with h20 h212
  injection h212 with h21 h22
  exact Matrix.ext (forall_fin3 (forall_fin3 h00 h01 h02)
    (forall_fin3 h10 h11 h12') (forall_fin3 h20 h21 h22))

/-- Non-diagonal anisotropic $2 \times 2$ Hermitian matrix $H_2$ ($\det H_2 = 3$). -/
def udeForm2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 2]]

/-- Non-diagonal unitary matrix $u_2 \in U(H_2)$ landing in the open dense cell ($r = 2$). -/
def udeUnitary2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![-1, 0]]

/-- Non-diagonal unitary reflection $b_2 \in U(H_2)$ landing in the rank-$1$ boundary cell. -/
def udeBoundary2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-1 : ℂ), -Complex.I], ![0, 1]]

/-- Ground verification at $m = 2$: `udeForm2` is nonsingular Hermitian ($\det = 3$), and both
$(I_2, -I_2)$ and `(1, udeUnitary2)` preserve `splitHyperbolicForm udeForm2` and attain $r = 2$. -/
theorem udeForm2_open_cell_properties :
    IsUdeHermitian (starRingEnd ℂ) udeForm2 ∧ udeForm2.det = 3 ∧
      IsInUnitaryGroup (starRingEnd ℂ) (splitHyperbolicForm udeForm2)
        (doublingPolEmbed 1 udeUnitary2) ∧
      doublingCosetRank (doublingPolEmbed (1 : Matrix (Fin 2) (Fin 2) ℂ) (-1)) = 2 ∧
      doublingCosetRank (doublingPolEmbed 1 udeUnitary2) = 2 := by
  have hHerm : IsUdeHermitian (starRingEnd ℂ) udeForm2 :=
    mat_ext_fin2 (by simp [udeForm2, udeDagger_apply, map_ofNat])
  have hdet : udeForm2.det = 3 := by norm_num [Matrix.det_fin_two, udeForm2, Complex.ext_iff]
  have hu2 : IsInUnitaryGroup (starRingEnd ℂ) udeForm2 udeUnitary2 :=
    mat_ext_fin2 (by simp [udeForm2, udeUnitary2, udeDagger_apply, Matrix.mul_apply,
      Fin.sum_univ_two])
  have hd1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (-1)).det = 4 := by
    rw [Matrix.det_fin_two]
    simp
    norm_num
  have hd2 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - udeUnitary2).det = 2 := by
    norm_num [Matrix.det_fin_two, udeUnitary2]
  exact ⟨hHerm, hdet,
    (doublingPolEmbed_unitary_iff (starRingEnd ℂ) udeForm2 1 udeUnitary2).mpr
      ⟨isInUnitaryGroup_one _ _, (isInOppUnitaryGroup_iff _ _ _).mpr hu2⟩,
    (doublingCosetRank_pol_cells _ _).2.mpr (hd1 ▸ IsUnit.mk0 4 (by norm_num)),
    (doublingCosetRank_pol_cells _ _).2.mpr (hd2 ▸ IsUnit.mk0 2 (by norm_num))⟩

/-- Ground opposite-unitary verification: `udeUnitary2` lies in $U(-H_2)$. -/
theorem udeUnitary2_mem_oppUnitary :
    IsInOppUnitaryGroup (starRingEnd ℂ) udeForm2 udeUnitary2 :=
  (isInOppUnitaryGroup_iff (starRingEnd ℂ) udeForm2 udeUnitary2).mpr
    (mat_ext_fin2 (by simp [udeForm2, udeUnitary2, udeDagger_apply, Matrix.mul_apply,
      Fin.sum_univ_two]))

/-- Ground Siegel parabolic verification: $\iota_{\mathrm{pol}}(u_2, u_2) \in P(V^\triangle)$. -/
theorem doublingPolEmbed_udeUnitary2_siegel :
    IsInSiegelParabolic (doublingPolEmbed udeUnitary2 udeUnitary2) :=
  (doublingPolEmbed_mem_siegel_iff (starRingEnd ℂ) udeForm2 udeUnitary2 udeUnitary2).1.mpr rfl

/-- Intermediate boundary sharpness at $m = 2$: `udeBoundary2` lies in $U(H_2)$ and gives
`doublingCosetRank = 1` ($0 < 1 < 2$). -/
theorem udeBoundary2_intermediate_rank : IsInUnitaryGroup (starRingEnd ℂ) udeForm2 udeBoundary2 ∧
      ¬ IsInSiegelParabolic (doublingPolEmbed 1 udeBoundary2) ∧
      doublingCosetRank (doublingPolEmbed 1 udeBoundary2) = 1 := by
  have hb2 : IsInUnitaryGroup (starRingEnd ℂ) udeForm2 udeBoundary2 := mat_ext_fin2 (by
    simp [udeForm2, udeBoundary2, udeDagger_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff]
    norm_num)
  have hne1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ udeBoundary2 := fun h => by
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num [udeBoundary2] at h00
  have hnot_sieg : ¬ IsInSiegelParabolic (doublingPolEmbed 1 udeBoundary2) := by
    rwa [(doublingPolEmbed_mem_siegel_iff (starRingEnd ℂ) udeForm2 _ _).1]
  have hne0 : doublingCosetRank (doublingPolEmbed 1 udeBoundary2) ≠ 0 := by
    rwa [ne_eq, (doublingCosetRank_pol_cells _ _).1]
  have hne2 : doublingCosetRank (doublingPolEmbed 1 udeBoundary2) ≠ 2 := by
    rw [ne_eq, (doublingCosetRank_pol_cells _ _).2]
    have hd : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - udeBoundary2).det = 0 := by
      simp [Matrix.det_fin_two, udeBoundary2]
    exact hd ▸ not_isUnit_zero
  have hle2 : doublingCosetRank (doublingPolEmbed 1 udeBoundary2) ≤ 2 :=
    (doublingCosetRank_le _).1
  exact ⟨hb2, hnot_sieg, by omega⟩

/-- Non-diagonal anisotropic $3 \times 3$ Hermitian matrix $H_3$ ($\det H_3 = 9$). -/
def udeForm3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(2 : ℂ), Complex.I, 0], ![-Complex.I, 2, 0], ![0, 0, 3]]

/-- Non-diagonal unitary matrix $u_3 \in U(H_3)$ landing in the open dense cell ($r = 3$). -/
def udeUnitary3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(0 : ℂ), 1, 0], ![-1, 0, 0], ![0, 0, -1]]

/-- Non-diagonal unitary matrix $b_3 \in U(H_3)$ landing in the rank-$2$ boundary cell. -/
def udeBoundary3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![(0 : ℂ), 1, 0], ![-1, 0, 0], ![0, 0, 1]]

/-- Ground verification at $m = 3$: `udeForm3` is nonsingular Hermitian ($\det = 9$), and both
$(I_3, -I_3)$ and `(1, udeUnitary3)` preserve `splitHyperbolicForm udeForm3` and attain $r = 3$. -/
theorem udeForm3_open_cell_properties :
    IsUdeHermitian (starRingEnd ℂ) udeForm3 ∧ udeForm3.det = 9 ∧
      IsInUnitaryGroup (starRingEnd ℂ) (splitHyperbolicForm udeForm3)
        (doublingPolEmbed 1 udeUnitary3) ∧
      doublingCosetRank (doublingPolEmbed (1 : Matrix (Fin 3) (Fin 3) ℂ) (-1)) = 3 ∧
      doublingCosetRank (doublingPolEmbed 1 udeUnitary3) = 3 := by
  have hHerm : IsUdeHermitian (starRingEnd ℂ) udeForm3 :=
    mat_ext_fin3 (by simp [udeForm3, udeDagger_apply, map_ofNat])
  have hdet : udeForm3.det = 9 := by norm_num [Matrix.det_fin_three, udeForm3, Complex.ext_iff]
  have hu3 : IsInUnitaryGroup (starRingEnd ℂ) udeForm3 udeUnitary3 :=
    mat_ext_fin3 (by simp [udeForm3, udeUnitary3, udeDagger_apply, Matrix.mul_apply,
      Fin.sum_univ_three])
  have hd1 : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - (-1)).det = 8 := by
    rw [Matrix.det_fin_three]
    simp
    norm_num
  have hd2 : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - udeUnitary3).det = 4 := by
    norm_num [Matrix.det_fin_three, udeUnitary3]
  exact ⟨hHerm, hdet,
    (doublingPolEmbed_unitary_iff (starRingEnd ℂ) udeForm3 1 udeUnitary3).mpr
      ⟨isInUnitaryGroup_one _ _, (isInOppUnitaryGroup_iff _ _ _).mpr hu3⟩,
    (doublingCosetRank_pol_cells _ _).2.mpr (hd1 ▸ IsUnit.mk0 8 (by norm_num)),
    (doublingCosetRank_pol_cells _ _).2.mpr (hd2 ▸ IsUnit.mk0 4 (by norm_num))⟩

/-- Intermediate boundary sharpness at $m = 3$: `udeBoundary3` lies in $U(H_3)$ and gives
`doublingCosetRank = 2` ($0 < 2 < 3$). -/
theorem udeBoundary3_intermediate_rank : IsInUnitaryGroup (starRingEnd ℂ) udeForm3 udeBoundary3 ∧
      ¬ IsInSiegelParabolic (doublingPolEmbed 1 udeBoundary3) ∧
      doublingCosetRank (doublingPolEmbed 1 udeBoundary3) = 2 := by
  have hb3 : IsInUnitaryGroup (starRingEnd ℂ) udeForm3 udeBoundary3 :=
    mat_ext_fin3 (by simp [udeForm3, udeBoundary3, udeDagger_apply, Matrix.mul_apply,
      Fin.sum_univ_three])
  have hnot_sieg : ¬ IsInSiegelParabolic (doublingPolEmbed 1 udeBoundary3) := by
    rw [(doublingPolEmbed_mem_siegel_iff (starRingEnd ℂ) udeForm3 _ _).1]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [udeBoundary3] at h00
  have hne3 : doublingCosetRank (doublingPolEmbed 1 udeBoundary3) ≠ 3 := by
    rw [ne_eq, (doublingCosetRank_pol_cells _ _).2]
    have hd : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - udeBoundary3).det = 0 := by
      simp [Matrix.det_fin_three, udeBoundary3]
    exact hd ▸ not_isUnit_zero
  have hle3 : doublingCosetRank (doublingPolEmbed 1 udeBoundary3) ≤ 3 :=
    (doublingCosetRank_le _).1
  have hge2 : 2 ≤ doublingCosetRank (doublingPolEmbed 1 udeBoundary3) := by
    have hmem : (2 : ℂ)⁻¹ ∈ nonZeroDivisors ℂ :=
      mem_nonZeroDivisors_of_ne_zero (inv_ne_zero two_ne_zero)
    rw [doublingCosetRank, doublingPolEmbed, Matrix.fromBlocks_smul, udeLowerLeft_fromBlocks,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ hmem]
    let sub2 : Matrix (Fin 2) (Fin 2) ℂ :=
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) - udeBoundary3).submatrix Fin.castSucc Fin.castSucc
    have hsub_det : sub2.det ≠ 0 := by simp [Matrix.det_fin_two, sub2, udeBoundary3]
    have hsub_rk : sub2.rank = 2 := by rw [Matrix.rank_of_det_ne_zero hsub_det, Fintype.card_fin]
    rw [← hsub_rk]
    exact Matrix.rank_submatrix_le _ Fin.castSucc Fin.castSucc
  exact ⟨hb3, hnot_sieg, by omega⟩

end GroundExamples

end NumberTheory.Automorphic.UnitaryDoublingEmbed
end
