module

public import PaperLib.RepresentationTheory.PadicGroups.SiegelWhittakerDimension
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Local Whittaker--Fourier Vanishing and Hermitian Representation Support
Graduate-textbook formalization in arbitrary dimension $m$ and split rank $r$ of the
Kudla--Rallis--Sweet--Ichino local Whittaker--Fourier orbital formula and representation-support
vanishing equivalence at the critical Siegel--Weil exponent $s_0 = (m - r) / 2$, following
S. S. Kudla and S. Rallis (1994), W. J. Sweet Jr. (1995), and A. Ichino (2004). Covers Hermitian
Gram matrices, Witt projections, rank/determinant obstructions, Hermitian Pontryagin character
orthogonality, Rallis--Weil intertwining operators, the exact local orbital sum over moment fibers,
anisotropic hyperbolic dichotomy, non-diagonal ground producers, sharpness counterexamples, and
cross-module Kudla--Sweet--Rallis synthesis. All proofs use standard Lean axioms only.
-/
@[expose] public section
namespace RepresentationTheory.PadicGroups.ThetaSupportVanishing
open RepresentationTheory.PadicGroups.SiegelWhittakerDimension
open scoped Matrix BigOperators
/-! ### Section 1: Hermitian Gram Matrices, Moment Fibers, Isometries, and Witt Projections -/
section HermitianGram
variable {m r k : ℕ} {E : Type*} [CommRing E] [StarRing E]
/-- The $r \times r$ Hermitian Gram matrix $X^\mathsf{H} H X$ of $X \in M_{m \times r}(E)$. -/
def gramMatrix (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) : Matrix (Fin r)
    (Fin r) E := Xᴴ * H * X
/-- Evaluation of `gramMatrix` on the zero $r$-tuple frame yields $0$. -/
@[scoped simp] theorem gramMatrix_zero_right (H : Matrix (Fin m) (Fin m) E) : gramMatrix H
    (0 : Matrix (Fin m) (Fin r) E) = 0 := by simp [gramMatrix]
/-- Evaluation of `gramMatrix` on the identity form $I_m$ yields $X^\mathsf{H} X$. -/
@[scoped simp] theorem gramMatrix_one_left (X : Matrix (Fin m) (Fin r) E) : gramMatrix
    (1 : Matrix (Fin m) (Fin m) E) X = Xᴴ * X := by simp [gramMatrix]
/-- Evaluation of `gramMatrix` on the identity frame $I_m$ recovers $H$. -/
@[scoped simp] theorem gramMatrix_one_right (H : Matrix (Fin m) (Fin m) E) : gramMatrix H
    (1 : Matrix (Fin m) (Fin m) E) = H := by simp [gramMatrix]
/-- Entrywise expansion of the Hermitian Gram matrix $X^\mathsf{H} H X$. -/
theorem gramMatrix_apply (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E)
    (a b : Fin r) : gramMatrix H X a b = ∑ i : Fin m, ∑ j : Fin m, star (X i a) * H i j * X j b
    := by
  simp only [gramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm
/-- Conjugate transpose of the Gram matrix swaps $H$ with $H^\mathsf{H}$. -/
theorem gramMatrix_conjTranspose (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) :
    (gramMatrix H X)ᴴ = gramMatrix Hᴴ X := by
  simp [gramMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- Whenever $H^\mathsf{H} = H$, every Gram matrix $X^\mathsf{H} H X$ is Hermitian. -/
theorem isHermitian_gramMatrix {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian)
    (X : Matrix (Fin m) (Fin r) E) : (gramMatrix H X).IsHermitian := by
  rw [Matrix.IsHermitian, gramMatrix_conjTranspose, hH.eq]
/-- Right congruence covariance of `gramMatrix` under $X \mapsto X A$. -/
theorem gramMatrix_mul_right (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E)
    (A : Matrix (Fin r) (Fin k) E) : gramMatrix H (X * A) = Aᴴ * gramMatrix H X * A := by
  simp only [gramMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]
private theorem conj_nonsing_inv_cancel {H g : Matrix (Fin m) (Fin m) E} (hdet : IsUnit g.det) :
    (g⁻¹)ᴴ * (gᴴ * H * g) * g⁻¹ = H := by
  calc (g⁻¹)ᴴ * (gᴴ * H * g) * g⁻¹
      = (g * g⁻¹)ᴴ * H * (g * g⁻¹) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = H := by simp [Matrix.mul_nonsing_inv g hdet]
/-- Predicate that $g \in M_m(E)$ preserves $H$, i.e., $g^\mathsf{H} H g = H$. -/
def IsHermitianIsometry (H g : Matrix (Fin m) (Fin m) E) : Prop := gramMatrix H g = H
/-- The identity matrix $I_m$ is a Hermitian isometry of every form $H$. -/
@[scoped simp] theorem isHermitianIsometry_one (H : Matrix (Fin m) (Fin m) E) :
    IsHermitianIsometry H 1 := by simp [IsHermitianIsometry]
/-- Composition of Hermitian isometries preserves $H$. -/
theorem isHermitianIsometry_mul {H g₁ g₂ : Matrix (Fin m) (Fin m) E}
    (hg₁ : IsHermitianIsometry H g₁) (hg₂ : IsHermitianIsometry H g₂) : IsHermitianIsometry H
    (g₁ * g₂) := by
  rw [IsHermitianIsometry, gramMatrix_mul_right, hg₁, ← gramMatrix, hg₂]
/-- Left $U(H)$-invariance $\mathrm{gramMatrix}(H, g X) = \mathrm{gramMatrix}(H, X)$. -/
theorem gramMatrix_mul_left_of_isometry {H g : Matrix (Fin m) (Fin m) E}
    (hg : IsHermitianIsometry H g) (X : Matrix (Fin m) (Fin r) E) : gramMatrix H (g * X) =
    gramMatrix H X := by
  rw [gramMatrix_mul_right, hg, gramMatrix]
/-- Inverse of a nonsingular Hermitian isometry is again a Hermitian isometry. -/
theorem isHermitianIsometry_nonsing_inv {H g : Matrix (Fin m) (Fin m) E}
    (hg : IsHermitianIsometry H g) (hdet : IsUnit g.det) : IsHermitianIsometry H g⁻¹ := by
  have h1 : (g⁻¹)ᴴ * (gᴴ * H * g) * g⁻¹ = H := conj_nonsing_inv_cancel hdet
  have hg' : gᴴ * H * g = H := hg
  rwa [hg', ← gramMatrix] at h1
/-- The moment fiber $\Omega_\beta = \{X \in M_{m \times r}(E) \mid X^\mathsf{H} H X = \beta\}$. -/
def momentFiber (H : Matrix (Fin m) (Fin m) E) (β : Matrix (Fin r) (Fin r) E) : Set
    (Matrix (Fin m) (Fin r) E) := {X | gramMatrix H X = β}
/-- Membership characterization for the Hermitian moment fiber `momentFiber H β`. -/
@[scoped simp] theorem mem_momentFiber_iff {H : Matrix (Fin m) (Fin m) E}
    {β : Matrix (Fin r) (Fin r) E} {X : Matrix (Fin m) (Fin r) E} : X ∈ momentFiber H β ↔
    gramMatrix H X = β := Iff.rfl
/-- Predicate that $\beta \in M_r(E)$ is represented by $H$ via $X^\mathsf{H} H X = \beta$. -/
def IsRepresentedBy (H : Matrix (Fin m) (Fin m) E) (β : Matrix (Fin r) (Fin r) E) : Prop :=
    ∃ X : Matrix (Fin m) (Fin r) E, gramMatrix H X = β
/-- Non-representation of $\beta$ by $H$ is equivalent to $\Omega_\beta = \emptyset$. -/
theorem not_isRepresentedBy_iff_fiber_empty (H : Matrix (Fin m) (Fin m) E)
    (β : Matrix (Fin r) (Fin r) E) : ¬ IsRepresentedBy H β ↔ momentFiber H β = ∅ :=
  Set.not_nonempty_iff_eq_empty (s := momentFiber H β)
/-- Every form $H$ represents $0 \in M_r(E)$ at $X = 0$. -/
theorem isRepresentedBy_zero (H : Matrix (Fin m) (Fin m) E) : IsRepresentedBy H
    (0 : Matrix (Fin r) (Fin r) E) := ⟨0, gramMatrix_zero_right H⟩
/-- Any matrix represented by a Hermitian form $H$ is Hermitian. -/
theorem isRepresentedBy_isHermitian {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian)
    {β : Matrix (Fin r) (Fin r) E} (hrep : IsRepresentedBy H β) : β.IsHermitian := by
  rcases hrep with ⟨X, rfl⟩
  exact isHermitian_gramMatrix hH X
/-- Right matrix congruence preserves representability by $H$. -/
theorem isRepresentedBy_congr_right {H : Matrix (Fin m) (Fin m) E} {β : Matrix (Fin r) (Fin r) E}
    (hrep : IsRepresentedBy H β) (A : Matrix (Fin r) (Fin k) E) : IsRepresentedBy H (Aᴴ * β * A)
    := by
  rcases hrep with ⟨X, rfl⟩
  exact ⟨X * A, gramMatrix_mul_right H X A⟩
/-- Invertible $\mathrm{GL}_r(E)$-congruence invariance of Hermitian representation. -/
theorem isRepresentedBy_congr_iff_isUnit_det (H : Matrix (Fin m) (Fin m) E)
    (β : Matrix (Fin r) (Fin r) E) {A : Matrix (Fin r) (Fin r) E} (hA : IsUnit A.det) :
    IsRepresentedBy H (Aᴴ * β * A) ↔ IsRepresentedBy H β :=
  ⟨fun h ↦ conj_nonsing_inv_cancel (H := β) hA ▸ isRepresentedBy_congr_right h A⁻¹, fun h ↦
    isRepresentedBy_congr_right h A⟩
/-- Isometric equivalence $H_2 = g^\mathsf{H} H_1 g$ ($\det g \in E^\times$) preserves
representability. -/
theorem isRepresentedBy_iff_of_form_congr {H₁ H₂ g : Matrix (Fin m) (Fin m) E}
    (hg : gramMatrix H₁ g = H₂) (hdet : IsUnit g.det) (β : Matrix (Fin r) (Fin r) E) :
    IsRepresentedBy H₂ β ↔ IsRepresentedBy H₁ β := by
  have hginv : gramMatrix H₂ g⁻¹ = H₁ := by
    rw [gramMatrix, ← hg, gramMatrix]
    exact conj_nonsing_inv_cancel hdet
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨g * X, ?_⟩, fun ⟨X, hX⟩ ↦ ⟨g⁻¹ * X, ?_⟩⟩
  · rw [gramMatrix_mul_right, hg, ← gramMatrix, hX]
  · rw [gramMatrix_mul_right, hginv, ← gramMatrix, hX]
/-- Witt orthogonal projection $P_X = X \beta^{-1} X^\mathsf{H} H$ onto the column span of $X$. -/
noncomputable def gramProjection (H : Matrix (Fin m) (Fin m) E) (β : Matrix (Fin r) (Fin r) E)
    (X : Matrix (Fin m) (Fin r) E) : Matrix (Fin m) (Fin m) E := X * β⁻¹ * Xᴴ * H
/-- Witt projection $P_X$ fixes $X$ when $\det \beta \in E^\times$ and $X \in \Omega_\beta$. -/
theorem gramProjection_mul_frame {H : Matrix (Fin m) (Fin m) E} {β : Matrix (Fin r) (Fin r) E}
    {X : Matrix (Fin m) (Fin r) E} (hβ : IsUnit β.det) (hX : gramMatrix H X = β) : gramProjection
    H β X * X = X := by
  calc gramProjection H β X * X = X * β⁻¹ * (Xᴴ * H * X) := by
        simp only [gramProjection, Matrix.mul_assoc]
    _ = X * (β⁻¹ * β) := by rw [← gramMatrix, hX, Matrix.mul_assoc]
    _ = X := by rw [Matrix.nonsing_inv_mul β hβ, Matrix.mul_one]
/-- Idempotence $P_X^2 = P_X$ of the Witt orthogonal projection for $\det \beta \in E^\times$. -/
theorem gramProjection_idem {H : Matrix (Fin m) (Fin m) E} {β : Matrix (Fin r) (Fin r) E}
    {X : Matrix (Fin m) (Fin r) E} (hβ : IsUnit β.det) (hX : gramMatrix H X = β) : gramProjection
    H β X * gramProjection H β X = gramProjection H β X := by
  calc gramProjection H β X * gramProjection H β X
      = (gramProjection H β X * X) * β⁻¹ * Xᴴ * H := by simp only [gramProjection,
      Matrix.mul_assoc]
    _ = gramProjection H β X := by rw [gramProjection_mul_frame hβ hX, gramProjection]
/-- Orthogonal complement identity $X^\mathsf{H} H (Y - P_X Y) = 0$ when $\det \beta$ is a unit. -/
theorem conjTranspose_mul_sub_gramProjection {H : Matrix (Fin m) (Fin m) E}
    {β : Matrix (Fin r) (Fin r) E} {X : Matrix (Fin m) (Fin r) E} (hβ : IsUnit β.det)
    (hX : gramMatrix H X = β) (Y : Matrix (Fin m) (Fin k) E) : Xᴴ * H *
    (Y - gramProjection H β X * Y) = 0 := by
  have hproj : Xᴴ * H * (gramProjection H β X * Y) = Xᴴ * H * Y := by
    calc Xᴴ * H * (gramProjection H β X * Y) = (Xᴴ * H * X) * β⁻¹ * Xᴴ * H * Y := by
          simp only [gramProjection, Matrix.mul_assoc]
      _ = (β * β⁻¹) * Xᴴ * H * Y := by rw [← gramMatrix, hX]
      _ = Xᴴ * H * Y := by rw [Matrix.mul_nonsing_inv β hβ, Matrix.one_mul]
  rw [Matrix.mul_sub, hproj, sub_self]
/-- Orthogonal Pythagorean decomposition of `gramMatrix` when $X^\mathsf{H} H Z = 0$. -/
theorem gramMatrix_orthogonal_decomp {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian)
    (X : Matrix (Fin m) (Fin r) E) (A : Matrix (Fin r) (Fin k) E) (Z : Matrix (Fin m) (Fin k) E)
    (horth : Xᴴ * H * Z = 0) : gramMatrix H (X * A + Z) = Aᴴ * gramMatrix H X * A + gramMatrix H
    Z := by
  have horth_dual : Zᴴ * H * X = 0 := by
    have hconj : (Xᴴ * H * Z)ᴴ = 0 := by rw [horth, Matrix.conjTranspose_zero]
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, hH.eq] using hconj
  have hexpand : (Aᴴ * Xᴴ + Zᴴ) * H * (X * A + Z) =
      Aᴴ * (Xᴴ * H * X) * A + Aᴴ * (Xᴴ * H * Z) + (Zᴴ * H * X) * A + Zᴴ * H * Z := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [gramMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hexpand, horth, horth_dual]
  simp [gramMatrix]
end HermitianGram
/-! ### Section 2: Rank Bounds, Determinant Obstructions, and Critical Exponents -/
section RankAndCriticalExponent
private def padCols {m r : ℕ} {E : Type*} [Zero E] (A : Matrix (Fin r) (Fin m) E) : Matrix
    (Fin r) (Fin r) E := Matrix.of fun i j ↦ if hj : j.val < m then A i ⟨j.val, hj⟩ else 0
private def padRows {m r : ℕ} {E : Type*} [Zero E] (B : Matrix (Fin m) (Fin r) E) : Matrix
    (Fin r) (Fin r) E := Matrix.of fun i j ↦ if hi : i.val < m then B ⟨i.val, hi⟩ j else 0
private theorem det_mul_through_smaller_eq_zero {m r : ℕ} {E : Type*} [CommRing E] (hmr : m < r)
    (A : Matrix (Fin r) (Fin m) E) (B : Matrix (Fin m) (Fin r) E) : (A * B).det = 0 := by
  have hpad : padCols A * padRows B = A * B := by
    ext i k
    simp only [Matrix.mul_apply, padCols, padRows, Matrix.of_apply]
    let emb : Fin m ↪ Fin r := Fin.castLEEmb (Nat.le_of_lt hmr)
    let g : Fin r → E := fun j ↦
      (if hj : j.val < m then A i ⟨j.val, hj⟩ else 0) *
        (if hj : j.val < m then B ⟨j.val, hj⟩ k else 0)
    change ∑ j : Fin r, g j = ∑ j : Fin m, A i j * B j k
    have hsub : ∑ j : Fin r, g j = ∑ j ∈ Finset.univ.map emb, g j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
      by_cases hlt : j.val < m
      · exact (hnot (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)).elim
      · simp [g, hlt]
    rw [hsub, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [g, emb, j.isLt]
  have hdet0 : (padRows B).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨m, hmr⟩ fun k ↦ by simp [padRows]
  rw [← hpad, Matrix.det_mul, hdet0, mul_zero]
/-- Determinant obstruction: if $m < r$, then $\det(X^\mathsf{H} H X) = 0$ for all $H, X$. -/
theorem det_gramMatrix_eq_zero_of_lt {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (hmr : m < r) (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) :
    (gramMatrix H X).det = 0 := by
  rw [gramMatrix, Matrix.mul_assoc]
  exact det_mul_through_smaller_eq_zero hmr Xᴴ (H * X)
/-- Non-representation when $m < r$: if $\det \beta \in E^\times$ over nontrivial $E$, $\beta$
is never represented by $H \in M_m(E)$. -/
theorem not_isRepresentedBy_of_lt_isUnit_det {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    [Nontrivial E] (hmr : m < r) (H : Matrix (Fin m) (Fin m) E) {β : Matrix (Fin r) (Fin r) E}
    (hβ : IsUnit β.det) : ¬ IsRepresentedBy H β := by
  rintro ⟨X, rfl⟩
  exact not_isUnit_zero (det_gramMatrix_eq_zero_of_lt hmr H X ▸ hβ)
/-- Necessary inequality $r \le m$ whenever nonsingular $\beta$ is represented by $H$. -/
theorem le_of_isRepresentedBy_of_isUnit_det {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    [Nontrivial E] {H : Matrix (Fin m) (Fin m) E} {β : Matrix (Fin r) (Fin r) E}
    (hβ : IsUnit β.det) (hrep : IsRepresentedBy H β) : r ≤ m := by
  by_contra hnot
  exact not_isRepresentedBy_of_lt_isUnit_det (Nat.lt_of_not_ge hnot) H hβ hrep
/-- Standard isometric coordinate embedding $E^r \hookrightarrow E^m$ when $r \le m$. -/
def rectEmbed {m r : ℕ} (E : Type*) [Zero E] [One E] (hrm : r ≤ m) : Matrix (Fin m) (Fin r) E :=
  Matrix.of fun i j ↦ if i = Fin.castLE hrm j then 1 else 0
/-- The Gram matrix of `rectEmbed` under $I_m$ equals $I_r$ when $r \le m$. -/
theorem gramMatrix_one_rectEmbed {m r : ℕ} {E : Type*} [CommRing E] [StarRing E] (hrm : r ≤ m) :
    gramMatrix (1 : Matrix (Fin m) (Fin m) E) (rectEmbed E hrm) = 1 := by
  ext a b
  rw [gramMatrix_one_left, Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_eq_single (Fin.castLE hrm a)]
  · simp only [Matrix.conjTranspose_apply, rectEmbed, Matrix.of_apply, ↓reduceIte, star_one,
      one_mul]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  · exact fun i _ hne ↦ by simp [Matrix.conjTranspose_apply, rectEmbed, hne]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
/-- Over a nontrivial ring with involution, $I_r$ is represented by $I_m$ iff $r \le m$. -/
theorem isRepresentedBy_one_iff_le {m r : ℕ} {E : Type*} [CommRing E] [StarRing E] [Nontrivial E]
    : IsRepresentedBy (1 : Matrix (Fin m) (Fin m) E) (1 : Matrix (Fin r) (Fin r) E) ↔ r ≤ m :=
  ⟨fun hrep ↦ le_of_isRepresentedBy_of_isUnit_det (by simp) hrep,
    fun hrm ↦ ⟨rectEmbed E hrm, gramMatrix_one_rectEmbed hrm⟩⟩
/-- Over a field $E$, $\mathrm{rank}(X^\mathsf{H} H X) \le \mathrm{rank}(H)$. -/
theorem rank_gramMatrix_le_form {m r : ℕ} {E : Type*} [Field E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) : (gramMatrix H X).rank ≤
    H.rank := (Matrix.rank_mul_le_left (Xᴴ * H) X).trans (Matrix.rank_mul_le_right Xᴴ H)
/-- Over a field $E$, $\mathrm{rank}(X^\mathsf{H} H X) \le \min(m, r)$. -/
theorem rank_gramMatrix_le_min {m r : ℕ} {E : Type*} [Field E] [StarRing E]
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) : (gramMatrix H X).rank ≤ min m
    r := by
  refine le_min ?_ (Matrix.rank_le_width (gramMatrix H X))
  rw [gramMatrix, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left Xᴴ (H * X)).trans (Matrix.rank_le_width Xᴴ)
/-- Form-rank obstruction over a field: if $\mathrm{rank}(H) < r$ and $\det \beta \ne 0$, then
$\beta$ is not represented by $H$. -/
theorem not_isRepresentedBy_of_rank_lt {m r : ℕ} {E : Type*} [Field E] [StarRing E]
    {H : Matrix (Fin m) (Fin m) E} (hrank : H.rank < r) {β : Matrix (Fin r) (Fin r) E}
    (hβ : IsUnit β.det) : ¬ IsRepresentedBy H β := by
  rintro ⟨X, rfl⟩
  have hle : (gramMatrix H X).rank ≤ H.rank := rank_gramMatrix_le_form H X
  have hmul : (gramMatrix H X * (gramMatrix H X)⁻¹).rank ≤ (gramMatrix H X).rank :=
    Matrix.rank_mul_le_left _ _
  rw [Matrix.mul_nonsing_inv (gramMatrix H X) hβ, Matrix.rank_one, Fintype.card_fin] at hmul
  omega
/-- The critical Kudla--Rallis--Siegel--Weil complex exponent $s_0 = (m - r) / 2 \in \mathbb{C}$. -/
noncomputable def criticalExponent (m r : ℕ) : ℂ := ((m : ℂ) - (r : ℂ)) / 2
/-- At equal dimension $m = r$, the critical Siegel--Weil exponent equals $0$. -/
@[scoped simp] theorem criticalExponent_self (r : ℕ) : criticalExponent r r = 0 := by
  simp [criticalExponent]
/-- Half-rank shift identity $s_0 + r / 2 = m / 2$. -/
theorem criticalExponent_add_half_rank (m r : ℕ) : criticalExponent m r + (r : ℂ) / 2 = (m : ℂ) /
    2 := by
  unfold criticalExponent
  ring
/-- Nonnegativity of $\mathrm{Re}(s_0)$ holds if and only if $r \le m$. -/
theorem criticalExponent_re_nonneg_iff (m r : ℕ) : 0 ≤ (criticalExponent m r).re ↔ r ≤ m := by
  have hre : (criticalExponent m r).re = ((m : ℝ) - (r : ℝ)) / 2 := by simp [criticalExponent]
  rw [hre]
  exact ⟨fun h ↦ Nat.cast_le.mp (by linarith : (r : ℝ) ≤ m),
    fun h ↦ by linarith [Nat.cast_le (α := ℝ).mpr h]⟩
/-- When $r \le m$ and $m - r$ is even, $s_0 = (((m - r) / 2 : \mathbb{N}) : \mathbb{C})$. -/
theorem criticalExponent_eq_natCast_div {m r : ℕ} (hrm : r ≤ m) (heven : Even (m - r)) :
    criticalExponent m r = (((m - r) / 2 : ℕ) : ℂ) := by
  rcases heven with ⟨k, hk⟩
  have hm : m = r + 2 * k := by omega
  have hdiv : (m - r) / 2 = k := by omega
  rw [hdiv, criticalExponent, hm]
  push_cast
  ring
/-- Complex power law $(x : \mathbb{C})^{s_0} \cdot (x : \mathbb{C})^{r/2} = (x :
\mathbb{C})^{m/2}$ for $x > 0$. -/
theorem cpow_criticalExponent_mul_half_rank {x : ℝ} (hx : 0 < x) (m r : ℕ) : (x : ℂ) ^
    criticalExponent m r * (x : ℂ) ^ ((r : ℂ) / 2) = (x : ℂ) ^ ((m : ℂ) / 2) := by
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hx)),
    criticalExponent_add_half_rank]
/-- Pure-data Siegel Levi twist record storing $H \in M_m(E)$, Levi matrix $a \in M_r(E)$,
positive determinant norm $|\det a|_{E_v} \in \mathbb{R}$, splitting phase $\chi_V(\det a)$,
and local Weil constant $\gamma_V$. -/
structure SiegelLeviTwist (m r : ℕ) (E : Type*) [CommRing E] [StarRing E] where
  /-- Underlying $m \times m$ Hermitian form matrix $H$. -/
  hermitianMatrix : Matrix (Fin m) (Fin m) E
  /-- Siegel parabolic Levi matrix $a \in M_r(E)$. -/
  leviMatrix : Matrix (Fin r) (Fin r) E
  /-- Local determinant norm $|\det a|_{E_v}$. -/
  detNorm : ℝ
  /-- Splitting character factor $\chi_V(\det a)$. -/
  splittingPhase : ℂ
  /-- Eight-root local Weil constant $\gamma_V$. -/
  weilConstant : ℂ
/-- Extensionality for `SiegelLeviTwist`. -/
@[scoped ext] theorem siegelLeviTwist_ext {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {L₁ L₂ : SiegelLeviTwist m r E} (hH : L₁.hermitianMatrix = L₂.hermitianMatrix)
    (ha : L₁.leviMatrix = L₂.leviMatrix) (hn : L₁.detNorm = L₂.detNorm)
    (hχ : L₁.splittingPhase = L₂.splittingPhase) (hγ : L₁.weilConstant = L₂.weilConstant) :
    L₁ = L₂ :=
  match L₁, L₂, hH, ha, hn, hχ, hγ with
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl => rfl
/-- Positivity of the determinant norm and nonvanishing of the Weil constant on `L`. -/
def IsPositiveWeilLevi {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (L : SiegelLeviTwist m r E) : Prop := 0 < L.detNorm ∧ L.weilConstant ≠ 0
/-- Admissibility predicate for a critical-range nonsingular Siegel Levi twist. -/
def IsRegularSiegelLevi {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (L : SiegelLeviTwist m r E) : Prop :=
  1 ≤ r ∧ r ≤ m ∧ IsUnit L.leviMatrix.det ∧ IsPositiveWeilLevi L
/-- Degenerate Siegel principal series Levi multiplier $\chi_V(\det a) |\det a|_{E_v}^{s + r/2}$. -/
noncomputable def siegelPrincipalFactor {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (L : SiegelLeviTwist m r E) (s : ℂ) : ℂ := L.splittingPhase * (L.detNorm : ℂ) ^
  (s + (r : ℂ) / 2)
/-- Schrödinger--Weil Levi scaling factor $\chi_V(\det a) |\det a|_{E_v}^{m/2}$. -/
noncomputable def weilLeviFactor {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (L : SiegelLeviTwist m r E) : ℂ := L.splittingPhase * (L.detNorm : ℂ) ^ ((m : ℂ) / 2)
/-- Right Levi pullback $(X a)^\mathsf{H} H (X a)$ of the Hermitian Gram matrix. -/
def leviGramPullback {m r : ℕ} {E : Type*} [CommRing E] [StarRing E] (L : SiegelLeviTwist m r E)
    (X : Matrix (Fin m) (Fin r) E) : Matrix (Fin r) (Fin r) E := gramMatrix L.hermitianMatrix
  (X * L.leviMatrix)
/-- Congruence identity for `leviGramPullback`. -/
theorem leviGramPullback_eq {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (L : SiegelLeviTwist m r E) (X : Matrix (Fin m) (Fin r) E) : leviGramPullback L X =
    L.leviMatrixᴴ * gramMatrix L.hermitianMatrix X * L.leviMatrix := gramMatrix_mul_right
  L.hermitianMatrix X L.leviMatrix
/-- Critical exponent matching between `siegelPrincipalFactor` and `weilLeviFactor`. -/
theorem siegelPrincipal_critical_eq_weilLevi {m r : ℕ} {E : Type*} [CommRing E]
    [StarRing E] (L : SiegelLeviTwist m r E) : siegelPrincipalFactor L (criticalExponent m r) =
    weilLeviFactor L := by
  simp only [siegelPrincipalFactor, weilLeviFactor, criticalExponent_add_half_rank]
/-- Factored form of the critical Siegel Levi multiplier for $0 < \mathrm{detNorm}$. -/
theorem weilLeviFactor_eq_cpow_mul {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {L : SiegelLeviTwist m r E} (hL : IsRegularSiegelLevi L) : weilLeviFactor L =
    L.splittingPhase * (L.detNorm : ℂ) ^ criticalExponent m r * (L.detNorm : ℂ) ^ ((r : ℂ) / 2)
    := by
  rw [mul_assoc, cpow_criticalExponent_mul_half_rank hL.2.2.2.1 m r]
  rfl
end RankAndCriticalExponent
/-! ### Section 3: Hermitian Additive Subgroup and Exact Fourier Orthogonality -/
/-- The additive subgroup $\mathrm{Herm}_r(E) = \{b \in M_r(E) \mid b^\mathsf{H} = b\}$. -/
def hermitianAddSubgroup (r : ℕ) (E : Type*) [CommRing E] [StarRing E] : AddSubgroup
    (Matrix (Fin r) (Fin r) E) :=
  ⟨⟨⟨{b | b.IsHermitian}, fun {_ _} hb₁ hb₂ ↦ hb₁.add hb₂⟩, Matrix.isHermitian_zero⟩,
    fun {_} hb ↦ hb.neg⟩
private theorem trace_mul_single {r : ℕ} {E : Type*} [CommRing E] (A : Matrix (Fin r) (Fin r) E)
    (i j : Fin r) (z : E) : Matrix.trace (A * Matrix.single i j z) = A j i * z := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · exact fun k _ hne ↦ by simp [hne.symm]
    · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem
  · exact fun k _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne.symm]
  · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem
section HermitianFourier
variable {r : ℕ} {E : Type*} [CommRing E] [StarRing E]
/-- Membership characterization for `hermitianAddSubgroup r E`. -/
@[scoped simp] theorem mem_hermitianAddSubgroup_iff {b : Matrix (Fin r) (Fin r) E} : b ∈
    hermitianAddSubgroup r E ↔ b.IsHermitian := Iff.rfl
/-- Elementary Hermitian generator $E_{i, j}(z) = e_{i, j}(z) + e_{i, j}(z)^\mathsf{H}$. -/
def hermElem (i j : Fin r) (z : E) : Matrix (Fin r) (Fin r) E := Matrix.single i j z +
  (Matrix.single i j z)ᴴ
/-- Every elementary generator `hermElem i j z` is Hermitian. -/
theorem isHermitian_hermElem (i j : Fin r) (z : E) : (hermElem i j z).IsHermitian := by
  rw [Matrix.IsHermitian, hermElem, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm]
/-- Trace pairing of $A \in \mathrm{Herm}_r(E)$ against `hermElem i j z`. -/
theorem trace_mul_hermElem_of_isHermitian {A : Matrix (Fin r) (Fin r) E} (hA : A.IsHermitian)
    (i j : Fin r) (z : E) : Matrix.trace (A * hermElem i j z) = star (A i j) * z + A i j * star z
    := by
  have hconj : (Matrix.single i j z)ᴴ = Matrix.single j i (star z) := by
    ext a b
    by_cases h : i = b ∧ j = a
    · rcases h with ⟨rfl, rfl⟩
      simp [Matrix.conjTranspose_apply, Matrix.single]
    · have hswap : ¬ (j = a ∧ i = b) := fun hs ↦ h ⟨hs.2, hs.1⟩
      simp [Matrix.conjTranspose_apply, Matrix.single, h, hswap]
  have hji : A j i = star (A i j) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA.eq j) i).symm
  rw [hermElem, Matrix.mul_add, Matrix.trace_add, trace_mul_single, hconj, trace_mul_single, hji]
/-- Nondegeneracy predicate that $\psi : E \to \mathbb{C}^\times$ separates $(E, \star)$ via
$(a, z) \mapsto \overline{a} z + a \overline{z}$. -/
def IsStarTraceSeparating (ψ : AddChar E ℂ) : Prop := ∀ a : E,
  (∀ z : E, ψ (star a * z + a * star z) = 1) → a = 0
/-- The additive character $b \mapsto \psi(\mathrm{tr}(A b))$ on $\mathrm{Herm}_r(E)$. -/
def hermTraceAddChar (ψ : AddChar E ℂ) (A : Matrix (Fin r) (Fin r) E) : AddChar
    (hermitianAddSubgroup r E) ℂ where
  toFun b := ψ (Matrix.trace (A * b.1))
  map_zero_eq_one' := by simp
  map_add_eq_mul' b₁ b₂ := by
    change ψ (Matrix.trace (A * (b₁.1 + b₂.1))) = _
    rw [Matrix.mul_add, Matrix.trace_add, AddChar.map_add_eq_mul]
/-- Pointwise evaluation of `hermTraceAddChar ψ A`. -/
@[scoped simp] theorem hermTraceAddChar_apply (ψ : AddChar E ℂ) (A : Matrix (Fin r) (Fin r) E)
    (b : hermitianAddSubgroup r E) : hermTraceAddChar ψ A b = ψ (Matrix.trace (A * b.1)) := rfl
private theorem hermTraceAddChar_sub_apply (ψ : AddChar E ℂ) (A β : Matrix (Fin r) (Fin r) E)
    (b : hermitianAddSubgroup r E) : hermTraceAddChar ψ (A - β) b = ψ (Matrix.trace (A * b.1)) *
    ψ (-Matrix.trace (β * b.1)) := by
  rw [hermTraceAddChar_apply, Matrix.sub_mul, Matrix.trace_sub, sub_eq_add_neg,
    AddChar.map_add_eq_mul]
/-- Hermitian Pontryagin separation: `hermTraceAddChar ψ (A - β) = 0 ↔ A = β` for Hermitian
$A, \beta$. -/
theorem hermTraceAddChar_sub_eq_zero_iff {ψ : AddChar E ℂ} (hψ : IsStarTraceSeparating ψ)
    {A β : Matrix (Fin r) (Fin r) E} (hA : A.IsHermitian) (hβ : β.IsHermitian) : hermTraceAddChar
    ψ (A - β) = 0 ↔ A = β := by
  refine ⟨fun hchar ↦ sub_eq_zero.mp (Matrix.ext fun i j ↦ hψ ((A - β) i j) fun z ↦ ?_), ?_⟩
  · have heval : hermTraceAddChar ψ (A - β) ⟨hermElem i j z, isHermitian_hermElem i j z⟩ = 1 := by
      rw [hchar]
      rfl
    rwa [hermTraceAddChar_apply, trace_mul_hermElem_of_isHermitian (hA.sub hβ) i j z] at heval
  · rintro rfl
    ext b
    simp [sub_self]
private theorem finsum_addChar_eq_ite {A : Type*} [AddCommGroup A] [Finite A] (χ : AddChar A ℂ)
    [Decidable (χ = 0)] : (∑ᶠ a : A, χ a) = if χ = 0 then (Nat.card A : ℂ) else 0 := by
  classical
  rcases nonempty_fintype A with ⟨instFt⟩
  have hsum : (∑ᶠ a : A, χ a) = @Finset.sum A ℂ _ (@Finset.univ A instFt) (fun a ↦ χ a) :=
    finsum_eq_sum_of_support_subset (fun a ↦ χ a) (fun a _ ↦ @Finset.mem_univ A instFt a)
  rw [hsum, @AddChar.sum_eq_ite A ℂ _ instFt _ _ χ _,
    (@Nat.card_eq_fintype_card A instFt).symm]
/-- Exact Fourier orthogonality on $\mathrm{Herm}_r(E)$ over a finite ring $E$ with involution. -/
theorem finsum_hermitian_trace_char_eq_ite [Finite E] {ψ : AddChar E ℂ}
    (hψ : IsStarTraceSeparating ψ) {A β : Matrix (Fin r) (Fin r) E} (hA : A.IsHermitian)
    (hβ : β.IsHermitian) [Decidable (A = β)] :
    (∑ᶠ b : hermitianAddSubgroup r E, ψ (Matrix.trace (A * b.1)) * ψ (-Matrix.trace (β * b.1))) =
    if A = β then (Nat.card (hermitianAddSubgroup r E) : ℂ) else 0 := by
  classical
  have hcongr :
      (∑ᶠ b : hermitianAddSubgroup r E,
          ψ (Matrix.trace (A * b.1)) * ψ (-Matrix.trace (β * b.1))) =
        ∑ᶠ b : hermitianAddSubgroup r E, hermTraceAddChar ψ (A - β) b :=
    finsum_congr fun b ↦ (hermTraceAddChar_sub_apply ψ A β b).symm
  rw [hcongr, finsum_addChar_eq_ite]
  by_cases hab : A = β
  · subst hab
    have hcz : hermTraceAddChar ψ (A - A) = 0 :=
      (hermTraceAddChar_sub_eq_zero_iff hψ hA hβ).mpr rfl
    simp only [hcz, ↓reduceIte]
  · have hcne : hermTraceAddChar ψ (A - β) ≠ 0 :=
      mt (hermTraceAddChar_sub_eq_zero_iff hψ hA hβ).mp hab
    simp only [hab, hcne, ↓reduceIte]
/-- For $1 \le r$ and trace-separating $\psi$ on finite nontrivial $E$, $|\mathrm{Herm}_r(E)|
> 1$. -/
theorem one_lt_card_hermitianAddSubgroup [Finite E] [Nontrivial E] (hr : 1 ≤ r) {ψ : AddChar E ℂ}
    (hψ : IsStarTraceSeparating ψ) : 1 < Nat.card (hermitianAddSubgroup r E) := by
  let i0 : Fin r := ⟨0, hr⟩
  obtain ⟨z, hz⟩ := not_forall.mp (mt (hψ 1) (one_ne_zero : (1 : E) ≠ 0))
  have hne : (⟨hermElem i0 i0 z, isHermitian_hermElem i0 i0 z⟩ :
      hermitianAddSubgroup r E) ≠ 0 := fun heq ↦ hz <| by
    have hmat : hermElem i0 i0 z = 0 := congr_arg Subtype.val heq
    have htr : Matrix.trace ((1 : Matrix (Fin r) (Fin r) E) * hermElem i0 i0 z) = 0 := by
      rw [hmat, mul_zero, Matrix.trace_zero]
    rw [trace_mul_hermElem_of_isHermitian Matrix.isHermitian_one i0 i0 z] at htr
    simp only [Matrix.one_apply_eq] at htr
    rw [htr, AddChar.map_zero_eq_one]
  have hnt : Nontrivial (hermitianAddSubgroup r E) := ⟨⟨_, 0, hne⟩⟩
  exact Finite.one_lt_card
end HermitianFourier
/-! ### Section 4: Schrödinger--Weil Action and Rallis--Weil Intertwining Submodule -/
/-- Weyl Fourier inversion functional $(\omega_V(w_r)\varphi)(0) = \gamma_V \sum_X \varphi(X)$. -/
noncomputable def weilWeylZero {m r : ℕ} {E : Type*} (γV : ℂ) : (Matrix (Fin m) (Fin r) E →₀ ℂ)
    →ₗ[ℂ] ℂ := Finsupp.lsum ℂ fun _ ↦ LinearMap.mulLeft ℂ γV
/-- Evaluation of `weilWeylZero` on a point-mass `Finsupp.single X c`. -/
@[scoped simp] theorem weilWeylZero_single {m r : ℕ} {E : Type*} (γV : ℂ)
    (X : Matrix (Fin m) (Fin r) E) (c : ℂ) : weilWeylZero γV (Finsupp.single X c) = γV * c := by
  simp [weilWeylZero]
/-- Geometric action of $u \in M_m(E)$ sending a point-mass at $X$ to $u X$. -/
noncomputable def weilUnitary {m r : ℕ} {E : Type*} [CommRing E] (u : Matrix (Fin m) (Fin m) E) :
    (Matrix (Fin m) (Fin r) E →₀ ℂ) →ₗ[ℂ] (Matrix (Fin m) (Fin r) E →₀ ℂ) := Finsupp.lsum ℂ fun X
  ↦ Finsupp.lsingle (u * X)
private theorem weilWeylZero_weilUnitary {m r : ℕ} {E : Type*} [CommRing E] (γV : ℂ)
    (u : Matrix (Fin m) (Fin m) E) (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) : weilWeylZero γV
    (weilUnitary u φ) = weilWeylZero γV φ := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ₁ φ₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single X c => simp [weilUnitary]
section WeilAndRallis
variable {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
/-- Schrödinger--Weil unipotent phase twist $\omega_V(n(b))$ on $\mathcal{S}(V_v^r)$. -/
noncomputable def weilUnipotent (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ)
    (b : Matrix (Fin r) (Fin r) E) : (Matrix (Fin m) (Fin r) E →₀ ℂ) →ₗ[ℂ]
    (Matrix (Fin m) (Fin r) E →₀ ℂ) :=
  Finsupp.lsum ℂ fun X ↦
    (Finsupp.lsingle X).comp (LinearMap.mulLeft ℂ (ψ (Matrix.trace (gramMatrix H X * b))))
private theorem weilUnipotent_single (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ)
    (b : Matrix (Fin r) (Fin r) E) (X : Matrix (Fin m) (Fin r) E) (c : ℂ) : weilUnipotent H ψ b
    (Finsupp.single X c) = Finsupp.single X (ψ (Matrix.trace (gramMatrix H X * b)) * c) := by
  simp [weilUnipotent]
/-- Pointwise evaluation $(\omega_V(n(b))\varphi)(X) = \psi(\mathrm{tr}(X^\mathsf{H} H X b))
\varphi(X)$. -/
@[scoped simp] theorem weilUnipotent_apply (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ)
    (b : Matrix (Fin r) (Fin r) E) (φ : Matrix (Fin m) (Fin r) E →₀ ℂ)
    (X : Matrix (Fin m) (Fin r) E) : weilUnipotent H ψ b φ X = ψ
    (Matrix.trace (gramMatrix H X * b)) * φ X := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ₁ φ₂ h₁ h₂ => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, h₁, h₂, mul_add]
  | single Y c =>
    classical
    rw [weilUnipotent_single]
    by_cases hYX : Y = X
    · subst hYX
      simp
    · simp [hYX]
/-- Trivial unipotent matrix $b = 0$ acts as the identity under `weilUnipotent`. -/
@[scoped simp] theorem weilUnipotent_zero (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ)
    (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) : weilUnipotent H ψ 0 φ = φ := by
  ext X
  simp
/-- Unipotent action law $\omega_V(n(b_1 + b_2)) = \omega_V(n(b_1)) \circ \omega_V(n(b_2))$. -/
theorem weilUnipotent_add (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ)
    (b₁ b₂ : Matrix (Fin r) (Fin r) E) (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) : weilUnipotent H ψ
    (b₁ + b₂) φ = weilUnipotent H ψ b₁ (weilUnipotent H ψ b₂ φ) := by
  ext X
  simp only [weilUnipotent_apply, Matrix.mul_add, Matrix.trace_add, AddChar.map_add_eq_mul,
    mul_assoc]
/-- Schrödinger--Weil Siegel Levi operator $\omega_V(m(a))$ associated to a `SiegelLeviTwist`. -/
noncomputable def weilLevi (L : SiegelLeviTwist m r E) : (Matrix (Fin m) (Fin r) E →₀ ℂ) →ₗ[ℂ]
    (Matrix (Fin m) (Fin r) E →₀ ℂ) :=
  Finsupp.lsum ℂ fun X ↦
    (Finsupp.lsingle (X * L.leviMatrix⁻¹)).comp (LinearMap.mulLeft ℂ (weilLeviFactor L))
/-- Pointwise evaluation $(\omega_V(m(a))\varphi)(Y) = \chi_V(\det a) |\det a|_{E_v}^{m/2}
\varphi(Y a)$ whenever $\det a \in E^\times$. -/
theorem weilLevi_apply {L : SiegelLeviTwist m r E} (ha : IsUnit L.leviMatrix.det)
    (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (Y : Matrix (Fin m) (Fin r) E) : weilLevi L φ Y =
    weilLeviFactor L * φ (Y * L.leviMatrix) := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ₁ φ₂ h₁ h₂ => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, h₁, h₂, mul_add]
  | single X c =>
    classical
    simp only [weilLevi, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Finsupp.lsingle_apply]
    by_cases hXY : X * L.leviMatrix⁻¹ = Y
    · have hX : X = Y * L.leviMatrix := by
        calc X = X * (L.leviMatrix⁻¹ * L.leviMatrix) := by
              rw [Matrix.nonsing_inv_mul L.leviMatrix ha, Matrix.mul_one]
          _ = Y * L.leviMatrix := by rw [← Matrix.mul_assoc, hXY]
      rw [hXY, hX]
      simp
    · have hXne : X ≠ Y * L.leviMatrix := fun hX ↦ hXY <| by
        rw [hX, Matrix.mul_assoc, Matrix.mul_nonsing_inv L.leviMatrix ha, Matrix.mul_one]
      simp [hXY, hXne]
/-- Rallis--Weil intertwining identity at $X = 0$ and $s_0 = (m - r) / 2$. -/
theorem weilLevi_zero_eq_siegelPrincipal {L : SiegelLeviTwist m r E} (hL : IsRegularSiegelLevi L)
    (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) : weilLevi L φ 0 = siegelPrincipalFactor L
    (criticalExponent m r) * φ 0 := by
  rw [weilLevi_apply hL.2.2.1, Matrix.zero_mul, siegelPrincipal_critical_eq_weilLevi]
private theorem weilUnipotent_weilUnitary {H u : Matrix (Fin m) (Fin m) E}
    (hu : IsHermitianIsometry H u) (ψ : AddChar E ℂ) (b : Matrix (Fin r) (Fin r) E)
    (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) : weilUnipotent H ψ b (weilUnitary u φ) = weilUnitary u
    (weilUnipotent H ψ b φ) := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ₁ φ₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single X c => simp [weilUnitary, weilUnipotent_single, gramMatrix_mul_left_of_isometry hu X]
/-- The Rallis--Weil intertwining map $\lambda_V$ restricted to the open Bruhat cell $w_r
n(b)$, sending $\varphi$ to $b \mapsto (\omega_V(w_r n(b))\varphi)(0)$. -/
noncomputable def rallisIntertwiner (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ) (γV : ℂ) :
    (Matrix (Fin m) (Fin r) E →₀ ℂ) →ₗ[ℂ] (hermitianAddSubgroup r E → ℂ) where
  toFun φ b := weilWeylZero γV (weilUnipotent H ψ b.1 φ)
  map_add' φ₁ φ₂ := funext fun b ↦ by simp [map_add]
  map_smul' c φ := funext fun b ↦ by simp [map_smul]
/-- Pointwise evaluation of `rallisIntertwiner H ψ γV φ`. -/
@[scoped simp] theorem rallisIntertwiner_apply (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ)
    (γV : ℂ) (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (b : hermitianAddSubgroup r E) :
    rallisIntertwiner H ψ γV φ b = weilWeylZero γV (weilUnipotent H ψ b.1 φ) := rfl
private theorem rallisIntertwiner_single (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ) (γV : ℂ)
    (X : Matrix (Fin m) (Fin r) E) (c : ℂ) (b : hermitianAddSubgroup r E) : rallisIntertwiner H ψ
    γV (Finsupp.single X c) b = γV * (ψ (Matrix.trace (gramMatrix H X * b.1)) * c) := by
  simp [rallisIntertwiner, weilUnipotent_single]
/-- $U(H)$-invariance $\lambda_V(\omega_V(u)\varphi) = \lambda_V(\varphi)$ for $u \in U(H)$. -/
theorem rallisIntertwiner_weilUnitary {H u : Matrix (Fin m) (Fin m) E}
    (hu : IsHermitianIsometry H u) (ψ : AddChar E ℂ) (γV : ℂ) (φ : Matrix (Fin m) (Fin r) E →₀ ℂ)
    : rallisIntertwiner H ψ γV (weilUnitary u φ) = rallisIntertwiner H ψ γV φ := by
  ext b
  rw [rallisIntertwiner_apply, weilUnipotent_weilUnitary hu, weilWeylZero_weilUnitary]
  rfl
/-- The Rallis--Weil submodule $R_r(V_v) = \mathrm{im}(\lambda_V)$ on the open Bruhat cell. -/
noncomputable def rallisSubmodule (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ) (γV : ℂ) :
    Submodule ℂ (hermitianAddSubgroup r E → ℂ) := LinearMap.range (rallisIntertwiner H ψ γV)
/-- Rallis--Weil intertwining operator attached directly to a `SiegelLeviTwist`. -/
noncomputable def twistRallisIntertwiner (L : SiegelLeviTwist m r E) (ψ : AddChar E ℂ) :
    (Matrix (Fin m) (Fin r) E →₀ ℂ) →ₗ[ℂ] (hermitianAddSubgroup r E → ℂ) :=
  rallisIntertwiner L.hermitianMatrix ψ L.weilConstant
/-- Pointwise evaluation of `twistRallisIntertwiner L ψ`. -/
@[scoped simp] theorem twistRallisIntertwiner_apply (L : SiegelLeviTwist m r E) (ψ : AddChar E ℂ)
    (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (b : hermitianAddSubgroup r E) :
    twistRallisIntertwiner L ψ φ b =
      weilWeylZero L.weilConstant (weilUnipotent L.hermitianMatrix ψ b.1 φ) := rfl
end WeilAndRallis
/-- Pure-data pointed Weil--Schwartz test configuration storing $\varphi \in
\mathcal{S}(V_v^r)$, reference frame $X_0 \in M_{m \times r}(E)$, and unipotent matrix $b_0
\in M_r(E)$. -/
structure WeilSchwartzSection (m r : ℕ) (E : Type*) [CommRing E] [StarRing E] where
  /-- Compactly supported Schwartz--Bruhat function $\varphi \in \mathcal{S}(V_v^r)$. -/
  schwartzTest : Matrix (Fin m) (Fin r) E →₀ ℂ
  /-- Distinguished reference $r$-tuple frame $X_0 \in M_{m \times r}(E)$. -/
  baseFrame : Matrix (Fin m) (Fin r) E
  /-- Unipotent shift matrix $b_0 \in M_r(E)$. -/
  unipotentShift : Matrix (Fin r) (Fin r) E
section WeilSectionAPI
variable {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
/-- Extensionality for `WeilSchwartzSection`. -/
@[scoped ext] theorem weilSchwartzSection_ext {S₁ S₂ : WeilSchwartzSection m r E}
    (hφ : S₁.schwartzTest = S₂.schwartzTest) (hX : S₁.baseFrame = S₂.baseFrame)
    (hb : S₁.unipotentShift = S₂.unipotentShift) : S₁ = S₂ :=
  match S₁, S₂, hφ, hX, hb with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Support and Hermitian unipotence predicate on `WeilSchwartzSection`. -/
def IsSupportedWeilSection (S : WeilSchwartzSection m r E) : Prop := S.baseFrame ∈
  S.schwartzTest.support ∧ S.unipotentShift.IsHermitian
/-- Open Bruhat cell evaluation $(\omega_V(w_r n(b_0))\varphi)(0)$ of a `WeilSchwartzSection`. -/
noncomputable def sectionBruhatEval (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ) (γV : ℂ)
    (S : WeilSchwartzSection m r E) : ℂ := weilWeylZero γV
  (weilUnipotent H ψ S.unipotentShift S.schwartzTest)
/-- Hermitian Gram matrix of the distinguished reference frame of a `WeilSchwartzSection`. -/
def sectionBaseGram (H : Matrix (Fin m) (Fin m) E) (S : WeilSchwartzSection m r E) : Matrix
    (Fin r) (Fin r) E := gramMatrix H S.baseFrame
/-- Consistency between `sectionBruhatEval` and `rallisIntertwiner` on a supported section. -/
theorem sectionBruhatEval_eq_rallisIntertwiner (H : Matrix (Fin m) (Fin m) E) (ψ : AddChar E ℂ)
    (γV : ℂ) {S : WeilSchwartzSection m r E} (hS : IsSupportedWeilSection S) : sectionBruhatEval
    H ψ γV S = rallisIntertwiner H ψ γV S.schwartzTest ⟨S.unipotentShift, hS.2⟩ ∧ S.schwartzTest
    S.baseFrame ≠ 0 := ⟨rfl, Finsupp.mem_support_iff.mp hS.1⟩
end WeilSectionAPI
/-! ### Section 5: Whittaker Functional, Orbital Formula, and Main Equivalence Theorem -/
section WhittakerOrbital
variable {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
/-- Evaluated local generalized Whittaker functional $W_{\beta}(\Phi) = \sum_{b \in
\mathrm{Herm}_r(E)} \Phi(b) \, \psi(-\mathrm{tr}(\beta b))$. -/
noncomputable def whittakerFunctional [Finite E] (ψ : AddChar E ℂ) (β : Matrix (Fin r) (Fin r) E)
    : (hermitianAddSubgroup r E → ℂ) →ₗ[ℂ] ℂ where
  toFun Φ := ∑ᶠ b : hermitianAddSubgroup r E, Φ b * ψ (-Matrix.trace (β * b.1))
  map_add' Φ₁ Φ₂ := by
    simp only [Pi.add_apply, add_mul]
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  map_smul' c Φ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact (mul_finsum _ c).symm
/-- Pointwise evaluation of `whittakerFunctional ψ β Φ`. -/
@[scoped simp] theorem whittakerFunctional_apply [Finite E] (ψ : AddChar E ℂ)
    (β : Matrix (Fin r) (Fin r) E) (Φ : hermitianAddSubgroup r E → ℂ) : whittakerFunctional ψ β Φ
    = ∑ᶠ b : hermitianAddSubgroup r E, Φ b * ψ (-Matrix.trace (β * b.1)) := rfl
/-- Orbital moment-fiber functional $\varphi \mapsto \sum_{X \in \Omega_\beta} \varphi(X)$. -/
noncomputable def momentOrbitalMap (H : Matrix (Fin m) (Fin m) E) (β : Matrix (Fin r) (Fin r) E)
    : (Matrix (Fin m) (Fin r) E →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun X ↦ @ite _ (gramMatrix H X = β) (Classical.propDecidable _) LinearMap.id 0
private theorem momentOrbitalMap_single (H : Matrix (Fin m) (Fin m) E)
    (β : Matrix (Fin r) (Fin r) E) (X : Matrix (Fin m) (Fin r) E) (c : ℂ)
    [Decidable (gramMatrix H X = β)] : momentOrbitalMap H β (Finsupp.single X c) = if gramMatrix
    H X = β then c else 0 := by
  classical
  simp only [momentOrbitalMap, Finsupp.lsum_single]
  split_ifs
  · rfl
  · rfl
/-- Evaluation of `momentOrbitalMap H β` on `Finsupp.single X c` when $X \in \Omega_\beta$. -/
theorem momentOrbitalMap_single_of_eq {H : Matrix (Fin m) (Fin m) E}
    {β : Matrix (Fin r) (Fin r) E} {X : Matrix (Fin m) (Fin r) E} (hX : gramMatrix H X = β)
    (c : ℂ) : momentOrbitalMap H β (Finsupp.single X c) = c := by
  classical
  rw [momentOrbitalMap_single]
  simp only [hX, ↓reduceIte]
/-- Explicit filtered-support sum formula for `momentOrbitalMap H β φ`. -/
theorem momentOrbitalMap_eq_sum_filter (H : Matrix (Fin m) (Fin m) E)
    (β : Matrix (Fin r) (Fin r) E) (φ : Matrix (Fin m) (Fin r) E →₀ ℂ)
    [DecidablePred fun X ↦ gramMatrix H X = β] : momentOrbitalMap H β φ = ∑ X ∈ φ.support with
    gramMatrix H X = β, φ X := by
  classical
  rw [momentOrbitalMap, Finsupp.lsum_apply, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  by_cases h : gramMatrix H X = β
  · simp [h]
  · simp [h]
/-- Whenever $\beta$ is not represented by $H$, `momentOrbitalMap H β φ = 0` for all $\varphi$. -/
theorem momentOrbitalMap_eq_zero_of_not_rep {H : Matrix (Fin m) (Fin m) E}
    {β : Matrix (Fin r) (Fin r) E} (hnot : ¬ IsRepresentedBy H β)
    (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) : momentOrbitalMap H β φ = 0 := by
  classical
  rw [momentOrbitalMap_eq_sum_filter]
  exact Finset.sum_eq_zero fun X hX ↦ absurd ⟨X, (Finset.mem_filter.mp hX).2⟩ hnot
/-- **Exact Local Whittaker--Fourier Orbital Formula**: $W_\beta(\lambda_V(\varphi)) =
\gamma_V |\mathrm{Herm}_r(E)| \sum_{X \in \Omega_\beta} \varphi(X)$. -/
theorem whittaker_rallisIntertwiner_orbital [Finite E]
    {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian) {β : Matrix (Fin r) (Fin r) E}
    (hβ : β.IsHermitian) {ψ : AddChar E ℂ} (hψ : IsStarTraceSeparating ψ) (γV : ℂ)
    (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) : whittakerFunctional ψ β (rallisIntertwiner H ψ γV φ) =
    γV * (Nat.card (hermitianAddSubgroup r E) : ℂ) * momentOrbitalMap H β φ := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ₁ φ₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, mul_add]
  | single X c =>
    classical
    rw [whittakerFunctional_apply, momentOrbitalMap_single]
    have hfactor :
        (∑ᶠ b : hermitianAddSubgroup r E,
            rallisIntertwiner H ψ γV (Finsupp.single X c) b * ψ (-Matrix.trace (β * b.1))) =
          (γV * c) * ∑ᶠ b : hermitianAddSubgroup r E,
            ψ (Matrix.trace (gramMatrix H X * b.1)) * ψ (-Matrix.trace (β * b.1)) := by
      rw [mul_finsum]
      refine finsum_congr fun b ↦ ?_
      rw [rallisIntertwiner_single]
      ring
    rw [hfactor, finsum_hermitian_trace_char_eq_ite hψ (isHermitian_gramMatrix hH X) hβ]
    by_cases hX : gramMatrix H X = β
    · simp only [hX, ↓reduceIte]
      ring
    · simp [hX]
/-- **Kudla--Rallis--Ichino Local Whittaker--Theta Support Vanishing Equivalence**: $W_\beta$
vanishes identically on $R_r(V_v)$ if and only if $\beta$ is not represented by $H$. -/
theorem whittaker_eq_zero_iff_not_rep [Finite E]
    {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian) {β : Matrix (Fin r) (Fin r) E}
    (hβ : β.IsHermitian) {ψ : AddChar E ℂ} (hψ : IsStarTraceSeparating ψ) {γV : ℂ} (hγ : γV ≠ 0)
    : (∀ Φ ∈ rallisSubmodule H ψ γV, whittakerFunctional ψ β Φ = 0) ↔ ¬ IsRepresentedBy H β := by
  constructor
  · intro hzero ⟨X₀, hX₀⟩
    let φ₀ : Matrix (Fin m) (Fin r) E →₀ ℂ := Finsupp.single X₀ 1
    have heval := hzero (rallisIntertwiner H ψ γV φ₀) ⟨φ₀, rfl⟩
    rw [whittaker_rallisIntertwiner_orbital hH hβ hψ γV φ₀,
      momentOrbitalMap_single_of_eq hX₀ 1, mul_one] at heval
    have hcard : (Nat.card (hermitianAddSubgroup r E) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)
    exact mul_ne_zero hγ hcard heval
  · intro hnot Φ ⟨φ, hφ⟩
    rw [← hφ, whittaker_rallisIntertwiner_orbital hH hβ hψ γV φ,
      momentOrbitalMap_eq_zero_of_not_rep hnot φ, mul_zero]
/-- Contrapositive nonvanishing equivalence: $\exists \Phi \in R_r(V_v), W_\beta(\Phi) \ne 0$
iff $\beta$ is represented by $(V_v, H)$. -/
theorem exists_whittaker_ne_zero_iff_rep [Finite E] {H : Matrix (Fin m) (Fin m) E}
    (hH : H.IsHermitian) {β : Matrix (Fin r) (Fin r) E} (hβ : β.IsHermitian) {ψ : AddChar E ℂ}
    (hψ : IsStarTraceSeparating ψ) {γV : ℂ} (hγ : γV ≠ 0) :
    (∃ Φ ∈ rallisSubmodule H ψ γV, whittakerFunctional ψ β Φ ≠ 0) ↔ IsRepresentedBy H β := by
  classical
  rw [← not_iff_not]
  push Not
  exact whittaker_eq_zero_iff_not_rep hH hβ hψ hγ
/-- Predicate that $\beta \in M_r(E)$ is Hermitian with invertible determinant. -/
def IsNondegenerateHermitian (β : Matrix (Fin r) (Fin r) E) : Prop := β.IsHermitian ∧ IsUnit
  β.det
/-- Predicate that $(\psi, \gamma_V)$ forms a nondegenerate Weil character-constant pair. -/
def IsWeilAdditiveKernel (ψ : AddChar E ℂ) (γV : ℂ) : Prop := IsStarTraceSeparating ψ ∧ γV ≠ 0
/-- Orbital evaluation of `whittakerFunctional` on `twistRallisIntertwiner L ψ`. -/
theorem whittaker_twistRallis_orbital [Finite E] {L : SiegelLeviTwist m r E}
    (hH : L.hermitianMatrix.IsHermitian) {β : Matrix (Fin r) (Fin r) E} (hβ : β.IsHermitian)
    {ψ : AddChar E ℂ} (hψ : IsStarTraceSeparating ψ) (φ : Matrix (Fin m) (Fin r) E →₀ ℂ) :
    whittakerFunctional ψ β (twistRallisIntertwiner L ψ φ) =
      L.weilConstant * (Nat.card (hermitianAddSubgroup r E) : ℂ) *
        momentOrbitalMap L.hermitianMatrix β φ :=
  whittaker_rallisIntertwiner_orbital hH hβ hψ L.weilConstant φ
end WhittakerOrbital
/-- Pure-data local theta--Whittaker pairing record collecting `gramForm`, `fourierTarget`,
`additiveChar`, and `weilFactor`. -/
structure ThetaWhittakerPairing (m r : ℕ) (E : Type*) [CommRing E] [StarRing E] where
  /-- Underlying $m \times m$ Hermitian form matrix $H$ on $V_v = E^m$. -/
  gramForm : Matrix (Fin m) (Fin m) E
  /-- Target $r \times r$ Hermitian Fourier coefficient matrix $\beta$. -/
  fourierTarget : Matrix (Fin r) (Fin r) E
  /-- Trace-separating additive character $\psi_v \circ \mathrm{Tr}_{E/F}$. -/
  additiveChar : AddChar E ℂ
  /-- Local eight-root Weil constant $\gamma_V$. -/
  weilFactor : ℂ
section ThetaPairingAPI
variable {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
/-- Extensionality for `ThetaWhittakerPairing`. -/
@[scoped ext] theorem thetaWhittakerPairing_ext {P₁ P₂ : ThetaWhittakerPairing m r E}
    (hH : P₁.gramForm = P₂.gramForm) (hβ : P₁.fourierTarget = P₂.fourierTarget)
    (hψ : P₁.additiveChar = P₂.additiveChar) (hγ : P₁.weilFactor = P₂.weilFactor) : P₁ = P₂ :=
  match P₁, P₂, hH, hβ, hψ, hγ with | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
/-- Nondegenerate Hermitian Fourier target paired with an admissible Weil additive kernel. -/
def IsRegularFourierKernel (P : ThetaWhittakerPairing m r E) : Prop :=
  IsNondegenerateHermitian P.fourierTarget ∧ IsWeilAdditiveKernel P.additiveChar P.weilFactor
/-- Critical-range nondegenerate Kudla--Rallis--Ichino hypothesis on `ThetaWhittakerPairing`. -/
def IsCriticalThetaPairing (P : ThetaWhittakerPairing m r E) : Prop :=
  1 ≤ r ∧ r ≤ m ∧ P.gramForm.IsHermitian ∧ IsRegularFourierKernel P
/-- Critical-range Kudla--Rallis--Ichino equivalence on an admissible `ThetaWhittakerPairing`. -/
theorem pairing_whittaker_eq_zero_iff [Finite E]
    {P : ThetaWhittakerPairing m r E} (hP : IsCriticalThetaPairing P) :
    (∀ Φ ∈ rallisSubmodule P.gramForm P.additiveChar P.weilFactor, whittakerFunctional
      P.additiveChar P.fourierTarget Φ = 0) ↔ ¬ IsRepresentedBy P.gramForm P.fourierTarget :=
  whittaker_eq_zero_iff_not_rep
    hP.2.2.1 hP.2.2.2.1.1 hP.2.2.2.2.1 hP.2.2.2.2.2
/-- Structural consequences of representation for a critical `ThetaWhittakerPairing`. -/
theorem pairing_critical_consequences [Finite E] [Nontrivial E]
    {P : ThetaWhittakerPairing m r E} (hP : IsCriticalThetaPairing P)
    (hrep : IsRepresentedBy P.gramForm P.fourierTarget) : 0 ≤ (criticalExponent m r).re ∧ 1 <
    Nat.card (hermitianAddSubgroup r E) ∧
    (∃ Φ ∈ rallisSubmodule P.gramForm P.additiveChar P.weilFactor, whittakerFunctional
      P.additiveChar P.fourierTarget Φ ≠ 0)
    ∧ ∃ X₀ ∈ momentFiber P.gramForm P.fourierTarget, gramProjection P.gramForm P.fourierTarget X₀
    * gramProjection P.gramForm P.fourierTarget X₀ = gramProjection P.gramForm P.fourierTarget X₀
    := by
  refine ⟨(criticalExponent_re_nonneg_iff m r).mpr hP.2.1,
    one_lt_card_hermitianAddSubgroup hP.1 hP.2.2.2.2.1,
    (exists_whittaker_ne_zero_iff_rep
      hP.2.2.1 hP.2.2.2.1.1 hP.2.2.2.2.1 hP.2.2.2.2.2).mpr hrep, ?_⟩
  rcases hrep with ⟨X₀, hX₀⟩
  exact ⟨X₀, hX₀, gramProjection_idem hP.2.2.2.1.2 hX₀⟩
end ThetaPairingAPI
/-! ### Section 6: Rank Obstructions, Congruence Invariance, and Anisotropic Dichotomy -/
/-- Standard $2 \times 2$ split hyperbolic plane Hermitian matrix $\mathcal{H} =
\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def hyperbolicPlane (E : Type*) [Zero E] [One E] : Matrix (Fin 2) (Fin 2) E := Matrix.of fun i j
  ↦ if i = j then 0 else 1
/-- Determinant of the $2 \times 2$ split hyperbolic plane matrix equals $-1$. -/
theorem det_hyperbolicPlane {E : Type*} [CommRing E] : (hyperbolicPlane E).det = -1 := by
  rw [Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  simp [hyperbolicPlane, h01, h10]
section CorollariesAndDichotomy
variable {m r : ℕ} {E : Type*} [CommRing E] [StarRing E]
/-- **Rank-Obstruction Vanishing Corollary**: if $m < r$ and $\beta \in \mathrm{Herm}_r(E)$ is
nondegenerate, then $W_\beta$ vanishes identically on $R_r(V_v)$. -/
theorem whittaker_eq_zero_of_lt_of_isUnit_det [Finite E] [Nontrivial E] (hmr : m < r)
    {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian) {β : Matrix (Fin r) (Fin r) E}
    (hβ : IsNondegenerateHermitian β) {ψ : AddChar E ℂ} (hψ : IsStarTraceSeparating ψ) (γV : ℂ) :
    ∀ Φ ∈ rallisSubmodule H ψ γV, whittakerFunctional ψ β Φ = 0 := by
  intro Φ ⟨φ, hφ⟩
  rw [← hφ, whittaker_rallisIntertwiner_orbital hH hβ.1 hψ γV φ,
    momentOrbitalMap_eq_zero_of_not_rep
      (not_isRepresentedBy_of_lt_isUnit_det hmr H hβ.2) φ, mul_zero]
/-- **Form-Rank Vanishing Corollary** over a finite field $K$: if $\mathrm{rank}(H) < r$ and
$\beta$ is nondegenerate Hermitian, then $W_\beta \equiv 0$ on $R_r(V_v)$. -/
theorem whittaker_eq_zero_of_rank_lt {K : Type*} [Field K] [StarRing K] [Finite K]
    {H : Matrix (Fin m) (Fin m) K} (hH : H.IsHermitian) (hrank : H.rank < r)
    {β : Matrix (Fin r) (Fin r) K} (hβ : IsNondegenerateHermitian β) {ψ : AddChar K ℂ}
    (hψ : IsStarTraceSeparating ψ) (γV : ℂ) : ∀ Φ ∈ rallisSubmodule H ψ γV, whittakerFunctional ψ
    β Φ = 0 := by
  intro Φ ⟨φ, hφ⟩
  rw [← hφ, whittaker_rallisIntertwiner_orbital hH hβ.1 hψ γV φ,
    momentOrbitalMap_eq_zero_of_not_rep
      (not_isRepresentedBy_of_rank_lt hrank hβ.2) φ, mul_zero]
/-- Nondegeneracy of Hermitian matrices is preserved under invertible congruence. -/
theorem isNondegenerateHermitian_congr {β A : Matrix (Fin r) (Fin r) E}
    (hβ : IsNondegenerateHermitian β) (hA : IsUnit A.det) : IsNondegenerateHermitian (Aᴴ * β * A)
    := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hβ.1.eq, Matrix.mul_assoc]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    exact (hA.star.mul hβ.2).mul hA
/-- **$\mathrm{GL}_r(E)$-Congruence Invariance of Whittaker Support Vanishing**. -/
theorem whittaker_forall_eq_zero_congr_iff [Finite E] {H : Matrix (Fin m) (Fin m) E}
    (hH : H.IsHermitian) {β A : Matrix (Fin r) (Fin r) E} (hβ : β.IsHermitian)
    (hA : IsUnit A.det) {ψ : AddChar E ℂ} (hψ : IsStarTraceSeparating ψ) {γV : ℂ} (hγ : γV ≠ 0) :
    (∀ Φ ∈ rallisSubmodule H ψ γV, whittakerFunctional ψ (Aᴴ * β * A) Φ = 0) ↔
    (∀ Φ ∈ rallisSubmodule H ψ γV, whittakerFunctional ψ β Φ = 0) := by
  have hβA : (Aᴴ * β * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hβ.eq, Matrix.mul_assoc]
  rw [whittaker_eq_zero_iff_not_rep hH hβA hψ hγ,
    whittaker_eq_zero_iff_not_rep hH hβ hψ hγ,
    isRepresentedBy_congr_iff_isUnit_det H β hA]
/-- **Isometric Form-Equivalence Invariance of Whittaker Support Vanishing**. -/
theorem whittaker_eq_zero_form_congr_iff [Finite E] {H₁ H₂ g : Matrix (Fin m) (Fin m) E}
    (hH₁ : H₁.IsHermitian) (hg : gramMatrix H₁ g = H₂) (hdet : IsUnit g.det)
    {β : Matrix (Fin r) (Fin r) E} (hβ : β.IsHermitian) {ψ : AddChar E ℂ}
    (hψ : IsStarTraceSeparating ψ) {γV : ℂ} (hγ : γV ≠ 0) :
    (∀ Φ ∈ rallisSubmodule H₂ ψ γV, whittakerFunctional ψ β Φ = 0) ↔
    (∀ Φ ∈ rallisSubmodule H₁ ψ γV, whittakerFunctional ψ β Φ = 0) := by
  have hH₂ : H₂.IsHermitian := hg ▸ isHermitian_gramMatrix hH₁ g
  rw [whittaker_eq_zero_iff_not_rep hH₂ hβ hψ hγ,
    whittaker_eq_zero_iff_not_rep hH₁ hβ hψ hγ,
    isRepresentedBy_iff_of_form_congr hg hdet β]
/-- Predicate that a Hermitian form $H \in M_m(E)$ is anisotropic: $H^\mathsf{H} = H$ and
$v^\mathsf{H} H v = 0 \implies v = 0$ for every $v \in E^m$. -/
def IsAnisotropicHermitian (H : Matrix (Fin m) (Fin m) E) : Prop := H.IsHermitian ∧ ∀ v : Fin m →
  E, star v ⬝ᵥ (H *ᵥ v) = 0 → v = 0
private theorem gramMatrix_diag_eq_dotProduct (H : Matrix (Fin m) (Fin m) E)
    (X : Matrix (Fin m) (Fin r) E) (a : Fin r) : gramMatrix H X a a = star (fun i ↦ X i a) ⬝ᵥ
    (H *ᵥ fun i ↦ X i a) := by
  rw [gramMatrix_apply]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Null moment fiber $\Omega_0 = \{0\}$ for an anisotropic Hermitian form $H$. -/
theorem momentFiber_zero_of_isAnisotropic {H : Matrix (Fin m) (Fin m) E}
    (hH : IsAnisotropicHermitian H) : momentFiber H (0 : Matrix (Fin r) (Fin r) E) = {0} := by
  ext X
  rw [mem_momentFiber_iff, Set.mem_singleton_iff]
  refine ⟨fun hX ↦ Matrix.ext fun i a ↦ ?_, fun h ↦ h ▸ gramMatrix_zero_right H⟩
  have hdiag : gramMatrix H X a a = 0 := by rw [hX, Matrix.zero_apply]
  rw [gramMatrix_diag_eq_dotProduct] at hdiag
  exact congr_fun (hH.2 (fun k ↦ X k a) hdiag) i
/-- The split hyperbolic plane matrix $\mathcal{H}$ is Hermitian. -/
theorem isHermitian_hyperbolicPlane : (hyperbolicPlane E).IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [hyperbolicPlane]
  · simp [hyperbolicPlane, hij, Ne.symm hij]
/-- The $2 \times 2$ split hyperbolic plane matrix is nondegenerate Hermitian. -/
theorem isNondegHermitian_hyperbolicPlane : IsNondegenerateHermitian (hyperbolicPlane E)
    := ⟨isHermitian_hyperbolicPlane, det_hyperbolicPlane (E := E) ▸ isUnit_one.neg⟩
/-- **Anisotropic Dichotomy at $r = 2$**: no anisotropic Hermitian form $(V, H)$ over a
nontrivial commutative ring represents the split hyperbolic plane $\mathcal{H}$. -/
theorem not_rep_hyperbolic_of_isAnisotropic [Nontrivial E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsAnisotropicHermitian H) : ¬ IsRepresentedBy H
    (hyperbolicPlane E) := by
  rintro ⟨X, hX⟩
  have h00 : gramMatrix H X 0 0 = 0 := by simp [hX, hyperbolicPlane]
  rw [gramMatrix_diag_eq_dotProduct] at h00
  have hcol0 : (fun i ↦ X i 0) = 0 := hH.2 (fun i ↦ X i 0) h00
  have h01 : gramMatrix H X 0 1 = 0 := by
    rw [gramMatrix_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [congr_fun hcol0 i]
  have hne : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  have h01_one : gramMatrix H X 0 1 = 1 := by simp [hX, hyperbolicPlane, hne]
  exact zero_ne_one (h01 ▸ h01_one)
/-- **Anisotropic Whittaker Vanishing at $r = 2$**: for every anisotropic $(V_v, H)$,
$W_{\mathcal{H}}$ vanishes identically on $R_2(V_v)$. -/
theorem whittaker_hyperbolic_of_anisotropic [Finite E] [Nontrivial E]
    {H : Matrix (Fin m) (Fin m) E} (hH : IsAnisotropicHermitian H) {ψ : AddChar E ℂ}
    (hψ : IsStarTraceSeparating ψ) (γV : ℂ) : ∀ Φ ∈ rallisSubmodule H ψ γV, whittakerFunctional ψ
    (hyperbolicPlane E) Φ = 0 := by
  intro Φ ⟨φ, hφ⟩
  rw [← hφ, whittaker_rallisIntertwiner_orbital hH.1 isHermitian_hyperbolicPlane hψ
    γV φ, momentOrbitalMap_eq_zero_of_not_rep
    (not_rep_hyperbolic_of_isAnisotropic hH) φ, mul_zero]
/-- On $H = \mathcal{H}$ itself, $W_{\mathcal{H}}$ is nonvanishing on $R_2(\mathcal{H})$. -/
theorem exists_whittaker_hyperbolic_ne_zero [Finite E] {ψ : AddChar E ℂ}
    (hψ : IsStarTraceSeparating ψ) {γV : ℂ} (hγ : γV ≠ 0) : ∃ Φ ∈ rallisSubmodule
    (hyperbolicPlane E) ψ γV, whittakerFunctional ψ (hyperbolicPlane E) Φ ≠ 0 := by
  rw [exists_whittaker_ne_zero_iff_rep
    isHermitian_hyperbolicPlane isHermitian_hyperbolicPlane hψ hγ]
  exact ⟨1, gramMatrix_one_right (hyperbolicPlane E)⟩
end CorollariesAndDichotomy
/-! ### Section 7: Concrete Ground Producers and Sharpness Counterexamples -/
section GroundProducersAndSharpness
/-- Scoped finiteness instance for quadratic algebras over a finite base type. -/
scoped instance instFiniteQuadraticAlgebra {R : Type*} [Finite R] {a b : R} :
    Finite (QuadraticAlgebra R a b) := Finite.of_equiv (R × R) (QuadraticAlgebra.equivProd a b).symm
/-- Positive trace additive character on $\mathbb{F}_9 = (\mathbb{Z}/3\mathbb{Z})[\omega]/
(\omega^2 + 1)$. -/
noncomputable def quadThreeAddCharPos : AddChar (QuadraticAlgebra (ZMod 3) (-1) 0) ℂ where
  toFun z := ZMod.stdAddChar z.re
  map_zero_eq_one' := by simp
  map_add_eq_mul' z₁ z₂ := by simp [AddChar.map_add_eq_mul]
/-- Negative trace additive character on $\mathbb{F}_9 = (\mathbb{Z}/3\mathbb{Z})[\omega]/
(\omega^2 + 1)$. -/
noncomputable def quadThreeAddCharNeg : AddChar (QuadraticAlgebra (ZMod 3) (-1) 0) ℂ where
  toFun z := ZMod.stdAddChar (-z.re)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z₁ z₂ := by
    change ZMod.stdAddChar (-(z₁.re + z₂.re)) = _
    rw [neg_add, AddChar.map_add_eq_mul]
private theorem isStarTraceSeparating_of_re {N : ℕ} (h2 : ∀ x : ZMod N, (2 : ZMod N) * x = 0 →
    x = 0) {ψ : AddChar (QuadraticAlgebra (ZMod N) (-1) 0) ℂ}
    (hψ : ∀ z : QuadraticAlgebra (ZMod N) (-1) 0, ψ z = 1 → z.re = 0) :
    IsStarTraceSeparating ψ := fun a ha ↦ by
  have htr : ∀ z : QuadraticAlgebra (ZMod N) (-1) 0,
      (star a * z + a * star z).re = 2 * (a.re * z.re + a.im * z.im) := fun z ↦ by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star]
    ring
  have h1 := hψ _ (ha 1)
  have hω := hψ _ (ha QuadraticAlgebra.omega)
  rw [htr] at h1 hω
  simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega,
    QuadraticAlgebra.im_omega, mul_one, mul_zero, add_zero, zero_add] at h1 hω
  exact QuadraticAlgebra.ext (h2 a.re h1) (h2 a.im hω)
private theorem two_mul_eq_zero_zmod_three (x : ZMod 3) (hx : (2 : ZMod 3) * x = 0) : x = 0 := by
  calc x = (3 : ZMod 3) * x - (2 : ZMod 3) * x := by ring
    _ = 0 := by rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, hx, sub_zero]
private theorem two_mul_eq_zero_zmod_nine (x : ZMod 9) (hx : (2 : ZMod 9) * x = 0) : x = 0 := by
  calc x = 5 * ((2 : ZMod 9) * x) - (9 : ZMod 9) * x := by ring
    _ = 0 := by rw [hx, show (9 : ZMod 9) = 0 from rfl, mul_zero, zero_mul, sub_zero]
/-- Trace-separation verification for `quadThreeAddCharPos` on $\mathbb{F}_9$. -/
theorem isStarTraceSep_quadThreePos : IsStarTraceSeparating quadThreeAddCharPos :=
  isStarTraceSeparating_of_re two_mul_eq_zero_zmod_three fun _ hz ↦
    ZMod.injective_stdAddChar (hz.trans (ZMod.stdAddChar (N := 3)).map_zero_eq_one.symm)
/-- Trace-separation verification for `quadThreeAddCharNeg` on $\mathbb{F}_9$. -/
theorem isStarTraceSep_quadThreeNeg : IsStarTraceSeparating quadThreeAddCharNeg :=
  isStarTraceSeparating_of_re two_mul_eq_zero_zmod_three fun _ hz ↦ neg_eq_zero.mp <|
    ZMod.injective_stdAddChar (hz.trans (ZMod.stdAddChar (N := 3)).map_zero_eq_one.symm)
/-- Distinctness of `quadThreeAddCharPos` and `quadThreeAddCharNeg`. -/
theorem quadThreePos_ne_quadThreeNeg : quadThreeAddCharPos ≠ quadThreeAddCharNeg :=
  fun heq ↦ absurd (show (1 : ℕ) = 2 from congr_arg ZMod.val (ZMod.injective_stdAddChar
    (congr_fun (congr_arg DFunLike.coe heq) 1))) (by omega)
/-- Ground `IsWeilAdditiveKernel` verification on both distinct $\mathbb{F}_9$ characters. -/
theorem isWeilAdditiveKernel_quadThreePos : IsWeilAdditiveKernel quadThreeAddCharPos Complex.I ∧
      IsWeilAdditiveKernel quadThreeAddCharNeg (2 * Complex.I) :=
  ⟨⟨isStarTraceSep_quadThreePos, Complex.I_ne_zero⟩,
    ⟨isStarTraceSep_quadThreeNeg, mul_ne_zero two_ne_zero Complex.I_ne_zero⟩⟩
private theorem isUnit_omega_quadThree :
    IsUnit (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 3) (-1) 0) :=
  IsUnit.of_mul_eq_one (-QuadraticAlgebra.omega) (QuadraticAlgebra.ext rfl rfl)
private theorem isUnit_two_quadThree : IsUnit (2 : QuadraticAlgebra (ZMod 3) (-1) 0) :=
  IsUnit.of_mul_eq_one 2 (QuadraticAlgebra.ext rfl rfl)
private theorem mat2_quad_eq {N : ℕ}
    {A B : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod N) (-1) 0)}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B :=
  Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩,
    Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩)
private theorem gram2_fin2_eq (H X B : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0))
    (h : ∀ a b : Fin 2, (star (X 0 a) * H 0 0 * X 0 b + star (X 0 a) * H 0 1 * X 1 b) +
      (star (X 1 a) * H 1 0 * X 0 b + star (X 1 a) * H 1 1 * X 1 b) = B a b) : gramMatrix H X = B :=
  Matrix.ext fun a b ↦ (gramMatrix_apply H X a b).trans (by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    exact h a b)
private theorem gram2_fin3_eq (H : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra (ZMod 3) (-1) 0))
    (X : Matrix (Fin 3) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0))
    (B : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0))
    (h : ∀ a b : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3, star (X i a) * H i j * X j b = B a b) :
    gramMatrix H X = B :=
  Matrix.ext fun a b ↦ (gramMatrix_apply H X a b).trans (h a b)
private theorem isNondegenerateHermitian_diag_one_neg_one {E : Type*} [CommRing E] [StarRing E] :
    IsNondegenerateHermitian (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) E) := by
  refine ⟨Matrix.ext fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp
      · simp
    · simp [hij, Ne.symm hij]
  · simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul]
    exact isUnit_one.neg
/-- Non-diagonal ground `SiegelLeviTwist` producer at $(r, m) = (2, 2)$ over $\mathbb{F}_9$. -/
def siegelLeviRankTwoSplit : SiegelLeviTwist 2 2 (QuadraticAlgebra (ZMod 3) (-1) 0) :=
  ⟨Matrix.of ![![1, QuadraticAlgebra.omega], ![-QuadraticAlgebra.omega, -1]],
    Matrix.of ![![1, QuadraticAlgebra.omega], ![0, 2]], 3, -1, Complex.I⟩
/-- Non-diagonal ground `SiegelLeviTwist` producer at $(r, m) = (2, 3)$ over $\mathbb{F}_9$. -/
def siegelLeviRankTwoDimThree : SiegelLeviTwist 3 2 (QuadraticAlgebra (ZMod 3) (-1) 0) :=
  ⟨Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]],
    Matrix.of ![![QuadraticAlgebra.omega, 1], ![0, -1]], 9, -Complex.I, 1 + Complex.I⟩
/-- Ground regularity verification for `siegelLeviRankTwoSplit` at $(r, m) = (2, 2)$. -/
theorem isRegular_siegelLeviRankTwoSplit :
    IsRegularSiegelLevi siegelLeviRankTwoSplit := by
  refine ⟨by omega, by omega, ?_, by norm_num [siegelLeviRankTwoSplit], Complex.I_ne_zero⟩
  simp only [siegelLeviRankTwoSplit, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, sub_zero, one_mul]
  exact isUnit_two_quadThree
/-- Ground regularity verification for `siegelLeviRankTwoDimThree` at $(r, m) = (2, 3)$. -/
theorem isRegular_siegelLeviRankTwoDimThree :
    IsRegularSiegelLevi siegelLeviRankTwoDimThree ∧
      IsPositiveWeilLevi siegelLeviRankTwoSplit := by
  have h1i : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦
    one_ne_zero (α := ℝ) (by simpa using congr_arg Complex.re h)
  refine ⟨⟨by omega, by omega, ?_, by norm_num [siegelLeviRankTwoDimThree], h1i⟩,
    by norm_num [siegelLeviRankTwoSplit], Complex.I_ne_zero⟩
  simp only [siegelLeviRankTwoDimThree, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, sub_zero]
  exact isUnit_omega_quadThree.mul isUnit_one.neg
/-- Critical principal-series factor evaluations on both rank-$2$ `SiegelLeviTwist` witnesses. -/
theorem siegelPrincipal_rankTwo_pair :
    siegelPrincipalFactor siegelLeviRankTwoSplit (criticalExponent 2 2) = -3 ∧
      siegelPrincipalFactor siegelLeviRankTwoDimThree (criticalExponent 3 2) =
        weilLeviFactor siegelLeviRankTwoDimThree :=
  ⟨by rw [siegelPrincipal_critical_eq_weilLevi]
      norm_num [weilLeviFactor, siegelLeviRankTwoSplit],
    siegelPrincipal_critical_eq_weilLevi siegelLeviRankTwoDimThree⟩
/-- Non-diagonal ground `WeilSchwartzSection` producer at $(r, m) = (2, 2)$ over $\mathbb{F}_9$. -/
noncomputable def weilSectionRankTwoSplit :
    WeilSchwartzSection 2 2 (QuadraticAlgebra (ZMod 3) (-1) 0) :=
  ⟨Finsupp.single (Matrix.of ![![1, QuadraticAlgebra.omega], ![0, 1]]) 2 +
    Finsupp.single (Matrix.of ![![0, 1], ![1, 0]]) (-1),
    Matrix.of ![![1, QuadraticAlgebra.omega], ![0, 1]],
    Matrix.of ![![1, QuadraticAlgebra.omega], ![-QuadraticAlgebra.omega, -1]]⟩
/-- Non-diagonal ground `WeilSchwartzSection` producer at $(r, m) = (2, 3)$ over $\mathbb{F}_9$. -/
noncomputable def weilSectionRankTwoDimThree :
    WeilSchwartzSection 3 2 (QuadraticAlgebra (ZMod 3) (-1) 0) :=
  ⟨Finsupp.single (Matrix.of ![![1, 0], ![0, 1], ![QuadraticAlgebra.omega, 0]]) 3 +
    Finsupp.single (Matrix.of ![![0, 1], ![1, 0], ![0, 1]]) 1,
    Matrix.of ![![1, 0], ![0, 1], ![QuadraticAlgebra.omega, 0]],
    hyperbolicPlane (QuadraticAlgebra (ZMod 3) (-1) 0)⟩
/-- Verification of `IsSupportedWeilSection` on `weilSectionRankTwoSplit`. -/
theorem isSupported_weilSectionSplit :
    IsSupportedWeilSection weilSectionRankTwoSplit := by
  refine ⟨Finsupp.mem_support_iff.mpr ?_, mat2_quad_eq rfl rfl rfl rfl⟩
  dsimp only [weilSectionRankTwoSplit]
  have hne : (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2)
      (QuadraticAlgebra (ZMod 3) (-1) 0)) ≠ Matrix.of ![![1, QuadraticAlgebra.omega], ![0, 1]] :=
    fun h ↦ absurd (congr_arg (fun M ↦ (M 0 0).re.val) h : (0 : ℕ) = 1) (by omega)
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply]
  simp [hne]
/-- Verification of `IsSupportedWeilSection` on `weilSectionRankTwoDimThree`. -/
theorem isSupported_weilSectionDimThree :
    IsSupportedWeilSection weilSectionRankTwoDimThree := by
  refine ⟨Finsupp.mem_support_iff.mpr ?_, isHermitian_hyperbolicPlane⟩
  dsimp only [weilSectionRankTwoDimThree]
  have hne : (Matrix.of ![![0, 1], ![1, 0], ![0, 1]] : Matrix (Fin 3) (Fin 2)
      (QuadraticAlgebra (ZMod 3) (-1) 0)) ≠ Matrix.of ![![1, 0], ![0, 1],
      ![QuadraticAlgebra.omega, 0]] :=
    fun h ↦ absurd (congr_arg (fun M ↦ (M 0 0).re.val) h : (0 : ℕ) = 1) (by omega)
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply]
  simp [hne]
/-- Explicit non-diagonal `sectionBaseGram` evaluations at $(r, m) = (2, 2)$ and $(2, 3)$. -/
theorem sectionBaseGram_rankTwo_pair :
    sectionBaseGram 1 weilSectionRankTwoSplit =
      Matrix.of ![![1, QuadraticAlgebra.omega], ![-QuadraticAlgebra.omega, 2]] ∧
    sectionBaseGram siegelLeviRankTwoDimThree.hermitianMatrix weilSectionRankTwoDimThree =
      Matrix.of ![![-1, 1], ![1, 0]] :=
  ⟨gram2_fin2_eq _ _ _ (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩,
      Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩),
    gram2_fin3_eq _ _ _ (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
      ⟨by simp [Fin.sum_univ_three, siegelLeviRankTwoDimThree, weilSectionRankTwoDimThree]
          rfl,
       by simp [Fin.sum_univ_three, siegelLeviRankTwoDimThree, weilSectionRankTwoDimThree]⟩,
      Fin.forall_fin_two.mpr
      ⟨by simp [Fin.sum_univ_three, siegelLeviRankTwoDimThree, weilSectionRankTwoDimThree],
       by simp [Fin.sum_univ_three, siegelLeviRankTwoDimThree, weilSectionRankTwoDimThree]⟩⟩)⟩
/-- Non-diagonal ground `ThetaWhittakerPairing` at $(r, m) = (2, 2)$ over $\mathbb{F}_9$. -/
noncomputable def thetaPairingRankTwoSplit :
    ThetaWhittakerPairing 2 2 (QuadraticAlgebra (ZMod 3) (-1) 0) :=
  ⟨hyperbolicPlane (QuadraticAlgebra (ZMod 3) (-1) 0),
    Matrix.of ![![2, QuadraticAlgebra.omega], ![-QuadraticAlgebra.omega, 0]],
    quadThreeAddCharPos, Complex.I⟩
/-- Non-diagonal ground `ThetaWhittakerPairing` at $(r, m) = (2, 3)$ over $\mathbb{F}_9$. -/
noncomputable def thetaPairingRankTwoDimThree :
    ThetaWhittakerPairing 3 2 (QuadraticAlgebra (ZMod 3) (-1) 0) :=
  ⟨Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, -1]],
    hyperbolicPlane (QuadraticAlgebra (ZMod 3) (-1) 0), quadThreeAddCharNeg, 2 * Complex.I⟩
/-- Ground criticality and Whittaker nonvanishing theorem for `thetaPairingRankTwoSplit`. -/
theorem isCritical_thetaPairingSplit : IsCriticalThetaPairing
    thetaPairingRankTwoSplit ∧ IsRegularFourierKernel thetaPairingRankTwoSplit ∧
    ∃ Φ ∈ rallisSubmodule thetaPairingRankTwoSplit.gramForm
    thetaPairingRankTwoSplit.additiveChar thetaPairingRankTwoSplit.weilFactor,
    whittakerFunctional thetaPairingRankTwoSplit.additiveChar
    thetaPairingRankTwoSplit.fourierTarget Φ ≠ 0 := by
  have htarget : IsNondegenerateHermitian thetaPairingRankTwoSplit.fourierTarget :=
    ⟨mat2_quad_eq rfl rfl rfl rfl, (show thetaPairingRankTwoSplit.fourierTarget.det = -1 by
      simp only [thetaPairingRankTwoSplit, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl) ▸ isUnit_one.neg⟩
  have hcrit : IsCriticalThetaPairing thetaPairingRankTwoSplit :=
    ⟨by omega, by omega, isHermitian_hyperbolicPlane, htarget, isWeilAdditiveKernel_quadThreePos.1⟩
  refine ⟨hcrit, hcrit.2.2.2, (exists_whittaker_ne_zero_iff_rep hcrit.2.2.1 hcrit.2.2.2.1.1
    hcrit.2.2.2.2.1 hcrit.2.2.2.2.2).mpr ⟨Matrix.of ![![1, QuadraticAlgebra.omega], ![1, 0]],
      gram2_fin2_eq _ _ _ (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩,
        Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)⟩⟩
/-- Ground criticality and Whittaker nonvanishing theorem for `thetaPairingRankTwoDimThree`. -/
theorem isCritical_thetaPairingDimThree : IsCriticalThetaPairing
    thetaPairingRankTwoDimThree ∧ ∃ Φ ∈ rallisSubmodule thetaPairingRankTwoDimThree.gramForm
    thetaPairingRankTwoDimThree.additiveChar thetaPairingRankTwoDimThree.weilFactor,
    whittakerFunctional thetaPairingRankTwoDimThree.additiveChar
    thetaPairingRankTwoDimThree.fourierTarget Φ ≠ 0 := by
  have hgram : thetaPairingRankTwoDimThree.gramForm.IsHermitian :=
    Matrix.ext (Fin.forall_fin_succ.mpr ⟨Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr
      ⟨rfl, Fin.forall_fin_one.mpr rfl⟩⟩, Fin.forall_fin_succ.mpr ⟨Fin.forall_fin_succ.mpr ⟨rfl,
      Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_one.mpr rfl⟩⟩, Fin.forall_fin_one.mpr
      (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_one.mpr rfl⟩⟩)⟩⟩)
  have hcrit : IsCriticalThetaPairing thetaPairingRankTwoDimThree :=
    ⟨by omega, by omega, hgram, isNondegHermitian_hyperbolicPlane,
      isWeilAdditiveKernel_quadThreePos.2⟩
  refine ⟨hcrit, (exists_whittaker_ne_zero_iff_rep hcrit.2.2.1 hcrit.2.2.2.1.1
    hcrit.2.2.2.2.1 hcrit.2.2.2.2.2).mpr ⟨Matrix.of ![![1, 0], ![0, 1], ![0, 0]],
      gram2_fin3_eq _ _ _ (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
        ⟨by simp [Fin.sum_univ_three, thetaPairingRankTwoDimThree, hyperbolicPlane],
         by simp [Fin.sum_univ_three, thetaPairingRankTwoDimThree, hyperbolicPlane]⟩,
        Fin.forall_fin_two.mpr
        ⟨by simp [Fin.sum_univ_three, thetaPairingRankTwoDimThree, hyperbolicPlane],
         by simp [Fin.sum_univ_three, thetaPairingRankTwoDimThree, hyperbolicPlane]⟩⟩)⟩⟩
/-- Ground $(r, m) = (2, 3)$ nonvanishing theorem and two distinct $U(2)$ isometries. -/
theorem ground_rank_two_dim_three_whittaker :
    IsHermitianIsometry (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0))
      (hyperbolicPlane (QuadraticAlgebra (ZMod 3) (-1) 0)) ∧
    IsHermitianIsometry (hyperbolicPlane (QuadraticAlgebra (ZMod 3) (-1) 0))
      (Matrix.of ![![1, QuadraticAlgebra.omega], ![0, 1]]) ∧ ∃ Φ ∈ rallisSubmodule
      (1 : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra (ZMod 3) (-1) 0)) quadThreeAddCharPos 1,
      whittakerFunctional quadThreeAddCharPos
        (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0)) Φ ≠ 0 := by
  refine ⟨gram2_fin2_eq _ _ _ (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩,
      Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩),
    gram2_fin2_eq _ _ _ (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩,
      Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩), ?_⟩
  rw [exists_whittaker_ne_zero_iff_rep Matrix.isHermitian_one Matrix.isHermitian_one
    isStarTraceSep_quadThreePos one_ne_zero]
  exact ⟨rectEmbed _ (by omega : 2 ≤ 3), gramMatrix_one_rectEmbed (by omega : 2 ≤ 3)⟩
/-- **Sharpness of `IsUnit β.det` when $m < r$**: at $(r, m) = (3, 2)$ over $\mathbb{F}_9$,
singular $\beta = 0$ has $W_0 \not\equiv 0$ on $R_3(I_2)$ while nonsingular $\beta = I_3$ has
$W_{I_3} \equiv 0$. -/
theorem sharpness_singular_vs_unit_when_lt : ¬ IsUnit
    (0 : Matrix (Fin 3) (Fin 3) (QuadraticAlgebra (ZMod 3) (-1) 0)).det ∧
    (∃ Φ ∈ rallisSubmodule (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0))
      quadThreeAddCharPos 1, whittakerFunctional quadThreeAddCharPos (0 : Matrix (Fin 3) (Fin 3)
      (QuadraticAlgebra (ZMod 3) (-1) 0)) Φ ≠ 0) ∧
    (∀ Φ ∈ rallisSubmodule (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0))
      quadThreeAddCharPos 1, whittakerFunctional quadThreeAddCharPos (1 : Matrix (Fin 3) (Fin 3)
      (QuadraticAlgebra (ZMod 3) (-1) 0)) Φ = 0) := by
  refine ⟨by simp, ?_, whittaker_eq_zero_of_lt_of_isUnit_det (by omega : 2 < 3)
    Matrix.isHermitian_one ⟨Matrix.isHermitian_one, by simp⟩
    isStarTraceSep_quadThreePos 1⟩
  rw [exists_whittaker_ne_zero_iff_rep Matrix.isHermitian_one Matrix.isHermitian_zero
    isStarTraceSep_quadThreePos one_ne_zero]
  exact isRepresentedBy_zero 1
/-- Trace additive character on $(\mathbb{Z}/9\mathbb{Z})[\omega]/(\omega^2 + 1)$. -/
noncomputable def unramifiedModNineAddChar : AddChar (QuadraticAlgebra (ZMod 9) (-1) 0) ℂ where
  toFun z := ZMod.stdAddChar z.re
  map_zero_eq_one' := by simp
  map_add_eq_mul' z₁ z₂ := by simp [AddChar.map_add_eq_mul]
private theorem isStarTraceSeparating_unramifiedModNineAddChar :
    IsStarTraceSeparating unramifiedModNineAddChar :=
  isStarTraceSeparating_of_re two_mul_eq_zero_zmod_nine fun _ hz ↦
    ZMod.injective_stdAddChar (hz.trans (ZMod.stdAddChar (N := 9)).map_zero_eq_one.symm)
private theorem zmod_three_sq (x : ZMod 3) : x = 0 ∨ x * x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
private theorem zmod_three_sq_add_sq_eq_zero (x y : ZMod 3) (h : x * x + y * y = 0) :
    x = 0 ∧ y = 0 := by
  rcases zmod_three_sq x with rfl | hx
  · rcases zmod_three_sq y with rfl | hy
    · exact ⟨rfl, rfl⟩
    · rw [zero_mul, zero_add, hy] at h
      exact absurd (show (1 : ℕ) = 0 from congr_arg ZMod.val h) (by omega)
  · rcases zmod_three_sq y with rfl | hy
    · rw [hx, mul_zero, add_zero] at h
      exact absurd (show (1 : ℕ) = 0 from congr_arg ZMod.val h) (by omega)
    · rw [hx, hy] at h
      exact absurd (show (2 : ℕ) = 0 from congr_arg ZMod.val h) (by omega)
private theorem zmod_nine_sq_of_cast_zero (u : ZMod 9)
    (hu : ZMod.castHom ⟨3, rfl⟩ (ZMod 3) u = 0) : u * u = 0 := by
  have hcast : (u.val : ZMod 3) = 0 := by
    rw [← map_natCast (ZMod.castHom ⟨3, rfl⟩ (ZMod 3)) u.val, ZMod.natCast_zmod_val u]
    exact hu
  rcases (ZMod.natCast_eq_zero_iff u.val 3).mp hcast with ⟨k, hk⟩
  calc u * u = ((u.val : ℕ) : ZMod 9) * ((u.val : ℕ) : ZMod 9) := by rw [ZMod.natCast_zmod_val]
    _ = (9 : ZMod 9) * ((k : ZMod 9) * (k : ZMod 9)) := by
        rw [hk]
        push_cast
        ring
    _ = 0 := by rw [show (9 : ZMod 9) = 0 from rfl, zero_mul]
/-- **Unramified $3$-Adic Uniformizer Determinant Obstruction at $r = m = 2$**: over
$(\mathbb{Z}/9\mathbb{Z})[\omega]/(\omega^2 + 1)$, $\beta_3 = \mathrm{diag}(3, 1) \ne 0$ fails
determinant norm representation $x^2 + y^2 \equiv 3 \pmod 9$, forcing $W_{\beta_3} \equiv 0$ on
$R_2(I_2)$, while $W_{I_2} \not\equiv 0$. -/
theorem modNine_uniformizer_whittaker_eq_zero :
    (Matrix.diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 9) (-1) 0)) ≠ 0 ∧
    (∀ Φ ∈ rallisSubmodule (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 9) (-1) 0))
      unramifiedModNineAddChar 1, whittakerFunctional unramifiedModNineAddChar
      (Matrix.diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 9) (-1) 0)) Φ =
      0) ∧
    (∃ Φ ∈ rallisSubmodule (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 9) (-1) 0))
      unramifiedModNineAddChar 1, whittakerFunctional unramifiedModNineAddChar
      (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 9) (-1) 0)) Φ ≠ 0) := by
  have h3_ne : (Matrix.diagonal ![3, 1] :
      Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 9) (-1) 0)) ≠ 0 := fun h ↦
    absurd (congr_arg (fun M ↦ (M 0 0).re.val) h : (3 : ℕ) = 0) (by omega)
  have h3_herm : (Matrix.diagonal ![3, 1] :
      Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 9) (-1) 0)).IsHermitian :=
    Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨QuadraticAlgebra.ext rfl rfl,
      rfl⟩, Fin.forall_fin_two.mpr ⟨rfl, QuadraticAlgebra.ext rfl rfl⟩⟩)
  refine ⟨h3_ne, ?_, ?_⟩
  · rw [whittaker_eq_zero_iff_not_rep Matrix.isHermitian_one h3_herm
      isStarTraceSeparating_unramifiedModNineAddChar one_ne_zero]
    rintro ⟨X, hX⟩
    have hdet := congr_arg (fun M ↦ M.det.re) hX
    simp only [gramMatrix_one_left, Matrix.det_mul, Matrix.det_conjTranspose,
      Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star] at hdet
    rw [show (3 : QuadraticAlgebra (ZMod 9) (-1) 0).re = 3 from rfl] at hdet
    have hsum9 : X.det.re * X.det.re + X.det.im * X.det.im = (3 : ZMod 9) := by
      linear_combination hdet
    let π : ZMod 9 →+* ZMod 3 := ZMod.castHom ⟨3, rfl⟩ (ZMod 3)
    have hπ3 : π 3 = 0 := rfl
    have hmod3 : π X.det.re * π X.det.re + π X.det.im * π X.det.im = 0 := by
      simpa [map_add, map_mul, hπ3] using congr_arg π hsum9
    rcases zmod_three_sq_add_sq_eq_zero _ _ hmod3 with ⟨hx0, hy0⟩
    rw [zmod_nine_sq_of_cast_zero _ hx0, zmod_nine_sq_of_cast_zero _ hy0, add_zero] at hsum9
    exact absurd (show (0 : ℕ) = 3 from congr_arg ZMod.val hsum9) (by omega)
  · rw [exists_whittaker_ne_zero_iff_rep Matrix.isHermitian_one Matrix.isHermitian_one
      isStarTraceSeparating_unramifiedModNineAddChar one_ne_zero]
    exact ⟨1, gramMatrix_one_right 1⟩
/-- Scoped trivial star-ring structure on $\mathbb{Z}/3\mathbb{Z}$ for binary norm anisotropy. -/
scoped instance instStarRingZModThree : StarRing (ZMod 3) := starRingOfComm
/-- Ground $2$-dimensional anisotropic binary form $I_2$ over $\mathbb{F}_3$ and rank-$2$
hyperbolic-plane Whittaker vanishing $W_{\mathcal{H}} \equiv 0$ on $R_2(I_2)$. -/
theorem isAnisotropicHermitian_one_zmodThree : IsAnisotropicHermitian
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∧ ∀ Φ ∈ rallisSubmodule
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ZMod.stdAddChar 1,
    whittakerFunctional ZMod.stdAddChar (hyperbolicPlane (ZMod 3)) Φ = 0 := by
  have haniso : IsAnisotropicHermitian (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
    refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
    simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two, Pi.star_apply] at hv
    rcases zmod_three_sq_add_sq_eq_zero (v 0) (v 1) hv with ⟨hv0, hv1⟩
    exact funext (Fin.forall_fin_two.mpr ⟨hv0, hv1⟩)
  have hsep : IsStarTraceSeparating (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) := fun a ha ↦ by
    have h2 := ha 2
    have hmul : star a * (2 : ZMod 3) + a * star (2 : ZMod 3) = a := by
      change a * 2 + a * 2 = a
      calc a * 2 + a * 2 = a + (3 : ZMod 3) * a := by ring
        _ = a := by rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, add_zero]
    rw [hmul] at h2
    exact ZMod.injective_stdAddChar (h2.trans (ZMod.stdAddChar (N := 3)).map_zero_eq_one.symm)
  exact ⟨haniso, whittaker_hyperbolic_of_anisotropic haniso hsep 1⟩
/-- **Degenerate Form-Rank Sharpness at $r = m = 2$**: over $\mathbb{F}_9$, $\mathrm{diag}(1,
0)$ satisfies $r = m = 2$ yet fails to represent $I_2$, forcing $W_{I_2} \equiv 0$ on
$R_2(H)$. -/
theorem sharpness_degenerate_rank_two_eq_zero : ∀ Φ ∈ rallisSubmodule
    (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0))
    quadThreeAddCharPos 1, whittakerFunctional quadThreeAddCharPos
    (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0)) Φ = 0 := by
  have hdiag_herm : (Matrix.diagonal ![1, 0] :
      Matrix (Fin 2) (Fin 2) (QuadraticAlgebra (ZMod 3) (-1) 0)).IsHermitian :=
    mat2_quad_eq rfl rfl rfl rfl
  rw [whittaker_eq_zero_iff_not_rep hdiag_herm Matrix.isHermitian_one
    isStarTraceSep_quadThreePos one_ne_zero]
  rintro ⟨X, hX⟩
  have hdet := congr_arg Matrix.det hX
  rw [gramMatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
    Matrix.det_one] at hdet
  simp at hdet
private theorem rat_four_sq_eq_zero {a b c d : ℚ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    (a = 0 ∧ b = 0) ∧ c = 0 ∧ d = 0 := by
  have h1 := sq_nonneg a
  have h2 := sq_nonneg b
  have h3 := sq_nonneg c
  have h4 := sq_nonneg d
  exact ⟨⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩,
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
/-- Non-diagonal rank-$2$ positive-definite Hermitian form over $\mathbb{Q}(i)$. -/
def anisotropicNonDiagRat : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0) :=
  Matrix.of ![![2, QuadraticAlgebra.omega], ![-QuadraticAlgebra.omega, 2]]
/-- **Non-Diagonal Rank-$2$ Anisotropic Hermitian Witness over $\mathbb{Q}(i)$**. -/
theorem isAnisotropic_nonDiagRat :
    IsAnisotropicHermitian anisotropicNonDiagRat ∧
      ¬ IsRepresentedBy anisotropicNonDiagRat (hyperbolicPlane (QuadraticAlgebra ℚ (-1) 0)) := by
  have haniso : IsAnisotropicHermitian anisotropicNonDiagRat := by
    refine ⟨Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
      ⟨QuadraticAlgebra.ext (by simp [anisotropicNonDiagRat]) (by simp [anisotropicNonDiagRat]),
       QuadraticAlgebra.ext (by simp [anisotropicNonDiagRat]) (by simp [anisotropicNonDiagRat])⟩,
      Fin.forall_fin_two.mpr
      ⟨QuadraticAlgebra.ext (by simp [anisotropicNonDiagRat]) (by simp [anisotropicNonDiagRat]),
       QuadraticAlgebra.ext (by simp [anisotropicNonDiagRat]) (by simp [anisotropicNonDiagRat])⟩⟩),
      fun v hv ↦ ?_⟩
    have hre := congr_arg QuadraticAlgebra.re hv
    simp only [anisotropicNonDiagRat, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_zero] at hre
    have h1 := sq_nonneg ((v 0).re - (v 1).im)
    have h2 := sq_nonneg ((v 0).im + (v 1).re)
    have h3 := sq_nonneg (v 0).re
    have h4 := sq_nonneg (v 0).im
    have h5 := sq_nonneg (v 1).re
    have h6 := sq_nonneg (v 1).im
    rcases rat_four_sq_eq_zero (by linarith :
      (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 = 0) with ⟨⟨hr0, hi0⟩, hr1, hi1⟩
    exact funext (Fin.forall_fin_two.mpr ⟨QuadraticAlgebra.ext hr0 hi0,
      QuadraticAlgebra.ext hr1 hi1⟩)
  exact ⟨haniso, not_rep_hyperbolic_of_isAnisotropic haniso⟩
/-- **Characteristic-Zero Hermitian Signature Sharpness over $\mathbb{Q}(i)$**: at $(r, m) =
(2, 2)$, positive-definite $I_2$ is anisotropic, represents $\mathrm{diag}(1, 1)$, and fails
to represent nondegenerate indefinite $\mathrm{diag}(1, -1)$. -/
theorem quadRat_definite_not_rep_indefinite : IsAnisotropicHermitian
    (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)) ∧ IsNondegenerateHermitian
    (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)) ∧
    IsRepresentedBy (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0))
    (Matrix.diagonal ![1, 1] : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)) ∧ ¬
    IsRepresentedBy (1 : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0))
    (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)) := by
  refine ⟨⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩,
    isNondegenerateHermitian_diag_one_neg_one, ?_, ?_⟩
  · have hre := congr_arg QuadraticAlgebra.re hv
    simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two, Pi.star_apply,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, QuadraticAlgebra.re_zero] at hre
    rcases rat_four_sq_eq_zero (by linarith :
      (v 0).re ^ 2 + (v 0).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 = 0) with ⟨⟨hr0, hi0⟩, hr1, hi1⟩
    exact funext (Fin.forall_fin_two.mpr ⟨QuadraticAlgebra.ext hr0 hi0,
      QuadraticAlgebra.ext hr1 hi1⟩)
  · exact ⟨1, Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
      Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩)⟩
  · rintro ⟨X, hX⟩
    have h11 := congr_arg QuadraticAlgebra.re (show gramMatrix 1 X 1 1 = -1 from hX ▸ rfl)
    simp only [gramMatrix_one_left, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at h11
    rw [show (-1 : QuadraticAlgebra ℚ (-1) 0).re = -1 from rfl] at h11
    have h1 := sq_nonneg (X 0 1).re
    have h2 := sq_nonneg (X 0 1).im
    have h3 := sq_nonneg (X 1 1).re
    have h4 := sq_nonneg (X 1 1).im
    linarith
end GroundProducersAndSharpness
/-! ### Section 8: Cross-Module Kudla--Sweet--Rallis Siegel--Weil Synthesis -/
section KudlaSweetSynthesis
/-- Critical-exponent matching between `SiegelWhittakerDimension.siegelModulusFactor` at
$s_0 = (m - r) / 2$ and the Rallis--Weil scaling factor `weilLeviFactor`. -/
theorem siegelModulus_critical_eq_weilLevi {m r : ℕ} {E : Type*} [CommRing E]
    [StarRing E] (L : SiegelLeviTwist m r E) (detNormMap : Matrix (Fin r) (Fin r) E → ℝ)
    (χ : E → ℂ) (hν : detNormMap L.leviMatrix = L.detNorm)
    (hχ : χ L.leviMatrix.det = L.splittingPhase) :
    siegelModulusFactor r detNormMap χ (criticalExponent m r) L.leviMatrix =
      weilLeviFactor L := by
  rw [siegelModulusFactor_eq, hν, hχ, ← siegelPrincipal_critical_eq_weilLevi]
  rfl
/-- Local Rallis--Weil Whittaker vanishing along a nondegenerate `SiegelLeviWhittakerOrbit`
index $a^\mathsf{H} \beta a$ reduces to non-representation of $\beta$ by $H$. -/
theorem whittaker_conjugatedIndex_eq_zero_iff {m r : ℕ} {E : Type*} [CommRing E]
    [StarRing E] [Finite E] {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian)
    {O : SiegelLeviWhittakerOrbit r E} (hO : IsNondegenerateWhittakerOrbit O)
    {ψ : AddChar E ℂ} (hψ : IsStarTraceSeparating ψ) {γV : ℂ} (hγ : γV ≠ 0) :
    (∀ Φ ∈ rallisSubmodule H ψ γV, whittakerFunctional ψ (conjugatedIndex O) Φ = 0) ↔
      ¬ IsRepresentedBy H O.whittakerMatrix := by
  rcases (isNondegenerateWhittakerOrbit_iff O).mp hO with ⟨_, hβH, hdetU, _⟩
  have haU : IsUnit O.leviMatrix.det := (IsUnit.mul_iff.mp hdetU).2
  rw [conjugatedIndex_eq, whittaker_forall_eq_zero_congr_iff hH hβH haU hψ hγ,
    whittaker_eq_zero_iff_not_rep hH hβH hψ hγ]
/-- Closed cross-module synthesis verifying entire holomorphic continuation of flat Siegel
Laurent expansions at critical exponents alongside nondegenerate rank-$2$/$3$ orbits. -/
theorem critical_flatLaurent_orbit_synthesis :
    DifferentiableAt ℂ (evalAt flatSiegelLaurentRankTwo) (criticalExponent 3 2) ∧
    DifferentiableAt ℂ (evalAt flatSiegelLaurentRankThree) (criticalExponent 5 3) ∧
    IsNondegenerateWhittakerOrbit orbitRankTwoFirst ∧
    IsNondegenerateWhittakerOrbit orbitRankThreeFirst :=
  ⟨(isAdmissible_and_diff_flatLaurent.2.2.1) (criticalExponent 3 2),
    (isAdmissible_and_diff_flatLaurent.2.2.2) (criticalExponent 5 3),
    isNondegWhittakerOrbit_rankTwo.1, isNondegWhittakerOrbit_rankThree.1⟩
end KudlaSweetSynthesis
end RepresentationTheory.PadicGroups.ThetaSupportVanishing
end
