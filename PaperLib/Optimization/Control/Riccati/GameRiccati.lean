module

public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# Game-Theoretic Discrete-Time Riccati Operators and KYP Block Matrices

Game-theoretic discrete-time algebraic Riccati Hessian, feedback gain, step operator,
zero-initialized value iteration, completion of squares, and general Hermitian/real Schur–KYP
block matrices over arbitrary (possibly empty) finite index types.

## Main declarations

- `Matrix.kypBlock`, `Matrix.kypBlock_def`, `Matrix.kypBlock_isHermitian`,
  `Matrix.kypBlock_posSemidef_iff`, `Matrix.real_kypBlock_posSemidef_iff`.
- `Matrix.riccatiGameHessian`, `Matrix.riccatiGameHessian_def`, `Matrix.riccatiGameHessian_apply`,
  `Matrix.isSymm_riccatiGameHessian`.
- `Matrix.riccatiGameGain`, `Matrix.riccatiGameGain_def`, `Matrix.riccatiGameGain_apply`,
  `Matrix.riccatiGameHessian_mul_riccatiGameGain`,
  `Matrix.transpose_riccatiGameGain_mul_riccatiGameHessian`.
- `Matrix.riccatiGameStep`, `Matrix.riccatiGameStep_def`, `Matrix.riccatiGameStep_apply`,
  `Matrix.isSymm_riccatiGameStep`.
- `Matrix.riccatiGameIter`, `Matrix.riccatiGameIter_def`, `Matrix.riccatiGameIter_zero`,
  `Matrix.riccatiGameIter_succ`.
- `Matrix.riccatiGame_completion_of_squares`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### Private bilinear and quadratic-form helpers -/

section PrivateHelpers

open scoped ComplexOrder

private lemma sum_elim_dotProduct {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (x₁ y₁ : α → R) (x₂ y₂ : β → R) :
    Sum.elim x₁ x₂ ⬝ᵥ Sum.elim y₁ y₂ = x₁ ⬝ᵥ y₁ + x₂ ⬝ᵥ y₂ := by simp [dotProduct]

private lemma symm_dotProduct_comm {n : Type*} [Fintype n] {X : Matrix n n ℝ} (hX : X.IsSymm)
    (a b : n → ℝ) : a ⬝ᵥ (X *ᵥ b) = b ⬝ᵥ (X *ᵥ a) := by
  calc a ⬝ᵥ (X *ᵥ b) = (a ᵥ* X) ⬝ᵥ b := dotProduct_mulVec a X b
    _ = (a ᵥ* Xᵀ) ⬝ᵥ b := by rw [hX.eq]
    _ = (X *ᵥ a) ⬝ᵥ b := by rw [vecMul_transpose]
    _ = b ⬝ᵥ (X *ᵥ a) := dotProduct_comm _ _

private lemma symm_add_dotProduct {n : Type*} [Fintype n] {X : Matrix n n ℝ} (hX : X.IsSymm)
    (a b : n → ℝ) :
    (a + b) ⬝ᵥ (X *ᵥ (a + b)) = a ⬝ᵥ (X *ᵥ a) + 2 * (a ⬝ᵥ (X *ᵥ b)) + b ⬝ᵥ (X *ᵥ b) := by
  have h := symm_dotProduct_comm hX b a
  simp only [add_dotProduct, mulVec_add, dotProduct_add, h]; ring

private lemma isSymm_tr_mul_self {n p : Type*} [Fintype p] (M : Matrix p n ℝ) :
    (Mᵀ * M).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]

private lemma isSymm_tr_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma dot_tr_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma dot_tr_mul_mulVec {n p : Type*} [Fintype n] [Fintype p]
    (M : Matrix p n ℝ) (x : n → ℝ) : x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma rclc_psd_of_re_quad {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] {M : Matrix n n 𝕜}
    (hH : M.IsHermitian) (hre : ∀ z : n → 𝕜, 0 ≤ RCLike.re (star z ⬝ᵥ (M *ᵥ z))) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  have him : RCLike.im (star z ⬝ᵥ (M *ᵥ z)) = 0 :=
    RCLike.conj_eq_iff_im.mp (by simpa using hH.star_dotProduct_mulVec_comm z z)
  exact RCLike.nonneg_iff.mpr ⟨hre z, him⟩

private lemma rclc_dot_conj_mul_mul {𝕜 r s t : Type*} [RCLike 𝕜] [Fintype r] [Fintype s]
    [Fintype t] (M₁ : Matrix s r 𝕜) (S : Matrix s s 𝕜) (M₂ : Matrix s t 𝕜)
    (v₁ : r → 𝕜) (v₂ : t → 𝕜) :
    star v₁ ⬝ᵥ ((M₁ᴴ * S * M₂) *ᵥ v₂) = star (M₁ *ᵥ v₁) ⬝ᵥ (S *ᵥ (M₂ *ᵥ v₂)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
    star_star]

private lemma rclc_dot_conj_mul {𝕜 r s t : Type*} [RCLike 𝕜] [Fintype r] [Fintype s]
    [Fintype t] (M₁ : Matrix s r 𝕜) (M₂ : Matrix s t 𝕜)
    (v₁ : r → 𝕜) (v₂ : t → 𝕜) :
    star v₁ ⬝ᵥ ((M₁ᴴ * M₂) *ᵥ v₂) = star (M₁ *ᵥ v₁) ⬝ᵥ (M₂ *ᵥ v₂) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]

private lemma rclc_re_star_dotProduct_self {𝕜 r : Type*} [RCLike 𝕜] [Fintype r] (v : r → 𝕜) :
    RCLike.re (star v ⬝ᵥ v) = ∑ i : r, ‖v i‖ ^ 2 := by
  simp only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

end PrivateHelpers

/-! ### Bounded-real KYP block matrix -/

section KypBlock

open scoped ComplexOrder

/-- The discrete-time bounded-real **KYP block matrix** on `(n ⊕ m) × (n ⊕ m)` associated with
state-space matrices `(A, B, C, D)`, Hermitian storage `X`, and dissipation margin `ε`:
$$\begin{pmatrix} A^* X A - X + C^* C + \varepsilon I_n & A^* X B + C^* D \\
B^* X A + D^* C & B^* X B + D^* D - (1 - \varepsilon) I_m \end{pmatrix}.$$ -/
def kypBlock {𝕜 n m p : Type*} [RCLike 𝕜] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D : Matrix p m 𝕜)
    (X : Matrix n n 𝕜) (ε : ℝ) : Matrix (n ⊕ m) (n ⊕ m) 𝕜 :=
  fromBlocks
    (Aᴴ * X * A - X + Cᴴ * C + (ε : 𝕜) • (1 : Matrix n n 𝕜)) (Aᴴ * X * B + Cᴴ * D)
    (Bᴴ * X * A + Dᴴ * C) (Bᴴ * X * B + Dᴴ * D - ((1 - ε : ℝ) : 𝕜) • (1 : Matrix m m 𝕜))

/-- Definitional formula for `Matrix.kypBlock`. -/
theorem kypBlock_def {𝕜 n m p : Type*} [RCLike 𝕜] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D : Matrix p m 𝕜)
    (X : Matrix n n 𝕜) (ε : ℝ) :
    kypBlock A B C D X ε =
      fromBlocks
        (Aᴴ * X * A - X + Cᴴ * C + (ε : 𝕜) • (1 : Matrix n n 𝕜)) (Aᴴ * X * B + Cᴴ * D)
        (Bᴴ * X * A + Dᴴ * C)
        (Bᴴ * X * B + Dᴴ * D - ((1 - ε : ℝ) : 𝕜) • (1 : Matrix m m 𝕜)) := rfl

/-- `Matrix.kypBlock` is Hermitian whenever `X` is Hermitian. -/
theorem kypBlock_isHermitian {𝕜 n m p : Type*} [RCLike 𝕜] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D : Matrix p m 𝕜)
    {X : Matrix n n 𝕜} (hX : X.IsHermitian) (ε : ℝ) :
    (kypBlock A B C D X ε).IsHermitian := by
  rw [kypBlock_def, IsHermitian, fromBlocks_conjTranspose]
  congr 1 <;>
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      RCLike.star_def, RCLike.conj_ofReal, conjTranspose_mul, conjTranspose_conjTranspose,
      hX.eq, Matrix.mul_assoc]

private lemma kypBlock_quad_re_eq {𝕜 n m p : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    [Fintype p] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D : Matrix p m 𝕜)
    {X : Matrix n n 𝕜} (hX : X.IsHermitian) (ε : ℝ) (x : n → 𝕜) (u : m → 𝕜) :
    RCLike.re (star (Sum.elim x u) ⬝ᵥ (kypBlock A B C D X ε *ᵥ Sum.elim x u)) =
      RCLike.re (star (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - star x ⬝ᵥ (X *ᵥ x) +
        star (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - star u ⬝ᵥ u) +
        ε * (∑ i : n, ‖x i‖ ^ 2 + ∑ j : m, ‖u j‖ ^ 2) := by
  have hstar_elim : star (Sum.elim x u) = Sum.elim (star x) (star u) := by ext (i | j) <;> rfl
  have hblk : kypBlock A B C D X ε *ᵥ Sum.elim x u = Sum.elim
      ((Aᴴ * X * A - X + Cᴴ * C + (ε : 𝕜) • (1 : Matrix n n 𝕜)) *ᵥ x +
        (Aᴴ * X * B + Cᴴ * D) *ᵥ u)
      ((Bᴴ * X * A + Dᴴ * C) *ᵥ x +
        (Bᴴ * X * B + Dᴴ * D - ((1 - ε : ℝ) : 𝕜) • (1 : Matrix m m 𝕜)) *ᵥ u) := by
    ext (i | j) <;> simp [kypBlock_def, fromBlocks_mulVec]
  have hre_ofReal : ∀ (r : ℝ) (z : 𝕜), RCLike.re ((r : 𝕜) * z) = r * RCLike.re z := fun r z ↦ by
    rw [mul_comm, RCLike.re_mul_ofReal, mul_comm]
  have h1me : ((1 - ε : ℝ) : 𝕜) = (1 : 𝕜) - (ε : 𝕜) := by simp
  have h_re_X : RCLike.re (star (A *ᵥ x) ⬝ᵥ (X *ᵥ (B *ᵥ u))) =
      RCLike.re (star (B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x))) := by
    simpa [RCLike.star_def] using congrArg RCLike.re
      (hX.star_dotProduct_mulVec_comm (A *ᵥ x) (B *ᵥ u))
  have h_re_CD : RCLike.re (star (C *ᵥ x) ⬝ᵥ (D *ᵥ u)) =
      RCLike.re (star (D *ᵥ u) ⬝ᵥ (C *ᵥ x)) := by
    have hst : star (star (C *ᵥ x) ⬝ᵥ (D *ᵥ u)) = star (D *ᵥ u) ⬝ᵥ (C *ᵥ x) := by
      rw [star_dotProduct, dotProduct_comm, star_star]
    simpa [RCLike.star_def] using congrArg RCLike.re hst
  rw [hstar_elim, hblk, sum_elim_dotProduct, h1me]
  simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_mul, one_mul, star_add, mulVec_add, add_dotProduct,
    rclc_dot_conj_mul_mul, rclc_dot_conj_mul, map_add, map_sub, hre_ofReal,
    rclc_re_star_dotProduct_self]
  linarith

/-- Equivalence between positive semidefiniteness of `-(kypBlock A B C D X ε)` and the
trajectory dissipation inequality over `𝕜 ∈ {ℝ, ℂ}`. -/
theorem kypBlock_posSemidef_iff {𝕜 n m p : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    [Fintype p] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D : Matrix p m 𝕜)
    {X : Matrix n n 𝕜} (hX : X.IsHermitian) (ε : ℝ) :
    (-(kypBlock A B C D X ε)).PosSemidef ↔
      ∀ (x : n → 𝕜) (u : m → 𝕜),
        RCLike.re (star (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - star x ⬝ᵥ (X *ᵥ x) +
            star (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - star u ⬝ᵥ u) ≤
          -ε * (∑ i : n, ‖x i‖ ^ 2 + ∑ j : m, ‖u j‖ ^ 2) := by
  refine ⟨fun h x u ↦ ?_,
    fun h ↦ rclc_psd_of_re_quad (kypBlock_isHermitian A B C D hX ε).neg fun z ↦ ?_⟩
  · have hq := (RCLike.nonneg_iff.mp (h.dotProduct_mulVec_nonneg (Sum.elim x u))).1
    rw [neg_mulVec, dotProduct_neg, map_neg, kypBlock_quad_re_eq A B C D hX ε x u] at hq
    linarith
  · have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hz, neg_mulVec, dotProduct_neg, map_neg,
      kypBlock_quad_re_eq A B C D hX ε (z ∘ Sum.inl) (z ∘ Sum.inr)]
    linarith [h (z ∘ Sum.inl) (z ∘ Sum.inr)]

/-- Real specialization of `Matrix.kypBlock_posSemidef_iff`. -/
theorem real_kypBlock_posSemidef_iff {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) (ε : ℝ) :
    (-(fromBlocks
      (Aᵀ * X * A - X + Cᵀ * C + ε • (1 : Matrix n n ℝ)) (Aᵀ * X * B + Cᵀ * D)
      (Bᵀ * X * A + Dᵀ * C) (Bᵀ * X * B + Dᵀ * D - (1 - ε) • (1 : Matrix m m ℝ)))).PosSemidef ↔
      ∀ (x : n → ℝ) (u : m → ℝ),
        (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (X *ᵥ x) +
          (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - u ⬝ᵥ u ≤ -ε * (x ⬝ᵥ x + u ⬝ᵥ u) := by
  simpa [kypBlock_def, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
    dotProduct, sq]
    using kypBlock_posSemidef_iff A B C D (isHermitian_iff_isSymm.mpr hX) ε

end KypBlock

/-! ### Game-theoretic discrete-time Riccati operator and completion of squares -/

section RiccatiGameDefinitions

variable {n m p : Type*} [Fintype n] [DecidableEq m] [Fintype p]

/-- The **game-theoretic Riccati control Hessian**
$H_{\mathrm{game}}(B, D, r, X) = r I - D^\top D - B^\top X B \in M_m(\mathbb{R})$. -/
def riccatiGameHessian (B : Matrix n m ℝ) (D : Matrix p m ℝ) (r : ℝ)
    (X : Matrix n n ℝ) : Matrix m m ℝ := r • (1 : Matrix m m ℝ) - Dᵀ * D - Bᵀ * X * B

/-- Definitional formula for `Matrix.riccatiGameHessian`. -/
theorem riccatiGameHessian_def (B : Matrix n m ℝ) (D : Matrix p m ℝ) (r : ℝ)
    (X : Matrix n n ℝ) :
    riccatiGameHessian B D r X = r • (1 : Matrix m m ℝ) - Dᵀ * D - Bᵀ * X * B := rfl

/-- Entrywise evaluation of `Matrix.riccatiGameHessian`. -/
@[simp, grind =]
lemma riccatiGameHessian_apply (B : Matrix n m ℝ) (D : Matrix p m ℝ) (r : ℝ)
    (X : Matrix n n ℝ) (i j : m) :
    riccatiGameHessian B D r X i j = (r • (1 : Matrix m m ℝ) - Dᵀ * D - Bᵀ * X * B) i j := rfl

/-- `Matrix.riccatiGameHessian` preserves matrix symmetry when `X` is symmetric. -/
theorem isSymm_riccatiGameHessian (B : Matrix n m ℝ) (D : Matrix p m ℝ) (r : ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) : (riccatiGameHessian B D r X).IsSymm := by
  rw [riccatiGameHessian_def]
  exact ((isSymm_one.smul r).sub (isSymm_tr_mul_self D)).sub (isSymm_tr_mul_mul B hX)

end RiccatiGameDefinitions

section RiccatiGameOperators

variable {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]

/-- The **game-theoretic Riccati feedback gain**
$K_{\mathrm{game}}(A, B, C, D, r, X) = H_{\mathrm{game}}(B, D, r, X)^{-1}
(B^\top X A + D^\top C)$. -/
noncomputable def riccatiGameGain (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (r : ℝ) (X : Matrix n n ℝ) : Matrix m n ℝ :=
  (riccatiGameHessian B D r X)⁻¹ * (Bᵀ * X * A + Dᵀ * C)

/-- Definitional formula for `Matrix.riccatiGameGain`. -/
theorem riccatiGameGain_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (r : ℝ) (X : Matrix n n ℝ) :
    riccatiGameGain A B C D r X = (riccatiGameHessian B D r X)⁻¹ * (Bᵀ * X * A + Dᵀ * C) := rfl

/-- Entrywise evaluation of `Matrix.riccatiGameGain`. -/
@[simp, grind =]
lemma riccatiGameGain_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (r : ℝ) (X : Matrix n n ℝ) (i : m) (j : n) :
    riccatiGameGain A B C D r X i j =
      ((riccatiGameHessian B D r X)⁻¹ * (Bᵀ * X * A + Dᵀ * C)) i j := rfl

/-- Left multiplication $H_{\mathrm{game}} K_{\mathrm{game}} = B^\top X A + D^\top C$ when the
game Hessian is invertible. -/
theorem riccatiGameHessian_mul_riccatiGameGain (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (r : ℝ) {X : Matrix n n ℝ}
    (hH : IsUnit (riccatiGameHessian B D r X)) :
    riccatiGameHessian B D r X * riccatiGameGain A B C D r X = Bᵀ * X * A + Dᵀ * C := by
  rw [riccatiGameGain_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hH), Matrix.one_mul]

/-- Right multiplication $K_{\mathrm{game}}^\top H_{\mathrm{game}} = A^\top X B + C^\top D$ when
`X` is symmetric and the game Hessian is invertible. -/
theorem transpose_riccatiGameGain_mul_riccatiGameHessian (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (r : ℝ) {X : Matrix n n ℝ}
    (hX : X.IsSymm) (hH : IsUnit (riccatiGameHessian B D r X)) :
    (riccatiGameGain A B C D r X)ᵀ * riccatiGameHessian B D r X = Aᵀ * X * B + Cᵀ * D := by
  have htr := congrArg Matrix.transpose (riccatiGameHessian_mul_riccatiGameGain A B C D r hH)
  rwa [Matrix.transpose_mul, (isSymm_riccatiGameHessian B D r hX).eq, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX.eq,
    Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc] at htr

/-- The **game-theoretic discrete-time Riccati operator**
$\mathcal{T}^{\mathrm{game}}_{A, B, C, D, Q, r}(X) = Q + A^\top X A +
(A^\top X B + C^\top D)\, H_{\mathrm{game}}(B, D, r, X)^{-1}\, (B^\top X A + D^\top C)$. -/
noncomputable def riccatiGameStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (Q : Matrix n n ℝ) (r : ℝ) (X : Matrix n n ℝ) : Matrix n n ℝ :=
  Q + Aᵀ * X * A +
    (Aᵀ * X * B + Cᵀ * D) * (riccatiGameHessian B D r X)⁻¹ * (Bᵀ * X * A + Dᵀ * C)

/-- Definitional formula for `Matrix.riccatiGameStep`. -/
theorem riccatiGameStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (Q : Matrix n n ℝ) (r : ℝ) (X : Matrix n n ℝ) :
    riccatiGameStep A B C D Q r X = Q + Aᵀ * X * A +
      (Aᵀ * X * B + Cᵀ * D) * (riccatiGameHessian B D r X)⁻¹ * (Bᵀ * X * A + Dᵀ * C) := rfl

/-- Entrywise evaluation of `Matrix.riccatiGameStep`. -/
@[simp, grind =]
lemma riccatiGameStep_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (Q : Matrix n n ℝ) (r : ℝ) (X : Matrix n n ℝ) (i j : n) :
    riccatiGameStep A B C D Q r X i j = (Q + Aᵀ * X * A +
      (Aᵀ * X * B + Cᵀ * D) * (riccatiGameHessian B D r X)⁻¹ * (Bᵀ * X * A + Dᵀ * C)) i j := rfl

/-- `Matrix.riccatiGameStep` preserves symmetry whenever `Q` and `X` are symmetric. -/
theorem isSymm_riccatiGameStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) {Q : Matrix n n ℝ} (r : ℝ) {X : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hX : X.IsSymm) : (riccatiGameStep A B C D Q r X).IsSymm := by
  rw [riccatiGameStep_def]
  refine (hQ.add (isSymm_tr_mul_mul A hX)).add ?_
  have htr : (Bᵀ * X * A + Dᵀ * C)ᵀ = Aᵀ * X * B + Cᵀ * D := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX.eq, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc]
  rw [← htr]; exact isSymm_tr_mul_mul _ (isSymm_riccatiGameHessian B D r hX).inv

/-- **Zero-initialized game Riccati iteration**: $X_0 = 0$ and
$X_{k + 1} = \mathcal{T}^{\mathrm{game}}_{A, B, C, D, Q, r}(X_k)$. -/
noncomputable def riccatiGameIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (Q : Matrix n n ℝ) (r : ℝ) : ℕ → Matrix n n ℝ
  | 0 => 0
  | k + 1 => riccatiGameStep A B C D Q r (riccatiGameIter A B C D Q r k)

/-- Structural recursion characterization of `Matrix.riccatiGameIter`. -/
theorem riccatiGameIter_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (Q : Matrix n n ℝ) (r : ℝ) :
    riccatiGameIter A B C D Q r = Nat.rec 0 (fun _ Xk ↦ riccatiGameStep A B C D Q r Xk) := by
  funext k; induction k with | zero => rfl | succ _ ih => exact congrArg _ ih

/-- At step `0`, `Matrix.riccatiGameIter` equals `0`. -/
@[simp, grind =]
lemma riccatiGameIter_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (Q : Matrix n n ℝ) (r : ℝ) :
    riccatiGameIter A B C D Q r 0 = 0 := rfl

/-- One-step recursion for `Matrix.riccatiGameIter`. -/
@[simp, grind =]
lemma riccatiGameIter_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (Q : Matrix n n ℝ) (r : ℝ) (k : ℕ) :
    riccatiGameIter A B C D Q r (k + 1) =
      riccatiGameStep A B C D Q r (riccatiGameIter A B C D Q r k) := rfl

/-- **Game Riccati single-step completion of squares**: for symmetric `X` whose game Hessian
$H = r I - D^\top D - B^\top X B$ is positive definite,
$x^\top Q x + (A x + B u)^\top X (A x + B u) + 2 (C x)^\top (D u) + (D u)^\top (D u) - r u^\top u
= x^\top \mathcal{T}^{\mathrm{game}}(X) x - (u - K x)^\top H (u - K x)$. -/
theorem riccatiGame_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (Q : Matrix n n ℝ) (r : ℝ) {X : Matrix n n ℝ}
    (hX : X.IsSymm) (hH : (riccatiGameHessian B D r X).PosDef) (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) +
        2 * ((C *ᵥ x) ⬝ᵥ (D *ᵥ u)) + (D *ᵥ u) ⬝ᵥ (D *ᵥ u) - r * (u ⬝ᵥ u) =
      x ⬝ᵥ (riccatiGameStep A B C D Q r X *ᵥ x) -
        (u - riccatiGameGain A B C D r X *ᵥ x) ⬝ᵥ
          (riccatiGameHessian B D r X *ᵥ (u - riccatiGameGain A B C D r X *ᵥ x)) := by
  let H := riccatiGameHessian B D r X
  let K := riccatiGameGain A B C D r X
  have hHunit : IsUnit H := hH.isUnit
  have hKTHK : Kᵀ * H * K = (Aᵀ * X * B + Cᵀ * D) * H⁻¹ * (Bᵀ * X * A + Dᵀ * C) := by
    rw [transpose_riccatiGameGain_mul_riccatiGameHessian A B C D r hX hHunit]
    dsimp only [K, H]; rw [riccatiGameGain_def, ← Matrix.mul_assoc]
  have hcross : (A *ᵥ x) ⬝ᵥ (X *ᵥ (B *ᵥ u)) + (C *ᵥ x) ⬝ᵥ (D *ᵥ u) = u ⬝ᵥ (H *ᵥ (K *ᵥ x)) := by
    rw [mulVec_mulVec x H K, riccatiGameHessian_mul_riccatiGameGain A B C D r hHunit,
      add_mulVec, dotProduct_add, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u Bᵀ (X *ᵥ (A *ᵥ x)), vecMul_transpose,
      symm_dotProduct_comm hX (B *ᵥ u) (A *ᵥ x), ← mulVec_mulVec,
      dotProduct_mulVec u Dᵀ (C *ᵥ x), vecMul_transpose, dotProduct_comm (D *ᵥ u) (C *ᵥ x)]
  have hHu : u ⬝ᵥ (H *ᵥ u) =
      r * (u ⬝ᵥ u) - (D *ᵥ u) ⬝ᵥ (D *ᵥ u) - (B *ᵥ u) ⬝ᵥ (X *ᵥ (B *ᵥ u)) := by
    simp only [H, riccatiGameHessian_def, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dot_tr_mul_mulVec, dot_tr_mul_mul_mulVec]
  have hstep : x ⬝ᵥ (riccatiGameStep A B C D Q r X *ᵥ x) =
      x ⬝ᵥ (Q *ᵥ x) + (A *ᵥ x) ⬝ᵥ (X *ᵥ (A *ᵥ x)) + x ⬝ᵥ ((Kᵀ * H * K) *ᵥ x) := by
    rw [riccatiGameStep_def]
    change x ⬝ᵥ ((Q + Aᵀ * X * A + (Aᵀ * X * B + Cᵀ * D) * H⁻¹ * (Bᵀ * X * A + Dᵀ * C)) *ᵥ x) = _
    rw [← hKTHK, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, dot_tr_mul_mul_mulVec]
  have hcomm : (K *ᵥ x) ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (H *ᵥ (K *ᵥ x)) :=
    symm_dotProduct_comm (isSymm_riccatiGameHessian B D r hX) (K *ᵥ x) u
  have hHsub : (u - K *ᵥ x) ⬝ᵥ (H *ᵥ (u - K *ᵥ x)) =
      u ⬝ᵥ (H *ᵥ u) - 2 * (u ⬝ᵥ (H *ᵥ (K *ᵥ x))) + (K *ᵥ x) ⬝ᵥ (H *ᵥ (K *ᵥ x)) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hcomm]; ring
  rw [symm_add_dotProduct hX, hHsub, hstep, hHu, dot_tr_mul_mul_mulVec K H x]; linarith [hcross]

end RiccatiGameOperators

end Matrix
