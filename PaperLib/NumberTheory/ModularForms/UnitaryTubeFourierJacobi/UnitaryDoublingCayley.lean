module

public import PaperLib.NumberTheory.ModularForms.UnitaryTubeFourierJacobi.CanonicalAutomorphyFactor

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Garrett Doubling Cayley Transforms, Split Embeddings, and Doubling Frames

This module constructs the general-signature Garrett doubling Cayley transform `C_S`
conjugating `J_m` to `diag(S, -S)`, the split-signature doubling homomorphism
`GU^+(J_{n₁}) ×_ν GU^+(J_{n₂}) →* GU^+(J_{n₁ ⊕ n₂})` and domain embedding, the opposite-form
doubling homomorphism `GU^+(S) ×_ν GU^+(-S) →* GU^+(J_m)`, and the nondegenerate doubling
frames `B_-(γ₀, Z₁)` and `B_+(Z₂)` on unitary tube domains.

All results are proved strictly from standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.UnitarySimilitude.doublingCayley`, `PaperLib.UnitarySimilitude.doublingCayleyGL`:
  general-signature Garrett doubling Cayley transform `[[1, (1/2) S], [1, -(1/2) S]]`
  conjugating `J_m` to `diag(S, -S)`.
* `PaperLib.UnitarySimilitude.doublingConjugateGL`:
  conjugation `C_S⁻¹ * diag(gTop, gBot) * C_S` in `GL (m ⊕ m) ℂ`.
* `PaperLib.UnitarySimilitude.splitGUPosFiber`, `PaperLib.UnitarySimilitude.splitDoublingEmbed`,
  `PaperLib.UnitarySimilitude.splitDoublingDomainEmbed`:
  split-signature doubling embedding `GU^+(J_{n₁}) ×_ν GU^+(J_{n₂}) →* GU^+(J_{n₁ ⊕ n₂})`
  and holomorphic block-diagonal embedding `H_{n₁} × H_{n₂} → H_{n₁ ⊕ n₂}`.
* `PaperLib.UnitarySimilitude.oppositeFormGUPosFiber`,
  `PaperLib.UnitarySimilitude.guPosNegFormEquiv`,
  `PaperLib.UnitarySimilitude.doublingEmbedOfOppositeForm`:
  general opposite-signature doubling embedding `GU^+(S) ×_ν GU^+(-S) →* GU^+(J_m)`.
* `PaperLib.UnitarySimilitude.doublingFrameBPlus`,
  `PaperLib.UnitarySimilitude.doublingFrameBMinus`, `PaperLib.UnitarySimilitude.doublingFrame`,
  `PaperLib.UnitarySimilitude.doublingFrameNeg`:
  homogeneous frame columns `[B_-(γ₀, Z₁) | ±B_+(Z₂)]` for unitary tube doubling.

## Main results

* `PaperLib.UnitarySimilitude.doublingCayley_mul_J_mul_conjTranspose`:
  `C_S * J_m * C_Sᴴ = diag(S, -S)` for skew-Hermitian `S`.
* `PaperLib.UnitarySimilitude.splitDoublingEmbed_smul`,
  `PaperLib.UnitarySimilitude.hermitianWeightFactor_splitDoublingEmbed`:
  equivariance and exact scalar weight-factor splitting under `splitDoublingEmbed`.
* `PaperLib.UnitarySimilitude.doublingEmbedOfOppositeForm_injective`:
  injectivity of the opposite-signature doubling homomorphism.
* `PaperLib.UnitarySimilitude.quad_conjTranspose_doublingFrameBMinus_mul_neg_I_skewTubeFormInv_mul`,
  `PaperLib.UnitarySimilitude.isUnit_doublingFrame`:
  quadratic-form positivity and global invertibility of `[B_-(γ₀, Z₁) | B_+(Z₂)]`.

## References

* P. B. Garrett, *Pullbacks of Eisenstein series; applications*, Automorphic Forms of Several
  Variables (Katata, 1983), Progr. Math. 46, Birkhäuser, 1984, pp. 114–137,
  ISBN 978-0-8176-3172-7.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Reg. Conf. Ser. Math. 93,
  Amer. Math. Soc., 1997, ISBN 978-0-8218-0574-9.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Math. Surveys Monogr. 82,
  Amer. Math. Soc., 2000, ISBN 978-0-8218-2671-3.
-/

public section

noncomputable section

open Matrix
open UnitarySimilitude
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace PaperLib.UnitarySimilitude

private lemma inv_mul_mat {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ}
    (h : IsUnit M) : M⁻¹ * M = 1 :=
  nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp h)

private lemma guPos_mul_form_conj {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} [HasFaithfulSMulForm S] (g : GUPos S) :
    (g.1.1 : Matrix m m ℂ) * S * (g.1.1 : Matrix m m ℂ)ᴴ = (similitudeReal g : ℂ) • S := by
  rw [ofReal_similitudeReal]
  exact mul_form_mul_conjTranspose g.1

private lemma conjTranspose_mul_J_mul_GUPos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (g : GUPos (Matrix.J n ℂ)) :
    (g.1.1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᴴ * Matrix.J n ℂ * (g.1.1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      (similitudeReal g : ℂ) • Matrix.J n ℂ := by
  rw [ofReal_similitudeReal]
  exact conjTranspose_mul_J_mul_of_mem_GU g.1

private def fromBlocksGL {m : Type*} [Fintype m] [DecidableEq m] (A B : GL m ℂ) :
    GL (m ⊕ m) ℂ where
  val := fromBlocks (A : Matrix m m ℂ) 0 0 (B : Matrix m m ℂ)
  inv := fromBlocks ((A⁻¹ : GL m ℂ) : Matrix m m ℂ) 0 0 ((B⁻¹ : GL m ℂ) : Matrix m m ℂ)
  val_inv := by rw [← fromBlocks_one, fromBlocks_multiply]; simp
  inv_val := by rw [← fromBlocks_one, fromBlocks_multiply]; simp

private lemma fromBlocksGL_mul {m : Type*} [Fintype m] [DecidableEq m] (A₁ B₁ A₂ B₂ : GL m ℂ) :
    fromBlocksGL (A₁ * A₂) (B₁ * B₂) = fromBlocksGL A₁ B₁ * fromBlocksGL A₂ B₂ :=
  Units.ext (by simp [fromBlocksGL, fromBlocks_multiply])

private lemma fromBlocksGL_one {m : Type*} [Fintype m] [DecidableEq m] :
    fromBlocksGL (1 : GL m ℂ) 1 = 1 :=
  Units.ext (by simp [fromBlocksGL, ← fromBlocks_one])

private lemma posDef_fromBlocks_diag {n₁ n₂ : Type*}
    {A : Matrix n₁ n₁ ℂ} {B : Matrix n₂ n₂ ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  classical
  have hH : (fromBlocks A 0 0 B).IsHermitian := by
    simp only [Matrix.IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
      hA.isHermitian.eq, hB.isHermitian.eq]
  refine ⟨hH, fun x hx ↦ ?_⟩
  let x₁ : n₁ →₀ ℂ := x.comapDomain Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
  let x₂ : n₂ →₀ ℂ := x.comapDomain Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
  have hsplit (f : (n₁ ⊕ n₂) → ℂ → ℂ) (hf : ∀ p, f p 0 = 0) :
      x.sum f = x₁.sum (fun i a ↦ f (.inl i) a) + x₂.sum (fun j b ↦ f (.inr j) b) := by
    let S₁ : Finset n₁ := x.support.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
    let S₂ : Finset n₂ := x.support.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
    have hx_sub : x.support ⊆ S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro p hp
      rcases p with i | j
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hp, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_preimage.mpr hp, rfl⟩)
    have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro p h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
      cases h
    rw [Finsupp.sum_of_support_subset x hx_sub _ (fun p _ ↦ hf p), Finset.sum_union hdisj,
      Finset.sum_map, Finset.sum_map]
    have h1 : x₁.sum (fun i a ↦ f (.inl i) a) = ∑ i ∈ S₁, f (.inl i) (x (.inl i)) :=
      Finsupp.sum_of_support_subset x₁ (s := S₁)
        (fun i hi ↦
          let h : x₁ i ≠ 0 := Finsupp.mem_support_iff.mp hi
          Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr h)) _ (fun i _ ↦ hf (.inl i))
    have h2 : x₂.sum (fun j b ↦ f (.inr j) b) = ∑ j ∈ S₂, f (.inr j) (x (.inr j)) :=
      Finsupp.sum_of_support_subset x₂ (s := S₂)
        (fun j hj ↦
          let h : x₂ j ≠ 0 := Finsupp.mem_support_iff.mp hj
          Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr h)) _ (fun j _ ↦ hf (.inr j))
    rw [h1, h2]
    rfl
  have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (fromBlocks A 0 0 B) i j * xj) =
      (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj) +
        (x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * B i j * xj) := by
    rw [hsplit _ (fun p ↦ by simp [Finsupp.sum])]
    have hL : (x₁.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (fromBlocks A 0 0 B) (.inl i) j * xj) =
        x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj := by
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [hsplit _ (fun _ ↦ by simp)]
      simp
    have hR : (x₂.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (fromBlocks A 0 0 B) (.inr i) j * xj) =
        x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * B i j * xj := by
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [hsplit _ (fun _ ↦ by simp)]
      simp
    rw [hL, hR]
  rw [hquad]
  by_cases h1 : x₁ = 0
  · have h2 : x₂ ≠ 0 := by
      intro h2
      apply hx
      ext p
      rcases p with i | j
      · exact (show x (Sum.inl i) = 0 from Finsupp.ext_iff.mp h1 i) ▸ rfl
      · exact (show x (Sum.inr j) = 0 from Finsupp.ext_iff.mp h2 j) ▸ rfl
    have hx₁0 : (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * A i j * xj) = 0 := by simp [h1]
    rw [hx₁0, zero_add]
    exact hB.2 h2
  · exact add_pos_of_pos_of_nonneg (hA.2 h1) (hB.posSemidef.2 x₂)

private lemma inv_fromBlocks_diag {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {A : Matrix n₁ n₁ ℂ} {B : Matrix n₂ n₂ ℂ}
    (hA : IsUnit A) (hB : IsUnit B) : (fromBlocks A 0 0 B)⁻¹ = fromBlocks A⁻¹ 0 0 B⁻¹ :=
  inv_eq_left_inv
    (by rw [fromBlocks_multiply, ← fromBlocks_one]; simp [inv_mul_mat hA, inv_mul_mat hB])

/-! ### 1. General-Signature Garrett Doubling Cayley Transform -/

section DoublingCayley

/-- General-signature Garrett doubling Cayley matrix `[[1, (1/2) S], [1, -(1/2) S]]`. -/
def doublingCayley {m : Type*} [DecidableEq m] (S : Matrix m m ℂ) :
    Matrix (m ⊕ m) (m ⊕ m) ℂ :=
  fromBlocks 1 ((2⁻¹ : ℂ) • S) 1 (-(2⁻¹ : ℂ) • S)

theorem doublingCayley_def {m : Type*} [DecidableEq m] (S : Matrix m m ℂ) :
    doublingCayley S = fromBlocks 1 ((2⁻¹ : ℂ) • S) 1 (-(2⁻¹ : ℂ) • S) := by rfl

/-- Conjugate transpose of the doubling Cayley matrix `C_S` when `S` is skew-Hermitian. -/
theorem doublingCayley_conjTranspose_of_skew {m : Type*} [DecidableEq m]
    {S : Matrix m m ℂ} (hS : Sᴴ = -S) :
    (doublingCayley S)ᴴ = fromBlocks 1 1 ((-2⁻¹ : ℂ) • S) ((2⁻¹ : ℂ) • S) := by
  have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
  rw [doublingCayley_def, fromBlocks_conjTranspose, conjTranspose_one,
    show ((2⁻¹ : ℂ) • S)ᴴ = (-2⁻¹ : ℂ) • S by
      rw [conjTranspose_smul, hstar, hS, smul_neg, neg_smul],
    show ((-2⁻¹ : ℂ) • S)ᴴ = (2⁻¹ : ℂ) • S by
      rw [conjTranspose_smul, star_neg, hstar, hS, neg_smul, smul_neg, neg_neg]]

/-- Invertible general-signature Garrett doubling Cayley matrix for `S : GL m ℂ`. -/
def doublingCayleyGL {m : Type*} [Fintype m] [DecidableEq m] (S : GL m ℂ) :
    GL (m ⊕ m) ℂ where
  val := doublingCayley (S : Matrix m m ℂ)
  inv := fromBlocks ((2⁻¹ : ℂ) • 1) ((2⁻¹ : ℂ) • 1)
    ((S⁻¹ : GL m ℂ) : Matrix m m ℂ) (-((S⁻¹ : GL m ℂ) : Matrix m m ℂ))
  val_inv := by
    have hh : ((2⁻¹ : ℂ) • (1 : Matrix m m ℂ)) + (2⁻¹ : ℂ) • 1 = 1 := by
      rw [← add_smul]; norm_num
    rw [doublingCayley_def, fromBlocks_multiply, ← fromBlocks_one (l := m) (m := m)]
    simp [hh]
  inv_val := by
    have hh : ((2⁻¹ : ℂ) • (1 : Matrix m m ℂ)) + (2⁻¹ : ℂ) • 1 = 1 := by
      rw [← add_smul]; norm_num
    rw [doublingCayley_def, fromBlocks_multiply, ← fromBlocks_one (l := m) (m := m)]
    simp [hh]

@[simp, grind =] theorem coe_doublingCayleyGL {m : Type*} [Fintype m] [DecidableEq m]
    (S : GL m ℂ) :
    (doublingCayleyGL S : Matrix (m ⊕ m) (m ⊕ m) ℂ) = doublingCayley (S : Matrix m m ℂ) := by rfl

theorem coe_inv_doublingCayleyGL {m : Type*} [Fintype m] [DecidableEq m]
    (S : GL m ℂ) :
    (((doublingCayleyGL S)⁻¹ : GL (m ⊕ m) ℂ) : Matrix (m ⊕ m) (m ⊕ m) ℂ) =
      fromBlocks ((2⁻¹ : ℂ) • 1) ((2⁻¹ : ℂ) • 1)
        ((S⁻¹ : GL m ℂ) : Matrix m m ℂ) (-((S⁻¹ : GL m ℂ) : Matrix m m ℂ)) := by rfl

/-- Exact doubling form identity `C_S * J_m * C_Sᴴ = diag(S, -S)` for `Sᴴ = -S`. -/
theorem doublingCayley_mul_J_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    {S : Matrix m m ℂ} (hS : Sᴴ = -S) :
    doublingCayley S * Matrix.J m ℂ * (doublingCayley S)ᴴ = fromBlocks S 0 0 (-S) := by
  have hS2 : (2⁻¹ : ℂ) • S + (2⁻¹ : ℂ) • S = S := by rw [← add_smul]; norm_num
  rw [doublingCayley_conjTranspose_of_skew hS, doublingCayley_def, Matrix.J,
    fromBlocks_multiply, fromBlocks_multiply]
  simp [hS2, neg_smul, ← neg_add]

/-- Conjugation `C_S⁻¹ * diag(gTop, gBot) * C_S` in `GL (m ⊕ m) ℂ`. -/
def doublingConjugateGL {m : Type*} [Fintype m] [DecidableEq m]
    (S gTop gBot : GL m ℂ) : GL (m ⊕ m) ℂ :=
  (doublingCayleyGL S)⁻¹ * fromBlocksGL gTop gBot * doublingCayleyGL S

theorem coe_doublingConjugateGL {m : Type*} [Fintype m] [DecidableEq m]
    (S gTop gBot : GL m ℂ) :
    (doublingConjugateGL S gTop gBot : Matrix (m ⊕ m) (m ⊕ m) ℂ) =
      (((doublingCayleyGL S)⁻¹ : GL (m ⊕ m) ℂ) : Matrix (m ⊕ m) (m ⊕ m) ℂ) *
        fromBlocks (gTop : Matrix m m ℂ) 0 0 (gBot : Matrix m m ℂ) *
        (doublingCayleyGL S : Matrix (m ⊕ m) (m ⊕ m) ℂ) := by rfl

/-- Identity property `C_S⁻¹ * diag(1, 1) * C_S = 1`. -/
theorem doublingConjugateGL_one {m : Type*} [Fintype m] [DecidableEq m] (S : GL m ℂ) :
    doublingConjugateGL S 1 1 = 1 := by
  simp [doublingConjugateGL, fromBlocksGL_one]

/-- Multiplicativity of doubling conjugation `C_S⁻¹ * diag(gTop, gBot) * C_S`. -/
theorem doublingConjugateGL_mul {m : Type*} [Fintype m] [DecidableEq m]
    (S gTop₁ gBot₁ gTop₂ gBot₂ : GL m ℂ) :
    doublingConjugateGL S (gTop₁ * gTop₂) (gBot₁ * gBot₂) =
      doublingConjugateGL S gTop₁ gBot₁ * doublingConjugateGL S gTop₂ gBot₂ := by
  simp only [doublingConjugateGL, fromBlocksGL_mul]
  group

/-- Conjugation by `C_S` transports `GU(S) ×_ν GU(-S)` similitudes to `GU(J_m)`. -/
theorem doublingConjugateGL_mul_J_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    (S : GL m ℂ) (hS : (S : Matrix m m ℂ)ᴴ = -(S : Matrix m m ℂ)) (gTop gBot : GL m ℂ) {ν : ℂ}
    (hgTop : (gTop : Matrix m m ℂ) * (S : Matrix m m ℂ) * (gTop : Matrix m m ℂ)ᴴ =
      ν • (S : Matrix m m ℂ))
    (hgBot : (gBot : Matrix m m ℂ) * (-(S : Matrix m m ℂ)) * (gBot : Matrix m m ℂ)ᴴ =
      ν • (-(S : Matrix m m ℂ))) :
    (doublingConjugateGL S gTop gBot : Matrix (m ⊕ m) (m ⊕ m) ℂ) * Matrix.J m ℂ *
        (doublingConjugateGL S gTop gBot : Matrix (m ⊕ m) (m ⊕ m) ℂ)ᴴ =
      ν • Matrix.J m ℂ := by
  set C₀ := doublingCayleyGL S
  set SM : Matrix m m ℂ := (S : Matrix m m ℂ)
  let M : Type _ := Matrix (m ⊕ m) (m ⊕ m) ℂ
  have hC_form : (C₀ : M) * Matrix.J m ℂ * (C₀ : M)ᴴ = fromBlocks SM 0 0 (-SM) := by
    simpa [C₀, SM] using doublingCayley_mul_J_mul_conjTranspose hS
  have hC_inv : ((C₀⁻¹ : GL (m ⊕ m) ℂ) : M) * fromBlocks SM 0 0 (-SM) *
      ((C₀⁻¹ : GL (m ⊕ m) ℂ) : M)ᴴ = Matrix.J m ℂ := by
    rw [← hC_form]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((C₀⁻¹ : GL (m ⊕ m) ℂ) : M), Units.inv_mul, Matrix.one_mul,
      ← conjTranspose_mul, Units.inv_mul, conjTranspose_one, Matrix.mul_one]
  rw [show (doublingConjugateGL S gTop gBot : M) * Matrix.J m ℂ *
      (doublingConjugateGL S gTop gBot : M)ᴴ =
      ((C₀⁻¹ : GL (m ⊕ m) ℂ) : M) * ((fromBlocksGL gTop gBot : M) *
        ((C₀ : M) * Matrix.J m ℂ * (C₀ : M)ᴴ) * (fromBlocksGL gTop gBot : M)ᴴ) *
        ((C₀⁻¹ : GL (m ⊕ m) ℂ) : M)ᴴ by
      simp only [doublingConjugateGL, C₀, Units.val_mul, conjTranspose_mul, Matrix.mul_assoc],
    hC_form]
  simp only [fromBlocksGL, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  change ((C₀⁻¹ : GL (m ⊕ m) ℂ) : M) * fromBlocks ((gTop : Matrix m m ℂ) * SM *
      (gTop : Matrix m m ℂ)ᴴ) 0 0 ((gBot : Matrix m m ℂ) * (-SM) * (gBot : Matrix m m ℂ)ᴴ) *
      ((C₀⁻¹ : GL (m ⊕ m) ℂ) : M)ᴴ = ν • Matrix.J m ℂ
  rw [hgTop, hgBot, ← smul_zero ν, ← fromBlocks_smul, Matrix.mul_smul, Matrix.smul_mul, hC_inv]

/-- Cancellation of `C_S`-conjugation showing injectivity on `(gTop, gBot)`. -/
theorem doublingConjugateGL_conj_cancel {m : Type*} [Fintype m] [DecidableEq m]
    (S : GL m ℂ) {gTop gBot gTop' gBot' : GL m ℂ}
    (h : (doublingConjugateGL S gTop gBot : Matrix (m ⊕ m) (m ⊕ m) ℂ) =
      (doublingConjugateGL S gTop' gBot' : Matrix (m ⊕ m) (m ⊕ m) ℂ)) :
    gTop = gTop' ∧ gBot = gBot' := by
  rw [coe_doublingConjugateGL, coe_doublingConjugateGL] at h
  have h1 := congrArg (fun X : Matrix (m ⊕ m) (m ⊕ m) ℂ ↦
    (doublingCayleyGL S : Matrix (m ⊕ m) (m ⊕ m) ℂ) * X *
      (((doublingCayleyGL S)⁻¹ : GL (m ⊕ m) ℂ) : Matrix (m ⊕ m) (m ⊕ m) ℂ)) h
  simp only [Matrix.mul_assoc, Units.mul_inv (doublingCayleyGL S), Matrix.mul_one] at h1
  simp only [← Matrix.mul_assoc, Units.mul_inv (doublingCayleyGL S), Matrix.one_mul,
    fromBlocks_inj] at h1
  exact ⟨Units.ext h1.1, Units.ext h1.2.2.2⟩

end DoublingCayley

/-! ### 2. Split-Signature Doubling `GU^+(J_{n₁}) ×_ν GU^+(J_{n₂}) →* GU^+(J_{n₁ ⊕ n₂})` -/

section SplitDoubling

/-- Equal-similitude fiber product `GU^+(J_{n₁}) ×_ν GU^+(J_{n₂})`. -/
def splitGUPosFiber (n₁ n₂ : Type*) [Fintype n₁] [DecidableEq n₁] [Nonempty n₁]
    [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] :
    Subgroup (GUPos (Matrix.J n₁ ℂ) × GUPos (Matrix.J n₂ ℂ)) where
  carrier := {p | similitudeReal p.1 = similitudeReal p.2}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change similitudeReal (a.1 * b.1) = similitudeReal (a.2 * b.2)
    rw [similitudeReal_mul, similitudeReal_mul]
    exact congrArg₂ (· * ·) ha hb
  inv_mem' {a} ha := by
    change similitudeReal a.1⁻¹ = similitudeReal a.2⁻¹
    rw [similitudeReal_inv, similitudeReal_inv]
    exact congrArg Inv.inv ha

@[simp, grind =] theorem mem_splitGUPosFiber_iff {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Nonempty n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂]
    {p : GUPos (Matrix.J n₁ ℂ) × GUPos (Matrix.J n₂ ℂ)} :
    p ∈ splitGUPosFiber n₁ n₂ ↔ similitudeReal p.1 = similitudeReal p.2 := Iff.rfl

/-- Interleaved block-diagonal embedding
`M_{n₁⊕n₁}(ℂ) × M_{n₂⊕n₂}(ℂ) → M_{(n₁⊕n₂)⊕(n₁⊕n₂)}(ℂ)`. -/
def splitBlockDiag {n₁ n₂ : Type*} (g₁ : Matrix (n₁ ⊕ n₁) (n₁ ⊕ n₁) ℂ)
    (g₂ : Matrix (n₂ ⊕ n₂) (n₂ ⊕ n₂) ℂ) :
    Matrix ((n₁ ⊕ n₂) ⊕ (n₁ ⊕ n₂)) ((n₁ ⊕ n₂) ⊕ (n₁ ⊕ n₂)) ℂ :=
  fromBlocks (fromBlocks g₁.toBlocks₁₁ 0 0 g₂.toBlocks₁₁)
    (fromBlocks g₁.toBlocks₁₂ 0 0 g₂.toBlocks₁₂) (fromBlocks g₁.toBlocks₂₁ 0 0 g₂.toBlocks₂₁)
    (fromBlocks g₁.toBlocks₂₂ 0 0 g₂.toBlocks₂₂)

theorem splitBlockDiag_def {n₁ n₂ : Type*} (g₁ : Matrix (n₁ ⊕ n₁) (n₁ ⊕ n₁) ℂ)
    (g₂ : Matrix (n₂ ⊕ n₂) (n₂ ⊕ n₂) ℂ) :
    splitBlockDiag g₁ g₂ = fromBlocks (fromBlocks g₁.toBlocks₁₁ 0 0 g₂.toBlocks₁₁)
      (fromBlocks g₁.toBlocks₁₂ 0 0 g₂.toBlocks₁₂) (fromBlocks g₁.toBlocks₂₁ 0 0 g₂.toBlocks₂₁)
      (fromBlocks g₁.toBlocks₂₂ 0 0 g₂.toBlocks₂₂) := by rfl

private lemma splitBlockDiag_one {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂] :
    splitBlockDiag (1 : Matrix (n₁ ⊕ n₁) (n₁ ⊕ n₁) ℂ)
      (1 : Matrix (n₂ ⊕ n₂) (n₂ ⊕ n₂) ℂ) = 1 := by
  rw [splitBlockDiag_def]
  simp [← fromBlocks_one]

private lemma splitBlockDiag_mul {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (g₁ h₁ : Matrix (n₁ ⊕ n₁) (n₁ ⊕ n₁) ℂ) (g₂ h₂ : Matrix (n₂ ⊕ n₂) (n₂ ⊕ n₂) ℂ) :
    splitBlockDiag (g₁ * h₁) (g₂ * h₂) = splitBlockDiag g₁ g₂ * splitBlockDiag h₁ h₂ := by
  conv_lhs =>
    rw [← fromBlocks_toBlocks g₁, ← fromBlocks_toBlocks h₁,
      ← fromBlocks_toBlocks g₂, ← fromBlocks_toBlocks h₂]
  simp only [splitBlockDiag_def, fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, fromBlocks_add]

private lemma splitBlockDiag_mul_J_mul_conjTranspose {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {g₁ : Matrix (n₁ ⊕ n₁) (n₁ ⊕ n₁) ℂ} {g₂ : Matrix (n₂ ⊕ n₂) (n₂ ⊕ n₂) ℂ} {ν : ℂ}
    (hg₁ : g₁ * Matrix.J n₁ ℂ * g₁ᴴ = ν • Matrix.J n₁ ℂ)
    (hg₂ : g₂ * Matrix.J n₂ ℂ * g₂ᴴ = ν • Matrix.J n₂ ℂ) :
    splitBlockDiag g₁ g₂ * Matrix.J (n₁ ⊕ n₂) ℂ * (splitBlockDiag g₁ g₂)ᴴ =
      ν • Matrix.J (n₁ ⊕ n₂) ℂ := by
  conv_lhs at hg₁ => rw [← fromBlocks_toBlocks g₁, fromBlocks_conjTranspose]
  conv_lhs at hg₂ => rw [← fromBlocks_toBlocks g₂, fromBlocks_conjTranspose]
  rw [Matrix.J, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul] at hg₁ hg₂
  simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero, Matrix.neg_mul,
    ← sub_eq_add_neg, smul_zero, smul_neg, fromBlocks_inj] at hg₁ hg₂
  rw [splitBlockDiag_def, Matrix.J, ← fromBlocks_one (l := n₁) (m := n₂)]
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_neg, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul, neg_zero, fromBlocks_add, fromBlocks_smul, smul_zero, smul_neg]
  simp only [← sub_eq_add_neg, hg₁, hg₂]
  simp

/-- Split-signature doubling homomorphism `GU^+(J_{n₁}) ×_ν GU^+(J_{n₂}) →* GU^+(J_{n₁ ⊕ n₂})`. -/
def splitDoublingEmbed (n₁ n₂ : Type*) [Fintype n₁] [DecidableEq n₁] [Nonempty n₁]
    [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] :
    splitGUPosFiber n₁ n₂ →* GUPos (Matrix.J (n₁ ⊕ n₂) ℂ) where
  toFun p :=
    let g₁ := p.1.1
    let g₂ := p.1.2
    let gl : GL ((n₁ ⊕ n₂) ⊕ (n₁ ⊕ n₂)) ℂ :=
      { val := splitBlockDiag g₁.1.1 g₂.1.1
        inv := splitBlockDiag (g₁.1.1⁻¹ : GL (n₁ ⊕ n₁) ℂ) (g₂.1.1⁻¹ : GL (n₂ ⊕ n₂) ℂ)
        val_inv := by rw [← splitBlockDiag_mul, Units.mul_inv, Units.mul_inv, splitBlockDiag_one]
        inv_val := by rw [← splitBlockDiag_mul, Units.inv_mul, Units.inv_mul, splitBlockDiag_one] }
    have hsim : (gl : Matrix _ _ ℂ) * Matrix.J (n₁ ⊕ n₂) ℂ * (gl : Matrix _ _ ℂ)ᴴ =
        (similitudeReal g₁ : ℂ) • Matrix.J (n₁ ⊕ n₂) ℂ :=
      splitBlockDiag_mul_J_mul_conjTranspose (guPos_mul_form_conj g₁)
        (by rw [show similitudeReal g₁ = similitudeReal g₂ from p.2]; exact guPos_mul_form_conj g₂)
    let νu : ℂˣ := Units.mk0 (similitudeReal g₁ : ℂ)
      (Complex.ofReal_ne_zero.mpr (similitudeReal_pos g₁).ne')
    ⟨⟨gl, mem_GU_iff.mpr ⟨νu, by simp [νu], hsim⟩⟩, by
      rw [mem_GUPos_iff, (similitude_eq_iff _ νu).mpr (by simpa [νu] using hsim)]
      exact similitudeReal_pos g₁⟩
  map_one' := by
    ext1; ext1; apply Units.ext
    exact splitBlockDiag_one
  map_mul' _ _ := by
    ext1; ext1; apply Units.ext
    exact splitBlockDiag_mul ..

@[simp, grind =] theorem coe_splitDoublingEmbed {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Nonempty n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] (p : splitGUPosFiber n₁ n₂) :
    ((splitDoublingEmbed n₁ n₂ p).1.1 : Matrix ((n₁ ⊕ n₂) ⊕ (n₁ ⊕ n₂))
      ((n₁ ⊕ n₂) ⊕ (n₁ ⊕ n₂)) ℂ) =
      splitBlockDiag (p.1.1.1.1 : Matrix (n₁ ⊕ n₁) (n₁ ⊕ n₁) ℂ)
        (p.1.2.1.1 : Matrix (n₂ ⊕ n₂) (n₂ ⊕ n₂) ℂ) := by rfl

@[simp] theorem similitudeReal_splitDoublingEmbed {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Nonempty n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] (p : splitGUPosFiber n₁ n₂) :
    similitudeReal (splitDoublingEmbed n₁ n₂ p) = similitudeReal p.1.1 := by
  let g₁ := p.1.1
  let g₂ := p.1.2
  let νu : ℂˣ := Units.mk0 (similitudeReal g₁ : ℂ)
    (Complex.ofReal_ne_zero.mpr (similitudeReal_pos g₁).ne')
  have hsim : ((splitDoublingEmbed n₁ n₂ p).1.1 : Matrix _ _ ℂ) * Matrix.J (n₁ ⊕ n₂) ℂ *
      ((splitDoublingEmbed n₁ n₂ p).1.1 : Matrix _ _ ℂ)ᴴ =
      (νu : ℂ) • Matrix.J (n₁ ⊕ n₂) ℂ := by
    rw [coe_splitDoublingEmbed]
    simpa [νu] using splitBlockDiag_mul_J_mul_conjTranspose (guPos_mul_form_conj g₁)
      (by rw [show similitudeReal g₁ = similitudeReal g₂ from p.2]; exact guPos_mul_form_conj g₂)
  simpa [similitudeReal_def, νu] using
    congrArg Complex.re (congrArg Units.val ((similitude_eq_iff _ νu).mpr hsim))

/-- Holomorphic block-diagonal domain embedding `H_{n₁} × H_{n₂} → H_{n₁ ⊕ n₂}`. -/
def splitDoublingDomainEmbed (n₁ n₂ : Type*) [Fintype n₁] [Fintype n₂]
    (τ₁ : HermitianUpperHalfSpace n₁) (τ₂ : HermitianUpperHalfSpace n₂) :
    HermitianUpperHalfSpace (n₁ ⊕ n₂) :=
  HermitianUpperHalfSpace.ofIsHermitianUpperHalf <| by
    have him : (fromBlocks τ₁.val 0 0 τ₂.val).hermitianIm =
        fromBlocks τ₁.val.hermitianIm 0 0 τ₂.val.hermitianIm := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [hermitianIm_def]
    rw [isHermitianUpperHalf_iff, him]
    exact posDef_fromBlocks_diag τ₁.posDef_im τ₂.posDef_im

@[simp, grind =] theorem val_splitDoublingDomainEmbed {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (τ₁ : HermitianUpperHalfSpace n₁) (τ₂ : HermitianUpperHalfSpace n₂) :
    (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂).val = fromBlocks τ₁.val 0 0 τ₂.val :=
  HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf _

/-- Exact `splitDoublingEmbed` equivariance on `splitDoublingDomainEmbed`. -/
theorem splitDoublingEmbed_smul {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Nonempty n₁]
    [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] (p : splitGUPosFiber n₁ n₂)
    (τ₁ : HermitianUpperHalfSpace n₁) (τ₂ : HermitianUpperHalfSpace n₂) :
    splitDoublingEmbed n₁ n₂ p • splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂ =
      splitDoublingDomainEmbed n₁ n₂ (p.1.1 • τ₁) (p.1.2 • τ₂) := by
  ext1
  rw [val_smul_GUPos, val_splitDoublingDomainEmbed, val_splitDoublingDomainEmbed,
    coe_splitDoublingEmbed, splitUnitaryAct_def, splitBlockDiag_def]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, fromBlocks_add]
  have hU₁ : IsUnit ((p.1.1.1.1 : Matrix (n₁ ⊕ n₁) (n₁ ⊕ n₁) ℂ).toBlocks₂₁ * τ₁.val +
      (p.1.1.1.1 : Matrix (n₁ ⊕ n₁) (n₁ ⊕ n₁) ℂ).toBlocks₂₂) := by
    rw [← hermitianMu_def]
    exact isUnit_hermitianMu_of_pos_similitude
      (similitudeReal_pos p.1.1) (conjTranspose_mul_J_mul_GUPos p.1.1) τ₁.isHermitianUpperHalf
  have hU₂ : IsUnit ((p.1.2.1.1 : Matrix (n₂ ⊕ n₂) (n₂ ⊕ n₂) ℂ).toBlocks₂₁ * τ₂.val +
      (p.1.2.1.1 : Matrix (n₂ ⊕ n₂) (n₂ ⊕ n₂) ℂ).toBlocks₂₂) := by
    rw [← hermitianMu_def]
    exact isUnit_hermitianMu_of_pos_similitude
      (similitudeReal_pos p.1.2) (conjTranspose_mul_J_mul_GUPos p.1.2) τ₂.isHermitianUpperHalf
  rw [inv_fromBlocks_diag hU₁ hU₂, fromBlocks_multiply]
  simp [val_smul_GUPos, splitUnitaryAct_def]

/-- Exact splitting of `hermitianMu` along `splitDoublingEmbed` and `splitDoublingDomainEmbed`. -/
theorem hermitianMu_splitDoublingEmbed {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Nonempty n₁]
    [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] (p : splitGUPosFiber n₁ n₂)
    (τ₁ : HermitianUpperHalfSpace n₁) (τ₂ : HermitianUpperHalfSpace n₂) :
    hermitianMu (splitDoublingEmbed n₁ n₂ p).1.1 (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂).val =
      fromBlocks (hermitianMu p.1.1.1.1 τ₁.val) 0 0 (hermitianMu p.1.2.1.1 τ₂.val) := by
  rw [hermitianMu_def, hermitianMu_def, hermitianMu_def, coe_splitDoublingEmbed,
    val_splitDoublingDomainEmbed, splitBlockDiag_def]
  simp [fromBlocks_multiply, fromBlocks_add]

/-- Exact splitting of `hermitianLambda` along `splitDoublingEmbed` and
`splitDoublingDomainEmbed`. -/
theorem hermitianLambda_splitDoublingEmbed {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Nonempty n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] (p : splitGUPosFiber n₁ n₂)
    (τ₁ : HermitianUpperHalfSpace n₁) (τ₂ : HermitianUpperHalfSpace n₂) :
    hermitianLambda (splitDoublingEmbed n₁ n₂ p).1.1
        (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂).val =
      fromBlocks (hermitianLambda p.1.1.1.1 τ₁.val) 0 0
        (hermitianLambda p.1.2.1.1 τ₂.val) := by
  rw [hermitianLambda_def, hermitianLambda_def, hermitianLambda_def, coe_splitDoublingEmbed,
    val_splitDoublingDomainEmbed, splitBlockDiag_def, fromBlocks_conjTranspose, conjTranspose_zero]
  simp only [toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, fromBlocks_add, fromBlocks_map]
  simp [show (0 : Matrix n₁ n₂ ℂ).map (starRingEnd ℂ) = 0 by ext; simp,
    show (0 : Matrix n₂ n₁ ℂ).map (starRingEnd ℂ) = 0 by ext; simp]

/-- Determinant splitting of `hermitianMu` along `splitDoublingEmbed`. -/
theorem det_hermitianMu_splitDoublingEmbed {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Nonempty n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] (p : splitGUPosFiber n₁ n₂)
    (τ₁ : HermitianUpperHalfSpace n₁) (τ₂ : HermitianUpperHalfSpace n₂) :
    (hermitianMu (splitDoublingEmbed n₁ n₂ p).1.1
        (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂).val).det =
      (hermitianMu (p.1.1.1.1 : Matrix _ _ ℂ) τ₁.val).det *
        (hermitianMu (p.1.2.1.1 : Matrix _ _ ℂ) τ₂.val).det := by
  rw [hermitianMu_splitDoublingEmbed, det_fromBlocks_zero₁₂]

/-- Determinant splitting of `hermitianLambda` along `splitDoublingEmbed`. -/
theorem det_hermitianLambda_splitDoublingEmbed {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Nonempty n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] (p : splitGUPosFiber n₁ n₂)
    (τ₁ : HermitianUpperHalfSpace n₁) (τ₂ : HermitianUpperHalfSpace n₂) :
    (hermitianLambda (splitDoublingEmbed n₁ n₂ p).1.1
        (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂).val).det =
      (hermitianLambda (p.1.1.1.1 : Matrix _ _ ℂ) τ₁.val).det *
        (hermitianLambda (p.1.2.1.1 : Matrix _ _ ℂ) τ₂.val).det := by
  rw [hermitianLambda_splitDoublingEmbed, det_fromBlocks_zero₁₂]

/-- Exact pullback splitting of the scalar weight factor `hermitianWeightFactor` along
`splitDoublingEmbed` and `splitDoublingDomainEmbed`. -/
theorem hermitianWeightFactor_splitDoublingEmbed {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Nonempty n₁] [Fintype n₂] [DecidableEq n₂] [Nonempty n₂] (k₁ k₂ : ℤ)
    (p : splitGUPosFiber n₁ n₂) (τ₁ : HermitianUpperHalfSpace n₁)
    (τ₂ : HermitianUpperHalfSpace n₂) :
    (hermitianWeightFactor (n₁ ⊕ n₂) k₁ k₂ (splitDoublingEmbed n₁ n₂ p)
        (splitDoublingDomainEmbed n₁ n₂ τ₁ τ₂) : ℂ) =
      (hermitianWeightFactor n₁ k₁ k₂ p.1.1 τ₁ : ℂ) *
        (hermitianWeightFactor n₂ k₁ k₂ p.1.2 τ₂ : ℂ) := by
  rw [val_hermitianWeightFactor_apply, val_hermitianWeightFactor_apply,
    val_hermitianWeightFactor_apply, det_hermitianMu_splitDoublingEmbed,
    det_hermitianLambda_splitDoublingEmbed, mul_zpow, mul_zpow]
  ring

end SplitDoubling

/-! ### 3. Opposite-Signature Doubling `GU^+(S) ×_ν GU^+(-S) →* GU^+(J_m)` -/

section OppositeFormDoubling

/-- Equal-similitude fiber product `GU^+(S) ×_ν GU^+(-S)` for opposite-signature forms. -/
def oppositeFormGUPosFiber {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ)
    [HasFaithfulSMulForm S] [HasFaithfulSMulForm (-S)] :
    Subgroup (GUPos S × GUPos (-S)) where
  carrier := {p | similitudeReal p.1 = similitudeReal p.2}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change similitudeReal (a.1 * b.1) = similitudeReal (a.2 * b.2)
    rw [similitudeReal_mul, similitudeReal_mul]
    exact congrArg₂ (· * ·) ha hb
  inv_mem' {a} ha := by
    change similitudeReal a.1⁻¹ = similitudeReal a.2⁻¹
    rw [similitudeReal_inv, similitudeReal_inv]
    exact congrArg Inv.inv ha

@[simp, grind =] theorem mem_oppositeFormGUPosFiber_iff {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix m m ℂ) [HasFaithfulSMulForm S] [HasFaithfulSMulForm (-S)]
    {p : GUPos S × GUPos (-S)} :
    p ∈ oppositeFormGUPosFiber S ↔ similitudeReal p.1 = similitudeReal p.2 := Iff.rfl

private lemma similitude_neg_eq {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ)
    [HasFaithfulSMulForm S] [HasFaithfulSMulForm (-S)] (g : GU S) :
    similitude (-S) ⟨g.1, (GU_neg S).symm ▸ g.2⟩ = similitude S g := by
  rw [similitude_eq_iff]
  simp [smul_neg, mul_form_mul_conjTranspose g]

/-- Canonical isomorphism `GU^+(S) ≃* GU^+(-S)` preserving underlying `GL` matrices and
similitudes. -/
def guPosNegFormEquiv {m : Type*} [Fintype m] [DecidableEq m] (S : Matrix m m ℂ)
    [HasFaithfulSMulForm S] [HasFaithfulSMulForm (-S)] : GUPos S ≃* GUPos (-S) where
  toFun g :=
    ⟨⟨g.1.1, (GU_neg S).symm ▸ g.1.2⟩, by
      rw [mem_GUPos_iff, similitude_neg_eq]
      exact mem_GUPos_iff.mp g.2⟩
  invFun g :=
    ⟨⟨g.1.1, (GU_neg S) ▸ g.1.2⟩, by
      rw [mem_GUPos_iff, ← similitude_neg_eq S ⟨g.1.1, (GU_neg S) ▸ g.1.2⟩]
      exact mem_GUPos_iff.mp g.2⟩
  left_inv g := by ext1; ext1; rfl
  right_inv g := by ext1; ext1; rfl
  map_mul' g₁ g₂ := by ext1; ext1; rfl

@[simp, grind =] theorem coe_guPosNegFormEquiv {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix m m ℂ) [HasFaithfulSMulForm S] [HasFaithfulSMulForm (-S)] (g : GUPos S) :
    ((guPosNegFormEquiv S g).1.1 : Matrix m m ℂ) = (g.1.1 : Matrix m m ℂ) := by rfl

@[simp, grind =] theorem coe_guPosNegFormEquiv_symm {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix m m ℂ) [HasFaithfulSMulForm S] [HasFaithfulSMulForm (-S)] (g : GUPos (-S)) :
    (((guPosNegFormEquiv S).symm g).1.1 : Matrix m m ℂ) = (g.1.1 : Matrix m m ℂ) := by rfl

@[simp] theorem similitudeReal_guPosNegFormEquiv {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix m m ℂ) [HasFaithfulSMulForm S] [HasFaithfulSMulForm (-S)] (g : GUPos S) :
    similitudeReal (guPosNegFormEquiv S g) = similitudeReal g := by
  simp only [similitudeReal_def]
  exact congrArg Complex.re (congrArg Units.val (similitude_neg_eq S g.1))

@[simp] theorem similitudeReal_guPosNegFormEquiv_symm {m : Type*} [Fintype m] [DecidableEq m]
    (S : Matrix m m ℂ) [HasFaithfulSMulForm S] [HasFaithfulSMulForm (-S)] (g : GUPos (-S)) :
    similitudeReal ((guPosNegFormEquiv S).symm g) = similitudeReal g := by
  simpa using (similitudeReal_guPosNegFormEquiv S ((guPosNegFormEquiv S).symm g)).symm

/-- General opposite-signature Garrett doubling homomorphism
`GU^+(S) ×_ν GU^+(-S) →* GU^+(J_m)` sending `(g₁, g₂)` to `C_S⁻¹ * diag(g₁, g₂) * C_S`. -/
def doublingEmbedOfOppositeForm {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (S : GL m ℂ) (hS : (S : Matrix m m ℂ)ᴴ = -(S : Matrix m m ℂ))
    [HasFaithfulSMulForm (S : Matrix m m ℂ)] [HasFaithfulSMulForm (-(S : Matrix m m ℂ))] :
    oppositeFormGUPosFiber (S : Matrix m m ℂ) →* GUPos (Matrix.J m ℂ) where
  toFun p :=
    let gl := doublingConjugateGL S p.1.1.1.1 p.1.2.1.1
    let νu : ℂˣ := Units.mk0 (similitudeReal p.1.1 : ℂ)
      (Complex.ofReal_ne_zero.mpr (similitudeReal_pos p.1.1).ne')
    have hsim : (gl : Matrix (m ⊕ m) (m ⊕ m) ℂ) * Matrix.J m ℂ *
        (gl : Matrix (m ⊕ m) (m ⊕ m) ℂ)ᴴ = (νu : ℂ) • Matrix.J m ℂ := by
      change _ = (similitudeReal p.1.1 : ℂ) • _
      exact doublingConjugateGL_mul_J_mul_conjTranspose S hS p.1.1.1.1 p.1.2.1.1
        (guPos_mul_form_conj p.1.1)
        (by rw [show similitudeReal p.1.1 = similitudeReal p.1.2 from p.2]
            exact guPos_mul_form_conj p.1.2)
    let gGU : GU (Matrix.J m ℂ) := ⟨gl, mem_GU_iff.mpr ⟨νu, by simp [νu], hsim⟩⟩
    ⟨gGU, by rw [mem_GUPos_iff, (similitude_eq_iff gGU νu).mpr hsim]; exact similitudeReal_pos _⟩
  map_one' := by
    ext1; ext1
    exact doublingConjugateGL_one S
  map_mul' p q := by
    ext1; ext1
    exact doublingConjugateGL_mul S p.1.1.1.1 p.1.2.1.1 q.1.1.1.1 q.1.2.1.1

@[simp, grind =] theorem coe_doublingEmbedOfOppositeForm {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (S : GL m ℂ) (hS : (S : Matrix m m ℂ)ᴴ = -(S : Matrix m m ℂ))
    [HasFaithfulSMulForm (S : Matrix m m ℂ)] [HasFaithfulSMulForm (-(S : Matrix m m ℂ))]
    (p : oppositeFormGUPosFiber (S : Matrix m m ℂ)) :
    ((doublingEmbedOfOppositeForm S hS p).1.1 : Matrix (m ⊕ m) (m ⊕ m) ℂ) =
      (((doublingCayleyGL S)⁻¹ : GL (m ⊕ m) ℂ) : Matrix (m ⊕ m) (m ⊕ m) ℂ) *
        fromBlocks (p.1.1.1.1 : Matrix m m ℂ) 0 0 (p.1.2.1.1 : Matrix m m ℂ) *
        (doublingCayleyGL S : Matrix (m ⊕ m) (m ⊕ m) ℂ) := by
  exact coe_doublingConjugateGL S p.1.1.1.1 p.1.2.1.1

@[simp] theorem similitudeReal_doublingEmbedOfOppositeForm {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (S : GL m ℂ) (hS : (S : Matrix m m ℂ)ᴴ = -(S : Matrix m m ℂ))
    [HasFaithfulSMulForm (S : Matrix m m ℂ)] [HasFaithfulSMulForm (-(S : Matrix m m ℂ))]
    (p : oppositeFormGUPosFiber (S : Matrix m m ℂ)) :
    similitudeReal (doublingEmbedOfOppositeForm S hS p) = similitudeReal p.1.1 := by
  let νu : ℂˣ := Units.mk0 (similitudeReal p.1.1 : ℂ)
    (Complex.ofReal_ne_zero.mpr (similitudeReal_pos p.1.1).ne')
  have hsim : ((doublingEmbedOfOppositeForm S hS p).1.1 : Matrix (m ⊕ m) (m ⊕ m) ℂ) *
      Matrix.J m ℂ *
      ((doublingEmbedOfOppositeForm S hS p).1.1 : Matrix (m ⊕ m) (m ⊕ m) ℂ)ᴴ =
      (νu : ℂ) • Matrix.J m ℂ := by
    change (doublingConjugateGL S p.1.1.1.1 p.1.2.1.1 : Matrix (m ⊕ m) (m ⊕ m) ℂ) * _ * _ =
      (similitudeReal p.1.1 : ℂ) • _
    exact doublingConjugateGL_mul_J_mul_conjTranspose S hS p.1.1.1.1 p.1.2.1.1
      (guPos_mul_form_conj p.1.1)
      (by rw [show similitudeReal p.1.1 = similitudeReal p.1.2 from p.2]
          exact guPos_mul_form_conj p.1.2)
  simpa [similitudeReal_def, νu] using
    congrArg Complex.re (congrArg Units.val ((similitude_eq_iff _ νu).mpr hsim))

/-- Injectivity of the opposite-form doubling homomorphism `doublingEmbedOfOppositeForm`. -/
theorem doublingEmbedOfOppositeForm_injective {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (S : GL m ℂ) (hS : (S : Matrix m m ℂ)ᴴ = -(S : Matrix m m ℂ))
    [HasFaithfulSMulForm (S : Matrix m m ℂ)] [HasFaithfulSMulForm (-(S : Matrix m m ℂ))] :
    Function.Injective (doublingEmbedOfOppositeForm S hS) := by
  intro p q hpq
  have hmat := congrArg (fun g : GUPos (Matrix.J m ℂ) ↦ (g.1.1 : Matrix (m ⊕ m) (m ⊕ m) ℂ)) hpq
  have hpair := doublingConjugateGL_conj_cancel S hmat
  exact Subtype.ext (Prod.ext (Subtype.ext <| Subtype.ext hpair.1)
    (Subtype.ext <| Subtype.ext hpair.2))

end OppositeFormDoubling

/-! ### 4. Doubling Frames and Invertibility on Unitary Tubes -/

section DoublingFrames

section Definitions
variable {s t : Type*} [DecidableEq s]

/-- Local transparent homogeneous column lift `B_+(Z) = col(Z, 1)`. -/
def doublingFrameBPlus (Z : Matrix (s ⊕ t) s ℂ) : Matrix ((s ⊕ t) ⊕ s) s ℂ :=
  tubeCol Z (1 : Matrix s s ℂ)

theorem doublingFrameBPlus_def (Z : Matrix (s ⊕ t) s ℂ) :
    doublingFrameBPlus Z = tubeCol Z (1 : Matrix s s ℂ) := by rfl

/-- Local transparent complementary frame `B_-(γ₀, Z)`. -/
def doublingFrameBMinus (γ₀ : Matrix t t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    Matrix ((s ⊕ t) ⊕ s) (s ⊕ t) ℂ :=
  tubeCol (fromBlocks (tubeTau Z)ᴴ (tubeW Z)ᴴ 0 (-γ₀))
    (tubeRow (1 : Matrix s s ℂ) (0 : Matrix s t ℂ))

theorem doublingFrameBMinus_def (γ₀ : Matrix t t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    doublingFrameBMinus γ₀ Z = tubeCol (fromBlocks (tubeTau Z)ᴴ (tubeW Z)ᴴ 0 (-γ₀))
      (tubeRow (1 : Matrix s s ℂ) (0 : Matrix s t ℂ)) := by rfl

/-- Combined doubling frame `[B_-(γ₀, Z₁) | B_+(Z₂)]`. -/
def doublingFrame (γ₀ : Matrix t t ℂ) (Z₁ Z₂ : Matrix (s ⊕ t) s ℂ) :
    Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ :=
  tubeRow (doublingFrameBMinus γ₀ Z₁) (doublingFrameBPlus Z₂)

theorem doublingFrame_def (γ₀ : Matrix t t ℂ) (Z₁ Z₂ : Matrix (s ⊕ t) s ℂ) :
    doublingFrame γ₀ Z₁ Z₂ = tubeRow (doublingFrameBMinus γ₀ Z₁) (doublingFrameBPlus Z₂) := by
  rfl

/-- Opposite-sign doubling frame `[B_-(γ₀, Z₁) | -B_+(Z₂)]`. -/
def doublingFrameNeg (γ₀ : Matrix t t ℂ) (Z₁ Z₂ : Matrix (s ⊕ t) s ℂ) :
    Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ :=
  tubeRow (doublingFrameBMinus γ₀ Z₁) (-doublingFrameBPlus Z₂)

theorem doublingFrameNeg_def (γ₀ : Matrix t t ℂ) (Z₁ Z₂ : Matrix (s ⊕ t) s ℂ) :
    doublingFrameNeg γ₀ Z₁ Z₂ =
      tubeRow (doublingFrameBMinus γ₀ Z₁) (-doublingFrameBPlus Z₂) := by rfl

end Definitions

private lemma tubeCol_tau_w {s t : Type*} (Z : Matrix (s ⊕ t) s ℂ) :
    Z = tubeCol (tubeTau Z) (tubeW Z) := by
  rw [← tubePoint_def, tubePoint_tubeTau_tubeW]

section FrameProperties
variable {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

private lemma gammaInv_conjTranspose {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) :
    (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ))ᴴ = -((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) := by
  have h2 := congrArg (fun M ↦ -Mᴴ) (Units.inv_mul γ₀)
  rw [conjTranspose_mul, conjTranspose_one, conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos,
    Matrix.neg_mul, neg_neg] at h2
  rw [← Matrix.one_mul (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ))ᴴ, ← Units.inv_mul γ₀,
    Matrix.mul_assoc, h2, Matrix.mul_neg, Matrix.mul_one]

/-- Positive-kernel Gram identity `B_+(Z)ᴴ * (I • S_{γ₀}⁻¹) * B_+(Z) = κ(γ₀, Z)`. -/
theorem conjTranspose_doublingFrameBPlus_mul_I_skewTubeFormInv_mul
    (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    (doublingFrameBPlus Z)ᴴ * (Complex.I • skewTubeFormInv s γ₀) * doublingFrameBPlus Z =
      tubeKernel γ₀ Z := by
  rw [doublingFrameBPlus_def, skewTubeFormInv_def, tubeTopIncl_conjTranspose, tubeTopIncl_def,
    tubeCol_conjTranspose, conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul]
  conv_lhs => rw [tubeCol_tau_w Z]
  simp only [tubeCol_conjTranspose, tubeRow_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add,
    tubeRow_neg, tubeRow_add, neg_zero, tubeRow_mul_tubeCol, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, tubeKernel_def]
  congr 1; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.mul_assoc]; ring

/-- Frame orthogonality `B_+(Z)ᴴ * S_{γ₀}⁻¹ * B_-(γ₀, Z) = 0`. -/
theorem conjTranspose_doublingFrameBPlus_mul_skewTubeFormInv_mul_doublingFrameBMinus
    (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    (doublingFrameBPlus Z)ᴴ * skewTubeFormInv s γ₀ *
        doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z = 0 := by
  rw [doublingFrameBPlus_def, doublingFrameBMinus_def, skewTubeFormInv_def,
    tubeTopIncl_conjTranspose, tubeTopIncl_def]
  conv_lhs => arg 1; arg 1; arg 1; rw [tubeCol_tau_w Z]
  simp [tubeCol_conjTranspose, tubeRow_mul_fromBlocks, tubeRow_mul_tubeCol, mul_tubeRow,
    Matrix.mul_assoc]

private lemma skewTubeFormInv_mul_doublingFrameBMinus (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    skewTubeFormInv s γ₀ * doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z =
      tubeCol (1 : Matrix (s ⊕ t) (s ⊕ t) ℂ) (-Zᴴ) := by
  rw [skewTubeFormInv_def, doublingFrameBMinus_def, tubeTopIncl_conjTranspose, tubeTopIncl_def,
    fromBlocks_mul_tubeCol]
  simp only [tubeRow_neg, neg_zero]
  congr 1
  · rw [← fromBlocks_one (l := s) (m := t), fromBlocks_multiply, tubeCol_mul_tubeRow]
    simp [fromBlocks_add]
  · conv_rhs => rw [tubeCol_tau_w Z, tubeCol_conjTranspose]
    rw [tubeRow_mul_fromBlocks]
    simp

private lemma conjTranspose_doublingFrameBMinus_mul_neg_I_skewTubeFormInv_mul_eq {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : Matrix (s ⊕ t) s ℂ) :
    let Umat := fromBlocks (1 : Matrix s s ℂ) 0
      (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z) (1 : Matrix t t ℂ)
    (doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z)ᴴ * (-Complex.I • skewTubeFormInv s γ₀) *
        doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z =
      Umatᴴ * fromBlocks (tubeKernel γ₀ Z) 0 0 (-Complex.I • (γ₀ : Matrix t t ℂ)) * Umat := by
  intro Umat
  have hZH : (-Zᴴ : Matrix s (s ⊕ t) ℂ) = -tubeRow (tubeTau Z)ᴴ (tubeW Z)ᴴ := by
    conv_lhs => rw [tubeCol_tau_w Z, tubeCol_conjTranspose]
  have hLHS : (doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z)ᴴ * (-Complex.I • skewTubeFormInv s γ₀) *
        doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z =
      fromBlocks (Complex.I • ((tubeTau Z)ᴴ - tubeTau Z))
        (Complex.I • (tubeW Z)ᴴ) (-Complex.I • tubeW Z) (-Complex.I • (γ₀ : Matrix t t ℂ)) := by
    rw [Matrix.mul_assoc, Matrix.smul_mul, skewTubeFormInv_mul_doublingFrameBMinus, Matrix.mul_smul,
      doublingFrameBMinus_def, tubeCol_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
      conjTranspose_neg, conjTranspose_eq_neg_of_posDef_neg_I_smul hγ_pos, neg_neg,
      tubeRow_conjTranspose, conjTranspose_one, conjTranspose_zero, tubeRow_mul_tubeCol,
      Matrix.mul_one, hZH, Matrix.mul_neg, tubeCol_mul_tubeRow, Matrix.one_mul, Matrix.zero_mul,
      fromBlocks_neg, fromBlocks_add, fromBlocks_smul]
    simp only [conjTranspose_conjTranspose]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [sub_eq_add_neg]; ring
  refine hLHS.trans (Eq.symm ?_)
  simp only [Umat, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
    conjTranspose_mul, gammaInv_conjTranspose hγ_pos, Matrix.mul_neg, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  congr 1
  · rw [tubeKernel_def, smul_sub, smul_sub, smul_neg, neg_smul, neg_neg,
      ← Matrix.mul_assoc (γ₀ : Matrix t t ℂ), Units.mul_inv γ₀, Matrix.one_mul,
      ← Matrix.mul_assoc (tubeW Z)ᴴ, sub_add_cancel]
  · rw [Units.inv_mul γ₀, Matrix.mul_one]; simp [neg_smul]
  · rw [← Matrix.mul_assoc, Units.mul_inv γ₀, Matrix.one_mul]

/-- Exact quadratic-form decomposition for `doublingFrameBMinus`. -/
theorem quad_conjTranspose_doublingFrameBMinus_mul_neg_I_skewTubeFormInv_mul {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : Matrix (s ⊕ t) s ℂ)
    (u : s → ℂ) (v : t → ℂ) :
    star (doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z *ᵥ Sum.elim u v) ⬝ᵥ
        ((-Complex.I • skewTubeFormInv s γ₀) *ᵥ
          (doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z *ᵥ Sum.elim u v)) =
      star u ⬝ᵥ (tubeKernel γ₀ Z *ᵥ u) +
        star (v + (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z) *ᵥ u) ⬝ᵥ
          ((-Complex.I • (γ₀ : Matrix t t ℂ)) *ᵥ
            (v + (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z) *ᵥ u)) := by
  set Umat := fromBlocks (1 : Matrix s s ℂ) 0
    (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z) (1 : Matrix t t ℂ)
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    conjTranspose_doublingFrameBMinus_mul_neg_I_skewTubeFormInv_mul_eq hγ_pos Z,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
    show Umat *ᵥ Sum.elim u v = Sum.elim u (v + (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z) *ᵥ u)
      by simp [Umat, fromBlocks_mulVec, add_comm], fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

/-- Positive definiteness of the complementary frame Gram matrix
`B_-(γ₀, Z)ᴴ * (-I • S_{γ₀}⁻¹) * B_-(γ₀, Z)` for `Z ∈ UnitaryTubeSpace γ₀`. -/
theorem posDef_conjTranspose_doublingFrameBMinus_mul {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef) (Z : UnitaryTubeSpace (s := s) γ₀) :
    ((doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z.val)ᴴ * (-Complex.I • skewTubeFormInv s γ₀) *
      doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z.val).PosDef := by
  let Umat := fromBlocks (1 : Matrix s s ℂ) 0
    (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z.val) (1 : Matrix t t ℂ)
  let Uinv := fromBlocks (1 : Matrix s s ℂ) 0
    (-(((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z.val)) (1 : Matrix t t ℂ)
  have hU : IsUnit Umat :=
    ⟨⟨Umat, Uinv, by simp [Umat, Uinv, fromBlocks_multiply, ← fromBlocks_one],
    by simp [Umat, Uinv, fromBlocks_multiply, ← fromBlocks_one]⟩, rfl⟩
  rw [conjTranspose_doublingFrameBMinus_mul_neg_I_skewTubeFormInv_mul_eq hγ_pos Z.val]
  exact (posDef_fromBlocks_diag Z.posDef_kernel hγ_pos).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hU)

/-- Invertibility of `[B_-(γ₀, Z₁) | B_+(Z₂)]` for all `Z₁, Z₂ ∈ UnitaryTubeSpace γ₀`. -/
theorem isUnit_doublingFrame {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    (Z₁ Z₂ : UnitaryTubeSpace (s := s) γ₀) :
    IsUnit (doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val) := by
  rw [← mulVec_injective_iff_isUnit]
  intro z₁ z₂ h12
  rw [← sub_eq_zero]
  set z := z₁ - z₂
  set u : s → ℂ := fun i ↦ z (Sum.inl (Sum.inl i))
  set v : t → ℂ := fun j ↦ z (Sum.inl (Sum.inr j))
  set y : s → ℂ := fun k ↦ z (Sum.inr k)
  set B₁ := doublingFrameBMinus (γ₀ : Matrix t t ℂ) Z₁.val
  set M := -Complex.I • skewTubeFormInv s γ₀
  have hz_eq : z = Sum.elim (Sum.elim u v) y := by ext x; rcases x with (i | j) | k <;> rfl
  have hX : B₁ *ᵥ Sum.elim u v = -(doublingFrameBPlus Z₂.val *ᵥ y) := by
    refine eq_neg_iff_add_eq_zero.mpr ?_
    have hrow : doublingFrame (γ₀ : Matrix t t ℂ) Z₁.val Z₂.val *ᵥ Sum.elim (Sum.elim u v) y =
        B₁ *ᵥ Sum.elim u v + doublingFrameBPlus Z₂.val *ᵥ y := by
      ext i; simp [B₁, doublingFrame_def, mulVec, dotProduct, Fintype.sum_sum_type]
    rw [← hz_eq] at hrow; rw [← hrow, mulVec_sub, h12, sub_self]
  have hquad_pos : 0 ≤ RCLike.re (star (B₁ *ᵥ Sum.elim u v) ⬝ᵥ (M *ᵥ (B₁ *ᵥ Sum.elim u v))) := by
    simpa only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc] using
      (posDef_conjTranspose_doublingFrameBMinus_mul hγ_pos
        Z₁).posSemidef.re_dotProduct_nonneg (Sum.elim u v)
  have hquad_neg : star (-(doublingFrameBPlus Z₂.val *ᵥ y)) ⬝ᵥ
      (M *ᵥ (-(doublingFrameBPlus Z₂.val *ᵥ y))) = -(star y ⬝ᵥ (tubeKernel γ₀ Z₂.val *ᵥ y)) := by
    have hneg_mat : (doublingFrameBPlus Z₂.val)ᴴ * (M * doublingFrameBPlus Z₂.val) =
        -tubeKernel γ₀ Z₂.val := by
      rw [show M = -(Complex.I • skewTubeFormInv s γ₀) by simp [M], Matrix.neg_mul, Matrix.mul_neg,
        ← Matrix.mul_assoc, conjTranspose_doublingFrameBPlus_mul_I_skewTubeFormInv_mul]
    rw [mulVec_neg, star_neg, dotProduct_neg, neg_dotProduct, neg_neg, star_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hneg_mat, neg_mulVec,
      dotProduct_neg]
  have hy0 : y = 0 := by_contra fun hy ↦ not_le_of_gt
    (by rw [hX, hquad_neg, map_neg]; exact neg_lt_zero.mpr (Z₂.posDef_kernel.re_dotProduct_pos hy))
    hquad_pos
  have huv0 : Sum.elim u v = 0 := by_contra fun huv ↦
    (posDef_conjTranspose_doublingFrameBMinus_mul hγ_pos Z₁).re_dotProduct_pos huv |>.ne' <| by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
        show B₁ *ᵥ Sum.elim u v = 0 by rw [hX, hy0, mulVec_zero, neg_zero], star_zero,
        zero_dotProduct, map_zero]
  rw [hz_eq, huv0, hy0]; ext x; rcases x with (i | j) | k <;> rfl

end FrameProperties

end DoublingFrames

/-! ### 5. Concrete Split Doubling Witness (`GU(1, 1) ×_ν GU(1, 1) → GU(2, 2)`) -/

section ConcreteExamples

private def mkSplitGUPosTwo {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m ℂ}
    [HasFaithfulSMulForm S] (gl : GL m ℂ)
    (h : (gl : Matrix m m ℂ) * S * (gl : Matrix m m ℂ)ᴴ = (2 : ℂ) • S) :
    { g : GUPos S // similitudeReal g = 2 } :=
  let νu : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
  let gGU : GU S := ⟨gl, mem_GU_iff.mpr ⟨νu, by simp [νu], h⟩⟩
  ⟨⟨gGU, by rw [mem_GUPos_iff, (similitude_eq_iff gGU νu).mpr h]; simp [νu]⟩, by
    simpa [similitudeReal_def, νu] using
      congrArg Complex.re (congrArg Units.val ((similitude_eq_iff gGU νu).mpr h))⟩

private def witnessSplitPair :
    { g : GUPos (Matrix.J (Fin 1) ℂ) // similitudeReal g = 2 } :=
  let gl : GL (Fin 1 ⊕ Fin 1) ℂ :=
    { val := fromBlocks ((2 : ℂ) • 1) 0 0 1
      inv := fromBlocks ((2⁻¹ : ℂ) • 1) 0 0 1
      val_inv := by rw [← fromBlocks_one, fromBlocks_multiply]; simp [smul_smul]
      inv_val := by rw [← fromBlocks_one, fromBlocks_multiply]; simp [smul_smul] }
  mkSplitGUPosTwo gl <| by
    simp [gl, Matrix.J, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_smul]

-- Concrete `GU(1, 1) ×_ν GU(1, 1) → GU(2, 2)` check with similitude `ν = 2`.
example (k₁ k₂ : ℤ) :
    let p : splitGUPosFiber (Fin 1) (Fin 1) := ⟨(witnessSplitPair.1, witnessSplitPair.1), rfl⟩
    let τ₁ : HermitianUpperHalfSpace (Fin 1) := HermitianUpperHalfSpace.imagOne
    let τ₂ : HermitianUpperHalfSpace (Fin 1) := HermitianUpperHalfSpace.imagOne
    similitudeReal (splitDoublingEmbed (Fin 1) (Fin 1) p) = 2 ∧
      splitDoublingEmbed (Fin 1) (Fin 1) p • splitDoublingDomainEmbed (Fin 1) (Fin 1) τ₁ τ₂ =
        splitDoublingDomainEmbed (Fin 1) (Fin 1) (p.1.1 • τ₁) (p.1.2 • τ₂) ∧
      (hermitianWeightFactor (Fin 1 ⊕ Fin 1) k₁ k₂ (splitDoublingEmbed (Fin 1) (Fin 1) p)
          (splitDoublingDomainEmbed (Fin 1) (Fin 1) τ₁ τ₂) : ℂ) =
        (hermitianWeightFactor (Fin 1) k₁ k₂ p.1.1 τ₁ : ℂ) *
          (hermitianWeightFactor (Fin 1) k₁ k₂ p.1.2 τ₂ : ℂ) := by
  intro p τ₁ τ₂
  exact ⟨by simpa [p] using witnessSplitPair.2, splitDoublingEmbed_smul p τ₁ τ₂,
    hermitianWeightFactor_splitDoublingEmbed k₁ k₂ p τ₁ τ₂⟩

end ConcreteExamples

end PaperLib.UnitarySimilitude
