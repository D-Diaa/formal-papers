/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Roth's Solvability Criterion for Generalized Sylvester Equations

This module develops Roth's solvability theorem for rectangular generalized Sylvester matrix
equations `A * X - Y * B = C` and `A * X + Y * B = C`, where `A : Matrix m p R`,
`B : Matrix q n R`, and `C : Matrix m n R` have independent row and column index types.

## Main declarations

- `Matrix.exists_equiv_fromBlocks_of_sylvester_sub`,
  `Matrix.exists_equiv_fromBlocks_of_sylvester_add`: block-unitriangular equivalence over an
  arbitrary ring `R` whenever `A * X - Y * B = C` (or `A * X + Y * B = C`) admits a solution.
- `Matrix.rank_fromBlocks_eq_of_sylvester_sub`,
  `Matrix.rank_fromBlocks_eq_of_sylvester_add`: rank invariance of the block matrix
  `fromBlocks A C 0 B` under Sylvester solvability over arbitrary commutative rings.
- `Matrix.exists_equiv_of_rank_eq`, `Matrix.exists_equiv_iff_rank_eq`: equivalence of two
  rectangular matrices over a field `K` via invertible left and right multipliers if and only
  if they have equal rank.
- `Matrix.exists_sylvester_sub_iff_exists_equiv`,
  `Matrix.exists_sylvester_sub_iff_rank_fromBlocks_eq`,
  `Matrix.exists_sylvester_add_iff_exists_equiv`,
  `Matrix.exists_sylvester_add_iff_rank_fromBlocks_eq`: Roth's necessary and sufficient
  equivalence and block-rank conditions for solvability of `A * X - Y * B = C` and
  `A * X + Y * B = C` over any field `K`.
- `Matrix.rank_fromBlocks_zero₁₂_zero₂₁`, `Matrix.rank_le_rank_fromBlocks_zero₂₁`,
  `Matrix.not_exists_sylvester_sub_of_rank_add_lt`,
  `Matrix.not_exists_sylvester_add_of_rank_add_lt`: block-diagonal rank additivity and the rank
  obstruction `rank A + rank B < rank C`.
- `Matrix.exists_sylvester_sub_solvable_fin_two_rat`,
  `Matrix.exists_sylvester_sub_unsolvable_fin_two_rat`,
  `Matrix.exists_sylvester_sub_solvable_fin_two_zmod_two`,
  `Matrix.exists_sylvester_sub_unsolvable_fin_two_zmod_two`: concrete solvable and unsolvable
  `Fin 2` witnesses over `ℚ` and `ZMod 2`.
-/

public section

namespace Matrix

open Module

/-! ### 1. Block-Unitriangular Equivalence over Rings -/

section RingForward

variable {R m p q n : Type*} [Ring R]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]

private def upperRightBlockUnit {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (Z : Matrix a b R) :
    (Matrix (a ⊕ b) (a ⊕ b) R)ˣ where
  val := fromBlocks 1 Z 0 1
  inv := fromBlocks 1 (-Z) 0 1
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

/-- Forward direction of Roth's theorem over an arbitrary ring `R`: if `A * X - Y * B = C`, then
`fromBlocks A C 0 B` and `fromBlocks A 0 0 B` are equivalent via block-unitriangular matrices. -/
theorem exists_equiv_fromBlocks_of_sylvester_sub
    {A : Matrix m p R} {B : Matrix q n R} {C : Matrix m n R}
    (h : ∃ (X : Matrix p n R) (Y : Matrix m q R), A * X - Y * B = C) :
    ∃ (P : (Matrix (m ⊕ q) (m ⊕ q) R)ˣ) (Q : (Matrix (p ⊕ n) (p ⊕ n) R)ˣ),
      (P : Matrix _ _ R) * fromBlocks A C 0 B * (Q : Matrix _ _ R) =
        fromBlocks A 0 0 B := by
  obtain ⟨X, Y, hXY⟩ := h
  refine ⟨upperRightBlockUnit Y, upperRightBlockUnit (-X), ?_⟩
  change fromBlocks 1 Y 0 1 * fromBlocks A C 0 B * fromBlocks 1 (-X) 0 1 =
    fromBlocks A 0 0 B
  have hsub : -(A * X) + (C + Y * B) = 0 := by
    rw [← hXY]
    abel
  simp [fromBlocks_multiply, hsub]

/-- Additive forward direction of Roth's theorem over an arbitrary ring `R`: if
`A * X + Y * B = C`, then `fromBlocks A C 0 B` and `fromBlocks A 0 0 B` are equivalent via
block-unitriangular matrices. -/
theorem exists_equiv_fromBlocks_of_sylvester_add
    {A : Matrix m p R} {B : Matrix q n R} {C : Matrix m n R}
    (h : ∃ (X : Matrix p n R) (Y : Matrix m q R), A * X + Y * B = C) :
    ∃ (P : (Matrix (m ⊕ q) (m ⊕ q) R)ˣ) (Q : (Matrix (p ⊕ n) (p ⊕ n) R)ˣ),
      (P : Matrix _ _ R) * fromBlocks A C 0 B * (Q : Matrix _ _ R) =
        fromBlocks A 0 0 B := by
  obtain ⟨X, Y, hXY⟩ := h
  refine exists_equiv_fromBlocks_of_sylvester_sub ⟨X, -Y, ?_⟩
  simpa [sub_eq_add_neg] using hXY

end RingForward

section CommRingRank

variable {R m p q n : Type*} [CommRing R] [Finite m] [Fintype p] [Fintype q] [Fintype n]

/-- Over a commutative ring, solvability of `A * X - Y * B = C` implies
`(fromBlocks A C 0 B).rank = (fromBlocks A 0 0 B).rank`. -/
theorem rank_fromBlocks_eq_of_sylvester_sub
    {A : Matrix m p R} {B : Matrix q n R} {C : Matrix m n R}
    (h : ∃ (X : Matrix p n R) (Y : Matrix m q R), A * X - Y * B = C) :
    (fromBlocks A C 0 B).rank = (fromBlocks A 0 0 B).rank := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨P, Q, hPQ⟩ := exists_equiv_fromBlocks_of_sylvester_sub h
  have hP : IsUnit (P : Matrix (m ⊕ q) (m ⊕ q) R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hQ : IsUnit (Q : Matrix (p ⊕ n) (p ⊕ n) R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
  rw [← hPQ, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQ,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]

/-- Over a commutative ring, solvability of `A * X + Y * B = C` implies
`(fromBlocks A C 0 B).rank = (fromBlocks A 0 0 B).rank`. -/
theorem rank_fromBlocks_eq_of_sylvester_add
    {A : Matrix m p R} {B : Matrix q n R} {C : Matrix m n R}
    (h : ∃ (X : Matrix p n R) (Y : Matrix m q R), A * X + Y * B = C) :
    (fromBlocks A C 0 B).rank = (fromBlocks A 0 0 B).rank := by
  obtain ⟨X, Y, hXY⟩ := h
  refine rank_fromBlocks_eq_of_sylvester_sub ⟨X, -Y, ?_⟩
  simpa [sub_eq_add_neg] using hXY

end CommRingRank

/-! ### 2. Matrix Equivalence and Equal Rank over a Field -/

section FieldEquivRank

variable {K α β : Type*} [Field K] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private noncomputable def compRangeEquivOfIsCompl (f : (β → K) →ₗ[K] (α → K))
    {C : Submodule K (β → K)} (hC : IsCompl C (LinearMap.ker f)) :
    C ≃ₗ[K] LinearMap.range f :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨f x.1, x.1, rfl⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul f c x.1) }
    ⟨by
      intro x y hxy
      have hdiff : x.1 - y.1 ∈ C ⊓ LinearMap.ker f :=
        ⟨C.sub_mem x.2 y.2, LinearMap.mem_ker.mpr (by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy)⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
      exact Subtype.ext hdiff,
    by
      rintro ⟨y, x, rfl⟩
      have hx : x ∈ C ⊔ LinearMap.ker f := hC.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨c, hc, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      change f c = f (c + k)
      rw [map_add, LinearMap.mem_ker.mp hk, add_zero]⟩

private def matrixUnitOfLinearEquiv {γ : Type*} [Fintype γ] [DecidableEq γ]
    (e : (γ → K) ≃ₗ[K] (γ → K)) : (Matrix γ γ K)ˣ where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  inv_val := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [hcomp, LinearMap.toMatrix'_id]

/-- Over any field `K`, two matrices `M₁, M₂ : Matrix α β K` of equal rank are equivalent via
invertible left and right multipliers `P` and `Q`. -/
theorem exists_equiv_of_rank_eq (M₁ M₂ : Matrix α β K) (h : M₁.rank = M₂.rank) :
    ∃ (P : (Matrix α α K)ˣ) (Q : (Matrix β β K)ˣ),
      (P : Matrix α α K) * M₁ * (Q : Matrix β β K) = M₂ := by
  let f₁ : (β → K) →ₗ[K] (α → K) := M₁.mulVecLin
  let f₂ : (β → K) →ₗ[K] (α → K) := M₂.mulVecLin
  have hfinR : finrank K (LinearMap.range f₁) = finrank K (LinearMap.range f₂) := h
  let eR : LinearMap.range f₂ ≃ₗ[K] LinearMap.range f₁ :=
    LinearEquiv.ofFinrankEq _ _ hfinR.symm
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (LinearMap.ker f₁)
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl (LinearMap.ker f₂)
  let e₁ : C₁ ≃ₗ[K] LinearMap.range f₁ := compRangeEquivOfIsCompl f₁ hC₁.symm
  let e₂ : C₂ ≃ₗ[K] LinearMap.range f₂ := compRangeEquivOfIsCompl f₂ hC₂.symm
  have hrn₁ := f₁.finrank_range_add_finrank_ker
  have hrn₂ := f₂.finrank_range_add_finrank_ker
  have hfinK : finrank K (LinearMap.ker f₂) = finrank K (LinearMap.ker f₁) := by omega
  let eK : LinearMap.ker f₂ ≃ₗ[K] LinearMap.ker f₁ := LinearEquiv.ofFinrankEq _ _ hfinK
  let s₂ := Submodule.prodEquivOfIsCompl C₂ (LinearMap.ker f₂) hC₂.symm
  let s₁ := Submodule.prodEquivOfIsCompl C₁ (LinearMap.ker f₁) hC₁.symm
  let ψ : (β → K) ≃ₗ[K] (β → K) :=
    s₂.symm.trans ((LinearEquiv.prodCongr (e₂.trans (eR.trans e₁.symm)) eK).trans s₁)
  obtain ⟨D₁, hD₁⟩ := Submodule.exists_isCompl (LinearMap.range f₁)
  obtain ⟨D₂, hD₂⟩ := Submodule.exists_isCompl (LinearMap.range f₂)
  let t₁ := Submodule.prodEquivOfIsCompl (LinearMap.range f₁) D₁ hD₁
  let t₂ := Submodule.prodEquivOfIsCompl (LinearMap.range f₂) D₂ hD₂
  have hcd₁ : finrank K (LinearMap.range f₁) + finrank K D₁ = finrank K (α → K) := by
    rw [← t₁.finrank_eq, finrank_prod]
  have hcd₂ : finrank K (LinearMap.range f₂) + finrank K D₂ = finrank K (α → K) := by
    rw [← t₂.finrank_eq, finrank_prod]
  have hfinD : finrank K D₁ = finrank K D₂ := by omega
  let eD : D₁ ≃ₗ[K] D₂ := LinearEquiv.ofFinrankEq _ _ hfinD
  let φ : (α → K) ≃ₗ[K] (α → K) :=
    t₁.symm.trans ((LinearEquiv.prodCongr eR.symm eD).trans t₂)
  refine ⟨matrixUnitOfLinearEquiv φ, matrixUnitOfLinearEquiv ψ, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have hmul :
      Matrix.toLin' ((matrixUnitOfLinearEquiv φ : Matrix α α K) * M₁ *
        (matrixUnitOfLinearEquiv ψ : Matrix β β K)) x = φ (f₁ (ψ x)) := by
    change ((LinearMap.toMatrix' φ.toLinearMap) * M₁ *
      (LinearMap.toMatrix' ψ.toLinearMap)).mulVec x = φ (M₁.mulVec (ψ x))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hψx : (LinearMap.toMatrix' ψ.toLinearMap).mulVec x = ψ x :=
      congrArg (fun g ↦ g x) (Matrix.toLin'_toMatrix' ψ.toLinearMap)
    rw [hψx]
    exact congrArg (fun g ↦ g (M₁.mulVec (ψ x))) (Matrix.toLin'_toMatrix' φ.toLinearMap)
  rw [hmul]
  obtain ⟨⟨c, k⟩, hck⟩ := s₂.surjective x
  have hψ : ψ x = (e₁.symm (eR (e₂ c))).1 + (eK k).1 := by
    rw [← hck]
    simp [ψ, s₂, s₁]
  have hf₁ψ : f₁ (ψ x) = (eR (e₂ c)).1 := by
    rw [hψ, map_add, LinearMap.mem_ker.mp (eK k).2, add_zero]
    exact congrArg Subtype.val (e₁.apply_symm_apply (eR (e₂ c)))
  have hf₂x : f₂ x = (e₂ c).1 := by
    have hxsum : c.1 + k.1 = x := by
      simpa [s₂] using hck
    rw [← hxsum, map_add, LinearMap.mem_ker.mp k.2, add_zero]
    rfl
  have hrange_eq : (⟨f₁ (ψ x), ψ x, rfl⟩ : LinearMap.range f₁) = eR (e₂ c) :=
    Subtype.ext hf₁ψ
  have hφ : φ (f₁ (ψ x)) = (eR.symm (eR (e₂ c))).1 := by
    have ht : t₁ (⟨f₁ (ψ x), ψ x, rfl⟩, (0 : D₁)) = f₁ (ψ x) := by
      simp [t₁]
    conv_lhs => rw [← ht]
    simp [φ, t₁, t₂, hrange_eq]
  change φ (f₁ (ψ x)) = f₂ x
  rw [hφ, eR.symm_apply_apply, hf₂x]

/-- Over any field `K`, two matrices `M₁, M₂ : Matrix α β K` are equivalent via invertible left
and right multipliers if and only if `M₁.rank = M₂.rank`. -/
theorem exists_equiv_iff_rank_eq (M₁ M₂ : Matrix α β K) :
    (∃ (P : (Matrix α α K)ˣ) (Q : (Matrix β β K)ˣ),
      (P : Matrix α α K) * M₁ * (Q : Matrix β β K) = M₂) ↔ M₁.rank = M₂.rank := by
  refine ⟨?_, exists_equiv_of_rank_eq M₁ M₂⟩
  rintro ⟨P, Q, rfl⟩
  have hP : IsUnit (P : Matrix α α K).det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  have hQ : IsUnit (Q : Matrix β β K).det := (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQ,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]

end FieldEquivRank

/-! ### 3. Roth's Generalized Sylvester Theorem over a Field -/

section FieldRoth

variable {K m p q n : Type*} [Field K]

private def quiverHom {U₁ V₁ U₂ V₂ : Type*}
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup U₂] [Module K U₂] [AddCommGroup V₂] [Module K V₂]
    (R₁ : U₁ →ₗ[K] V₁) (R₂ : U₂ →ₗ[K] V₂) :
    Submodule K ((U₁ →ₗ[K] U₂) × (V₁ →ₗ[K] V₂)) where
  carrier := {f | f.2.comp R₁ = R₂.comp f.1}
  zero_mem' := by simp
  add_mem' := fun {f g} hf hg ↦ by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    simp only [Prod.snd_add, Prod.fst_add, LinearMap.add_comp, LinearMap.comp_add, hf, hg]
  smul_mem' := fun c {f} hf ↦ by
    rw [Set.mem_ofPred_eq] at hf ⊢
    simp only [Prod.smul_snd, Prod.smul_fst, LinearMap.smul_comp, LinearMap.comp_smul, hf]

private def inlProj {a b : Type*} : ((a ⊕ b) → K) →ₗ[K] (a → K) where
  toFun v := v ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def inrProj {a b : Type*} : ((a ⊕ b) → K) →ₗ[K] (b → K) where
  toFun v := v ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def inlEmb {a b : Type*} : (a → K) →ₗ[K] ((a ⊕ b) → K) where
  toFun v := Sum.elim v 0
  map_add' _ _ := by ext x; cases x <;> simp
  map_smul' _ _ := by ext x; cases x <;> simp

private def inrEmb {a b : Type*} : (b → K) →ₗ[K] ((a ⊕ b) → K) where
  toFun v := Sum.elim 0 v
  map_add' _ _ := by ext x; cases x <;> simp
  map_smul' _ _ := by ext x; cases x <;> simp

private lemma blocks_mulVec_inl [Fintype p] [Fintype n]
    (A : Matrix m p K) (C : Matrix m n K) (B : Matrix q n K) (v : (p ⊕ n) → K) :
    (fromBlocks A C 0 B).mulVec v ∘ Sum.inl =
      A.mulVec (v ∘ Sum.inl) + C.mulVec (v ∘ Sum.inr) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma blocks_mulVec_inr [Fintype p] [Fintype n]
    (A : Matrix m p K) (C : Matrix m n K) (B : Matrix q n K) (v : (p ⊕ n) → K) :
    (fromBlocks A C 0 B).mulVec v ∘ Sum.inr = B.mulVec (v ∘ Sum.inr) := by
  ext j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private def quiverHomZeroEquiv [Fintype p] [Fintype n]
    (A : Matrix m p K) (B : Matrix q n K) :
    quiverHom (K := K) B.mulVecLin (fromBlocks A 0 0 B).mulVecLin ≃ₗ[K]
      quiverHom (K := K) B.mulVecLin A.mulVecLin ×
      quiverHom (K := K) B.mulVecLin B.mulVecLin where
  toFun f :=
    (⟨((inlProj (K := K) (a := p) (b := n)).comp f.1.1,
        (inlProj (K := K) (a := m) (b := q)).comp f.1.2), by
        apply LinearMap.ext; intro x; ext k
        have h := congrFun (congrArg (fun g ↦ g x) f.2) (Sum.inl k)
        have hm := congrFun (blocks_mulVec_inl A 0 B (f.1.1 x)) k
        rw [Matrix.zero_mulVec, add_zero] at hm
        simpa [inlProj] using h.trans hm⟩,
     ⟨((inrProj (K := K) (a := p) (b := n)).comp f.1.1,
        (inrProj (K := K) (a := m) (b := q)).comp f.1.2), by
        apply LinearMap.ext; intro x; ext k
        have h := congrFun (congrArg (fun g ↦ g x) f.2) (Sum.inr k)
        have hm := congrFun (blocks_mulVec_inr A 0 B (f.1.1 x)) k
        simpa [inrProj] using h.trans hm⟩)
  invFun u :=
    ⟨((inlEmb (K := K) (a := p) (b := n)).comp u.1.1.1 +
        (inrEmb (K := K) (a := p) (b := n)).comp u.2.1.1,
      (inlEmb (K := K) (a := m) (b := q)).comp u.1.1.2 +
        (inrEmb (K := K) (a := m) (b := q)).comp u.2.1.2), by
      apply LinearMap.ext; intro x; ext k
      cases k with
      | inl j =>
        have h1 := congrFun (congrArg (fun g ↦ g x) u.1.2) j
        have hm := congrFun (blocks_mulVec_inl A 0 B
          ((inlEmb (K := K) (a := p) (b := n)) (u.1.1.1 x) +
            (inrEmb (K := K) (a := p) (b := n)) (u.2.1.1 x))) j
        have hinl : ((inlEmb (K := K) (a := p) (b := n)) (u.1.1.1 x) +
            (inrEmb (K := K) (a := p) (b := n)) (u.2.1.1 x)) ∘ Sum.inl =
            u.1.1.1 x := by ext r; simp [inlEmb, inrEmb]
        rw [hinl, Matrix.zero_mulVec, add_zero] at hm
        simpa [inlEmb, inrEmb] using h1.trans hm.symm
      | inr j =>
        have h2 := congrFun (congrArg (fun g ↦ g x) u.2.2) j
        have hm := congrFun (blocks_mulVec_inr A 0 B
          ((inlEmb (K := K) (a := p) (b := n)) (u.1.1.1 x) +
            (inrEmb (K := K) (a := p) (b := n)) (u.2.1.1 x))) j
        have hinr : ((inlEmb (K := K) (a := p) (b := n)) (u.1.1.1 x) +
            (inrEmb (K := K) (a := p) (b := n)) (u.2.1.1 x)) ∘ Sum.inr =
            u.2.1.1 x := by ext r; simp [inlEmb, inrEmb]
        rw [hinr] at hm
        simpa [inlEmb, inrEmb] using h2.trans hm.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| Prod.ext
    (by apply LinearMap.ext; intro x; ext k
        cases k <;> simp [inlEmb, inrEmb, inlProj, inrProj])
    (by apply LinearMap.ext; intro x; ext k
        cases k <;> simp [inlEmb, inrEmb, inlProj, inrProj])
  right_inv u := Prod.ext
    (Subtype.ext <| Prod.ext
      (by apply LinearMap.ext; intro x; ext k; simp [inlEmb, inrEmb, inlProj])
      (by apply LinearMap.ext; intro x; ext k; simp [inlEmb, inrEmb, inlProj]))
    (Subtype.ext <| Prod.ext
      (by apply LinearMap.ext; intro x; ext k; simp [inlEmb, inrEmb, inrProj])
      (by apply LinearMap.ext; intro x; ext k; simp [inlEmb, inrEmb, inrProj]))

private def quiverHomIncl [Fintype p] [Fintype n]
    (A : Matrix m p K) (C : Matrix m n K) (B : Matrix q n K) :
    quiverHom (K := K) B.mulVecLin A.mulVecLin →ₗ[K]
      quiverHom (K := K) B.mulVecLin (fromBlocks A C 0 B).mulVecLin where
  toFun f :=
    ⟨((inlEmb (K := K) (a := p) (b := n)).comp f.1.1,
      (inlEmb (K := K) (a := m) (b := q)).comp f.1.2), by
      apply LinearMap.ext; intro x; ext k
      cases k with
      | inl j =>
        have h1 := congrFun (congrArg (fun g ↦ g x) f.2) j
        have hm := congrFun (blocks_mulVec_inl A C B
          ((inlEmb (K := K) (a := p) (b := n)) (f.1.1 x))) j
        have h0 : ((inlEmb (K := K) (a := p) (b := n)) (f.1.1 x)) ∘ Sum.inr = 0 := rfl
        have h2 : ((inlEmb (K := K) (a := p) (b := n)) (f.1.1 x)) ∘ Sum.inl = f.1.1 x := rfl
        rw [h0, h2, Matrix.mulVec_zero, add_zero] at hm
        simpa [inlEmb] using h1.trans hm.symm
      | inr j =>
        have hm := congrFun (blocks_mulVec_inr A C B
          ((inlEmb (K := K) (a := p) (b := n)) (f.1.1 x))) j
        have h0 : ((inlEmb (K := K) (a := p) (b := n)) (f.1.1 x)) ∘ Sum.inr = 0 := rfl
        rw [h0, Matrix.mulVec_zero] at hm
        simpa [inlEmb] using hm.symm⟩
  map_add' _ _ := Subtype.ext <| Prod.ext (LinearMap.comp_add _ _ _) (LinearMap.comp_add _ _ _)
  map_smul' _ _ := Subtype.ext <| Prod.ext (LinearMap.comp_smul _ _ _) (LinearMap.comp_smul _ _ _)

private def quiverHomProj [Fintype p] [Fintype n]
    (A : Matrix m p K) (C : Matrix m n K) (B : Matrix q n K) :
    quiverHom (K := K) B.mulVecLin (fromBlocks A C 0 B).mulVecLin →ₗ[K]
      quiverHom (K := K) B.mulVecLin B.mulVecLin where
  toFun f :=
    ⟨((inrProj (K := K) (a := p) (b := n)).comp f.1.1,
      (inrProj (K := K) (a := m) (b := q)).comp f.1.2), by
      apply LinearMap.ext; intro x; ext k
      have h := congrFun (congrArg (fun g ↦ g x) f.2) (Sum.inr k)
      have hm := congrFun (blocks_mulVec_inr A C B (f.1.1 x)) k
      simpa [inrProj] using h.trans hm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma quiverHomIncl_injective [Fintype p] [Fintype n]
    (A : Matrix m p K) (C : Matrix m n K) (B : Matrix q n K) :
    Function.Injective (quiverHomIncl (K := K) A C B) := by
  intro f g hfg
  apply Subtype.ext
  apply Prod.ext
  · apply LinearMap.ext; intro x; ext k
    have h := congrFun (congrArg (fun u ↦ u.1.1 x) hfg) (Sum.inl k)
    simpa [quiverHomIncl, inlEmb] using h
  · apply LinearMap.ext; intro x; ext k
    have h := congrFun (congrArg (fun u ↦ u.1.2 x) hfg) (Sum.inl k)
    simpa [quiverHomIncl, inlEmb] using h

private lemma range_quiverHomIncl_eq_ker_quiverHomProj [Fintype p] [Fintype n]
    (A : Matrix m p K) (C : Matrix m n K) (B : Matrix q n K) :
    LinearMap.range (quiverHomIncl (K := K) A C B) =
      LinearMap.ker (quiverHomProj (K := K) A C B) := by
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    apply Prod.ext
    · apply LinearMap.ext; intro x; ext k; simp [quiverHomProj, quiverHomIncl, inrProj, inlEmb]
    · apply LinearMap.ext; intro x; ext k; simp [quiverHomProj, quiverHomIncl, inrProj, inlEmb]
  · intro hf
    have hf1 : ∀ x k, f.1.1 x (Sum.inr k) = 0 := fun x k ↦
      congrFun (congrArg (fun u ↦ u.1.1 x) hf) k
    have hf2 : ∀ x k, f.1.2 x (Sum.inr k) = 0 := fun x k ↦
      congrFun (congrArg (fun u ↦ u.1.2 x) hf) k
    refine ⟨⟨((inlProj (K := K) (a := p) (b := n)).comp f.1.1,
      (inlProj (K := K) (a := m) (b := q)).comp f.1.2), ?_⟩, ?_⟩
    · apply LinearMap.ext; intro x; ext k
      have h := congrFun (congrArg (fun g ↦ g x) f.2) (Sum.inl k)
      have hm := congrFun (blocks_mulVec_inl A C B (f.1.1 x)) k
      have h0 : f.1.1 x ∘ Sum.inr = 0 := funext (hf1 x)
      rw [h0, Matrix.mulVec_zero, add_zero] at hm
      simpa [inlProj] using h.trans hm
    · apply Subtype.ext
      apply Prod.ext
      · apply LinearMap.ext; intro x; ext k
        cases k with
        | inl j => simp [quiverHomIncl, inlEmb, inlProj]
        | inr j => simp [quiverHomIncl, inlEmb, hf1 x j]
      · apply LinearMap.ext; intro x; ext k
        cases k with
        | inl j => simp [quiverHomIncl, inlEmb, inlProj]
        | inr j => simp [quiverHomIncl, inlEmb, hf2 x j]

private def quiverHomEquivOfEquiv
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (B : Matrix q n K) (M N : Matrix (m ⊕ q) (p ⊕ n) K)
    (P : (Matrix (m ⊕ q) (m ⊕ q) K)ˣ) (Q : (Matrix (p ⊕ n) (p ⊕ n) K)ˣ)
    (hPQ : (P : Matrix _ _ K) * M * (Q : Matrix _ _ K) = N) :
    quiverHom (K := K) B.mulVecLin M.mulVecLin ≃ₗ[K]
      quiverHom (K := K) B.mulVecLin N.mulVecLin := by
  have hPM : P.val * M = N * (Q⁻¹).val := by
    rw [← hPQ, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hPinvN : (P⁻¹).val * N = M * Q.val := by
    rw [← hPQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  refine
    { toFun := fun f ↦
        ⟨((Q⁻¹).val.mulVecLin.comp f.1.1, P.val.mulVecLin.comp f.1.2), by
          apply LinearMap.ext; intro x
          have hx : f.1.2 (B.mulVec x) = M.mulVec (f.1.1 x) :=
            congrArg (fun g ↦ g x) f.2
          change P.val.mulVec (f.1.2 (B.mulVec x)) = N.mulVec ((Q⁻¹).val.mulVec (f.1.1 x))
          rw [hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPM]⟩
      invFun := fun g ↦
        ⟨(Q.val.mulVecLin.comp g.1.1, (P⁻¹).val.mulVecLin.comp g.1.2), by
          apply LinearMap.ext; intro x
          have hx : g.1.2 (B.mulVec x) = N.mulVec (g.1.1 x) :=
            congrArg (fun h ↦ h x) g.2
          change (P⁻¹).val.mulVec (g.1.2 (B.mulVec x)) = M.mulVec (Q.val.mulVec (g.1.1 x))
          rw [hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPinvN]⟩
      map_add' := fun f g ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply LinearMap.ext; intro x
          exact map_add (Q⁻¹).val.mulVecLin (f.1.1 x) (g.1.1 x)
        · apply LinearMap.ext; intro x
          exact map_add P.val.mulVecLin (f.1.2 x) (g.1.2 x)
      map_smul' := fun c f ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply LinearMap.ext; intro x
          exact map_smul (Q⁻¹).val.mulVecLin c (f.1.1 x)
        · apply LinearMap.ext; intro x
          exact map_smul P.val.mulVecLin c (f.1.2 x)
      left_inv := fun f ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply LinearMap.ext; intro x
          change Q.val.mulVec ((Q⁻¹).val.mulVec (f.1.1 x)) = f.1.1 x
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
        · apply LinearMap.ext; intro x
          change (P⁻¹).val.mulVec (P.val.mulVec (f.1.2 x)) = f.1.2 x
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun g ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply LinearMap.ext; intro x
          change (Q⁻¹).val.mulVec (Q.val.mulVec (g.1.1 x)) = g.1.1 x
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        · apply LinearMap.ext; intro x
          change P.val.mulVec ((P⁻¹).val.mulVec (g.1.2 x)) = g.1.2 x
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }

/-- **Roth's theorem for generalized Sylvester equations (matrix-equivalence form).**
Over any field `K`, the equation `A * X - Y * B = C` has a solution `(X, Y)` if and only if
`fromBlocks A C 0 B` and `fromBlocks A 0 0 B` are equivalent via invertible left and right
multipliers. -/
theorem exists_sylvester_sub_iff_exists_equiv
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A : Matrix m p K) (B : Matrix q n K) (C : Matrix m n K) :
    (∃ (X : Matrix p n K) (Y : Matrix m q K), A * X - Y * B = C) ↔
      ∃ (P : (Matrix (m ⊕ q) (m ⊕ q) K)ˣ) (Q : (Matrix (p ⊕ n) (p ⊕ n) K)ˣ),
        (P : Matrix _ _ K) * fromBlocks A C 0 B * (Q : Matrix _ _ K) =
          fromBlocks A 0 0 B := by
  refine ⟨exists_equiv_fromBlocks_of_sylvester_sub, ?_⟩
  rintro ⟨P, Q, hPQ⟩
  let eEquiv := quiverHomEquivOfEquiv (K := K) B (fromBlocks A C 0 B) (fromBlocks A 0 0 B) P Q hPQ
  let eSplit := quiverHomZeroEquiv (K := K) A B
  have hfinC :
      finrank K (quiverHom (K := K) B.mulVecLin (fromBlocks A C 0 B).mulVecLin) =
        finrank K (quiverHom (K := K) B.mulVecLin A.mulVecLin) +
        finrank K (quiverHom (K := K) B.mulVecLin B.mulVecLin) := by
    rw [(eEquiv.trans eSplit).finrank_eq, finrank_prod]
  have hker :
      finrank K (LinearMap.ker (quiverHomProj (K := K) A C B)) =
        finrank K (quiverHom (K := K) B.mulVecLin A.mulVecLin) := by
    rw [← range_quiverHomIncl_eq_ker_quiverHomProj A C B,
      LinearMap.finrank_range_of_inj (quiverHomIncl_injective A C B)]
  have hrn := LinearMap.finrank_range_add_finrank_ker (quiverHomProj (K := K) A C B)
  have hrange_fin :
      finrank K (LinearMap.range (quiverHomProj (K := K) A C B)) =
        finrank K (quiverHom (K := K) B.mulVecLin B.mulVecLin) := by
    omega
  have hrange_top : LinearMap.range (quiverHomProj (K := K) A C B) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrange_fin
  let idHom : quiverHom (K := K) B.mulVecLin B.mulVecLin :=
    ⟨(LinearMap.id, LinearMap.id), rfl⟩
  have hid_mem : idHom ∈ LinearMap.range (quiverHomProj (K := K) A C B) := by
    rw [hrange_top]
    trivial
  obtain ⟨s, hs⟩ := hid_mem
  have hs1 : ∀ x k, s.1.1 x (Sum.inr k) = x k := fun x k ↦
    congrFun (congrArg (fun u ↦ u.1.1 x) hs) k
  let X₀ : Matrix p n K :=
    LinearMap.toMatrix' ((inlProj (K := K) (a := p) (b := n)).comp s.1.1)
  let Y₀ : Matrix m q K :=
    LinearMap.toMatrix' ((inlProj (K := K) (a := m) (b := q)).comp s.1.2)
  refine ⟨-X₀, -Y₀, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro x; ext j
  have hcomm := congrFun (congrArg (fun g ↦ g x) s.2) (Sum.inl j)
  have hm := congrFun (blocks_mulVec_inl A C B (s.1.1 x)) j
  have hinr : s.1.1 x ∘ Sum.inr = x := funext (hs1 x)
  have hinl : s.1.1 x ∘ Sum.inl = X₀.mulVec x := by
    have hmat := Matrix.toLin'_toMatrix' ((inlProj (K := K) (a := p) (b := n)).comp s.1.1)
    exact (congrArg (fun f ↦ f x) hmat).symm
  have hY : s.1.2 (B.mulVec x) (Sum.inl j) = (Y₀ * B).mulVec x j := by
    have hmat := Matrix.toLin'_toMatrix' ((inlProj (K := K) (a := m) (b := q)).comp s.1.2)
    have h1 : Y₀.mulVec (B.mulVec x) j = s.1.2 (B.mulVec x) (Sum.inl j) :=
      congrFun (congrArg (fun f ↦ f (B.mulVec x)) hmat) j
    rw [← h1, Matrix.mulVec_mulVec]
  rw [hinl, hinr] at hm
  have hmain : (Y₀ * B).mulVec x j = (A * X₀).mulVec x j + C.mulVec x j := by
    have htr := hcomm.trans hm
    simpa [hY, Matrix.mulVec_mulVec] using htr
  change (A * (-X₀) - (-Y₀) * B).mulVec x j = C.mulVec x j
  simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.neg_mulVec, Pi.neg_apply, hmain]
  ring

/-- **Roth's theorem for generalized Sylvester equations (rank form).**
Over any field `K`, the equation `A * X - Y * B = C` has a solution `(X, Y)` if and only if
`(fromBlocks A C 0 B).rank = (fromBlocks A 0 0 B).rank`. -/
theorem exists_sylvester_sub_iff_rank_fromBlocks_eq
    [Finite m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p K) (B : Matrix q n K) (C : Matrix m n K) :
    (∃ (X : Matrix p n K) (Y : Matrix m q K), A * X - Y * B = C) ↔
      (fromBlocks A C 0 B).rank = (fromBlocks A 0 0 B).rank := by
  classical
  have := Fintype.ofFinite m
  exact (exists_sylvester_sub_iff_exists_equiv A B C).trans
    (exists_equiv_iff_rank_eq (fromBlocks A C 0 B) (fromBlocks A 0 0 B))

/-- **Roth's theorem for additive generalized Sylvester equations (matrix-equivalence form).**
Over any field `K`, the equation `A * X + Y * B = C` has a solution `(X, Y)` if and only if
`fromBlocks A C 0 B` and `fromBlocks A 0 0 B` are equivalent via invertible left and right
multipliers. -/
theorem exists_sylvester_add_iff_exists_equiv
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    (A : Matrix m p K) (B : Matrix q n K) (C : Matrix m n K) :
    (∃ (X : Matrix p n K) (Y : Matrix m q K), A * X + Y * B = C) ↔
      ∃ (P : (Matrix (m ⊕ q) (m ⊕ q) K)ˣ) (Q : (Matrix (p ⊕ n) (p ⊕ n) K)ˣ),
        (P : Matrix _ _ K) * fromBlocks A C 0 B * (Q : Matrix _ _ K) =
          fromBlocks A 0 0 B := by
  have hiff :
      (∃ (X : Matrix p n K) (Y : Matrix m q K), A * X + Y * B = C) ↔
        (∃ (X : Matrix p n K) (Y : Matrix m q K), A * X - Y * B = C) := by
    refine ⟨fun ⟨X, Y, h⟩ ↦ ⟨X, -Y, by simpa [sub_eq_add_neg] using h⟩,
      fun ⟨X, Y, h⟩ ↦ ⟨X, -Y, by simpa [sub_eq_add_neg] using h⟩⟩
  exact hiff.trans (exists_sylvester_sub_iff_exists_equiv A B C)

/-- **Roth's theorem for additive generalized Sylvester equations (rank form).**
Over any field `K`, the equation `A * X + Y * B = C` has a solution `(X, Y)` if and only if
`(fromBlocks A C 0 B).rank = (fromBlocks A 0 0 B).rank`. -/
theorem exists_sylvester_add_iff_rank_fromBlocks_eq
    [Finite m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p K) (B : Matrix q n K) (C : Matrix m n K) :
    (∃ (X : Matrix p n K) (Y : Matrix m q K), A * X + Y * B = C) ↔
      (fromBlocks A C 0 B).rank = (fromBlocks A 0 0 B).rank := by
  classical
  have := Fintype.ofFinite m
  exact (exists_sylvester_add_iff_exists_equiv A B C).trans
    (exists_equiv_iff_rank_eq (fromBlocks A C 0 B) (fromBlocks A 0 0 B))

end FieldRoth

/-! ### 4. Block-Diagonal Rank Additivity and Rank Obstruction -/

section BlockRank

variable {K m p q n : Type*} [Field K] [Fintype p] [Fintype n]

private def rangeFromBlocksZeroHom (A : Matrix m p K) (B : Matrix q n K) :
    LinearMap.range (fromBlocks A 0 0 B).mulVecLin →ₗ[K]
      LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin where
  toFun w :=
    (⟨w.1 ∘ Sum.inl, by
      obtain ⟨y, hy⟩ := w.2
      refine ⟨y ∘ Sum.inl, ?_⟩
      ext i
      have hi := congrFun hy (Sum.inl i)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi⟩,
     ⟨w.1 ∘ Sum.inr, by
      obtain ⟨y, hy⟩ := w.2
      refine ⟨y ∘ Sum.inr, ?_⟩
      ext j
      have hj := congrFun hy (Sum.inr j)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hj⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def rangeFromBlocksZeroEquiv (A : Matrix m p K) (B : Matrix q n K) :
    LinearMap.range (fromBlocks A 0 0 B).mulVecLin ≃ₗ[K]
      LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin :=
  LinearEquiv.ofBijective (rangeFromBlocksZeroHom A B)
    ⟨by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
      have h1 := congrArg (fun u ↦ (u.1 : m → K)) h
      have h2 := congrArg (fun u ↦ (u.2 : q → K)) h
      refine Subtype.ext ?_
      ext x
      cases x with
      | inl i => exact congrFun h1 i
      | inr j => exact congrFun h2 j,
    by
      rintro ⟨⟨u, x, rfl⟩, ⟨v, y, rfl⟩⟩
      refine ⟨⟨Sum.elim (A.mulVec x) (B.mulVec y), Sum.elim x y, ?_⟩, ?_⟩
      · ext z
        cases z with
        | inl i => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        | inr j => simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · apply Prod.ext <;> apply Subtype.ext <;> ext z <;> rfl⟩

/-- Over any field `K`, the rank of a block-diagonal matrix `fromBlocks A 0 0 B` equals
`A.rank + B.rank`. -/
theorem rank_fromBlocks_zero₁₂_zero₂₁ (A : Matrix m p K) (B : Matrix q n K) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  rw [Matrix.rank, (rangeFromBlocksZeroEquiv (K := K) A B).finrank_eq, finrank_prod,
    Matrix.rank, Matrix.rank]

/-- Over any field `K`, the rank of `fromBlocks A C 0 B` is at least `C.rank`. -/
theorem rank_le_rank_fromBlocks_zero₂₁ (A : Matrix m p K) (C : Matrix m n K) (B : Matrix q n K) :
    C.rank ≤ (fromBlocks A C 0 B).rank := by
  have hsub : (fromBlocks A C 0 B).submatrix Sum.inl Sum.inr = C := by
    ext i j
    simp
  simpa [hsub] using Matrix.rank_submatrix_le (fromBlocks A C 0 B) Sum.inl Sum.inr

/-- If `A.rank + B.rank < C.rank` over a field `K`, then `A * X - Y * B = C` admits no
solution `(X, Y)`. -/
theorem not_exists_sylvester_sub_of_rank_add_lt
    [Finite m] [Fintype q]
    {A : Matrix m p K} {B : Matrix q n K} {C : Matrix m n K}
    (hlt : A.rank + B.rank < C.rank) :
    ¬ ∃ (X : Matrix p n K) (Y : Matrix m q K), A * X - Y * B = C := by
  intro h
  have hr := (exists_sylvester_sub_iff_rank_fromBlocks_eq A B C).mp h
  rw [rank_fromBlocks_zero₁₂_zero₂₁] at hr
  have hle := rank_le_rank_fromBlocks_zero₂₁ A C B
  omega

/-- If `A.rank + B.rank < C.rank` over a field `K`, then `A * X + Y * B = C` admits no
solution `(X, Y)`. -/
theorem not_exists_sylvester_add_of_rank_add_lt
    [Finite m] [Fintype q]
    {A : Matrix m p K} {B : Matrix q n K} {C : Matrix m n K}
    (hlt : A.rank + B.rank < C.rank) :
    ¬ ∃ (X : Matrix p n K) (Y : Matrix m q K), A * X + Y * B = C := by
  intro h
  have hr := (exists_sylvester_add_iff_rank_fromBlocks_eq A B C).mp h
  rw [rank_fromBlocks_zero₁₂_zero₂₁] at hr
  have hle := rank_le_rank_fromBlocks_zero₂₁ A C B
  omega

end BlockRank

/-! ### 5. Concrete Solvable and Unsolvable Witnesses -/

section Witnesses

private def projZero (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private def projOne (K : Type*) [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

private lemma projZero_mul_one (K : Type*) [Ring K] :
    projZero K * (1 : Matrix (Fin 2) (Fin 2) K) - (0 : Matrix (Fin 2) (Fin 2) K) * projZero K =
      projZero K := by
  simp

private lemma not_exists_sylvester_sub_projZero_projOne (K : Type*) [Ring K] [Nontrivial K] :
    ¬ ∃ (X Y : Matrix (Fin 2) (Fin 2) K),
      projZero K * X - Y * projZero K = projOne K := by
  rintro ⟨X, Y, h⟩
  have h11 := congrFun (congrFun h 1) 1
  simp [projZero, projOne, Matrix.mul_apply] at h11

/-- Concrete solvable witness for `A * X - Y * B = C` on `Fin 2` over `ℚ`. -/
theorem exists_sylvester_sub_solvable_fin_two_rat :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℚ),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      ∃ (X Y : Matrix (Fin 2) (Fin 2) ℚ), A * X - Y * B = C := by
  refine ⟨projZero ℚ, projZero ℚ, projZero ℚ, ?_, ?_, ?_, 1, 0, projZero_mul_one ℚ⟩
  all_goals
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [projZero] at h00

/-- Concrete unsolvable witness for `A * X - Y * B = C` on `Fin 2` over `ℚ`. -/
theorem exists_sylvester_sub_unsolvable_fin_two_rat :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℚ),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      ¬ ∃ (X Y : Matrix (Fin 2) (Fin 2) ℚ), A * X - Y * B = C := by
  refine ⟨projZero ℚ, projZero ℚ, projOne ℚ, ?_, ?_, ?_,
    not_exists_sylvester_sub_projZero_projOne ℚ⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [projZero] at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [projZero] at h00
  · intro h; have h11 := congrFun (congrFun h 1) 1; simp [projOne] at h11

/-- Concrete solvable witness for `A * X - Y * B = C` on `Fin 2` over `ZMod 2`. -/
theorem exists_sylvester_sub_solvable_fin_two_zmod_two :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) (ZMod 2)),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      ∃ (X Y : Matrix (Fin 2) (Fin 2) (ZMod 2)), A * X - Y * B = C := by
  refine ⟨projZero (ZMod 2), projZero (ZMod 2), projZero (ZMod 2), ?_, ?_, ?_,
    1, 0, projZero_mul_one (ZMod 2)⟩
  all_goals
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [projZero] at h00

/-- Concrete unsolvable witness for `A * X - Y * B = C` on `Fin 2` over `ZMod 2`. -/
theorem exists_sylvester_sub_unsolvable_fin_two_zmod_two :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) (ZMod 2)),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      ¬ ∃ (X Y : Matrix (Fin 2) (Fin 2) (ZMod 2)), A * X - Y * B = C := by
  refine ⟨projZero (ZMod 2), projZero (ZMod 2), projOne (ZMod 2), ?_, ?_, ?_,
    not_exists_sylvester_sub_projZero_projOne (ZMod 2)⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [projZero] at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [projZero] at h00
  · intro h; have h11 := congrFun (congrFun h 1) 1; simp [projOne] at h11

end Witnesses

end Matrix
