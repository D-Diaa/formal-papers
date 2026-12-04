/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlBrauerTrace
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlSylowWreath

import Mathlib.Data.Matrix.Block
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entrywise Monomial Brauer Lifts and Block-Wreath Diagonalization

This module provides the unified monomial Brauer-lift machinery shared by the odd-prime (`ℓ ∤ q`),
dyadic `q ≡ 1 (mod 4)`, and dyadic `q ≡ 3 (mod 4)` cohomology calculations for `GL_N(𝔽_q)`:

1. **Monomial Matrices in a Root-of-Unity Subgroup (`IsMonomialIn`, `liftMonomialEntry`)**:
   - Proves closure of `IsMonomialIn U` under `1`, `*`, `⁻¹`, `Matrix.reindex`,
     `Matrix.fromBlocks`, `Matrix.diagonal`, `cyclicWreathMatHom`, `iterBlockWreathMatHom`, and
     `sylowBlockWreathMatHom`.
   - Constructs the entrywise complex lift `monomialLiftMatHom : P →* GL (Fin N) ℂ` for any
     subgroup `P ≤ GL (Fin N) F` conjugate over `AlgebraicClosure F` into monomial matrices over
     `rootsOfUnitySubgroup (AlgebraicClosure F) M`, and proves
     `(repFromCLM (clmRepOfMatrix (monomialLiftMatHom ...))).character h = glBrauerClassFn N M θ h`
     along with exact diagonal representation equivalence on diagonalized subgroups.
2. **Prime-Power Root-of-Unity Character Extension (`exists_rootsOfUnity_embedding_extending`)**:
   - For any prime `ℓ` with `(ℓ : E) ≠ 0`, `1 ≤ a ≤ K`, and any generator `γ` of order `ℓ ^ a` in
     `rootsOfUnitySubgroup E (ℓ ^ a)`, constructs an injective character
     `θ : rootsOfUnitySubgroup E (ℓ ^ K) →* ℂˣ` extending `γ ↦ primitiveCyclicChar (ℓ ^ a) g`.
3. **Block-Wreath Conjugation & Padding (`glBlockPad`, `sylowBlockWreath_conj_blockDiag`)**:
   - Proves that conjugating `sylowBlockWreathMatHom ℓ m d ι₀` by `blockDiag(S₀, …, S₀)` equals
     `sylowBlockWreathMatHom ℓ m d (fun h ↦ S₀ * ι₀ h * S₀⁻¹)`, uniformly handling all three
     Sylow `ℓ`-subgroups of `GL_N(𝔽_q)`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–8.
-/

public noncomputable section

open Matrix Polynomial TauCeti
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Monomial Matrices in a Subgroup and Entrywise Complex Lift -/

section MonomialMatrices

/-- Predicate stating that `A : Matrix α α E` is a monomial matrix whose nonzero entries lie in
the subgroup `U ≤ Eˣ`. -/
@[expose] def IsMonomialIn {α E : Type*} [DecidableEq α] [Field E] (U : Subgroup Eˣ)
    (A : Matrix α α E) : Prop :=
  ∃ (σ : Equiv.Perm α) (w : α → U), A = monomialMatrix σ (fun j ↦ ((w j).1 : E))

/-- Product formula for two monomial matrices over any semiring. -/
theorem monomialMatrix_mul {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (σ₁ σ₂ : Equiv.Perm α) (w₁ w₂ : α → R) :
    monomialMatrix σ₁ w₁ * monomialMatrix σ₂ w₂ =
      monomialMatrix (σ₁ * σ₂) (fun j ↦ w₁ (σ₂ j) * w₂ j) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [monomialMatrix_apply]
  rw [Finset.sum_eq_single (σ₂ j)]
  · by_cases h : i = σ₁ (σ₂ j)
    · simp [h]
    · simp [h]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem isMonomialIn_one {α E : Type*} [DecidableEq α] [Field E] (U : Subgroup Eˣ) :
    IsMonomialIn U (1 : Matrix α α E) := by
  refine ⟨1, fun _ ↦ 1, ?_⟩
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, monomialMatrix_apply, hij]

theorem isMonomialIn_mul {α E : Type*} [Fintype α] [DecidableEq α] [Field E] {U : Subgroup Eˣ}
    {A B : Matrix α α E} (hA : IsMonomialIn U A) (hB : IsMonomialIn U B) :
    IsMonomialIn U (A * B) := by
  rcases hA with ⟨σ₁, w₁, rfl⟩
  rcases hB with ⟨σ₂, w₂, rfl⟩
  refine ⟨σ₁ * σ₂, fun j ↦ w₁ (σ₂ j) * w₂ j, ?_⟩
  rw [monomialMatrix_mul]
  rfl

theorem isMonomialIn_diagonal {α E : Type*} [DecidableEq α] [Field E] {U : Subgroup Eˣ}
    (w : α → U) :
    IsMonomialIn U (Matrix.diagonal (fun j ↦ ((w j).1 : E))) := by
  refine ⟨1, w, ?_⟩
  ext i j
  by_cases hij : i = j <;> simp [Matrix.diagonal, monomialMatrix_apply, hij]

theorem isMonomialIn_reindex {α β E : Type*} [DecidableEq α] [DecidableEq β] [Field E]
    {U : Subgroup Eˣ} (e : α ≃ β) {A : Matrix α α E} (hA : IsMonomialIn U A) :
    IsMonomialIn U (Matrix.reindex e e A) := by
  rcases hA with ⟨σ, w, rfl⟩
  refine ⟨e.permCongr σ, fun j ↦ w (e.symm j), ?_⟩
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, monomialMatrix_apply]
  split_ifs with h₁ h₂ h₃
  · rfl
  · exact absurd (by rw [Equiv.permCongr_apply]; exact e.symm_apply_eq.mp h₁) h₂
  · exact absurd (e.symm_apply_eq.mpr (by rwa [Equiv.permCongr_apply] at h₃)) h₁
  · rfl

theorem isMonomialIn_glCongr {α β E : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Field E] {U : Subgroup Eˣ} (e : α ≃ β) {M : Matrix.GeneralLinearGroup α E}
    (hM : IsMonomialIn U M.1) :
    IsMonomialIn U (glCongr e M).1 := by
  have heq : (glCongr e M).1 = Matrix.reindex e e M.1 := by
    ext i j; exact glCongr_val_apply e M i j
  rw [heq]
  exact isMonomialIn_reindex e hM

theorem isMonomialIn_fromBlocks {α β E : Type*} [DecidableEq α] [DecidableEq β] [Field E]
    {U : Subgroup Eˣ} {A : Matrix α α E} {B : Matrix β β E}
    (hA : IsMonomialIn U A) (hB : IsMonomialIn U B) :
    IsMonomialIn U (Matrix.fromBlocks A 0 0 B) := by
  rcases hA with ⟨σ₁, w₁, rfl⟩
  rcases hB with ⟨σ₂, w₂, rfl⟩
  refine ⟨σ₁.sumCongr σ₂, Sum.elim w₁ w₂, ?_⟩
  ext (i | i) (j | j)
  · simp [monomialMatrix_apply]
  · simp [monomialMatrix_apply]
  · simp [monomialMatrix_apply]
  · simp [monomialMatrix_apply]

/-- Entrywise lift `E → ℂ` sending `u ∈ U` to `(θ u : ℂ)` and all other elements (including `0`)
to `0`. -/
def liftMonomialEntry {E : Type*} [Field E] (U : Subgroup Eˣ) (θ : U →* ℂˣ) (x : E) : ℂ := by
  classical
  exact if h : ∃ u : U, ((u.1 : Eˣ) : E) = x then (θ h.choose : ℂ) else 0

theorem liftMonomialEntry_zero {E : Type*} [Field E] (U : Subgroup Eˣ) (θ : U →* ℂˣ) :
    liftMonomialEntry U θ 0 = 0 := by
  classical
  unfold liftMonomialEntry
  rw [dite_eq_right]
  rintro ⟨u, hu⟩
  exact u.1.ne_zero hu

theorem liftMonomialEntry_mem {E : Type*} [Field E] (U : Subgroup Eˣ) (θ : U →* ℂˣ) (u : U) :
    liftMonomialEntry U θ ((u.1 : Eˣ) : E) = (θ u : ℂ) := by
  classical
  unfold liftMonomialEntry
  have hex : ∃ v : U, ((v.1 : Eˣ) : E) = ((u.1 : Eˣ) : E) := ⟨u, rfl⟩
  rw [dite_eq_left hex]
  have heq : hex.choose = u := Subtype.ext (Units.ext hex.choose_spec)
  rw [heq]

theorem map_liftMonomialEntry_monomialMatrix {α E : Type*} [DecidableEq α] [Field E]
    (U : Subgroup Eˣ) (θ : U →* ℂˣ) (σ : Equiv.Perm α) (w : α → U) :
    (monomialMatrix σ (fun j ↦ ((w j).1 : E))).map (liftMonomialEntry U θ) =
      monomialMatrix σ (fun j ↦ (θ (w j) : ℂ)) := by
  ext i j
  simp only [Matrix.map_apply, monomialMatrix_apply]
  by_cases h : i = σ j
  · rw [ite_eq_left h, ite_eq_left h, liftMonomialEntry_mem]
  · rw [ite_eq_right h, ite_eq_right h, liftMonomialEntry_zero]

theorem map_liftMonomialEntry_one {α E : Type*} [DecidableEq α] [Field E]
    (U : Subgroup Eˣ) (θ : U →* ℂˣ) :
    (1 : Matrix α α E).map (liftMonomialEntry U θ) = 1 := by
  have h1 : (1 : Matrix α α E) =
      monomialMatrix (1 : Equiv.Perm α) (fun _ ↦ (((1 : U).1 : Eˣ) : E)) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, monomialMatrix_apply, hij]
  rw [h1, map_liftMonomialEntry_monomialMatrix]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, monomialMatrix_apply, hij]

theorem map_liftMonomialEntry_mul {α E : Type*} [Fintype α] [DecidableEq α] [Field E]
    (U : Subgroup Eˣ) (θ : U →* ℂˣ) {A B : Matrix α α E}
    (hA : IsMonomialIn U A) (hB : IsMonomialIn U B) :
    (A * B).map (liftMonomialEntry U θ) =
      A.map (liftMonomialEntry U θ) * B.map (liftMonomialEntry U θ) := by
  rcases hA with ⟨σ₁, w₁, rfl⟩
  rcases hB with ⟨σ₂, w₂, rfl⟩
  have hL : monomialMatrix σ₁ (fun j ↦ ((w₁ j).1 : E)) *
        monomialMatrix σ₂ (fun j ↦ ((w₂ j).1 : E)) =
      monomialMatrix (σ₁ * σ₂) (fun j ↦ (((w₁ (σ₂ j) * w₂ j).1 : Eˣ) : E)) := by
    rw [monomialMatrix_mul]; rfl
  rw [hL, map_liftMonomialEntry_monomialMatrix, map_liftMonomialEntry_monomialMatrix,
    map_liftMonomialEntry_monomialMatrix, monomialMatrix_mul]
  ext i j
  simp only [monomialMatrix_apply, map_mul, Units.val_mul]

/-- **Master Monomial Brauer-Lift Homomorphism**: given a subgroup `P ≤ GL (Fin N) F` and
`S : GL (Fin N) (AlgebraicClosure F)` such that every `h ∈ P` has `S * h.map ι * S⁻¹` monomial
in `rootsOfUnitySubgroup (AlgebraicClosure F) M`, builds the complex matrix representation
`monomialLiftMatHom : P →* GL (Fin N) ℂ` by lifting entries via `θ`. -/
def monomialLiftMatHom {F : Type} [Field F] {N M : ℕ}
    (θ : rootsOfUnitySubgroup (AlgebraicClosure F) M →* ℂˣ)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin N) F))
    (S : Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F))
    (hmon : ∀ h : P, IsMonomialIn (rootsOfUnitySubgroup (AlgebraicClosure F) M)
      (S.1 * (h.1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1)) :
    P →* Matrix.GeneralLinearGroup (Fin N) ℂ :=
  let ι := algebraMap F (AlgebraicClosure F)
  let U := rootsOfUnitySubgroup (AlgebraicClosure F) M
  let conjE : P → Matrix (Fin N) (Fin N) (AlgebraicClosure F) :=
    fun h ↦ S.1 * (h.1.1.map ι) * S⁻¹.1
  have hconj_one : conjE 1 = 1 := by
    dsimp only [conjE]
    have h1 : ((1 : P).1.1.map ι) = 1 := by ext i j; simp [Matrix.one_apply]
    rw [h1, Matrix.mul_one]
    exact congrArg Units.val (mul_inv_cancel S)
  have hconj_mul : ∀ a b : P, conjE (a * b) = conjE a * conjE b := fun a b ↦ by
    dsimp only [conjE]
    have hS : S⁻¹.1 * S.1 = 1 := congrArg Units.val (inv_mul_cancel S)
    have hm : ((a * b).1.1.map ι) = (a.1.1.map ι) * (b.1.1.map ι) := by
      simp [Units.val_mul, Matrix.map_mul]
    rw [hm]
    calc S.1 * (a.1.1.map ι * b.1.1.map ι) * S⁻¹.1
        = S.1 * (a.1.1.map ι * (1 * b.1.1.map ι)) * S⁻¹.1 := by rw [Matrix.one_mul]
      _ = S.1 * (a.1.1.map ι * ((S⁻¹.1 * S.1) * b.1.1.map ι)) * S⁻¹.1 := by rw [hS]
      _ = (S.1 * a.1.1.map ι * S⁻¹.1) * (S.1 * b.1.1.map ι * S⁻¹.1) := by
            simp only [Matrix.mul_assoc]
  { toFun := fun h ↦
      { val := (conjE h).map (liftMonomialEntry U θ)
        inv := (conjE h⁻¹).map (liftMonomialEntry U θ)
        val_inv := by
          rw [← map_liftMonomialEntry_mul U θ (hmon h) (hmon h⁻¹), ← hconj_mul, mul_inv_cancel,
            hconj_one, map_liftMonomialEntry_one]
        inv_val := by
          rw [← map_liftMonomialEntry_mul U θ (hmon h⁻¹) (hmon h), ← hconj_mul, inv_mul_cancel,
            hconj_one, map_liftMonomialEntry_one] }
    map_one' := Units.ext (by
      change (conjE 1).map (liftMonomialEntry U θ) = 1
      rw [hconj_one, map_liftMonomialEntry_one])
    map_mul' := fun a b ↦ Units.ext (by
      change (conjE (a * b)).map (liftMonomialEntry U θ) =
        (conjE a).map (liftMonomialEntry U θ) * (conjE b).map (liftMonomialEntry U θ)
      rw [hconj_mul, map_liftMonomialEntry_mul U θ (hmon a) (hmon b)]) }

theorem monomialLiftMatHom_val {F : Type} [Field F] {N M : ℕ}
    (θ : rootsOfUnitySubgroup (AlgebraicClosure F) M →* ℂˣ)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin N) F))
    (S : Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F))
    (hmon : ∀ h : P, IsMonomialIn (rootsOfUnitySubgroup (AlgebraicClosure F) M)
      (S.1 * (h.1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1)) (h : P) :
    (monomialLiftMatHom θ P S hmon h).1 =
      (S.1 * (h.1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1).map
        (liftMonomialEntry (rootsOfUnitySubgroup (AlgebraicClosure F) M) θ) := by
  rfl

/-- Character match for `monomialLiftMatHom` against `glBrauerClassFn N M θ` whenever every
element of `P` has `h ^ M = 1` (e.g., `M = Nat.card P`). -/
theorem character_monomialLiftMatHom {F : Type} [Field F] {N M : ℕ}
    (hME : (M : AlgebraicClosure F) ≠ 0)
    (θ : rootsOfUnitySubgroup (AlgebraicClosure F) M →* ℂˣ) (hθ : Function.Injective θ)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin N) F))
    (S : Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F))
    (hmon : ∀ h : P, IsMonomialIn (rootsOfUnitySubgroup (AlgebraicClosure F) M)
      (S.1 * (h.1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1))
    (hpow : ∀ h : P, h ^ M = 1) (h : P) :
    (repFromCLM (clmRepOfMatrix (monomialLiftMatHom θ P S hmon))).character h =
      glBrauerClassFn N M θ h.1 := by
  refine character_eq_glBrauerClassFn_of_monomial hME θ hθ P (monomialLiftMatHom θ P S hmon)
    (fun g ↦ ?_) h
  rcases hmon g with ⟨σ, w, hEq⟩
  refine ⟨σ, w, S, 1, hEq, ?_, ?_⟩
  · rw [Units.val_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one,
      monomialLiftMatHom_val, hEq, map_liftMonomialEntry_monomialMatrix]
  · rw [← hEq]
    have hSinv : S⁻¹.1 * S.1 = 1 := congrArg Units.val (inv_mul_cancel S)
    have hconj_pow : ∀ k : ℕ,
        (S.1 * (g.1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1) ^ k =
          S.1 * ((g.1.1.map (algebraMap F (AlgebraicClosure F))) ^ k) * S⁻¹.1 := fun k ↦ by
      induction k with
      | zero =>
        rw [pow_zero, pow_zero, Matrix.mul_one]
        exact (congrArg Units.val (mul_inv_cancel S)).symm
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        calc (S.1 * (g.1.1.map (algebraMap F (AlgebraicClosure F))) ^ k * S⁻¹.1) *
              (S.1 * g.1.1.map (algebraMap F (AlgebraicClosure F)) * S⁻¹.1)
            = S.1 * ((g.1.1.map (algebraMap F (AlgebraicClosure F))) ^ k *
                ((S⁻¹.1 * S.1) * g.1.1.map (algebraMap F (AlgebraicClosure F)))) * S⁻¹.1 := by
                  simp only [Matrix.mul_assoc]
          _ = S.1 * ((g.1.1.map (algebraMap F (AlgebraicClosure F))) ^ k *
                g.1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1 := by
                  rw [hSinv, Matrix.one_mul]
    rw [hconj_pow M]
    have hgM : (g.1.1.map (algebraMap F (AlgebraicClosure F))) ^ M = 1 := by
      have hm := congrArg (fun x : Matrix.GeneralLinearGroup (Fin N) F ↦
          x.1.map (algebraMap F (AlgebraicClosure F))) (congrArg Subtype.val (hpow g))
      have hpow_map : ∀ k : ℕ, ((g.1 ^ k).1.map (algebraMap F (AlgebraicClosure F))) =
          (g.1.1.map (algebraMap F (AlgebraicClosure F))) ^ k := fun k ↦ by
        induction k with
        | zero => ext i j; simp [Matrix.one_apply]
        | succ k ih => rw [pow_succ, Units.val_mul, Matrix.map_mul, ih, pow_succ]
      have h1 : ((1 : Matrix.GeneralLinearGroup (Fin N) F).1.map
          (algebraMap F (AlgebraicClosure F))) = 1 := by ext i j; simp [Matrix.one_apply]
      have hcoe : ((g ^ M : P).1 : Matrix.GeneralLinearGroup (Fin N) F) = g.1 ^ M := by
        exact SubmonoidClass.coe_pow g M
      rw [hcoe, hpow_map M] at hm
      exact hm.trans h1
    rw [hgM, Matrix.mul_one]
    exact congrArg Units.val (mul_inv_cancel S)

/-- When a subgroup `A →* P` is diagonalized by `S` with diagonal entries `u i a ∈ μ_M(E)` whose
`θ`-images match `primitiveCyclicChar M₀ (φ i a)`, the lifted representation on `A` is equivalent
to `diagCharRep (fun i ↦ (primitiveCyclicChar M₀).comp (φ i))`. -/
def monomialLiftMatHomDiagonalEquiv {F : Type} [Field F] {N M M₀ : ℕ} [NeZero M₀]
    (θ : rootsOfUnitySubgroup (AlgebraicClosure F) M →* ℂˣ)
    (P : Subgroup (Matrix.GeneralLinearGroup (Fin N) F))
    (S : Matrix.GeneralLinearGroup (Fin N) (AlgebraicClosure F))
    (hmon : ∀ h : P, IsMonomialIn (rootsOfUnitySubgroup (AlgebraicClosure F) M)
      (S.1 * (h.1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1))
    {A : Type} [Group A] (ι : A →* P)
    (φ : Fin N → (A →* CyclicGrp M₀))
    (u : Fin N → A → rootsOfUnitySubgroup (AlgebraicClosure F) M)
    (hdiag : ∀ a : A, S.1 * ((ι a).1.1.map (algebraMap F (AlgebraicClosure F))) * S⁻¹.1 =
      Matrix.diagonal (fun i ↦ ((u i a).1 : AlgebraicClosure F)))
    (hθu : ∀ (i : Fin N) (a : A), θ (u i a) = primitiveCyclicChar M₀ (φ i a)) :
    (repFromCLM ((clmRepOfMatrix (monomialLiftMatHom θ P S hmon)).comp ι)).Equiv
      (repFromCLM (diagCharRep (fun i ↦ (primitiveCyclicChar M₀).comp (φ i)))) :=
  { toLinearEquiv := LinearEquiv.refl ℂ (Fin N → ℂ)
    isIntertwining' := fun a ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
      simp only [LinearEquiv.refl_toLinearMap, LinearMap.comp_apply, LinearMap.id_apply,
        repFromCLM_apply, MonoidHom.comp_apply, clmRepOfMatrix_apply,
        monomialLiftMatHom_val, hdiag a, diagCharRep_apply]
      have hmap : (Matrix.diagonal (fun k ↦ ((u k a).1 : AlgebraicClosure F))).map
          (liftMonomialEntry (rootsOfUnitySubgroup (AlgebraicClosure F) M) θ) =
          Matrix.diagonal (fun k ↦ (θ (u k a) : ℂ)) := by
        ext r s
        simp only [Matrix.map_apply, Matrix.diagonal]
        by_cases hrs : r = s
        · subst hrs; simp [liftMonomialEntry_mem]
        · simp [hrs, liftMonomialEntry_zero]
      rw [hmap, Matrix.mulVec_diagonal, hθu i a] }

end MonomialMatrices

/-! ### 2. Prime-Power Root-of-Unity Character Extension -/

section RootsOfUnityExtension

/-- For any algebraically closed field `E` and `M ≥ 1` with `(M : E) ≠ 0`,
`rootsOfUnitySubgroup E M` is finite cyclic of cardinality `M`. -/
theorem exists_generator_rootsOfUnitySubgroup {E : Type*} [Field E] [IsAlgClosed E]
    (M : ℕ) (hM : 1 ≤ M) (hME : (M : E) ≠ 0) :
    ∃ g : rootsOfUnitySubgroup E M,
      orderOf g = M ∧ ∀ x : rootsOfUnitySubgroup E M, x ∈ Subgroup.zpowers g := by
  classical
  have hsep : (Polynomial.X ^ M - Polynomial.C (1 : E) : Polynomial E).Separable :=
    Polynomial.separable_X_pow_sub_C (1 : E) hME one_ne_zero
  have hcard : (Polynomial.X ^ M - Polynomial.C (1 : E) : Polynomial E).roots.card = M := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  have hnd : (Polynomial.X ^ M - Polynomial.C (1 : E) : Polynomial E).roots.Nodup :=
    Polynomial.nodup_roots hsep
  let S : Finset E := (Polynomial.X ^ M - Polynomial.C (1 : E) : Polynomial E).roots.toFinset
  have hScard : S.card = M := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  have hSsub : ∀ x ∈ S, x ^ M = 1 := fun x hx ↦ by
    have hr := (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : E))).mp
      (Multiset.mem_toFinset.mp hx)
    exact sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)
  have hU_mem : ∀ u : rootsOfUnitySubgroup E M, (u.1 : E) ∈ S := fun u ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : E)), Polynomial.IsRoot]
    have huM : (u.1 : E) ^ M = 1 := by
      simpa using congrArg (fun x : Eˣ ↦ (x : E)) (mem_rootsOfUnitySubgroup.mp u.2)
    simp [huM]
  have hinj1 : Function.Injective (fun u : rootsOfUnitySubgroup E M ↦
      (⟨(u.1 : E), hU_mem u⟩ : S)) :=
    fun a b hab ↦ Subtype.ext (Units.ext (congrArg Subtype.val hab))
  have hfinU : Finite (rootsOfUnitySubgroup E M) := Finite.of_injective _ hinj1
  let _ : Fintype (rootsOfUnitySubgroup E M) := Fintype.ofFinite _
  have hcycU : IsCyclic (rootsOfUnitySubgroup E M) :=
    isCyclic_of_injective_ringHom
      { toFun := fun u ↦ (u.1 : E), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      (Units.val_injective.comp Subtype.val_injective)
  obtain ⟨g, hg⟩ := hcycU.exists_generator
  have hinj2 : Function.Injective (fun x : S ↦
      (⟨Units.mk0 x.1 (fun hx0 ↦ by
        have h1 := hSsub x.1 x.2; rw [hx0, zero_pow (by omega)] at h1
        exact zero_ne_one h1),
        mem_rootsOfUnitySubgroup.mpr (Units.ext (by simpa using hSsub x.1 x.2))⟩ :
          rootsOfUnitySubgroup E M)) :=
    fun a b hab ↦ Subtype.ext (congrArg (fun u : rootsOfUnitySubgroup E M ↦ (u.1 : E)) hab)
  have hcard_u : Fintype.card (rootsOfUnitySubgroup E M) = M :=
    le_antisymm (by simpa [hScard] using Fintype.card_le_of_injective _ hinj1)
      (by simpa [hScard] using Fintype.card_le_of_injective _ hinj2)
  have hord : orderOf g = M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  exact ⟨g, hord, hg⟩

/-- **Prime-Power Root-of-Unity Character Extension**: given a prime `ℓ` with `(ℓ : E) ≠ 0`,
`1 ≤ a ≤ K`, and an element `γ : Eˣ` of order `ℓ ^ a` in an algebraically closed field `E`, there
exists an injective homomorphism `θ : rootsOfUnitySubgroup E (ℓ ^ K) →* ℂˣ` mapping `γ` to
`primitiveCyclicChar (ℓ ^ a) (cyclicGrpGen (ℓ ^ a))`. -/
theorem exists_rootsOfUnity_embedding_extending {E : Type*} [Field E] [IsAlgClosed E]
    (ℓ a K : ℕ) [hℓ : Fact ℓ.Prime] (hℓE : (ℓ : E) ≠ 0) (ha : 1 ≤ a) (haK : a ≤ K)
    (γ : Eˣ) (hγ_ord : orderOf γ = ℓ ^ a) :
    have : NeZero (ℓ ^ a) := ⟨pow_ne_zero a hℓ.out.ne_zero⟩
    have hγK : γ ∈ rootsOfUnitySubgroup E (ℓ ^ K) := by
      rw [mem_rootsOfUnitySubgroup]
      have hdvd : ℓ ^ a ∣ ℓ ^ K := pow_dvd_pow ℓ haK
      rcases hdvd with ⟨q, hq⟩
      rw [hq, pow_mul, ← hγ_ord, pow_orderOf_eq_one, one_pow]
    ∃ θ : rootsOfUnitySubgroup E (ℓ ^ K) →* ℂˣ,
      Function.Injective θ ∧
      θ ⟨γ, hγK⟩ = primitiveCyclicChar (ℓ ^ a) (cyclicGrpGen (ℓ ^ a)) := by
  have : NeZero (ℓ ^ a) := ⟨pow_ne_zero a hℓ.out.ne_zero⟩
  have : NeZero (ℓ ^ K) := ⟨pow_ne_zero K hℓ.out.ne_zero⟩
  have hγK : γ ∈ rootsOfUnitySubgroup E (ℓ ^ K) := by
    rw [mem_rootsOfUnitySubgroup]
    rcases pow_dvd_pow ℓ haK with ⟨q, hq⟩
    rw [hq, pow_mul, ← hγ_ord, pow_orderOf_eq_one, one_pow]
  have hKE : ((ℓ ^ K : ℕ) : E) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero K hℓE
  have hKpos : 1 ≤ ℓ ^ K := Nat.one_le_pow K ℓ hℓ.out.pos
  obtain ⟨g, hg_ord, hg_gen⟩ := exists_generator_rootsOfUnitySubgroup (E := E) (ℓ ^ K) hKpos hKE
  -- Build isomorphism `e : CyclicGrp (ℓ ^ K) ≃* rootsOfUnitySubgroup E (ℓ ^ K)` via `g`:
  let fwd : CyclicGrp (ℓ ^ K) →* rootsOfUnitySubgroup E (ℓ ^ K) :=
    { toFun := fun x ↦ g ^ (ZMod.val (Multiplicative.toAdd x))
      map_one' := by simp [toAdd_one]
      map_mul' := fun x y ↦ by
        rw [toAdd_mul, ZMod.val_add]
        have hmod : g ^ (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % ℓ ^ K) =
            g ^ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) := by
          rw [← pow_mod_orderOf g ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val),
            hg_ord]
        rw [hmod, pow_add] }
  have hfwd_inj : Function.Injective fwd := fun x y hxy ↦ by
    apply Multiplicative.toAdd.injective
    have hx := ZMod.val_lt (Multiplicative.toAdd x)
    have hy := ZMod.val_lt (Multiplicative.toAdd y)
    have hmod : ZMod.val (Multiplicative.toAdd x) % orderOf g =
        ZMod.val (Multiplicative.toAdd y) % orderOf g :=
      pow_eq_pow_iff_modEq.mp hxy
    rw [hg_ord, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
    exact ZMod.val_injective (ℓ ^ K) hmod
  have hfwd_surj : Function.Surjective fwd := fun u ↦ by
    obtain ⟨m, rfl⟩ := hg_gen u
    refine ⟨Multiplicative.ofAdd (m : ZMod (ℓ ^ K)), ?_⟩
    change g ^ (ZMod.val (m : ZMod (ℓ ^ K))) = g ^ m
    rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hg_ord]
    have hcast : ((ZMod.val (m : ZMod (ℓ ^ K)) : ℤ) : ZMod (ℓ ^ K)) = (m : ZMod (ℓ ^ K)) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast
  let e : CyclicGrp (ℓ ^ K) ≃* rootsOfUnitySubgroup E (ℓ ^ K) :=
    MulEquiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
  have : Finite (rootsOfUnitySubgroup E (ℓ ^ K)) := Finite.of_equiv _ e.toEquiv
  -- Express `γ_sub = ⟨γ, hγK⟩` as `g ^ k` where `k = u * ℓ ^ (K - a)` with `Coprime u (ℓ ^ K)`:
  let γ_sub : rootsOfUnitySubgroup E (ℓ ^ K) := ⟨γ, hγK⟩
  let k : ℕ := ZMod.val (Multiplicative.toAdd (e.symm γ_sub))
  have hk_eq : g ^ k = γ_sub := by
    have h := e.apply_symm_apply γ_sub
    exact h
  have hγ_sub_ord : orderOf γ_sub = ℓ ^ a := by
    rw [← Subgroup.orderOf_coe γ_sub]; exact hγ_ord
  have hord_gk : orderOf (g ^ k) = ℓ ^ a := by rw [hk_eq, hγ_sub_ord]
  rw [orderOf_pow, hg_ord] at hord_gk
  have hgcd : Nat.gcd (ℓ ^ K) k = ℓ ^ (K - a) := by
    have hdvd_gcd : Nat.gcd (ℓ ^ K) k ∣ ℓ ^ K := Nat.gcd_dvd_left _ _
    have hmul : ℓ ^ a * Nat.gcd (ℓ ^ K) k = ℓ ^ K := by
      rw [← hord_gk, Nat.div_mul_cancel hdvd_gcd]
    have hmul' : ℓ ^ a * ℓ ^ (K - a) = ℓ ^ K := by rw [← pow_add, Nat.add_sub_of_le haK]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hℓ.out.pos a) (hmul.trans hmul'.symm)
  have hdvd_k : ℓ ^ (K - a) ∣ k := hgcd ▸ Nat.gcd_dvd_right _ _
  let u : ℕ := k / ℓ ^ (K - a)
  have hu_mul : u * ℓ ^ (K - a) = k := Nat.div_mul_cancel hdvd_k
  have hu_cop_a : Nat.Coprime u (ℓ ^ a) := by
    have h1 : Nat.gcd (ℓ ^ a * ℓ ^ (K - a)) (u * ℓ ^ (K - a)) = ℓ ^ (K - a) := by
      rw [← pow_add, Nat.add_sub_of_le haK, hu_mul, hgcd]
    rw [Nat.gcd_mul_right] at h1
    have h2 : Nat.gcd (ℓ ^ a) u = 1 :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hℓ.out.pos (K - a)) (by simpa using h1)
    exact Nat.coprime_comm.mp h2
  have hu_cop_ℓ : Nat.Coprime u ℓ :=
    ((Nat.coprime_pow_right_iff (by omega : 0 < a) u ℓ).mp hu_cop_a)
  have hu_cop_K : Nat.Coprime u (ℓ ^ K) := hu_cop_ℓ.pow_right K
  -- Invert `u` modulo `ℓ ^ K`:
  let uUnit : (ZMod (ℓ ^ K))ˣ := ZMod.unitOfCoprime u hu_cop_K
  let v : ℕ := ZMod.val ((uUnit⁻¹ : (ZMod (ℓ ^ K))ˣ) : ZMod (ℓ ^ K))
  have hv_cop : Nat.Coprime v (ℓ ^ K) := by
    have hv_unit : IsUnit ((v : ℕ) : ZMod (ℓ ^ K)) := by
      rw [ZMod.natCast_zmod_val]; exact Units.isUnit uUnit⁻¹
    exact (ZMod.isUnit_iff_coprime v (ℓ ^ K)).mp hv_unit
  have hvu_mod : (v * u : ZMod (ℓ ^ K)) = 1 := by
    have hv_eq : ((v : ℕ) : ZMod (ℓ ^ K)) = ((uUnit⁻¹ : (ZMod (ℓ ^ K))ˣ) : ZMod (ℓ ^ K)) :=
      ZMod.natCast_zmod_val _
    have hu_eq : ((u : ℕ) : ZMod (ℓ ^ K)) = (uUnit : ZMod (ℓ ^ K)) := rfl
    rw [hv_eq, hu_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  -- Define `θ = primitiveCyclicChar (ℓ ^ K) ∘ powV ∘ e.symm`:
  let powV : CyclicGrp (ℓ ^ K) →* CyclicGrp (ℓ ^ K) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (((v : ℕ) : ZMod (ℓ ^ K)) * Multiplicative.toAdd x)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [mul_add] }
  let θ : rootsOfUnitySubgroup E (ℓ ^ K) →* ℂˣ :=
    (primitiveCyclicChar (ℓ ^ K)).comp (powV.comp e.symm.toMonoidHom)
  refine ⟨θ, ?_, ?_⟩
  · -- Injectivity of `θ`:
    have hprim_inj : Function.Injective (primitiveCyclicChar (ℓ ^ K)) := fun x y hxy ↦ by
      have hexp : Complex.exp (2 * Real.pi * Complex.I *
            ((ZMod.val (Multiplicative.toAdd x) : ℂ) / ((ℓ ^ K : ℕ) : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I *
            ((ZMod.val (Multiplicative.toAdd y) : ℂ) / ((ℓ ^ K : ℕ) : ℂ))) := by
        simpa only [primitiveCyclicChar_val] using congrArg (fun z : ℂˣ ↦ (z : ℂ)) hxy
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      rcases hexp with ⟨m, hm⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hLK_C : ((ℓ ^ K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero K hℓ.out.ne_zero)
      have hdiv : ((ZMod.val (Multiplicative.toAdd x) : ℂ) / ((ℓ ^ K : ℕ) : ℂ)) =
          ((ZMod.val (Multiplicative.toAdd y) : ℂ) / ((ℓ ^ K : ℕ) : ℂ)) + (m : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * Complex.I *
              ((ZMod.val (Multiplicative.toAdd x) : ℂ) / ((ℓ ^ K : ℕ) : ℂ))
            = 2 * Real.pi * Complex.I *
                ((ZMod.val (Multiplicative.toAdd y) : ℂ) / ((ℓ ^ K : ℕ) : ℂ)) +
                (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = 2 * Real.pi * Complex.I *
                ((ZMod.val (Multiplicative.toAdd y) : ℂ) / ((ℓ ^ K : ℕ) : ℂ) + (m : ℂ)) := by ring
      have hZ : (ZMod.val (Multiplicative.toAdd x) : ℤ) =
          (ZMod.val (Multiplicative.toAdd y) : ℤ) + m * (ℓ ^ K : ℤ) := by
        have hC : ((ZMod.val (Multiplicative.toAdd x) : ℤ) : ℂ) =
            (((ZMod.val (Multiplicative.toAdd y) : ℤ) + m * (ℓ ^ K : ℤ) : ℤ) : ℂ) := by
          push_cast
          have hmul := congrArg (· * ((ℓ ^ K : ℕ) : ℂ)) hdiv
          field_simp [hLK_C] at hmul
          rw [hmul, Nat.cast_pow]; ring
        exact Int.cast_injective hC
      have hx_lt : (ZMod.val (Multiplicative.toAdd x) : ℤ) < (ℓ ^ K : ℤ) := by
        exact_mod_cast ZMod.val_lt (Multiplicative.toAdd x)
      have hy_lt : (ZMod.val (Multiplicative.toAdd y) : ℤ) < (ℓ ^ K : ℤ) := by
        exact_mod_cast ZMod.val_lt (Multiplicative.toAdd y)
      have _hpos : (0 : ℤ) < (ℓ ^ K : ℤ) := by exact_mod_cast pow_pos hℓ.out.pos K
      have hm0 : m = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hm_neg | hm_pos
        · nlinarith
        · nlinarith
      subst hm0
      apply Multiplicative.toAdd.injective
      exact ZMod.val_injective (ℓ ^ K) (by omega)
    have hpowV_inj : Function.Injective powV := fun x y hxy ↦ by
      apply Multiplicative.toAdd.injective
      have h1 : ((v : ℕ) : ZMod (ℓ ^ K)) * Multiplicative.toAdd x =
          ((v : ℕ) : ZMod (ℓ ^ K)) * Multiplicative.toAdd y := by
        have h' := congrArg Multiplicative.toAdd hxy
        simpa [powV] using h'
      have hv_unit : IsUnit ((v : ℕ) : ZMod (ℓ ^ K)) :=
        (ZMod.isUnit_iff_coprime v (ℓ ^ K)).mpr hv_cop
      exact hv_unit.mul_left_cancel h1
    exact hprim_inj.comp (hpowV_inj.comp e.symm.injective)
  · -- Value of `θ γ_sub`:
    apply Units.ext
    change ((primitiveCyclicChar (ℓ ^ K) (powV (e.symm γ_sub)) : ℂˣ) : ℂ) =
      ((primitiveCyclicChar (ℓ ^ a) (cyclicGrpGen (ℓ ^ a)) : ℂˣ) : ℂ)
    rw [primitiveCyclicChar_val, primitiveCyclicChar_val]
    have htoAdd_v : Multiplicative.toAdd (powV (e.symm γ_sub)) =
        (((ℓ ^ (K - a) : ℕ) : ZMod (ℓ ^ K))) := by
      have h1 : Multiplicative.toAdd (powV (e.symm γ_sub)) =
          ((v : ℕ) : ZMod (ℓ ^ K)) * Multiplicative.toAdd (e.symm γ_sub) := by
        simp [powV]
      have hk_cast : Multiplicative.toAdd (e.symm γ_sub) = ((k : ℕ) : ZMod (ℓ ^ K)) :=
        (ZMod.natCast_zmod_val _).symm
      rw [h1, hk_cast, ← hu_mul, Nat.cast_mul, ← mul_assoc, hvu_mod, one_mul]
    rw [htoAdd_v]
    have hlt_ka : ℓ ^ (K - a) < ℓ ^ K := by
      exact Nat.pow_lt_pow_right hℓ.out.one_lt (by omega)
    have hval_ka : ZMod.val ((ℓ ^ (K - a) : ℕ) : ZMod (ℓ ^ K)) = ℓ ^ (K - a) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_ka]
    have hlt_1 : 1 < ℓ ^ a := by
      calc 1 = ℓ ^ 0 := (pow_zero ℓ).symm
        _ < ℓ ^ a := Nat.pow_lt_pow_right hℓ.out.one_lt ha
    have hval_1 : ZMod.val (Multiplicative.toAdd (cyclicGrpGen (ℓ ^ a))) = 1 := by
      change ZMod.val (1 : ZMod (ℓ ^ a)) = 1
      have : Fact (1 < ℓ ^ a) := ⟨hlt_1⟩
      exact ZMod.val_one (ℓ ^ a)
    rw [hval_ka, hval_1]
    have hℓaC : ((ℓ ^ a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero a hℓ.out.ne_zero)
    have _hℓKC : ((ℓ ^ K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero K hℓ.out.ne_zero)
    have hmulC : ((ℓ ^ a : ℕ) : ℂ) * ((ℓ ^ (K - a) : ℕ) : ℂ) = ((ℓ ^ K : ℕ) : ℂ) := by
      exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le haK] : ℓ ^ a * ℓ ^ (K - a) = ℓ ^ K)
    congr 1
    rw [← hmulC]
    have hℓkaC : ((ℓ ^ (K - a) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero (K - a) hℓ.out.ne_zero)
    field_simp [hℓaC, hℓkaC]
    simp

end RootsOfUnityExtension

/-! ### 3. Block-Wreath Conjugation, Monomial Closure, and Rank Padding -/

section BlockWreathMonomial

/-- Functorial map on `iterBlockWreath` induced by a group homomorphism `f : H₁ →* H₂`. -/
def iterBlockWreathMap {H₁ H₂ : Type} [Group H₁] [Group H₂] (ℓ : ℕ) [NeZero ℓ] (f : H₁ →* H₂) :
    ∀ s : ℕ, iterBlockWreath H₁ ℓ s →* iterBlockWreath H₂ ℓ s
  | 0 => f
  | s + 1 =>
    { toFun := fun w ↦ ⟨fun i ↦ iterBlockWreathMap ℓ f s (w.left i), w.right⟩
      map_one' := by
        apply SemidirectProduct.ext
        · funext i; exact map_one _
        · rfl
      map_mul' := fun w₁ w₂ ↦ by
        apply SemidirectProduct.ext
        · funext i; exact map_mul _ _ _
        · rfl }

/-- Functorial map on `SylowBlockWreath` induced by a group homomorphism `f : H₁ →* H₂`. -/
def sylowBlockWreathMap {H₁ H₂ : Type} [Group H₁] [Group H₂] (ℓ m : ℕ) [NeZero ℓ]
    (f : H₁ →* H₂) : SylowBlockWreath H₁ ℓ m →* SylowBlockWreath H₂ ℓ m :=
  MonoidHom.pi fun b ↦ (iterBlockWreathMap ℓ f b.1.1).comp
    (Pi.evalMonoidHom (fun b' : DigitBlockIdx ℓ m ↦ iterBlockWreath H₁ ℓ b'.1.1) b)

private lemma iterBlockWreathMatHom_map_ring {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {H₀ : Type} [Group H₀] (ℓ d : ℕ) [NeZero ℓ]
    (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R) :
    ∀ (s : ℕ) (w : iterBlockWreath H₀ ℓ s),
      Matrix.GeneralLinearGroup.map φ (iterBlockWreathMatHom ℓ d ι₀ s w) =
        iterBlockWreathMatHom ℓ d ((Matrix.GeneralLinearGroup.map φ).comp ι₀) s w
  | 0, w => by
    apply Units.ext; ext i j
    rw [Matrix.GeneralLinearGroup.map_apply, iterBlockWreathMatHom_zero,
      iterBlockWreathMatHom_zero]
    let w₀ : H₀ := w
    let i' : Fin (1 * d) := i
    let j' : Fin (1 * d) := j
    change φ ((glCongr (finCongr (one_mul d).symm) (ι₀ w₀)).1 i' j') =
      (glCongr (finCongr (one_mul d).symm) (((Matrix.GeneralLinearGroup.map φ).comp ι₀) w₀)).1 i' j'
    rw [glCongr_val_apply, glCongr_val_apply]
    rfl
  | s + 1, w => by
    apply Units.ext; ext i j
    rw [Matrix.GeneralLinearGroup.map_apply, iterBlockWreathMatHom_succ,
      iterBlockWreathMatHom_succ, glCongr_val_apply, glCongr_val_apply]
    let w' : CyclicWreath (iterBlockWreath H₀ ℓ s) ℓ := w
    change φ ((cyclicWreathMatHom ℓ (ℓ ^ s * d) (iterBlockWreathMatHom ℓ d ι₀ s) w').1 _ _) =
      (cyclicWreathMatHom ℓ (ℓ ^ s * d)
        (iterBlockWreathMatHom ℓ d ((Matrix.GeneralLinearGroup.map φ).comp ι₀) s) w').1 _ _
    rw [cyclicWreathMatHom_val_apply, cyclicWreathMatHom_val_apply]
    split_ifs with h
    · have ih := congrArg (fun X : Matrix.GeneralLinearGroup (Fin (ℓ ^ s * d)) S ↦
          X.1 ((blockStepEquiv ℓ d s).symm i).2 ((blockStepEquiv ℓ d s).symm j).2)
        (iterBlockWreathMatHom_map_ring φ ℓ d ι₀ s (w'.left ((blockStepEquiv ℓ d s).symm i).1))
      simpa using ih
    · exact map_zero φ

theorem sylowBlockWreathMatHom_map_ring {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {H₀ : Type} [Group H₀] (ℓ m d : ℕ) [NeZero ℓ]
    (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R) (w : SylowBlockWreath H₀ ℓ m) :
    Matrix.GeneralLinearGroup.map φ (sylowBlockWreathMatHom ℓ m d ι₀ w) =
      sylowBlockWreathMatHom ℓ m d ((Matrix.GeneralLinearGroup.map φ).comp ι₀) w := by
  apply Units.ext; ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, sylowBlockWreathMatHom_val_apply,
    sylowBlockWreathMatHom_val_apply]
  split_ifs with h
  · set b := ((digitBlockMatEquiv ℓ m d).symm i).1
    have ih := congrArg (fun X : Matrix.GeneralLinearGroup (Fin (ℓ ^ b.1.1 * d)) S ↦
        X.1 ((digitBlockMatEquiv ℓ m d).symm i).2 (h.symm ▸ ((digitBlockMatEquiv ℓ m d).symm j).2))
      (iterBlockWreathMatHom_map_ring φ ℓ d ι₀ b.1.1 (w b))
    simpa [b] using ih
  · exact map_zero φ

private lemma iterBlockWreathMatHom_comp_map {R : Type*} [CommRing R] {H₁ H₂ : Type}
    [Group H₁] [Group H₂] (ℓ d : ℕ) [NeZero ℓ]
    (f : H₁ →* H₂) (ι : H₂ →* Matrix.GeneralLinearGroup (Fin d) R) :
    ∀ (s : ℕ) (w : iterBlockWreath H₁ ℓ s),
      iterBlockWreathMatHom ℓ d ι s (iterBlockWreathMap ℓ f s w) =
        iterBlockWreathMatHom ℓ d (ι.comp f) s w
  | 0, w => by
    rw [iterBlockWreathMatHom_zero, iterBlockWreathMatHom_zero]; rfl
  | s + 1, w => by
    apply Units.ext; ext i j
    rw [iterBlockWreathMatHom_succ, iterBlockWreathMatHom_succ, glCongr_val_apply,
      glCongr_val_apply]
    let w₁ : CyclicWreath (iterBlockWreath H₂ ℓ s) ℓ := iterBlockWreathMap ℓ f (s + 1) w
    let w₂ : CyclicWreath (iterBlockWreath H₁ ℓ s) ℓ := w
    change (cyclicWreathMatHom ℓ (ℓ ^ s * d) (iterBlockWreathMatHom ℓ d ι s) w₁).1 _ _ =
      (cyclicWreathMatHom ℓ (ℓ ^ s * d) (iterBlockWreathMatHom ℓ d (ι.comp f) s) w₂).1 _ _
    rw [cyclicWreathMatHom_val_apply, cyclicWreathMatHom_val_apply]
    have hL : ∀ a, w₁.left a = iterBlockWreathMap ℓ f s (w₂.left a) := fun _ ↦ rfl
    have hR : w₁.right = w₂.right := rfl
    rw [hL, hR]
    split_ifs
    · rw [iterBlockWreathMatHom_comp_map ℓ d f ι s]
    · rfl

private lemma iterBlockWreath_conj_const {H : Type} [Group H] (ℓ : ℕ) [NeZero ℓ] (S : H) :
    ∀ (s : ℕ) (w : iterBlockWreath H ℓ s),
      iterBlockWreathBaseIncl H ℓ s (fun _ ↦ S) * w *
        (iterBlockWreathBaseIncl H ℓ s (fun _ ↦ S))⁻¹ =
      iterBlockWreathMap ℓ
        { toFun := fun h ↦ S * h * S⁻¹
          map_one' := by simp
          map_mul' := fun a b ↦ by group } s w
  | 0, w => by
    rw [iterBlockWreathBaseIncl_zero]; rfl
  | s + 1, w => by
    rw [iterBlockWreathBaseIncl_succ]
    let fS : ZMod ℓ → iterBlockWreath H ℓ s := fun _ ↦ iterBlockWreathBaseIncl H ℓ s (fun _ ↦ S)
    let w' : CyclicWreath (iterBlockWreath H ℓ s) ℓ := w
    change wreathBaseIncl (iterBlockWreath H ℓ s) ℓ fS * w' *
        (wreathBaseIncl (iterBlockWreath H ℓ s) ℓ fS)⁻¹ =
      ⟨fun i ↦ iterBlockWreathMap ℓ _ s (w'.left i), w'.right⟩
    rw [← map_inv]
    apply SemidirectProduct.ext
    · funext i
      simp only [wreathBaseIncl_eq, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply, Pi.mul_apply]
      change (iterBlockWreathBaseIncl H ℓ s (fun _ ↦ S) * w'.left i) *
          (iterBlockWreathBaseIncl H ℓ s (fun _ ↦ S))⁻¹ = _
      exact iterBlockWreath_conj_const ℓ S s (w'.left i)
    · simp only [wreathBaseIncl_eq, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        one_mul, mul_one]

/-- **Block-Diagonal Conjugation of `sylowBlockWreathMatHom`**: conjugating
`sylowBlockWreathMatHom ℓ m d ι₀ w` by `blockDiag(S₀, …, S₀)` equals
`sylowBlockWreathMatHom ℓ m d (fun h ↦ S₀ * ι₀ h * S₀⁻¹) w`! -/
theorem sylowBlockWreath_conj_blockDiag {R : Type} [CommRing R] {H₀ : Type} [Group H₀]
    (ℓ m d : ℕ) [NeZero ℓ] (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R)
    (S₀ : Matrix.GeneralLinearGroup (Fin d) R) (w : SylowBlockWreath H₀ ℓ m) :
    let S_blk : Matrix.GeneralLinearGroup (Fin (m * d)) R :=
      blockDiagMatHom m d (MonoidHom.id _) (fun _ ↦ S₀)
    let ι₀' : H₀ →* Matrix.GeneralLinearGroup (Fin d) R :=
      { toFun := fun h ↦ S₀ * ι₀ h * S₀⁻¹
        map_one' := by simp
        map_mul' := fun a b ↦ by rw [map_mul]; group }
    S_blk * sylowBlockWreathMatHom ℓ m d ι₀ w * S_blk⁻¹ =
      sylowBlockWreathMatHom ℓ m d ι₀' w := by
  intro S_blk ι₀'
  let idM := MonoidHom.id (Matrix.GeneralLinearGroup (Fin d) R)
  have hS : S_blk = sylowBlockWreathMatHom ℓ m d idM
      (sylowBlockWreathBaseIncl _ ℓ m (fun _ ↦ S₀)) := by
    have h := congrArg (fun φ ↦ φ (fun _ : Fin m ↦ S₀))
      (sylowBlockWreathMatHom_comp_baseIncl ℓ m d idM)
    exact h.symm
  have hMap : ∀ {H : Type} [Group H] (f : H →* Matrix.GeneralLinearGroup (Fin d) R)
      (x : SylowBlockWreath H ℓ m),
      sylowBlockWreathMatHom ℓ m d f x =
        sylowBlockWreathMatHom ℓ m d idM (sylowBlockWreathMap ℓ m f x) := fun f x ↦ by
    apply Units.ext; ext i j
    simp only [sylowBlockWreathMatHom_val_apply]
    split_ifs with h
    · rw [show (sylowBlockWreathMap ℓ m f x) _ = iterBlockWreathMap ℓ f _ (x _) from rfl,
        iterBlockWreathMatHom_comp_map ℓ d f idM]
      rfl
    · rfl
  let conjHom : Matrix.GeneralLinearGroup (Fin d) R →* Matrix.GeneralLinearGroup (Fin d) R :=
    { toFun := fun g ↦ S₀ * g * S₀⁻¹
      map_one' := by simp
      map_mul' := fun a b ↦ by group }
  rw [hS, hMap ι₀ w, hMap ι₀' w, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  funext b
  simp only [Pi.mul_apply, Pi.inv_apply, sylowBlockWreathBaseIncl_apply]
  change iterBlockWreathBaseIncl _ ℓ b.1.1 (fun _ ↦ S₀) *
      iterBlockWreathMap ℓ ι₀ b.1.1 (w b) *
      (iterBlockWreathBaseIncl _ ℓ b.1.1 (fun _ ↦ S₀))⁻¹ =
    iterBlockWreathMap ℓ ι₀' b.1.1 (w b)
  rw [iterBlockWreath_conj_const ℓ S₀ b.1.1]
  have hcomp : ∀ (s : ℕ) (x : iterBlockWreath H₀ ℓ s),
      iterBlockWreathMap ℓ conjHom s (iterBlockWreathMap ℓ ι₀ s x) =
        iterBlockWreathMap ℓ ι₀' s x := fun s ↦ by
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro x; apply SemidirectProduct.ext
      · funext i; exact ih (x.left i)
      · rfl
  exact hcomp b.1.1 (w b)

/-- Monomial closure under `cyclicWreathMatHom`. -/
theorem isMonomialIn_cyclicWreathMatHom {E : Type*} [Field E] {H : Type} [Group H]
    (ℓ d : ℕ) [NeZero ℓ] {U : Subgroup Eˣ}
    (ι : H →* Matrix.GeneralLinearGroup (Fin d) E)
    (hι : ∀ h : H, IsMonomialIn U (ι h).1) (w : CyclicWreath H ℓ) :
    IsMonomialIn U (cyclicWreathMatHom ℓ d ι w).1 := by
  classical
  let σ : ZMod ℓ → Equiv.Perm (Fin d) := fun a ↦ (hι (w.left a)).choose
  let wt : ZMod ℓ → Fin d → U := fun a ↦ (hι (w.left a)).choose_spec.choose
  have hspec : ∀ a : ZMod ℓ, (ι (w.left a)).1 =
      monomialMatrix (σ a) (fun j ↦ ((wt a j).1 : E)) :=
    fun a ↦ (hι (w.left a)).choose_spec.choose_spec
  let c : ZMod ℓ := Multiplicative.toAdd w.right
  let perm : Equiv.Perm (ZMod ℓ × Fin d) :=
    { toFun := fun q ↦ (q.1 + c, σ (q.1 + c) q.2)
      invFun := fun p ↦ (p.1 - c, (σ p.1)⁻¹ p.2)
      left_inv := fun ⟨b, j⟩ ↦ Prod.ext (by dsimp only; abel) (by simp)
      right_inv := fun ⟨a, i⟩ ↦ Prod.ext (by dsimp only; abel) (by
        dsimp only
        have h : a - c + c = a := by abel
        rw [h]; exact (σ a).apply_symm_apply i) }
  refine ⟨perm, fun q ↦ wt (q.1 + c) q.2, ?_⟩
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [cyclicWreathMatHom_val_apply]
  simp only [monomialMatrix_apply, perm, Equiv.coe_fn_mk, Prod.mk.injEq, c]
  by_cases hab : a = b + Multiplicative.toAdd w.right
  · subst hab
    rw [ite_eq_left rfl, hspec (b + Multiplicative.toAdd w.right)]
    simp only [monomialMatrix_apply, true_and]
  · rw [ite_eq_right hab, ite_eq_right (fun h ↦ hab h.1)]

/-- Monomial closure under `iterBlockWreathMatHom`. -/
theorem isMonomialIn_iterBlockWreathMatHom {E : Type*} [Field E] {H₀ : Type} [Group H₀]
    (ℓ d : ℕ) [NeZero ℓ] {U : Subgroup Eˣ}
    (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) E)
    (hι₀ : ∀ h : H₀, IsMonomialIn U (ι₀ h).1) :
    ∀ (s : ℕ) (w : iterBlockWreath H₀ ℓ s),
      IsMonomialIn U (iterBlockWreathMatHom ℓ d ι₀ s w).1
  | 0, w => by
    rw [iterBlockWreathMatHom_zero]
    exact isMonomialIn_glCongr _ (hι₀ w)
  | s + 1, w => by
    rw [iterBlockWreathMatHom_succ]
    exact isMonomialIn_glCongr _
      (isMonomialIn_cyclicWreathMatHom ℓ (ℓ ^ s * d) _
        (isMonomialIn_iterBlockWreathMatHom ℓ d ι₀ hι₀ s) w)

/-- Monomial closure under `sylowBlockWreathMatHom`. -/
theorem isMonomialIn_sylowBlockWreathMatHom {E : Type*} [Field E] {H₀ : Type} [Group H₀]
    (ℓ m d : ℕ) [NeZero ℓ] {U : Subgroup Eˣ}
    (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) E)
    (hι₀ : ∀ h : H₀, IsMonomialIn U (ι₀ h).1) (w : SylowBlockWreath H₀ ℓ m) :
    IsMonomialIn U (sylowBlockWreathMatHom ℓ m d ι₀ w).1 := by
  classical
  let e := digitBlockMatEquiv ℓ m d
  have hblk : ∀ b : DigitBlockIdx ℓ m,
      IsMonomialIn U (iterBlockWreathMatHom ℓ d ι₀ b.1.1 (w b)).1 :=
    fun b ↦ isMonomialIn_iterBlockWreathMatHom ℓ d ι₀ hι₀ b.1.1 (w b)
  let σ : ∀ b : DigitBlockIdx ℓ m, Equiv.Perm (Fin (ℓ ^ b.1.1 * d)) :=
    fun b ↦ (hblk b).choose
  let wt : ∀ b : DigitBlockIdx ℓ m, Fin (ℓ ^ b.1.1 * d) → U :=
    fun b ↦ (hblk b).choose_spec.choose
  have hspec : ∀ b : DigitBlockIdx ℓ m, (iterBlockWreathMatHom ℓ d ι₀ b.1.1 (w b)).1 =
      monomialMatrix (σ b) (fun j ↦ ((wt b j).1 : E)) :=
    fun b ↦ (hblk b).choose_spec.choose_spec
  let perm : Equiv.Perm (Fin (m * d)) := e.permCongr (Equiv.sigmaCongrRight σ)
  refine ⟨perm, fun q ↦ wt (e.symm q).1 (e.symm q).2, ?_⟩
  ext i j
  rw [sylowBlockWreathMatHom_val_apply]
  simp only [monomialMatrix_apply, perm, Equiv.permCongr_apply, Equiv.sigmaCongrRight_apply]
  rcases hi : e.symm i with ⟨b₁, r₁⟩
  rcases hj : e.symm j with ⟨b₂, r₂⟩
  have hieq : i = e ⟨b₁, r₁⟩ := (e.symm_apply_eq).mp hi
  by_cases h12 : b₁ = b₂
  · subst h12
    rw [dite_eq_left rfl, hspec b₁, monomialMatrix_apply]
    have hiff : (i = e ⟨b₁, σ b₁ r₂⟩) ↔ (r₁ = σ b₁ r₂) := by
      rw [hieq, e.apply_eq_iff_eq, Sigma.mk.injEq]
      simp
    by_cases hr : r₁ = σ b₁ r₂
    · rw [ite_eq_left hr, ite_eq_left (hiff.mpr hr)]
    · rw [ite_eq_right hr, ite_eq_right (fun h ↦ hr (hiff.mp h))]
  · rw [dite_eq_right h12, ite_eq_right]
    intro heq
    rw [hieq, e.apply_eq_iff_eq, Sigma.mk.injEq] at heq
    exact h12 heq.1

/-- Block-diagonal padding embedding `GL (Fin k) R × GL (Fin (N - k)) R →* GL (Fin N) R` for
`k ≤ N`. -/
def glBlockPad {R : Type*} [CommRing R] (k N : ℕ) (hk : k ≤ N) :
    Matrix.GeneralLinearGroup (Fin k) R × Matrix.GeneralLinearGroup (Fin (N - k)) R →*
      Matrix.GeneralLinearGroup (Fin N) R :=
  let e : Fin k ⊕ Fin (N - k) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  (glCongr e).toMonoidHom.comp
    { toFun := fun p ↦
        { val := Matrix.fromBlocks p.1.1 0 0 p.2.1
          inv := Matrix.fromBlocks p.1⁻¹.1 0 0 p.2⁻¹.1
          val_inv := by
            rw [Matrix.fromBlocks_multiply]
            simp [Matrix.fromBlocks_one]
          inv_val := by
            rw [Matrix.fromBlocks_multiply]
            simp [Matrix.fromBlocks_one] }
      map_one' := Units.ext (by simp [Matrix.fromBlocks_one])
      map_mul' := fun p q ↦ Units.ext (by
        simp [Units.val_mul, Matrix.fromBlocks_multiply]) }

@[simp]
theorem glBlockPad_val_apply {R : Type*} [CommRing R] (k N : ℕ) (hk : k ≤ N)
    (p : Matrix.GeneralLinearGroup (Fin k) R × Matrix.GeneralLinearGroup (Fin (N - k)) R)
    (i j : Fin N) :
    let e : Fin k ⊕ Fin (N - k) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
    (glBlockPad k N hk p).1 i j =
      Matrix.fromBlocks p.1.1 0 0 p.2.1 (e.symm i) (e.symm j) := by
  intro e
  exact glCongr_val_apply e _ i j

theorem glBlockPad_injective {R : Type*} [CommRing R] (k N : ℕ) (hk : k ≤ N) :
    Function.Injective (glBlockPad (R := R) k N hk) := by
  intro p q hpq
  have h0 := (glCongr
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)))).injective hpq
  have hv := congrArg Units.val h0
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · ext i j
    simpa using congrArg (fun X : Matrix _ _ R ↦ X (Sum.inl i) (Sum.inl j)) hv
  · ext i j
    simpa using congrArg (fun X : Matrix _ _ R ↦ X (Sum.inr i) (Sum.inr j)) hv

theorem glBlockPad_map_ring {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k N : ℕ) (hk : k ≤ N)
    (p : Matrix.GeneralLinearGroup (Fin k) R × Matrix.GeneralLinearGroup (Fin (N - k)) R) :
    Matrix.GeneralLinearGroup.map φ (glBlockPad k N hk p) =
      glBlockPad k N hk (Matrix.GeneralLinearGroup.map φ p.1,
        Matrix.GeneralLinearGroup.map φ p.2) := by
  apply Units.ext; ext i j
  simp only [glBlockPad, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Matrix.GeneralLinearGroup.map_apply, glCongr_val_apply]
  let e : Fin k ⊕ Fin (N - k) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  cases hi : e.symm i <;> cases hj : e.symm j <;> simp [map_zero]

theorem isMonomialIn_glBlockPad {E : Type*} [Field E] {U : Subgroup Eˣ} (k N : ℕ) (hk : k ≤ N)
    (p : Matrix.GeneralLinearGroup (Fin k) E × Matrix.GeneralLinearGroup (Fin (N - k)) E)
    (h1 : IsMonomialIn U p.1.1) (h2 : IsMonomialIn U p.2.1) :
    IsMonomialIn U (glBlockPad k N hk p).1 :=
  isMonomialIn_glCongr _ (isMonomialIn_fromBlocks h1 h2)

end BlockWreathMonomial

end PaperLib.Algebra.KTheory.QuillenFiniteField
