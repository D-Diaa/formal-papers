module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.GeneralizedMatrixAlgebra

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Multilinear.Basic
import TauCeti.LinearAlgebra.TensorPower.PolynomialLaw

/-!
# Submodule GMAs and Characteristic-Free Degree-2 Determinant Laws

This file develops faithful submodule generalized matrix algebras (`SubmoduleGMA`) and the
characteristic-free canonical degree-2 determinant law (`StandardGMA.detLawTwo`) on any
type-`(1, 1)` standard GMA (Bellaïche–Chenevier 2009, Chapter 1, §1.3).

## Main Definitions

* `GeneralizedMatrixAlgebra.SubmoduleGMA A K d`: a faithful GMA realized by `A`-submodules
  `A_{i,j} ⊆ K` of a commutative `A`-algebra `K` with injective structure map `algebraMap A K`.
* `GeneralizedMatrixAlgebra.SubmoduleGMA.toStandardGMA`, `toMatrixAlgHom`, and `detLaw`:
  the standard block-matrix GMA, faithful matrix embedding into `M_{∑ d_i}(K)`, and canonical
  degree-`∑ d_i` polynomial determinant law over `A`.
* `GeneralizedMatrixAlgebra.StandardGMA.detLawTwo`: the characteristic-free canonical degree-2
  determinant law `a₁₁ a₂₂ - φ₀(a₁₂ a₂₁)` on any `StandardGMA A ![1, 1]` over any commutative
  ring `A`.

## Main Results

* `GeneralizedMatrixAlgebra.SubmoduleGMA.toMatrixAlgHom_injective`, `algebraMap_ground_detLaw`,
  `trace_detLaw`, and `detLaw_charpolyEval_eq_zero`: faithfulness, ground determinant, trace
  compatibility, and the Cayley–Hamilton identity for `SubmoduleGMA.detLaw`.
* `GeneralizedMatrixAlgebra.StandardGMA.ground_detLawTwo`, `trace_detLawTwo`,
  `detLawTwo_charpolyEval_eq_zero`, and `detLawTwo_baseChange_charpolyEval_eq_zero`: ground
  formula, trace compatibility, and universal Cayley–Hamilton identity for `detLawTwo`.
* `GeneralizedMatrixAlgebra.exists_nontrivial_submoduleGMA_int`: concrete non-vacuity witness on
  the congruence GMA `[[ℤ, ℤ], [2ℤ, ℤ]]`.
-/

open scoped TensorProduct Matrix Polynomial
open TensorProduct Polynomial

namespace GeneralizedMatrixAlgebra

public noncomputable section

universe u v w

/-! ### 0. Shared Tensor Helpers and General Determinant Law Identities -/

section SharedHelpers

variable {A : Type u} [CommRing A]

private lemma exists_fin_sum_tmul {M : Type*} [AddCommGroup M] [Module A M]
    {S : Type*} [CommSemiring S] [Algebra A S] (x : S ⊗[A] M) :
    ∃ (k : ℕ) (s : Fin k → S) (m : Fin k → M), x = ∑ i : Fin k, s i ⊗ₜ[A] m i := by
  induction x using TensorProduct.inductionOn with
  | tmul s m => exact ⟨1, fun _ ↦ s, fun _ ↦ m, by simp⟩
  | add x₁ x₂ h₁ h₂ =>
    rcases h₁ with ⟨k₁, s₁, m₁, rfl⟩; rcases h₂ with ⟨k₂, s₂, m₂, rfl⟩
    exact ⟨k₁ + k₂, Fin.append s₁ s₂, Fin.append m₁ m₂, by
      rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩

private lemma rid_mul_eq {S : Type*} [CommSemiring S] [Algebra A S] (u v : S ⊗[A] A) :
    TensorProduct.rid A S (u * v) = TensorProduct.rid A S u * TensorProduct.rid A S v := by
  induction u using TensorProduct.inductionOn with
  | tmul p a =>
    induction v using TensorProduct.inductionOn with
    | tmul q c =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.rid_tmul, Algebra.smul_def,
        map_mul]; ring
    | add _ _ h₁ h₂ => simp [mul_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [add_mul, h₁, h₂]

private lemma rTensor_mul_eq {S S' : Type*} [CommSemiring S] [Algebra A S]
    [CommSemiring S'] [Algebra A S'] {R : Type*} [Ring R] [Algebra A R]
    (φ : S →ₐ[A] S') (u v : S ⊗[A] R) :
    φ.toLinearMap.rTensor R (u * v) =
      φ.toLinearMap.rTensor R u * φ.toLinearMap.rTensor R v := by
  induction u using TensorProduct.inductionOn with
  | tmul p r =>
    induction v using TensorProduct.inductionOn with
    | tmul q s => simp [Algebra.TensorProduct.tmul_mul_tmul, map_mul]
    | add _ _ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]

private lemma rTensor_one_eq {S S' : Type*} [CommSemiring S] [Algebra A S]
    [CommSemiring S'] [Algebra A S'] {R : Type*} [Ring R] [Algebra A R] (φ : S →ₐ[A] S') :
    φ.toLinearMap.rTensor R (1 : S ⊗[A] R) = 1 := by
  change φ.toLinearMap.rTensor R ((1 : S) ⊗ₜ[A] (1 : R)) = (1 : S') ⊗ₜ[A] (1 : R); simp

private lemma isMultiplicative_of_mvPoly {R : Type v} [Ring R] [Algebra A R] (f : R →ₚₗ[A] A)
    (h1 : TensorProduct.rid A (MvPolynomial (Fin 0) A) (f.toFun _ 1) = 1)
    (hmul : ∀ (n : ℕ) (x y : MvPolynomial (Fin n) A ⊗[A] R),
      TensorProduct.rid A _ (f.toFun _ (x * y)) =
        TensorProduct.rid A _ (f.toFun _ x) * TensorProduct.rid A _ (f.toFun _ y)) :
    f.IsMultiplicative := by
  refine ⟨fun B _ _ ↦ ?_, fun {B _ _} x y ↦ ?_⟩
  · have h0 : f.toFun (MvPolynomial (Fin 0) A) 1 = 1 := by
      apply (TensorProduct.rid A (MvPolynomial (Fin 0) A)).injective; rw [h1]
      change (1 : MvPolynomial (Fin 0) A) = TensorProduct.rid A _ ((1 : _) ⊗ₜ[A] (1 : A)); simp
    let φ : MvPolynomial (Fin 0) A →ₐ[A] B := MvPolynomial.aeval Fin.elim0
    have hcp := PolynomialLaw.isCompat_apply (f := f) φ (1 : MvPolynomial (Fin 0) A ⊗[A] R)
    rw [rTensor_one_eq, h0, rTensor_one_eq] at hcp; rw [PolynomialLaw.toFun'_eq_toFun, ← hcp]
  · rcases exists_fin_sum_tmul x with ⟨k₁, b₁, m₁, rfl⟩
    rcases exists_fin_sum_tmul y with ⟨k₂, b₂, m₂, rfl⟩
    let P := MvPolynomial (Fin (k₁ + k₂)) A
    let φ : P →ₐ[A] B := MvPolynomial.aeval (Fin.append b₁ b₂)
    let x₀ : P ⊗[A] R := ∑ i : Fin k₁, MvPolynomial.X (Fin.castAdd k₂ i) ⊗ₜ[A] m₁ i
    let y₀ : P ⊗[A] R := ∑ j : Fin k₂, MvPolynomial.X (Fin.natAdd k₁ j) ⊗ₜ[A] m₂ j
    have hx : φ.toLinearMap.rTensor _ x₀ = ∑ i : Fin k₁, b₁ i ⊗ₜ[A] m₁ i := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X, Fin.append_left]
    have hy : φ.toLinearMap.rTensor _ y₀ = ∑ j : Fin k₂, b₂ j ⊗ₜ[A] m₂ j := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X, Fin.append_right]
    have hmulP : f.toFun P (x₀ * y₀) = f.toFun P x₀ * f.toFun P y₀ :=
      (TensorProduct.rid A P).injective ((hmul _ x₀ y₀).trans (rid_mul_eq _ _).symm)
    rw [PolynomialLaw.toFun'_eq_toFun, ← hx, ← hy, ← rTensor_mul_eq φ x₀ y₀,
      ← PolynomialLaw.isCompat_apply (f := f) φ (x₀ * y₀), hmulP, rTensor_mul_eq,
      PolynomialLaw.isCompat_apply (f := f) φ x₀, PolynomialLaw.isCompat_apply (f := f) φ y₀]

private noncomputable def multilinearToPolyLaw {M : Type v} [AddCommGroup M] [Module A M] {n : ℕ}
    (f : (Fin n → M) →ₘₗ[A] A) : M →ₚₗ[A] A :=
  (PiTensorProduct.lift f).toPolynomialLaw.comp (TensorPower.diagonalLaw A M n)

private lemma multilinearToPolyLaw_isHomogeneous {M : Type v} [AddCommGroup M] [Module A M] {n : ℕ}
    (f : (Fin n → M) →ₘₗ[A] A) :
    (multilinearToPolyLaw f).IsHomogeneousOfDegree n := by
  rw [PolynomialLaw.isHomogeneousOfDegree_iff]; intro S _ _ s x
  simp only [multilinearToPolyLaw, PolynomialLaw.comp_toFun', Function.comp_apply,
    LinearMap.toPolynomialLaw_toFun',
    (TensorPower.isHomogeneousOfDegree_diagonalLaw (R := A) (M := M) n).toFun'_smul, map_smul]

private lemma multilinearToPolyLaw_ground {M : Type v} [AddCommGroup M] [Module A M] {n : ℕ}
    (f : (Fin n → M) →ₘₗ[A] A) (m : M) :
    (multilinearToPolyLaw f).ground m = f (fun _ ↦ m) := by
  simp [multilinearToPolyLaw, PolynomialLaw.ground_comp, TensorPower.ground_diagonalLaw]

private lemma multilinearToPolyLaw_toFun_sum_tmul {M : Type v} [AddCommGroup M] [Module A M] {n : ℕ}
    (f : (Fin n → M) →ₘₗ[A] A) {S : Type u} [CommSemiring S] [Algebra A S] {k : ℕ}
    (s : Fin k → S) (m : Fin k → M) :
    TensorProduct.rid A S ((multilinearToPolyLaw f).toFun S (∑ j : Fin k, s j ⊗ₜ[A] m j)) =
      ∑ w : Fin n → Fin k, (∏ t : Fin n, s (w t)) * algebraMap A S (f (fun t ↦ m (w t))) := by
  rw [← PolynomialLaw.toFun'_eq_toFun, multilinearToPolyLaw, PolynomialLaw.comp_toFun',
    Function.comp_apply, PolynomialLaw.toFun'_eq_toFun, LinearMap.toPolynomialLaw_toFun,
    PolynomialLaw.toFun'_eq_toFun, TensorPower.diagonalLaw_toFun_sum_tmul n S Finset.univ s m,
    map_sum, map_sum]
  simp only [Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun w _ ↦ by
    simp only [LinearMap.baseChange_tmul, PiTensorProduct.lift.tprod, TensorProduct.rid_tmul,
      Algebra.smul_def, mul_comm]

end SharedHelpers

/-! ### 1. Submodule GMAs (`SubmoduleGMA`) and Canonical Determinant Law -/

/-- A generalized matrix algebra realized faithfully by `A`-submodules `submod i j ⊆ K` of a
commutative `A`-algebra `K` whose structure map `algebraMap A K` is injective. -/
structure SubmoduleGMA (A : Type u) [CommRing A] (K : Type w) [CommRing K] [Algebra A K]
    {r : ℕ} (d : Fin r → ℕ) where
  /-- The `(i, j)`-th `A`-submodule `A_{i,j} ⊆ K`. -/
  submod : Fin r → Fin r → Submodule A K
  /-- Diagonal submodules equal the image of `A` in `K`. -/
  diag_eq : ∀ i : Fin r, submod i i = LinearMap.range (Algebra.linearMap A K)
  /-- Multiplicative closure `A_{i,j} · A_{j,k} ⊆ A_{i,k}` inside `K`. -/
  mul_mem : ∀ (i j k : Fin r), ∀ x ∈ submod i j, ∀ y ∈ submod j k, x * y ∈ submod i k
  /-- Injectivity of the structure map `A → K`. -/
  algebraMap_injective : Function.Injective (algebraMap A K)

namespace SubmoduleGMA

variable {A : Type u} [CommRing A] {K : Type w} [CommRing K] [Algebra A K]
  {r : ℕ} {d : Fin r → ℕ}

/-- Canonical `A`-linear isomorphism `submod i i ≃ₗ[A] A` for a `SubmoduleGMA`. -/
def diagLinearEquiv (S : SubmoduleGMA A K d) (i : Fin r) : S.submod i i ≃ₗ[A] A :=
  (LinearEquiv.ofEq _ _ (S.diag_eq i)).trans
    (LinearEquiv.ofInjective (Algebra.linearMap A K) S.algebraMap_injective).symm

@[simp, grind =]
theorem algebraMap_diagLinearEquiv (S : SubmoduleGMA A K d) (i : Fin r) (x : S.submod i i) :
    algebraMap A K (S.diagLinearEquiv i x) = x.1 :=
  congrArg Subtype.val <| (LinearEquiv.ofInjective (Algebra.linearMap A K)
    S.algebraMap_injective).apply_symm_apply ((LinearEquiv.ofEq _ _ (S.diag_eq i)) x)

@[simp, grind =]
theorem val_diagLinearEquiv_symm (S : SubmoduleGMA A K d) (i : Fin r) (a : A) :
    ((S.diagLinearEquiv i).symm a : K) = algebraMap A K a := by rfl

/-- The `StandardGMA` associated to a `SubmoduleGMA`. -/
abbrev toStandardGMA (S : SubmoduleGMA A K d) : StandardGMA A d where
  mod i j := S.submod i j
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  diagEquiv i := S.diagLinearEquiv i
  mulMap i j k := TensorProduct.lift <|
    LinearMap.mk₂ A (fun x y ↦ ⟨x.1 * y.1, S.mul_mem i j k x.1 x.2 y.1 y.2⟩)
      (fun x₁ x₂ y ↦ Subtype.ext (add_mul x₁.1 x₂.1 y.1))
      (fun a x y ↦ Subtype.ext (smul_mul_assoc a x.1 y.1))
      (fun x y₁ y₂ ↦ Subtype.ext (mul_add x.1 y₁.1 y₂.1))
      (fun a x y ↦ Subtype.ext (mul_smul_comm a x.1 y.1))
  one_mul x := Subtype.ext <| by
    change algebraMap A K 1 * x.1 = x.1; rw [map_one, one_mul]
  mul_one x := Subtype.ext <| by
    change x.1 * algebraMap A K 1 = x.1; rw [map_one, mul_one]
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  mul_comm_diag x y := S.algebraMap_injective <| by
    rw [S.algebraMap_diagLinearEquiv, S.algebraMap_diagLinearEquiv]; exact mul_comm x.1 y.1

/-- Faithful `A`-algebra embedding of `S.toStandardGMA.BlockMatrix` into
`Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) K`. -/
def toMatrixAlgHom (S : SubmoduleGMA A K d) :
    S.toStandardGMA.BlockMatrix →ₐ[A]
      Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) K where
  toFun M := Matrix.of fun p q ↦ (M.entry p.1 q.1 p.2 q.2).1
  map_one' := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; rw [StandardGMA.BlockMatrix.one_entry_same]
      by_cases hab : a = b
      · subst hab; simp [Matrix.diagonal_apply_eq]
      · simp [hab]
    · rw [StandardGMA.BlockMatrix.one_entry_of_ne hij]; simp [hij]
  map_mul' M N := by
    ext ⟨i, a⟩ ⟨k, c⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, StandardGMA.BlockMatrix.mul_entry_apply,
      StandardGMA.mul_def, Submodule.coe_sum, Fintype.sum_sigma]; rfl
  map_zero' := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
  map_add' M N := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
  commutes' a := by
    ext ⟨i, p⟩ ⟨j, q⟩; simp only [Matrix.of_apply, Matrix.algebraMap_matrix_apply]
    by_cases hij : i = j
    · subst hij; rw [StandardGMA.BlockMatrix.algebraMap_entry_same]
      by_cases hpq : p = q
      · subst hpq; simp [Matrix.diagonal_apply_eq]
      · simp [hpq]
    · rw [StandardGMA.BlockMatrix.algebraMap_entry_of_ne a hij]; simp [hij]

@[simp, grind =]
theorem toMatrixAlgHom_apply (S : SubmoduleGMA A K d) (M : S.toStandardGMA.BlockMatrix)
    (p q : Σ i : Fin r, Fin (d i)) :
    S.toMatrixAlgHom M p q = (M.entry p.1 q.1 p.2 q.2).1 := by rfl

theorem toMatrixAlgHom_injective (S : SubmoduleGMA A K d) :
    Function.Injective S.toMatrixAlgHom := fun _ _ h ↦ by
  ext i j a b; simpa [toMatrixAlgHom_apply] using congrFun (congrFun h ⟨i, a⟩) ⟨j, b⟩

private lemma cycle_prod_mem_range (S : SubmoduleGMA A K d)
    (σ : Equiv.Perm (Σ i : Fin r, Fin (d i)))
    (M : (Σ i : Fin r, Fin (d i)) → S.toStandardGMA.BlockMatrix) :
    ∀ (s : Finset (Σ i : Fin r, Fin (d i))), (∀ α ∈ s, σ α ∈ s) →
      (∏ α ∈ s, S.toMatrixAlgHom (M α) α (σ α)) ∈ Set.range (algebraMap A K) := by
  intro s
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro hinv
    rcases s.eq_empty_or_nonempty with rfl | ⟨α₀, hα₀⟩
    · exact ⟨1, by simp⟩
    · have hper : α₀ ∈ Function.periodicPts σ := by
        have ⟨i, j, hlt, heq⟩ : ∃ i j : ℕ, i < j ∧ (σ^[i]) α₀ = (σ^[j]) α₀ := by
          by_contra hall; push Not at hall
          exact not_injective_infinite_finite (fun k : ℕ ↦ (σ^[k]) α₀) fun i j hij ↦ by
            rcases lt_trichotomy i j with h | h | h
            · exact absurd hij (hall i j h)
            · exact h
            · exact absurd hij.symm (hall j i h)
        refine ⟨j - i, Nat.sub_pos_of_lt hlt, σ.injective.iterate i ?_⟩
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, heq]
      let k := Function.minimalPeriod σ α₀
      have hkpos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hper
      let orb := (Finset.range k).image (fun t ↦ (σ^[t]) α₀)
      have hiter_mem : ∀ t : ℕ, (σ^[t]) α₀ ∈ s := fun t ↦ by
        induction t with
        | zero => exact hα₀
        | succ t iht => rw [Function.iterate_succ_apply']; exact hinv _ iht
      have horb_sub : orb ⊆ s := fun _ hβ ↦ by
        rcases Finset.mem_image.mp hβ with ⟨t, _, rfl⟩; exact hiter_mem t
      have horb_inj : Set.InjOn (fun t ↦ (σ^[t]) α₀) (Finset.range k : Set ℕ) := fun _ h₁ _ h₂ ↦
        Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂)
      have horb_prod : (∏ α ∈ orb, S.toMatrixAlgHom (M α) α (σ α)) ∈
          Set.range (algebraMap A K) := by
        rw [Finset.prod_image horb_inj]
        have hwalk : ∀ m : ℕ, (∏ t ∈ Finset.range m,
              S.toMatrixAlgHom (M ((σ^[t]) α₀)) ((σ^[t]) α₀) (σ ((σ^[t]) α₀))) ∈
              S.submod α₀.1 ((σ^[m]) α₀).1 := fun m ↦ by
          induction m with
          | zero => rw [Finset.prod_range_zero, Function.iterate_zero_apply, S.diag_eq]
                    exact ⟨1, map_one (algebraMap A K)⟩
          | succ m ihm =>
            rw [Finset.prod_range_succ, Function.iterate_succ_apply']
            exact S.mul_mem _ _ _ _ ihm _ ((M ((σ^[m]) α₀)).entry _ _ _ _).2
        have hkwalk := hwalk k
        rw [Function.iterate_minimalPeriod, S.diag_eq] at hkwalk; exact hkwalk
      have hsdiff_inv : ∀ α ∈ s \ orb, σ α ∈ s \ orb := fun α hα ↦ by
        rw [Finset.mem_sdiff] at hα ⊢
        refine ⟨hinv α hα.1, fun hmem ↦ hα.2 ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨t, ht, hteq⟩
        rw [Finset.mem_range] at ht
        rcases t with _ | t
        · rw [Function.iterate_zero_apply] at hteq
          have hαeq : α = (σ^[k - 1]) α₀ := σ.injective <| by
            rw [← hteq, ← Function.iterate_succ_apply' σ (k - 1) α₀, Nat.succ_eq_add_one,
              Nat.sub_add_cancel hkpos, Function.iterate_minimalPeriod]
          exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), hαeq.symm⟩
        · rw [Function.iterate_succ_apply'] at hteq
          exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), σ.injective hteq⟩
      have hcard_lt : (s \ orb).card < n := hn ▸ Finset.card_lt_card
        (Finset.sdiff_ssubset horb_sub
          ⟨α₀, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hkpos, rfl⟩⟩)
      rcases horb_prod with ⟨a₁, ha₁⟩
      rcases ih _ hcard_lt _ rfl hsdiff_inv with ⟨a₂, ha₂⟩
      exact ⟨a₂ * a₁, by rw [map_mul, ha₂, ha₁, Finset.prod_sdiff horb_sub]⟩

private noncomputable def sigmaEquivFin (d : Fin r → ℕ) :
    (Σ i : Fin r, Fin (d i)) ≃ Fin (∑ i : Fin r, d i) :=
  (Fintype.equivFin (Σ i : Fin r, Fin (d i))).trans (finCongr (by rw [Fintype.card_sigma]; simp))

private lemma permMultilinear_mem (S : SubmoduleGMA A K d)
    (σ : Equiv.Perm (Σ i : Fin r, Fin (d i)))
    (v : Fin (∑ i : Fin r, d i) → S.toStandardGMA.BlockMatrix) :
    (∏ α : Σ i : Fin r, Fin (d i), S.toMatrixAlgHom (v (sigmaEquivFin d α)) (σ α) α) ∈
      Set.range (algebraMap A K) := by
  have hre : (∏ α : Σ i : Fin r, Fin (d i), S.toMatrixAlgHom (v (sigmaEquivFin d α)) (σ α) α) =
      ∏ β : Σ i : Fin r, Fin (d i),
        S.toMatrixAlgHom (v (sigmaEquivFin d (σ⁻¹ β))) β (σ⁻¹ β) :=
    (Equiv.prod_comp σ.symm (fun α ↦ S.toMatrixAlgHom (v (sigmaEquivFin d α)) (σ α) α)).symm.trans
      (Finset.prod_congr rfl fun β _ ↦ by simp)
  rw [hre]
  exact S.cycle_prod_mem_range σ⁻¹ _ Finset.univ (fun _ _ ↦ Finset.mem_univ _)

private noncomputable def permMultilinear (S : SubmoduleGMA A K d)
    (σ : Equiv.Perm (Σ i : Fin r, Fin (d i))) :
    (Fin (∑ i : Fin r, d i) → S.toStandardGMA.BlockMatrix) →ₘₗ[A] A :=
  { toFun := fun v ↦ Classical.choose (S.permMultilinear_mem σ v)
    map_update_add' := fun v i x y ↦ S.algebraMap_injective <| by
      rw [map_add, Classical.choose_spec (S.permMultilinear_mem σ _),
        Classical.choose_spec (S.permMultilinear_mem σ _),
        Classical.choose_spec (S.permMultilinear_mem σ _)]
      let α₀ := (sigmaEquivFin d).symm i
      have hα₀ : sigmaEquivFin d α₀ = i := (sigmaEquivFin d).apply_symm_apply i
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ α₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ α₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ α₀)]
      have hrest : ∀ z : S.toStandardGMA.BlockMatrix,
          ∏ α ∈ Finset.univ.erase α₀,
              S.toMatrixAlgHom (Function.update v i z (sigmaEquivFin d α)) (σ α) α =
            ∏ α ∈ Finset.univ.erase α₀, S.toMatrixAlgHom (v (sigmaEquivFin d α)) (σ α) α := fun z ↦
        Finset.prod_congr rfl fun α hα ↦ by
          have hne : sigmaEquivFin d α ≠ i := fun h ↦
            (Finset.mem_erase.mp hα).1 ((sigmaEquivFin d).injective (h.trans hα₀.symm))
          simp [Function.update_of_ne hne]
      rw [hrest (x + y), hrest x, hrest y, hα₀, Function.update_self, Function.update_self,
        Function.update_self, map_add, Matrix.add_apply, add_mul]
    map_update_smul' := fun v i a x ↦ S.algebraMap_injective <| by
      rw [RingHom.id_apply, smul_eq_mul, map_mul,
        Classical.choose_spec (S.permMultilinear_mem σ _),
        Classical.choose_spec (S.permMultilinear_mem σ _)]
      let α₀ := (sigmaEquivFin d).symm i
      have hα₀ : sigmaEquivFin d α₀ = i := (sigmaEquivFin d).apply_symm_apply i
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ α₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ α₀)]
      have hrest : ∀ z : S.toStandardGMA.BlockMatrix,
          ∏ α ∈ Finset.univ.erase α₀,
              S.toMatrixAlgHom (Function.update v i z (sigmaEquivFin d α)) (σ α) α =
            ∏ α ∈ Finset.univ.erase α₀, S.toMatrixAlgHom (v (sigmaEquivFin d α)) (σ α) α := fun z ↦
        Finset.prod_congr rfl fun α hα ↦ by
          have hne : sigmaEquivFin d α ≠ i := fun h ↦
            (Finset.mem_erase.mp hα).1 ((sigmaEquivFin d).injective (h.trans hα₀.symm))
          simp [Function.update_of_ne hne]
      rw [hrest (a • x), hrest x, hα₀, Function.update_self, Function.update_self, map_smul,
        Matrix.smul_apply, Algebra.smul_def, mul_assoc] }

private lemma algebraMap_permMultilinear (S : SubmoduleGMA A K d)
    (σ : Equiv.Perm (Σ i : Fin r, Fin (d i)))
    (v : Fin (∑ i : Fin r, d i) → S.toStandardGMA.BlockMatrix) :
    algebraMap A K (S.permMultilinear σ v) =
      ∏ α : Σ i : Fin r, Fin (d i), S.toMatrixAlgHom (v (sigmaEquivFin d α)) (σ α) α :=
  Classical.choose_spec (S.permMultilinear_mem σ v)

private noncomputable def detPolyLaw (S : SubmoduleGMA A K d) :
    S.toStandardGMA.BlockMatrix →ₚₗ[A] A :=
  ∑ σ : Equiv.Perm (Σ i : Fin r, Fin (d i)),
    ((Equiv.Perm.sign σ : ℤ) : A) • multilinearToPolyLaw (S.permMultilinear σ)

private lemma isHomogeneous_finset_sum {ι M : Type*} [AddCommMonoid M] [Module A M]
    (s : Finset ι) {k : ℕ} (f : ι → M →ₚₗ[A] A)
    (hf : ∀ i ∈ s, (f i).IsHomogeneousOfDegree k) :
    (∑ i ∈ s, f i).IsHomogeneousOfDegree k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PolynomialLaw.isHomogeneousOfDegree_zero (R := A) (M := M) (N := A) k)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma toFun_finset_sum {ι M : Type*} [AddCommMonoid M] [Module A M]
    (s : Finset ι) (f : ι → M →ₚₗ[A] A) (B : Type*) [CommSemiring B] [Algebra A B]
    (x : B ⊗[A] M) :
    (∑ i ∈ s, f i).toFun B x = ∑ i ∈ s, (f i).toFun B x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PolynomialLaw.toFun_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PolynomialLaw.toFun_add, Pi.add_apply, ih]

private noncomputable def toMatrixMvPoly (S : SubmoduleGMA A K d) (n : ℕ) :
    (MvPolynomial (Fin n) A ⊗[A] S.toStandardGMA.BlockMatrix) →ₐ[A]
      Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) (MvPolynomial (Fin n) K) :=
  Algebra.TensorProduct.lift
    { toFun := fun p ↦ Matrix.scalar _ (MvPolynomial.map (algebraMap A K) p)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [map_mul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [map_add]
      commutes' := fun a ↦ by
        ext p q
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.algebraMap_matrix_apply,
          MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
        by_cases h : p = q
        · subst h; simp [IsScalarTower.algebraMap_apply A K (MvPolynomial (Fin n) K),
            MvPolynomial.algebraMap_eq]
        · simp [h] }
    { toFun := fun M ↦ (S.toMatrixAlgHom M).map MvPolynomial.C
      map_one' := by rw [map_one]; ext p q; by_cases h : p = q <;> simp [Matrix.one_apply, h]
      map_mul' := fun M N ↦ by rw [map_mul, ← RingHom.mapMatrix_apply, map_mul]; rfl
      map_zero' := by rw [map_zero]; ext p q; simp
      map_add' := fun M N ↦ by rw [map_add]; ext p q; simp
      commutes' := fun a ↦ by
        ext p q
        simp only [Matrix.map_apply, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
        by_cases h : p = q
        · subst h; simp [IsScalarTower.algebraMap_apply A K (MvPolynomial (Fin n) K),
            MvPolynomial.algebraMap_eq]
        · simp [h] }
    fun p M ↦ by ext; simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

private lemma toMatrixMvPoly_tmul_apply (S : SubmoduleGMA A K d) (n : ℕ)
    (p : MvPolynomial (Fin n) A) (M : S.toStandardGMA.BlockMatrix)
    (α β : Σ i : Fin r, Fin (d i)) :
    S.toMatrixMvPoly n (p ⊗ₜ[A] M) α β =
      MvPolynomial.map (algebraMap A K) p * MvPolynomial.C (S.toMatrixAlgHom M α β) := by
  change ((Matrix.scalar _ (MvPolynomial.map (algebraMap A K) p) *
      (S.toMatrixAlgHom M).map MvPolynomial.C :
        Matrix (Σ i : Fin r, Fin (d i)) (Σ i : Fin r, Fin (d i)) (MvPolynomial (Fin n) K))) α β = _
  simp [Matrix.scalar_apply, Matrix.diagonal_mul]

private lemma map_eval_detPolyLaw_mvPoly (S : SubmoduleGMA A K d) {n : ℕ}
    (x : MvPolynomial (Fin n) A ⊗[A] S.toStandardGMA.BlockMatrix) :
    MvPolynomial.map (algebraMap A K)
        (TensorProduct.rid A (MvPolynomial (Fin n) A) (S.detPolyLaw.toFun _ x)) =
      (S.toMatrixMvPoly n x).det := by
  classical
  let P := MvPolynomial (Fin n) A; let PK := MvPolynomial (Fin n) K
  let ι : P →ₐ[A] PK := MvPolynomial.mapAlgHom (Algebra.ofId A K)
  let e' := sigmaEquivFin d
  rcases exists_fin_sum_tmul x with ⟨k, p, m, rfl⟩
  have hLHS : ι (TensorProduct.rid A P (S.detPolyLaw.toFun P (∑ j : Fin k, p j ⊗ₜ[A] m j))) =
      ∑ σ : Equiv.Perm (Σ i : Fin r, Fin (d i)), ((Equiv.Perm.sign σ : ℤ) : PK) *
        ∑ f : Fin (∑ i : Fin r, d i) → Fin k, (∏ t, ι (p (f t))) *
          algebraMap A PK (S.permMultilinear σ (fun t ↦ m (f t))) := by
    rw [detPolyLaw, toFun_finset_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [PolynomialLaw.toFun_smul, Pi.smul_apply, map_smul, map_smul,
      multilinearToPolyLaw_toFun_sum_tmul, Algebra.smul_def, map_intCast, map_sum]; congr 1
    exact Finset.sum_congr rfl fun f _ ↦ by rw [map_mul, map_prod, AlgHom.commutes]
  have hmat : ∀ α β, S.toMatrixMvPoly n (∑ j : Fin k, p j ⊗ₜ[A] m j) α β =
      ∑ j : Fin k, ι (p j) * MvPolynomial.C (S.toMatrixAlgHom (m j) α β) := fun α β ↦ by
    rw [map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ S.toMatrixMvPoly_tmul_apply n (p j) (m j) α β
  rw [show MvPolynomial.map (algebraMap A K) _ = ι _ from rfl, hLHS, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]; congr 1; simp_rw [hmat]; rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr e' (Equiv.refl (Fin k))).symm _ _ fun f ↦ ?_
  have hprod : (∏ t, ι (p (f t))) = ∏ α, ι (p (f (e' α))) :=
    (Fintype.prod_equiv e' _ _ fun _ ↦ rfl).symm
  have halg : algebraMap A PK (S.permMultilinear σ (fun t ↦ m (f t))) =
      ∏ α, MvPolynomial.C (S.toMatrixAlgHom (m (f (e' α))) (σ α) α) := by
    rw [IsScalarTower.algebraMap_apply A K PK, MvPolynomial.algebraMap_eq,
      S.algebraMap_permMultilinear, map_prod]
  rw [hprod, halg, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ ↦ by simp [Equiv.arrowCongr]

/-- The canonical degree-`∑ d_i` polynomial determinant law on a `SubmoduleGMA`. -/
def detLaw (S : SubmoduleGMA A K d) :
    PolynomialLaw.DeterminantLaw A S.toStandardGMA.BlockMatrix (∑ i : Fin r, d i) where
  toPolynomialLaw := S.detPolyLaw
  isHomogeneous := isHomogeneous_finset_sum Finset.univ _ fun σ _ ↦
    (multilinearToPolyLaw_isHomogeneous (S.permMultilinear σ)).smul _
  isMultiplicative := isMultiplicative_of_mvPoly S.detPolyLaw
    (MvPolynomial.map_injective (algebraMap A K) S.algebraMap_injective <| by
      rw [S.map_eval_detPolyLaw_mvPoly, map_one, map_one, Matrix.det_one])
    (fun _ _ _ ↦ MvPolynomial.map_injective (algebraMap A K) S.algebraMap_injective <| by
      rw [map_mul, S.map_eval_detPolyLaw_mvPoly, S.map_eval_detPolyLaw_mvPoly,
        S.map_eval_detPolyLaw_mvPoly, map_mul, Matrix.det_mul])

theorem algebraMap_ground_detLaw (S : SubmoduleGMA A K d) (x : S.toStandardGMA.BlockMatrix) :
    algebraMap A K (S.detLaw.ground x) = (S.toMatrixAlgHom x).det := by
  classical
  rw [PolynomialLaw.DeterminantLaw.ground_def]
  change algebraMap A K (S.detPolyLaw.ground x) = _
  rw [detPolyLaw]
  simp only [PolynomialLaw.ground_sum, PolynomialLaw.ground_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, multilinearToPolyLaw_ground, map_sum, map_mul,
    S.algebraMap_permMultilinear, Matrix.det_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]; simp

theorem map_charpoly_detLaw (S : SubmoduleGMA A K d) (x : S.toStandardGMA.BlockMatrix) :
    (S.detLaw.charpoly x).map (algebraMap A K) = (S.toMatrixAlgHom x).charpoly := by
  let toPolyA : MvPolynomial (Fin 1) A →ₐ[A] Polynomial A :=
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial A))
  let toPolyK : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial K))
  let z₀ : MvPolynomial (Fin 1) A ⊗[A] S.toStandardGMA.BlockMatrix :=
    MvPolynomial.X 0 ⊗ₜ[A] 1 - 1 ⊗ₜ[A] x
  have h2 := congrArg toPolyK (S.map_eval_detPolyLaw_mvPoly z₀)
  have hcomm : toPolyK.toRingHom.comp (MvPolynomial.map (algebraMap A K)) =
      (Polynomial.mapRingHom (algebraMap A K)).comp toPolyA.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext; intro a
      change toPolyK (MvPolynomial.map (algebraMap A K) (MvPolynomial.C a)) =
        Polynomial.map (algebraMap A K) (toPolyA (MvPolynomial.C a))
      simp [toPolyK, toPolyA, Polynomial.algebraMap_eq]
    · intro i
      change toPolyK (MvPolynomial.map (algebraMap A K) (MvPolynomial.X i)) =
        Polynomial.map (algebraMap A K) (toPolyA (MvPolynomial.X i))
      simp [toPolyK, toPolyA]
  have hLHS : toPolyK (MvPolynomial.map (algebraMap A K)
      (TensorProduct.rid A _ (S.detPolyLaw.toFun _ z₀))) =
      (S.detLaw.charpoly x).map (algebraMap A K) := by
    change (toPolyK.toRingHom.comp (MvPolynomial.map (algebraMap A K))) _ = _
    rw [hcomm]
    change Polynomial.map (algebraMap A K)
        (toPolyA (TensorProduct.rid A _ (S.detLaw.toPolynomialLaw.toFun _ z₀))) = _
    rw [← PolynomialLaw.DeterminantLaw.eval_def, S.detLaw.eval_isCompat toPolyA z₀,
      PolynomialLaw.DeterminantLaw.charpoly_def]
    congr 2; simp [z₀, toPolyA, map_sub, LinearMap.rTensor_tmul]
  rw [hLHS] at h2; rw [h2, Matrix.charpoly]
  change toPolyK.toRingHom ((S.toMatrixMvPoly 1 z₀).det) = _
  rw [RingHom.map_det]; congr 1; apply Matrix.ext; intro p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, z₀, map_sub, Matrix.sub_apply,
    S.toMatrixMvPoly_tmul_apply, map_one, MvPolynomial.map_X, one_mul, Matrix.one_apply,
    Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp [toPolyK, Polynomial.algebraMap_eq]
  · simp [hpq, toPolyK, Polynomial.algebraMap_eq]

theorem trace_detLaw (S : SubmoduleGMA A K d) :
    S.detLaw.trace = S.toStandardGMA.toGMAStructure.traceLinearMap := by
  ext x; apply S.algebraMap_injective
  rw [S.toStandardGMA.toGMAStructure_traceLinearMap]
  have htrK : algebraMap A K (∑ i : Fin r, (Matrix.of fun a b ↦
        S.toStandardGMA.diagEquiv i (x.entry i i a b)).trace) = (S.toMatrixAlgHom x).trace := by
    rw [map_sum, Matrix.trace, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, map_sum, toMatrixAlgHom_apply]
    exact Finset.sum_congr rfl fun a _ ↦ S.algebraMap_diagLinearEquiv i (x.entry i i a a)
  rw [htrK]
  by_cases hpos : 1 ≤ ∑ i : Fin r, d i
  · have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff ((∑ i : Fin r, d i) - 1))
      (S.map_charpoly_detLaw x)
    rw [Polynomial.coeff_map, S.detLaw.coeff_charpoly_sub x hpos, pow_one, neg_one_mul,
      ← S.detLaw.trace_apply, map_neg] at hcoeff
    have hcard : Fintype.card (Σ i : Fin r, Fin (d i)) = ∑ i : Fin r, d i := by simp
    have hne : Nonempty (Σ i : Fin r, Fin (d i)) := Fintype.card_pos_iff.mp (by omega)
    have hm := Matrix.trace_eq_neg_charpoly_coeff (S.toMatrixAlgHom x)
    rw [hcard] at hm; rw [hm, ← hcoeff, neg_neg]
  · have hzero : ∑ i : Fin r, d i = 0 := by omega
    have hemp : IsEmpty (Σ i : Fin r, Fin (d i)) := Fintype.card_eq_zero_iff.mp (by simp [hzero])
    rw [S.detLaw.trace_apply, S.detLaw.extTrace_eq_zero_of_lt x (by omega), map_zero,
      Matrix.trace, Finset.sum_eq_zero (fun p _ ↦ IsEmpty.elim hemp p)]

/-- Cayley–Hamilton identity for `SubmoduleGMA.detLaw`: every element `x` of a `SubmoduleGMA`
is annihilated by its characteristic polynomial `P_D(x, X)`. -/
theorem detLaw_charpolyEval_eq_zero (S : SubmoduleGMA A K d) (x : S.toStandardGMA.BlockMatrix) :
    Polynomial.aeval x (S.detLaw.charpoly x) = 0 := by
  apply S.toMatrixAlgHom_injective; rw [map_zero]
  have haev : S.toMatrixAlgHom (Polynomial.aeval x (S.detLaw.charpoly x)) =
      Polynomial.aeval (S.toMatrixAlgHom x) ((S.detLaw.charpoly x).map (algebraMap A K)) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    change S.toMatrixAlgHom.toRingHom (Polynomial.eval₂ _ x (S.detLaw.charpoly x)) = _
    rw [Polynomial.hom_eval₂]; congr 1
    apply RingHom.ext; intro a
    change S.toMatrixAlgHom (algebraMap A _ a) = algebraMap K _ (algebraMap A K a)
    rw [S.toMatrixAlgHom.commutes, IsScalarTower.algebraMap_apply A K]
  rw [haev, S.map_charpoly_detLaw x, Matrix.aeval_self_charpoly]

end SubmoduleGMA

/-! ### 2. Explicit Characteristic-Free Degree-2 Determinant Law on `StandardGMA A ![1, 1]` -/

section DetLawTwoHelpers

variable {A : Type u} [CommRing A]

private def idx0 (i : Fin 2) : Fin (![1, 1] i) := ⟨0, by fin_cases i <;> decide⟩

private lemma fin_one_eq_idx0 (i : Fin 2) (a : Fin (![1, 1] i)) : a = idx0 i := by
  fin_cases i <;> fin_cases a <;> rfl

private lemma sum_fin_one_idx0 {α : Type*} [AddCommMonoid α] (i : Fin 2)
    (f : Fin (![1, 1] i) → α) : ∑ a : Fin (![1, 1] i), f a = f (idx0 i) :=
  Finset.sum_eq_single (idx0 i) (fun b _ hb ↦ absurd (fin_one_eq_idx0 i b) hb)
    (fun h ↦ absurd (Finset.mem_univ _) h)

private def pDiag (S : StandardGMA A ![1, 1]) (i : Fin 2) : S.BlockMatrix →ₗ[A] A where
  toFun x := S.diagEquiv i (x.entry i i (idx0 i) (idx0 i))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def offPair (S : StandardGMA A ![1, 1]) :
    S.BlockMatrix →ₗ[A] S.BlockMatrix →ₗ[A] A :=
  LinearMap.mk₂ A
    (fun x y ↦ S.diagEquiv 0 (S.mul (x.entry 0 1 (idx0 0) (idx0 1))
      (y.entry 1 0 (idx0 1) (idx0 0))))
    (fun _ _ _ ↦ by rw [StandardGMA.BlockMatrix.add_entry, Matrix.add_apply, S.add_mul, map_add])
    (fun _ _ _ ↦ by
      rw [StandardGMA.BlockMatrix.smul_entry, Matrix.smul_apply, S.smul_mul, map_smul, smul_eq_mul])
    (fun _ _ _ ↦ by rw [StandardGMA.BlockMatrix.add_entry, Matrix.add_apply, S.mul_add, map_add])
    (fun _ _ _ ↦ by
      rw [StandardGMA.BlockMatrix.smul_entry, Matrix.smul_apply, S.mul_smul, map_smul, smul_eq_mul])

private noncomputable def evalDiagB (S : StandardGMA A ![1, 1]) (i : Fin 2)
    (B : Type*) [CommSemiring B] [Algebra A B] : (B ⊗[A] S.BlockMatrix) →ₗ[A] B :=
  (TensorProduct.rid A B).toLinearMap.comp (((pDiag S i).baseChange B).restrictScalars A)

private lemma evalDiagB_tmul (S : StandardGMA A ![1, 1]) (i : Fin 2)
    (B : Type*) [CommSemiring B] [Algebra A B] (b : B) (x : S.BlockMatrix) :
    evalDiagB S i B (b ⊗ₜ[A] x) = b * algebraMap A B (pDiag S i x) := by
  simp [evalDiagB, Algebra.smul_def, mul_comm]

private lemma evalDiagB_compat (S : StandardGMA A ![1, 1]) (i : Fin 2)
    {B B' : Type*} [CommSemiring B] [Algebra A B] [CommSemiring B'] [Algebra A B']
    (φ : B →ₐ[A] B') (z : B ⊗[A] S.BlockMatrix) :
    φ (evalDiagB S i B z) = evalDiagB S i B' (φ.toLinearMap.rTensor S.BlockMatrix z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [evalDiagB_tmul, map_mul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private noncomputable def pairB (S : StandardGMA A ![1, 1])
    (B : Type*) [CommSemiring B] [Algebra A B] :
    (B ⊗[A] S.BlockMatrix) →ₗ[A] (B ⊗[A] S.BlockMatrix) →ₗ[A] B :=
  TensorProduct.lift <| LinearMap.mk₂ A
    (fun s₁ x₁ ↦ TensorProduct.lift <| LinearMap.mk₂ A
      (fun s₂ x₂ ↦ s₁ * s₂ * algebraMap A B (offPair S x₁ x₂))
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp only [Algebra.smul_def]; ring)
      (fun _ _ _ ↦ by rw [map_add, map_add]; ring)
      (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def]; ring))
    (fun _ _ _ ↦ by
      apply TensorProduct.ext'; intro s₂ x₂
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply]; ring)
    (fun _ _ _ ↦ by
      apply TensorProduct.ext'; intro s₂ x₂
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        Algebra.smul_def]; ring)
    (fun _ _ _ ↦ by
      apply TensorProduct.ext'; intro s₂ x₂
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        map_add]; ring)
    (fun _ _ _ ↦ by
      apply TensorProduct.ext'; intro s₂ x₂
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]; ring)

private lemma pairB_tmul (S : StandardGMA A ![1, 1]) (B : Type*) [CommSemiring B] [Algebra A B]
    (s₁ s₂ : B) (x₁ x₂ : S.BlockMatrix) :
    pairB S B (s₁ ⊗ₜ[A] x₁) (s₂ ⊗ₜ[A] x₂) = s₁ * s₂ * algebraMap A B (offPair S x₁ x₂) := rfl

private lemma pairB_smul (S : StandardGMA A ![1, 1]) (B : Type*) [CommSemiring B] [Algebra A B]
    (s t : B) (u v : B ⊗[A] S.BlockMatrix) :
    pairB S B (s • u) (t • v) = s * t * pairB S B u v := by
  induction u using TensorProduct.inductionOn with
  | tmul b₁ x₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul b₂ x₂ =>
      change pairB S B ((s * b₁) ⊗ₜ[A] x₁) ((t * b₂) ⊗ₜ[A] x₂) = _
      rw [pairB_tmul, pairB_tmul]; ring
    | add _ _ h₁ h₂ => simp only [smul_add, map_add, mul_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [smul_add, map_add, LinearMap.add_apply, mul_add, h₁, h₂]

private lemma pairB_compat (S : StandardGMA A ![1, 1])
    {B B' : Type*} [CommSemiring B] [Algebra A B] [CommSemiring B'] [Algebra A B']
    (φ : B →ₐ[A] B') (u v : B ⊗[A] S.BlockMatrix) :
    φ (pairB S B u v) =
      pairB S B' (φ.toLinearMap.rTensor S.BlockMatrix u)
        (φ.toLinearMap.rTensor S.BlockMatrix v) := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ =>
    induction v using TensorProduct.inductionOn with
    | tmul _ _ => simp [pairB_tmul, map_mul]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

private noncomputable def pairPolyLaw (S : StandardGMA A ![1, 1]) : S.BlockMatrix →ₚₗ[A] A where
  toFun' B _ _ z := pairB S B z z ⊗ₜ[A] (1 : A)
  isCompat' {B _ _ B' _ _} φ := by
    ext z; simp only [Function.comp_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      pairB_compat]

private noncomputable def detPolyLawTwo (S : StandardGMA A ![1, 1]) : S.BlockMatrix →ₚₗ[A] A :=
  (pDiag S 0).toPolynomialLaw * (pDiag S 1).toPolynomialLaw + (-1 : A) • pairPolyLaw S

private lemma detPolyLawTwo_eval_eq (S : StandardGMA A ![1, 1])
    (B : Type*) [CommRing B] [Algebra A B] (z : B ⊗[A] S.BlockMatrix) :
    TensorProduct.rid A B ((detPolyLawTwo S).toFun B z) =
      evalDiagB S 0 B z * evalDiagB S 1 B z - pairB S B z z := by
  rw [detPolyLawTwo, PolynomialLaw.toFun_add, Pi.add_apply, PolynomialLaw.toFun_mul_apply,
    PolynomialLaw.toFun_smul, Pi.smul_apply, map_add, rid_mul_eq, map_smul,
    LinearMap.toPolynomialLaw_toFun, LinearMap.toPolynomialLaw_toFun]
  have hpair : TensorProduct.rid A B ((pairPolyLaw S).toFun B z) = pairB S B z z := by
    rcases exists_fin_sum_tmul z with ⟨k, s, m, rfl⟩
    let φ : MvPolynomial (Fin k) A →ₐ[A] B := MvPolynomial.aeval s
    let z₀ : MvPolynomial (Fin k) A ⊗[A] S.BlockMatrix := ∑ i : Fin k, MvPolynomial.X i ⊗ₜ[A] m i
    have hz : φ.toLinearMap.rTensor S.BlockMatrix z₀ = ∑ i : Fin k, s i ⊗ₜ[A] m i := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [φ, LinearMap.rTensor_tmul]
    rw [← hz, ← PolynomialLaw.isCompat_apply (f := pairPolyLaw S) φ z₀]
    have hrid : ∀ w : MvPolynomial (Fin k) A ⊗[A] A,
        TensorProduct.rid A B (φ.toLinearMap.rTensor A w) = φ (TensorProduct.rid A _ w) :=
          fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul _ _ => simp [Algebra.smul_def, map_mul]
      | add _ _ h₁ h₂ => simp [h₁, h₂]
    rw [hrid, ← PolynomialLaw.toFun'_eq_toFun]
    change φ (TensorProduct.rid A _ (pairB S _ z₀ z₀ ⊗ₜ[A] (1 : A))) = _
    simp [pairB_compat]
  rw [hpair, neg_one_smul, sub_eq_add_neg]; rfl

private lemma evalDiagB_mul_zero (S : StandardGMA A ![1, 1])
    (B : Type*) [CommSemiring B] [Algebra A B] (u v : B ⊗[A] S.BlockMatrix) :
    evalDiagB S 0 B (u * v) = evalDiagB S 0 B u * evalDiagB S 0 B v + pairB S B u v := by
  induction u using TensorProduct.inductionOn with
  | tmul s x =>
    induction v using TensorProduct.inductionOn with
    | tmul t y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, evalDiagB_tmul, evalDiagB_tmul, evalDiagB_tmul,
        pairB_tmul]
      have hxy : pDiag S 0 (x * y) = pDiag S 0 x * pDiag S 0 y + offPair S x y := by
        simp [pDiag, offPair, StandardGMA.BlockMatrix.mul_entry_apply, Fin.sum_univ_two,
          sum_fin_one_idx0, S.diagEquiv_mul_diag]
      rw [hxy, map_add, map_mul]; ring
    | add _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
  | add _ _ h₁ h₂ => simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]; ring

private lemma evalDiagB_mul_one (S : StandardGMA A ![1, 1])
    (B : Type*) [CommSemiring B] [Algebra A B] (u v : B ⊗[A] S.BlockMatrix) :
    evalDiagB S 1 B (u * v) = pairB S B v u + evalDiagB S 1 B u * evalDiagB S 1 B v := by
  induction u using TensorProduct.inductionOn with
  | tmul s x =>
    induction v using TensorProduct.inductionOn with
    | tmul t y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, evalDiagB_tmul, evalDiagB_tmul, evalDiagB_tmul,
        pairB_tmul]
      have hxy : pDiag S 1 (x * y) = offPair S y x + pDiag S 1 x * pDiag S 1 y := by
        simp only [pDiag, offPair, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply,
          StandardGMA.BlockMatrix.mul_entry_apply, Fin.sum_univ_two, sum_fin_one_idx0, map_add,
          S.diagEquiv_mul_diag]
        congr 1; simp only [StandardGMA.mul_def]; exact (S.mul_comm_diag _ _).symm
      rw [hxy, map_add, map_mul]; ring
    | add _ _ h₁ h₂ => simp only [mul_add, map_add, LinearMap.add_apply, h₁, h₂]; ring
  | add _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring

private lemma pairB_mul_mul (S : StandardGMA A ![1, 1])
    (B : Type*) [CommSemiring B] [Algebra A B] (u₁ v₁ u₂ v₂ : B ⊗[A] S.BlockMatrix) :
    pairB S B (u₁ * v₁) (u₂ * v₂) =
      evalDiagB S 0 B u₁ * evalDiagB S 0 B v₂ * pairB S B v₁ u₂ +
      evalDiagB S 0 B u₁ * evalDiagB S 1 B u₂ * pairB S B v₁ v₂ +
      evalDiagB S 1 B v₁ * evalDiagB S 0 B v₂ * pairB S B u₁ u₂ +
      evalDiagB S 1 B v₁ * evalDiagB S 1 B u₂ * pairB S B u₁ v₂ := by
  induction u₁ using TensorProduct.inductionOn with
  | tmul s₁ x₁ =>
    induction v₁ using TensorProduct.inductionOn with
    | tmul t₁ y₁ =>
      induction u₂ using TensorProduct.inductionOn with
      | tmul s₂ x₂ =>
        induction v₂ using TensorProduct.inductionOn with
        | tmul t₂ y₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, pairB_tmul, evalDiagB_tmul, offPair,
            LinearMap.mk₂_apply]
          have h01 : (x₁ * y₁).entry 0 1 (idx0 0) (idx0 1) =
              pDiag S 0 x₁ • y₁.entry 0 1 (idx0 0) (idx0 1) +
                pDiag S 1 y₁ • x₁.entry 0 1 (idx0 0) (idx0 1) := by
            simp only [StandardGMA.BlockMatrix.mul_entry_apply, Fin.sum_univ_two, sum_fin_one_idx0]
            rw [← (S.diagEquiv 0).symm_apply_apply (x₁.entry 0 0 _ _), S.diag_symm_mul,
              ← (S.diagEquiv 1).symm_apply_apply (y₁.entry 1 1 _ _), S.mul_diag_symm]; rfl
          have h10 : (x₂ * y₂).entry 1 0 (idx0 1) (idx0 0) =
              pDiag S 0 y₂ • x₂.entry 1 0 (idx0 1) (idx0 0) +
                pDiag S 1 x₂ • y₂.entry 1 0 (idx0 1) (idx0 0) := by
            simp only [StandardGMA.BlockMatrix.mul_entry_apply, Fin.sum_univ_two, sum_fin_one_idx0]
            rw [← (S.diagEquiv 0).symm_apply_apply (y₂.entry 0 0 _ _), S.mul_diag_symm,
              ← (S.diagEquiv 1).symm_apply_apply (x₂.entry 1 1 _ _), S.diag_symm_mul]; rfl
          rw [h01, h10, S.add_mul, S.mul_add, S.mul_add, S.smul_mul, S.smul_mul, S.smul_mul,
            S.smul_mul, S.mul_smul, S.mul_smul, S.mul_smul, S.mul_smul]
          simp only [map_add, map_smul, smul_eq_mul, map_mul]; ring
        | add _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
      | add _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
    | add _ _ h₁ h₂ => simp only [mul_add, map_add, LinearMap.add_apply, h₁, h₂]; ring
  | add _ _ h₁ h₂ => simp only [add_mul, map_add, LinearMap.add_apply, h₁, h₂]; ring

private lemma pairB_quad_comm (S : StandardGMA A ![1, 1])
    (B : Type*) [CommRing B] [Algebra A B] (u₁ v₁ u₂ v₂ : B ⊗[A] S.BlockMatrix) :
    pairB S B u₁ v₂ * pairB S B v₁ u₂ = pairB S B u₁ u₂ * pairB S B v₁ v₂ := by
  induction u₁ using TensorProduct.inductionOn with
  | tmul s₁ x₁ =>
    induction v₁ using TensorProduct.inductionOn with
    | tmul t₁ y₁ =>
      induction u₂ using TensorProduct.inductionOn with
      | tmul s₂ x₂ =>
        induction v₂ using TensorProduct.inductionOn with
        | tmul t₂ y₂ =>
          simp only [pairB_tmul, offPair, LinearMap.mk₂_apply]
          have hA : S.diagEquiv 0 (S.mul (x₁.entry 0 1 (idx0 0) (idx0 1))
                (y₂.entry 1 0 (idx0 1) (idx0 0))) *
              S.diagEquiv 0 (S.mul (y₁.entry 0 1 (idx0 0) (idx0 1))
                (x₂.entry 1 0 (idx0 1) (idx0 0))) =
              S.diagEquiv 0 (S.mul (x₁.entry 0 1 (idx0 0) (idx0 1))
                (x₂.entry 1 0 (idx0 1) (idx0 0))) *
              S.diagEquiv 0 (S.mul (y₁.entry 0 1 (idx0 0) (idx0 1))
                (y₂.entry 1 0 (idx0 1) (idx0 0))) := by
            rw [← S.diagEquiv_mul_diag, S.mul_assoc_mul,
              ← S.mul_assoc_mul (y₂.entry 1 0 (idx0 1) (idx0 0))]
            have hc := ((S.diagEquiv 1).symm_apply_apply
              (S.mul (y₂.entry 1 0 (idx0 1) (idx0 0)) (y₁.entry 0 1 (idx0 0) (idx0 1)))).symm
            rw [hc, S.diag_symm_mul, S.mul_smul, map_smul, smul_eq_mul]
            simp only [StandardGMA.mul_def]
            rw [S.mul_comm_diag (y₂.entry 1 0 (idx0 1) (idx0 0)) (y₁.entry 0 1 (idx0 0) (idx0 1)),
              mul_comm]
          have hB := congrArg (algebraMap A B) hA; simp only [map_mul] at hB
          linear_combination (s₁ * t₁ * s₂ * t₂) * hB
        | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, mul_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, add_mul, h₁, h₂]

end DetLawTwoHelpers

namespace StandardGMA

variable {A : Type u} [CommRing A]

/-- Characteristic-free canonical degree-2 determinant law on any `StandardGMA A ![1, 1]` over any
commutative ring `A`, with ground formula `a₀₀ a₁₁ - φ₀(a₀₁ a₁₀)`. -/
def detLawTwo (S : StandardGMA A ![1, 1]) :
    PolynomialLaw.DeterminantLaw A S.BlockMatrix 2 where
  toPolynomialLaw := detPolyLawTwo S
  isHomogeneous :=
    ((pDiag S 0).isHomogeneousOfDegree_toPolynomialLaw.mul
      (pDiag S 1).isHomogeneousOfDegree_toPolynomialLaw).add
      ((by
        rw [PolynomialLaw.isHomogeneousOfDegree_iff]
        intro B _ _ s z
        change pairB S B (s • z) (s • z) ⊗ₜ[A] (1 : A) = s ^ 2 • (pairB S B z z ⊗ₜ[A] (1 : A))
        rw [pairB_smul, TensorProduct.smul_tmul', smul_eq_mul, sq] :
        (pairPolyLaw S).IsHomogeneousOfDegree 2).smul (-1 : A))
  isMultiplicative := isMultiplicative_of_mvPoly (detPolyLawTwo S)
    (by
      rw [detPolyLawTwo_eval_eq]
      change evalDiagB S 0 _ ((1 : _) ⊗ₜ[A] 1) * evalDiagB S 1 _ ((1 : _) ⊗ₜ[A] 1) -
        pairB S _ ((1 : _) ⊗ₜ[A] 1) ((1 : _) ⊗ₜ[A] 1) = 1
      rw [evalDiagB_tmul, evalDiagB_tmul, pairB_tmul]
      have h0 : pDiag S 0 (1 : S.BlockMatrix) = 1 := by
        simp only [pDiag, LinearMap.coe_mk, AddHom.coe_mk, BlockMatrix.one_entry_same,
          Matrix.diagonal_apply_eq, LinearEquiv.apply_symm_apply]
      have h1 : pDiag S 1 (1 : S.BlockMatrix) = 1 := by
        simp only [pDiag, LinearMap.coe_mk, AddHom.coe_mk, BlockMatrix.one_entry_same,
          Matrix.diagonal_apply_eq, LinearEquiv.apply_symm_apply]
      have hoff : offPair S 1 1 = 0 := by simp [offPair]
      simp [h0, h1, hoff])
    (fun _ x y ↦ by
      rw [detPolyLawTwo_eval_eq, detPolyLawTwo_eval_eq, detPolyLawTwo_eval_eq,
        evalDiagB_mul_zero, evalDiagB_mul_one, pairB_mul_mul]
      linear_combination pairB_quad_comm S _ x y x y)

theorem ground_detLawTwo (S : StandardGMA A ![1, 1]) (x : S.BlockMatrix) :
    S.detLawTwo.ground x =
      S.diagEquiv 0 (x.entry 0 0 ⟨0, by decide⟩ ⟨0, by decide⟩) *
        S.diagEquiv 1 (x.entry 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩) -
        S.diagEquiv 0 (S.mul (x.entry 0 1 ⟨0, by decide⟩ ⟨0, by decide⟩)
          (x.entry 1 0 ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
  have h := detPolyLawTwo_eval_eq S A ((1 : A) ⊗ₜ[A] x)
  rw [evalDiagB_tmul, evalDiagB_tmul, pairB_tmul] at h
  have hg : S.detLawTwo.ground x =
      TensorProduct.rid A A ((detPolyLawTwo S).toFun A ((1 : A) ⊗ₜ[A] x)) := by
    have he := S.detLawTwo.eval_one_tmul A x
    rw [Algebra.algebraMap_self, RingHom.id_apply, PolynomialLaw.DeterminantLaw.eval_def] at he
    exact he.symm
  rw [hg, h]; simp [pDiag, offPair, idx0]

private lemma charpoly_detLawTwo_baseChange (S : StandardGMA A ![1, 1])
    (B : Type*) [CommRing B] [Algebra A B] (z : B ⊗[A] S.BlockMatrix) :
    (S.detLawTwo.baseChange B).charpoly z =
      Polynomial.X ^ 2 - Polynomial.C (evalDiagB S 0 B z + evalDiagB S 1 B z) * Polynomial.X +
        Polynomial.C (evalDiagB S 0 B z * evalDiagB S 1 B z - pairB S B z z) := by
  rw [PolynomialLaw.DeterminantLaw.charpoly_def, PolynomialLaw.DeterminantLaw.eval_baseChange]
  let cB : B →ₐ[A] Polynomial B := (Polynomial.CAlgHom (R := B)).restrictScalars A
  let zP := cB.toLinearMap.rTensor S.BlockMatrix z
  have harg : TensorProduct.AlgebraTensorModule.cancelBaseChange A B (Polynomial B) (Polynomial B)
      S.BlockMatrix (Polynomial.X ⊗ₜ[B] (1 : B ⊗[A] S.BlockMatrix) - (1 : Polynomial B) ⊗ₜ[B] z) =
      Polynomial.X ⊗ₜ[A] (1 : S.BlockMatrix) - zP := by
    rw [map_sub]; congr 1
    · change TensorProduct.AlgebraTensorModule.cancelBaseChange A B (Polynomial B) (Polynomial B)
        S.BlockMatrix (Polynomial.X ⊗ₜ[B] ((1 : B) ⊗ₜ[A] (1 : S.BlockMatrix))) = _; simp
    · induction z using TensorProduct.inductionOn with
      | tmul b x => simp [zP, cB, Algebra.smul_def, Polynomial.algebraMap_eq]
      | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, zP, h₁, h₂]
  rw [harg, PolynomialLaw.DeterminantLaw.eval_def]
  change TensorProduct.rid A (Polynomial B)
      ((detPolyLawTwo S).toFun (Polynomial B) (Polynomial.X ⊗ₜ[A] 1 - zP)) = _
  rw [detPolyLawTwo_eval_eq]
  have hdiag : ∀ i : Fin 2, evalDiagB S i (Polynomial B) zP = Polynomial.C (evalDiagB S i B z) :=
    fun i ↦ (evalDiagB_compat S i cB z).symm
  have hpair : pairB S (Polynomial B) zP zP = Polynomial.C (pairB S B z z) :=
    (pairB_compat S cB z z).symm
  have h1d : ∀ i : Fin 2, evalDiagB S i (Polynomial B) (Polynomial.X ⊗ₜ[A] (1 : S.BlockMatrix)) =
      Polynomial.X := fun i ↦ by
    rw [evalDiagB_tmul]; have hp : pDiag S i (1 : S.BlockMatrix) = 1 := by
      fin_cases i <;> simp only [pDiag, LinearMap.coe_mk, AddHom.coe_mk,
        BlockMatrix.one_entry_same, Matrix.diagonal_apply_eq, LinearEquiv.apply_symm_apply]
    rw [hp, map_one, _root_.mul_one]
  have h1pL : ∀ w, pairB S (Polynomial B) (Polynomial.X ⊗ₜ[A] (1 : S.BlockMatrix)) w = 0 :=
    fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => rw [pairB_tmul]; simp [offPair]
    | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  have h1pR : ∀ w, pairB S (Polynomial B) w (Polynomial.X ⊗ₜ[A] (1 : S.BlockMatrix)) = 0 :=
    fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => rw [pairB_tmul]; simp [offPair]
    | add _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  rw [map_sub, map_sub, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    h1d 0, h1d 1, hdiag 0, hdiag 1, h1pL, h1pR, h1pL, hpair]
  simp only [map_add, map_sub, map_mul]; ring

theorem trace_detLawTwo (S : StandardGMA A ![1, 1]) :
    S.detLawTwo.trace = S.toGMAStructure.traceLinearMap := by
  ext x
  have hcp : S.detLawTwo.charpoly x = (S.detLawTwo.baseChange A).charpoly ((1 : A) ⊗ₜ[A] x) := by
    rw [PolynomialLaw.DeterminantLaw.charpoly_def, PolynomialLaw.DeterminantLaw.charpoly_def,
      PolynomialLaw.DeterminantLaw.eval_baseChange]
    congr 1; rw [map_sub]
    have h1 : TensorProduct.AlgebraTensorModule.cancelBaseChange A A (Polynomial A) (Polynomial A)
        S.BlockMatrix (Polynomial.X ⊗ₜ[A] ((1 : A) ⊗ₜ[A] (1 : S.BlockMatrix))) =
        Polynomial.X ⊗ₜ[A] (1 : S.BlockMatrix) := by simp
    have h2 : TensorProduct.AlgebraTensorModule.cancelBaseChange A A (Polynomial A) (Polynomial A)
        S.BlockMatrix ((1 : Polynomial A) ⊗ₜ[A] ((1 : A) ⊗ₜ[A] x)) =
          (1 : Polynomial A) ⊗ₜ[A] x := by
      simp
    exact congrArg₂ HSub.hSub h1.symm h2.symm
  have h1 := congrArg (fun p : Polynomial A ↦ p.coeff 1)
    (hcp.trans (S.charpoly_detLawTwo_baseChange A ((1 : A) ⊗ₜ[A] x)))
  have hc1 := S.detLawTwo.coeff_charpoly_sub x (by omega : 1 ≤ 2)
  rw [show 2 - 1 = 1 by rfl, pow_one, neg_one_mul, ← S.detLawTwo.trace_apply] at hc1
  rw [hc1, evalDiagB_tmul, evalDiagB_tmul, pairB_tmul] at h1
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Algebra.algebraMap_self, RingHom.id_apply] at h1
  have htr : S.detLawTwo.trace x = pDiag S 0 x + pDiag S 1 x := neg_inj.mp (by simpa using h1)
  rw [htr, S.toGMAStructure_traceLinearMap]
  simp [pDiag, Matrix.trace, Fin.sum_univ_two, sum_fin_one_idx0]

/-- Universal Cayley–Hamilton identity for `StandardGMA.detLawTwo`: over every commutative
`A`-algebra `B`, every element `z ∈ B ⊗[A] S.BlockMatrix` is annihilated by its characteristic
polynomial. -/
theorem detLawTwo_baseChange_charpolyEval_eq_zero (S : StandardGMA A ![1, 1])
    (B : Type*) [CommRing B] [Algebra A B] (z : B ⊗[A] S.BlockMatrix) :
    Polynomial.aeval z ((S.detLawTwo.baseChange B).charpoly z) = 0 := by
  rw [S.charpoly_detLawTwo_baseChange B z]
  let P (u : B ⊗[A] S.BlockMatrix) : B ⊗[A] S.BlockMatrix :=
    u * u - (evalDiagB S 0 B u + evalDiagB S 1 B u) • u +
      (evalDiagB S 0 B u * evalDiagB S 1 B u - pairB S B u u) • 1
  have hgoal : Polynomial.aeval z (Polynomial.X ^ 2 -
      Polynomial.C (evalDiagB S 0 B z + evalDiagB S 1 B z) * Polynomial.X +
      Polynomial.C (evalDiagB S 0 B z * evalDiagB S 1 B z - pairB S B z z)) = P z := by
    simp only [P, map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, ← add_smul, smul_smul, sq,
      _root_.one_mul]
    rw [mul_comm (evalDiagB S 1 B z), ← sub_smul]
  rw [hgoal]; clear hgoal
  let Q (u v : B ⊗[A] S.BlockMatrix) : B ⊗[A] S.BlockMatrix :=
    u * v + v * u - (evalDiagB S 0 B u + evalDiagB S 1 B u) • v -
      (evalDiagB S 0 B v + evalDiagB S 1 B v) • u +
      (evalDiagB S 0 B u * evalDiagB S 1 B v + evalDiagB S 0 B v * evalDiagB S 1 B u -
        pairB S B u v - pairB S B v u) • 1
  have hch_ground : ∀ x : S.BlockMatrix,
      x * x - (pDiag S 0 x + pDiag S 1 x) • x +
        (pDiag S 0 x * pDiag S 1 x - offPair S x x) • (1 : S.BlockMatrix) = 0 := fun x ↦ by
    ext i j a b; rw [fin_one_eq_idx0 i a, fin_one_eq_idx0 j b]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · apply (S.diagEquiv 0).injective
      simp only [BlockMatrix.add_entry, BlockMatrix.sub_entry, BlockMatrix.smul_entry,
        BlockMatrix.one_entry_same, BlockMatrix.mul_entry_apply, BlockMatrix.zero_entry,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Matrix.zero_apply, Fin.sum_univ_two, sum_fin_one_idx0, map_add, map_sub, map_smul,
        map_zero, LinearEquiv.apply_symm_apply, smul_eq_mul, S.diagEquiv_mul_diag, pDiag, offPair,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply]; ring
    · simp only [BlockMatrix.add_entry, BlockMatrix.sub_entry, BlockMatrix.smul_entry,
        BlockMatrix.mul_entry_apply, BlockMatrix.zero_entry, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.zero_apply, Fin.sum_univ_two, sum_fin_one_idx0, pDiag,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [BlockMatrix.one_entry_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.zero_apply, smul_zero,
        add_zero, ← (S.diagEquiv 0).symm_apply_apply (x.entry 0 0 _ _), S.diag_symm_mul,
        ← (S.diagEquiv 1).symm_apply_apply (x.entry 1 1 _ _), S.mul_diag_symm,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, add_smul]
      abel
    · simp only [BlockMatrix.add_entry, BlockMatrix.sub_entry, BlockMatrix.smul_entry,
        BlockMatrix.mul_entry_apply, BlockMatrix.zero_entry, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.zero_apply, Fin.sum_univ_two, sum_fin_one_idx0, pDiag,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [BlockMatrix.one_entry_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.zero_apply, smul_zero,
        add_zero, ← (S.diagEquiv 0).symm_apply_apply (x.entry 0 0 _ _), S.mul_diag_symm,
        ← (S.diagEquiv 1).symm_apply_apply (x.entry 1 1 _ _), S.diag_symm_mul,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, add_smul]
      abel
    · apply (S.diagEquiv 1).injective
      simp only [BlockMatrix.add_entry, BlockMatrix.sub_entry, BlockMatrix.smul_entry,
        BlockMatrix.one_entry_same, BlockMatrix.mul_entry_apply, BlockMatrix.zero_entry,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Matrix.zero_apply, Fin.sum_univ_two, sum_fin_one_idx0, map_add, map_sub, map_smul,
        map_zero, LinearEquiv.apply_symm_apply, smul_eq_mul, S.diagEquiv_mul_diag, pDiag, offPair,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply]
      simp only [StandardGMA.mul_def]
      rw [S.mul_comm_diag (x.entry 1 0 _ _) (x.entry 0 1 _ _)]; ring
  have hP_add : ∀ u v, P (u + v) = P u + P v + Q u v := fun u v ↦ by
    simp only [P, Q, _root_.mul_add, _root_.add_mul, map_add, LinearMap.add_apply, smul_add,
      add_smul, sub_smul]; abel
  have hP_tmul : ∀ (s : B) (x : S.BlockMatrix), P (s ⊗ₜ[A] x) = 0 := fun s x ↦ by
    have hone : (1 : B ⊗[A] S.BlockMatrix) = (1 : B) ⊗ₜ[A] 1 := rfl
    have hsm : ∀ (b : B) (a : A) (y : S.BlockMatrix), b ⊗ₜ[A] (a • y) =
      (b * algebraMap A B a) ⊗ₜ[A] y :=
      fun b a y ↦ by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
    have h1 : P (s ⊗ₜ[A] x) = (s * s) ⊗ₜ[A] (x * x - (pDiag S 0 x + pDiag S 1 x) • x +
        (pDiag S 0 x * pDiag S 1 x - offPair S x x) • 1) := by
      simp only [P, hone, Algebra.TensorProduct.tmul_mul_tmul, evalDiagB_tmul, pairB_tmul,
        TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.smul_tmul', smul_eq_mul,
        hsm, map_add, map_sub, map_mul]
      congr 1
      · congr 1
        · congr 1; ring
      · congr 1; ring
    rw [h1, hch_ground x, TensorProduct.tmul_zero]
  have hQ_zero : ∀ u v, Q u v = 0 := fun u v ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul s x =>
      induction v using TensorProduct.inductionOn with
      | tmul t y =>
        have h1 : Q (s ⊗ₜ[A] x) (t ⊗ₜ[A] y) = (s * t) • Q ((1 : B) ⊗ₜ[A] x) ((1 : B) ⊗ₜ[A] y) := by
          have hone : (1 : B ⊗[A] S.BlockMatrix) = (1 : B) ⊗ₜ[A] 1 := rfl
          simp only [Q, hone, Algebra.TensorProduct.tmul_mul_tmul, evalDiagB_tmul, pairB_tmul,
            TensorProduct.smul_tmul', smul_add, smul_sub, smul_eq_mul]
          congr 1
          · congr 1
            · congr 1
              · congr 1
                · congr 1; ring
                · congr 1; ring
              · congr 1; ring
            · congr 1; ring
          · congr 1; ring
        have hxy : Q ((1 : B) ⊗ₜ[A] x) ((1 : B) ⊗ₜ[A] y) = 0 := by
          have h := hP_add ((1 : B) ⊗ₜ[A] x) ((1 : B) ⊗ₜ[A] y)
          rw [← TensorProduct.tmul_add, hP_tmul, hP_tmul, hP_tmul, zero_add, zero_add] at h
          exact h.symm
        rw [h1, hxy, smul_zero]
      | add v₁ v₂ h₁ h₂ =>
        have hadd : Q (s ⊗ₜ[A] x) (v₁ + v₂) = Q (s ⊗ₜ[A] x) v₁ + Q (s ⊗ₜ[A] x) v₂ := by
          simp only [Q, _root_.mul_add, _root_.add_mul, map_add, LinearMap.add_apply, smul_add,
            add_smul, sub_smul]; abel
        rw [hadd, h₁, h₂, add_zero]
    | add u₁ u₂ h₁ h₂ =>
      have hadd : Q (u₁ + u₂) v = Q u₁ v + Q u₂ v := by
        simp only [Q, _root_.mul_add, _root_.add_mul, map_add, LinearMap.add_apply, smul_add,
          add_smul, sub_smul]; abel
      rw [hadd, h₁, h₂, add_zero]
  induction z using TensorProduct.inductionOn with
  | tmul s x => exact hP_tmul s x
  | add z₁ z₂ h₁ h₂ => rw [hP_add, h₁, h₂, hQ_zero, add_zero, add_zero]

/-- Ground Cayley–Hamilton identity for `StandardGMA.detLawTwo`. -/
theorem detLawTwo_charpolyEval_eq_zero (S : StandardGMA A ![1, 1]) (x : S.BlockMatrix) :
    Polynomial.aeval x (S.detLawTwo.charpoly x) = 0 := by
  have h := S.detLawTwo_baseChange_charpolyEval_eq_zero A ((1 : A) ⊗ₜ[A] x)
  have hcp : S.detLawTwo.charpoly x = (S.detLawTwo.baseChange A).charpoly ((1 : A) ⊗ₜ[A] x) := by
    rw [PolynomialLaw.DeterminantLaw.charpoly_def, PolynomialLaw.DeterminantLaw.charpoly_def,
      PolynomialLaw.DeterminantLaw.eval_baseChange]
    congr 1; rw [map_sub]
    have h1 : TensorProduct.AlgebraTensorModule.cancelBaseChange A A (Polynomial A) (Polynomial A)
        S.BlockMatrix (Polynomial.X ⊗ₜ[A] ((1 : A) ⊗ₜ[A] (1 : S.BlockMatrix))) =
        Polynomial.X ⊗ₜ[A] (1 : S.BlockMatrix) := by simp
    have h2 : TensorProduct.AlgebraTensorModule.cancelBaseChange A A (Polynomial A) (Polynomial A)
        S.BlockMatrix ((1 : Polynomial A) ⊗ₜ[A] ((1 : A) ⊗ₜ[A] x)) =
          (1 : Polynomial A) ⊗ₜ[A] x := by
      simp
    exact congrArg₂ HSub.hSub h1.symm h2.symm
  let lidAlg : (A ⊗[A] S.BlockMatrix) ≃ₐ[A] S.BlockMatrix :=
    Algebra.TensorProduct.lid A S.BlockMatrix
  have hmap := congrArg lidAlg h
  rw [map_zero, ← Polynomial.aeval_algHom_apply] at hmap
  simpa [hcp, lidAlg] using hmap

end StandardGMA

/-- Concrete non-vacuity witness: the congruence submodule GMA `[[ℤ, ℤ], [2ℤ, ℤ]]` of type
`![1, 1]` over `ℤ` has off-diagonal submodules `ℤ` and `2ℤ`, trace ideal `I_{0,1} = (2)`, and an
element `x = [[2, 1], [2, 3]]` on which both `SubmoduleGMA.detLaw` and `StandardGMA.detLawTwo`
yield ground determinant `4`, trace `5`, and satisfy the Cayley–Hamilton identity. -/
theorem exists_nontrivial_submoduleGMA_int :
    ∃ (S : SubmoduleGMA.{0, 0} ℤ ℤ ![1, 1]) (x : S.toStandardGMA.BlockMatrix),
      S.submod 0 1 = ⊤ ∧
      S.submod 1 0 = Ideal.span {(2 : ℤ)} ∧
      S.toStandardGMA.traceIdeal 0 1 = Ideal.span {(2 : ℤ)} ∧
      S.toMatrixAlgHom x ⟨0, ⟨0, by decide⟩⟩ ⟨0, ⟨0, by decide⟩⟩ = 2 ∧
      S.toMatrixAlgHom x ⟨0, ⟨0, by decide⟩⟩ ⟨1, ⟨0, by decide⟩⟩ = 1 ∧
      S.toMatrixAlgHom x ⟨1, ⟨0, by decide⟩⟩ ⟨0, ⟨0, by decide⟩⟩ = 2 ∧
      S.toMatrixAlgHom x ⟨1, ⟨0, by decide⟩⟩ ⟨1, ⟨0, by decide⟩⟩ = 3 ∧
      S.detLaw.ground x = 4 ∧
      S.toStandardGMA.detLawTwo.ground x = 4 ∧
      S.detLaw.trace x = 5 ∧
      S.toStandardGMA.detLawTwo.trace x = 5 ∧
      Polynomial.aeval x (S.detLaw.charpoly x) = 0 ∧
      Polynomial.aeval x (S.toStandardGMA.detLawTwo.charpoly x) = 0 := by
  let S : SubmoduleGMA.{0, 0} ℤ ℤ ![1, 1] :=
    { submod := fun i j ↦ if i = 1 ∧ j = 0 then Ideal.span {(2 : ℤ)} else ⊤
      diag_eq := fun i ↦ by
        fin_cases i <;>
          · simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_false, false_and,
              ↓reduceIte]
            ext z; exact ⟨fun _ ↦ ⟨z, rfl⟩, fun _ ↦ trivial⟩
      mul_mem := fun i j k x hx y hy ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self, and_false,
            false_and, ↓reduceIte, Submodule.mem_top] at hx hy ⊢
        · exact Ideal.mul_mem_right y _ hx
        · exact Ideal.mul_mem_left _ x hy
      algebraMap_injective := Function.injective_id }
  let x : S.toStandardGMA.BlockMatrix :=
    ⟨fun i j ↦ Matrix.of fun _ _ ↦
      if h : i = 1 ∧ j = 0 then
        ⟨2, by simp only [S, h, and_self, ↓reduceIte]; exact Ideal.subset_span rfl⟩
      else if i = 0 ∧ j = 0 then
        ⟨2, by simp [S, h]⟩
      else if i = 0 ∧ j = 1 then
        ⟨1, by simp [S, h]⟩
      else
        ⟨3, by simp [S, h]⟩⟩
  refine ⟨S, x, by simp [S], by simp [S], ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    S.detLaw_charpolyEval_eq_zero x, S.toStandardGMA.detLawTwo_charpolyEval_eq_zero x⟩
  · rw [S.toStandardGMA.traceIdeal_eq_span 0 1]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro a ⟨u, v, rfl⟩
      have hv : (v : ℤ) ∈ Ideal.span {(2 : ℤ)} := by
        have hv' := v.2; simp only [S, Fin.isValue, and_self, ↓reduceIte] at hv'; exact hv'
      have hmul : S.diagLinearEquiv 0 (S.toStandardGMA.mul u v) = (u : ℤ) * (v : ℤ) := by
        simpa [StandardGMA.mul_def, SubmoduleGMA.toStandardGMA, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply] using S.algebraMap_diagLinearEquiv 0 (S.toStandardGMA.mul u v)
      rw [SetLike.mem_coe, hmul]
      exact Ideal.mul_mem_left _ (u : ℤ) hv
    · rw [Ideal.span_le]
      rintro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      refine Ideal.subset_span ⟨⟨1, by simp [S]⟩, ⟨2, by simp [S]⟩, ?_⟩
      simpa [StandardGMA.mul_def, SubmoduleGMA.toStandardGMA, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply] using
          S.algebraMap_diagLinearEquiv 0
            (S.toStandardGMA.mul (⟨1, by simp [S]⟩ : S.submod 0 1)
              (⟨2, by simp [S]⟩ : S.submod 1 0))
  · have hgr := S.algebraMap_ground_detLaw x
    change S.detLaw.ground x = (S.toMatrixAlgHom x).det at hgr
    rw [hgr]
    let e : (Σ i : Fin 2, Fin (![1, 1] i)) ≃ Fin 2 :=
      { toFun := fun p ↦ p.1
        invFun := fun i ↦ ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩
        left_inv := fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> rfl
        right_inv := fun i ↦ rfl }
    rw [← Matrix.det_reindex_self e (S.toMatrixAlgHom x)]
    have hM : Matrix.reindex e e (S.toMatrixAlgHom x) = !![(2 : ℤ), 1; 2, 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hM, Matrix.det_fin_two]; norm_num
  · rw [S.toStandardGMA.ground_detLawTwo x]
    have hd : ∀ (i : Fin 2) (y : S.submod i i), S.diagLinearEquiv i y = y.1 :=
      fun i y ↦ S.algebraMap_diagLinearEquiv i y
    change S.diagLinearEquiv 0 _ * S.diagLinearEquiv 1 _ - S.diagLinearEquiv 0 _ = 4
    rw [hd 0, hd 1, hd 0, StandardGMA.mul_def]
    simp only [SubmoduleGMA.toStandardGMA, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
    decide
  · rw [S.trace_detLaw, S.toStandardGMA.toGMAStructure_traceLinearMap]
    have hd : ∀ (i : Fin 2) (y : S.submod i i), S.diagLinearEquiv i y = y.1 :=
      fun i y ↦ S.algebraMap_diagLinearEquiv i y
    simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
      sum_fin_one_idx0]
    change S.diagLinearEquiv 0 _ + S.diagLinearEquiv 1 _ = 5
    rw [hd 0, hd 1]; decide
  · rw [S.toStandardGMA.trace_detLawTwo, S.toStandardGMA.toGMAStructure_traceLinearMap]
    have hd : ∀ (i : Fin 2) (y : S.submod i i), S.diagLinearEquiv i y = y.1 :=
      fun i y ↦ S.algebraMap_diagLinearEquiv i y
    simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
      sum_fin_one_idx0]
    change S.diagLinearEquiv 0 _ + S.diagLinearEquiv 1 _ = 5
    rw [hd 0, hd 1]; decide

end

end GeneralizedMatrixAlgebra

