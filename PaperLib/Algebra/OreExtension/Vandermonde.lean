module

public import PaperLib.Algebra.OreExtension.Conjugacy
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum

/-!
# Skew Vandermonde Matrices, Skew Rank, and `P`-Independence over Division Rings

Lam–Leroy skew Vandermonde theory, `(σ, δ)`-algebraicity, minimal skew polynomials, skew rank,
and `P`-independence for `TauCeti.OreExtension σ δ`:

1. **Evaluation sequences (`evalSeq`, `evalSeqSubalgebra`, `evalSeqNonzeroSubalgebra`)**:
   `i ↦ normPower σ δ a i`; when `δ = 0` over a field `K`, `evalSeq σ 0 : K →* (ℕ → K)` is
   multiplicative and spans a `K`-subalgebra on any submonoid `M ≤ K` (including `K \ {0}`).
2. **Skew Vandermonde matrix (`vandermondeMatrix`)**: `(i, j)`-entry `normPower σ δ (a j) i`,
   reducing to `(Matrix.vandermonde a)ᵀ` for `(AlgHom.id k K, 0)`.
3. **`σ`-algebraic sets (`IsSigmaAlgebraic`)**: existence of a nonzero annihilating Ore polynomial;
   every finite set is `(σ, δ)`-algebraic.
4. **Minimal skew polynomials and skew rank (`minimalPoly`, `skewRank`, `skewRankTop`)**:
   unique monic generator of `annihilatorIdeal σ δ S`, its degree `skewRank`, and `ℕ∞`-extension.
5. **`P`-dependence and `P`-independence (`IsPDependent`, `IsPIndependent`)**: insertion rank
   formulas, subset inheritance, `skewRank σ δ S ≤ S.card`, and `IsPIndependent ↔ skewRank = card`.
6. **Lam's Skew Vandermonde Theorem**: finite/infinite left row span equality and dimension over
   `D`, right-dependence continuation, and over a field `K` matrix rank, determinant criterion,
   vanishing continuation, and linear characterizations in `ℕ → K`.
7. **Concrete witnesses**: over `ℚ` (`id, 0`) and `ℂ` (`Complex.conjAe, 0`).
-/

public section

noncomputable section

namespace SkewVandermonde

open TauCeti TauCeti.OreExtension
open scoped Matrix

/-! ### 1. Evaluation sequences and multiplicative closure -/

section EvalSeq
variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The Lam–Leroy evaluation sequence `i ↦ normPower σ δ a i` of `a : R` in `ℕ → R`. -/
def evalSeq (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) : ℕ → R :=
  fun i ↦ normPower σ δ a i

/-- Unapplied defining equality for `evalSeq`. -/
theorem evalSeq_def (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) :
    evalSeq σ δ a = fun i ↦ normPower σ δ a i := by unfold evalSeq; rfl

/-- Pointwise evaluation formula `evalSeq σ δ a i = normPower σ δ a i`. -/
theorem evalSeq_apply (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) (i : ℕ) :
    evalSeq σ δ a i = normPower σ δ a i := by unfold evalSeq; rfl

/-- The zeroth entry `evalSeq σ δ a 0` equals `1`. -/
@[simp, grind =] theorem evalSeq_zero (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) :
    evalSeq σ δ a 0 = 1 := by rw [evalSeq_apply, normPower_zero]

/-- Successor recurrence `evalSeq σ δ a (i + 1) = σ (evalSeq σ δ a i) * a + δ (evalSeq σ δ a i)`.
-/
@[simp, grind =] theorem evalSeq_succ (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) (a : R) (i : ℕ) :
    evalSeq σ δ a (i + 1) = σ (evalSeq σ δ a i) * a + δ (evalSeq σ δ a i) := by
  simp only [evalSeq_apply, normPower_succ]

/-- When `δ = 0`, every entry `evalSeq σ 0 1 i` equals `1`. -/
@[simp, grind =] theorem evalSeq_one (σ : R →ₐ[k] R) (i : ℕ) : evalSeq σ 0 (1 : R) i = 1 := by
  induction i with | zero => simp | succ i ih => simp [ih]

/-- For `(σ, δ) = (AlgHom.id k R, 0)`, `evalSeq` specializes to ordinary powers `a ^ i`. -/
@[simp, grind =] theorem evalSeq_id_zero (a : R) (i : ℕ) :
    evalSeq (AlgHom.id k R) 0 a i = a ^ i := by rw [evalSeq_apply, normPower_id_zero]

end EvalSeq

section EvalSeqComm
variable {k K : Type*} [CommSemiring k] [CommRing K] [Algebra k K]

/-- When `δ = 0` over a commutative ring `K`, `evalSeq σ 0` is multiplicative pointwise. -/
@[grind =] theorem evalSeq_mul (σ : K →ₐ[k] K) (a b : K) (i : ℕ) :
    evalSeq σ 0 (a * b) i = evalSeq σ 0 a i * evalSeq σ 0 b i := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [evalSeq_succ, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, ih, map_mul σ]
    ac_rfl

/-- Function-valued identity `evalSeq σ 0 1 = 1` in `ℕ → K`. -/
theorem evalSeq_one_fun (σ : K →ₐ[k] K) : evalSeq σ 0 (1 : K) = (1 : ℕ → K) :=
  funext (evalSeq_one σ)

/-- Function-valued multiplicativity `evalSeq σ 0 (a * b) = evalSeq σ 0 a * evalSeq σ 0 b`. -/
theorem evalSeq_mul_fun (σ : K →ₐ[k] K) (a b : K) :
    evalSeq σ 0 (a * b) = evalSeq σ 0 a * evalSeq σ 0 b := funext (evalSeq_mul σ a b)

/-- Multiplicative monoid homomorphism `K →* (ℕ → K)` sending `a` to `evalSeq σ 0 a`. -/
def evalSeqMonoidHom (σ : K →ₐ[k] K) : K →* (ℕ → K) where
  toFun := evalSeq σ 0; map_one' := evalSeq_one_fun σ; map_mul' := evalSeq_mul_fun σ

/-- Pointwise application of `evalSeqMonoidHom`. -/
@[simp, grind =] theorem evalSeqMonoidHom_apply (σ : K →ₐ[k] K) (a : K) :
    evalSeqMonoidHom σ a = evalSeq σ 0 a := by unfold evalSeqMonoidHom; rfl

end EvalSeqComm

section NonzeroSubmonoid

/-- The multiplicative submonoid `K \ {0}` of nonzero elements of a field `K`. -/
def nonzeroSubmonoid (K : Type*) [Field K] : Submonoid K where
  carrier := Set.univ \ {(0 : K)}
  one_mem' := ⟨Set.mem_univ 1, one_ne_zero⟩
  mul_mem' ha hb := ⟨Set.mem_univ _, mul_ne_zero ha.2 hb.2⟩

/-- Membership characterization for `nonzeroSubmonoid K`. -/
@[simp, grind =] theorem mem_nonzeroSubmonoid_iff {K : Type*} [Field K] (a : K) :
    a ∈ nonzeroSubmonoid K ↔ a ≠ 0 := by
  unfold nonzeroSubmonoid; change a ∈ Set.univ \ {(0 : K)} ↔ a ≠ 0; simp

end NonzeroSubmonoid

section EvalSeqSubalgebra
variable {k K : Type*} [CommSemiring k] [Field K] [Algebra k K]

/-- The `K`-subalgebra of `ℕ → K` generated by `evalSeq σ 0 '' M` for `M : Submonoid K`. -/
def evalSeqSubalgebra (σ : K →ₐ[k] K) (M : Submonoid K) : Subalgebra K (ℕ → K) :=
  Algebra.adjoin K (evalSeq σ 0 '' (M : Set K))

/-- Defining equality for `evalSeqSubalgebra`. -/
theorem evalSeqSubalgebra_def (σ : K →ₐ[k] K) (M : Submonoid K) :
    evalSeqSubalgebra σ M = Algebra.adjoin K (evalSeq σ 0 '' (M : Set K)) := by
  unfold evalSeqSubalgebra; rfl

/-- For any `M : Submonoid K`, `(evalSeqSubalgebra σ M).toSubmodule` equals the `K`-span of
`evalSeq σ 0 '' M`. -/
theorem evalSeqSubalgebra_toSubmodule (σ : K →ₐ[k] K) (M : Submonoid K) :
    (evalSeqSubalgebra σ M).toSubmodule = Submodule.span K (evalSeq σ 0 '' (M : Set K)) := by
  rw [evalSeqSubalgebra_def]; refine Algebra.adjoin_eq_span_of_subset (R := K) (A := ℕ → K) ?_
  have himg : (M.map (evalSeqMonoidHom σ) : Set (ℕ → K)) = evalSeq σ 0 '' (M : Set K) := by
    ext f; simp [Set.mem_image]
  exact fun f hf ↦ Submodule.subset_span
    (himg ▸ Submonoid.closure_le.mpr (by rw [himg] : evalSeq σ 0 '' (M : Set K) ⊆ _) hf)

/-- `1 : ℕ → K` lies in `Submodule.span K (evalSeq σ 0 '' M)` for any `M : Submonoid K`. -/
theorem one_mem_span_evalSeq_submonoid (σ : K →ₐ[k] K) (M : Submonoid K) :
    (1 : ℕ → K) ∈ Submodule.span K (evalSeq σ 0 '' (M : Set K)) := by
  rw [← evalSeqSubalgebra_toSubmodule]; exact (evalSeqSubalgebra σ M).one_mem

/-- `Submodule.span K (evalSeq σ 0 '' M)` is closed under pointwise multiplication in `ℕ → K`. -/
theorem mul_mem_span_evalSeq_submonoid (σ : K →ₐ[k] K) (M : Submonoid K) {u v : ℕ → K}
    (hu : u ∈ Submodule.span K (evalSeq σ 0 '' (M : Set K)))
    (hv : v ∈ Submodule.span K (evalSeq σ 0 '' (M : Set K))) :
    u * v ∈ Submodule.span K (evalSeq σ 0 '' (M : Set K)) := by
  rw [← evalSeqSubalgebra_toSubmodule] at hu hv ⊢; exact (evalSeqSubalgebra σ M).mul_mem hu hv

/-- The `K`-subalgebra of `ℕ → K` spanned by `evalSeq σ 0 '' (K \ {0})`. -/
def evalSeqNonzeroSubalgebra (σ : K →ₐ[k] K) : Subalgebra K (ℕ → K) :=
  evalSeqSubalgebra σ (nonzeroSubmonoid K)

/-- Defining equality for `evalSeqNonzeroSubalgebra`. -/
theorem evalSeqNonzeroSubalgebra_def (σ : K →ₐ[k] K) :
    evalSeqNonzeroSubalgebra σ = evalSeqSubalgebra σ (nonzeroSubmonoid K) := by
  unfold evalSeqNonzeroSubalgebra; rfl

/-- Underlying `K`-submodule of `evalSeqNonzeroSubalgebra σ`. -/
theorem evalSeqNonzeroSubalgebra_toSubmodule (σ : K →ₐ[k] K) :
    (evalSeqNonzeroSubalgebra σ).toSubmodule =
      Submodule.span K (evalSeq σ 0 '' (Set.univ \ {(0 : K)})) := by
  rw [evalSeqNonzeroSubalgebra_def, evalSeqSubalgebra_toSubmodule,
    show (nonzeroSubmonoid K : Set K) = Set.univ \ {(0 : K)} by ext a; simp]

/-- Equivalent description of `(evalSeqNonzeroSubalgebra σ).toSubmodule` using `({(0 : K)}ᶜ)`. -/
theorem evalSeqNonzeroSubalgebra_toSubmodule_compl (σ : K →ₐ[k] K) :
    (evalSeqNonzeroSubalgebra σ).toSubmodule = Submodule.span K (evalSeq σ 0 '' ({(0 : K)}ᶜ)) := by
  rw [evalSeqNonzeroSubalgebra_toSubmodule, Set.compl_eq_univ_sdiff]

/-- `1` lies in `Submodule.span K (evalSeq σ 0 '' (Set.univ \ {(0 : K)}))`. -/
theorem one_mem_span_evalSeq_nonzero (σ : K →ₐ[k] K) :
    (1 : ℕ → K) ∈ Submodule.span K (evalSeq σ 0 '' (Set.univ \ {(0 : K)})) := by
  rw [← evalSeqNonzeroSubalgebra_toSubmodule]; exact (evalSeqNonzeroSubalgebra σ).one_mem

/-- `Submodule.span K (evalSeq σ 0 '' (Set.univ \ {(0 : K)}))` is closed under multiplication. -/
theorem mul_mem_span_evalSeq_nonzero (σ : K →ₐ[k] K) {u v : ℕ → K}
    (hu : u ∈ Submodule.span K (evalSeq σ 0 '' (Set.univ \ {(0 : K)})))
    (hv : v ∈ Submodule.span K (evalSeq σ 0 '' (Set.univ \ {(0 : K)}))) :
    u * v ∈ Submodule.span K (evalSeq σ 0 '' (Set.univ \ {(0 : K)})) := by
  rw [← evalSeqNonzeroSubalgebra_toSubmodule] at hu hv ⊢
  exact (evalSeqNonzeroSubalgebra σ).mul_mem hu hv

end EvalSeqSubalgebra

/-! ### 2. Skew Vandermonde matrices -/

section VandermondeMatrix
variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]

/-- The `n × n` skew Vandermonde matrix `V_n(a)` with `(i, j)`-entry `normPower σ δ (a j) i`. -/
def vandermondeMatrix (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) {n : ℕ} (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n ↦ normPower σ δ (a j) (i : ℕ)

/-- Unapplied defining equality for `vandermondeMatrix`. -/
theorem vandermondeMatrix_def (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) {n : ℕ} (a : Fin n → R) :
    vandermondeMatrix σ δ a = Matrix.of fun i j : Fin n ↦ normPower σ δ (a j) (i : ℕ) := by
  unfold vandermondeMatrix; rfl

/-- Entry formula `(vandermondeMatrix σ δ a) i j = normPower σ δ (a j) i`. -/
@[simp, grind =] theorem vandermondeMatrix_apply (σ : R →ₐ[k] R) (δ : SigmaDerivation σ)
    {n : ℕ} (a : Fin n → R) (i j : Fin n) :
    vandermondeMatrix σ δ a i j = normPower σ δ (a j) (i : ℕ) := by
  rw [vandermondeMatrix_def, Matrix.of_apply]

/-- Row `i` of `vandermondeMatrix σ δ a` evaluates `normPower σ δ (a j) i` across `j`. -/
theorem vandermondeMatrix_row (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) {n : ℕ} (a : Fin n → R)
    (i : Fin n) : (vandermondeMatrix σ δ a).row i = fun j : Fin n ↦ normPower σ δ (a j) (i : ℕ) :=
  funext fun j ↦ vandermondeMatrix_apply σ δ a i j

/-- Column `j` of `vandermondeMatrix σ δ a` equals the first `n` entries of `evalSeq σ δ (a j)`. -/
theorem vandermondeMatrix_col (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) {n : ℕ} (a : Fin n → R)
    (j : Fin n) : (vandermondeMatrix σ δ a).col j = fun i : Fin n ↦ evalSeq σ δ (a j) (i : ℕ) :=
  funext fun i ↦ (vandermondeMatrix_apply σ δ a i j).trans (evalSeq_apply σ δ (a j) (i : ℕ)).symm

end VandermondeMatrix

section VandermondeMatrixComm
variable {k K : Type*} [CommSemiring k] [CommRing K] [Algebra k K]

/-- For `(σ, δ) = (AlgHom.id k K, 0)`, `vandermondeMatrix` is `(Matrix.vandermonde a)ᵀ`. -/
theorem vandermondeMatrix_id_zero {n : ℕ} (a : Fin n → K) :
    vandermondeMatrix (AlgHom.id k K) 0 a = (Matrix.vandermonde a)ᵀ := by ext i j; simp

/-- For `(σ, δ) = (AlgHom.id k K, 0)`, `det (vandermondeMatrix _ 0 a)` equals
`det (Matrix.vandermonde a)`. -/
theorem det_vandermondeMatrix_id_zero {n : ℕ} (a : Fin n → K) :
    (vandermondeMatrix (AlgHom.id k K) 0 a).det = (Matrix.vandermonde a).det := by
  rw [vandermondeMatrix_id_zero, Matrix.det_transpose]

end VandermondeMatrixComm

/-! ### 3. `(σ, δ)`-algebraic sets and finite algebraicity -/

section SigmaAlgebraic
variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]

/-- A subset `S : Set D` is `(σ, δ)`-algebraic if some nonzero Ore polynomial vanishes on `S`. -/
def IsSigmaAlgebraic (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) : Prop :=
  ∃ P : OreExtension σ δ, P ≠ 0 ∧ ∀ a ∈ S, skewEval a P = 0

/-- Defining equivalence for `IsSigmaAlgebraic`. -/
theorem isSigmaAlgebraic_def (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) :
    IsSigmaAlgebraic σ δ S ↔ ∃ P : OreExtension σ δ, P ≠ 0 ∧ ∀ a ∈ S, skewEval a P = 0 := by
  unfold IsSigmaAlgebraic; rfl

/-- Logical unfolding characterization of `IsSigmaAlgebraic`. -/
theorem isSigmaAlgebraic_iff (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) :
    IsSigmaAlgebraic σ δ S ↔ ∃ P : OreExtension σ δ, P ≠ 0 ∧ ∀ a ∈ S, skewEval a P = 0 :=
  isSigmaAlgebraic_def σ δ S

/-- The left annihilator ideal `I(S) = {P | ∀ a ∈ S, skewEval a P = 0}` in `OreExtension σ δ`. -/
def annihilatorIdeal (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) :
    Ideal (OreExtension σ δ) where
  carrier := {P : OreExtension σ δ | ∀ a ∈ S, skewEval a P = 0}
  zero_mem' a _ := map_zero (skewEval a)
  add_mem' {P Q} hP hQ a ha := by rw [map_add, hP a ha, hQ a ha, add_zero]
  smul_mem' Q {P} hP a ha :=
    (skewEval_eq_zero_iff_mem_span a (Q * P)).mpr ((Ideal.span ({X - C a} : Set _)).mul_mem_left Q
      ((skewEval_eq_zero_iff_mem_span a P).mp (hP a ha)))

/-- Membership characterization for `annihilatorIdeal`. -/
@[simp, grind =] theorem mem_annihilatorIdeal_iff {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}
    {S : Set D} {P : OreExtension σ δ} :
    P ∈ annihilatorIdeal σ δ S ↔ ∀ a ∈ S, skewEval a P = 0 := by unfold annihilatorIdeal; rfl

/-- `S` is `(σ, δ)`-algebraic if and only if `annihilatorIdeal σ δ S ≠ ⊥`. -/
theorem isSigmaAlgebraic_iff_annihilatorIdeal_ne_bot (σ : D →ₐ[k] D) (δ : SigmaDerivation σ)
    (S : Set D) : IsSigmaAlgebraic σ δ S ↔ annihilatorIdeal σ δ S ≠ ⊥ := by
  rw [isSigmaAlgebraic_def, Submodule.ne_bot_iff]
  exact ⟨fun ⟨P, hP0, hP⟩ ↦ ⟨P, hP, hP0⟩, fun ⟨P, hP, hP0⟩ ↦ ⟨P, hP0, hP⟩⟩

section FixedTwist
variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

private theorem coeff_finSum_monomial {m : ℕ} (c : Fin m → D) (j : ℕ) :
    coeff (∑ i : Fin m, monomial (σ := σ) (δ := δ) (i : ℕ) (c i)) j =
      if hj : j < m then c ⟨j, hj⟩ else 0 := by
  rw [finsetSum_coeff]; split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hij ↦ by
        rw [coeff_monomial]; simp [show (i : ℕ) ≠ j from fun h ↦ hij (Fin.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm), coeff_monomial]; simp
  · exact Finset.sum_eq_zero fun i _ ↦ by rw [coeff_monomial]; simp [show (i : ℕ) ≠ j by omega]

private theorem finSum_monomial_injective (m : ℕ) :
    Function.Injective (fun c : Fin m → D ↦
      ∑ i : Fin m, monomial (σ := σ) (δ := δ) (i : ℕ) (c i)) := by
  intro c₁ c₂ h; ext i; have := congrArg (fun p ↦ coeff p (i : ℕ)) h
  rw [coeff_finSum_monomial, coeff_finSum_monomial] at this; simpa [i.isLt] using this

private theorem natDegree_finSum_monomial_le {m : ℕ} (c : Fin (m + 1) → D) :
    (∑ i : Fin (m + 1), monomial (σ := σ) (δ := δ) (i : ℕ) (c i)).natDegree ≤ m := by
  refine natDegree_le_iff.mpr fun j hj ↦ ?_
  rw [coeff_finSum_monomial]; simp [show ¬ j < m + 1 by omega]

private theorem eq_finSum_monomial_of_lt {p : OreExtension σ δ} {n : ℕ}
    (hp : p = 0 ∨ p.natDegree < n) :
    p = ∑ i : Fin n, monomial (σ := σ) (δ := δ) (i : ℕ) (coeff p (i : ℕ)) := by
  ext m; rw [finsetSum_coeff]; by_cases hm : m < n
  · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun k _ hkm ↦ by
        rw [coeff_monomial]; simp [show (k : ℕ) ≠ m from fun h ↦ hkm (Fin.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h), coeff_monomial]; simp
  · rw [Finset.sum_eq_zero fun k _ ↦ by rw [coeff_monomial]; simp [show (k : ℕ) ≠ m by omega]]
    rcases hp with rfl | hlt
    · simp
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hm))

/-- Every finite subset `S : Finset D` is annihilated by a nonzero Ore polynomial of degree at most
`S.card`. -/
theorem exists_ne_zero_natDegree_le_card_of_finset (S : Finset D) :
    ∃ P : OreExtension σ δ, P ≠ 0 ∧ P.natDegree ≤ S.card ∧ ∀ a ∈ S, skewEval a P = 0 := by
  classical
  let φ : (Fin (S.card + 1) → D) →ₗ[D] (S → D) :=
    { toFun := fun c x ↦ skewEval x.1 (∑ i : Fin (S.card + 1), monomial (i : ℕ) (c i))
      map_add' := fun c₁ c₂ ↦ funext fun x ↦ by
        simp only [Pi.add_apply]; simp_rw [map_add]; rw [Finset.sum_add_distrib, map_add]
      map_smul' := fun d c ↦ funext fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsmul : (∑ i : Fin (S.card + 1), monomial (σ := σ) (δ := δ) (i : ℕ) (d * c i)) =
            d • (∑ i : Fin (S.card + 1), monomial (σ := σ) (δ := δ) (i : ℕ) (c i)) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_C_mul, C_mul_monomial]
        rw [hsmul, map_smul, smul_eq_mul] }
  have hker : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have heq := (LinearEquiv.ofInjective φ (LinearMap.ker_eq_bot.mp hbot)).finrank_eq
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_fin_fun] at heq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle; omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let P : OreExtension σ δ := ∑ i : Fin (S.card + 1), monomial (i : ℕ) (c i)
  refine ⟨P, fun h0 ↦ hc_ne (finSum_monomial_injective (S.card + 1) (by simpa [P] using h0)),
    natDegree_finSum_monomial_le c, fun a ha ↦ congrFun (LinearMap.mem_ker.mp hc_ker) ⟨a, ha⟩⟩

/-- Every `Finset D` is `(σ, δ)`-algebraic. -/
theorem isSigmaAlgebraic_finset (S : Finset D) : IsSigmaAlgebraic σ δ (S : Set D) :=
  let ⟨P, hP, _, hvan⟩ := exists_ne_zero_natDegree_le_card_of_finset (σ := σ) (δ := δ) S
  ⟨P, hP, fun a ha ↦ hvan a ha⟩

/-- Every finite subset `S : Set D` is `(σ, δ)`-algebraic. -/
theorem isSigmaAlgebraic_finite {S : Set D} (hS : S.Finite) : IsSigmaAlgebraic σ δ S := by
  simpa [Set.Finite.coe_toFinset] using isSigmaAlgebraic_finset (σ := σ) (δ := δ) hS.toFinset

/-- The empty set is `(σ, δ)`-algebraic. -/
theorem isSigmaAlgebraic_empty : IsSigmaAlgebraic σ δ (∅ : Set D) :=
  ⟨1, one_ne_zero, fun _ h ↦ False.elim h⟩

/-- Every singleton `{a}` is `(σ, δ)`-algebraic. -/
theorem isSigmaAlgebraic_singleton (a : D) : IsSigmaAlgebraic σ δ ({a} : Set D) :=
  ⟨X - C a, (monic_X_sub_C a).ne_zero, fun x hx ↦ by
    rcases Set.mem_singleton_iff.mp hx with rfl; simp⟩

/-- Subsets of `(σ, δ)`-algebraic sets are `(σ, δ)`-algebraic. -/
theorem IsSigmaAlgebraic.mono {S T : Set D} (hST : S ⊆ T) (hT : IsSigmaAlgebraic σ δ T) :
    IsSigmaAlgebraic σ δ S := let ⟨P, hP, hvan⟩ := hT; ⟨P, hP, fun a ha ↦ hvan a (hST ha)⟩

/-- Inserting a single element preserves `(σ, δ)`-algebraicity. -/
@[simp, grind =] theorem isSigmaAlgebraic_insert {S : Set D} {a : D} :
    IsSigmaAlgebraic σ δ (insert a S) ↔ IsSigmaAlgebraic σ δ S := by
  refine ⟨fun h ↦ h.mono (Set.subset_insert a S), fun ⟨P, hP, hvan⟩ ↦ ?_⟩
  by_cases ha : skewEval a P = 0
  · exact ⟨P, hP, fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ ha) (hvan x)⟩
  · let Q : OreExtension σ δ := (X - C (skewConj σ δ (Units.mk0 (skewEval a P) ha) a)) * P
    refine ⟨Q, mul_ne_zero (monic_X_sub_C _).ne_zero hP, fun x hx ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxS
    · exact (skewEval_eq_zero_iff_mem_span x Q).mpr (X_sub_C_skewConj_mul_mem_span ha)
    · exact (skewEval_eq_zero_iff_mem_span x Q).mpr
        ((Ideal.span ({X - C x} : Set _)).mul_mem_left _
          ((skewEval_eq_zero_iff_mem_span x P).mp (hvan x hxS)))

/-- `IsSigmaAlgebraic` on `skewConjClass σ δ a` coincides with `IsAlgebraicConjClass`. -/
theorem isSigmaAlgebraic_skewConjClass_iff (a : D) :
    IsSigmaAlgebraic σ δ (skewConjClass σ δ a) ↔ IsAlgebraicConjClass σ δ a := by
  rw [isSigmaAlgebraic_def, isAlgebraicConjClass_def]

end FixedTwist
end SigmaAlgebraic

/-! ### 4. Minimal skew polynomials and skew rank -/

section MinimalPoly
variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]

/-- Minimal monic Ore polynomial annihilating `S` when `IsSigmaAlgebraic σ δ S`, else `0`. -/
def minimalPoly (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) : OreExtension σ δ :=
  @dite (OreExtension σ δ) (IsSigmaAlgebraic σ δ S) (Classical.propDecidable _)
    (fun h ↦ (exists_monic_span_singleton_of_ne_bot
      ((isSigmaAlgebraic_iff_annihilatorIdeal_ne_bot σ δ S).mp h)).choose)
    (fun _ ↦ 0)

section FixedTwist
variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

private theorem minimalPoly_spec {S : Set D} (hS : IsSigmaAlgebraic σ δ S) :
    (minimalPoly σ δ S).Monic ∧
      Ideal.span ({minimalPoly σ δ S} : Set (OreExtension σ δ)) = annihilatorIdeal σ δ S := by
  classical
  unfold minimalPoly
  rw [dite_eq_left_of_eq_true (eq_true hS)]
  have hspec := (exists_monic_span_singleton_of_ne_bot
    ((isSigmaAlgebraic_iff_annihilatorIdeal_ne_bot σ δ S).mp hS)).choose_spec
  exact ⟨hspec.1, hspec.2.symm⟩

/-- Outside `(σ, δ)`-algebraic sets, `minimalPoly σ δ S = 0`. -/
theorem minimalPoly_of_not_isSigmaAlgebraic {S : Set D} (hS : ¬ IsSigmaAlgebraic σ δ S) :
    minimalPoly σ δ S = 0 := by
  classical
  unfold minimalPoly
  exact dite_eq_right_of_eq_false (eq_false hS)

/-- On a `(σ, δ)`-algebraic set `S`, `minimalPoly σ δ S` is monic. -/
theorem minimalPoly_monic {S : Set D} (hS : IsSigmaAlgebraic σ δ S) :
    (minimalPoly σ δ S).Monic := (minimalPoly_spec hS).1

/-- On a `(σ, δ)`-algebraic set `S`, `minimalPoly σ δ S` is nonzero. -/
theorem minimalPoly_ne_zero {S : Set D} (hS : IsSigmaAlgebraic σ δ S) :
    minimalPoly σ δ S ≠ 0 := (minimalPoly_monic hS).ne_zero

/-- On a `(σ, δ)`-algebraic set `S`, `Ideal.span {minimalPoly σ δ S} = annihilatorIdeal σ δ S`. -/
theorem span_minimalPoly_eq_annihilatorIdeal {S : Set D} (hS : IsSigmaAlgebraic σ δ S) :
    Ideal.span ({minimalPoly σ δ S} : Set (OreExtension σ δ)) = annihilatorIdeal σ δ S :=
  (minimalPoly_spec hS).2

/-- `minimalPoly σ δ S` vanishes at every `a ∈ S` whenever `IsSigmaAlgebraic σ δ S`. -/
theorem skewEval_minimalPoly {S : Set D} (hS : IsSigmaAlgebraic σ δ S) {a : D} (ha : a ∈ S) :
    skewEval a (minimalPoly σ δ S) = 0 := by
  have hmem : minimalPoly σ δ S ∈ annihilatorIdeal σ δ S := by
    rw [← span_minimalPoly_eq_annihilatorIdeal hS]; exact Ideal.mem_span_singleton_self _
  exact (mem_annihilatorIdeal_iff.mp hmem) a ha

/-- `P` vanishes on a `(σ, δ)`-algebraic set `S` iff `P ∈ Ideal.span {minimalPoly σ δ S}`. -/
theorem mem_span_minimalPoly_iff_forall_skewEval_eq_zero {S : Set D}
    (hS : IsSigmaAlgebraic σ δ S) (P : OreExtension σ δ) :
    P ∈ Ideal.span ({minimalPoly σ δ S} : Set (OreExtension σ δ)) ↔
      ∀ a ∈ S, skewEval a P = 0 := by
  rw [span_minimalPoly_eq_annihilatorIdeal hS, mem_annihilatorIdeal_iff]

/-- Right divisibility characterization of `minimalPoly σ δ S` on a `(σ, δ)`-algebraic set `S`. -/
theorem rightDvd_minimalPoly_iff_forall_skewEval_eq_zero {S : Set D}
    (hS : IsSigmaAlgebraic σ δ S) (P : OreExtension σ δ) :
    OreExtension.RightDvd (minimalPoly σ δ S) P ↔ ∀ a ∈ S, skewEval a P = 0 := by
  rw [rightDvd_iff_mem_span, mem_span_minimalPoly_iff_forall_skewEval_eq_zero hS]

/-- Uniqueness of the monic generator of `annihilatorIdeal σ δ S`. -/
theorem minimalPoly_unique {S : Set D} (hS : IsSigmaAlgebraic σ δ S) {q : OreExtension σ δ}
    (hq : q.Monic) (hgen : ∀ P : OreExtension σ δ,
      P ∈ Ideal.span ({q} : Set (OreExtension σ δ)) ↔ ∀ a ∈ S, skewEval a P = 0) :
    q = minimalPoly σ δ S := by
  refine eq_of_monic_span_singleton_eq hq (minimalPoly_monic hS) ?_
  ext P; rw [hgen P, ← mem_span_minimalPoly_iff_forall_skewEval_eq_zero hS P]

/-- Uniqueness of `minimalPoly σ δ S` as a monic annihilator of minimal degree. -/
theorem minimalPoly_eq_of_monic_of_natDegree_le {S : Set D} (hS : IsSigmaAlgebraic σ δ S)
    {q : OreExtension σ δ} (hq : q.Monic) (hvan : ∀ a ∈ S, skewEval a q = 0)
    (hdeg : q.natDegree ≤ (minimalPoly σ δ S).natDegree) : q = minimalPoly σ δ S := by
  obtain ⟨s, hs⟩ := (rightDvd_minimalPoly_iff_forall_skewEval_eq_zero hS q).mpr hvan
  have hs_ne : s ≠ 0 := left_ne_zero_of_mul (hs ▸ hq.ne_zero)
  have hs_deg : s.natDegree = 0 := by
    have hmul := (minimalPoly_monic hS).natDegree_mul hs_ne; rw [← hs] at hmul; omega
  have hsC : s = C (coeff s 0) := eq_C_coeff_zero_of_natDegree_eq_zero hs_deg
  have hlc : coeff s 0 = 1 := by
    have h := (minimalPoly_monic hS).leadingCoeff_mul s
    rw [← hs, monic_iff.mp hq, hsC, leadingCoeff_C] at h; exact h.symm
  rw [hs, hsC, hlc, C_one, one_mul]

/-- The minimal polynomial of `∅` is `1`. -/
@[simp] theorem minimalPoly_empty : minimalPoly (σ := σ) (δ := δ) (∅ : Set D) = 1 :=
  (minimalPoly_unique isSigmaAlgebraic_empty monic_one fun _ ↦ by
    simp [Ideal.span_singleton_one]).symm

/-- The minimal polynomial of a singleton `{a}` is `X - C a`. -/
@[simp] theorem minimalPoly_singleton (a : D) :
    minimalPoly (σ := σ) (δ := δ) ({a} : Set D) = X - C a :=
  (minimalPoly_unique (isSigmaAlgebraic_singleton a) (monic_X_sub_C a) fun _ ↦ by
    simp [skewEval_eq_zero_iff_mem_span]).symm

end FixedTwist

/-- Skew rank `rk(S)`: `(minimalPoly σ δ S).natDegree` when `IsSigmaAlgebraic σ δ S`, else `0`. -/
def skewRank (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) : ℕ :=
  @ite ℕ (IsSigmaAlgebraic σ δ S) (Classical.propDecidable _) (minimalPoly σ δ S).natDegree 0

/-- Defining equality for `skewRank`. -/
theorem skewRank_def (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) :
    skewRank σ δ S = @ite ℕ (IsSigmaAlgebraic σ δ S) (Classical.propDecidable _)
      (minimalPoly σ δ S).natDegree 0 := by unfold skewRank; rfl

/-- Extended-natural skew rank `skewRankTop : Set D → ℕ∞`, returning `⊤` on non-algebraic sets.
-/
def skewRankTop (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) : ℕ∞ :=
  @ite ℕ∞ (IsSigmaAlgebraic σ δ S) (Classical.propDecidable _)
    ((minimalPoly σ δ S).natDegree : ℕ∞) ⊤

/-- Defining equality for `skewRankTop`. -/
theorem skewRankTop_def (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) :
    skewRankTop σ δ S = @ite ℕ∞ (IsSigmaAlgebraic σ δ S) (Classical.propDecidable _)
      ((minimalPoly σ δ S).natDegree : ℕ∞) ⊤ := by unfold skewRankTop; rfl

section SkewRankLemmas
variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- On a `(σ, δ)`-algebraic set `S`, `skewRank σ δ S = (minimalPoly σ δ S).natDegree`. -/
theorem skewRank_of_isSigmaAlgebraic {S : Set D} (hS : IsSigmaAlgebraic σ δ S) :
    skewRank σ δ S = (minimalPoly σ δ S).natDegree := by
  rw [skewRank_def]; exact ite_eq_left_of_eq_true _ _ (eq_true hS)

/-- On a non-algebraic set `S`, `skewRank σ δ S = 0`. -/
theorem skewRank_of_not_isSigmaAlgebraic {S : Set D} (hS : ¬ IsSigmaAlgebraic σ δ S) :
    skewRank σ δ S = 0 := by
  rw [skewRank_def]; exact ite_eq_right_of_eq_false _ _ (eq_false hS)

/-- On a `(σ, δ)`-algebraic set `S`, `skewRankTop σ δ S = (skewRank σ δ S : ℕ∞)`. -/
theorem skewRankTop_of_isSigmaAlgebraic {S : Set D} (hS : IsSigmaAlgebraic σ δ S) :
    skewRankTop σ δ S = (skewRank σ δ S : ℕ∞) := by
  rw [skewRankTop_def, skewRank_of_isSigmaAlgebraic hS]
  exact ite_eq_left_of_eq_true _ _ (eq_true hS)

/-- On a non-algebraic set `S`, `skewRankTop σ δ S = ⊤`. -/
theorem skewRankTop_of_not_isSigmaAlgebraic {S : Set D} (hS : ¬ IsSigmaAlgebraic σ δ S) :
    skewRankTop σ δ S = ⊤ := by
  rw [skewRankTop_def]; exact ite_eq_right_of_eq_false _ _ (eq_false hS)

/-- `skewRankTop σ δ S ≠ ⊤` if and only if `S` is `(σ, δ)`-algebraic. -/
@[grind =] theorem skewRankTop_ne_top_iff {S : Set D} :
    skewRankTop σ δ S ≠ ⊤ ↔ IsSigmaAlgebraic σ δ S := by
  by_cases hS : IsSigmaAlgebraic σ δ S
  · simp [skewRankTop_of_isSigmaAlgebraic hS, hS]
  · simp [skewRankTop_of_not_isSigmaAlgebraic hS, hS]

/-- `skewRankTop σ δ S = ⊤` if and only if `S` is not `(σ, δ)`-algebraic. -/
@[simp, grind =] theorem skewRankTop_eq_top_iff {S : Set D} :
    skewRankTop σ δ S = ⊤ ↔ ¬ IsSigmaAlgebraic σ δ S := by
  simpa only [ne_eq, not_not] using (skewRankTop_ne_top_iff (σ := σ) (δ := δ) (S := S)).not

/-- Monotonicity of `skewRank` on `(σ, δ)`-algebraic sets. -/
theorem skewRank_mono {S T : Set D} (hST : S ⊆ T) (hT : IsSigmaAlgebraic σ δ T) :
    skewRank σ δ S ≤ skewRank σ δ T := by
  have hS : IsSigmaAlgebraic σ δ S := hT.mono hST
  rw [skewRank_of_isSigmaAlgebraic hS, skewRank_of_isSigmaAlgebraic hT]
  exact ((rightDvd_minimalPoly_iff_forall_skewEval_eq_zero hS _).mpr
    fun a ha ↦ skewEval_minimalPoly hT (hST ha)).natDegree_le (minimalPoly_ne_zero hT)

/-- Monotonicity of `skewRankTop` for arbitrary subsets `S ⊆ T`. -/
theorem skewRankTop_mono {S T : Set D} (hST : S ⊆ T) :
    skewRankTop σ δ S ≤ skewRankTop σ δ T := by
  by_cases hT : IsSigmaAlgebraic σ δ T
  · rw [skewRankTop_of_isSigmaAlgebraic (hT.mono hST), skewRankTop_of_isSigmaAlgebraic hT]
    exact Nat.cast_le.mpr (skewRank_mono hST hT)
  · rw [skewRankTop_of_not_isSigmaAlgebraic hT]; exact le_top

/-- `skewRank σ δ ∅ = 0`. -/
@[simp] theorem skewRank_empty : skewRank (σ := σ) (δ := δ) (∅ : Set D) = 0 := by
  rw [skewRank_of_isSigmaAlgebraic isSigmaAlgebraic_empty, minimalPoly_empty, natDegree_one]

/-- `skewRank σ δ {a} = 1`. -/
@[simp] theorem skewRank_singleton (a : D) : skewRank (σ := σ) (δ := δ) ({a} : Set D) = 1 := by
  rw [skewRank_of_isSigmaAlgebraic (isSigmaAlgebraic_singleton a), minimalPoly_singleton,
    natDegree_X_sub_C]

end SkewRankLemmas
end MinimalPoly

/-! ### 5. `P`-dependence, `P`-independence, and finite rank properties -/

section PIndependence
variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]

/-- `a : D` is *`P`-dependent* on `S : Set D` if `S` is `(σ, δ)`-algebraic and
`skewEval a (minimalPoly σ δ S) = 0`. -/
def IsPDependent (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) (a : D) : Prop :=
  IsSigmaAlgebraic σ δ S ∧ skewEval a (minimalPoly σ δ S) = 0

/-- Defining equivalence for `IsPDependent`. -/
theorem isPDependent_def (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) (a : D) :
    IsPDependent σ δ S a ↔ IsSigmaAlgebraic σ δ S ∧ skewEval a (minimalPoly σ δ S) = 0 := by
  unfold IsPDependent; rfl

/-- Logical characterization of `IsPDependent`. -/
theorem isPDependent_iff (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) (a : D) :
    IsPDependent σ δ S a ↔ IsSigmaAlgebraic σ δ S ∧ skewEval a (minimalPoly σ δ S) = 0 :=
  isPDependent_def σ δ S a

/-- A set `S : Set D` is *`P`-independent* if no `a ∈ S` is `P`-dependent on `S \ {a}`. -/
def IsPIndependent (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) : Prop :=
  ∀ a ∈ S, ¬ IsPDependent σ δ (S \ {a}) a

/-- Defining equivalence for `IsPIndependent`. -/
theorem isPIndependent_def (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) :
    IsPIndependent σ δ S ↔ ∀ a ∈ S, ¬ IsPDependent σ δ (S \ {a}) a := by
  unfold IsPIndependent; rfl

/-- Logical characterization of `IsPIndependent`. -/
theorem isPIndependent_iff (σ : D →ₐ[k] D) (δ : SigmaDerivation σ) (S : Set D) :
    IsPIndependent σ δ S ↔ ∀ a ∈ S, ¬ IsPDependent σ δ (S \ {a}) a :=
  isPIndependent_def σ δ S

section FixedTwist
variable {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

/-- On a `(σ, δ)`-algebraic set `S`, `a` is `P`-dependent on `S` iff every Ore polynomial vanishing
on `S` also vanishes at `a`. -/
theorem isPDependent_iff_forall_skewEval_eq_zero {S : Set D} (hS : IsSigmaAlgebraic σ δ S)
    (a : D) : IsPDependent σ δ S a ↔
      ∀ P : OreExtension σ δ, (∀ s ∈ S, skewEval s P = 0) → skewEval a P = 0 := by
  rw [isPDependent_def]
  refine ⟨fun ⟨_, ha⟩ P hP ↦ ?_, fun h ↦ ⟨hS, h _ fun _ hs ↦ skewEval_minimalPoly hS hs⟩⟩
  obtain ⟨Q, rfl⟩ := (rightDvd_minimalPoly_iff_forall_skewEval_eq_zero hS P).mpr hP
  exact (skewEval_eq_zero_iff_mem_span a _).mpr
    ((Ideal.span ({X - C a} : Set _)).mul_mem_left Q ((skewEval_eq_zero_iff_mem_span a _).mp ha))

/-- Every element of a `(σ, δ)`-algebraic set `S` is `P`-dependent on `S`. -/
theorem isPDependent_self {S : Set D} (hS : IsSigmaAlgebraic σ δ S) {a : D} (ha : a ∈ S) :
    IsPDependent σ δ S a := (isPDependent_def σ δ S a).mpr ⟨hS, skewEval_minimalPoly hS ha⟩

/-- The empty set is `P`-independent. -/
theorem isPIndependent_empty : IsPIndependent (σ := σ) (δ := δ) (∅ : Set D) :=
  (isPIndependent_def σ δ ∅).mpr fun _ h ↦ False.elim h

/-- Every singleton `{a}` is `P`-independent. -/
theorem isPIndependent_singleton (a : D) : IsPIndependent (σ := σ) (δ := δ) ({a} : Set D) := by
  rw [isPIndependent_def]; intro x hx hdep; rcases Set.mem_singleton_iff.mp hx with rfl
  have h1 : (({x} : Set D) \ {x}) = ∅ := by simp
  rw [h1, isPDependent_def, minimalPoly_empty, skewEval_one] at hdep; exact one_ne_zero hdep.2

/-- Inserting a `P`-dependent element preserves `minimalPoly`. -/
theorem minimalPoly_insert_of_isPDependent {S : Set D} {a : D} (hdep : IsPDependent σ δ S a) :
    minimalPoly σ δ (insert a S) = minimalPoly σ δ S := by
  have hS : IsSigmaAlgebraic σ δ S := ((isPDependent_def σ δ S a).mp hdep).1
  refine (minimalPoly_unique (isSigmaAlgebraic_insert.mpr hS)
    (minimalPoly_monic hS) fun P ↦ ?_).symm
  rw [mem_span_minimalPoly_iff_forall_skewEval_eq_zero hS]
  refine ⟨fun hP x hx ↦ ?_, fun hP x hx ↦ hP x (Set.mem_insert_of_mem a hx)⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxS
  · exact (isPDependent_iff_forall_skewEval_eq_zero hS x).mp hdep P hP
  · exact hP x hxS

/-- Inserting a `P`-dependent element preserves `skewRank`. -/
theorem skewRank_insert_of_isPDependent {S : Set D} {a : D} (hdep : IsPDependent σ δ S a) :
    skewRank σ δ (insert a S) = skewRank σ δ S := by
  have hS : IsSigmaAlgebraic σ δ S := ((isPDependent_def σ δ S a).mp hdep).1
  rw [skewRank_of_isSigmaAlgebraic (isSigmaAlgebraic_insert.mpr hS),
    skewRank_of_isSigmaAlgebraic hS, minimalPoly_insert_of_isPDependent hdep]

/-- Explicit linear-factor update of `minimalPoly` when inserting a `P`-independent element. -/
theorem minimalPoly_insert_of_not_isPDependent {S : Set D} {a : D}
    (hS : IsSigmaAlgebraic σ δ S) (hndep : ¬ IsPDependent σ δ S a) :
    minimalPoly σ δ (insert a S) =
      (X - C (skewConj σ δ (Units.mk0 (skewEval a (minimalPoly σ δ S))
        (fun h ↦ hndep ((isPDependent_def σ δ S a).mpr ⟨hS, h⟩))) a)) * minimalPoly σ δ S := by
  classical
  have ha : skewEval a (minimalPoly σ δ S) ≠ 0 :=
    fun h ↦ hndep ((isPDependent_def σ δ S a).mpr ⟨hS, h⟩)
  let b : D := skewConj σ δ (Units.mk0 (skewEval a (minimalPoly σ δ S)) ha) a
  let g : OreExtension σ δ := (X - C b) * minimalPoly σ δ S
  refine (minimalPoly_unique (isSigmaAlgebraic_insert.mpr hS)
    ((monic_X_sub_C b).mul (minimalPoly_monic hS)) fun P ↦ ?_).symm
  refine ⟨fun hP x hx ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton'.mp hP
    rcases Set.mem_insert_iff.mp hx with rfl | hxS
    · exact (skewEval_eq_zero_iff_mem_span x _).mpr
        ((Ideal.span ({X - C x} : Set _)).mul_mem_left Q (X_sub_C_skewConj_mul_mem_span ha))
    · have hf_mem : minimalPoly σ δ S ∈ Ideal.span ({X - C x} : Set (OreExtension σ δ)) :=
        (skewEval_eq_zero_iff_mem_span x _).mp (skewEval_minimalPoly hS hxS)
      have hmul : Q * g = (Q * (X - C b)) * minimalPoly σ δ S := by simp [g, mul_assoc]
      exact (skewEval_eq_zero_iff_mem_span x _).mpr
        (hmul ▸ (Ideal.span ({X - C x} : Set _)).mul_mem_left (Q * (X - C b)) hf_mem)
  · obtain ⟨Q, hQ⟩ := (rightDvd_minimalPoly_iff_forall_skewEval_eq_zero hS P).mpr
      fun x hxS ↦ hP x (Set.mem_insert_of_mem a hxS)
    have hPa : skewEval a (Q * minimalPoly σ δ S) = 0 := by
      rw [← hQ]; exact hP a (Set.mem_insert a S)
    rw [skewEval_mul] at hPa; split_ifs at hPa with h0
    · exact absurd h0 ha
    · obtain ⟨Q', hQ'⟩ :=
        (skewEval_eq_zero_iff_exists_mul_X_sub_C b Q).mp ((mul_eq_zero.mp hPa).resolve_right ha)
      exact Ideal.mem_span_singleton'.mpr ⟨Q', by rw [hQ, hQ', mul_assoc]⟩

/-- Inserting a non-`P`-dependent element onto a `(σ, δ)`-algebraic set increases `skewRank` by
`1`. -/
theorem skewRank_insert_of_not_isPDependent {S : Set D} {a : D}
    (hS : IsSigmaAlgebraic σ δ S) (hndep : ¬ IsPDependent σ δ S a) :
    skewRank σ δ (insert a S) = skewRank σ δ S + 1 := by
  rw [skewRank_of_isSigmaAlgebraic (isSigmaAlgebraic_insert.mpr hS),
    skewRank_of_isSigmaAlgebraic hS, minimalPoly_insert_of_not_isPDependent hS hndep,
    (minimalPoly_monic hS).natDegree_mul (monic_X_sub_C _).ne_zero, natDegree_X_sub_C]; omega

/-- Subsets of `(σ, δ)`-algebraic `P`-independent sets are `P`-independent. -/
theorem isPIndependent_subset {S T : Set D} (hST : S ⊆ T) (hT : IsSigmaAlgebraic σ δ T)
    (hInd : IsPIndependent σ δ T) : IsPIndependent σ δ S := by
  rw [isPIndependent_def] at hInd ⊢; intro a haS hdep
  have hSa := ((isPDependent_def σ δ _ a).mp hdep).1
  refine hInd a (hST haS)
    ((isPDependent_iff_forall_skewEval_eq_zero (hT.mono Set.sdiff_subset) a).mpr fun P hP ↦ ?_)
  exact (isPDependent_iff_forall_skewEval_eq_zero hSa a).mp hdep P fun s hs ↦ hP s ⟨hST hs.1, hs.2⟩

/-- Subsets of `P`-independent `Finset`s are `P`-independent. -/
theorem isPIndependent_finset_subset {S T : Finset D} (hST : S ⊆ T)
    (hInd : IsPIndependent σ δ (T : Set D)) : IsPIndependent σ δ (S : Set D) :=
  isPIndependent_subset (Finset.coe_subset.mpr hST) (isSigmaAlgebraic_finset T) hInd

/-- For any `S : Finset D`, `skewRank σ δ (S : Set D) ≤ S.card`. -/
theorem skewRank_le_card (S : Finset D) : skewRank σ δ (S : Set D) ≤ S.card := by
  have hS : IsSigmaAlgebraic σ δ (S : Set D) := isSigmaAlgebraic_finset S
  obtain ⟨P, hP, hPdeg, hPvan⟩ := exists_ne_zero_natDegree_le_card_of_finset (σ := σ) (δ := δ) S
  have hdvd := (rightDvd_minimalPoly_iff_forall_skewEval_eq_zero hS P).mpr fun a ha ↦ hPvan a ha
  rw [skewRank_of_isSigmaAlgebraic hS]; exact (hdvd.natDegree_le hP).trans hPdeg

/-- A finite set `S : Finset D` is `P`-independent iff `skewRank σ δ (S : Set D) = S.card`. -/
theorem isPIndependent_iff_skewRank_eq_card (S : Finset D) :
    IsPIndependent σ δ (S : Set D) ↔ skewRank σ δ (S : Set D) = S.card := by
  classical
  refine ⟨fun hInd ↦ ?_, fun hrk ↦ ?_⟩
  · induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hs_rk := ih (isPIndependent_finset_subset (Finset.subset_insert a s) hInd)
      have hdiff : ((insert a s : Finset D) : Set D) \ {a} = (s : Set D) := by
        ext x; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hxa⟩ ↦ hx.resolve_left hxa, fun hx ↦ ⟨Or.inr hx, fun h ↦ ha (h ▸ hx)⟩⟩
      have hndep : ¬ IsPDependent σ δ (s : Set D) a := by
        have h := (isPIndependent_def σ δ _).mp hInd a (by simp); rwa [hdiff] at h
      rw [Finset.coe_insert, skewRank_insert_of_not_isPDependent (isSigmaAlgebraic_finset s) hndep,
        hs_rk, Finset.card_insert_of_notMem ha]
  · rw [isPIndependent_def]; intro a haS hdep; let s : Finset D := S.erase a
    have hdiff : (S : Set D) \ {a} = (s : Set D) := by ext x; simp [s, and_comm]
    have hS_ins : (S : Set D) = insert a (s : Set D) := by
      ext x; simp only [Finset.mem_coe, Set.mem_insert_iff, s, Finset.mem_erase, ne_eq]
      exact ⟨fun hx ↦ by by_cases h : x = a <;> simp [h, hx],
        fun h ↦ h.elim (fun h ↦ h ▸ haS) And.right⟩
    rw [hdiff] at hdep; have hcard : s.card + 1 = S.card := Finset.card_erase_add_one haS
    have hrk1 : skewRank σ δ (S : Set D) = skewRank σ δ (s : Set D) := by
      rw [hS_ins, skewRank_insert_of_isPDependent hdep]
    have hle := skewRank_le_card (σ := σ) (δ := δ) s; omega

/-- Every `(σ, δ)`-algebraic `P`-independent set is finite. -/
theorem finite_of_isSigmaAlgebraic_of_isPIndependent {S : Set D} (hS : IsSigmaAlgebraic σ δ S)
    (hInd : IsPIndependent σ δ S) : S.Finite := by
  by_contra hinf
  obtain ⟨T, hTS, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (skewRank σ δ S + 1)
  have hT_rk := (isPIndependent_iff_skewRank_eq_card (σ := σ) (δ := δ) T).mp
    (isPIndependent_subset hTS hS hInd)
  have hmono := skewRank_mono hTS hS; omega

end FixedTwist
end PIndependence

/-! ### 6. Lam's Skew Vandermonde Theorem -/

section DivisionRingVandermonde
variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

private def evalVec {n : ℕ} (a : Fin n → D) : OreExtension σ δ →ₗ[D] (Fin n → D) where
  toFun P j := skewEval (a j) P
  map_add' P Q := funext fun j ↦ map_add (skewEval (a j)) P Q
  map_smul' c P := funext fun j ↦ by simp [smul_eq_C_mul]

private theorem evalVec_X_pow {n : ℕ} (a : Fin n → D) (i : ℕ) :
    evalVec (σ := σ) (δ := δ) a (X ^ i) = fun j : Fin n ↦ normPower σ δ (a j) i :=
  funext fun j ↦ skewEval_X_pow (a j) i

private theorem ker_evalVec_eq {n : ℕ} (a : Fin n → D) :
    LinearMap.ker (evalVec (σ := σ) (δ := δ) a) =
      (Ideal.span ({minimalPoly σ δ (Set.range a)} : Set (OreExtension σ δ))).restrictScalars
        D := by
  have hS := isSigmaAlgebraic_finite (σ := σ) (δ := δ) (Set.finite_range a)
  ext P; rw [LinearMap.mem_ker, Submodule.restrictScalars_mem,
    mem_span_minimalPoly_iff_forall_skewEval_eq_zero hS]
  refine ⟨fun h x ⟨j, hj⟩ ↦ hj ▸ congrFun h j, fun h ↦ funext fun j ↦ h (a j) ⟨j, rfl⟩⟩

private theorem range_evalVec_eq_infinite_span {n : ℕ} (a : Fin n → D) :
    LinearMap.range (evalVec (σ := σ) (δ := δ) a) =
      Submodule.span D (Set.range fun i : ℕ ↦ fun j : Fin n ↦ normPower σ δ (a j) i) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨P, rfl⟩
    induction P using induction_on with
    | zero => simp
    | add i r p _ _ ih =>
      rw [map_add, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalVec_X_pow]
      exact Submodule.add_mem _ (Submodule.smul_mem _ r (Submodule.subset_span ⟨i, rfl⟩)) ih
  · rintro _ ⟨i, rfl⟩; exact ⟨X ^ i, evalVec_X_pow a i⟩

/-- Over any division ring `D`, the left `D`-span of the first `n` rows of the skew Vandermonde
matrix equals the left `D`-span of all rows `i : ℕ`. -/
theorem span_vandermonde_rows_eq_infinite {n : ℕ} (a : Fin n → D) :
    Submodule.span D (Set.range fun i : Fin n ↦ fun j : Fin n ↦ normPower σ δ (a j) (i : ℕ)) =
      Submodule.span D (Set.range fun i : ℕ ↦ fun j : Fin n ↦ normPower σ δ (a j) i) := by
  classical
  have hS := isSigmaAlgebraic_finite (σ := σ) (δ := δ) (Set.finite_range a)
  let f : OreExtension σ δ := minimalPoly σ δ (Set.range a)
  have hf_monic : f.Monic := minimalPoly_monic hS
  have hf_deg_le : f.natDegree ≤ n := by
    let T : Finset D := Finset.univ.image a
    have hT : (T : Set D) = Set.range a := by simp [T]
    calc f.natDegree = skewRank σ δ (T : Set D) := by rw [← skewRank_of_isSigmaAlgebraic hS, hT]
      _ ≤ T.card := skewRank_le_card T
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨(i : ℕ), rfl⟩
  · rintro _ ⟨i, rfl⟩
    let q := divByUnit (X (σ := σ) (δ := δ) ^ i) hf_monic.isUnit_leadingCoeff
    let R := modByUnit (X (σ := σ) (δ := δ) ^ i) hf_monic.isUnit_leadingCoeff
    have hdiv : q * f + R = X ^ i := divByUnit_mul_add_modByUnit _ hf_monic.isUnit_leadingCoeff
    have hRdeg : R = 0 ∨ R.natDegree < n := (modByUnit_eq_zero_or_natDegree_lt
      (X (σ := σ) (δ := δ) ^ i) hf_monic.isUnit_leadingCoeff).imp_right
      (fun h ↦ lt_of_lt_of_le h hf_deg_le)
    have hqf_ker : q * f ∈ LinearMap.ker (evalVec (σ := σ) (δ := δ) a) := by
      rw [ker_evalVec_eq, Submodule.restrictScalars_mem]
      exact Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩
    have hev_eq : evalVec (σ := σ) (δ := δ) a (X ^ i) = evalVec (σ := σ) (δ := δ) a R := by
      rw [← hdiv, map_add, LinearMap.mem_ker.mp hqf_ker, zero_add]
    have hR_sum : R = ∑ k : Fin n, monomial (k : ℕ) (coeff R (k : ℕ)) :=
      eq_finSum_monomial_of_lt hRdeg
    have hvec_eq : (fun j : Fin n ↦ normPower σ δ (a j) i) =
        ∑ k : Fin n, coeff R (k : ℕ) • (fun j : Fin n ↦ normPower σ δ (a j) (k : ℕ)) := by
      rw [← evalVec_X_pow a i, hev_eq]; conv_lhs => rw [hR_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, evalVec_X_pow]
    change (fun j : Fin n ↦ normPower σ δ (a j) i) ∈ _
    rw [hvec_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **Lam's Skew Vandermonde Rank Theorem (Division Ring)**: the left `D`-rank of the rows of
`vandermondeMatrix σ δ a` equals `skewRank σ δ (Set.range a)`. -/
theorem finrank_span_vandermonde_rows {n : ℕ} (a : Fin n → D) :
    Module.finrank D
        (Submodule.span D (Set.range fun i : Fin n ↦ fun j : Fin n ↦ normPower σ δ (a j) (i : ℕ))) =
      skewRank σ δ (Set.range a) := by
  have hS := isSigmaAlgebraic_finite (σ := σ) (δ := δ) (Set.finite_range a)
  let f : OreExtension σ δ := minimalPoly σ δ (Set.range a)
  let e : (OreExtension σ δ ⧸ Ideal.span ({f} : Set (OreExtension σ δ))) ≃ₗ[D]
      LinearMap.range (evalVec (σ := σ) (δ := δ) a) :=
    (Submodule.Quotient.restrictScalarsEquiv D (Ideal.span {f})).symm.trans
      ((Submodule.quotEquivOfEq _ _ (ker_evalVec_eq a).symm).trans
        (evalVec (σ := σ) (δ := δ) a).quotKerEquivRange)
  rw [span_vandermonde_rows_eq_infinite, ← range_evalVec_eq_infinite_span, ← e.finrank_eq,
    finrank_quotient_span_singleton (minimalPoly_ne_zero hS), skewRank_of_isSigmaAlgebraic hS]

/-- Over any division ring `D`, the left `D`-dimension of the infinite Vandermonde row span equals
`skewRank σ δ (Set.range a)`. -/
theorem finrank_span_vandermonde_infinite_rows {n : ℕ} (a : Fin n → D) :
    Module.finrank D
        (Submodule.span D (Set.range fun i : ℕ ↦ fun j : Fin n ↦ normPower σ δ (a j) i)) =
      skewRank σ δ (Set.range a) := by
  rw [← span_vandermonde_rows_eq_infinite, finrank_span_vandermonde_rows]

/-- Over a division ring `D`, if `∑ i, normPower σ δ (a i) j * b i = 0` for all `j < n`, then
this vanishing holds for all `j : ℕ` and `∑ i, skewEval (a i) P * b i = 0` for all `P`. -/
theorem vandermonde_right_vanish_forall_of_lt {n : ℕ} {a b : Fin n → D}
    (h : ∀ j : ℕ, j < n → ∑ i : Fin n, normPower σ δ (a i) j * b i = 0) :
    (∀ j : ℕ, ∑ i : Fin n, normPower σ δ (a i) j * b i = 0) ∧
      ∀ P : OreExtension σ δ, ∑ i : Fin n, skewEval (a i) P * b i = 0 := by
  let ann : Submodule D (Fin n → D) :=
    { carrier := {v : Fin n → D | ∑ i : Fin n, v i * b i = 0}
      zero_mem' := by simp
      add_mem' {u v} hu hv := by
        change ∑ i : Fin n, (u i + v i) * b i = 0
        simp only [add_mul, Finset.sum_add_distrib]; rw [hu, hv, add_zero]
      smul_mem' c {v} hv := by
        change ∑ i : Fin n, (c * v i) * b i = 0
        simp only [mul_assoc, ← Finset.mul_sum]; rw [hv, mul_zero] }
  have hspan_le :
      Submodule.span D (Set.range fun i : Fin n ↦ fun j : Fin n ↦ normPower σ δ (a j) (i : ℕ)) ≤
        ann := Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ h j.1 j.2
  rw [span_vandermonde_rows_eq_infinite] at hspan_le
  have hj_all : ∀ j : ℕ, ∑ i : Fin n, normPower σ δ (a i) j * b i = 0 := fun j ↦
    hspan_le (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨hj_all, fun P ↦ ?_⟩
  simp_rw [skewEval_def, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.mul_sum, hj_all j, mul_zero]

/-- Kernel characterization `vandermondeMatrix σ δ a *ᵥ b = 0` over any division ring `D`. -/
theorem vandermondeMatrix_mulVec_eq_zero_iff {n : ℕ} (a b : Fin n → D) :
    vandermondeMatrix σ δ a *ᵥ b = 0 ↔
      (∀ j : ℕ, ∑ i : Fin n, normPower σ δ (a i) j * b i = 0) ∧
        ∀ P : OreExtension σ δ, ∑ i : Fin n, skewEval (a i) P * b i = 0 := by
  refine ⟨fun hmul ↦ vandermonde_right_vanish_forall_of_lt fun j hj ↦ ?_, fun ⟨hj, _⟩ ↦ ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using congrFun hmul ⟨j, hj⟩
  · ext j; simpa [Matrix.mulVec, dotProduct] using hj j.1

end DivisionRingVandermonde

section FieldVandermonde
variable {k K : Type*} [CommSemiring k] [Field K] [Algebra k K]
  {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- Over a field `K`, `(vandermondeMatrix σ δ a).rank = skewRank σ δ (Set.range a)`. -/
theorem rank_vandermondeMatrix {n : ℕ} (a : Fin n → K) :
    (vandermondeMatrix σ δ a).rank = skewRank σ δ (Set.range a) := by
  have hrow : Set.range (vandermondeMatrix σ δ a).row =
      Set.range (fun i : Fin n ↦ fun j : Fin n ↦ normPower σ δ (a j) (i : ℕ)) := by
    ext v; simp [vandermondeMatrix_row]
  rw [Matrix.rank_eq_finrank_span_row, hrow]; exact finrank_span_vandermonde_rows a

/-- Over a field `K`, `vandermondeMatrix σ δ a` has invertible determinant iff `a` is injective
and `Set.range a` is `P`-independent. -/
theorem isUnit_det_vandermondeMatrix_iff {n : ℕ} (a : Fin n → K) :
    IsUnit (vandermondeMatrix σ δ a).det ↔
      Function.Injective a ∧ IsPIndependent σ δ (Set.range a) := by
  classical
  let V := vandermondeMatrix σ δ a; let T : Finset K := Finset.univ.image a
  have hT_range : (T : Set K) = Set.range a := by simp [T]
  have hT_card_le : T.card ≤ n := Finset.card_image_le.trans_eq (Finset.card_fin n)
  have hT_inj : T.card = n ↔ Function.Injective a := by
    simpa [T, Set.InjOn, Function.Injective] using
      (Finset.card_image_iff (f := a) (s := Finset.univ))
  have hunit_rank : IsUnit V.det ↔ V.rank = n := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
      Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  rw [hunit_rank, rank_vandermondeMatrix, ← hT_range, isPIndependent_iff_skewRank_eq_card T]
  have hrk_le := skewRank_le_card (σ := σ) (δ := δ) T
  refine ⟨fun h ↦ ?_, fun ⟨ha, hInd⟩ ↦ by rw [hInd, hT_inj.mpr ha]⟩
  have hcard : T.card = n := by omega
  exact ⟨hT_inj.mp hcard, h.trans hcard.symm⟩

/-- Over a field `K`, when `a : Fin n → K` is injective, `vandermondeMatrix σ δ a` has invertible
determinant iff `Set.range a` is `P`-independent. -/
theorem isUnit_det_vandermondeMatrix_iff_of_injective {n : ℕ} {a : Fin n → K}
    (ha : Function.Injective a) :
    IsUnit (vandermondeMatrix σ δ a).det ↔ IsPIndependent σ δ (Set.range a) := by
  rw [isUnit_det_vandermondeMatrix_iff, and_iff_right ha]

/-- Over a field `K`, if `∑ i, b i * normPower σ δ (a i) j = 0` for all `j < n`, then the same
vanishing holds for all `j : ℕ` and `∑ i, b i * skewEval (a i) P = 0` for all `P`. -/
theorem vandermonde_vanish_forall_of_lt {n : ℕ} {a b : Fin n → K}
    (h : ∀ j : ℕ, j < n → ∑ i : Fin n, b i * normPower σ δ (a i) j = 0) :
    (∀ j : ℕ, ∑ i : Fin n, b i * normPower σ δ (a i) j = 0) ∧
      ∀ P : OreExtension σ δ, ∑ i : Fin n, b i * skewEval (a i) P = 0 := by
  have h' : ∀ j : ℕ, j < n → ∑ i : Fin n, normPower σ δ (a i) j * b i = 0 :=
    fun j hj ↦ by simpa [mul_comm] using h j hj
  obtain ⟨hj, hP⟩ := vandermonde_right_vanish_forall_of_lt h'
  exact ⟨fun j ↦ by simpa [mul_comm] using hj j, fun P ↦ by simpa [mul_comm] using hP P⟩

/-- `Fin n`-indexed variant of `vandermonde_vanish_forall_of_lt` over a field `K`. -/
theorem vandermonde_vanish_forall_of_fin {n : ℕ} {a b : Fin n → K}
    (h : ∀ j : Fin n, ∑ i : Fin n, b i * normPower σ δ (a i) (j : ℕ) = 0) :
    (∀ j : ℕ, ∑ i : Fin n, b i * normPower σ δ (a i) j = 0) ∧
      ∀ P : OreExtension σ δ, ∑ i : Fin n, b i * skewEval (a i) P = 0 :=
  vandermonde_vanish_forall_of_lt fun j hj ↦ h ⟨j, hj⟩

private def pairPoly (P : OreExtension σ δ) : (ℕ → K) →ₗ[K] K where
  toFun f := ∑ n ∈ P.toFinsupp.support, coeff P n * f n
  map_add' f g := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring

private theorem pairPoly_evalSeq (P : OreExtension σ δ) (a : K) :
    pairPoly (σ := σ) (δ := δ) P (evalSeq σ δ a) = skewEval a P := by rw [skewEval_def]; rfl

private theorem pairPoly_sum_subset (P : OreExtension σ δ) {s : Finset ℕ}
    (hs : P.toFinsupp.support ⊆ s) (f : ℕ → K) :
    pairPoly P f = ∑ n ∈ s, coeff P n * f n :=
  Finset.sum_subset hs fun n _ hn ↦ by
    rw [coeff_def, Finsupp.notMem_support_iff.mp hn, zero_mul]

private theorem pairPoly_monomial (n : ℕ) (c : K) (f : ℕ → K) :
    pairPoly (monomial (σ := σ) (δ := δ) n c) f = c * f n := by
  have hs : (monomial (σ := σ) (δ := δ) n c).toFinsupp.support ⊆ {n} := by
    rw [toFinsupp_monomial]; exact Finsupp.support_single_subset
  rw [pairPoly_sum_subset _ hs, Finset.sum_singleton, coeff_monomial,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private theorem pairPoly_X_pow (n : ℕ) (f : ℕ → K) :
    pairPoly (X (σ := σ) (δ := δ) ^ n) f = f n := by
  rw [X_pow_eq_monomial, pairPoly_monomial, one_mul]

private theorem pairPoly_sub (P Q : OreExtension σ δ) (f : ℕ → K) :
    pairPoly (P - Q) f = pairPoly P f - pairPoly Q f := by
  let s := P.toFinsupp.support ∪ Q.toFinsupp.support
  have hsub : (P - Q).toFinsupp.support ⊆ s := fun n hn ↦ by
    rw [Finsupp.mem_support_iff, ← coeff_def, coeff_sub] at hn; by_contra h; dsimp only [s] at h
    simp only [Finset.mem_union, Finsupp.mem_support_iff, ← coeff_def, not_or, not_ne_iff] at h
    exact hn (by rw [h.1, h.2, sub_zero])
  rw [pairPoly_sum_subset _ hsub, pairPoly_sum_subset _ Finset.subset_union_left,
    pairPoly_sum_subset _ Finset.subset_union_right, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [coeff_sub, sub_mul]

private theorem pairPoly_finSum_monomial {m : ℕ} (c : Fin m → K) (f : ℕ → K) :
    pairPoly (∑ i : Fin m, monomial (σ := σ) (δ := δ) (i : ℕ) (c i)) f =
      ∑ i : Fin m, c i * f (i : ℕ) := by
  let P := ∑ i : Fin m, monomial (σ := σ) (δ := δ) (i : ℕ) (c i)
  have hsub : P.toFinsupp.support ⊆ Finset.range m := fun j hj ↦ by
    have hc : coeff P j ≠ 0 := by rw [coeff_def]; exact Finsupp.mem_support_iff.mp hj
    by_contra hns; have hge : ¬ j < m := by simpa using hns
    apply hc; rw [show P = _ from rfl, finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [coeff_monomial]; simp [show (i : ℕ) ≠ j by omega]
  have h1 : ∑ n ∈ Finset.range m, coeff P n * f n = ∑ i : Fin m, coeff P (i : ℕ) * f (i : ℕ) := by
    rw [Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun k hk ↦ by
      split_ifs
      · rfl
      · exact absurd (Finset.mem_range.mp hk) ‹_›
  rw [pairPoly_sum_subset _ hsub, h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show P = _ from rfl, finsetSum_coeff, Finset.sum_eq_single i (fun k _ hki ↦ by
    rw [coeff_monomial]; simp [show (k : ℕ) ≠ i from fun h ↦ hki (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ _) h), coeff_monomial]; simp

private def truncSpan {S : Set K} :
    Submodule.span K (evalSeq σ δ '' S) →ₗ[K] (Fin (minimalPoly σ δ S).natDegree → K) where
  toFun f i := f.1 (i : ℕ); map_add' _ _ := rfl; map_smul' _ _ := rfl

private theorem truncSpan_injective {S : Set K} (hS : IsSigmaAlgebraic σ δ S) :
    Function.Injective (truncSpan (σ := σ) (δ := δ) (S := S)) := by
  let V : Submodule K (ℕ → K) := Submodule.span K (evalSeq σ δ '' S)
  let P₀ : OreExtension σ δ := minimalPoly σ δ S
  have hP₀_monic : P₀.Monic := minimalPoly_monic hS
  refine (injective_iff_map_eq_zero (truncSpan (σ := σ) (δ := δ) (S := S))).mpr
    fun f hf ↦ Subtype.ext (funext fun j ↦ ?_)
  let q := divByUnit (X (σ := σ) (δ := δ) ^ j) hP₀_monic.isUnit_leadingCoeff
  let R := modByUnit (X (σ := σ) (δ := δ) ^ j) hP₀_monic.isUnit_leadingCoeff
  have hdiv : q * P₀ + R = X ^ j := divByUnit_mul_add_modByUnit _ hP₀_monic.isUnit_leadingCoeff
  have hR_sum : R = ∑ i : Fin P₀.natDegree, monomial (i : ℕ) (coeff R (i : ℕ)) :=
    eq_finSum_monomial_of_lt (modByUnit_eq_zero_or_natDegree_lt
      (X (σ := σ) (δ := δ) ^ j) hP₀_monic.isUnit_leadingCoeff)
  have hker : V ≤ LinearMap.ker (pairPoly (σ := σ) (δ := δ) (X ^ j - R)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, haS, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, pairPoly_sub, pairPoly_evalSeq, pairPoly_evalSeq,
      ← map_sub, show X (σ := σ) (δ := δ) ^ j - R = q * P₀ by rw [← hdiv]; abel]
    exact (skewEval_eq_zero_iff_mem_span a _).mpr ((Ideal.span ({X - C a} : Set _)).mul_mem_left q
      ((skewEval_eq_zero_iff_mem_span a _).mp (skewEval_minimalPoly hS haS)))
  have h0 : pairPoly (σ := σ) (δ := δ) (X ^ j - R) f.1 = 0 := LinearMap.mem_ker.mp (hker f.2)
  rw [pairPoly_sub, pairPoly_X_pow, hR_sum, pairPoly_finSum_monomial, sub_eq_zero] at h0
  rw [h0]
  exact Finset.sum_eq_zero fun i _ ↦ by
    have hfi : f.1 (i : ℕ) = 0 := congrFun hf i; rw [hfi, mul_zero]

private theorem exists_annihilator_natDegree_le_finrank {S : Set K}
    (hfd : FiniteDimensional K (Submodule.span K (evalSeq σ δ '' S))) :
    ∃ P : OreExtension σ δ, P ≠ 0 ∧
      P.natDegree ≤ Module.finrank K (Submodule.span K (evalSeq σ δ '' S)) ∧
      ∀ a ∈ S, skewEval a P = 0 := by
  let V : Submodule K (ℕ → K) := Submodule.span K (evalSeq σ δ '' S)
  let d : ℕ := Module.finrank K V; let B := Module.Basis.ofVectorSpace K V
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex K V) = d :=
    (Module.finrank_eq_card_basis B).symm
  let Φ : (Fin (d + 1) → K) →ₗ[K] (Module.Basis.ofVectorSpaceIndex K V → K) :=
    { toFun := fun c b ↦ ∑ i : Fin (d + 1), c i * (B b).1 (i : ℕ)
      map_add' := fun c₁ c₂ ↦ funext fun b ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ funext fun b ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have heq := (LinearEquiv.ofInjective Φ (LinearMap.ker_eq_bot.mp hbot)).finrank_eq
    have hle := Submodule.finrank_le (LinearMap.range Φ)
    rw [Module.finrank_fin_fun] at heq
    rw [Module.finrank_fintype_fun_eq_card, hcard] at hle; omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let P : OreExtension σ δ := ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)
  have hP_ne : P ≠ 0 := fun h0 ↦ hc_ne (finSum_monomial_injective (d + 1) (by simpa [P] using h0))
  have hV_ker : V ≤ LinearMap.ker (pairPoly P) := by
    intro v hv
    have hv_val : v = ∑ b, (B.repr ⟨v, hv⟩ b) • (B b).1 := by
      have h := congrArg Subtype.val (B.sum_repr ⟨v, hv⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    rw [LinearMap.mem_ker, hv_val, map_sum]
    exact Finset.sum_eq_zero fun b _ ↦ by
      have hb : ∑ i : Fin (d + 1), c i * (B b).1 (i : ℕ) = 0 :=
        congrFun (LinearMap.mem_ker.mp hc_ker) b
      rw [map_smul, pairPoly_finSum_monomial, hb, smul_zero]
  refine ⟨P, hP_ne, natDegree_finSum_monomial_le c, fun a haS ↦ ?_⟩
  rw [← pairPoly_evalSeq]; exact LinearMap.mem_ker.mp (hV_ker (Submodule.subset_span ⟨a, haS, rfl⟩))

/-- Over a field `K`, `S` is `(σ, δ)`-algebraic iff `Submodule.span K (evalSeq σ δ '' S)` is
finite-dimensional inside `ℕ → K`. -/
theorem isSigmaAlgebraic_iff_finiteDimensional_span_evalSeq (S : Set K) :
    IsSigmaAlgebraic σ δ S ↔ FiniteDimensional K (Submodule.span K (evalSeq σ δ '' S)) := by
  refine ⟨fun hS ↦ Module.Finite.of_injective _ (truncSpan_injective hS), fun hfd ↦ ?_⟩
  obtain ⟨P, hP, _, hvan⟩ := exists_annihilator_natDegree_le_finrank (σ := σ) (δ := δ) hfd
  exact ⟨P, hP, hvan⟩

/-- Over a field `K`, for any `(σ, δ)`-algebraic set `S : Set K`,
`skewRank σ δ S = Module.finrank K (Submodule.span K (evalSeq σ δ '' S))`. -/
theorem skewRank_eq_finrank_span_evalSeq {S : Set K} (hS : IsSigmaAlgebraic σ δ S) :
    skewRank σ δ S = Module.finrank K (Submodule.span K (evalSeq σ δ '' S)) := by
  let V : Submodule K (ℕ → K) := Submodule.span K (evalSeq σ δ '' S)
  have hfd := (isSigmaAlgebraic_iff_finiteDimensional_span_evalSeq S).mp hS
  have hle₁ : Module.finrank K V ≤ skewRank σ δ S := by
    have heq := (LinearEquiv.ofInjective _ (truncSpan_injective hS)).finrank_eq
    have hle := (Submodule.finrank_le (LinearMap.range (truncSpan (σ := σ) (δ := δ) (S := S))))
      |>.trans_eq (Module.finrank_fin_fun K)
    rw [skewRank_of_isSigmaAlgebraic hS]; exact heq.trans_le hle
  have hle₂ : skewRank σ δ S ≤ Module.finrank K V := by
    obtain ⟨P, hP, hPdeg, hvan⟩ := exists_annihilator_natDegree_le_finrank (σ := σ) (δ := δ) hfd
    have hdvd := (rightDvd_minimalPoly_iff_forall_skewEval_eq_zero hS P).mpr hvan
    rw [skewRank_of_isSigmaAlgebraic hS]; exact (hdvd.natDegree_le hP).trans hPdeg
  exact le_antisymm hle₂ hle₁

/-- Over a field `K`, the sequences `evalSeq σ δ (a i)` (`i : Fin n`) are `K`-linearly
independent in `ℕ → K` iff `a` is injective and `Set.range a` is `P`-independent. -/
theorem linearIndependent_evalSeq_iff {n : ℕ} (a : Fin n → K) :
    LinearIndependent K (fun i : Fin n ↦ evalSeq σ δ (a i)) ↔
      Function.Injective a ∧ IsPIndependent σ δ (Set.range a) := by
  have hS := isSigmaAlgebraic_finite (σ := σ) (δ := δ) (Set.finite_range a)
  have hrange : Set.range (fun i : Fin n ↦ evalSeq σ δ (a i)) = evalSeq σ δ '' Set.range a := by
    ext f; simp
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, hrange,
    ← skewRank_eq_finrank_span_evalSeq hS, ← rank_vandermondeMatrix a, eq_comm]
  have hunit_rank : (vandermondeMatrix σ δ a).rank = n ↔ IsUnit (vandermondeMatrix σ δ a).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
      Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  exact hunit_rank.trans (isUnit_det_vandermondeMatrix_iff a)

/-- Over a field `K`, for any `(σ, δ)`-algebraic set `S : Set K`, `x` is `P`-dependent on `S` iff
`evalSeq σ δ x ∈ Submodule.span K (evalSeq σ δ '' S)`. -/
theorem isPDependent_iff_mem_span_evalSeq {S : Set K} (hS : IsSigmaAlgebraic σ δ S) (x : K) :
    IsPDependent σ δ S x ↔ evalSeq σ δ x ∈ Submodule.span K (evalSeq σ δ '' S) := by
  let V : Submodule K (ℕ → K) := Submodule.span K (evalSeq σ δ '' S)
  let V' : Submodule K (ℕ → K) := Submodule.span K (evalSeq σ δ '' insert x S)
  have hIns : IsSigmaAlgebraic σ δ (insert x S) := isSigmaAlgebraic_insert.mpr hS
  have _ : FiniteDimensional K V' := (isSigmaAlgebraic_iff_finiteDimensional_span_evalSeq _).mp hIns
  refine ⟨fun hdep ↦ ?_, fun hxV ↦ ?_⟩
  · have hrk : Module.finrank K V = Module.finrank K V' := by
      rw [← skewRank_eq_finrank_span_evalSeq hS, ← skewRank_eq_finrank_span_evalSeq hIns,
        skewRank_insert_of_isPDependent hdep]
    have heq := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (Set.image_mono (Set.subset_insert x S))) hrk
    change evalSeq σ δ x ∈ Submodule.span K (evalSeq σ δ '' S)
    rw [heq]; exact Submodule.subset_span ⟨x, Set.mem_insert x S, rfl⟩
  · refine (isPDependent_def σ δ S x).mpr ⟨hS, ?_⟩
    have hker : V ≤ LinearMap.ker (pairPoly (σ := σ) (δ := δ) (minimalPoly σ δ S)) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨a, haS, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, pairPoly_evalSeq]
      exact skewEval_minimalPoly hS haS
    rw [← pairPoly_evalSeq]; exact LinearMap.mem_ker.mp (hker hxV)

end FieldVandermonde

/-! ### 7. Concrete positive and negative witnesses -/

section Witnesses

/-- Positive and negative skew-Vandermonde witnesses in `ℚ[X; id, 0]`:
`{1, 2}` is `P`-independent of skew rank `2` with `det V = 1`, whereas `1` is `P`-dependent on
`{1}`. -/
theorem vandermonde_witnesses_rat :
    let σ : ℚ →ₐ[ℚ] ℚ := AlgHom.id ℚ ℚ
    let a : Fin 2 → ℚ := ![1, 2]
    (vandermondeMatrix σ 0 a).det = 1 ∧ IsUnit (vandermondeMatrix σ 0 a).det ∧
      IsPIndependent σ 0 ({1, 2} : Set ℚ) ∧ skewRank σ 0 ({1, 2} : Set ℚ) = 2 ∧
      IsPDependent σ 0 ({1} : Set ℚ) 1 := by
  intro σ a
  have hdet : (vandermondeMatrix σ 0 a).det = 1 := by
    rw [Matrix.det_fin_two]; simp [a]; norm_num
  have hunit : IsUnit (vandermondeMatrix σ 0 a).det := by rw [hdet]; exact isUnit_one
  have hinj : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hrange : Set.range a = ({1, 2} : Set ℚ) := by ext x; simp [a]; tauto
  have hInd : IsPIndependent σ 0 ({1, 2} : Set ℚ) := by
    rw [← hrange]; exact (isUnit_det_vandermondeMatrix_iff_of_injective hinj).mp hunit
  have hrk : skewRank σ 0 ({1, 2} : Set ℚ) = 2 := by
    rw [← hrange, ← rank_vandermondeMatrix a]
    exact (Matrix.rank_of_det_ne_zero (by rw [hdet]; exact one_ne_zero)).trans (Fintype.card_fin 2)
  exact ⟨hdet, hunit, hInd, hrk,
    isPDependent_self (isSigmaAlgebraic_singleton 1) (Set.mem_singleton 1)⟩

private theorem normPower_conjAe_real (r : ℝ) (k : ℕ) :
    normPower (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) 0 (r : ℂ) k = (r : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [normPower_succ, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, ih]
    change Complex.conjAe ((r : ℂ) ^ k) * (r : ℂ) = (r : ℂ) ^ (k + 1)
    rw [← Complex.ofReal_pow, Complex.conjAe_coe, Complex.conj_ofReal, Complex.ofReal_pow,
      pow_succ]

private theorem normPower_conjAe_two_unit (z : ℂ) (hz : Complex.conjAe z * z = 1) :
    normPower (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) 0 z 2 = 1 := by
  simpa [normPower_succ, normPower_one] using hz

/-- Positive, negative, infinite algebraic, and non-algebraic witnesses over `ℂ` with
`σ = Complex.conjAe` and `δ = 0`: `{1, -1}` is `P`-independent of rank `2`, `I` is `P`-dependent
on `{1, -1}`, the unit circle has minimal polynomial `X ^ 2 - 1` and rank `2`, and `Set.univ` is
not `(σ, 0)`-algebraic. -/
theorem vandermonde_witnesses_complex_conj :
    let σ : ℂ →ₐ[ℝ] ℂ := Complex.conjAe
    let a₂ : Fin 2 → ℂ := ![1, -1]
    let a₃ : Fin 3 → ℂ := ![1, -1, Complex.I]
    let S₁ : Set ℂ := {z : ℂ | σ z * z = 1}
    (vandermondeMatrix σ 0 a₂).det = -2 ∧ IsUnit (vandermondeMatrix σ 0 a₂).det ∧
      IsPIndependent σ 0 ({1, -1} : Set ℂ) ∧ skewRank σ 0 ({1, -1} : Set ℂ) = 2 ∧
      IsPDependent σ 0 ({1, -1} : Set ℂ) Complex.I ∧
      ¬ IsPIndependent σ 0 ({1, -1, Complex.I} : Set ℂ) ∧
      (vandermondeMatrix σ 0 a₃).det = 0 ∧ IsSigmaAlgebraic σ 0 S₁ ∧
      minimalPoly σ 0 S₁ = X ^ 2 - 1 ∧ skewRank σ 0 S₁ = 2 ∧
      ¬ IsSigmaAlgebraic σ 0 (Set.univ : Set ℂ) ∧ skewRankTop σ 0 (Set.univ : Set ℂ) = ⊤ := by
  intro σ a₂ a₃ S₁
  have hdet₂ : (vandermondeMatrix σ 0 a₂).det = -2 := by
    rw [Matrix.det_fin_two]; simp [a₂]; norm_num
  have hunit₂ : IsUnit (vandermondeMatrix σ 0 a₂).det := by
    rw [hdet₂]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hinj₂ : Function.Injective a₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a₂] at hij ⊢; all_goals norm_num at hij
  have hrange₂ : Set.range a₂ = ({1, -1} : Set ℂ) := by ext z; simp [a₂]; tauto
  have hInd₂ : IsPIndependent σ 0 ({1, -1} : Set ℂ) := by
    rw [← hrange₂]; exact (isUnit_det_vandermondeMatrix_iff_of_injective hinj₂).mp hunit₂
  have hrk₂ : skewRank σ 0 ({1, -1} : Set ℂ) = 2 := by
    rw [← hrange₂, ← rank_vandermondeMatrix a₂]
    exact (Matrix.rank_of_det_ne_zero (by rw [hdet₂]; norm_num)).trans (Fintype.card_fin 2)
  have hX2_fac : (X (σ := σ) (δ := 0) ^ 2 - 1) = (X - C (-1)) * (X - C 1) := by
    rw [map_neg C, C_one, mul_sub, sub_mul, sub_mul, mul_one, neg_one_mul, neg_one_mul, ← sq]
    abel
  have hX2_monic : (X (σ := σ) (δ := 0) ^ 2 - 1).Monic := by
    rw [hX2_fac]; exact (monic_X_sub_C (-1)).mul (monic_X_sub_C 1)
  have hX2_deg : (X (σ := σ) (δ := 0) ^ 2 - 1).natDegree = 2 := by
    rw [hX2_fac, (monic_X_sub_C 1).natDegree_mul (monic_X_sub_C (-1)).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hS₁_alg : IsSigmaAlgebraic σ 0 S₁ := by
    refine ⟨X ^ 2 - 1, hX2_monic.ne_zero, fun z hz ↦ ?_⟩
    rw [map_sub, skewEval_X_pow, skewEval_one, normPower_conjAe_two_unit z hz, sub_self]
  have hsub₁ : ({1, -1} : Set ℂ) ⊆ S₁ := fun z hz ↦ by rcases hz with rfl | rfl <;> simp [S₁, σ]
  have hmin₁ : minimalPoly σ 0 S₁ = X ^ 2 - 1 := by
    refine (minimalPoly_eq_of_monic_of_natDegree_le hS₁_alg hX2_monic (fun z hz ↦ ?_) ?_).symm
    · rw [map_sub, skewEval_X_pow, skewEval_one, normPower_conjAe_two_unit z hz, sub_self]
    · rw [← skewRank_of_isSigmaAlgebraic hS₁_alg, hX2_deg]
      exact hrk₂ ▸ skewRank_mono hsub₁ hS₁_alg
  have hrk₁ : skewRank σ 0 S₁ = 2 := by rw [skewRank_of_isSigmaAlgebraic hS₁_alg, hmin₁, hX2_deg]
  have hmin₂ : minimalPoly σ 0 ({1, -1} : Set ℂ) = X ^ 2 - 1 := by
    refine (minimalPoly_eq_of_monic_of_natDegree_le (isSigmaAlgebraic_finite (by simp))
      hX2_monic (fun z hz ↦ ?_) ?_).symm
    · rw [map_sub, skewEval_X_pow, skewEval_one, normPower_conjAe_two_unit z (hsub₁ hz), sub_self]
    · rw [← skewRank_of_isSigmaAlgebraic (isSigmaAlgebraic_finite (by simp)), hrk₂, hX2_deg]
  have hI_mem : Complex.I ∈ S₁ := by change star Complex.I * Complex.I = 1; simp [Complex.conj_I]
  have hdep_I : IsPDependent σ 0 ({1, -1} : Set ℂ) Complex.I := by
    refine (isPDependent_def σ 0 _ _).mpr ⟨isSigmaAlgebraic_finite (by simp), ?_⟩
    rw [hmin₂, map_sub, skewEval_X_pow, skewEval_one, normPower_conjAe_two_unit _ hI_mem, sub_self]
  have hnInd₃ : ¬ IsPIndependent σ 0 ({1, -1, Complex.I} : Set ℂ) := by
    intro hInd
    have hdiff : ({1, -1, Complex.I} : Set ℂ) \ {Complex.I} = ({1, -1} : Set ℂ) := by
      ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hz, hne⟩ ↦ by rcases hz with rfl | rfl | rfl <;> simp_all,
        fun hz ↦ ⟨by rcases hz with rfl | rfl <;> simp, ?_⟩⟩
      rintro rfl; rcases hz with h | h <;> norm_num [Complex.ext_iff] at h
    have hnd := (isPIndependent_def σ 0 _).mp hInd Complex.I (by simp)
    rw [hdiff] at hnd; exact hnd hdep_I
  have hrange₃ : Set.range a₃ = ({1, -1, Complex.I} : Set ℂ) := by ext z; simp [a₃]; tauto
  have hdet₃ : (vandermondeMatrix σ 0 a₃).det = 0 := by
    by_contra hne
    have hInd₃ := ((isUnit_det_vandermondeMatrix_iff a₃).mp (isUnit_iff_ne_zero.mpr hne)).2
    rw [hrange₃] at hInd₃; exact hnInd₃ hInd₃
  have hnuniv : ¬ IsSigmaAlgebraic σ 0 (Set.univ : Set ℂ) := by
    intro huniv
    let d : ℕ := skewRank σ 0 (Set.univ : Set ℂ)
    let f : Fin (d + 1) → ℂ := fun i ↦ ((i : ℕ) : ℂ)
    have hfinj : Function.Injective f := fun i j hij ↦ Fin.ext (by simpa [f] using hij)
    have hV : vandermondeMatrix σ 0 f = Matrix.transpose (Matrix.vandermonde f) := by
      ext i j
      rw [vandermondeMatrix_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
      simpa [f] using normPower_conjAe_real ((j : ℕ) : ℝ) (i : ℕ)
    have hdetf : (vandermondeMatrix σ 0 f).det ≠ 0 := by
      rw [hV, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]; exact hfinj
    have hrkf : skewRank σ 0 (Set.range f) = d + 1 := by
      rw [← rank_vandermondeMatrix f]
      exact (Matrix.rank_of_det_ne_zero hdetf).trans (Fintype.card_fin (d + 1))
    have hmono := skewRank_mono (Set.subset_univ (Set.range f)) huniv
    change skewRank σ 0 (Set.range f) ≤ d at hmono; omega
  exact ⟨hdet₂, hunit₂, hInd₂, hrk₂, hdep_I, hnInd₃, hdet₃, hS₁_alg, hmin₁, hrk₁, hnuniv,
    skewRankTop_of_not_isSigmaAlgebraic hnuniv⟩

end Witnesses

end SkewVandermonde
