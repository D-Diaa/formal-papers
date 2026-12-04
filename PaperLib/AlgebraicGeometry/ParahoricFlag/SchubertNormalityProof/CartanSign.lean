module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.LinearAlgebra.Finsupp.Defs

import Mathlib.Tactic.Module
import TauCeti.GroupTheory.Coxeter.Dihedral

/-!
# Integral Cartan Root Representation, Sign Criterion, and Affine Shift Positivity

For any integer square matrix `A : Matrix B B ℤ` satisfying the generalized Cartan matrix axioms
(`A i i = 2`, `A i j ≤ 0` for `i ≠ j`, and `A i j = 0 ↔ A j i = 0`) and any compatible Coxeter
matrix `M : CoxeterMatrix B` (with off-diagonal entries mapping `A i j * A j i ∈ {0, 1, 2, 3}` to
`{2, 3, 4, 6}` and all products `≥ 4` to `0`), this module constructs the integral Weyl-group
representation on the free root lattice `B →₀ ℤ`, proves the integral root sign criterion, and
establishes strict positivity of the affine highest-weight shift along nonempty reduced words.

All definitions and theorems are uniform in an arbitrary index type `B` (including `IsEmpty B`),
without finiteness assumptions, real embeddings, or trigonometric/Chebyshev calculations:

1. **Simple reflections** (`cartanRootRefl`, `cartanRootReflEquiv`): each `i : B` acts on `B →₀ ℤ`
   by `v ↦ v - (∑ k ∈ v.support, A i k * v k) • Finsupp.single i 1`, which is an involution
   whenever `A i i = 2`.
2. **Braid relations and integral root representation** (`cartanRootReflEquiv_isLiftable`,
   `cartanRootRep`): for `i ≠ j` with `M i j ≠ 0`, the rank-two composition `T = r_i ∘ r_j`
   satisfies the Cayley–Hamilton identity `T² - (A i j * A j i - 2) T + I = 0` on
   `span(α_i, α_j)`, yielding `∑ r < M i j, T^r = 0` on `span(α_i, α_j)` and hence `T^(M i j) = 1`
   on all of `B →₀ ℤ`. Lifting along `M.toCoxeterSystem.lift` produces
   `cartanRootRep : M.Group →* ((B →₀ ℤ) ≃ₗ[ℤ] (B →₀ ℤ))`.
3. **Rank-two positivity and integral sign criterion** (`cartanRootRep_rankTwo_nonneg`,
   `cartanRootRep_single_pos_iff`, `cartanRootRep_single_neg_iff`, `cartanRootRep_injective`):
   below finite braid length (checked directly for `k < M i j ≤ 6`) and at all lengths when
   `M i j = 0` (by an elementary integer invariant for `A i j * A j i ≥ 4`), alternating words
   map `α_i` to nonnegative integer combinations of `α_i` and `α_j`. Standard parabolic
   factorization yields `0 < cartanRootRep w α_i ↔ ¬ cs.IsRightDescent w i` and faithfulness.
4. **Affine highest-weight shift** (`cartanAffineStep`, `cartanAffineApplyList`,
   `cartanAffineApplyList_nonneg_of_isReduced`, `eq_nil_of_cartanAffineApplyList_eq_zero`,
   `cartanAffineStep_weight_flip`): the shifted reflection
   `γ ↦ γ + (1 - ∑ k ∈ γ.support, A i k * γ k) • α_i` differs from `cartanRootRefl A i` by a
   constant shift, flips its affine weight coordinate, and maps `0` into the positive root cone
   along any reduced word, vanishing only on the empty word `[]`.

## Main declarations

* `AlgebraicGeometry.Parahoric.cartanRootRefl`,
  `AlgebraicGeometry.Parahoric.cartanRootReflEquiv`: integral simple reflections on `B →₀ ℤ`.
* `AlgebraicGeometry.Parahoric.cartanRootReflEquiv_isLiftable`,
  `AlgebraicGeometry.Parahoric.cartanRootRep`: Coxeter group representation on `B →₀ ℤ`.
* `AlgebraicGeometry.Parahoric.cartanRootRep_rankTwo_nonneg`,
  `AlgebraicGeometry.Parahoric.cartanRootRep_single_pos_iff`,
  `AlgebraicGeometry.Parahoric.cartanRootRep_single_neg_iff`,
  `AlgebraicGeometry.Parahoric.cartanRootRep_injective`: integral sign criterion and faithfulness.
* `AlgebraicGeometry.Parahoric.cartanAffineStep`,
  `AlgebraicGeometry.Parahoric.cartanAffineApplyList`,
  `AlgebraicGeometry.Parahoric.cartanAffineStep_sub`,
  `AlgebraicGeometry.Parahoric.cartanAffineApplyList_sub`,
  `AlgebraicGeometry.Parahoric.cartanAffineApplyList_append_singleton`,
  `AlgebraicGeometry.Parahoric.cartanAffineApplyList_nonneg_of_isReduced`,
  `AlgebraicGeometry.Parahoric.eq_nil_of_cartanAffineApplyList_eq_zero`,
  `AlgebraicGeometry.Parahoric.cartanAffineStep_weight_flip`: affine highest-weight shift API.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.Parahoric

section SimpleReflection

variable {B : Type*}

private lemma cartanPairing_add (A : Matrix B B ℤ) (i : B) (u v : B →₀ ℤ) :
    ∑ k ∈ (u + v).support, A i k * (u + v) k =
      (∑ k ∈ u.support, A i k * u k) + ∑ k ∈ v.support, A i k * v k :=
  Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)

private lemma cartanPairing_smul (A : Matrix B B ℤ) (i : B) (r : ℤ) (v : B →₀ ℤ) :
    ∑ k ∈ (r • v).support, A i k * (r • v) k = r * ∑ k ∈ v.support, A i k * v k := by
  change (r • v).sum (fun k c ↦ A i k * c) = r * v.sum (fun k c ↦ A i k * c)
  rw [Finsupp.sum_smul_index' (fun _ ↦ mul_zero _)]
  simp only [smul_eq_mul, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma cartanPairing_single (A : Matrix B B ℤ) (i k : B) (r : ℤ) :
    ∑ j ∈ (Finsupp.single k r).support, A i j * (Finsupp.single k r) j = A i k * r :=
  Finsupp.sum_single_index (mul_zero _)

/-- The integral simple reflection `v ↦ v - (∑ k ∈ v.support, A i k * v k) • Finsupp.single i 1`
associated to row `i` of an integer matrix `A : Matrix B B ℤ`. -/
def cartanRootRefl (A : Matrix B B ℤ) (i : B) : (B →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ) where
  toFun v := v - (∑ k ∈ v.support, A i k * v k) • Finsupp.single i 1
  map_add' u v := by
    rw [cartanPairing_add, add_smul, sub_add_sub_comm]
  map_smul' r v := by
    simp only [RingHom.id_apply, cartanPairing_smul, smul_sub, mul_smul]

/-- Definitional formula for `cartanRootRefl`. -/
theorem cartanRootRefl_def (A : Matrix B B ℤ) (i : B) (v : B →₀ ℤ) :
    cartanRootRefl A i v = v - (∑ k ∈ v.support, A i k * v k) • Finsupp.single i 1 :=
  rfl

/-- Action of `cartanRootRefl A i` on a simple root basis vector `Finsupp.single k 1`. -/
@[simp, grind =]
theorem cartanRootRefl_single (A : Matrix B B ℤ) (i k : B) :
    cartanRootRefl A i (Finsupp.single k 1) =
      Finsupp.single k 1 - A i k • Finsupp.single i 1 := by
  rw [cartanRootRefl_def, cartanPairing_single, mul_one]

/-- When `A i i = 2`, the simple reflection `cartanRootRefl A i` negates `Finsupp.single i 1`. -/
theorem cartanRootRefl_single_self {A : Matrix B B ℤ} (hdiag : ∀ i, A i i = 2) (i : B) :
    cartanRootRefl A i (Finsupp.single i 1) = -Finsupp.single i 1 := by
  rw [cartanRootRefl_single, hdiag i]
  module

/-- When `A i i = 2`, the simple reflection `cartanRootRefl A i` is an involution. -/
theorem cartanRootRefl_comp_self {A : Matrix B B ℤ} (hdiag : ∀ i, A i i = 2) (i : B) :
    (cartanRootRefl A i).comp (cartanRootRefl A i) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
    cartanRootRefl_single, map_sub, map_smul, hdiag i]
  module

/-- Pointwise involutivity of `cartanRootRefl A i` when `A i i = 2`. -/
theorem cartanRootRefl_apply_self {A : Matrix B B ℤ} (hdiag : ∀ i, A i i = 2) (i : B)
    (v : B →₀ ℤ) :
    cartanRootRefl A i (cartanRootRefl A i v) = v :=
  LinearMap.congr_fun (cartanRootRefl_comp_self hdiag i) v

/-- The simple reflection `cartanRootRefl A i` promoted to a `ℤ`-linear automorphism of `B →₀ ℤ`. -/
def cartanRootReflEquiv {A : Matrix B B ℤ} (hdiag : ∀ i, A i i = 2) (i : B) :
    (B →₀ ℤ) ≃ₗ[ℤ] (B →₀ ℤ) :=
  LinearEquiv.ofLinearMap (cartanRootRefl A i) (cartanRootRefl A i)
    (cartanRootRefl_comp_self hdiag i) (cartanRootRefl_comp_self hdiag i)

/-- Underlying linear map of `cartanRootReflEquiv`. -/
@[simp]
theorem cartanRootReflEquiv_toLinearMap {A : Matrix B B ℤ} (hdiag : ∀ i, A i i = 2) (i : B) :
    (cartanRootReflEquiv hdiag i).toLinearMap = cartanRootRefl A i :=
  rfl

/-- Evaluation of `cartanRootReflEquiv`. -/
@[simp, grind =]
theorem cartanRootReflEquiv_apply {A : Matrix B B ℤ} (hdiag : ∀ i, A i i = 2) (i : B)
    (v : B →₀ ℤ) :
    cartanRootReflEquiv hdiag i v = cartanRootRefl A i v :=
  rfl

/-- `cartanRootReflEquiv hdiag i` is self-inverse. -/
@[simp]
theorem cartanRootReflEquiv_symm {A : Matrix B B ℤ} (hdiag : ∀ i, A i i = 2) (i : B) :
    (cartanRootReflEquiv hdiag i).symm = cartanRootReflEquiv hdiag i :=
  rfl

/-- `cartanRootReflEquiv hdiag i` squares to the identity automorphism. -/
theorem cartanRootReflEquiv_mul_self {A : Matrix B B ℤ} (hdiag : ∀ i, A i i = 2) (i : B) :
    cartanRootReflEquiv hdiag i * cartanRootReflEquiv hdiag i = 1 :=
  LinearEquiv.ext fun v ↦ cartanRootRefl_apply_self hdiag i v

end SimpleReflection

section BraidAndRep

variable {B : Type*} {A : Matrix B B ℤ} {M : CoxeterMatrix B}

/-- Action of `cartanRootRefl A i` on the rank-two plane `span(α_i, α_j)`. -/
private lemma cartanRootRefl_apply_pair (hdiag : ∀ i, A i i = 2) (i j : B) (a b : ℤ) :
    cartanRootRefl A i (a • Finsupp.single i 1 + b • Finsupp.single j 1) =
      (-a - A i j * b) • Finsupp.single i 1 + b • Finsupp.single j 1 := by
  simp only [map_add, map_smul, cartanRootRefl_single, hdiag i]
  module

/-- Action of `T = r_i ∘ r_j` on the rank-two plane `span(α_i, α_j)`. -/
private lemma cartanRootRefl_comp_apply_pair (hdiag : ∀ i, A i i = 2) (i j : B) (a b : ℤ) :
    cartanRootRefl A i (cartanRootRefl A j (a • Finsupp.single i 1 + b • Finsupp.single j 1)) =
      ((A i j * A j i - 1) * a + A i j * b) • Finsupp.single i 1 +
        (-A j i * a - b) • Finsupp.single j 1 := by
  rw [add_comm (a • _), cartanRootRefl_apply_pair hdiag j i b a, add_comm ((-b - _) • _),
    cartanRootRefl_apply_pair hdiag i j]
  module

/-- Cayley–Hamilton identity `T² - (A i j * A j i - 2) T + I = 0` on `span(α_i, α_j)`. -/
private lemma cartanRootRefl_comp_sq_sub (hdiag : ∀ i, A i i = 2) (i j : B) (a b : ℤ) :
    let T : Module.End ℤ (B →₀ ℤ) := (cartanRootRefl A i).comp (cartanRootRefl A j)
    let v : B →₀ ℤ := a • Finsupp.single i 1 + b • Finsupp.single j 1
    (T ^ 2) v - (A i j * A j i - 2) • T v + v = 0 := by
  intro T v
  have h1 : T v =
      ((A i j * A j i - 1) * a + A i j * b) • Finsupp.single i 1 +
        (-A j i * a - b) • Finsupp.single j 1 :=
    cartanRootRefl_comp_apply_pair hdiag i j a b
  have h2 : (T ^ 2) v = T (T v) := by
    rw [sq, mul_apply_eq_comp]
  rw [h2, h1, show T _ = cartanRootRefl A i (cartanRootRefl A j _) from rfl,
    cartanRootRefl_comp_apply_pair hdiag i j]
  module

/-- Classification of `(A i j * A j i, M i j)` when `M i j ≠ 0`. -/
private lemma offDiag_cartan_cases (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    {i j : B} (hij : i ≠ j) (hM0 : M i j ≠ 0) :
    (A i j * A j i = 0 ∧ M i j = 2) ∨ (A i j * A j i = 1 ∧ M i j = 3) ∨
      (A i j * A j i = 2 ∧ M i j = 4) ∨ (A i j * A j i = 3 ∧ M i j = 6) := by
  have hprod : 0 ≤ A i j * A j i :=
    mul_nonneg_of_nonpos_of_nonpos (hoff i j hij) (hoff j i hij.symm)
  have hMij := hM i j hij
  rcases (by omega : A i j * A j i = 0 ∨ A i j * A j i = 1 ∨ A i j * A j i = 2 ∨
      A i j * A j i = 3 ∨ 4 ≤ A i j * A j i) with ht | ht | ht | ht | ht
  · exact Or.inl ⟨ht, by rw [ht] at hMij; simpa using hMij⟩
  · exact Or.inr (Or.inl ⟨ht, by rw [ht] at hMij; simpa using hMij⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ht, by rw [ht] at hMij; simpa using hMij⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ht, by rw [ht] at hMij; simpa using hMij⟩))
  · have hm0 : M i j = 0 := by
      rw [hMij]
      split <;> omega
    exact absurd hm0 hM0

/-- When `M i j ≠ 0` for `i ≠ j`, the geometric sum `∑ r < M i j, (r_i ∘ r_j)^r` annihilates the
rank-two plane `span(α_i, α_j)`. -/
private lemma sum_pow_cartanRootRefl_comp_pair (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    {i j : B} (hij : i ≠ j) (hM0 : M i j ≠ 0) (a b : ℤ) :
    let T : Module.End ℤ (B →₀ ℤ) := (cartanRootRefl A i).comp (cartanRootRefl A j)
    (∑ r ∈ Finset.range (M i j), T ^ r) (a • Finsupp.single i 1 + b • Finsupp.single j 1) = 0 := by
  intro T
  set v : B →₀ ℤ := a • Finsupp.single i 1 + b • Finsupp.single j 1
  have hch : (T ^ 2) v - (A i j * A j i - 2) • T v + v = 0 :=
    cartanRootRefl_comp_sq_sub hdiag i j a b
  rcases offDiag_cartan_cases hoff hM hij hM0 with ⟨hp, hm⟩ | ⟨hp, hm⟩ | ⟨hp, hm⟩ | ⟨hp, hm⟩
  · have hAij : A i j = 0 := (mul_eq_zero.mp hp).elim id (hsymm i j).mpr
    have hAji : A j i = 0 := (hsymm i j).mp hAij
    have hTv : T v = -v := by
      change cartanRootRefl A i (cartanRootRefl A j v) = -v
      rw [cartanRootRefl_comp_apply_pair hdiag i j a b, hAij, hAji]
      module
    rw [hm, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [LinearMap.add_apply, pow_zero, pow_one, one_apply_eq_self, hTv]
    module
  · rw [hp] at hch
    have hT2 : (T ^ 2) v = -T v - v := by
      rw [show (1 - 2 : ℤ) • T v = -T v by module] at hch
      exact eq_of_sub_eq_zero (by rw [← hch]; module)
    rw [hm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [LinearMap.add_apply, pow_zero, pow_one, one_apply_eq_self, hT2]
    module
  · rw [hp] at hch
    have hT2 : (T ^ 2) v = -v := by
      rw [show (2 - 2 : ℤ) • T v = 0 by module] at hch
      exact eq_of_sub_eq_zero (by rw [← hch]; module)
    have hT3 : (T ^ 3) v = -T v := by
      have := congrArg T hT2
      simpa [pow_succ', mul_apply_eq_comp] using this
    rw [hm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
      pow_zero, pow_one, one_apply_eq_self, hT2, hT3]
    module
  · rw [hp] at hch
    have hT2 : (T ^ 2) v = T v - v := by
      rw [show (3 - 2 : ℤ) • T v = T v by module] at hch
      exact eq_of_sub_eq_zero (by rw [← hch]; module)
    have hT3 : (T ^ 3) v = -v := by
      have h1 := congrArg T hT2
      have hT3eq : T ((T ^ 2) v) = (T ^ 3) v := by
        rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, mul_apply_eq_comp]
      have hT2eq : T (T v) = (T ^ 2) v := by rw [sq, mul_apply_eq_comp]
      rw [hT3eq, map_sub, hT2eq, hT2] at h1
      rw [h1]
      module
    have hT4 : (T ^ 4) v = -T v := by
      have := congrArg T hT3
      simpa [pow_succ', mul_apply_eq_comp] using this
    have hT5 : (T ^ 5) v = -(T ^ 2) v := by
      have := congrArg T hT4
      simpa [pow_succ', sq, mul_apply_eq_comp] using this
    rw [hm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
      pow_zero, pow_one, one_apply_eq_self, hT3, hT4, hT5]
    module

/-- Telescoping identity `(T^m) v - v = (∑ r < m, T^r) (T v - v)` for an endomorphism `T`. -/
private lemma pow_sub_self_eq_sum_range (T : Module.End ℤ (B →₀ ℤ)) (m : ℕ) (v : B →₀ ℤ) :
    (T ^ m) v - v = (∑ r ∈ Finset.range m, T ^ r) (T v - v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, LinearMap.add_apply, ← ih, map_sub,
      show (T ^ m) (T v) = (T ^ (m + 1)) v by rw [pow_succ, mul_apply_eq_comp]]
    module

/-- The simple reflections `cartanRootReflEquiv hdiag` satisfy the Coxeter relations of `M`. -/
theorem cartanRootReflEquiv_isLiftable (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0) :
    M.IsLiftable (cartanRootReflEquiv hdiag) := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · rw [M.diagonal i, pow_one, cartanRootReflEquiv_mul_self]
  rcases eq_or_ne (M i j) 0 with hM0 | hM0
  · rw [hM0, pow_zero]
  set T : Module.End ℤ (B →₀ ℤ) := (cartanRootRefl A i).comp (cartanRootRefl A j)
  have hpow : ∀ n : ℕ, ((cartanRootReflEquiv hdiag i * cartanRootReflEquiv hdiag j) ^ n).toLinearMap
      = T ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      refine LinearMap.ext fun v ↦ ?_
      exact LinearMap.congr_fun ih (T v)
  have hTpow : T ^ M i j = 1 := by
    refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, one_apply_eq_self]
    have hdiff : T (Finsupp.single k 1) - Finsupp.single k 1 =
        (A j k * A i j - A i k) • Finsupp.single i 1 + (-A j k) • Finsupp.single j 1 := by
      change cartanRootRefl A i (cartanRootRefl A j (Finsupp.single k 1)) - Finsupp.single k 1 = _
      simp only [cartanRootRefl_single, map_sub, map_smul]
      module
    have hzero : (T ^ M i j) (Finsupp.single k 1) - Finsupp.single k 1 = 0 := by
      rw [pow_sub_self_eq_sum_range, hdiff]
      exact sum_pow_cartanRootRefl_comp_pair hdiag hoff hsymm hM hij hM0 _ _
    exact sub_eq_zero.mp hzero
  refine LinearEquiv.ext fun v ↦ ?_
  change (((cartanRootReflEquiv hdiag i * cartanRootReflEquiv hdiag j) ^ M i j).toLinearMap) v = v
  rw [hpow, hTpow, one_apply_eq_self]

/-- The integral root-lattice representation of `M.Group` on `B →₀ ℤ` sending each simple
reflection `s_i` to `cartanRootReflEquiv hdiag i`. -/
def cartanRootRep (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0) :
    M.Group →* ((B →₀ ℤ) ≃ₗ[ℤ] (B →₀ ℤ)) :=
  M.toCoxeterSystem.lift
    ⟨cartanRootReflEquiv hdiag, cartanRootReflEquiv_isLiftable hdiag hoff hsymm hM⟩

/-- On simple reflections, `cartanRootRep` evaluates to `cartanRootReflEquiv`. -/
@[grind =]
theorem cartanRootRep_simple (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0) (i : B) :
    cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.simple i) =
      cartanRootReflEquiv hdiag i :=
  M.toCoxeterSystem.lift_apply_simple (cartanRootReflEquiv_isLiftable hdiag hoff hsymm hM) i

/-- Right-multiplying `w` by `s_i` negates the image of the simple root `α_i`. -/
theorem cartanRootRep_mul_simple_single (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0) (w : M.Group) (i : B) :
    cartanRootRep hdiag hoff hsymm hM (w * M.toCoxeterSystem.simple i) (Finsupp.single i 1) =
      -cartanRootRep hdiag hoff hsymm hM w (Finsupp.single i 1) := by
  rw [map_mul, mul_apply_eq_comp, cartanRootRep_simple hdiag hoff hsymm hM,
    cartanRootReflEquiv_apply, cartanRootRefl_single_self hdiag, map_neg]

end BraidAndRep

section SignCriterion

variable {B : Type*} {A : Matrix B B ℤ} {M : CoxeterMatrix B}

/-- Inductive invariant for the rank-two infinite case (`A i j * A j i ≥ 4`): every alternating
word sends `α_i` to a nonnegative combination of `α_i` and `α_j` satisfying the slope bounds. -/
private lemma cartanRootRep_rankTwo_inf (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    {i j : B} (hij : i ≠ j) (hge : 4 ≤ (-A i j) * (-A j i)) (k : ℕ) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧
      (if Even k then (-A i j) * b ≤ 2 * a ∧ 2 * b ≤ (-A j i) * a
        else (-A j i) * a ≤ 2 * b ∧ 2 * a ≤ (-A i j) * b) ∧
      cartanRootRep hdiag hoff hsymm hM
        (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k)) (Finsupp.single i 1) =
        a • Finsupp.single i 1 + b • Finsupp.single j 1 := by
  have hp : 0 ≤ -A i j := neg_nonneg.mpr (hoff i j hij)
  have hq : 0 ≤ -A j i := neg_nonneg.mpr (hoff j i hij.symm)
  induction k with
  | zero =>
    refine ⟨1, 0, by omega, le_rfl, ?_, by simp [CoxeterSystem.alternatingWord]⟩
    simp only [Even.zero, ↓reduceIte, mul_zero, mul_one]
    exact ⟨by omega, hq⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb, hinv, hvec⟩ := ih
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, map_mul,
      mul_apply_eq_comp, hvec]
    by_cases hk : Even k
    · have hk' : ¬Even (k + 1) := by simp only [Nat.even_iff] at *; omega
      simp only [hk, ↓reduceIte] at hinv ⊢
      rw [cartanRootRep_simple hdiag hoff hsymm hM, cartanRootReflEquiv_apply, add_comm (a • _),
        cartanRootRefl_apply_pair hdiag j i b a, add_comm ((-b - _) • _)]
      refine ⟨a, -A j i * a - b, ha, by nlinarith, ?_, ?_⟩
      · simp only [hk', ↓reduceIte]
        exact ⟨by nlinarith, by nlinarith⟩
      · module
    · have hk' : Even (k + 1) := by simp only [Nat.even_iff] at *; omega
      simp only [hk, ↓reduceIte] at hinv ⊢
      rw [cartanRootRep_simple hdiag hoff hsymm hM, cartanRootReflEquiv_apply,
        cartanRootRefl_apply_pair hdiag i j a b]
      refine ⟨-A i j * b - a, b, by nlinarith, hb, ?_, ?_⟩
      · simp only [hk', ↓reduceIte]
        exact ⟨by nlinarith, by nlinarith⟩
      · module

/-- Explicit formula for the action of short alternating words (`k ≤ 5`) on `α_i`. -/
private lemma cartanRootRep_alternatingWord_small (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0) (i j : B) :
    let ρ := cartanRootRep hdiag hoff hsymm hM
    let cs := M.toCoxeterSystem
    let t := A i j * A j i
    let q := -A j i
    (ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 0)) (Finsupp.single i 1) =
        (1 : ℤ) • Finsupp.single i (1 : ℤ) + (0 : ℤ) • Finsupp.single j (1 : ℤ)) ∧
    (ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 1)) (Finsupp.single i 1) =
        (1 : ℤ) • Finsupp.single i (1 : ℤ) + q • Finsupp.single j (1 : ℤ)) ∧
    (ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 2)) (Finsupp.single i 1) =
        (t - 1) • Finsupp.single i (1 : ℤ) + q • Finsupp.single j (1 : ℤ)) ∧
    (ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 3)) (Finsupp.single i 1) =
        (t - 1) • Finsupp.single i (1 : ℤ) + (q * (t - 2)) • Finsupp.single j (1 : ℤ)) ∧
    (ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 4)) (Finsupp.single i 1) =
        (t * (t - 3) + 1) • Finsupp.single i (1 : ℤ) +
          (q * (t - 2)) • Finsupp.single j (1 : ℤ)) ∧
    (ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 5)) (Finsupp.single i 1) =
        (t * (t - 3) + 1) • Finsupp.single i (1 : ℤ) +
          (q * (t - 1) * (t - 3)) • Finsupp.single j (1 : ℤ)) := by
  intro ρ cs t q
  have h0 : ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 0)) (Finsupp.single i 1) =
      (1 : ℤ) • Finsupp.single i (1 : ℤ) + (0 : ℤ) • Finsupp.single j (1 : ℤ) := by
    simp [CoxeterSystem.alternatingWord]
  have h1 : ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 1)) (Finsupp.single i 1) =
      (1 : ℤ) • Finsupp.single i (1 : ℤ) + q • Finsupp.single j (1 : ℤ) := by
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, map_mul,
      mul_apply_eq_comp, h0]
    simp only [Even.zero, ↓reduceIte]
    rw [cartanRootRep_simple hdiag hoff hsymm hM, cartanRootReflEquiv_apply,
      add_comm ((1 : ℤ) • _), cartanRootRefl_apply_pair hdiag j i]
    change _ = (1 : ℤ) • Finsupp.single i (1 : ℤ) + (-A j i) • Finsupp.single j (1 : ℤ)
    module
  have h2 : ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 2)) (Finsupp.single i 1) =
      (t - 1) • Finsupp.single i (1 : ℤ) + q • Finsupp.single j (1 : ℤ) := by
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, map_mul,
      mul_apply_eq_comp, h1]
    simp only [Nat.not_even_one, ↓reduceIte]
    rw [cartanRootRep_simple hdiag hoff hsymm hM, cartanRootReflEquiv_apply,
      cartanRootRefl_apply_pair hdiag i j]
    change _ = (A i j * A j i - 1) • Finsupp.single i (1 : ℤ) +
      (-A j i) • Finsupp.single j (1 : ℤ)
    module
  have h3 : ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 3)) (Finsupp.single i 1) =
      (t - 1) • Finsupp.single i (1 : ℤ) + (q * (t - 2)) • Finsupp.single j (1 : ℤ) := by
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, map_mul,
      mul_apply_eq_comp, h2]
    have hev : Even (2 : ℕ) := ⟨1, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [cartanRootRep_simple hdiag hoff hsymm hM, cartanRootReflEquiv_apply,
      add_comm ((t - 1) • _), cartanRootRefl_apply_pair hdiag j i]
    change _ = (A i j * A j i - 1) • Finsupp.single i (1 : ℤ) +
      (-A j i * (A i j * A j i - 2)) • Finsupp.single j (1 : ℤ)
    module
  have h4 : ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 4)) (Finsupp.single i 1) =
      (t * (t - 3) + 1) • Finsupp.single i (1 : ℤ) +
        (q * (t - 2)) • Finsupp.single j (1 : ℤ) := by
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, map_mul,
      mul_apply_eq_comp, h3]
    have hnot : ¬Even (3 : ℕ) := by
      simp only [Nat.even_iff]
      omega
    simp only [hnot, ↓reduceIte]
    rw [cartanRootRep_simple hdiag hoff hsymm hM, cartanRootReflEquiv_apply,
      cartanRootRefl_apply_pair hdiag i j]
    change _ = (A i j * A j i * (A i j * A j i - 3) + 1) • Finsupp.single i (1 : ℤ) +
      (-A j i * (A i j * A j i - 2)) • Finsupp.single j (1 : ℤ)
    module
  have h5 : ρ (cs.wordProd (CoxeterSystem.alternatingWord i j 5)) (Finsupp.single i 1) =
      (t * (t - 3) + 1) • Finsupp.single i (1 : ℤ) +
        (q * (t - 1) * (t - 3)) • Finsupp.single j (1 : ℤ) := by
    rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons, map_mul,
      mul_apply_eq_comp, h4]
    have hev : Even (4 : ℕ) := ⟨2, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [cartanRootRep_simple hdiag hoff hsymm hM, cartanRootReflEquiv_apply,
      add_comm ((t * (t - 3) + 1) • _), cartanRootRefl_apply_pair hdiag j i]
    change _ = (A i j * A j i * (A i j * A j i - 3) + 1) • Finsupp.single i (1 : ℤ) +
      (-A j i * (A i j * A j i - 1) * (A i j * A j i - 3)) • Finsupp.single j (1 : ℤ)
    module
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- **Rank-two positivity in the integral root representation.** Below the finite braid length
(or at any length when `M i j = 0`), the alternating word `alternatingWord i j k` sends `α_i` to a
nonnegative integer combination of `α_i` and `α_j`. -/
theorem cartanRootRep_rankTwo_nonneg (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    (i j : B) {k : ℕ} (hk : k < M i j ∨ M i j = 0) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧
      cartanRootRep hdiag hoff hsymm hM
        (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k)) (Finsupp.single i 1) =
        a • Finsupp.single i 1 + b • Finsupp.single j 1 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [M.diagonal i] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨1, 0, by omega, le_rfl, by simp [CoxeterSystem.alternatingWord]⟩
  have hq : 0 ≤ -A j i := neg_nonneg.mpr (hoff j i hij.symm)
  have hprod_nonneg : 0 ≤ A i j * A j i :=
    mul_nonneg_of_nonpos_of_nonpos (hoff i j hij) (hoff j i hij.symm)
  have hMij := hM i j hij
  rcases eq_or_ne (M i j) 0 with hM0 | hM0
  · have hge : 4 ≤ (-A i j) * (-A j i) := by
      have heq : (-A i j) * (-A j i) = A i j * A j i := by ring
      rw [heq]
      by_contra hlt
      have hsmall : A i j * A j i = 0 ∨ A i j * A j i = 1 ∨ A i j * A j i = 2 ∨
          A i j * A j i = 3 := by omega
      rcases hsmall with h | h | h | h <;> (rw [h, hM0] at hMij; simp at hMij)
    obtain ⟨a, b, ha, hb, -, hvec⟩ := cartanRootRep_rankTwo_inf hdiag hoff hsymm hM hij hge k
    exact ⟨a, b, ha, hb, hvec⟩
  · have hlt : k < M i j := hk.resolve_right hM0
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
      cartanRootRep_alternatingWord_small hdiag hoff hsymm hM i j
    rcases offDiag_cartan_cases hoff hM hij hM0 with ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩ | ⟨ht, hm⟩
    · rw [hm] at hlt
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨1, 0, by omega, le_rfl, h0⟩
      · exact ⟨1, -A j i, by omega, hq, h1⟩
    · rw [hm] at hlt
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact ⟨1, 0, by omega, le_rfl, h0⟩
      · exact ⟨1, -A j i, by omega, hq, h1⟩
      · exact ⟨A i j * A j i - 1, -A j i, by omega, hq, h2⟩
    · rw [hm] at hlt
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · exact ⟨1, 0, by omega, le_rfl, h0⟩
      · exact ⟨1, -A j i, by omega, hq, h1⟩
      · exact ⟨A i j * A j i - 1, -A j i, by omega, hq, h2⟩
      · exact ⟨A i j * A j i - 1, -A j i * (A i j * A j i - 2), by omega, by nlinarith, h3⟩
    · rw [hm] at hlt
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, 0, by omega, le_rfl, h0⟩
      · exact ⟨1, -A j i, by omega, hq, h1⟩
      · exact ⟨A i j * A j i - 1, -A j i, by omega, hq, h2⟩
      · exact ⟨A i j * A j i - 1, -A j i * (A i j * A j i - 2), by omega, by nlinarith, h3⟩
      · exact ⟨A i j * A j i * (A i j * A j i - 3) + 1, -A j i * (A i j * A j i - 2),
          by nlinarith, by nlinarith, h4⟩
      · exact ⟨A i j * A j i * (A i j * A j i - 3) + 1,
          -A j i * (A i j * A j i - 1) * (A i j * A j i - 3), by nlinarith,
          by rw [ht]; exact mul_nonneg (mul_nonneg hq (by omega)) (by omega), h5⟩

/-- Rank-two sign criterion for any element of the standard parabolic subgroup on `{i, j}` without
right descent at `i`. -/
private theorem exists_nonneg_cartanRootRep_of_mem_parabolic_pair (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    {i j : B} {v : M.Group} (hv : v ∈ M.toCoxeterSystem.parabolic {i, j})
    (hvi : ¬M.toCoxeterSystem.IsRightDescent v i) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧
      cartanRootRep hdiag hoff hsymm hM v (Finsupp.single i 1) =
        a • Finsupp.single i 1 + b • Finsupp.single j 1 := by
  let cs := M.toCoxeterSystem
  have hlen := cs.not_isRightDescent_iff.mp hvi
  have hword : cs.wordProd (CoxeterSystem.alternatingWord i j (cs.length v)) = v := by
    refine (cs.wordProd_alternatingWord_eq_of_mem_parabolic_pair hv).elim id fun h ↦ ?_
    rcases hk : cs.length v with - | k
    · simp [cs.length_eq_zero_iff.mp hk, CoxeterSystem.alternatingWord]
    · rw [hk, CoxeterSystem.alternatingWord_succ, cs.wordProd_concat] at h
      have hle := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j k)
      rw [CoxeterSystem.length_alternatingWord] at hle
      rw [← h, cs.simple_mul_simple_cancel_right, h] at hlen
      omega
  have hred : cs.IsReduced (CoxeterSystem.alternatingWord j i (cs.length v + 1)) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, hword,
      hlen, List.concat_eq_append, List.length_append, CoxeterSystem.length_alternatingWord,
      List.length_singleton]
  have hk : cs.length v < M i j ∨ M i j = 0 := by
    by_contra hcon
    rw [not_or, not_lt] at hcon
    rw [← M.symmetric j i] at hcon
    exact cs.not_isReduced_alternatingWord j i hcon.2 (by omega) hred
  rw [← hword]
  exact cartanRootRep_rankTwo_nonneg hdiag hoff hsymm hM i j hk

/-- An element without right descent at `i` sends `α_i` to a vector with nonnegative
coefficients. -/
private theorem cartanRootRep_single_nonneg (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    {w : M.Group} {i : B} (h : ¬M.toCoxeterSystem.IsRightDescent w i) :
    0 ≤ cartanRootRep hdiag hoff hsymm hM w (Finsupp.single i 1) := by
  let cs := M.toCoxeterSystem
  induction hn : cs.length w using Nat.strong_induction_on generalizing w i with
  | _ n ih =>
    rcases eq_or_ne w 1 with rfl | hw
    · simp
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, -⟩ := cs.existsUnique_isMinimalCosetRep_mul {i, j} w
    dsimp only at hu hv huv
    subst huv
    have hu' := cs.isMinimalCosetRep_iff.mp hu
    have hlen := cs.length_mul_of_isMinimalCosetRep hu hv
    have hv₁ : v ≠ 1 := by
      rintro rfl
      exact hu' j (by simp) (by simpa using hj)
    have hvpos : 0 < cs.length v := Nat.pos_of_ne_zero (mt cs.length_eq_zero_iff.mp hv₁)
    have hvi : ¬cs.IsRightDescent v i := fun hd ↦ h <| by
      rw [CoxeterSystem.IsRightDescent] at hd ⊢
      rw [mul_assoc, cs.length_mul_of_isMinimalCosetRep hu
        (mul_mem hv (cs.simple_mem_parabolic (by simp))), hlen]
      omega
    obtain ⟨a, b, ha, hb, hab⟩ :=
      exists_nonneg_cartanRootRep_of_mem_parabolic_pair hdiag hoff hsymm hM hv hvi
    rw [map_mul, mul_apply_eq_comp, hab, map_add, map_smul, map_smul]
    exact add_nonneg (smul_nonneg ha (ih _ (by omega) (hu' i (by simp)) rfl))
      (smul_nonneg hb (ih _ (by omega) (hu' j (by simp)) rfl))

private theorem cartanRootRep_single_pos (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    {w : M.Group} {i : B} (h : ¬M.toCoxeterSystem.IsRightDescent w i) :
    0 < cartanRootRep hdiag hoff hsymm hM w (Finsupp.single i 1) :=
  lt_of_le_of_ne (cartanRootRep_single_nonneg hdiag hoff hsymm hM h)
    ((map_ne_zero_iff _ (cartanRootRep hdiag hoff hsymm hM w).injective).mpr
      (Finsupp.single_ne_zero.mpr one_ne_zero)).symm

private theorem cartanRootRep_single_neg (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    {w : M.Group} {i : B} (h : M.toCoxeterSystem.IsRightDescent w i) :
    cartanRootRep hdiag hoff hsymm hM w (Finsupp.single i 1) < 0 := by
  have hpos := cartanRootRep_single_pos hdiag hoff hsymm hM
    (M.toCoxeterSystem.isRightDescent_iff_not_isRightDescent_mul.mp h)
  rwa [cartanRootRep_mul_simple_single hdiag hoff hsymm hM w i, neg_pos] at hpos

/-- **Integral root sign criterion (positive case).** The root `cartanRootRep ... w α_i` is
strictly positive if and only if `i` is not a right descent of `w`. -/
theorem cartanRootRep_single_pos_iff (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0) (w : M.Group) (i : B) :
    0 < cartanRootRep hdiag hoff hsymm hM w (Finsupp.single i 1) ↔
      ¬M.toCoxeterSystem.IsRightDescent w i :=
  ⟨fun hpos hd ↦ lt_asymm hpos (cartanRootRep_single_neg hdiag hoff hsymm hM hd),
    cartanRootRep_single_pos hdiag hoff hsymm hM⟩

/-- **Integral root sign criterion (negative case).** The root `cartanRootRep ... w α_i` is
strictly negative if and only if `i` is a right descent of `w`. -/
theorem cartanRootRep_single_neg_iff (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0) (w : M.Group) (i : B) :
    cartanRootRep hdiag hoff hsymm hM w (Finsupp.single i 1) < 0 ↔
      M.toCoxeterSystem.IsRightDescent w i :=
  ⟨fun hneg ↦ by_contra fun hd ↦ lt_asymm hneg (cartanRootRep_single_pos hdiag hoff hsymm hM hd),
    cartanRootRep_single_neg hdiag hoff hsymm hM⟩

/-- **Faithfulness of the integral root representation.** -/
theorem cartanRootRep_injective (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0) :
    Function.Injective (cartanRootRep hdiag hoff hsymm hM) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ by_contra fun hw₁ ↦ ?_
  obtain ⟨i, hi⟩ := M.toCoxeterSystem.exists_rightDescent_of_ne_one hw₁
  have hneg := cartanRootRep_single_neg hdiag hoff hsymm hM hi
  rw [hw, one_apply_eq_self] at hneg
  exact (Finsupp.single_nonneg.mpr zero_le_one).not_gt hneg

end SignCriterion

section AffineShift

variable {B : Type*}

/-- One step of the affine highest-weight shift at simple index `i`:
`γ ↦ γ + (1 - ∑ k ∈ γ.support, A i k * γ k) • Finsupp.single i 1`. -/
def cartanAffineStep (A : Matrix B B ℤ) (i : B) (γ : B →₀ ℤ) : B →₀ ℤ :=
  γ + (1 - ∑ k ∈ γ.support, A i k * γ k) • Finsupp.single i 1

/-- Definitional unfolding of `cartanAffineStep`. -/
theorem cartanAffineStep_def (A : Matrix B B ℤ) (i : B) (γ : B →₀ ℤ) :
    cartanAffineStep A i γ = γ + (1 - ∑ k ∈ γ.support, A i k * γ k) • Finsupp.single i 1 :=
  rfl

/-- `cartanAffineStep A i` is `cartanRootRefl A i` shifted by the simple root
`Finsupp.single i 1`. -/
theorem cartanAffineStep_eq_cartanRootRefl_add (A : Matrix B B ℤ) (i : B) (γ : B →₀ ℤ) :
    cartanAffineStep A i γ = cartanRootRefl A i γ + Finsupp.single i 1 := by
  rw [cartanAffineStep_def, cartanRootRefl_def, sub_smul, one_smul]
  module

/-- On `0`, `cartanAffineStep A i` evaluates to the simple root `Finsupp.single i 1`. -/
@[simp, grind =]
theorem cartanAffineStep_zero (A : Matrix B B ℤ) (i : B) :
    cartanAffineStep A i 0 = Finsupp.single i 1 := by
  rw [cartanAffineStep_eq_cartanRootRefl_add, map_zero, zero_add]

/-- The difference of two `cartanAffineStep` images equals `cartanRootRefl` of the difference. -/
theorem cartanAffineStep_sub (A : Matrix B B ℤ) (i : B) (γ₁ γ₂ : B →₀ ℤ) :
    cartanAffineStep A i γ₁ - cartanAffineStep A i γ₂ = cartanRootRefl A i (γ₁ - γ₂) := by
  rw [cartanAffineStep_eq_cartanRootRefl_add, cartanAffineStep_eq_cartanRootRefl_add,
    add_sub_add_right_eq_sub, map_sub]

/-- Applying `cartanAffineStep A i` negates the affine weight coordinate
`1 - ∑ k ∈ γ.support, A i k * γ k` whenever `A i i = 2`. -/
theorem cartanAffineStep_weight_flip {A : Matrix B B ℤ} {i : B} (hii : A i i = 2) (γ : B →₀ ℤ) :
    1 - ∑ k ∈ (cartanAffineStep A i γ).support, A i k * (cartanAffineStep A i γ) k =
      -(1 - ∑ k ∈ γ.support, A i k * γ k) := by
  rw [cartanAffineStep_def, cartanPairing_add, cartanPairing_smul, cartanPairing_single,
    mul_one, hii]
  ring

/-- `cartanAffineStep A i` is an involution whenever `A i i = 2`. -/
theorem cartanAffineStep_involutive {A : Matrix B B ℤ} {i : B} (hii : A i i = 2) (γ : B →₀ ℤ) :
    cartanAffineStep A i (cartanAffineStep A i γ) = γ := by
  rw [cartanAffineStep_def A i (cartanAffineStep A i γ), cartanAffineStep_weight_flip hii,
    cartanAffineStep_def]
  module

/-- Iterated right-to-left application of `cartanAffineStep A` along a word `ω : List B`. -/
def cartanAffineApplyList (A : Matrix B B ℤ) (ω : List B) (γ : B →₀ ℤ) : B →₀ ℤ :=
  ω.foldr (cartanAffineStep A) γ

/-- Definitional unfolding of `cartanAffineApplyList`. -/
theorem cartanAffineApplyList_def (A : Matrix B B ℤ) (ω : List B) (γ : B →₀ ℤ) :
    cartanAffineApplyList A ω γ = ω.foldr (cartanAffineStep A) γ :=
  rfl

/-- `cartanAffineApplyList` on the empty word is the identity. -/
@[simp, grind =]
theorem cartanAffineApplyList_nil (A : Matrix B B ℤ) (γ : B →₀ ℤ) :
    cartanAffineApplyList A [] γ = γ :=
  rfl

/-- `cartanAffineApplyList` on a cons word applies `cartanAffineStep` after the tail. -/
@[simp, grind =]
theorem cartanAffineApplyList_cons (A : Matrix B B ℤ) (i : B) (ω : List B) (γ : B →₀ ℤ) :
    cartanAffineApplyList A (i :: ω) γ = cartanAffineStep A i (cartanAffineApplyList A ω γ) :=
  rfl

/-- `cartanAffineApplyList` composes across list concatenation. -/
@[simp]
theorem cartanAffineApplyList_append (A : Matrix B B ℤ) (ω₁ ω₂ : List B) (γ : B →₀ ℤ) :
    cartanAffineApplyList A (ω₁ ++ ω₂) γ =
      cartanAffineApplyList A ω₁ (cartanAffineApplyList A ω₂ γ) :=
  List.foldr_append

variable {A : Matrix B B ℤ} {M : CoxeterMatrix B}

/-- The difference of two `cartanAffineApplyList` images is given by `cartanRootRep`. -/
theorem cartanAffineApplyList_sub (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    (ω : List B) (γ₁ γ₂ : B →₀ ℤ) :
    cartanAffineApplyList A ω γ₁ - cartanAffineApplyList A ω γ₂ =
      cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.wordProd ω) (γ₁ - γ₂) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [cartanAffineApplyList_cons, cartanAffineApplyList_cons, cartanAffineStep_sub, ih,
      CoxeterSystem.wordProd_cons, map_mul, mul_apply_eq_comp,
      cartanRootRep_simple hdiag hoff hsymm hM, cartanRootReflEquiv_apply]

/-- Appending a single letter `i` to a word `ω` adds the root `cartanRootRep (wordProd ω) α_i`
to `cartanAffineApplyList A ω 0`. -/
theorem cartanAffineApplyList_append_singleton (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0) (ω : List B) (i : B) :
    cartanAffineApplyList A (ω ++ [i]) 0 =
      cartanAffineApplyList A ω 0 +
        cartanRootRep hdiag hoff hsymm hM (M.toCoxeterSystem.wordProd ω) (Finsupp.single i 1) := by
  have hsub := cartanAffineApplyList_sub hdiag hoff hsymm hM ω (Finsupp.single i 1) 0
  simp only [sub_zero] at hsub
  rw [cartanAffineApplyList_append, cartanAffineApplyList_cons, cartanAffineApplyList_nil,
    cartanAffineStep_zero]
  exact eq_add_of_sub_eq' hsub

/-- Splitting a reduced word `ω ++ [i]` preserves reducedness of `ω` and guarantees `i` is not a
right descent of `wordProd ω`. -/
private lemma isReduced_append_singleton_aux {ω : List B} {i : B}
    (hred : M.toCoxeterSystem.IsReduced (ω ++ [i])) :
    M.toCoxeterSystem.IsReduced ω ∧
      ¬M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd ω) i := by
  have hlen : M.toCoxeterSystem.length
      (M.toCoxeterSystem.wordProd ω * M.toCoxeterSystem.simple i) = ω.length + 1 := by
    simpa [CoxeterSystem.IsReduced, M.toCoxeterSystem.wordProd_append,
      M.toCoxeterSystem.wordProd_singleton] using hred
  have hle₁ : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω) ≤ ω.length :=
    M.toCoxeterSystem.length_wordProd_le ω
  have hle₂ : M.toCoxeterSystem.length
      (M.toCoxeterSystem.wordProd ω * M.toCoxeterSystem.simple i) ≤
      M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω) + 1 := by
    have h := M.toCoxeterSystem.length_mul_le (M.toCoxeterSystem.wordProd ω)
      (M.toCoxeterSystem.simple i)
    rwa [M.toCoxeterSystem.length_simple] at h
  have hω : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω) = ω.length := by omega
  refine ⟨hω, ?_⟩
  rw [CoxeterSystem.IsRightDescent]
  omega

/-- Along any reduced word `ω`, `cartanAffineApplyList A ω 0` has nonnegative coordinates. -/
theorem cartanAffineApplyList_nonneg_of_isReduced (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    {ω : List B} (hred : M.toCoxeterSystem.IsReduced ω) :
    0 ≤ cartanAffineApplyList A ω 0 := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω i ih =>
    obtain ⟨hωred, hnd⟩ := isReduced_append_singleton_aux hred
    rw [cartanAffineApplyList_append_singleton hdiag hoff hsymm hM]
    exact add_nonneg (ih hωred)
      ((cartanRootRep_single_pos_iff hdiag hoff hsymm hM _ _).mpr hnd).le

/-- A reduced word `ω` whose affine shift `cartanAffineApplyList A ω 0` vanishes must be empty. -/
theorem eq_nil_of_cartanAffineApplyList_eq_zero (hdiag : ∀ i, A i i = 2)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0)
    (hM : ∀ i j, i ≠ j → M i j = match A i j * A j i with
      | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6 | _ => 0)
    {ω : List B} (hred : M.toCoxeterSystem.IsReduced ω)
    (h0 : cartanAffineApplyList A ω 0 = 0) :
    ω = [] := by
  induction ω using List.reverseRecOn with
  | nil => rfl
  | append_singleton ω i _ =>
    obtain ⟨hωred, hnd⟩ := isReduced_append_singleton_aux hred
    have hnonneg : 0 ≤ cartanAffineApplyList A ω 0 :=
      cartanAffineApplyList_nonneg_of_isReduced hdiag hoff hsymm hM hωred
    have hpos : 0 < cartanRootRep hdiag hoff hsymm hM
        (M.toCoxeterSystem.wordProd ω) (Finsupp.single i 1) :=
      (cartanRootRep_single_pos_iff hdiag hoff hsymm hM _ _).mpr hnd
    have hstrict : 0 < cartanAffineApplyList A (ω ++ [i]) 0 := by
      rw [cartanAffineApplyList_append_singleton hdiag hoff hsymm hM]
      exact lt_of_lt_of_le hpos (le_add_of_nonneg_left hnonneg)
    exact absurd h0 hstrict.ne'

end AffineShift

end AlgebraicGeometry.Parahoric
