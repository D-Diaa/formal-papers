module

public import PaperLib.Combinatorics.PolynomialMethod.MultilinearRank
public import PaperLib.Combinatorics.SetFamily.Trace

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-!
# General Order-`k` Tensor Slice Rank, Triangular Two-Tensors, and Boolean Inner Products

This module develops slice rank for order-`k` tensors `T : (Fin k → A) → F`, specializes to
two-tensors `T : A → B → F` and triangular two-tensors `T : A → A → F` over linearly ordered
index sets, and proves a polynomial-method slice-rank upper bound for products of affine Boolean
inner products.

1. **General Order-`k` Slice Rank (`Tensor.IsSlice`, `Tensor.IsDiagonal`, `Tensor.HasSliceRankLe`,
   `Tensor.sliceRank`)**: Defines rank-one slices along any coordinate `j : Fin k`, diagonal
   tensors, bounded slice rank `Tensor.HasSliceRankLe`, and minimum slice rank `Tensor.sliceRank`
   for `1 ≤ k` and `[Fintype A]`, together with equivalence invariance, bridges to three-tensor
   `_root_.HasSliceRankLe` and `_root_.sliceRank`, and Tao's Diagonal Slice-Rank Theorem
   (`Tensor.sliceRank_eq_card_of_isDiagonal`) for all `2 ≤ k`.
2. **Two-Tensor and Triangular Slice Rank (`HasSliceRankLe₂`, `sliceRank₂`,
   `IsLowerTriangularTensor`, `IsUpperTriangularTensor`, `IsTriangularTensor`)**: Defines slice
   rank for two-tensors `T : A → B → F`, bridges order-`2` tensors `(Fin 2 → A) → F` to
   `sliceRank₂`, and proves `sliceRank₂_eq_card_of_isTriangular` and
   `Tensor.sliceRank_two_eq_card_of_isTriangular` via row linear independence and matrix rank.
3. **Boolean Inner-Product Polynomial Slice-Rank Bound (`hasSliceRankLe₂_prod_dotProduct_add`,
   `sliceRank₂_prod_dotProduct_add_le`, `sliceRank₂_prod_dotProduct_add_right_le`)**: Bounds the
   slice rank of `(a, b) ↦ ∏ i : Fin l, (∑ j : Fin m, u a j * v b j + f i a)` by
   `∑ i ∈ Finset.range (l + 1), m.choose i` whenever `v` (or `u`) takes Boolean values in
   `{0, 1}`.
4. **Non-Vacuity and Sharpness Witnesses**: Concrete witnesses for `sliceRank₂` of lower- and
   upper-triangular `3 × 3` matrices over `ℚ` and `ZMod 5`, zero-diagonal rank drop on `Fin 2`,
   the order-`3` zero tensor with `Tensor.IsDiagonal` and `Tensor.sliceRank = 0`, and the order-`1`
   constant-`1` tensor with `Tensor.sliceRank = 1 ≠ 2`.

## Main declarations

* `Tensor.IsSlice`, `Tensor.isSlice_def`, `Tensor.isSlice_iff`
* `Tensor.IsDiagonal`, `Tensor.isDiagonal_def`, `Tensor.isDiagonal_iff`
* `Tensor.HasSliceRankLe`, `Tensor.hasSliceRankLe_def`, `Tensor.hasSliceRankLe_iff`,
  `Tensor.HasSliceRankLe.mono`, `Tensor.hasSliceRankLe_zero_iff`, `Tensor.hasSliceRankLe_card`,
  `Tensor.hasSliceRankLe_of_equiv`
* `Tensor.sliceRank`, `Tensor.sliceRank_def`, `Tensor.hasSliceRankLe_sliceRank`,
  `Tensor.sliceRank_le_iff`, `Tensor.le_sliceRank_iff`, `Tensor.sliceRank_le_card`,
  `Tensor.sliceRank_zero`, `Tensor.sliceRank_eq_of_equiv`
* `Tensor.hasSliceRankLe_three_iff`, `Tensor.sliceRank_three_eq`,
  `Tensor.HasSliceRankLe.diag_card_le`, `Tensor.sliceRank_eq_card_of_isDiagonal`
* `HasSliceRankLe₂`, `hasSliceRankLe₂_def`, `hasSliceRankLe₂_iff`, `HasSliceRankLe₂.mono`,
  `hasSliceRankLe₂_zero_iff`, `hasSliceRankLe₂_transpose`, `hasSliceRankLe₂_card_left`,
  `hasSliceRankLe₂_card_right`
* `sliceRank₂`, `sliceRank₂_def`, `hasSliceRankLe₂_sliceRank₂`, `sliceRank₂_le_iff`,
  `le_sliceRank₂_iff`, `sliceRank₂_le_card_left`, `sliceRank₂_le_card_right`, `sliceRank₂_transpose`
* `Tensor.hasSliceRankLe_two_iff`, `Tensor.sliceRank_two_eq`
* `IsLowerTriangularTensor`, `isLowerTriangularTensor_def`, `isLowerTriangularTensor_iff`,
  `isLowerTriangularTensor_iff_ne_le`, `IsUpperTriangularTensor`, `isUpperTriangularTensor_def`,
  `isUpperTriangularTensor_iff`, `isUpperTriangularTensor_iff_ne_ge`, `IsTriangularTensor`,
  `isTriangularTensor_def`, `isTriangularTensor_iff`
* `sliceRank₂_eq_card_of_isTriangular`, `Tensor.sliceRank_two_eq_card_of_isTriangular`
* `hasSliceRankLe₂_prod_dotProduct_add`, `sliceRank₂_prod_dotProduct_add_le`,
  `sliceRank₂_prod_dotProduct_add_right_le`
* `sliceRank₂_lowerTriangular_finThree_rat`, `sliceRank₂_upperTriangular_finThree_zmod5`,
  `sliceRank₂_strictLowerTriangular_finTwo_eq_one`,
  `tensor_zero_finThree_isDiagonal_and_sliceRank_zero`,
  `tensor_const_finOne_isDiagonal_and_sliceRank_one`,
  `sliceRank₂_prod_dotProduct_add_witness`
-/

@[expose] public section

/-! ### 1. General Order-`k` Tensor Slice Rank -/

namespace Tensor

/-- An order-`k` tensor `T : (Fin k → A) → F` is a *slice* if it factors as `f (x j) * g (x|_{≠ j})`
along some coordinate `j : Fin k`. -/
def IsSlice {A F : Type*} [Mul F] {k : ℕ} (T : (Fin k → A) → F) : Prop :=
  ∃ (j : Fin k) (f : A → F) (g : ({i : Fin k // i ≠ j} → A) → F),
    ∀ x : Fin k → A, T x = f (x j) * g (fun i ↦ x i.1)

/-- Definitional unfolding of `Tensor.IsSlice`. -/
theorem isSlice_def {A F : Type*} [Mul F] {k : ℕ} (T : (Fin k → A) → F) :
    IsSlice T =
      (∃ (j : Fin k) (f : A → F) (g : ({i : Fin k // i ≠ j} → A) → F),
        ∀ x : Fin k → A, T x = f (x j) * g (fun i ↦ x i.1)) :=
  rfl

/-- Existential characterization of `Tensor.IsSlice`. -/
@[simp, grind =]
theorem isSlice_iff {A F : Type*} [Mul F] {k : ℕ} (T : (Fin k → A) → F) :
    IsSlice T ↔
      ∃ (j : Fin k) (f : A → F) (g : ({i : Fin k // i ≠ j} → A) → F),
        ∀ x : Fin k → A, T x = f (x j) * g (fun i ↦ x i.1) :=
  Iff.rfl

private lemma IsSlice.comp_equiv {A B F : Type*} [Mul F] {k : ℕ} (e : A ≃ B)
    {s : (Fin k → B) → F} (hs : IsSlice s) :
    IsSlice (fun x : Fin k → A ↦ s (e ∘ x)) := by
  rcases hs with ⟨j, f, g, hs⟩
  exact ⟨j, f ∘ e, fun y ↦ g (fun i ↦ e (y i)), fun x ↦ hs (e ∘ x)⟩

/-- An order-`k` tensor `T : (Fin k → A) → F` is *diagonal* if `T x ≠ 0` implies all coordinates
`x i` are equal. -/
def IsDiagonal {A F : Type*} [Zero F] {k : ℕ} (T : (Fin k → A) → F) : Prop :=
  ∀ x : Fin k → A, T x ≠ 0 → ∀ i j : Fin k, x i = x j

/-- Definitional unfolding of `Tensor.IsDiagonal`. -/
theorem isDiagonal_def {A F : Type*} [Zero F] {k : ℕ} (T : (Fin k → A) → F) :
    IsDiagonal T = (∀ x : Fin k → A, T x ≠ 0 → ∀ i j : Fin k, x i = x j) :=
  rfl

/-- Characterization of `Tensor.IsDiagonal`. -/
@[simp, grind =]
theorem isDiagonal_iff {A F : Type*} [Zero F] {k : ℕ} (T : (Fin k → A) → F) :
    IsDiagonal T ↔ ∀ x : Fin k → A, T x ≠ 0 → ∀ i j : Fin k, x i = x j :=
  Iff.rfl

/-- An order-`k` tensor `T : (Fin k → A) → F` has *slice rank at most `r`* if it is a sum of
`m ≤ r` slices. -/
def HasSliceRankLe {A F : Type*} [CommSemiring F] {k : ℕ}
    (T : (Fin k → A) → F) (r : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ r ∧ ∃ s : Fin m → (Fin k → A) → F,
    (∀ a, IsSlice (s a)) ∧ ∀ x, T x = ∑ a : Fin m, s a x

/-- Definitional unfolding of `Tensor.HasSliceRankLe`. -/
theorem hasSliceRankLe_def {A F : Type*} [CommSemiring F] {k : ℕ}
    (T : (Fin k → A) → F) (r : ℕ) :
    HasSliceRankLe T r =
      (∃ m : ℕ, m ≤ r ∧ ∃ s : Fin m → (Fin k → A) → F,
        (∀ a, IsSlice (s a)) ∧ ∀ x, T x = ∑ a : Fin m, s a x) :=
  rfl

/-- Existential characterization of `Tensor.HasSliceRankLe`. -/
@[simp, grind =]
theorem hasSliceRankLe_iff {A F : Type*} [CommSemiring F] {k : ℕ}
    (T : (Fin k → A) → F) (r : ℕ) :
    HasSliceRankLe T r ↔
      ∃ m : ℕ, m ≤ r ∧ ∃ s : Fin m → (Fin k → A) → F,
        (∀ a, IsSlice (s a)) ∧ ∀ x, T x = ∑ a : Fin m, s a x :=
  Iff.rfl

/-- Monotonicity of `Tensor.HasSliceRankLe` in the upper bound `r`. -/
theorem HasSliceRankLe.mono {A F : Type*} [CommSemiring F] {k : ℕ}
    {T : (Fin k → A) → F} {r s : ℕ} (h : HasSliceRankLe T r) (hrs : r ≤ s) :
    HasSliceRankLe T s := by
  rcases h with ⟨m, hm, rest⟩
  exact ⟨m, hm.trans hrs, rest⟩

/-- An order-`k` tensor has slice rank at most `0` if and only if it is identically zero. -/
theorem hasSliceRankLe_zero_iff {A F : Type*} [CommSemiring F] {k : ℕ}
    (T : (Fin k → A) → F) : HasSliceRankLe T 0 ↔ T = 0 := by
  rw [hasSliceRankLe_def]
  constructor
  · rintro ⟨m, hm, s, _, hT⟩
    have hm0 : m = 0 := by omega
    subst hm0
    funext x
    simpa using hT x
  · intro h0
    subst h0
    exact ⟨0, le_rfl, Fin.elim0, fun a ↦ Fin.elim0 a, fun _ ↦ by simp⟩

private lemma hasSliceRankLe_add {A F : Type*} [CommSemiring F] {k : ℕ}
    {T₁ T₂ : (Fin k → A) → F} {r₁ r₂ : ℕ}
    (h₁ : HasSliceRankLe T₁ r₁) (h₂ : HasSliceRankLe T₂ r₂) :
    HasSliceRankLe (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨m₁, hm₁, s₁, hs₁, hT₁⟩
  rcases h₂ with ⟨m₂, hm₂, s₂, hs₂, hT₂⟩
  refine ⟨m₁ + m₂, Nat.add_le_add hm₁ hm₂, Fin.addCases s₁ s₂,
    Fin.addCases (motive := fun i ↦ IsSlice (Fin.addCases s₁ s₂ i))
      (fun i ↦ by simpa using hs₁ i) (fun j ↦ by simpa using hs₂ j), fun x ↦ ?_⟩
  simp [hT₁ x, hT₂ x, Fin.sum_univ_add]

private lemma hasSliceRankLe_finset_sum {A F ι : Type*} [CommSemiring F] {k : ℕ}
    (I : Finset ι) (S : ι → (Fin k → A) → F) (hS : ∀ i ∈ I, HasSliceRankLe (S i) 1) :
    HasSliceRankLe (fun x ↦ ∑ i ∈ I, S i x) I.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty]
    exact (hasSliceRankLe_zero_iff _).mpr rfl
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, add_comm]
    have hsum : (fun x ↦ ∑ i ∈ insert a s, S i x) = S a + (fun x ↦ ∑ i ∈ s, S i x) := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact hasSliceRankLe_add (hS a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

private lemma hasSliceRankLe_of_isSlice {A F : Type*} [CommSemiring F] {k : ℕ}
    {s : (Fin k → A) → F} (hs : IsSlice s) : HasSliceRankLe s 1 :=
  ⟨1, le_rfl, fun _ ↦ s, fun _ ↦ hs, fun x ↦ by simp⟩

/-- Every order-`k` tensor with `1 ≤ k` over a finite index type `A` has slice rank at most
`Fintype.card A`. -/
theorem hasSliceRankLe_card {A F : Type*} [CommSemiring F] [Fintype A] {k : ℕ}
    (hk : 1 ≤ k) (T : (Fin k → A) → F) :
    HasSliceRankLe T (Fintype.card A) := by
  classical
  let j₀ : Fin k := ⟨0, hk⟩
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let s : Fin (Fintype.card A) → (Fin k → A) → F := fun a x ↦
    (if x j₀ = e a then (1 : F) else 0) * T (fun i ↦ if h : i = j₀ then e a else x i)
  refine ⟨Fintype.card A, le_rfl, s, fun a ↦ ?_, fun x ↦ ?_⟩
  · refine ⟨j₀, (fun u ↦ if u = e a then (1 : F) else 0),
      (fun y ↦ T (fun i ↦ if h : i = j₀ then e a else y ⟨i, h⟩)), fun x ↦ rfl⟩
  · rw [Finset.sum_eq_single (e.symm (x j₀))]
    · simp only [s, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      congr 1
      ext i
      split_ifs with h
      · rw [h]
      · rfl
    · intro a _ hne
      have hne' : x j₀ ≠ e a := fun h ↦ hne (e.symm_apply_eq.mpr h).symm
      simp [s, hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Slice-rank upper bounds are preserved under pullback along equivalences of the index type. -/
theorem hasSliceRankLe_of_equiv {A B F : Type*} [CommSemiring F] {k : ℕ}
    (e : A ≃ B) {T : (Fin k → B) → F} {r : ℕ} (h : HasSliceRankLe T r) :
    HasSliceRankLe (fun x : Fin k → A ↦ T (e ∘ x)) r := by
  rcases h with ⟨m, hm, s, hs, hT⟩
  exact ⟨m, hm, fun a x ↦ s a (e ∘ x), fun a ↦ (hs a).comp_equiv e, fun x ↦ hT (e ∘ x)⟩

/-- **Minimum Slice Rank** of an order-`k` tensor `T : (Fin k → A) → F` (`1 ≤ k`, `[Fintype A]`). -/
noncomputable def sliceRank {A F : Type*} [CommSemiring F] [Fintype A] {k : ℕ}
    (hk : 1 ≤ k) (T : (Fin k → A) → F) : ℕ :=
  @Nat.find _ (Classical.decPred _) ⟨Fintype.card A, hasSliceRankLe_card hk T⟩

/-- Definitional expansion of `Tensor.sliceRank`. -/
theorem sliceRank_def {A F : Type*} [CommSemiring F] [Fintype A] {k : ℕ}
    (hk : 1 ≤ k) (T : (Fin k → A) → F) :
    sliceRank hk T =
      @Nat.find _ (Classical.decPred _) ⟨Fintype.card A, hasSliceRankLe_card hk T⟩ :=
  rfl

/-- Every finite order-`k` tensor admits a slice decomposition of size `Tensor.sliceRank hk T`. -/
theorem hasSliceRankLe_sliceRank {A F : Type*} [CommSemiring F] [Fintype A] {k : ℕ}
    (hk : 1 ≤ k) (T : (Fin k → A) → F) :
    HasSliceRankLe T (sliceRank hk T) :=
  @Nat.find_spec _ (Classical.decPred _) ⟨Fintype.card A, hasSliceRankLe_card hk T⟩

/-- Upper-bound characterization of `Tensor.sliceRank`. -/
@[simp, grind =]
theorem sliceRank_le_iff {A F : Type*} [CommSemiring F] [Fintype A] {k : ℕ}
    (hk : 1 ≤ k) (T : (Fin k → A) → F) (r : ℕ) :
    sliceRank hk T ≤ r ↔ HasSliceRankLe T r :=
  ⟨fun hle ↦ (hasSliceRankLe_sliceRank hk T).mono hle,
    fun hr ↦ @Nat.find_min' _ (Classical.decPred _) ⟨Fintype.card A, hasSliceRankLe_card hk T⟩ r
      hr⟩

/-- Lower-bound characterization of `Tensor.sliceRank`. -/
theorem le_sliceRank_iff {A F : Type*} [CommSemiring F] [Fintype A] {k : ℕ}
    (hk : 1 ≤ k) (T : (Fin k → A) → F) (r : ℕ) :
    r ≤ sliceRank hk T ↔ ∀ s < r, ¬ HasSliceRankLe T s := by
  classical
  simpa only [sliceRank_def] using
    @Nat.le_find_iff (HasSliceRankLe T) (Classical.decPred _)
      ⟨Fintype.card A, hasSliceRankLe_card hk T⟩ r

/-- The slice rank of an order-`k` tensor on `A` (`1 ≤ k`) is at most `Fintype.card A`. -/
theorem sliceRank_le_card {A F : Type*} [CommSemiring F] [Fintype A] {k : ℕ}
    (hk : 1 ≤ k) (T : (Fin k → A) → F) :
    sliceRank hk T ≤ Fintype.card A :=
  (sliceRank_le_iff hk T _).mpr (hasSliceRankLe_card hk T)

/-- The zero order-`k` tensor has slice rank `0`. -/
@[simp]
theorem sliceRank_zero {A F : Type*} [CommSemiring F] [Fintype A] {k : ℕ}
    (hk : 1 ≤ k) :
    sliceRank hk (0 : (Fin k → A) → F) = 0 :=
  Nat.eq_zero_of_le_zero ((sliceRank_le_iff hk _ 0).mpr ((hasSliceRankLe_zero_iff _).mpr rfl))

/-- Pulling back an order-`k` tensor along an equivalence of index types preserves
`Tensor.sliceRank`. -/
theorem sliceRank_eq_of_equiv {A B F : Type*} [CommSemiring F] [Fintype A] [Fintype B]
    {k : ℕ} (hk : 1 ≤ k) (e : A ≃ B) (T : (Fin k → B) → F) :
    sliceRank hk (fun x : Fin k → A ↦ T (e ∘ x)) = sliceRank hk T := by
  apply le_antisymm
  · exact (sliceRank_le_iff hk _ _).mpr (hasSliceRankLe_of_equiv e (hasSliceRankLe_sliceRank hk T))
  · have hfun : (fun y : Fin k → B ↦ T (e ∘ e.symm ∘ y)) = T := by
      ext y
      simp [Function.comp_def]
    have h1 := hasSliceRankLe_of_equiv e.symm
      (hasSliceRankLe_sliceRank hk (fun x : Fin k → A ↦ T (e ∘ x)))
    rw [hfun] at h1
    exact (sliceRank_le_iff hk T _).mpr h1

private lemma rootHasSliceRankLe_add {A F : Type*} [CommSemiring F]
    {T₁ T₂ : A → A → A → F} {r₁ r₂ : ℕ}
    (h₁ : _root_.HasSliceRankLe T₁ r₁) (h₂ : _root_.HasSliceRankLe T₂ r₂) :
    _root_.HasSliceRankLe (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨a₁, b₁, c₁, hle₁, f₁, g₁, p₁, q₁, u₁, v₁, hT₁⟩
  rcases h₂ with ⟨a₂, b₂, c₂, hle₂, f₂, g₂, p₂, q₂, u₂, v₂, hT₂⟩
  refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by omega,
    Fin.addCases f₁ f₂, Fin.addCases g₁ g₂,
    Fin.addCases p₁ p₂, Fin.addCases q₁ q₂,
    Fin.addCases u₁ u₂, Fin.addCases v₁ v₂, fun x y z ↦ ?_⟩
  simp only [Pi.add_apply, hT₁ x y z, hT₂ x y z, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]
  ring

private lemma rootHasSliceRankLe_finset_sum {A F ι : Type*} [CommSemiring F]
    (I : Finset ι) (S : ι → A → A → A → F)
    (hS : ∀ i ∈ I, _root_.HasSliceRankLe (S i) 1) :
    _root_.HasSliceRankLe (fun x y z ↦ ∑ i ∈ I, S i x y z) I.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, 0, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun _ _ _ ↦ by simp⟩
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, add_comm]
    have hsum : (fun x y z ↦ ∑ i ∈ insert a s, S i x y z) =
        S a + (fun x y z ↦ ∑ i ∈ s, S i x y z) := by
      ext x y z
      exact Finset.sum_insert ha
    rw [hsum]
    exact rootHasSliceRankLe_add (hS a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

private lemma fin3_eq_vec {A : Type*} (x : Fin 3 → A) : ![x 0, x 1, x 2] = x := by
  ext i
  fin_cases i <;> rfl

/-- Bridge between general order-`3` slice-rank bounds (`Tensor.HasSliceRankLe`) and three-tensor
slice-rank bounds (`_root_.HasSliceRankLe`). -/
theorem hasSliceRankLe_three_iff {A F : Type*} [CommSemiring F]
    (T : (Fin 3 → A) → F) (r : ℕ) :
    HasSliceRankLe T r ↔ _root_.HasSliceRankLe (fun x y z : A ↦ T ![x, y, z]) r := by
  constructor
  · rintro ⟨m, hm, s, hs, hT⟩
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin m)),
        _root_.HasSliceRankLe (fun x y z : A ↦ s a ![x, y, z]) 1 := by
      intro a _
      rcases hs a with ⟨j, f, g, hsa⟩
      fin_cases j
      · refine ⟨1, 0, 0, le_rfl, (fun _ ↦ f),
          (fun _ y z ↦ g (fun i ↦ if i.1 = 1 then y else z)),
          Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun x y z ↦ ?_⟩
        simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, hsa ![x, y, z]]
        congr 1
        refine congrArg g (funext fun i ↦ ?_)
        rcases i with ⟨i, hi⟩
        fin_cases i
        · exact absurd rfl hi
        · rfl
        · rfl
      · refine ⟨0, 1, 0, le_rfl, Fin.elim0, Fin.elim0, (fun _ ↦ f),
          (fun _ x z ↦ g (fun i ↦ if i.1 = 0 then x else z)),
          Fin.elim0, Fin.elim0, fun x y z ↦ ?_⟩
        simp only [Fin.sum_univ_one, Fin.sum_univ_zero, zero_add, add_zero, hsa ![x, y, z]]
        congr 1
        refine congrArg g (funext fun i ↦ ?_)
        rcases i with ⟨i, hi⟩
        fin_cases i
        · rfl
        · exact absurd rfl hi
        · rfl
      · refine ⟨0, 0, 1, le_rfl, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
          (fun _ ↦ f), (fun _ x y ↦ g (fun i ↦ if i.1 = 0 then x else y)), fun x y z ↦ ?_⟩
        simp only [Fin.sum_univ_one, Fin.sum_univ_zero, zero_add, hsa ![x, y, z]]
        congr 1
        refine congrArg g (funext fun i ↦ ?_)
        rcases i with ⟨i, hi⟩
        fin_cases i
        · rfl
        · rfl
        · exact absurd rfl hi
    have hsum := rootHasSliceRankLe_finset_sum Finset.univ (fun a x y z ↦ s a ![x, y, z]) h1
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have hfun : (fun x y z : A ↦ T ![x, y, z]) =
        fun x y z ↦ ∑ a ∈ (Finset.univ : Finset (Fin m)), s a ![x, y, z] := by
      ext x y z
      exact hT ![x, y, z]
    exact hfun ▸ hsum.mono hm
  · rintro ⟨r₁, r₂, r₃, hle, f₁, g₁, f₂, g₂, f₃, g₃, hT⟩
    have hT' : T =
        (fun x : Fin 3 → A ↦ ∑ a : Fin r₁, f₁ a (x 0) * g₁ a (x 1) (x 2)) +
        ((fun x : Fin 3 → A ↦ ∑ b : Fin r₂, f₂ b (x 1) * g₂ b (x 0) (x 2)) +
         (fun x : Fin 3 → A ↦ ∑ c : Fin r₃, f₃ c (x 2) * g₃ c (x 0) (x 1))) := by
      ext x
      have h0 : T x = T ![x 0, x 1, x 2] := congrArg T (fin3_eq_vec x).symm
      have hT0 := hT (x 0) (x 1) (x 2)
      dsimp only at hT0
      rw [h0, hT0]
      simp [add_assoc]
    rw [hT']
    have hs1 : HasSliceRankLe (fun x : Fin 3 → A ↦ ∑ a : Fin r₁, f₁ a (x 0) * g₁ a (x 1) (x 2))
        r₁ := by
      simpa using hasSliceRankLe_finset_sum (Finset.univ : Finset (Fin r₁))
        (fun a x ↦ f₁ a (x 0) * g₁ a (x 1) (x 2)) fun a _ ↦
          hasSliceRankLe_of_isSlice ⟨0, f₁ a,
            (fun (u : {i : Fin 3 // i ≠ 0} → A) ↦ g₁ a (u ⟨1, by decide⟩) (u ⟨2, by decide⟩)),
            fun _ ↦ rfl⟩
    have hs2 : HasSliceRankLe (fun x : Fin 3 → A ↦ ∑ b : Fin r₂, f₂ b (x 1) * g₂ b (x 0) (x 2))
        r₂ := by
      simpa using hasSliceRankLe_finset_sum (Finset.univ : Finset (Fin r₂))
        (fun b x ↦ f₂ b (x 1) * g₂ b (x 0) (x 2)) fun b _ ↦
          hasSliceRankLe_of_isSlice ⟨1, f₂ b,
            (fun (u : {i : Fin 3 // i ≠ 1} → A) ↦ g₂ b (u ⟨0, by decide⟩) (u ⟨2, by decide⟩)),
            fun _ ↦ rfl⟩
    have hs3 : HasSliceRankLe (fun x : Fin 3 → A ↦ ∑ c : Fin r₃, f₃ c (x 2) * g₃ c (x 0) (x 1))
        r₃ := by
      simpa using hasSliceRankLe_finset_sum (Finset.univ : Finset (Fin r₃))
        (fun c x ↦ f₃ c (x 2) * g₃ c (x 0) (x 1)) fun c _ ↦
          hasSliceRankLe_of_isSlice ⟨2, f₃ c,
            (fun (u : {i : Fin 3 // i ≠ 2} → A) ↦ g₃ c (u ⟨0, by decide⟩) (u ⟨1, by decide⟩)),
            fun _ ↦ rfl⟩
    exact (hasSliceRankLe_add hs1 (hasSliceRankLe_add hs2 hs3)).mono (by omega)

/-- Equality between order-`3` `Tensor.sliceRank` and three-tensor `_root_.sliceRank`. -/
theorem sliceRank_three_eq {A F : Type*} [CommSemiring F] [Fintype A]
    (T : (Fin 3 → A) → F) :
    sliceRank (by decide : 1 ≤ 3) T = _root_.sliceRank (fun x y z : A ↦ T ![x, y, z]) := by
  apply le_antisymm
  · exact (sliceRank_le_iff _ T _).mpr
      ((hasSliceRankLe_three_iff T _).mpr (_root_.hasSliceRankLe_sliceRank _))
  · exact (_root_.sliceRank_le_iff _ _).mpr
      ((hasSliceRankLe_three_iff T _).mp (hasSliceRankLe_sliceRank _ T))

end Tensor

/-! ### 2. Two-Tensor Slice Rank and Matrix Rank Bridge -/

section TwoTensor

/-- A two-tensor `T : A → B → F` over a commutative semiring `F` has *slice rank at most `r`*
if it can be written as a sum of `m ≤ r` outer products `f a u * g a v`. -/
def HasSliceRankLe₂ {A B F : Type*} [CommSemiring F] (T : A → B → F) (r : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ r ∧ ∃ (f : Fin m → A → F) (g : Fin m → B → F),
    ∀ u v, T u v = ∑ a : Fin m, f a u * g a v

/-- Definitional unfolding of `HasSliceRankLe₂`. -/
theorem hasSliceRankLe₂_def {A B F : Type*} [CommSemiring F] (T : A → B → F) (r : ℕ) :
    HasSliceRankLe₂ T r =
      (∃ m : ℕ, m ≤ r ∧ ∃ (f : Fin m → A → F) (g : Fin m → B → F),
        ∀ u v, T u v = ∑ a : Fin m, f a u * g a v) :=
  rfl

/-- Existential characterization of `HasSliceRankLe₂`. -/
@[simp, grind =]
theorem hasSliceRankLe₂_iff {A B F : Type*} [CommSemiring F] (T : A → B → F) (r : ℕ) :
    HasSliceRankLe₂ T r ↔
      ∃ m : ℕ, m ≤ r ∧ ∃ (f : Fin m → A → F) (g : Fin m → B → F),
        ∀ u v, T u v = ∑ a : Fin m, f a u * g a v :=
  Iff.rfl

/-- Monotonicity of `HasSliceRankLe₂` in the upper bound `r`. -/
theorem HasSliceRankLe₂.mono {A B F : Type*} [CommSemiring F]
    {T : A → B → F} {r s : ℕ} (h : HasSliceRankLe₂ T r) (hrs : r ≤ s) :
    HasSliceRankLe₂ T s := by
  rcases h with ⟨m, hm, rest⟩
  exact ⟨m, hm.trans hrs, rest⟩

/-- A two-tensor has slice rank at most `0` if and only if it is identically zero. -/
theorem hasSliceRankLe₂_zero_iff {A B F : Type*} [CommSemiring F] (T : A → B → F) :
    HasSliceRankLe₂ T 0 ↔ T = 0 := by
  rw [hasSliceRankLe₂_def]
  constructor
  · rintro ⟨m, hm, f, g, hT⟩
    have hm0 : m = 0 := by omega
    subst hm0
    funext u v
    simpa using hT u v
  · intro h0
    subst h0
    exact ⟨0, le_rfl, Fin.elim0, Fin.elim0, fun _ _ ↦ by simp⟩

private lemma hasSliceRankLe₂_add {A B F : Type*} [CommSemiring F]
    {T₁ T₂ : A → B → F} {r₁ r₂ : ℕ}
    (h₁ : HasSliceRankLe₂ T₁ r₁) (h₂ : HasSliceRankLe₂ T₂ r₂) :
    HasSliceRankLe₂ (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨m₁, hm₁, f₁, g₁, hT₁⟩
  rcases h₂ with ⟨m₂, hm₂, f₂, g₂, hT₂⟩
  refine ⟨m₁ + m₂, Nat.add_le_add hm₁ hm₂, Fin.addCases f₁ f₂, Fin.addCases g₁ g₂, fun u v ↦ ?_⟩
  simp [hT₁ u v, hT₂ u v, Fin.sum_univ_add]

private lemma hasSliceRankLe₂_finset_sum {A B F ι : Type*} [CommSemiring F]
    (I : Finset ι) (S : ι → A → B → F) (hS : ∀ i ∈ I, HasSliceRankLe₂ (S i) 1) :
    HasSliceRankLe₂ (fun u v ↦ ∑ i ∈ I, S i u v) I.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty]
    exact (hasSliceRankLe₂_zero_iff _).mpr rfl
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, add_comm]
    have hsum : (fun u v ↦ ∑ i ∈ insert a s, S i u v) = S a + (fun u v ↦ ∑ i ∈ s, S i u v) := by
      ext u v
      exact Finset.sum_insert ha
    rw [hsum]
    exact hasSliceRankLe₂_add (hS a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

private lemma hasSliceRankLe₂_transpose_imp {A B F : Type*} [CommSemiring F]
    {T : A → B → F} {r : ℕ} (h : HasSliceRankLe₂ T r) :
    HasSliceRankLe₂ (fun v u ↦ T u v) r := by
  rcases h with ⟨m, hm, f, g, hT⟩
  exact ⟨m, hm, g, f, fun v u ↦ by simpa only [mul_comm] using hT u v⟩

/-- Transposition invariance for `HasSliceRankLe₂`. -/
theorem hasSliceRankLe₂_transpose {A B F : Type*} [CommSemiring F]
    (T : A → B → F) (r : ℕ) :
    HasSliceRankLe₂ (fun v u ↦ T u v) r ↔ HasSliceRankLe₂ T r :=
  ⟨fun h ↦ hasSliceRankLe₂_transpose_imp h, fun h ↦ hasSliceRankLe₂_transpose_imp h⟩

/-- Every two-tensor `T : A → B → F` with `[Fintype A]` has slice rank at most `Fintype.card A`. -/
theorem hasSliceRankLe₂_card_left {A B F : Type*} [CommSemiring F] [Fintype A]
    (T : A → B → F) : HasSliceRankLe₂ T (Fintype.card A) := by
  classical
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨Fintype.card A, le_rfl, (fun a u ↦ if e a = u then 1 else 0),
    (fun a v ↦ T (e a) v), fun u v ↦ ?_⟩
  rw [Finset.sum_eq_single (e.symm u)]
  · simp
  · intro a _ hne
    have hne' : e a ≠ u := fun h ↦ hne (by subst h; simp)
    simp [hne']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Every two-tensor `T : A → B → F` with `[Fintype B]` has slice rank at most `Fintype.card B`. -/
theorem hasSliceRankLe₂_card_right {A B F : Type*} [CommSemiring F] [Fintype B]
    (T : A → B → F) : HasSliceRankLe₂ T (Fintype.card B) :=
  (hasSliceRankLe₂_transpose T _).mp (hasSliceRankLe₂_card_left (fun v u ↦ T u v))

/-- **Minimum Two-Tensor Slice Rank**: for `T : A → B → F` over a commutative semiring `F` with
`[Fintype A]`, the least `r : ℕ` such that `HasSliceRankLe₂ T r`. -/
noncomputable def sliceRank₂ {A B F : Type*} [CommSemiring F] [Fintype A]
    (T : A → B → F) : ℕ :=
  @Nat.find _ (Classical.decPred _) ⟨Fintype.card A, hasSliceRankLe₂_card_left T⟩

/-- Definitional expansion of `sliceRank₂`. -/
theorem sliceRank₂_def {A B F : Type*} [CommSemiring F] [Fintype A]
    (T : A → B → F) :
    sliceRank₂ T =
      @Nat.find _ (Classical.decPred _) ⟨Fintype.card A, hasSliceRankLe₂_card_left T⟩ :=
  rfl

/-- Every finite two-tensor admits an outer-product decomposition of size `sliceRank₂ T`. -/
theorem hasSliceRankLe₂_sliceRank₂ {A B F : Type*} [CommSemiring F] [Fintype A]
    (T : A → B → F) : HasSliceRankLe₂ T (sliceRank₂ T) :=
  @Nat.find_spec _ (Classical.decPred _) ⟨Fintype.card A, hasSliceRankLe₂_card_left T⟩

/-- Upper-bound characterization of `sliceRank₂`. -/
@[simp, grind =]
theorem sliceRank₂_le_iff {A B F : Type*} [CommSemiring F] [Fintype A]
    (T : A → B → F) (r : ℕ) :
    sliceRank₂ T ≤ r ↔ HasSliceRankLe₂ T r :=
  ⟨fun hle ↦ (hasSliceRankLe₂_sliceRank₂ T).mono hle,
    fun hr ↦ @Nat.find_min' _ (Classical.decPred _) ⟨Fintype.card A, hasSliceRankLe₂_card_left T⟩
      r hr⟩

/-- Lower-bound characterization of `sliceRank₂`. -/
theorem le_sliceRank₂_iff {A B F : Type*} [CommSemiring F] [Fintype A]
    (T : A → B → F) (r : ℕ) :
    r ≤ sliceRank₂ T ↔ ∀ s < r, ¬ HasSliceRankLe₂ T s := by
  classical
  simpa only [sliceRank₂_def] using
    @Nat.le_find_iff (HasSliceRankLe₂ T) (Classical.decPred _)
      ⟨Fintype.card A, hasSliceRankLe₂_card_left T⟩ r

/-- The two-tensor slice rank of `T : A → B → F` is at most `Fintype.card A`. -/
theorem sliceRank₂_le_card_left {A B F : Type*} [CommSemiring F] [Fintype A]
    (T : A → B → F) : sliceRank₂ T ≤ Fintype.card A :=
  (sliceRank₂_le_iff T _).mpr (hasSliceRankLe₂_card_left T)

/-- The two-tensor slice rank of `T : A → B → F` is at most `Fintype.card B`. -/
theorem sliceRank₂_le_card_right {A B F : Type*} [CommSemiring F] [Fintype A] [Fintype B]
    (T : A → B → F) : sliceRank₂ T ≤ Fintype.card B :=
  (sliceRank₂_le_iff T _).mpr (hasSliceRankLe₂_card_right T)

/-- The zero two-tensor has `sliceRank₂ = 0`. -/
@[simp]
theorem sliceRank₂_zero {A B F : Type*} [CommSemiring F] [Fintype A] :
    sliceRank₂ (0 : A → B → F) = 0 :=
  Nat.eq_zero_of_le_zero ((sliceRank₂_le_iff _ 0).mpr ((hasSliceRankLe₂_zero_iff _).mpr rfl))

/-- Transposing a two-tensor preserves `sliceRank₂`. -/
theorem sliceRank₂_transpose {A B F : Type*} [CommSemiring F] [Fintype A] [Fintype B]
    (T : A → B → F) : sliceRank₂ (fun v u ↦ T u v) = sliceRank₂ T := by
  apply le_antisymm
  · rw [sliceRank₂_le_iff, hasSliceRankLe₂_transpose]
    exact hasSliceRankLe₂_sliceRank₂ T
  · rw [sliceRank₂_le_iff, ← hasSliceRankLe₂_transpose T]
    exact hasSliceRankLe₂_sliceRank₂ (fun v u ↦ T u v)

private lemma fin2_eq_vec {A : Type*} (x : Fin 2 → A) : ![x 0, x 1] = x := by
  ext i
  fin_cases i <;> rfl

/-- Bridge between general order-`2` slice-rank bounds (`Tensor.HasSliceRankLe`) and two-tensor
slice-rank bounds (`HasSliceRankLe₂`). -/
theorem Tensor.hasSliceRankLe_two_iff {A F : Type*} [CommSemiring F]
    (T : (Fin 2 → A) → F) (r : ℕ) :
    Tensor.HasSliceRankLe T r ↔ HasSliceRankLe₂ (fun u v : A ↦ T ![u, v]) r := by
  constructor
  · rintro ⟨m, hm, s, hs, hT⟩
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin m)),
        HasSliceRankLe₂ (fun u v : A ↦ s a ![u, v]) 1 := by
      intro a _
      rcases hs a with ⟨j, f, g, hsa⟩
      fin_cases j
      · refine ⟨1, le_rfl, (fun _ ↦ f),
          (fun _ v ↦ g (fun _ : {i : Fin 2 // i ≠ 0} ↦ v)), fun u v ↦ ?_⟩
        simp only [Fin.sum_univ_one, hsa ![u, v]]
        congr 1
        refine congrArg g (funext fun i ↦ ?_)
        rcases i with ⟨i, hi⟩
        fin_cases i
        · exact absurd rfl hi
        · rfl
      · refine ⟨1, le_rfl, (fun _ u ↦ g (fun _ : {i : Fin 2 // i ≠ 1} ↦ u)),
          (fun _ ↦ f), fun u v ↦ ?_⟩
        simp only [Fin.sum_univ_one, hsa ![u, v], mul_comm]
        congr 1
        refine congrArg g (funext fun i ↦ ?_)
        rcases i with ⟨i, hi⟩
        fin_cases i
        · rfl
        · exact absurd rfl hi
    have hsum := hasSliceRankLe₂_finset_sum Finset.univ (fun a u v ↦ s a ![u, v]) h1
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have hfun : (fun u v : A ↦ T ![u, v]) =
        fun u v ↦ ∑ a ∈ (Finset.univ : Finset (Fin m)), s a ![u, v] := by
      ext u v
      exact hT ![u, v]
    exact hfun ▸ hsum.mono hm
  · rintro ⟨m, hm, f, g, hT⟩
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin m)),
        Tensor.HasSliceRankLe (fun x : Fin 2 → A ↦ f a (x 0) * g a (x 1)) 1 := by
      intro a _
      exact Tensor.hasSliceRankLe_of_isSlice
        ⟨0, f a, (fun y : {i : Fin 2 // i ≠ 0} → A ↦ g a (y ⟨1, by decide⟩)), fun _ ↦ rfl⟩
    have hsum := Tensor.hasSliceRankLe_finset_sum Finset.univ
      (fun a (x : Fin 2 → A) ↦ f a (x 0) * g a (x 1)) h1
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have hfun : T = fun x : Fin 2 → A ↦
        ∑ a ∈ (Finset.univ : Finset (Fin m)), f a (x 0) * g a (x 1) := by
      ext x
      have h0 : T x = T ![x 0, x 1] := congrArg T (fin2_eq_vec x).symm
      exact h0.trans (hT (x 0) (x 1))
    exact hfun ▸ hsum.mono hm

/-- Equality between order-`2` `Tensor.sliceRank` and `sliceRank₂`. -/
theorem Tensor.sliceRank_two_eq {A F : Type*} [CommSemiring F] [Fintype A]
    (T : (Fin 2 → A) → F) :
    Tensor.sliceRank (by decide : 1 ≤ 2) T = sliceRank₂ (fun u v : A ↦ T ![u, v]) := by
  apply le_antisymm
  · exact (Tensor.sliceRank_le_iff _ T _).mpr
      ((Tensor.hasSliceRankLe_two_iff T _).mpr (hasSliceRankLe₂_sliceRank₂ _))
  · exact (sliceRank₂_le_iff _ _).mpr
      ((Tensor.hasSliceRankLe_two_iff T _).mp (Tensor.hasSliceRankLe_sliceRank _ T))

private lemma matrix_rank_add_le {A B F : Type*} [Field F] [Fintype B]
    (M N : Matrix A B F) : (M + N).rank ≤ M.rank + N.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hle : LinearMap.range (M.mulVecLin + N.mulVecLin) ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

private lemma matrix_rank_sum_le {A B F α : Type*} [Field F] [Fintype B]
    (s : Finset α) (M : α → Matrix A B F) :
    (∑ a ∈ s, M a).rank ≤ ∑ a ∈ s, (M a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le (M a) (∑ b ∈ s, M b)).trans (Nat.add_le_add_left ih _)

private lemma matrix_rank_le_of_hasSliceRankLe₂ {A B F : Type*} [Field F] [Fintype B]
    {T : A → B → F} {r : ℕ} (h : HasSliceRankLe₂ T r) :
    (Matrix.of T).rank ≤ r := by
  rcases h with ⟨m, hm, f, g, hT⟩
  have hM : Matrix.of T = ∑ a : Fin m, Matrix.vecMulVec (f a) (g a) := by
    ext u v
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, hT u v]
  rw [hM]
  refine (matrix_rank_sum_le Finset.univ (fun a ↦ Matrix.vecMulVec (f a) (g a))).trans ?_
  have h1 : ∑ a : Fin m, (Matrix.vecMulVec (f a) (g a)).rank ≤ ∑ _a : Fin m, 1 :=
    Finset.sum_le_sum fun a _ ↦ Matrix.rank_vecMulVec_le (f a) (g a)
  exact h1.trans (by simpa using hm)

end TwoTensor

/-! ### 3. Tao's Diagonal Slice-Rank Theorem for Order `k ≥ 2` -/

namespace Tensor

private lemma exists_mem_support_card_ge_finrank {A F : Type*} [Field F] [Fintype A]
    [DecidableEq F] (V : Submodule F (A → F)) :
    ∃ c ∈ V, Module.finrank F V ≤ (Finset.univ.filter fun x : A ↦ c x ≠ 0).card := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ c ∈ V, (Finset.univ.filter fun x : A ↦ c x ≠ 0).card = k
  have hP0 : P 0 := ⟨0, V.zero_mem, by simp⟩
  let k₀ : ℕ := Nat.findGreatest P (Fintype.card A)
  have hk₀ : P k₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  rcases hk₀ with ⟨c, hcV, hc_card⟩
  have hc_max : ∀ c' ∈ V, (Finset.univ.filter fun x : A ↦ c' x ≠ 0).card ≤ k₀ := fun c' hc' ↦
    Nat.le_findGreatest ((Finset.card_filter_le _ _).trans_eq Finset.card_univ) ⟨c', hc', rfl⟩
  let S : Finset A := Finset.univ.filter fun x : A ↦ c x ≠ 0
  refine ⟨c, hcV, ?_⟩
  change Module.finrank F V ≤ S.card
  by_contra hlt
  push Not at hlt
  let ρ : V →ₗ[F] ({x // x ∈ S} → F) :=
    { toFun := fun v s ↦ v.1 s.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_pos : 0 < Module.finrank F (LinearMap.ker ρ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    have h2 : Module.finrank F (LinearMap.range ρ) ≤ S.card :=
      (Submodule.finrank_le _).trans_eq <|
        (Module.finrank_fintype_fun_eq_card F).trans (Fintype.card_coe S)
    omega
  have hker_ne : LinearMap.ker ρ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_zero_on_S : ∀ x ∈ S, v.1 x = 0 := fun x hx ↦ congrFun hv_ker ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : A, v.1 x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (Subtype.ext (funext hall))
  have hx₀_notMem : x₀ ∉ S := fun hx₀S ↦ hx₀ (hv_zero_on_S x₀ hx₀S)
  have hc_x₀ : c x₀ = 0 := by
    by_contra hne
    exact hx₀_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  let S' : Finset A := Finset.univ.filter fun x : A ↦ (c + v.1) x ≠ 0
  have hsub : S ⊂ S' := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x₀, ?_, hx₀_notMem⟩
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, hc_x₀, zero_add]
      exact hx₀
    · intro x hx
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        hv_zero_on_S x hx, add_zero]
      exact (Finset.mem_filter.mp hx).2
  have hcard_lt : S.card < S'.card := Finset.card_lt_card hsub
  have hcard_le : S'.card ≤ S.card := hc_card.symm ▸ hc_max (c + v.1) (V.add_mem hcV v.2)
  omega

private lemma cons_eq_of_ne_zero {A : Type*} {k : ℕ} (x : A) (y : Fin k → A)
    {i : Fin (k + 1)} (hi0 : i ≠ 0) :
    (Fin.cons x y : Fin (k + 1) → A) i = y (i.pred hi0) := by
  rcases Fin.eq_succ_of_ne_zero hi0 with ⟨r, rfl⟩
  simp

private lemma pred_ne_of_succ_eq {k : ℕ} {i j : Fin (k + 1)} {j' : Fin k}
    (hj : j'.succ = j) (hij : i ≠ j) (hi0 : i ≠ 0) :
    i.pred hi0 ≠ j' := fun heq ↦
  hij ((Fin.succ_pred i hi0).symm.trans ((congrArg Fin.succ heq).trans hj))

private lemma diag_card_le_aux (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k) :
    ∀ {A : Type*} [Fintype A] {T : (Fin k → A) → F} (_ : IsDiagonal T)
      (_ : ∀ a : A, T (fun _ ↦ a) ≠ 0) {r : ℕ} (_ : HasSliceRankLe T r),
      Fintype.card A ≤ r := by
  induction k with
  | zero =>
    intro A _ T _ _ r _
    omega
  | succ k ih =>
    intro A _ T hdiag hnz r hr
    classical
    rcases Nat.eq_or_lt_of_le hk with hk2_eq | hk_gt
    · obtain rfl : k = 1 := by omega
      have hr2 : HasSliceRankLe₂ (fun u v : A ↦ T ![u, v]) r :=
        (hasSliceRankLe_two_iff T r).mp hr
      have hrank_le : (Matrix.of fun u v : A ↦ T ![u, v]).rank ≤ r :=
        matrix_rank_le_of_hasSliceRankLe₂ hr2
      have hM_diag : (Matrix.of fun u v : A ↦ T ![u, v]) =
          Matrix.diagonal (fun a : A ↦ T (fun _ ↦ a)) := by
        ext u v
        simp only [Matrix.of_apply, Matrix.diagonal_apply]
        by_cases huv : u = v
        · subst huv
          simp only [↓reduceIte]
          congr 1
          ext i
          fin_cases i <;> rfl
        · simp only [huv, ↓reduceIte]
          by_contra hne
          exact huv (hdiag ![u, v] hne 0 1)
      have hrank_eq : (Matrix.of fun u v : A ↦ T ![u, v]).rank = Fintype.card A := by
        rw [hM_diag, Matrix.rank_diagonal]
        exact Fintype.card_congr (Equiv.subtypeUnivEquiv hnz)
      omega
    · have hk2 : 2 ≤ k := by omega
      rcases hr with ⟨m, hm_le, s, hs, hT⟩
      choose j f g hs_eq using hs
      let I₀ : Finset (Fin m) := Finset.univ.filter fun a ↦ j a = 0
      let I₁ : Finset (Fin m) := Finset.univ.filter fun a ↦ j a ≠ 0
      have hI_card : I₀.card + I₁.card = m := by
        dsimp only [I₀, I₁]
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      let Φ : (A → F) →ₗ[F] (I₀ → F) :=
        { toFun := fun c a ↦ ∑ x : A, c x * f a.1 x
          map_add' := fun c₁ c₂ ↦ by ext a; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun α c ↦ by ext a; simp [mul_assoc, ← Finset.mul_sum] }
      have hrank_nullity : Fintype.card A ≤ I₀.card + Module.finrank F (LinearMap.ker Φ) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker Φ
        have hdom : Module.finrank F (A → F) = Fintype.card A :=
          Module.finrank_fintype_fun_eq_card F
        have hcod : Module.finrank F (LinearMap.range Φ) ≤ I₀.card :=
          (Submodule.finrank_le _).trans_eq <|
            (Module.finrank_fintype_fun_eq_card F).trans (Fintype.card_coe I₀)
        omega
      obtain ⟨c, hc_ker, hfinrank_le_S⟩ := exists_mem_support_card_ge_finrank (LinearMap.ker Φ)
      let S : Finset A := Finset.univ.filter fun x : A ↦ c x ≠ 0
      have hcard_A : Fintype.card A ≤ I₀.card + S.card := by
        change Module.finrank F (LinearMap.ker Φ) ≤ S.card at hfinrank_le_S
        omega
      let T' : (Fin k → ↥S) → F := fun y ↦ ∑ x : A, c x * T (Fin.cons x (fun i ↦ (y i).1))
      have hdiag' : IsDiagonal T' := by
        intro y hy i₁ i₂
        have hex : ∃ x : A, c x * T (Fin.cons x (fun i ↦ (y i).1)) ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hy (Finset.sum_eq_zero fun x _ ↦ hall x)
        obtain ⟨x, hx⟩ := hex
        have hTne : T (Fin.cons x (fun i ↦ (y i).1)) ≠ 0 := right_ne_zero_of_mul hx
        have heq := hdiag (Fin.cons x (fun i ↦ (y i).1)) hTne i₁.succ i₂.succ
        simp only [Fin.cons_succ] at heq
        exact Subtype.ext heq
      have hnz' : ∀ b : ↥S, T' (fun _ ↦ b) ≠ 0 := by
        intro b
        have hbS : c b.1 ≠ 0 := (Finset.mem_filter.mp b.2).2
        have hsum : T' (fun _ ↦ b) = c b.1 * T (Fin.cons b.1 (fun _ ↦ b.1)) := by
          refine Finset.sum_eq_single b.1 (fun x _ hxb ↦ ?_)
            (fun hb ↦ absurd (Finset.mem_univ b.1) hb)
          have hT0 : T (Fin.cons x (fun _ ↦ b.1)) = 0 := by
            by_contra hne
            have heq := hdiag (Fin.cons x (fun _ ↦ b.1)) hne 0 (⟨0, by omega⟩ : Fin k).succ
            simp only [Fin.cons_zero, Fin.cons_succ] at heq
            exact hxb heq
          rw [hT0, mul_zero]
        rw [hsum]
        have hconst : (Fin.cons b.1 (fun _ : Fin k ↦ b.1) : Fin (k + 1) → A) = fun _ ↦ b.1 := by
          ext i
          cases i using Fin.cases <;> rfl
        rw [hconst]
        exact mul_ne_zero hbS (hnz b.1)
      have hT'_eq : ∀ y : Fin k → ↥S,
          T' y = ∑ a ∈ I₁, ∑ x : A, c x * s a (Fin.cons x (fun i ↦ (y i).1)) := by
        intro y
        simp only [T', hT, Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ : Finset (Fin m))) (p := fun a ↦ j a = 0)]
        have hzero : ∑ a ∈ I₀, ∑ x : A, c x * s a (Fin.cons x (fun i ↦ (y i).1)) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have ha0 : j a = 0 := (Finset.mem_filter.mp ha).2
          let G : F := g a (fun i ↦ (y (i.1.pred fun h ↦ i.2 (h.trans ha0.symm))).1)
          have hsa : ∀ x : A, s a (Fin.cons x (fun i ↦ (y i).1)) = f a x * G := by
            intro x
            rw [hs_eq]
            congr 1
            · simp [ha0]
            · exact congrArg (g a) (funext fun i ↦
                cons_eq_of_ne_zero x _ fun h ↦ i.2 (h.trans ha0.symm))
          simp_rw [hsa, ← mul_assoc, ← Finset.sum_mul]
          have hΦ : ∑ x : A, c x * f a x = 0 := congrFun hc_ker ⟨a, ha⟩
          rw [hΦ, zero_mul]
        rw [hzero, zero_add]
      have hr' : HasSliceRankLe T' I₁.card := by
        have h1 : ∀ a ∈ I₁, HasSliceRankLe
            (fun y : Fin k → ↥S ↦ ∑ x : A, c x * s a (Fin.cons x (fun i ↦ (y i).1))) 1 := by
          intro a ha
          have ha1 : j a ≠ 0 := (Finset.mem_filter.mp ha).2
          let j' : Fin k := (j a).pred ha1
          have hj' : j'.succ = j a := Fin.succ_pred (j a) ha1
          let f' : ↥S → F := fun b ↦ f a b.1
          let g' : ({i' : Fin k // i' ≠ j'} → ↥S) → F := fun z ↦
            ∑ x : A, c x * g a (fun i ↦
              if hi0 : i.1 = 0 then x
              else (z ⟨i.1.pred hi0, pred_ne_of_succ_eq hj' i.2 hi0⟩).1)
          refine hasSliceRankLe_of_isSlice ⟨j', f', g', fun y ↦ ?_⟩
          have hterm : ∀ x : A,
              s a (Fin.cons x (fun i ↦ (y i).1)) =
                f' (y j') * g a (fun i ↦
                  if hi0 : i.1 = 0 then x
                  else (y (i.1.pred hi0)).1) := by
            intro x
            rw [hs_eq]
            congr 1
            · rw [← hj', Fin.cons_succ]
            · refine congrArg (g a) (funext fun i ↦ ?_)
              by_cases hi0 : i.1 = 0
              · simp [hi0]
              · simp only [hi0, ↓reduceDIte]
                exact cons_eq_of_ne_zero x _ hi0
          dsimp only [g']
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hterm x]
          ring
        have hsum := hasSliceRankLe_finset_sum I₁
          (fun a (y : Fin k → ↥S) ↦ ∑ x : A, c x * s a (Fin.cons x (fun i ↦ (y i).1))) h1
        have hfun : T' = fun y : Fin k → ↥S ↦
            ∑ a ∈ I₁, ∑ x : A, c x * s a (Fin.cons x (fun i ↦ (y i).1)) :=
          funext hT'_eq
        exact hfun ▸ hsum
      have hS_le : S.card ≤ I₁.card := by
        simpa only [Fintype.card_coe] using ih hk2 hdiag' hnz' hr'
      omega

/-- **Tao's Slice-Rank Lower Bound for General Order `k ≥ 2`**: over any field `F` and finite
index type `A`, any diagonal order-`k` tensor (`2 ≤ k`) with nonzero diagonal entries satisfies
`Fintype.card A ≤ r` for every slice-rank bound `r`. -/
theorem HasSliceRankLe.diag_card_le {A F : Type*} [Field F] [Fintype A] {k : ℕ}
    (hk : 2 ≤ k) {T : (Fin k → A) → F} (hdiag : IsDiagonal T)
    (hnz : ∀ a : A, T (fun _ ↦ a) ≠ 0) {r : ℕ} (hr : HasSliceRankLe T r) :
    Fintype.card A ≤ r :=
  diag_card_le_aux F k hk hdiag hnz hr

/-- **Tao's Diagonal Slice-Rank Theorem for Order `k ≥ 2`**: over any field `F` and finite index
type `A`, every diagonal order-`k` tensor `T : (Fin k → A) → F` (`2 ≤ k`) with nonzero diagonal
entries has `Tensor.sliceRank (by omega) T = Fintype.card A`. -/
theorem sliceRank_eq_card_of_isDiagonal {A F : Type*} [Field F] [Fintype A] {k : ℕ}
    (hk : 2 ≤ k) {T : (Fin k → A) → F} (hdiag : IsDiagonal T)
    (hnz : ∀ a : A, T (fun _ ↦ a) ≠ 0) :
    sliceRank (by omega) T = Fintype.card A :=
  le_antisymm (sliceRank_le_card (by omega) T)
    (HasSliceRankLe.diag_card_le hk hdiag hnz (hasSliceRankLe_sliceRank (by omega) T))

end Tensor

/-! ### 4. Triangular Two-Tensor Slice-Rank Theorem -/

section TriangularTensor

/-- A two-tensor `T : A → A → F` over a preordered index type `A` is *lower-triangular* if
`T u v = 0` whenever `u < v`. -/
def IsLowerTriangularTensor {A F : Type*} [Preorder A] [Zero F] (T : A → A → F) : Prop :=
  ∀ u v : A, u < v → T u v = 0

/-- Definitional unfolding of `IsLowerTriangularTensor`. -/
theorem isLowerTriangularTensor_def {A F : Type*} [Preorder A] [Zero F] (T : A → A → F) :
    IsLowerTriangularTensor T = (∀ u v : A, u < v → T u v = 0) :=
  rfl

/-- Characterization of `IsLowerTriangularTensor`. -/
@[simp, grind =]
theorem isLowerTriangularTensor_iff {A F : Type*} [Preorder A] [Zero F] (T : A → A → F) :
    IsLowerTriangularTensor T ↔ ∀ u v : A, u < v → T u v = 0 :=
  Iff.rfl

/-- Over a linear order, `IsLowerTriangularTensor T` is equivalent to
`u ≠ v → u ≤ v → T u v = 0`. -/
theorem isLowerTriangularTensor_iff_ne_le {A F : Type*} [LinearOrder A] [Zero F]
    (T : A → A → F) :
    IsLowerTriangularTensor T ↔ ∀ u v : A, u ≠ v → u ≤ v → T u v = 0 := by
  simp only [isLowerTriangularTensor_iff, lt_iff_le_and_ne]
  exact ⟨fun h u v hne hle ↦ h u v ⟨hle, hne⟩, fun h u v ⟨hle, hne⟩ ↦ h u v hne hle⟩

/-- A two-tensor `T : A → A → F` over a preordered index type `A` is *upper-triangular* if
`T u v = 0` whenever `v < u`. -/
def IsUpperTriangularTensor {A F : Type*} [Preorder A] [Zero F] (T : A → A → F) : Prop :=
  ∀ u v : A, v < u → T u v = 0

/-- Definitional unfolding of `IsUpperTriangularTensor`. -/
theorem isUpperTriangularTensor_def {A F : Type*} [Preorder A] [Zero F] (T : A → A → F) :
    IsUpperTriangularTensor T = (∀ u v : A, v < u → T u v = 0) :=
  rfl

/-- Characterization of `IsUpperTriangularTensor`. -/
@[simp, grind =]
theorem isUpperTriangularTensor_iff {A F : Type*} [Preorder A] [Zero F] (T : A → A → F) :
    IsUpperTriangularTensor T ↔ ∀ u v : A, v < u → T u v = 0 :=
  Iff.rfl

/-- Over a linear order, `IsUpperTriangularTensor T` is equivalent to
`u ≠ v → v ≤ u → T u v = 0`. -/
theorem isUpperTriangularTensor_iff_ne_ge {A F : Type*} [LinearOrder A] [Zero F]
    (T : A → A → F) :
    IsUpperTriangularTensor T ↔ ∀ u v : A, u ≠ v → v ≤ u → T u v = 0 := by
  simp only [isUpperTriangularTensor_iff, lt_iff_le_and_ne]
  exact ⟨fun h u v hne hle ↦ h u v ⟨hle, hne.symm⟩, fun h u v ⟨hle, hne⟩ ↦ h u v hne.symm hle⟩

/-- A two-tensor `T : A → A → F` over a preordered index type `A` is *triangular* if it is either
lower-triangular or upper-triangular. -/
def IsTriangularTensor {A F : Type*} [Preorder A] [Zero F] (T : A → A → F) : Prop :=
  IsLowerTriangularTensor T ∨ IsUpperTriangularTensor T

/-- Definitional unfolding of `IsTriangularTensor`. -/
theorem isTriangularTensor_def {A F : Type*} [Preorder A] [Zero F] (T : A → A → F) :
    IsTriangularTensor T = (IsLowerTriangularTensor T ∨ IsUpperTriangularTensor T) :=
  rfl

/-- Characterization of `IsTriangularTensor`. -/
@[simp, grind =]
theorem isTriangularTensor_iff {A F : Type*} [Preorder A] [Zero F] (T : A → A → F) :
    IsTriangularTensor T ↔ IsLowerTriangularTensor T ∨ IsUpperTriangularTensor T :=
  Iff.rfl

private lemma linearIndependent_rows_of_isLowerTriangular {A F : Type*} [Field F] [LinearOrder A]
    [Finite A] {T : A → A → F} (hlow : IsLowerTriangularTensor T)
    (hdiag : ∀ u : A, T u u ≠ 0) :
    LinearIndependent F (Matrix.of T).row := by
  classical
  cases nonempty_fintype A
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  by_contra hne
  push Not at hne
  let S : Finset A := Finset.univ.filter fun u : A ↦ g u ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  let u₀ : A := S.max' hS
  have hu₀_mem : u₀ ∈ S := Finset.max'_mem S hS
  have hgu₀ : g u₀ ≠ 0 := (Finset.mem_filter.mp hu₀_mem).2
  have heval : ∑ u : A, g u * T u u₀ = 0 := by
    have h0 := congrFun hsum u₀
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  have hsingle : ∑ u : A, g u * T u u₀ = g u₀ * T u₀ u₀ := by
    refine Finset.sum_eq_single u₀ (fun u _ huu₀ ↦ ?_) (fun hu ↦ absurd (Finset.mem_univ u₀) hu)
    by_cases huS : u ∈ S
    · have hlt : u < u₀ := lt_of_le_of_ne (Finset.le_max' S u huS) huu₀
      rw [hlow u u₀ hlt, mul_zero]
    · have hgu : g u = 0 := by
        by_contra hne'
        exact huS (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne'⟩)
      rw [hgu, zero_mul]
  rw [hsingle] at heval
  exact mul_ne_zero hgu₀ (hdiag u₀) heval

/-- **Triangular Two-Tensor Slice-Rank Theorem**: over any field `F` and finite linearly ordered
index type `A`, every triangular two-tensor `T : A → A → F` with nonzero diagonal entries has
`sliceRank₂ T = Fintype.card A`. -/
theorem sliceRank₂_eq_card_of_isTriangular {A F : Type*} [Field F] [Fintype A] [LinearOrder A]
    {T : A → A → F} (htri : IsTriangularTensor T) (hdiag : ∀ u : A, T u u ≠ 0) :
    sliceRank₂ T = Fintype.card A := by
  refine le_antisymm (sliceRank₂_le_card_left T) ?_
  have hrank : (Matrix.of T).rank = Fintype.card A := by
    rcases htri with hlow | hupp
    · exact (linearIndependent_rows_of_isLowerTriangular hlow hdiag).rank_matrix
    · have hlow : IsLowerTriangularTensor (fun u v : Aᵒᵈ ↦ T u.ofDual v.ofDual) :=
        fun u v huv ↦ hupp u.ofDual v.ofDual huv
      have hli := linearIndependent_rows_of_isLowerTriangular hlow (fun u ↦ hdiag u.ofDual)
      have hsub := hli.rank_matrix
      change ((Matrix.of T).submatrix OrderDual.ofDual OrderDual.ofDual).rank = Fintype.card Aᵒᵈ
        at hsub
      simpa [Matrix.rank_submatrix, Fintype.card_orderDual] using hsub
  exact hrank ▸ matrix_rank_le_of_hasSliceRankLe₂ (hasSliceRankLe₂_sliceRank₂ T)

/-- Order-`2` tensor version of `sliceRank₂_eq_card_of_isTriangular`. -/
theorem Tensor.sliceRank_two_eq_card_of_isTriangular {A F : Type*} [Field F] [Fintype A]
    [LinearOrder A] {T : (Fin 2 → A) → F}
    (htri : IsTriangularTensor (fun u v : A ↦ T ![u, v]))
    (hdiag : ∀ u : A, T (fun _ ↦ u) ≠ 0) :
    Tensor.sliceRank (by decide : 1 ≤ 2) T = Fintype.card A := by
  have hdiag' : ∀ u : A, T ![u, u] ≠ 0 := fun u ↦ by
    have heq : (![u, u] : Fin 2 → A) = fun _ ↦ u := by
      ext i
      fin_cases i <;> rfl
    rw [heq]
    exact hdiag u
  rw [Tensor.sliceRank_two_eq, sliceRank₂_eq_card_of_isTriangular htri hdiag']

end TriangularTensor

/-! ### 5. Boolean Inner-Product Polynomial Slice-Rank Bound -/

section BooleanInnerProduct

private lemma prod_univ_image_eq_of_zero_or_one {F : Type*} [CommSemiring F] {k m : ℕ}
    (w : Fin m → F) (hw : ∀ j, w j = 0 ∨ w j = 1) (ϕ : Fin k → Fin m) :
    (∏ r : Fin k, w (ϕ r)) = ∏ j ∈ Finset.univ.image ϕ, w j := by
  classical
  by_cases hex : ∃ j ∈ Finset.univ.image ϕ, w j = 0
  · obtain ⟨j, hj, hj0⟩ := hex
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.prod_eq_zero (Finset.mem_univ r) hj0, Finset.prod_eq_zero hj hj0]
  · push Not at hex
    have hw1 : ∀ j ∈ Finset.univ.image ϕ, w j = 1 := fun j hj ↦
      (hw j).resolve_left (hex j hj)
    rw [Finset.prod_eq_one hw1, Finset.prod_eq_one fun r _ ↦
      hw1 (ϕ r) (Finset.mem_image_of_mem ϕ (Finset.mem_univ r))]

/-- **Boolean Inner-Product Polynomial Slice-Rank Bound**: for any `u : A → Fin m → F`,
`v : B → Fin m → F` taking Boolean values `v b j ∈ {0, 1}`, and `f : Fin l → A → F` over a
commutative ring `F`, the two-tensor
`(a, b) ↦ ∏ i : Fin l, ((∑ j : Fin m, u a j * v b j) + f i a)` has slice rank at most
`∑ i ∈ Finset.range (l + 1), m.choose i`. -/
theorem hasSliceRankLe₂_prod_dotProduct_add {A B F : Type*} [CommRing F] {m l : ℕ}
    (u : A → Fin m → F) (v : B → Fin m → F) (hv : ∀ b j, v b j = 0 ∨ v b j = 1)
    (f : Fin l → A → F) :
    HasSliceRankLe₂ (fun a b ↦ ∏ i : Fin l, ((∑ j : Fin m, u a j * v b j) + f i a))
      (∑ i ∈ Finset.range (l + 1), m.choose i) := by
  classical
  let ℬ : Finset (Finset (Fin m)) :=
    Finset.powersetCardLe l (Finset.univ : Finset (Fin m))
  have hℬ_card : ℬ.card = ∑ i ∈ Finset.range (l + 1), m.choose i := by
    simpa [ℬ] using Finset.card_powersetCardLe l (Finset.univ : Finset (Fin m))
  let Fcoeff : Finset (Fin m) → A → F := fun S a ↦
    ∑ I ∈ (Finset.univ : Finset (Fin l)).powerset,
      ∑ ϕ : Fin I.card → Fin m,
        if Finset.univ.image ϕ = S
        then (∏ i ∈ Finset.univ \ I, f i a) * (∏ r : Fin I.card, u a (ϕ r))
        else 0
  let e : Fin ℬ.card ≃ ℬ := (Finset.equivFin ℬ).symm
  refine ⟨ℬ.card, hℬ_card.le, (fun k a ↦ Fcoeff (e k).1 a),
    (fun k b ↦ ∏ j ∈ (e k).1, v b j), fun a b ↦ ?_⟩
  have hprod :
      (∏ i : Fin l, ((∑ j : Fin m, u a j * v b j) + f i a)) =
        ∑ S ∈ ℬ, Fcoeff S a * (∏ j ∈ S, v b j) := by
    rw [Finset.prod_add]
    have hstep1 :
        ∑ I ∈ (Finset.univ : Finset (Fin l)).powerset,
          (∏ _i ∈ I, ∑ j : Fin m, u a j * v b j) * (∏ i ∈ Finset.univ \ I, f i a) =
        ∑ I ∈ (Finset.univ : Finset (Fin l)).powerset,
          ∑ ϕ : Fin I.card → Fin m,
            ((∏ i ∈ Finset.univ \ I, f i a) * (∏ r : Fin I.card, u a (ϕ r))) *
              (∏ j ∈ Finset.univ.image ϕ, v b j) := by
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.prod_const, Fintype.sum_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ϕ _ ↦ ?_
      rw [Finset.prod_mul_distrib, prod_univ_image_eq_of_zero_or_one (v b) (hv b) ϕ]
      ring
    rw [hstep1]
    have hstep2 :
        ∑ I ∈ (Finset.univ : Finset (Fin l)).powerset,
          ∑ ϕ : Fin I.card → Fin m,
            ((∏ i ∈ Finset.univ \ I, f i a) * (∏ r : Fin I.card, u a (ϕ r))) *
              (∏ j ∈ Finset.univ.image ϕ, v b j) =
        ∑ I ∈ (Finset.univ : Finset (Fin l)).powerset,
          ∑ ϕ : Fin I.card → Fin m,
            ∑ S ∈ ℬ,
              (if Finset.univ.image ϕ = S
               then (∏ i ∈ Finset.univ \ I, f i a) * (∏ r : Fin I.card, u a (ϕ r))
               else 0) * (∏ j ∈ S, v b j) := by
      refine Finset.sum_congr rfl fun I hI ↦ Finset.sum_congr rfl fun ϕ _ ↦ ?_
      have himg : Finset.univ.image ϕ ∈ ℬ := by
        rw [Finset.mem_powersetCardLe]
        refine ⟨Finset.subset_univ _, ?_⟩
        have h1 : (Finset.univ.image ϕ).card ≤ (Finset.univ : Finset (Fin I.card)).card :=
          Finset.card_image_le
        have h2 : I.card ≤ (Finset.univ : Finset (Fin l)).card :=
          Finset.card_le_card (Finset.mem_powerset.mp hI)
        exact h1.trans (by simpa using h2)
      rw [Finset.sum_eq_single (Finset.univ.image ϕ)]
      · simp
      · intro S _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd himg hnot
    rw [hstep2]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin _ → Fin m))) (t := ℬ)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Fcoeff, Finset.sum_mul]
  dsimp only
  rw [hprod, ← Finset.sum_coe_sort ℬ]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- `sliceRank₂` upper bound for products of affine Boolean inner products when `v` takes values
in `{0, 1}`. -/
theorem sliceRank₂_prod_dotProduct_add_le {A B F : Type*} [CommRing F] [Fintype A] {m l : ℕ}
    (u : A → Fin m → F) (v : B → Fin m → F) (hv : ∀ b j, v b j = 0 ∨ v b j = 1)
    (f : Fin l → A → F) :
    sliceRank₂ (fun a b ↦ ∏ i : Fin l, ((∑ j : Fin m, u a j * v b j) + f i a)) ≤
      ∑ i ∈ Finset.range (l + 1), m.choose i :=
  (sliceRank₂_le_iff _ _).mpr (hasSliceRankLe₂_prod_dotProduct_add u v hv f)

/-- `sliceRank₂` upper bound for products of affine Boolean inner products when `u` takes values
in `{0, 1}`. -/
theorem sliceRank₂_prod_dotProduct_add_right_le {A B F : Type*} [CommRing F] [Fintype A]
    {m l : ℕ} (u : A → Fin m → F) (v : B → Fin m → F) (hu : ∀ a j, u a j = 0 ∨ u a j = 1)
    (f : Fin l → B → F) :
    sliceRank₂ (fun a b ↦ ∏ i : Fin l, ((∑ j : Fin m, u a j * v b j) + f i b)) ≤
      ∑ i ∈ Finset.range (l + 1), m.choose i := by
  rw [sliceRank₂_le_iff, ← hasSliceRankLe₂_transpose]
  have hcomm :
      (fun b a ↦ ∏ i : Fin l, ((∑ j : Fin m, u a j * v b j) + f i b)) =
        fun b a ↦ ∏ i : Fin l, ((∑ j : Fin m, v b j * u a j) + f i b) := by
    ext b a
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp_rw [mul_comm (u a _) (v b _)]
  rw [hcomm]
  exact hasSliceRankLe₂_prod_dotProduct_add v u hu f

end BooleanInnerProduct

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `sliceRank₂` on a lower-triangular `3 × 3` matrix over `ℚ` with
nonzero diagonal entries. -/
theorem sliceRank₂_lowerTriangular_finThree_rat :
    sliceRank₂ (fun i j : Fin 3 ↦ ![![(1 : ℚ), 0, 0], ![2, 3, 0], ![4, 5, 6]] i j) = 3 := by
  let T : Fin 3 → Fin 3 → ℚ := fun i j ↦ ![![(1 : ℚ), 0, 0], ![2, 3, 0], ![4, 5, 6]] i j
  have hlow : IsLowerTriangularTensor T := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [T]
  have hdiag : ∀ u : Fin 3, T u u ≠ 0 := by
    intro u
    fin_cases u <;> norm_num [T]
  change sliceRank₂ T = 3
  rw [sliceRank₂_eq_card_of_isTriangular (Or.inl hlow) hdiag, Fintype.card_fin]

/-- Positive witness for `sliceRank₂` on an upper-triangular `3 × 3` matrix over `ZMod 5` with
nonzero diagonal entries. -/
theorem sliceRank₂_upperTriangular_finThree_zmod5 :
    sliceRank₂ (fun i j : Fin 3 ↦
      ![![(2 : ZMod 5), 1, 3], ![0, 4, 2], ![0, 0, 1]] i j) = 3 := by
  let T : Fin 3 → Fin 3 → ZMod 5 := fun i j ↦
    ![![(2 : ZMod 5), 1, 3], ![0, 4, 2], ![0, 0, 1]] i j
  have hupp : IsUpperTriangularTensor T := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [T]
  have hdiag : ∀ u : Fin 3, T u u ≠ 0 := by
    intro u
    fin_cases u <;> dsimp [T] <;> clear hupp T <;> decide
  have hfact : Fact (Nat.Prime 5) := ⟨by decide⟩
  change sliceRank₂ T = 3
  rw [sliceRank₂_eq_card_of_isTriangular (Or.inr hupp) hdiag, Fintype.card_fin]

/-- Zero-diagonal sharpness witness: a strictly lower-triangular `2 × 2` matrix over `ℚ` has
`sliceRank₂ = 1 ≠ 2`, showing that the nonzero-diagonal hypothesis in
`sliceRank₂_eq_card_of_isTriangular` is necessary. -/
theorem sliceRank₂_strictLowerTriangular_finTwo_eq_one :
    let T : Fin 2 → Fin 2 → ℚ := fun i j ↦ if j < i then 1 else 0
    IsLowerTriangularTensor T ∧ sliceRank₂ T = 1 ∧ sliceRank₂ T ≠ Fintype.card (Fin 2) := by
  intro T
  have hsr : sliceRank₂ T = 1 := by
    apply le_antisymm
    · rw [sliceRank₂_le_iff]
      refine ⟨1, le_rfl, (fun _ u ↦ if u = 1 then (1 : ℚ) else 0),
        (fun _ v ↦ if v = 0 then (1 : ℚ) else 0), fun u v ↦ ?_⟩
      fin_cases u <;> fin_cases v <;> norm_num [T]
    · rw [le_sliceRank₂_iff]
      intro s hs hle0
      have hs0 : s = 0 := by omega
      subst hs0
      have h0 := (hasSliceRankLe₂_zero_iff T).mp hle0
      have h10 := congrFun (congrFun h0 1) 0
      norm_num [T] at h10
  refine ⟨fun u v huv ↦ by simp [T, not_lt_of_gt huv], hsr, ?_⟩
  rw [hsr, Fintype.card_fin]
  decide

/-- Sharpness witness for nonzero diagonal entries in `Tensor.sliceRank_eq_card_of_isDiagonal`:
the zero order-`3` tensor on `Fin 2` over `ℚ` satisfies `Tensor.IsDiagonal` and has
`Tensor.sliceRank = 0 ≠ 2`. -/
theorem tensor_zero_finThree_isDiagonal_and_sliceRank_zero :
    Tensor.IsDiagonal (0 : (Fin 3 → Fin 2) → ℚ) ∧
      Tensor.sliceRank (by decide : 1 ≤ 3) (0 : (Fin 3 → Fin 2) → ℚ) = 0 ∧
      Tensor.sliceRank (by decide : 1 ≤ 3) (0 : (Fin 3 → Fin 2) → ℚ) ≠ Fintype.card (Fin 2) := by
  refine ⟨fun x hx ↦ absurd rfl hx, Tensor.sliceRank_zero _, ?_⟩
  rw [Tensor.sliceRank_zero, Fintype.card_fin]
  decide

/-- Order-`1` sharpness witness for `Tensor.sliceRank_eq_card_of_isDiagonal`: the constant-`1`
order-`1` tensor on `Fin 2` over `ℚ` satisfies `Tensor.IsDiagonal` and `∀ a, T (fun _ ↦ a) ≠ 0`,
yet has `Tensor.sliceRank = 1 ≠ 2`, showing `2 ≤ k` is sharp. -/
theorem tensor_const_finOne_isDiagonal_and_sliceRank_one :
    let T : (Fin 1 → Fin 2) → ℚ := fun _ ↦ 1
    Tensor.IsDiagonal T ∧ (∀ a : Fin 2, T (fun _ ↦ a) ≠ 0) ∧
      Tensor.sliceRank (by decide : 1 ≤ 1) T = 1 ∧
      Tensor.sliceRank (by decide : 1 ≤ 1) T ≠ Fintype.card (Fin 2) := by
  intro T
  have hsr : Tensor.sliceRank (by decide : 1 ≤ 1) T = 1 := by
    apply le_antisymm
    · rw [Tensor.sliceRank_le_iff]
      exact Tensor.hasSliceRankLe_of_isSlice
        ⟨0, (fun _ ↦ 1), (fun _ ↦ 1), fun _ ↦ (mul_one 1).symm⟩
    · rw [Tensor.le_sliceRank_iff]
      intro s hs hle0
      have hs0 : s = 0 := by omega
      subst hs0
      have h0 := (Tensor.hasSliceRankLe_zero_iff T).mp hle0
      have h00 := congrFun h0 (fun _ ↦ 0)
      norm_num [T] at h00
  refine ⟨fun x _ i j ↦ by rw [Subsingleton.elim i j], fun a ↦ one_ne_zero, hsr, ?_⟩
  rw [hsr, Fintype.card_fin]
  decide

/-- Positive witness for `sliceRank₂_prod_dotProduct_add_le`: for `m = 2`, `l = 1`, and
`A = Fin 4` over `ℚ`, the Boolean inner-product polynomial tensor satisfies `sliceRank₂ ≤ 3 < 4`. -/
theorem sliceRank₂_prod_dotProduct_add_witness :
    let u : Fin 4 → Fin 2 → ℚ := fun a j ↦ (a.1 : ℚ) + (j.1 : ℚ)
    let v : Fin 3 → Fin 2 → ℚ := fun b j ↦ if b.1 = j.1 then 1 else 0
    let f : Fin 1 → Fin 4 → ℚ := fun _ a ↦ (a.1 : ℚ)
    (∀ b j, v b j = 0 ∨ v b j = 1) ∧
      sliceRank₂ (fun a b ↦ ∏ i : Fin 1, ((∑ j : Fin 2, u a j * v b j) + f i a)) ≤ 3 ∧
      sliceRank₂ (fun a b ↦ ∏ i : Fin 1, ((∑ j : Fin 2, u a j * v b j) + f i a)) <
        Fintype.card (Fin 4) := by
  intro u v f
  have hv : ∀ b j, v b j = 0 ∨ v b j = 1 := fun b j ↦ by
    dsimp only [v]
    split_ifs <;> simp
  have hle : sliceRank₂ (fun a b ↦ ∏ i : Fin 1, ((∑ j : Fin 2, u a j * v b j) + f i a)) ≤ 3 := by
    have h := sliceRank₂_prod_dotProduct_add_le u v hv f
    have hsum : ∑ i ∈ Finset.range (1 + 1), (2 : ℕ).choose i = 3 := by decide
    exact h.trans_eq hsum
  refine ⟨hv, hle, ?_⟩
  rw [Fintype.card_fin]
  omega

end Witnesses
