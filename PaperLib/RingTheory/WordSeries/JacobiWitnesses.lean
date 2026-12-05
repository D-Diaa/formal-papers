module

public import PaperLib.RingTheory.WordSeries.Jacobi
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.AdjoinRoot

/-!
# Concrete Completed Jacobi Algebra Witnesses

Concrete characteristic-zero formal potentials `x ^ 2 + y ^ n` and `x * y ^ 2 + x ^ 4` on `Fin 2`,
explicit finite-dimensional matrix representations (9-dimensional noncommutative and 5-dimensional
commutative), exact dimensions of completed Jacobi algebras and their abelianizations, a
9-dimensional noncommutative-vs.-commutative separation witness, and an infinite-dimensionality
sharpness witness for the zero potential.

## Main declarations

- `TauCeti.WordSeries.lengthOnePotential`, `TauCeti.WordSeries.lengthTwoPotential`: concrete
  two-variable formal potentials `x ^ 2 + y ^ n` and `x * y ^ 2 + x ^ 4`.
- `TauCeti.WordSeries.cyclicDeriv_zero_lengthOne`, `cyclicDeriv_one_lengthOne`,
  `cyclicDeriv_zero_lengthTwo`, `cyclicDeriv_one_lengthTwo`: explicit cyclic partial derivatives.
- `TauCeti.WordSeries.filtrationTwoSided_pred_le_span_lengthOne`,
  `filtrationTwoSided_le_span_lengthOne`, `jacobiAlgebraLengthOneAlgEquiv`,
  `finrank_jacobiAlgebra_lengthOne`, `jacobiAlgebraLengthOne_mul_comm`,
  `finrank_abelianization_jacobiAlgebra_lengthOne`: explicit isomorphism
  `JacobiAlgebra (x ^ 2 + y ^ n) ≃ₐ[K] K[X] ⧸ (X ^ (n - 1))` and commutativity.
- `TauCeti.WordSeries.filtrationTwoSided_six_le_span_lengthTwo`,
  `filtrationTwoSided_seven_le_span_lengthTwo`, `finiteDimensional_jacobiAlgebra_lengthTwo`,
  `jacobiMk_lengthTwo_not_comm`, `finrank_jacobiAlgebra_lengthTwo`,
  `finrank_abelianization_jacobiAlgebra_lengthTwo`,
  `isEmpty_algEquiv_jacobiAlgebra_lengthTwo_lengthOne`,
  `finrank_jacobiAlgebra_lengthTwo_eq_abelianization_add_four`: 9-dimensional noncommutative
  Jacobi algebra, 5-dimensional abelianization, Toda-type dimension drop, and non-isomorphism
  against `JacobiAlgebra (x ^ 2 + y ^ 10)`.
- `TauCeti.WordSeries.not_finiteDimensional_jacobiAlgebra_zero`: sharpness witness showing
  `JacobiAlgebra 0` is infinite-dimensional over every field and nonempty alphabet.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

/-! ### Zero-potential infinite-dimensionality sharpness witness -/

section ZeroPotentialWitness

/-- **Sharpness witness for finite-codimension finite-dimensionality**: over any field `K` and any
nonempty alphabet `ι`, the completed Jacobi algebra of the zero potential is infinite-dimensional.
-/
theorem not_finiteDimensional_jacobiAlgebra_zero {ι K : Type*} [Nonempty ι] [Field K] :
    ¬ FiniteDimensional K (JacobiAlgebra (0 : WordSeries ι K)) := by
  intro hfin
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hjac0 : jacobiIdeal (0 : WordSeries ι K) = ⊥ := by
    rw [jacobiIdeal_def, closedTwoSidedIdeal_def]
    have hspan : TwoSidedIdeal.span
        (Set.range fun i : ι ↦ cyclicDeriv i (0 : WordSeries ι K)) = ⊥ := by
      rw [eq_bot_iff, TwoSidedIdeal.span_le]; rintro _ ⟨i, rfl⟩; simp
    rw [hspan, filtrationClosure_bot]
  have hinj : Function.Injective (jacobiMk (0 : WordSeries ι K)) := fun a b hab ↦ by
    rw [← sub_eq_zero, ← map_sub, jacobiMk_eq_zero_iff, hjac0, TwoSidedIdeal.mem_bot,
      sub_eq_zero] at hab
    exact hab
  let N := Module.finrank K (JacobiAlgebra (0 : WordSeries ι K)) + 1
  let seq : Fin N → JacobiAlgebra (0 : WordSeries ι K) :=
    fun k ↦ jacobiMk (0 : WordSeries ι K) ((X i₀ : WordSeries ι K) ^ k.1)
  have hli : LinearIndependent K seq := by
    rw [Fintype.linearIndependent_iff]; intro g hg m
    have h0 : ∑ k : Fin N, g k • (X i₀ : WordSeries ι K) ^ k.1 = 0 :=
      hinj (by simpa only [seq, map_sum, map_smul, map_zero] using hg)
    let evm : WordSeries ι K →ₗ[K] K :=
      { toFun := coeff (FreeMonoid.ofList (List.replicate m.1 i₀))
        map_add' := fun a b ↦ coeff_add _ a b
        map_smul' := fun r a ↦ coeff_smul _ r a }
    have hm : evm (∑ k : Fin N, g k • (X i₀ : WordSeries ι K) ^ k.1) = 0 := by rw [h0, map_zero]
    rw [map_sum, Finset.sum_eq_single m (fun k _ hkm ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ m) h)] at hm
    · have h1 : evm ((X i₀ : WordSeries ι K) ^ m.1) = 1 := by
        change coeff (FreeMonoid.ofList (List.replicate m.1 i₀)) ((X i₀ : WordSeries ι K) ^ m.1) = 1
        classical rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
      rwa [map_smul, h1, smul_eq_mul, mul_one] at hm
    · rw [map_smul, smul_eq_mul]
      have hne : FreeMonoid.ofList (List.replicate m.1 i₀) ≠
          FreeMonoid.ofList (List.replicate k.1 i₀) := fun h ↦ hkm (Fin.ext (by
        simpa only [FreeMonoid.toList_ofList, List.length_replicate] using
          (congrArg (fun u : FreeMonoid ι ↦ u.toList.length) h).symm))
      have hk0 : evm ((X i₀ : WordSeries ι K) ^ k.1) = 0 := by
        change coeff (FreeMonoid.ofList (List.replicate m.1 i₀)) ((X i₀ : WordSeries ι K) ^ k.1) = 0
        classical rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right hne]
      rw [hk0, mul_zero]
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

end ZeroPotentialWitness

/-! ### Concrete exact computations and witnesses on `Fin 2` over characteristic-zero fields -/

section ConcreteWitnesses

/-- The length-1 formal potential `x ^ 2 + y ^ n` in `WordSeries (Fin 2) K`. -/
def lengthOnePotential (K : Type*) [Semiring K] (n : ℕ) : WordSeries (Fin 2) K :=
  (X (0 : Fin 2) : WordSeries (Fin 2) K) ^ 2 + (X (1 : Fin 2) : WordSeries (Fin 2) K) ^ n

theorem lengthOnePotential_def (K : Type*) [Semiring K] (n : ℕ) :
    lengthOnePotential K n =
      (X (0 : Fin 2) : WordSeries (Fin 2) K) ^ 2 + (X (1 : Fin 2) : WordSeries (Fin 2) K) ^ n := by
  rfl

/-- The length-2 formal potential `x * y ^ 2 + x ^ 4` in `WordSeries (Fin 2) K`. -/
def lengthTwoPotential (K : Type*) [Semiring K] : WordSeries (Fin 2) K :=
  (X (0 : Fin 2) : WordSeries (Fin 2) K) * (X (1 : Fin 2)) ^ 2 + (X (0 : Fin 2)) ^ 4

theorem lengthTwoPotential_def (K : Type*) [Semiring K] :
    lengthTwoPotential K =
      (X (0 : Fin 2) : WordSeries (Fin 2) K) * (X (1 : Fin 2)) ^ 2 + (X (0 : Fin 2)) ^ 4 := by rfl

/-- First cyclic derivative of `x ^ 2 + y ^ n`: `∂_0 (x ^ 2 + y ^ n) = 2 • x`. -/
@[simp] theorem cyclicDeriv_zero_lengthOne {K : Type*} [Semiring K] (n : ℕ) :
    cyclicDeriv (0 : Fin 2) (lengthOnePotential K n) =
      (2 : K) • (X (0 : Fin 2) : WordSeries (Fin 2) K) := by
  rw [lengthOnePotential_def, map_add, cyclicDeriv_X_pow,
    cyclicDeriv_X_pow_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]; simp

/-- Second cyclic derivative of `x ^ 2 + y ^ n`: `∂_1 (x ^ 2 + y ^ n) = n • y ^ (n - 1)`. -/
@[simp] theorem cyclicDeriv_one_lengthOne {K : Type*} [Semiring K] (n : ℕ) :
    cyclicDeriv (1 : Fin 2) (lengthOnePotential K n) =
      (n : K) • (X (1 : Fin 2) : WordSeries (Fin 2) K) ^ (n - 1) := by
  rw [lengthOnePotential_def, map_add, cyclicDeriv_X_pow_of_ne (by decide : (0 : Fin 2) ≠ 1),
    zero_add, cyclicDeriv_X_pow]

private theorem X_zero_mul_X_one_sq {K : Type*} [Semiring K] :
    (X (0 : Fin 2) : WordSeries (Fin 2) K) * (X (1 : Fin 2)) ^ 2 =
      monomial (FreeMonoid.ofList [(0 : Fin 2), 1, 1]) 1 := by
  rw [sq, X_eq_monomial, X_eq_monomial, monomial_mul_monomial, monomial_mul_monomial, one_mul,
    one_mul]; congr 1

/-- First cyclic derivative of `x * y ^ 2 + x ^ 4`: `∂_0 g = y ^ 2 + 4 • x ^ 3`. -/
@[simp] theorem cyclicDeriv_zero_lengthTwo {K : Type*} [Semiring K] :
    cyclicDeriv (0 : Fin 2) (lengthTwoPotential K) =
      (X (1 : Fin 2) : WordSeries (Fin 2) K) ^ 2 + (4 : K) • (X (0 : Fin 2)) ^ 3 := by
  rw [lengthTwoPotential_def, map_add, cyclicDeriv_X_pow]; norm_num only; congr 1
  rw [X_zero_mul_X_one_sq, cyclicDeriv_monomial]
  change (∑ k : Fin 3, if [(0 : Fin 2), 1, 1][k.1] = (0 : Fin 2) then
      monomial (FreeMonoid.ofList ([(0 : Fin 2), 1, 1].drop (k.1 + 1) ++
        [(0 : Fin 2), 1, 1].take k.1)) (1 : K) else 0) = _
  rw [Fin.sum_univ_three]
  change monomial (FreeMonoid.ofList [(1 : Fin 2), 1]) (1 : K) + 0 + 0 = _
  rw [add_zero, add_zero, sq, X_eq_monomial, monomial_mul_monomial, one_mul]; congr 1

/-- Second cyclic derivative of `x * y ^ 2 + x ^ 4`: `∂_1 g = x * y + y * x`. -/
@[simp] theorem cyclicDeriv_one_lengthTwo {K : Type*} [Semiring K] :
    cyclicDeriv (1 : Fin 2) (lengthTwoPotential K) =
      (X (0 : Fin 2) : WordSeries (Fin 2) K) * X 1 + X 1 * X 0 := by
  rw [lengthTwoPotential_def, map_add, cyclicDeriv_X_pow_of_ne (by decide : (0 : Fin 2) ≠ 1),
    add_zero, X_zero_mul_X_one_sq, cyclicDeriv_monomial]
  change (∑ k : Fin 3, if [(0 : Fin 2), 1, 1][k.1] = (1 : Fin 2) then
      monomial (FreeMonoid.ofList ([(0 : Fin 2), 1, 1].drop (k.1 + 1) ++
        [(0 : Fin 2), 1, 1].take k.1)) (1 : K) else 0) = _
  rw [Fin.sum_univ_three]
  change (0 : WordSeries (Fin 2) K) + monomial (FreeMonoid.ofList [(1 : Fin 2), 0]) 1 +
      monomial (FreeMonoid.ofList [(0 : Fin 2), 1]) 1 = _
  rw [zero_add, add_comm]
  congr 1 <;> (rw [X_eq_monomial, X_eq_monomial, monomial_mul_monomial, one_mul]; congr 1)

private def rep9Lx (K : Type*) [Field K] : Module.End K (Fin 9 → K) where
  toFun v i := match i with
    | 0 => 0 | 1 => v 0 | 2 => v 1 | 3 => v 2 | 4 => v 3 | 5 => v 4
    | 6 => 0 | 7 => v 6 | 8 => v 7
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private def rep9Ly (K : Type*) [Field K] : Module.End K (Fin 9 → K) where
  toFun v i := match i with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => -(4 : K) * v 6 | 4 => (4 : K) * v 7 | 5 => -(4 : K) * v 8
    | 6 => v 0 | 7 => -v 1 | 8 => v 2
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add, add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]

private def rep5Mx (K : Type*) [Field K] : Module.End K (Fin 5 → K) where
  toFun v i := match i with | 0 => 0 | 1 => v 0 | 2 => v 1 | 3 => v 2 | 4 => 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private def rep5My (K : Type*) [Field K] : Module.End K (Fin 5 → K) where
  toFun v i := match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => -(4 : K) * v 4 | 4 => v 0
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]

section FieldReps
variable {K : Type*} [Field K]

private theorem mem_of_smul_mem_twoSided {ι : Type*} {I : TwoSidedIdeal (WordSeries ι K)} {c : K}
    {f : WordSeries ι K} (hc : c ≠ 0) (hf : c • f ∈ I) : f ∈ I := by
  have h := I.mul_mem_left (C c⁻¹) _ hf
  rwa [Algebra.smul_def, algebraMap_eq_C, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one,
    one_mul] at h

private theorem lengthTwo_mk_rels :
    (jacobiMk (lengthTwoPotential K) (X (1 : Fin 2))) ^ 2 +
        (4 : K) • (jacobiMk (lengthTwoPotential K) (X 0)) ^ 3 = 0 ∧
      jacobiMk (lengthTwoPotential K) (X (0 : Fin 2)) * jacobiMk (lengthTwoPotential K) (X 1) +
        jacobiMk (lengthTwoPotential K) (X 1) * jacobiMk (lengthTwoPotential K) (X 0) = 0 :=
  ⟨by rw [← map_pow, ← map_pow, ← map_smul, ← map_add, ← cyclicDeriv_zero_lengthTwo,
        jacobiMk_cyclicDeriv_eq_zero],
   by rw [← map_mul, ← map_mul, ← map_add, ← cyclicDeriv_one_lengthTwo,
        jacobiMk_cyclicDeriv_eq_zero]⟩

private theorem rep9_rel1 : rep9Lx K * rep9Ly K + rep9Ly K * rep9Lx K = 0 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change rep9Lx K (rep9Ly K v) i + rep9Ly K (rep9Lx K v) i = 0
  fin_cases i <;> simp [rep9Lx, rep9Ly]

private theorem rep9_rel0 : (rep9Ly K) ^ 2 + (4 : K) • (rep9Lx K) ^ 3 = 0 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change rep9Ly K (rep9Ly K v) i + (4 : K) * rep9Lx K (rep9Lx K (rep9Lx K v)) i = 0
  fin_cases i <;> simp [rep9Lx, rep9Ly]

private theorem rep5_Mx_mul_My : rep5Mx K * rep5My K = 0 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change rep5Mx K (rep5My K v) i = 0; fin_cases i <;> simp [rep5Mx, rep5My]

private theorem rep5_My_mul_Mx : rep5My K * rep5Mx K = 0 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change rep5My K (rep5Mx K v) i = 0; fin_cases i <;> simp [rep5Mx, rep5My]

private theorem rep5_rel0 : (rep5My K) ^ 2 + (4 : K) • (rep5Mx K) ^ 3 = 0 := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change rep5My K (rep5My K v) i + (4 : K) * rep5Mx K (rep5Mx K (rep5Mx K v)) i = 0
  fin_cases i <;> simp [rep5Mx, rep5My]

private theorem mem_wordsOfLength_fin2_cases {m : ℕ} {u : FreeMonoid (Fin 2)}
    (hu : u ∈ wordsOfLength m) :
    (∃ l₁ l₂, u = FreeMonoid.ofList l₁ * FreeMonoid.of 0 * FreeMonoid.ofList l₂) ∨
      u = FreeMonoid.ofList (List.replicate m 1) := by
  rw [mem_wordsOfLength] at hu
  by_cases h0 : (0 : Fin 2) ∈ u.toList
  · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h0
    exact Or.inl ⟨l₁, l₂, FreeMonoid.ext (by simp [hl])⟩
  · refine Or.inr (FreeMonoid.ext ?_)
    rw [FreeMonoid.toList_ofList, ← hu]; refine List.eq_replicate_length.mpr fun a ha ↦ ?_
    fin_cases a
    · exact (h0 ha).elim
    · rfl

end FieldReps

section CharZeroWitnesses

variable {K : Type*} [Field K] [CharZero K]

private theorem X_zero_mem_span_lengthOne (n : ℕ) :
    (X (0 : Fin 2) : WordSeries (Fin 2) K) ∈
      TwoSidedIdeal.span (Set.range fun i : Fin 2 ↦ cyclicDeriv i (lengthOnePotential K n)) :=
  mem_of_smul_mem_twoSided (c := (2 : K)) (by norm_num)
    (by rw [← cyclicDeriv_zero_lengthOne]; exact TwoSidedIdeal.subset_span ⟨0, rfl⟩)

private theorem X_one_pow_mem_span_lengthOne {n : ℕ} (hn : 2 ≤ n) :
    (X (1 : Fin 2) : WordSeries (Fin 2) K) ^ (n - 1) ∈
      TwoSidedIdeal.span (Set.range fun i : Fin 2 ↦ cyclicDeriv i (lengthOnePotential K n)) :=
  mem_of_smul_mem_twoSided (c := (n : K)) (Nat.cast_ne_zero.mpr (by omega))
    (by rw [← cyclicDeriv_one_lengthOne]; exact TwoSidedIdeal.subset_span ⟨1, rfl⟩)

/-- For `2 ≤ n`, `filtrationTwoSided (n - 1)` lies in the cyclic-derivative span of `x^2 + y^n`. -/
theorem filtrationTwoSided_pred_le_span_lengthOne {n : ℕ} (hn : 2 ≤ n) :
    filtrationTwoSided (n - 1) ≤
      TwoSidedIdeal.span (Set.range fun i : Fin 2 ↦ cyclicDeriv i (lengthOnePotential K n)) := by
  rw [filtrationTwoSided_le_iff_wordsOfLength]; intro u hu
  rcases mem_wordsOfLength_fin2_cases hu with ⟨l₁, l₂, rfl⟩ | rfl
  · rw [← one_mul (1 : K), ← monomial_mul_monomial, ← one_mul (1 : K), ← monomial_mul_monomial,
      ← X_eq_monomial]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (X_zero_mem_span_lengthOne (K := K) n))
  · rw [← X_pow_eq_monomial]; exact X_one_pow_mem_span_lengthOne (K := K) hn

/-- For `2 ≤ n`, `filtrationTwoSided n` lies in the cyclic-derivative span of `x^2 + y^n`. -/
theorem filtrationTwoSided_le_span_lengthOne {n : ℕ} (hn : 2 ≤ n) :
    filtrationTwoSided n ≤
      TwoSidedIdeal.span (Set.range fun i : Fin 2 ↦ cyclicDeriv i (lengthOnePotential K n)) :=
  (filtrationTwoSided_antitone (by omega : n - 1 ≤ n)).trans
    (filtrationTwoSided_pred_le_span_lengthOne (K := K) hn)

open Polynomial in
/-- Explicit `K`-algebra isomorphism `JacobiAlgebra (x ^ 2 + y ^ n) ≃ₐ[K] K[X] ⧸ (X ^ (n - 1))`
for every `2 ≤ n`. -/
def jacobiAlgebraLengthOneAlgEquiv {n : ℕ} (hn : 2 ≤ n) :
    JacobiAlgebra (lengthOnePotential K n) ≃ₐ[K]
      K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ (n - 1)} := by
  let Q := K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ (n - 1)}
  let t : Q := Ideal.Quotient.mk _ Polynomial.X
  have ht_pow : t ^ (n - 1) = 0 := by
    rw [show t = Ideal.Quotient.mk _ Polynomial.X from rfl, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  let v : Fin 2 → Q := Fin.cases 0 (fun _ ↦ t)
  have hv : ∀ u ∈ wordsOfLength (n - 1), FreeMonoid.lift v u = 0 := fun u hu ↦ by
    rcases mem_wordsOfLength_fin2_cases hu with ⟨l₁, l₂, rfl⟩ | rfl
    · rw [map_mul, map_mul, FreeMonoid.lift_eval_of]; simp [v]
    · have hlift : ∀ m, FreeMonoid.lift v (FreeMonoid.ofList (List.replicate m 1)) = t ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [List.replicate_succ, FreeMonoid.ofList_cons, map_mul,
            FreeMonoid.lift_eval_of, ih, pow_succ']; rfl
      rw [hlift, ht_pow]
  let ev : WordSeries (Fin 2) K →ₐ[K] Q := evalTruncAlgHom (n - 1) (by omega) v hv
  let toFun : JacobiAlgebra (lengthOnePotential K n) →ₐ[K] Q :=
    jacobiLiftOfFiltrationLe (filtrationTwoSided_pred_le_span_lengthOne (K := K) hn) ev fun i ↦ by
      fin_cases i
      · change ev (cyclicDeriv 0 (lengthOnePotential K n)) = 0
        rw [cyclicDeriv_zero_lengthOne, map_smul, evalTruncAlgHom_X]; simp [v]
      · change ev (cyclicDeriv 1 (lengthOnePotential K n)) = 0
        rw [cyclicDeriv_one_lengthOne, map_smul, map_pow, evalTruncAlgHom_X]
        change (n : K) • t ^ (n - 1) = 0; rw [ht_pow, smul_zero]
  have hy_pow : (jacobiMk (lengthOnePotential K n) (X (1 : Fin 2))) ^ (n - 1) = 0 := by
    rw [← map_pow, jacobiMk_eq_zero_iff]
    exact span_cyclicDeriv_le_jacobiIdeal _ (X_one_pow_mem_span_lengthOne (K := K) hn)
  have hx_zero : jacobiMk (lengthOnePotential K n) (X (0 : Fin 2)) = 0 :=
    (jacobiMk_eq_zero_iff _ _).mpr
      (span_cyclicDeriv_le_jacobiIdeal _ (X_zero_mem_span_lengthOne (K := K) n))
  let invFun : Q →ₐ[K] JacobiAlgebra (lengthOnePotential K n) :=
    Ideal.Quotient.liftₐ _ (Polynomial.aeval (jacobiMk (lengthOnePotential K n) (X (1 : Fin 2))))
      fun _ hp ↦ by obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
                    rw [map_mul, map_pow, Polynomial.aeval_X, hy_pow, zero_mul]
  have hinv_gen : invFun t = jacobiMk (lengthOnePotential K n) (X (1 : Fin 2)) :=
    Polynomial.aeval_X _
  refine AlgEquiv.ofAlgHom toFun invFun
    (Ideal.Quotient.algHom_ext K (Polynomial.algHom_ext <| by
      dsimp only [AlgHom.comp_apply, AlgHom.id_apply]
      change toFun (invFun t) = t
      rw [hinv_gen]
      dsimp only [toFun]
      rw [jacobiLiftOfFiltrationLe_jacobiMk, evalTruncAlgHom_X]
      rfl))
    (AlgHom.ext fun z ↦ by
      obtain ⟨f, rfl⟩ := jacobiMk_surjective (lengthOnePotential K n) z
      dsimp only [AlgHom.comp_apply, AlgHom.id_apply, toFun]
      rw [jacobiLiftOfFiltrationLe_jacobiMk, evalTruncAlgHom_apply, map_sum,
        jacobiMk_eq_truncSum (filtrationTwoSided_pred_le_span_lengthOne (K := K) hn) f]
      refine Finset.sum_congr rfl fun u hu ↦ ?_; clear hu
      rw [map_smul, map_monomial_one_eq_lift]; congr 1
      induction u using FreeMonoid.recOn with | ofList l =>
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, map_mul, map_mul,
            FreeMonoid.lift_eval_of, ih]; congr 1; fin_cases a
          · change invFun 0 = jacobiMk (lengthOnePotential K n) (X 0); rw [map_zero, hx_zero]
          · exact hinv_gen)

/-- The completed Jacobi algebra of `x ^ 2 + y ^ n` (`2 ≤ n`) has dimension `n - 1`. -/
theorem finrank_jacobiAlgebra_lengthOne {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (JacobiAlgebra (lengthOnePotential K n)) = n - 1 := by
  let _ := ‹CharZero K›
  rw [(jacobiAlgebraLengthOneAlgEquiv (K := K) hn).toLinearEquiv.finrank_eq,
    finrank_quotient_span_eq_natDegree, Polynomial.natDegree_X_pow]

/-- The completed Jacobi algebra of `x ^ 2 + y ^ n` (`2 ≤ n`) is commutative. -/
theorem jacobiAlgebraLengthOne_mul_comm {n : ℕ} (hn : 2 ≤ n)
    (a b : JacobiAlgebra (lengthOnePotential K n)) : a * b = b * a := by
  let _ := ‹CharZero K›
  let e := jacobiAlgebraLengthOneAlgEquiv (K := K) hn
  apply e.injective; rw [map_mul, map_mul, mul_comm]

/-- Since `JacobiAlgebra (x ^ 2 + y ^ n)` is commutative, its abelianization has dimension `n - 1`.
-/
theorem finrank_abelianization_jacobiAlgebra_lengthOne {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (Algebra.Group.Abelianization (JacobiAlgebra (lengthOnePotential K n))) =
      n - 1 := by
  rw [(Algebra.abelianizationAlgEquivOfMulComm (R := K)
    (jacobiAlgebraLengthOne_mul_comm (K := K) hn)).toLinearEquiv.finrank_eq]
  exact finrank_jacobiAlgebra_lengthOne (K := K) hn

private theorem lengthTwo_rel_consequences {B : Type*} [Ring B] [Algebra K B] {a b : B}
    (hr0 : b ^ 2 + (4 : K) • a ^ 3 = 0) (hr1 : a * b + b * a = 0) :
    a ^ 3 * b = 0 ∧ a ^ 6 = 0 ∧
      (∀ u : FreeMonoid (Fin 2),
        (∃ (c : K) (k : Fin 6), FreeMonoid.lift (Fin.cases a (fun _ ↦ b)) u = c • a ^ k.1) ∨
        (∃ (c : K) (k : Fin 3), FreeMonoid.lift (Fin.cases a (fun _ ↦ b)) u = c • (a ^ k.1 * b))) ∧
      (∀ u : FreeMonoid (Fin 2), 6 ≤ u.toList.length →
        FreeMonoid.lift (Fin.cases a (fun _ ↦ b)) u = 0) := by
  have hba : b * a = -(a * b) := eq_neg_of_add_eq_zero_right hr1
  have hb2 : b ^ 2 = -((4 : K) • a ^ 3) := eq_neg_of_add_eq_zero_left hr0
  have hb_ak : ∀ k : ℕ, b * a ^ k = ((-1 : K) ^ k) • (a ^ k * b) := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ihm => rw [pow_succ', ← mul_assoc, hba, neg_mul, mul_assoc, ihm, mul_smul_comm,
        ← neg_smul, ← mul_assoc, pow_succ', neg_one_mul]
  have ha3b : a ^ 3 * b = 0 := by
    have h0 : b * (b ^ 2 + (4 : K) • a ^ 3) - (b ^ 2 + (4 : K) • a ^ 3) * b = 0 := by
      rw [hr0, mul_zero, zero_mul, sub_self]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      show b * a ^ 3 = -(a ^ 3 * b) by have h := hb_ak 3; norm_num at h; exact h,
      show b * b ^ 2 = b ^ 2 * b by rw [sq, mul_assoc], sub_eq_add_neg, neg_add,
      add_comm (b ^ 2 * b), add_assoc, ← add_assoc (b ^ 2 * b), add_neg_cancel, zero_add,
      smul_neg, ← neg_smul, ← add_smul] at h0
    simpa [smul_smul, inv_mul_cancel₀ (by norm_num : (-(4 : K) + -(4 : K)) ≠ 0)] using
      congrArg (fun z ↦ ((-(4 : K) + -(4 : K))⁻¹) • z) h0
  have ha6 : a ^ 6 = 0 := by
    have h0 : a ^ 3 * (b ^ 2 + (4 : K) • a ^ 3) = 0 := by rw [hr0, mul_zero]
    rw [mul_add, sq, ← mul_assoc, ha3b, zero_mul, zero_add, mul_smul_comm, ← pow_add] at h0
    simpa [smul_smul, inv_mul_cancel₀ (by norm_num : (4 : K) ≠ 0)] using
      congrArg (fun z ↦ ((4 : K)⁻¹) • z) h0
  have ha_ge : ∀ m, 6 ≤ m → a ^ m = 0 := fun m hm ↦ by
    rw [show m = 6 + (m - 6) by omega, pow_add, ha6, zero_mul]
  have hab_ge : ∀ m, 3 ≤ m → a ^ m * b = 0 := fun m hm ↦ by
    rw [show m = (m - 3) + 3 by omega, pow_add, mul_assoc, ha3b, mul_zero]
  have hred : ∀ l : List (Fin 2), ∃ (c : K) (k : ℕ) (r : Fin 2),
      FreeMonoid.lift (Fin.cases a (fun _ ↦ b)) (FreeMonoid.ofList l) =
        c • (a ^ k * b ^ r.1) ∧ l.length ≤ k + r.1 := fun l ↦ by
    induction l with
    | nil => exact ⟨1, 0, 0, by simp, by simp⟩
    | cons i l ih =>
      obtain ⟨c, k, r, hrec, hdeg⟩ := ih
      rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, hrec]; fin_cases i
      · exact ⟨c, k + 1, r, by simp [pow_succ', mul_assoc], by simp; omega⟩
      · fin_cases r
        · refine ⟨c * (-1 : K) ^ k, k, 1, ?_, by simp; omega⟩
          dsimp; rw [show Fin.cases a (fun _ ↦ b) (1 : Fin 2) = b from rfl, pow_zero, mul_one,
            pow_one, mul_smul_comm, hb_ak, smul_smul]
        · refine ⟨c * (-1 : K) ^ k * (-4 : K), k + 3, 0, ?_, by simp; omega⟩
          dsimp; rw [show Fin.cases a (fun _ ↦ b) (1 : Fin 2) = b from rfl, pow_one, pow_zero,
            mul_one, mul_smul_comm, ← mul_assoc, hb_ak, smul_mul_assoc, mul_assoc, ← sq, hb2,
            mul_neg, mul_smul_comm, smul_neg, smul_neg, smul_smul, smul_smul, ← pow_add,
            ← neg_smul]; congr 1; ring
  refine ⟨ha3b, ha6, fun u ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨c, k, r, hrec, _⟩ := hred u.toList; rw [FreeMonoid.ofList_toList] at hrec; fin_cases r
    · left; by_cases hk : k < 6
      · exact ⟨c, ⟨k, hk⟩, by simpa using hrec⟩
      · exact ⟨0, ⟨0, by omega⟩, by simp only [pow_zero, mul_one] at hrec ⊢
                                    rw [hrec, ha_ge k (by omega), smul_zero, zero_smul]⟩
    · right; by_cases hk : k < 3
      · exact ⟨c, ⟨k, hk⟩, by simpa using hrec⟩
      · exact ⟨0, ⟨0, by omega⟩, by simp only [pow_one] at hrec
                                    rw [hrec, hab_ge k (by omega), smul_zero, zero_smul]⟩
  · obtain ⟨c, k, r, hrec, hdeg⟩ := hred u.toList; rw [FreeMonoid.ofList_toList] at hrec; rw [hrec]
    fin_cases r
    · simp only [pow_zero, mul_one] at hdeg ⊢; rw [ha_ge k (by omega), smul_zero]
    · simp only [pow_one] at hdeg ⊢; rw [hab_ge k (by omega), smul_zero]

/-- `filtrationTwoSided 6` lies in the cyclic-derivative span of `x * y ^ 2 + x ^ 4`. -/
theorem filtrationTwoSided_six_le_span_lengthTwo :
    filtrationTwoSided 6 ≤
      TwoSidedIdeal.span (Set.range fun i : Fin 2 ↦ cyclicDeriv i (lengthTwoPotential K)) := by
  let S := TwoSidedIdeal.span (Set.range fun i : Fin 2 ↦ cyclicDeriv i (lengthTwoPotential K))
  let q := Ideal.Quotient.mkₐ K S.asIdeal
  have hcon := lengthTwo_rel_consequences (K := K) (a := q (X (0 : Fin 2))) (b := q (X 1))
    (by rw [← map_pow, ← map_pow, ← map_smul, ← map_add, ← cyclicDeriv_zero_lengthTwo]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span ⟨0, rfl⟩)))
    (by rw [← map_mul, ← map_mul, ← map_add, ← cyclicDeriv_one_lengthTwo]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span ⟨1, rfl⟩)))
  rw [filtrationTwoSided_le_iff_wordsOfLength]; intro u hu
  refine TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  change q (monomial u 1) = 0
  rw [map_monomial_one_eq_lift, show (fun i : Fin 2 ↦ q (X i)) = Fin.cases (q (X 0))
    (fun _ ↦ q (X 1)) by ext i; fin_cases i <;> rfl]
  exact hcon.2.2.2 u (le_of_eq (mem_wordsOfLength.mp hu).symm)

/-- `filtrationTwoSided 7` lies in the cyclic-derivative span of `x * y ^ 2 + x ^ 4`. -/
theorem filtrationTwoSided_seven_le_span_lengthTwo :
    filtrationTwoSided 7 ≤
      TwoSidedIdeal.span (Set.range fun i : Fin 2 ↦ cyclicDeriv i (lengthTwoPotential K)) :=
  (filtrationTwoSided_antitone (by decide : 6 ≤ 7)).trans
    (filtrationTwoSided_six_le_span_lengthTwo (K := K))

/-- The completed Jacobi algebra of `x * y ^ 2 + x ^ 4` is finite-dimensional over `K`. -/
theorem finiteDimensional_jacobiAlgebra_lengthTwo :
    FiniteDimensional K (JacobiAlgebra (lengthTwoPotential K)) :=
  finiteDimensional_jacobiAlgebra_of_filtration_le
    (filtrationTwoSided_six_le_span_lengthTwo (K := K))

private def lengthTwoRepAlgHom {B : Type*} [Ring B] [Algebra K B] {a b : B}
    (hr0 : b ^ 2 + (4 : K) • a ^ 3 = 0) (hr1 : a * b + b * a = 0) :
    JacobiAlgebra (lengthTwoPotential K) →ₐ[K] B :=
  jacobiLiftOfFiltrationLe (filtrationTwoSided_six_le_span_lengthTwo (K := K))
    (evalTruncAlgHom 6 (by decide) (Fin.cases a (fun _ ↦ b)) fun u hu ↦
      (lengthTwo_rel_consequences (K := K) hr0 hr1).2.2.2 u
        (le_of_eq (mem_wordsOfLength.mp hu).symm))
    fun i ↦ by
      fin_cases i
      · change evalTruncAlgHom 6 _ _ _ (cyclicDeriv 0 (lengthTwoPotential K)) = 0
        rw [cyclicDeriv_zero_lengthTwo, map_add, map_smul, map_pow, map_pow, evalTruncAlgHom_X,
          evalTruncAlgHom_X]; exact hr0
      · change evalTruncAlgHom 6 _ _ _ (cyclicDeriv 1 (lengthTwoPotential K)) = 0
        rw [cyclicDeriv_one_lengthTwo, map_add, map_mul, map_mul, evalTruncAlgHom_X,
          evalTruncAlgHom_X]; exact hr1

private theorem lengthTwoRepAlgHom_X0 {B : Type*} [Ring B] [Algebra K B] {a b : B}
    (hr0 : b ^ 2 + (4 : K) • a ^ 3 = 0) (hr1 : a * b + b * a = 0) :
    lengthTwoRepAlgHom hr0 hr1 (jacobiMk (lengthTwoPotential K) (X (0 : Fin 2))) = a := by
  rw [lengthTwoRepAlgHom, jacobiLiftOfFiltrationLe_jacobiMk, evalTruncAlgHom_X]; rfl

private theorem lengthTwoRepAlgHom_X1 {B : Type*} [Ring B] [Algebra K B] {a b : B}
    (hr0 : b ^ 2 + (4 : K) • a ^ 3 = 0) (hr1 : a * b + b * a = 0) :
    lengthTwoRepAlgHom hr0 hr1 (jacobiMk (lengthTwoPotential K) (X (1 : Fin 2))) = b := by
  rw [lengthTwoRepAlgHom, jacobiLiftOfFiltrationLe_jacobiMk, evalTruncAlgHom_X]; rfl

/-- The completed Jacobi algebra of `x * y ^ 2 + x ^ 4` is genuinely noncommutative. -/
theorem jacobiMk_lengthTwo_not_comm :
    jacobiMk (lengthTwoPotential K) (X (0 : Fin 2)) * jacobiMk (lengthTwoPotential K) (X 1) ≠
      jacobiMk (lengthTwoPotential K) (X 1) * jacobiMk (lengthTwoPotential K) (X 0) := by
  intro h
  have h7 := congrArg (fun a ↦ ((lengthTwoRepAlgHom (K := K) (rep9_rel0 (K := K))
    (rep9_rel1 (K := K)) a) (Pi.single 0 (1 : K))) 7) h
  rw [map_mul, map_mul, lengthTwoRepAlgHom_X0, lengthTwoRepAlgHom_X1] at h7
  change rep9Lx K (rep9Ly K (Pi.single 0 (1 : K))) 7 =
    rep9Ly K (rep9Lx K (Pi.single 0 (1 : K))) 7 at h7
  simp only [rep9Lx, rep9Ly, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same] at h7
  exact (by norm_num : (2 : K) ≠ 0) (by linear_combination h7)

/-- Exact dimension of `JacobiAlgebra (x * y ^ 2 + x ^ 4)`: `Module.finrank K = 9`. -/
theorem finrank_jacobiAlgebra_lengthTwo :
    Module.finrank K (JacobiAlgebra (lengthTwoPotential K)) = 9 := by
  have : FiniteDimensional K (JacobiAlgebra (lengthTwoPotential K)) :=
    finiteDimensional_jacobiAlgebra_lengthTwo (K := K)
  let a := jacobiMk (lengthTwoPotential K) (X (0 : Fin 2))
  let b := jacobiMk (lengthTwoPotential K) (X (1 : Fin 2))
  obtain ⟨hr0, hr1⟩ := lengthTwo_mk_rels (K := K)
  have hcon := lengthTwo_rel_consequences (K := K) hr0 hr1
  have hle : Module.finrank K (JacobiAlgebra (lengthTwoPotential K)) ≤ 9 := by
    refine (finrank_le_card_of_span_range (Sum.elim (fun k : Fin 6 ↦ a ^ k.1)
      (fun k : Fin 3 ↦ a ^ k.1 * b)) <| eq_top_iff.mpr fun z _ ↦ ?_).trans_eq (by decide)
    obtain ⟨f, rfl⟩ := jacobiMk_surjective (lengthTwoPotential K) z
    rw [jacobiMk_eq_truncSum (filtrationTwoSided_six_le_span_lengthTwo (K := K)) f]
    refine Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ ?_
    rw [map_monomial_one_eq_lift, show (fun i : Fin 2 ↦ jacobiMk (lengthTwoPotential K) (X i)) =
      Fin.cases a (fun _ ↦ b) by ext i; fin_cases i <;> rfl]
    rcases hcon.2.2.1 u with ⟨c, k, hck⟩ | ⟨c, k, hck⟩
    · rw [hck]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Sum.inl k, rfl⟩)
    · rw [hck]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Sum.inr k, rfl⟩)
  let φ := lengthTwoRepAlgHom (K := K) (rep9_rel0 (K := K)) (rep9_rel1 (K := K))
  have ha : φ a = rep9Lx K := lengthTwoRepAlgHom_X0 _ _
  have hb : φ b = rep9Ly K := lengthTwoRepAlgHom_X1 _ _
  have hge : 9 ≤ Module.finrank K (JacobiAlgebra (lengthTwoPotential K)) := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective
      (f := (LinearMap.applyₗ (Pi.single 0 (1 : K))).comp φ.toLinearMap) fun w ↦ by
        refine ⟨w 0 • 1 + w 1 • a + w 2 • a ^ 2 + w 3 • a ^ 3 + w 4 • a ^ 4 + w 5 • a ^ 5 +
          w 6 • b + w 7 • (a * b) + w 8 • (a ^ 2 * b), funext fun i ↦ ?_⟩
        have hmul : ∀ (S T : Module.End K (Fin 9 → K)) v, (S * T) v = S (T v) := fun _ _ _ ↦ rfl
        have hone : ∀ v : Fin 9 → K, (1 : Module.End K (Fin 9 → K)) v = v := fun _ ↦ rfl
        simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
          map_one, map_mul, ha, hb, pow_succ', pow_zero, hmul, hone]
        fin_cases i <;> simp [rep9Lx, rep9Ly]
  omega

/-- Exact dimension of the abelianization of `JacobiAlgebra (x * y ^ 2 + x ^ 4)`:
`Module.finrank K = 5` (witnessing Toda's drop `9 = 5 + 1 * 2^2`). -/
theorem finrank_abelianization_jacobiAlgebra_lengthTwo :
    Module.finrank K (Algebra.Group.Abelianization (JacobiAlgebra (lengthTwoPotential K))) = 5 := by
  have : FiniteDimensional K (JacobiAlgebra (lengthTwoPotential K)) :=
    finiteDimensional_jacobiAlgebra_lengthTwo (K := K)
  let π := Algebra.toAbelianization K (A := JacobiAlgebra (lengthTwoPotential K))
  let xbar := π (jacobiMk (lengthTwoPotential K) (X (0 : Fin 2)))
  let ybar := π (jacobiMk (lengthTwoPotential K) (X (1 : Fin 2)))
  obtain ⟨hr0_mk, hr1_mk⟩ := lengthTwo_mk_rels (K := K)
  have hxy_zero : xbar * ybar = 0 := by
    have h0 : xbar * ybar + ybar * xbar = 0 := by
      simpa only [map_add, map_mul, map_zero] using congrArg π hr1_mk
    rw [mul_comm ybar xbar, ← two_smul K] at h0
    simpa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0)] using
      congrArg (fun z ↦ ((2 : K)⁻¹) • z) h0
  have hy2 : ybar ^ 2 + (4 : K) • xbar ^ 3 = 0 := by
    simpa only [map_add, map_smul, map_pow, map_zero] using congrArg π hr0_mk
  have hx4 : xbar ^ 4 = 0 := by
    have h0 : xbar * (ybar ^ 2 + (4 : K) • xbar ^ 3) = 0 := by rw [hy2, mul_zero]
    rw [mul_add, sq, ← mul_assoc, hxy_zero, zero_mul, zero_add, mul_smul_comm, ← pow_succ'] at h0
    simpa [smul_smul, inv_mul_cancel₀ (by norm_num : (4 : K) ≠ 0)] using
      congrArg (fun z ↦ ((4 : K)⁻¹) • z) h0
  have hle : Module.finrank K
      (Algebra.Group.Abelianization (JacobiAlgebra (lengthTwoPotential K))) ≤ 5 :=
    (finrank_le_card_of_span_range (Sum.elim (fun k : Fin 4 ↦ xbar ^ k.1) (fun _ : Unit ↦ ybar)) <|
      eq_top_iff.mpr fun z _ ↦ by
        obtain ⟨w, rfl⟩ := Algebra.toAbelianization_surjective K z
        obtain ⟨f, rfl⟩ := jacobiMk_surjective (lengthTwoPotential K) w
        rw [jacobiMk_eq_truncSum (filtrationTwoSided_six_le_span_lengthTwo (K := K)) f, map_sum]
        refine Submodule.sum_mem _ fun u _ ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ _ ?_
        have hcon := lengthTwo_rel_consequences (K := K) hy2
          (by rw [mul_comm ybar xbar, hxy_zero, add_zero])
        change (π.comp (jacobiMk (lengthTwoPotential K))) (monomial u 1) ∈ _
        rw [map_monomial_one_eq_lift, show (fun i : Fin 2 ↦ (π.comp
          (jacobiMk (lengthTwoPotential K))) (X i)) = Fin.cases xbar (fun _ ↦ ybar) by
            ext i; fin_cases i <;> rfl]
        rcases hcon.2.2.1 u with ⟨c, k, hck⟩ | ⟨c, k, hck⟩
        · rw [hck]; by_cases hk : k.1 < 4
          · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Sum.inl ⟨k.1, hk⟩, rfl⟩)
          · rw [show k.1 = 4 + (k.1 - 4) by omega, pow_add, hx4, zero_mul, smul_zero]
            exact Submodule.zero_mem _
        · rw [hck]; cases hk0 : k.1 with
          | zero => rw [pow_zero, one_mul]
                    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Sum.inr (), rfl⟩)
          | succ m => rw [pow_succ, mul_assoc, hxy_zero, mul_zero, smul_zero]
                      exact Submodule.zero_mem _).trans_eq (by decide)
  have hrel1 : rep5Mx K * rep5My K + rep5My K * rep5Mx K = 0 := by
    rw [rep5_Mx_mul_My, rep5_My_mul_Mx, add_zero]
  let rep5Jac := lengthTwoRepAlgHom (K := K) (rep5_rel0 (K := K)) hrel1
  have hcomm5 : ∀ a' b', rep5Jac a' * rep5Jac b' = rep5Jac b' * rep5Jac a' := by
    let v5 : Fin 2 → Module.End K (Fin 5 → K) := Fin.cases (rep5Mx K) (fun _ ↦ rep5My K)
    have hgen : ∀ i j : Fin 2, v5 i * v5 j = v5 j * v5 i := fun i j ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · change rep5Mx K * rep5My K = rep5My K * rep5Mx K; rw [rep5_Mx_mul_My, rep5_My_mul_Mx]
      · change rep5My K * rep5Mx K = rep5Mx K * rep5My K; rw [rep5_Mx_mul_My, rep5_My_mul_Mx]
      · rfl
    have hsingle : ∀ (i : Fin 2) (v : FreeMonoid (Fin 2)),
        v5 i * FreeMonoid.lift v5 v = FreeMonoid.lift v5 v * v5 i := fun i v ↦ by
      induction v using FreeMonoid.recOn with | ofList l =>
        induction l with
        | nil => simp
        | cons j l ih => rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of,
            ← mul_assoc, hgen i j, mul_assoc, ih, ← mul_assoc]
    have hlift_comm : ∀ u v : FreeMonoid (Fin 2),
        FreeMonoid.lift v5 u * FreeMonoid.lift v5 v = FreeMonoid.lift v5 v * FreeMonoid.lift v5 u :=
      fun u v ↦ by induction u using FreeMonoid.recOn with | ofList l =>
        induction l with
        | nil => simp
        | cons i l ih => rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of,
            mul_assoc, ih, ← mul_assoc, hsingle i v, mul_assoc]
    intro a' b'
    obtain ⟨f, rfl⟩ := jacobiMk_surjective (lengthTwoPotential K) a'
    obtain ⟨g, rfl⟩ := jacobiMk_surjective (lengthTwoPotential K) b'
    simp only [rep5Jac, lengthTwoRepAlgHom, jacobiLiftOfFiltrationLe_jacobiMk,
      evalTruncAlgHom_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (coeff u f), hlift_comm u v]
  let rep5Ab := Algebra.abelianizationLiftOfComm rep5Jac hcomm5
  have hrep5x : rep5Ab xbar = rep5Mx K := by
    dsimp only [rep5Ab, xbar]
    rw [Algebra.abelianizationLiftOfComm_toAbelianization,
      lengthTwoRepAlgHom_X0 (rep5_rel0 (K := K)) hrel1]
  have hrep5y : rep5Ab ybar = rep5My K := by
    dsimp only [rep5Ab, ybar]
    rw [Algebra.abelianizationLiftOfComm_toAbelianization,
      lengthTwoRepAlgHom_X1 (rep5_rel0 (K := K)) hrel1]
  have hge : 5 ≤ Module.finrank K
      (Algebra.Group.Abelianization (JacobiAlgebra (lengthTwoPotential K))) := by
      simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective
        (f := (LinearMap.applyₗ (Pi.single 0 (1 : K))).comp rep5Ab.toLinearMap) fun w ↦ by
          refine ⟨w 0 • 1 + w 1 • xbar + w 2 • xbar ^ 2 + w 3 • xbar ^ 3 + w 4 • ybar,
            funext fun i ↦ ?_⟩
          have hmul : ∀ (S T : Module.End K (Fin 5 → K)) v, (S * T) v = S (T v) := fun _ _ _ ↦ rfl
          have hone : ∀ v : Fin 5 → K, (1 : Module.End K (Fin 5 → K)) v = v := fun _ ↦ rfl
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
            map_one, map_mul, hrep5x, hrep5y, pow_succ', pow_zero, hmul, hone]
          fin_cases i <;> simp [rep5Mx, rep5My]
  omega

/-- **Noncommutative vs.\ commutative $9$-dimensional separation witness**:
`JacobiAlgebra (x * y ^ 2 + x ^ 4)` and `JacobiAlgebra (x ^ 2 + y ^ 10)` both have dimension `9`
over `K`, yet are non-isomorphic as `K`-algebras. -/
theorem isEmpty_algEquiv_jacobiAlgebra_lengthTwo_lengthOne :
    IsEmpty (JacobiAlgebra (lengthTwoPotential K) ≃ₐ[K]
      JacobiAlgebra (lengthOnePotential K 10)) :=
  ⟨fun e ↦ by
    have h := (Algebra.abelianizationAlgEquivOfAlgEquiv e).toLinearEquiv.finrank_eq
    rw [finrank_abelianization_jacobiAlgebra_lengthTwo,
      finrank_abelianization_jacobiAlgebra_lengthOne (by decide)] at h; omega⟩

/-- Toda-type dimension decomposition witness: for `g = x * y ^ 2 + x ^ 4`,
`dim Jac(g) = dim Jac(g)^ab + 1 * 2^2` (`9 = 5 + 4`). -/
theorem finrank_jacobiAlgebra_lengthTwo_eq_abelianization_add_four :
    Module.finrank K (JacobiAlgebra (lengthTwoPotential K)) =
      Module.finrank K (Algebra.Group.Abelianization (JacobiAlgebra (lengthTwoPotential K))) +
        1 * 2 ^ 2 := by
  rw [finrank_jacobiAlgebra_lengthTwo, finrank_abelianization_jacobiAlgebra_lengthTwo]; rfl

end CharZeroWitnesses

end ConcreteWitnesses

end TauCeti.WordSeries
