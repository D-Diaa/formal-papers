module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Equivalence-Relation Kronecker Symbols and Partition Join-Gram Matrices

This module develops the Kronecker indicator symbols and join-Gram matrices associated with
equivalence relations (set partitions) `Setoid ι` on a finite index type `ι`. Given an equivalence
relation `ε : Setoid ι` and an index tuple `x : ι → α`, the Kronecker indicator
`Setoid.kroneckerDelta ε x` takes the value `1` when `x` is constant on every equivalence class of
`ε` (`ε ≤ Setoid.ker x`) and `0` otherwise. Multiplying two Kronecker indicators at the same tuple
collapses to the indicator of the lattice join `ε ⊔ η`, and summing over a finite alphabet `α`
produces the partition join-Gram matrix `G(ε, η) = N ^ Nat.card (Quotient (ε ⊔ η))` at
`N = Fintype.card α`.

## Main declarations

- `Setoid.kroneckerDelta`, `Setoid.kroneckerDelta_def`, `Setoid.kroneckerDelta_of_le_ker`,
  `Setoid.kroneckerDelta_of_not_le_ker`, `Setoid.kroneckerDelta_bot`,
  `Setoid.kroneckerDelta_mul`: Kronecker indicator `δ_ε(x) ∈ {0, 1}` and multiplicative collapse
  `δ_ε(x) * δ_η(x) = δ_{ε ⊔ η}(x)`.
- `Setoid.constOnClassesEquiv`, `Setoid.card_subtype_le_ker`, `Setoid.card_filter_le_ker`,
  `Setoid.sum_kroneckerDelta`: universal quotient-lifting equivalence
  `{x : ι → α // ε ≤ Setoid.ker x} ≃ (Quotient ε → α)` and exact alphabet summation
  `(Fintype.card α) ^ Nat.card (Quotient ε)`.
- `Setoid.gramMatrix`, `Setoid.gramMatrix_def`, `Setoid.gramMatrix_apply`,
  `Setoid.gramMatrix_symm_apply`, `Setoid.isSymm_gramMatrix`, `Setoid.gramMatrix_self`,
  `Setoid.gramMatrix_bot_left`, `Setoid.gramMatrix_bot_right`, `Setoid.gramMatrix_top_left`,
  `Setoid.gramMatrix_top_right`: join-Gram matrix `G(ε, η) = N ^ Nat.card (Quotient (ε ⊔ η))` and
  its symmetry, diagonal, and boundary evaluations.
- `Setoid.sum_kroneckerDelta_mul`, `Setoid.quadForm_gramMatrix_eq_sum_sq`,
  `Setoid.quadForm_gramMatrix_nat_nonneg`, `Setoid.posSemidef_gramMatrix_nat`: inner-product
  factorization over `ι → α`, sum-of-squares quadratic-form identity at natural loop parameter
  `N = n`, and positive semidefiniteness over `ℝ`.
- `Setoid.gramMatrix_fin_two_bot_top`, `Setoid.exists_not_posSemidef_gramMatrix_fin_two`: concrete
  evaluation and non-positivity witness at non-integer parameter `N = 1 / 2` on `Fin 2`.
-/

public section

open Finset

namespace Setoid

section KroneckerDelta

variable {ι α R : Type*}

/-- Generalized Kronecker indicator `δ_ε(x) ∈ {0, 1}` of an equivalence relation `ε : Setoid ι` at
a tuple `x : ι → α`, equal to `1` when `x` is constant on every equivalence class of `ε`
(`ε ≤ Setoid.ker x`) and `0` otherwise. -/
noncomputable def kroneckerDelta [Zero R] [One R] (ε : Setoid ι) (x : ι → α) : R := by
  classical
  exact if ε ≤ Setoid.ker x then 1 else 0

/-- Definitional `if`-formula for `Setoid.kroneckerDelta`. -/
theorem kroneckerDelta_def [Zero R] [One R] (ε : Setoid ι) (x : ι → α) [Decidable (ε ≤ ker x)] :
    kroneckerDelta (R := R) ε x = if ε ≤ ker x then 1 else 0 := by
  classical
  rw [kroneckerDelta]
  congr

/-- `kroneckerDelta ε x = 1` whenever `ε ≤ Setoid.ker x`. -/
@[simp, grind =]
theorem kroneckerDelta_of_le_ker [Zero R] [One R] {ε : Setoid ι} {x : ι → α}
    (h : ε ≤ ker x) :
    kroneckerDelta (R := R) ε x = 1 := by
  classical
  simp [kroneckerDelta, h]

/-- `kroneckerDelta ε x = 0` whenever `¬ (ε ≤ Setoid.ker x)`. -/
@[simp, grind =]
theorem kroneckerDelta_of_not_le_ker [Zero R] [One R] {ε : Setoid ι} {x : ι → α}
    (h : ¬ ε ≤ ker x) :
    kroneckerDelta (R := R) ε x = 0 := by
  classical
  simp [kroneckerDelta, h]

/-- On the discrete equivalence relation `⊥`, `kroneckerDelta ⊥ x` is identically `1`. -/
@[grind =]
theorem kroneckerDelta_bot [Zero R] [One R] (x : ι → α) :
    kroneckerDelta (R := R) (⊥ : Setoid ι) x = 1 :=
  kroneckerDelta_of_le_ker bot_le

/-- Pointwise product of two partition Kronecker indicators collapses to the indicator of the
lattice join `ε ⊔ η`. -/
theorem kroneckerDelta_mul [MulZeroOneClass R] (ε η : Setoid ι) (x : ι → α) :
    kroneckerDelta (R := R) ε x * kroneckerDelta (R := R) η x =
      kroneckerDelta (R := R) (ε ⊔ η) x := by
  by_cases hε : ε ≤ ker x <;> by_cases hη : η ≤ ker x
  · have h : ε ⊔ η ≤ ker x := sup_le hε hη
    simp [hε, hη, h]
  · have h : ¬ ε ⊔ η ≤ ker x := fun hle ↦ hη (le_sup_right.trans hle)
    simp [hε, hη, h]
  · have h : ¬ ε ⊔ η ≤ ker x := fun hle ↦ hε (le_sup_left.trans hle)
    simp [hε, hη, h]
  · have h : ¬ ε ⊔ η ≤ ker x := fun hle ↦ hε (le_sup_left.trans hle)
    simp [hε, hη, h]

/-- Universal quotient-lifting bijection between tuples `x : ι → α` constant on the classes of `ε`
(`ε ≤ Setoid.ker x`) and class assignments `Quotient ε → α`. -/
def constOnClassesEquiv (ε : Setoid ι) :
    {x : ι → α // ε ≤ ker x} ≃ (Quotient ε → α) where
  toFun x := Quotient.lift x.1 (fun _ _ h ↦ x.2 h)
  invFun f := ⟨fun i ↦ f (Quotient.mk ε i), fun _ _ h ↦ congrArg f (Quotient.sound h)⟩
  left_inv _ := rfl
  right_inv _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- Over finite index and alphabet types, the subtype of tuples `x : ι → α` satisfying
`ε ≤ Setoid.ker x` has cardinality `(Fintype.card α) ^ Nat.card (Quotient ε)`. -/
theorem card_subtype_le_ker [Fintype ι] [DecidableEq ι] [Fintype α] (ε : Setoid ι)
    {p : (ι → α) → Prop} (hp : ∀ x, p x ↔ ε ≤ ker x) [DecidablePred p] :
    Fintype.card {x : ι → α // p x} = Fintype.card α ^ Nat.card (Quotient ε) := by
  have heq : {x : ι → α // p x} ≃ (Quotient ε → α) :=
    (Equiv.subtypeEquivRight hp).trans (constOnClassesEquiv ε)
  rw [← Nat.card_eq_fintype_card, Nat.card_congr heq, Nat.card_fun, Nat.card_eq_fintype_card]

/-- Over finite index and alphabet types, the number of tuples `x : ι → α` satisfying
`ε ≤ Setoid.ker x` equals `(Fintype.card α) ^ Nat.card (Quotient ε)`. -/
theorem card_filter_le_ker [Fintype ι] [DecidableEq ι] [Fintype α] (ε : Setoid ι)
    [DecidablePred fun x : ι → α ↦ ε ≤ ker x] :
    #(univ.filter fun x : ι → α ↦ ε ≤ ker x) = Fintype.card α ^ Nat.card (Quotient ε) := by
  rw [← Fintype.card_subtype]
  exact card_subtype_le_ker ε (fun _ ↦ Iff.rfl)

/-- Summing `kroneckerDelta ε x` over all tuples `x : ι → α` yields
`(Fintype.card α) ^ Nat.card (Quotient ε)`. -/
theorem sum_kroneckerDelta [Fintype ι] [DecidableEq ι] [Fintype α] [Semiring R] (ε : Setoid ι) :
    (∑ x : ι → α, kroneckerDelta (R := R) ε x) =
      (Fintype.card α : R) ^ Nat.card (Quotient ε) := by
  classical
  have hrew : (∑ x : ι → α, kroneckerDelta (R := R) ε x) =
      ∑ x : ι → α, if ε ≤ ker x then (1 : R) else 0 :=
    sum_congr rfl fun x _ ↦ kroneckerDelta_def ε x
  rw [hrew, sum_boole, card_filter_le_ker, Nat.cast_pow]

end KroneckerDelta

section GramMatrix

variable {ι R : Type*}

/-- Join-Gram matrix `G(ε, η) = N ^ Nat.card (Quotient (ε ⊔ η))` indexed by `Setoid ι` with loop
parameter `N : R`. -/
noncomputable def gramMatrix (ι : Type*) [Semiring R] (N : R) :
    Matrix (Setoid ι) (Setoid ι) R :=
  Matrix.of fun ε η ↦ N ^ Nat.card (Quotient (ε ⊔ η))

/-- Definitional formula for `Setoid.gramMatrix`. -/
theorem gramMatrix_def [Semiring R] (N : R) :
    gramMatrix ι N = Matrix.of fun ε η ↦ N ^ Nat.card (Quotient (ε ⊔ η)) := by
  rfl

/-- Matrix entry evaluation of `Setoid.gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply [Semiring R] (N : R) (ε η : Setoid ι) :
    gramMatrix ι N ε η = N ^ Nat.card (Quotient (ε ⊔ η)) := by
  rfl

/-- Symmetry of the entries of `Setoid.gramMatrix`. -/
theorem gramMatrix_symm_apply [Semiring R] (N : R) (ε η : Setoid ι) :
    gramMatrix ι N ε η = gramMatrix ι N η ε := by
  simp only [gramMatrix_apply, sup_comm]

/-- `Setoid.gramMatrix ι N` is a symmetric matrix. -/
theorem isSymm_gramMatrix [Semiring R] (N : R) :
    (gramMatrix ι N).IsSymm :=
  Matrix.IsSymm.ext fun ε η ↦ gramMatrix_symm_apply N η ε

/-- Diagonal entry `gramMatrix ι N ε ε = N ^ Nat.card (Quotient ε)`. -/
@[grind =]
theorem gramMatrix_self [Semiring R] (N : R) (ε : Setoid ι) :
    gramMatrix ι N ε ε = N ^ Nat.card (Quotient ε) := by
  simp

/-- Left evaluation of `gramMatrix` at the discrete relation `⊥`. -/
@[grind =]
theorem gramMatrix_bot_left [Semiring R] (N : R) (η : Setoid ι) :
    gramMatrix ι N ⊥ η = N ^ Nat.card (Quotient η) := by
  simp

/-- Right evaluation of `gramMatrix` at the discrete relation `⊥`. -/
@[grind =]
theorem gramMatrix_bot_right [Semiring R] (N : R) (ε : Setoid ι) :
    gramMatrix ι N ε ⊥ = N ^ Nat.card (Quotient ε) := by
  simp

private lemma natCard_quotient_top [Nonempty ι] :
    Nat.card (Quotient (⊤ : Setoid ι)) = 1 := by
  have hsub : Subsingleton (Quotient (⊤ : Setoid ι)) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ Quotient.sound trivial⟩
  have hne : Nonempty (Quotient (⊤ : Setoid ι)) := ⟨Quotient.mk ⊤ (Classical.arbitrary ι)⟩
  exact Nat.card_unique

/-- Left evaluation of `gramMatrix` at the indiscrete relation `⊤` on a nonempty index type `ι`. -/
theorem gramMatrix_top_left [Nonempty ι] [Semiring R] (N : R) (η : Setoid ι) :
    gramMatrix ι N ⊤ η = N := by
  rw [gramMatrix_apply, top_sup_eq, natCard_quotient_top, pow_one]

/-- Right evaluation of `gramMatrix` at the indiscrete relation `⊤` on a nonempty index type `ι`. -/
theorem gramMatrix_top_right [Nonempty ι] [Semiring R] (N : R) (ε : Setoid ι) :
    gramMatrix ι N ε ⊤ = N := by
  rw [gramMatrix_symm_apply, gramMatrix_top_left]

end GramMatrix

section FactorizationAndPosSemidef

/-- Inner-product factorization of the partition Gram matrix at `N = Fintype.card α`: summing
`δ_ε(x) * δ_η(x)` over all `x : ι → α` recovers `gramMatrix ι (Fintype.card α) ε η`. -/
theorem sum_kroneckerDelta_mul {ι α R : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Semiring R] (ε η : Setoid ι) :
    (∑ x : ι → α, kroneckerDelta (R := R) ε x * kroneckerDelta (R := R) η x) =
      gramMatrix ι (Fintype.card α : R) ε η := by
  simp only [kroneckerDelta_mul, sum_kroneckerDelta, gramMatrix_apply]

/-- For every natural parameter `n : ℕ`, finite set `D : Finset (Setoid ι)` of partitions, and
weight vector `c : Setoid ι → R`, the quadratic form of `gramMatrix ι (n : R)` on `D` equals the
sum over `x : ι → Fin n` of squared linear combinations of Kronecker indicators. -/
theorem quadForm_gramMatrix_eq_sum_sq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (D : Finset (Setoid ι)) (n : ℕ) (c : Setoid ι → R) :
    (∑ ε ∈ D, ∑ η ∈ D, c ε * gramMatrix ι (n : R) ε η * c η) =
      ∑ x : ι → Fin n, (∑ ε ∈ D, c ε * kroneckerDelta (R := R) ε x) ^ 2 := by
  have hcard : (Fintype.card (Fin n) : R) = (n : R) := by simp
  calc
    (∑ ε ∈ D, ∑ η ∈ D, c ε * gramMatrix ι (n : R) ε η * c η)
      = ∑ ε ∈ D, ∑ η ∈ D, c ε *
          (∑ x : ι → Fin n,
            kroneckerDelta (R := R) ε x * kroneckerDelta (R := R) η x) * c η := by
          refine sum_congr rfl fun ε _ ↦ sum_congr rfl fun η _ ↦ ?_
          rw [sum_kroneckerDelta_mul, hcard]
    _ = ∑ ε ∈ D, ∑ η ∈ D, ∑ x : ι → Fin n,
          (c ε * kroneckerDelta (R := R) ε x) * (c η * kroneckerDelta (R := R) η x) := by
          refine sum_congr rfl fun ε _ ↦ sum_congr rfl fun η _ ↦ ?_
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun x _ ↦ ?_
          ring
    _ = ∑ x : ι → Fin n, ∑ ε ∈ D, ∑ η ∈ D,
          (c ε * kroneckerDelta (R := R) ε x) * (c η * kroneckerDelta (R := R) η x) := by
          rw [show (∑ ε ∈ D, ∑ η ∈ D, ∑ x : ι → Fin n,
                (c ε * kroneckerDelta (R := R) ε x) * (c η * kroneckerDelta (R := R) η x)) =
              ∑ ε ∈ D, ∑ x : ι → Fin n, ∑ η ∈ D,
                (c ε * kroneckerDelta (R := R) ε x) * (c η * kroneckerDelta (R := R) η x) from
              sum_congr rfl fun _ _ ↦ sum_comm]
          exact sum_comm
    _ = ∑ x : ι → Fin n, (∑ ε ∈ D, c ε * kroneckerDelta (R := R) ε x) ^ 2 := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [sq, sum_mul]
          exact sum_congr rfl fun ε _ ↦ (mul_sum D _ _).symm

/-- Over a linearly ordered commutative ring, the quadratic form of `gramMatrix ι (n : R)` over any
finset `D : Finset (Setoid ι)` is nonnegative for every `n : ℕ`. -/
theorem quadForm_gramMatrix_nat_nonneg {ι R : Type*} [Finite ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (D : Finset (Setoid ι)) (n : ℕ) (c : Setoid ι → R) :
    0 ≤ ∑ ε ∈ D, ∑ η ∈ D, c ε * gramMatrix ι (n : R) ε η * c η := by
  have := Fintype.ofFinite ι
  classical
  rw [quadForm_gramMatrix_eq_sum_sq]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma posSemidef_gramMatrix_nat_aux {ι : Type*} [Finite ι] (n : ℕ) :
    (gramMatrix ι (n : ℝ)).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext fun ε η ↦ by simp [sup_comm], fun x ↦ ?_⟩
  simp only [Finsupp.sum, star_trivial]
  exact quadForm_gramMatrix_nat_nonneg x.support n x

/-- Over `ℝ`, for any family `e : κ → Setoid ι` on a finite index type `ι`, the pulled-back
partition Gram matrix `Matrix.of fun i j ↦ gramMatrix ι (n : ℝ) (e i) (e j)` is positive
semidefinite for every natural parameter `n : ℕ`. -/
theorem posSemidef_gramMatrix_nat {ι κ : Type*} [Finite ι] (e : κ → Setoid ι) (n : ℕ) :
    (Matrix.of fun i j : κ ↦ gramMatrix ι (n : ℝ) (e i) (e j)).PosSemidef :=
  (posSemidef_gramMatrix_nat_aux n).submatrix e

end FactorizationAndPosSemidef

section Witnesses

private lemma natCard_quotient_bot_fin_two :
    Nat.card (Quotient (⊥ : Setoid (Fin 2))) = 2 := by
  have heq : Quotient (⊥ : Setoid (Fin 2)) ≃ Fin 2 :=
    { toFun := Quotient.lift id fun _ _ h ↦ h
      invFun := Quotient.mk ⊥
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On `Fin 2`, `gramMatrix (Fin 2) N ⊥ ⊥ = N ^ 2`, while `gramMatrix (Fin 2) N ⊥ ⊤ = N` and
`gramMatrix (Fin 2) N ⊤ ⊤ = N`. -/
theorem gramMatrix_fin_two_bot_top (N : ℝ) :
    gramMatrix (Fin 2) N ⊥ ⊥ = N ^ 2 ∧
      gramMatrix (Fin 2) N ⊥ ⊤ = N ∧
      gramMatrix (Fin 2) N ⊤ ⊤ = N := by
  refine ⟨?_, gramMatrix_top_right N ⊥, gramMatrix_top_left N ⊤⟩
  rw [gramMatrix_self, natCard_quotient_bot_fin_two]

/-- At the non-integer parameter `N = 1 / 2`, the `2 × 2` partition Gram submatrix indexed by
`(⊥, ⊤)` on `Fin 2` fails to be positive semidefinite, demonstrating sharpness of the
natural-parameter hypothesis in `posSemidef_gramMatrix_nat`. -/
theorem exists_not_posSemidef_gramMatrix_fin_two :
    ¬ (Matrix.of fun i j : Bool ↦
        gramMatrix (Fin 2) (1 / 2 : ℝ) (if i then ⊤ else ⊥) (if j then ⊤ else ⊥)).PosSemidef := by
  intro hpos
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpos
  let c : Bool → ℝ := fun b ↦ if b then -1 else 2
  have hval := hpos.2 c
  simp only [Fintype.sum_bool, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, c,
    Bool.false_eq_true, ↓reduceIte] at hval
  obtain ⟨h00, h01, h11⟩ := gramMatrix_fin_two_bot_top (1 / 2 : ℝ)
  have h10 : gramMatrix (Fin 2) (1 / 2 : ℝ) ⊤ ⊥ = 1 / 2 :=
    (gramMatrix_symm_apply (1 / 2 : ℝ) ⊤ ⊥).trans h01
  rw [h11, h10, h01, h00] at hval
  norm_num at hval

end Witnesses

end Setoid
