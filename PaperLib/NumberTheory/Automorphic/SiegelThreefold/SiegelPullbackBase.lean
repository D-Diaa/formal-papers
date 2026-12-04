module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelFourierJacobi
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Diagonal Pullbacks of Genus-2 Siegel Modular Forms to $\mathrm{GL}_2 \times \mathrm{GL}_2$

This module develops the algebraic foundations for restricting a genus-$2$ Siegel $q$-expansion
$F(\tau_1, z, \tau_2)$ to the diagonal locus $z = 0$, producing a bi-variable modular
$q$-expansion $F(\mathrm{diag}(\tau_1, \tau_2))$ on $\mathrm{GL}_2 \times \mathrm{GL}_2$.

## Main Definitions

- `PullTestBiQExp R`: formal bi-variable $q$-expansions
  $\sum_{n_1, n_2 \ge 0} a_{n_1, n_2} q_1^{n_1} q_2^{n_2}$ over a commutative ring $R$, equipped
  with commutative ring, $R$-module, and $R$-algebra structures, base-change `pullTestBiMap`,
  coordinate swap `pullTestBiSwap`, tensor product `pullTestTensor`, and coefficient ideal
  `pullTestBiIdeal`.
- `pullTestRFinset n₁ n₂`: the exact finite summation range
  $\{r \in \mathbb{Z} : |r| \le 2\sqrt{n_1 n_2}\}$.
- `pullTestDiagPullback`: the $R$-algebra homomorphism `SiegelQExp R →ₐ[R] PullTestBiQExp R`
  implementing $F \mapsto F(\mathrm{diag}(\tau_1, \tau_2))$.
- `PullTestIsBiCuspidal`: boundary vanishing predicate on `PullTestBiQExp R`.

## Main Results

- `pullTest_mem_rFinset_iff` and `pullTest_mem_rFinset_iff_real`: exact equivalence between
  $r \in \mathrm{pullTestRFinset}\,n_1\,n_2$, $r^2 \le 4 n_1 n_2$, and $|r| \le 2\sqrt{n_1 n_2}$.
- `pullTest_coeff_diagPullback`, `pullTest_coeff_diagPullback_matrix`, and
  `pullTest_coeff_diagPullback_eq_evalZero`: exact Fourier sum formula and Fourier--Jacobi
  specialization $z = 0$ identity.
- `pullTest_diagPullback_n2_zero`, `pullTest_diagPullback_swap`, `pullTest_diagPullback_map`,
  `pullTest_diagPullback_isBiCuspidal_of_isCuspidal`, and
  `pullTest_two_smul_diagPullback_eq_zero_of_odd`: boundary restriction, swap and base-change
  equivariance, cuspidality preservation, and odd-weight pullback vanishing.
- `pullTest_diagPullback_mem_biIdeal` and `pullTest_modPrimitive_of_diagPullback_not_mem`:
  ideal preservation and mod-$I$ primitivity transfer from pullback nonvanishing.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion

/-! ### 1. Formal Bi-Variable $q$-Expansions on $\mathrm{GL}_2 \times \mathrm{GL}_2$ -/

section BiVariableQExp

variable {R S : Type*}

/-- Formal bi-variable $q$-expansion $\sum_{n_1, n_2 \ge 0} a_{n_1, n_2} q_1^{n_1} q_2^{n_2}$
representing a modular form on $\mathrm{GL}_2 \times \mathrm{GL}_2$. -/
@[ext]
structure PullTestBiQExp (R : Type*) where
  /-- The $(n_1, n_2)$-th Fourier coefficient. -/
  coeff : ℕ → ℕ → R

instance [CommRing R] : Zero (PullTestBiQExp R) where
  zero := ⟨fun _ _ ↦ 0⟩

instance [CommRing R] : One (PullTestBiQExp R) where
  one := ⟨fun n₁ n₂ ↦ if n₁ = 0 ∧ n₂ = 0 then 1 else 0⟩

instance [CommRing R] : Add (PullTestBiQExp R) where
  add A B := ⟨fun n₁ n₂ ↦ A.coeff n₁ n₂ + B.coeff n₁ n₂⟩

instance [CommRing R] : Neg (PullTestBiQExp R) where
  neg A := ⟨fun n₁ n₂ ↦ -A.coeff n₁ n₂⟩

instance [CommRing R] : Sub (PullTestBiQExp R) where
  sub A B := ⟨fun n₁ n₂ ↦ A.coeff n₁ n₂ - B.coeff n₁ n₂⟩

instance [CommRing R] : Mul (PullTestBiQExp R) where
  mul A B := ⟨fun n₁ n₂ ↦
    ∑ p₁ ∈ Finset.antidiagonal n₁, ∑ p₂ ∈ Finset.antidiagonal n₂,
      A.coeff p₁.1 p₂.1 * B.coeff p₁.2 p₂.2⟩

instance [CommRing R] : SMul ℕ (PullTestBiQExp R) where
  smul n A := ⟨fun n₁ n₂ ↦ n • A.coeff n₁ n₂⟩

instance [CommRing R] : SMul ℤ (PullTestBiQExp R) where
  smul z A := ⟨fun n₁ n₂ ↦ z • A.coeff n₁ n₂⟩

/-- Embedding of `PullTestBiQExp R` into iterated formal power series
`PowerSeries (PowerSeries R)` (`q₁` outer, `q₂` inner). -/
@[expose]
def pullTestToIter (A : PullTestBiQExp R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun n₁ ↦ PowerSeries.mk fun n₂ ↦ A.coeff n₁ n₂

private lemma pullTest_coeff_toIter [Semiring R] (A : PullTestBiQExp R) (n₁ n₂ : ℕ) :
    PowerSeries.coeff n₂ (PowerSeries.coeff n₁ (pullTestToIter A)) = A.coeff n₁ n₂ := by
  simp [pullTestToIter]

private lemma pullTest_toIter_injective [Semiring R] :
    Function.Injective (pullTestToIter (R := R)) := by
  intro A B h
  ext n₁ n₂
  have h1 := congrArg (fun P ↦ PowerSeries.coeff n₂ (PowerSeries.coeff n₁ P)) h
  simpa [pullTest_coeff_toIter] using h1

private lemma pullTest_toIter_add [CommRing R] (A B : PullTestBiQExp R) :
    pullTestToIter (A + B) = pullTestToIter A + pullTestToIter B := by
  ext n₁ n₂; simp [pullTest_coeff_toIter]; rfl

private lemma pullTest_toIter_one [CommRing R] :
    pullTestToIter (1 : PullTestBiQExp R) = 1 := by
  ext n₁ n₂
  rw [pullTest_coeff_toIter, PowerSeries.coeff_one]
  change (if n₁ = 0 ∧ n₂ = 0 then (1 : R) else 0) = _
  by_cases h1 : n₁ = 0
  · subst h1; simp [PowerSeries.coeff_one]
  · simp [h1]

private lemma pullTest_toIter_mul [CommRing R] (A B : PullTestBiQExp R) :
    pullTestToIter (A * B) = pullTestToIter A * pullTestToIter B := by
  ext n₁ n₂
  rw [pullTest_coeff_toIter, PowerSeries.coeff_mul, map_sum]
  change (∑ p₁ ∈ Finset.antidiagonal n₁, ∑ p₂ ∈ Finset.antidiagonal n₂,
    A.coeff p₁.1 p₂.1 * B.coeff p₁.2 p₂.2) = _
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [pullTest_coeff_toIter, pullTest_coeff_toIter]

instance [CommRing R] : CommRing (PullTestBiQExp R) where
  add_assoc A B C := by ext n₁ n₂; exact add_assoc _ _ _
  zero_add A := by ext n₁ n₂; exact zero_add _
  add_zero A := by ext n₁ n₂; exact add_zero _
  nsmul n A := n • A
  nsmul_zero A := by ext n₁ n₂; exact zero_nsmul _
  nsmul_succ n A := by ext n₁ n₂; exact succ_nsmul _ _
  zsmul z A := z • A
  zsmul_zero' A := by ext n₁ n₂; exact zero_zsmul _
  zsmul_succ' n A := by ext n₁ n₂; exact SubNegMonoid.zsmul_succ' n (A.coeff n₁ n₂)
  zsmul_neg' n A := by ext n₁ n₂; exact SubNegMonoid.zsmul_neg' n (A.coeff n₁ n₂)
  neg_add_cancel A := by ext n₁ n₂; exact neg_add_cancel _
  add_comm A B := by ext n₁ n₂; exact add_comm _ _
  sub_eq_add_neg A B := by ext n₁ n₂; exact sub_eq_add_neg _ _
  left_distrib A B C := by
    apply pullTest_toIter_injective
    rw [pullTest_toIter_mul, pullTest_toIter_add, pullTest_toIter_add,
      pullTest_toIter_mul, pullTest_toIter_mul, left_distrib]
  right_distrib A B C := by
    apply pullTest_toIter_injective
    rw [pullTest_toIter_mul, pullTest_toIter_add, pullTest_toIter_add,
      pullTest_toIter_mul, pullTest_toIter_mul, right_distrib]
  zero_mul A := by
    ext n₁ n₂
    change (∑ p₁ ∈ Finset.antidiagonal n₁, ∑ p₂ ∈ Finset.antidiagonal n₂,
      (0 : R) * A.coeff p₁.2 p₂.2) = 0
    simp
  mul_zero A := by
    ext n₁ n₂
    change (∑ p₁ ∈ Finset.antidiagonal n₁, ∑ p₂ ∈ Finset.antidiagonal n₂,
      A.coeff p₁.1 p₂.1 * (0 : R)) = 0
    simp
  one_mul A := by
    apply pullTest_toIter_injective
    rw [pullTest_toIter_mul, pullTest_toIter_one, one_mul]
  mul_one A := by
    apply pullTest_toIter_injective
    rw [pullTest_toIter_mul, pullTest_toIter_one, mul_one]
  mul_assoc A B C := by
    apply pullTest_toIter_injective
    simp only [pullTest_toIter_mul, mul_assoc]
  mul_comm A B := by
    apply pullTest_toIter_injective
    simp only [pullTest_toIter_mul, mul_comm]

@[simp]
theorem pullTest_coeff_zero [CommRing R] (n₁ n₂ : ℕ) :
    (0 : PullTestBiQExp R).coeff n₁ n₂ = 0 := rfl

@[simp]
theorem pullTest_coeff_one [CommRing R] (n₁ n₂ : ℕ) :
    (1 : PullTestBiQExp R).coeff n₁ n₂ = if n₁ = 0 ∧ n₂ = 0 then 1 else 0 := rfl

@[simp]
theorem pullTest_coeff_add [CommRing R] (A B : PullTestBiQExp R) (n₁ n₂ : ℕ) :
    (A + B).coeff n₁ n₂ = A.coeff n₁ n₂ + B.coeff n₁ n₂ := rfl

@[simp]
theorem pullTest_coeff_neg [CommRing R] (A : PullTestBiQExp R) (n₁ n₂ : ℕ) :
    (-A).coeff n₁ n₂ = -A.coeff n₁ n₂ := rfl

@[simp]
theorem pullTest_coeff_sub [CommRing R] (A B : PullTestBiQExp R) (n₁ n₂ : ℕ) :
    (A - B).coeff n₁ n₂ = A.coeff n₁ n₂ - B.coeff n₁ n₂ := rfl

theorem pullTest_coeff_mul [CommRing R] (A B : PullTestBiQExp R) (n₁ n₂ : ℕ) :
    (A * B).coeff n₁ n₂ =
      ∑ p₁ ∈ Finset.antidiagonal n₁, ∑ p₂ ∈ Finset.antidiagonal n₂,
        A.coeff p₁.1 p₂.1 * B.coeff p₁.2 p₂.2 := rfl

@[simp]
theorem pullTest_coeff_sum [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → PullTestBiQExp R) (n₁ n₂ : ℕ) :
    (∑ i ∈ s, f i).coeff n₁ n₂ = ∑ i ∈ s, (f i).coeff n₁ n₂ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

instance [CommRing R] : Module R (PullTestBiQExp R) where
  smul c A := ⟨fun n₁ n₂ ↦ c * A.coeff n₁ n₂⟩
  one_smul A := by ext n₁ n₂; exact one_mul _
  mul_smul c d A := by ext n₁ n₂; exact mul_assoc _ _ _
  smul_zero c := by ext _ _; exact mul_zero _
  smul_add c A B := by ext n₁ n₂; exact mul_add _ _ _
  add_smul c d A := by ext n₁ n₂; exact add_mul _ _ _
  zero_smul A := by ext n₁ n₂; exact zero_mul _

@[simp]
theorem pullTest_coeff_smul [CommRing R] (c : R) (A : PullTestBiQExp R) (n₁ n₂ : ℕ) :
    (c • A).coeff n₁ n₂ = c * A.coeff n₁ n₂ := rfl

instance [CommRing R] : Algebra R (PullTestBiQExp R) :=
  Algebra.ofModule
    (fun r A B ↦ by
      ext n₁ n₂
      simp only [pullTest_coeff_smul, pullTest_coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by ring)
    (fun r A B ↦ by
      ext n₁ n₂
      simp only [pullTest_coeff_smul, pullTest_coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ by ring)

@[simp]
theorem pullTest_coeff_algebraMap [CommRing R] (c : R) (n₁ n₂ : ℕ) :
    (algebraMap R (PullTestBiQExp R) c).coeff n₁ n₂ =
      if n₁ = 0 ∧ n₂ = 0 then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, pullTest_coeff_smul, pullTest_coeff_one]
  split_ifs <;> simp

/-- Base-change ring homomorphism on `PullTestBiQExp`. -/
@[expose]
def pullTestBiMap [CommRing R] [CommRing S] (φ : R →+* S) :
    PullTestBiQExp R →+* PullTestBiQExp S where
  toFun A := ⟨fun n₁ n₂ ↦ φ (A.coeff n₁ n₂)⟩
  map_one' := by ext n₁ n₂; simp only [pullTest_coeff_one]; split_ifs <;> simp
  map_mul' A B := by ext n₁ n₂; simp only [pullTest_coeff_mul, map_sum, map_mul]
  map_zero' := by ext _ _; exact map_zero φ
  map_add' A B := by ext n₁ n₂; exact map_add φ _ _

@[simp]
theorem pullTest_coeff_biMap [CommRing R] [CommRing S] (φ : R →+* S)
    (A : PullTestBiQExp R) (n₁ n₂ : ℕ) :
    (pullTestBiMap φ A).coeff n₁ n₂ = φ (A.coeff n₁ n₂) := rfl

/-- Coordinate swap $(n_1, n_2) \mapsto (n_2, n_1)$ on `PullTestBiQExp R`. -/
@[expose]
def pullTestBiSwap [CommRing R] : PullTestBiQExp R ≃+* PullTestBiQExp R where
  toFun A := ⟨fun n₁ n₂ ↦ A.coeff n₂ n₁⟩
  invFun A := ⟨fun n₁ n₂ ↦ A.coeff n₂ n₁⟩
  left_inv A := by ext n₁ n₂; rfl
  right_inv A := by ext n₁ n₂; rfl
  map_mul' A B := by
    ext n₁ n₂
    change (A * B).coeff n₂ n₁ = _
    rw [pullTest_coeff_mul, pullTest_coeff_mul]
    exact Finset.sum_comm
  map_add' _ _ := rfl

@[simp]
theorem pullTest_coeff_biSwap [CommRing R] (A : PullTestBiQExp R) (n₁ n₂ : ℕ) :
    (pullTestBiSwap A).coeff n₁ n₂ = A.coeff n₂ n₁ := rfl

/-- Tensor product of two elliptic $q$-expansions $(f \otimes g)(q_1, q_2) = f(q_1) g(q_2)$ in
`PullTestBiQExp R`. -/
@[expose]
def pullTestTensor [CommRing R] (f g : PowerSeries R) : PullTestBiQExp R :=
  ⟨fun n₁ n₂ ↦ PowerSeries.coeff n₁ f * PowerSeries.coeff n₂ g⟩

@[simp]
theorem pullTest_coeff_tensor [CommRing R] (f g : PowerSeries R) (n₁ n₂ : ℕ) :
    (pullTestTensor f g).coeff n₁ n₂ =
      PowerSeries.coeff n₁ f * PowerSeries.coeff n₂ g := rfl

theorem pullTest_tensor_add_left [CommRing R] (f₁ f₂ g : PowerSeries R) :
    pullTestTensor (f₁ + f₂) g = pullTestTensor f₁ g + pullTestTensor f₂ g := by
  ext n₁ n₂; simp [pullTest_coeff_tensor, add_mul]

theorem pullTest_tensor_add_right [CommRing R] (f g₁ g₂ : PowerSeries R) :
    pullTestTensor f (g₁ + g₂) = pullTestTensor f g₁ + pullTestTensor f g₂ := by
  ext n₁ n₂; simp [pullTest_coeff_tensor, mul_add]

theorem pullTest_tensor_smul_left [CommRing R] (c : R) (f g : PowerSeries R) :
    pullTestTensor (c • f) g = c • pullTestTensor f g := by
  ext n₁ n₂; simp [pullTest_coeff_tensor, mul_assoc]

theorem pullTest_tensor_smul_right [CommRing R] (c : R) (f g : PowerSeries R) :
    pullTestTensor f (c • g) = c • pullTestTensor f g := by
  ext n₁ n₂
  simp only [pullTest_coeff_tensor, pullTest_coeff_smul, map_smul, smul_eq_mul]; ring

theorem pullTest_tensor_mul [CommRing R] (f₁ f₂ g₁ g₂ : PowerSeries R) :
    pullTestTensor (f₁ * f₂) (g₁ * g₂) =
      pullTestTensor f₁ g₁ * pullTestTensor f₂ g₂ := by
  ext n₁ n₂
  rw [pullTest_coeff_tensor, pullTest_coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ _ ↦ by simp only [pullTest_coeff_tensor]; ring

/-- Coefficient ideal on `PullTestBiQExp R`: bi-variable $q$-expansions all of whose Fourier
coefficients belong to $I$. -/
@[expose]
def pullTestBiIdeal [CommRing R] (I : Ideal R) : Ideal (PullTestBiQExp R) where
  carrier := {Φ | ∀ n₁ n₂ : ℕ, Φ.coeff n₁ n₂ ∈ I}
  add_mem' hA hB n₁ n₂ := I.add_mem (hA n₁ n₂) (hB n₁ n₂)
  zero_mem' _ _ := I.zero_mem
  smul_mem' A B hB n₁ n₂ := by
    change (A * B).coeff n₁ n₂ ∈ I
    rw [pullTest_coeff_mul]
    exact I.sum_mem fun p₁ _ ↦ I.sum_mem fun p₂ _ ↦ I.mul_mem_left _ (hB p₁.2 p₂.2)

theorem pullTest_mem_biIdeal_iff [CommRing R] (I : Ideal R) (Φ : PullTestBiQExp R) :
    Φ ∈ pullTestBiIdeal I ↔ ∀ n₁ n₂ : ℕ, Φ.coeff n₁ n₂ ∈ I := Iff.rfl

end BiVariableQExp

/-! ### 2. Diagonal Pullback Homomorphism and Exact Fourier Sum Formula -/

section DiagonalPullback

variable {R S : Type*}

/-- The exact finite summation interval $\{r \in \mathbb{Z} : |r| \le 2\sqrt{n_1 n_2}\}$ for the
$(n_1, n_2)$-th Fourier coefficient of $F(\mathrm{diag}(\tau_1, \tau_2))$. -/
@[expose]
def pullTestRFinset (n₁ n₂ : ℕ) : Finset ℤ :=
  Finset.Icc (-(Nat.sqrt (4 * n₁ * n₂) : ℤ)) (Nat.sqrt (4 * n₁ * n₂) : ℤ)

/-- Integer characterization: $r \in \mathrm{pullTestRFinset}\ n_1\ n_2 \iff r^2 \le 4 n_1 n_2$. -/
theorem pullTest_mem_rFinset_iff (n₁ n₂ : ℕ) (r : ℤ) :
    r ∈ pullTestRFinset n₁ n₂ ↔ r ^ 2 ≤ 4 * (n₁ : ℤ) * (n₂ : ℤ) := by
  rw [pullTestRFinset, Finset.mem_Icc]
  have habs :
      -(Nat.sqrt (4 * n₁ * n₂) : ℤ) ≤ r ∧ r ≤ (Nat.sqrt (4 * n₁ * n₂) : ℤ) ↔
        r.natAbs ≤ Nat.sqrt (4 * n₁ * n₂) := by omega
  rw [habs, Nat.le_sqrt]
  constructor
  · intro h
    have hz : ((r.natAbs * r.natAbs : ℕ) : ℤ) ≤ ((4 * n₁ * n₂ : ℕ) : ℤ) :=
      Int.ofNat_le.mpr h
    rw [Nat.cast_mul, ← sq, Int.natAbs_sq] at hz; push_cast at hz; exact hz
  · intro h
    have hz : ((r.natAbs * r.natAbs : ℕ) : ℤ) ≤ ((4 * n₁ * n₂ : ℕ) : ℤ) := by
      rw [Nat.cast_mul, ← sq, Int.natAbs_sq]; push_cast; exact h
    exact Int.ofNat_le.mp hz

/-- Real-analytic characterization:
$r \in \mathrm{pullTestRFinset}\ n_1\ n_2 \iff |r| \le 2\sqrt{n_1 n_2}$. -/
theorem pullTest_mem_rFinset_iff_real (n₁ n₂ : ℕ) (r : ℤ) :
    r ∈ pullTestRFinset n₁ n₂ ↔
      |(r : ℝ)| ≤ 2 * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) := by
  rw [pullTest_mem_rFinset_iff]
  have hnn : (0 : ℝ) ≤ (n₁ : ℝ) * (n₂ : ℝ) := by positivity
  have hrhs : (0 : ℝ) ≤ 2 * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) := by positivity
  constructor
  · intro h
    have hR : (r : ℝ) ^ 2 ≤ 4 * (n₁ : ℝ) * (n₂ : ℝ) := by exact_mod_cast h
    have hsq : |(r : ℝ)| ^ 2 ≤ (2 * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hnn]; linarith
    simpa [abs_abs] using abs_le_of_sq_le_sq hsq hrhs
  · intro h
    have hsq : |(r : ℝ)| ^ 2 ≤ (2 * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ))) ^ 2 := by
      nlinarith [abs_nonneg (r : ℝ)]
    rw [sq_abs, mul_pow, Real.sq_sqrt hnn] at hsq
    have hR : (r : ℝ) ^ 2 ≤ 4 * (n₁ : ℝ) * (n₂ : ℝ) := by linarith
    exact_mod_cast hR

/-- `pullTestRFinset` matches `jacFormRInterval` with index $m = n_2$ and $q$-exponent $n_1$. -/
theorem pullTest_rFinset_eq_jacFormRInterval (n₁ n₂ : ℕ) :
    pullTestRFinset n₁ n₂ = jacFormRInterval n₂ n₁ := by
  ext r
  rw [pullTest_mem_rFinset_iff, jacForm_mem_rInterval_iff, jacForm_disc_eq]
  constructor <;> intro h <;> linarith

/-- Underlying map of the diagonal pullback $F(\mathrm{diag}(\tau_1, \tau_2))$:
$$a_{n_1, n_2}(\mathrm{pullback}\,F) = \sum_{|r| \le 2\sqrt{n_1 n_2}}
a\!\left(\begin{pmatrix} n_1 & r/2 \\ r/2 & n_2 \end{pmatrix}; F\right).$$ -/
@[expose]
def pullTestDiagPullbackFun [CommRing R] (F : SiegelQExp R) : PullTestBiQExp R :=
  ⟨fun n₁ n₂ ↦ ∑ r ∈ pullTestRFinset n₁ n₂, (fjExpCoeff F n₂).coeff n₁ r⟩

/-- Connection to Fourier--Jacobi specialization $z = 0$: the $(n_1, n_2)$-th pullback
coefficient equals the $q^{n_1}$-coefficient of $\phi_{n_2}(\tau_1, 0)$. -/
theorem pullTest_diagPullbackFun_eq_evalZero [CommRing R] (F : SiegelQExp R) (n₁ n₂ : ℕ) :
    (pullTestDiagPullbackFun F).coeff n₁ n₂ =
      PowerSeries.coeff n₁ (jacFormEvalZero n₂ (fjExpCoeff F n₂)) := by
  rw [jacForm_coeff_evalZero, ← pullTest_rFinset_eq_jacFormRInterval]; rfl

/-- `pullTestDiagPullbackFun` preserves the multiplicative identity `1`. -/
theorem pullTest_diagPullbackFun_one [CommRing R] :
    pullTestDiagPullbackFun (1 : SiegelQExp R) = 1 := by
  ext n₁ n₂
  rw [pullTest_coeff_one]
  change (∑ r ∈ pullTestRFinset n₁ n₂,
    (fjExpCoeff (1 : SiegelQExp R) n₂).coeff n₁ r) = _
  by_cases h2 : n₂ = 0
  · subst h2
    have hset : pullTestRFinset n₁ 0 = {0} := by
      ext r; rw [pullTest_mem_rFinset_iff, Finset.mem_singleton]
      simp only [Nat.cast_zero, mul_zero]
      exact ⟨fun h ↦ sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg r)), fun h ↦ by simp [h]⟩
    rw [hset, Finset.sum_singleton, fjExp_coeff_of_nonneg (1 : SiegelQExp R) (by simp),
      SiegelQExp.coeff_one]
    by_cases h1 : n₁ = 0
    · subst h1
      have h0 : HalfIntSym2Pos.mk 0 0 0 (by simp) = 0 := by ext <;> rfl
      simp [h0]
    · have hne : HalfIntSym2Pos.mk n₁ 0 0 (by simp) ≠ 0 := fun h0 ↦
        h1 (by simpa using congrArg HalfIntSym2Pos.n h0)
      simp [h1, hne]
  · simp only [h2, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hle := (pullTest_mem_rFinset_iff n₁ n₂ r).mp hr
    rw [fjExp_coeff_of_nonneg (1 : SiegelQExp R) hle, SiegelQExp.coeff_one]
    have hne : HalfIntSym2Pos.mk n₁ r n₂ hle ≠ 0 := fun h0 ↦
      h2 (by simpa using congrArg HalfIntSym2Pos.m h0)
    simp [hne]

/-- `pullTestDiagPullbackFun` is multiplicative with respect to Cauchy products. -/
theorem pullTest_diagPullbackFun_mul [CommRing R] (F G : SiegelQExp R) :
    pullTestDiagPullbackFun (F * G) =
      pullTestDiagPullbackFun F * pullTestDiagPullbackFun G := by
  ext n₁ n₂
  have hlhs : (pullTestDiagPullbackFun (F * G)).coeff n₁ n₂ =
      ∑ x ∈ (pullTestRFinset n₁ n₂).attach.sigma (fun r ↦
        (HalfIntSym2Pos.mk n₁ r.1 n₂
          ((pullTest_mem_rFinset_iff n₁ n₂ r.1).mp r.2)).antidiagonal),
        F.coeff x.2.1 * G.coeff x.2.2 := by
    rw [Finset.sum_sigma]
    change (∑ r ∈ pullTestRFinset n₁ n₂, (fjExpCoeff (F * G) n₂).coeff n₁ r) = _
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [fjExp_coeff_of_nonneg (F * G) ((pullTest_mem_rFinset_iff n₁ n₂ r.1).mp r.2),
      SiegelQExp.coeff_mul]
  have hrhs : (pullTestDiagPullbackFun F * pullTestDiagPullbackFun G).coeff n₁ n₂ =
      ∑ y ∈ ((Finset.antidiagonal n₁) ×ˢ (Finset.antidiagonal n₂)).sigma
        (fun q ↦ (pullTestRFinset q.1.1 q.2.1) ×ˢ (pullTestRFinset q.1.2 q.2.2)),
        (fjExpCoeff F y.1.2.1).coeff y.1.1.1 y.2.1 *
          (fjExpCoeff G y.1.2.2).coeff y.1.1.2 y.2.2 := by
    rw [pullTest_coeff_mul, Finset.sum_sigma, Finset.sum_product]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    change (∑ r₁ ∈ pullTestRFinset p₁.1 p₂.1, (fjExpCoeff F p₂.1).coeff p₁.1 r₁) *
      (∑ r₂ ∈ pullTestRFinset p₁.2 p₂.2, (fjExpCoeff G p₂.2).coeff p₁.2 r₂) = _
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.mul_sum _ _ _
  rw [hlhs, hrhs]
  refine Finset.sum_nbij'
    (fun x ↦ ⟨((x.2.1.n, x.2.2.n), (x.2.1.m, x.2.2.m)), (x.2.1.r, x.2.2.r)⟩)
    (fun y ↦
      if hy : y.1.1.1 + y.1.1.2 = n₁ ∧ y.1.2.1 + y.1.2.2 = n₂ ∧
          y.2.1 ^ 2 ≤ 4 * (y.1.1.1 : ℤ) * (y.1.2.1 : ℤ) ∧
          y.2.2 ^ 2 ≤ 4 * (y.1.1.2 : ℤ) * (y.1.2.2 : ℤ) then
        let T₁ := HalfIntSym2Pos.mk y.1.1.1 y.2.1 y.1.2.1 hy.2.2.1
        let T₂ := HalfIntSym2Pos.mk y.1.1.2 y.2.2 y.1.2.2 hy.2.2.2
        have hr : y.2.1 + y.2.2 ∈ pullTestRFinset n₁ n₂ := by
          rw [pullTest_mem_rFinset_iff]
          have hle := (T₁ + T₂).r_sq_le
          have hn : (T₁ + T₂).n = n₁ := hy.1
          have hm : (T₁ + T₂).m = n₂ := hy.2.1
          rwa [hn, hm] at hle
        ⟨⟨y.2.1 + y.2.2, hr⟩, (T₁, T₂)⟩
      else ⟨⟨0, by rw [pullTest_mem_rFinset_iff]; positivity⟩, (0, 0)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma] at hx ⊢
    have hsum := HalfIntSym2Pos.mem_antidiagonal.mp hx.2
    refine ⟨Finset.mem_product.mpr
      ⟨Finset.mem_antidiagonal.mpr (congrArg HalfIntSym2Pos.n hsum),
        Finset.mem_antidiagonal.mpr (congrArg HalfIntSym2Pos.m hsum)⟩,
      Finset.mem_product.mpr ⟨(pullTest_mem_rFinset_iff _ _ _).mpr x.2.1.r_sq_le,
        (pullTest_mem_rFinset_iff _ _ _).mpr x.2.2.r_sq_le⟩⟩
  · intro y hy
    rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal,
      Finset.mem_product, pullTest_mem_rFinset_iff, pullTest_mem_rFinset_iff] at hy
    have hcond : y.1.1.1 + y.1.1.2 = n₁ ∧ y.1.2.1 + y.1.2.2 = n₂ ∧
        y.2.1 ^ 2 ≤ 4 * (y.1.1.1 : ℤ) * (y.1.2.1 : ℤ) ∧
        y.2.2 ^ 2 ≤ 4 * (y.1.1.2 : ℤ) * (y.1.2.2 : ℤ) :=
      ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩
    rw [dite_eq_left hcond, Finset.mem_sigma]
    refine ⟨Finset.mem_attach _ _, HalfIntSym2Pos.mem_antidiagonal.mpr ?_⟩
    ext
    · exact hy.1.1
    · rfl
    · exact hy.1.2
  · intro x hx
    rw [Finset.mem_sigma] at hx
    have hsum := HalfIntSym2Pos.mem_antidiagonal.mp hx.2
    have hcond : x.2.1.n + x.2.2.n = n₁ ∧ x.2.1.m + x.2.2.m = n₂ ∧
        x.2.1.r ^ 2 ≤ 4 * (x.2.1.n : ℤ) * (x.2.1.m : ℤ) ∧
        x.2.2.r ^ 2 ≤ 4 * (x.2.2.n : ℤ) * (x.2.2.m : ℤ) :=
      ⟨congrArg HalfIntSym2Pos.n hsum, congrArg HalfIntSym2Pos.m hsum,
        x.2.1.r_sq_le, x.2.2.r_sq_le⟩
    dsimp only; rw [dite_eq_left hcond]
    apply Sigma.ext
    · exact Subtype.ext (congrArg HalfIntSym2Pos.r hsum)
    · exact heq_of_eq (Prod.ext (by ext <;> rfl) (by ext <;> rfl))
  · intro y hy
    rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal,
      Finset.mem_product, pullTest_mem_rFinset_iff, pullTest_mem_rFinset_iff] at hy
    have hcond : y.1.1.1 + y.1.1.2 = n₁ ∧ y.1.2.1 + y.1.2.2 = n₂ ∧
        y.2.1 ^ 2 ≤ 4 * (y.1.1.1 : ℤ) * (y.1.2.1 : ℤ) ∧
        y.2.2 ^ 2 ≤ 4 * (y.1.1.2 : ℤ) * (y.1.2.2 : ℤ) :=
      ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩
    dsimp only; rw [dite_eq_left hcond]; rfl
  · intro x _
    dsimp only
    rw [fjExp_coeff_matrix F x.2.1, fjExp_coeff_matrix G x.2.2]

/-- **Diagonal Pullback $R$-Algebra Homomorphism**: restriction to the diagonal
$(\tau_1, \tau_2) \mapsto \mathrm{diag}(\tau_1, \tau_2)$ defines a morphism of commutative
$R$-algebras `SiegelQExp R →ₐ[R] PullTestBiQExp R`. -/
@[expose]
def pullTestDiagPullback [CommRing R] : SiegelQExp R →ₐ[R] PullTestBiQExp R where
  toFun := pullTestDiagPullbackFun
  map_one' := pullTest_diagPullbackFun_one
  map_mul' := pullTest_diagPullbackFun_mul
  map_zero' := by
    ext n₁ n₂
    rw [pullTest_coeff_zero]
    change (∑ r ∈ pullTestRFinset n₁ n₂,
      (fjExpCoeffLin n₂ (0 : SiegelQExp R)).coeff n₁ r) = 0
    simp
  map_add' F G := by
    ext n₁ n₂
    rw [pullTest_coeff_add]
    change (∑ r ∈ pullTestRFinset n₁ n₂, (fjExpCoeffLin n₂ (F + G)).coeff n₁ r) =
      (∑ r ∈ pullTestRFinset n₁ n₂, (fjExpCoeffLin n₂ F).coeff n₁ r) +
        (∑ r ∈ pullTestRFinset n₁ n₂, (fjExpCoeffLin n₂ G).coeff n₁ r)
    rw [map_add, ← Finset.sum_add_distrib]; rfl
  commutes' c := by
    ext n₁ n₂
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, pullTest_coeff_smul]
    change (∑ r ∈ pullTestRFinset n₁ n₂,
        (fjExpCoeffLin n₂ (c • (1 : SiegelQExp R))).coeff n₁ r) =
      c * (1 : PullTestBiQExp R).coeff n₁ n₂
    rw [map_smul, ← pullTest_diagPullbackFun_one (R := R)]
    change (∑ r ∈ pullTestRFinset n₁ n₂,
        c * (fjExpCoeff (1 : SiegelQExp R) n₂).coeff n₁ r) =
      c * ∑ r ∈ pullTestRFinset n₁ n₂, (fjExpCoeff (1 : SiegelQExp R) n₂).coeff n₁ r
    rw [Finset.mul_sum]

/-- **Exact Diagonal Pullback Fourier Coefficient Formula**:
$$a_{n_1, n_2}(\mathrm{pullback}\,F) = \sum_{r \in \mathrm{pullTestRFinset}\,n_1\,n_2}
c_{\phi_{n_2}(F)}(n_1, r).$$ -/
theorem pullTest_coeff_diagPullback [CommRing R] (F : SiegelQExp R) (n₁ n₂ : ℕ) :
    (pullTestDiagPullback F).coeff n₁ n₂ =
      ∑ r ∈ pullTestRFinset n₁ n₂, (fjExpCoeff F n₂).coeff n₁ r := rfl

/-- Matrix-level diagonal pullback formula directly in terms of `F.coeff`. -/
theorem pullTest_coeff_diagPullback_matrix [CommRing R] (F : SiegelQExp R) (n₁ n₂ : ℕ) :
    (pullTestDiagPullback F).coeff n₁ n₂ =
      ∑ r ∈ (pullTestRFinset n₁ n₂).attach,
        F.coeff (HalfIntSym2Pos.mk n₁ r.1 n₂
          ((pullTest_mem_rFinset_iff n₁ n₂ r.1).mp r.2)) := by
  rw [pullTest_coeff_diagPullback, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact fjExp_coeff_of_nonneg F ((pullTest_mem_rFinset_iff n₁ n₂ r.1).mp r.2)

/-- Fourier--Jacobi specialization identity for the diagonal pullback. -/
theorem pullTest_coeff_diagPullback_eq_evalZero [CommRing R] (F : SiegelQExp R) (n₁ n₂ : ℕ) :
    (pullTestDiagPullback F).coeff n₁ n₂ =
      PowerSeries.coeff n₁ (jacFormEvalZero n₂ (fjExpCoeff F n₂)) :=
  pullTest_diagPullbackFun_eq_evalZero F n₁ n₂

/-- Boundary slice $n_2 = 0$: the diagonal pullback restricts to the Klingen boundary
$\Phi_1(F)$. -/
theorem pullTest_diagPullback_n2_zero [CommRing R] (F : SiegelQExp R) (n₁ : ℕ) :
    (pullTestDiagPullback F).coeff n₁ 0 = PowerSeries.coeff n₁ (SiegelQExp.phi1 F) := by
  rw [pullTest_coeff_diagPullback]
  have hset : pullTestRFinset n₁ 0 = {0} := by
    ext r; rw [pullTest_mem_rFinset_iff, Finset.mem_singleton]
    simp only [Nat.cast_zero, mul_zero]
    exact ⟨fun h ↦ sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg r)), fun h ↦ by simp [h]⟩
  rw [hset, Finset.sum_singleton, fjExp_coeff_of_nonneg F (by simp), SiegelQExp.coeff_phi1]
  have hT : HalfIntSym2Pos.mk n₁ 0 0 (by simp) = HalfIntSym2Pos.klingenDiag n₁ := by
    ext <;> rfl
  rw [hT]

/-- Constant term of the diagonal pullback equals $a(0; F)$. -/
theorem pullTest_diagPullback_zero_zero [CommRing R] (F : SiegelQExp R) :
    (pullTestDiagPullback F).coeff 0 0 = F.coeff 0 := by
  rw [pullTest_diagPullback_n2_zero, SiegelQExp.coeff_phi1, HalfIntSym2Pos.klingenDiag_zero]

/-- Swap equivariance: pulling back `fjExpSwap R F` swaps $(n_1, n_2)$ on `PullTestBiQExp R`. -/
theorem pullTest_diagPullback_swap [CommRing R] (F : SiegelQExp R) :
    pullTestDiagPullback (fjExpSwap R F) = pullTestBiSwap (pullTestDiagPullback F) := by
  ext n₁ n₂
  rw [pullTest_coeff_diagPullback, pullTest_coeff_biSwap, pullTest_coeff_diagPullback]
  have hrset : pullTestRFinset n₁ n₂ = pullTestRFinset n₂ n₁ := by
    ext r; rw [pullTest_mem_rFinset_iff, pullTest_mem_rFinset_iff]
    constructor <;> intro h <;> linarith
  rw [hrset]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hle : r ^ 2 ≤ 4 * (n₁ : ℤ) * (n₂ : ℤ) := by
    rw [← hrset, pullTest_mem_rFinset_iff] at hr; exact hr
  have hle' : r ^ 2 ≤ 4 * (n₂ : ℤ) * (n₁ : ℤ) := by linarith
  rw [fjExp_coeff_of_nonneg (fjExpSwap R F) hle, fjExp_coeff_swap, fjExp_coeff_of_nonneg F hle']
  rfl

/-- Base-change equivariance of the diagonal pullback under any ring homomorphism $\varphi$. -/
theorem pullTest_diagPullback_map [CommRing R] [CommRing S] (φ : R →+* S) (F : SiegelQExp R) :
    pullTestDiagPullback (SiegelQExp.map φ F) = pullTestBiMap φ (pullTestDiagPullback F) := by
  ext n₁ n₂
  rw [pullTest_coeff_diagPullback, pullTest_coeff_biMap, pullTest_coeff_diagPullback, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [fjExp_coeff_map, jacForm_coeff_map]

/-- Bi-cuspidality predicate on `PullTestBiQExp R`: all boundary coefficients $a_{n_1, 0}$ and
$a_{0, n_2}$ vanish. -/
@[expose]
def PullTestIsBiCuspidal [CommRing R] (Φ : PullTestBiQExp R) : Prop :=
  (∀ n₁ : ℕ, Φ.coeff n₁ 0 = 0) ∧ (∀ n₂ : ℕ, Φ.coeff 0 n₂ = 0)

/-- The diagonal pullback of a genus-$2$ Siegel cusp form is bi-cuspidal. -/
theorem pullTest_diagPullback_isBiCuspidal_of_isCuspidal [CommRing R] {F : SiegelQExp R}
    (hF : F.IsCuspidal) : PullTestIsBiCuspidal (pullTestDiagPullback F) := by
  refine ⟨fun n₁ ↦ ?_, fun n₂ ↦ ?_⟩
  · rw [pullTest_diagPullback_n2_zero, SiegelQExp.phi1_eq_zero_of_isCuspidal hF, map_zero]
  · rw [pullTest_coeff_diagPullback]
    have h0 : pullTestRFinset 0 n₂ = {0} := by
      ext r; rw [pullTest_mem_rFinset_iff, Finset.mem_singleton]
      simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact ⟨fun h ↦ sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg r)), fun h ↦ by simp [h]⟩
    rw [h0, Finset.sum_singleton]
    exact ((fjExp_isCuspidal_iff_fj F).mp hF |>.2 n₂).2 0 0 (jacForm_disc_zero_zero n₂)

/-- **Odd-Weight Pullback Vanishing**: for any odd weight $k$ and $\mathrm{GL}_2(\mathbb{Z})$
weight-$k$ invariant $F$, $2 \cdot \mathrm{pullback}(F) = 0$. -/
theorem pullTest_two_smul_diagPullback_eq_zero_of_odd [CommRing R] {k : ℕ} (hk : Odd k)
    {F : SiegelQExp R} (hGL2 : FjExpIsGL2WeightInvariant k F) :
    (2 : R) • pullTestDiagPullback F = 0 := by
  ext n₁ n₂
  rw [pullTest_coeff_smul, pullTest_coeff_zero, pullTest_coeff_diagPullback]
  have hpar := fjExp_hasWeightParity_of_gl2 hGL2 n₂
  set S := ∑ r ∈ pullTestRFinset n₁ n₂, (fjExpCoeff F n₂).coeff n₁ r
  have hneg : S = -S := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun r ↦ -r) (fun r ↦ -r) ?_ ?_ ?_ ?_ ?_
    · intro r hr; rw [pullTest_mem_rFinset_iff] at hr ⊢; simpa using hr
    · intro r hr; rw [pullTest_mem_rFinset_iff] at hr ⊢; simpa using hr
    · intro r _; exact neg_neg r
    · intro r _; exact neg_neg r
    · intro r _
      have hp := hpar n₁ r
      rw [hk.neg_one_pow, neg_one_mul] at hp
      rw [hp, neg_neg]
  calc (2 : R) * S = S + S := two_mul _
    _ = S + (-S) := by rw [← hneg]
    _ = 0 := add_neg_cancel _

/-- Diagonal pullback maps `SiegelQExp.qExpIdeal I` into `pullTestBiIdeal I`. -/
theorem pullTest_diagPullback_mem_biIdeal [CommRing R] (I : Ideal R) {F : SiegelQExp R}
    (hF : F ∈ SiegelQExp.qExpIdeal I) :
    pullTestDiagPullback F ∈ pullTestBiIdeal I := by
  rw [pullTest_mem_biIdeal_iff]
  intro n₁ n₂
  rw [pullTest_coeff_diagPullback_matrix]
  exact I.sum_mem fun r _ ↦ (SiegelQExp.mem_qExpIdeal_iff I F).mp hF _

/-- Pullback nonvanishing modulo $I$ implies mod-$I$ primitivity of the genus-$2$ Siegel form. -/
theorem pullTest_modPrimitive_of_diagPullback_not_mem [CommRing R] (I : Ideal R)
    {F : SiegelQExp R} (hpb : pullTestDiagPullback F ∉ pullTestBiIdeal I) :
    FjExpIsModPrimitive I F :=
  fun hmem ↦ hpb (pullTest_diagPullback_mem_biIdeal I hmem)

end DiagonalPullback

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
