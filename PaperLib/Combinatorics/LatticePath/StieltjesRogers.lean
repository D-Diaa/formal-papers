module

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.LatticePath.MotzkinLevelDecomposition
public import PaperLib.Combinatorics.LatticePath.ContinuedFraction
public import PaperLib.LinearAlgebra.Matrix.GaussBorel
public import PaperLib.RingTheory.MvPowerSeries.ExpLog

import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Generalized Jacobi--Rogers and Stieltjes--Rogers Polynomials and Rogers' Addition

Combinatorial, matrix-algebraic, and exponential-generating-function theory of generalized
Jacobi--Rogers and Stieltjes--Rogers arrays over commutative semirings, rings, and `ℚ`-algebras:
1. Arrays (`jacobiRogersPoly`, `stieltjesRogersPoly`, `stieltjesRogersSecondPoly`), recurrences,
   contractions, `k = 0` J- and S-fractions, and column OGFs (`motzkinLevelSeries`).
2. Path-splitting convolution (`motzkinWeightSum_add`), `LDL^T` Hankel factorizations
   (`hankel_*_eq_infMul`), and ring-theoretic Hankel converse
   (`exists_jacobiRogers_of_hankel_eq_infMul`).
3. Rogers' addition formula (`rogers_addition_forward`, `rogers_addition_converse`).
-/

public section
open scoped PowerSeries
namespace Combinatorics
open PaperLib.Combinatorics

/-! ### 1. Generalized Jacobi--Rogers and Stieltjes--Rogers arrays -/

section Arrays
variable {R : Type*}

private lemma motzkinWeightSum_congr_succ [CommSemiring R] (b : ℕ → R) {lam₁ lam₂ : ℕ → R}
    (hlam : ∀ y, lam₁ (y + 1) = lam₂ (y + 1)) (p j l : ℕ) :
    motzkinWeightSum b lam₁ p j l = motzkinWeightSum b lam₂ p j l := by
  induction p generalizing j l with
  | zero => simp
  | succ p ih =>
    rw [motzkinWeightSum_succ_right, motzkinWeightSum_succ_right]; cases l <;> simp [ih, hlam]

private lemma motzkinWeightSum_eq_zero_of_lt [CommSemiring R] (b lam : ℕ → R) {p j l : ℕ}
    (h : j + p < l) : motzkinWeightSum b lam p j l = 0 := by
  have : IsEmpty (MotzkinPath p j l) := ⟨fun ω ↦ by
    have hle := ω.height_le_add (Fin.last p); simp at hle; omega⟩
  rw [motzkinWeightSum_def, Fintype.sum_empty]

private lemma motzkinWeightSum_add_self [CommSemiring R] (b lam : ℕ → R) (p j : ℕ) :
    motzkinWeightSum b lam p j (j + p) = 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [motzkinWeightSum_succ_right]
    have h1 := motzkinWeightSum_eq_zero_of_lt b lam (p := p) (j := j) (l := j + p + 1) (by omega)
    have h2 := motzkinWeightSum_eq_zero_of_lt b lam (p := p) (j := j) (l := j + p + 2) (by omega)
    rw [← add_assoc j p 1]; simp [ih, h1, h2]

/-- Generalized **Jacobi--Rogers polynomial** `J_{n, k}(β, γ)`: weighted sum of partial Motzkin
paths `(0, 0) → (n, k)` with up-weight `1`, level-weight `γ i`, and down-weight `β i` at height
`i ≥ 1` (`y' + 1 ↦ β (y' + 1)`, `β 0` dummy). -/
def jacobiRogersPoly [CommSemiring R] (β γ : ℕ → R) (n k : ℕ) : R :=
  motzkinWeightSum γ (fun y ↦ match y with | 0 => 0 | y' + 1 => β (y' + 1)) n 0 k

theorem jacobiRogersPoly_def [CommSemiring R] (β γ : ℕ → R) (n k : ℕ) : jacobiRogersPoly β γ n k =
    motzkinWeightSum γ (fun y ↦ match y with | 0 => 0 | y' + 1 => β (y' + 1)) n 0 k := (rfl)

/-- Generalized **Stieltjes--Rogers polynomial** `S_{n, k}(α)` of the first kind: partial Dyck
paths `(0, 0) → (2n, 2k)` with down-weight `α i` at height `i ≥ 1` (`α 0` dummy). -/
def stieltjesRogersPoly [CommSemiring R] (α : ℕ → R) (n k : ℕ) : R :=
  motzkinWeightSum (fun _ ↦ 0) (fun y ↦ match y with | 0 => 0 | y' + 1 => α (y' + 1))
    (2 * n) 0 (2 * k)

theorem stieltjesRogersPoly_def [CommSemiring R] (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersPoly α n k = motzkinWeightSum (fun _ ↦ 0)
      (fun y ↦ match y with | 0 => 0 | y' + 1 => α (y' + 1)) (2 * n) 0 (2 * k) := (rfl)

/-- Generalized **Stieltjes--Rogers polynomial** `S'_{n, k}(α)` of the second kind: partial Dyck
paths `(0, 0) → (2n + 1, 2k + 1)` with down-weight `α i` at height `i ≥ 1` (`α 0` dummy). -/
def stieltjesRogersSecondPoly [CommSemiring R] (α : ℕ → R) (n k : ℕ) : R :=
  motzkinWeightSum (fun _ ↦ 0) (fun y ↦ match y with | 0 => 0 | y' + 1 => α (y' + 1))
    (2 * n + 1) 0 (2 * k + 1)

theorem stieltjesRogersSecondPoly_def [CommSemiring R] (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersSecondPoly α n k = motzkinWeightSum (fun _ ↦ 0)
      (fun y ↦ match y with | 0 => 0 | y' + 1 => α (y' + 1)) (2 * n + 1) 0 (2 * k + 1) := (rfl)

private lemma jacobiRogersPoly_eq_motzkin [CommSemiring R] (β γ : ℕ → R) (n k : ℕ) :
    jacobiRogersPoly β γ n k = motzkinWeightSum γ β n 0 k := by
  rw [jacobiRogersPoly_def]; apply motzkinWeightSum_congr_succ; intro; rfl

private lemma stieltjesRogersPoly_eq_motzkin [CommSemiring R] (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersPoly α n k = motzkinWeightSum (fun _ ↦ 0) α (2 * n) 0 (2 * k) := by
  rw [stieltjesRogersPoly_def]; apply motzkinWeightSum_congr_succ; intro; rfl

private lemma stieltjesRogersSecondPoly_eq_motzkin [CommSemiring R] (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersSecondPoly α n k =
      motzkinWeightSum (fun _ ↦ 0) α (2 * n + 1) 0 (2 * k + 1) := by
  rw [stieltjesRogersSecondPoly_def]; apply motzkinWeightSum_congr_succ; intro; rfl

variable [CommSemiring R]

@[simp, grind =] theorem jacobiRogersPoly_zero (β γ : ℕ → R) (k : ℕ) :
    jacobiRogersPoly β γ 0 k = if k = 0 then 1 else 0 := by
  rw [jacobiRogersPoly_eq_motzkin, motzkinWeightSum_zero]; simp [eq_comm]

@[simp, grind =] theorem stieltjesRogersPoly_zero (α : ℕ → R) (k : ℕ) :
    stieltjesRogersPoly α 0 k = if k = 0 then 1 else 0 := by
  rw [stieltjesRogersPoly_eq_motzkin, mul_zero, motzkinWeightSum_zero]; simp [eq_comm]

@[simp, grind =] theorem stieltjesRogersSecondPoly_zero (α : ℕ → R) (k : ℕ) :
    stieltjesRogersSecondPoly α 0 k = if k = 0 then 1 else 0 := by
  rw [stieltjesRogersSecondPoly_eq_motzkin, mul_zero, zero_add]; by_cases hk : k = 0
  · subst hk; simpa using motzkinWeightSum_add_self (fun _ ↦ (0 : R)) α 1 0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    exact motzkinWeightSum_eq_zero_of_lt _ _ (by omega)

theorem jacobiRogersPoly_eq_zero_of_lt (β γ : ℕ → R) {n k : ℕ} (h : n < k) :
    jacobiRogersPoly β γ n k = 0 := by
  rw [jacobiRogersPoly_eq_motzkin]; exact motzkinWeightSum_eq_zero_of_lt _ _ (by omega)

theorem stieltjesRogersPoly_eq_zero_of_lt (α : ℕ → R) {n k : ℕ} (h : n < k) :
    stieltjesRogersPoly α n k = 0 := by
  rw [stieltjesRogersPoly_eq_motzkin]; exact motzkinWeightSum_eq_zero_of_lt _ _ (by omega)

theorem stieltjesRogersSecondPoly_eq_zero_of_lt (α : ℕ → R) {n k : ℕ} (h : n < k) :
    stieltjesRogersSecondPoly α n k = 0 := by
  rw [stieltjesRogersSecondPoly_eq_motzkin]; exact motzkinWeightSum_eq_zero_of_lt _ _ (by omega)

@[simp, grind =] theorem jacobiRogersPoly_self (β γ : ℕ → R) (n : ℕ) :
    jacobiRogersPoly β γ n n = 1 := by
  rw [jacobiRogersPoly_eq_motzkin]; simpa using motzkinWeightSum_add_self γ β n 0

@[simp, grind =] theorem stieltjesRogersPoly_self (α : ℕ → R) (n : ℕ) :
    stieltjesRogersPoly α n n = 1 := by
  rw [stieltjesRogersPoly_eq_motzkin]
  simpa using motzkinWeightSum_add_self (fun _ ↦ (0 : R)) α (2 * n) 0

@[simp, grind =] theorem stieltjesRogersSecondPoly_self (α : ℕ → R) (n : ℕ) :
    stieltjesRogersSecondPoly α n n = 1 := by
  rw [stieltjesRogersSecondPoly_eq_motzkin]
  simpa using motzkinWeightSum_add_self (fun _ ↦ (0 : R)) α (2 * n + 1) 0

theorem jacobiRogersPoly_succ_zero (β γ : ℕ → R) (n : ℕ) :
    jacobiRogersPoly β γ (n + 1) 0 =
      γ 0 * jacobiRogersPoly β γ n 0 + β 1 * jacobiRogersPoly β γ n 1 := by
  simp only [jacobiRogersPoly_eq_motzkin]; rw [motzkinWeightSum_succ_right, zero_add]

theorem jacobiRogersPoly_succ_succ (β γ : ℕ → R) (n k : ℕ) :
    jacobiRogersPoly β γ (n + 1) (k + 1) = jacobiRogersPoly β γ n k +
      γ (k + 1) * jacobiRogersPoly β γ n (k + 1) +
      β (k + 2) * jacobiRogersPoly β γ n (k + 2) := by
  simp only [jacobiRogersPoly_eq_motzkin]; rw [motzkinWeightSum_succ_right]

theorem stieltjesRogersSecondPoly_eq (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersSecondPoly α n k =
      stieltjesRogersPoly α n k + α (2 * k + 2) * stieltjesRogersPoly α n (k + 1) := by
  simp only [stieltjesRogersSecondPoly_eq_motzkin, stieltjesRogersPoly_eq_motzkin]
  rw [motzkinWeightSum_succ_right]; simp [show 2 * (k + 1) = 2 * k + 2 by omega]

theorem stieltjesRogersPoly_succ_zero (α : ℕ → R) (n : ℕ) :
    stieltjesRogersPoly α (n + 1) 0 = α 1 * stieltjesRogersSecondPoly α n 0 := by
  simp only [stieltjesRogersPoly_eq_motzkin, stieltjesRogersSecondPoly_eq_motzkin]
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, motzkinWeightSum_succ_right]; simp

theorem stieltjesRogersPoly_succ_succ (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersPoly α (n + 1) (k + 1) = stieltjesRogersSecondPoly α n k +
      α (2 * k + 3) * stieltjesRogersSecondPoly α n (k + 1) := by
  simp only [stieltjesRogersPoly_eq_motzkin, stieltjesRogersSecondPoly_eq_motzkin]
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    show 2 * (k + 1) = (2 * k + 1) + 1 by omega, motzkinWeightSum_succ_right]
  simp [show 2 * k + 1 + 1 + 1 = 2 * k + 3 by omega]

/-- Contracted three-term recurrence for `stieltjesRogersPoly`. -/
theorem stieltjesRogersPoly_succ_eq (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersPoly α (n + 1) k =
      (match k with | 0 => 0 | k' + 1 => stieltjesRogersPoly α n k') +
        (if k = 0 then α 1 else α (2 * k) + α (2 * k + 1)) * stieltjesRogersPoly α n k +
        (α (2 * k + 1) * α (2 * k + 2)) * stieltjesRogersPoly α n (k + 1) := by
  cases k <;> simp only [stieltjesRogersPoly_succ_zero, stieltjesRogersPoly_succ_succ,
    stieltjesRogersSecondPoly_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.mul_add, mul_one, mul_zero,
    zero_add] <;> ring_nf

/-- Contracted three-term recurrence for `stieltjesRogersSecondPoly`. -/
theorem stieltjesRogersSecondPoly_succ_eq (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersSecondPoly α (n + 1) k =
      (match k with | 0 => 0 | k' + 1 => stieltjesRogersSecondPoly α n k') +
        (α (2 * k + 1) + α (2 * k + 2)) * stieltjesRogersSecondPoly α n k +
        (α (2 * k + 2) * α (2 * k + 3)) * stieltjesRogersSecondPoly α n (k + 1) := by
  cases k <;> simp only [stieltjesRogersSecondPoly_eq, stieltjesRogersPoly_succ_zero,
    stieltjesRogersPoly_succ_succ, Nat.mul_add, mul_one, mul_zero, zero_add] <;> ring_nf

/-- Contraction identification between `stieltjesRogersPoly` and `jacobiRogersPoly`. -/
theorem stieltjesRogersPoly_eq_jacobiRogersPoly (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersPoly α n k = jacobiRogersPoly
      (fun j ↦ match j with | 0 => 0 | j' + 1 => α (2 * j' + 1) * α (2 * j' + 2))
      (fun j ↦ if j = 0 then α 1 else α (2 * j) + α (2 * j + 1)) n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [stieltjesRogersPoly_succ_eq]; cases k with
    | zero => rw [jacobiRogersPoly_succ_zero]; simp [ih]
    | succ k' =>
      rw [jacobiRogersPoly_succ_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, ih, Nat.mul_add, mul_one]

/-- Contraction identification between `stieltjesRogersSecondPoly` and `jacobiRogersPoly`. -/
theorem stieltjesRogersSecondPoly_eq_jacobiRogersPoly (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersSecondPoly α n k = jacobiRogersPoly
      (fun j ↦ match j with | 0 => 0 | j' + 1 => α (2 * j' + 2) * α (2 * j' + 3))
      (fun j ↦ α (2 * j + 1) + α (2 * j + 2)) n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [stieltjesRogersSecondPoly_succ_eq]; cases k with
    | zero => rw [jacobiRogersPoly_succ_zero]; simp [ih]
    | succ k' =>
      rw [jacobiRogersPoly_succ_succ]; simp only [ih, Nat.mul_add, mul_one]

theorem jacobiRogersPoly_succ_self (β γ : ℕ → R) (n : ℕ) :
    jacobiRogersPoly β γ (n + 1) n = ∑ i ∈ Finset.range (n + 1), γ i := by
  induction n with
  | zero => simp [jacobiRogersPoly_succ_zero]
  | succ n ih =>
    rw [jacobiRogersPoly_succ_succ, ih, jacobiRogersPoly_self,
      jacobiRogersPoly_eq_zero_of_lt β γ (by omega), mul_one, mul_zero, add_zero,
      ← Finset.sum_range_succ]

theorem stieltjesRogersPoly_succ_self (α : ℕ → R) (n : ℕ) :
    stieltjesRogersPoly α (n + 1) n = ∑ i ∈ Finset.Icc 1 (2 * n + 1), α i := by
  rw [stieltjesRogersPoly_eq_jacobiRogersPoly, jacobiRogersPoly_succ_self]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * n + 3),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * n + 2)]
    simp [show 2 * (n + 1) = 2 * n + 2 by omega]; ring

theorem stieltjesRogersSecondPoly_succ_self (α : ℕ → R) (n : ℕ) :
    stieltjesRogersSecondPoly α (n + 1) n = ∑ i ∈ Finset.Icc 1 (2 * n + 2), α i := by
  rw [stieltjesRogersSecondPoly_eq, stieltjesRogersPoly_succ_self, stieltjesRogersPoly_self,
    mul_one, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * n + 2)]

end Arrays

/-! ### 2. Generating series, continued fractions, and column OGFs -/

section ColumnSeries
variable {R : Type*}

theorem motzkinGeneratingSeries_coeff_eq_jacobiRogersPoly [CommRing R] (β γ : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (motzkinGeneratingSeries γ (fun k ↦ β (k + 1))) =
      jacobiRogersPoly β γ n 0 := by
  rw [coeff_motzkinGeneratingSeries, jacobiRogersPoly_def]; apply motzkinWeightSum_congr_succ
  intro; rfl

theorem dyckGeneratingSeries_coeff_eq_stieltjesRogersPoly [CommRing R] (α : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (dyckGeneratingSeries (fun k ↦ α (k + 1))) =
      stieltjesRogersPoly α n 0 := by
  rw [coeff_dyckGeneratingSeries, stieltjesRogersPoly_def, mul_zero]
  apply motzkinWeightSum_congr_succ; intro; rfl

theorem jFraction_eq_mk_jacobiRogersPoly [CommRing R] (β γ : ℕ → R) :
    PaperLib.PowerSeries.jFraction γ (fun k ↦ β (k + 1)) =
      PowerSeries.mk (fun n ↦ jacobiRogersPoly β γ n 0) := by
  rw [← motzkinGeneratingSeries_eq_jFraction]; ext n
  rw [PowerSeries.coeff_mk, motzkinGeneratingSeries_coeff_eq_jacobiRogersPoly]

theorem sFraction_eq_mk_stieltjesRogersPoly [CommRing R] (α : ℕ → R) :
    PaperLib.PowerSeries.sFraction (fun k ↦ α (k + 1)) =
      PowerSeries.mk (fun n ↦ stieltjesRogersPoly α n 0) := by
  rw [← dyckGeneratingSeries_eq_sFraction]; ext n
  rw [PowerSeries.coeff_mk, dyckGeneratingSeries_coeff_eq_stieltjesRogersPoly]

private lemma coeff_motzkinLevelSeries_zero_add [CommSemiring R] (b c : ℕ → R) (m k : ℕ) :
    motzkinWeightSum c b (m + k) 0 k =
      PowerSeries.coeff m ((∏ j ∈ Finset.range k, motzkinLevelSeries (fun _ ↦ 1) b c j j) *
        motzkinLevelSeries (fun _ ↦ 1) b c k k) := by
  rw [← motzkinLevelWeightSum_one_left_eq_motzkinWeightSum b c (m + k) (Or.inl rfl),
    ← coeff_motzkinLevelSeries, motzkinLevelSeries_eq_prod_of_le _ _ _ (Nat.zero_le k),
    Nat.Ico_zero_eq_range, Finset.prod_mul_distrib, map_one, one_mul, Finset.prod_const,
    Finset.card_range, mul_right_comm, PowerSeries.coeff_mul_X_pow]

/-- Column OGF of `jacobiRogersPoly` in terms of `motzkinLevelSeries`. -/
theorem jacobiRogersColSeries_eq_motzkinLevelSeries [CommSemiring R] (β γ : ℕ → R) (k : ℕ) :
    PowerSeries.mk (fun n ↦ jacobiRogersPoly β γ (n + k) k) =
      (∏ j ∈ Finset.range k, motzkinLevelSeries (fun _ ↦ 1) β γ j j) *
        motzkinLevelSeries (fun _ ↦ 1) β γ k k := by
  ext n; rw [PowerSeries.coeff_mk, jacobiRogersPoly_eq_motzkin, coeff_motzkinLevelSeries_zero_add]

/-- Column OGF of `jacobiRogersPoly` as a product of shifted J-fractions. -/
theorem jacobiRogersColSeries_eq_jFraction [CommRing R] (β γ : ℕ → R) (k : ℕ) :
    PowerSeries.mk (fun n ↦ jacobiRogersPoly β γ (n + k) k) =
      (∏ j ∈ Finset.range k,
        PaperLib.PowerSeries.jFraction (fun m ↦ γ (j + m)) (fun m ↦ β (j + m + 1))) *
        PaperLib.PowerSeries.jFraction (fun m ↦ γ (k + m)) (fun m ↦ β (k + m + 1)) := by
  rw [jacobiRogersColSeries_eq_motzkinLevelSeries]
  simp_rw [motzkinLevelSeries_self_eq_cfLimit, PaperLib.PowerSeries.jFraction_def]
  simp [one_mul, add_assoc]

theorem stieltjesRogersColSeries_eq_motzkinLevelSeries [CommSemiring R] (α : ℕ → R) (j : ℕ) :
    PowerSeries.mk (fun n ↦ stieltjesRogersPoly α (n + j) j) =
      PowerSeries.mk (fun n ↦ PowerSeries.coeff (2 * n)
        ((∏ m ∈ Finset.range (2 * j), motzkinLevelSeries (fun _ ↦ 1) α (fun _ ↦ 0) m m) *
          motzkinLevelSeries (fun _ ↦ 1) α (fun _ ↦ 0) (2 * j) (2 * j))) := by
  ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, stieltjesRogersPoly_eq_motzkin,
    show 2 * (n + j) = 2 * n + 2 * j by omega, coeff_motzkinLevelSeries_zero_add]

theorem stieltjesRogersSecondColSeries_eq_motzkinLevelSeries [CommSemiring R] (α : ℕ → R)
    (j : ℕ) :
    PowerSeries.mk (fun n ↦ stieltjesRogersSecondPoly α (n + j) j) =
      PowerSeries.mk (fun n ↦ PowerSeries.coeff (2 * n)
        ((∏ m ∈ Finset.range (2 * j + 1), motzkinLevelSeries (fun _ ↦ 1) α (fun _ ↦ 0) m m) *
          motzkinLevelSeries (fun _ ↦ 1) α (fun _ ↦ 0) (2 * j + 1) (2 * j + 1))) := by
  ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, stieltjesRogersSecondPoly_eq_motzkin,
    show 2 * (n + j) + 1 = 2 * n + (2 * j + 1) by omega, coeff_motzkinLevelSeries_zero_add]

private lemma motzkinLevelSeries_zero_eq_expand_sFraction [CommRing R] (α : ℕ → R) (m : ℕ) :
    motzkinLevelSeries (fun _ ↦ 1) α (fun _ ↦ 0) m m =
      PowerSeries.expand 2 (by decide)
        (PaperLib.PowerSeries.sFraction (fun i ↦ α (m + i + 1))) := by
  have h0 : motzkinLevelSeries (fun _ ↦ 1) α (fun _ ↦ 0) m m =
      PaperLib.PowerSeries.jFraction 0 (fun i ↦ α (m + i + 1)) := by
    rw [motzkinLevelSeries_self_eq_cfLimit, PaperLib.PowerSeries.jFraction_def]
    simp [one_mul, add_assoc]
  rw [h0]; ext p; rcases Nat.even_or_odd' p with ⟨n, rfl | rfl⟩
  · rw [PaperLib.PowerSeries.coeff_jFraction_zero_even, PowerSeries.coeff_expand_mul]
  · rw [PaperLib.PowerSeries.coeff_jFraction_zero_odd,
      PowerSeries.coeff_expand_of_not_dvd 2 (by decide) _ (fun ⟨k, hk⟩ ↦ by omega)]

private lemma stieltjesColSeries_sFraction_aux [CommRing R] (α : ℕ → R) (p : ℕ) :
    PowerSeries.mk (fun n ↦ PowerSeries.coeff (2 * n)
      ((∏ m ∈ Finset.range p, motzkinLevelSeries (fun _ ↦ 1) α (fun _ ↦ 0) m m) *
        motzkinLevelSeries (fun _ ↦ 1) α (fun _ ↦ 0) p p)) =
      (∏ m ∈ Finset.range p, PaperLib.PowerSeries.sFraction (fun i ↦ α (m + i + 1))) *
        PaperLib.PowerSeries.sFraction (fun i ↦ α (p + i + 1)) := by
  simp_rw [motzkinLevelSeries_zero_eq_expand_sFraction]; ext n
  rw [PowerSeries.coeff_mk, ← map_prod (PowerSeries.expand 2 (by decide)),
    ← map_mul (PowerSeries.expand 2 (by decide)), PowerSeries.coeff_expand_mul]

/-- Column OGF of `stieltjesRogersPoly` as a product of shifted S-fractions. -/
theorem stieltjesRogersColSeries_eq_sFraction [CommRing R] (α : ℕ → R) (j : ℕ) :
    PowerSeries.mk (fun n ↦ stieltjesRogersPoly α (n + j) j) =
      (∏ m ∈ Finset.range (2 * j), PaperLib.PowerSeries.sFraction (fun i ↦ α (m + i + 1))) *
        PaperLib.PowerSeries.sFraction (fun i ↦ α (2 * j + i + 1)) := by
  rw [stieltjesRogersColSeries_eq_motzkinLevelSeries, stieltjesColSeries_sFraction_aux]

/-- Column OGF of `stieltjesRogersSecondPoly` as a product of shifted S-fractions. -/
theorem stieltjesRogersSecondColSeries_eq_sFraction [CommRing R] (α : ℕ → R) (j : ℕ) :
    PowerSeries.mk (fun n ↦ stieltjesRogersSecondPoly α (n + j) j) =
      (∏ m ∈ Finset.range (2 * j + 1), PaperLib.PowerSeries.sFraction (fun i ↦ α (m + i + 1))) *
        PaperLib.PowerSeries.sFraction (fun i ↦ α (2 * j + 1 + i + 1)) := by
  rw [stieltjesRogersSecondColSeries_eq_motzkinLevelSeries, stieltjesColSeries_sFraction_aux]

end ColumnSeries

/-! ### 3. Path-splitting convolution and `LDL^T` Hankel factorizations -/

section HankelFactorization
variable {R : Type*} [CommSemiring R]

/-- Semi-infinite unit lower triangular matrix `(J_{n, k})`. -/
def jacobiRogersMatrix (β γ : ℕ → R) : ℕ → ℕ → R := fun n k ↦ jacobiRogersPoly β γ n k

theorem jacobiRogersMatrix_def (β γ : ℕ → R) :
    jacobiRogersMatrix β γ = fun n k ↦ jacobiRogersPoly β γ n k := (rfl)

@[simp, grind =] theorem jacobiRogersMatrix_apply (β γ : ℕ → R) (n k : ℕ) :
    jacobiRogersMatrix β γ n k = jacobiRogersPoly β γ n k := (rfl)

/-- Semi-infinite unit lower triangular matrix `(S_{n, k})`. -/
def stieltjesRogersMatrix (α : ℕ → R) : ℕ → ℕ → R := fun n k ↦ stieltjesRogersPoly α n k

theorem stieltjesRogersMatrix_def (α : ℕ → R) :
    stieltjesRogersMatrix α = fun n k ↦ stieltjesRogersPoly α n k := (rfl)

@[simp, grind =] theorem stieltjesRogersMatrix_apply (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersMatrix α n k = stieltjesRogersPoly α n k := (rfl)

/-- Semi-infinite unit lower triangular matrix `(S'_{n, k})`. -/
def stieltjesRogersSecondMatrix (α : ℕ → R) : ℕ → ℕ → R :=
  fun n k ↦ stieltjesRogersSecondPoly α n k

theorem stieltjesRogersSecondMatrix_def (α : ℕ → R) :
    stieltjesRogersSecondMatrix α = fun n k ↦ stieltjesRogersSecondPoly α n k := (rfl)

@[simp, grind =] theorem stieltjesRogersSecondMatrix_apply (α : ℕ → R) (n k : ℕ) :
    stieltjesRogersSecondMatrix α n k = stieltjesRogersSecondPoly α n k := (rfl)

theorem isInfUnitLowerTriangular_jacobiRogersMatrix (β γ : ℕ → R) :
    Matrix.IsInfUnitLowerTriangular (jacobiRogersMatrix β γ) :=
  ⟨fun _ _ h ↦ jacobiRogersPoly_eq_zero_of_lt β γ h, fun i ↦ jacobiRogersPoly_self β γ i⟩

theorem isInfUnitLowerTriangular_stieltjesRogersMatrix (α : ℕ → R) :
    Matrix.IsInfUnitLowerTriangular (stieltjesRogersMatrix α) :=
  ⟨fun _ _ h ↦ stieltjesRogersPoly_eq_zero_of_lt α h, fun i ↦ stieltjesRogersPoly_self α i⟩

theorem isInfUnitLowerTriangular_stieltjesRogersSecondMatrix (α : ℕ → R) :
    Matrix.IsInfUnitLowerTriangular (stieltjesRogersSecondMatrix α) :=
  ⟨fun _ _ h ↦ stieltjesRogersSecondPoly_eq_zero_of_lt α h,
    fun i ↦ stieltjesRogersSecondPoly_self α i⟩

private lemma motzkinWeightSum_add_right (b lam : ℕ → R) (n n' m : ℕ) :
    motzkinWeightSum b lam (n + n') 0 m =
      ∑ k ∈ Finset.range (n + 1),
        motzkinWeightSum b lam n 0 k * motzkinWeightSum b lam n' k m := by
  induction n' generalizing m with
  | zero =>
    simp only [Nat.add_zero, motzkinWeightSum_zero, mul_ite, mul_one, mul_zero]
    by_cases hm : m ≤ n
    · rw [Finset.sum_eq_single m (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
    · rw [motzkinWeightSum_eq_zero_of_lt b lam (by omega)]
      exact (Finset.sum_eq_zero fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at hk; omega).symm
  | succ n' ih =>
    rw [← Nat.add_assoc, motzkinWeightSum_succ_right]; simp_rw [motzkinWeightSum_succ_right]
    cases m <;> simp only [zero_add, ih, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
      exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Path-splitting convolution with reversal symmetry** for Motzkin excursions. -/
theorem motzkinWeightSum_add (b lam : ℕ → R) (n n' : ℕ) :
    motzkinWeightSum b lam (n + n') 0 0 = ∑ k ∈ Finset.range (min n n' + 1),
      motzkinWeightSum b lam n 0 k * (∏ i ∈ Finset.Icc 1 k, lam i) *
        motzkinWeightSum b lam n' 0 k := by
  rw [motzkinWeightSum_add_right]
  have hsymm : ∀ k, motzkinWeightSum b lam n' k 0 =
      (∏ i ∈ Finset.Icc 1 k, lam i) * motzkinWeightSum b lam n' 0 k := fun k ↦ by
    simpa [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0)] using motzkinWeightSum_symm b lam n' 0 k
  simp_rw [hsymm]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left n n')))]
  · exact Finset.sum_congr rfl fun k _ ↦ by ring
  · intro k hk hknot; rw [Finset.mem_range] at hk hknot
    rw [motzkinWeightSum_eq_zero_of_lt b lam (p := n') (j := 0) (l := k) (by omega),
      mul_zero, mul_zero]

private lemma infMul_lower_diag_transpose_eq_sum {L : ℕ → ℕ → R}
    (hL : Matrix.IsInfLowerTriangular L) (d : ℕ → R) (i j : ℕ) :
    Matrix.infMul (Matrix.infMul L (Matrix.infDiag d)) (fun k j ↦ L j k) i j =
      ∑ k ∈ Finset.range (min i j + 1), L i k * d k * L j k := by
  rw [Matrix.infMul_eq_sum_range_of_row_bound (M := i + 1)
    (fun k hk ↦ by rw [Matrix.infMul_infDiag, hL i k (by omega), zero_mul]),
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left i j)))]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.infMul_infDiag]
  · intro k hk hknot; rw [Finset.mem_range] at hk hknot
    rw [Matrix.infMul_infDiag, hL j k (by omega), mul_zero]

private lemma hankel_stieltjes_aux (α : ℕ → R) {p : ℕ} (hp : p = 0 ∨ p = 1) (i j : ℕ) :
    motzkinWeightSum (fun _ ↦ 0) α ((2 * i + p) + (2 * j + p)) 0 0 =
      ∑ k ∈ Finset.range (min i j + 1),
        motzkinWeightSum (fun _ ↦ 0) α (2 * i + p) 0 (2 * k + p) *
          (∏ l ∈ Finset.Icc 1 (2 * k + p), α l) *
          motzkinWeightSum (fun _ ↦ 0) α (2 * j + p) 0 (2 * k + p) := by
  let f : ℕ → R := fun m ↦ motzkinWeightSum (fun _ ↦ 0) α (2 * i + p) 0 m *
    (∏ l ∈ Finset.Icc 1 m, α l) * motzkinWeightSum (fun _ ↦ 0) α (2 * j + p) 0 m
  change _ = ∑ k ∈ Finset.range (min i j + 1), f (2 * k + p)
  rw [motzkinWeightSum_add]; symm
  rw [← Finset.sum_image (f := f) (g := fun k ↦ 2 * k + p) (fun _ _ _ _ h ↦ by
    dsimp only at h; omega)]
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; rw [Finset.mem_range] at hk ⊢; omega
  · rw [Finset.mem_range] at hm; by_cases hmod : m % 2 = p
    · exact False.elim (hnot (Finset.mem_image.mpr ⟨m / 2, Finset.mem_range.mpr (by omega),
        by omega⟩))
    · dsimp only [f]; rcases hp with rfl | rfl <;>
        [rw [motzkinWeightSum_zero_left_of_odd α ⟨i + m / 2, by omega⟩, zero_mul, zero_mul];
         rw [motzkinWeightSum_zero_left_of_odd α ⟨i + m / 2, by omega⟩, zero_mul, zero_mul]]

/-- **`LDL^T` Hankel factorization for generalized Jacobi--Rogers polynomials**. -/
theorem hankel_jacobiRogersPoly_eq_infMul (β γ : ℕ → R) :
    (fun i j ↦ jacobiRogersPoly β γ (i + j) 0) = Matrix.infMul
      (Matrix.infMul (jacobiRogersMatrix β γ) (Matrix.infDiag fun k ↦ ∏ i ∈ Finset.Icc 1 k, β i))
      (fun k j ↦ jacobiRogersMatrix β γ j k) := by
  ext i j
  rw [infMul_lower_diag_transpose_eq_sum (isInfUnitLowerTriangular_jacobiRogersMatrix β γ).1,
    jacobiRogersPoly_eq_motzkin, motzkinWeightSum_add]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [jacobiRogersMatrix_apply, jacobiRogersPoly_eq_motzkin]

/-- **`LDL^T` Hankel factorization for generalized Stieltjes--Rogers polynomials**. -/
theorem hankel_stieltjesRogersPoly_eq_infMul (α : ℕ → R) :
    (fun i j ↦ stieltjesRogersPoly α (i + j) 0) = Matrix.infMul
      (Matrix.infMul (stieltjesRogersMatrix α)
        (Matrix.infDiag fun k ↦ ∏ i ∈ Finset.Icc 1 (2 * k), α i))
      (fun k j ↦ stieltjesRogersMatrix α j k) := by
  ext i j
  rw [infMul_lower_diag_transpose_eq_sum (isInfUnitLowerTriangular_stieltjesRogersMatrix α).1,
    stieltjesRogersPoly_eq_motzkin, show 2 * (i + j) = (2 * i + 0) + (2 * j + 0) by omega,
    hankel_stieltjes_aux α (Or.inl rfl) i j]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Nat.add_zero, stieltjesRogersMatrix_apply, stieltjesRogersPoly_eq_motzkin]

/-- **`LDL^T` shifted Hankel factorization for second Stieltjes--Rogers polynomials**. -/
theorem hankel_succ_stieltjesRogersPoly_eq_infMul (α : ℕ → R) :
    (fun i j ↦ stieltjesRogersPoly α (i + j + 1) 0) = Matrix.infMul
      (Matrix.infMul (stieltjesRogersSecondMatrix α)
        (Matrix.infDiag fun k ↦ ∏ i ∈ Finset.Icc 1 (2 * k + 1), α i))
      (fun k j ↦ stieltjesRogersSecondMatrix α j k) := by
  ext i j
  rw [infMul_lower_diag_transpose_eq_sum
    (isInfUnitLowerTriangular_stieltjesRogersSecondMatrix α).1, stieltjesRogersPoly_eq_motzkin,
    show 2 * (i + j + 1) = (2 * i + 1) + (2 * j + 1) by omega,
    hankel_stieltjes_aux α (Or.inr rfl) i j]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [stieltjesRogersSecondMatrix_apply, stieltjesRogersSecondPoly_eq_motzkin]

end HankelFactorization

/-! ### 4. Converse of Hankel factorization over arbitrary commutative rings -/

section ConverseHankel
variable {R : Type*} [CommRing R]

private def infUnitLowerInv (L : ℕ → ℕ → R) (i j : ℕ) : R :=
  if i < j then 0 else if i = j then 1
  else -∑ k ∈ (Finset.Ico j i).attach, L i k.1 * infUnitLowerInv L k.1 j
termination_by i
decreasing_by exact (Finset.mem_Ico.mp k.2).2

private lemma infUnitLowerInv_of_lt (L : ℕ → ℕ → R) {i j : ℕ} (h : i < j) :
    infUnitLowerInv L i j = 0 := by rw [infUnitLowerInv]; simp only [h, ↓reduceIte]

private lemma infUnitLowerInv_diag (L : ℕ → ℕ → R) (i : ℕ) :
    infUnitLowerInv L i i = 1 := by rw [infUnitLowerInv]; simp only [lt_irrefl i, ↓reduceIte]

private lemma infUnitLowerInv_of_gt (L : ℕ → ℕ → R) {i j : ℕ} (h : j < i) :
    infUnitLowerInv L i j = -∑ k ∈ Finset.Ico j i, L i k * infUnitLowerInv L k j := by
  rw [infUnitLowerInv]; simp only [show ¬ i < j by omega, show ¬ i = j by omega, ↓reduceIte,
    Finset.sum_attach (Finset.Ico j i) (fun k ↦ L i k * infUnitLowerInv L k j)]

private lemma sum_range_split' {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.range b, f k = (∑ k ∈ Finset.range a, f k) + ∑ k ∈ Finset.Ico a b, f k := by
  simp only [Finset.range_eq_Ico]
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_Ico] at h1 h2; omega), Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab]

private lemma infMul_infUnitLowerInv {L : ℕ → ℕ → R} (hL : Matrix.IsInfUnitLowerTriangular L) :
    Matrix.infMul L (infUnitLowerInv L) = Matrix.infOne := by
  ext i j; rw [Matrix.infMul_eq_sum_of_lower hL.1]; rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Matrix.infOne_apply_ne hij.ne]; exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [infUnitLowerInv_of_lt L (by omega), mul_zero]
  · rw [Matrix.infOne_apply_eq, Finset.sum_eq_single i (fun k hk _ ↦ by
        rw [Finset.mem_range] at hk; rw [infUnitLowerInv_of_lt L (by omega), mul_zero])
      (fun hi ↦ absurd (Finset.self_mem_range_succ i) hi), infUnitLowerInv_diag, hL.2, mul_one]
  · rw [Matrix.infOne_apply_ne hij.ne', Finset.sum_range_succ, sum_range_split' _ hij.le]
    have hz : ∑ k ∈ Finset.range j, L i k * infUnitLowerInv L k j = 0 := Finset.sum_eq_zero
      fun k hk ↦ by rw [Finset.mem_range] at hk; rw [infUnitLowerInv_of_lt L hk, mul_zero]
    rw [hz, zero_add, infUnitLowerInv_of_gt L hij, hL.2 i, one_mul, add_neg_cancel]

private lemma infUnitLowerInv_infMul {L : ℕ → ℕ → R} (hL : Matrix.IsInfUnitLowerTriangular L) :
    Matrix.infMul (infUnitLowerInv L) L = Matrix.infOne := by
  have hM : Matrix.IsInfUnitLowerTriangular (infUnitLowerInv L) :=
    ⟨fun _ _ h ↦ infUnitLowerInv_of_lt L h, infUnitLowerInv_diag L⟩
  have h1 := infMul_infUnitLowerInv hL; have h2 := infMul_infUnitLowerInv hM
  have hinv : infUnitLowerInv (infUnitLowerInv L) = L := by
    rw [← Matrix.infOne_infMul (infUnitLowerInv (infUnitLowerInv L)), ← h1,
      Matrix.infMul_assoc_of_row_bounded hL.1.isInfRowBounded hM.1.isInfRowBounded _,
      h2, Matrix.infMul_infOne]
  rwa [hinv] at h2

private lemma infMul_lower_transpose_entry {A B : ℕ → ℕ → R}
    (hB : Matrix.IsInfLowerTriangular B) (i j : ℕ) :
    Matrix.infMul (fun r c ↦ A c r) (fun r c ↦ B c r) i j = Matrix.infMul B A j i := by
  rw [Matrix.infMul_eq_sum_of_upper _ (fun _ _ h ↦ hB _ _ h), Matrix.infMul_eq_sum_of_lower hB]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Converse of the Hankel `LDL^T` factorization over an arbitrary commutative ring**. -/
theorem exists_jacobiRogers_of_hankel_eq_infMul {L : ℕ → ℕ → R}
    (hL : Matrix.IsInfUnitLowerTriangular L) {d : ℕ → R} (hd : ∀ k, IsRegular (d k)) {a : ℕ → R}
    (hH : (fun i j ↦ a (i + j)) =
      Matrix.infMul (Matrix.infMul L (Matrix.infDiag d)) (fun k j ↦ L j k)) :
    ∃ β γ : ℕ → R, β 0 = 0 ∧ (∀ n, d n = d 0 * ∏ i ∈ Finset.Icc 1 n, β i) ∧
      L = jacobiRogersMatrix β γ ∧ ∀ n, a n = d 0 * jacobiRogersPoly β γ n 0 := by
  let M_inv := infUnitLowerInv L; let Λ : ℕ → ℕ → R := Matrix.infShift
  let ΛT : ℕ → ℕ → R := Matrix.infShiftTranspose
  let P := Matrix.infMul M_inv (Matrix.infMul Λ L)
  have hMinv : Matrix.IsInfUnitLowerTriangular M_inv :=
    ⟨fun _ _ h ↦ infUnitLowerInv_of_lt L h, infUnitLowerInv_diag L⟩
  have hLT_u : Matrix.IsInfUpperTriangular (fun k j ↦ L j k) := fun _ _ h ↦ hL.1 _ _ h
  have hMinvT_u : Matrix.IsInfUpperTriangular (fun k j ↦ M_inv j k) :=
    fun _ _ h ↦ hMinv.1 _ _ h
  have hD_row := (Matrix.isInfDiag_isInfLowerTriangular d).isInfRowBounded
  have hΛ_row : Matrix.IsInfRowBounded Λ := Matrix.infShiftPow_isInfRowBounded 1
  have hΛT_col : Matrix.IsInfColBounded ΛT := Matrix.infShiftTransposePow_isInfColBounded 1
  have hP_upper : ∀ i j, i + 1 < j → P i j = 0 := fun i j hij ↦ by
    change Matrix.infMul M_inv (Matrix.infMul Λ L) i j = 0
    rw [Matrix.infMul_eq_sum_of_lower hMinv.1]; exact Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [Matrix.infShift_infMul, hL.1 (k + 1) j (by omega), mul_zero]
  have hP_super : ∀ i, P i (i + 1) = 1 := fun i ↦ by
    change Matrix.infMul M_inv (Matrix.infMul Λ L) i (i + 1) = 1
    rw [Matrix.infMul_eq_sum_of_lower hMinv.1, Finset.sum_eq_single i (fun k hk _ ↦ by
        rw [Finset.mem_range] at hk
        rw [Matrix.infShift_infMul, hL.1 (k + 1) (i + 1) (by omega), mul_zero])
      (fun hi ↦ absurd (Finset.self_mem_range_succ i) hi), Matrix.infShift_infMul,
      hMinv.2, hL.2, mul_one]
  have hLT_MinvT : Matrix.infMul (fun k j ↦ L j k) (fun k j ↦ M_inv j k) = Matrix.infOne := by
    ext i j; rw [infMul_lower_transpose_entry hMinv.1, infUnitLowerInv_infMul hL]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hH_shift : Matrix.infMul Λ (fun i j ↦ a (i + j)) =
      Matrix.infMul (fun i j ↦ a (i + j)) ΛT := by
    ext i j; rw [Matrix.infShift_infMul, Matrix.infMul_infShiftTranspose]
    exact congrArg a (by omega)
  have hH_eq : (fun i j ↦ a (i + j)) =
      Matrix.infMul L (Matrix.infMul (Matrix.infDiag d) (fun k j ↦ L j k)) := by
    rw [hH, Matrix.infMul_assoc_of_row_col_bounded hL.1.isInfRowBounded _ hLT_u.isInfColBounded]
  have hLHS : Matrix.infMul (Matrix.infMul M_inv (Matrix.infMul Λ (fun i j ↦ a (i + j))))
      (fun k j ↦ M_inv j k) = Matrix.infMul P (Matrix.infDiag d) := by
    rw [hH_eq, ← Matrix.infMul_assoc_of_row_bounded hΛ_row hL.1.isInfRowBounded _,
      ← Matrix.infMul_assoc_of_row_bounded hMinv.1.isInfRowBounded
        (hΛ_row.infMul hL.1.isInfRowBounded) _,
      Matrix.infMul_assoc_of_row_col_bounded
        (fun i ↦ ⟨i + 2, fun k hk ↦ hP_upper i k (by omega)⟩) _ hMinvT_u.isInfColBounded,
      Matrix.infMul_assoc_of_col_bounded _ hLT_u.isInfColBounded hMinvT_u.isInfColBounded,
      hLT_MinvT, Matrix.infMul_infOne]
  have hRHS : Matrix.infMul (Matrix.infMul M_inv (Matrix.infMul (fun i j ↦ a (i + j)) ΛT))
      (fun k j ↦ M_inv j k) = Matrix.infMul (Matrix.infDiag d) (fun i j ↦ P j i) := by
    have hPT : Matrix.infMul (Matrix.infMul (fun k j ↦ L j k) ΛT) (fun k j ↦ M_inv j k) =
        fun i j ↦ P j i := by
      ext i j; rw [infMul_lower_transpose_entry hMinv.1]; congr 1
      ext r c; rw [Matrix.infMul_infShiftTranspose, Matrix.infShift_infMul]
    rw [hH_eq, Matrix.infMul_assoc_of_row_col_bounded hL.1.isInfRowBounded _ hΛT_col,
      ← Matrix.infMul_assoc_of_row_bounded hMinv.1.isInfRowBounded hL.1.isInfRowBounded _,
      infUnitLowerInv_infMul hL, Matrix.infOne_infMul,
      Matrix.infMul_assoc_of_row_col_bounded hD_row _ hΛT_col,
      Matrix.infMul_assoc_of_row_col_bounded hD_row _ hMinvT_u.isInfColBounded, hPT]
  have hPD : ∀ i j, P i j * d j = d i * P j i := fun i j ↦ by
    have hsym : Matrix.infMul P (Matrix.infDiag d) =
        Matrix.infMul (Matrix.infDiag d) (fun i j ↦ P j i) := by rw [← hLHS, hH_shift, hRHS]
    simpa only [Matrix.infMul_infDiag, Matrix.infDiag_infMul] using congr_fun (congr_fun hsym i) j
  have hP_lower : ∀ i j, j + 1 < i → P i j = 0 := fun i j hij ↦
    (hd j).right (by dsimp only; rw [hPD i j, hP_upper j i hij, mul_zero, zero_mul])
  let γ : ℕ → R := fun k ↦ P k k
  let β : ℕ → R := fun k ↦ match k with | 0 => 0 | k' + 1 => P (k' + 1) k'
  have hd_prod : ∀ n, d n = d 0 * ∏ i ∈ Finset.Icc 1 n, β i := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hPD (n + 1) n; rw [hP_super n, mul_one] at hstep
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ← mul_assoc, ← ih, ← hstep, mul_comm]
  have hLP : Matrix.infMul L P = Matrix.infMul Λ L := by
    change Matrix.infMul L (Matrix.infMul M_inv (Matrix.infMul Λ L)) = Matrix.infMul Λ L
    rw [← Matrix.infMul_assoc_of_row_bounded hL.1.isInfRowBounded hMinv.1.isInfRowBounded _,
      infMul_infUnitLowerInv hL, Matrix.infOne_infMul]
  have hL_rec_zero : ∀ n, L (n + 1) 0 = γ 0 * L n 0 + β 1 * L n 1 := fun n ↦ by
    have h0 := congr_fun (congr_fun hLP n) 0
    rw [Matrix.infShift_infMul, Matrix.infMul_eq_sum_range_of_col_bound (M := 2)
      (fun m hm ↦ hP_lower m 0 (by omega)), Finset.sum_range_succ, Finset.sum_range_one] at h0
    rw [← h0]; simp [γ, β]; ring
  have hL_rec_succ : ∀ n k, L (n + 1) (k + 1) =
      L n k + γ (k + 1) * L n (k + 1) + β (k + 2) * L n (k + 2) := fun n k ↦ by
    have hk := congr_fun (congr_fun hLP n) (k + 1)
    rw [Matrix.infShift_infMul, Matrix.infMul_eq_sum_range_of_col_bound (M := k + 3)
        (fun m hm ↦ hP_lower m (k + 1) (by omega)), Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_split' _ (by omega : k ≤ k + 1)] at hk
    have hz : ∑ m ∈ Finset.range k, L n m * P m (k + 1) = 0 := Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_range] at hm; rw [hP_upper m (k + 1) (by omega), mul_zero]
    rw [hz, zero_add, Nat.Ico_succ_singleton, Finset.sum_singleton, hP_super k] at hk
    rw [← hk]; simp [γ, β]; ring
  have hL_eq : L = jacobiRogersMatrix β γ := by
    ext n k; rw [jacobiRogersMatrix_apply]; induction n generalizing k with
    | zero =>
      rw [jacobiRogersPoly_zero]; cases k with
      | zero => simp [hL.2] | succ k' => simp [hL.1 0 (k' + 1) (Nat.zero_lt_succ k')]
    | succ n ih =>
      cases k with
      | zero => rw [hL_rec_zero, jacobiRogersPoly_succ_zero, ih 0, ih 1]
      | succ k' => rw [hL_rec_succ, jacobiRogersPoly_succ_succ, ih k', ih (k' + 1), ih (k' + 2)]
  have ha_eq : ∀ n, a n = d 0 * jacobiRogersPoly β γ n 0 := fun n ↦ by
    have hn := congr_fun (congr_fun hH n) 0; change a (n + 0) = _ at hn
    rw [Nat.add_zero, Matrix.infMul_eq_sum_of_upper _ hLT_u, Finset.sum_range_one,
      Matrix.infMul_infDiag, hL.2 0, mul_one, hL_eq] at hn
    simpa [jacobiRogersMatrix_apply, mul_comm] using hn
  exact ⟨β, γ, rfl, hd_prod, hL_eq, ha_eq⟩

end ConverseHankel

/-! ### 5. Exponential generating functions and Rogers' addition formula -/

section BivariateSum
variable {R : Type*} [CommRing R]

/-- Explicit bivariate power series `∑_{k ≥ 0} d_k F_k(X_0) F_k(X_1)` when `F_k` has order
`≥ k`. -/
noncomputable def bivariateProdSum (d : ℕ → R) (F : ℕ → R⟦X⟧) : MvPowerSeries (Fin 2) R :=
  fun e ↦ ∑ k ∈ Finset.range (min (e 0) (e 1) + 1),
    d k * PowerSeries.coeff (e 0) (F k) * PowerSeries.coeff (e 1) (F k)

theorem bivariateProdSum_def (d : ℕ → R) (F : ℕ → R⟦X⟧) :
    bivariateProdSum d F = fun e ↦ ∑ k ∈ Finset.range (min (e 0) (e 1) + 1),
      d k * PowerSeries.coeff (e 0) (F k) * PowerSeries.coeff (e 1) (F k) := (rfl)

@[simp, grind =] theorem coeff_bivariateProdSum (d : ℕ → R) (F : ℕ → R⟦X⟧) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (bivariateProdSum d F) = ∑ k ∈ Finset.range (min (e 0) (e 1) + 1),
      d k * PowerSeries.coeff (e 0) (F k) * PowerSeries.coeff (e 1) (F k) := (rfl)

private lemma coeff_subst_X_zero_mul_X_one (f g : R⟦X⟧) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (PowerSeries.subst (MvPowerSeries.X 0) f *
      PowerSeries.subst (MvPowerSeries.X 1) g) =
      PowerSeries.coeff (e 0) f * PowerSeries.coeff (e 1) g := by
  rw [MvPowerSeries.coeff_mul,
    Finset.sum_eq_single (Finsupp.single 0 (e 0), Finsupp.single 1 (e 1))]
  · simp [PowerSeries.coeff_subst_single]
  · intro b hb hb'; by_contra hmul; rcases ne_zero_and_ne_zero_of_mul hmul with ⟨h0, h1⟩
    simp only [PowerSeries.coeff_subst_single, ne_eq, ite_eq_right_iff, not_forall,
      exists_prop] at h0 h1
    apply hb'; rw [Prod.ext_iff, ← Finset.mem_antidiagonal.mp hb, h0.1, h1.1]; simp
  · intro he; exact absurd (Finset.mem_antidiagonal.mpr (by ext i; fin_cases i <;> simp)) he

/-- Coefficientwise equality of `bivariateProdSum` with the infinite `finsum`. -/
theorem coeff_bivariateProdSum_eq_finsum {d : ℕ → R} {F : ℕ → R⟦X⟧}
    (hF : ∀ k i, i < k → PowerSeries.coeff i (F k) = 0) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (bivariateProdSum d F) = ∑ᶠ k : ℕ, MvPowerSeries.coeff e
      (MvPowerSeries.C (d k) * PowerSeries.subst (MvPowerSeries.X 0) (F k) *
        PowerSeries.subst (MvPowerSeries.X 1) (F k)) := by
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (min (e 0) (e 1) + 1))]
  · rw [coeff_bivariateProdSum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc (MvPowerSeries.C (d k)), MvPowerSeries.coeff_C_mul,
      coeff_subst_X_zero_mul_X_one, mul_assoc]
  · intro k hk; simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hk ⊢
    by_contra! hle; rw [mul_assoc (MvPowerSeries.C (d k)), MvPowerSeries.coeff_C_mul,
      coeff_subst_X_zero_mul_X_one] at hk
    rcases min_lt_iff.mp (by omega : min (e 0) (e 1) < k) with h0 | h1 <;>
      [rw [hF k (e 0) h0, zero_mul, mul_zero] at hk; rw [hF k (e 1) h1, mul_zero, mul_zero] at hk]
    all_goals exact hk rfl

end BivariateSum

section RogersAddition
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Exponential generating series `egfSeries a = ∑_n a_n X^n / n!` in `R⟦X⟧`. -/
noncomputable def egfSeries (a : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * a n

theorem egfSeries_def (a : ℕ → R) :
    egfSeries a = PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * a n := (rfl)

@[simp, grind =] theorem coeff_egfSeries (a : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (egfSeries a) = algebraMap ℚ R (1 / (n.factorial : ℚ)) * a n :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_egfSeries (a : ℕ → R) :
    PowerSeries.constantCoeff (egfSeries a) = a 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_egfSeries]; simp

/-- **EGF Hankel substitution lemma**. -/
theorem egf_hankel_bivariate_subst (a : ℕ → R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (PowerSeries.subst
      (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) (egfSeries a)) =
      algebraMap ℚ R (1 / (((e 0).factorial : ℚ) * ((e 1).factorial : ℚ))) *
        a (e 0 + e 1) := by
  have hsub := PowerSeries.coeff_subst_X_zero_add_X_one (egfSeries a) e
  change MvPowerSeries.coeff e
      (PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) (egfSeries a)) = _ at hsub
  rw [hsub, coeff_egfSeries, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R) ((e 0 + e 1).choose (e 0)), ← map_mul]; congr 2
  have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e 0) (e 1))
  rw [Nat.add_sub_cancel_left] at hnat
  have hmul : ((e 0 + e 1).choose (e 0) : ℚ) * (((e 0).factorial : ℚ) *
      ((e 1).factorial : ℚ)) = ((e 0 + e 1).factorial : ℚ) := by
    exact_mod_cast (by simpa [mul_assoc] using hnat)
  have hne : ∀ k : ℕ, (k.factorial : ℚ) ≠ 0 :=
    fun k ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_one_div, div_eq_div_iff (hne _) (mul_ne_zero (hne _) (hne _)), one_mul, hmul]

/-- **Column-factorization equivalence**: `subst (X₀ + X₁) (egfSeries a) = bivariateProdSum ...`
iff `(a (i + j)) = L * infDiag d * Lᵀ`. -/
theorem egf_column_eq_iff_infMul {L : ℕ → ℕ → R} (hL : Matrix.IsInfLowerTriangular L)
    (d a : ℕ → R) :
    PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)
        (egfSeries a) = bivariateProdSum d (fun k ↦ egfSeries fun n ↦ L n k) ↔
    (fun i j ↦ a (i + j)) =
      Matrix.infMul (Matrix.infMul L (Matrix.infDiag d)) (fun k j ↦ L j k) := by
  have hq_inv : ∀ m n : ℕ, algebraMap ℚ R ((m.factorial : ℚ) * (n.factorial : ℚ)) *
      algebraMap ℚ R (1 / ((m.factorial : ℚ) * (n.factorial : ℚ))) = 1 := fun m n ↦ by
    rw [← map_mul, mul_one_div_cancel (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))), map_one]
  have hrhs_coeff : ∀ e : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff e (bivariateProdSum d (fun k ↦ egfSeries fun n ↦ L n k)) =
        algebraMap ℚ R (1 / (((e 0).factorial : ℚ) * ((e 1).factorial : ℚ))) *
          Matrix.infMul (Matrix.infMul L (Matrix.infDiag d)) (fun k j ↦ L j k) (e 0) (e 1) := by
    intro e; rw [coeff_bivariateProdSum, infMul_lower_diag_transpose_eq_sum hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_egfSeries, coeff_egfSeries, show algebraMap ℚ R (1 / (((e 0).factorial : ℚ) *
      ((e 1).factorial : ℚ))) = algebraMap ℚ R (1 / ((e 0).factorial : ℚ)) *
        algebraMap ℚ R (1 / ((e 1).factorial : ℚ)) from by rw [← map_mul, one_div_mul_one_div]]
    ring
  constructor
  · intro h; ext i j; let e : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
    have hcoeff := congrArg (MvPowerSeries.coeff e) h
    have he0 : e 0 = i := by simp [e]
    have he1 : e 1 = j := by simp [e]
    rw [egf_hankel_bivariate_subst, hrhs_coeff, he0, he1] at hcoeff
    simpa only [← mul_assoc, hq_inv i j, one_mul] using
      congrArg (algebraMap ℚ R ((i.factorial : ℚ) * (j.factorial : ℚ)) * ·) hcoeff
  · intro h; ext e
    rw [egf_hankel_bivariate_subst, hrhs_coeff, congr_fun (congr_fun h (e 0)) (e 1)]

/-- **Rogers' Addition Formula (forward)**. -/
theorem rogers_addition_forward (β γ : ℕ → R) :
    PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R)
        (egfSeries fun n ↦ jacobiRogersPoly β γ n 0) =
      bivariateProdSum (fun k ↦ ∏ i ∈ Finset.Icc 1 k, β i)
        (fun k ↦ egfSeries fun n ↦ jacobiRogersPoly β γ n k) :=
  (egf_column_eq_iff_infMul (isInfUnitLowerTriangular_jacobiRogersMatrix β γ).1
    (fun k ↦ ∏ i ∈ Finset.Icc 1 k, β i) (fun n ↦ jacobiRogersPoly β γ n 0)).mpr
    (hankel_jacobiRogersPoly_eq_infMul β γ)

/-- **Rogers' Addition Formula (converse)**. -/
theorem rogers_addition_converse {A : R⟦X⟧} {F : ℕ → R⟦X⟧} {μ β : ℕ → R}
    (hreg : ∀ k, 1 ≤ k → IsRegular (β k))
    (hF_lt : ∀ k i, i < k → PowerSeries.coeff i (F k) = 0)
    (hF_diag : ∀ k, PowerSeries.coeff k (F k) = algebraMap ℚ R (1 / (k.factorial : ℚ)))
    (hF_succ : ∀ k,
      PowerSeries.coeff (k + 1) (F k) = algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * μ k)
    (hadd :
      PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) A =
      bivariateProdSum (fun k ↦ ∏ i ∈ Finset.Icc 1 k, β i) F) :
    let γ : ℕ → R := fun k ↦ match k with | 0 => μ 0 | k' + 1 => μ (k' + 1) - μ k'
    A = F 0 ∧ (∀ k, F k = egfSeries fun n ↦ jacobiRogersPoly β γ n k) ∧
      A = egfSeries (fun n ↦ jacobiRogersPoly β γ n 0) ∧
      PowerSeries.mk (fun n ↦ (n.factorial : R) * PowerSeries.coeff n A) =
        PaperLib.PowerSeries.jFraction γ (fun k ↦ β (k + 1)) := by
  intro γ
  let a : ℕ → R := fun n ↦ (n.factorial : R) * PowerSeries.coeff n A
  let L : ℕ → ℕ → R := fun n k ↦ (n.factorial : R) * PowerSeries.coeff n (F k)
  let d : ℕ → R := fun k ↦ ∏ i ∈ Finset.Icc 1 k, β i
  have hfi : ∀ n : ℕ, (n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 :=
    fun n ↦ by
      rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  have hA_egf : A = egfSeries a := by
    ext n; rw [coeff_egfSeries]; dsimp only [a]
    rw [← mul_assoc, mul_comm _ (n.factorial : R), hfi n, one_mul]
  have hF_egf : ∀ k, F k = egfSeries fun n ↦ L n k := fun k ↦ by
    ext n; rw [coeff_egfSeries]; dsimp only [L]
    rw [← mul_assoc, mul_comm _ (n.factorial : R), hfi n, one_mul]
  have hL_unit : Matrix.IsInfUnitLowerTriangular L :=
    ⟨fun n k hnk ↦ by simp [L, hF_lt k n hnk],
      fun k ↦ by dsimp only [L]; rw [hF_diag k, hfi k]⟩
  have hd_reg : ∀ k, IsRegular (d k) := fun k ↦ by
    induction k with
    | zero => simpa [d] using isRegular_one
    | succ k ih =>
      simp only [d, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
      exact ih.mul (hreg (k + 1) (by omega))
  have hH_eq : (fun i j ↦ a (i + j)) =
      Matrix.infMul (Matrix.infMul L (Matrix.infDiag d)) (fun k j ↦ L j k) := by
    rw [← egf_column_eq_iff_infMul hL_unit.1 d a, ← hA_egf]
    have hF_fun : F = fun k ↦ egfSeries fun n ↦ L n k := funext hF_egf; rwa [← hF_fun]
  obtain ⟨β', γ', _, hd', hL_eq', ha_eq'⟩ :=
    exists_jacobiRogers_of_hankel_eq_infMul hL_unit hd_reg hH_eq
  have hd0 : d 0 = 1 := by simp [d]
  have hβ_eq : ∀ m, β' (m + 1) = β (m + 1) := fun m ↦ by
    have hm := hd' (m + 1); have hm0 := hd' m
    rw [hd0, one_mul, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)] at hm
    rw [hd0, one_mul] at hm0
    have heq : d m * β (m + 1) = d m * β' (m + 1) := by
      calc d m * β (m + 1) = d (m + 1) := by
              simp only [d, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
        _ = d m * β' (m + 1) := by rw [hm, ← hm0]
    exact ((hd_reg m).left heq).symm
  have hJ_β : ∀ n k, jacobiRogersPoly β' γ' n k = jacobiRogersPoly β γ' n k := fun n k ↦ by
    simp only [jacobiRogersPoly_eq_motzkin]; exact motzkinWeightSum_congr_succ γ' hβ_eq n 0 k
  have hγ_sum : ∀ k, ∑ i ∈ Finset.range (k + 1), γ' i = μ k := fun k ↦ by
    have hl := congr_fun (congr_fun hL_eq' (k + 1)) k
    rw [jacobiRogersMatrix_apply, jacobiRogersPoly_succ_self] at hl
    rw [← hl]; dsimp only [L]; rw [hF_succ k, ← mul_assoc, hfi (k + 1), one_mul]
  have hγ_eq : γ' = γ := funext fun k ↦ by
    cases k with
    | zero => simpa [γ] using hγ_sum 0
    | succ k' =>
      have h1 := hγ_sum (k' + 1); rw [Finset.sum_range_succ, hγ_sum k'] at h1
      exact eq_sub_of_add_eq' h1
  have hF_final : ∀ k, F k = egfSeries fun n ↦ jacobiRogersPoly β γ n k := fun k ↦ by
    rw [hF_egf k]; congr 1; funext n
    rw [congr_fun (congr_fun hL_eq' n) k, jacobiRogersMatrix_apply, hJ_β, hγ_eq]
  have ha_final : ∀ n, a n = jacobiRogersPoly β γ n 0 := fun n ↦ by
    rw [ha_eq' n, hd0, one_mul, hJ_β, hγ_eq]
  have hA_final : A = egfSeries fun n ↦ jacobiRogersPoly β γ n 0 := by
    rw [hA_egf]; congr 1; funext n; exact ha_final n
  have hA_ogf : PowerSeries.mk (fun n ↦ (n.factorial : R) * PowerSeries.coeff n A) =
      PaperLib.PowerSeries.jFraction γ (fun k ↦ β (k + 1)) := by
    rw [jFraction_eq_mk_jacobiRogersPoly]; ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]; exact ha_final n
  exact ⟨by rw [hA_final, hF_final 0], hF_final, hA_final, hA_ogf⟩

end RogersAddition

/-! ### 6. Non-vacuity, contraction, and leading-principal witnesses -/

section Witnesses

/-- Motzkin polynomial witness (`β ≡ 1, γ ≡ 1`) over `ℤ`. -/
theorem jacobiRogersPoly_motzkin_witness :
    let β : ℕ → ℤ := fun y ↦ if y = 0 then 0 else 1; let γ : ℕ → ℤ := fun _ ↦ 1
    jacobiRogersPoly β γ 0 0 = 1 ∧ jacobiRogersPoly β γ 1 0 = 1 ∧
      jacobiRogersPoly β γ 2 0 = 2 ∧ jacobiRogersPoly β γ 2 1 = 2 ∧
      jacobiRogersPoly β γ 3 0 = 4 ∧ jacobiRogersPoly β γ 3 1 = 5 ∧
      jacobiRogersPoly β γ 4 0 = 9 := by
  intro β γ
  have h10 : jacobiRogersPoly β γ 1 0 = 1 := by simp [jacobiRogersPoly_succ_zero, β, γ]
  have h20 : jacobiRogersPoly β γ 2 0 = 2 := by simp [jacobiRogersPoly_succ_zero, h10, β, γ]
  have h21 : jacobiRogersPoly β γ 2 1 = 2 := by
    simp [jacobiRogersPoly_succ_succ, h10, jacobiRogersPoly_eq_zero_of_lt, β, γ]
  have h30 : jacobiRogersPoly β γ 3 0 = 4 := by simp [jacobiRogersPoly_succ_zero, h20, h21, β, γ]
  have h31 : jacobiRogersPoly β γ 3 1 = 5 := by
    rw [jacobiRogersPoly_succ_succ, h20, h21, jacobiRogersPoly_self]; simp [β, γ]
  exact ⟨rfl, h10, h20, h21, h30, h31, by simp [jacobiRogersPoly_succ_zero, h30, h31, β, γ]⟩

/-- Bell-number Stieltjes-to-Jacobi contraction witness over `ℤ` (`1, 1, 2, 5, 15`). -/
theorem stieltjesRogers_bell_contraction_witness :
    let α : ℕ → ℤ := fun n ↦ if n = 0 then 0 else if n % 2 = 1 then 1 else ((n / 2 : ℕ) : ℤ)
    stieltjesRogersPoly α 0 0 = 1 ∧ stieltjesRogersPoly α 1 0 = 1 ∧
      stieltjesRogersPoly α 2 0 = 2 ∧ stieltjesRogersPoly α 3 0 = 5 ∧
      stieltjesRogersPoly α 4 0 = 15 ∧ stieltjesRogersPoly α 4 0 =
        jacobiRogersPoly (fun j ↦ (j : ℤ)) (fun j : ℕ ↦ (j : ℤ) + 1) 4 0 := by
  intro α
  have ha : ∀ k : ℕ, α (2 * k + 1) = 1 ∧ α (2 * k + 2) = (k + 1 : ℤ) := fun k ↦ by
    refine ⟨by simp [α, show (2 * k + 1) % 2 = 1 by omega], ?_⟩
    simp only [α, show 2 * k + 2 ≠ 0 by omega, ↓reduceIte, show (2 * k + 2) % 2 = 0 by omega,
      show ¬ (0 = 1) by omega, show (2 * k + 2) / 2 = k + 1 by omega]; norm_cast
  have h10 : stieltjesRogersPoly α 1 0 = 1 := by
    rw [stieltjesRogersPoly_succ_zero]; simp [(ha 0).1]
  have h20 : stieltjesRogersPoly α 2 0 = 2 := by
    rw [stieltjesRogersPoly_succ_eq]; simp [h10, (ha 0).1, (ha 0).2]
  have h21 : stieltjesRogersPoly α 2 1 = 3 := by
    rw [stieltjesRogersPoly_succ_eq]
    simp [h10, stieltjesRogersPoly_eq_zero_of_lt α (by omega : 1 < 2), (ha 0).2, (ha 1).1]
  have h30 : stieltjesRogersPoly α 3 0 = 5 := by
    rw [stieltjesRogersPoly_succ_eq]; simp [h20, h21, (ha 0).1, (ha 0).2]
  have h31 : stieltjesRogersPoly α 3 1 = 10 := by
    rw [stieltjesRogersPoly_succ_eq]; simp [h20, h21, (ha 0).2, (ha 1).1, (ha 1).2]
  have h40 : stieltjesRogersPoly α 4 0 = 15 := by
    rw [stieltjesRogersPoly_succ_eq]; simp [h30, h31, (ha 0).1, (ha 0).2]
  refine ⟨rfl, h10, h20, h30, h40, ?_⟩
  rw [stieltjesRogersPoly_eq_jacobiRogersPoly, jacobiRogersPoly_eq_motzkin,
    jacobiRogersPoly_eq_motzkin]
  have hγ : (fun j ↦ if j = 0 then α 1 else α (2 * j) + α (2 * j + 1)) =
      fun j : ℕ ↦ (j : ℤ) + 1 := by
    funext j; cases j with
    | zero => simp [(ha 0).1]
    | succ j' =>
      change α (2 * (j' + 1)) + α (2 * (j' + 1) + 1) = (j' : ℤ) + 1 + 1
      rw [(ha (j' + 1)).1, show 2 * (j' + 1) = 2 * j' + 2 by omega, (ha j').2]
  rw [hγ]; refine motzkinWeightSum_congr_succ _ (fun j ↦ ?_) 4 0 0; simp [(ha j).1, (ha j).2]

/-- Leading `3 × 3` principal Hankel determinant witness over `ℤ` (`det = 12`). -/
theorem hankel_leadingPrincipal_three_witness :
    let β : ℕ → ℤ := fun k ↦ if k = 0 then 0 else (k + 1 : ℤ)
    let γ : ℕ → ℤ := fun k ↦ (k + 1 : ℤ)
    let H : ℕ → ℕ → ℤ := fun i j ↦ jacobiRogersPoly β γ (i + j) 0
    let L₃ := Matrix.leadingPrincipal (jacobiRogersMatrix β γ) 3
    let d₃ : Fin 3 → ℤ := fun k ↦ ∏ i ∈ Finset.Icc 1 k.val, β i
    Matrix.leadingPrincipal H 3 = L₃ * Matrix.diagonal d₃ * L₃.transpose ∧
      (Matrix.leadingPrincipal H 3).det = 12 := by
  intro β γ H L₃ d₃
  have hLP : Matrix.leadingPrincipal H 3 = L₃ * Matrix.diagonal d₃ * L₃.transpose := by
    have h1 := congr_arg (fun M ↦ Matrix.leadingPrincipal M 3)
      (hankel_jacobiRogersPoly_eq_infMul β γ)
    rw [Matrix.leadingPrincipal_infMul_of_upper _
        (fun i j hij ↦ (isInfUnitLowerTriangular_jacobiRogersMatrix β γ).1 j i hij) 3,
      Matrix.leadingPrincipal_infMul_of_lower
        (isInfUnitLowerTriangular_jacobiRogersMatrix β γ).1 _ 3] at h1
    have hdiag : Matrix.leadingPrincipal
        (Matrix.infDiag fun k ↦ ∏ i ∈ Finset.Icc 1 k, β i) 3 = Matrix.diagonal d₃ := by
      ext i j; by_cases hij : i = j <;> simp [hij, d₃, Fin.val_ne_of_ne]
    rwa [hdiag] at h1
  have hdet_L₃ : L₃.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L₃ fun i j hij ↦
      (isInfUnitLowerTriangular_jacobiRogersMatrix β γ).1 i.val j.val hij]; simp [L₃]
  refine ⟨hLP, ?_⟩
  rw [hLP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_L₃, one_mul, mul_one,
    Matrix.det_diagonal, Fin.prod_univ_three]
  have hd0 : d₃ 0 = 1 := by simp [d₃]
  have hd1 : d₃ 1 = 2 := by simp [d₃, β]
  have hd2 : d₃ 2 = 6 := by simp [d₃, Finset.prod_Icc_succ_top, β]
  rw [hd0, hd1, hd2]; norm_num

/-- Non-vacuous joint-satisfiability witness for `rogers_addition_converse` over `ℚ`. -/
theorem exists_jacobiRogers_converse_witness :
    let β : ℕ → ℚ := fun k ↦ (k : ℚ); let γ : ℕ → ℚ := fun _ ↦ (1 : ℚ)
    let μ : ℕ → ℚ := fun k ↦ (k + 1 : ℚ)
    let F : ℕ → ℚ⟦X⟧ := fun k ↦ egfSeries fun n ↦ jacobiRogersPoly β γ n k
    let A : ℚ⟦X⟧ := egfSeries fun n ↦ jacobiRogersPoly β γ n 0
    (∀ k, 1 ≤ k → IsRegular (β k)) ∧ (∀ k i, i < k → PowerSeries.coeff i (F k) = 0) ∧
      (∀ k, PowerSeries.coeff k (F k) = algebraMap ℚ ℚ (1 / (k.factorial : ℚ))) ∧
      (∀ k, PowerSeries.coeff (k + 1) (F k) =
        algebraMap ℚ ℚ (1 / ((k + 1).factorial : ℚ)) * μ k) ∧
      PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) A =
        bivariateProdSum (fun k ↦ ∏ i ∈ Finset.Icc 1 k, β i) F ∧ A = F 0 := by
  intro β γ μ F A
  refine ⟨fun k hk ↦ IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ?_, ?_, ?_, ?_, rfl⟩
  · intro k i hik; simp [F, jacobiRogersPoly_eq_zero_of_lt β γ hik]
  · intro k; simp [F]
  · intro k; simp [F, jacobiRogersPoly_succ_self, μ, γ]
  · exact rogers_addition_forward β γ

end Witnesses

end Combinatorics
