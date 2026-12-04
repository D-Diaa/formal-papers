module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp

/-!
# Partial-Flag Torus Localization, Iterated Laurent Constant Terms, and Grassmannian Pushforwards

Algebraic Atiyah–Bott / Bérczi–Szenes $(1, d)$ partial-flag localization calculus, iterated
multivariate Laurent constant-term (residue) theorem, divisorial constant-term extraction, and
Grassmannian $\mathrm{Gr}(2, V)$ localization pushforward over arbitrary commutative rings and
fields.

## Main declarations

- `AlgebraicGeometry.dualVirtualChernSeries`,
  `AlgebraicGeometry.constantCoeff_dualVirtualChernSeries`,
  `AlgebraicGeometry.coeff_one_dualVirtualChernSeries`,
  `AlgebraicGeometry.mul_prod_one_sub_X_dualVirtualChernSeries`
- `AlgebraicGeometry.powerSeriesIntCoeff`, `AlgebraicGeometry.iteratedLaurentConstTerm`,
  `AlgebraicGeometry.iteratedLaurentConstTerm_of_natDegree_le_general`,
  `AlgebraicGeometry.iteratedLaurentConstTerm_of_natDegree_le`
- `AlgebraicGeometry.flagLocalizationSum`,
  `AlgebraicGeometry.flagLocalizationSum_eq_iteratedLaurentConstTerm`,
  `AlgebraicGeometry.flagLocalizationSum_of_natDegree_le`
- `AlgebraicGeometry.grassmannTwoLocalizationSum`,
  `AlgebraicGeometry.flagLocalizationSum_two_linear`,
  `AlgebraicGeometry.grassmannTwoLocalizationSum_linear_mul_prod`,
  `AlgebraicGeometry.grassmannTwoLocalizationSum_const_mul_prod`,
  `AlgebraicGeometry.grassmannTwoLocalizationSum_sum_mul_prod`,
  `AlgebraicGeometry.grassmannTwoLocalizationSum_linear_eq_of_exact_sum`
-/

@[expose] public section

namespace AlgebraicGeometry

open Polynomial
open scoped Finset

/-! ### Dual virtual Chern series -/

section DualVirtualChernSeries

variable {R : Type*} [CommRing R]

private lemma one_sub_C_mul_X_mul_geomSeries (c : R) :
    (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.mk (fun k ↦ c ^ k) = 1 := by
  ext k
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, ← pow_succ', sub_self,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]

private lemma coeff_one_mul (S T : PowerSeries R) :
    PowerSeries.coeff 1 (S * T) =
      PowerSeries.constantCoeff S * PowerSeries.coeff 1 T +
        PowerSeries.coeff 1 S * PowerSeries.constantCoeff T := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private lemma coeff_one_prod_one_sub_C_mul_X {ι : Type*} (s : Finset ι) (f : ι → R) :
    PowerSeries.coeff 1 (∏ i ∈ s, (1 - PowerSeries.C (f i) * PowerSeries.X)) =
      -(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, coeff_one_mul, ih]
    have hconst : PowerSeries.constantCoeff
        (∏ i ∈ s, (1 - PowerSeries.C (f i) * PowerSeries.X)) = 1 := by simp [map_prod]
    have h1 : PowerSeries.coeff 1 (1 - PowerSeries.C (f a) * PowerSeries.X) = -f a := by
      rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by decide), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, ite_eq_left rfl, mul_one, zero_sub]
    simp only [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      mul_zero, sub_zero, hconst, h1]; ring

private lemma coeff_one_prod_geomSeries {ι : Type*} (s : Finset ι) (f : ι → R) :
    PowerSeries.coeff 1 (∏ i ∈ s, PowerSeries.mk (fun k ↦ (f i) ^ k)) = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, coeff_one_mul, ih,
      show PowerSeries.constantCoeff (∏ i ∈ s, PowerSeries.mk (fun k ↦ (f i) ^ k)) = 1 by
        simp [map_prod]]
    simp [add_comm]

/-- The dual virtual Chern power series
$c(F^\vee - V^\vee)(t) = \prod_{j=0}^{f-1} (1 - \beta_j t) \cdot
\prod_{a=0}^{n-1} \sum_{k=0}^\infty w_a^k t^k \in R\llbracket t \rrbracket$
associated to ambient weights $w : \mathrm{Fin}\,n \to R$ and target weights
$\beta : \mathrm{Fin}\,f \to R$ over a commutative ring $R$. -/
noncomputable def dualVirtualChernSeries {n f : ℕ} (w : Fin n → R) (β : Fin f → R) :
    PowerSeries R :=
  (∏ j : Fin f, (1 - PowerSeries.C (β j) * PowerSeries.X)) *
    ∏ a : Fin n, PowerSeries.mk (fun k ↦ (w a) ^ k)

/-- Definitional unfolding of `AlgebraicGeometry.dualVirtualChernSeries`. -/
lemma dualVirtualChernSeries_def {n f : ℕ} (w : Fin n → R) (β : Fin f → R) :
    dualVirtualChernSeries w β =
      (∏ j : Fin f, (1 - PowerSeries.C (β j) * PowerSeries.X)) *
        ∏ a : Fin n, PowerSeries.mk (fun k ↦ (w a) ^ k) := rfl

/-- Constant term of `AlgebraicGeometry.dualVirtualChernSeries`: $c_0(F^\vee - V^\vee) = 1$. -/
@[simp, grind =]
theorem constantCoeff_dualVirtualChernSeries {n f : ℕ} (w : Fin n → R) (β : Fin f → R) :
    PowerSeries.constantCoeff (dualVirtualChernSeries w β) = 1 := by
  rw [dualVirtualChernSeries_def, map_mul, map_prod, map_prod]; simp

/-- Degree-$1$ coefficient of `AlgebraicGeometry.dualVirtualChernSeries`:
$c_1(F^\vee - V^\vee) = \sum_{a=0}^{n-1} w_a - \sum_{j=0}^{f-1} \beta_j$. -/
theorem coeff_one_dualVirtualChernSeries {n f : ℕ} (w : Fin n → R) (β : Fin f → R) :
    PowerSeries.coeff 1 (dualVirtualChernSeries w β) = (∑ a : Fin n, w a) - ∑ j : Fin f, β j := by
  rw [dualVirtualChernSeries_def, coeff_one_mul,
    show PowerSeries.constantCoeff (∏ j : Fin f, (1 - PowerSeries.C (β j) * PowerSeries.X)) = 1 by
      simp [map_prod],
    show PowerSeries.constantCoeff (∏ a : Fin n, PowerSeries.mk (fun k ↦ (w a) ^ k)) = 1 by
      simp [map_prod],
    coeff_one_prod_one_sub_C_mul_X, coeff_one_prod_geomSeries]; ring

/-- Denominator-clearing identity for `AlgebraicGeometry.dualVirtualChernSeries`: multiplying by
$\prod_{a=0}^{n-1} (1 - w_a t)$ recovers $\prod_{j=0}^{f-1} (1 - \beta_j t)$. -/
theorem mul_prod_one_sub_X_dualVirtualChernSeries {n f : ℕ} (w : Fin n → R) (β : Fin f → R) :
    dualVirtualChernSeries w β * ∏ a : Fin n, (1 - PowerSeries.C (w a) * PowerSeries.X) =
      ∏ j : Fin f, (1 - PowerSeries.C (β j) * PowerSeries.X) := by
  rw [dualVirtualChernSeries_def, mul_assoc, ← Finset.prod_mul_distrib]
  simp [mul_comm (PowerSeries.mk _), one_sub_C_mul_X_mul_geomSeries]

/-- When both weight tuples are empty, `AlgebraicGeometry.dualVirtualChernSeries` equals $1$. -/
@[simp, grind =]
lemma dualVirtualChernSeries_zero_zero :
    dualVirtualChernSeries (Fin.elim0 : Fin 0 → R) (Fin.elim0 : Fin 0 → R) = 1 := by
  simp [dualVirtualChernSeries_def]

/-- Ring-homomorphism naturality of `AlgebraicGeometry.dualVirtualChernSeries`. -/
theorem map_dualVirtualChernSeries {S : Type*} [CommRing S] (φ : R →+* S)
    {n f : ℕ} (w : Fin n → R) (β : Fin f → R) :
    PowerSeries.map φ (dualVirtualChernSeries w β) = dualVirtualChernSeries (φ ∘ w) (φ ∘ β) := by
  rw [dualVirtualChernSeries_def, dualVirtualChernSeries_def, map_mul, map_prod, map_prod]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ by simp)
    (Finset.prod_congr rfl fun _ _ ↦ by ext k; simp)

/-- Reindexing invariance of `AlgebraicGeometry.dualVirtualChernSeries` under permutations. -/
theorem dualVirtualChernSeries_comp_equiv {n f : ℕ} (w : Fin n → R) (β : Fin f → R)
    (e₁ : Fin n ≃ Fin n) (e₂ : Fin f ≃ Fin f) :
    dualVirtualChernSeries (w ∘ e₁) (β ∘ e₂) = dualVirtualChernSeries w β := by
  rw [dualVirtualChernSeries_def, dualVirtualChernSeries_def]
  exact congrArg₂ (· * ·) (Equiv.prod_comp e₂ (fun j ↦ 1 - PowerSeries.C (β j) * PowerSeries.X))
    (Equiv.prod_comp e₁ (fun a ↦ PowerSeries.mk (fun k ↦ (w a) ^ k)))

end DualVirtualChernSeries

/-! ### Integer-indexed power-series coefficients and iterated Laurent constant term -/

section PowerSeriesIntCoeff

variable {R : Type*} [Semiring R]

/-- Integer-indexed coefficient extraction on $S \in R\llbracket t \rrbracket$:
returns $[t^k] S$ for $k \in \mathbb{N}$ and $0$ for $k < 0$. -/
noncomputable def powerSeriesIntCoeff (S : PowerSeries R) : ℤ → R
  | Int.ofNat k => PowerSeries.coeff k S
  | Int.negSucc _ => 0

@[simp, grind =] lemma powerSeriesIntCoeff_ofNat (S : PowerSeries R) (k : ℕ) :
    powerSeriesIntCoeff S (k : ℤ) = PowerSeries.coeff k S := rfl

@[simp, grind =] lemma powerSeriesIntCoeff_zero (S : PowerSeries R) :
    powerSeriesIntCoeff S 0 = PowerSeries.constantCoeff S :=
  congrFun (PowerSeries.coeff_zero_eq_constantCoeff (R := R)) S

@[simp, grind =] lemma powerSeriesIntCoeff_negSucc (S : PowerSeries R) (k : ℕ) :
    powerSeriesIntCoeff S (Int.negSucc k) = 0 := rfl

/-- `AlgebraicGeometry.powerSeriesIntCoeff` vanishes at every negative integer. -/
lemma powerSeriesIntCoeff_of_neg (S : PowerSeries R) {k : ℤ} (hk : k < 0) :
    powerSeriesIntCoeff S k = 0 := by
  cases k with
  | ofNat m => exact absurd hk (Int.not_lt.mpr (Int.natCast_nonneg m))
  | negSucc _ => rfl

@[simp, grind =] lemma powerSeriesIntCoeff_add (S T : PowerSeries R) (k : ℤ) :
    powerSeriesIntCoeff (S + T) k = powerSeriesIntCoeff S k + powerSeriesIntCoeff T k := by
  cases k <;> simp

@[simp, grind =] lemma powerSeriesIntCoeff_C_mul (c : R) (S : PowerSeries R) (k : ℤ) :
    powerSeriesIntCoeff (PowerSeries.C c * S) k = c * powerSeriesIntCoeff S k := by
  cases k <;> simp

/-- Ring-homomorphism naturality of `AlgebraicGeometry.powerSeriesIntCoeff`. -/
lemma map_powerSeriesIntCoeff {S' : Type*} [Semiring S'] (φ : R →+* S')
    (S : PowerSeries R) (k : ℤ) :
    φ (powerSeriesIntCoeff S k) = powerSeriesIntCoeff (PowerSeries.map φ S) k := by
  cases k <;> simp

end PowerSeriesIntCoeff

section IteratedLaurentConstTerm

variable {R : Type*} [CommRing R]

/-- The iterated $(z^0, u_1^0, \dots, u_d^0)$ Laurent constant-term functional
$\bigl\{P(z) \prod_{0 \le i < j < d} (1 - u_i / u_j) /
\bigl(z^{d-1} \prod_{j=0}^{d-1} (1 - u_j / z)\bigr) \prod_{j=0}^{d-1} S(u_j^{-1})\bigr\}_{z^0, u^0}$
over a commutative ring $R$, defined as $0$ for $d = 0$ and for $d = d' + 1$ via the Vandermonde
expansion over $S_d$. -/
noncomputable def iteratedLaurentConstTerm (d : ℕ) (P : R[X]) (S : PowerSeries R) : R :=
  match d with
  | 0 => 0
  | d' + 1 =>
    ∑ σ : Equiv.Perm (Fin (d' + 1)), (Equiv.Perm.sign σ : ℤ) •
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (d' + 1) ↦ Finset.range (P.natDegree + 1)),
        P.coeff (d' + ∑ j : Fin (d' + 1), m j) *
          ∏ j : Fin (d' + 1), powerSeriesIntCoeff S ((m j : ℤ) + (σ j : ℤ) - (j : ℤ))

/-- Definitional unfolding of `AlgebraicGeometry.iteratedLaurentConstTerm` at $d' + 1$. -/
lemma iteratedLaurentConstTerm_def (d' : ℕ) (P : R[X]) (S : PowerSeries R) :
    iteratedLaurentConstTerm (d' + 1) P S =
      ∑ σ : Equiv.Perm (Fin (d' + 1)), (Equiv.Perm.sign σ : ℤ) •
        ∑ m ∈ Fintype.piFinset (fun _ : Fin (d' + 1) ↦ Finset.range (P.natDegree + 1)),
          P.coeff (d' + ∑ j : Fin (d' + 1), m j) *
            ∏ j : Fin (d' + 1), powerSeriesIntCoeff S ((m j : ℤ) + (σ j : ℤ) - (j : ℤ)) := rfl

@[simp, grind =] lemma iteratedLaurentConstTerm_zero (P : R[X]) (S : PowerSeries R) :
    iteratedLaurentConstTerm 0 P S = 0 := rfl

/-- Cutoff independence: for any $N \ge \deg P$, `AlgebraicGeometry.iteratedLaurentConstTerm` at
dimension $d' + 1$ may be summed over multi-indices in $\{0, \dots, N\}^{d' + 1}$. -/
theorem iteratedLaurentConstTerm_eq_sum_of_natDegree_le {d' N : ℕ} {P : R[X]}
    (hN : P.natDegree ≤ N) (S : PowerSeries R) :
    iteratedLaurentConstTerm (d' + 1) P S =
      ∑ σ : Equiv.Perm (Fin (d' + 1)), (Equiv.Perm.sign σ : ℤ) •
        ∑ m ∈ Fintype.piFinset (fun _ : Fin (d' + 1) ↦ Finset.range (N + 1)),
          P.coeff (d' + ∑ j : Fin (d' + 1), m j) *
            ∏ j : Fin (d' + 1), powerSeriesIntCoeff S ((m j : ℤ) + (σ j : ℤ) - (j : ℤ)) := by
  rw [iteratedLaurentConstTerm_def]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.sum_subset
    (fun m hm ↦ Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (Fintype.mem_piFinset.mp hm j))
        (by omega)))
    (fun m _ hm ↦ by
      rw [Fintype.mem_piFinset] at hm; push Not at hm
      rcases hm with ⟨j, hj⟩; rw [Finset.mem_range, not_lt] at hj
      have := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]))

@[simp, grind =] lemma iteratedLaurentConstTerm_zero_poly (d : ℕ) (S : PowerSeries R) :
    iteratedLaurentConstTerm d (0 : R[X]) S = 0 := by
  cases d <;> simp [iteratedLaurentConstTerm_def]

/-- Additivity of `AlgebraicGeometry.iteratedLaurentConstTerm` in the polynomial argument $P$. -/
theorem iteratedLaurentConstTerm_add (d : ℕ) (P Q : R[X]) (S : PowerSeries R) :
    iteratedLaurentConstTerm d (P + Q) S =
      iteratedLaurentConstTerm d P S + iteratedLaurentConstTerm d Q S := by
  cases d with
  | zero => simp
  | succ d' =>
    let N := max P.natDegree Q.natDegree
    rw [iteratedLaurentConstTerm_eq_sum_of_natDegree_le (N := N) (Polynomial.natDegree_add_le P Q),
      iteratedLaurentConstTerm_eq_sum_of_natDegree_le (N := N) (le_max_left _ _),
      iteratedLaurentConstTerm_eq_sum_of_natDegree_le (N := N) (le_max_right _ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← smul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.coeff_add, add_mul])

/-- Homogeneity of `AlgebraicGeometry.iteratedLaurentConstTerm` under `Polynomial.C c * P`. -/
theorem iteratedLaurentConstTerm_C_mul (d : ℕ) (c : R) (P : R[X]) (S : PowerSeries R) :
    iteratedLaurentConstTerm d (Polynomial.C c * P) S = c * iteratedLaurentConstTerm d P S := by
  cases d with
  | zero => simp
  | succ d' =>
    have hcP : (Polynomial.C c * P).natDegree ≤ P.natDegree := by
      simpa [Polynomial.C_mul'] using Polynomial.natDegree_smul_le c P
    rw [iteratedLaurentConstTerm_eq_sum_of_natDegree_le hcP, iteratedLaurentConstTerm_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_smul_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.coeff_C_mul, mul_assoc])

/-- Negation law for `AlgebraicGeometry.iteratedLaurentConstTerm` in $P$. -/
theorem iteratedLaurentConstTerm_neg (d : ℕ) (P : R[X]) (S : PowerSeries R) :
    iteratedLaurentConstTerm d (-P) S = -iteratedLaurentConstTerm d P S := by
  simpa using iteratedLaurentConstTerm_C_mul d (-1 : R) P S

/-- At $d = 1$, `AlgebraicGeometry.iteratedLaurentConstTerm` reduces to
$\sum_{k=0}^{\deg P} P.\mathrm{coeff}\,k \cdot [t^k] S$. -/
theorem iteratedLaurentConstTerm_one (P : R[X]) (S : PowerSeries R) :
    iteratedLaurentConstTerm 1 P S =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * PowerSeries.coeff k S := by
  rw [iteratedLaurentConstTerm_def,
    show (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} by
      ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Equiv.ext fun _ ↦ Subsingleton.elim _ _,
    Finset.sum_singleton, map_one, Units.val_one, one_zsmul]
  exact Finset.sum_bij (fun m _ ↦ m 0) (fun _ hm ↦ (Fintype.mem_piFinset.mp hm) 0)
    (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
    (fun k hk ↦ ⟨fun _ ↦ k, Fintype.mem_piFinset.mpr fun _ ↦ hk, rfl⟩) (fun _ _ ↦ by simp)

/-- Ring-homomorphism naturality of `AlgebraicGeometry.iteratedLaurentConstTerm`. -/
theorem map_iteratedLaurentConstTerm {S' : Type*} [CommRing S'] (φ : R →+* S')
    (d : ℕ) (P : R[X]) (S : PowerSeries R) :
    φ (iteratedLaurentConstTerm d P S) =
      iteratedLaurentConstTerm d (P.map φ) (PowerSeries.map φ S) := by
  cases d with
  | zero => simp
  | succ d' =>
    rw [iteratedLaurentConstTerm_def,
      iteratedLaurentConstTerm_eq_sum_of_natDegree_le Polynomial.natDegree_map_le, map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_zsmul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ?_)
    rw [map_mul, Polynomial.coeff_map, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ map_powerSeriesIntCoeff φ S _)

end IteratedLaurentConstTerm

/-! ### Divisorial constant-term extraction -/

section DivisorialExtraction

variable {R : Type*} [CommRing R]

private lemma perm_eq_one_of_forall_le {d : ℕ} {σ : Equiv.Perm (Fin d)}
    (h : ∀ j : Fin d, j.1 ≤ (σ j).1) : σ = 1 := by
  have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ h j)).mp
    (Equiv.sum_comp σ (fun j : Fin d ↦ j.1)).symm
  exact Equiv.ext fun j ↦ Fin.ext (heq j (Finset.mem_univ j)).symm

private lemma perm_eq_one_or_swap_of_single_le {d : ℕ} {a : Fin d} {σ : Equiv.Perm (Fin d)}
    (h : ∀ j : Fin d, 0 ≤ (if j = a then (1 : ℤ) else 0) + (σ j : ℤ) - (j : ℤ)) :
    σ = 1 ∨ ∃ ha : 0 < a.1, σ = Equiv.swap ⟨a.1 - 1, by omega⟩ a := by
  by_cases hsa : a.1 ≤ (σ a).1
  · exact Or.inl (perm_eq_one_of_forall_le fun j ↦ by
      by_cases hja : j = a
      · subst hja; exact hsa
      · have hj := h j; simp only [hja, ↓reduceIte] at hj; omega)
  · right
    have ha_cond := h a; simp only [↓reduceIte] at ha_cond
    refine ⟨by omega, ?_⟩
    let a' : Fin d := ⟨a.1 - 1, by omega⟩
    have hsa_eq : σ a = a' := Fin.ext (by dsimp [a']; omega)
    have htau : Equiv.swap a' a * σ = 1 := perm_eq_one_of_forall_le fun j ↦ by
      change j.1 ≤ (Equiv.swap a' a (σ j)).1
      by_cases hja : j = a
      · subst hja; rw [hsa_eq, Equiv.swap_apply_left]
      · have hj := h j; simp only [hja, ↓reduceIte] at hj
        have hne_a' : σ j ≠ a' := fun hEq ↦ hja (σ.injective (hEq.trans hsa_eq.symm))
        by_cases hEq_a : σ j = a
        · rw [hEq_a, Equiv.swap_apply_right]
          have : (σ j).1 = a.1 := congrArg Fin.val hEq_a
          have : j.1 ≠ a.1 := fun hEq ↦ hja (Fin.ext hEq); dsimp [a']; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hne_a' hEq_a]; omega
    simpa [← mul_assoc] using congrArg (Equiv.swap a' a * ·) htau

private lemma sum_perm_prod_intCoeff_zero {d : ℕ} (S : PowerSeries R) :
    ∑ σ : Equiv.Perm (Fin d),
      (Equiv.Perm.sign σ : ℤ) • ∏ j : Fin d, powerSeriesIntCoeff S ((σ j : ℤ) - (j : ℤ)) =
      PowerSeries.constantCoeff S ^ d := by
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d)) (fun σ _ hσ ↦ by
    have ⟨j, hj⟩ : ∃ j : Fin d, (σ j : ℤ) - (j : ℤ) < 0 := by
      by_contra h; push Not at h
      exact hσ (perm_eq_one_of_forall_le fun j ↦ by have := h j; omega)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (powerSeriesIntCoeff_of_neg S hj), smul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma prod_intCoeff_single_eq {d : ℕ} (S : PowerSeries R) (b : Fin d)
    (e : Fin d → ℤ) (hb : e b = 1) (hother : ∀ j ≠ b, e j = 0) :
    ∏ j : Fin d, powerSeriesIntCoeff S (e j) =
      PowerSeries.coeff 1 S * PowerSeries.constantCoeff S ^ (d - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), hb,
    Finset.prod_congr rfl fun j hj ↦ by rw [hother j (Finset.ne_of_mem_erase hj),
      powerSeriesIntCoeff_zero], Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ b),
    Finset.card_univ, Fintype.card_fin]; rfl

private lemma sum_perm_prod_intCoeff_single {d : ℕ} (S : PowerSeries R) (a : Fin d) :
    ∑ σ : Equiv.Perm (Fin d),
      (Equiv.Perm.sign σ : ℤ) • ∏ j : Fin d, powerSeriesIntCoeff S
        ((if j = a then (1 : ℤ) else 0) + (σ j : ℤ) - (j : ℤ)) =
      if a.1 = 0 then PowerSeries.coeff 1 S * PowerSeries.constantCoeff S ^ (d - 1) else 0 := by
  have hterm_id := prod_intCoeff_single_eq S a
    (fun j ↦ (if j = a then (1 : ℤ) else 0) + ((1 : Equiv.Perm (Fin d)) j : ℤ) - (j : ℤ))
    (by simp) (fun j hj ↦ by simp [hj])
  have hzero_of_not : ∀ σ : Equiv.Perm (Fin d),
      ¬ (∀ j : Fin d, 0 ≤ (if j = a then (1 : ℤ) else 0) + (σ j : ℤ) - (j : ℤ)) →
      (Equiv.Perm.sign σ : ℤ) • ∏ j : Fin d, powerSeriesIntCoeff S
        ((if j = a then (1 : ℤ) else 0) + (σ j : ℤ) - (j : ℤ)) = 0 := fun σ h ↦ by
    push Not at h; rcases h with ⟨j, hj⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (powerSeriesIntCoeff_of_neg S hj), smul_zero]
  by_cases ha0 : a.1 = 0
  · simp only [ha0, ↓reduceIte]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d)) (fun σ _ hσ ↦ hzero_of_not σ fun h ↦ by
        rcases perm_eq_one_or_swap_of_single_le h with rfl | ⟨_, _⟩ <;> [exact hσ rfl; omega])
      (fun h ↦ absurd (Finset.mem_univ _) h), map_one, Units.val_one, one_zsmul, hterm_id]
  · simp only [ha0, ↓reduceIte]
    let a' : Fin d := ⟨a.1 - 1, by omega⟩
    have hne : a' ≠ a := fun h ↦ by have := congrArg Fin.val h; dsimp [a'] at this; omega
    let τ : Equiv.Perm (Fin d) := Equiv.swap a' a
    have hτ_ne : τ ≠ 1 := fun h ↦ hne (by simpa [τ] using (Equiv.Perm.congr_fun h a').symm)
    rw [← Finset.sum_subset (Finset.subset_univ ({1, τ} : Finset (Equiv.Perm (Fin d))))
      (fun σ _ hσ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
        exact hzero_of_not σ fun h ↦ by
          rcases perm_eq_one_or_swap_of_single_le h with rfl | ⟨_, rfl⟩
          · exact hσ.1 rfl
          · exact hσ.2 rfl),
      Finset.sum_pair hτ_ne.symm, map_one, Units.val_one, one_zsmul, hterm_id,
      Equiv.Perm.sign_swap hne]
    have hterm_swap := prod_intCoeff_single_eq S a'
      (fun j ↦ (if j = a then (1 : ℤ) else 0) + (τ j : ℤ) - (j : ℤ))
      (by simp only [hne, ↓reduceIte, τ, Equiv.swap_apply_left, a']; omega)
      (fun j hj' ↦ by
        by_cases hja : j = a
        · subst hja; simp only [↓reduceIte, τ, Equiv.swap_apply_right, a']; omega
        · rw [show τ j = j from Equiv.swap_apply_of_ne_of_ne hj' hja]; simp [hja])
    rw [hterm_swap]; simp

/-- General divisorial constant-term extraction over any commutative ring $R$: for $1 \le d$ and
$\deg P \le d$, `AlgebraicGeometry.iteratedLaurentConstTerm` extracts the exact two leading
coefficients of $P$ weighted by the constant and linear coefficients of $S$. -/
theorem iteratedLaurentConstTerm_of_natDegree_le_general {d : ℕ} (hd : 1 ≤ d) {P : R[X]}
    (hP : P.natDegree ≤ d) (S : PowerSeries R) :
    iteratedLaurentConstTerm d P S =
      P.coeff d * (PowerSeries.coeff 1 S * PowerSeries.constantCoeff S ^ (d - 1)) +
        P.coeff (d - 1) * PowerSeries.constantCoeff S ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [iteratedLaurentConstTerm_eq_sum_of_natDegree_le hP]
  simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  let B := Fintype.piFinset (fun _ : Fin (d' + 1) ↦ Finset.range (d' + 2))
  let S₁ : Finset (Fin (d' + 1) → ℕ) := Finset.univ.image (fun a : Fin (d' + 1) ↦ Pi.single a 1)
  let S₀ : Finset (Fin (d' + 1) → ℕ) := insert 0 S₁
  have hS₀_sub : S₀ ⊆ B := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm₁
    · exact Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (by simp)
    · rcases Finset.mem_image.mp hm₁ with ⟨a, _, rfl⟩
      refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr ?_
      by_cases hja : j = a <;> simp [hja, Pi.single_eq_of_ne]
  have hzero_notMem : (0 : Fin (d' + 1) → ℕ) ∉ S₁ := by
    intro h; rcases Finset.mem_image.mp h with ⟨a, _, ha⟩
    have := congrFun ha a; simp at this
  have hvanish : ∀ m ∈ B, m ∉ S₀ →
      ∑ σ : Equiv.Perm (Fin (d' + 1)), (Equiv.Perm.sign σ : ℤ) •
        (P.coeff (d' + ∑ j : Fin (d' + 1), m j) *
          ∏ j : Fin (d' + 1), powerSeriesIntCoeff S ((m j : ℤ) + (σ j : ℤ) - (j : ℤ))) = 0 := by
    intro m _ hm
    have hsum_ge : 2 ≤ ∑ j : Fin (d' + 1), m j := by
      by_contra hlt; push Not at hlt
      cases hsum : ∑ j : Fin (d' + 1), m j with
      | zero =>
        exact hm ((funext fun j ↦ (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j)) ▸
          Finset.mem_insert_self _ _)
      | succ k =>
        obtain rfl : k = 0 := by omega
        have ⟨a, ha⟩ : ∃ a : Fin (d' + 1), m a ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ j : Fin (d' + 1), m j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j; omega
        have ha_le := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
        have hrest : ∑ i ∈ Finset.univ.erase a, m i = 0 := by
          have := Finset.add_sum_erase Finset.univ m (Finset.mem_univ a); omega
        have hms : m = Pi.single a 1 := funext fun j ↦ by
          by_cases hja : j = a
          · subst hja; simp [show m j = 1 by omega]
          · simp [Pi.single_eq_of_ne hja,
              Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩)]
        exact hm (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hms.symm⟩))
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < d' + ∑ j, m j)]
  rw [← Finset.sum_subset hS₀_sub hvanish, Finset.sum_insert hzero_notMem, Nat.add_sub_cancel,
    add_comm]
  congr 1
  · rw [Finset.sum_image (s := Finset.univ) fun a _ b _ hab ↦ by
      by_contra hne; have hval := congrFun hab a
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval; exact one_ne_zero hval]
    have hsum_a : ∀ a : Fin (d' + 1),
        ∑ σ : Equiv.Perm (Fin (d' + 1)), (Equiv.Perm.sign σ : ℤ) •
          (P.coeff (d' + ∑ j, (Pi.single a (1 : ℕ) : Fin (d' + 1) → ℕ) j) *
            ∏ j, powerSeriesIntCoeff S
              (((Pi.single a (1 : ℕ) : Fin (d' + 1) → ℕ) j : ℤ) + (σ j : ℤ) - (j : ℤ))) =
        P.coeff (d' + 1) *
          (if a.1 = 0 then PowerSeries.coeff 1 S * PowerSeries.constantCoeff S ^ d' else 0) := by
      intro a
      have hsp : ∑ j : Fin (d' + 1), (Pi.single a (1 : ℕ) : Fin (d' + 1) → ℕ) j = 1 := by
        simp [Pi.single_apply]
      have hcast : ∀ j : Fin (d' + 1),
          ((Pi.single a (1 : ℕ) : Fin (d' + 1) → ℕ) j : ℤ) = if j = a then 1 else 0 := fun j ↦ by
        by_cases hja : j = a <;> simp [hja, Pi.single_eq_of_ne]
      simp only [hsp, ← mul_smul_comm, ← Finset.mul_sum, hcast]
      simpa only [Nat.add_sub_cancel] using congrArg (P.coeff (d' + 1) * ·)
        (sum_perm_prod_intCoeff_single S a)
    rw [Finset.sum_congr rfl fun a _ ↦ hsum_a a, Finset.sum_eq_single (0 : Fin (d' + 1))]
    · simp only [Fin.val_zero, ↓reduceIte]
    · intro a _ ha; simp [show a.1 ≠ 0 from fun h ↦ ha (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hz : ∀ j : Fin (d' + 1), (0 : Fin (d' + 1) → ℕ) j = 0 := fun _ ↦ rfl
    simp only [hz, Finset.sum_const_zero, add_zero, Nat.cast_zero, zero_add, ← mul_smul_comm,
      ← Finset.mul_sum, sum_perm_prod_intCoeff_zero]

/-- Divisorial constant-term extraction over any commutative ring $R$: for $1 \le d$,
$\deg P \le d$, and $S(0) = 1$,
$\mathrm{iteratedLaurentConstTerm}(d, P, S) = P.\mathrm{coeff}\,d \cdot [t^1] S +
P.\mathrm{coeff}\,(d - 1)$. -/
theorem iteratedLaurentConstTerm_of_natDegree_le {d : ℕ} (hd : 1 ≤ d) {P : R[X]}
    (hP : P.natDegree ≤ d) {S : PowerSeries R} (hS : PowerSeries.constantCoeff S = 1) :
    iteratedLaurentConstTerm d P S = P.coeff d * PowerSeries.coeff 1 S + P.coeff (d - 1) := by
  rw [iteratedLaurentConstTerm_of_natDegree_le_general hd hP S, hS, one_pow, one_pow, mul_one,
    mul_one]

/-- Strictly sub-divisorial constant-term extraction: when $1 \le d$, $\deg P < d$, and
$S(0) = 1$, `AlgebraicGeometry.iteratedLaurentConstTerm` extracts $P.\mathrm{coeff}\,(d - 1)$. -/
theorem iteratedLaurentConstTerm_of_natDegree_lt {d : ℕ} (hd : 1 ≤ d) {P : R[X]}
    (hP : P.natDegree < d) {S : PowerSeries R} (hS : PowerSeries.constantCoeff S = 1) :
    iteratedLaurentConstTerm d P S = P.coeff (d - 1) := by
  rw [iteratedLaurentConstTerm_of_natDegree_le hd (le_of_lt hP) hS,
    Polynomial.coeff_eq_zero_of_natDegree_lt hP, zero_mul, zero_add]

end DivisorialExtraction

/-! ### Univariate Lagrange residue lemmas -/

section UnivariateLagrangeResidue

variable {K : Type*} [Field K]

private lemma sum_inv_prod_sub_mul_prod_one_sub_X {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) {v : ι → K} (hv : Set.InjOn v s) :
    ∑ i ∈ s,
      Polynomial.C (∏ j ∈ s.erase i, (v i - v j))⁻¹ *
        ∏ j ∈ s.erase i, (1 - Polynomial.C (v j) * Polynomial.X) =
      Polynomial.X ^ (#s - 1) := by
  let ev : K[X] →+* LaurentPolynomial K :=
    Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))
  have heval : ∑ i ∈ s, ev (Lagrange.basis s v i) = 1 := by
    rw [← map_sum, Lagrange.sum_basis hv hs, map_one]
  have hmul := congrArg (LaurentPolynomial.T ((#s - 1 : ℕ) : ℤ) * ·) heval
  rw [mul_one, Finset.mul_sum] at hmul
  apply Polynomial.toLaurent_injective
  rw [map_sum, Polynomial.toLaurent_X_pow, ← hmul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Lagrange.basis, map_prod, map_mul, Polynomial.toLaurent_C, map_prod]
  have hT_pow : LaurentPolynomial.T ((#s - 1 : ℕ) : ℤ) =
      ∏ _j ∈ s.erase i, (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial K) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem hi, LaurentPolynomial.T_pow, mul_one]
  have hfac : ∀ j ∈ s.erase i, ev (Lagrange.basisDivisor (v i) (v j)) =
      LaurentPolynomial.C (v i - v j)⁻¹ *
        (LaurentPolynomial.T (-1) - LaurentPolynomial.C (v j)) := fun _ _ ↦ by
    simp [ev, Lagrange.basisDivisor]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, ← Finset.prod_inv_distrib,
    map_prod LaurentPolynomial.C, ← mul_assoc, mul_comm (LaurentPolynomial.T _), mul_assoc,
    hT_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_sub, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    map_sub, map_one, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]; ring

private lemma sum_C_inv_prod_sub_mul_geomSeries {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) {v : ι → K} (hv : Set.InjOn v s) :
    ∑ i ∈ s,
      PowerSeries.C (∏ j ∈ s.erase i, (v i - v j))⁻¹ * PowerSeries.mk (fun k ↦ (v i) ^ k) =
      PowerSeries.X ^ (#s - 1) * ∏ j ∈ s, PowerSeries.mk (fun k ↦ (v j) ^ k) := by
  have hpoly := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K))
    (sum_inv_prod_sub_mul_prod_one_sub_X hs hv)
  have hmul := congrArg (· * ∏ j ∈ s, PowerSeries.mk (fun k ↦ (v j) ^ k)) hpoly
  simp only [map_sum, map_mul, map_prod, map_sub, map_one, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hmul
  rw [Finset.sum_mul] at hmul; rw [← hmul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mul_assoc]; congr 1
  conv_rhs => rw [← Finset.mul_prod_erase s _ hi]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]; simp [one_sub_C_mul_X_mul_geomSeries]

/-- Univariate Lagrange power-sum residue identity: for any nonempty finite node set $s$ on which
$v : \iota \to K$ is injective and any $m \in \mathbb{N}$,
$\sum_{i \in s} v_i^m / \prod_{j \in s \setminus \{i\}} (v_i - v_j) =
\mathrm{powerSeriesIntCoeff}\bigl(\prod_{j \in s} \sum_{k=0}^\infty v_j^k t^k\bigr)
(m - (\#s - 1))$. -/
theorem sum_pow_div_prod_sub_eq_powerSeriesIntCoeff {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (hs : s.Nonempty) {v : ι → K} (hv : Set.InjOn v s) (m : ℕ) :
    ∑ i ∈ s, (v i) ^ m / ∏ j ∈ s.erase i, (v i - v j) =
      powerSeriesIntCoeff (∏ j ∈ s, PowerSeries.mk (fun k ↦ (v j) ^ k))
        ((m : ℤ) - ((#s - 1 : ℕ) : ℤ)) := by
  have hcoeff := congrArg (PowerSeries.coeff m) (sum_C_inv_prod_sub_mul_geomSeries hs hv)
  rw [map_sum] at hcoeff
  have hlhs :
      ∑ i ∈ s, PowerSeries.coeff m
        (PowerSeries.C (∏ j ∈ s.erase i, (v i - v j))⁻¹ * PowerSeries.mk (fun k ↦ (v i) ^ k)) =
      ∑ i ∈ s, (v i) ^ m / ∏ j ∈ s.erase i, (v i - v j) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, div_eq_inv_mul]
  rw [hlhs] at hcoeff; rw [hcoeff, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [show ((m : ℤ) - ((#s - 1 : ℕ) : ℤ)) = ((m - (#s - 1) : ℕ) : ℤ) by omega,
      powerSeriesIntCoeff_ofNat]
  · rw [powerSeriesIntCoeff_of_neg _ (by omega)]

private lemma sum_weighted_coeff_prod_powerSeries {d N : ℕ} (F : ℕ → K)
    (hF : ∀ k, N < k → F k = 0) (S : Fin d → PowerSeries K) :
    ∑ r ∈ Finset.range (N + 1), F r * PowerSeries.coeff r (∏ j : Fin d, S j) =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (N + 1)),
        F (∑ j : Fin d, m j) * ∏ j : Fin d, PowerSeries.coeff (m j) (S j) := by
  induction d generalizing F with
  | zero =>
    have huniv : Fintype.piFinset (fun _ : Fin 0 ↦ Finset.range (N + 1)) = {Fin.elim0} := by
      ext m; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
    rw [huniv, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, mul_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr; rw [PowerSeries.coeff_one, ite_eq_right hr, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
  | succ d ih =>
    simp_rw [Fin.prod_univ_succ, PowerSeries.coeff_mul, Finset.mul_sum]
    let D := ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter (fun p ↦ p.1 + p.2 ≤ N)
    let T := ∏ i : Fin d, S i.succ
    trans ∑ a ∈ Finset.range (N + 1), PowerSeries.coeff a (S 0) *
        ∑ b ∈ Finset.range (N + 1), F (a + b) * PowerSeries.coeff b T
    · trans ∑ p ∈ D, F (p.1 + p.2) * (PowerSeries.coeff p.1 (S 0) * PowerSeries.coeff p.2 T)
      · rw [Finset.sum_sigma']
        refine Finset.sum_nbij' (fun x ↦ x.2) (fun p ↦ ⟨p.1 + p.2, p⟩)
          (fun x hx ↦ by
            rcases Finset.mem_sigma.mp hx with ⟨hr, hp⟩
            rw [Finset.mem_range] at hr; rw [Finset.mem_antidiagonal] at hp
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega)
          (fun p hp ↦ by
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
            exact ⟨by dsimp; omega, rfl⟩)
          (fun x hx ↦ by
            rcases Finset.mem_sigma.mp hx with ⟨_, hp⟩
            rw [Finset.mem_antidiagonal] at hp; cases x; simpa using hp)
          (fun _ _ ↦ rfl)
          (fun x hx ↦ by
            rcases Finset.mem_sigma.mp hx with ⟨_, hp⟩; rw [Finset.mem_antidiagonal] at hp; rw [hp])
      · rw [Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpD ↦ by
            rw [Finset.mem_filter, not_and] at hpD; have := hpD hp; rw [hF _ (by omega), zero_mul],
          Finset.sum_product]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_congr rfl fun a _ ↦ congrArg (PowerSeries.coeff a (S 0) * ·)
        (ih (fun b ↦ F (a + b)) (fun k hk ↦ hF (a + k) (by omega)) (fun i ↦ S i.succ))]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      exact Finset.sum_nbij' (fun p ↦ Fin.cons p.1 p.2) (fun m ↦ (m 0, Fin.tail m))
        (fun p hp ↦ by
          rcases Finset.mem_product.mp hp with ⟨ha, hm'⟩
          rw [Fintype.mem_piFinset] at hm' ⊢; exact fun j ↦ Fin.cases ha (fun i ↦ hm' i) j)
        (fun m hm ↦ by
          rw [Fintype.mem_piFinset] at hm
          exact Finset.mem_product.mpr ⟨hm 0, Fintype.mem_piFinset.mpr fun i ↦ hm i.succ⟩)
        (fun p _ ↦ by ext <;> simp) (fun m _ ↦ Fin.cons_self_tail m)
        (fun p _ ↦ by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring)

private lemma coeff_prod_C_sub_X {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (β : ι → R) :
    (∏ j ∈ s, (Polynomial.C (β j) - Polynomial.X)).natDegree ≤ #s ∧
    (∏ j ∈ s, (1 - Polynomial.C (β j) * Polynomial.X)).natDegree ≤ #s ∧
    ∀ k ≤ #s,
      (∏ j ∈ s, (Polynomial.C (β j) - Polynomial.X)).coeff (#s - k) =
        (-1 : R) ^ #s * (∏ j ∈ s, (1 - Polynomial.C (β j) * Polynomial.X)).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, fun k hk ↦ by
      obtain rfl : k = 0 := by simpa using hk
      simp⟩
  | insert a s ha ih =>
    rcases ih with ⟨hdegQ, hdegP, hcoeff⟩
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hdeg1 : (Polynomial.C (β a) - Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    have hdeg2 : (1 - Polynomial.C (β a) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_mul_le).trans (by simpa using Polynomial.natDegree_X_le)))
    refine ⟨(Polynomial.natDegree_mul_le).trans (by omega),
      (Polynomial.natDegree_mul_le).trans (by omega), fun k hk ↦ ?_⟩
    let Q := ∏ j ∈ s, (Polynomial.C (β j) - Polynomial.X)
    let P := ∏ j ∈ s, (1 - Polynomial.C (β j) * Polynomial.X)
    have hmulQ : ∀ m, ((Polynomial.C (β a) - Polynomial.X) * Q).coeff m =
        β a * Q.coeff m - (if m = 0 then 0 else Q.coeff (m - 1)) := fun m ↦ by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases m <;> simp [Polynomial.coeff_X_mul]
    have hmulP : ∀ m, ((1 - Polynomial.C (β a) * Polynomial.X) * P).coeff m =
        P.coeff m - (if m = 0 then 0 else β a * P.coeff (m - 1)) := fun m ↦ by
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
      cases m <;> simp [Polynomial.coeff_X_mul]
    change ((Polynomial.C (β a) - Polynomial.X) * Q).coeff (#s + 1 - k) =
      (-1 : R) ^ (#s + 1) * ((1 - Polynomial.C (β a) * Polynomial.X) * P).coeff k
    cases k with
    | zero =>
      have hc0 : Q.coeff #s = (-1 : R) ^ #s * P.coeff 0 := by simpa using hcoeff 0 (Nat.zero_le _)
      rw [Nat.sub_zero, hmulQ, hmulP, ite_eq_right (Nat.succ_ne_zero #s), ite_eq_left rfl,
        Nat.add_sub_cancel, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegQ),
        mul_zero, zero_sub, sub_zero, hc0, pow_succ']; ring
    | succ m =>
      rw [Nat.succ_sub_succ, hmulQ, hmulP, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      by_cases hlt : m < #s
      · rw [ite_eq_right (by omega : #s - m ≠ 0), show #s - m - 1 = #s - (m + 1) by omega,
          hcoeff m (by omega), hcoeff (m + 1) hlt, pow_succ']; ring
      · obtain rfl : m = #s := by omega
        have hcs : Q.coeff 0 = (-1 : R) ^ #s * P.coeff #s := by simpa using hcoeff #s le_rfl
        rw [Nat.sub_self, ite_eq_left rfl, sub_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdegP),
          zero_sub, hcs, pow_succ']; ring

private lemma sum_poly_coeff_mul_powerSeriesIntCoeff {R : Type*} [CommRing R]
    {f : ℕ} {P : R[X]} (hP : P.natDegree ≤ f) (G : PowerSeries R) (M : ℤ) :
    ∑ k ∈ Finset.range (f + 1), P.coeff k * powerSeriesIntCoeff G (M - (k : ℤ)) =
      powerSeriesIntCoeff ((P : PowerSeries R) * G) M := by
  cases M with
  | negSucc m =>
    rw [powerSeriesIntCoeff_negSucc]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [powerSeriesIntCoeff_of_neg G (by omega), mul_zero]
  | ofNat m =>
    change ∑ k ∈ Finset.range (f + 1), P.coeff k * powerSeriesIntCoeff G ((m : ℤ) - (k : ℤ)) =
      powerSeriesIntCoeff ((P : PowerSeries R) * G) (m : ℤ)
    rw [powerSeriesIntCoeff_ofNat, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (P : PowerSeries R) * PowerSeries.coeff b G) m]
    simp only [Polynomial.coeff_coe]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : min f m + 1 ≤ f + 1)) fun k hk hkn ↦ by
        rw [Finset.mem_range] at hk hkn; rw [powerSeriesIntCoeff_of_neg G (by omega), mul_zero],
      ← Finset.sum_subset (Finset.range_mono (by omega : min f m + 1 ≤ m + 1)) fun k hk hkn ↦ by
        rw [Finset.mem_range] at hk hkn
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show ((m : ℤ) - (k : ℤ)) = ((m - k : ℕ) : ℤ) by omega, powerSeriesIntCoeff_ofNat]

/-- Univariate dual-Chern Lagrange residue identity: for $n \ge 1$, pairwise distinct
$w : \mathrm{Fin}\,n \to K$, any $\beta : \mathrm{Fin}\,f \to K$, and any $r \in \mathbb{N}$,
$\sum_{a=0}^{n-1} w_a^r \prod_{j=0}^{f-1} (\beta_j - w_a) / \prod_{b \neq a} (w_a - w_b) =
(-1)^f \cdot \mathrm{powerSeriesIntCoeff}(\mathrm{dualVirtualChernSeries}\,w\,\beta)
(r + f + 1 - n)$. -/
theorem sum_pow_mul_prod_sub_div_prod_sub {n f : ℕ} (hn : 1 ≤ n)
    {w : Fin n → K} (hw : Function.Injective w) (β : Fin f → K) (r : ℕ) :
    ∑ a : Fin n, (w a) ^ r * (∏ j : Fin f, (β j - w a)) /
        ∏ b ∈ (Finset.univ : Finset (Fin n)).erase a, (w a - w b) =
      (-1 : K) ^ f * powerSeriesIntCoeff (dualVirtualChernSeries w β)
        ((r : ℤ) + (f : ℤ) + 1 - (n : ℤ)) := by
  let Q : K[X] := ∏ j : Fin f, (Polynomial.C (β j) - Polynomial.X)
  let Qtilde : K[X] := ∏ j : Fin f, (1 - Polynomial.C (β j) * Polynomial.X)
  have hQ_info := coeff_prod_C_sub_X (Finset.univ : Finset (Fin f)) β
  simp only [Finset.card_univ, Fintype.card_fin] at hQ_info
  rcases hQ_info with ⟨hdegQ, hdegQt, hcoeffQ⟩
  have hQ_eval : ∀ x : K, ∏ j : Fin f, (β j - x) = ∑ i ∈ Finset.range (f + 1), Q.coeff i * x ^ i :=
    fun x ↦ by
      rw [show ∏ j : Fin f, (β j - x) = Q.eval x by simp [Q, Polynomial.eval_prod],
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegQ)]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  let G : PowerSeries K := ∏ a : Fin n, PowerSeries.mk (fun j ↦ (w a) ^ j)
  trans ∑ i ∈ Finset.range (f + 1), Q.coeff i *
      ∑ a : Fin n, (w a) ^ (r + i) / ∏ b ∈ (Finset.univ : Finset (Fin n)).erase a, (w a - w b)
  · simp_rw [hQ_eval, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
  · rw [Finset.sum_congr rfl fun i _ ↦ congrArg (Q.coeff i * ·) (by
        simpa [Finset.card_univ, Fintype.card_fin] using
          sum_pow_div_prod_sub_eq_powerSeriesIntCoeff hne hw.injOn (r + i)),
      ← Finset.sum_range_reflect]
    have hreflect : ∑ k ∈ Finset.range (f + 1), Q.coeff (f + 1 - 1 - k) *
          powerSeriesIntCoeff G ((r : ℤ) + ((f + 1 - 1 - k : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)) =
        (-1 : K) ^ f * ∑ k ∈ Finset.range (f + 1), Qtilde.coeff k *
          powerSeriesIntCoeff G (((r : ℤ) + (f : ℤ) + 1 - (n : ℤ)) - (k : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Nat.add_sub_cancel, hcoeffQ k (by omega),
        show ((r : ℤ) + ((f - k : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)) =
          ((r : ℤ) + (f : ℤ) + 1 - (n : ℤ)) - (k : ℤ) by omega, mul_assoc]
    rw [hreflect, sum_poly_coeff_mul_powerSeriesIntCoeff hdegQt]
    have hcoe : (Qtilde : PowerSeries K) =
        ∏ j : Fin f, (1 - PowerSeries.C (β j) * PowerSeries.X) := by
      change Polynomial.coeToPowerSeries.ringHom Qtilde = _; simp [Qtilde]
    rw [hcoe, ← dualVirtualChernSeries_def]

end UnivariateLagrangeResidue

/-! ### Partial-flag $(1, d)$ torus localization sum and residue theorem -/

section FlagLocalization

variable {K : Type*} [Field K]

/-- The algebraic Atiyah–Bott / Bérczi–Szenes $(1, d)$ partial-flag localization sum over
$d$-element subsets $H \subseteq \mathrm{Fin}\,n$ and distinguished elements $\gamma \in H$. -/
noncomputable def flagLocalizationSum {n f : ℕ} (w : Fin n → K) (β : Fin f → K)
    (d : ℕ) (P : K[X]) : K :=
  ∑ H ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
    ∑ γ ∈ H,
      (P.eval (w γ) * ∏ δ ∈ H, ∏ j : Fin f, (β j - w δ)) /
        ((∏ δ ∈ (Finset.univ : Finset (Fin n)).erase γ, (w δ - w γ)) *
          ∏ δ ∈ H.erase γ, ∏ ε ∈ Finset.univ \ H, (w ε - w δ))

/-- Definitional unfolding of `AlgebraicGeometry.flagLocalizationSum`. -/
lemma flagLocalizationSum_def {n f : ℕ} (w : Fin n → K) (β : Fin f → K) (d : ℕ) (P : K[X]) :
    flagLocalizationSum w β d P =
      ∑ H ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∑ γ ∈ H,
          (P.eval (w γ) * ∏ δ ∈ H, ∏ j : Fin f, (β j - w δ)) /
            ((∏ δ ∈ (Finset.univ : Finset (Fin n)).erase γ, (w δ - w γ)) *
              ∏ δ ∈ H.erase γ, ∏ ε ∈ Finset.univ \ H, (w ε - w δ)) := rfl

@[simp, grind =]
lemma flagLocalizationSum_zero_dim {n f : ℕ} (w : Fin n → K) (β : Fin f → K) (P : K[X]) :
    flagLocalizationSum w β 0 P = 0 := by simp [flagLocalizationSum_def]

@[simp, grind =]
lemma flagLocalizationSum_zero_poly {n f : ℕ} (w : Fin n → K) (β : Fin f → K) (d : ℕ) :
    flagLocalizationSum w β d 0 = 0 := by simp [flagLocalizationSum_def]

lemma flagLocalizationSum_of_lt {n f d : ℕ} (h : n < d) (w : Fin n → K) (β : Fin f → K)
    (P : K[X]) : flagLocalizationSum w β d P = 0 := by
  rw [flagLocalizationSum_def, Finset.powersetCard_eq_empty.mpr (by simpa using h),
    Finset.sum_empty]

/-- Additivity of `AlgebraicGeometry.flagLocalizationSum` in the polynomial $P$. -/
theorem flagLocalizationSum_add {n f : ℕ} (w : Fin n → K) (β : Fin f → K) (d : ℕ) (P Q : K[X]) :
    flagLocalizationSum w β d (P + Q) =
      flagLocalizationSum w β d P + flagLocalizationSum w β d Q := by
  simp only [flagLocalizationSum_def, Polynomial.eval_add, add_mul, add_div, Finset.sum_add_distrib]

/-- Scalar homogeneity of `AlgebraicGeometry.flagLocalizationSum` under `Polynomial.C c * P`. -/
theorem flagLocalizationSum_C_mul {n f : ℕ} (w : Fin n → K) (β : Fin f → K) (d : ℕ)
    (c : K) (P : K[X]) :
    flagLocalizationSum w β d (Polynomial.C c * P) = c * flagLocalizationSum w β d P := by
  simp only [flagLocalizationSum_def, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc,
    mul_div_assoc, ← Finset.mul_sum]

private lemma univ_erase_eq_union_sdiff {n : ℕ} {H : Finset (Fin n)} {γ : Fin n} (hγ : γ ∈ H) :
    (Finset.univ : Finset (Fin n)).erase γ = H.erase γ ∪ (Finset.univ \ H) ∧
      Disjoint (H.erase γ) (Finset.univ \ H) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h1)⟩
  ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
    Finset.mem_sdiff, true_and]
  by_cases hx : x ∈ H
  · simp [hx]
  · simp [hx, show x ≠ γ from fun h ↦ hx (h ▸ hγ)]

private lemma det_rev_vandermonde_mul_det_vandermonde {d : ℕ} (x : Fin d → K) :
    (Matrix.of (fun i j : Fin d ↦ (x i) ^ (j.rev : ℕ))).det * (Matrix.vandermonde x).det =
      ∏ i : Fin d, ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, (x i - x j) := by
  have hdet1 : (Matrix.of (fun i j : Fin d ↦ (x i) ^ (j.rev : ℕ))).det =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
    have h1 : Matrix.of (fun i j : Fin d ↦ (x i) ^ (j.rev : ℕ)) =
        (Matrix.vandermonde x).submatrix id Fin.revPerm := by ext i j; rfl
    have h2 : (Matrix.vandermonde x).submatrix Fin.revPerm id =
        Matrix.vandermonde (x ∘ Fin.rev) := by ext i j; rfl
    rw [h1, Matrix.det_permute', ← Matrix.det_permute, h2, Matrix.det_vandermonde,
      ← Finset.prod_sigma Finset.univ (fun i : Fin d ↦ Finset.Ioi i)
        (fun p ↦ (x ∘ Fin.rev) p.2 - (x ∘ Fin.rev) p.1),
      ← Finset.prod_sigma Finset.univ (fun i : Fin d ↦ Finset.Ioi i) (fun p ↦ x p.1 - x p.2)]
    exact Finset.prod_nbij' (fun p ↦ ⟨p.2.rev, p.1.rev⟩) (fun p ↦ ⟨p.2.rev, p.1.rev⟩)
      (fun p hp ↦ by rw [Finset.mem_sigma, Finset.mem_Ioi] at hp ⊢
                     exact ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hp.2⟩)
      (fun p hp ↦ by rw [Finset.mem_sigma, Finset.mem_Ioi] at hp ⊢
                     exact ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hp.2⟩)
      (fun p _ ↦ by cases p; simp) (fun p _ ↦ by cases p; simp) (fun _ _ ↦ rfl)
  rw [hdet1, Matrix.det_vandermonde]
  have hswap : ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (x j - x i) =
      ∏ i : Fin d, ∏ j ∈ Finset.Iio i, (x i - x j) := by
    rw [← Finset.prod_sigma Finset.univ (fun i : Fin d ↦ Finset.Ioi i) (fun p ↦ x p.2 - x p.1),
      ← Finset.prod_sigma Finset.univ (fun i : Fin d ↦ Finset.Iio i) (fun p ↦ x p.1 - x p.2)]
    exact Finset.prod_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by rw [Finset.mem_sigma, Finset.mem_Ioi] at hp
                     exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr hp.2⟩)
      (fun p hp ↦ by rw [Finset.mem_sigma, Finset.mem_Iio] at hp
                     exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hp.2⟩)
      (fun p _ ↦ by cases p; rfl) (fun p _ ↦ by cases p; rfl) (fun _ _ ↦ rfl)
  rw [hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦
    absurd (lt_trans (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)) (lt_irrefl i))]
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext j; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
    Finset.mem_univ, and_true]
  exact ⟨fun h ↦ by rcases h with h | h <;> [exact ne_of_gt h; exact ne_of_lt h],
    fun h ↦ ne_iff_lt_or_gt.mp h.symm⟩

private lemma sum_m_eval_eq_lagrange {d' n : ℕ} {w : Fin n → K} (hw : Function.Injective w)
    (P : K[X]) {a : Fin (d' + 1) → Fin n} (ha : Function.Injective a) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin (d' + 1) ↦ Finset.range (P.natDegree + 1)),
        P.coeff (d' + ∑ j : Fin (d' + 1), m j) * ∏ j : Fin (d' + 1), (w (a j)) ^ (m j) =
      ∑ γ ∈ Finset.univ.image a,
        P.eval (w γ) / ∏ δ ∈ (Finset.univ.image a).erase γ, (w γ - w δ) := by
  let H : Finset (Fin n) := Finset.univ.image a
  let G : PowerSeries K := ∏ δ ∈ H, PowerSeries.mk (fun k ↦ (w δ) ^ k)
  have hH_card : #H = d' + 1 := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hS : ∏ j : Fin (d' + 1), PowerSeries.mk (fun k ↦ (w (a j)) ^ k) = G :=
    (Finset.prod_image (f := fun δ ↦ PowerSeries.mk (fun k ↦ (w δ) ^ k))
      (fun _ _ _ _ h ↦ ha h)).symm
  have h1 := sum_weighted_coeff_prod_powerSeries (N := P.natDegree) (fun r ↦ P.coeff (d' + r))
    (fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    (fun j : Fin (d' + 1) ↦ PowerSeries.mk (fun k ↦ (w (a j)) ^ k))
  simp only [PowerSeries.coeff_mk] at h1
  rw [← h1, hS]
  have hRHS : ∑ γ ∈ H, P.eval (w γ) / ∏ δ ∈ H.erase γ, (w γ - w δ) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * powerSeriesIntCoeff G ((k : ℤ) - ((d' : ℕ) : ℤ)) := by
    simp_rw [Polynomial.eval_eq_sum_range, div_eq_mul_inv, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpull : ∑ γ ∈ H, P.coeff k * (w γ) ^ k * (∏ δ ∈ H.erase γ, (w γ - w δ))⁻¹ =
        P.coeff k * ∑ γ ∈ H, (w γ) ^ k / ∏ δ ∈ H.erase γ, (w γ - w δ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv, mul_assoc]
    rw [hpull, sum_pow_div_prod_sub_eq_powerSeriesIntCoeff hH_ne hw.injOn k, hH_card,
      Nat.add_sub_cancel]
  rw [hRHS]
  conv_lhs =>
    rw [← Finset.sum_subset (Finset.filter_subset (fun r ↦ d' + r ≤ P.natDegree) _)
      fun r hr hr' ↦ by
        rw [Finset.mem_filter, not_and] at hr'; have := hr' hr
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]]
  conv_rhs =>
    rw [← Finset.sum_subset (Finset.filter_subset (fun k ↦ d' ≤ k) _) fun k hk hk' ↦ by
      rw [Finset.mem_filter, not_and] at hk'; have := hk' hk
      rw [powerSeriesIntCoeff_of_neg _ (by omega), mul_zero]]
  exact Finset.sum_nbij' (fun r ↦ d' + r) (fun k ↦ k - d')
    (fun _ hr ↦ by rw [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega)
    (fun _ hk ↦ by rw [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
    (fun _ _ ↦ by omega) (fun _ hk ↦ by rw [Finset.mem_filter] at hk; omega)
    (fun r _ ↦ by
      rw [show ((d' + r : ℕ) : ℤ) - ((d' : ℕ) : ℤ) = (r : ℤ) by omega, powerSeriesIntCoeff_ofNat])

private lemma flag_denom_eq_signed {n f d : ℕ} (hdf : d + f = n) (w : Fin n → K)
    {H : Finset (Fin n)} (hH : H ∈ (Finset.univ : Finset (Fin n)).powersetCard d)
    {γ : Fin n} (hγ : γ ∈ H) :
    ((∏ δ ∈ (Finset.univ : Finset (Fin n)).erase γ, (w δ - w γ)) *
      ∏ δ ∈ H.erase γ, ∏ ε ∈ Finset.univ \ H, (w ε - w δ)) =
      (-1 : K) ^ (d - 1 + d * f) *
        ((∏ δ ∈ H.erase γ, (w γ - w δ)) * ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w δ - w ε)) := by
  have hH_card : #H = d := (Finset.mem_powersetCard.mp hH).2
  have hsdiff_card : #(Finset.univ \ H) = f := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ H),
      Finset.card_univ, Fintype.card_fin, hH_card]; omega
  rcases univ_erase_eq_union_sdiff hγ with ⟨hunion, hdisj⟩
  rw [hunion, Finset.prod_union hdisj, mul_assoc,
    Finset.mul_prod_erase H (fun δ ↦ ∏ ε ∈ Finset.univ \ H, (w ε - w δ)) hγ]
  have hflip1 : ∏ δ ∈ H.erase γ, (w δ - w γ) =
      (-1 : K) ^ (d - 1) * ∏ δ ∈ H.erase γ, (w γ - w δ) := by
    rw [Finset.prod_congr rfl fun _ _ ↦ show w _ - w γ = (-1 : K) * (w γ - w _) by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hγ, hH_card]
  have hflip2 : ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w ε - w δ) =
      (-1 : K) ^ (d * f) * ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w δ - w ε) := by
    have hin : ∀ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w ε - w δ) =
        (-1 : K) ^ f * ∏ ε ∈ Finset.univ \ H, (w δ - w ε) := fun δ _ ↦ by
      rw [Finset.prod_congr rfl fun _ _ ↦ show w _ - w δ = (-1 : K) * (w δ - w _) by ring,
        Finset.prod_mul_distrib, Finset.prod_const, hsdiff_card]
    rw [Finset.prod_congr rfl hin, Finset.prod_mul_distrib, Finset.prod_const, hH_card,
      ← pow_mul, mul_comm f d]
  rw [hflip1, hflip2, pow_add]; ring

private lemma iteratedLaurentConstTerm_dualVirtualChern_expand {n f d' : ℕ}
    (hdf : d' + 1 + f = n) {w : Fin n → K} (hw : Function.Injective w)
    (β : Fin f → K) (P : K[X]) :
    let c : Fin n → K := fun x ↦
      (∏ i : Fin f, (β i - w x)) / ∏ b ∈ (Finset.univ : Finset (Fin n)).erase x, (w x - w b)
    iteratedLaurentConstTerm (d' + 1) P (dualVirtualChernSeries w β) =
      (-1 : K) ^ (f * (d' + 1)) *
        ∑ a : Fin (d' + 1) → Fin n,
          (∏ j : Fin (d' + 1), c (a j)) * (∏ j : Fin (d' + 1), (w (a j)) ^ (j.rev : ℕ)) *
            (Matrix.vandermonde (w ∘ a)).det *
              ∑ m ∈ Fintype.piFinset (fun _ : Fin (d' + 1) ↦ Finset.range (P.natDegree + 1)),
                P.coeff (d' + ∑ j : Fin (d' + 1), m j) * ∏ j : Fin (d' + 1), (w (a j)) ^ (m j) := by
  intro c
  have hcoeff_c : ∀ r : ℕ,
      powerSeriesIntCoeff (dualVirtualChernSeries w β) ((r : ℤ) - (d' : ℤ)) =
        (-1 : K) ^ f * ∑ x : Fin n, c x * (w x) ^ r := fun r ↦ by
    have huni := sum_pow_mul_prod_sub_div_prod_sub (by omega : 1 ≤ n) hw β r
    rw [show ((r : ℤ) + (f : ℤ) + 1 - (n : ℤ)) = (r : ℤ) - (d' : ℤ) by omega] at huni
    have hmul := congrArg ((-1 : K) ^ f * ·) huni
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
    rw [← hmul]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; ring)
  rw [iteratedLaurentConstTerm_def]
  let Mset := Fintype.piFinset (fun _ : Fin (d' + 1) ↦ Finset.range (P.natDegree + 1))
  have hprod : ∀ (σ : Equiv.Perm (Fin (d' + 1))) (m : Fin (d' + 1) → ℕ),
      P.coeff (d' + ∑ j, m j) *
        ∏ j, powerSeriesIntCoeff (dualVirtualChernSeries w β) ((m j : ℤ) + (σ j : ℤ) - (j : ℤ)) =
      ∑ a : Fin (d' + 1) → Fin n,
        (-1 : K) ^ (f * (d' + 1)) * (∏ j, c (a j)) * (∏ j, (w (a j)) ^ (j.rev : ℕ)) *
          (∏ j, (w (a j)) ^ ((σ j : ℕ))) *
            (P.coeff (d' + ∑ j, m j) * ∏ j, (w (a j)) ^ (m j)) := fun σ m ↦ by
    have hfac : ∀ j : Fin (d' + 1),
        powerSeriesIntCoeff (dualVirtualChernSeries w β) ((m j : ℤ) + (σ j : ℤ) - (j : ℤ)) =
          (-1 : K) ^ f * ∑ x : Fin n, c x * (w x) ^ (m j + (σ j : ℕ) + (j.rev : ℕ)) := fun j ↦ by
      have hj_rev : (j.rev : ℕ) = d' - j.1 := by simp only [Fin.val_rev]; omega
      have hj_lt : j.1 ≤ d' := Nat.lt_succ_iff.mp j.isLt
      rw [show ((m j : ℤ) + (σ j : ℤ) - (j : ℤ)) =
        ((m j + (σ j : ℕ) + (j.rev : ℕ) : ℕ) : ℤ) - (d' : ℤ) by omega, hcoeff_c]
    rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, Fintype.prod_sum, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [pow_add, Finset.prod_mul_distrib]; ring
  simp_rw [hprod]
  conv_lhs =>
    arg 2; ext σ
    rw [Finset.sum_comm, Finset.smul_sum]
    arg 2; ext a
    rw [Finset.smul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hdet : (Matrix.vandermonde (w ∘ a)).det =
      ∑ σ : Equiv.Perm (Fin (d' + 1)),
        (Equiv.Perm.sign σ : ℤ) • ∏ j : Fin (d' + 1), (w (a j)) ^ ((σ j : ℕ)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hdet, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [zsmul_eq_mul]; ring

private lemma sum_fiber_eq_flag_terms {n f d' : ℕ} {w : Fin n → K} (hw : Function.Injective w)
    (β : Fin f → K) (P : K[X])
    {H : Finset (Fin n)} (hH : H ∈ (Finset.univ : Finset (Fin n)).powersetCard (d' + 1)) :
    let c : Fin n → K := fun x ↦
      (∏ i : Fin f, (β i - w x)) / ∏ b ∈ (Finset.univ : Finset (Fin n)).erase x, (w x - w b)
    ∑ a ∈ ((Finset.univ : Finset (Fin (d' + 1) → Fin n)).filter Function.Injective).filter
      (fun a ↦ Finset.univ.image a = H),
      (∏ j : Fin (d' + 1), c (a j)) * (∏ j : Fin (d' + 1), (w (a j)) ^ (j.rev : ℕ)) *
        (Matrix.vandermonde (w ∘ a)).det *
          ∑ m ∈ Fintype.piFinset (fun _ : Fin (d' + 1) ↦ Finset.range (P.natDegree + 1)),
            P.coeff (d' + ∑ j : Fin (d' + 1), m j) * ∏ j : Fin (d' + 1), (w (a j)) ^ (m j) =
      ∑ γ ∈ H,
        (P.eval (w γ) * ∏ δ ∈ H, ∏ j : Fin f, (β j - w δ)) /
          ((∏ δ ∈ H.erase γ, (w γ - w δ)) * ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w δ - w ε)) := by
  intro c
  let eH : Fin (d' + 1) ≃o H := H.orderIsoOfFin (Finset.mem_powersetCard.mp hH).2
  let ιH : Fin (d' + 1) → Fin n := fun j ↦ (eH j).1
  have hιH_inj : Function.Injective ιH := fun _ _ hij ↦ eH.injective (Subtype.ext hij)
  have hιH_img : Finset.univ.image ιH = H := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, ιH]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eH j).2, fun hx ↦ ⟨eH.symm ⟨x, hx⟩, by simp⟩⟩
  have hcomp_img : ∀ τ : Equiv.Perm (Fin (d' + 1)), Finset.univ.image (ιH ∘ τ) = H := fun τ ↦ by
    rw [← hιH_img]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨τ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨τ.symm j, by simpa using hj⟩⟩
  have hdet_pull : ∀ Sγ : K,
      (∏ δ ∈ H, c δ) *
        ((Matrix.of (fun i j : Fin (d' + 1) ↦ ((w ∘ ιH) i) ^ (j.rev : ℕ))).det *
          (Matrix.vandermonde (w ∘ ιH)).det) * Sγ =
      ∑ τ : Equiv.Perm (Fin (d' + 1)),
        (∏ δ ∈ H, c δ) *
          ((Equiv.Perm.sign τ : ℤ) • ∏ j : Fin (d' + 1), (w (ιH (τ j))) ^ (j.rev : ℕ)) *
          (Matrix.vandermonde (w ∘ ιH)).det * Sγ := fun Sγ ↦ by
    have hdet : (Matrix.of (fun i j : Fin (d' + 1) ↦ ((w ∘ ιH) i) ^ (j.rev : ℕ))).det =
        ∑ τ : Equiv.Perm (Fin (d' + 1)),
          (Equiv.Perm.sign τ : ℤ) • ∏ j : Fin (d' + 1), (w (ιH (τ j))) ^ (j.rev : ℕ) := by
      rw [Matrix.det_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hdet, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [zsmul_eq_mul]; ring
  trans (∏ δ ∈ H, c δ) *
      ((Matrix.of (fun i j : Fin (d' + 1) ↦ ((w ∘ ιH) i) ^ (j.rev : ℕ))).det *
        (Matrix.vandermonde (w ∘ ιH)).det) *
      ∑ γ ∈ H, P.eval (w γ) / ∏ δ ∈ H.erase γ, (w γ - w δ)
  · rw [hdet_pull]; symm
    refine Finset.sum_nbij (fun τ : Equiv.Perm (Fin (d' + 1)) ↦ ιH ∘ τ)
      (fun τ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hιH_inj.comp τ.injective⟩, hcomp_img τ⟩)
      (fun _ _ _ _ hEq ↦ Equiv.ext fun j ↦ hιH_inj (congrFun hEq j))
      (fun a ha ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ha
        rcases ha with ⟨⟨_, ha_inj⟩, ha_img⟩
        have ha_mem : ∀ j, a j ∈ H := fun j ↦ ha_img ▸ Finset.mem_image_of_mem a (Finset.mem_univ j)
        let fH : Fin (d' + 1) → Fin (d' + 1) := fun j ↦ eH.symm ⟨a j, ha_mem j⟩
        have hfH_inj : Function.Injective fH := fun _ _ hij ↦
          ha_inj (congrArg Subtype.val (eH.symm.injective hij))
        exact ⟨Equiv.ofBijective fH (Finite.injective_iff_bijective.mp hfH_inj),
          Finset.mem_coe.mpr (Finset.mem_univ _), funext fun j ↦ by
            change (eH (eH.symm ⟨a j, ha_mem j⟩)).1 = a j; simp⟩)
      (fun τ _ ↦ by
        have hpc : ∏ j : Fin (d' + 1), c (ιH (τ j)) = ∏ δ ∈ H, c δ := by
          rw [Equiv.prod_comp τ (fun j ↦ c (ιH j)), ← hιH_img,
            Finset.prod_image (fun _ _ _ _ h ↦ hιH_inj h)]
        have hdτ : (Matrix.vandermonde (w ∘ (ιH ∘ τ))).det =
            (Equiv.Perm.sign τ : ℤ) • (Matrix.vandermonde (w ∘ ιH)).det := by
          have hs : Matrix.vandermonde (w ∘ (ιH ∘ τ)) =
              (Matrix.vandermonde (w ∘ ιH)).submatrix τ id := by ext i j; rfl
          rw [hs, Matrix.det_permute, zsmul_eq_mul]
        have hm := sum_m_eval_eq_lagrange hw P (hιH_inj.comp τ.injective)
        rw [hcomp_img τ] at hm
        simp only [Function.comp_apply] at hpc hm ⊢
        rw [hpc, hdτ, hm]; simp only [zsmul_eq_mul]; ring)
  · rw [det_rev_vandermonde_mul_det_vandermonde]
    have hprod_H_diff :
        ∏ i : Fin (d' + 1), ∏ j ∈ (Finset.univ : Finset (Fin (d' + 1))).erase i,
          ((w ∘ ιH) i - (w ∘ ιH) j) = ∏ δ ∈ H, ∏ δ' ∈ H.erase δ, (w δ - w δ') := by
      rw [← hιH_img, Finset.prod_image (fun _ _ _ _ h ↦ hιH_inj h)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have herase : (Finset.univ.image ιH).erase (ιH i) = (Finset.univ.erase i).image ιH := by
        ext x; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
        exact ⟨fun ⟨hne, j, hj⟩ ↦ ⟨j, fun h ↦ hne (hj ▸ congrArg ιH h), hj⟩,
          fun ⟨j, hne, hj⟩ ↦ ⟨fun h ↦ hne (hιH_inj (hj.trans h)), j, hj⟩⟩
      rw [herase, Finset.prod_image (fun _ _ _ _ h ↦ hιH_inj h)]; rfl
    have hden : ∏ δ ∈ H, ∏ b ∈ (Finset.univ : Finset (Fin n)).erase δ, (w δ - w b) =
        (∏ δ ∈ H, ∏ δ' ∈ H.erase δ, (w δ - w δ')) *
          ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w δ - w ε) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun δ hδ ↦ by
        rcases univ_erase_eq_union_sdiff hδ with ⟨hu, hd⟩; rw [hu, Finset.prod_union hd]
    have hne_H : ∏ δ ∈ H, ∏ δ' ∈ H.erase δ, (w δ - w δ') ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hδ' ↦
        sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hδ') (hw h).symm
    have hc_prod : (∏ δ ∈ H, c δ) * (∏ δ ∈ H, ∏ δ' ∈ H.erase δ, (w δ - w δ')) =
        (∏ δ ∈ H, ∏ j : Fin f, (β j - w δ)) / ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w δ - w ε) := by
      simp only [c, Finset.prod_div_distrib, hden]; field_simp [hne_H]
    rw [hprod_H_diff, hc_prod, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Partial-Flag Localization-to-Residue Theorem** (algebraic Bérczi–Szenes / Farkas–Rimányi
residue formula): over any field $K$, when $d + f = n$ and the ambient weights
$w : \mathrm{Fin}\,n \to K$ are pairwise distinct, the $(1, d)$ partial-flag localization sum
equals $(-1)^{d + 1}$ times the iterated Laurent constant term of $P$ against the dual virtual
Chern series $c(F^\vee - V^\vee)$. -/
theorem flagLocalizationSum_eq_iteratedLaurentConstTerm {n f d : ℕ}
    (hdf : d + f = n) {w : Fin n → K} (hw : Function.Injective w)
    (β : Fin f → K) (P : K[X]) :
    flagLocalizationSum w β d P =
      (-1 : K) ^ (d + 1) * iteratedLaurentConstTerm d P (dualVirtualChernSeries w β) := by
  cases d with
  | zero => simp
  | succ d' =>
    rw [iteratedLaurentConstTerm_dualVirtualChern_expand hdf hw β P]; dsimp only
    let c : Fin n → K := fun x ↦
      (∏ i : Fin f, (β i - w x)) / ∏ b ∈ (Finset.univ : Finset (Fin n)).erase x, (w x - w b)
    have hgroup :
        ∑ a : Fin (d' + 1) → Fin n,
          (∏ j, c (a j)) * (∏ j, (w (a j)) ^ (j.rev : ℕ)) * (Matrix.vandermonde (w ∘ a)).det *
            ∑ m ∈ Fintype.piFinset (fun _ : Fin (d' + 1) ↦ Finset.range (P.natDegree + 1)),
              P.coeff (d' + ∑ j, m j) * ∏ j, (w (a j)) ^ (m j) =
        ∑ H ∈ (Finset.univ : Finset (Fin n)).powersetCard (d' + 1), ∑ γ ∈ H,
          (P.eval (w γ) * ∏ δ ∈ H, ∏ j : Fin f, (β j - w δ)) /
            ((∏ δ ∈ H.erase γ, (w γ - w δ)) * ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w δ - w ε)) := by
      rw [← Finset.sum_subset (Finset.filter_subset Function.Injective Finset.univ) fun a _ ha ↦ by
        rw [Finset.mem_filter] at ha
        have hnot : ¬ Function.Injective a := fun hinj ↦ ha ⟨Finset.mem_univ _, hinj⟩
        unfold Function.Injective at hnot; push Not at hnot
        rcases hnot with ⟨i, j, hij, hne⟩
        rw [Matrix.det_vandermonde_eq_zero_iff.mpr ⟨i, j, congrArg w hij, hne⟩, mul_zero, zero_mul]]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun a ↦ Finset.univ.image a)
        (t := (Finset.univ : Finset (Fin n)).powersetCard (d' + 1))]
      · exact Finset.sum_congr rfl fun H hH ↦ sum_fiber_eq_flag_terms hw β P hH
      · intro a ha; rw [Finset.mem_filter] at ha
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ ha.2, Finset.card_univ, Fintype.card_fin]⟩
    change flagLocalizationSum w β (d' + 1) P =
      (-1 : K) ^ (d' + 1 + 1) * ((-1 : K) ^ (f * (d' + 1)) * _)
    rw [hgroup, flagLocalizationSum_def, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [flag_denom_eq_signed hdf w hH hγ]
    have hsign_eq : (-1 : K) ^ (d' + 1 + 1) * (-1 : K) ^ (f * (d' + 1)) =
        ((-1 : K) ^ (d' + 1 - 1 + (d' + 1) * f))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, ← pow_add, Nat.add_sub_cancel,
        show d' + 1 + 1 + f * (d' + 1) + (d' + (d' + 1) * f) =
          2 * (d' + 1 + f * (d' + 1)) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hsign_eq, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- **Divisorial Partial-Flag Localization Corollary**: over any field $K$, for $1 \le d$,
$d + f = n$, pairwise distinct $w : \mathrm{Fin}\,n \to K$, any $\beta : \mathrm{Fin}\,f \to K$,
and any polynomial $P \in K[X]$ with $\deg P \le d$,
$\mathrm{flagLocalizationSum}(w, \beta, d, P) =
(-1)^{d + 1} \bigl(P.\mathrm{coeff}\,d \cdot (\sum_a w_a - \sum_j \beta_j) +
P.\mathrm{coeff}\,(d - 1)\bigr)$. -/
theorem flagLocalizationSum_of_natDegree_le {n f d : ℕ}
    (hd : 1 ≤ d) (hdf : d + f = n) {w : Fin n → K} (hw : Function.Injective w)
    (β : Fin f → K) {P : K[X]} (hP : P.natDegree ≤ d) :
    flagLocalizationSum w β d P =
      (-1 : K) ^ (d + 1) *
        (P.coeff d * ((∑ a : Fin n, w a) - ∑ j : Fin f, β j) + P.coeff (d - 1)) := by
  rw [flagLocalizationSum_eq_iteratedLaurentConstTerm hdf hw,
    iteratedLaurentConstTerm_of_natDegree_le hd hP (constantCoeff_dualVirtualChernSeries w β),
    coeff_one_dualVirtualChernSeries]

end FlagLocalization

/-! ### Grassmannian $\mathrm{Gr}(2, V)$ localization pushforward -/

section GrassmannTwoLocalization

variable {K : Type*} [Field K]

/-- The algebraic Atiyah–Bott torus localization pushforward on the Grassmannian
$\mathrm{Gr}(2, V)$ of $2$-planes in an $n$-dimensional torus representation with weights
$w : \mathrm{Fin}\,n \to K$. -/
noncomputable def grassmannTwoLocalizationSum {n : ℕ} (w : Fin n → K) (F : K → K → K) : K :=
  ∑ H ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
    (if h : H.Nonempty then F (w (H.min' h)) (w (H.max' h)) else 0) /
      ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w ε - w δ)

/-- Definitional unfolding of `AlgebraicGeometry.grassmannTwoLocalizationSum`. -/
lemma grassmannTwoLocalizationSum_def {n : ℕ} (w : Fin n → K) (F : K → K → K) :
    grassmannTwoLocalizationSum w F =
      ∑ H ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        (if h : H.Nonempty then F (w (H.min' h)) (w (H.max' h)) else 0) /
          ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w ε - w δ) := rfl

@[simp, grind =]
lemma grassmannTwoLocalizationSum_zero (w : Fin 0 → K) (F : K → K → K) :
    grassmannTwoLocalizationSum w F = 0 := by
  rw [grassmannTwoLocalizationSum_def, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]

@[simp, grind =]
lemma grassmannTwoLocalizationSum_one (w : Fin 1 → K) (F : K → K → K) :
    grassmannTwoLocalizationSum w F = 0 := by
  rw [grassmannTwoLocalizationSum_def, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]

lemma grassmannTwoLocalizationSum_of_lt {n : ℕ} (hn : n < 2) (w : Fin n → K) (F : K → K → K) :
    grassmannTwoLocalizationSum w F = 0 := by
  rw [grassmannTwoLocalizationSum_def, Finset.powersetCard_eq_empty.mpr (by simpa using hn),
    Finset.sum_empty]

/-- Additivity of `AlgebraicGeometry.grassmannTwoLocalizationSum` in $F$. -/
theorem grassmannTwoLocalizationSum_add {n : ℕ} (w : Fin n → K) (F G : K → K → K) :
    grassmannTwoLocalizationSum w (fun x y ↦ F x y + G x y) =
      grassmannTwoLocalizationSum w F + grassmannTwoLocalizationSum w G := by
  rw [grassmannTwoLocalizationSum_def, grassmannTwoLocalizationSum_def,
    grassmannTwoLocalizationSum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [add_div]

/-- Scalar homogeneity of `AlgebraicGeometry.grassmannTwoLocalizationSum` in $F$. -/
theorem grassmannTwoLocalizationSum_smul {n : ℕ} (w : Fin n → K) (c : K) (F : K → K → K) :
    grassmannTwoLocalizationSum w (fun x y ↦ c * F x y) =
      c * grassmannTwoLocalizationSum w F := by
  rw [grassmannTwoLocalizationSum_def, grassmannTwoLocalizationSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_div_assoc]

private lemma card_two_eq_pair_min'_max' {n : ℕ} {H : Finset (Fin n)} (hH : #H = 2) :
    ∃ hne : H.Nonempty, H.min' hne < H.max' hne ∧ H = {H.min' hne, H.max' hne} := by
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : H.min' hne < H.max' hne := by
    refine lt_of_le_of_ne (Finset.min'_le H _ (Finset.max'_mem H hne)) fun hEq ↦ ?_
    have hsub : H ⊆ {H.min' hne} := fun x hx ↦ Finset.mem_singleton.mpr
      (le_antisymm ((Finset.le_max' H x hx).trans_eq hEq.symm) (Finset.min'_le H x hx))
    have := Finset.card_le_card hsub; simp [hH] at this
  refine ⟨hne, hlt, (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [Finset.card_pair (ne_of_lt hlt), hH])).symm⟩
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact Finset.min'_mem H hne
  · rw [Finset.mem_singleton.mp hx']; exact Finset.max'_mem H hne

/-- Ordered-pair expansion of `AlgebraicGeometry.grassmannTwoLocalizationSum` as a double sum over
$a < b$ in $\mathrm{Fin}\,n$. -/
theorem grassmannTwoLocalizationSum_eq_sum_Ioi {n : ℕ} (w : Fin n → K) (F : K → K → K) :
    grassmannTwoLocalizationSum w F =
      ∑ a : Fin n, ∑ b ∈ Finset.Ioi a,
        F (w a) (w b) /
          ((∏ ε ∈ (Finset.univ.erase a).erase b, (w ε - w a)) *
            ∏ ε ∈ (Finset.univ.erase a).erase b, (w ε - w b)) := by
  rw [grassmannTwoLocalizationSum_def,
    ← Finset.sum_sigma Finset.univ (fun a : Fin n ↦ Finset.Ioi a)
      (fun p ↦ F (w p.1) (w p.2) /
        ((∏ ε ∈ (Finset.univ.erase p.1).erase p.2, (w ε - w p.1)) *
          ∏ ε ∈ (Finset.univ.erase p.1).erase p.2, (w ε - w p.2)))]
  symm
  refine Finset.sum_nbij (fun p : Σ _ : Fin n, Fin n ↦ ({p.1, p.2} : Finset (Fin n)))
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_Ioi] at hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp.2)⟩)
    (fun p hp q hq hEq ↦ by
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioi] at hp hq
      cases p with | mk a b => cases q with | mk c d =>
        dsimp only at hp hq hEq
        have h1 : a ∈ ({c, d} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self _ _
        have h2 : b ∈ ({c, d} : Finset (Fin n)) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h3 : c ∈ ({a, b} : Finset (Fin n)) := hEq.symm ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
        have : a.1 < b.1 := hp.2; have : c.1 < d.1 := hq.2
        have ha : a = c := by
          rcases h1 with rfl | rfl <;> [rfl; (rcases h3 with rfl | rfl <;> [rfl; omega])]
        have hb : b = d := by subst ha; rcases h2 with rfl | rfl <;> [omega; rfl]
        subst ha; subst hb; rfl)
    (fun H hH ↦ by
      rcases card_two_eq_pair_min'_max' (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hH)).2 with
        ⟨hne, hlt, hEq⟩
      exact ⟨⟨H.min' hne, H.max' hne⟩,
        Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hlt⟩),
        hEq.symm⟩)
    (fun p hp ↦ by
      rw [Finset.mem_sigma, Finset.mem_Ioi] at hp
      have hne : ({p.1, p.2} : Finset (Fin n)).Nonempty := ⟨p.1, Finset.mem_insert_self _ _⟩
      have hmin : ({p.1, p.2} : Finset (Fin n)).min' hne = p.1 :=
        le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
          (Finset.le_min' _ _ _ fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact le_rfl
            · rw [Finset.mem_singleton.mp hx']; exact le_of_lt hp.2)
      have hmax : ({p.1, p.2} : Finset (Fin n)).max' hne = p.2 :=
        le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact le_of_lt hp.2
            · rw [Finset.mem_singleton.mp hx'])
          (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hsdiff : (Finset.univ : Finset (Fin n)) \ {p.1, p.2} =
          (Finset.univ.erase p.1).erase p.2 := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, Finset.mem_erase, not_or]; tauto
      simp only [hne, ↓reduceDIte, hmin, hmax, Finset.prod_pair (ne_of_lt hp.2), hsdiff])

/-- Bridge between the $d = 2$ partial-flag localization sum and the Grassmannian
$\mathrm{Gr}(2, V)$ localization pushforward. -/
theorem flagLocalizationSum_two_linear {n f : ℕ} {w : Fin n → K} (hw : Function.Injective w)
    (β : Fin f → K) (c₀ c₁ : K) :
    flagLocalizationSum w β 2
        (-(Polynomial.C c₀ * Polynomial.X + Polynomial.C c₁ * Polynomial.X ^ 2)) =
      grassmannTwoLocalizationSum w
        (fun γ₁ γ₂ ↦ (c₀ + c₁ * (γ₁ + γ₂)) *
          (∏ j : Fin f, (β j - γ₁)) * (∏ j : Fin f, (β j - γ₂))) := by
  rw [flagLocalizationSum_def, grassmannTwoLocalizationSum_def]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rcases card_two_eq_pair_min'_max' (Finset.mem_powersetCard.mp hH).2 with ⟨hH_ne, hab_lt, hH_eq⟩
  let a : Fin n := H.min' hH_ne; let b : Fin n := H.max' hH_ne
  have hab : a ≠ b := ne_of_lt hab_lt
  have hsplit : ∀ γ ∈ H,
      (∏ δ ∈ (Finset.univ : Finset (Fin n)).erase γ, (w δ - w γ)) *
        ∏ δ ∈ H.erase γ, ∏ ε ∈ Finset.univ \ H, (w ε - w δ) =
      (∏ δ ∈ H.erase γ, (w δ - w γ)) * ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w ε - w δ) := fun γ hγ ↦ by
    rcases univ_erase_eq_union_sdiff hγ with ⟨hu, hd⟩
    rw [hu, Finset.prod_union hd, mul_assoc,
      Finset.mul_prod_erase H (fun δ ↦ ∏ ε ∈ Finset.univ \ H, (w ε - w δ)) hγ]
  rw [Finset.sum_congr rfl fun γ hγ ↦ by rw [hsplit γ hγ]]
  simp only [hH_ne, ↓reduceDIte]
  have herase_a : H.erase a = {b} := by
    rw [hH_eq, Finset.erase_insert (Finset.notMem_singleton.mpr hab)]
  have herase_b : H.erase b = {a} := by
    rw [hH_eq, Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)]
  have hprod_Q : ∏ δ ∈ H, ∏ j : Fin f, (β j - w δ) =
      (∏ j : Fin f, (β j - w a)) * (∏ j : Fin f, (β j - w b)) := by rw [hH_eq, Finset.prod_pair hab]
  have hwa_wb : w b - w a ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab (hw h).symm)
  have hwb_wa : w a - w b ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab (hw h))
  conv_lhs => rw [hH_eq, Finset.sum_pair hab]
  rw [← hH_eq, herase_a, herase_b, Finset.prod_singleton, Finset.prod_singleton, hprod_Q]
  simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  have hlin : (-(c₀ * w a + c₁ * w a ^ 2)) / (w b - w a) +
      (-(c₀ * w b + c₁ * w b ^ 2)) / (w a - w b) = c₀ + c₁ * (w a + w b) := by
    field_simp [hwa_wb, hwb_wa]; ring
  calc
    (-(c₀ * w a + c₁ * w a ^ 2) * ((∏ j, (β j - w a)) * ∏ j, (β j - w b))) /
          ((w b - w a) * ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w ε - w δ)) +
        (-(c₀ * w b + c₁ * w b ^ 2) * ((∏ j, (β j - w a)) * ∏ j, (β j - w b))) /
          ((w a - w b) * ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w ε - w δ))
      = ((-(c₀ * w a + c₁ * w a ^ 2)) / (w b - w a) +
          (-(c₀ * w b + c₁ * w b ^ 2)) / (w a - w b)) *
          ((∏ j, (β j - w a)) * ∏ j, (β j - w b)) /
          ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w ε - w δ) := by
            simp only [div_mul_eq_div_div]; ring
    _ = ((c₀ + c₁ * (w a + w b)) * (∏ j, (β j - w a)) * ∏ j, (β j - w b)) /
          ∏ δ ∈ H, ∏ ε ∈ Finset.univ \ H, (w ε - w δ) := by rw [hlin, mul_assoc]

/-- **Grassmannian $\mathrm{Gr}(2, V)$ Linear Pushforward Identity**: over any field $K$, when
$2 + f = n$ and $w : \mathrm{Fin}\,n \to K$ is injective, pushing forward
$(c_0 + c_1(\gamma_1 + \gamma_2)) \prod_j (\beta_j - \gamma_1)(\beta_j - \gamma_2)$ gives
$c_0 + c_1\bigl(\sum_{a=0}^{n-1} w_a - \sum_{j=0}^{f-1} \beta_j\bigr)$. -/
theorem grassmannTwoLocalizationSum_linear_mul_prod {n f : ℕ}
    (hf : 2 + f = n) {w : Fin n → K} (hw : Function.Injective w)
    (β : Fin f → K) (c₀ c₁ : K) :
    grassmannTwoLocalizationSum w
        (fun γ₁ γ₂ ↦ (c₀ + c₁ * (γ₁ + γ₂)) *
          (∏ j : Fin f, (β j - γ₁)) * (∏ j : Fin f, (β j - γ₂))) =
      c₀ + c₁ * ((∑ a : Fin n, w a) - ∑ j : Fin f, β j) := by
  let P : K[X] := -(Polynomial.C c₀ * Polynomial.X + Polynomial.C c₁ * Polynomial.X ^ 2)
  have hdeg : P.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_mul_le).trans (by simp))
      ((Polynomial.natDegree_mul_le).trans (by simp)))
  have h1 : P.coeff 1 = -c₀ := by simp [P, Polynomial.coeff_X_pow]
  have h2 : P.coeff 2 = -c₁ := by simp [P, Polynomial.coeff_X_pow]
  rw [← flagLocalizationSum_two_linear hw β c₀ c₁,
    flagLocalizationSum_of_natDegree_le (by omega) hf hw β hdeg, h1, h2]
  norm_num

/-- Fundamental degree-$1$ pushforward on $\mathrm{Gr}(2, V)$: when $2 + f = n$ and $w$ is
injective, $\int_{\mathrm{Gr}(2, V)} e(\mathrm{Hom}(S, F)) = 1$. -/
theorem grassmannTwoLocalizationSum_const_mul_prod {n f : ℕ}
    (hf : 2 + f = n) {w : Fin n → K} (hw : Function.Injective w) (β : Fin f → K) :
    grassmannTwoLocalizationSum w
        (fun γ₁ γ₂ ↦ (∏ j : Fin f, (β j - γ₁)) * (∏ j : Fin f, (β j - γ₂))) = 1 := by
  simpa using grassmannTwoLocalizationSum_linear_mul_prod hf hw β 1 0

/-- First-Chern pushforward on $\mathrm{Gr}(2, V)$: when $2 + f = n$ and $w$ is injective,
$\int_{\mathrm{Gr}(2, V)} (\gamma_1 + \gamma_2)\, e(\mathrm{Hom}(S, F)) =
\sum_{a=0}^{n-1} w_a - \sum_{j=0}^{f-1} \beta_j$. -/
theorem grassmannTwoLocalizationSum_sum_mul_prod {n f : ℕ}
    (hf : 2 + f = n) {w : Fin n → K} (hw : Function.Injective w) (β : Fin f → K) :
    grassmannTwoLocalizationSum w
        (fun γ₁ γ₂ ↦ (γ₁ + γ₂) *
          (∏ j : Fin f, (β j - γ₁)) * (∏ j : Fin f, (β j - γ₂))) =
      (∑ a : Fin n, w a) - ∑ j : Fin f, β j := by
  simpa using grassmannTwoLocalizationSum_linear_mul_prod hf hw β 0 1

/-- Exact-sequence substitution on $\mathrm{Gr}(2, V)$: under
$\gamma_1 + \gamma_2 + \sum_{j=0}^{f-1} \beta_j = \sum_{a=0}^{n-1} w_a$ with $2 + f = n$ and
injective $w$, the Grassmannian pushforward recovers $c_0 + c_1(\gamma_1 + \gamma_2)$. -/
theorem grassmannTwoLocalizationSum_linear_eq_of_exact_sum {n f : ℕ}
    (hf : 2 + f = n) {w : Fin n → K} (hw : Function.Injective w)
    (β : Fin f → K) {γ₁ γ₂ : K}
    (hexact : γ₁ + γ₂ + ∑ j : Fin f, β j = ∑ a : Fin n, w a) (c₀ c₁ : K) :
    grassmannTwoLocalizationSum w
        (fun x y ↦ (c₀ + c₁ * (x + y)) *
          (∏ j : Fin f, (β j - x)) * (∏ j : Fin f, (β j - y))) =
      c₀ + c₁ * (γ₁ + γ₂) := by
  rw [grassmannTwoLocalizationSum_linear_mul_prod hf hw β c₀ c₁, ← hexact, add_sub_cancel_right]

end GrassmannTwoLocalization

/-! ### Concrete non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Nontrivial witness for `AlgebraicGeometry.flagLocalizationSum_of_natDegree_le` over
$\mathbb{Q}$ at $n = 3, f = 1, d = 2$ with $w_i = i$, $\beta = (0)$, and $P = X^2$. -/
theorem flagLocalizationSum_witness_three_one_two :
    flagLocalizationSum (fun i : Fin 3 ↦ (i : ℚ)) (fun _ : Fin 1 ↦ (0 : ℚ)) 2
        (Polynomial.X ^ 2) = -3 := by
  have hw : Function.Injective (fun i : Fin 3 ↦ (i : ℚ)) := fun _ _ h ↦
    Fin.ext (Nat.cast_injective h)
  rw [flagLocalizationSum_of_natDegree_le (d := 2) (by decide) rfl hw _ (by simp)]
  simp [Fin.sum_univ_three, Polynomial.coeff_X_pow]; norm_num

/-- Nontrivial witness for `AlgebraicGeometry.grassmannTwoLocalizationSum_linear_mul_prod` over
$\mathbb{Q}$ at $n = 3, f = 1$ with $w_i = i$, $\beta = (5)$, $c_0 = 7$, $c_1 = 3$. -/
theorem grassmannTwoLocalizationSum_witness_three_one :
    grassmannTwoLocalizationSum (fun i : Fin 3 ↦ (i : ℚ))
        (fun γ₁ γ₂ ↦ (7 + 3 * (γ₁ + γ₂)) *
          (∏ _j : Fin 1, ((5 : ℚ) - γ₁)) * (∏ _j : Fin 1, ((5 : ℚ) - γ₂))) = 1 := by
  have hw : Function.Injective (fun i : Fin 3 ↦ (i : ℚ)) := fun _ _ h ↦
    Fin.ext (Nat.cast_injective h)
  rw [grassmannTwoLocalizationSum_linear_mul_prod (f := 1) rfl hw (fun _ : Fin 1 ↦ (5 : ℚ)) 7 3]
  simp [Fin.sum_univ_three]; norm_num

/-- Sharpness witness showing that the codimension balance $d + f = n$ is necessary in
`AlgebraicGeometry.flagLocalizationSum_eq_iteratedLaurentConstTerm`: at $n = 2, f = 0, d = 1$
over $\mathbb{Q}$ with $w_i = i$ and $P = 1$, the localization sum is $0$ while the iterated
Laurent constant term is $1$. -/
theorem flagLocalizationSum_ne_iteratedLaurentConstTerm_of_balance_ne :
    flagLocalizationSum (fun i : Fin 2 ↦ (i : ℚ)) (Fin.elim0 : Fin 0 → ℚ) 1 (1 : ℚ[X]) ≠
      (-1 : ℚ) ^ (1 + 1) *
        iteratedLaurentConstTerm 1 (1 : ℚ[X])
          (dualVirtualChernSeries (fun i : Fin 2 ↦ (i : ℚ)) (Fin.elim0 : Fin 0 → ℚ)) := by
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hlhs : flagLocalizationSum (fun i : Fin 2 ↦ (i : ℚ)) (Fin.elim0 : Fin 0 → ℚ) 1 1 = 0 := by
    rw [flagLocalizationSum_def, hpow, Finset.sum_pair (by decide)]; simp [he0, he1]
  have hrhs : (-1 : ℚ) ^ (1 + 1) * iteratedLaurentConstTerm 1 (1 : ℚ[X])
      (dualVirtualChernSeries (fun i : Fin 2 ↦ (i : ℚ)) (Fin.elim0 : Fin 0 → ℚ)) = 1 := by
    rw [iteratedLaurentConstTerm_of_natDegree_le (by decide) (by simp)
      (constantCoeff_dualVirtualChernSeries _ _), Polynomial.coeff_one]; simp
  rw [hlhs, hrhs]; norm_num

end Witnesses

end AlgebraicGeometry
