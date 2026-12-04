module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newform Critical Zeta Values, Manin Parity, and Smoothing Elimination

Algebraic theory of critical twisted modular `L`-values `L_Σ^alg(f, χ, j)` for weight-`k`
normalized Hecke eigenforms (`1 ≤ j ≤ k - 1`), imprimitive Euler-factor depletion over finite prime
sets `Σ`, Manin plus/minus Betti period parity projections governed by `(-1)^(j - 1) * χ(-1)`,
Kato's `(c, d)`-smoothing cocycles and boundary cusp-residue shift, integral Bézout and odd-prime
unit elimination, and rational realizations via generalized second Bernoulli numbers `B_{2, ψ}`.

## Main declarations

- `IsCriticalInt`, `IsInteriorCriticalInt`, `NewformHeckeEigen`, `localTwistedEulerFactor`,
  `eulerDepletionFactor`, `depletedAlgLVal`, `localTwistedEulerFactor_satake`,
  `depletedAlgLVal_union_mul_inter`, `depletedAlgLVal_ne_zero_iff`.
- `criticalParitySign`, `criticalParityBool`, `BettiPeriodModule`, `bettiParityProj`,
  `bettiParityLinearMap`, `bettiPlusSubmodule`, `bettiMinusSubmodule`, `isCompl_bettiSubmodules`,
  `rankinEisenstein_factors_through_parity`, `planarBettiModule`.
- `katoLeftFactor`, `katoRightFactor`, `katoSmoothingFactor`, `smoothedAlgZetaVal`,
  `katoBoundaryLeftFactor`, `katoBoundarySmoothingFactor`, `katoCuspCorrectedFactor`,
  `smoothedAlgZetaVal_left_cocycle`, `katoSmoothingFactor_five_five_ne_zero`,
  `katoBoundarySmoothingFactor_ne_zero`, `exists_coprime_six_mul_boundarySmoothing_zmod_unit`.
- `bernoulliEisensteinLVal`, `eisensteinBernoulliEigen`, `untwistedEisensteinEigen`,
  `generalizedBernoulli_two_trivial_prime`, `untwistedEisensteinEigen_depleted_bad_prime_ne_zero`.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.KatoZeta

universe u v

/-! ### 1. Critical Strip Arithmetic and Hecke Eigenform Euler Depletion -/

section CriticalStrip
/-- `IsCriticalInt k j` holds when `1 ≤ j ≤ k - 1` for a modular form of weight `k`. -/
def IsCriticalInt (k j : ℕ) : Prop := 1 ≤ j ∧ j ≤ k - 1

@[simp] theorem isCriticalInt_iff {k j : ℕ} : IsCriticalInt k j ↔ 1 ≤ j ∧ j ≤ k - 1 := Iff.rfl

/-- Every critical integer `j` is strictly positive (`0 < j`). -/
theorem IsCriticalInt.pos {k j : ℕ} (h : IsCriticalInt k j) : 0 < j :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one h.1

/-- Every critical integer `j` for weight `k` satisfies `j < k`. -/
theorem IsCriticalInt.lt_weight {k j : ℕ} (h : IsCriticalInt k j) : j < k := by
  rcases h with ⟨_, _⟩
  omega

/-- For any modular weight `k ≥ 2`, the left boundary `j = 1` is critical. -/
theorem isCriticalInt_one {k : ℕ} (hk : 2 ≤ k) : IsCriticalInt k 1 := ⟨le_rfl, by omega⟩

/-- For any modular weight `k ≥ 2`, the right boundary `j = k - 1` is critical. -/
theorem isCriticalInt_sub_one {k : ℕ} (hk : 2 ≤ k) : IsCriticalInt k (k - 1) := ⟨by omega, le_rfl⟩

/-- At weight `k = 2`, an integer `j` is critical if and only if `j = 1`. -/
theorem isCriticalInt_two_iff {j : ℕ} : IsCriticalInt 2 j ↔ j = 1 := by
  rw [isCriticalInt_iff]
  omega

/-- Functional-equation duality `j ↦ k - j` preserves critical integers for weight `k`. -/
theorem IsCriticalInt.dual {k j : ℕ} (h : IsCriticalInt k j) : IsCriticalInt k (k - j) := by
  rcases h with ⟨_, _⟩
  exact ⟨by omega, by omega⟩

/-- `IsInteriorCriticalInt k j` holds when `2 ≤ j` and `j + 2 ≤ k`. -/
def IsInteriorCriticalInt (k j : ℕ) : Prop := 2 ≤ j ∧ j + 2 ≤ k

@[simp] theorem isInteriorCriticalInt_iff {k j : ℕ} :
    IsInteriorCriticalInt k j ↔ 2 ≤ j ∧ j + 2 ≤ k := Iff.rfl

/-- `j` is interior critical for weight `k` iff it is critical with `j ≠ 1` and `j ≠ k - 1`. -/
theorem isInteriorCriticalInt_iff_ne_boundaries {k j : ℕ} :
    IsInteriorCriticalInt k j ↔ IsCriticalInt k j ∧ j ≠ 1 ∧ j ≠ k - 1 := by
  rw [isInteriorCriticalInt_iff, isCriticalInt_iff]
  omega

/-- Weight `k` admits at least one interior critical integer if and only if `4 ≤ k`. -/
theorem exists_interiorCriticalInt_iff_four_le {k : ℕ} :
    (∃ j : ℕ, IsInteriorCriticalInt k j) ↔ 4 ≤ k :=
  ⟨fun ⟨_, hj1, hj2⟩ ↦ by omega, fun hk ↦ ⟨2, le_rfl, hk⟩⟩
end CriticalStrip

/-- Algebraic Hecke eigenform critical-value profile over a field `E`, packaging weight `k ≥ 2`,
level `N ≥ 1`, normalized Hecke eigenvalues `heckeA`, nebentypus character `nebentypus` vanishing
on primes dividing `N`, and period-normalized primitive critical `L`-value `primAlgLVal`. -/
structure NewformHeckeEigen (E : Type u) [Field E] where
  /-- Modular weight `k` of the eigenform. -/
  k : ℕ
  /-- Standard modular weight bound `2 ≤ k`. -/
  two_le_k : 2 ≤ k
  /-- Level / conductor `N` of the eigenform. -/
  N : ℕ
  /-- Positivity of the level `1 ≤ N`. -/
  one_le_N : 1 ≤ N
  /-- Normalized Hecke eigenvalues `n ↦ a_n(f)` in `E`. -/
  heckeA : ℕ → E
  /-- Normalization `a_1(f) = 1`. -/
  heckeA_one : heckeA 1 = 1
  /-- Nebentypus character `n ↦ ε_f(n)` in `E`. -/
  nebentypus : ℕ → E
  /-- Normalization `ε_f(1) = 1`. -/
  nebentypus_one : nebentypus 1 = 1
  /-- Vanishing of the nebentypus at every prime dividing the level `N`. -/
  nebentypus_eq_zero_of_dvd_level : ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ N → nebentypus ℓ = 0
  /-- Primitive period-normalized algebraic critical `L`-value `(χ, j) ↦ L^alg(f, χ, j)`. -/
  primAlgLVal : (ℕ → E) → ℕ → E

section EigenformDepletion
variable {E : Type u} [Field E]
/-- Local twisted Hecke Euler polynomial `1 - a_ℓ χ(ℓ) ℓ^(-j) + ε_f(ℓ) χ(ℓ)^2 ℓ^(k - 1 - 2j)`. -/
def localTwistedEulerFactor (P : NewformHeckeEigen E) (χ : ℕ → E) (ℓ j : ℕ) : E :=
  1 - P.heckeA ℓ * χ ℓ * (ℓ : E) ^ (-(j : ℤ)) +
    P.nebentypus ℓ * (χ ℓ) ^ 2 * (ℓ : E) ^ ((P.k : ℤ) - 1 - 2 * (j : ℤ))

/-- Finite product `∏_{ℓ ∈ S} E_ℓ(f, χ, j)` of local twisted Euler factors over `S`. -/
def eulerDepletionFactor (P : NewformHeckeEigen E) (χ : ℕ → E) (S : Finset ℕ) (j : ℕ) : E :=
  ∏ ℓ ∈ S, localTwistedEulerFactor P χ ℓ j

/-- Imprimitive `S`-depleted period-normalized algebraic critical `L`-value. -/
def depletedAlgLVal (P : NewformHeckeEigen E) (χ : ℕ → E) (S : Finset ℕ) (j : ℕ) : E :=
  eulerDepletionFactor P χ S j * P.primAlgLVal χ j

/-- Evaluation of `localTwistedEulerFactor` at `ℓ = 1` gives `1 - χ(1) + χ(1)^2`. -/
theorem localTwistedEulerFactor_one_left (P : NewformHeckeEigen E) (χ : ℕ → E) (j : ℕ) :
    localTwistedEulerFactor P χ 1 j = 1 - χ 1 + (χ 1) ^ 2 := by
  simp only [localTwistedEulerFactor, P.heckeA_one, P.nebentypus_one, Nat.cast_one, one_zpow,
    one_mul, mul_one]

/-- Whenever `χ ℓ = 0`, the local twisted Euler factor at `ℓ` is identically `1`. -/
theorem localTwistedEulerFactor_of_chi_eq_zero (P : NewformHeckeEigen E) {χ : ℕ → E} {ℓ : ℕ}
    (hχ : χ ℓ = 0) (j : ℕ) : localTwistedEulerFactor P χ ℓ j = 1 := by
  rw [localTwistedEulerFactor, hχ]
  ring

/-- At any prime `ℓ ∣ P.N`, the nebentypus vanishes and `E_ℓ(f, χ, j) = 1 - a_ℓ χ(ℓ) ℓ^(-j)`. -/
theorem localTwistedEulerFactor_of_dvd_level (P : NewformHeckeEigen E) (χ : ℕ → E) {ℓ : ℕ}
    (hℓ : Nat.Prime ℓ) (hdvd : ℓ ∣ P.N) (j : ℕ) :
    localTwistedEulerFactor P χ ℓ j = 1 - P.heckeA ℓ * χ ℓ * (ℓ : E) ^ (-(j : ℤ)) := by
  rw [localTwistedEulerFactor, P.nebentypus_eq_zero_of_dvd_level ℓ hℓ hdvd]
  ring

/-- Satake parameter factorization when `α + β = a_ℓ` and `α * β = ε_f(ℓ) * ℓ^(k - 1)`. -/
theorem localTwistedEulerFactor_satake (P : NewformHeckeEigen E) (χ : ℕ → E) {ℓ : ℕ}
    (hℓ : (ℓ : E) ≠ 0) (j : ℕ) {α β : E} (hsum : α + β = P.heckeA ℓ)
    (hprod : α * β = P.nebentypus ℓ * (ℓ : E) ^ (P.k - 1)) :
    localTwistedEulerFactor P χ ℓ j =
      (1 - α * χ ℓ * (ℓ : E) ^ (-(j : ℤ))) * (1 - β * χ ℓ * (ℓ : E) ^ (-(j : ℤ))) := by
  have hk_cast : ((P.k - 1 : ℕ) : ℤ) = (P.k : ℤ) - 1 := by
    have hk := P.two_le_k
    omega
  have hzpow_mul : (ℓ : E) ^ (-(j : ℤ)) * (ℓ : E) ^ (-(j : ℤ)) = (ℓ : E) ^ (-2 * (j : ℤ)) := by
    rw [← zpow_add₀ hℓ]
    congr 1
    ring
  have hzpow_comb :
      (ℓ : E) ^ (P.k - 1) * (ℓ : E) ^ (-2 * (j : ℤ)) = (ℓ : E) ^ ((P.k : ℤ) - 1 - 2 * (j : ℤ)) := by
    rw [← zpow_natCast (ℓ : E) (P.k - 1), hk_cast, ← zpow_add₀ hℓ]
    congr 1
  have hquad : P.nebentypus ℓ * (χ ℓ) ^ 2 * (ℓ : E) ^ ((P.k : ℤ) - 1 - 2 * (j : ℤ)) =
      (α * β) * (χ ℓ) ^ 2 * ((ℓ : E) ^ (-(j : ℤ)) * (ℓ : E) ^ (-(j : ℤ))) := by
    rw [← hzpow_comb, ← hzpow_mul, hprod]
    ring
  rw [localTwistedEulerFactor, ← hsum, hquad]
  ring

@[simp] theorem eulerDepletionFactor_empty (P : NewformHeckeEigen E) (χ : ℕ → E) (j : ℕ) :
    eulerDepletionFactor P χ ∅ j = 1 := Finset.prod_empty

@[simp] theorem eulerDepletionFactor_singleton (P : NewformHeckeEigen E) (χ : ℕ → E) (ℓ j : ℕ) :
    eulerDepletionFactor P χ {ℓ} j = localTwistedEulerFactor P χ ℓ j := Finset.prod_singleton _ _

/-- Inclusion-exclusion multiplicativity of `eulerDepletionFactor` for arbitrary `S₁, S₂`. -/
theorem eulerDepletionFactor_union_mul_inter (P : NewformHeckeEigen E) (χ : ℕ → E)
    (S₁ S₂ : Finset ℕ) (j : ℕ) :
    eulerDepletionFactor P χ (S₁ ∪ S₂) j * eulerDepletionFactor P χ (S₁ ∩ S₂) j =
      eulerDepletionFactor P χ S₁ j * eulerDepletionFactor P χ S₂ j := Finset.prod_union_inter

@[simp] theorem depletedAlgLVal_empty (P : NewformHeckeEigen E) (χ : ℕ → E) (j : ℕ) :
    depletedAlgLVal P χ ∅ j = P.primAlgLVal χ j := by
  rw [depletedAlgLVal, eulerDepletionFactor_empty, one_mul]

@[simp] theorem depletedAlgLVal_singleton (P : NewformHeckeEigen E) (χ : ℕ → E) (ℓ j : ℕ) :
    depletedAlgLVal P χ {ℓ} j = localTwistedEulerFactor P χ ℓ j * P.primAlgLVal χ j := by
  rw [depletedAlgLVal, eulerDepletionFactor_singleton]

/-- Single-prime insertion formula for `depletedAlgLVal` when `ℓ ∉ S`. -/
theorem depletedAlgLVal_insert (P : NewformHeckeEigen E) (χ : ℕ → E) {S : Finset ℕ} {ℓ : ℕ}
    (hℓ : ℓ ∉ S) (j : ℕ) :
    depletedAlgLVal P χ (insert ℓ S) j =
      localTwistedEulerFactor P χ ℓ j * depletedAlgLVal P χ S j := by
  rw [depletedAlgLVal, eulerDepletionFactor, Finset.prod_insert hℓ, ← eulerDepletionFactor,
    depletedAlgLVal, mul_assoc]

/-- Inserting an element `ℓ` with `χ ℓ = 0` leaves `depletedAlgLVal` invariant. -/
theorem depletedAlgLVal_insert_of_chi_eq_zero (P : NewformHeckeEigen E) {χ : ℕ → E}
    (S : Finset ℕ) {ℓ : ℕ} (hχ : χ ℓ = 0) (j : ℕ) :
    depletedAlgLVal P χ (insert ℓ S) j = depletedAlgLVal P χ S j := by
  by_cases hmem : ℓ ∈ S
  · rw [Finset.insert_eq_of_mem hmem]
  · rw [depletedAlgLVal_insert P χ hmem j, localTwistedEulerFactor_of_chi_eq_zero P hχ j, one_mul]

/-- Filtering `S` to primes where `χ ℓ ≠ 0` preserves `depletedAlgLVal`. -/
theorem depletedAlgLVal_filter_chi_ne_zero [DecidableEq E] (P : NewformHeckeEigen E) (χ : ℕ → E)
    (S : Finset ℕ) (j : ℕ) :
    depletedAlgLVal P χ {ℓ ∈ S | χ ℓ ≠ 0} j = depletedAlgLVal P χ S j := by
  simp only [depletedAlgLVal, eulerDepletionFactor]
  congr 1
  refine Finset.prod_filter_of_ne fun ℓ _ hne ↦ ?_
  by_contra hχ
  exact hne (localTwistedEulerFactor_of_chi_eq_zero P hχ j)

/-- Disjoint-union formula `L_{S₁ ∪ S₂}^alg = E_{S₁} * L_{S₂}^alg` when `Disjoint S₁ S₂`. -/
theorem depletedAlgLVal_union_disjoint (P : NewformHeckeEigen E) (χ : ℕ → E)
    {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) (j : ℕ) :
    depletedAlgLVal P χ (S₁ ∪ S₂) j =
      eulerDepletionFactor P χ S₁ j * depletedAlgLVal P χ S₂ j := by
  rw [depletedAlgLVal, eulerDepletionFactor, Finset.prod_union hdisj, ← eulerDepletionFactor,
    ← eulerDepletionFactor, depletedAlgLVal, mul_assoc]

/-- Symmetric disjoint-union relation `L_{S₁ ∪ S₂}^alg * L^alg = L_{S₁}^alg * L_{S₂}^alg`. -/
theorem depletedAlgLVal_union_mul_primAlgLVal (P : NewformHeckeEigen E) (χ : ℕ → E)
    {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂) (j : ℕ) :
    depletedAlgLVal P χ (S₁ ∪ S₂) j * P.primAlgLVal χ j =
      depletedAlgLVal P χ S₁ j * depletedAlgLVal P χ S₂ j := by
  rw [depletedAlgLVal_union_disjoint P χ hdisj j, depletedAlgLVal, depletedAlgLVal]
  ring

/-- Inclusion-exclusion identity `L_{S₁ ∪ S₂}^alg * L_{S₁ ∩ S₂}^alg = L_{S₁}^alg * L_{S₂}^alg`. -/
theorem depletedAlgLVal_union_mul_inter (P : NewformHeckeEigen E) (χ : ℕ → E)
    (S₁ S₂ : Finset ℕ) (j : ℕ) :
    depletedAlgLVal P χ (S₁ ∪ S₂) j * depletedAlgLVal P χ (S₁ ∩ S₂) j =
      depletedAlgLVal P χ S₁ j * depletedAlgLVal P χ S₂ j := by
  have hprod := eulerDepletionFactor_union_mul_inter P χ S₁ S₂ j
  have hmul : depletedAlgLVal P χ (S₁ ∪ S₂) j * depletedAlgLVal P χ (S₁ ∩ S₂) j =
      (eulerDepletionFactor P χ (S₁ ∪ S₂) j * eulerDepletionFactor P χ (S₁ ∩ S₂) j) *
        (P.primAlgLVal χ j * P.primAlgLVal χ j) := by
    simp only [depletedAlgLVal]
    ring
  rw [hmul, hprod]
  simp only [depletedAlgLVal]
  ring

/-- Monotonicity transition formula: if `S₁ ⊆ S₂`, then `L_{S₂}^alg = E_{S₂ \ S₁} * L_{S₁}^alg`. -/
theorem depletedAlgLVal_subset_factor (P : NewformHeckeEigen E) (χ : ℕ → E)
    {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) (j : ℕ) :
    depletedAlgLVal P χ S₂ j = eulerDepletionFactor P χ (S₂ \ S₁) j * depletedAlgLVal P χ S₁ j := by
  rw [← depletedAlgLVal_union_disjoint P χ Finset.sdiff_disjoint j,
    Finset.sdiff_union_of_subset hsub]

/-- Unconditional downward non-vanishing: `L_S^alg(f, χ, j) ≠ 0 → L^alg(f, χ, j) ≠ 0`. -/
theorem primAlgLVal_ne_zero_of_depletedAlgLVal_ne_zero {P : NewformHeckeEigen E} {χ : ℕ → E}
    {S : Finset ℕ} {j : ℕ} (hne : depletedAlgLVal P χ S j ≠ 0) : P.primAlgLVal χ j ≠ 0 :=
  fun hzero ↦ hne (by rw [depletedAlgLVal, hzero, mul_zero])

/-- Monotone downward non-vanishing: if `S₁ ⊆ S₂` and `L_{S₂}^alg ≠ 0`, then `L_{S₁}^alg ≠ 0`. -/
theorem depletedAlgLVal_ne_zero_of_subset {P : NewformHeckeEigen E} {χ : ℕ → E}
    {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂) {j : ℕ} (hne : depletedAlgLVal P χ S₂ j ≠ 0) :
    depletedAlgLVal P χ S₁ j ≠ 0 :=
  fun hzero ↦ hne (by rw [depletedAlgLVal_subset_factor P χ hsub j, hzero, mul_zero])

/-- If `L^alg(f, χ, j) ≠ 0` and every `ℓ ∈ S` has `E_ℓ(f, χ, j) ≠ 0`, then `L_S^alg ≠ 0`. -/
theorem depletedAlgLVal_ne_zero {P : NewformHeckeEigen E} {χ : ℕ → E} {S : Finset ℕ} {j : ℕ}
    (hprim : P.primAlgLVal χ j ≠ 0) (heuler : ∀ ℓ ∈ S, localTwistedEulerFactor P χ ℓ j ≠ 0) :
    depletedAlgLVal P χ S j ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr heuler) hprim

/-- Exact non-vanishing equivalence for `S`-depleted algebraic critical `L`-values over `E`. -/
theorem depletedAlgLVal_ne_zero_iff (P : NewformHeckeEigen E) (χ : ℕ → E) (S : Finset ℕ) (j : ℕ) :
    depletedAlgLVal P χ S j ≠ 0 ↔
      P.primAlgLVal χ j ≠ 0 ∧ ∀ ℓ ∈ S, localTwistedEulerFactor P χ ℓ j ≠ 0 := by
  rw [depletedAlgLVal, eulerDepletionFactor, mul_ne_zero_iff, Finset.prod_ne_zero_iff, and_comm]
end EigenformDepletion

/-! ### 2. Manin Period Parity Selection and Rankin-Eisenstein Sign Law -/

section ManinParitySign
/-- Manin critical parity sign `σ(j, χ(-1)) = (-1)^(j - 1) * χ(-1) ∈ ℤ`. -/
def criticalParitySign (j : ℕ) (chiNegOne : ℤ) : ℤ := (-1 : ℤ) ^ (j - 1) * chiNegOne

/-- Boolean parity selector attached to `criticalParitySign` (`true` iff `σ = 1`). -/
def criticalParityBool (j : ℕ) (chiNegOne : ℤ) : Bool :=
  decide (criticalParitySign j chiNegOne = 1)

@[simp]
theorem criticalParitySign_one (chiNegOne : ℤ) : criticalParitySign 1 chiNegOne = chiNegOne := by
  simp [criticalParitySign]

/-- Stepping `j ↦ j + 1` (`1 ≤ j`) negates `criticalParitySign`. -/
theorem criticalParitySign_succ {j : ℕ} (hj : 1 ≤ j) (chiNegOne : ℤ) :
    criticalParitySign (j + 1) chiNegOne = -criticalParitySign j chiNegOne := by
  rw [criticalParitySign, criticalParitySign, show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
  ring

/-- Stepping `j ↦ j + 2` (`1 ≤ j`) preserves `criticalParitySign`. -/
theorem criticalParitySign_add_two {j : ℕ} (hj : 1 ≤ j) (chiNegOne : ℤ) :
    criticalParitySign (j + 2) chiNegOne = criticalParitySign j chiNegOne := by
  rw [show j + 2 = (j + 1) + 1 by omega, criticalParitySign_succ (by omega : 1 ≤ j + 1),
    criticalParitySign_succ hj, neg_neg]

/-- Whenever `chiNegOne ∈ {1, -1}`, `criticalParitySign j chiNegOne` lies in `{1, -1}`. -/
theorem criticalParitySign_eq_one_or_neg_one (j : ℕ) {chiNegOne : ℤ}
    (hchi : chiNegOne = 1 ∨ chiNegOne = -1) :
    criticalParitySign j chiNegOne = 1 ∨ criticalParitySign j chiNegOne = -1 := by
  rw [criticalParitySign]
  rcases neg_one_pow_eq_or ℤ (j - 1) with hp | hp
  · rcases hchi with rfl | rfl
    · exact Or.inl (by norm_num [hp])
    · exact Or.inr (by norm_num [hp])
  · rcases hchi with rfl | rfl
    · exact Or.inr (by norm_num [hp])
    · exact Or.inl (by norm_num [hp])

/-- Whenever `chiNegOne ∈ {1, -1}`, `(criticalParitySign j chiNegOne)^2 = 1`. -/
theorem criticalParitySign_sq_eq_one (j : ℕ) {chiNegOne : ℤ}
    (hchi : chiNegOne = 1 ∨ chiNegOne = -1) : criticalParitySign j chiNegOne ^ 2 = 1 := by
  rcases criticalParitySign_eq_one_or_neg_one j hchi with h | h
  · norm_num [h]
  · norm_num [h]

@[scoped simp] theorem criticalParityBool_eq_true_iff (j : ℕ) (chiNegOne : ℤ) :
    criticalParityBool j chiNegOne = true ↔ criticalParitySign j chiNegOne = 1 := by
  simp [criticalParityBool]

/-- For `chiNegOne ∈ {1, -1}`, `criticalParityBool j chiNegOne = false` iff `σ = -1`. -/
theorem criticalParityBool_eq_false_iff (j : ℕ) {chiNegOne : ℤ}
    (hchi : chiNegOne = 1 ∨ chiNegOne = -1) :
    criticalParityBool j chiNegOne = false ↔ criticalParitySign j chiNegOne = -1 := by
  rw [criticalParityBool, decide_eq_false_iff_not]
  rcases criticalParitySign_eq_one_or_neg_one j hchi with h | h
  · rw [h]
    decide
  · rw [h]
    decide

/-- Critical-duality sign relation: for `1 ≤ j ≤ k - 1`, `σ(k - j, ε) = (-1)^k * σ(j, ε)`. -/
theorem criticalParitySign_dual {k j : ℕ} (hj : IsCriticalInt k j) (chiNegOne : ℤ) :
    criticalParitySign (k - j) chiNegOne = (-1 : ℤ) ^ k * criticalParitySign j chiNegOne := by
  rcases hj with ⟨h1, h2⟩
  have hk_eq : k = (k - j - 1) + (j - 1) + 2 := by omega
  have hexp : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k - j - 1) * (-1 : ℤ) ^ (j - 1) := by
    conv_lhs => rw [hk_eq]
    rw [pow_add, pow_add]
    ring
  have hself : (-1 : ℤ) ^ (j - 1) * (-1 : ℤ) ^ (j - 1) = 1 := by
    rcases neg_one_pow_eq_or ℤ (j - 1) with hp | hp
    · norm_num [hp]
    · norm_num [hp]
  rw [criticalParitySign, criticalParitySign, hexp]
  calc
    (-1 : ℤ) ^ (k - j - 1) * chiNegOne
      = (-1 : ℤ) ^ (k - j - 1) * ((-1 : ℤ) ^ (j - 1) * (-1 : ℤ) ^ (j - 1)) * chiNegOne := by
        rw [hself, mul_one]
    _ = ((-1 : ℤ) ^ (k - j - 1) * (-1 : ℤ) ^ (j - 1)) * ((-1 : ℤ) ^ (j - 1) * chiNegOne) := by
        ring
end ManinParitySign

/-- Betti period module over `E` on an `E`-vector space `H`, equipped with an `E`-linear
involution `iota` satisfying `iota (iota v) = v`. -/
structure BettiPeriodModule (E : Type u) (H : Type v)
    [Field E] [AddCommGroup H] [Module E H] where
  /-- Complex-conjugation / orientation-reversal `E`-linear involution `ι : H →ₗ[E] H`. -/
  iota : H →ₗ[E] H
  /-- Involutivity `ι (ι v) = v` for every `v : H`. -/
  iota_involutive : ∀ v : H, iota (iota v) = v

section BettiModuleGeneral
variable {E : Type u} {H : Type v} [Field E] [AddCommGroup H] [Module E H]
/-- Plus/minus Betti parity projector `v ↦ (1 / 2) • (v ± ι v)` for `sign : Bool`. -/
def bettiParityProj (B : BettiPeriodModule E H) (sign : Bool) (v : H) : H :=
  (1 / 2 : E) • (if sign then v + B.iota v else v - B.iota v)

@[simp] theorem bettiParityProj_true_apply (B : BettiPeriodModule E H) (v : H) :
    bettiParityProj B true v = (1 / 2 : E) • (v + B.iota v) := rfl

@[simp] theorem bettiParityProj_false_apply (B : BettiPeriodModule E H) (v : H) :
    bettiParityProj B false v = (1 / 2 : E) • (v - B.iota v) := rfl

/-- `E`-linear endomorphism packaging `bettiParityProj B sign : H →ₗ[E] H`. -/
def bettiParityLinearMap (B : BettiPeriodModule E H) (sign : Bool) : H →ₗ[E] H where
  toFun := bettiParityProj B sign
  map_add' x y := by
    cases sign
    · simp only [bettiParityProj_false_apply, map_add, ← smul_add]
      exact congrArg ((1 / 2 : E) • ·) (by abel)
    · simp only [bettiParityProj_true_apply, map_add, ← smul_add]
      exact congrArg ((1 / 2 : E) • ·) (by abel)
  map_smul' c x := by
    cases sign
    · simp only [bettiParityProj_false_apply, map_smul, RingHom.id_apply, smul_sub]
      rw [smul_comm (1 / 2 : E) c x, smul_comm (1 / 2 : E) c (B.iota x), ← smul_sub]
    · simp only [bettiParityProj_true_apply, map_smul, RingHom.id_apply, smul_add]
      rw [smul_comm (1 / 2 : E) c x, smul_comm (1 / 2 : E) c (B.iota x), ← smul_add]

/-- Plus Betti period eigenspace `H_B^+ = range P_+`. -/
def bettiPlusSubmodule (B : BettiPeriodModule E H) : Submodule E H :=
  LinearMap.range (bettiParityLinearMap B true)

/-- Minus Betti period eigenspace `H_B^- = range P_-`. -/
def bettiMinusSubmodule (B : BettiPeriodModule E H) : Submodule E H :=
  LinearMap.range (bettiParityLinearMap B false)

private lemma iota_bettiParityProj_true (B : BettiPeriodModule E H) (v : H) :
    B.iota (bettiParityProj B true v) = bettiParityProj B true v := by
  rw [bettiParityProj_true_apply, map_smul, map_add, B.iota_involutive, add_comm]

private lemma iota_bettiParityProj_false (B : BettiPeriodModule E H) (v : H) :
    B.iota (bettiParityProj B false v) = -bettiParityProj B false v := by
  rw [bettiParityProj_false_apply, map_smul, map_sub, B.iota_involutive, ← smul_neg, neg_sub]

/-- `ι` acts as `+1` on the image of `P_+` (`ι ∘ P_+ = P_+`). -/
theorem iota_comp_bettiParityLinearMap_true (B : BettiPeriodModule E H) :
    B.iota.comp (bettiParityLinearMap B true) = bettiParityLinearMap B true :=
  LinearMap.ext (iota_bettiParityProj_true B)

/-- `ι` acts as `-1` on the image of `P_-` (`ι ∘ P_- = -P_-`). -/
theorem iota_comp_bettiParityLinearMap_false (B : BettiPeriodModule E H) :
    B.iota.comp (bettiParityLinearMap B false) = -bettiParityLinearMap B false :=
  LinearMap.ext (iota_bettiParityProj_false B)

/-- Sharpness / opposite-parity annihilation: `P_+ (v - ι v) = 0`. -/
theorem bettiParityProj_true_apply_sub_iota (B : BettiPeriodModule E H) (v : H) :
    bettiParityProj B true (v - B.iota v) = 0 := by
  rw [bettiParityProj_true_apply, map_sub, B.iota_involutive,
    show v - B.iota v + (B.iota v - v) = 0 by abel, smul_zero]

/-- Sharpness / opposite-parity annihilation: `P_- (v + ι v) = 0`. -/
theorem bettiParityProj_false_apply_add_iota (B : BettiPeriodModule E H) (v : H) :
    bettiParityProj B false (v + B.iota v) = 0 := by
  rw [bettiParityProj_false_apply, map_add, B.iota_involutive,
    show v + B.iota v - (B.iota v + v) = 0 by abel, smul_zero]

/-- Mutual orthogonality `P_+ ∘ P_- = 0`. -/
theorem bettiParityLinearMap_true_comp_false (B : BettiPeriodModule E H) :
    (bettiParityLinearMap B true).comp (bettiParityLinearMap B false) = 0 := by
  ext v
  change (bettiParityLinearMap B true) ((1 / 2 : E) • (v - B.iota v)) = 0
  rw [map_smul]
  change (1 / 2 : E) • bettiParityProj B true (v - B.iota v) = 0
  rw [bettiParityProj_true_apply_sub_iota, smul_zero]

/-- Mutual orthogonality `P_- ∘ P_+ = 0`. -/
theorem bettiParityLinearMap_false_comp_true (B : BettiPeriodModule E H) :
    (bettiParityLinearMap B false).comp (bettiParityLinearMap B true) = 0 := by
  ext v
  change (bettiParityLinearMap B false) ((1 / 2 : E) • (v + B.iota v)) = 0
  rw [map_smul]
  change (1 / 2 : E) • bettiParityProj B false (v + B.iota v) = 0
  rw [bettiParityProj_false_apply_add_iota, smul_zero]

/-- Rankin-Eisenstein positive parity annihilation: when `σ = 1`, `Λ ∘ P_- = 0`. -/
theorem rankinEisenstein_comp_proj_false_of_pos (B : BettiPeriodModule E H) {Λ : H →ₗ[E] E}
    {j : ℕ} {chiNegOne : ℤ} (hsign : criticalParitySign j chiNegOne = 1)
    (hequiv : ∀ v : H, Λ (B.iota v) = (criticalParitySign j chiNegOne : E) * Λ v) :
    Λ.comp (bettiParityLinearMap B false) = 0 := by
  ext v
  change Λ ((1 / 2 : E) • (v - B.iota v)) = 0
  rw [map_smul, map_sub, hequiv v, hsign, Int.cast_one, one_mul, sub_self, smul_zero]

/-- When `criticalParitySign j chiNegOne = 1`, `Λ` vanishes on every element of `H_B^-`. -/
theorem rankinEisenstein_eq_zero_on_minus_of_pos (B : BettiPeriodModule E H) {Λ : H →ₗ[E] E}
    {j : ℕ} {chiNegOne : ℤ} (hsign : criticalParitySign j chiNegOne = 1)
    (hequiv : ∀ v : H, Λ (B.iota v) = (criticalParitySign j chiNegOne : E) * Λ v)
    {v : H} (hv : v ∈ bettiMinusSubmodule B) : Λ v = 0 := by
  rcases LinearMap.mem_range.mp hv with ⟨w, rfl⟩
  exact DFunLike.congr_fun (rankinEisenstein_comp_proj_false_of_pos B hsign hequiv) w

/-- Rankin-Eisenstein negative parity annihilation: when `σ = -1`, `Λ ∘ P_+ = 0`. -/
theorem rankinEisenstein_comp_proj_true_of_neg (B : BettiPeriodModule E H) {Λ : H →ₗ[E] E}
    {j : ℕ} {chiNegOne : ℤ} (hsign : criticalParitySign j chiNegOne = -1)
    (hequiv : ∀ v : H, Λ (B.iota v) = (criticalParitySign j chiNegOne : E) * Λ v) :
    Λ.comp (bettiParityLinearMap B true) = 0 := by
  ext v
  change Λ ((1 / 2 : E) • (v + B.iota v)) = 0
  rw [map_smul, map_add, hequiv v, hsign, Int.cast_neg, Int.cast_one, neg_one_mul,
    add_neg_cancel, smul_zero]

/-- When `criticalParitySign j chiNegOne = -1`, `Λ` vanishes on every element of `H_B^+`. -/
theorem rankinEisenstein_eq_zero_on_plus_of_neg (B : BettiPeriodModule E H) {Λ : H →ₗ[E] E}
    {j : ℕ} {chiNegOne : ℤ} (hsign : criticalParitySign j chiNegOne = -1)
    (hequiv : ∀ v : H, Λ (B.iota v) = (criticalParitySign j chiNegOne : E) * Λ v)
    {v : H} (hv : v ∈ bettiPlusSubmodule B) : Λ v = 0 := by
  rcases LinearMap.mem_range.mp hv with ⟨w, rfl⟩
  exact DFunLike.congr_fun (rankinEisenstein_comp_proj_true_of_neg B hsign hequiv) w
end BettiModuleGeneral

section BettiModuleCharZero
variable {E : Type u} {H : Type v} [Field E] [CharZero E] [AddCommGroup H] [Module E H]
private lemma half_add_half_eq_one : (1 / 2 : E) + (1 / 2 : E) = 1 := by
  have h2 : (2 : E) ≠ 0 := two_ne_zero
  field_simp
  norm_num

/-- Pointwise completeness `P_+ v + P_- v = v` over any characteristic-zero field `E`. -/
theorem bettiParityProj_apply_add_eq (B : BettiPeriodModule E H) (v : H) :
    bettiParityProj B true v + bettiParityProj B false v = v := by
  rw [bettiParityProj_true_apply, bettiParityProj_false_apply, ← smul_add,
    show v + B.iota v + (v - B.iota v) = v + v by abel, smul_add, ← add_smul,
    half_add_half_eq_one, one_smul]

/-- Operator completeness `P_+ + P_- = id` in `H →ₗ[E] H` over a characteristic-zero field `E`. -/
theorem bettiParityLinearMap_add_eq_id (B : BettiPeriodModule E H) :
    bettiParityLinearMap B true + bettiParityLinearMap B false = LinearMap.id :=
  LinearMap.ext (bettiParityProj_apply_add_eq B)

/-- Difference identity `P_+ - P_- = ι` in `H →ₗ[E] H` over a characteristic-zero field `E`. -/
theorem bettiParityLinearMap_sub_eq_iota (B : BettiPeriodModule E H) :
    bettiParityLinearMap B true - bettiParityLinearMap B false = B.iota := by
  ext v
  change bettiParityProj B true v - bettiParityProj B false v = B.iota v
  rw [bettiParityProj_true_apply, bettiParityProj_false_apply, ← smul_sub,
    show v + B.iota v - (v - B.iota v) = B.iota v + B.iota v by abel, smul_add, ← add_smul,
    half_add_half_eq_one, one_smul]

/-- Both Betti parity projectors are idempotents (`P_± ∘ P_± = P_±`). -/
theorem bettiParityLinearMap_idem (B : BettiPeriodModule E H) (sign : Bool) :
    (bettiParityLinearMap B sign).comp (bettiParityLinearMap B sign) =
      bettiParityLinearMap B sign := by
  ext v
  cases sign
  · change bettiParityProj B false (bettiParityProj B false v) = bettiParityProj B false v
    rw [bettiParityProj_false_apply, iota_bettiParityProj_false, sub_neg_eq_add, smul_add,
      ← add_smul, half_add_half_eq_one, one_smul]
  · change bettiParityProj B true (bettiParityProj B true v) = bettiParityProj B true v
    rw [bettiParityProj_true_apply, iota_bettiParityProj_true, smul_add, ← add_smul,
      half_add_half_eq_one, one_smul]

/-- Characterization of `H_B^+`: `v ∈ bettiPlusSubmodule B ↔ B.iota v = v`. -/
theorem mem_bettiPlusSubmodule_iff (B : BettiPeriodModule E H) (v : H) :
    v ∈ bettiPlusSubmodule B ↔ B.iota v = v := by
  rw [bettiPlusSubmodule, LinearMap.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ iota_bettiParityProj_true B w, fun hv ↦ ⟨v, ?_⟩⟩
  change (1 / 2 : E) • (v + B.iota v) = v
  rw [hv, smul_add, ← add_smul, half_add_half_eq_one, one_smul]

/-- Characterization of `H_B^-`: `v ∈ bettiMinusSubmodule B ↔ B.iota v = -v`. -/
theorem mem_bettiMinusSubmodule_iff (B : BettiPeriodModule E H) (v : H) :
    v ∈ bettiMinusSubmodule B ↔ B.iota v = -v := by
  rw [bettiMinusSubmodule, LinearMap.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ iota_bettiParityProj_false B w, fun hv ↦ ⟨v, ?_⟩⟩
  change (1 / 2 : E) • (v - B.iota v) = v
  rw [hv, sub_neg_eq_add, smul_add, ← add_smul, half_add_half_eq_one, one_smul]

/-- Internal direct-sum decomposition `H = H_B^+ ⊕ H_B^-` (`IsCompl H_B^+ H_B^-`). -/
theorem isCompl_bettiSubmodules (B : BettiPeriodModule E H) :
    IsCompl (bettiPlusSubmodule B) (bettiMinusSubmodule B) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, mem_bettiPlusSubmodule_iff, mem_bettiMinusSubmodule_iff] at hv
    have hneg : v = -v := hv.1.symm.trans hv.2
    have htwo : (2 : E) • v = 0 := by
      rw [two_smul]
      nth_rw 2 [hneg]
      exact add_neg_cancel v
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  · rw [eq_top_iff]
    intro v _
    rw [← bettiParityProj_apply_add_eq B v]
    exact Submodule.add_mem_sup
      (LinearMap.mem_range_self (bettiParityLinearMap B true) v)
      (LinearMap.mem_range_self (bettiParityLinearMap B false) v)

/-- Rankin-Eisenstein positive parity law: when `σ = 1`, `Λ ∘ P_+ = Λ`. -/
theorem rankinEisenstein_comp_proj_true_of_pos (B : BettiPeriodModule E H) {Λ : H →ₗ[E] E}
    {j : ℕ} {chiNegOne : ℤ} (hsign : criticalParitySign j chiNegOne = 1)
    (hequiv : ∀ v : H, Λ (B.iota v) = (criticalParitySign j chiNegOne : E) * Λ v) :
    Λ.comp (bettiParityLinearMap B true) = Λ := by
  ext v
  change Λ ((1 / 2 : E) • (v + B.iota v)) = Λ v
  rw [map_smul, map_add, hequiv v, hsign, Int.cast_one, one_mul, smul_eq_mul]
  have h2 : (2 : E) ≠ 0 := two_ne_zero
  field_simp
  ring

/-- Rankin-Eisenstein negative parity law: when `σ = -1`, `Λ ∘ P_- = Λ`. -/
theorem rankinEisenstein_comp_proj_false_of_neg (B : BettiPeriodModule E H) {Λ : H →ₗ[E] E}
    {j : ℕ} {chiNegOne : ℤ} (hsign : criticalParitySign j chiNegOne = -1)
    (hequiv : ∀ v : H, Λ (B.iota v) = (criticalParitySign j chiNegOne : E) * Λ v) :
    Λ.comp (bettiParityLinearMap B false) = Λ := by
  ext v
  change Λ ((1 / 2 : E) • (v - B.iota v)) = Λ v
  rw [map_smul, map_sub, hequiv v, hsign, Int.cast_neg, Int.cast_one, smul_eq_mul]
  have h2 : (2 : E) ≠ 0 := two_ne_zero
  field_simp
  ring

/-- Unified Rankin-Eisenstein parity factorization theorem across `chiNegOne ∈ {1, -1}`. -/
theorem rankinEisenstein_factors_through_parity (B : BettiPeriodModule E H) {Λ : H →ₗ[E] E}
    (j : ℕ) {chiNegOne : ℤ} (hchi : chiNegOne = 1 ∨ chiNegOne = -1)
    (hequiv : ∀ v : H, Λ (B.iota v) = (criticalParitySign j chiNegOne : E) * Λ v) :
    Λ.comp (bettiParityLinearMap B (criticalParityBool j chiNegOne)) = Λ ∧
      Λ.comp (bettiParityLinearMap B (!criticalParityBool j chiNegOne)) = 0 := by
  rcases criticalParitySign_eq_one_or_neg_one j hchi with hpos | hneg
  · rw [(criticalParityBool_eq_true_iff j chiNegOne).mpr hpos]
    exact ⟨rankinEisenstein_comp_proj_true_of_pos B hpos hequiv,
      rankinEisenstein_comp_proj_false_of_pos B hpos hequiv⟩
  · rw [(criticalParityBool_eq_false_iff j hchi).mpr hneg]
    exact ⟨rankinEisenstein_comp_proj_false_of_neg B hneg hequiv,
      rankinEisenstein_comp_proj_true_of_neg B hneg hequiv⟩
end BettiModuleCharZero

section PlanarBetti
/-- Canonical planar modular-symbol Betti period module on `E × E` with `ι (x, y) = (y, x)`. -/
def planarBettiModule (E : Type u) [Field E] : BettiPeriodModule E (E × E) where
  iota :=
    { toFun := fun p ↦ (p.2, p.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  iota_involutive _ := rfl

/-- Sharpness witness: on `planarBettiModule E`, `(1, -1) ≠ 0` is annihilated by `P_+`. -/
theorem planarBettiModule_true_proj_minus_gen_eq_zero (E : Type u) [Field E] :
    ((1 : E), (-1 : E)) ≠ 0 ∧
      bettiParityProj (planarBettiModule E) true ((1 : E), (-1 : E)) = 0 := by
  refine ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), Prod.ext ?_ ?_⟩
  · simp [bettiParityProj, planarBettiModule]
  · simp [bettiParityProj, planarBettiModule]

/-- The symmetric cycle `(1, 1)` belongs to `bettiPlusSubmodule (planarBettiModule E)`. -/
theorem planarBettiModule_plus_gen_mem (E : Type u) [Field E] [CharZero E] :
    ((1 : E), (1 : E)) ∈ bettiPlusSubmodule (planarBettiModule E) :=
  (mem_bettiPlusSubmodule_iff _ _).mpr rfl

/-- The antisymmetric cycle `(1, -1)` belongs to `bettiMinusSubmodule (planarBettiModule E)`. -/
theorem planarBettiModule_minus_gen_mem (E : Type u) [Field E] [CharZero E] :
    ((1 : E), (-1 : E)) ∈ bettiMinusSubmodule (planarBettiModule E) := by
  rw [mem_bettiMinusSubmodule_iff]
  exact Prod.ext (by simp [planarBettiModule]) (by simp [planarBettiModule])

/-- Both plus and minus Betti submodules of `planarBettiModule E` are nontrivial (`≠ ⊥`). -/
theorem planarBettiModule_submodules_nontrivial (E : Type u) [Field E] [CharZero E] :
    bettiPlusSubmodule (planarBettiModule E) ≠ ⊥ ∧
      bettiMinusSubmodule (planarBettiModule E) ≠ ⊥ := by
  refine ⟨fun hbot ↦ ?_, fun hbot ↦ ?_⟩
  · have hmem := planarBettiModule_plus_gen_mem E
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · have hmem := planarBettiModule_minus_gen_mem E
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)

/-- Signed diagonal Betti period module on `Fin 2 → E` with `ι v = ![v 0, -v 1]`. -/
def signedDiagBettiModule (E : Type u) [Field E] : BettiPeriodModule E (Fin 2 → E) where
  iota :=
    { toFun := fun v ↦ ![v 0, -v 1]
      map_add' := fun v w ↦ funext <| Fin.forall_fin_two.mpr ⟨rfl, neg_add (v 1) (w 1)⟩
      map_smul' := fun c v ↦ funext <| Fin.forall_fin_two.mpr ⟨rfl, (mul_neg c (v 1)).symm⟩ }
  iota_involutive v := funext <| Fin.forall_fin_two.mpr ⟨rfl, neg_neg (v 1)⟩

/-- Both plus and minus Betti submodules of `signedDiagBettiModule E` are nontrivial (`≠ ⊥`). -/
theorem signedDiagBettiModule_submodules_nontrivial (E : Type u) [Field E] [CharZero E] :
    (![1, 0] : Fin 2 → E) ∈ bettiPlusSubmodule (signedDiagBettiModule E) ∧
    (![0, 1] : Fin 2 → E) ∈ bettiMinusSubmodule (signedDiagBettiModule E) ∧
    bettiPlusSubmodule (signedDiagBettiModule E) ≠ ⊥ ∧
    bettiMinusSubmodule (signedDiagBettiModule E) ≠ ⊥ := by
  have hp : (![1, 0] : Fin 2 → E) ∈ bettiPlusSubmodule (signedDiagBettiModule E) :=
    (mem_bettiPlusSubmodule_iff _ _).mpr
      (funext <| Fin.forall_fin_two.mpr ⟨rfl, by simp [signedDiagBettiModule]⟩)
  have hm : (![0, 1] : Fin 2 → E) ∈ bettiMinusSubmodule (signedDiagBettiModule E) :=
    (mem_bettiMinusSubmodule_iff _ _).mpr
      (funext <| Fin.forall_fin_two.mpr ⟨by simp [signedDiagBettiModule], rfl⟩)
  refine ⟨hp, hm, fun hbot ↦ ?_, fun hbot ↦ ?_⟩
  · rw [hbot, Submodule.mem_bot] at hp
    exact one_ne_zero (congrFun hp 0)
  · rw [hbot, Submodule.mem_bot] at hm
    exact one_ne_zero (congrFun hm 1)
end PlanarBetti

/-! ### 3. Kato `(c, d)`-Smoothing Factors, Cocycles, and Integral Elimination -/

section KatoSmoothingRing
variable {R : Type u} [CommRing R]
/-- Kato's left cusp-smoothing factor `c^2 - c^(k + 1 - j) * χ(c)`. -/
def katoLeftFactor (k j : ℕ) (c : ℤ) (chiC : R) : R := (c : R) ^ 2 - (c : R) ^ (k + 1 - j) * chiC

/-- Kato's right cusp-smoothing factor `d^2 - d^(j + 1) * χ̄(d)`. -/
def katoRightFactor (j : ℕ) (d : ℤ) (chiBarD : R) : R := (d : R) ^ 2 - (d : R) ^ (j + 1) * chiBarD

/-- Kato's combined `(c, d)`-smoothing factor `(c^2 - c^(k + 1 - j) χ_c)(d^2 - d^(j + 1) χ̄_d)`. -/
def katoSmoothingFactor (k j : ℕ) (c d : ℤ) (chiC chiBarD : R) : R :=
  ((c : R) ^ 2 - (c : R) ^ (k + 1 - j) * chiC) * ((d : R) ^ 2 - (d : R) ^ (j + 1) * chiBarD)

/-- Single boundary cusp-residue factor `c^2 - c` arising at `χ = 1`. -/
def katoBoundaryLeftFactor (c : ℤ) : R := (c : R) ^ 2 - (c : R)

/-- Kato's weight-`2`, `j = 1` boundary-shifted smoothing factor `(c^2 - c)(d^2 - d)`. -/
def katoBoundarySmoothingFactor (c d : ℤ) : R := ((c : R) ^ 2 - (c : R)) * ((d : R) ^ 2 - (d : R))

/-- Unified trivial-character cusp-corrected smoothing factor across `1 ≤ j ≤ k - 1`. -/
def katoCuspCorrectedFactor (k j : ℕ) (c d : ℤ) : R :=
  (if j = k - 1 then katoBoundaryLeftFactor c else katoLeftFactor k j c (1 : R)) *
    (if j = 1 then katoBoundaryLeftFactor d else katoRightFactor j d (1 : R))

/-- Factorization of `katoSmoothingFactor` into `katoLeftFactor * katoRightFactor`. -/
theorem katoSmoothingFactor_eq_mul (k j : ℕ) (c d : ℤ) (chiC chiBarD : R) :
    katoSmoothingFactor k j c d chiC chiBarD =
      katoLeftFactor k j c chiC * katoRightFactor j d chiBarD := rfl

/-- Critical-duality swap `j ↔ k - j` for `katoSmoothingFactor` when `1 ≤ j ≤ k - 1`. -/
theorem katoSmoothingFactor_critical_dual {k j : ℕ} (hj : IsCriticalInt k j) (c d : ℤ)
    (chiC chiBarD : R) :
    katoSmoothingFactor k j c d chiC chiBarD =
      katoSmoothingFactor k (k - j) d c chiBarD chiC := by
  rcases hj with ⟨_, _⟩
  simp only [katoSmoothingFactor, show k + 1 - (k - j) = j + 1 by omega,
    show k - j + 1 = k + 1 - j by omega]
  ring

/-- Multiplicative `1`-cocycle identity in `c` for `katoLeftFactor`. -/
theorem katoLeftFactor_mul_cocycle (k j : ℕ) (c₁ c₂ : ℤ) (chi₁ chi₂ : R) :
    katoLeftFactor k j (c₁ * c₂) (chi₁ * chi₂) =
      (c₁ : R) ^ 2 * katoLeftFactor k j c₂ chi₂ +
        (c₂ : R) ^ (k + 1 - j) * chi₂ * katoLeftFactor k j c₁ chi₁ := by
  simp only [katoLeftFactor, Int.cast_mul, mul_pow]
  ring

/-- Multiplicative `1`-cocycle identity in `d` for `katoRightFactor`. -/
theorem katoRightFactor_mul_cocycle (j : ℕ) (d₁ d₂ : ℤ) (chiBar₁ chiBar₂ : R) :
    katoRightFactor j (d₁ * d₂) (chiBar₁ * chiBar₂) =
      (d₁ : R) ^ 2 * katoRightFactor j d₂ chiBar₂ +
        (d₂ : R) ^ (j + 1) * chiBar₂ * katoRightFactor j d₁ chiBar₁ := by
  simp only [katoRightFactor, Int.cast_mul, mul_pow]
  ring

/-- At the left boundary `j = 1`, `katoRightFactor 1 d χ̄_d = d^2 * (1 - χ̄_d)`. -/
theorem katoRightFactor_one (d : ℤ) (chiBarD : R) :
    katoRightFactor 1 d chiBarD = (d : R) ^ 2 * (1 - chiBarD) := by
  rw [katoRightFactor]
  ring

/-- Right-boundary factorization `katoLeftFactor k (k - 1) c χ_c = c^2 * (1 - χ_c)` (`1 ≤ k`). -/
theorem katoLeftFactor_sub_one {k : ℕ} (hk : 1 ≤ k) (c : ℤ) (chiC : R) :
    katoLeftFactor k (k - 1) c chiC = (c : R) ^ 2 * (1 - chiC) := by
  rw [katoLeftFactor, show k + 1 - (k - 1) = 2 by omega]
  ring

@[simp] theorem katoCuspCorrectedFactor_two_one (c d : ℤ) :
    katoCuspCorrectedFactor (R := R) 2 1 c d = katoBoundarySmoothingFactor (R := R) c d := by
  simp [katoCuspCorrectedFactor, katoBoundarySmoothingFactor, katoBoundaryLeftFactor]

/-- On interior critical integers (`j ≠ 1, k - 1`), `katoCuspCorrectedFactor` equals `μ_{c, d}`. -/
theorem katoCuspCorrectedFactor_eq_smoothing_of_interior {k j : ℕ} (hj1 : j ≠ 1) (hjk : j ≠ k - 1)
    (c d : ℤ) :
    katoCuspCorrectedFactor (R := R) k j c d = katoSmoothingFactor (R := R) k j c d 1 1 := by
  simp only [katoCuspCorrectedFactor, hj1, hjk, ↓reduceIte, katoSmoothingFactor, katoLeftFactor,
    katoRightFactor]
end KatoSmoothingRing

section KatoSmoothingField
variable {E : Type u} [Field E]
/-- Kato's `(c, d)`-smoothed zeta value `μ_{c, d}(k, j, χ(c), χ̄(d)) * L_S^alg(f, χ, j)`. -/
def smoothedAlgZetaVal (P : NewformHeckeEigen E) (χ χBar : ℕ → E) (S : Finset ℕ) (c d j : ℕ) : E :=
  katoSmoothingFactor P.k j (c : ℤ) (d : ℤ) (χ c) (χBar d) * depletedAlgLVal P χ S j

/-- Kato's multiplicative `c`-distribution cocycle law for `smoothedAlgZetaVal`. -/
theorem smoothedAlgZetaVal_left_cocycle (P : NewformHeckeEigen E) {χ : ℕ → E} (χBar : ℕ → E)
    (S : Finset ℕ) {c₁ c₂ : ℕ} (hχ : χ (c₁ * c₂) = χ c₁ * χ c₂) (d j : ℕ) :
    smoothedAlgZetaVal P χ χBar S (c₁ * c₂) d j =
      (c₁ : E) ^ 2 * smoothedAlgZetaVal P χ χBar S c₂ d j +
        (c₂ : E) ^ (P.k + 1 - j) * χ c₂ * smoothedAlgZetaVal P χ χBar S c₁ d j := by
  simp only [smoothedAlgZetaVal, katoSmoothingFactor_eq_mul, Nat.cast_mul, hχ]
  rw [katoLeftFactor_mul_cocycle]
  simp only [Int.cast_natCast]
  ring

/-- Kato's multiplicative `d`-distribution cocycle law for `smoothedAlgZetaVal`. -/
theorem smoothedAlgZetaVal_right_cocycle (P : NewformHeckeEigen E) (χ : ℕ → E) {χBar : ℕ → E}
    (S : Finset ℕ) (c : ℕ) {d₁ d₂ : ℕ} (hχBar : χBar (d₁ * d₂) = χBar d₁ * χBar d₂) (j : ℕ) :
    smoothedAlgZetaVal P χ χBar S c (d₁ * d₂) j =
      (d₁ : E) ^ 2 * smoothedAlgZetaVal P χ χBar S c d₂ j +
        (d₂ : E) ^ (j + 1) * χBar d₂ * smoothedAlgZetaVal P χ χBar S c d₁ j := by
  simp only [smoothedAlgZetaVal, katoSmoothingFactor_eq_mul, Nat.cast_mul, hχBar]
  rw [katoRightFactor_mul_cocycle]
  simp only [Int.cast_natCast]
  ring

/-- Cross-elimination symmetry `μ_{c', d'} * Z_{c, d, S} = μ_{c, d} * Z_{c', d', S}`. -/
theorem smoothedAlgZetaVal_cross_symmetry (P : NewformHeckeEigen E) (χ χBar : ℕ → E) (S : Finset ℕ)
    (c d c' d' j : ℕ) :
    katoSmoothingFactor P.k j (c' : ℤ) (d' : ℤ) (χ c') (χBar d') *
        smoothedAlgZetaVal P χ χBar S c d j =
      katoSmoothingFactor P.k j (c : ℤ) (d : ℤ) (χ c) (χBar d) *
        smoothedAlgZetaVal P χ χBar S c' d' j := by
  simp only [smoothedAlgZetaVal]
  ring
end KatoSmoothingField

section KatoSmoothingCharZero
variable {E : Type u} [Field E] [CharZero E]
/-- For `2 ≤ c.natAbs`, `a ≠ 2`, and `ζ^m = 1` (`1 ≤ m`) in `E`, `(c : E)^2 - (c : E)^a * ζ ≠ 0`. -/
theorem intCast_sq_sub_pow_mul_rootOfUnity_ne_zero {c : ℤ} (hc : 2 ≤ c.natAbs) {a : ℕ} (ha : a ≠ 2)
    {ζ : E} {m : ℕ} (hm : 1 ≤ m) (hζ : ζ ^ m = 1) :
    (c : E) ^ 2 - (c : E) ^ a * ζ ≠ 0 := by
  intro hsub
  have hpow := congrArg (fun x : E ↦ x ^ m) (sub_eq_zero.mp hsub)
  rw [← pow_mul, mul_pow, ← pow_mul, hζ, mul_one] at hpow
  have hint : c ^ (2 * m) = c ^ (a * m) := by exact_mod_cast hpow
  have habs : c.natAbs ^ (2 * m) = c.natAbs ^ (a * m) := by
    rw [← Int.natAbs_pow, ← Int.natAbs_pow, hint]
  have hexp_eq : 2 * m = a * m := Nat.pow_right_injective (by omega : 1 < c.natAbs) habs
  exact ha (Nat.mul_right_cancel (by omega : 0 < m) hexp_eq).symm

/-- Over `CharZero E`, `(c : E)^2 - (c : E)^a ≠ 0` whenever `2 ≤ c.natAbs` and `a ≠ 2`. -/
theorem intCast_sq_sub_pow_ne_zero {c : ℤ} (hc : 2 ≤ c.natAbs) {a : ℕ} (ha : a ≠ 2) :
    (c : E) ^ 2 - (c : E) ^ a ≠ 0 := by
  simpa using intCast_sq_sub_pow_mul_rootOfUnity_ne_zero (E := E) hc ha le_rfl (one_pow 1)

/-- Non-vanishing of `katoSmoothingFactor` at interior critical integers (`j ≠ 1, k - 1`) for all
`|c|, |d| ≥ 2` and roots of unity `χ_c, χ̄_d ∈ E`. -/
theorem katoSmoothingFactor_interior_ne_zero {k j : ℕ} (hj : IsCriticalInt k j) (hj1 : j ≠ 1)
    (hjk : j ≠ k - 1) {c d : ℤ} (hc : 2 ≤ c.natAbs) (hd : 2 ≤ d.natAbs) {chiC chiBarD : E}
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hchiC : chiC ^ m₁ = 1) (hm₂ : 1 ≤ m₂)
    (hchiBarD : chiBarD ^ m₂ = 1) :
    katoSmoothingFactor k j c d chiC chiBarD ≠ 0 := by
  rcases hj with ⟨_, _⟩
  exact mul_ne_zero
    (intCast_sq_sub_pow_mul_rootOfUnity_ne_zero hc (by omega : k + 1 - j ≠ 2) hm₁ hchiC)
    (intCast_sq_sub_pow_mul_rootOfUnity_ne_zero hd (by omega : j + 1 ≠ 2) hm₂ hchiBarD)

/-- Exact recovery of `depletedAlgLVal` from `smoothedAlgZetaVal` at any interior critical point. -/
theorem depletedAlgLVal_eq_inv_mul_smoothed_of_interior (P : NewformHeckeEigen E)
    {χ χBar : ℕ → E} (S : Finset ℕ) {c d j : ℕ} (hj : IsCriticalInt P.k j) (hj1 : j ≠ 1)
    (hjk : j ≠ P.k - 1) (hc : 2 ≤ c) (hd : 2 ≤ d) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁)
    (hχc : (χ c) ^ m₁ = 1) (hm₂ : 1 ≤ m₂) (hχd : (χBar d) ^ m₂ = 1) :
    depletedAlgLVal P χ S j =
      (katoSmoothingFactor P.k j (c : ℤ) (d : ℤ) (χ c) (χBar d))⁻¹ *
        smoothedAlgZetaVal P χ χBar S c d j := by
  have hc' : 2 ≤ (c : ℤ).natAbs := by simpa using hc
  have hd' : 2 ≤ (d : ℤ).natAbs := by simpa using hd
  rw [smoothedAlgZetaVal,
    inv_mul_cancel_left₀ (katoSmoothingFactor_interior_ne_zero hj hj1 hjk hc' hd' hm₁ hχc hm₂ hχd)]

/-- Boundary non-vanishing at `j = 1` for weight `k ≥ 3` and nontrivial `χ̄_d ≠ 1` (`d ≠ 0`). -/
theorem katoSmoothingFactor_one_ne_zero_of_nontrivial {k : ℕ} (hk : 3 ≤ k) {c d : ℤ}
    (hc : 2 ≤ c.natAbs) (hd : d ≠ 0) {chiC chiBarD : E} {m : ℕ} (hm : 1 ≤ m)
    (hchiC : chiC ^ m = 1) (hchiBarD : chiBarD ≠ 1) :
    katoSmoothingFactor k 1 c d chiC chiBarD ≠ 0 := by
  rw [katoSmoothingFactor_eq_mul, katoRightFactor_one]
  exact mul_ne_zero
    (intCast_sq_sub_pow_mul_rootOfUnity_ne_zero hc (by omega : k + 1 - 1 ≠ 2) hm hchiC)
    (mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hd)) (sub_ne_zero.mpr hchiBarD.symm))

/-- Boundary non-vanishing at `j = k - 1` (`k ≥ 3`) for nontrivial `χ_c ≠ 1` (`c ≠ 0`). -/
theorem katoSmoothingFactor_sub_one_ne_zero_of_nontrivial {k : ℕ} (hk : 3 ≤ k) {c d : ℤ}
    (hc : c ≠ 0) (hd : 2 ≤ d.natAbs) {chiC chiBarD : E} (hchiC : chiC ≠ 1) {m : ℕ}
    (hm : 1 ≤ m) (hchiBarD : chiBarD ^ m = 1) :
    katoSmoothingFactor k (k - 1) c d chiC chiBarD ≠ 0 := by
  rw [katoSmoothingFactor_eq_mul, katoLeftFactor_sub_one (by omega : 1 ≤ k)]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hc)) (sub_ne_zero.mpr hchiC.symm))
    (intCast_sq_sub_pow_mul_rootOfUnity_ne_zero hd (by omega : k - 1 + 1 ≠ 2) hm hchiBarD)

/-- Weight-`2`, `j = 1` non-vanishing for nontrivial twists (`c, d ≠ 0`, `χ_c ≠ 1`, `χ̄_d ≠ 1`). -/
theorem katoSmoothingFactor_two_one_ne_zero_of_nontrivial {c d : ℤ} (hc : c ≠ 0) (hd : d ≠ 0)
    {chiC chiBarD : E} (hchiC : chiC ≠ 1) (hchiBarD : chiBarD ≠ 1) :
    katoSmoothingFactor 2 1 c d chiC chiBarD ≠ 0 := by
  have hl := katoLeftFactor_sub_one (R := E) (by decide : 1 ≤ 2) c chiC
  simp only [Nat.reduceSub] at hl
  rw [katoSmoothingFactor_eq_mul, hl, katoRightFactor_one]
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hc)) (sub_ne_zero.mpr hchiC.symm))
    (mul_ne_zero (pow_ne_zero 2 (Int.cast_ne_zero.mpr hd)) (sub_ne_zero.mpr hchiBarD.symm))

/-- Single boundary cusp-shifted factor `c^2 - c` is nonzero in `E` for all `|c| ≥ 2`. -/
theorem katoBoundaryLeftFactor_ne_zero {c : ℤ} (hc : 2 ≤ c.natAbs) :
    katoBoundaryLeftFactor (R := E) c ≠ 0 := by
  rw [katoBoundaryLeftFactor]
  simpa using intCast_sq_sub_pow_ne_zero (E := E) hc (by decide : 1 ≠ 2)

/-- Kato's boundary-shifted factor `(c^2 - c)(d^2 - d)` is nonzero in `E` for `|c|, |d| ≥ 2`. -/
theorem katoBoundarySmoothingFactor_ne_zero {c d : ℤ} (hc : 2 ≤ c.natAbs) (hd : 2 ≤ d.natAbs) :
    katoBoundarySmoothingFactor (R := E) c d ≠ 0 :=
  mul_ne_zero (katoBoundaryLeftFactor_ne_zero hc) (katoBoundaryLeftFactor_ne_zero hd)

/-- Across EVERY critical integer `1 ≤ j ≤ k - 1`, `katoCuspCorrectedFactor` is nonzero in `E` for
all `|c|, |d| ≥ 2`. -/
theorem katoCuspCorrectedFactor_ne_zero {k j : ℕ} (hj : IsCriticalInt k j) {c d : ℤ}
    (hc : 2 ≤ c.natAbs) (hd : 2 ≤ d.natAbs) :
    katoCuspCorrectedFactor (R := E) k j c d ≠ 0 := by
  rcases hj with ⟨_, _⟩
  rw [katoCuspCorrectedFactor]
  refine mul_ne_zero ?_ ?_
  · split_ifs with hjk
    · exact katoBoundaryLeftFactor_ne_zero hc
    · rw [katoLeftFactor, mul_one]
      exact intCast_sq_sub_pow_ne_zero hc (by omega : k + 1 - j ≠ 2)
  · split_ifs with hj1
    · exact katoBoundaryLeftFactor_ne_zero hd
    · rw [katoRightFactor, mul_one]
      exact intCast_sq_sub_pow_ne_zero hd (by omega : j + 1 ≠ 2)
end KatoSmoothingCharZero

/-- Explicit `(5, 5)` non-vanishing witness at every interior critical integer. -/
theorem katoSmoothingFactor_five_five_ne_zero (E : Type u) [Field E] [CharZero E] {k j : ℕ}
    (hj : IsCriticalInt k j) (hj1 : j ≠ 1) (hjk : j ≠ k - 1) :
    katoSmoothingFactor k j 5 5 (1 : E) (1 : E) ≠ 0 :=
  katoSmoothingFactor_interior_ne_zero hj hj1 hjk (by decide) (by decide) le_rfl (one_pow 1)
    le_rfl (one_pow 1)

/-- Universal `c = d = 6N + 1` witness coprime to `6N` with `μ_{c, d}(k, j, 1, 1) ≠ 0` at every
interior critical integer. -/
theorem exists_coprime_six_mul_interior_smoothing_ne_zero (E : Type u) [Field E] [CharZero E]
    {k N j : ℕ} (hN : 1 ≤ N) (hj : IsCriticalInt k j) (hj1 : j ≠ 1) (hjk : j ≠ k - 1) :
    ∃ c d : ℕ, 2 ≤ c ∧ 2 ≤ d ∧ c.Coprime (6 * N) ∧ d.Coprime (6 * N) ∧
      katoSmoothingFactor k j (c : ℤ) (d : ℤ) (1 : E) (1 : E) ≠ 0 := by
  have hcop : (6 * N + 1).Coprime (6 * N) :=
    Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (6 * N))
  have hc_abs : 2 ≤ ((6 * N + 1 : ℕ) : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    omega
  exact ⟨6 * N + 1, 6 * N + 1, by omega, by omega, hcop, hcop,
    katoSmoothingFactor_interior_ne_zero hj hj1 hjk hc_abs hc_abs le_rfl (one_pow 1)
      le_rfl (one_pow 1)⟩

section IntegralElimination
/-- Bézout descent: if `u * μ₁ + v * μ₂ = m` and `μ₁ • L, μ₂ • L ∈ I`, then `m • L ∈ I`. -/
theorem mem_submodule_of_bezout_smoothed {R : Type u} {M : Type v}
    [CommRing R] [AddCommGroup M] [Module R M] (I : Submodule R M) {L : M} {μ₁ μ₂ u v m : R}
    (hbez : u * μ₁ + v * μ₂ = m) (h₁ : μ₁ • L ∈ I) (h₂ : μ₂ • L ∈ I) : m • L ∈ I := by
  rw [← hbez, add_smul, mul_smul, mul_smul]
  exact I.add_mem (I.smul_mem u h₁) (I.smul_mem v h₂)

/-- Coprime ideal elimination: if `IsCoprime μ₁ μ₂` and `μ₁ • L, μ₂ • L ∈ I`, then `L ∈ I`. -/
theorem mem_submodule_of_isCoprime_smoothed {R : Type u} {M : Type v}
    [CommRing R] [AddCommGroup M] [Module R M] (I : Submodule R M) {L : M} {μ₁ μ₂ : R}
    (hcop : IsCoprime μ₁ μ₂) (h₁ : μ₁ • L ∈ I) (h₂ : μ₂ • L ∈ I) : L ∈ I := by
  rcases hcop with ⟨u, v, huv⟩
  simpa using mem_submodule_of_bezout_smoothed I huv h₁ h₂

/-- Explicit Bézout relation `(-2) * (5^2 - 5) + 1 * (7^2 - 7) = 2` over `ℤ`. -/
theorem katoBoundaryLeftFactor_five_seven_bezout :
    (-2 : ℤ) * katoBoundaryLeftFactor 5 + 1 * katoBoundaryLeftFactor 7 = 2 := by
  simp only [katoBoundaryLeftFactor]
  norm_num

/-- Exact GCD `Int.gcd (μ_{5, 5}^bdry) (μ_{7, 7}^bdry) = 4` over `ℤ`. -/
theorem katoBoundarySmoothingFactor_five_seven_gcd :
    Int.gcd (katoBoundarySmoothingFactor 5 5) (katoBoundarySmoothingFactor 7 7) = 4 := by
  simp only [katoBoundarySmoothingFactor]
  decide

private lemma coprime_of_mod_eq_one {m c : ℕ} (hm : 2 ≤ m) (h : c % m = 1 % m) : c.Coprime m := by
  refine Nat.coprime_of_dvd' fun q _ hqc hqm ↦ ?_
  rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at h
  have hd := (Nat.div_add_mod c m).symm
  have hsub_dvd : q ∣ c - m * (c / m) := Nat.dvd_sub hqc (dvd_mul_of_dvd_left hqm (c / m))
  rwa [show c - m * (c / m) = 1 by omega] at hsub_dvd

/-- Universal odd-prime elimination for `katoBoundaryLeftFactor`: for EVERY `N ≥ 1` and odd prime
`p ≠ 2`, there exists `c ≥ 2` coprime to `6N` with `¬ ((p : ℤ) ∣ katoBoundaryLeftFactor c)`. -/
theorem exists_coprime_six_mul_boundaryLeft_not_dvd_odd_prime {N p : ℕ} (hN : 1 ≤ N)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ c : ℕ, 2 ≤ c ∧ c.Coprime (6 * N) ∧ ¬ ((p : ℤ) ∣ katoBoundaryLeftFactor (c : ℤ)) := by
  have hp3 : 3 ≤ p := by
    have h2le := hp.two_le
    omega
  have hp_not_dvd_two : ¬ (p ∣ 2) := fun hdvd ↦ by
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  by_cases hdvd6N : p ∣ 6 * N
  · refine ⟨6 * N - 1, by omega, ?_, ?_⟩
    · have hcop1 := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (6 * N - 1))
      rwa [show (6 * N - 1) + 1 = 6 * N by omega] at hcop1
    · rintro hp_dvd
      rcases hdvd6N with ⟨q, hq⟩
      have hc_eq : ((6 * N - 1 : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) - 1 := by
        have hcast : ((6 * N : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
        omega
      have hpoly : ((p : ℤ) * (q : ℤ) - 1) ^ 2 - ((p : ℤ) * (q : ℤ) - 1) =
          (p : ℤ) * ((p : ℤ) * (q : ℤ) ^ 2 - 3 * (q : ℤ)) + 2 := by ring
      rw [katoBoundaryLeftFactor, Int.cast_id, hc_eq, hpoly] at hp_dvd
      exact hp_not_dvd_two (Int.natCast_dvd_natCast.mp
        ((Int.dvd_add_right (dvd_mul_right (p : ℤ) _)).mp hp_dvd))
  · have hcop_6N_p : (6 * N).Coprime p := (hp.coprime_iff_not_dvd.mpr hdvd6N).symm
    let crt := Nat.chineseRemainder hcop_6N_p 1 2
    let c : ℕ := crt.val + 6 * N * p
    have hc_ge : 18 ≤ c := by
      dsimp [c]
      nlinarith
    refine ⟨c, by omega, ?_, ?_⟩
    · have hbase : crt.val % (6 * N) = 1 % (6 * N) := crt.property.1
      have hc_comm : c = crt.val + p * (6 * N) := by
        dsimp [c]
        ring
      have hmod1 : c % (6 * N) = 1 % (6 * N) := by
        rw [hc_comm, Nat.add_mul_mod_self_right, hbase]
      exact coprime_of_mod_eq_one (by omega : 2 ≤ 6 * N) hmod1
    · have hmod2 : c ≡ 2 [MOD p] := by
        have hbase : crt.val ≡ 2 [MOD p] := crt.property.2
        rw [Nat.ModEq] at hbase ⊢
        rw [show c = crt.val + (6 * N) * p by rfl, Nat.add_mul_mod_self_right, hbase]
      intro hp_dvd
      have hc1 : 1 ≤ c := by omega
      have hnat_eq : katoBoundaryLeftFactor (R := ℤ) (c : ℤ) = ((c * (c - 1) : ℕ) : ℤ) := by
        rw [katoBoundaryLeftFactor, Int.cast_id, Nat.cast_mul, Nat.cast_sub hc1, Nat.cast_one]
        ring
      rw [hnat_eq] at hp_dvd
      have hdvd_nat : p ∣ c * (c - 1) := Int.natCast_dvd_natCast.mp hp_dvd
      have hc1_mod : c - 1 + 1 ≡ 2 [MOD p] := by simpa [Nat.sub_add_cancel hc1] using hmod2
      have hprod_mod : c * (c - 1) ≡ 2 * 1 [MOD p] :=
        hmod2.mul (Nat.ModEq.add_right_cancel' 1 hc1_mod)
      exact hp_not_dvd_two (Nat.modEq_zero_iff_dvd.mp
        (hprod_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd_nat)))

/-- Universal odd-prime non-divisibility for `katoBoundarySmoothingFactor` with `c, d ≥ 2` coprime
to `6N`. -/
theorem exists_coprime_six_mul_boundarySmoothing_not_dvd_odd_prime {N p : ℕ} (hN : 1 ≤ N)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ c d : ℕ, 2 ≤ c ∧ 2 ≤ d ∧ c.Coprime (6 * N) ∧ d.Coprime (6 * N) ∧
      ¬ ((p : ℤ) ∣ katoBoundarySmoothingFactor (c : ℤ) (d : ℤ)) := by
  obtain ⟨c, hc2, hcop, hndvd⟩ := exists_coprime_six_mul_boundaryLeft_not_dvd_odd_prime hN hp hp2
  refine ⟨c, c, hc2, hc2, hcop, hcop, fun hdvd ↦ ?_⟩
  rw [katoBoundarySmoothingFactor] at hdvd
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd).elim hndvd hndvd

/-- Modulo any odd prime `p`, `katoBoundarySmoothingFactor c d` is a unit in `ZMod p` for suitable
`c, d ≥ 2` coprime to `6N`. -/
theorem exists_coprime_six_mul_boundarySmoothing_zmod_unit {N p : ℕ} (hN : 1 ≤ N) [Fact p.Prime]
    (hp2 : p ≠ 2) :
    ∃ c d : ℕ, 2 ≤ c ∧ 2 ≤ d ∧ c.Coprime (6 * N) ∧ d.Coprime (6 * N) ∧
      IsUnit (katoBoundarySmoothingFactor (R := ZMod p) (c : ℤ) (d : ℤ)) := by
  obtain ⟨c, d, hc2, hd2, hcop_c, hcop_d, hndvd⟩ :=
    exists_coprime_six_mul_boundarySmoothing_not_dvd_odd_prime hN Fact.out hp2
  refine ⟨c, d, hc2, hd2, hcop_c, hcop_d, ?_⟩
  have hcast : katoBoundarySmoothingFactor (R := ZMod p) (c : ℤ) (d : ℤ) =
      ((katoBoundarySmoothingFactor (R := ℤ) (c : ℤ) (d : ℤ) : ℤ) : ZMod p) := by
    simp [katoBoundarySmoothingFactor]
  rw [hcast, isUnit_iff_ne_zero]
  exact fun hzero ↦ hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero)
end IntegralElimination

/-! ### 4. Generalized Second Bernoulli Realization and Sharpness Counterexamples -/

section BernoulliRealization
/-- Rational Eisenstein-Bernoulli critical value `L^EB(ψ) = -(1 / 2) * B_{2, ψ}`. -/
noncomputable def bernoulliEisensteinLVal {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℚ M) : ℚ :=
  -(1 / 2 : ℚ) * ψ.generalizedBernoulli 2

/-- Weight-`2`, level-`N` Eisenstein eigenform critical profile over `ℚ` associated to `ψ₀`. -/
noncomputable def eisensteinBernoulliEigen (N : ℕ) (hN : 1 ≤ N) {M : ℕ} [NeZero M]
    (ψ₀ : DirichletCharacter ℚ M) : NewformHeckeEigen ℚ where
  k := 2
  two_le_k := le_rfl
  N := N
  one_le_N := hN
  heckeA := fun n ↦ ∑ d ∈ n.divisors, if d.Coprime N then (d : ℚ) else 0
  heckeA_one := by simp
  nebentypus := fun n ↦ if n.Coprime N then 1 else 0
  nebentypus_one := by simp
  nebentypus_eq_zero_of_dvd_level := by
    intro ℓ hℓ hdvd
    have hnot : ¬ ℓ.Coprime N := fun hcop ↦
      hℓ.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
    simp [hnot]
  primAlgLVal := fun χ j ↦ if j = 1 then bernoulliEisensteinLVal ψ₀ * χ 1 else 0

/-- Canonical untwisted weight-`2`, level-`N` Eisenstein eigenform profile over `ℚ`. -/
noncomputable def untwistedEisensteinEigen (N : ℕ) (hN : 1 ≤ N) : NewformHeckeEigen ℚ :=
  eisensteinBernoulliEigen N hN (1 : DirichletCharacter ℚ 1)

/-- At modulus `1`, `B_{2, 1} = 1 / 6`. -/
theorem generalizedBernoulli_two_modOne (ψ : DirichletCharacter ℚ 1) :
    ψ.generalizedBernoulli 2 = 1 / 6 := by
  simp [DirichletCharacter.generalizedBernoulli_modOne, bernoulli'_two]

/-- At modulus `1`, `bernoulliEisensteinLVal ψ = -1 / 12`. -/
theorem bernoulliEisensteinLVal_modOne (ψ : DirichletCharacter ℚ 1) :
    bernoulliEisensteinLVal ψ = -1 / 12 := by
  rw [bernoulliEisensteinLVal, generalizedBernoulli_two_modOne]
  norm_num

/-- Non-vanishing `bernoulliEisensteinLVal ψ ≠ 0` at modulus `1`. -/
theorem bernoulliEisensteinLVal_modOne_ne_zero (ψ : DirichletCharacter ℚ 1) :
    bernoulliEisensteinLVal ψ ≠ 0 := by
  rw [bernoulliEisensteinLVal_modOne]
  norm_num

private lemma poly_bernoulli_two_eval (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, _root_.bernoulli_one,
    bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
  norm_num
  ring

private lemma sum_range_rat_id (n : ℕ) :
    (∑ a ∈ Finset.range n, (a : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_range_rat_sq (n : ℕ) : (∑ a ∈ Finset.range n, (a : ℚ) ^ 2) =
      (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_zmod_eq_sum_range {p : ℕ} [NeZero p] (f : ℕ → ℚ) :
    (∑ a : ZMod p, f a.val) = ∑ i ∈ Finset.range p, f i := by
  refine Finset.sum_bij (fun (a : ZMod p) _ ↦ a.val)
    (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
    (fun _ _ _ _ hval ↦ ZMod.val_injective p hval) ?_ (fun _ _ ↦ rfl)
  intro i hi
  exact ⟨(i : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩

/-- For EVERY prime `p`, `(1 : DirichletCharacter ℚ p).generalizedBernoulli 2 = (1 - p) / 6`. -/
theorem generalizedBernoulli_two_trivial_prime {p : ℕ} [Fact p.Prime] :
    (1 : DirichletCharacter ℚ p).generalizedBernoulli 2 = (1 - (p : ℚ)) / 6 := by
  have hp : p.Prime := Fact.out
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide : 2 ≤ 2)]
  simp_rw [Nat.reduceSub, pow_one, Algebra.algebraMap_self_apply]
  have hterm : ∀ a : ZMod p,
      (1 : DirichletCharacter ℚ p) a * (Polynomial.bernoulli 2).eval ((a.val : ℚ) / p) =
        (if a.val = 0 then (0 : ℚ) else ((a.val : ℚ) / p) ^ 2 - (a.val : ℚ) / p + 1 / 6) := by
    intro a
    by_cases ha0 : a.val = 0
    · obtain rfl : a = 0 := (ZMod.val_eq_zero a).mp ha0
      rw [(1 : DirichletCharacter ℚ p).map_zero' hp.ne_one, zero_mul, ZMod.val_zero]
      simp
    · have ha : a ≠ 0 := fun h ↦ ha0 (by simp [h])
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr ha), one_mul, poly_bernoulli_two_eval]
      simp [ha0]
  have hsum_eq :
      (∑ a : ZMod p,
          (1 : DirichletCharacter ℚ p) a * (Polynomial.bernoulli 2).eval ((a.val : ℚ) / p)) =
        (∑ i ∈ Finset.range p, (((i : ℚ) / p) ^ 2 - (i : ℚ) / p + 1 / 6)) - 1 / 6 := by
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, sum_zmod_eq_sum_range (fun i ↦
      if i = 0 then (0 : ℚ) else ((i : ℚ) / p) ^ 2 - (i : ℚ) / p + 1 / 6)]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add,
      ↓reduceIte]
    have hsucc := Finset.sum_congr (s₁ := Finset.range m) rfl fun k _ ↦
      (by simp : (if k + 1 = 0 then (0 : ℚ)
        else (((k + 1 : ℕ) : ℚ) / (m + 1 : ℕ)) ^ 2 - ((k + 1 : ℕ) : ℚ) / (m + 1 : ℕ) + 1 / 6) =
        (((k + 1 : ℕ) : ℚ) / (m + 1 : ℕ)) ^ 2 - ((k + 1 : ℕ) : ℚ) / (m + 1 : ℕ) + 1 / 6)
    rw [hsucc]
    ring
  have hsplit :
      (∑ i ∈ Finset.range p, (((i : ℚ) / p) ^ 2 - (i : ℚ) / p + 1 / 6)) =
        (1 / (p : ℚ) ^ 2) * (∑ i ∈ Finset.range p, (i : ℚ) ^ 2) -
          (1 / (p : ℚ)) * (∑ i ∈ Finset.range p, (i : ℚ)) + (p : ℚ) * (1 / 6) := by
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.range p) ↦
      (by ring : ((i : ℚ) / p) ^ 2 - (i : ℚ) / p + 1 / 6 =
        (1 / (p : ℚ) ^ 2) * (i : ℚ) ^ 2 - (1 / (p : ℚ)) * (i : ℚ) + 1 / 6)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_eq, hsplit, sum_range_rat_sq, sum_range_rat_id]
  field_simp
  ring

/-- Non-vanishing `B_{2, 1_p} ≠ 0` for every prime `p`. -/
theorem generalizedBernoulli_two_trivial_prime_ne_zero {p : ℕ} [Fact p.Prime] :
    (1 : DirichletCharacter ℚ p).generalizedBernoulli 2 ≠ 0 := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [generalizedBernoulli_two_trivial_prime]
  linarith

/-- Euler-factor identity `L^EB(1_p) = (1 - p) * L^EB(1_1) = (p - 1) / 12` for every prime `p`. -/
theorem bernoulliEisensteinLVal_trivial_prime_eq_euler {p : ℕ} [Fact p.Prime] :
    bernoulliEisensteinLVal (1 : DirichletCharacter ℚ p) =
      (1 - (p : ℚ)) * bernoulliEisensteinLVal (1 : DirichletCharacter ℚ 1) ∧
      bernoulliEisensteinLVal (1 : DirichletCharacter ℚ p) = ((p : ℚ) - 1) / 12 := by
  rw [bernoulliEisensteinLVal, generalizedBernoulli_two_trivial_prime,
    bernoulliEisensteinLVal_modOne]
  exact ⟨by ring, by ring⟩

/-- Parity vanishing: for any odd Dirichlet character `ψ` (`ψ (-1) = -1`), `B_{2, ψ} = 0`. -/
theorem generalizedBernoulli_two_eq_zero_of_odd {M : ℕ} [NeZero M] {ψ : DirichletCharacter ℚ M}
    (hodd : ψ (-1) = -1) : ψ.generalizedBernoulli 2 = 0 := by
  apply DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg (Or.inl (by decide))
  simpa using hodd

/-- On `untwistedEisensteinEigen N hN`, every good prime `ℓ ∤ N` has Hecke eigenvalue `1 + ℓ`. -/
theorem untwistedEisensteinEigen_heckeA_prime_of_not_dvd {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hndvd : ¬ (ℓ ∣ N)) :
    (untwistedEisensteinEigen N hN).heckeA ℓ = 1 + (ℓ : ℚ) := by
  have hcop : ℓ.Coprime N := hℓ.coprime_iff_not_dvd.mpr hndvd
  change (∑ d ∈ ℓ.divisors, if d.Coprime N then (d : ℚ) else 0) = 1 + (ℓ : ℚ)
  rw [hℓ.divisors, Finset.sum_pair hℓ.one_lt.ne]
  simp [hcop]

/-- On `untwistedEisensteinEigen N hN`, every bad prime `ℓ ∣ N` has Hecke eigenvalue `1`. -/
theorem untwistedEisensteinEigen_heckeA_prime_of_dvd {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hdvd : ℓ ∣ N) :
    (untwistedEisensteinEigen N hN).heckeA ℓ = 1 := by
  have hnot_cop : ¬ ℓ.Coprime N := fun hcop ↦
    hℓ.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  change (∑ d ∈ ℓ.divisors, if d.Coprime N then (d : ℚ) else 0) = 1
  rw [hℓ.divisors, Finset.sum_pair hℓ.one_lt.ne]
  simp [hnot_cop]

/-- At EVERY critical integer `j` of `untwistedEisensteinEigen N hN`, `primAlgLVal χ j = -1 / 12`
whenever `χ 1 = 1`. -/
theorem untwistedEisensteinEigen_primAlgLVal_critical {N : ℕ} (hN : 1 ≤ N) {χ : ℕ → ℚ}
    (hχ1 : χ 1 = 1) {j : ℕ} (hj : IsCriticalInt (untwistedEisensteinEigen N hN).k j) :
    (untwistedEisensteinEigen N hN).primAlgLVal χ j = -1 / 12 := by
  obtain rfl : j = 1 := isCriticalInt_two_iff.mp hj
  change (if (1 : ℕ) = 1 then bernoulliEisensteinLVal (1 : DirichletCharacter ℚ 1) * χ 1 else 0) =
    -1 / 12
  simp only [↓reduceIte, bernoulliEisensteinLVal_modOne, hχ1, mul_one]

/-- Non-vanishing of `primAlgLVal` at every critical integer of `untwistedEisensteinEigen N hN`. -/
theorem untwistedEisensteinEigen_primAlgLVal_ne_zero {N : ℕ} (hN : 1 ≤ N) {χ : ℕ → ℚ}
    (hχ1 : χ 1 = 1) {j : ℕ} (hj : IsCriticalInt (untwistedEisensteinEigen N hN).k j) :
    (untwistedEisensteinEigen N hN).primAlgLVal χ j ≠ 0 := by
  rw [untwistedEisensteinEigen_primAlgLVal_critical hN hχ1 hj]
  norm_num

/-- Explicit `{p}`-depleted critical `L`-value at a bad prime `p ∣ N`: `-(p - 1) / (12 * p)`. -/
theorem untwistedEisensteinEigen_depleted_bad_prime {N : ℕ} (hN : 1 ≤ N) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ N) :
    depletedAlgLVal (untwistedEisensteinEigen N hN) (fun _ ↦ 1) {p} 1 =
      -((p : ℚ) - 1) / (12 * (p : ℚ)) := by
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [depletedAlgLVal_singleton, localTwistedEulerFactor_of_dvd_level _ _ hp hdvd 1,
    untwistedEisensteinEigen_heckeA_prime_of_dvd hN hp hdvd,
    untwistedEisensteinEigen_primAlgLVal_critical hN rfl (isCriticalInt_one le_rfl)]
  simp only [Nat.cast_one, zpow_neg, zpow_one, one_mul]
  field_simp

/-- Non-vanishing of the `{p}`-depleted critical `L`-value at every prime `p ∣ N`. -/
theorem untwistedEisensteinEigen_depleted_bad_prime_ne_zero {N : ℕ} (hN : 1 ≤ N) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ N) :
    depletedAlgLVal (untwistedEisensteinEigen N hN) (fun _ ↦ 1) {p} 1 ≠ 0 := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  rw [untwistedEisensteinEigen_depleted_bad_prime hN hp hdvd, div_ne_zero_iff]
  exact ⟨by linarith, by linarith⟩

/-- Explicit `{ℓ}`-depleted critical `L`-value at a good prime `ℓ ∤ N` when `χ 1 = 1, χ ℓ = -1`. -/
theorem untwistedEisensteinEigen_depleted_quadratic_good_prime {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hndvd : ¬ (ℓ ∣ N)) {χ : ℕ → ℚ} (hχ1 : χ 1 = 1) (hχℓ : χ ℓ = -1) :
    depletedAlgLVal (untwistedEisensteinEigen N hN) χ {ℓ} 1 = -((ℓ : ℚ) + 1) / (6 * (ℓ : ℚ)) ∧
      depletedAlgLVal (untwistedEisensteinEigen N hN) χ {ℓ} 1 ≠ 0 := by
  have hℓ_q : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓ2 : (2 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast hℓ.two_le
  have hcop : ℓ.Coprime N := hℓ.coprime_iff_not_dvd.mpr hndvd
  have hneb : (untwistedEisensteinEigen N hN).nebentypus ℓ = 1 := by
    change (if ℓ.Coprime N then (1 : ℚ) else 0) = 1
    simp [hcop]
  have hval :
      depletedAlgLVal (untwistedEisensteinEigen N hN) χ {ℓ} 1 = -((ℓ : ℚ) + 1) / (6 * (ℓ : ℚ)) := by
    rw [depletedAlgLVal_singleton, localTwistedEulerFactor,
      untwistedEisensteinEigen_heckeA_prime_of_not_dvd hN hℓ hndvd, hneb,
      untwistedEisensteinEigen_primAlgLVal_critical hN hχ1 (isCriticalInt_one le_rfl), hχℓ]
    change (1 - (1 + (ℓ : ℚ)) * (-1) * (ℓ : ℚ) ^ (-(1 : ℤ)) +
        1 * (-1) ^ 2 * (ℓ : ℚ) ^ ((2 : ℤ) - 1 - 2 * 1)) * (-1 / 12) =
      -((ℓ : ℚ) + 1) / (6 * (ℓ : ℚ))
    rw [show (2 : ℤ) - 1 - 2 * 1 = -(1 : ℤ) by norm_num, zpow_neg, zpow_one]
    field_simp
    ring
  refine ⟨hval, ?_⟩
  rw [hval, div_ne_zero_iff]
  exact ⟨by linarith, by linarith⟩
end BernoulliRealization

section SharpnessCounterexamples
/-- Sharpness witness (1a): without boundary cusp shift, `katoRightFactor 1 d 1 = 0` for all `d`. -/
@[simp] theorem katoRightFactor_one_trivial_eq_zero {R : Type u} [CommRing R] (d : ℤ) :
    katoRightFactor 1 d (1 : R) = 0 := by
  rw [katoRightFactor_one, sub_self, mul_zero]

/-- Sharpness witness (1b): without boundary cusp shift, `katoLeftFactor k (k - 1) c 1 = 0`. -/
theorem katoLeftFactor_sub_one_trivial_eq_zero {R : Type u} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (c : ℤ) : katoLeftFactor k (k - 1) c (1 : R) = 0 := by
  rw [katoLeftFactor_sub_one hk, sub_self, mul_zero]

/-- Sharpness witness (1c): at `j = 1` with `χ̄_d = 1`, `katoSmoothingFactor k 1 c d χ_c 1 = 0`. -/
@[simp] theorem katoSmoothingFactor_one_trivial_eq_zero {R : Type u} [CommRing R] (k : ℕ) (c d : ℤ)
    (chiC : R) : katoSmoothingFactor k 1 c d chiC (1 : R) = 0 := by
  rw [katoSmoothingFactor_eq_mul, katoRightFactor_one_trivial_eq_zero, mul_zero]

/-- Sharpness witness (1d): at `j = k - 1` (`1 ≤ k`) with `χ_c = 1`, `katoSmoothingFactor = 0`. -/
theorem katoSmoothingFactor_sub_one_trivial_eq_zero {R : Type u} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (c d : ℤ) (chiBarD : R) : katoSmoothingFactor k (k - 1) c d (1 : R) chiBarD = 0 := by
  rw [katoSmoothingFactor_eq_mul, katoLeftFactor_sub_one_trivial_eq_zero hk, zero_mul]

/-- Sharpness witness (1e): at `j = 1` for `χ = 1`, `smoothedAlgZetaVal` vanishes identically. -/
theorem smoothedAlgZetaVal_one_trivial_eq_zero {E : Type u} [Field E] (P : NewformHeckeEigen E)
    (S : Finset ℕ) (c d : ℕ) : smoothedAlgZetaVal P (fun _ ↦ 1) (fun _ ↦ 1) S c d 1 = 0 := by
  rw [smoothedAlgZetaVal, katoSmoothingFactor_one_trivial_eq_zero, zero_mul]

/-- Sharpness on `untwistedEisensteinEigen`: `L_∅^alg ≠ 0`, yet uncorrected `Z_{c, d} = 0`. -/
theorem untwistedEisensteinEigen_uncorrected_smoothed_zero_despite_lval_nonzero {N : ℕ}
    (hN : 1 ≤ N) (c d : ℕ) :
    depletedAlgLVal (untwistedEisensteinEigen N hN) (fun _ ↦ 1) ∅ 1 ≠ 0 ∧
      smoothedAlgZetaVal (untwistedEisensteinEigen N hN) (fun _ ↦ 1) (fun _ ↦ 1) ∅ c d 1 = 0 := by
  refine ⟨?_, smoothedAlgZetaVal_one_trivial_eq_zero _ ∅ c d⟩
  rw [depletedAlgLVal_empty]
  exact untwistedEisensteinEigen_primAlgLVal_ne_zero hN rfl (isCriticalInt_one le_rfl)

/-- Sharpness witness (3a): at any good prime `ℓ ∤ N` with `χ = 1`, `E_ℓ(E_{2, N}, 1, 1) = 0`. -/
theorem untwistedEisensteinEigen_good_prime_euler_zero {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hndvd : ¬ (ℓ ∣ N)) :
    localTwistedEulerFactor (untwistedEisensteinEigen N hN) (fun _ ↦ 1) ℓ 1 = 0 := by
  have hℓ_q : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hcop : ℓ.Coprime N := hℓ.coprime_iff_not_dvd.mpr hndvd
  have hneb : (untwistedEisensteinEigen N hN).nebentypus ℓ = 1 := by
    change (if ℓ.Coprime N then (1 : ℚ) else 0) = 1
    simp [hcop]
  rw [localTwistedEulerFactor, untwistedEisensteinEigen_heckeA_prime_of_not_dvd hN hℓ hndvd, hneb]
  change 1 - (1 + (ℓ : ℚ)) * 1 * (ℓ : ℚ) ^ (-(1 : ℤ)) +
      1 * 1 ^ 2 * (ℓ : ℚ) ^ ((2 : ℤ) - 1 - 2 * 1) = 0
  rw [show (2 : ℤ) - 1 - 2 * 1 = -(1 : ℤ) by norm_num, zpow_neg, zpow_one]
  field_simp
  ring

/-- Sharpness witness (3b): `primAlgLVal ≠ 0`, yet `depletedAlgLVal ... {ℓ} 1 = 0` for `ℓ ∤ N`. -/
theorem untwistedEisensteinEigen_good_prime_depleted_zero {N : ℕ} (hN : 1 ≤ N) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hndvd : ¬ (ℓ ∣ N)) :
    (untwistedEisensteinEigen N hN).primAlgLVal (fun _ ↦ 1) 1 ≠ 0 ∧
      depletedAlgLVal (untwistedEisensteinEigen N hN) (fun _ ↦ 1) {ℓ} 1 = 0 := by
  refine ⟨untwistedEisensteinEigen_primAlgLVal_ne_zero hN rfl (isCriticalInt_one le_rfl), ?_⟩
  rw [depletedAlgLVal_singleton, untwistedEisensteinEigen_good_prime_euler_zero hN hℓ hndvd,
    zero_mul]

/-- Sharpness witness (4a): for ALL `c : ℤ`, `(2 : ℤ) ∣ (c^2 - c)`. -/
theorem two_dvd_katoBoundaryLeftFactor_int (c : ℤ) :
    (2 : ℤ) ∣ katoBoundaryLeftFactor (R := ℤ) c := by
  rw [katoBoundaryLeftFactor, Int.cast_id]
  rcases Int.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

/-- Sharpness witness (4b): for ALL `c, d : ℤ`, `(4 : ℤ) ∣ katoBoundarySmoothingFactor c d`. -/
theorem four_dvd_katoBoundarySmoothingFactor_int (c d : ℤ) :
    (4 : ℤ) ∣ katoBoundarySmoothingFactor (R := ℤ) c d := by
  rcases two_dvd_katoBoundaryLeftFactor_int c with ⟨u, hu⟩
  rcases two_dvd_katoBoundaryLeftFactor_int d with ⟨v, hv⟩
  change (4 : ℤ) ∣ katoBoundaryLeftFactor (R := ℤ) c * katoBoundaryLeftFactor (R := ℤ) d
  rw [hu, hv]
  exact ⟨u * v, by ring⟩

/-- Sharpness witness (4c): `|c| ≥ 2` is sharp (`katoBoundarySmoothingFactor 0 d = 0`). -/
@[simp] theorem katoBoundarySmoothingFactor_zero_left {R : Type u} [CommRing R] (d : ℤ) :
    katoBoundarySmoothingFactor (R := R) 0 d = 0 := by
  simp [katoBoundarySmoothingFactor]

/-- Sharpness witness (4d): `|c| ≥ 2` is sharp (`katoBoundarySmoothingFactor 1 d = 0`). -/
@[simp] theorem katoBoundarySmoothingFactor_one_left {R : Type u} [CommRing R] (d : ℤ) :
    katoBoundarySmoothingFactor (R := R) 1 d = 0 := by
  simp [katoBoundarySmoothingFactor]
end SharpnessCounterexamples

end NumberTheory.IwasawaTheory.KatoZeta
