/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import TauCeti.FieldTheory.FunctionField.Different.Radical
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Kummer Function Fields, Weierstrass Gaps, and Pure-Gap Criteria

Let `k` be a field and let `F = k(x, y)` be the Kummer algebraic function field over `k(x)`
defined by `y ^ m = ∏_{i = 1}^r (x - α_i) ^ {λ_i}` with distinct `α_1, ..., α_r ∈ k` and
`m ≥ 1` invertible in `k`. This module constructs `F` as `AdjoinRoot (X ^ m - C u)` over
`RatFunc k` and establishes:

* Exact valuations of the radicand `u` at `P_∞` and at all finite places of `k(x)`.
* Irreducibility criteria over `k(x)`, exactness of the constant field `k`, and Stichtenoth's
  genus formula `2 g = m (r - 1) + 2 - ∑_{i = 0}^r gcd(m, λ_i)`.
* Unique totally ramified places `Q_0, Q_1, ..., Q_r` over `P_∞, P_1, ..., P_r` whenever
  `gcd(m, λ_i) = 1`, together with the non-gap property `k₀ * m ∉ G(Q_i)`.
* Explicit `k`-linear decomposition of Riemann–Roch spaces `ℒ(D)` for divisors `D` supported
  on totally ramified places, yielding the Bartoli–Masuda–Montanucci–Quoos (2018) dimension-jump
  criterion and the Hu–Yang (2018) single-point Weierstrass gap characterization.
* Concrete non-vacuity witnesses for `y ^ 3 = x (x - 1)` over `ℚ`.

## Main declarations

* `KummerFunctionField.radicand`, `KummerFunctionField.extMult`,
  `KummerFunctionField.basePlace`, `KummerFunctionField.equationPolynomial`,
  `KummerFunctionField.FunctionField`, `KummerFunctionField.genX`,
  `KummerFunctionField.genY`: defining data and coordinates of the Kummer function field.
* `KummerFunctionField.irreducible_equationPolynomial_of_exists_gcd_eq_one`,
  `KummerFunctionField.irreducible_equationPolynomial_of_isPrimitiveRoot`: irreducibility over
  `RatFunc k` (Stichtenoth, Proposition 3.7.3).
* `KummerFunctionField.two_mul_genus_eq`, `KummerFunctionField.two_mul_genus_eq_of_const_mult`,
  `KummerFunctionField.genus_eq_of_const_mult`: Stichtenoth's genus formula (Proposition 3.7.3 /
  Corollary 3.7.4).
* `KummerFunctionField.ramifiedPlace`, `KummerFunctionField.isPoleNumber_mul_ramifiedPlace`,
  `KummerFunctionField.not_isGap_mul_ramifiedPlace`: unique totally ramified places and pole
  multiples of `m`.
* `KummerFunctionField.ramifiedDivisor`, `KummerFunctionField.ramifiedDivisor_update_sub_one`,
  `KummerFunctionField.downstairsDivisor`, `KummerFunctionField.riemannRochSpaceRamifiedEquiv`,
  `KummerFunctionField.dim_ramifiedDivisor`: Riemann–Roch decomposition over `RatFunc k`.
* `KummerFunctionField.witnessRoots`, `KummerFunctionField.witnessMult`,
  `KummerFunctionField.witness_irreducible`, `KummerFunctionField.witness_genus`: concrete
  non-vacuity witnesses for `y ^ 3 = x (x - 1)` over `ℚ`.
-/

public section

namespace KummerFunctionField

open _root_.Polynomial
open scoped _root_.IntermediateField
open TauCeti TauCeti.AlgebraicGeometry

section Data

variable {k : Type*} [Field k] {r : ℕ}

/-- The rational-function radicand `∏ i : Fin r, (X - α_i) ^ λ_i` in `RatFunc k`. -/
@[expose] noncomputable def radicand (α : Fin r → k) (lam : Fin r → ℤ) : RatFunc k :=
  ∏ i : Fin r, (RatFunc.X - RatFunc.C (α i)) ^ (lam i)

theorem radicand_def (α : Fin r → k) (lam : Fin r → ℤ) :
    radicand α lam = ∏ i : Fin r, (RatFunc.X - RatFunc.C (α i)) ^ (lam i) :=
  rfl

theorem radicand_ne_zero (α : Fin r → k) (lam : Fin r → ℤ) :
    radicand α lam ≠ 0 := by
  rw [radicand_def]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    zpow_ne_zero _ (TauCeti.RatFunc.X_sub_C_ne_zero (α i))

/-- Extended multiplicity tuple `(- ∑ i, λ_i, λ_0, ..., λ_{r-1})` indexed by `Fin (r + 1)`,
recording the valuation orders of `radicand α lam` at `P_∞` (index `0`) and `P_{α_i}`
(index `i.succ`). -/
@[expose] def extMult (lam : Fin r → ℤ) : Fin (r + 1) → ℤ :=
  Fin.cons (- ∑ i : Fin r, lam i) lam

@[simp]
theorem extMult_zero (lam : Fin r → ℤ) :
    extMult lam 0 = - ∑ i : Fin r, lam i :=
  rfl

@[simp]
theorem extMult_succ (lam : Fin r → ℤ) (i : Fin r) :
    extMult lam i.succ = lam i :=
  rfl

theorem sum_extMult_eq_zero (lam : Fin r → ℤ) :
    ∑ i : Fin (r + 1), extMult lam i = 0 := by
  rw [Fin.sum_univ_succ]
  simp

/-- The `(r + 1)`-tuple of degree-one places `(P_∞, P_{α_0}, ..., P_{α_{r-1}})` of `RatFunc k`. -/
@[expose] noncomputable def basePlace (α : Fin r → k) : Fin (r + 1) → Place k (RatFunc k) :=
  Fin.cons (Place.infty k) fun i ↦ Place.adicOfIrreducible (irreducible_X_sub_C (α i))

@[simp]
theorem basePlace_zero (α : Fin r → k) :
    basePlace α 0 = Place.infty k :=
  rfl

@[simp]
theorem basePlace_succ (α : Fin r → k) (i : Fin r) :
    basePlace α i.succ = Place.adicOfIrreducible (irreducible_X_sub_C (α i)) :=
  rfl

theorem basePlace_injective {α : Fin r → k} (hα : Function.Injective α) :
    Function.Injective (basePlace α) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j' =>
      exfalso
      rw [basePlace_zero, basePlace_succ] at hij
      exact Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C (α j')) hij.symm
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      exfalso
      rw [basePlace_zero, basePlace_succ] at hij
      exact Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C (α i')) hij
    | succ j' =>
      congr 1
      rw [basePlace_succ, basePlace_succ] at hij
      exact hα (Place.adicOfIrreducible_X_sub_C_injective hij)

@[simp]
theorem degree_basePlace (α : Fin r → k) (i : Fin (r + 1)) :
    (basePlace α i).degree = 1 := by
  cases i using Fin.cases with
  | zero =>
    rw [basePlace_zero]
    exact Place.degree_infty k
  | succ j =>
    rw [basePlace_succ]
    exact Place.degree_adicOfIrreducible_X_sub_C (α j)

private theorem ord_infty_X_sub_C (a : k) :
    (Place.infty k).ord (RatFunc.X - RatFunc.C a) = -1 := by
  have h1 : (RatFunc.X - RatFunc.C a : RatFunc k) = algebraMap k[X] (RatFunc k) (X - C a) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h1, Place.ord_infty, RatFunc.intDegree_polynomial]
  simp

theorem ord_basePlace_radicand {α : Fin r → k} (hα : Function.Injective α)
    (lam : Fin r → ℤ) (i : Fin (r + 1)) :
    (basePlace α i).ord (radicand α lam) = extMult lam i := by
  rw [radicand_def, Place.ord_prod]
  · cases i using Fin.cases with
    | zero =>
      simp only [basePlace_zero, extMult_zero, Place.ord_zpow, ord_infty_X_sub_C,
        mul_neg_one, Finset.sum_neg_distrib]
    | succ j =>
      simp only [basePlace_succ, extMult_succ, Place.ord_zpow]
      rw [Finset.sum_eq_single j]
      · simp [Place.ord_adicOfIrreducible_X_sub_C_self]
      · intro j' _ hj'
        have hne : Place.adicOfIrreducible (irreducible_X_sub_C (α j)) ≠
            Place.adicOfIrreducible (irreducible_X_sub_C (α j')) := fun h ↦
          hj' (hα (Place.adicOfIrreducible_X_sub_C_injective h.symm))
        rw [Place.ord_X_sub_C_eq_zero_of_ne (α j') hne
          (Place.adicOfIrreducible_ne_infty _), mul_zero]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
  · intro j _
    exact zpow_ne_zero _ (TauCeti.RatFunc.X_sub_C_ne_zero (α j))

theorem ord_radicand_eq_zero_of_forall_ne (α : Fin r → k) (lam : Fin r → ℤ)
    {P : Place k (RatFunc k)} (hP : ∀ i : Fin (r + 1), P ≠ basePlace α i) :
    P.ord (radicand α lam) = 0 := by
  rw [radicand_def, Place.ord_prod]
  · apply Finset.sum_eq_zero
    intro j _
    rw [Place.ord_zpow, Place.ord_X_sub_C_eq_zero_of_ne (α j) (hP j.succ) (hP 0), mul_zero]
  · intro j _
    exact zpow_ne_zero _ (TauCeti.RatFunc.X_sub_C_ne_zero (α j))

/-- The defining Kummer polynomial `Y ^ m - radicand α lam` over `RatFunc k`. -/
@[expose] noncomputable def equationPolynomial (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ) :
    (RatFunc k)[X] :=
  X ^ m - C (radicand α lam)

theorem equationPolynomial_def (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ) :
    equationPolynomial m α lam = X ^ m - C (radicand α lam) :=
  rfl

@[simp]
theorem natDegree_equationPolynomial (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ) :
    (equationPolynomial m α lam).natDegree = m := by
  rw [equationPolynomial_def, natDegree_X_pow_sub_C]

theorem equationPolynomial_monic {m : ℕ} (hm : m ≠ 0) (α : Fin r → k) (lam : Fin r → ℤ) :
    (equationPolynomial m α lam).Monic := by
  rw [equationPolynomial_def]
  exact monic_X_pow_sub_C _ hm

theorem equationPolynomial_ne_zero {m : ℕ} (hm : m ≠ 0) (α : Fin r → k) (lam : Fin r → ℤ) :
    equationPolynomial m α lam ≠ 0 :=
  (equationPolynomial_monic hm α lam).ne_zero

/-- The Kummer algebraic function field `k(x)[Y] / (Y ^ m - radicand α lam)`. -/
abbrev FunctionField (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ) :=
  AdjoinRoot (equationPolynomial m α lam)

/-- The canonical rational coordinate `x` in `FunctionField m α lam`. -/
@[expose] noncomputable def genX (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ) :
    FunctionField m α lam :=
  algebraMap (RatFunc k) _ RatFunc.X

theorem genX_def (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ) :
    genX m α lam = algebraMap (RatFunc k) _ RatFunc.X :=
  rfl

/-- The canonical radical coordinate `y` in `FunctionField m α lam`. -/
@[expose] noncomputable def genY (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ) :
    FunctionField m α lam :=
  AdjoinRoot.root (equationPolynomial m α lam)

theorem genY_def (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ) :
    genY m α lam = AdjoinRoot.root (equationPolynomial m α lam) :=
  rfl

theorem genY_pow_eq_radicand (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ) :
    (genY m α lam) ^ m = algebraMap (RatFunc k) _ (radicand α lam) := by
  have hroot : aeval (genY m α lam) (equationPolynomial m α lam) = 0 := by
    rw [genY_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  change aeval (genY m α lam) (X ^ m - C (radicand α lam)) = 0 at hroot
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hroot
  exact hroot

end Data

section Genus

variable {k : Type*} [Field k] {r : ℕ}

/-- Irreducibility of `Y ^ m - radicand α lam` over `RatFunc k` whenever at least one place
`P_0, P_1, ..., P_r` has valuation order coprime to `m`. -/
theorem irreducible_equationPolynomial_of_exists_gcd_eq_one {m : ℕ} (hm : m ≠ 0)
    {α : Fin r → k} (hα : Function.Injective α) (lam : Fin r → ℤ)
    (hcop : ∃ i : Fin (r + 1), Int.gcd m (extMult lam i) = 1) :
    Irreducible (equationPolynomial m α lam) := by
  rcases hcop with ⟨i, hi⟩
  rw [equationPolynomial_def]
  refine Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one (basePlace α i).valuation hm ?_
  rw [Place.ord_valuation, ord_basePlace_radicand hα]
  exact hi

/-- Stichtenoth's irreducibility criterion (Proposition 3.7.3): when `k` contains a primitive
`m`-th root of unity and for every prime `p ∣ m` not all `λ_i` are divisible by `p`,
`Y ^ m - radicand α lam` is irreducible over `RatFunc k`. -/
theorem irreducible_equationPolynomial_of_isPrimitiveRoot {m : ℕ} (hm : m ≠ 0) {ζ : k}
    (hζ : IsPrimitiveRoot ζ m) {α : Fin r → k} (hα : Function.Injective α) (lam : Fin r → ℤ)
    (hlam : ∀ p : ℕ, p.Prime → p ∣ m → ¬ ∀ i : Fin r, (p : ℤ) ∣ lam i) :
    Irreducible (equationPolynomial m α lam) := by
  have : NeZero m := ⟨hm⟩
  rw [equationPolynomial_def]
  have hζ' : IsPrimitiveRoot (algebraMap k (RatFunc k) ζ) m :=
    hζ.map_of_injective (RingHom.injective _)
  refine TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ' ?_
  intro p hp hpm c hc
  apply hlam p hp hpm
  intro i
  have hord := congrArg (basePlace α i.succ).ord hc
  rw [Place.ord_pow, ord_basePlace_radicand hα, extMult_succ] at hord
  exact ⟨(basePlace α i.succ).ord c, hord.symm⟩

/-- `Fact` wrapper for `irreducible_equationPolynomial_of_exists_gcd_eq_one`. -/
theorem fact_irreducible_of_exists_gcd_eq_one {m : ℕ} (hm : m ≠ 0)
    {α : Fin r → k} (hα : Function.Injective α) (lam : Fin r → ℤ)
    (hcop : ∃ i : Fin (r + 1), Int.gcd m (extMult lam i) = 1) :
    Fact (Irreducible (equationPolynomial m α lam)) :=
  ⟨irreducible_equationPolynomial_of_exists_gcd_eq_one hm hα lam hcop⟩

theorem adjoin_genY_eq_top (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))] :
    (RatFunc k)⟮genY m α lam⟯ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  induction z using AdjoinRoot.induction_on with
  | ih q =>
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    exact Subalgebra.mul_mem _ (IntermediateField.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self _ _) _)

theorem finrank_eq {m : ℕ} (hm : m ≠ 0) (α : Fin r → k) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))] :
    Module.finrank (RatFunc k) (FunctionField m α lam) = m := by
  rw [(AdjoinRoot.powerBasis' (equationPolynomial_monic hm α lam)).finrank,
    AdjoinRoot.powerBasis'_dim, natDegree_equationPolynomial m α lam]

instance instFiniteDimensionalRatFunc {m : ℕ} [Fact (0 < m)] (α : Fin r → k) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))] :
    FiniteDimensional (RatFunc k) (FunctionField m α lam) :=
  (AdjoinRoot.powerBasis' (equationPolynomial_monic (Fact.out : 0 < m).ne' α lam)).finite

theorem isSeparable_ratFunc {m : ℕ} (hm : (m : k) ≠ 0) (α : Fin r → k) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))] :
    Algebra.IsSeparable (RatFunc k) (FunctionField m α lam) := by
  have hm' : (m : RatFunc k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (RatFunc k))]
    exact fun h ↦ hm ((algebraMap k (RatFunc k)).injective (h.trans (map_zero _).symm))
  exact TauCeti.isSeparable_of_pow_eq_of_adjoin_eq_top hm'
    (genY_pow_eq_radicand m α lam) (adjoin_genY_eq_top m α lam)

theorem isFunctionField {m : ℕ} [Fact (0 < m)] (α : Fin r → k) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))] :
    IsFunctionField k (FunctionField m α lam) :=
  (IsFunctionField.ratFunc k).finite_extension

theorem genY_ne_zero {m : ℕ} [Fact (0 < m)] (α : Fin r → k) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))] :
    genY m α lam ≠ 0 := by
  intro h
  have hpow := genY_pow_eq_radicand m α lam
  rw [h, zero_pow (Fact.out : 0 < m).ne',
    ← map_zero (algebraMap (RatFunc k) (FunctionField m α lam))] at hpow
  exact radicand_ne_zero α lam
    ((algebraMap (RatFunc k) (FunctionField m α lam)).injective hpow.symm)

theorem isIntegrallyClosedIn_of_exists_gcd_eq_one {m : ℕ} (hm : (m : k) ≠ 0)
    {α : Fin r → k} (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (hcop : ∃ i : Fin (r + 1), Int.gcd m (extMult lam i) = 1) :
    IsIntegrallyClosedIn k (FunctionField m α lam) := by
  rcases hcop with ⟨i, hi⟩
  refine TauCeti.isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one
    (IsFunctionField.ratFunc k) inferInstance (adjoin_genY_eq_top m α lam)
    (genY_pow_eq_radicand m α lam) hm (basePlace α i) ?_
  rw [ord_basePlace_radicand hα]
  exact hi

/-- Stichtenoth's genus formula (Proposition 3.7.3) for a Kummer function field
`y ^ m = ∏_{i = 1}^r (x - α_i) ^ {λ_i}` with `m` invertible in `k` and at least one
totally ramified place `P_i` (`gcd(m, λ_i) = 1`):
`2 g = m (r - 1) + 2 - ∑_{i = 0}^r gcd(m, λ_i)`. -/
theorem two_mul_genus_eq {m : ℕ} (hm : (m : k) ≠ 0)
    {α : Fin r → k} (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (hcop : ∃ i : Fin (r + 1), Int.gcd m (extMult lam i) = 1) :
    2 * (TauCeti.genus k (FunctionField m α lam) : ℤ) =
      (m : ℤ) * ((r : ℤ) - 1) + 2 - ∑ i : Fin (r + 1), (Int.gcd m (extMult lam i) : ℤ) := by
  classical
  rcases hcop with ⟨i₀, hi₀⟩
  let S : Finset (Place k (RatFunc k)) := Finset.univ.image (basePlace α)
  have hS : ∀ Q ∉ S, (m : ℤ) ∣ Q.ord (radicand α lam) := by
    intro Q hQ
    rw [ord_radicand_eq_zero_of_forall_ne]
    · exact dvd_zero _
    · intro i hQi
      exact hQ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hQi.symm⟩)
  have hgcd₀ : Int.gcd m ((basePlace α i₀).ord (radicand α lam)) = 1 := by
    rw [ord_basePlace_radicand hα]
    exact hi₀
  have hgen := TauCeti.two_mul_genus_eq_of_pow_eq_of_gcd_ord_eq_one_ratFunc
    (adjoin_genY_eq_top m α lam) (genY_pow_eq_radicand m α lam) hm S hS
    (basePlace α i₀) hgcd₀
  have hsum : ∑ P ∈ S, ((m : ℤ) - (Int.gcd m (P.ord (radicand α lam)) : ℤ)) * (P.degree : ℤ) =
      ((r : ℤ) + 1) * (m : ℤ) - ∑ i : Fin (r + 1), (Int.gcd m (extMult lam i) : ℤ) := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ basePlace_injective hα hij)]
    simp only [degree_basePlace, Nat.cast_one, mul_one, ord_basePlace_radicand hα,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hgen, hsum]
  ring

/-- Specialized genus formula (Stichtenoth, Corollary 3.7.4) when all finite multiplicities equal
`lam₀` and `gcd(m, r * lam₀) = 1`: `2 g = (r - 1) * (m - 1)`. -/
theorem two_mul_genus_eq_of_const_mult {m : ℕ} [Fact (0 < m)] (hm : (m : k) ≠ 0)
    {α : Fin r → k} (hα : Function.Injective α) {lam₀ : ℤ} {lam : Fin r → ℤ}
    (hlam : ∀ i : Fin r, lam i = lam₀) (hcop : Int.gcd m ((r : ℤ) * lam₀) = 1)
    [Fact (Irreducible (equationPolynomial m α lam))] :
    2 * TauCeti.genus k (FunctionField m α lam) = (r - 1) * (m - 1) := by
  have hext0 : extMult lam 0 = -((r : ℤ) * lam₀) := by
    simp [extMult_zero, hlam]
  have hgcd0 : Int.gcd m (extMult lam 0) = 1 := by
    rw [hext0, Int.gcd_neg]
    exact hcop
  have hgcd_succ : ∀ i : Fin r, Int.gcd m (extMult lam i.succ) = 1 := by
    intro i
    rw [extMult_succ, hlam i]
    have hdvd : Int.gcd m lam₀ ∣ Int.gcd m ((r : ℤ) * lam₀) :=
      Int.dvd_gcd (Int.gcd_dvd_left (m : ℤ) lam₀)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (m : ℤ) lam₀) (r : ℤ))
    rw [hcop] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  have h2g := two_mul_genus_eq hm hα lam ⟨0, hgcd0⟩
  have hsum : ∑ i : Fin (r + 1), (Int.gcd m (extMult lam i) : ℤ) = (r : ℤ) + 1 := by
    rw [Fin.sum_univ_succ]
    simp only [hgcd0, hgcd_succ, Nat.cast_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [hsum] at h2g
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt Fact.out
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp at hcop
    subst m
    simp at h2g
    omega
  · zify [hr, hm1] at h2g ⊢
    linarith

/-- Genus formula `g = (r - 1) * (m - 1) / 2` when `lam i = lam₀` and `gcd(m, r * lam₀) = 1`. -/
theorem genus_eq_of_const_mult {m : ℕ} [Fact (0 < m)] (hm : (m : k) ≠ 0)
    {α : Fin r → k} (hα : Function.Injective α) {lam₀ : ℤ} {lam : Fin r → ℤ}
    (hlam : ∀ i : Fin r, lam i = lam₀) (hcop : Int.gcd m ((r : ℤ) * lam₀) = 1)
    [Fact (Irreducible (equationPolynomial m α lam))] :
    TauCeti.genus k (FunctionField m α lam) = (r - 1) * (m - 1) / 2 := by
  have h := two_mul_genus_eq_of_const_mult hm hα hlam hcop
  omega

end Genus

section RamifiedPlaces

variable {k : Type*} [Field k] {r : ℕ}

/-- Whenever `gcd(m, extMult lam i) = 1`, there is a unique place of `FunctionField m α lam`
lying over `basePlace α i`. -/
theorem existsUnique_place_restrict_eq {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1) :
    ∃! Q : Place k (FunctionField m α lam), Q.restrict k (RatFunc k) = basePlace α i := by
  have hm : m ≠ 0 := (Fact.out : 0 < m).ne'
  obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional
    (IsFunctionField.ratFunc k) (isFunctionField (m := m) α lam) (basePlace α i)
  dsimp only at hQ
  refine ⟨Q, hQ, fun Q' hQ' ↦ ?_⟩
  dsimp only at hQ'
  have htot : Place.IsTotallyRamified (RatFunc k) Q := by
    refine Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one (k := k) (F := RatFunc k)
      (finrank_eq hm α lam) (genY_pow_eq_radicand m α lam) hm ?_
    rw [hQ, ord_basePlace_radicand hα]
    exact hi
  exact Place.eq_of_isTotallyRamified (k := k) (F := RatFunc k) htot (hQ'.trans hQ.symm)

/-- The unique totally ramified place `Q_i` of `FunctionField m α lam` lying over `basePlace α i`
when `gcd(m, extMult lam i) = 1`. -/
noncomputable def ramifiedPlace {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1) :
    Place k (FunctionField m α lam) :=
  Classical.choose (existsUnique_place_restrict_eq hα lam hi)

@[simp]
theorem restrict_ramifiedPlace {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1) :
    (ramifiedPlace hα lam hi).restrict k (RatFunc k) = basePlace α i :=
  (Classical.choose_spec (existsUnique_place_restrict_eq hα lam hi)).1

theorem eq_ramifiedPlace_iff {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1)
    {Q : Place k (FunctionField m α lam)} :
    Q = ramifiedPlace hα lam hi ↔ Q.restrict k (RatFunc k) = basePlace α i := by
  constructor
  · rintro rfl
    exact restrict_ramifiedPlace hα lam hi
  · intro hQ
    exact (Classical.choose_spec (existsUnique_place_restrict_eq hα lam hi)).2 Q hQ

theorem isTotallyRamified_ramifiedPlace {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1) :
    Place.IsTotallyRamified (RatFunc k) (ramifiedPlace hα lam hi) := by
  have hm : m ≠ 0 := (Fact.out : 0 < m).ne'
  refine Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one (k := k) (F := RatFunc k)
    (finrank_eq hm α lam) (genY_pow_eq_radicand m α lam) hm ?_
  rw [restrict_ramifiedPlace, ord_basePlace_radicand hα]
  exact hi

@[simp]
theorem ramificationIdx_ramifiedPlace {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1) :
    Place.ramificationIdx (RatFunc k) (ramifiedPlace hα lam hi) = m := by
  have hm : m ≠ 0 := (Fact.out : 0 < m).ne'
  rw [(Place.isTotallyRamified_iff (RatFunc k)).mp (isTotallyRamified_ramifiedPlace hα lam hi),
    finrank_eq hm α lam]

@[simp]
theorem degree_ramifiedPlace {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1) :
    (ramifiedPlace hα lam hi).degree = 1 := by
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := k) (F := RatFunc k),
    restrict_ramifiedPlace, degree_basePlace,
    Place.relativeDegree_eq_one_of_isTotallyRamified (k := k) (F := RatFunc k)
      (isTotallyRamified_ramifiedPlace hα lam hi),
    mul_one]

theorem ramifiedPlace_ne_of_ne {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i j : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1)
    (hj : Int.gcd m (extMult lam j) = 1) (hij : i ≠ j) :
    ramifiedPlace hα lam hi ≠ ramifiedPlace hα lam hj := by
  intro h
  apply hij
  apply basePlace_injective hα
  rw [← restrict_ramifiedPlace hα lam hi, ← restrict_ramifiedPlace hα lam hj, h]

theorem ord_ramifiedPlace_genY {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1) :
    (ramifiedPlace hα lam hi).ord (genY m α lam) = extMult lam i := by
  have hm : m ≠ 0 := (Fact.out : 0 < m).ne'
  rw [Place.ord_eq_of_pow_eq_of_gcd_ord_eq_one (k := k) (F := RatFunc k)
    (finrank_eq hm α lam) (genY_pow_eq_radicand m α lam) hm]
  · rw [restrict_ramifiedPlace, ord_basePlace_radicand hα]
  · rw [restrict_ramifiedPlace, ord_basePlace_radicand hα]
    exact hi

/-- Every multiple `k₀ * m` is a Weierstrass pole number at every totally ramified place
`Q_i = ramifiedPlace hα lam hi`. -/
theorem isPoleNumber_mul_ramifiedPlace {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1) (k₀ : ℕ) :
    (ramifiedPlace hα lam hi).IsPoleNumber (k₀ * m) := by
  rw [Place.isPoleNumber_iff]
  cases i using Fin.cases with
  | zero =>
    refine ⟨(genX m α lam) ^ k₀, ?_, ?_, ?_⟩
    · refine pow_ne_zero _ ?_
      rw [genX_def, ← map_zero (algebraMap (RatFunc k) (FunctionField m α lam))]
      exact fun h ↦ RatFunc.X_ne_zero
        ((algebraMap (RatFunc k) (FunctionField m α lam)).injective h)
    · rw [Place.ord_pow, genX_def, Place.ord_algebraMap_restrict (k := k) (F := RatFunc k),
        ramificationIdx_ramifiedPlace, restrict_ramifiedPlace, basePlace_zero,
        ← RatFunc.algebraMap_X, Place.ord_infty, RatFunc.intDegree_polynomial]
      simp
    · intro Q hQ
      rw [Place.ord_pow, genX_def, Place.ord_algebraMap_restrict (k := k) (F := RatFunc k)]
      have hne : Q.restrict k (RatFunc k) ≠ Place.infty k := fun h ↦
        hQ ((eq_ramifiedPlace_iff hα lam hi).mpr h)
      have hmem : (RatFunc.X : RatFunc k) ∈ (Q.restrict k (RatFunc k)).integers := by
        by_contra hnot
        exact hne (Place.X_notMem_integers_iff_eq_infty.mp hnot)
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) ((Place.mem_integers_iff_ord_nonneg _).mp hmem))
  | succ j =>
    let f : RatFunc k := (RatFunc.X - RatFunc.C (α j))⁻¹
    have hf0 : f ≠ 0 := inv_ne_zero (TauCeti.RatFunc.X_sub_C_ne_zero (α j))
    refine ⟨(algebraMap (RatFunc k) (FunctionField m α lam) f) ^ k₀, ?_, ?_, ?_⟩
    · refine pow_ne_zero _ ?_
      rw [← map_zero (algebraMap (RatFunc k) (FunctionField m α lam))]
      exact fun h ↦ hf0 ((algebraMap (RatFunc k) (FunctionField m α lam)).injective h)
    · rw [Place.ord_pow, Place.ord_algebraMap_restrict (k := k) (F := RatFunc k),
        ramificationIdx_ramifiedPlace, restrict_ramifiedPlace, basePlace_succ]
      simp only [f, Place.ord_inv, Place.ord_adicOfIrreducible_X_sub_C_self]
      push_cast
      ring
    · intro Q hQ
      rw [Place.ord_pow, Place.ord_algebraMap_restrict (k := k) (F := RatFunc k)]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      have hne : Q.restrict k (RatFunc k) ≠ basePlace α j.succ := fun h ↦
        hQ ((eq_ramifiedPlace_iff hα lam hi).mpr h)
      by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
      · simp only [f, hinf, Place.ord_inv, ord_infty_X_sub_C]
        norm_num
      · simp only [f, Place.ord_inv]
        rw [Place.ord_X_sub_C_eq_zero_of_ne (α j) hne hinf, neg_zero, mul_zero]

/-- No multiple `k₀ * m` is a Weierstrass gap at `ramifiedPlace hα lam hi`. -/
theorem not_isGap_mul_ramifiedPlace {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1) (k₀ : ℕ) :
    ¬ (ramifiedPlace hα lam hi).IsGap (k₀ * m) :=
  (Place.isGap_iff_not_isPoleNumber _ _).not.mpr
    (not_not.mpr (isPoleNumber_mul_ramifiedPlace hα lam hi k₀))

end RamifiedPlaces

section RiemannRochDecomposition

variable {k : Type*} [Field k] {r : ℕ}

/-- The divisor `∑_{gcd(m, λ_i) = 1} d_i Q_i` on `FunctionField m α lam` supported on the
totally ramified places. -/
@[expose] noncomputable def ramifiedDivisor {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (d : Fin (r + 1) → ℤ) : Divisor k (FunctionField m α lam) :=
  by
    classical
    exact ∑ i : Fin (r + 1),
      if hi : Int.gcd m (extMult lam i) = 1 then
        d i • WeilDivisor.ofPoint (ramifiedPlace hα lam hi)
      else 0

theorem ramifiedDivisor_def {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (d : Fin (r + 1) → ℤ) :
    ramifiedDivisor hα lam d =
      ∑ i : Fin (r + 1),
        if hi : Int.gcd m (extMult lam i) = 1 then
          d i • WeilDivisor.ofPoint (ramifiedPlace hα lam hi)
        else 0 := by
  classical
  rfl

private theorem coeff_finset_sum {X : Type*} (s : Finset (Fin (r + 1)))
    (f : Fin (r + 1) → WeilDivisor X) (x : X) :
    WeilDivisor.coeff (∑ i ∈ s, f i) x = ∑ i ∈ s, WeilDivisor.coeff (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WeilDivisor.coeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, WeilDivisor.coeff_add, ih, Finset.sum_insert ha]

@[simp]
theorem coeff_ramifiedDivisor_ramifiedPlace {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (d : Fin (r + 1) → ℤ) {i : Fin (r + 1)} (hi : Int.gcd m (extMult lam i) = 1) :
    (ramifiedDivisor hα lam d).coeff (ramifiedPlace hα lam hi) = d i := by
  rw [ramifiedDivisor_def, coeff_finset_sum, Finset.sum_eq_single i]
  · split_ifs
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
  · intro j _ hji
    split_ifs with hj
    · rw [WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (ramifiedPlace_ne_of_ne hα lam hi hj hji.symm),
        mul_zero]
    · exact WeilDivisor.coeff_zero _
  · intro hi_mem
    exact False.elim (hi_mem (Finset.mem_univ i))

theorem coeff_ramifiedDivisor_eq_zero_of_forall_ne {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (d : Fin (r + 1) → ℤ) {Q : Place k (FunctionField m α lam)}
    (hQ : ∀ (i : Fin (r + 1)) (hi : Int.gcd m (extMult lam i) = 1),
      Q ≠ ramifiedPlace hα lam hi) :
    (ramifiedDivisor hα lam d).coeff Q = 0 := by
  rw [ramifiedDivisor_def, coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hi
  · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ i hi), mul_zero]
  · exact WeilDivisor.coeff_zero _

theorem ramifiedDivisor_update_sub_one {m : ℕ} [Fact (0 < m)] {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (d : Fin (r + 1) → ℤ) {j₀ : Fin (r + 1)} (hj₀ : Int.gcd m (extMult lam j₀) = 1) :
    ramifiedDivisor hα lam (Function.update d j₀ (d j₀ - 1)) =
      ramifiedDivisor hα lam d - WeilDivisor.ofPoint (ramifiedPlace hα lam hj₀) := by
  apply WeilDivisor.ext
  intro Q
  rw [WeilDivisor.coeff_sub]
  by_cases hQ : ∃ (i : Fin (r + 1)) (hi : Int.gcd m (extMult lam i) = 1),
      Q = ramifiedPlace hα lam hi
  · rcases hQ with ⟨i, hi, rfl⟩
    rw [coeff_ramifiedDivisor_ramifiedPlace, coeff_ramifiedDivisor_ramifiedPlace]
    by_cases hij : i = j₀
    · subst hij
      simp [WeilDivisor.coeff_ofPoint_self]
    · rw [Function.update_of_ne hij,
        WeilDivisor.coeff_ofPoint_of_ne (ramifiedPlace_ne_of_ne hα lam hi hj₀ hij), sub_zero]
  · push Not at hQ
    rw [coeff_ramifiedDivisor_eq_zero_of_forall_ne hα lam _ hQ,
      coeff_ramifiedDivisor_eq_zero_of_forall_ne hα lam _ hQ,
      WeilDivisor.coeff_ofPoint_of_ne (hQ j₀ hj₀), sub_zero]

/-- The `t`-th component divisor `∑_{i = 0}^r ⌊(d'_i + t λ_i) / m⌋ P_i` on `RatFunc k`, where
`d'_i = d_i` if `gcd(m, λ_i) = 1` and `0` otherwise. -/
@[expose] noncomputable def downstairsDivisor (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ)
    (d : Fin (r + 1) → ℤ) (t : ℕ) : Divisor k (RatFunc k) :=
  ∑ i : Fin (r + 1),
    (((if Int.gcd m (extMult lam i) = 1 then d i else 0) +
      (t : ℤ) * extMult lam i) / (m : ℤ)) •
      WeilDivisor.ofPoint (basePlace α i)

theorem downstairsDivisor_def (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ)
    (d : Fin (r + 1) → ℤ) (t : ℕ) :
    downstairsDivisor m α lam d t =
      ∑ i : Fin (r + 1),
        (((if Int.gcd m (extMult lam i) = 1 then d i else 0) +
          (t : ℤ) * extMult lam i) / (m : ℤ)) •
          WeilDivisor.ofPoint (basePlace α i) :=
  rfl

@[simp]
theorem coeff_downstairsDivisor_basePlace (m : ℕ) {α : Fin r → k}
    (hα : Function.Injective α) (lam : Fin r → ℤ) (d : Fin (r + 1) → ℤ)
    (t : ℕ) (i : Fin (r + 1)) :
    (downstairsDivisor m α lam d t).coeff (basePlace α i) =
      ((if Int.gcd m (extMult lam i) = 1 then d i else 0) +
        (t : ℤ) * extMult lam i) / (m : ℤ) := by
  rw [downstairsDivisor_def, coeff_finset_sum, Finset.sum_eq_single i]
  · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
  · intro j _ hji
    rw [WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne
        (fun h ↦ hji (basePlace_injective hα h.symm)),
      mul_zero]
  · intro hi_mem
    exact False.elim (hi_mem (Finset.mem_univ i))

theorem coeff_downstairsDivisor_eq_zero_of_forall_ne (m : ℕ) (α : Fin r → k)
    (lam : Fin r → ℤ) (d : Fin (r + 1) → ℤ) (t : ℕ) {P : Place k (RatFunc k)}
    (hP : ∀ i : Fin (r + 1), P ≠ basePlace α i) :
    (downstairsDivisor m α lam d t).coeff P = 0 := by
  rw [downstairsDivisor_def, coeff_finset_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hP i), mul_zero]

theorem degree_downstairsDivisor (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ)
    (d : Fin (r + 1) → ℤ) (t : ℕ) :
    Divisor.degree (downstairsDivisor m α lam d t) =
      ∑ i : Fin (r + 1),
        ((if Int.gcd m (extMult lam i) = 1 then d i else 0) +
          (t : ℤ) * extMult lam i) / (m : ℤ) := by
  rw [downstairsDivisor_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, degree_basePlace, Nat.cast_one, mul_one]

theorem dim_downstairsDivisor (m : ℕ) (α : Fin r → k) (lam : Fin r → ℤ)
    (d : Fin (r + 1) → ℤ) (t : ℕ) :
    Divisor.dim (downstairsDivisor m α lam d t) =
      (∑ i : Fin (r + 1),
        ((if Int.gcd m (extMult lam i) = 1 then d i else 0) +
          (t : ℤ) * extMult lam i) / (m : ℤ) + 1).toNat := by
  rw [Divisor.dim_ratFunc, degree_downstairsDivisor]

/-- The `RatFunc k`-basis `{1, y, ..., y ^ (m - 1)}` of `FunctionField m α lam`. -/
@[expose] noncomputable def powerBasis {m : ℕ} [Fact (0 < m)] (α : Fin r → k) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))] :
    Module.Basis (Fin m) (RatFunc k) (FunctionField m α lam) :=
  (AdjoinRoot.powerBasis' (equationPolynomial_monic (Fact.out : 0 < m).ne' α lam)).basis.reindex
    (finCongr (natDegree_equationPolynomial m α lam))

theorem powerBasis_apply {m : ℕ} [Fact (0 < m)] (α : Fin r → k) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))] (t : Fin m) :
    powerBasis α lam t = (genY m α lam) ^ (t : ℕ) := by
  rw [powerBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- `Tr_{F / k(x)}(y ^ d) = 0` for every `1 ≤ d < m`. -/
theorem trace_genY_pow_eq_zero {m : ℕ} [Fact (0 < m)] (α : Fin r → k) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))] {d : ℕ} (hd1 : 1 ≤ d) (hdm : d < m) :
    Algebra.trace (RatFunc k) (FunctionField m α lam) ((genY m α lam) ^ d) = 0 := by
  simp only [Algebra.trace_eq_matrix_trace (powerBasis α lam), Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [Algebra.leftMulMatrix_eq_repr_mul, powerBasis_apply]
  by_cases hlt : (j : ℕ) + d < m
  · have hpow : (genY m α lam) ^ d * (genY m α lam) ^ (j : ℕ) =
        powerBasis α lam ⟨(j : ℕ) + d, hlt⟩ := by
      rw [powerBasis_apply, ← pow_add, add_comm]
    rw [hpow, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    intro hne
    have hval := congrArg Fin.val hne
    dsimp at hval
    omega
  · have hge : m ≤ (j : ℕ) + d := Nat.not_lt.mp hlt
    have he : (j : ℕ) + d - m < m := by omega
    have he_ne : (⟨(j : ℕ) + d - m, he⟩ : Fin m) ≠ j := by
      intro hne
      have hval := congrArg Fin.val hne
      dsimp at hval
      omega
    have hpow : (genY m α lam) ^ d * (genY m α lam) ^ (j : ℕ) =
        radicand α lam • powerBasis α lam ⟨(j : ℕ) + d - m, he⟩ := by
      rw [powerBasis_apply, Algebra.smul_def, ← genY_pow_eq_radicand, ← pow_add, ← pow_add]
      congr 1
      change d + (j : ℕ) = m + ((j : ℕ) + d - m)
      omega
    rw [hpow, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne he_ne.symm, smul_zero]

/-- Trace extraction formula `Tr_{F / k(x)}(z * y ^ (-t)) = m * c_t` for `t : Fin m`. -/
theorem trace_mul_genY_pow_inv {m : ℕ} [Fact (0 < m)] (α : Fin r → k) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (z : FunctionField m α lam) (t : Fin m) :
    Algebra.trace (RatFunc k) (FunctionField m α lam)
        (z * ((genY m α lam) ^ (t : ℕ))⁻¹) =
      (m : RatFunc k) * (powerBasis α lam).repr z t := by
  have hm : m ≠ 0 := (Fact.out : 0 < m).ne'
  have hy0 : genY m α lam ≠ 0 := genY_ne_zero α lam
  have hyt0 : (genY m α lam) ^ (t : ℕ) ≠ 0 := pow_ne_zero _ hy0
  conv_lhs => rw [← (powerBasis α lam).sum_repr z]
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single t]
  · rw [powerBasis_apply, Algebra.smul_def, mul_assoc, mul_inv_cancel₀ hyt0, mul_one,
      Algebra.trace_algebraMap, finrank_eq hm α lam, nsmul_eq_mul, mul_comm]
  · intro s _ hst
    rw [powerBasis_apply, Algebra.smul_def, mul_assoc, ← Algebra.smul_def,
      LinearMap.map_smul_of_tower]
    by_cases hlt : (t : ℕ) < (s : ℕ)
    · have hpow : (genY m α lam) ^ (s : ℕ) * ((genY m α lam) ^ (t : ℕ))⁻¹ =
          (genY m α lam) ^ ((s : ℕ) - (t : ℕ)) := by
        refine (mul_inv_eq_iff_eq_mul₀ hyt0).mpr ?_
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      rw [hpow, trace_genY_pow_eq_zero α lam (by omega) (by omega), smul_zero]
    · have hgt : (s : ℕ) < (t : ℕ) := by
        have hne : (s : ℕ) ≠ (t : ℕ) := fun h ↦ hst (Fin.ext h)
        omega
      have hpow : (genY m α lam) ^ (s : ℕ) * ((genY m α lam) ^ (t : ℕ))⁻¹ =
          (radicand α lam)⁻¹ • (genY m α lam) ^ (m + (s : ℕ) - (t : ℕ)) := by
        refine (mul_inv_eq_iff_eq_mul₀ hyt0).mpr ?_
        rw [Algebra.smul_def, mul_assoc, ← pow_add,
          Nat.sub_add_cancel (by omega : (t : ℕ) ≤ m + (s : ℕ)), pow_add,
          genY_pow_eq_radicand, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ (radicand_ne_zero α lam), map_one, one_mul]
      rw [hpow, LinearMap.map_smul_of_tower,
        trace_genY_pow_eq_zero α lam (by omega) (by omega), smul_zero, smul_zero]
  · intro ht_mem
    exact False.elim (ht_mem (Finset.mem_univ t))

private theorem ord_sum_le_of_pairwise_ne {F' : Type*} [Field F'] [Algebra k F']
    (Q : Place k F') {n : ℕ} (A : Fin n → F')
    (hdiff : ∀ s₁ s₂ : Fin n, s₁ ≠ s₂ → A s₁ ≠ 0 → A s₂ ≠ 0 → Q.ord (A s₁) ≠ Q.ord (A s₂))
    {t : Fin n} (ht : A t ≠ 0) :
    Q.ord (∑ s : Fin n, A s) ≤ Q.ord (A t) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun s ↦ A s ≠ 0
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
  have hS_ne : S.Nonempty := ⟨t, htS⟩
  obtain ⟨s₀, hs₀S, hs₀_min⟩ := Finset.exists_min_image S (fun s ↦ Q.ord (A s)) hS_ne
  have hsum_eq : ∑ s : Fin n, A s = ∑ s ∈ S, A s := by
    rw [← Finset.sum_filter_of_ne (p := fun s ↦ A s ≠ 0) (fun _ _ h ↦ h)]
  rw [hsum_eq, Q.ord_sum_eq_of_forall_lt hs₀S (Finset.mem_filter.mp hs₀S).2]
  · exact hs₀_min t htS
  · intro s hsS hne
    have hle := hs₀_min s hsS
    have hne_ord := hdiff s₀ s hne.symm (Finset.mem_filter.mp hs₀S).2
      (Finset.mem_filter.mp hsS).2
    omega

/-- **Kummer Riemann–Roch decomposition theorem**: for a divisor `D` supported on the
totally ramified places `Q_i`, an element `z = ∑_{t = 0}^{m - 1} c_t y ^ t` lies in `ℒ(D)`
if and only if every coordinate `c_t` lies in `ℒ(D_t)` on `RatFunc k`. -/
theorem mem_riemannRochSpace_ramifiedDivisor_iff {m : ℕ} [Fact (0 < m)] (hm : (m : k) ≠ 0)
    {α : Fin r → k} (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (d : Fin (r + 1) → ℤ) (z : FunctionField m α lam) :
    z ∈ riemannRochSpace (ramifiedDivisor hα lam d) ↔
      ∀ t : Fin m,
        (powerBasis α lam).repr z t ∈ riemannRochSpace (downstairsDivisor m α lam d t) := by
  have hm_pos : 0 < m := Fact.out
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hy0 : genY m α lam ≠ 0 := genY_ne_zero α lam
  have hm_rf : (m : RatFunc k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (RatFunc k))]
    exact fun h ↦ hm ((algebraMap k (RatFunc k)).injective (h.trans (map_zero _).symm))
  have halg_ne : ∀ u : RatFunc k, u ≠ 0 →
      algebraMap (RatFunc k) (FunctionField m α lam) u ≠ 0 := by
    intro u hu h0
    exact hu ((algebraMap (RatFunc k) (FunctionField m α lam)).injective
      (h0.trans (map_zero _).symm))
  let c : Fin m → RatFunc k := fun t ↦ (powerBasis α lam).repr z t
  constructor
  · intro hz t
    change c t ∈ riemannRochSpace (downstairsDivisor m α lam d t)
    by_cases hct : c t = 0
    · rw [hct]
      exact (riemannRochSpace _).zero_mem
    · rw [mem_riemannRochSpace_iff_neg_le_ord hct]
      intro P
      by_cases hP_ram : ∃ (i : Fin (r + 1)) (hi : Int.gcd m (extMult lam i) = 1),
          P = basePlace α i
      · rcases hP_ram with ⟨i, hi, rfl⟩
        rw [coeff_downstairsDivisor_basePlace m hα, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        set Q := ramifiedPlace hα lam hi
        have hz_ord : -d i ≤ Q.ord z := by
          by_cases hz0 : z = 0
          · exfalso
            have h0 : c t = 0 := by simp [c, hz0]
            exact hct h0
          · have hmem := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz Q
            rwa [coeff_ramifiedDivisor_ramifiedPlace] at hmem
        let A : Fin m → FunctionField m α lam := fun s ↦
          algebraMap (RatFunc k) _ (c s) * (genY m α lam) ^ (s : ℕ)
        have hz_sum : z = ∑ s : Fin m, A s := by
          conv_lhs => rw [← (powerBasis α lam).sum_repr z]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [powerBasis_apply, Algebra.smul_def]
        have hAt0 : A t ≠ 0 := mul_ne_zero (halg_ne _ hct) (pow_ne_zero _ hy0)
        have hord_A : ∀ s : Fin m, A s ≠ 0 →
            Q.ord (A s) = (m : ℤ) * (basePlace α i).ord (c s) + (s : ℤ) * extMult lam i := by
          intro s hsA
          have hcs0 : c s ≠ 0 := fun h ↦ hsA (by simp [A, h])
          dsimp only [A]
          rw [Q.ord_mul (halg_ne _ hcs0) (pow_ne_zero _ hy0),
            Place.ord_algebraMap_restrict (k := k) (F := RatFunc k),
            ramificationIdx_ramifiedPlace, restrict_ramifiedPlace, Place.ord_pow,
            ord_ramifiedPlace_genY]
        have hdiff : ∀ s₁ s₂ : Fin m, s₁ ≠ s₂ → A s₁ ≠ 0 → A s₂ ≠ 0 →
            Q.ord (A s₁) ≠ Q.ord (A s₂) := by
          intro s₁ s₂ hne hs₁ hs₂ heq
          rw [hord_A s₁ hs₁, hord_A s₂ hs₂] at heq
          have hdvd : (m : ℤ) ∣ ((s₁ : ℤ) - (s₂ : ℤ)) * extMult lam i := by
            refine ⟨(basePlace α i).ord (c s₂) - (basePlace α i).ord (c s₁), ?_⟩
            linarith
          have hcop : IsCoprime (m : ℤ) (extMult lam i) :=
            Int.isCoprime_iff_gcd_eq_one.mpr hi
          have hdvd' : (m : ℤ) ∣ (s₁ : ℤ) - (s₂ : ℤ) :=
            hcop.dvd_of_dvd_mul_right hdvd
          rcases hdvd' with ⟨q, hq⟩
          have hval : (s₁ : ℕ) = (s₂ : ℕ) := by
            have hs1 : (s₁ : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr s₁.isLt
            have hs2 : (s₂ : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr s₂.isLt
            have hq0 : q = 0 := by nlinarith
            subst hq0
            omega
          exact hne (Fin.ext hval)
        have hle := ord_sum_le_of_pairwise_ne Q A hdiff hAt0
        rw [← hz_sum, hord_A t hAt0] at hle
        have hdiv : -(basePlace α i).ord (c t) ≤ (d i + (t : ℤ) * extMult lam i) / (m : ℤ) := by
          rw [Int.le_ediv_iff_mul_le (by exact_mod_cast hm_pos)]
          linarith
        linarith
      · push Not at hP_ram
        have hcoeff_P : (downstairsDivisor m α lam d t).coeff P =
            ((t : ℤ) * P.ord (radicand α lam)) / (m : ℤ) := by
          by_cases hPi : ∃ i : Fin (r + 1), P = basePlace α i
          · rcases hPi with ⟨i, rfl⟩
            rw [coeff_downstairsDivisor_basePlace m hα, ord_basePlace_radicand hα]
            have hgcd_ne : Int.gcd m (extMult lam i) ≠ 1 := fun hi ↦ hP_ram i hi rfl
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgcd_ne, zero_add]
          · push Not at hPi
            rw [coeff_downstairsDivisor_eq_zero_of_forall_ne m α lam d t hPi,
              ord_radicand_eq_zero_of_forall_ne α lam hPi, mul_zero, Int.zero_ediv]
        rw [hcoeff_P]
        obtain ⟨ϖ, hϖ⟩ := Place.exists_isUniformizer (P := P)
        have hϖ_ord : P.ord ϖ = 1 := (P.isUniformizer_iff_ord_eq_one).mp hϖ
        have hϖ0 : ϖ ≠ 0 := fun h ↦ by simp [h] at hϖ_ord
        set q_t : ℤ := ((t : ℤ) * P.ord (radicand α lam)) / (m : ℤ)
        let w : FunctionField m α lam :=
          z * algebraMap (RatFunc k) _ (ϖ ^ q_t) * ((genY m α lam) ^ (t : ℕ))⁻¹
        have htrace_val : P.valuation (Algebra.trace (RatFunc k) (FunctionField m α lam) w) ≤
            WithZero.exp 0 := by
          have : Algebra.IsSeparable (RatFunc k) (FunctionField m α lam) :=
            isSeparable_ratFunc hm α lam
          refine TauCeti.Place.valuation_trace_le_exp k (RatFunc k)
            (isFunctionField (m := m) α lam) P 0 ?_
          intro Q hQ
          rw [mul_zero, zero_add]
          by_cases hw0 : w = 0
          · simp [hw0]
          · rw [Q.valuation_eq_exp_neg_ord hw0, WithZero.exp_le_exp, neg_le]
            have hQ_not_ram : ∀ (i : Fin (r + 1)) (hi : Int.gcd m (extMult lam i) = 1),
                Q ≠ ramifiedPlace hα lam hi := by
              intro i hi hQi
              apply hP_ram i hi
              rw [← hQ, hQi, restrict_ramifiedPlace]
            have hzQ : 0 ≤ Q.ord z := by
              by_cases hz0 : z = 0
              · simp [hz0]
              · have hmem := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz Q
                rwa [coeff_ramifiedDivisor_eq_zero_of_forall_ne hα lam d hQ_not_ram, neg_zero]
                  at hmem
            have hdiff_eq := Place.differentExponent_add_one_eq_of_pow_eq (k := k) (F := RatFunc k)
              (adjoin_genY_eq_top m α lam) (genY_pow_eq_radicand m α lam) hm (P' := Q)
            have hram_eq := Place.ramificationIdx_eq_of_pow_eq (k := k) (F := RatFunc k)
              (adjoin_genY_eq_top m α lam) (genY_pow_eq_radicand m α lam) hm (P' := Q)
            rw [hQ] at hdiff_eq hram_eq
            set d_P : ℕ := Int.gcd m (P.ord (radicand α lam))
            have hd_P_dvd : d_P ∣ m := Int.ofNat_dvd_left.mp (Int.gcd_dvd_left _ _)
            have hd_P_pos : 0 < d_P := Nat.pos_of_dvd_of_pos hd_P_dvd hm_pos
            have he_mul : Place.ramificationIdx (RatFunc k) Q * d_P = m := by
              rw [hram_eq]
              exact Nat.div_mul_cancel hd_P_dvd
            have hy_rel : (d_P : ℤ) * Q.ord (genY m α lam) = P.ord (radicand α lam) := by
              have hnat := Place.natCast_mul_ord_eq_ramificationIdx_mul_ord_of_pow_eq
                (k := k) (F := RatFunc k) (genY_pow_eq_radicand m α lam) (P' := Q)
              rw [hQ] at hnat
              have he_pos : (0 : ℤ) < Place.ramificationIdx (RatFunc k) Q :=
                Int.ofNat_lt.mpr (Place.ramificationIdx_pos (F := RatFunc k) (P' := Q))
              have hm_cast : (m : ℤ) = (Place.ramificationIdx (RatFunc k) Q : ℤ) * (d_P : ℤ) := by
                exact_mod_cast he_mul.symm
              rw [hm_cast] at hnat
              nlinarith
            have hz0 : z ≠ 0 := by
              intro hz0
              exact hw0 (by dsimp only [w]; rw [hz0, zero_mul, zero_mul])
            have hw_ord : Q.ord w = Q.ord z +
                (Place.ramificationIdx (RatFunc k) Q : ℤ) * q_t -
                (t : ℤ) * Q.ord (genY m α lam) := by
              have h1 : algebraMap (RatFunc k) (FunctionField m α lam) (ϖ ^ q_t) ≠ 0 :=
                halg_ne _ (zpow_ne_zero _ hϖ0)
              have h2 : ((genY m α lam) ^ (t : ℕ))⁻¹ ≠ 0 :=
                inv_ne_zero (pow_ne_zero _ hy0)
              rw [Q.ord_mul (mul_ne_zero hz0 h1) h2, Q.ord_mul hz0 h1,
                Place.ord_algebraMap_restrict (k := k) (F := RatFunc k), hQ,
                Place.ord_zpow, hϖ_ord, mul_one, Place.ord_inv, Place.ord_pow]
              ring
            have hd_mul_ord : (d_P : ℤ) * Q.ord w =
                (d_P : ℤ) * Q.ord z - (((t : ℤ) * P.ord (radicand α lam)) % (m : ℤ)) := by
              rw [hw_ord]
              have hm_cast : (d_P : ℤ) * (Place.ramificationIdx (RatFunc k) Q : ℤ) = (m : ℤ) := by
                have : d_P * Place.ramificationIdx (RatFunc k) Q = m := by
                  rw [mul_comm]
                  exact he_mul
                exact_mod_cast this
              have hediv := Int.mul_ediv_add_emod ((t : ℤ) * P.ord (radicand α lam)) (m : ℤ)
              calc (d_P : ℤ) * (Q.ord z + (Place.ramificationIdx (RatFunc k) Q : ℤ) * q_t -
                    (t : ℤ) * Q.ord (genY m α lam))
                  = (d_P : ℤ) * Q.ord z +
                      ((d_P : ℤ) * (Place.ramificationIdx (RatFunc k) Q : ℤ)) * q_t -
                      (t : ℤ) * ((d_P : ℤ) * Q.ord (genY m α lam)) := by ring
                _ = (d_P : ℤ) * Q.ord z + (m : ℤ) * q_t -
                      (t : ℤ) * P.ord (radicand α lam) := by rw [hm_cast, hy_rel]
                _ = (d_P : ℤ) * Q.ord z - (((t : ℤ) * P.ord (radicand α lam)) % (m : ℤ)) := by
                      dsimp only [q_t]
                      linarith
            have hd_dvd_rem : (d_P : ℤ) ∣ (((t : ℤ) * P.ord (radicand α lam)) % (m : ℤ)) := by
              have h1 : (d_P : ℤ) ∣ (t : ℤ) * P.ord (radicand α lam) :=
                dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _
              have h2 : (d_P : ℤ) ∣ (m : ℤ) * (((t : ℤ) * P.ord (radicand α lam)) / (m : ℤ)) :=
                dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _
              have hediv := Int.mul_ediv_add_emod ((t : ℤ) * P.ord (radicand α lam)) (m : ℤ)
              rw [← hediv] at h1
              exact (dvd_add_right h2).mp h1
            have hrem_le : (((t : ℤ) * P.ord (radicand α lam)) % (m : ℤ)) ≤
                (Place.differentExponent k (RatFunc k) Q : ℤ) * (d_P : ℤ) := by
              rcases hd_dvd_rem with ⟨q_rem, hq_rem⟩
              have hrem_lt : (((t : ℤ) * P.ord (radicand α lam)) % (m : ℤ)) < (m : ℤ) :=
                Int.emod_lt_of_pos _ (by exact_mod_cast hm_pos)
              have hm_cast : (m : ℤ) = (Place.ramificationIdx (RatFunc k) Q : ℤ) * (d_P : ℤ) := by
                exact_mod_cast he_mul.symm
              have hd_pos_z : (0 : ℤ) < (d_P : ℤ) := Int.ofNat_lt.mpr hd_P_pos
              have hq_lt : q_rem < (Place.ramificationIdx (RatFunc k) Q : ℤ) := by
                rw [hq_rem, hm_cast] at hrem_lt
                nlinarith
              have hdiff_z : (Place.differentExponent k (RatFunc k) Q : ℤ) + 1 =
                  (Place.ramificationIdx (RatFunc k) Q : ℤ) := by
                omega
              rw [hq_rem]
              nlinarith
            have hd_pos_z : (0 : ℤ) < (d_P : ℤ) := Int.ofNat_lt.mpr hd_P_pos
            nlinarith
        have htrace_eq : Algebra.trace (RatFunc k) (FunctionField m α lam) w =
            ϖ ^ q_t * ((m : RatFunc k) * c t) := by
          have hw_rearr : w = (ϖ ^ q_t) • (z * ((genY m α lam) ^ (t : ℕ))⁻¹) := by
            simp only [w, Algebra.smul_def]
            ring
          rw [hw_rearr, LinearMap.map_smul_of_tower, trace_mul_genY_pow_inv (m := m) α lam,
            smul_eq_mul]
        rw [htrace_eq] at htrace_val
        have hprod0 : ϖ ^ q_t * ((m : RatFunc k) * c t) ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ hϖ0) (mul_ne_zero hm_rf hct)
        rw [Place.valuation_eq_exp_neg_ord (P := P) hprod0, WithZero.exp_le_exp, neg_le, neg_zero]
          at htrace_val
        have hm_ord : P.ord (m : RatFunc k) = 0 := by
          rw [← map_natCast (algebraMap k (RatFunc k))]
          exact Place.ord_algebraMap (P := P) _
        rw [P.ord_mul (zpow_ne_zero _ hϖ0) (mul_ne_zero hm_rf hct),
          P.ord_mul hm_rf hct, Place.ord_zpow, hϖ_ord, mul_one, hm_ord, zero_add]
          at htrace_val
        linarith
  · intro hc
    rw [← (powerBasis α lam).sum_repr z]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    by_cases hct : c t = 0
    · simp [c, hct]
    · set T : FunctionField m α lam := c t • powerBasis α lam t
      have hT0 : T ≠ 0 := by
        simp only [T, powerBasis_apply, Algebra.smul_def]
        exact mul_ne_zero (halg_ne _ hct) (pow_ne_zero _ hy0)
      rw [mem_riemannRochSpace_iff_neg_le_ord hT0]
      intro Q
      set P : Place k (RatFunc k) := Q.restrict k (RatFunc k)
      set e : ℕ := Place.ramificationIdx (RatFunc k) Q
      have he_pos : (0 : ℤ) < (e : ℤ) :=
        Int.ofNat_lt.mpr (Place.ramificationIdx_pos (F := RatFunc k) (P' := Q))
      have hm_pos_z : (0 : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr hm_pos
      have hm_z_ne : (m : ℤ) ≠ 0 := by exact_mod_cast hm_ne
      have hT_ord : (m : ℤ) * Q.ord T =
          (e : ℤ) * ((m : ℤ) * P.ord (c t) + (t : ℤ) * P.ord (radicand α lam)) := by
        have hy_nat := Place.natCast_mul_ord_eq_ramificationIdx_mul_ord_of_pow_eq
          (k := k) (F := RatFunc k) (genY_pow_eq_radicand m α lam) (P' := Q)
        dsimp only [T]
        rw [powerBasis_apply, Algebra.smul_def,
          Q.ord_mul (halg_ne _ hct) (pow_ne_zero _ hy0),
          Place.ord_algebraMap_restrict (k := k) (F := RatFunc k), Place.ord_pow]
        change (m : ℤ) * ((e : ℤ) * P.ord (c t) + (t : ℤ) * Q.ord (genY m α lam)) = _
        calc (m : ℤ) * ((e : ℤ) * P.ord (c t) + (t : ℤ) * Q.ord (genY m α lam))
            = (e : ℤ) * ((m : ℤ) * P.ord (c t)) + (t : ℤ) * ((m : ℤ) * Q.ord (genY m α lam)) := by
                ring
          _ = (e : ℤ) * ((m : ℤ) * P.ord (c t)) +
                (t : ℤ) * ((e : ℤ) * P.ord (radicand α lam)) := by rw [hy_nat]
          _ = (e : ℤ) * ((m : ℤ) * P.ord (c t) + (t : ℤ) * P.ord (radicand α lam)) := by ring
      have hct_ord : -((downstairsDivisor m α lam d t).coeff P) ≤ P.ord (c t) :=
        (mem_riemannRochSpace_iff_neg_le_ord hct).mp (hc t) P
      suffices hmul_le : (m : ℤ) * (-(ramifiedDivisor hα lam d).coeff Q) ≤ (m : ℤ) * Q.ord T by
        nlinarith
      rw [hT_ord]
      by_cases hPi : ∃ i : Fin (r + 1), P = basePlace α i
      · rcases hPi with ⟨i, hPi⟩
        rw [hPi] at hct_ord
        rw [coeff_downstairsDivisor_basePlace m hα] at hct_ord
        by_cases hi : Int.gcd m (extMult lam i) = 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hct_ord
          have hQ_eq : Q = ramifiedPlace hα lam hi := (eq_ramifiedPlace_iff hα lam hi).mpr hPi
          have he_eq : (e : ℤ) = (m : ℤ) := by
            dsimp only [e]
            rw [hQ_eq, ramificationIdx_ramifiedPlace]
          have hD_Q : (ramifiedDivisor hα lam d).coeff Q = d i := by
            rw [hQ_eq, coeff_ramifiedDivisor_ramifiedPlace]
          have hP_u : P.ord (radicand α lam) = extMult lam i := by
            rw [hPi, ord_basePlace_radicand hα]
          rw [hD_Q, he_eq, hP_u, hPi]
          have hediv := Int.mul_ediv_self_le (x := d i + (t : ℤ) * extMult lam i) hm_z_ne
          have hmul_ord := mul_le_mul_of_nonneg_left hct_ord hm_pos_z.le
          nlinarith
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_add] at hct_ord
          have hQ_not_ram : ∀ (j : Fin (r + 1)) (hj : Int.gcd m (extMult lam j) = 1),
              Q ≠ ramifiedPlace hα lam hj := by
            intro j hj hQj
            have hP_eq : basePlace α i = basePlace α j := by
              change Q.restrict k (RatFunc k) = basePlace α i at hPi
              rw [← hPi, hQj, restrict_ramifiedPlace]
            have hij := basePlace_injective hα hP_eq
            subst hij
            exact hi hj
          rw [coeff_ramifiedDivisor_eq_zero_of_forall_ne hα lam d hQ_not_ram, neg_zero, mul_zero]
          have hP_u : P.ord (radicand α lam) = extMult lam i := by
            rw [hPi, ord_basePlace_radicand hα]
          rw [hP_u, hPi]
          have hediv := Int.mul_ediv_self_le (x := (t : ℤ) * extMult lam i) hm_z_ne
          have hmul_ord := mul_le_mul_of_nonneg_left hct_ord hm_pos_z.le
          nlinarith
      · push Not at hPi
        rw [coeff_downstairsDivisor_eq_zero_of_forall_ne m α lam d t hPi, neg_zero] at hct_ord
        have hQ_not_ram : ∀ (j : Fin (r + 1)) (hj : Int.gcd m (extMult lam j) = 1),
            Q ≠ ramifiedPlace hα lam hj := by
          intro j hj hQj
          apply hPi j
          change Q.restrict k (RatFunc k) = basePlace α j
          rw [hQj, restrict_ramifiedPlace]
        rw [coeff_ramifiedDivisor_eq_zero_of_forall_ne hα lam d hQ_not_ram,
          ord_radicand_eq_zero_of_forall_ne α lam hPi, neg_zero, mul_zero, mul_zero, add_zero]
        have hnonneg : 0 ≤ (e : ℤ) * ((m : ℤ) * P.ord (c t)) :=
          mul_nonneg he_pos.le (mul_nonneg hm_pos_z.le hct_ord)
        omega

/-- Explicit `k`-linear isomorphism
`ℒ(D) ≃ₗ[k] ∀ t : Fin m, ℒ(D_t)` for a divisor `D` supported on totally ramified places. -/
noncomputable def riemannRochSpaceRamifiedEquiv {m : ℕ} [Fact (0 < m)] (hm : (m : k) ≠ 0)
    {α : Fin r → k} (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (d : Fin (r + 1) → ℤ) :
    riemannRochSpace (ramifiedDivisor (m := m) hα lam d) ≃ₗ[k]
      ∀ t : Fin m, riemannRochSpace (downstairsDivisor m α lam d t) where
  toFun z t :=
    ⟨(powerBasis α lam).repr (z : FunctionField m α lam) t,
      ((mem_riemannRochSpace_ramifiedDivisor_iff hm hα lam d z.1).mp z.2) t⟩
  map_add' z₁ z₂ := by
    ext t
    simp
  map_smul' a z := by
    ext t
    change (powerBasis α lam).repr (a • z.1) t = a • (powerBasis α lam).repr z.1 t
    rw [← algebraMap_smul (RatFunc k) a z.1, LinearEquiv.map_smul, Finsupp.smul_apply,
      algebraMap_smul]
  invFun f :=
    ⟨∑ t : Fin m, (f t : RatFunc k) • powerBasis α lam t, by
      rw [mem_riemannRochSpace_ramifiedDivisor_iff (m := m) hm hα lam d]
      intro t
      have hrepr : (powerBasis α lam).repr
          (∑ s : Fin m, (f s : RatFunc k) • powerBasis α lam s) t = (f t : RatFunc k) := by
        simp [Module.Basis.repr_self, Finsupp.single_apply]
      rw [hrepr]
      exact (f t).2⟩
  left_inv z := by
    ext
    exact (powerBasis α lam).sum_repr z.1
  right_inv f := by
    ext t
    change (powerBasis α lam).repr
        (∑ s : Fin m, (f s : RatFunc k) • powerBasis α lam s) t = (f t : RatFunc k)
    simp [Module.Basis.repr_self, Finsupp.single_apply]

/-- Exact Riemann–Roch dimension formula for `ramifiedDivisor hα lam d`:
`dim ℒ(D) = ∑_{t = 0}^{m - 1} max(0, 1 + ∑_{i = 0}^r ⌊(d'_i + t λ_i) / m⌋)`. -/
theorem dim_ramifiedDivisor {m : ℕ} [Fact (0 < m)] (hm : (m : k) ≠ 0)
    {α : Fin r → k} (hα : Function.Injective α) (lam : Fin r → ℤ)
    [Fact (Irreducible (equationPolynomial m α lam))]
    (d : Fin (r + 1) → ℤ) :
    Divisor.dim (ramifiedDivisor (m := m) hα lam d) =
      ∑ t : Fin m,
        (∑ i : Fin (r + 1),
          ((if Int.gcd m (extMult lam i) = 1 then d i else 0) +
            (t : ℤ) * extMult lam i) / (m : ℤ) + 1).toNat := by
  have : ∀ t : Fin m,
      FiniteDimensional k (riemannRochSpace (downstairsDivisor m α lam d t)) :=
    fun t ↦ TauCeti.finiteDimensional_riemannRochSpace (IsFunctionField.ratFunc k) _
  have hfr := LinearEquiv.finrank_eq (riemannRochSpaceRamifiedEquiv hm hα lam d)
  have hpi : Module.finrank k (∀ t : Fin m, riemannRochSpace (downstairsDivisor m α lam d t)) =
      ∑ t : Fin m, Divisor.dim (downstairsDivisor m α lam d t) := by
    rw [Module.finrank_pi_fintype]
    simp_rw [Divisor.dim_def]
  rw [Divisor.dim_def, hfr, hpi]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact dim_downstairsDivisor m α lam d t

end RiemannRochDecomposition

section NonVacuityWitness

/-- Concrete roots `(0, 1)` for the genus-`1` Kummer curve `y ^ 3 = x (x - 1)`. -/
def witnessRoots {k : Type*} [Field k] : Fin 2 → k := ![0, 1]

/-- Concrete multiplicities `(1, 1)` for `y ^ 3 = x (x - 1)`. -/
def witnessMult : Fin 2 → ℤ := ![1, 1]

theorem witnessRoots_injective {k : Type*} [Field k] :
    Function.Injective (witnessRoots (k := k)) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h zero_ne_one
  · exact absurd h one_ne_zero
  · rfl

theorem witness_irreducible {k : Type*} [Field k] :
    Irreducible (equationPolynomial 3 (witnessRoots (k := k)) witnessMult) := by
  refine irreducible_equationPolynomial_of_exists_gcd_eq_one (by decide) witnessRoots_injective
    witnessMult ⟨1, ?_⟩
  decide

theorem witness_genus {k : Type*} [Field k] (h3 : ((3 : ℕ) : k) ≠ 0) :
    have : Fact (Irreducible (equationPolynomial 3 (witnessRoots (k := k)) witnessMult)) :=
      ⟨witness_irreducible⟩
    TauCeti.genus k (FunctionField 3 (witnessRoots (k := k)) witnessMult) = 1 := by
  dsimp only
  have : Fact (0 < 3) := ⟨by decide⟩
  have : Fact (Irreducible (equationPolynomial 3 (witnessRoots (k := k)) witnessMult)) :=
    ⟨witness_irreducible⟩
  have hg := genus_eq_of_const_mult (m := 3) h3 witnessRoots_injective
    (lam₀ := (1 : ℤ)) (lam := witnessMult) (fun i ↦ by fin_cases i <;> rfl) (by decide)
  exact hg

end NonVacuityWitness

end KummerFunctionField

