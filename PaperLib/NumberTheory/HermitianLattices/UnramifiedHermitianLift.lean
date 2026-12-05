module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Local Unitary Densities, Quadratic Quotients, and Sphere Fibrations

This module establishes the foundational local Euler factor trichotomy and finite congruence
unitary algebra for Hermitian lattices over imaginary quadratic rings of integers, following
H. Braun (1941), G. Prasad (1989), and G. Shimura (2004).

## Main declarations

- `NumberTheory.HermitianLattices.unramifiedUnitaryDensity`,
  `NumberTheory.HermitianLattices.localArtinHeckeLProduct`,
  `NumberTheory.HermitianLattices.primitiveUnitaryCharAt`,
  `NumberTheory.HermitianLattices.primitiveLocalEulerDensity`,
  `NumberTheory.HermitianLattices.primitiveLocalLProduct`: imprimitive and primitive local unitary
  Euler densities and reciprocal Artin–Hecke $L$-products, plus canonical quadratic characters
  `chiModThree` ($\chi_{-3}$) and `chiModFour` ($\chi_{-4}$).
- `NumberTheory.HermitianLattices.primitiveLocalEulerDensity_eq_unramified_of_coprime`,
  `NumberTheory.HermitianLattices.primitiveLocalEulerDensity_ramified_eq_half_prod`: prime
  trichotomy (split, inert, ramified), agreement at all unramified primes $\gcd(p, D) = 1$, and
  half-rank collapse $\prod_{m=1}^{\lfloor n/2 \rfloor} (1 - p^{-2m})$ at ramified primes.
- `NumberTheory.HermitianLattices.RamifiedQuadRing`,
  `NumberTheory.HermitianLattices.congruenceUnitaryCount`,
  `NumberTheory.HermitianLattices.braunLocalDensity`,
  `NumberTheory.HermitianLattices.congruenceUnitaryCount_fin_two_eq_mul`,
  `NumberTheory.HermitianLattices.braunLocalDensity_gaussian_inert_mod3_eq_euler`: concrete finite
  quadratic quotient ring $R[\sqrt{-d}]$ with involution and multiplicative norm, Braun local
  representation density, rank-$1$ and rank-$2$ unitary sphere fibration, and exact inert lift
  verification at $p = 3$ for $\mathbb{Z}[i]/(3) \cong \mathbb{F}_9$.
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

open scoped Matrix

/-! ### 1. Unramified and Primitive Local Unitary Euler Densities -/

section LocalEulerDensities

/-- The imprimitive (unramified-formula) local unitary Euler density
$\prod_{j=1}^n (1 - \chi_E(p)^j p^{-j}) \in \mathbb{Q}$ attached to a Dirichlet character
$\chi_E$ mod $D$, rank $n$, and prime $p$ (`\label{def:uh-local-euler-densities}`). -/
def unramifiedUnitaryDensity {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 n, (1 - (χE (p : ZMod D)) ^ j * (p : ℚ) ^ (-(j : ℤ)))

/-- The reciprocal local Artin–Hecke $L$-product $(\mathrm{unramifiedUnitaryDensity})^{-1}$
attached to $\chi_E$, rank $n$, and prime $p$ (`\label{def:uh-local-euler-densities}`). -/
def localArtinHeckeLProduct {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) : ℚ :=
  (unramifiedUnitaryDensity χE n p)⁻¹

/-- Evaluation at $p$ of the $j$-th primitive Gross-motive character $\chi_{E,\mathrm{prim}}^{(j)}$,
equal to $1$ for even $j$ (corresponding to $\zeta(s)$ of conductor $1$) and $\chi_E(p)$ for odd
$j$ (`\label{def:uh-local-euler-densities}`). -/
def primitiveUnitaryCharAt {D : ℕ} (χE : DirichletCharacter ℚ D) (j p : ℕ) : ℚ :=
  if Even j then 1 else χE (p : ZMod D)

/-- The primitive local unitary Euler density
$\prod_{j=1}^n (1 - \chi_{E,\mathrm{prim}}^{(j)}(p) p^{-j}) \in \mathbb{Q}$ of the Gross motive of
$\mathrm{U}_n$ at prime $p$ (`\label{def:uh-local-euler-densities}`). -/
def primitiveLocalEulerDensity {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 n, (1 - primitiveUnitaryCharAt χE j p * (p : ℚ) ^ (-(j : ℤ)))

/-- Reciprocal primitive local Artin–Hecke $L$-product $(\mathrm{primitiveLocalEulerDensity})^{-1}$
at prime $p$ (`\label{def:uh-local-euler-densities}`). -/
def primitiveLocalLProduct {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) : ℚ :=
  (primitiveLocalEulerDensity χE n p)⁻¹

/-- Explicit product expansion of `primitiveLocalEulerDensity` over `Finset.Icc 1 n`. -/
lemma primitiveLocalEulerDensity_prod_Icc {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) :
    primitiveLocalEulerDensity χE n p =
      ∏ j ∈ Finset.Icc 1 n, (1 - primitiveUnitaryCharAt χE j p * (p : ℚ) ^ (-(j : ℤ))) := rfl

/-- Reciprocal formula for `primitiveLocalLProduct`. -/
lemma primitiveLocalLProduct_inv_eq {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) :
    primitiveLocalLProduct χE n p = (primitiveLocalEulerDensity χE n p)⁻¹ := rfl

@[simp]
lemma unramifiedUnitaryDensity_zero {D : ℕ} (χE : DirichletCharacter ℚ D) (p : ℕ) :
    unramifiedUnitaryDensity χE 0 p = 1 := by simp [unramifiedUnitaryDensity]

@[simp]
lemma localArtinHeckeLProduct_zero {D : ℕ} (χE : DirichletCharacter ℚ D) (p : ℕ) :
    localArtinHeckeLProduct χE 0 p = 1 := by simp [localArtinHeckeLProduct]

lemma unramifiedUnitaryDensity_succ {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) :
    unramifiedUnitaryDensity χE (n + 1) p =
      unramifiedUnitaryDensity χE n p *
        (1 - (χE (p : ZMod D)) ^ (n + 1) * (p : ℚ) ^ (-((n + 1 : ℕ) : ℤ))) := by
  unfold unramifiedUnitaryDensity
  rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n)]

lemma primitiveUnitaryCharAt_of_even {D : ℕ} (χE : DirichletCharacter ℚ D) {j : ℕ}
    (hj : Even j) (p : ℕ) :
    primitiveUnitaryCharAt χE j p = 1 := by simp [primitiveUnitaryCharAt, hj]

lemma primitiveUnitaryCharAt_of_odd {D : ℕ} (χE : DirichletCharacter ℚ D) {j : ℕ}
    (hj : Odd j) (p : ℕ) :
    primitiveUnitaryCharAt χE j p = χE (p : ZMod D) := by
  have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hj
  simp [primitiveUnitaryCharAt, hne]

/-- Every value of `primitiveUnitaryCharAt` for a quadratic character lies in $[-1, 1]$
(`\label{def:uh-local-euler-densities}`). -/
theorem primitiveUnitaryCharAt_bounds_of_isQuadratic {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hχ : χE.IsQuadratic) (j p : ℕ) :
    -1 ≤ primitiveUnitaryCharAt χE j p ∧ primitiveUnitaryCharAt χE j p ≤ 1 := by
  unfold primitiveUnitaryCharAt
  split_ifs
  · norm_num
  · rcases hχ (p : ZMod D) with h0 | h1 | hm1
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num
    · rw [hm1]
      norm_num

@[simp]
lemma primitiveLocalEulerDensity_zero {D : ℕ} (χE : DirichletCharacter ℚ D) (p : ℕ) :
    primitiveLocalEulerDensity χE 0 p = 1 := by simp [primitiveLocalEulerDensity]

@[simp]
lemma primitiveLocalLProduct_zero {D : ℕ} (χE : DirichletCharacter ℚ D) (p : ℕ) :
    primitiveLocalLProduct χE 0 p = 1 := by simp [primitiveLocalLProduct]

lemma primitiveLocalEulerDensity_succ {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ) :
    primitiveLocalEulerDensity χE (n + 1) p =
      primitiveLocalEulerDensity χE n p *
        (1 - primitiveUnitaryCharAt χE (n + 1) p * (p : ℚ) ^ (-((n + 1 : ℕ) : ℤ))) := by
  unfold primitiveLocalEulerDensity
  rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n)]

/-- Integer-valued primitive quadratic Dirichlet character modulo $3$
(`\label{def:uh-local-euler-densities}`). -/
def chiModThreeInt : DirichletCharacter ℤ 3 where
  toFun x := if x = 1 then 1 else if x = 2 then -1 else 0
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' a ha := by
    fin_cases a
    · rfl
    · exact False.elim (ha isUnit_one)
    · exact False.elim (ha ((ZMod.isUnit_iff_coprime 2 3).mpr (by decide)))

/-- The canonical primitive quadratic Dirichlet character $\chi_{-3} : (\mathbb{Z}/3\mathbb{Z}) \to
\mathbb{Q}$ attached to $\mathbb{Q}(\sqrt{-3})$ (`\label{def:uh-local-euler-densities}`). -/
def chiModThree : DirichletCharacter ℚ 3 :=
  chiModThreeInt.ringHomComp (Int.castRingHom ℚ)

/-- The Eisenstein character `chiModThree` is quadratic (`\label{def:uh-local-euler-densities}`). -/
theorem isQuadratic_chiModThree : chiModThree.IsQuadratic := by
  have hint : ∀ a : ZMod 3, chiModThreeInt a = 0 ∨ chiModThreeInt a = 1 ∨ chiModThreeInt a = -1 :=
    by decide
  intro a
  rcases hint a with h0 | h1 | hm1
  · exact Or.inl (by simp [chiModThree, h0])
  · exact Or.inr (Or.inl (by simp [chiModThree, h1]))
  · exact Or.inr (Or.inr (by simp [chiModThree, hm1]))

/-- Integer-valued primitive quadratic Dirichlet character modulo $4$
(`\label{def:uh-local-euler-densities}`). -/
def chiModFourInt : DirichletCharacter ℤ 4 where
  toFun x := if x = 1 then 1 else if x = 3 then -1 else 0
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' a ha := by
    fin_cases a
    · rfl
    · exact False.elim (ha isUnit_one)
    · rfl
    · exact False.elim (ha ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)))

/-- The canonical primitive quadratic Dirichlet character $\chi_{-4} : (\mathbb{Z}/4\mathbb{Z}) \to
\mathbb{Q}$ attached to $\mathbb{Q}(i)$ (`\label{def:uh-local-euler-densities}`). -/
def chiModFour : DirichletCharacter ℚ 4 :=
  chiModFourInt.ringHomComp (Int.castRingHom ℚ)

/-- The Gaussian character `chiModFour` is quadratic (`\label{def:uh-local-euler-densities}`). -/
theorem isQuadratic_chiModFour : chiModFour.IsQuadratic := by
  have hint : ∀ a : ZMod 4, chiModFourInt a = 0 ∨ chiModFourInt a = 1 ∨ chiModFourInt a = -1 :=
    by decide
  intro a
  rcases hint a with h0 | h1 | hm1
  · exact Or.inl (by simp [chiModFour, h0])
  · exact Or.inr (Or.inl (by simp [chiModFour, h1]))
  · exact Or.inr (Or.inr (by simp [chiModFour, hm1]))

/-! ### 2. Prime Trichotomy and Primitive-vs-Imprimitive Euler Factor Ratio -/

/-- At a split prime where $\chi_E(p) = 1$, the local unitary Euler density collapses to the
$\mathrm{GL}_n$ Euler factor $\prod_{j=1}^n (1 - p^{-j})$ (`\label{thm:uh-euler-trichotomy}`). -/
theorem unramifiedUnitaryDensity_of_split {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ)
    (hsplit : χE (p : ZMod D) = 1) :
    unramifiedUnitaryDensity χE n p = ∏ j ∈ Finset.Icc 1 n, (1 - (p : ℚ) ^ (-(j : ℤ))) := by
  unfold unramifiedUnitaryDensity
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hsplit, one_pow, one_mul]

/-- At an inert prime where $\chi_E(p) = -1$, the local unitary Euler density alternates signs as
$\prod_{j=1}^n (1 - (-1)^j p^{-j})$ (`\label{thm:uh-euler-trichotomy}`). -/
theorem unramifiedUnitaryDensity_of_inert {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ)
    (hinert : χE (p : ZMod D) = -1) :
    unramifiedUnitaryDensity χE n p =
      ∏ j ∈ Finset.Icc 1 n, (1 - (-1 : ℚ) ^ j * (p : ℚ) ^ (-(j : ℤ))) := by
  unfold unramifiedUnitaryDensity
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hinert]

/-- When $\gcd(p, D) \ne 1$, $(p : \mathbb{Z}/D\mathbb{Z})$ is a non-unit so $\chi_E(p) = 0$
(`\label{thm:uh-euler-trichotomy}`). -/
theorem map_natCast_eq_zero_of_not_coprime {D : ℕ} (χE : DirichletCharacter ℚ D) {p : ℕ}
    (hram : ¬ Nat.Coprime p D) :
    χE (p : ZMod D) = 0 := by
  apply MulChar.map_nonunit
  rwa [ZMod.isUnit_iff_coprime]

/-- At any prime $p$ not coprime to $D$ (ramified in $E/\mathbb{Q}$), the imprimitive formula
`unramifiedUnitaryDensity` degenerates identically to $1$ (`\label{thm:uh-euler-trichotomy}`). -/
theorem unramifiedUnitaryDensity_of_not_coprime {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ)
    {p : ℕ} (hram : ¬ Nat.Coprime p D) :
    unramifiedUnitaryDensity χE n p = 1 := by
  have hz : χE (p : ZMod D) = 0 := map_natCast_eq_zero_of_not_coprime χE hram
  unfold unramifiedUnitaryDensity
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hjne : j ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1
  rw [hz, zero_pow hjne, zero_mul, sub_zero]

/-- At every integer $p$ coprime to $D$, a quadratic Dirichlet character modulo $D$ takes value
$1$ or $-1$ (`\label{thm:uh-euler-trichotomy}`). -/
theorem quadratic_apply_eq_one_or_neg_one_of_coprime {D : ℕ}
    {χE : DirichletCharacter ℚ D} (hχ : χE.IsQuadratic) {p : ℕ} (hcop : Nat.Coprime p D) :
    χE (p : ZMod D) = 1 ∨ χE (p : ZMod D) = -1 := by
  have hu : IsUnit (p : ZMod D) := (ZMod.isUnit_iff_coprime p D).mpr hcop
  have hne : χE (p : ZMod D) ≠ 0 := (hu.map χE).ne_zero
  rcases hχ (p : ZMod D) with h0 | h1 | hm1
  · exact False.elim (hne h0)
  · exact Or.inl h1
  · exact Or.inr hm1

/-- At every integer $p$ coprime to $D$, `primitiveUnitaryCharAt χE j p` agrees with $\chi_E(p)^j$
(`\label{thm:uh-euler-trichotomy}`). -/
theorem primitiveUnitaryCharAt_eq_pow_of_coprime {D : ℕ}
    {χE : DirichletCharacter ℚ D} (hχ : χE.IsQuadratic) (j : ℕ) {p : ℕ}
    (hcop : Nat.Coprime p D) :
    primitiveUnitaryCharAt χE j p = (χE (p : ZMod D)) ^ j := by
  rcases quadratic_apply_eq_one_or_neg_one_of_coprime hχ hcop with h1 | hm1
  · unfold primitiveUnitaryCharAt
    rw [h1, one_pow, ite_self]
  · unfold primitiveUnitaryCharAt
    rw [hm1]
    by_cases he : Even j
    · simp [he, he.neg_one_pow]
    · simp [he, (Nat.not_even_iff_odd.mp he).neg_one_pow]

/-- At every unramified prime $\gcd(p, D) = 1$, `primitiveLocalEulerDensity` coincides with
`unramifiedUnitaryDensity` (`\label{thm:uh-euler-trichotomy}`). -/
theorem primitiveLocalEulerDensity_eq_unramified_of_coprime {D : ℕ}
    {χE : DirichletCharacter ℚ D} (hχ : χE.IsQuadratic) (n : ℕ) {p : ℕ}
    (hcop : Nat.Coprime p D) :
    primitiveLocalEulerDensity χE n p = unramifiedUnitaryDensity χE n p := by
  unfold primitiveLocalEulerDensity unramifiedUnitaryDensity
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [primitiveUnitaryCharAt_eq_pow_of_coprime hχ j hcop]

/-- At every unramified prime $\gcd(p, D) = 1$, `primitiveLocalLProduct` coincides with
`localArtinHeckeLProduct` (`\label{thm:uh-euler-trichotomy}`). -/
theorem primitiveLocalLProduct_eq_localArtinHecke_of_coprime {D : ℕ}
    {χE : DirichletCharacter ℚ D} (hχ : χE.IsQuadratic) (n : ℕ) {p : ℕ}
    (hcop : Nat.Coprime p D) :
    primitiveLocalLProduct χE n p = localArtinHeckeLProduct χE n p := by
  unfold primitiveLocalLProduct localArtinHeckeLProduct
  rw [primitiveLocalEulerDensity_eq_unramified_of_coprime hχ n hcop]

/-- Split-prime formula for `primitiveLocalEulerDensity` (`\label{thm:uh-euler-trichotomy}`). -/
theorem primitiveLocalEulerDensity_of_split {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ)
    (hsplit : χE (p : ZMod D) = 1) :
    primitiveLocalEulerDensity χE n p = ∏ j ∈ Finset.Icc 1 n, (1 - (p : ℚ) ^ (-(j : ℤ))) := by
  unfold primitiveLocalEulerDensity primitiveUnitaryCharAt
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hsplit, ite_self, one_mul]

/-- Inert-prime formula for `primitiveLocalEulerDensity` (`\label{thm:uh-euler-trichotomy}`). -/
theorem primitiveLocalEulerDensity_of_inert {D : ℕ} (χE : DirichletCharacter ℚ D) (n p : ℕ)
    (hinert : χE (p : ZMod D) = -1) :
    primitiveLocalEulerDensity χE n p =
      ∏ j ∈ Finset.Icc 1 n, (1 - (-1 : ℚ) ^ j * (p : ℚ) ^ (-(j : ℤ))) := by
  unfold primitiveLocalEulerDensity primitiveUnitaryCharAt
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hinert]
  by_cases he : Even j
  · simp [he, he.neg_one_pow]
  · simp [he, (Nat.not_even_iff_odd.mp he).neg_one_pow]

/-- At a ramified prime ($\neg \mathrm{Coprime}\, p\, D$), `primitiveLocalEulerDensity` retains
the nontrivial even-index Riemann zeta factors (`\label{thm:uh-euler-trichotomy}`). -/
theorem primitiveLocalEulerDensity_of_not_coprime {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ)
    {p : ℕ} (hram : ¬ Nat.Coprime p D) :
    primitiveLocalEulerDensity χE n p =
      ∏ j ∈ Finset.Icc 1 n, (1 - (if Even j then (1 : ℚ) else 0) * (p : ℚ) ^ (-(j : ℤ))) := by
  have hz : χE (p : ZMod D) = 0 := map_natCast_eq_zero_of_not_coprime χE hram
  unfold primitiveLocalEulerDensity primitiveUnitaryCharAt
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hz]

/-- At a ramified prime ($\neg \mathrm{Coprime}\, p\, D$), `primitiveLocalEulerDensity` collapses
to the half-rank product $\prod_{m=1}^{\lfloor n/2 \rfloor} (1 - p^{-2m})$
(`\label{thm:uh-euler-trichotomy}`). -/
theorem primitiveLocalEulerDensity_ramified_eq_half_prod {D : ℕ} (χE : DirichletCharacter ℚ D)
    (n : ℕ) {p : ℕ} (hram : ¬ Nat.Coprime p D) :
    primitiveLocalEulerDensity χE n p =
      ∏ m ∈ Finset.Icc 1 (n / 2), (1 - (p : ℚ) ^ (-(2 * (m : ℤ)))) := by
  have hz : χE (p : ZMod D) = 0 := map_natCast_eq_zero_of_not_coprime χE hram
  induction n with
  | zero => simp
  | succ k ih =>
    rw [primitiveLocalEulerDensity_succ, ih]
    by_cases he : Even (k + 1)
    · rcases he with ⟨m, hm⟩
      have hdiv_prev : k / 2 = m - 1 := by omega
      have hdiv_curr : (k + 1) / 2 = m := by omega
      have hev : Even (k + 1) := ⟨m, hm⟩
      rw [primitiveUnitaryCharAt_of_even χE hev p, one_mul, hdiv_prev, hdiv_curr]
      have hm_eq : m = (m - 1) + 1 := by omega
      nth_rw 2 [hm_eq]
      rw [Finset.prod_Icc_succ_top (by omega), ← hm_eq]
      congr 2
      have hcast : ((k + 1 : ℕ) : ℤ) = 2 * (m : ℤ) := by omega
      rw [hcast]
    · have ho : Odd (k + 1) := Nat.not_even_iff_odd.mp he
      have hdiv_eq : (k + 1) / 2 = k / 2 := by
        rcases ho with ⟨m, hm⟩
        omega
      rw [primitiveUnitaryCharAt_of_odd χE ho p, hz, zero_mul, sub_zero, mul_one, hdiv_eq]

/-- Exact ratio between the primitive and imprimitive local Euler densities at any ramified prime
$\neg \mathrm{Coprime}\, p\, D$ (`\label{thm:uh-euler-trichotomy}`). -/
theorem primitiveLocalEulerDensity_div_unramified_of_not_coprime {D : ℕ}
    (χE : DirichletCharacter ℚ D) (n : ℕ) {p : ℕ} (hram : ¬ Nat.Coprime p D) :
    primitiveLocalEulerDensity χE n p / unramifiedUnitaryDensity χE n p =
      ∏ m ∈ Finset.Icc 1 (n / 2), (1 - (p : ℚ) ^ (-(2 * (m : ℤ)))) := by
  rw [unramifiedUnitaryDensity_of_not_coprime χE n hram, div_one]
  exact primitiveLocalEulerDensity_ramified_eq_half_prod χE n hram

end LocalEulerDensities

/-! ### 3. Finite Quadratic Order Quotients, Involution, Norm, and Braun Densities -/

section RamifiedQuadraticRing

universe u v

/-- Concrete quadratic extension ring $R[\sqrt{-d}] = R[X]/(X^2 + d)$ over a base ring $R$, with
pairs $\langle a, b \rangle$ representing $a + b\sqrt{-d}$. Over $R = \mathbb{Z}/p^k\mathbb{Z}$,
this models $\mathbb{Z}[i]/(2^k)$ ($d = 1, p = 2$), $\mathbb{Z}[\omega]/(3^k) \cong
\mathbb{Z}_3[\sqrt{-3}]/(3^k)$ ($d = 3, p = 3$), and general $\mathbb{Z}[\sqrt{-p}]/(p^k)$
(`\label{def:uh-ramified-quad-ring}`). -/
@[ext]
structure RamifiedQuadRing (R : Type u) (d : ℕ) where
  /-- First (real/scalar) coordinate $a$ in $a + b\sqrt{-d}$. -/
  re : R
  /-- Second ($\sqrt{-d}$-coefficient) coordinate $b$ in $a + b\sqrt{-d}$. -/
  im : R
  deriving DecidableEq

namespace RamifiedQuadRing

/-- Equivalence between `RamifiedQuadRing R d` and $R \times R$
(`\label{def:uh-ramified-quad-ring}`). -/
def equivProd (R : Type u) (d : ℕ) : RamifiedQuadRing R d ≃ R × R where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `RamifiedQuadRing R d` induced from $R \times R$
(`\label{def:uh-ramified-quad-ring}`). -/
instance instFintype {R : Type u} [Fintype R] (d : ℕ) : Fintype (RamifiedQuadRing R d) :=
  Fintype.ofEquiv (R × R) (equivProd R d).symm

/-- Cardinality $|R[\sqrt{-d}]| = |R|^2$ for finite $R$ (`\label{lem:uh-ramified-quad-algebra}`). -/
theorem card_eq_sq (R : Type u) [Fintype R] (d : ℕ) :
    Fintype.card (RamifiedQuadRing R d) = Fintype.card R ^ 2 := by
  rw [Fintype.card_congr (equivProd R d), Fintype.card_prod, sq]

section CommRingStructure

variable {R : Type u} [CommRing R] {d : ℕ}

instance instZero : Zero (RamifiedQuadRing R d) := ⟨⟨0, 0⟩⟩

instance instOne : One (RamifiedQuadRing R d) := ⟨⟨1, 0⟩⟩

instance instAdd : Add (RamifiedQuadRing R d) := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩

instance instNeg : Neg (RamifiedQuadRing R d) := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩

instance instSub : Sub (RamifiedQuadRing R d) := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩

instance instMul : Mul (RamifiedQuadRing R d) :=
  ⟨fun x y ↦ ⟨x.re * y.re - (d : R) * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re : (0 : RamifiedQuadRing R d).re = 0 := rfl

@[simp] lemma zero_im : (0 : RamifiedQuadRing R d).im = 0 := rfl

@[simp] lemma one_re : (1 : RamifiedQuadRing R d).re = 1 := rfl

@[simp] lemma one_im : (1 : RamifiedQuadRing R d).im = 0 := rfl

@[simp] lemma add_re (x y : RamifiedQuadRing R d) : (x + y).re = x.re + y.re := rfl

@[simp] lemma add_im (x y : RamifiedQuadRing R d) : (x + y).im = x.im + y.im := rfl

@[simp] lemma neg_re (x : RamifiedQuadRing R d) : (-x).re = -x.re := rfl

@[simp] lemma neg_im (x : RamifiedQuadRing R d) : (-x).im = -x.im := rfl

@[simp] lemma sub_re (x y : RamifiedQuadRing R d) : (x - y).re = x.re - y.re := rfl

@[simp] lemma sub_im (x y : RamifiedQuadRing R d) : (x - y).im = x.im - y.im := rfl

@[simp] lemma mul_re (x y : RamifiedQuadRing R d) :
    (x * y).re = x.re * y.re - (d : R) * x.im * y.im := rfl

@[simp] lemma mul_im (x y : RamifiedQuadRing R d) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

/-- Commutative ring structure on `RamifiedQuadRing R d` with multiplication
$(a_1, b_1)(a_2, b_2) = (a_1 a_2 - d b_1 b_2,\, a_1 b_2 + b_1 a_2)$
(`\label{def:uh-ramified-quad-ring}`). -/
instance instCommRing : CommRing (RamifiedQuadRing R d) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  natCast n := ⟨(n : R), 0⟩
  intCast n := ⟨(n : R), 0⟩
  add_assoc a b c := RamifiedQuadRing.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := RamifiedQuadRing.ext (zero_add a.re) (zero_add a.im)
  add_zero a := RamifiedQuadRing.ext (add_zero a.re) (add_zero a.im)
  add_comm a b := RamifiedQuadRing.ext (add_comm a.re b.re) (add_comm a.im b.im)
  neg_add_cancel a := RamifiedQuadRing.ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  sub_eq_add_neg a b := RamifiedQuadRing.ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)
  nsmul_zero a := RamifiedQuadRing.ext (zero_nsmul a.re) (zero_nsmul a.im)
  nsmul_succ n a := RamifiedQuadRing.ext (succ_nsmul a.re n) (succ_nsmul a.im n)
  zsmul_zero' a := RamifiedQuadRing.ext (zero_zsmul a.re) (zero_zsmul a.im)
  zsmul_succ' n a :=
    RamifiedQuadRing.ext (SubNegMonoid.zsmul_succ' n a.re) (SubNegMonoid.zsmul_succ' n a.im)
  zsmul_neg' n a :=
    RamifiedQuadRing.ext (SubNegMonoid.zsmul_neg' n a.re) (SubNegMonoid.zsmul_neg' n a.im)
  natCast_zero := RamifiedQuadRing.ext Nat.cast_zero rfl
  natCast_succ n := RamifiedQuadRing.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := RamifiedQuadRing.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := RamifiedQuadRing.ext (Int.cast_negSucc n) neg_zero.symm
  mul_assoc a b c := by
    ext
    · simp only [mul_re, mul_im]
      ring
    · simp only [mul_re, mul_im]
      ring
  one_mul a := by
    ext
    · simp only [mul_re, one_re, one_im]
      ring
    · simp only [mul_im, one_re, one_im]
      ring
  mul_one a := by
    ext
    · simp only [mul_re, one_re, one_im]
      ring
    · simp only [mul_im, one_re, one_im]
      ring
  left_distrib a b c := by
    ext
    · simp only [mul_re, add_re, add_im]
      ring
    · simp only [mul_im, add_re, add_im]
      ring
  right_distrib a b c := by
    ext
    · simp only [mul_re, add_re, add_im]
      ring
    · simp only [mul_im, add_re, add_im]
      ring
  zero_mul a := by
    ext
    · simp only [mul_re, zero_re, zero_im]
      ring
    · simp only [mul_im, zero_re, zero_im]
      ring
  mul_zero a := by
    ext
    · simp only [mul_re, zero_re, zero_im]
      ring
    · simp only [mul_im, zero_re, zero_im]
      ring
  mul_comm a b := by
    ext
    · simp only [mul_re]
      ring
    · simp only [mul_im]
      ring

/-- Galois conjugation involution $\sigma(a, b) = (a, -b)$ on `RamifiedQuadRing R d`
(`\label{def:uh-ramified-quad-ring}`). -/
instance instStarRing : StarRing (RamifiedQuadRing R d) where
  star x := ⟨x.re, -x.im⟩
  star_involutive x := RamifiedQuadRing.ext rfl (neg_neg x.im)
  star_mul x y := by
    ext
    · simp only [mul_re]
      ring
    · simp only [mul_im]
      ring
  star_add x y := by
    ext
    · rfl
    · simp only [add_im]
      ring

@[simp] lemma star_re (x : RamifiedQuadRing R d) : (star x).re = x.re := rfl

@[simp] lemma star_im (x : RamifiedQuadRing R d) : (star x).im = -x.im := rfl

end CommRingStructure

/-- Canonical scalar embedding $a \mapsto (a, 0)$ of $R$ into `RamifiedQuadRing R d`
(`\label{def:uh-ramified-quad-ring}`). -/
def scalar {R : Type u} [CommRing R] {d : ℕ} : R →+* RamifiedQuadRing R d where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := RamifiedQuadRing.ext (by simp) (by simp)
  map_zero' := rfl
  map_add' a b := RamifiedQuadRing.ext (by simp) (by simp)

/-- Functorial ring homomorphism on `RamifiedQuadRing` induced by a base ring homomorphism
$f : R \to+* S$ (`\label{def:uh-ramified-quad-ring}`). -/
def mapRingHom {R : Type u} [CommRing R] {S : Type v} [CommRing S] {d : ℕ} (f : R →+* S) :
    RamifiedQuadRing R d →+* RamifiedQuadRing S d where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := RamifiedQuadRing.ext f.map_one f.map_zero
  map_mul' x y :=
    RamifiedQuadRing.ext (by simp [map_sub, map_mul, map_natCast]) (by simp [map_add, map_mul])
  map_zero' := RamifiedQuadRing.ext f.map_zero f.map_zero
  map_add' x y := RamifiedQuadRing.ext (f.map_add x.re y.re) (f.map_add x.im y.im)

section QuadNormStructure

variable {R : Type u} [CommRing R] {d : ℕ}

@[simp] lemma scalar_re (a : R) : (scalar (d := d) a).re = a := rfl

@[simp] lemma scalar_im (a : R) : (scalar (d := d) a).im = 0 := rfl

/-- Relative quadratic norm $N(a, b) = a^2 + d b^2 \in R$ on `RamifiedQuadRing R d`
(`\label{def:uh-ramified-quad-ring}`). -/
def quadNorm (z : RamifiedQuadRing R d) : R :=
  z.re ^ 2 + (d : R) * z.im ^ 2

/-- Explicit coordinate formula for `RamifiedQuadRing.quadNorm`. -/
lemma quadNorm_apply (z : RamifiedQuadRing R d) :
    quadNorm z = z.re ^ 2 + (d : R) * z.im ^ 2 := rfl

@[simp] lemma quadNorm_zero : quadNorm (0 : RamifiedQuadRing R d) = 0 := by simp [quadNorm]

@[simp] lemma quadNorm_one : quadNorm (1 : RamifiedQuadRing R d) = 1 := by simp [quadNorm]

@[simp] lemma quadNorm_neg (z : RamifiedQuadRing R d) : quadNorm (-z) = quadNorm z := by
  simp [quadNorm]

@[simp] lemma quadNorm_star (z : RamifiedQuadRing R d) : quadNorm (star z) = quadNorm z := by
  simp [quadNorm]

/-- Brahmagupta–Fibonacci norm multiplicativity $N(z w) = N(z) N(w)$ in `RamifiedQuadRing R d`
(`\label{lem:uh-ramified-quad-algebra}`). -/
theorem quadNorm_mul (z w : RamifiedQuadRing R d) :
    quadNorm (z * w) = quadNorm z * quadNorm w := by
  simp only [quadNorm, mul_re, mul_im]
  ring

/-- Conjugation-norm identity $\overline{z} z = (N(z), 0)$ in `RamifiedQuadRing R d`
(`\label{lem:uh-ramified-quad-algebra}`). -/
theorem star_mul_self (z : RamifiedQuadRing R d) :
    star z * z = scalar (quadNorm z) := by
  ext
  · simp only [mul_re, star_re, star_im, scalar_re, quadNorm]
    ring
  · simp only [mul_im, star_re, star_im, scalar_im]
    ring

/-- Companion norm identity $z \overline{z} = (N(z), 0)$ in `RamifiedQuadRing R d`
(`\label{lem:uh-ramified-quad-algebra}`). -/
theorem mul_star_self (z : RamifiedQuadRing R d) :
    z * star z = scalar (quadNorm z) := by
  rw [mul_comm, star_mul_self]

end QuadNormStructure

end RamifiedQuadRing

end RamifiedQuadraticRing

/-! ### 4. Congruence Unitary Finsets, Rank-2 Fibration, and Inert Lift -/

section CongruenceUnitary

universe u

/-- Finite set of norm-$1$ elements $\{z \in R[\sqrt{-d}] : N(z) = 1\}$
(`\label{def:uh-ramified-quad-ring}`). -/
def unitNormFinset (R : Type u) [CommRing R] [Fintype R] [DecidableEq R] (d : ℕ) :
    Finset (RamifiedQuadRing R d) :=
  Finset.univ.filter fun z ↦ RamifiedQuadRing.quadNorm z = 1

/-- Finite unit Hermitian sphere $\{(u_1, u_2) \in R[\sqrt{-d}]^2 : N(u_1) + N(u_2) = 1\}$ of
rank $2$ (`\label{def:uh-ramified-quad-ring}`). -/
def unitSphereTwoFinset (R : Type u) [CommRing R] [Fintype R] [DecidableEq R] (d : ℕ) :
    Finset (RamifiedQuadRing R d × RamifiedQuadRing R d) :=
  Finset.univ.filter fun u ↦
    RamifiedQuadRing.quadNorm u.1 + RamifiedQuadRing.quadNorm u.2 = 1

/-- Fiber-sum decomposition of `(unitSphereTwoFinset R d).card` over the first coordinate
(`\label{lem:uh-ramified-quad-algebra}`). -/
theorem card_unitSphereTwoFinset_eq_sum_fibers (R : Type u) [CommRing R] [Fintype R]
    [DecidableEq R] (d : ℕ) :
    (unitSphereTwoFinset R d).card =
      ∑ u₁ : RamifiedQuadRing R d,
        (Finset.univ.filter fun u₂ : RamifiedQuadRing R d ↦
          RamifiedQuadRing.quadNorm u₁ + RamifiedQuadRing.quadNorm u₂ = 1).card := by
  unfold unitSphereTwoFinset
  rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  rw [Finset.card_filter]

/-- Finite set of matrices $g \in M_n(R[\sqrt{-d}])$ preserving a Hermitian matrix $H$ via
$g^{\dagger} H g = H$ (`\label{def:uh-ramified-quad-ring}`). -/
def congruenceUnitaryFinset (R : Type u) [CommRing R] [Fintype R] [DecidableEq R] (d : ℕ)
    {n : ℕ} (H : Matrix (Fin n) (Fin n) (RamifiedQuadRing R d)) :
    Finset (Matrix (Fin n) (Fin n) (RamifiedQuadRing R d)) :=
  Finset.univ.filter fun g ↦ gᴴ * H * g = H

/-- Cardinality $\#\{g \in M_n(R[\sqrt{-d}]) : g^{\dagger} H g = H\}$ of the congruence unitary
isometry set of $H$ (`\label{def:uh-ramified-quad-ring}`). -/
def congruenceUnitaryCount (R : Type u) [CommRing R] [Fintype R] [DecidableEq R] (d : ℕ)
    {n : ℕ} (H : Matrix (Fin n) (Fin n) (RamifiedQuadRing R d)) : ℕ :=
  (congruenceUnitaryFinset R d H).card

/-- Braun local representation density ratio at congruence level $p^k$,
$\alpha_{p,k}(H) = p^{-k n^2} \#\{g \in M_n((\mathbb{Z}/p^k\mathbb{Z})[\sqrt{-d}]) :
g^{\dagger} H g = H\}$ (`\label{def:uh-ramified-quad-ring}`). -/
def braunLocalDensity (p : ℕ) [NeZero p] (k d : ℕ) {n : ℕ}
    (H : Matrix (Fin n) (Fin n) (RamifiedQuadRing (ZMod (p ^ k)) d)) : ℚ :=
  (congruenceUnitaryCount (ZMod (p ^ k)) d H : ℚ) / (p : ℚ) ^ (k * n ^ 2)

/-- Explicit quotient formula for `braunLocalDensity`. -/
lemma braunLocalDensity_div_pow (p : ℕ) [NeZero p] (k d : ℕ) {n : ℕ}
    (H : Matrix (Fin n) (Fin n) (RamifiedQuadRing (ZMod (p ^ k)) d)) :
    braunLocalDensity p k d H =
      (congruenceUnitaryCount (ZMod (p ^ k)) d H : ℚ) / (p : ℚ) ^ (k * n ^ 2) := rfl

/-- The identity matrix always belongs to `congruenceUnitaryFinset R d H`
(`\label{lem:uh-ramified-quad-algebra}`). -/
theorem one_mem_congruenceUnitaryFinset {R : Type u} [CommRing R] [Fintype R] [DecidableEq R]
    (d : ℕ) {n : ℕ} (H : Matrix (Fin n) (Fin n) (RamifiedQuadRing R d)) :
    (1 : Matrix (Fin n) (Fin n) (RamifiedQuadRing R d)) ∈ congruenceUnitaryFinset R d H := by
  simp [congruenceUnitaryFinset]

/-- Multiplicative closure of `congruenceUnitaryFinset R d H` under matrix multiplication
(`\label{lem:uh-ramified-quad-algebra}`). -/
theorem mul_mem_congruenceUnitaryFinset {R : Type u} [CommRing R] [Fintype R] [DecidableEq R]
    {d : ℕ} {n : ℕ} {H g₁ g₂ : Matrix (Fin n) (Fin n) (RamifiedQuadRing R d)}
    (hg₁ : g₁ ∈ congruenceUnitaryFinset R d H) (hg₂ : g₂ ∈ congruenceUnitaryFinset R d H) :
    g₁ * g₂ ∈ congruenceUnitaryFinset R d H := by
  rw [congruenceUnitaryFinset, Finset.mem_filter] at hg₁ hg₂ ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  calc
    (g₁ * g₂)ᴴ * H * (g₁ * g₂) = g₂ᴴ * (g₁ᴴ * H * g₁) * g₂ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = g₂ᴴ * H * g₂ := by rw [hg₁.2]
    _ = H := hg₂.2

/-- Every Hermitian matrix $H$ has at least one congruence unitary isometry (`1`), so
`0 < congruenceUnitaryCount R d H` (`\label{lem:uh-ramified-quad-algebra}`). -/
theorem congruenceUnitaryCount_pos {R : Type u} [CommRing R] [Fintype R] [DecidableEq R]
    (d : ℕ) {n : ℕ} (H : Matrix (Fin n) (Fin n) (RamifiedQuadRing R d)) :
    0 < congruenceUnitaryCount R d H :=
  Finset.card_pos.mpr ⟨1, one_mem_congruenceUnitaryFinset d H⟩

/-- Strict positivity of `braunLocalDensity p k d H` for every nonzero $p$
(`\label{lem:uh-ramified-quad-algebra}`). -/
theorem braunLocalDensity_pos (p : ℕ) [NeZero p] (k d : ℕ) {n : ℕ}
    (H : Matrix (Fin n) (Fin n) (RamifiedQuadRing (ZMod (p ^ k)) d)) :
    0 < braunLocalDensity p k d H := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  exact div_pos (Nat.cast_pos.mpr (congruenceUnitaryCount_pos d H)) (pow_pos hp_pos (k * n ^ 2))

/-- Rank-$1$ congruence unitary isometries of $I_1$ correspond bijectively to norm-$1$ elements in
`RamifiedQuadRing R d` (`\label{lem:uh-ramified-quad-algebra}`). -/
theorem congruenceUnitaryCount_fin_one_eq_card_unitNorm (R : Type u) [CommRing R] [Fintype R]
    [DecidableEq R] (d : ℕ) :
    congruenceUnitaryCount R d (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing R d)) =
      (unitNormFinset R d).card := by
  unfold congruenceUnitaryCount congruenceUnitaryFinset unitNormFinset
  refine Finset.card_bij (fun g _ ↦ g 0 0) ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmat := congr_fun (congr_fun hg.2 0) 0
    simp only [Matrix.mul_one, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hmat
    rw [RamifiedQuadRing.star_mul_self] at hmat
    exact congr_arg RamifiedQuadRing.re hmat
  · intro g₁ _ g₂ _ h
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    fin_cases j
    exact h
  · intro z hz
    rw [Finset.mem_filter] at hz
    refine ⟨Matrix.of fun _ _ ↦ z, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_one, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq]
    rw [RamifiedQuadRing.star_mul_self, hz.2]
    rfl

/-- Explicit $2 \times 2$ unitary matrix $\begin{pmatrix} u_1 & -\lambda \overline{u_2} \\
u_2 & \lambda \overline{u_1} \end{pmatrix}$ constructed from a unit-sphere vector $(u_1, u_2)$ and
a unit-norm scalar $\lambda$ (`\label{lem:uh-ramified-quad-algebra}`). -/
def rankTwoUnitaryMatrix {R : Type u} [CommRing R] {d : ℕ}
    (u : RamifiedQuadRing R d × RamifiedQuadRing R d) (lam : RamifiedQuadRing R d) :
    Matrix (Fin 2) (Fin 2) (RamifiedQuadRing R d) :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then u.1 else -lam * star u.2
    else if j = 0 then u.2 else lam * star u.1

private lemma matrix_fin_two_conjTranspose_mul_self {R : Type u} [CommRing R] {d : ℕ}
    (g : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing R d)) :
    gᴴ * (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing R d)) * g = 1 ↔
      star (g 0 0) * g 0 0 + star (g 1 0) * g 1 0 = 1 ∧
      star (g 0 0) * g 0 1 + star (g 1 0) * g 1 1 = 0 ∧
      star (g 0 1) * g 0 0 + star (g 1 1) * g 1 0 = 0 ∧
      star (g 0 1) * g 0 1 + star (g 1 1) * g 1 1 = 1 := by
  rw [Matrix.mul_one]
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    have h10 := congr_fun (congr_fun h 1) 0
    have h11 := congr_fun (congr_fun h 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply] at h00 h01 h10 h11
    refine ⟨by simpa using h00, by simpa [Fin.ext_iff] using h01,
      by simpa [Fin.ext_iff] using h10, by simpa using h11⟩
  · rintro ⟨h00, h01, h10, h11⟩
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    · fin_cases j
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply_eq]
        exact h00
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
        change star (g 0 0) * g 0 1 + star (g 1 0) * g 1 1 = (1 : Matrix _ _ _) 0 1
        rw [h01]
        rfl
    · fin_cases j
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
        change star (g 0 1) * g 0 0 + star (g 1 1) * g 1 0 = (1 : Matrix _ _ _) 1 0
        rw [h10]
        rfl
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.one_apply_eq]
        exact h11

private lemma snd_col_of_orthog {R : Type u} [CommRing R] {d : ℕ}
    {u₀ u₁ v₀ v₁ : RamifiedQuadRing R d}
    (hu : star u₀ * u₀ + star u₁ * u₁ = 1) (horth : star u₀ * v₀ + star u₁ * v₁ = 0) :
    v₀ = -(-u₁ * v₀ + u₀ * v₁) * star u₁ ∧ v₁ = (-u₁ * v₀ + u₀ * v₁) * star u₀ := by
  constructor
  · calc
      v₀ = (star u₀ * u₀ + star u₁ * u₁) * v₀ - u₀ * (star u₀ * v₀ + star u₁ * v₁) := by
        rw [hu, horth, one_mul, mul_zero, sub_zero]
      _ = -(-u₁ * v₀ + u₀ * v₁) * star u₁ := by ring
  · calc
      v₁ = (star u₀ * u₀ + star u₁ * u₁) * v₁ - u₁ * (star u₀ * v₀ + star u₁ * v₁) := by
        rw [hu, horth, one_mul, mul_zero, sub_zero]
      _ = (-u₁ * v₀ + u₀ * v₁) * star u₀ := by ring

/-- Exact rank-$2$ unitary sphere fibration over any finite commutative ring $R$:
$|\mathrm{U}_2(R[\sqrt{-d}])| = |S^3(R[\sqrt{-d}])| \cdot |\mathrm{U}_1(R[\sqrt{-d}])|$
(`\label{lem:uh-ramified-quad-algebra}`). -/
theorem congruenceUnitaryCount_fin_two_eq_mul (R : Type u) [CommRing R] [Fintype R]
    [DecidableEq R] (d : ℕ) :
    congruenceUnitaryCount R d (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing R d)) =
      (unitSphereTwoFinset R d).card * (unitNormFinset R d).card := by
  rw [← Finset.card_product]
  unfold congruenceUnitaryCount
  refine Finset.card_bij
    (fun g _ ↦ ((g 0 0, g 1 0), -g 1 0 * g 0 1 + g 0 0 * g 1 1)) ?_ ?_ ?_
  · intro g hg
    rw [congruenceUnitaryFinset, Finset.mem_filter] at hg
    obtain ⟨h00, h01, _, h11⟩ := (matrix_fin_two_conjTranspose_mul_self g).mp hg.2
    rw [Finset.mem_product, unitSphereTwoFinset, unitNormFinset, Finset.mem_filter,
      Finset.mem_filter]
    have hu : RamifiedQuadRing.quadNorm (g 0 0) + RamifiedQuadRing.quadNorm (g 1 0) = 1 := by
      rw [RamifiedQuadRing.star_mul_self, RamifiedQuadRing.star_mul_self, ← map_add] at h00
      exact congr_arg RamifiedQuadRing.re h00
    refine ⟨⟨Finset.mem_univ _, hu⟩, ⟨Finset.mem_univ _, ?_⟩⟩
    set lam : RamifiedQuadRing R d := -g 1 0 * g 0 1 + g 0 0 * g 1 1
    have hlag : star lam * lam =
        (star (g 0 0) * g 0 0 + star (g 1 0) * g 1 0) *
          (star (g 0 1) * g 0 1 + star (g 1 1) * g 1 1) -
        star (star (g 0 0) * g 0 1 + star (g 1 0) * g 1 1) *
          (star (g 0 0) * g 0 1 + star (g 1 0) * g 1 1) := by
      simp only [lam, star_add, star_mul, star_neg, star_star]
      ring
    have hlam1 : star lam * lam = 1 := by
      rw [hlag, h00, h11, h01, star_zero, zero_mul, mul_one, sub_zero]
    rw [RamifiedQuadRing.star_mul_self] at hlam1
    exact congr_arg RamifiedQuadRing.re hlam1
  · intro g₁ hg₁ g₂ hg₂ heq
    rw [congruenceUnitaryFinset, Finset.mem_filter] at hg₁ hg₂
    obtain ⟨h1_00, h1_01, _, _⟩ := (matrix_fin_two_conjTranspose_mul_self g₁).mp hg₁.2
    obtain ⟨h2_00, h2_01, _, _⟩ := (matrix_fin_two_conjTranspose_mul_self g₂).mp hg₂.2
    have hu0 : g₁ 0 0 = g₂ 0 0 := congr_arg (fun p ↦ p.1.1) heq
    have hu1 : g₁ 1 0 = g₂ 1 0 := congr_arg (fun p ↦ p.1.2) heq
    have hlam : -g₁ 1 0 * g₁ 0 1 + g₁ 0 0 * g₁ 1 1 =
        -g₂ 1 0 * g₂ 0 1 + g₂ 0 0 * g₂ 1 1 := congr_arg Prod.snd heq
    obtain ⟨hv0_1, hv1_1⟩ := snd_col_of_orthog h1_00 h1_01
    obtain ⟨hv0_2, hv1_2⟩ := snd_col_of_orthog h2_00 h2_01
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    · fin_cases j
      · exact hu0
      · change g₁ 0 1 = g₂ 0 1
        rw [hv0_1, hv0_2, hlam, hu1]
    · fin_cases j
      · exact hu1
      · change g₁ 1 1 = g₂ 1 1
        rw [hv1_1, hv1_2, hlam, hu0]
  · rintro ⟨u, lam⟩ hmem
    rw [Finset.mem_product, unitSphereTwoFinset, unitNormFinset, Finset.mem_filter,
      Finset.mem_filter] at hmem
    have hu_sum : star u.1 * u.1 + star u.2 * u.2 = 1 := by
      rw [RamifiedQuadRing.star_mul_self, RamifiedQuadRing.star_mul_self, ← map_add, hmem.1.2]
      rfl
    have hlam_norm : star lam * lam = 1 := by
      rw [RamifiedQuadRing.star_mul_self, hmem.2.2]
      rfl
    refine ⟨rankTwoUnitaryMatrix u lam, ?_, ?_⟩
    · rw [congruenceUnitaryFinset, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [matrix_fin_two_conjTranspose_mul_self]
      have e00 : rankTwoUnitaryMatrix u lam 0 0 = u.1 := rfl
      have e10 : rankTwoUnitaryMatrix u lam 1 0 = u.2 := rfl
      have e01 : rankTwoUnitaryMatrix u lam 0 1 = -lam * star u.2 := rfl
      have e11 : rankTwoUnitaryMatrix u lam 1 1 = lam * star u.1 := rfl
      rw [e00, e10, e01, e11]
      refine ⟨hu_sum, by ring, ?_, ?_⟩
      · simp only [star_mul, star_neg, star_star]
        ring
      · calc
          star (-lam * star u.2) * (-lam * star u.2) +
              star (lam * star u.1) * (lam * star u.1)
            = (star lam * lam) * (star u.1 * u.1 + star u.2 * u.2) := by
              simp only [star_mul, star_neg, star_star]
              ring
          _ = 1 := by rw [hlam_norm, hu_sum, mul_one]
    · have e00 : rankTwoUnitaryMatrix u lam 0 0 = u.1 := rfl
      have e10 : rankTwoUnitaryMatrix u lam 1 0 = u.2 := rfl
      have e01 : rankTwoUnitaryMatrix u lam 0 1 = -lam * star u.2 := rfl
      have e11 : rankTwoUnitaryMatrix u lam 1 1 = lam * star u.1 := rfl
      rw [e00, e10, e01, e11]
      have hdet : -u.2 * (-lam * star u.2) + u.1 * (lam * star u.1) = lam := by
        calc
          -u.2 * (-lam * star u.2) + u.1 * (lam * star u.1)
            = lam * (star u.1 * u.1 + star u.2 * u.2) := by ring
          _ = lam := by rw [hu_sum, mul_one]
      rw [hdet]

private lemma card_unitNorm_zmod3p1_d1 :
    (unitNormFinset (ZMod (3 ^ 1)) 1).card = 4 := by decide

private lemma card_unitSphereTwo_zmod3p1_d1 :
    (unitSphereTwoFinset (ZMod (3 ^ 1)) 1).card = 24 := by decide

/-- At the inert prime $p = 3$ of $\mathbb{Q}(i)$ ($\mathbb{Z}[i]/(3) \cong \mathbb{F}_9$), the
Braun local density at ranks $1$ ($4/3$) and $2$ ($32/27$) equals `unramifiedUnitaryDensity`
with no parahoric index factor of $2$ (`\label{thm:uh-inert-braun-lift}`). -/
theorem braunLocalDensity_gaussian_inert_mod3_eq_euler :
    braunLocalDensity 3 1 1
        (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (3 ^ 1)) 1)) =
      unramifiedUnitaryDensity chiModFour 1 3 ∧
    braunLocalDensity 3 1 1
        (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (3 ^ 1)) 1)) =
      unramifiedUnitaryDensity chiModFour 2 3 := by
  have hchi3 : chiModFour ((3 : ℕ) : ZMod 4) = -1 := by
    have h3 : chiModFourInt 3 = -1 := rfl
    simp [chiModFour, h3]
  rw [braunLocalDensity_div_pow, braunLocalDensity_div_pow]
  rw [congruenceUnitaryCount_fin_one_eq_card_unitNorm, card_unitNorm_zmod3p1_d1]
  rw [congruenceUnitaryCount_fin_two_eq_mul, card_unitSphereTwo_zmod3p1_d1,
    card_unitNorm_zmod3p1_d1]
  rw [unramifiedUnitaryDensity_succ, unramifiedUnitaryDensity_succ,
    unramifiedUnitaryDensity_succ, unramifiedUnitaryDensity_zero, hchi3]
  norm_num

end CongruenceUnitary

end NumberTheory.HermitianLattices
