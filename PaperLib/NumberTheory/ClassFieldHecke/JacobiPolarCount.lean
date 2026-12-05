module

public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced

import PaperLib.NumberTheory.GaussSum.Basic
import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Lattice
import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.OverorderPicard
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Weak Jacobi Polarity Counts and the Skoruppa–Zagier Class-Number Identity

This module defines the weak Jacobi dimension formula `weakJacobiDimNat`, the rational sawtooth
function `sawtoothRat`, the largest square divisor `maxSquareDivisor`, the orbifold-weighted
primitive class number `jacobiOrbifoldClassNumber`, the Skoruppa–Zagier / Manschot closed-form
polarity expression `jacobiPolarFormula`, and the combinatorial polar orbit count
`jacobiPolarOrbitCount` (together with `jacobiPolarIndexSet`), and proves unconditionally for every
index `m ≥ 1` the exact identity

`jacobiPolarFormula m = (jacobiPolarOrbitCount m : ℚ)`.

The proof is completely finite: after splitting each polar orbit summand via `sawtoothRat`,
evaluating the square-divisibility count via `maxSquareDivisor`, and symmetrizing the sawtooth sum
over `range (4 * m)`, the identity reduces to
`-(∑ l ∈ range N, (sawtoothRat ((l : ℚ) ^ 2 / N) : ℝ)) =`
`∑ d ∈ N.divisors, jacobiOrbifoldClassNumber d`.
The finite Fourier transform of cotangents (`TauCeti.sum_pi_mul_cot_pi_mul_val_div_mul_stdAddChar`)
converts the left-hand side into a finite cotangent sum weighted by imaginary parts of quadratic
Gauss sums (`GaussSum.genQuadGaussSum`), which group by `d = N / gcd k N`, evaluate via
`GaussSum.genQuadGaussSum_zero_linear` to Kronecker-weighted cotangent sums, and match
`jacobiOrbifoldClassNumber d` through Dirichlet's class-number formula, `LFunction_changeLevel`,
and the quadratic-order conductor formula `card_pic_intAddMulOrder_mul_relIndex_mul_prod_eq`.

## Main declarations

- `TauCeti.weakJacobiDimNat`, `TauCeti.sawtoothRat`, `TauCeti.maxSquareDivisor`,
  `TauCeti.jacobiOrbifoldClassNumber`, `TauCeti.jacobiPolarFormula`,
  `TauCeti.jacobiPolarOrbitCount`, `TauCeti.jacobiPolarIndexSet`.
- `TauCeti.jacobiPolarFormula_eq_orbitCount_of_le_thirteen`,
  `TauCeti.jacobiPolarFormula_zero_ne_orbitCount`,
  `TauCeti.jacobiPolarFormula_le_weakJacobiDimNat_iff`.
- `TauCeti.jacobiPolarFormula_eq_orbitCount`: the general Skoruppa–Zagier polarity identity
  `jacobiPolarFormula m = (jacobiPolarOrbitCount m : ℚ)` for every `m ≥ 1`.
-/

public section

open Finset
open scoped BigOperators NumberField Real

namespace TauCeti

/-! ### 1. Weak Jacobi Polarity Definitions and standard Lean axioms Lemmas -/

section WeakJacobiPolarity

/-- Dimension formula $J(m) = \lfloor m^2 / 12 + m / 2 + 1 \rfloor = (m^2 + 6m) / 12 + 1$. -/
def weakJacobiDimNat (m : ℕ) : ℕ := (m ^ 2 + 6 * m) / 12 + 1

/-- Explicit definition of `TauCeti.weakJacobiDimNat`. -/
theorem weakJacobiDimNat_def (m : ℕ) : weakJacobiDimNat m = (m ^ 2 + 6 * m) / 12 + 1 := by rfl

@[simp, grind =] theorem weakJacobiDimNat_zero : weakJacobiDimNat 0 = 1 := by rfl

/-- Agreement of `weakJacobiDimNat m` with $\lfloor m^2 / 12 + m / 2 + 1 \rfloor$. -/
theorem weakJacobiDimNat_eq_rat_floor (m : ℕ) :
    (weakJacobiDimNat m : ℤ) = ⌊(m : ℚ) ^ 2 / 12 + (m : ℚ) / 2 + 1⌋ := by
  rw [weakJacobiDimNat_def, show (m : ℚ) ^ 2 / 12 + (m : ℚ) / 2 + 1 =
      (((m ^ 2 + 6 * m + 12 : ℕ) : ℚ) / 12) by push_cast; ring]
  have hfl : ⌊(((m ^ 2 + 6 * m + 12 : ℕ) : ℚ) / 12)⌋ =
      (((m ^ 2 + 6 * m + 12) / 12 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, le_div_iff₀ (by norm_num : (0 : ℚ) < 12),
      div_lt_iff₀ (by norm_num : (0 : ℚ) < 12)]
    have := Nat.lt_div_mul_add (a := m ^ 2 + 6 * m + 12) (b := 12) (by decide)
    exact ⟨by exact_mod_cast Nat.div_mul_le_self (m ^ 2 + 6 * m + 12) 12,
      by exact_mod_cast (by omega : m ^ 2 + 6 * m + 12 < ((m ^ 2 + 6 * m + 12) / 12 + 1) * 12)⟩
  rw [hfl]; omega

/-- Sawtooth function $((x)) = x - (\lceil x \rceil + \lfloor x \rfloor) / 2$ on $\mathbb{Q}$. -/
def sawtoothRat (x : ℚ) : ℚ := x - (1 / 2 : ℚ) * ((⌈x⌉ : ℚ) + (⌊x⌋ : ℚ))

/-- Explicit definition of `TauCeti.sawtoothRat`. -/
theorem sawtoothRat_def (x : ℚ) :
    sawtoothRat x = x - (1 / 2 : ℚ) * ((⌈x⌉ : ℚ) + (⌊x⌋ : ℚ)) := by rfl

@[simp, grind =] theorem sawtoothRat_intCast (k : ℤ) : sawtoothRat (k : ℚ) = 0 := by
  simp [sawtoothRat_def]; ring

private lemma sawtoothRat_nat_add_frac {q : ℕ} {t : ℚ} (ht0 : 0 < t) (ht1 : t < 1) :
    sawtoothRat ((q : ℚ) + t) = t - 1 / 2 := by
  have hfl : ⌊(q : ℚ) + t⌋ = (q : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hcl : ⌈(q : ℚ) + t⌉ = (q : ℤ) + 1 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [sawtoothRat_def, hfl, hcl]; push_cast; ring

/-- Periodic evaluation of $4\,((m / 4))$ modulo $4$. -/
theorem four_mul_sawtoothRat_div_four (m : ℕ) :
    4 * sawtoothRat ((m : ℚ) / 4) =
      if m % 4 = 0 then 0 else if m % 4 = 1 then -1 else if m % 4 = 2 then 0 else 1 := by
  let q : ℕ := m / 4; let r : ℕ := m % 4
  have hr4 : r < 4 := Nat.mod_lt m (by decide)
  have hm_eq : m = 4 * q + r := (Nat.div_add_mod m 4).symm
  rw [hm_eq]; interval_cases r
  · rw [show ((4 * q + 0 : ℕ) : ℚ) / 4 = ((q : ℤ) : ℚ) by push_cast; ring, sawtoothRat_intCast]
    simp
  · rw [show ((4 * q + 1 : ℕ) : ℚ) / 4 = (q : ℚ) + 1 / 4 by push_cast; ring,
      sawtoothRat_nat_add_frac (by norm_num) (by norm_num)]; simp [Nat.add_mod]; norm_num
  · rw [show ((4 * q + 2 : ℕ) : ℚ) / 4 = (q : ℚ) + 1 / 2 by push_cast; ring,
      sawtoothRat_nat_add_frac (by norm_num) (by norm_num)]; simp [Nat.add_mod]
  · rw [show ((4 * q + 3 : ℕ) : ℚ) / 4 = (q : ℚ) + 3 / 4 by push_cast; ring,
      sawtoothRat_nat_add_frac (by norm_num) (by norm_num)]; simp [Nat.add_mod]; norm_num

private lemma sawtoothRat_div_four_le_quarter (m : ℕ) : sawtoothRat ((m : ℚ) / 4) ≤ 1 / 4 := by
  have h := four_mul_sawtoothRat_div_four m; split_ifs at h <;> linarith

/-- Largest natural number $b$ whose square divides $m$ ($0$ at $m = 0$). -/
def maxSquareDivisor (m : ℕ) : ℕ := ((Finset.Icc 1 m).filter (fun b : ℕ ↦ b ^ 2 ∣ m)).sup id

/-- Explicit definition of `TauCeti.maxSquareDivisor`. -/
theorem maxSquareDivisor_def (m : ℕ) :
    maxSquareDivisor m = ((Finset.Icc 1 m).filter (fun b : ℕ ↦ b ^ 2 ∣ m)).sup id := by rfl

@[simp, grind =] theorem maxSquareDivisor_zero : maxSquareDivisor 0 = 0 := by decide

/-- For every $m \in \mathbb{N}$, `maxSquareDivisor m ^ 2 ≤ m`. -/
theorem sq_maxSquareDivisor_le (m : ℕ) : maxSquareDivisor m ^ 2 ≤ m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [maxSquareDivisor_def]
    have hle : ((Finset.Icc 1 m).filter (fun b : ℕ ↦ b ^ 2 ∣ m)).sup id ≤ Nat.sqrt m := by
      refine Finset.sup_le fun b hb ↦ ?_; simp only [id_eq]
      exact Nat.le_sqrt.mpr
        (by linarith [sq b, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Finset.mem_filter.mp hb).2])
    exact le_trans (Nat.pow_le_pow_left hle 2) (Nat.sqrt_le' m)

/-- Orbifold-weighted primitive class number $h^*(d) \in \mathbb{Q}$ on `primitiveReducedForms`. -/
def jacobiOrbifoldClassNumber (d : ℕ) : ℚ :=
  if d = 3 then 1 / 3 else if d = 4 then 1 / 2 else (#(primitiveReducedForms d) : ℚ)

/-- Explicit definition of `TauCeti.jacobiOrbifoldClassNumber`. -/
theorem jacobiOrbifoldClassNumber_def (d : ℕ) :
    jacobiOrbifoldClassNumber d =
      if d = 3 then 1 / 3 else if d = 4 then 1 / 2 else (#(primitiveReducedForms d) : ℚ) := by rfl

@[simp, grind =] theorem jacobiOrbifoldClassNumber_three :
    jacobiOrbifoldClassNumber 3 = 1 / 3 := by rfl

@[simp, grind =] theorem jacobiOrbifoldClassNumber_four :
    jacobiOrbifoldClassNumber 4 = 1 / 2 := by rfl

/-- Nonnegativity of `jacobiOrbifoldClassNumber d`. -/
theorem jacobiOrbifoldClassNumber_nonneg (d : ℕ) : 0 ≤ jacobiOrbifoldClassNumber d := by
  rw [jacobiOrbifoldClassNumber_def]; split_ifs <;> positivity

/-- Closed-form Skoruppa–Zagier / Manschot class-number expression $P(m) \in \mathbb{Q}$ for
independent polar terms of a weight-$0$, index-$m$ weak Jacobi form ($m \ge 1$). -/
def jacobiPolarFormula (m : ℕ) : ℚ :=
  (m : ℚ) ^ 2 / 12 + 5 * (m : ℚ) / 8 +
    (1 / 4 : ℚ) * (∑ d ∈ (4 * m).divisors, jacobiOrbifoldClassNumber d) -
    (1 / 2 : ℚ) * ((maxSquareDivisor m / 2 : ℕ) : ℚ) -
    (1 / 2 : ℚ) * sawtoothRat ((m : ℚ) / 4) + 1 / 24

/-- Explicit definition of `TauCeti.jacobiPolarFormula`. -/
theorem jacobiPolarFormula_def (m : ℕ) :
    jacobiPolarFormula m = (m : ℚ) ^ 2 / 12 + 5 * (m : ℚ) / 8 +
      (1 / 4 : ℚ) * (∑ d ∈ (4 * m).divisors, jacobiOrbifoldClassNumber d) -
      (1 / 2 : ℚ) * ((maxSquareDivisor m / 2 : ℕ) : ℚ) -
      (1 / 2 : ℚ) * sawtoothRat ((m : ℚ) / 4) + 1 / 24 := by rfl

@[simp, grind =] theorem jacobiPolarFormula_zero : jacobiPolarFormula 0 = 1 / 24 := by
  rw [jacobiPolarFormula_def, sawtoothRat_def]; simp

private def twentyFourMulPolarInt (m : ℕ) : ℤ :=
  2 * (m : ℤ) ^ 2 + 15 * (m : ℤ) + (∑ d ∈ (4 * m).divisors,
      if d = 3 then (2 : ℤ) else if d = 4 then 3 else 6 * (#(primitiveReducedForms d) : ℤ)) -
    12 * ((maxSquareDivisor m / 2 : ℕ) : ℤ) -
    3 * (if m % 4 = 0 then (0 : ℤ) else if m % 4 = 1 then -1 else if m % 4 = 2 then 0 else 1) + 1

private lemma twentyFour_mul_jacobiPolarFormula (m : ℕ) :
    24 * jacobiPolarFormula m = (twentyFourMulPolarInt m : ℚ) := by
  have hsaw := four_mul_sawtoothRat_div_four m
  have hq : (if m % 4 = 0 then (0 : ℚ) else if m % 4 = 1 then -1
      else if m % 4 = 2 then 0 else 1) = (Int.cast (if m % 4 = 0 then (0 : ℤ)
        else if m % 4 = 1 then -1 else if m % 4 = 2 then 0 else 1) : ℚ) := by split_ifs <;> simp
  have h12 : (12 : ℚ) * sawtoothRat ((m : ℚ) / 4) = 3 * (Int.cast (if m % 4 = 0 then (0 : ℤ)
      else if m % 4 = 1 then -1 else if m % 4 = 2 then 0 else 1) : ℚ) := by
    linear_combination 3 * hsaw + 3 * hq
  have hsum : (6 : ℚ) * (∑ d ∈ (4 * m).divisors, jacobiOrbifoldClassNumber d) =
      (Int.cast (∑ d ∈ (4 * m).divisors, if d = 3 then (2 : ℤ) else if d = 4 then 3
        else 6 * (#(primitiveReducedForms d) : ℤ)) : ℚ) := by
    rw [Finset.mul_sum, Int.cast_sum]
    exact sum_congr rfl fun d _ ↦ by rw [jacobiOrbifoldClassNumber_def]; split_ifs <;> norm_num
  rw [jacobiPolarFormula_def, twentyFourMulPolarInt]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one]; linear_combination hsum - h12

/-- Combinatorial count $P_{\mathrm{orb}}(m) = \sum_{\ell=1}^m (\lfloor (\ell^2 - 1)/(4m) \rfloor
+ 1)$ of independent polar index orbits. -/
def jacobiPolarOrbitCount (m : ℕ) : ℕ := ∑ l ∈ Finset.Icc 1 m, ((l ^ 2 - 1) / (4 * m) + 1)

/-- Explicit definition of `TauCeti.jacobiPolarOrbitCount`. -/
theorem jacobiPolarOrbitCount_def (m : ℕ) :
    jacobiPolarOrbitCount m = ∑ l ∈ Finset.Icc 1 m, ((l ^ 2 - 1) / (4 * m) + 1) := by rfl

@[simp, grind =] theorem jacobiPolarOrbitCount_zero : jacobiPolarOrbitCount 0 = 0 := by decide

/-- Finite set of polar Fourier index pairs $(n, \ell)$ in $-m \le \ell \le -1$,
$4 m n - \ell^2 < 0$. -/
def jacobiPolarIndexSet (m : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Icc 1 m).biUnion fun l : ℕ ↦
    (Finset.Icc 0 ((l ^ 2 - 1) / (4 * m))).image fun n : ℕ ↦ (n, -(l : ℤ))

/-- Explicit definition of `TauCeti.jacobiPolarIndexSet`. -/
theorem jacobiPolarIndexSet_def (m : ℕ) :
    jacobiPolarIndexSet m = (Finset.Icc 1 m).biUnion fun l : ℕ ↦
      (Finset.Icc 0 ((l ^ 2 - 1) / (4 * m))).image fun n : ℕ ↦ (n, -(l : ℤ)) := by rfl

@[simp, grind =] theorem jacobiPolarIndexSet_zero : jacobiPolarIndexSet 0 = ∅ := by decide

/-- For $m \ge 1$, `jacobiPolarIndexSet m` consists of $(n, \ell)$ with $-m \le \ell \le -1$ and
$4 m n - \ell^2 < 0$. -/
theorem mem_jacobiPolarIndexSet_iff {m : ℕ} (hm : 1 ≤ m) {p : ℕ × ℤ} :
    p ∈ jacobiPolarIndexSet m ↔
      -(m : ℤ) ≤ p.2 ∧ p.2 ≤ -1 ∧ 4 * (m : ℤ) * (p.1 : ℤ) - p.2 ^ 2 < 0 := by
  rcases p with ⟨n, l⟩
  simp only [jacobiPolarIndexSet_def, mem_biUnion, mem_Icc, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨ha1, ham⟩, b, ⟨_, hb⟩, rfl, rfl⟩
    have hcast : ((b * (4 * m) : ℕ) : ℤ) ≤ ((a ^ 2 - 1 : ℕ) : ℤ) := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by omega)).mp hb
    rw [Nat.cast_sub (by nlinarith : 1 ≤ a ^ 2)] at hcast; push_cast at hcast
    exact ⟨by omega, by omega, by rw [neg_sq]; linarith⟩
  · rintro ⟨hlm, hl1, hpol⟩
    refine ⟨(-l).toNat, ⟨by omega, by omega⟩, n, ⟨Nat.zero_le n, ?_⟩, rfl, by omega⟩
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hZ : ((n * (4 * m) : ℕ) : ℤ) ≤ (((-l).toNat ^ 2 - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by nlinarith [show 1 ≤ (-l).toNat by omega] : 1 ≤ (-l).toNat ^ 2)]
      push_cast; rw [Int.toNat_of_nonneg (by omega), neg_sq]; linarith
    exact_mod_cast hZ

@[simp, grind =] theorem card_jacobiPolarIndexSet (m : ℕ) :
    (jacobiPolarIndexSet m).card = jacobiPolarOrbitCount m := by
  rw [jacobiPolarIndexSet_def, jacobiPolarOrbitCount_def, card_biUnion]
  · exact sum_congr rfl fun l _ ↦ by
      rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Icc, tsub_zero]
  · intro l₁ _ l₂ _ hne s hs₁ hs₂ x hx
    obtain ⟨_, _, heq₁⟩ := mem_image.mp (hs₁ hx); obtain ⟨_, _, heq₂⟩ := mem_image.mp (hs₂ hx)
    exact False.elim (hne (by have := congrArg Prod.snd (heq₁.trans heq₂.symm); omega))

/-- Unconditional verification under standard Lean axioms of $P(m) = P_{\mathrm{orb}}(m)$ for $1
\le m \le 13$. -/
theorem jacobiPolarFormula_eq_orbitCount_of_le_thirteen {m : ℕ} (hm1 : 1 ≤ m) (hm13 : m ≤ 13) :
    jacobiPolarFormula m = (jacobiPolarOrbitCount m : ℚ) := by
  have h24 : twentyFourMulPolarInt m = 24 * (jacobiPolarOrbitCount m : ℤ) := by
    interval_cases m <;> decide +kernel
  have hq : 24 * jacobiPolarFormula m = 24 * (jacobiPolarOrbitCount m : ℚ) := by
    rw [twentyFour_mul_jacobiPolarFormula, h24]; push_cast; rfl
  linarith

/-- Sharpness at $m = 0$ (under standard Lean axioms): $P(0) = 1/24 \ne 0 = P_{\mathrm{orb}}(0)$.
-/
theorem jacobiPolarFormula_zero_ne_orbitCount :
    jacobiPolarFormula 0 ≠ (jacobiPolarOrbitCount 0 : ℚ) := by norm_num

/-- Under standard Lean axioms, polarity threshold: for $m \ge 1$, $P(m) \le J(m) \iff m \in \{1,
2, 3, 4\}$. -/
theorem jacobiPolarFormula_le_weakJacobiDimNat_iff {m : ℕ} (hm : 1 ≤ m) :
    jacobiPolarFormula m ≤ (weakJacobiDimNat m : ℚ) ↔ m ∈ ({1, 2, 3, 4} : Finset ℕ) := by
  rcases le_or_gt m 13 with hm13 | hm14
  · rw [jacobiPolarFormula_eq_orbitCount_of_le_thirteen hm hm13]; norm_cast
    interval_cases m <;> decide
  · refine ⟨fun hle ↦ ?_, fun hmem ↦ by simp only [mem_insert, mem_singleton] at hmem; omega⟩
    exfalso
    have hsum_ge : (1 / 2 : ℚ) ≤ ∑ d ∈ (4 * m).divisors, jacobiOrbifoldClassNumber d :=
      Finset.single_le_sum (fun d _ ↦ jacobiOrbifoldClassNumber_nonneg d)
        (Nat.mem_divisors.mpr ⟨⟨m, rfl⟩, by omega⟩)
    have hsaw := sawtoothRat_div_four_le_quarter m
    have hJ_le : (weakJacobiDimNat m : ℚ) ≤ (m : ℚ) ^ 2 / 12 + (m : ℚ) / 2 + 1 := by
      rw [weakJacobiDimNat_def, Nat.cast_add, Nat.cast_one]
      have hq : (((m ^ 2 + 6 * m) / 12 : ℕ) : ℚ) ≤ (((m ^ 2 + 6 * m : ℕ) : ℚ)) / 12 :=
        (le_div_iff₀ (by norm_num : (0 : ℚ) < 12)).mpr
          (by exact_mod_cast Nat.div_mul_le_self (m ^ 2 + 6 * m) 12)
      push_cast at hq; linarith
    rw [jacobiPolarFormula_def] at hle
    rcases le_or_gt m 15 with hm15 | hm16
    · have hb_le3 : maxSquareDivisor m ≤ 3 := by nlinarith [sq_maxSquareDivisor_le m]
      have hb2_le1 : ((maxSquareDivisor m / 2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast (by omega : _ ≤ 1)
      have hmR : (14 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm14
      linarith
    · have hb_sq : ((maxSquareDivisor m : ℚ)) ^ 2 ≤ (m : ℚ) := by
        exact_mod_cast sq_maxSquareDivisor_le m
      have hb_le : 8 * (maxSquareDivisor m : ℚ) ≤ (m : ℚ) + 16 := by
        linarith [sq_nonneg ((maxSquareDivisor m : ℚ) - 4)]
      have hb2_le : ((maxSquareDivisor m / 2 : ℕ) : ℚ) ≤ (maxSquareDivisor m : ℚ) / 2 :=
        (le_div_iff₀ (by norm_num : (0 : ℚ) < 2)).mpr
          (by exact_mod_cast Nat.div_mul_le_self (maxSquareDivisor m) 2)
      have hmR : (16 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm16
      linarith

end WeakJacobiPolarity

/-! ### 2. Combinatorial Decomposition and Sawtooth Reduction -/

section PolarityProof

private lemma sawtoothRat_add_int (x : ℚ) (k : ℤ) : sawtoothRat (x + k) = sawtoothRat x := by
  rw [sawtoothRat_def, sawtoothRat_def, Int.ceil_add_intCast, Int.floor_add_intCast]
  push_cast
  ring

private lemma sawtoothRat_div_nat {a N : ℕ} (hN : 0 < N) :
    sawtoothRat ((a : ℚ) / N) = if N ∣ a then 0 else ((a % N : ℕ) : ℚ) / N - 1 / 2 := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdiv : (a : ℚ) = (N : ℚ) * ((a / N : ℕ) : ℚ) + ((a % N : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod a N).symm
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    rw [show ((N * q : ℕ) : ℚ) / N = ((q : ℤ) : ℚ) by push_cast; field_simp, sawtoothRat_intCast]
  · have hrem_pos : 0 < a % N := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hdvd)
    have hrem_lt : a % N < N := Nat.mod_lt a hN
    have hfrac : (a : ℚ) / N = ((a / N : ℕ) : ℚ) + ((a % N : ℕ) : ℚ) / N := by
      rw [hdiv]; field_simp
    rw [hfrac]
    exact sawtoothRat_nat_add_frac
      (div_pos (Nat.cast_pos.mpr hrem_pos) (Nat.cast_pos.mpr hN))
      ((div_lt_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_lt.mpr hrem_lt))

private lemma polarTerm_eq_sawtooth {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) :
    (((l ^ 2 - 1) / (4 * m) + 1 : ℕ) : ℚ) =
      (l : ℚ) ^ 2 / (4 * m) - sawtoothRat ((l : ℚ) ^ 2 / (4 * m)) + 1 / 2 -
        if 4 * m ∣ l ^ 2 then (1 / 2 : ℚ) else 0 := by
  have h4m_pos : 0 < 4 * m := by omega
  have h4m_ne : (4 * (m : ℚ)) ≠ 0 := by positivity
  have hsaw : sawtoothRat ((l : ℚ) ^ 2 / (4 * m)) =
      if 4 * m ∣ l ^ 2 then 0 else ((l ^ 2 % (4 * m) : ℕ) : ℚ) / (4 * m) - 1 / 2 := by
    have h := sawtoothRat_div_nat (a := l ^ 2) (N := 4 * m) h4m_pos
    simpa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h
  rw [hsaw]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 1 ≤ q := by
      have hl2 : 1 ≤ l ^ 2 := by nlinarith
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hq; omega
      · omega
    have hsub : (l ^ 2 - 1) / (4 * m) + 1 = q := by
      have h1 : l ^ 2 - 1 = (4 * m) * (q - 1) + (4 * m - 1) := by
        rw [hq, Nat.mul_sub_left_distrib, mul_one]
        have : 4 * m ≤ 4 * m * q := Nat.le_mul_of_pos_right (4 * m) hq_pos
        omega
      rw [h1, Nat.mul_add_div h4m_pos, Nat.div_eq_of_lt (by omega : 4 * m - 1 < 4 * m), add_zero]
      omega
    have hqQ : (l : ℚ) ^ 2 / (4 * m) = (q : ℚ) := by
      have hq' : (l : ℚ) ^ 2 = 4 * (m : ℚ) * (q : ℚ) := by exact_mod_cast hq
      rw [hq']; field_simp
    rw [hsub, hqQ]; ring
  · have hrem_pos : 1 ≤ l ^ 2 % (4 * m) :=
      Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hdvd)
    have hrem_lt : l ^ 2 % (4 * m) < 4 * m := Nat.mod_lt (l ^ 2) h4m_pos
    have hsub : (l ^ 2 - 1) / (4 * m) = l ^ 2 / (4 * m) := by
      have h1 : l ^ 2 - 1 = (4 * m) * (l ^ 2 / (4 * m)) + (l ^ 2 % (4 * m) - 1) := by
        have hdm := Nat.div_add_mod (l ^ 2) (4 * m)
        omega
      rw [h1, Nat.mul_add_div h4m_pos,
        Nat.div_eq_of_lt (by omega : l ^ 2 % (4 * m) - 1 < 4 * m), add_zero]
    have hdivQ : (l : ℚ) ^ 2 =
        4 * (m : ℚ) * ((l ^ 2 / (4 * m) : ℕ) : ℚ) + ((l ^ 2 % (4 * m) : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod (l ^ 2) (4 * m)).symm
    rw [hsub, Nat.cast_add, Nat.cast_one, hdivQ]
    field_simp
    ring

private lemma sum_Icc_sq_rat (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 m, (l : ℚ) ^ 2 = (m : ℚ) * (m + 1) * (2 * m + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    ring

private lemma sum_Icc_sq_div_four_mul {m : ℕ} (hm : 1 ≤ m) :
    ∑ l ∈ Finset.Icc 1 m, (l : ℚ) ^ 2 / (4 * (m : ℚ)) =
      (m : ℚ) ^ 2 / 12 + (m : ℚ) / 8 + 1 / 24 := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.sum_div, sum_Icc_sq_rat]
  field_simp
  ring

private lemma maxSquareDivisor_spec {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ maxSquareDivisor m ∧ maxSquareDivisor m ^ 2 ∣ m ∧
      Squarefree (m / maxSquareDivisor m ^ 2) := by
  set S : Finset ℕ := (Finset.Icc 1 m).filter (fun b : ℕ ↦ b ^ 2 ∣ m)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, one_dvd m⟩
  obtain ⟨b, hbS, hbeq⟩ := Finset.exists_mem_eq_sup S ⟨1, h1S⟩ id
  have hbm : maxSquareDivisor m = b := by rw [maxSquareDivisor_def, hbeq]; rfl
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbS).1).1
  have hbdvd : b ^ 2 ∣ m := (Finset.mem_filter.mp hbS).2
  rw [hbm]
  refine ⟨hb1, hbdvd, ?_⟩
  intro d hd
  have hbm_eq : b ^ 2 * (m / b ^ 2) = m := Nat.mul_div_cancel' hbdvd
  have hs_pos : 0 < m / b ^ 2 := Nat.div_pos (Nat.le_of_dvd hm hbdvd) (by positivity)
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, mul_zero, zero_dvd_iff] at hd
    omega
  have hbd_dvd : (b * d) ^ 2 ∣ m := by
    obtain ⟨k, hk⟩ := hd
    refine ⟨k, ?_⟩
    calc m = b ^ 2 * (m / b ^ 2) := hbm_eq.symm
      _ = b ^ 2 * (d * d * k) := by rw [hk]
      _ = (b * d) ^ 2 * k := by ring
  have hbd_le : b * d ≤ m :=
    (Nat.le_mul_self (b * d)).trans (by
      rw [← sq]
      exact Nat.le_of_dvd (by omega) hbd_dvd)
  have hbdS : b * d ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hbd_le⟩, hbd_dvd⟩
  have hle : b * d ≤ b := by
    have hsup : id (b * d) ≤ S.sup id := Finset.le_sup (f := id) hbdS
    rw [hbeq] at hsup
    exact hsup
  have hd1 : d = 1 := by nlinarith
  rw [hd1]
  exact isUnit_one

private lemma dvd_of_squarefree_dvd_sq {s t : ℕ} (hs : Squarefree s) (hdvd : s ∣ t ^ 2) :
    s ∣ t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact dvd_zero s
  have hs0 : s ≠ 0 := hs.ne_zero
  rw [← Nat.factorization_le_iff_dvd hs0 ht0]
  intro p
  by_cases hp : p ∈ s.primeFactors
  · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hps : p ∣ s := Nat.dvd_of_mem_primeFactors hp
    have hs_le1 : s.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ s.factorization p := by omega
      have hp2 : p * p ∣ s := by
        rw [← sq]
        exact (Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd s p)
      exact hprime.not_isUnit (hs p hp2)
    have hpt : p ∣ t := hprime.dvd_of_dvd_pow (hps.trans hdvd)
    have ht_ge1 : 1 ≤ t.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.support_factorization t ▸ Nat.mem_primeFactors.mpr ⟨hprime, hpt, ht0⟩))
    omega
  · have h0 : s.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp
    omega

private lemma card_Icc_filter_four_mul_dvd_sq {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.Icc 1 m).filter (fun l ↦ 4 * m ∣ l ^ 2)).card = maxSquareDivisor m / 2 := by
  obtain ⟨hb1, hbdvd, hsf⟩ := maxSquareDivisor_spec hm
  set b : ℕ := maxSquareDivisor m
  set s : ℕ := m / b ^ 2
  have hms : b ^ 2 * s = m := Nat.mul_div_cancel' hbdvd
  have hs1 : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd hm hbdvd) (by positivity)
  have hiff : ∀ l : ℕ, 4 * m ∣ l ^ 2 ↔ 2 * b * s ∣ l := fun l ↦ by
    constructor
    · intro h
      have h2b_sq : (2 * b) ^ 2 ∣ l ^ 2 :=
        (show (2 * b) ^ 2 ∣ 4 * m from ⟨s, by rw [← hms]; ring⟩).trans h
      have h2b : 2 * b ∣ l := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h2b_sq
      obtain ⟨t, rfl⟩ := h2b
      have hst2 : s ∣ t ^ 2 := by
        have h' : 4 * b ^ 2 * s ∣ 4 * b ^ 2 * t ^ 2 := by
          convert h using 1
          · rw [← hms]; ring
          · ring
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 4 * b ^ 2)).mp h'
      obtain ⟨k, rfl⟩ := dvd_of_squarefree_dvd_sq hsf hst2
      exact ⟨k, by ring⟩
    · rintro ⟨k, rfl⟩
      refine ⟨s * k ^ 2, ?_⟩
      rw [← hms]
      ring
  have hset : (Finset.Icc 1 m).filter (fun l ↦ 4 * m ∣ l ^ 2) =
      (Finset.Icc 1 (b / 2)).image (fun k ↦ 2 * b * s * k) := by
    ext l
    simp only [mem_filter, mem_Icc, mem_image, hiff]
    constructor
    · rintro ⟨⟨hl1, hlm⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        simp [this] at hl1
      · have hle : 2 * k * (b * s) ≤ b * (b * s) := by
          calc 2 * k * (b * s) = 2 * b * s * k := by ring
            _ ≤ m := hlm
            _ = b * (b * s) := by rw [← hms]; ring
        have h2k : 2 * k ≤ b := Nat.le_of_mul_le_mul_right hle (by positivity)
        omega
    · rintro ⟨k, ⟨hk1, hkb⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, k, rfl⟩
      calc 2 * b * s * k = (2 * k) * (b * s) := by ring
        _ ≤ b * (b * s) := Nat.mul_le_mul_right (b * s) (by omega)
        _ = m := by rw [← hms]; ring
  rw [hset, Finset.card_image_of_injective _ (mul_right_injective₀ (by positivity : 2 * b * s ≠ 0)),
    Nat.card_Icc]
  omega

private lemma sum_range_four_mul_sawtoothRat {m : ℕ} (hm : 1 ≤ m) :
    ∑ l ∈ Finset.range (4 * m), sawtoothRat ((l : ℚ) ^ 2 / (4 * m)) =
      4 * (∑ l ∈ Finset.Icc 1 m, sawtoothRat ((l : ℚ) ^ 2 / (4 * m))) -
        2 * sawtoothRat ((m : ℚ) / 4) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℕ → ℚ := fun l ↦ sawtoothRat ((l : ℚ) ^ 2 / (4 * m))
  have hf_per : ∀ l : ℕ, f (l + 2 * m) = f l := fun l ↦ by
    dsimp only [f]
    have h : ((l + 2 * m : ℕ) : ℚ) ^ 2 / (4 * m) =
        (l : ℚ) ^ 2 / (4 * m) + (((l + m : ℕ) : ℤ) : ℚ) := by
      push_cast; field_simp; ring
    rw [h, sawtoothRat_add_int]
  have hf_sym : ∀ j : ℕ, j < m → f (m + j) = f (m - j) := fun j hj ↦ by
    dsimp only [f]
    have h : ((m + j : ℕ) : ℚ) ^ 2 / (4 * m) =
        ((m - j : ℕ) : ℚ) ^ 2 / (4 * m) + ((j : ℤ) : ℚ) := by
      rw [Nat.cast_sub hj.le]
      push_cast
      field_simp
      ring
    rw [h, sawtoothRat_add_int]
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact sawtoothRat_intCast 0
  have hfm : f m = sawtoothRat ((m : ℚ) / 4) := by
    dsimp only [f]
    congr 1
    field_simp
  have h4m : ∑ l ∈ Finset.range (4 * m), f l = 2 * ∑ l ∈ Finset.range (2 * m), f l := by
    rw [show 4 * m = 2 * m + 2 * m by ring, Finset.sum_range_add]
    have h2 : ∑ l ∈ Finset.range (2 * m), f (2 * m + l) = ∑ l ∈ Finset.range (2 * m), f l :=
      Finset.sum_congr rfl fun l _ ↦ by rw [add_comm, hf_per l]
    rw [h2, ← two_mul]
  have hrange_m : ∑ l ∈ Finset.range m, f l = ∑ l ∈ Finset.Ico 1 m, f l := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hm, hf0, zero_add]
  have hshift_m : ∑ j ∈ Finset.range m, f (m + j) = f m + ∑ l ∈ Finset.Ico 1 m, f l := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hm, add_zero]
    congr 1
    refine Finset.sum_nbij' (fun j ↦ m - j) (fun l ↦ m - l)
      (fun j hj ↦ by simp only [mem_Ico] at hj ⊢; omega)
      (fun l hl ↦ by simp only [mem_Ico] at hl ⊢; omega)
      (fun j hj ↦ by simp only [mem_Ico] at hj; omega)
      (fun l hl ↦ by simp only [mem_Ico] at hl; omega)
      (fun j hj ↦ hf_sym j (Finset.mem_Ico.mp hj).2)
  have h2m : ∑ l ∈ Finset.range (2 * m), f l = 2 * (∑ l ∈ Finset.Ico 1 m, f l) + f m := by
    rw [show 2 * m = m + m by ring, Finset.sum_range_add, hrange_m, hshift_m]
    ring
  have hIcc : ∑ l ∈ Finset.Icc 1 m, f l = (∑ l ∈ Finset.Ico 1 m, f l) + f m := by
    have hsplit : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
      ext x; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
  change ∑ l ∈ Finset.range (4 * m), f l =
    4 * (∑ l ∈ Finset.Icc 1 m, f l) - 2 * sawtoothRat ((m : ℚ) / 4)
  rw [h4m, h2m, hIcc, hfm]
  ring

/-! ### 3. Finite Cotangent and Quadratic Gauss Sum Evaluation -/

private lemma neg_sum_range_sawtoothRat_eq_sum_cot_gaussSum {N : ℕ} (hN : 0 < N) :
    -(∑ l ∈ Finset.range N, (sawtoothRat ((l : ℚ) ^ 2 / N) : ℝ)) =
      (1 / (2 * (N : ℝ))) *
        ∑ k ∈ Finset.Ico 1 N,
          Real.cot (Real.pi * (k : ℝ) / N) * (GaussSum.genQuadGaussSum (k : ℤ) 0 (N : ℤ)).im := by
  have : NeZero N := ⟨hN.ne'⟩
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ x : ZMod N,
      2 * (Real.pi : ℂ) * (N : ℂ) * Complex.I *
          (-(sawtoothRat ((x.val : ℚ) ^ 2 / N) : ℝ) : ℂ) =
        ∑ j : ZMod N,
          (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((j.val : ℂ) / (N : ℂ))) *
            ZMod.stdAddChar (x ^ 2 * j) := fun x ↦ by
    rw [TauCeti.sum_pi_mul_cot_pi_mul_val_div_mul_stdAddChar N (x ^ 2)]
    have hsaw := sawtoothRat_div_nat (a := x.val ^ 2) (N := N) hN
    have hxsq : x ^ 2 = ((x.val ^ 2 : ℕ) : ZMod N) := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val]
    have hxsq_zero : x ^ 2 = 0 ↔ N ∣ x.val ^ 2 := by
      rw [hxsq, ZMod.natCast_eq_zero_iff]
    have hxsq_val : (x ^ 2).val = x.val ^ 2 % N := by
      rw [hxsq, ZMod.val_natCast]
    by_cases h0 : x ^ 2 = 0
    · have hdvd : N ∣ x.val ^ 2 := hxsq_zero.mp h0
      rw [ite_eq_left h0]
      have hs0 : sawtoothRat ((x.val : ℚ) ^ 2 / N) = 0 := by
        simpa [Nat.cast_pow, hdvd] using hsaw
      rw [hs0]; simp
    · have hndvd : ¬ N ∣ x.val ^ 2 := mt hxsq_zero.mpr h0
      rw [ite_eq_right h0, hxsq_val]
      have hs1 : sawtoothRat ((x.val : ℚ) ^ 2 / N) =
          ((x.val ^ 2 % N : ℕ) : ℚ) / N - 1 / 2 := by
        simpa [Nat.cast_pow, hndvd] using hsaw
      rw [hs1]
      push_cast
      field_simp
      ring
  have hsumC :
      2 * (Real.pi : ℂ) * (N : ℂ) * Complex.I *
          (-(∑ l ∈ Finset.range N, (sawtoothRat ((l : ℚ) ^ 2 / N) : ℝ)) : ℂ) =
        ∑ k ∈ Finset.range N,
          (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((k : ℂ) / (N : ℂ))) *
            GaussSum.genQuadGaussSum (k : ℤ) 0 (N : ℤ) := by
    have hL :
        2 * (Real.pi : ℂ) * (N : ℂ) * Complex.I *
            (-(∑ l ∈ Finset.range N, (sawtoothRat ((l : ℚ) ^ 2 / N) : ℝ)) : ℂ) =
          ∑ x : ZMod N,
            2 * (Real.pi : ℂ) * (N : ℂ) * Complex.I *
              (-(sawtoothRat ((x.val : ℚ) ^ 2 / N) : ℝ) : ℂ) := by
      rw [← ZMod.sum_val_eq_sum_range (fun l ↦ (sawtoothRat ((l : ℚ) ^ 2 / N) : ℝ)),
        Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
    rw [hL, Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_comm]
    have hR :
        ∑ j : ZMod N, ∑ x : ZMod N,
            (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((j.val : ℂ) / (N : ℂ))) *
              ZMod.stdAddChar (x ^ 2 * j) =
          ∑ j : ZMod N,
            (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((j.val : ℂ) / (N : ℂ))) *
              GaussSum.genQuadGaussSum (j.val : ℤ) 0 (N : ℤ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, GaussSum.genQuadGaussSum_natCast_eq_sum_zmod]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero, zero_mul, add_zero]
      ring
    rw [hR, ZMod.sum_val_eq_sum_range (fun k ↦
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((k : ℂ) / (N : ℂ))) *
        GaussSum.genQuadGaussSum (k : ℤ) 0 (N : ℤ))]
  have him := congrArg Complex.im hsumC
  have hLHS_im :
      (2 * (Real.pi : ℂ) * (N : ℂ) * Complex.I *
          (-(∑ l ∈ Finset.range N, (sawtoothRat ((l : ℚ) ^ 2 / N) : ℝ)) : ℂ)).im =
        2 * Real.pi * (N : ℝ) * (-(∑ l ∈ Finset.range N, (sawtoothRat ((l : ℚ) ^ 2 / N) : ℝ))) := by
    have hrewrite :
        2 * (Real.pi : ℂ) * (N : ℂ) * Complex.I *
            (-(∑ l ∈ Finset.range N, (sawtoothRat ((l : ℚ) ^ 2 / N) : ℝ)) : ℂ) =
          (((2 * Real.pi * (N : ℝ) *
            (-(∑ l ∈ Finset.range N, (sawtoothRat ((l : ℚ) ^ 2 / N) : ℝ))) : ℝ) : ℂ)) *
            Complex.I := by
      push_cast; ring
    rw [hrewrite, Complex.mul_I_im, Complex.ofReal_re]
  have hRHS_im :
      (∑ k ∈ Finset.range N,
          (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((k : ℂ) / (N : ℂ))) *
            GaussSum.genQuadGaussSum (k : ℤ) 0 (N : ℤ)).im =
        Real.pi * ∑ k ∈ Finset.Ico 1 N,
          Real.cot (Real.pi * (k : ℝ) / N) * (GaussSum.genQuadGaussSum (k : ℤ) 0 (N : ℤ)).im := by
    rw [Complex.im_sum, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN]
    have h0 : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((0 : ℂ) / (N : ℂ))) *
        GaussSum.genQuadGaussSum ((0 : ℕ) : ℤ) 0 (N : ℤ)).im = 0 := by
      simp
    rw [Nat.cast_zero, h0, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcot : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((k : ℂ) / (N : ℂ))) =
        ((Real.pi * Real.cot (Real.pi * (k : ℝ) / N) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_cot]
      congr 2
      push_cast
      ring
    rw [hcot, Complex.im_ofReal_mul]
    ring
  rw [hLHS_im, hRHS_im] at him
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2piN : 2 * Real.pi * (N : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2piN
  rw [him]
  field_simp

private lemma sum_Ico_cot_gaussSum_eq_sum_divisors {N : ℕ} (hN : 0 < N) :
    (1 / (2 * (N : ℝ))) *
        ∑ k ∈ Finset.Ico 1 N,
          Real.cot (Real.pi * (k : ℝ) / N) * (GaussSum.genQuadGaussSum (k : ℤ) 0 (N : ℤ)).im =
      ∑ d ∈ N.divisors, (1 / (2 * (d : ℝ))) *
        ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
          Real.cot (Real.pi * (k : ℝ) / d) * (GaussSum.genQuadGaussSum (k : ℤ) 0 (d : ℤ)).im := by
  rw [Finset.mul_sum]
  have hRHS :
      ∑ d ∈ N.divisors, (1 / (2 * (d : ℝ))) *
          ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
            Real.cot (Real.pi * (k : ℝ) / d) * (GaussSum.genQuadGaussSum (k : ℤ) 0 (d : ℤ)).im =
        ∑ p ∈ N.divisors.sigma (fun d ↦ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d)),
          (1 / (2 * (p.1 : ℝ))) *
            (Real.cot (Real.pi * (p.2 : ℝ) / p.1) *
              (GaussSum.genQuadGaussSum (p.2 : ℤ) 0 (p.1 : ℤ)).im) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_sigma' N.divisors (fun d ↦ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d))
      (fun d k ↦ (1 / (2 * (d : ℝ))) *
        (Real.cot (Real.pi * (k : ℝ) / d) *
          (GaussSum.genQuadGaussSum (k : ℤ) 0 (d : ℤ)).im))
  rw [hRHS]
  refine Finset.sum_nbij'
    (fun k ↦ ⟨N / Nat.gcd k N, k / Nat.gcd k N⟩)
    (fun p ↦ (N / p.1) * p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    set g := Nat.gcd k N
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hN
    have hgk : g ∣ k := Nat.gcd_dvd_left k N
    have hgN : g ∣ N := Nat.gcd_dvd_right k N
    have hd_dvd : N / g ∣ N := Nat.div_dvd_of_dvd hgN
    have hk'_pos : 1 ≤ k / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgk) hg_pos
    have hk'_lt : k / g < N / g := by
      have h1 : g * (k / g) = k := Nat.mul_div_cancel' hgk
      have h2 : g * (N / g) = N := Nat.mul_div_cancel' hgN
      nlinarith
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hN.ne'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk'_pos, hk'_lt⟩,
        Nat.coprime_div_gcd_div_gcd hg_pos⟩⟩
  · intro p hp
    obtain ⟨hd, hk⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
    obtain ⟨hk_ico, _⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_Ico] at hk_ico ⊢
    have hmul : (N / p.1) * p.1 = N := Nat.div_mul_cancel hd_dvd
    have hg_pos : 0 < N / p.1 :=
      Nat.div_pos (Nat.le_of_dvd hN hd_dvd) (Nat.pos_of_mem_divisors hd)
    exact ⟨by nlinarith, by nlinarith⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    set g := Nat.gcd k N
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hN
    have hgN : g ∣ N := Nat.gcd_dvd_right k N
    have hgk : g ∣ k := Nat.gcd_dvd_left k N
    have hd_pos : 0 < N / g := Nat.div_pos (Nat.le_of_dvd hN hgN) hg_pos
    have hNg : N / (N / g) = g := by
      have h1 : (N / g) * g = N := Nat.div_mul_cancel hgN
      calc N / (N / g) = ((N / g) * g) / (N / g) := by rw [h1]
        _ = g := Nat.mul_div_cancel_left g hd_pos
    dsimp only
    rw [hNg, Nat.mul_div_cancel' hgk]
  · intro p hp
    obtain ⟨hd, hk⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
    obtain ⟨_, hcop⟩ := Finset.mem_filter.mp hk
    set g := N / p.1
    have hmul : g * p.1 = N := Nat.div_mul_cancel hd_dvd
    have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd hN hd_dvd) (Nat.pos_of_mem_divisors hd)
    have hgcd : Nat.gcd (g * p.2) N = g := by
      rw [← hmul, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    rcases p with ⟨d, k'⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hgcd hmul ⊢
    rw [hgcd, ← hmul, Nat.mul_div_cancel_left d hg_pos, Nat.mul_div_cancel_left k' hg_pos]
    exact ⟨rfl, rfl⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    set g := Nat.gcd k N
    set d := N / g
    set k' := k / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hN
    have hgk : g * k' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k N)
    have hgd : g * d = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right k N)
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_right k N)) hg_pos
    have hratio : Real.pi * (k : ℝ) / (N : ℝ) = Real.pi * (k' : ℝ) / (d : ℝ) := by
      rw [← hgk, ← hgd]
      push_cast
      have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp
    have hgauss : GaussSum.genQuadGaussSum (k : ℤ) 0 (N : ℤ) =
        (g : ℂ) * GaussSum.genQuadGaussSum (k' : ℤ) 0 (d : ℤ) := by
      have h1 := GaussSum.genQuadGaussSum_mul_all hg_pos (k' : ℤ) 0 (d : ℤ)
      rw [mul_zero] at h1
      simpa [← hgk, ← hgd, Nat.cast_mul] using h1
    have hgauss_im : (GaussSum.genQuadGaussSum (k : ℤ) 0 (N : ℤ)).im =
        (g : ℝ) * (GaussSum.genQuadGaussSum (k' : ℤ) 0 (d : ℤ)).im := by
      rw [hgauss, show (g : ℂ) = ((g : ℝ) : ℂ) from by simp, Complex.im_ofReal_mul]
    dsimp only
    rw [hratio, hgauss_im, ← hgd]
    push_cast
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    field_simp

private lemma genQuadGaussSum_zero_linear_im {d k : ℕ} (hd : 0 < d) (hcop : Nat.Coprime k d) :
    (GaussSum.genQuadGaussSum (k : ℤ) 0 (d : ℤ)).im =
      if d % 4 = 0 ∨ d % 4 = 3 then
        (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) * Real.sqrt d
      else 0 := by
  have hcop' : Nat.Coprime (k : ℤ).natAbs d := by simpa using hcop
  rw [GaussSum.genQuadGaussSum_zero_linear hd hcop']
  rcases (by omega : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3) with h0 | h1 | h2 | h3
  · have h2ne : d % 4 ≠ 2 := by omega
    have h1ne : d % 2 ≠ 1 := by omega
    rw [ite_eq_right h2ne, ite_eq_right h1ne, ite_eq_left (Or.inl h0)]
    have hk_odd : Odd k := Nat.coprime_two_right.mp (hcop.coprime_dvd_right (by omega : 2 ∣ d))
    have hkZ_odd : Odd (k : ℤ) := (Int.odd_natCast k).mpr hk_odd
    have hre_factor :
        ((1 + Complex.I) * (GaussSum.oddGaussSign (k : ℤ))⁻¹ * (Real.sqrt d : ℂ) *
            (TauCeti.kroneckerSym (d : ℤ) (k : ℤ) : ℂ)).im =
          ((1 + Complex.I) * (GaussSum.oddGaussSign (k : ℤ))⁻¹).im *
            (Real.sqrt d * (TauCeti.kroneckerSym (d : ℤ) (k : ℤ) : ℝ)) := by
      have hmul :
          (1 + Complex.I) * (GaussSum.oddGaussSign (k : ℤ))⁻¹ * (Real.sqrt d : ℂ) *
              (TauCeti.kroneckerSym (d : ℤ) (k : ℤ) : ℂ) =
            ((Real.sqrt d * (TauCeti.kroneckerSym (d : ℤ) (k : ℤ) : ℝ) : ℝ) : ℂ) *
              ((1 + Complex.I) * (GaussSum.oddGaussSign (k : ℤ))⁻¹) := by
        push_cast; ring
      rw [hmul, Complex.im_ofReal_mul]; ring
    have hsign :
        ((1 + Complex.I) * (GaussSum.oddGaussSign (k : ℤ))⁻¹).im =
          (TauCeti.kroneckerSym (-1) (k : ℤ) : ℝ) := by
      rw [TauCeti.kroneckerSym_neg_one_left_of_odd hkZ_odd, ZMod.χ₄_int_eq_if_mod_four]
      have hk2 : (k : ℤ) % 2 ≠ 0 := by obtain ⟨r, hr⟩ := hk_odd; omega
      rw [ite_eq_right hk2]
      rcases (by obtain ⟨r, hr⟩ := hk_odd; omega : (k : ℤ) % 4 = 1 ∨ (k : ℤ) % 4 = 3) with hk1 | hk3
      · rw [GaussSum.oddGaussSign_of_emod_four_eq_one hk1, ite_eq_left hk1]
        simp
      · rw [GaussSum.oddGaussSign_of_emod_four_eq_three hk3,
          ite_eq_right (by omega : (k : ℤ) % 4 ≠ 1)]
        simp [Complex.inv_I]
    have hkr : TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) =
        TauCeti.kroneckerSym (-1) (k : ℤ) * TauCeti.kroneckerSym (d : ℤ) (k : ℤ) := by
      rw [show -(d : ℤ) = -1 * (d : ℤ) by ring]
      exact TauCeti.kroneckerSym_mul_left (by norm_num) (by positivity) (k : ℤ)
    rw [hre_factor, hsign, hkr]
    push_cast
    ring
  · have h2ne : d % 4 ≠ 2 := by omega
    have h1eq : d % 2 = 1 := by omega
    rw [ite_eq_right h2ne, ite_eq_left h1eq, ite_eq_right (by omega),
      GaussSum.oddGaussSign_of_emod_four_eq_one (by omega), one_mul]
    rw [show (Real.sqrt d : ℂ) * (TauCeti.kroneckerSym (k : ℤ) (d : ℤ) : ℂ) =
        ((Real.sqrt d * (TauCeti.kroneckerSym (k : ℤ) (d : ℤ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  · rw [ite_eq_left h2, ite_eq_right (by omega), Complex.zero_im]
  · have h2ne : d % 4 ≠ 2 := by omega
    have h1eq : d % 2 = 1 := by omega
    rw [ite_eq_right h2ne, ite_eq_left h1eq, ite_eq_left (Or.inr h3),
      GaussSum.oddGaussSign_of_emod_four_eq_three (by omega)]
    have him : (Complex.I * (Real.sqrt d : ℂ) * (TauCeti.kroneckerSym (k : ℤ) (d : ℤ) : ℂ)).im =
        (TauCeti.kroneckerSym (k : ℤ) (d : ℤ) : ℝ) * Real.sqrt d := by
      rw [show Complex.I * (Real.sqrt d : ℂ) * (TauCeti.kroneckerSym (k : ℤ) (d : ℤ) : ℂ) =
          (((TauCeti.kroneckerSym (k : ℤ) (d : ℤ) : ℝ) * Real.sqrt d : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.mul_I_im, Complex.ofReal_re]
    have hkr : TauCeti.kroneckerSym (k : ℤ) (d : ℤ) = TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) := by
      have hd_odd : Odd d := Nat.odd_iff.mpr h1eq
      have hmod : -(d : ℤ) ≡ 1 [ZMOD 4] := by rw [Int.ModEq]; omega
      rw [TauCeti.kroneckerSym_eq_jacobiSym (k : ℤ) hd_odd,
        TauCeti.kroneckerSym_eq_jacobiSym_natAbs hmod (k : ℤ),
        Int.natAbs_neg, Int.natAbs_natCast]
    rw [him, hkr]

/-! ### 4. Class-Number Evaluation of Kronecker-Weighted Cotangent Sums -/

private lemma jacobiOrbifoldClassNumber_eq_zero_of_mod_four_eq_one_or_two {d : ℕ}
    (hd : d % 4 = 1 ∨ d % 4 = 2) : jacobiOrbifoldClassNumber d = 0 := by
  have h3 : d ≠ 3 := by omega
  have h4 : d ≠ 4 := by omega
  have hempty : primitiveReducedForms d = ∅ :=
    Finset.subset_empty.mp ((primitiveReducedForms_subset_reducedForms d).trans
      (reducedForms_eq_empty_of_mod_four_eq_one_or_two hd).subset)
  rw [jacobiOrbifoldClassNumber_def, ite_eq_right h3, ite_eq_right h4, hempty]
  simp

private lemma two_mul_LFunction_one_eq_sum_mul_cot_aux {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.Odd) :
    2 * χ.LFunction 1 =
      ∑ a : ZMod N,
        χ a / (N : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (a.val / N))) := by
  classical
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.Odd.not_even 1 hχ DirichletCharacter.even_one
  have hN1 : N ≠ 1 := fun h ↦ hχ1 (χ.level_one' h)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsym :
      Filter.Tendsto
        (fun K : ℕ ↦ ∑ n ∈ Finset.Ico (-((K * N : ℕ) : ℤ)) ((K * N : ℕ) : ℤ), χ n / (n : ℂ))
        Filter.atTop (nhds (2 * χ.LFunction 1)) := by
    have hlim := (χ.tendsto_sum_Icc_div_LFunction_one hχ1).comp
      (Filter.tendsto_id.atTop_mul_const' (NeZero.pos N))
    refine (hlim.const_mul 2).congr fun K ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    symm
    have heven : (fun n : ℤ ↦ χ n / (n : ℂ)).Even := fun n ↦ by simp [hχ.eval_neg]
    have hendpoint : χ ((K * N : ℕ) : ℤ) / (((K * N : ℕ) : ℤ) : ℂ) = 0 := by
      simp [Nat.cast_mul, χ.map_zero' hN1]
    have hIcc := Finset.sum_Icc_eq_sum_Ico_add (fun n : ℤ ↦ χ n / (n : ℂ))
      (l := -((K * N : ℕ) : ℤ)) (u := ((K * N : ℕ) : ℤ)) (by omega)
    rw [hendpoint, add_zero] at hIcc
    rw [← hIcc, Finset.sum_Icc_of_even_eq_range heven]
    simp only [Int.cast_zero, div_zero, sub_zero, two_nsmul]
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ K * N + 1)]
    simp [Finset.Ico_add_one_right_eq_Icc, two_mul]
  have hs (a : ZMod N) : HasSum
      (fun z : ℤ ↦ χ a / (N : ℂ) * (1 / ((a.val : ℂ) / (N : ℂ) + z) - 1 / (z : ℂ)))
      (χ a / (N : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (a.val / N)))) := by
    by_cases ha : a = 0
    · simp [ha, χ.map_zero' hN1]
    have hw : ((a.val : ℂ) / (N : ℂ)) ∈ Complex.integerComplement := by
      rw [Complex.mem_integerComplement_iff]
      rintro ⟨z, hz⟩
      have hzre := congrArg Complex.re hz
      have ha0 : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)
      have haN := a.val_lt
      simp only [Complex.div_natCast_re, Complex.natCast_re, Complex.intCast_re] at hzre
      have hlt : (a.val : ℝ) / N < 1 :=
        (div_lt_one (Nat.cast_pos.mpr (NeZero.pos N))).mpr (by exact_mod_cast haN)
      have h01 : (0 : ℝ) < (z : ℝ) ∧ (z : ℝ) < 1 :=
        ⟨by rw [hzre]; exact div_pos (by exact_mod_cast ha0) (Nat.cast_pos.mpr (NeZero.pos N)),
          by simpa [hzre] using hlt⟩
      norm_cast at h01
      omega
    have ht := TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast hw
    have ht' := (Equiv.neg ℤ).hasSum_iff.mpr ht
    convert ht'.mul_left (χ a / (N : ℂ)) using 1
    simp [sub_eq_add_neg]
  have hsum := hasSum_sum (s := Finset.univ) fun a _ ↦ hs a
  have hterm (z : ℤ) :
      (∑ a : ZMod N, χ a / (N : ℂ) * (1 / ((a.val : ℂ) / (N : ℂ) + z) - 1 / (z : ℂ))) =
        ∑ a : ZMod N, χ a / ((a.val : ℂ) + (N : ℂ) * z) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      MulChar.sum_eq_zero_of_ne_one hχ1, zero_div, zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [div_add' _ _ _ hN, one_div, inv_div]
    field_simp
  have hlim := SummationFilter.hasSum_symmetricIco_int_iff.mp
    ((hsum.congr_fun fun z ↦ (hterm z).symm).mono_left
      (SummationFilter.symmetricIco ℤ).le_atTop)
  refine tendsto_nhds_unique hsym ?_
  refine hlim.congr fun K ↦ ?_
  simpa [Nat.cast_mul, mul_comm] using
    (ZMod.sum_Ico_mul (n := N) (-(K : ℤ)) K (fun k ↦ χ k / (k : ℂ)))

private lemma cot_kronecker_sum_eq_jacobiOrbifoldClassNumber_of_field
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {f : ℕ} [NeZero f] {d : ℕ}
    (hd : (f : ℤ) ^ 2 * NumberField.discr K = -(d : ℤ)) :
    (1 / (2 * (d : ℝ))) *
        ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
          Real.cot (Real.pi * (k : ℝ) / d) *
            ((TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) * Real.sqrt d) =
      (jacobiOrbifoldClassNumber d : ℝ) := by
  set D₀ : ℤ := NumberField.discr K
  have hD₀_fund : D₀.IsFundamentalDiscr := Multiquadratic.isFundamentalDiscr_discr hK
  have hD₀_ne : D₀ ≠ 0 := NumberField.discr_ne_zero K
  have hD₀_mod : D₀ ≡ 0 [ZMOD 4] ∨ D₀ ≡ 1 [ZMOD 4] :=
    hD₀_fund.emod_four_eq_zero_or_one.imp id id
  have hf_pos : 0 < f := NeZero.pos f
  have hD₀_neg : D₀ < 0 := by
    rcases lt_or_gt_of_ne hD₀_ne with h | h
    · exact h
    · have hf2 : (0 : ℤ) < (f : ℤ) ^ 2 := by positivity
      nlinarith [Int.natCast_nonneg d]
  have hd_pos : 0 < d := by
    have hf2 : (0 : ℤ) < (f : ℤ) ^ 2 := by positivity
    have hdZ : (0 : ℤ) < (d : ℤ) := by nlinarith
    exact_mod_cast hdZ
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero D₀.natAbs := hD₀_fund.neZero_natAbs
  set D : ℤ := (f : ℤ) ^ 2 * D₀
  have hD_ne : D ≠ 0 := mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hf_pos.ne')) hD₀_ne
  have hD_neg : D < 0 := by rw [show D = -(d : ℤ) from hd]; omega
  have hD_natAbs : D.natAbs = d := by
    rw [show D = -(d : ℤ) from hd, Int.natAbs_neg, Int.natAbs_natCast]
  have : NeZero D.natAbs := ⟨by rw [hD_natAbs]; exact hd_pos.ne'⟩
  have hd_eq : d = f ^ 2 * D₀.natAbs := by
    rw [← hD_natAbs, show D = (f : ℤ) ^ 2 * D₀ from rfl, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_natCast]
  set χ₀ : DirichletCharacter ℂ D₀.natAbs :=
    (Multiquadratic.fundamentalDiscriminantChar D₀ hD₀_fund).ringHomComp (Int.castRingHom ℂ)
  have hχ₀_eq : χ₀ = TauCeti.kroneckerChar ℂ D₀ hD₀_mod hD₀_ne := by
    refine MulChar.ext' fun x ↦ ?_
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    simp [χ₀, MulChar.ringHomComp_apply, Multiquadratic.fundamentalDiscriminantChar_intCast,
      TauCeti.kroneckerChar_intCast]
  have h_dvd : D₀.natAbs ∣ D.natAbs :=
    ⟨(f : ℤ).natAbs ^ 2, by rw [show D = (f : ℤ) ^ 2 * D₀ from rfl, Int.natAbs_mul, Int.natAbs_pow,
      mul_comm]⟩
  set χ_f : DirichletCharacter ℂ D.natAbs :=
    TauCeti.kroneckerChar ℂ D (TauCeti.sq_mul_modEq_four hD₀_mod (f : ℤ)) hD_ne
  have hχ_f_eq : DirichletCharacter.changeLevel h_dvd χ₀ = χ_f := by
    rw [hχ₀_eq]
    exact TauCeti.changeLevel_kroneckerChar_sq_mul (R := ℂ) hD₀_mod hD₀_ne
      (Nat.cast_ne_zero.mpr hf_pos.ne')
  have hχ_f_odd : χ_f.Odd := by
    change χ_f (-1) = -1
    rw [TauCeti.kroneckerChar_neg_one, Int.sign_eq_neg_one_of_neg hD_neg, Int.cast_neg,
      Int.cast_one]
  -- Step A: Express the finite cotangent sum via `2 * χ_f.LFunction 1`.
  have hcot_L :
      (((1 / (2 * (d : ℝ))) *
          ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
            Real.cot (Real.pi * (k : ℝ) / d) *
              ((TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) * Real.sqrt d) : ℝ) : ℂ) =
        (Real.sqrt d : ℂ) * χ_f.LFunction 1 / (Real.pi : ℂ) := by
    have hLcot := two_mul_LFunction_one_eq_sum_mul_cot_aux χ_f hχ_f_odd
    have hsum_zmod :
        ∑ a : ZMod D.natAbs,
            χ_f a / (D.natAbs : ℂ) *
              ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (a.val / D.natAbs))) =
          ∑ k ∈ Finset.range d,
            (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℂ) / (d : ℂ) *
              ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((k : ℂ) / (d : ℂ)))) := by
      have h1 :
          ∑ a : ZMod D.natAbs,
              χ_f a / (D.natAbs : ℂ) *
                ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (a.val / D.natAbs))) =
            ∑ k ∈ Finset.range D.natAbs,
              (TauCeti.kroneckerSym D (k : ℤ) : ℂ) / (D.natAbs : ℂ) *
                ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((k : ℂ) / (D.natAbs : ℂ)))) := by
        rw [← ZMod.sum_val_eq_sum_range]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [TauCeti.kroneckerChar_apply]
      rw [h1, hD_natAbs, show D = -(d : ℤ) from hd]
    rw [hsum_zmod] at hLcot
    have hsum_filter' :
        ∑ k ∈ Finset.range d,
            (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℂ) / (d : ℂ) *
              ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((k : ℂ) / (d : ℂ)))) =
          ((Real.pi / (d : ℝ)) : ℂ) *
            ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
              ((Real.cot (Real.pi * (k : ℝ) / d) *
                (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) : ℝ) : ℂ) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hd_pos]
      have h0 : (TauCeti.kroneckerSym (-(d : ℤ)) ((0 : ℕ) : ℤ) : ℂ) / (d : ℂ) *
          ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (((0 : ℕ) : ℂ) / (d : ℂ)))) = 0 := by
        simp
      rw [h0, zero_add]
      have hfilt :
          ∑ k ∈ Finset.Ico 1 d,
              (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℂ) / (d : ℂ) *
                ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((k : ℂ) / (d : ℂ)))) =
            ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
              (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℂ) / (d : ℂ) *
                ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((k : ℂ) / (d : ℂ)))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
        have hncop : ¬ Nat.Coprime k d := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hk, hc⟩)
        have hgcd : (-(d : ℤ)).gcd (k : ℤ) ≠ 1 := by
          rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast,
            Nat.gcd_comm]
          exact mt Nat.coprime_iff_gcd_eq_one.mpr hncop
        rw [TauCeti.kroneckerSym_eq_zero_iff.mpr hgcd]; simp
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcot : Complex.cot ((Real.pi : ℂ) * ((k : ℂ) / (d : ℂ))) =
          (Real.cot (Real.pi * (k : ℝ) / d) : ℂ) := by
        rw [Complex.ofReal_cot]; congr 1; push_cast; ring
      rw [hcot]
      push_cast
      ring
    rw [hsum_filter'] at hLcot
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hpull :
        (((1 / (2 * (d : ℝ))) *
            ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
              Real.cot (Real.pi * (k : ℝ) / d) *
                ((TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) * Real.sqrt d) : ℝ) : ℂ) =
          (Real.sqrt d : ℂ) / (2 * (d : ℂ)) *
            ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
              ((Real.cot (Real.pi * (k : ℝ) / d) *
                (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hpull]
    have hLcot' :
        (Real.pi : ℂ) / (d : ℂ) *
            ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
              ((Real.cot (Real.pi * (k : ℝ) / d) *
                (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) : ℝ) : ℂ) =
          2 * χ_f.LFunction 1 := by
      simpa using hLcot.symm
    apply mul_left_cancel₀ hpi
    calc (Real.pi : ℂ) *
          ((Real.sqrt d : ℂ) / (2 * (d : ℂ)) *
            ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
              ((Real.cot (Real.pi * (k : ℝ) / d) *
                (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) : ℝ) : ℂ))
        = (Real.sqrt d : ℂ) / 2 *
            ((Real.pi : ℂ) / (d : ℂ) *
              ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
                ((Real.cot (Real.pi * (k : ℝ) / d) *
                  (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) : ℝ) : ℂ)) := by ring
      _ = (Real.sqrt d : ℂ) / 2 * (2 * χ_f.LFunction 1) := by rw [hLcot']
      _ = (Real.pi : ℂ) * ((Real.sqrt d : ℂ) * χ_f.LFunction 1 / (Real.pi : ℂ)) := by
            field_simp
  -- Step B: Relate `χ_f.LFunction 1` to `χ₀.LFunction 1` and the finite Euler factor over `f`.
  have hχ₀_ne1 : χ₀ ≠ 1 := Multiquadratic.ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK
  have hLchange : χ_f.LFunction 1 =
      χ₀.LFunction 1 * ∏ p ∈ f.primeFactors, (1 - χ₀ p * (p : ℂ)⁻¹) := by
    rw [← hχ_f_eq, DirichletCharacter.LFunction_changeLevel h_dvd χ₀ (Or.inl hχ₀_ne1)]
    congr 1
    have hsub : f.primeFactors ⊆ D.natAbs.primeFactors := by
      rw [hD_natAbs, hd_eq]
      exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_pow_self f (by decide : 2 ≠ 0)) _)
        (by rw [← hd_eq]; exact hd_pos.ne')
    symm
    refine Finset.prod_subset_one_on_sdiff hsub ?_ ?_
    · intro p hp
      obtain ⟨hpD, hpf⟩ := Finset.mem_sdiff.mp hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpD
      have hpd : p ∣ f ^ 2 * D₀.natAbs := by
        rw [← hd_eq, ← hD_natAbs]
        exact Nat.dvd_of_mem_primeFactors hpD
      have hpD₀ : p ∣ D₀.natAbs := by
        rcases hprime.dvd_mul.mp hpd with hpf2 | hpD₀
        · exact absurd (Nat.mem_primeFactors.mpr ⟨hprime, hprime.dvd_of_dvd_pow hpf2, hf_pos.ne'⟩)
            hpf
        · exact hpD₀
      have hχ0 : χ₀ p = 0 := by
        rw [hχ₀_eq, TauCeti.kroneckerChar_natCast, TauCeti.kroneckerSym_eq_zero_iff.mpr,
          Int.cast_zero]
        rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
        intro h1
        have := Nat.dvd_gcd hpD₀ (dvd_refl p)
        rw [h1] at this
        exact hprime.ne_one (Nat.dvd_one.mp this)
      rw [hχ0, zero_mul, sub_zero]
    · intro p _
      rw [Complex.cpow_neg_one]
  -- Step C: Convert the finite Euler product into the integer conductor factor `Ψf`.
  set Ψf : ℤ := ∏ p ∈ f.primeFactors, (p : ℤ) ^ (f.factorization p - 1) *
    ((p : ℤ) - Multiquadratic.fundamentalDiscriminantChar D₀ hD₀_fund p)
  have hf_prod : (f : ℂ) * ∏ p ∈ f.primeFactors, (1 - χ₀ p * (p : ℂ)⁻¹) = (Ψf : ℂ) := by
    have hf_fac : (f : ℂ) = ∏ p ∈ f.primeFactors, (p : ℂ) ^ (f.factorization p) := by
      have hnat := Nat.prod_factorization_pow_eq_self hf_pos.ne'
      conv_lhs => rw [← hnat]
      rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [Nat.cast_pow]
    rw [hf_fac, ← Finset.prod_mul_distrib, Int.cast_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
    have hv : 1 ≤ f.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization f ▸ hp))
    have hpow : (p : ℂ) ^ (f.factorization p) = (p : ℂ) ^ (f.factorization p - 1) * (p : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel hv]
    rw [hpow, show χ₀ p = (Multiquadratic.fundamentalDiscriminantChar D₀ hD₀_fund p : ℂ) from rfl]
    push_cast
    field_simp
  -- Step D: Combine Dirichlet's class-number formula with the relative Picard order formula.
  have hcnf := TauCeti.NumberField.classNumber_eq_card_units_mul_LFunction_one hK
  have hsqrt_d : (Real.sqrt d : ℂ) = (f : ℂ) * (Real.sqrt |(D₀ : ℝ)| : ℂ) := by
    have hR : Real.sqrt d = (f : ℝ) * Real.sqrt |(D₀ : ℝ)| := by
      rw [hd_eq, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (Nat.cast_nonneg f), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hR
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw_pos : 0 < Nat.card (𝓞 K)ˣ := by
    rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK]
    split_ifs <;> decide
  have hwC : (Nat.card (𝓞 K)ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'
  have hL_eval :
      (Real.sqrt d : ℂ) * χ_f.LFunction 1 / (Real.pi : ℂ) =
        2 * (NumberField.classNumber K : ℂ) * (Ψf : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) := by
    rw [hLchange, hsqrt_d]
    have hcnf' :
        (Real.sqrt |(D₀ : ℝ)| : ℂ) * χ₀.LFunction 1 / (Real.pi : ℂ) =
          2 * (NumberField.classNumber K : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) := by
      rw [hcnf]
      dsimp only [D₀, χ₀]
      field_simp
    calc (f : ℂ) * (Real.sqrt |(D₀ : ℝ)| : ℂ) *
            (χ₀.LFunction 1 * ∏ p ∈ f.primeFactors, (1 - χ₀ p * (p : ℂ)⁻¹)) / (Real.pi : ℂ)
        = ((Real.sqrt |(D₀ : ℝ)| : ℂ) * χ₀.LFunction 1 / (Real.pi : ℂ)) *
            ((f : ℂ) * ∏ p ∈ f.primeFactors, (1 - χ₀ p * (p : ℂ)⁻¹)) := by ring
      _ = (2 * (NumberField.classNumber K : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ)) * (Ψf : ℂ) := by
            rw [hcnf', hf_prod]
      _ = 2 * (NumberField.classNumber K : ℂ) * (Ψf : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) := by ring
  -- Step E: Identify the RHS with `(jacobiOrbifoldClassNumber d : ℂ)` for both `f = 1` and `1 < f`.
  have hpic_f : Nat.card (GlobalNumberFields.Pic (GlobalNumberFields.intAddMulOrder K f)) =
      #(primitiveReducedForms d) :=
    BinaryQuadraticForm.card_pic_intAddMulOrder_eq_card_primitiveReducedForms hK hd
  have hpic_1 : Nat.card (GlobalNumberFields.Pic (GlobalNumberFields.intAddMulOrder K 1)) =
      NumberField.classNumber K := by
    rw [GlobalNumberFields.NumberFieldOrder.card_pic_intAddMulOrder_one,
      Nat.card_eq_fintype_card, ← NumberField.classNumber]
  have hrel := GlobalNumberFields.NumberFieldOrder.card_pic_intAddMulOrder_mul_relIndex_mul_prod_eq
    (K := K) hK (one_dvd f)
  simp only [Nat.primeFactors_one, Finset.prod_empty, mul_one, hpic_f, hpic_1] at hrel
  have hrel_idx :
      (GlobalNumberFields.intAddMulOrder K f).orderUnitRange.relIndex
          (GlobalNumberFields.intAddMulOrder K 1).orderUnitRange =
        (Units.map ((GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers.val :
          (GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index := by
    rw [GlobalNumberFields.NumberFieldOrder.intAddMulOrder_one,
      GlobalNumberFields.NumberFieldOrder.orderUnitRange_maximal,
      Subgroup.relIndex_top_right, GlobalNumberFields.NumberFieldOrder.orderUnitRange_def]
  rw [hrel_idx] at hrel
  have hfinalC :
      2 * (NumberField.classNumber K : ℂ) * (Ψf : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) =
        ((jacobiOrbifoldClassNumber d : ℝ) : ℂ) := by
    by_cases hf1 : f = 1
    · subst hf1
      have hΨ1 : Ψf = 1 := by simp [Ψf]
      have hD₀_eq : D₀ = -(d : ℤ) := by simpa [D] using hd
      have hcl : NumberField.classNumber K = #(primitiveReducedForms d) :=
        BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq hK hD₀_eq
      rw [hΨ1, Int.cast_one, mul_one, hcl,
        TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK,
        jacobiOrbifoldClassNumber_def]
      change 2 * (#(primitiveReducedForms d) : ℂ) /
          ((if D₀ = -4 then 4 else if D₀ = -3 then 6 else 2 : ℕ) : ℂ) = _
      by_cases hd3 : d = 3
      · subst hd3
        have h3eq : D₀ = -3 := hD₀_eq
        have hcard3 : #(primitiveReducedForms 3) = 1 := by decide +kernel
        rw [h3eq, hcard3]
        norm_num
      · by_cases hd4 : d = 4
        · subst hd4
          have h4eq : D₀ = -4 := hD₀_eq
          have hcard4 : #(primitiveReducedForms 4) = 1 := by decide +kernel
          rw [h4eq, hcard4]
          norm_num
        · have h3ne : D₀ ≠ -3 := by omega
          have h4ne : D₀ ≠ -4 := by omega
          rw [ite_eq_right h4ne, ite_eq_right h3ne, ite_eq_right hd3, ite_eq_right hd4]
          push_cast
          ring
    · have hf_gt : 1 < f := by omega
      have hD₀_le : D₀ ≤ -3 := by
        rcases hD₀_fund.emod_four_eq_zero_or_one with h | h <;> omega
      have hd_ge12 : 12 ≤ d := by
        have hf2 : 4 ≤ f ^ 2 := by nlinarith
        have hD₀_abs : 3 ≤ D₀.natAbs := by omega
        rw [hd_eq]
        nlinarith
      have hd3 : d ≠ 3 := by omega
      have hd4 : d ≠ 4 := by omega
      have hidx_mul :
          (Units.map ((GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers.val :
              (GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index * 2 =
            Nat.card (𝓞 K)ˣ := by
        rw [GlobalNumberFields.NumberFieldOrder.index_range_unitsMap_intAddMulOrder_mul_two
            hK hf_gt,
          NumberField.Units.torsionOrder,
          TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex hK, Subgroup.card_top]
      have hrelC :
          (#(primitiveReducedForms d) : ℂ) *
              ((Units.map ((GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers.val :
                (GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index : ℂ) =
            (NumberField.classNumber K : ℂ) * (Ψf : ℂ) := by
        exact_mod_cast hrel
      have hidxC :
          ((Units.map ((GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers.val :
              (GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index : ℂ) *
              2 =
            (Nat.card (𝓞 K)ˣ : ℂ) := by
        exact_mod_cast hidx_mul
      rw [jacobiOrbifoldClassNumber_def, ite_eq_right hd3, ite_eq_right hd4]
      rw [← hidxC, mul_assoc (2 : ℂ), ← hrelC]
      have hidx_ne :
          ((Units.map ((GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers.val :
              (GlobalNumberFields.intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index : ℂ) ≠
            0 := by
        intro h0
        rw [h0, zero_mul] at hidxC
        exact hwC hidxC.symm
      push_cast
      field_simp
  exact Complex.ofReal_injective (hcot_L.trans (hL_eval.trans hfinalC))

private lemma cot_kronecker_sum_eq_jacobiOrbifoldClassNumber {d : ℕ} (hd_pos : 0 < d)
    (hd4 : d % 4 = 0 ∨ d % 4 = 3) :
    (1 / (2 * (d : ℝ))) *
        ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
          Real.cot (Real.pi * (k : ℝ) / d) *
            ((TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) * Real.sqrt d) =
      (jacobiOrbifoldClassNumber d : ℝ) := by
  have hquad : Int.IsQuadraticDiscr (-(d : ℤ)) := by
    rw [Int.isQuadraticDiscr_iff]; omega
  obtain ⟨⟨D₀, f⟩, ⟨hD₀_fund, hf_pos, hDeq⟩, -⟩ :=
    Int.existsUnique_isFundamentalDiscr_mul_sq hquad (by omega)
  dsimp only at hD₀_fund hf_pos hDeq
  have hD₀_neg : D₀ < 0 := by
    have hf2 : (0 : ℤ) < (f : ℤ) ^ 2 := by positivity
    nlinarith
  have hD₀_eq : D₀ = -(D₀.natAbs : ℤ) := by
    have := Int.abs_eq_natAbs D₀
    have habs : |D₀| = -D₀ := abs_of_neg hD₀_neg
    omega
  have : NeZero D₀.natAbs := hD₀_fund.neZero_natAbs
  have : NeZero f := ⟨hf_pos.ne'⟩
  have : Fact (¬ IsSquare D₀) := by
    rw [hD₀_eq]
    exact Int.instFactNotIsSquareNegNatCast D₀.natAbs
  let K := QuadraticAlgebra ℚ (D₀ : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hD₀_negQ : (D₀ : ℚ) < 0 := by exact_mod_cast hD₀_neg
  have : NumberField.IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr hD₀_negQ
  have hdiscr : NumberField.discr K = D₀ := by
    rw [QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart D₀
      hD₀_fund.emod_four_eq_zero_or_one, hD₀_fund.fundamentalDiscrPart_eq]
  exact cot_kronecker_sum_eq_jacobiOrbifoldClassNumber_of_field K hK (f := f)
    (by rw [hdiscr]; exact hDeq.symm)

private lemma neg_sum_range_sawtoothRat_eq_sum_divisors {N : ℕ} (hN : 0 < N) :
    -(∑ l ∈ Finset.range N, (sawtoothRat ((l : ℚ) ^ 2 / N) : ℝ)) =
      ∑ d ∈ N.divisors, (jacobiOrbifoldClassNumber d : ℝ) := by
  rw [neg_sum_range_sawtoothRat_eq_sum_cot_gaussSum hN,
    sum_Ico_cot_gaussSum_eq_sum_divisors hN]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hinner :
      ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
          Real.cot (Real.pi * (k : ℝ) / d) * (GaussSum.genQuadGaussSum (k : ℤ) 0 (d : ℤ)).im =
        ∑ k ∈ (Finset.Ico 1 d).filter (fun k ↦ Nat.Coprime k d),
          Real.cot (Real.pi * (k : ℝ) / d) *
            (if d % 4 = 0 ∨ d % 4 = 3 then
              (TauCeti.kroneckerSym (-(d : ℤ)) (k : ℤ) : ℝ) * Real.sqrt d
            else 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [genQuadGaussSum_zero_linear_im hd_pos (Finset.mem_filter.mp hk).2]
  rw [hinner]
  by_cases hd4 : d % 4 = 0 ∨ d % 4 = 3
  · simp only [ite_eq_left hd4]
    exact cot_kronecker_sum_eq_jacobiOrbifoldClassNumber hd_pos hd4
  · simp only [ite_eq_right hd4, mul_zero, Finset.sum_const_zero]
    rw [jacobiOrbifoldClassNumber_eq_zero_of_mod_four_eq_one_or_two (by omega), Rat.cast_zero]

/-- **Skoruppa–Zagier / Manschot polarity count identity (under standard Lean axioms)**: for every
index $m \ge 1$,
the closed-form class-number expression `jacobiPolarFormula m` equals the exact combinatorial polar
orbit count `jacobiPolarOrbitCount m`. -/
theorem jacobiPolarFormula_eq_orbitCount {m : ℕ} (hm : 1 ≤ m) :
    jacobiPolarFormula m = (jacobiPolarOrbitCount m : ℚ) := by
  have h4m_pos : 0 < 4 * m := by omega
  have hsaw_div :
      -(∑ l ∈ Finset.range (4 * m), sawtoothRat ((l : ℚ) ^ 2 / (4 * m))) =
        ∑ d ∈ (4 * m).divisors, jacobiOrbifoldClassNumber d := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_neg, Rat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using
      neg_sum_range_sawtoothRat_eq_sum_divisors h4m_pos
  have horb :
      (jacobiPolarOrbitCount m : ℚ) =
        (∑ l ∈ Finset.Icc 1 m, (l : ℚ) ^ 2 / (4 * (m : ℚ))) -
          (∑ l ∈ Finset.Icc 1 m, sawtoothRat ((l : ℚ) ^ 2 / (4 * (m : ℚ)))) +
          (∑ _l ∈ Finset.Icc 1 m, (1 / 2 : ℚ)) -
          ∑ l ∈ Finset.Icc 1 m, if 4 * m ∣ l ^ 2 then (1 / 2 : ℚ) else 0 := by
    rw [jacobiPolarOrbitCount_def, Nat.cast_sum,
      Finset.sum_congr rfl fun l hl ↦ polarTerm_eq_sawtooth hm (Finset.mem_Icc.mp hl).1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hhalf : ∑ _l ∈ Finset.Icc 1 m, (1 / 2 : ℚ) = (m : ℚ) / 2 := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    ring
  have hdvd_sum :
      ∑ l ∈ Finset.Icc 1 m, (if 4 * m ∣ l ^ 2 then (1 / 2 : ℚ) else 0) =
        (1 / 2 : ℚ) * ((maxSquareDivisor m / 2 : ℕ) : ℚ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_Icc_filter_four_mul_dvd_sq hm, mul_comm]
  have hsym := sum_range_four_mul_sawtoothRat hm
  have hsq := sum_Icc_sq_div_four_mul hm
  rw [jacobiPolarFormula_def, horb, hsq, hhalf, hdvd_sum]
  linarith

end PolarityProof

end TauCeti
