module

public import PaperLib.NumberTheory.Prime.BatemanHorn.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.LFunction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Ordered Euler Products and the Polynomial-Tuple Bateman–Horn Conjecture

Formalization (under standard Lean axioms) of the ordered-partial-product univariate and
finite-family ($k$-tuple) Bateman–Horn conjectures and unconditional convergence and positivity of
the ordered Bateman–Horn Euler product for single polynomials with quadratic Legendre modular root
counts.

For quadratic and higher-degree polynomials whose modular root counts fluctuate via Dirichlet or
Chebotarev characters, the Bateman–Horn Euler product converges conditionally rather than
absolutely over `Nat.Primes` (where an unordered `∏'` defaults to `1` when not `Multipliable`).
Formulating the singular series via the ordered prime partial product `∏ p ∈ Nat.primesLE B` as
`B → ∞` faithfully captures conditional Euler-product convergence both for a single polynomial and
for a finite pairwise-distinct family `F : Fin k → ℤ[X]`.

Every declaration in this module is proved under standard Lean axioms (zero `megatheorem`, zero
`@[megatheorem_corollary]`, zero `sorry`, zero custom axioms).

## Main declarations

- `PaperLib.Polynomial.modularRootCount`, `PaperLib.Polynomial.modularRootCount_eq_card_modEq`,
  `PaperLib.Polynomial.modularRootCount_eq_card_zmod`, `PaperLib.Polynomial.modularRootCount_le`,
  `PaperLib.Polynomial.modularRootCount_X`, `PaperLib.Polynomial.familyModularRootCount`,
  `PaperLib.Polynomial.familyModularRootCount_singleton`: modular root counts $\omega_f(p)$ and
  $\omega_F(p)$ over $\{0, \dots, p - 1\}$.
- `PaperLib.Polynomial.IsAdmissiblePolynomial`,
  `PaperLib.Polynomial.isAdmissiblePolynomial_iff_isBunyakovsky`,
  `PaperLib.Polynomial.IsAdmissiblePolyFamily`,
  `PaperLib.Polynomial.isAdmissiblePolyFamily_singleton_iff`,
  `PaperLib.Polynomial.isAdmissiblePolynomial_X`,
  `PaperLib.Polynomial.isAdmissiblePolyFamily_singleton_X`,
  `PaperLib.Polynomial.not_isAdmissiblePolynomial_zero`,
  `PaperLib.Polynomial.not_isAdmissiblePolyFamily_zero`,
  `PaperLib.Polynomial.not_isAdmissiblePolyFamily_dup_X`: admissibility predicates, equivalence
  with `PaperLib.Polynomial.IsBunyakovsky`, and positive/negative witnesses.
- `PaperLib.Polynomial.familyBatemanHornLocalFactor`,
  `PaperLib.Polynomial.singleBatemanHornLocalFactor`,
  `PaperLib.Polynomial.singleBatemanHornLocalFactor_eq_batemanHornLocalFactor`,
  `PaperLib.Polynomial.familyBatemanHornPartialProd`,
  `PaperLib.Polynomial.singleBatemanHornPartialProd`,
  `PaperLib.Polynomial.HasFamilyBatemanHornConstant`,
  `PaperLib.Polynomial.HasSingleBatemanHornConstant`,
  `PaperLib.Polynomial.hasSingleBatemanHornConstant_X`,
  `PaperLib.Polynomial.hasFamilyBatemanHornConstant_singleton_X`,
  `PaperLib.Polynomial.not_hasSingleBatemanHornConstant_X_zero`: local Euler factors, ordered
  partial products over $p \le B$, convergence predicates, uniqueness, and witnesses.
- `PaperLib.Polynomial.familyPrimeValCount`, `PaperLib.Polynomial.familyPrimeValCount_singleton`,
  `PaperLib.Polynomial.familyPrimeValCount_singleton_X`,
  `PaperLib.Polynomial.batemanHornLogIntegral`,
  `PaperLib.Polynomial.batemanHornLogIntegral_one_eq_logIntegral`: joint prime-value count $P_F(x)$
  and logarithmic integral $\int_2^x \frac{dt}{(\log t)^k}$ (specializing at $k = 1$ to
  `TauCeti.Real.logIntegral`).
- `PaperLib.Polynomial.SatisfiesOrderedBatemanHorn`,
  `PaperLib.Polynomial.OrderedBatemanHornConjecture`,
  `PaperLib.Polynomial.SatisfiesFamilyBatemanHorn`,
  `PaperLib.Polynomial.FamilyBatemanHornConjecture`,
  `PaperLib.Polynomial.FamilyBatemanHornConjecture.orderedBatemanHornConjecture`,
  `PaperLib.Polynomial.FamilyBatemanHornConjecture.isEquivalent_single_poly_logIntegral`,
  `PaperLib.Polynomial.OrderedBatemanHornConjecture.primeNumberTheorem`,
  `PaperLib.Polynomial.satisfiesOrderedBatemanHorn_X`,
  `PaperLib.Polynomial.satisfiesFamilyBatemanHorn_singleton_X`: canonical open-conjecture `Prop`
  statements, conditional specializations, and unconditional linear base cases $f(X) = X$ and
  $F = (X)$.
- `PaperLib.Polynomial.exists_pos_hasSingleBatemanHornConstant_of_legendre`: unconditional
  convergence and strict positivity of the ordered Bateman–Horn Euler product when odd-prime root
  counts follow $1 + \left(\frac{D}{p}\right)$ for a non-square discriminant
  $D \equiv 0, 1 \pmod 4$ and the $2$-adic local factor is positive.

## References

- P. T. Bateman & R. A. Horn (1962), Math. Comp. 16, `doi:10.1090/s0025-5718-1962-0148632-7`.
- G. H. Hardy & J. E. Littlewood (1923), Acta Math. 44, `doi:10.1007/bf02403921`.
- A. Schinzel & W. Sierpiński (1958), Acta Arith. 4, `doi:10.4064/aa-4-3-185-208`.
- H. L. Montgomery & R. C. Vaughan (2007), Mult. Number Theory I, `doi:10.1017/cbo9780511618314`.
- J. Neukirch (1999), Algebraic Number Theory, `doi:10.1007/978-3-662-03983-0`.
-/

public section

open Asymptotics Filter MeasureTheory _root_.Polynomial
open scoped Topology ComplexOrder

namespace PaperLib.Polynomial

/-! ### 1. Modular Root Counts and Polynomial-Tuple Admissibility -/

/-- The number of residue classes $x \in \{0, \dots, p - 1\}$ satisfying $f(x) \equiv 0 \pmod p$
for $f \in \mathbb{Z}[X]$ and modulus $p \in \mathbb{N}$. -/
@[expose] noncomputable def modularRootCount (f : ℤ[X]) (p : ℕ) : ℕ :=
  ((Finset.range p).filter
    (fun x : ℕ ↦ f.eval₂ (Int.castRingHom (ZMod p)) (x : ZMod p) = 0)).card

lemma modularRootCount_def (f : ℤ[X]) (p : ℕ) :
    modularRootCount f p =
      ((Finset.range p).filter
        (fun x : ℕ ↦ f.eval₂ (Int.castRingHom (ZMod p)) (x : ZMod p) = 0)).card := rfl

/-- Characterization of `PaperLib.Polynomial.modularRootCount` via integer modular congruence
$f(x) \equiv 0 \pmod p$. -/
theorem modularRootCount_eq_card_modEq (f : ℤ[X]) (p : ℕ) :
    modularRootCount f p =
      ((Finset.range p).filter (fun x : ℕ ↦ f.eval (x : ℤ) ≡ 0 [ZMOD p])).card := by
  rw [modularRootCount_def]; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro _
  have heval : f.eval₂ (Int.castRingHom (ZMod p)) (x : ZMod p) = ((f.eval (x : ℤ) : ℤ) : ZMod p) :=
    by simp
  rw [heval, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero]

/-- For a nonzero modulus $p$, `PaperLib.Polynomial.modularRootCount` equals the cardinality of the
zero set of $f$ in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem modularRootCount_eq_card_zmod (f : ℤ[X]) (p : ℕ) [NeZero p] :
    modularRootCount f p =
      (Finset.univ.filter (fun x : ZMod p ↦ f.eval₂ (Int.castRingHom (ZMod p)) x = 0)).card := by
  rw [modularRootCount_def]
  refine Finset.card_bij (fun x _ ↦ (x : ZMod p)) ?_ ?_ ?_
  · intro x hx; simpa using (Finset.mem_filter.mp hx).2
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff x₁ x₂ p).mp h) hx₁.1 hx₂.1
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    simp only [Finset.mem_filter, Finset.mem_range, ZMod.natCast_zmod_val]
    exact ⟨ZMod.val_lt y, hy⟩

/-- The modular root count of any polynomial modulo $p$ is at most $p$. -/
theorem modularRootCount_le (f : ℤ[X]) (p : ℕ) : modularRootCount f p ≤ p :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)

/-- For any positive modulus $p$, the indeterminate $X \in \mathbb{Z}[X]$ has exactly one root
modulo $p$, namely $x = 0$. -/
theorem modularRootCount_X {p : ℕ} (hp : 0 < p) : modularRootCount (X : ℤ[X]) p = 1 := by
  have hfilter :
      (Finset.range p).filter
        (fun x : ℕ ↦ (X : ℤ[X]).eval₂ (Int.castRingHom (ZMod p)) (x : ZMod p) = 0) = {0} := by
    ext x
    simp only [eval₂_X, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      ZMod.natCast_eq_zero_iff]
    exact ⟨fun ⟨hx, hdvd⟩ ↦ Nat.eq_zero_of_dvd_of_lt hdvd hx, fun h ↦ h ▸ ⟨hp, dvd_zero p⟩⟩
  rw [modularRootCount_def, hfilter, Finset.card_singleton]

/-- Euler's polynomial $X^2 + X + 41$ has no roots modulo $2$. -/
theorem modularRootCount_euler_two : modularRootCount (X ^ 2 + X + 41 : ℤ[X]) 2 = 0 := by
  rw [modularRootCount_eq_card_modEq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  simp only [Finset.mem_range] at hx
  interval_cases x <;> simp [Int.ModEq]

/-- The joint modular root count $\omega_F(p)$ of a finite family
$F : \mathrm{Fin}\, k \to \mathbb{Z}[X]$ modulo $p$, defined as the modular root count of the
product polynomial $\prod_{i=1}^k F_i$. -/
@[expose] noncomputable def familyModularRootCount {k : ℕ} (F : Fin k → ℤ[X]) (p : ℕ) : ℕ :=
  modularRootCount (∏ i : Fin k, F i) p

lemma familyModularRootCount_def {k : ℕ} (F : Fin k → ℤ[X]) (p : ℕ) :
    familyModularRootCount F p = modularRootCount (∏ i : Fin k, F i) p := rfl

@[simp]
theorem familyModularRootCount_singleton (f : ℤ[X]) (p : ℕ) :
    familyModularRootCount (fun _ : Fin 1 ↦ f) p = modularRootCount f p := by
  simp [familyModularRootCount_def]

/-- Admissibility of a single polynomial $f \in \mathbb{Z}[X]$ via modular root counts: positive
degree, positive leading coefficient, irreducible over $\mathbb{Z}$, and $\omega_f(p) < p$ for
every prime $p$. -/
@[expose] def IsAdmissiblePolynomial (f : ℤ[X]) : Prop :=
  0 < f.natDegree ∧ 0 < f.leadingCoeff ∧ Irreducible f ∧
    ∀ p : ℕ, p.Prime → modularRootCount f p < p

lemma isAdmissiblePolynomial_def (f : ℤ[X]) :
    IsAdmissiblePolynomial f =
      (0 < f.natDegree ∧ 0 < f.leadingCoeff ∧ Irreducible f ∧
        ∀ p : ℕ, p.Prime → modularRootCount f p < p) := rfl

@[grind =]
theorem isAdmissiblePolynomial_iff {f : ℤ[X]} :
    IsAdmissiblePolynomial f ↔
      0 < f.natDegree ∧ 0 < f.leadingCoeff ∧ Irreducible f ∧
        ∀ p : ℕ, p.Prime → modularRootCount f p < p := Iff.rfl

/-- For a prime $p$, $\omega_f(p) < p$ holds if and only if the reduction of $f$ modulo $p$ does
not vanish identically on $\mathbb{Z}/p\mathbb{Z}$. -/
theorem modularRootCount_lt_iff_exists_zmod_ne_zero {f : ℤ[X]} {p : ℕ} (hp : p.Prime) :
    modularRootCount f p < p ↔
      ∃ r : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval r ≠ 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [modularRootCount_eq_card_zmod]
  have hlt : (Finset.univ.filter
      (fun x : ZMod p ↦ f.eval₂ (Int.castRingHom (ZMod p)) x = 0)).card < p ↔
      (Finset.univ.filter
        (fun x : ZMod p ↦ f.eval₂ (Int.castRingHom (ZMod p)) x = 0)).card <
        Fintype.card (ZMod p) := by
    simp [ZMod.card]
  rw [hlt, Finset.card_lt_iff_ne_univ, ne_eq, Finset.eq_univ_iff_forall]
  simp [eval_map]

/-- Modular-root admissibility `PaperLib.Polynomial.IsAdmissiblePolynomial` is equivalent to
`PaperLib.Polynomial.IsBunyakovsky`. -/
theorem isAdmissiblePolynomial_iff_isBunyakovsky {f : ℤ[X]} :
    IsAdmissiblePolynomial f ↔ IsBunyakovsky f := by
  constructor
  · rintro ⟨_, hlc, hirr, hmod⟩
    exact ⟨hlc, hirr, hasNoFixedPrimeDivisor_iff_zmod.mpr fun p hp ↦
      (modularRootCount_lt_iff_exists_zmod_ne_zero hp).mp (hmod p hp)⟩
  · intro hf
    exact ⟨hf.natDegree_pos, hf.leadingCoeff_pos, hf.irreducible, fun p hp ↦
      (modularRootCount_lt_iff_exists_zmod_ne_zero hp).mpr
        (hasNoFixedPrimeDivisor_iff_zmod.mp hf.hasNoFixedPrimeDivisor p hp)⟩

/-- Admissibility of a finite family $F : \mathrm{Fin}\, k \to \mathbb{Z}[X]$ for the
Bateman–Horn Conjecture: pairwise distinct (`Function.Injective F`), each $F_i$ of positive degree,
positive leading coefficient, and irreducible over $\mathbb{Z}$, with $\omega_F(p) < p$ for all
primes $p$. -/
@[expose] def IsAdmissiblePolyFamily {k : ℕ} (F : Fin k → ℤ[X]) : Prop :=
  Function.Injective F ∧
    (∀ i : Fin k, 0 < (F i).natDegree ∧ 0 < (F i).leadingCoeff ∧ Irreducible (F i)) ∧
    ∀ p : ℕ, p.Prime → familyModularRootCount F p < p

lemma isAdmissiblePolyFamily_def {k : ℕ} (F : Fin k → ℤ[X]) :
    IsAdmissiblePolyFamily F =
      (Function.Injective F ∧
        (∀ i : Fin k, 0 < (F i).natDegree ∧ 0 < (F i).leadingCoeff ∧ Irreducible (F i)) ∧
        ∀ p : ℕ, p.Prime → familyModularRootCount F p < p) := rfl

@[grind =]
theorem isAdmissiblePolyFamily_iff {k : ℕ} {F : Fin k → ℤ[X]} :
    IsAdmissiblePolyFamily F ↔
      Function.Injective F ∧
        (∀ i : Fin k, 0 < (F i).natDegree ∧ 0 < (F i).leadingCoeff ∧ Irreducible (F i)) ∧
        ∀ p : ℕ, p.Prime → familyModularRootCount F p < p := Iff.rfl

/-- A one-element family `fun _ : Fin 1 ↦ f` is admissible if and only if `f` is admissible. -/
theorem isAdmissiblePolyFamily_singleton_iff (f : ℤ[X]) :
    IsAdmissiblePolyFamily (fun _ : Fin 1 ↦ f) ↔ IsAdmissiblePolynomial f := by
  simp [IsAdmissiblePolyFamily, IsAdmissiblePolynomial, Function.injective_of_subsingleton,
    and_assoc]

/-- Positive witness: $X \in \mathbb{Z}[X]$ is an admissible polynomial. -/
theorem isAdmissiblePolynomial_X : IsAdmissiblePolynomial (X : ℤ[X]) :=
  ⟨by simp, by simp, _root_.Polynomial.irreducible_X, fun _ hp ↦ by
    rw [modularRootCount_X hp.pos]; exact hp.one_lt⟩

/-- Positive witness: the singleton family $(X)$ is an admissible polynomial family. -/
theorem isAdmissiblePolyFamily_singleton_X :
    IsAdmissiblePolyFamily (fun _ : Fin 1 ↦ (X : ℤ[X])) :=
  (isAdmissiblePolyFamily_singleton_iff X).mpr isAdmissiblePolynomial_X

/-- Negative witness: the zero polynomial is not admissible. -/
theorem not_isAdmissiblePolynomial_zero : ¬ IsAdmissiblePolynomial (0 : ℤ[X]) := by
  simp [IsAdmissiblePolynomial]

/-- Negative witness: the singleton zero family is not admissible. -/
theorem not_isAdmissiblePolyFamily_zero :
    ¬ IsAdmissiblePolyFamily (fun _ : Fin 1 ↦ (0 : ℤ[X])) :=
  mt (isAdmissiblePolyFamily_singleton_iff 0).mp not_isAdmissiblePolynomial_zero

/-- Negative witness for pairwise distinctness: the duplicated family $(X, X)$ is not admissible
because it fails injectivity. -/
theorem not_isAdmissiblePolyFamily_dup_X :
    ¬ IsAdmissiblePolyFamily (fun _ : Fin 2 ↦ (X : ℤ[X])) := fun h ↦ by
  have h01 : (0 : Fin 2) = 1 := h.1 rfl
  exact absurd h01 (by decide)

/-! ### 2. Local Euler Factors and Ordered Partial Products -/

/-- The local Euler factor $(1 - \omega_F(p) / p)(1 - 1 / p)^{-k}$ at $p$ in the Bateman–Horn
product for a family $F : \mathrm{Fin}\, k \to \mathbb{Z}[X]$. -/
@[expose] noncomputable def familyBatemanHornLocalFactor {k : ℕ} (F : Fin k → ℤ[X]) (p : ℕ) : ℝ :=
  (1 - (familyModularRootCount F p : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(k : ℤ))

lemma familyBatemanHornLocalFactor_def {k : ℕ} (F : Fin k → ℤ[X]) (p : ℕ) :
    familyBatemanHornLocalFactor F p =
      (1 - (familyModularRootCount F p : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (-(k : ℤ)) := rfl

/-- The local Euler factor $(1 - \omega_f(p) / p)(1 - 1 / p)^{-1}$ at $p$ in the Bateman–Horn
product for a single polynomial $f \in \mathbb{Z}[X]$. -/
@[expose] noncomputable def singleBatemanHornLocalFactor (f : ℤ[X]) (p : ℕ) : ℝ :=
  (1 - (modularRootCount f p : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹

lemma singleBatemanHornLocalFactor_def (f : ℤ[X]) (p : ℕ) :
    singleBatemanHornLocalFactor f p =
      (1 - (modularRootCount f p : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹ := rfl

@[simp]
theorem familyBatemanHornLocalFactor_singleton (f : ℤ[X]) (p : ℕ) :
    familyBatemanHornLocalFactor (fun _ : Fin 1 ↦ f) p = singleBatemanHornLocalFactor f p := by
  simp [familyBatemanHornLocalFactor_def, singleBatemanHornLocalFactor_def]

/-- At every prime $p$, `PaperLib.Polynomial.singleBatemanHornLocalFactor` agrees with
`PaperLib.Polynomial.batemanHornLocalFactor`. -/
theorem singleBatemanHornLocalFactor_eq_batemanHornLocalFactor (f : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    singleBatemanHornLocalFactor f p = PaperLib.Polynomial.batemanHornLocalFactor f p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [singleBatemanHornLocalFactor_def, PaperLib.Polynomial.batemanHornLocalFactor_def]
  simp only [hp, ↓reduceDIte, modularRootCount_eq_card_zmod]
  have hcard :
      (Finset.univ.filter (fun x : ZMod p ↦ f.eval₂ (Int.castRingHom (ZMod p)) x = 0)).card =
        Fintype.card {r : ZMod p // (f.map (Int.castRingHom (ZMod p))).eval r = 0} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    simp [eval_map]
  rw [hcard, one_div, ← div_eq_mul_inv]

/-- The ordered finite partial product over primes $p \le B$ for the Bateman–Horn constant of a
family $F$. -/
@[expose] noncomputable def familyBatemanHornPartialProd {k : ℕ} (F : Fin k → ℤ[X]) (B : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE B, familyBatemanHornLocalFactor F p

lemma familyBatemanHornPartialProd_def {k : ℕ} (F : Fin k → ℤ[X]) (B : ℕ) :
    familyBatemanHornPartialProd F B = ∏ p ∈ Nat.primesLE B, familyBatemanHornLocalFactor F p := rfl

/-- The ordered finite partial product over primes $p \le B$ for the Bateman–Horn constant of a
single polynomial $f$. -/
@[expose] noncomputable def singleBatemanHornPartialProd (f : ℤ[X]) (B : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE B, singleBatemanHornLocalFactor f p

lemma singleBatemanHornPartialProd_def (f : ℤ[X]) (B : ℕ) :
    singleBatemanHornPartialProd f B =
      ∏ p ∈ Nat.primesLE B, singleBatemanHornLocalFactor f p := rfl

@[simp]
theorem familyBatemanHornPartialProd_singleton (f : ℤ[X]) (B : ℕ) :
    familyBatemanHornPartialProd (fun _ : Fin 1 ↦ f) B = singleBatemanHornPartialProd f B := by
  simp [familyBatemanHornPartialProd_def, singleBatemanHornPartialProd_def]

/-- Convergence of the ordered Bateman–Horn Euler product over primes $p \le B$ for a family $F$
to $C \in \mathbb{R}$ as $B \to \infty$. -/
@[expose] def HasFamilyBatemanHornConstant {k : ℕ} (F : Fin k → ℤ[X]) (C : ℝ) : Prop :=
  Filter.Tendsto (familyBatemanHornPartialProd F) Filter.atTop (𝓝 C)

lemma hasFamilyBatemanHornConstant_def {k : ℕ} (F : Fin k → ℤ[X]) (C : ℝ) :
    HasFamilyBatemanHornConstant F C =
      Filter.Tendsto (familyBatemanHornPartialProd F) Filter.atTop (𝓝 C) := rfl

@[simp, grind =]
theorem hasFamilyBatemanHornConstant_iff {k : ℕ} {F : Fin k → ℤ[X]} {C : ℝ} :
    HasFamilyBatemanHornConstant F C ↔
      Filter.Tendsto (familyBatemanHornPartialProd F) Filter.atTop (𝓝 C) := Iff.rfl

/-- Uniqueness of the ordered Bateman–Horn constant for a polynomial family $F$. -/
theorem HasFamilyBatemanHornConstant.eq {k : ℕ} {F : Fin k → ℤ[X]} {C₁ C₂ : ℝ}
    (h₁ : HasFamilyBatemanHornConstant F C₁) (h₂ : HasFamilyBatemanHornConstant F C₂) :
    C₁ = C₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Convergence of the ordered Bateman–Horn Euler product over primes $p \le B$ for a single
polynomial $f \in \mathbb{Z}[X]$ to $C \in \mathbb{R}$ as $B \to \infty$. -/
@[expose] def HasSingleBatemanHornConstant (f : ℤ[X]) (C : ℝ) : Prop :=
  Filter.Tendsto (singleBatemanHornPartialProd f) Filter.atTop (𝓝 C)

lemma hasSingleBatemanHornConstant_def (f : ℤ[X]) (C : ℝ) :
    HasSingleBatemanHornConstant f C =
      Filter.Tendsto (singleBatemanHornPartialProd f) Filter.atTop (𝓝 C) := rfl

@[simp, grind =]
theorem hasSingleBatemanHornConstant_iff {f : ℤ[X]} {C : ℝ} :
    HasSingleBatemanHornConstant f C ↔
      Filter.Tendsto (singleBatemanHornPartialProd f) Filter.atTop (𝓝 C) := Iff.rfl

/-- Uniqueness of the ordered Bateman–Horn constant for a single polynomial $f$. -/
theorem HasSingleBatemanHornConstant.eq {f : ℤ[X]} {C₁ C₂ : ℝ}
    (h₁ : HasSingleBatemanHornConstant f C₁) (h₂ : HasSingleBatemanHornConstant f C₂) :
    C₁ = C₂ :=
  tendsto_nhds_unique h₁ h₂

theorem hasFamilyBatemanHornConstant_singleton_iff (f : ℤ[X]) (C : ℝ) :
    HasFamilyBatemanHornConstant (fun _ : Fin 1 ↦ f) C ↔ HasSingleBatemanHornConstant f C := by
  have h : familyBatemanHornPartialProd (fun _ : Fin 1 ↦ f) = singleBatemanHornPartialProd f :=
    _root_.funext (familyBatemanHornPartialProd_singleton f)
  rw [HasFamilyBatemanHornConstant, HasSingleBatemanHornConstant, h]

/-- Every local Euler factor for $X$ at a prime $p$ equals $1$. -/
theorem singleBatemanHornLocalFactor_X {p : ℕ} (hp : p.Prime) :
    singleBatemanHornLocalFactor (X : ℤ[X]) p = 1 := by
  rw [singleBatemanHornLocalFactor_eq_batemanHornLocalFactor X hp,
    PaperLib.Polynomial.batemanHornLocalFactor_X]

/-- Positive witness: the polynomial $X$ has ordered Bateman–Horn constant $1$. -/
theorem hasSingleBatemanHornConstant_X : HasSingleBatemanHornConstant (X : ℤ[X]) 1 := by
  have hconst : singleBatemanHornPartialProd (X : ℤ[X]) = fun _ ↦ (1 : ℝ) := _root_.funext fun B ↦
    Finset.prod_eq_one fun p hp ↦ singleBatemanHornLocalFactor_X (Nat.prime_of_mem_primesLE hp)
  rw [hasSingleBatemanHornConstant_iff, hconst]
  exact tendsto_const_nhds

/-- Positive witness: the singleton family $(X)$ has ordered Bateman–Horn constant $1$. -/
theorem hasFamilyBatemanHornConstant_singleton_X :
    HasFamilyBatemanHornConstant (fun _ : Fin 1 ↦ (X : ℤ[X])) 1 :=
  (hasFamilyBatemanHornConstant_singleton_iff X 1).mpr hasSingleBatemanHornConstant_X

/-- Negative witness: the ordered Bateman–Horn constant of $X$ is not $0$. -/
theorem not_hasSingleBatemanHornConstant_X_zero :
    ¬ HasSingleBatemanHornConstant (X : ℤ[X]) 0 :=
  fun h0 ↦ one_ne_zero (hasSingleBatemanHornConstant_X.eq h0)

/-! ### 3. Joint Prime-Value Counts, Logarithmic Integrals, and the Conjecture -/

/-- The counting function $P_F(x)$ of positive integers $1 \le n \le x$ such that every $F_i(n)$
is a positive prime integer. -/
@[expose] noncomputable def familyPrimeValCount {k : ℕ} (F : Fin k → ℤ[X]) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ ↦ ∀ i : Fin k,
      0 < (F i).eval (n : ℤ) ∧ ((F i).eval (n : ℤ)).natAbs.Prime)).card

lemma familyPrimeValCount_def {k : ℕ} (F : Fin k → ℤ[X]) (x : ℝ) :
    familyPrimeValCount F x =
      ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ ∀ i : Fin k,
          0 < (F i).eval (n : ℤ) ∧ ((F i).eval (n : ℤ)).natAbs.Prime)).card := rfl

/-- For a singleton family $(f)$, `PaperLib.Polynomial.familyPrimeValCount` agrees with
`PaperLib.Polynomial.primeValCount`. -/
@[simp]
theorem familyPrimeValCount_singleton (f : ℤ[X]) (x : ℝ) :
    familyPrimeValCount (fun _ : Fin 1 ↦ f) x = PaperLib.Polynomial.primeValCount f x := by
  rw [familyPrimeValCount_def, PaperLib.Polynomial.primeValCount_eq_card_filter]
  congr 1; ext n; simp

/-- For the singleton family $(X)$, `PaperLib.Polynomial.familyPrimeValCount` equals
$\pi(\lfloor x \rfloor)$. -/
theorem familyPrimeValCount_singleton_X (x : ℝ) :
    familyPrimeValCount (fun _ : Fin 1 ↦ (X : ℤ[X])) x = Nat.primeCounting ⌊x⌋₊ := by
  rw [familyPrimeValCount_def, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Icc_one]
  congr 1; ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, eval_X, Int.natAbs_natCast, Nat.cast_pos,
    and_congr_right_iff]
  intro hn; have hpos : 0 < n := hn.1; simp [hpos]

/-- The offset logarithmic-power integral $\int_2^x \frac{dt}{(\log t)^k}$ appearing in the
$k$-tuple Bateman–Horn conjecture. -/
@[expose] noncomputable def batemanHornLogIntegral (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ k

lemma batemanHornLogIntegral_def (k : ℕ) (x : ℝ) :
    batemanHornLogIntegral k x = ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ k := rfl

/-- At $k = 1$, `PaperLib.Polynomial.batemanHornLogIntegral` coincides with
`TauCeti.Real.logIntegral`. -/
@[simp]
theorem batemanHornLogIntegral_one_eq_logIntegral (x : ℝ) :
    batemanHornLogIntegral 1 x = TauCeti.Real.logIntegral x := by
  simp [batemanHornLogIntegral_def, TauCeti.Real.logIntegral_def]

/-- Object-wise ordered Bateman–Horn asymptotic for a single polynomial $f \in \mathbb{Z}[X]$ with
ordered Euler-product constant $C$: $P_f(x) \sim \frac{C}{\deg f}\,\mathrm{Li}(x)$ as
$x \to \infty$. -/
@[expose] def SatisfiesOrderedBatemanHorn (f : ℤ[X]) (C : ℝ) : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun x : ℝ ↦ (PaperLib.Polynomial.primeValCount f x : ℝ))
    (fun x : ℝ ↦ (C / (f.natDegree : ℝ)) * TauCeti.Real.logIntegral x)

lemma satisfiesOrderedBatemanHorn_def (f : ℤ[X]) (C : ℝ) :
    SatisfiesOrderedBatemanHorn f C =
      Asymptotics.IsEquivalent Filter.atTop
        (fun x : ℝ ↦ (PaperLib.Polynomial.primeValCount f x : ℝ))
        (fun x : ℝ ↦ (C / (f.natDegree : ℝ)) * TauCeti.Real.logIntegral x) := rfl

@[simp, grind =]
theorem satisfiesOrderedBatemanHorn_iff {f : ℤ[X]} {C : ℝ} :
    SatisfiesOrderedBatemanHorn f C ↔
      Asymptotics.IsEquivalent Filter.atTop
        (fun x : ℝ ↦ (PaperLib.Polynomial.primeValCount f x : ℝ))
        (fun x : ℝ ↦ (C / (f.natDegree : ℝ)) * TauCeti.Real.logIntegral x) := Iff.rfl

/-- **Ordered Univariate Bateman–Horn Conjecture**: every admissible polynomial
$f \in \mathbb{Z}[X]$ whose ordered Euler product converges to $C \in \mathbb{R}$ satisfies
$P_f(x) \sim \frac{C}{\deg f}\,\mathrm{Li}(x)$. -/
@[expose] def OrderedBatemanHornConjecture : Prop :=
  ∀ (f : ℤ[X]), IsAdmissiblePolynomial f →
    ∀ (C : ℝ), HasSingleBatemanHornConstant f C → SatisfiesOrderedBatemanHorn f C

lemma orderedBatemanHornConjecture_def :
    OrderedBatemanHornConjecture =
      (∀ (f : ℤ[X]), IsAdmissiblePolynomial f →
        ∀ (C : ℝ), HasSingleBatemanHornConstant f C → SatisfiesOrderedBatemanHorn f C) := rfl

@[grind =]
theorem orderedBatemanHornConjecture_iff :
    OrderedBatemanHornConjecture ↔
      ∀ (f : ℤ[X]), IsAdmissiblePolynomial f →
        ∀ (C : ℝ), HasSingleBatemanHornConstant f C → SatisfiesOrderedBatemanHorn f C := Iff.rfl

/-- Object-wise Bateman–Horn asymptotic for a $k$-tuple $F : \mathrm{Fin}\, k \to \mathbb{Z}[X]$
with ordered Euler-product constant $C$:
$P_F(x) \sim \frac{C}{\prod_{i=1}^k \deg F_i} \int_2^x \frac{dt}{(\log t)^k}$ as $x \to \infty$. -/
@[expose] def SatisfiesFamilyBatemanHorn {k : ℕ} (F : Fin k → ℤ[X]) (C : ℝ) : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun x : ℝ ↦ (familyPrimeValCount F x : ℝ))
    (fun x : ℝ ↦ (C / (∏ i : Fin k, ((F i).natDegree : ℝ))) * batemanHornLogIntegral k x)

lemma satisfiesFamilyBatemanHorn_def {k : ℕ} (F : Fin k → ℤ[X]) (C : ℝ) :
    SatisfiesFamilyBatemanHorn F C =
      Asymptotics.IsEquivalent Filter.atTop
        (fun x : ℝ ↦ (familyPrimeValCount F x : ℝ))
        (fun x : ℝ ↦ (C / (∏ i : Fin k, ((F i).natDegree : ℝ))) * batemanHornLogIntegral k x) :=
  rfl

@[simp, grind =]
theorem satisfiesFamilyBatemanHorn_iff {k : ℕ} {F : Fin k → ℤ[X]} {C : ℝ} :
    SatisfiesFamilyBatemanHorn F C ↔
      Asymptotics.IsEquivalent Filter.atTop
        (fun x : ℝ ↦ (familyPrimeValCount F x : ℝ))
        (fun x : ℝ ↦ (C / (∏ i : Fin k, ((F i).natDegree : ℝ))) * batemanHornLogIntegral k x) :=
  Iff.rfl

/-- **Polynomial-Tuple Bateman–Horn Conjecture (Bateman–Horn 1962)**: for any nonempty admissible
family $F_1, \dots, F_k \in \mathbb{Z}[X]$ whose ordered Euler product converges to
$C \in \mathbb{R}$, $P_F(x) \sim \frac{C}{\prod_{i=1}^k \deg F_i} \int_2^x \frac{dt}{(\log t)^k}$
as $x \to \infty$. -/
@[expose] def FamilyBatemanHornConjecture : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (F : Fin k → ℤ[X]),
    IsAdmissiblePolyFamily F →
    ∀ (C : ℝ), HasFamilyBatemanHornConstant F C → SatisfiesFamilyBatemanHorn F C

lemma familyBatemanHornConjecture_def :
    FamilyBatemanHornConjecture =
      (∀ (k : ℕ), 0 < k → ∀ (F : Fin k → ℤ[X]),
        IsAdmissiblePolyFamily F →
        ∀ (C : ℝ), HasFamilyBatemanHornConstant F C → SatisfiesFamilyBatemanHorn F C) := rfl

@[grind =]
theorem familyBatemanHornConjecture_iff :
    FamilyBatemanHornConjecture ↔
      ∀ (k : ℕ), 0 < k → ∀ (F : Fin k → ℤ[X]),
        IsAdmissiblePolyFamily F →
        ∀ (C : ℝ), HasFamilyBatemanHornConstant F C → SatisfiesFamilyBatemanHorn F C := Iff.rfl

/-- Under `PaperLib.Polynomial.FamilyBatemanHornConjecture`, any admissible polynomial
$f \in \mathbb{Z}[X]$ with ordered Bateman–Horn constant $C$ satisfies
$P_f(x) \sim \frac{C}{\deg f}\,\mathrm{Li}(x)$. -/
theorem FamilyBatemanHornConjecture.isEquivalent_single_poly_logIntegral
    (hBH : FamilyBatemanHornConjecture) {f : ℤ[X]} (hf : IsAdmissiblePolynomial f)
    {C : ℝ} (hC : HasSingleBatemanHornConstant f C) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ (familyPrimeValCount (fun _ : Fin 1 ↦ f) x : ℝ))
      (fun x : ℝ ↦ (C / (f.natDegree : ℝ)) * TauCeti.Real.logIntegral x) := by
  have h1 := hBH 1 zero_lt_one (fun _ : Fin 1 ↦ f)
    ((isAdmissiblePolyFamily_singleton_iff f).mpr hf) C
    ((hasFamilyBatemanHornConstant_singleton_iff f C).mpr hC)
  rw [satisfiesFamilyBatemanHorn_iff] at h1
  simpa using h1

/-- `PaperLib.Polynomial.FamilyBatemanHornConjecture` implies
`PaperLib.Polynomial.OrderedBatemanHornConjecture`. -/
theorem FamilyBatemanHornConjecture.orderedBatemanHornConjecture
    (hBH : FamilyBatemanHornConjecture) : OrderedBatemanHornConjecture := by
  intro f hf C hC
  have h := hBH.isEquivalent_single_poly_logIntegral hf hC
  simpa [SatisfiesOrderedBatemanHorn] using h

/-- `PaperLib.Polynomial.OrderedBatemanHornConjecture` implies the Prime Number Theorem
$\pi(\lfloor x \rfloor) \sim x / \log x$. -/
theorem OrderedBatemanHornConjecture.primeNumberTheorem
    (hBH : OrderedBatemanHornConjecture) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) (fun x : ℝ ↦ x / Real.log x) := by
  have hX := hBH X isAdmissiblePolynomial_X 1 hasSingleBatemanHornConstant_X
  rw [satisfiesOrderedBatemanHorn_iff] at hX
  have hcnt : (fun x : ℝ ↦ (PaperLib.Polynomial.primeValCount (X : ℤ[X]) x : ℝ)) =
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) := _root_.funext fun x ↦ by
    rw [← familyPrimeValCount_singleton, familyPrimeValCount_singleton_X]
  rw [hcnt, natDegree_X, Nat.cast_one, div_one] at hX
  simp only [one_mul] at hX
  exact hX.trans TauCeti.Real.logIntegral_isEquivalent_div_log

private lemma rat_primeCount_eq_primeCounting (x : ℝ) :
    TauCeti.primeCount ℚ Set.univ x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  classical
  rw [TauCeti.primeCount_apply]
  have hsum :
      ∑ v ∈ TauCeti.primesLE ℚ x, Set.univ.indicator 1 v =
        ∑ _p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) := by
    refine Finset.sum_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_ ?_
    · intro v hv
      rw [TauCeti.mem_normLE] at hv
      have hp : (Ideal.absNorm v.asIdeal).Prime := by
        rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
        exact Rat.HeightOneSpectrum.prime_natGenerator v
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hv, hp⟩
    · intro v₁ _ v₂ _ h
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at h
      exact (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).injective
        (Subtype.ext h)
    · intro p hp
      rw [Nat.mem_primesLE] at hp
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2
      refine ⟨v, ?_, hv⟩
      rw [TauCeti.mem_normLE, hv]
      have hx0 : 0 ≤ x := by
        by_contra! hneg
        have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
        exact hp.2.ne_zero (Nat.eq_zero_of_le_zero (hfl ▸ hp.1))
      exact (Nat.le_floor_iff hx0).mp hp.1
    · intro _ _; simp
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]

/-- Unconditional verification of `SatisfiesOrderedBatemanHorn` for $f(X) = X$ with $C = 1$. -/
theorem satisfiesOrderedBatemanHorn_X : SatisfiesOrderedBatemanHorn (X : ℤ[X]) 1 := by
  rw [satisfiesOrderedBatemanHorn_iff, natDegree_X, Nat.cast_one, div_one]
  simp only [one_mul]
  have hpnt := TauCeti.primeCount_univ_isEquivalent_div_log ℚ
  rw [show TauCeti.primeCount ℚ Set.univ = (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) from
    _root_.funext rat_primeCount_eq_primeCounting] at hpnt
  have hcnt : (fun x : ℝ ↦ (PaperLib.Polynomial.primeValCount (X : ℤ[X]) x : ℝ)) =
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) := _root_.funext fun x ↦ by
    rw [← familyPrimeValCount_singleton, familyPrimeValCount_singleton_X]
  rw [hcnt]
  exact hpnt.trans TauCeti.Real.logIntegral_isEquivalent_div_log.symm

/-- Unconditional verification of `SatisfiesFamilyBatemanHorn` for the singleton family $(X)$ with
$C = 1$. -/
theorem satisfiesFamilyBatemanHorn_singleton_X :
    SatisfiesFamilyBatemanHorn (fun _ : Fin 1 ↦ (X : ℤ[X])) 1 := by
  have h := satisfiesOrderedBatemanHorn_X
  rw [satisfiesOrderedBatemanHorn_iff] at h
  simpa [SatisfiesFamilyBatemanHorn] using h

/-! ### 4. Unconditional Convergence of Quadratic Legendre Bateman–Horn Products -/

private lemma abs_log_legendreRatio_le {p : ℕ} (hp3 : 3 ≤ p) {w : ℕ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hw : (w : ℤ) = 1 + ε) :
    0 < ((1 - (w : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹) /
        (1 - (ε : ℝ) / (p : ℝ)) ∧
      |Real.log (((1 - (w : ℝ) / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹) /
        (1 - (ε : ℝ) / (p : ℝ)))| ≤ 4 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hp_sq_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  have hwR : (w : ℝ) = 1 + (ε : ℝ) := by exact_mod_cast hw
  set pR : ℝ := (p : ℝ)
  set r : ℝ := ((1 - (w : ℝ) / pR) * (1 - 1 / pR)⁻¹) / (1 - (ε : ℝ) / pR)
  rcases hε with rfl | rfl
  · have hw2 : (w : ℝ) = 2 := by rw [hwR]; norm_num
    have hr_eq : r = (pR * (pR - 2)) / (pR - 1) ^ 2 := by
      simp only [r, hw2, Int.cast_one]
      have h1 : pR - 1 ≠ 0 := hp1_pos.ne'
      have hp0 : pR ≠ 0 := hp_pos.ne'
      field_simp
    have hr_pos : 0 < r := by rw [hr_eq]; positivity
    have hr_le : r ≤ 1 := by
      rw [hr_eq, div_le_one (sq_pos_of_pos hp1_pos)]; nlinarith
    have hlog_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le hr_le
    have hinv : 1 - r⁻¹ = -(1 / (pR * (pR - 2))) := by
      rw [hr_eq, inv_div]
      have hp0 : pR ≠ 0 := hp_pos.ne'
      have hp2ne : pR - 2 ≠ 0 := hp2_pos.ne'
      field_simp; ring
    have hlower : -(1 / (pR * (pR - 2))) ≤ Real.log r := by
      rw [← hinv]; exact Real.one_sub_inv_le_log_of_pos hr_pos
    have hle4 : 1 / (pR * (pR - 2)) ≤ 4 / pR ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hp_pos hp2_pos) (sq_pos_of_pos hp_pos)]; nlinarith
    refine ⟨hr_pos, abs_le.mpr ⟨by linarith, hlog_nonpos.trans (by positivity)⟩⟩
  · have hw0 : (w : ℝ) = 0 := by rw [hwR]; norm_num
    have hr_eq : r = pR ^ 2 / (pR ^ 2 - 1) := by
      simp only [r, hw0, Int.cast_neg, Int.cast_one, zero_div, sub_zero, one_mul]
      have h1 : pR - 1 ≠ 0 := hp1_pos.ne'
      have h1' : pR + 1 ≠ 0 := by linarith
      have hp0 : pR ≠ 0 := hp_pos.ne'
      have hsq : pR ^ 2 - 1 ≠ 0 := by nlinarith
      rw [show (1 : ℝ) - (-1 : ℝ) / pR = (pR + 1) / pR by field_simp; ring,
        show (1 : ℝ) - 1 / pR = (pR - 1) / pR by field_simp]
      field_simp; ring
    have hdenom_pos : 0 < pR ^ 2 - 1 := sub_pos.mpr hp_sq_gt
    have hr_pos : 0 < r := by rw [hr_eq]; positivity
    have hr_ge : 1 ≤ r := by rw [hr_eq, one_le_div hdenom_pos]; linarith
    have hlog_nonneg : 0 ≤ Real.log r := Real.log_nonneg hr_ge
    have hr_sub : r - 1 = 1 / (pR ^ 2 - 1) := by
      rw [hr_eq]; have hd : pR ^ 2 - 1 ≠ 0 := hdenom_pos.ne'; field_simp; ring
    have hupper : Real.log r ≤ 1 / (pR ^ 2 - 1) :=
      hr_sub ▸ Real.log_le_sub_one_of_pos hr_pos
    have hle4 : 1 / (pR ^ 2 - 1) ≤ 4 / pR ^ 2 := by
      rw [div_le_div_iff₀ hdenom_pos (sq_pos_of_pos hp_pos)]; nlinarith
    refine ⟨hr_pos, abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ 4 / pR ^ 2 by positivity],
      hupper.trans hle4⟩⟩

private noncomputable def legendreEulerFactor (D : ℤ) (p : ℕ) : ℝ :=
  if hp : p.Prime then 1 - (@legendreSym p ⟨hp⟩ D : ℝ) / (p : ℝ) else 1

private lemma legendreEulerFactor_of_prime (D : ℤ) {p : ℕ} (hp : p.Prime) :
    legendreEulerFactor D p = 1 - (@legendreSym p ⟨hp⟩ D : ℝ) / (p : ℝ) :=
  dite_eq_left hp

private lemma exists_pos_tendsto_prod_legendreEulerFactor {D : ℤ}
    (hDsq : ¬ IsSquare D) (hDmod : D % 4 = 0 ∨ D % 4 = 1) :
    let S : Finset ℕ := insert 2 (Nat.primesLE D.natAbs)
    ∃ W : ℝ, 0 < W ∧
      (∀ {p : ℕ} [Fact p.Prime], p ∉ S → p ≠ 2 ∧ ¬ (p : ℤ) ∣ D) ∧
      Filter.Tendsto
        (fun B : ℕ ↦ ∏ p ∈ Nat.primesLE B with p ∉ S, legendreEulerFactor D p)
        Filter.atTop (𝓝 W⁻¹) := by
  classical
  intro S
  have hD0 : D ≠ 0 := by rintro rfl; exact hDsq ⟨0, by simp⟩
  let D₀ : ℤ := D.fundamentalDiscrPart
  have hD₀_fund : D₀.IsFundamentalDiscr := Int.isFundamentalDiscr_fundamentalDiscrPart hD0
  have hD₀_ne1 : D₀ ≠ 1 :=
    fun h1 ↦ hDsq ((Int.isSquare_iff_fundamentalDiscrPart_eq_one hDmod hD0).mpr h1)
  have : NeZero D₀.natAbs := hD₀_fund.neZero_natAbs
  have hDeq : D = (D.conductorPart : ℤ) ^ 2 * D₀ :=
    Int.eq_conductorPart_sq_mul_fundamentalDiscrPart hDmod hD0
  let χ := TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D₀ hD₀_fund
  have hχ_ne1 : χ ≠ 1 :=
    mt (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff hD₀_fund).mp hD₀_ne1
  have hL_pos : 0 < χ.LFunction (1 : ℝ) :=
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_LFunction_pos hD₀_fund hD₀_ne1 le_rfl
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primesLE hp'
  have hχ_euler := χ.tendsto_prod_primesLE_filter_notMem_inv_LFunction_one hχ_ne1 hS_prime
  let chiVal (p : ℕ) : ℝ :=
    (TauCeti.Multiquadratic.fundamentalDiscriminantChar D₀ hD₀_fund (p : ZMod D₀.natAbs) : ℝ)
  have hχ_real : ∀ p : ℕ, χ (p : ℕ) = ((chiVal p : ℝ) : ℂ) := fun p ↦ by
    change (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D₀ hD₀_fund
      ((p : ℕ) : ZMod D₀.natAbs)) = _
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]; simp [chiVal]
  have hchiVal_pos : ∀ {p : ℕ}, p.Prime → 0 < 1 - chiVal p / (p : ℝ) := fun {p} hp ↦ by
    have hnorm : ‖χ (p : ℕ)‖ ≤ 1 := χ.norm_le_one (p : ℕ)
    rw [hχ_real p, Complex.norm_real, Real.norm_eq_abs] at hnorm
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hdiv : chiVal p / (p : ℝ) ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (abs_le.mp hnorm).2 (by linarith)).trans
        (one_div_le_one_div_of_le (by norm_num) hp2)
    linarith
  let PS_char : ℝ := ∏ p ∈ S, (1 - chiVal p / (p : ℝ))
  have hPS_char_pos : 0 < PS_char := Finset.prod_pos fun p hp ↦ hchiVal_pos (hS_prime p hp)
  have hL_pos_1 : 0 < χ.LFunction 1 := by simpa using hL_pos
  have hL_re_pos : 0 < (χ.LFunction 1).re := (Complex.lt_def.mp hL_pos_1).1
  have hL_eq : χ.LFunction 1 = (((χ.LFunction 1).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [(Complex.lt_def.mp hL_pos_1).2.symm])
  have hS_prod_eq : (∏ p ∈ S, (1 - χ p / (p : ℂ))) = ((PS_char : ℝ) : ℂ) := by
    simp only [PS_char, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [hχ_real p]; push_cast; rfl
  let W : ℝ := (χ.LFunction 1).re * PS_char
  have hW_pos : 0 < W := mul_pos hL_re_pos hPS_char_pos
  have hlim_eq : χ.LFunction 1 * ∏ p ∈ S, (1 - χ p / (p : ℂ)) = ((W : ℝ) : ℂ) := by
    rw [hL_eq, hS_prod_eq, ← Complex.ofReal_mul]
  have hχ_inv := (hlim_eq ▸ hχ_euler).inv₀ (by simpa using Complex.ofReal_ne_zero.mpr hW_pos.ne')
  have hp_not_mem_S : ∀ {p : ℕ} [Fact p.Prime], p ∉ S →
      p ≠ 2 ∧ ¬ (p : ℤ) ∣ D ∧ chiVal p = (legendreSym p D : ℝ) := by
    intro p _ hpS
    have hp : p.Prime := Fact.out
    have hp2 : p ≠ 2 := fun h2 ↦ hpS (h2 ▸ Finset.mem_insert_self 2 _)
    have hp_not_le : p ∉ Nat.primesLE D.natAbs := fun hmem ↦ hpS (Finset.mem_insert_of_mem hmem)
    have hDlt : D.natAbs < p := by
      by_contra! hle; exact hp_not_le (Nat.mem_primesLE.mpr ⟨hle, hp⟩)
    have hp_not_dvd_D : ¬ (p : ℤ) ∣ D := fun hdvd ↦
      absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hD0) (Int.natCast_dvd.mp hdvd)) (not_le_of_gt hDlt)
    have hp_not_dvd_c : ¬ (p : ℤ) ∣ (D.conductorPart : ℤ) := fun hdvd ↦
      hp_not_dvd_D (hDeq ▸ dvd_mul_of_dvd_left (dvd_pow hdvd two_ne_zero) D₀)
    have hc_zmod : ((D.conductorPart : ℤ) : ZMod p) ≠ 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).not.mpr hp_not_dvd_c
    have hleg_c : legendreSym p (D.conductorPart : ℤ) ^ 2 = 1 := by
      rcases legendreSym.eq_one_or_neg_one p hc_zmod with h1 | h1 <;> rw [h1] <;> norm_num
    have hleg_eq : legendreSym p D = legendreSym p D₀ := by
      rw [hDeq, sq, mul_assoc, legendreSym.mul, legendreSym.mul, ← mul_assoc, ← sq, hleg_c,
        one_mul]
    have hchar_eq : TauCeti.Multiquadratic.fundamentalDiscriminantChar D₀ hD₀_fund
        (p : ZMod D₀.natAbs) = legendreSym p D := by
      have hcast : ((p : ℕ) : ZMod D₀.natAbs) = (((p : ℕ) : ℤ) : ZMod D₀.natAbs) := by simp
      rw [hcast, TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_legendreSym
        hD₀_fund hp2, ← hleg_eq]
    exact ⟨hp2, hp_not_dvd_D, by simp [chiVal, hchar_eq]⟩
  refine ⟨W, hW_pos, fun {p} _ hpS ↦ ⟨(hp_not_mem_S hpS).1, (hp_not_mem_S hpS).2.1⟩, ?_⟩
  have hre : Filter.Tendsto
      (fun x : ℕ ↦ ((∏ p ∈ Nat.primesLE x with p ∉ S, (1 - χ p / (p : ℂ))⁻¹)⁻¹).re)
      Filter.atTop (𝓝 W⁻¹) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hχ_inv
    rwa [← Complex.ofReal_inv, Complex.ofReal_re] at h1
  refine hre.congr fun B ↦ ?_
  have hprod_eq :
      (∏ p ∈ Nat.primesLE B with p ∉ S, (1 - χ p / (p : ℂ))⁻¹)⁻¹ =
        ((∏ p ∈ Nat.primesLE B with p ∉ S, legendreEulerFactor D p : ℝ) : ℂ) := by
    rw [← Finset.prod_inv_distrib]
    simp only [inv_inv, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp.1
    have : Fact p.Prime := ⟨hp_pr⟩
    rw [hχ_real p, legendreEulerFactor_of_prime D hp_pr, (hp_not_mem_S hp.2).2.2]
    push_cast; rfl
  rw [hprod_eq, Complex.ofReal_re]

private lemma exists_pos_tendsto_prod_ratio_of_abs_log_le {r : ℕ → ℝ} (S : Finset ℕ)
    (hr : ∀ {p : ℕ}, p.Prime → p ∉ S → 0 < r p ∧ |Real.log (r p)| ≤ 4 / (p : ℝ) ^ 2) :
    ∃ R : ℝ, 0 < R ∧
      Filter.Tendsto (fun B : ℕ ↦ ∏ p ∈ Nat.primesLE B with p ∉ S, r p)
        Filter.atTop (𝓝 R) := by
  classical
  let g (p : ℕ) : ℝ := if p.Prime ∧ p ∉ S then Real.log (r p) else 0
  have hg_sum : Summable g := by
    have hmaj : Summable (fun p : ℕ ↦ 4 / (p : ℝ) ^ 2) :=
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (4 : ℝ)).congr fun _ ↦ by ring
    refine Summable.of_norm_bounded hmaj fun p ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hp : p.Prime ∧ p ∉ S
    · simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      exact (hr hp.1 hp.2).2
    · simp only [g, ite_eq_right_iff.mpr fun h ↦ absurd h hp, abs_zero]; positivity
  have hg_tendsto : Filter.Tendsto (fun B : ℕ ↦ ∑ p ∈ Nat.primesLE B, g p)
      Filter.atTop (𝓝 (∑' p : ℕ, g p)) := by
    have hrange := hg_sum.tendsto_sum_tsum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    refine hrange.congr fun B ↦ (Finset.sum_subset (fun p hp ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)) fun p hpr hp ↦ ?_).symm
    by_cases hp_prime : p.Prime
    · exact absurd (Nat.mem_primesLE.mpr
        ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr), hp_prime⟩) hp
    · simp [g, hp_prime]
  refine ⟨Real.exp (∑' p : ℕ, g p), Real.exp_pos _, ?_⟩
  refine ((Real.continuous_exp.tendsto _).comp hg_tendsto).congr fun B ↦ ?_
  simp only [Function.comp_def]
  have hsum_eq : ∑ p ∈ Nat.primesLE B, g p =
      ∑ p ∈ Nat.primesLE B with p ∉ S, Real.log (r p) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE B) (· ∉ S)]
    have h0 : ∑ p ∈ Nat.primesLE B with ¬ p ∉ S, g p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [g, (Finset.mem_filter.mp hp).2]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [Finset.mem_filter] at hp; simp [g, Nat.prime_of_mem_primesLE hp.1, hp.2]
  rw [hsum_eq, Real.exp_sum]
  exact Finset.prod_congr rfl fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact Real.exp_log (hr (Nat.prime_of_mem_primesLE hp.1) hp.2).1

/-- Unconditional Euler-product convergence and strict positivity for single polynomials whose
odd-prime modular root counts follow $1 + \left(\frac{D}{p}\right)$ for a non-square quadratic
discriminant $D \equiv 0, 1 \pmod 4$, provided the $2$-adic local factor is positive. -/
theorem exists_pos_hasSingleBatemanHornConstant_of_legendre {f : ℤ[X]} {D : ℤ}
    (hDsq : ¬ IsSquare D) (hDmod : D % 4 = 0 ∨ D % 4 = 1)
    (h₂ : 0 < singleBatemanHornLocalFactor f 2)
    (hodd : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (modularRootCount f p : ℤ) = 1 + legendreSym p D) :
    ∃ C : ℝ, 0 < C ∧ HasSingleBatemanHornConstant f C := by
  classical
  let S : Finset ℕ := insert 2 (Nat.primesLE D.natAbs)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primesLE hp'
  obtain ⟨W, hW_pos, hp_not_mem_S, hL_prod_leg⟩ :=
    exists_pos_tendsto_prod_legendreEulerFactor hDsq hDmod
  let ratio (p : ℕ) : ℝ := singleBatemanHornLocalFactor f p / legendreEulerFactor D p
  have hratio_props : ∀ {p : ℕ}, p.Prime → p ∉ S →
      0 < ratio p ∧ |Real.log (ratio p)| ≤ 4 / (p : ℝ) ^ 2 := by
    intro p hp hpS
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hp2, hpD⟩ := hp_not_mem_S hpS
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hDz : (D : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).not.mpr hpD
    simpa only [ratio, legendreEulerFactor_of_prime D hp, singleBatemanHornLocalFactor_def] using
      abs_log_legendreRatio_le hp3 (legendreSym.eq_one_or_neg_one p hDz) (hodd p hp2)
  obtain ⟨R, hR_pos, hratio_tendsto⟩ := exists_pos_tendsto_prod_ratio_of_abs_log_le S hratio_props
  have hPS_pos : 0 < ∏ p ∈ S, singleBatemanHornLocalFactor f p := by
    refine Finset.prod_pos fun p hpS ↦ ?_
    have hp : p.Prime := hS_prime p hpS
    rcases eq_or_ne p 2 with rfl | hp2
    · exact h₂
    · have : Fact p.Prime := ⟨hp⟩
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hp.two_le; omega : 3 ≤ p)
      have hw := hodd p hp2
      have hleg_le : legendreSym p D ≤ 1 := by
        by_cases h0 : (D : ZMod p) = 0
        · rw [(legendreSym.eq_zero_iff p D).mpr h0]; omega
        · rcases legendreSym.eq_one_or_neg_one p h0 with h1 | h1 <;> omega
      have hw_le : (modularRootCount f p : ℝ) ≤ 2 := by
        exact_mod_cast (by omega : modularRootCount f p ≤ 2)
      rw [singleBatemanHornLocalFactor_def]
      exact mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))
        (inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))))
  refine ⟨(∏ p ∈ S, singleBatemanHornLocalFactor f p) * (R * W⁻¹),
    mul_pos hPS_pos (mul_pos hR_pos (inv_pos.mpr hW_pos)), ?_⟩
  rw [hasSingleBatemanHornConstant_iff]
  refine (tendsto_const_nhds.mul (hratio_tendsto.mul hL_prod_leg)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (S.sup id)] with B hB
  have hfiltS : (Nat.primesLE B).filter (· ∈ S) = S := by
    ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, and_iff_right_iff_imp]
    exact fun hpS ↦ ⟨(Finset.le_sup (f := id) hpS).trans hB, hS_prime p hpS⟩
  rw [singleBatemanHornPartialProd_def,
    ← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE B) (· ∈ S),
    hfiltS, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp.1
  have : Fact p.Prime := ⟨hp_pr⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.one_lt
  have hDz : (D : ZMod p) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd D p).not.mpr (hp_not_mem_S hp.2).2
  have hden : legendreEulerFactor D p ≠ 0 := by
    rw [legendreEulerFactor_of_prime D hp_pr]
    change 1 - (legendreSym p D : ℝ) / (p : ℝ) ≠ 0
    rcases legendreSym.eq_one_or_neg_one p hDz with h1 | h1 <;> rw [h1]
    · exact sub_ne_zero.mpr (ne_of_gt ((div_lt_one hp_pos).mpr (by push_cast; linarith)))
    · exact sub_ne_zero.mpr (ne_of_gt ((div_lt_one hp_pos).mpr (by push_cast; linarith)))
  exact div_mul_cancel₀ (singleBatemanHornLocalFactor f p) hden

end PaperLib.Polynomial
