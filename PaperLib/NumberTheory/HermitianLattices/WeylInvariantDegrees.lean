module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fundamental Weyl Invariant Degrees and Gross Reductive Motives

This module develops the combinatorics of Chevalley--Weyl invariant degrees of split connected
reductive groups, Solomon's Poincaré polynomial factorization, Gross's Artin--Tate reductive motive
$M_G = \bigoplus_{i=1}^r \chi_i(1 - d_i)$ for split and quasi-split unitary groups, unramified
local Frobenius point-count densities, and Gross's archimedean compact-modulo-center parity
criterion for the rational special $L$-value product $\prod_{i=1}^r (-B_{d_i, \chi_i} / d_i)$,
following R. Steinberg (*Endomorphisms of Linear Algebraic Groups*, Mem. Amer. Math. Soc. **80**,
1968) and B. H. Gross (*On the motive of a reductive group*, Invent. Math. **130**, 1997,
287--313).

## Main definitions

* `NumberTheory.HermitianLattices.glInvariantDegrees`, `slInvariantDegrees`,
  `soOddInvariantDegrees`, `spInvariantDegrees`, `soEvenInvariantDegrees`, `g2InvariantDegrees`,
  `f4InvariantDegrees`, `e6InvariantDegrees`, `e7InvariantDegrees`, `e8InvariantDegrees`:
  explicit fundamental Weyl invariant degree tables for classical and exceptional split reductive
  groups.
* `NumberTheory.HermitianLattices.reductiveDimFromDegrees`, `rootCountFromDegrees`,
  `weylOrderFromDegrees`, `compactSphereDimSum`, `archimedeanPiExponent`:
  degree-derived Lie dimension, root count, Weyl group order, Hopf--Samelson sphere-product
  dimension sum, and archimedean Siegel--Gross period exponent.
* `NumberTheory.HermitianLattices.poincarePoly`, `chevalleyTorusFactorPoly`:
  Solomon--Poincaré polynomial $\prod_{d \in D} \sum_{k=0}^{d-1} X^{2k}$ and cyclotomic-torus
  polynomial $\prod_{d \in D} (X^{2d} - 1)$ over $\mathbb{Q}[X]$.
* `NumberTheory.HermitianLattices.GrossCharacterMotive`, `GrossRatMotive`, `GrossComplexMotive`,
  `splitReductiveMotive`, `unitaryGrossMotive`:
  Dirichlet-character Artin--Tate motives over $\mathbb{Q}$ and $\mathbb{C}$, with split and
  quadratic unitary specializations.
* `NumberTheory.HermitianLattices.localMotiveDensity`, `localMotiveEulerFactor`:
  unramified local Frobenius point-count density and local Artin--Tate Euler factor at $q$.
* `NumberTheory.HermitianLattices.SatisfiesGrossCompactParity`, `motiveBernoulliProduct`:
  Gross's Theorem 4.1 archimedean parity criterion $\chi_i(-1) = (-1)^{d_i}$ (away from the split
  $\mathbb{G}_m$ factor $(d, N) = (1, 1)$) and the motivic generalized Bernoulli product
  $\prod_{i=1}^r (-B_{d_i, \chi_i} / d_i) \in \mathbb{Q}$.
* `NumberTheory.HermitianLattices.weylChiNegThreeInt`, `weylChiNegThree`, `weylChiNegFour`,
  `weylChiPosEight`:
  primitive quadratic Dirichlet characters modulo $3$, $4$, and $8$ supplying explicit imaginary
  and real quadratic unitary witnesses.
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

/-! ### 1. Split Chevalley--Weyl Invariant Degree Tables and Degree-Derived Invariants -/

/-- Fundamental Weyl invariant degrees `[1, 2, ..., n]` of the split general linear group
$\mathrm{GL}_n$ (`\label{def:hl-weyl-invariant-degree-tables}`). -/
def glInvariantDegrees (n : ℕ) : List ℕ := List.range' 1 n

/-- Fundamental Weyl invariant degrees `[2, 3, ..., n]` of the split special linear group
$\mathrm{SL}_n$ for $n \ge 1$ (`\label{def:hl-weyl-invariant-degree-tables}`). -/
def slInvariantDegrees (n : ℕ) : List ℕ := List.range' 2 (n - 1)

/-- Fundamental Weyl invariant degrees `[2, 4, ..., 2n]` of the odd special orthogonal group
$\mathrm{SO}_{2n+1}$ of root type $B_n$ (`\label{def:hl-weyl-invariant-degree-tables}`). -/
def soOddInvariantDegrees (n : ℕ) : List ℕ := (List.range' 1 n).map (2 * ·)

/-- Fundamental Weyl invariant degrees `[2, 4, ..., 2n]` of the symplectic group $\mathrm{Sp}_{2n}$
of root type $C_n$ (`\label{def:hl-weyl-invariant-degree-tables}`). -/
def spInvariantDegrees (n : ℕ) : List ℕ := (List.range' 1 n).map (2 * ·)

/-- Fundamental Weyl invariant degrees `[2, 4, ..., 2n - 2, n]` (ending with the Pfaffian degree
$n$) of the split even special orthogonal group $\mathrm{SO}_{2n}$ of root type $D_n$ for $n \ge 2$
(`\label{def:hl-weyl-invariant-degree-tables}`). -/
def soEvenInvariantDegrees (n : ℕ) : List ℕ :=
  if n = 0 then [] else (List.range' 1 (n - 1)).map (2 * ·) ++ [n]

/-- Fundamental Weyl invariant degrees `[2, 6]` of $G_2$
(`\label{def:hl-weyl-invariant-degree-tables}`). -/
def g2InvariantDegrees : List ℕ := [2, 6]

/-- Fundamental Weyl invariant degrees `[2, 6, 8, 12]` of $F_4$
(`\label{def:hl-weyl-invariant-degree-tables}`). -/
def f4InvariantDegrees : List ℕ := [2, 6, 8, 12]

/-- Fundamental Weyl invariant degrees `[2, 5, 6, 8, 9, 12]` of $E_6$
(`\label{def:hl-weyl-invariant-degree-tables}`). -/
def e6InvariantDegrees : List ℕ := [2, 5, 6, 8, 9, 12]

/-- Fundamental Weyl invariant degrees `[2, 6, 8, 10, 12, 14, 18]` of $E_7$
(`\label{def:hl-weyl-invariant-degree-tables}`). -/
def e7InvariantDegrees : List ℕ := [2, 6, 8, 10, 12, 14, 18]

/-- Fundamental Weyl invariant degrees `[2, 8, 12, 14, 18, 20, 24, 30]` of $E_8$
(`\label{def:hl-weyl-invariant-degree-tables}`). -/
def e8InvariantDegrees : List ℕ := [2, 8, 12, 14, 18, 20, 24, 30]

/-- Dimension $\sum_{d \in D} (2d - 1)$ of a connected reductive group reconstructed from its list
$D$ of fundamental Weyl invariant degrees (`\label{def:hl-weyl-invariant-degree-tables}`). -/
def reductiveDimFromDegrees (ds : List ℕ) : ℕ := (ds.map fun d ↦ 2 * d - 1).sum

/-- Number of roots $|\Phi| = \sum_{d \in D} 2(d - 1)$ reconstructed from a list $D$ of fundamental
Weyl invariant degrees (`\label{def:hl-weyl-invariant-degree-tables}`). -/
def rootCountFromDegrees (ds : List ℕ) : ℕ := (ds.map fun d ↦ 2 * (d - 1)).sum

/-- Order $|W| = \prod_{d \in D} d$ of the Weyl group reconstructed by Chevalley's theorem from a
list $D$ of fundamental Weyl invariant degrees (`\label{def:hl-weyl-invariant-degree-tables}`). -/
def weylOrderFromDegrees (ds : List ℕ) : ℕ := ds.prod

/-- Total real dimension $\sum_{d \in D} (2d - 1)$ of the Hopf--Samelson odd-sphere product
$\prod_{d \in D} S^{2d - 1}$ (`\label{def:hl-weyl-invariant-degree-tables}`). -/
def compactSphereDimSum (ds : List ℕ) : ℕ := (ds.map fun d ↦ 2 * d - 1).sum

/-- Archimedean power-of-$\pi$ exponent $\sum_{d \in D} d = |\Phi^+| + \mathrm{rk}(G)$ governing
the compact Haar period (`\label{def:hl-weyl-invariant-degree-tables}`). -/
def archimedeanPiExponent (ds : List ℕ) : ℕ := ds.sum

@[simp] theorem reductiveDimFromDegrees_nil : reductiveDimFromDegrees [] = 0 := rfl

@[simp] theorem reductiveDimFromDegrees_cons (d : ℕ) (ds : List ℕ) :
    reductiveDimFromDegrees (d :: ds) = (2 * d - 1) + reductiveDimFromDegrees ds := rfl

@[simp] theorem reductiveDimFromDegrees_append (ds₁ ds₂ : List ℕ) :
    reductiveDimFromDegrees (ds₁ ++ ds₂) =
      reductiveDimFromDegrees ds₁ + reductiveDimFromDegrees ds₂ := by
  simp [reductiveDimFromDegrees, List.map_append, List.sum_append]

@[simp] theorem rootCountFromDegrees_nil : rootCountFromDegrees [] = 0 := rfl

@[simp] theorem rootCountFromDegrees_cons (d : ℕ) (ds : List ℕ) :
    rootCountFromDegrees (d :: ds) = 2 * (d - 1) + rootCountFromDegrees ds := rfl

@[simp] theorem rootCountFromDegrees_append (ds₁ ds₂ : List ℕ) :
    rootCountFromDegrees (ds₁ ++ ds₂) =
      rootCountFromDegrees ds₁ + rootCountFromDegrees ds₂ := by
  simp [rootCountFromDegrees, List.map_append, List.sum_append]

@[simp] theorem weylOrderFromDegrees_nil : weylOrderFromDegrees [] = 1 := rfl

@[simp] theorem weylOrderFromDegrees_cons (d : ℕ) (ds : List ℕ) :
    weylOrderFromDegrees (d :: ds) = d * weylOrderFromDegrees ds := rfl

@[simp] theorem weylOrderFromDegrees_append (ds₁ ds₂ : List ℕ) :
    weylOrderFromDegrees (ds₁ ++ ds₂) =
      weylOrderFromDegrees ds₁ * weylOrderFromDegrees ds₂ := by
  simp [weylOrderFromDegrees, List.prod_append]

@[simp] theorem archimedeanPiExponent_nil : archimedeanPiExponent [] = 0 := rfl

@[simp] theorem archimedeanPiExponent_cons (d : ℕ) (ds : List ℕ) :
    archimedeanPiExponent (d :: ds) = d + archimedeanPiExponent ds := rfl

@[simp] theorem archimedeanPiExponent_append (ds₁ ds₂ : List ℕ) :
    archimedeanPiExponent (ds₁ ++ ds₂) =
      archimedeanPiExponent ds₁ + archimedeanPiExponent ds₂ := by
  simp [archimedeanPiExponent, List.sum_append]

/-- Hopf--Samelson sphere dimension identity (`\label{lem:hl-degree-structural-identities}`). -/
@[simp] theorem compactSphereDimSum_eq_reductiveDimFromDegrees (ds : List ℕ) :
    compactSphereDimSum ds = reductiveDimFromDegrees ds := rfl

/-- Cartan decomposition identity on invariant degrees: when every degree satisfies $d \ge 1$,
$\sum_{d \in D} (2d - 1) = |D| + \sum_{d \in D} 2(d - 1)$
(`\label{lem:hl-degree-structural-identities}`). -/
theorem reductiveDimFromDegrees_eq_length_add_rootCount {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) :
    reductiveDimFromDegrees ds = ds.length + rootCountFromDegrees ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : 1 ≤ d := hds d List.mem_cons_self
    have hrec := ih (fun x hx ↦ hds x (List.mem_cons_of_mem d hx))
    simp only [reductiveDimFromDegrees_cons, List.length_cons, rootCountFromDegrees_cons]
    omega

/-- Twice the archimedean $\pi$-exponent equals the reductive dimension plus the rank $|D|$
whenever every degree satisfies $d \ge 1$ (`\label{lem:hl-degree-structural-identities}`). -/
theorem reductiveDimFromDegrees_add_length_eq_two_mul_archimedeanPiExponent {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) :
    reductiveDimFromDegrees ds + ds.length = 2 * archimedeanPiExponent ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : 1 ≤ d := hds d List.mem_cons_self
    have hrec := ih (fun x hx ↦ hds x (List.mem_cons_of_mem d hx))
    simp only [reductiveDimFromDegrees_cons, List.length_cons, archimedeanPiExponent_cons]
    omega

/-- Steinberg's root-count identity $|\Phi| = 2\bigl(\sum_{d \in D} d - |D|\bigr)$ for positive
degree lists (`\label{lem:hl-degree-structural-identities}`). -/
theorem rootCountFromDegrees_eq_two_mul_archimedeanPiExponent_sub_length {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) :
    rootCountFromDegrees ds = 2 * (archimedeanPiExponent ds - ds.length) := by
  have h1 := reductiveDimFromDegrees_eq_length_add_rootCount hds
  have h2 := reductiveDimFromDegrees_add_length_eq_two_mul_archimedeanPiExponent hds
  omega

/-- Every positive degree list has Weyl group order at least $1$
(`\label{lem:hl-degree-structural-identities}`). -/
theorem one_le_weylOrderFromDegrees {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d) :
    1 ≤ weylOrderFromDegrees ds := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rw [weylOrderFromDegrees_cons]
    exact Nat.mul_le_mul (hds d List.mem_cons_self)
      (ih fun x hx ↦ hds x (List.mem_cons_of_mem d hx))

/-- Every degree in `glInvariantDegrees n` is at least $1$
(`\label{lem:hl-degree-structural-identities}`). -/
theorem one_le_of_mem_glInvariantDegrees {n d : ℕ} (hd : d ∈ glInvariantDegrees n) : 1 ≤ d :=
  List.left_le_of_mem_range' hd

/-- Every degree in `slInvariantDegrees n` is at least $2$
(`\label{lem:hl-degree-structural-identities}`). -/
theorem two_le_of_mem_slInvariantDegrees {n d : ℕ} (hd : d ∈ slInvariantDegrees n) : 2 ≤ d :=
  List.left_le_of_mem_range' hd

/-- Every degree in `spInvariantDegrees n` is at least $1$
(`\label{lem:hl-degree-structural-identities}`). -/
theorem one_le_of_mem_spInvariantDegrees {n d : ℕ} (hd : d ∈ spInvariantDegrees n) : 1 ≤ d := by
  rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
  have hk1 : 1 ≤ k := List.left_le_of_mem_range' hk
  omega

/-- Every degree in `soOddInvariantDegrees n` is at least $1$
(`\label{lem:hl-degree-structural-identities}`). -/
theorem one_le_of_mem_soOddInvariantDegrees {n d : ℕ} (hd : d ∈ soOddInvariantDegrees n) :
    1 ≤ d :=
  one_le_of_mem_spInvariantDegrees hd

/-- Every degree in `soEvenInvariantDegrees n` is at least $1$
(`\label{lem:hl-degree-structural-identities}`). -/
theorem one_le_of_mem_soEvenInvariantDegrees {n d : ℕ} (hd : d ∈ soEvenInvariantDegrees n) :
    1 ≤ d := by
  unfold soEvenInvariantDegrees at hd
  split_ifs at hd with hn
  · simp at hd
  · rcases List.mem_append.mp hd with hleft | hright
    · rcases List.mem_map.mp hleft with ⟨k, hk, rfl⟩
      have hk1 : 1 ≤ k := List.left_le_of_mem_range' hk
      omega
    · simp only [List.mem_singleton] at hright
      omega

/-! ### 2. Closed-Form Chevalley--Solomon Theorems for Classical and Exceptional Families -/

private lemma range'_one_succ (n : ℕ) :
    List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
  rw [List.range'_concat, Nat.one_mul, Nat.add_comm]

/-- Rank identity `|glInvariantDegrees n| = n`
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[scoped simp]
theorem length_glInvariantDegrees (n : ℕ) : (glInvariantDegrees n).length = n := by
  simp [glInvariantDegrees]

/-- Twice the archimedean $\pi$-exponent of $\mathrm{GL}_n$ equals $n(n + 1)$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem two_mul_archimedeanPiExponent_glInvariantDegrees (n : ℕ) :
    2 * archimedeanPiExponent (glInvariantDegrees n) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgl : glInvariantDegrees (n + 1) = glInvariantDegrees n ++ [n + 1] :=
      range'_one_succ n
    rw [hgl, archimedeanPiExponent_append, archimedeanPiExponent_cons,
      archimedeanPiExponent_nil, Nat.add_zero, Nat.mul_add, ih]
    ring

/-- Closed-form archimedean $\pi$-exponent $\sum_{j=1}^n j = n(n + 1)/2$ for $\mathrm{GL}_n$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[simp]
theorem archimedeanPiExponent_glInvariantDegrees (n : ℕ) :
    archimedeanPiExponent (glInvariantDegrees n) = n * (n + 1) / 2 := by
  have h2 := two_mul_archimedeanPiExponent_glInvariantDegrees n
  omega

/-- Closed-form Chevalley dimension $\sum_{j=1}^n (2j - 1) = n^2$ for $\mathrm{GL}_n$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[simp]
theorem reductiveDimFromDegrees_glInvariantDegrees (n : ℕ) :
    reductiveDimFromDegrees (glInvariantDegrees n) = n ^ 2 := by
  have hrel := reductiveDimFromDegrees_add_length_eq_two_mul_archimedeanPiExponent
    (ds := glInvariantDegrees n) (fun _ hd ↦ one_le_of_mem_glInvariantDegrees hd)
  rw [length_glInvariantDegrees, two_mul_archimedeanPiExponent_glInvariantDegrees] at hrel
  have hsq : n * (n + 1) = n ^ 2 + n := by ring
  omega

/-- Closed-form root count $|\Phi(\mathrm{GL}_n)| = n(n - 1)$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[simp]
theorem rootCountFromDegrees_glInvariantDegrees (n : ℕ) :
    rootCountFromDegrees (glInvariantDegrees n) = n * (n - 1) := by
  have hrel := reductiveDimFromDegrees_eq_length_add_rootCount
    (ds := glInvariantDegrees n) (fun _ hd ↦ one_le_of_mem_glInvariantDegrees hd)
  rw [reductiveDimFromDegrees_glInvariantDegrees, length_glInvariantDegrees] at hrel
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hsq : (m + 1) ^ 2 = (m + 1) + (m + 1) * m := by ring
    omega

/-- Closed-form Weyl group order $|W(\mathrm{GL}_n)| = n!$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[simp]
theorem weylOrderFromDegrees_glInvariantDegrees (n : ℕ) :
    weylOrderFromDegrees (glInvariantDegrees n) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgl : glInvariantDegrees (n + 1) = glInvariantDegrees n ++ [n + 1] :=
      range'_one_succ n
    rw [hgl, weylOrderFromDegrees_append, weylOrderFromDegrees_cons,
      weylOrderFromDegrees_nil, Nat.mul_one, ih, Nat.factorial_succ, Nat.mul_comm]

/-- Decomposition `glInvariantDegrees n = 1 :: slInvariantDegrees n` for $n \ge 1$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem glInvariantDegrees_eq_cons_slInvariantDegrees {n : ℕ} (hn : 1 ≤ n) :
    glInvariantDegrees n = 1 :: slInvariantDegrees n := by
  cases n with
  | zero => omega
  | succ m => rfl

/-- Semisimple rank identity `|slInvariantDegrees n| = n - 1`
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[scoped simp]
theorem length_slInvariantDegrees (n : ℕ) : (slInvariantDegrees n).length = n - 1 := by
  simp [slInvariantDegrees]

/-- Closed-form Chevalley dimension $\sum_{j=2}^n (2j - 1) = n^2 - 1$ for $\mathrm{SL}_n$
($n \ge 1$) (`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem reductiveDimFromDegrees_slInvariantDegrees {n : ℕ} (hn : 1 ≤ n) :
    reductiveDimFromDegrees (slInvariantDegrees n) = n ^ 2 - 1 := by
  have hgl := reductiveDimFromDegrees_glInvariantDegrees n
  rw [glInvariantDegrees_eq_cons_slInvariantDegrees hn, reductiveDimFromDegrees_cons] at hgl
  omega

/-- Closed-form root count $|\Phi(\mathrm{SL}_n)| = n(n - 1)$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[simp]
theorem rootCountFromDegrees_slInvariantDegrees (n : ℕ) :
    rootCountFromDegrees (slInvariantDegrees n) = n * (n - 1) := by
  cases n with
  | zero => rfl
  | succ m =>
    have hgl := rootCountFromDegrees_glInvariantDegrees (m + 1)
    rw [glInvariantDegrees_eq_cons_slInvariantDegrees (Nat.succ_pos m),
      rootCountFromDegrees_cons] at hgl
    simpa using hgl

/-- Closed-form Weyl group order $|W(\mathrm{SL}_n)| = n!$ for $n \ge 1$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem weylOrderFromDegrees_slInvariantDegrees {n : ℕ} (hn : 1 ≤ n) :
    weylOrderFromDegrees (slInvariantDegrees n) = n.factorial := by
  have hgl := weylOrderFromDegrees_glInvariantDegrees n
  rw [glInvariantDegrees_eq_cons_slInvariantDegrees hn, weylOrderFromDegrees_cons,
    Nat.one_mul] at hgl
  exact hgl

/-- Closed-form archimedean $\pi$-exponent $\sum_{j=2}^n j = n(n + 1)/2 - 1$ for $\mathrm{SL}_n$
($n \ge 1$) (`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem archimedeanPiExponent_slInvariantDegrees {n : ℕ} (hn : 1 ≤ n) :
    archimedeanPiExponent (slInvariantDegrees n) = n * (n + 1) / 2 - 1 := by
  have hgl := archimedeanPiExponent_glInvariantDegrees n
  rw [glInvariantDegrees_eq_cons_slInvariantDegrees hn, archimedeanPiExponent_cons] at hgl
  omega

/-- Langlands-dual root systems $B_n$ and $C_n$ share identical fundamental Weyl invariant degree
lists `[2, 4, ..., 2n]` (`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[simp]
theorem soOddInvariantDegrees_eq_spInvariantDegrees (n : ℕ) :
    soOddInvariantDegrees n = spInvariantDegrees n := rfl

/-- Rank identity `|spInvariantDegrees n| = n`
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[scoped simp]
theorem length_spInvariantDegrees (n : ℕ) : (spInvariantDegrees n).length = n := by
  simp [spInvariantDegrees]

/-- Rank identity `|soOddInvariantDegrees n| = n`
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem length_soOddInvariantDegrees (n : ℕ) : (soOddInvariantDegrees n).length = n := by
  simp

/-- Closed-form archimedean $\pi$-exponent $\sum_{j=1}^n 2j = n(n + 1)$ for $\mathrm{Sp}_{2n}$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[simp]
theorem archimedeanPiExponent_spInvariantDegrees (n : ℕ) :
    archimedeanPiExponent (spInvariantDegrees n) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsp : spInvariantDegrees (n + 1) = spInvariantDegrees n ++ [2 * (n + 1)] := by
      simp [spInvariantDegrees, range'_one_succ]
    rw [hsp, archimedeanPiExponent_append, archimedeanPiExponent_cons,
      archimedeanPiExponent_nil, Nat.add_zero, ih]
    ring

/-- Closed-form Chevalley dimension $\sum_{j=1}^n (4j - 1) = n(2n + 1)$ for $\mathrm{Sp}_{2n}$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[simp]
theorem reductiveDimFromDegrees_spInvariantDegrees (n : ℕ) :
    reductiveDimFromDegrees (spInvariantDegrees n) = n * (2 * n + 1) := by
  have hrel := reductiveDimFromDegrees_add_length_eq_two_mul_archimedeanPiExponent
    (ds := spInvariantDegrees n) (fun _ hd ↦ one_le_of_mem_spInvariantDegrees hd)
  rw [length_spInvariantDegrees, archimedeanPiExponent_spInvariantDegrees] at hrel
  have hmul : 2 * (n * (n + 1)) = n * (2 * n + 1) + n := by ring
  omega

/-- Closed-form root count $|\Phi(C_n)| = 2n^2$ for $\mathrm{Sp}_{2n}$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[simp]
theorem rootCountFromDegrees_spInvariantDegrees (n : ℕ) :
    rootCountFromDegrees (spInvariantDegrees n) = 2 * n ^ 2 := by
  have hrel := reductiveDimFromDegrees_eq_length_add_rootCount
    (ds := spInvariantDegrees n) (fun _ hd ↦ one_le_of_mem_spInvariantDegrees hd)
  rw [reductiveDimFromDegrees_spInvariantDegrees, length_spInvariantDegrees] at hrel
  have hmul : n * (2 * n + 1) = n + 2 * n ^ 2 := by ring
  omega

/-- Closed-form hyperoctahedral Weyl group order $|W(C_n)| = 2^n n!$ for $\mathrm{Sp}_{2n}$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[simp]
theorem weylOrderFromDegrees_spInvariantDegrees (n : ℕ) :
    weylOrderFromDegrees (spInvariantDegrees n) = 2 ^ n * n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsp : spInvariantDegrees (n + 1) = spInvariantDegrees n ++ [2 * (n + 1)] := by
      simp [spInvariantDegrees, range'_one_succ]
    rw [hsp, weylOrderFromDegrees_append, weylOrderFromDegrees_cons,
      weylOrderFromDegrees_nil, Nat.mul_one, ih, Nat.pow_succ, Nat.factorial_succ]
    ring

/-- Closed-form Chevalley dimension, root count, Weyl order, and $\pi$-exponent for
$\mathrm{SO}_{2n+1}$ (`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem chevalleyInvariants_soOddInvariantDegrees (n : ℕ) :
    reductiveDimFromDegrees (soOddInvariantDegrees n) = n * (2 * n + 1) ∧
      rootCountFromDegrees (soOddInvariantDegrees n) = 2 * n ^ 2 ∧
      weylOrderFromDegrees (soOddInvariantDegrees n) = 2 ^ n * n.factorial ∧
      archimedeanPiExponent (soOddInvariantDegrees n) = n * (n + 1) := by
  simp

/-- Decomposition `soEvenInvariantDegrees n = spInvariantDegrees (n - 1) ++ [n]` for $n \ge 1$
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem soEvenInvariantDegrees_eq_sp_append {n : ℕ} (hn : 1 ≤ n) :
    soEvenInvariantDegrees n = spInvariantDegrees (n - 1) ++ [n] := by
  have hne : n ≠ 0 := by omega
  simp [soEvenInvariantDegrees, spInvariantDegrees, hne]

/-- Rank identity `|soEvenInvariantDegrees n| = n`
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
@[scoped simp]
theorem length_soEvenInvariantDegrees (n : ℕ) : (soEvenInvariantDegrees n).length = n := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [soEvenInvariantDegrees_eq_sp_append (Nat.succ_pos m)]
    simp

/-- Closed-form archimedean $\pi$-exponent $\sum_{j=1}^{n-1} 2j + n = n^2$ for $\mathrm{SO}_{2n}$
($n \ge 2$) (`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem archimedeanPiExponent_soEvenInvariantDegrees {n : ℕ} (hn : 2 ≤ n) :
    archimedeanPiExponent (soEvenInvariantDegrees n) = n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [soEvenInvariantDegrees_eq_sp_append (by omega), hm]
  simp only [archimedeanPiExponent_append, archimedeanPiExponent_spInvariantDegrees,
    archimedeanPiExponent_cons, archimedeanPiExponent_nil, Nat.add_zero]
  ring

/-- Closed-form Chevalley dimension $n(2n - 1)$ for $\mathrm{SO}_{2n}$ ($n \ge 2$)
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem reductiveDimFromDegrees_soEvenInvariantDegrees {n : ℕ} (hn : 2 ≤ n) :
    reductiveDimFromDegrees (soEvenInvariantDegrees n) = n * (2 * n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : m + 2 - 1 = m + 1 := by omega
  have h1 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  rw [soEvenInvariantDegrees_eq_sp_append (by omega), hm]
  simp only [reductiveDimFromDegrees_append, reductiveDimFromDegrees_spInvariantDegrees,
    reductiveDimFromDegrees_cons, reductiveDimFromDegrees_nil, Nat.add_zero, h1]
  ring

/-- Closed-form root count $|\Phi(D_n)| = 2n(n - 1)$ for $\mathrm{SO}_{2n}$ ($n \ge 2$)
(`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem rootCountFromDegrees_soEvenInvariantDegrees {n : ℕ} (hn : 2 ≤ n) :
    rootCountFromDegrees (soEvenInvariantDegrees n) = 2 * n * (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [soEvenInvariantDegrees_eq_sp_append (by omega)]
  simp only [hm, rootCountFromDegrees_append, rootCountFromDegrees_spInvariantDegrees,
    rootCountFromDegrees_cons, rootCountFromDegrees_nil, Nat.add_zero]
  ring

/-- Closed-form even hyperoctahedral Weyl group order $|W(D_n)| = 2^{n - 1} n!$ for
$\mathrm{SO}_{2n}$ ($n \ge 2$) (`\label{thm:hl-chevalley-classical-closed-forms}`). -/
theorem weylOrderFromDegrees_soEvenInvariantDegrees {n : ℕ} (hn : 2 ≤ n) :
    weylOrderFromDegrees (soEvenInvariantDegrees n) = 2 ^ (n - 1) * n.factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : m + 2 - 1 = m + 1 := by omega
  rw [soEvenInvariantDegrees_eq_sp_append (by omega), hm, Nat.factorial_succ (m + 1)]
  simp only [weylOrderFromDegrees_append, weylOrderFromDegrees_spInvariantDegrees,
    weylOrderFromDegrees_cons, weylOrderFromDegrees_nil, Nat.mul_one]
  ring

/-- Exact dimension ($14$), root count ($12$), Weyl group order ($12$), and $\pi$-exponent ($8$)
for the exceptional group $G_2$ (`\label{prop:hl-chevalley-exceptional-tables}`). -/
theorem chevalleyInvariants_g2 :
    reductiveDimFromDegrees g2InvariantDegrees = 14 ∧
      rootCountFromDegrees g2InvariantDegrees = 12 ∧
      weylOrderFromDegrees g2InvariantDegrees = 12 ∧
      archimedeanPiExponent g2InvariantDegrees = 8 := by decide

/-- Exact dimension ($52$), root count ($48$), Weyl group order ($1152$), and $\pi$-exponent ($28$)
for the exceptional group $F_4$ (`\label{prop:hl-chevalley-exceptional-tables}`). -/
theorem chevalleyInvariants_f4 :
    reductiveDimFromDegrees f4InvariantDegrees = 52 ∧
      rootCountFromDegrees f4InvariantDegrees = 48 ∧
      weylOrderFromDegrees f4InvariantDegrees = 1152 ∧
      archimedeanPiExponent f4InvariantDegrees = 28 := by decide

/-- Exact dimension ($78$), root count ($72$), Weyl group order ($51840$), and $\pi$-exponent ($42$)
for the exceptional group $E_6$ (`\label{prop:hl-chevalley-exceptional-tables}`). -/
theorem chevalleyInvariants_e6 :
    reductiveDimFromDegrees e6InvariantDegrees = 78 ∧
      rootCountFromDegrees e6InvariantDegrees = 72 ∧
      weylOrderFromDegrees e6InvariantDegrees = 51840 ∧
      archimedeanPiExponent e6InvariantDegrees = 42 := by decide

/-- Exact dimension ($133$), root count ($126$), Weyl group order ($2903040$), and $\pi$-exponent
($70$) for the exceptional group $E_7$ (`\label{prop:hl-chevalley-exceptional-tables}`). -/
theorem chevalleyInvariants_e7 :
    reductiveDimFromDegrees e7InvariantDegrees = 133 ∧
      rootCountFromDegrees e7InvariantDegrees = 126 ∧
      weylOrderFromDegrees e7InvariantDegrees = 2903040 ∧
      archimedeanPiExponent e7InvariantDegrees = 70 := by decide

/-- Exact dimension ($248$), root count ($240$), Weyl group order ($696729600$), and $\pi$-exponent
($128$) for the exceptional group $E_8$ (`\label{prop:hl-chevalley-exceptional-tables}`). -/
theorem chevalleyInvariants_e8 :
    reductiveDimFromDegrees e8InvariantDegrees = 248 ∧
      rootCountFromDegrees e8InvariantDegrees = 240 ∧
      weylOrderFromDegrees e8InvariantDegrees = 696729600 ∧
      archimedeanPiExponent e8InvariantDegrees = 128 := by decide

/-! ### 3. Solomon--Poincaré Polynomial Factorization over $\mathbb{Q}[X]$ -/

/-- Solomon's Poincaré polynomial $P_D(X) = \prod_{d \in D} \sum_{k=0}^{d-1} X^{2k} \in
\mathbb{Q}[X]$ (`\label{def:hl-solomon-poincare-poly}`). -/
noncomputable def poincarePoly (ds : List ℕ) : Polynomial ℚ :=
  (ds.map fun d ↦ ∑ k ∈ Finset.range d, (Polynomial.X : Polynomial ℚ) ^ (2 * k)).prod

/-- The Chevalley cyclotomic-torus polynomial $\prod_{d \in D} (X^{2d} - 1) \in \mathbb{Q}[X]$
attached to a degree list $D$ (`\label{def:hl-solomon-poincare-poly}`). -/
noncomputable def chevalleyTorusFactorPoly (ds : List ℕ) : Polynomial ℚ :=
  (ds.map fun d ↦ (Polynomial.X : Polynomial ℚ) ^ (2 * d) - 1).prod

@[simp]
theorem poincarePoly_nil : poincarePoly [] = 1 := rfl

@[simp]
theorem poincarePoly_cons (d : ℕ) (ds : List ℕ) :
    poincarePoly (d :: ds) =
      (∑ k ∈ Finset.range d, (Polynomial.X : Polynomial ℚ) ^ (2 * k)) * poincarePoly ds := rfl

@[simp]
theorem chevalleyTorusFactorPoly_nil : chevalleyTorusFactorPoly [] = 1 := rfl

@[simp]
theorem chevalleyTorusFactorPoly_cons (d : ℕ) (ds : List ℕ) :
    chevalleyTorusFactorPoly (d :: ds) =
      ((Polynomial.X : Polynomial ℚ) ^ (2 * d) - 1) * chevalleyTorusFactorPoly ds := rfl

private lemma X_sq_sub_one_mul_geom_even (d : ℕ) :
    ((Polynomial.X : Polynomial ℚ) ^ 2 - 1) *
        (∑ k ∈ Finset.range d, (Polynomial.X : Polynomial ℚ) ^ (2 * k)) =
      (Polynomial.X : Polynomial ℚ) ^ (2 * d) - 1 := by
  have hsum :
      (∑ k ∈ Finset.range d, (Polynomial.X : Polynomial ℚ) ^ (2 * k)) =
        ∑ k ∈ Finset.range d, ((Polynomial.X : Polynomial ℚ) ^ 2) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul]
  rw [hsum, mul_comm, geom_sum_mul, ← pow_mul]

private lemma eval_one_geom_even (d : ℕ) :
    Polynomial.eval 1 (∑ k ∈ Finset.range d, (Polynomial.X : Polynomial ℚ) ^ (2 * k)) =
      (d : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Polynomial.eval_add, ih, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, Nat.cast_succ]

/-- Evaluating Solomon's Poincaré polynomial `poincarePoly ds` at $X = 1$ recovers the Weyl group
order `weylOrderFromDegrees ds` in $\mathbb{Q}$
(`\label{thm:hl-solomon-poincare-factorization}`). -/
@[scoped simp]
theorem eval_one_poincarePoly (ds : List ℕ) :
    Polynomial.eval 1 (poincarePoly ds) = (weylOrderFromDegrees ds : ℚ) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [poincarePoly_cons, Polynomial.eval_mul, eval_one_geom_even, ih,
      weylOrderFromDegrees_cons, Nat.cast_mul]

/-- Solomon--Chevalley cyclotomic factorization over $\mathbb{Q}[X]$:
$\prod_{d \in D} (X^{2d} - 1) = (X^2 - 1)^{|D|} P_D(X)$
(`\label{thm:hl-solomon-poincare-factorization}`). -/
theorem chevalleyTorusFactorPoly_eq_mul_poincarePoly (ds : List ℕ) :
    chevalleyTorusFactorPoly ds =
      ((Polynomial.X : Polynomial ℚ) ^ 2 - 1) ^ ds.length * poincarePoly ds := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [chevalleyTorusFactorPoly_cons, poincarePoly_cons, List.length_cons, pow_succ, ih,
      ← X_sq_sub_one_mul_geom_even d]
    ring

/-- Explicit list-product form of the Solomon--Poincaré polynomial factorization over
`Polynomial ℚ` (`\label{thm:hl-solomon-poincare-factorization}`). -/
theorem prod_X_pow_two_mul_sub_one_eq_poincarePoly (ds : List ℕ) :
    (ds.map fun d ↦ (Polynomial.X : Polynomial ℚ) ^ (2 * d) - 1).prod =
      ((Polynomial.X : Polynomial ℚ) ^ 2 - 1) ^ ds.length * poincarePoly ds :=
  chevalleyTorusFactorPoly_eq_mul_poincarePoly ds

/-! ### 4. Concrete Dirichlet-Character Artin--Tate Motives and Unramified Local Densities -/

/-- Concrete representation of an abelian/quadratic Artin--Tate reductive motive
$M_G = \bigoplus_{i=1}^r \chi_i(1 - d_i)$ of uniform Dirichlet modulus `N` with coefficients in `R`
(`\label{def:hl-gross-character-motive}`). -/
structure GrossCharacterMotive (R : Type*) [CommMonoidWithZero R] (N : ℕ) where
  /-- List of pairs `(d_i, χ_i)` representing the Tate-twisted Artin summands $\chi_i(1 - d_i)$. -/
  summands : List (ℕ × DirichletCharacter R N)

/-- Rational-valued Dirichlet-character Artin--Tate motive of modulus `N`
(`\label{def:hl-gross-character-motive}`). -/
abbrev GrossRatMotive (N : ℕ) := GrossCharacterMotive ℚ N

/-- Complex-valued Dirichlet-character Artin--Tate motive of modulus `N`
(`\label{def:hl-gross-character-motive}`). -/
abbrev GrossComplexMotive (N : ℕ) := GrossCharacterMotive ℂ N

/-- Extension of scalars on `GrossCharacterMotive` along a ring homomorphism `f : R →+* S`
(`\label{def:hl-gross-character-motive}`). -/
def GrossCharacterMotive.mapRingHom {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (M : GrossCharacterMotive R N) : GrossCharacterMotive S N where
  summands := M.summands.map fun s ↦ (s.1, (s.2.ringHomComp f : DirichletCharacter S N))

/-- Canonical scalar extension of `GrossRatMotive N` to `GrossComplexMotive N`
(`\label{def:hl-gross-character-motive}`). -/
noncomputable def GrossCharacterMotive.toComplex {N : ℕ} (M : GrossRatMotive N) :
    GrossComplexMotive N :=
  M.mapRingHom (algebraMap ℚ ℂ)

@[scoped simp]
theorem GrossCharacterMotive.length_summands_toComplex {N : ℕ} (M : GrossRatMotive N) :
    M.toComplex.summands.length = M.summands.length := by
  simp [GrossCharacterMotive.toComplex, GrossCharacterMotive.mapRingHom]

/-- Gross motive $\bigoplus_{d \in D} \mathbb{Q}(1 - d)$ of a split connected reductive group over
$\mathbb{Q}$ with fundamental invariant degrees `ds` (`\label{def:hl-gross-character-motive}`). -/
noncomputable def splitReductiveMotive (ds : List ℕ) : GrossRatMotive 1 where
  summands := ds.map fun d ↦ (d, (1 : DirichletCharacter ℚ 1))

/-- Gross motive $\bigoplus_{j=1}^n \chi_E^j(1 - j)$ of a quasi-split rank-$n$ unitary group
$\mathrm{U}(n)$ over $\mathbb{Q}$ attached to `χE : DirichletCharacter ℚ D`
(`\label{def:hl-gross-character-motive}`). -/
noncomputable def unitaryGrossMotive {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ) :
    GrossRatMotive D where
  summands := (List.range' 1 n).map fun j ↦ (j, χE ^ j)

@[simp]
theorem summands_splitReductiveMotive (ds : List ℕ) :
    (splitReductiveMotive ds).summands = ds.map fun d ↦ (d, (1 : DirichletCharacter ℚ 1)) := rfl

@[simp]
theorem summands_unitaryGrossMotive {D : ℕ} (χE : DirichletCharacter ℚ D) (n : ℕ) :
    (unitaryGrossMotive χE n).summands = (List.range' 1 n).map fun j ↦ (j, χE ^ j) := rfl

/-- Every summand of `unitaryGrossMotive χE n` has degree $d \ge 1$
(`\label{def:hl-gross-character-motive}`). -/
theorem one_le_deg_of_mem_unitaryGrossMotive {D : ℕ} {χE : DirichletCharacter ℚ D} {n : ℕ}
    {s : ℕ × DirichletCharacter ℚ D} (hs : s ∈ (unitaryGrossMotive χE n).summands) :
    1 ≤ s.1 := by
  rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
  exact List.left_le_of_mem_range' hj

/-- Unramified local Frobenius point-count density
$\prod_{(d, \chi) \in M} (1 - \chi(q) q^{-d}) \in \mathbb{Q}$ of a rational Gross motive $M$ at $q$
(`\label{def:hl-gross-character-motive}`). -/
def GrossCharacterMotive.localDensity {D : ℕ} (M : GrossRatMotive D) (q : ℕ) : ℚ :=
  (M.summands.map fun s ↦ 1 - s.2 (q : ZMod D) * (q : ℚ) ^ (-(s.1 : ℤ))).prod

/-- Top-level alias for the unramified local Frobenius point-count density of $M$ at $q$
(`\label{def:hl-gross-character-motive}`). -/
abbrev localMotiveDensity {D : ℕ} (M : GrossRatMotive D) (q : ℕ) : ℚ :=
  M.localDensity q

/-- Unramified local Artin--Tate Euler factor $(\mathrm{localMotiveDensity}\ M\ q)^{-1} \in
\mathbb{Q}$ (`\label{def:hl-gross-character-motive}`). -/
def localMotiveEulerFactor {D : ℕ} (M : GrossRatMotive D) (q : ℕ) : ℚ :=
  (localMotiveDensity M q)⁻¹

@[simp]
theorem localMotiveEulerFactor_def {D : ℕ} (M : GrossRatMotive D) (q : ℕ) :
    localMotiveEulerFactor M q = (localMotiveDensity M q)⁻¹ := rfl

private lemma prod_map_range'_one_eq_prod_Icc {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range' 1 n).map f).prod = ∏ j ∈ Finset.Icc 1 n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [range'_one_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, hIcc, Finset.prod_insert hmem, mul_comm]

private lemma one_dirichlet_modOne_apply (x : ZMod 1) :
    (1 : DirichletCharacter ℚ 1) x = 1 := by
  have hx : x = 1 := Subsingleton.elim x 1
  rw [hx, map_one]

/-- The unramified local Frobenius density of the split $\mathrm{GL}_n$ motive equals
$\prod_{j=1}^n (1 - q^{-j})$ (`\label{thm:hl-local-density-split-inert-positivity}`). -/
theorem localMotiveDensity_splitReductiveMotive_gl (n q : ℕ) :
    (splitReductiveMotive (glInvariantDegrees n)).localDensity q =
      ∏ j ∈ Finset.Icc 1 n, (1 - (q : ℚ) ^ (-(j : ℤ))) := by
  unfold GrossCharacterMotive.localDensity splitReductiveMotive glInvariantDegrees
  rw [List.map_map, ← prod_map_range'_one_eq_prod_Icc]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [one_dirichlet_modOne_apply, one_mul]

/-- At a split prime or prime power (`χE q = 1`), the local Frobenius density of
`unitaryGrossMotive χE n` coincides with that of `splitReductiveMotive (glInvariantDegrees n)`
(`\label{thm:hl-local-density-split-inert-positivity}`). -/
theorem localMotiveDensity_unitaryGrossMotive_eq_split_of_split {D : ℕ}
    (χE : DirichletCharacter ℚ D) (n q : ℕ) (hsplit : χE (q : ZMod D) = 1) :
    (unitaryGrossMotive χE n).localDensity q =
      (splitReductiveMotive (glInvariantDegrees n)).localDensity q := by
  rw [localMotiveDensity_splitReductiveMotive_gl]
  unfold GrossCharacterMotive.localDensity unitaryGrossMotive
  rw [List.map_map, ← prod_map_range'_one_eq_prod_Icc]
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hj0 : j ≠ 0 := Nat.ne_of_gt (List.left_le_of_mem_range' hj)
  dsimp only [Function.comp_def]
  rw [MulChar.pow_apply' χE hj0, hsplit, one_pow, one_mul]

/-- Explicit Euler-factor product $\prod_{j=1}^n (1 - q^{-j})$ for `unitaryGrossMotive χE n` at a
split prime (`χE q = 1`) (`\label{thm:hl-local-density-split-inert-positivity}`). -/
theorem localMotiveDensity_unitaryGrossMotive_of_split {D : ℕ}
    (χE : DirichletCharacter ℚ D) (n q : ℕ) (hsplit : χE (q : ZMod D) = 1) :
    (unitaryGrossMotive χE n).localDensity q =
      ∏ j ∈ Finset.Icc 1 n, (1 - (q : ℚ) ^ (-(j : ℤ))) := by
  rw [localMotiveDensity_unitaryGrossMotive_eq_split_of_split χE n q hsplit,
    localMotiveDensity_splitReductiveMotive_gl]

/-- At an inert prime (`χE q = -1`), the local Frobenius density of `unitaryGrossMotive χE n`
equals the alternating Ennola product $\prod_{j=1}^n (1 - (-1)^j q^{-j})$
(`\label{thm:hl-local-density-split-inert-positivity}`). -/
theorem localMotiveDensity_unitaryGrossMotive_of_inert {D : ℕ}
    (χE : DirichletCharacter ℚ D) (n q : ℕ) (hinert : χE (q : ZMod D) = -1) :
    (unitaryGrossMotive χE n).localDensity q =
      ∏ j ∈ Finset.Icc 1 n, (1 - (-1 : ℚ) ^ j * (q : ℚ) ^ (-(j : ℤ))) := by
  unfold GrossCharacterMotive.localDensity unitaryGrossMotive
  rw [List.map_map, ← prod_map_range'_one_eq_prod_Icc]
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hj0 : j ≠ 0 := Nat.ne_of_gt (List.left_le_of_mem_range' hj)
  dsimp only [Function.comp_def]
  rw [MulChar.pow_apply' χE hj0, hinert]

private lemma half_le_one_sub_char_zpow {q d : ℕ} {c : ℚ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hc : c ∈ ({-1, 0, 1} : Set ℚ)) :
    (1 / 2 : ℚ) ≤ 1 - c * (q : ℚ) ^ (-(d : ℤ)) := by
  have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hq1 : (1 : ℚ) ≤ (q : ℚ) := by linarith
  have hpow_ge : (2 : ℚ) ≤ (q : ℚ) ^ d := by
    calc
      (2 : ℚ) ≤ (q : ℚ) ^ 1 := by simpa using hq2
      _ ≤ (q : ℚ) ^ d := pow_le_pow_right₀ hq1 hd
  have hpow_pos : (0 : ℚ) < (q : ℚ) ^ d := by linarith
  have hzpow : (q : ℚ) ^ (-(d : ℤ)) = ((q : ℚ) ^ d)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hinv_nonneg : (0 : ℚ) ≤ ((q : ℚ) ^ d)⁻¹ := inv_nonneg.mpr (le_of_lt hpow_pos)
  have hinv_le : ((q : ℚ) ^ d)⁻¹ ≤ (1 / 2 : ℚ) := by
    have htwo : (0 : ℚ) < 2 := by norm_num
    have h : ((q : ℚ) ^ d)⁻¹ ≤ (2 : ℚ)⁻¹ := (inv_le_inv₀ hpow_pos htwo).mpr hpow_ge
    linarith
  rw [hzpow]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl
  · linarith
  · linarith
  · linarith

private lemma list_prod_pos_of_forall_pos :
    ∀ {l : List ℚ}, (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.prod_cons]
    exact mul_pos (h x List.mem_cons_self)
      (list_prod_pos_of_forall_pos fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- Strict positivity of `localMotiveDensity M q` for every $q \ge 2$ whenever every summand has
degree $d \ge 1$ and character values in $\{-1, 0, 1\}$
(`\label{thm:hl-local-density-split-inert-positivity}`). -/
theorem localMotiveDensity_pos {D : ℕ} (M : GrossRatMotive D) {q : ℕ} (hq : 2 ≤ q)
    (hdeg : ∀ s ∈ M.summands, 1 ≤ s.1)
    (hval : ∀ s ∈ M.summands, ∀ a : ZMod D, s.2 a ∈ ({-1, 0, 1} : Set ℚ)) :
    0 < localMotiveDensity M q := by
  apply list_prod_pos_of_forall_pos
  intro x hx
  rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
  have hle := half_le_one_sub_char_zpow hq (hdeg s hs) (hval s hs (q : ZMod D))
  linarith

/-- Strict positivity and multiplicative-inverse identity for `localMotiveEulerFactor M q` when
$q \ge 2$ (`\label{thm:hl-local-density-split-inert-positivity}`). -/
theorem localMotiveEulerFactor_pos {D : ℕ} (M : GrossRatMotive D) {q : ℕ} (hq : 2 ≤ q)
    (hdeg : ∀ s ∈ M.summands, 1 ≤ s.1)
    (hval : ∀ s ∈ M.summands, ∀ a : ZMod D, s.2 a ∈ ({-1, 0, 1} : Set ℚ)) :
    0 < localMotiveEulerFactor M q ∧
      localMotiveDensity M q * localMotiveEulerFactor M q = 1 := by
  have hpos := localMotiveDensity_pos M hq hdeg hval
  exact ⟨inv_pos.mpr hpos, mul_inv_cancel₀ (ne_of_gt hpos)⟩

private lemma pow_mem_neg_one_zero_one {c : ℚ} (hc : c ∈ ({-1, 0, 1} : Set ℚ)) (j : ℕ) :
    c ^ j ∈ ({-1, 0, 1} : Set ℚ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
  rcases hc with rfl | rfl | rfl
  · rcases neg_one_pow_eq_or ℚ j with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · cases j with
    | zero => exact Or.inr (Or.inr (by simp))
    | succ m => exact Or.inr (Or.inl (by simp))
  · exact Or.inr (Or.inr (by simp))

/-- Strict positivity of `localMotiveDensity (unitaryGrossMotive χE n) q` for every quadratic
Dirichlet character `χE` and every $q \ge 2$
(`\label{thm:hl-local-density-split-inert-positivity}`). -/
theorem localMotiveDensity_unitaryGrossMotive_pos {D : ℕ} (χE : DirichletCharacter ℚ D)
    (hχ : ∀ a : ZMod D, χE a ∈ ({-1, 0, 1} : Set ℚ)) (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    0 < localMotiveDensity (unitaryGrossMotive χE n) q := by
  refine localMotiveDensity_pos (unitaryGrossMotive χE n) hq
    (fun _ hs ↦ one_le_deg_of_mem_unitaryGrossMotive hs) fun s hs a ↦ ?_
  rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
  have hj0 : j ≠ 0 := Nat.ne_of_gt (List.left_le_of_mem_range' hj)
  dsimp only
  rw [MulChar.pow_apply' χE hj0]
  exact pow_mem_neg_one_zero_one (hχ a) j

/-! ### 5. Gross's Theorem 4.1 Archimedean Parity Criterion & Vanishing Sharpness -/

/-- Gross's Theorem 4.1 archimedean compact-modulo-center parity criterion on a rational Artin--Tate
motive $M = \bigoplus_i \chi_i(1 - d_i)$ of modulus `N`: every summand $(d_i, \chi_i)$ other than
the split multiplicative-group factor $(d_i, N) = (1, 1)$ satisfies $\chi_i(-1) = (-1)^{d_i}$
(`\label{def:hl-gross-compact-parity-bernoulli}`). -/
def SatisfiesGrossCompactParity {N : ℕ} (M : GrossRatMotive N) : Prop :=
  ∀ s ∈ M.summands, s.1 ≠ 1 ∨ N ≠ 1 → s.2 (-1) = (-1 : ℚ) ^ s.1

/-- Rational motivic generalized Bernoulli product
$\prod_{(d, \chi) \in M} (-B_{d, \chi} / d) \in \mathbb{Q}$ representing the algebraic special
value $L(M, 0)$ (`\label{def:hl-gross-compact-parity-bernoulli}`). -/
noncomputable def motiveBernoulliProduct {N : ℕ} [NeZero N] (M : GrossRatMotive N) : ℚ :=
  (M.summands.map fun s ↦ -s.2.generalizedBernoulli s.1 / (s.1 : ℚ)).prod

theorem motiveBernoulliProduct_def {N : ℕ} [NeZero N] (M : GrossRatMotive N) :
    motiveBernoulliProduct M =
      (M.summands.map fun s ↦ -s.2.generalizedBernoulli s.1 / (s.1 : ℚ)).prod := rfl

/-- For any imaginary quadratic Dirichlet character (`χE (-1) = -1`), `unitaryGrossMotive χE n`
satisfies `SatisfiesGrossCompactParity` for every rank $n \in \mathbb{N}$
(`\label{thm:hl-gross-parity-unitary-and-even-split}`). -/
theorem satisfiesGrossCompactParity_unitaryGrossMotive {D : ℕ}
    (χE : DirichletCharacter ℚ D) (hχ : χE (-1) = -1) (n : ℕ) :
    SatisfiesGrossCompactParity (unitaryGrossMotive χE n) := by
  intro s hs _
  rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
  have hj0 : j ≠ 0 := Nat.ne_of_gt (List.left_le_of_mem_range' hj)
  dsimp only
  rw [MulChar.pow_apply' χE hj0, hχ]

/-- Any split reductive motive whose invariant degrees satisfy $d = 1$ or `Even d` satisfies
`SatisfiesGrossCompactParity` (`\label{thm:hl-gross-parity-unitary-and-even-split}`). -/
theorem satisfiesGrossCompactParity_splitReductiveMotive_of_even {ds : List ℕ}
    (hds : ∀ d ∈ ds, d = 1 ∨ Even d) :
    SatisfiesGrossCompactParity (splitReductiveMotive ds) := by
  intro s hs hne
  rcases List.mem_map.mp hs with ⟨d, hd, rfl⟩
  rcases hds d hd with rfl | heven
  · simp at hne
  · dsimp only
    rw [one_dirichlet_modOne_apply, heven.neg_one_pow]

/-- Both $\mathrm{GL}_1/\mathbb{Q}$ and $\mathrm{GL}_2/\mathbb{Q}$ satisfy
`SatisfiesGrossCompactParity` (`\label{thm:hl-gross-parity-unitary-and-even-split}`). -/
theorem satisfiesGrossCompactParity_glInvariantDegrees_le_two {n : ℕ} (hn : n ≤ 2) :
    SatisfiesGrossCompactParity (splitReductiveMotive (glInvariantDegrees n)) := by
  refine satisfiesGrossCompactParity_splitReductiveMotive_of_even fun d hd ↦ ?_
  have hd1 : 1 ≤ d := one_le_of_mem_glInvariantDegrees hd
  have hdn : d < 1 + n := (List.mem_range'_1.mp hd).2
  have hd2 : d ≤ 2 := by omega
  interval_cases d
  · exact Or.inl rfl
  · exact Or.inr even_two

/-- Every symplectic group $\mathrm{Sp}_{2n}$ satisfies `SatisfiesGrossCompactParity`
(`\label{thm:hl-gross-parity-unitary-and-even-split}`). -/
theorem satisfiesGrossCompactParity_spInvariantDegrees (n : ℕ) :
    SatisfiesGrossCompactParity (splitReductiveMotive (spInvariantDegrees n)) := by
  refine satisfiesGrossCompactParity_splitReductiveMotive_of_even fun d hd ↦ ?_
  rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
  exact Or.inr (even_two_mul j)

/-- Every odd special orthogonal group $\mathrm{SO}_{2n+1}$ satisfies
`SatisfiesGrossCompactParity` (`\label{thm:hl-gross-parity-unitary-and-even-split}`). -/
theorem satisfiesGrossCompactParity_soOddInvariantDegrees (n : ℕ) :
    SatisfiesGrossCompactParity (splitReductiveMotive (soOddInvariantDegrees n)) :=
  satisfiesGrossCompactParity_spInvariantDegrees n

/-- Every split even orthogonal group $\mathrm{SO}_{4k}$ of doubly-even rank $2k$ ($D_{2k}$)
satisfies `SatisfiesGrossCompactParity` (`\label{thm:hl-gross-parity-unitary-and-even-split}`). -/
theorem satisfiesGrossCompactParity_soEvenInvariantDegrees_two_mul (k : ℕ) :
    SatisfiesGrossCompactParity (splitReductiveMotive (soEvenInvariantDegrees (2 * k))) := by
  refine satisfiesGrossCompactParity_splitReductiveMotive_of_even fun d hd ↦ ?_
  unfold soEvenInvariantDegrees at hd
  split_ifs at hd with hk0
  · simp at hd
  · rcases List.mem_append.mp hd with hleft | hright
    · rcases List.mem_map.mp hleft with ⟨j, _, rfl⟩
      exact Or.inr (even_two_mul j)
    · simp only [List.mem_singleton] at hright
      subst hright
      exact Or.inr (even_two_mul k)

private lemma satisfiesGrossCompactParity_of_forall_even {ds : List ℕ}
    (h : ∀ d ∈ ds, d % 2 = 0) :
    SatisfiesGrossCompactParity (splitReductiveMotive ds) := by
  refine satisfiesGrossCompactParity_splitReductiveMotive_of_even fun d hd ↦ ?_
  exact Or.inr (Nat.even_iff.mpr (h d hd))

/-- Split exceptional group $G_2$ satisfies `SatisfiesGrossCompactParity`
(`\label{thm:hl-gross-parity-unitary-and-even-split}`). -/
theorem satisfiesGrossCompactParity_g2InvariantDegrees :
    SatisfiesGrossCompactParity (splitReductiveMotive g2InvariantDegrees) :=
  satisfiesGrossCompactParity_of_forall_even (by decide)

/-- Split exceptional group $F_4$ satisfies `SatisfiesGrossCompactParity`
(`\label{thm:hl-gross-parity-unitary-and-even-split}`). -/
theorem satisfiesGrossCompactParity_f4InvariantDegrees :
    SatisfiesGrossCompactParity (splitReductiveMotive f4InvariantDegrees) :=
  satisfiesGrossCompactParity_of_forall_even (by decide)

/-- Split exceptional group $E_7$ satisfies `SatisfiesGrossCompactParity`
(`\label{thm:hl-gross-parity-unitary-and-even-split}`). -/
theorem satisfiesGrossCompactParity_e7InvariantDegrees :
    SatisfiesGrossCompactParity (splitReductiveMotive e7InvariantDegrees) :=
  satisfiesGrossCompactParity_of_forall_even (by decide)

/-- Split exceptional group $E_8$ satisfies `SatisfiesGrossCompactParity`
(`\label{thm:hl-gross-parity-unitary-and-even-split}`). -/
theorem satisfiesGrossCompactParity_e8InvariantDegrees :
    SatisfiesGrossCompactParity (splitReductiveMotive e8InvariantDegrees) :=
  satisfiesGrossCompactParity_of_forall_even (by decide)

private lemma dirichlet_rat_apply_neg_one_eq_or {N : ℕ}
    (χ : DirichletCharacter ℚ N) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq : (χ (-1)) ^ 2 = 1 := by
    rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]
  exact sq_eq_one_iff.mp hsq

/-- General parity-obstruction vanishing theorem: for any rational Artin--Tate motive `M` of
nonzero modulus `N`, failure of `SatisfiesGrossCompactParity M` forces at least one generalized
Bernoulli factor $B_{d_i, \chi_i}$ to vanish by functional-equation parity, hence
`motiveBernoulliProduct M = 0` (`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem motiveBernoulliProduct_eq_zero_of_not_satisfiesGrossCompactParity {N : ℕ} [NeZero N]
    {M : GrossRatMotive N} (hnot : ¬ SatisfiesGrossCompactParity M) :
    motiveBernoulliProduct M = 0 := by
  unfold SatisfiesGrossCompactParity at hnot
  push Not at hnot
  rcases hnot with ⟨s, hs, hcond, hne⟩
  have hanti : s.2 (-1) = -(-1 : ℚ) ^ s.1 := by
    rcases dirichlet_rat_apply_neg_one_eq_or s.2 with h1 | hm1
    · rcases neg_one_pow_eq_or ℚ s.1 with hp1 | hpm1
      · exact False.elim (hne (h1.trans hp1.symm))
      · rw [h1, hpm1]
        norm_num
    · rcases neg_one_pow_eq_or ℚ s.1 with hp1 | hpm1
      · rw [hm1, hp1]
      · exact False.elim (hne (hm1.trans hpm1.symm))
  have hzero_bernoulli : s.2.generalizedBernoulli s.1 = 0 :=
    DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg hcond hanti
  apply List.prod_eq_zero
  rw [List.mem_map]
  refine ⟨s, hs, ?_⟩
  rw [hzero_bernoulli, neg_zero, zero_div]

/-- Contrapositive necessity of Gross's parity criterion: if `motiveBernoulliProduct M ≠ 0`, then
`M` necessarily satisfies `SatisfiesGrossCompactParity`
(`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem satisfiesGrossCompactParity_of_motiveBernoulliProduct_ne_zero {N : ℕ} [NeZero N]
    {M : GrossRatMotive N} (hne : motiveBernoulliProduct M ≠ 0) :
    SatisfiesGrossCompactParity M := by
  by_contra hnot
  exact hne (motiveBernoulliProduct_eq_zero_of_not_satisfiesGrossCompactParity hnot)

/-- Sharpness obstruction 1 (real quadratic unitary groups): if $D > 1$, `χF (-1) = 1`, and
$n \ge 1$, then `unitaryGrossMotive χF n` fails `SatisfiesGrossCompactParity` at degree $j = 1$
and its motivic Bernoulli product vanishes (`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem real_quadratic_unitaryGrossMotive_parity_failure_and_zero {D : ℕ} [NeZero D]
    (hD : 1 < D) (χF : DirichletCharacter ℚ D) (hχ : χF (-1) = 1) {n : ℕ} (hn : 1 ≤ n) :
    ¬ SatisfiesGrossCompactParity (unitaryGrossMotive χF n) ∧
      motiveBernoulliProduct (unitaryGrossMotive χF n) = 0 := by
  have hnot : ¬ SatisfiesGrossCompactParity (unitaryGrossMotive χF n) := by
    intro hsat
    have hmem1 : 1 ∈ List.range' 1 n := by
      rw [List.mem_range'_1]
      omega
    have hs : (1, χF ^ 1) ∈ (unitaryGrossMotive χF n).summands :=
      List.mem_map.mpr ⟨1, hmem1, rfl⟩
    have hval := hsat (1, χF ^ 1) hs (Or.inr (by omega))
    dsimp only at hval
    rw [pow_one, pow_one, hχ] at hval
    norm_num at hval
  exact ⟨hnot, motiveBernoulliProduct_eq_zero_of_not_satisfiesGrossCompactParity hnot⟩

private lemma split_parity_failure_and_zero_of_odd_mem {ds : List ℕ} {d : ℕ}
    (hd : d ∈ ds) (hd1 : d ≠ 1) (hodd : Odd d) :
    ¬ SatisfiesGrossCompactParity (splitReductiveMotive ds) ∧
      motiveBernoulliProduct (splitReductiveMotive ds) = 0 := by
  have hnot : ¬ SatisfiesGrossCompactParity (splitReductiveMotive ds) := by
    intro hsat
    have hs : (d, (1 : DirichletCharacter ℚ 1)) ∈ (splitReductiveMotive ds).summands :=
      List.mem_map.mpr ⟨d, hd, rfl⟩
    have hval := hsat (d, (1 : DirichletCharacter ℚ 1)) hs (Or.inl hd1)
    dsimp only at hval
    rw [one_dirichlet_modOne_apply, hodd.neg_one_pow] at hval
    norm_num at hval
  exact ⟨hnot, motiveBernoulliProduct_eq_zero_of_not_satisfiesGrossCompactParity hnot⟩

/-- Sharpness obstruction 2a ($\mathrm{GL}_n/\mathbb{Q}$ for $n \ge 3$): `glInvariantDegrees n`
contains the odd degree $3$, breaking `SatisfiesGrossCompactParity` and forcing
`motiveBernoulliProduct = 0` (`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem glInvariantDegrees_parity_failure_and_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ SatisfiesGrossCompactParity (splitReductiveMotive (glInvariantDegrees n)) ∧
      motiveBernoulliProduct (splitReductiveMotive (glInvariantDegrees n)) = 0 := by
  refine split_parity_failure_and_zero_of_odd_mem ?_ (by decide) ⟨1, rfl⟩
  simp only [glInvariantDegrees, List.mem_range'_1]
  omega

/-- Sharpness obstruction 2b ($\mathrm{SL}_n/\mathbb{Q}$ for $n \ge 3$): `slInvariantDegrees n`
contains the odd degree $3$, breaking `SatisfiesGrossCompactParity` and forcing
`motiveBernoulliProduct = 0` (`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem slInvariantDegrees_parity_failure_and_zero_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ SatisfiesGrossCompactParity (splitReductiveMotive (slInvariantDegrees n)) ∧
      motiveBernoulliProduct (splitReductiveMotive (slInvariantDegrees n)) = 0 := by
  refine split_parity_failure_and_zero_of_odd_mem ?_ (by decide) ⟨1, rfl⟩
  simp only [slInvariantDegrees, List.mem_range'_1]
  omega

/-- Sharpness obstruction 2c ($\mathrm{SO}_{4k+2}/\mathbb{Q}$ of type $D_{2k+1}$ for $k \ge 1$):
the odd Pfaffian degree $2k + 1 \ge 3$ breaks `SatisfiesGrossCompactParity` and forces
`motiveBernoulliProduct = 0` (`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem soEvenInvariantDegrees_odd_parity_failure_and_zero {k : ℕ} (hk : 1 ≤ k) :
    ¬ SatisfiesGrossCompactParity
        (splitReductiveMotive (soEvenInvariantDegrees (2 * k + 1))) ∧
      motiveBernoulliProduct
        (splitReductiveMotive (soEvenInvariantDegrees (2 * k + 1))) = 0 := by
  refine split_parity_failure_and_zero_of_odd_mem ?_ (by omega) ⟨k, rfl⟩
  rw [soEvenInvariantDegrees_eq_sp_append (by omega)]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- Sharpness obstruction 2d (split exceptional group $E_6$): the odd invariant degree
$5 \in [2, 5, 6, 8, 9, 12]$ breaks `SatisfiesGrossCompactParity` and forces
`motiveBernoulliProduct = 0` (`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem e6InvariantDegrees_parity_failure_and_zero :
    ¬ SatisfiesGrossCompactParity (splitReductiveMotive e6InvariantDegrees) ∧
      motiveBernoulliProduct (splitReductiveMotive e6InvariantDegrees) = 0 :=
  split_parity_failure_and_zero_of_odd_mem (by decide) (by decide) ⟨2, rfl⟩

/-- Exact nonvanishing boundary evaluation for $\mathrm{GL}_1/\mathbb{Q}$:
`motiveBernoulliProduct (splitReductiveMotive (glInvariantDegrees 1)) = -1 / 2`
(`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem motiveBernoulliProduct_glInvariantDegrees_one :
    motiveBernoulliProduct (splitReductiveMotive (glInvariantDegrees 1)) = -1 / 2 := by
  have h1 : glInvariantDegrees 1 = [1] := rfl
  rw [h1]
  simp only [motiveBernoulliProduct, splitReductiveMotive, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, DirichletCharacter.generalizedBernoulli_modOne,
    Algebra.algebraMap_self, RingHom.id_apply, bernoulli'_one]
  norm_num

/-- Exact nonvanishing boundary evaluation for $\mathrm{GL}_2/\mathbb{Q}$:
$\zeta(0)\zeta(-1) = (-1/2)(-1/12) = 1/24 \neq 0$
(`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem motiveBernoulliProduct_glInvariantDegrees_two :
    motiveBernoulliProduct (splitReductiveMotive (glInvariantDegrees 2)) = 1 / 24 := by
  have h2 : glInvariantDegrees 2 = [1, 2] := rfl
  rw [h2]
  simp only [motiveBernoulliProduct, splitReductiveMotive, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, DirichletCharacter.generalizedBernoulli_modOne,
    Algebra.algebraMap_self, RingHom.id_apply, bernoulli'_one, bernoulli'_two]
  norm_num

/-- Exact nonvanishing evaluation for $\mathrm{SL}_2/\mathbb{Q}$ and $\mathrm{Sp}_2/\mathbb{Q}$:
$\zeta(-1) = -1/12$ (`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem motiveBernoulliProduct_slInvariantDegrees_two :
    motiveBernoulliProduct (splitReductiveMotive (slInvariantDegrees 2)) = -1 / 12 := by
  have h2 : slInvariantDegrees 2 = [2] := rfl
  rw [h2]
  simp only [motiveBernoulliProduct, splitReductiveMotive, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, DirichletCharacter.generalizedBernoulli_modOne,
    Algebra.algebraMap_self, RingHom.id_apply, bernoulli'_two]
  norm_num

/-- Exact nonvanishing Siegel--Hardin--Sloane mass factor for $\mathrm{Sp}_4/\mathbb{Q}$:
$\zeta(-1)\zeta(-3) = (-1/12)(1/120) = -1/1440$
(`\label{thm:hl-gross-parity-obstruction-vanishing}`). -/
theorem motiveBernoulliProduct_spInvariantDegrees_two :
    motiveBernoulliProduct (splitReductiveMotive (spInvariantDegrees 2)) = -1 / 1440 := by
  have h2 : spInvariantDegrees 2 = [2, 4] := rfl
  rw [h2]
  simp only [motiveBernoulliProduct, splitReductiveMotive, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, DirichletCharacter.generalizedBernoulli_modOne,
    Algebra.algebraMap_self, RingHom.id_apply, bernoulli'_two, bernoulli'_four]
  norm_num

/-! ### 6. Concrete Quadratic Dirichlet-Character Unitary Witnesses Modulo $3$, $4$, and $8$ -/

/-- Integer-valued primitive quadratic character modulo $3$
(`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
def weylChiNegThreeInt : MulChar (ZMod 3) ℤ where
  toFun | 0 => 0 | 1 => 1 | 2 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

/-- Primitive imaginary quadratic character $\chi_{-3}$ of $\mathbb{Q}(\sqrt{-3})/\mathbb{Q}$
(`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
def weylChiNegThree : DirichletCharacter ℚ 3 := weylChiNegThreeInt.ringHomComp (Int.castRingHom ℚ)

/-- Primitive imaginary quadratic Dirichlet character $\chi_{-4}$ of $\mathbb{Q}(i)/\mathbb{Q}$
(`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
def weylChiNegFour : DirichletCharacter ℚ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℚ)

/-- Primitive real quadratic Dirichlet character $\chi_8$ of $\mathbb{Q}(\sqrt{2})/\mathbb{Q}$
(`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
def weylChiPosEight : DirichletCharacter ℚ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℚ)

/-- Odd parity $\chi_{-3}(-1) = -1$ (`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
@[scoped simp]
theorem chiNegThree_apply_neg_one : weylChiNegThree (-1) = -1 := by
  rw [show (-1 : ZMod 3) = 2 by decide]
  norm_num [weylChiNegThree, weylChiNegThreeInt]

/-- Odd parity $\chi_{-4}(-1) = -1$ (`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
@[scoped simp]
theorem chiNegFour_apply_neg_one : weylChiNegFour (-1) = -1 := by
  rw [show (-1 : ZMod 4) = 3 by decide]
  norm_num [weylChiNegFour, ZMod.χ₄]

/-- Even parity $\chi_8(-1) = 1$ (`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
@[scoped simp]
theorem chiPosEight_apply_neg_one : weylChiPosEight (-1) = 1 := by
  rw [show (-1 : ZMod 8) = 7 by decide]
  norm_num [weylChiPosEight, ZMod.χ₈]

private lemma chiNegThree_vals :
    weylChiNegThree 0 = 0 ∧ weylChiNegThree 1 = 1 ∧ weylChiNegThree 2 = -1 :=
  ⟨by norm_num [weylChiNegThree, weylChiNegThreeInt],
    by norm_num [weylChiNegThree, weylChiNegThreeInt],
    by norm_num [weylChiNegThree, weylChiNegThreeInt]⟩

private lemma chiNegFour_vals :
    weylChiNegFour 0 = 0 ∧ weylChiNegFour 1 = 1 ∧ weylChiNegFour 2 = 0 ∧ weylChiNegFour 3 = -1 :=
  ⟨by norm_num [weylChiNegFour, ZMod.χ₄],
    by norm_num [weylChiNegFour, ZMod.χ₄],
    by norm_num [weylChiNegFour, ZMod.χ₄],
    by norm_num [weylChiNegFour, ZMod.χ₄]⟩

/-- Every value of `weylChiNegThree` lies in $\{-1, 0, 1\} \subset \mathbb{Q}$
(`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
theorem chiNegThree_mem_values (a : ZMod 3) :
    weylChiNegThree a ∈ ({-1, 0, 1} : Set ℚ) := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have ha : a ∈ ({0, 1, 2} : Finset (ZMod 3)) := huniv ▸ Finset.mem_univ a
  obtain ⟨h0, h1, h2⟩ := chiNegThree_vals
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h1)
  · exact Or.inl h2

/-- Every value of `weylChiNegFour` lies in $\{-1, 0, 1\} \subset \mathbb{Q}$
(`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
theorem chiNegFour_mem_values (a : ZMod 4) :
    weylChiNegFour a ∈ ({-1, 0, 1} : Set ℚ) := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have ha : a ∈ ({0, 1, 2, 3} : Finset (ZMod 4)) := huniv ▸ Finset.mem_univ a
  obtain ⟨h0, h1, h2, h3⟩ := chiNegFour_vals
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)
  · exact Or.inl h3

/-- Unconditional producer 1: `unitaryGrossMotive weylChiNegThree n` satisfies
`SatisfiesGrossCompactParity` and has strictly positive local density for all $q \ge 2$
(`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
theorem satisfiesGrossCompactParity_unitaryModThree (n : ℕ) :
    SatisfiesGrossCompactParity (unitaryGrossMotive weylChiNegThree n) ∧
      ∀ q : ℕ, 2 ≤ q → 0 < localMotiveDensity (unitaryGrossMotive weylChiNegThree n) q :=
  ⟨satisfiesGrossCompactParity_unitaryGrossMotive weylChiNegThree chiNegThree_apply_neg_one n,
    fun _ hq ↦ localMotiveDensity_unitaryGrossMotive_pos weylChiNegThree chiNegThree_mem_values
      n hq⟩

/-- Unconditional producer 2: `unitaryGrossMotive weylChiNegFour n` satisfies
`SatisfiesGrossCompactParity` and has strictly positive local density for all $q \ge 2$
(`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
theorem satisfiesGrossCompactParity_unitaryModFour (n : ℕ) :
    SatisfiesGrossCompactParity (unitaryGrossMotive weylChiNegFour n) ∧
      ∀ q : ℕ, 2 ≤ q → 0 < localMotiveDensity (unitaryGrossMotive weylChiNegFour n) q :=
  ⟨satisfiesGrossCompactParity_unitaryGrossMotive weylChiNegFour chiNegFour_apply_neg_one n,
    fun _ hq ↦ localMotiveDensity_unitaryGrossMotive_pos weylChiNegFour chiNegFour_mem_values n hq⟩

/-- Unconditional real-quadratic witness modulo $8$: for every $n \ge 1$,
`unitaryGrossMotive weylChiPosEight n` fails `SatisfiesGrossCompactParity` and has vanishing motivic
Bernoulli product (`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
theorem unitaryModEight_parity_failure_and_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ SatisfiesGrossCompactParity (unitaryGrossMotive weylChiPosEight n) ∧
      motiveBernoulliProduct (unitaryGrossMotive weylChiPosEight n) = 0 :=
  real_quadratic_unitaryGrossMotive_parity_failure_and_zero (by decide) weylChiPosEight
    chiPosEight_apply_neg_one hn

private lemma eval_bernoulli_two (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  rw [Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Polynomial.eval_add, Polynomial.eval_monomial]
  rw [bernoulli_zero, bernoulli_one, bernoulli_two]
  norm_num
  ring

private lemma odd_dirichlet_ne_one {N : ℕ} {χ : DirichletCharacter ℚ N}
    (hχ : χ (-1) = -1) : χ ≠ 1 := by
  intro h
  have hval := congrArg (fun ψ : DirichletCharacter ℚ N ↦ ψ (-1)) h
  have hone : (1 : DirichletCharacter ℚ N) (-1) = 1 := MulChar.one_apply isUnit_one.neg
  rw [hχ, hone] at hval
  norm_num at hval

private lemma sum_zmod_three (f : ZMod 3 → ℚ) :
    ∑ a : ZMod 3, f a = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sum_zmod_four (f : ZMod 4 → ℚ) :
    ∑ a : ZMod 4, f a = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma generalizedBernoulli_one_chiNegThree :
    weylChiNegThree.generalizedBernoulli 1 = -1 / 3 := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one
    (odd_dirichlet_ne_one chiNegThree_apply_neg_one), sum_zmod_three]
  obtain ⟨h0, h1, h2⟩ := chiNegThree_vals
  rw [h0, h1, h2, show (0 : ZMod 3).val = 0 from rfl, show (1 : ZMod 3).val = 1 from rfl,
    show (2 : ZMod 3).val = 2 from rfl, Algebra.algebraMap_self]
  norm_num

private lemma generalizedBernoulli_two_chiNegThree_sq :
    (weylChiNegThree ^ 2).generalizedBernoulli 2 = -1 / 3 := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide),
    sum_zmod_three]
  simp only [MulChar.pow_apply' weylChiNegThree two_ne_zero, Algebra.algebraMap_self,
    RingHom.id_apply, eval_bernoulli_two]
  obtain ⟨h0, h1, h2⟩ := chiNegThree_vals
  rw [h0, h1, h2, show (0 : ZMod 3).val = 0 from rfl, show (1 : ZMod 3).val = 1 from rfl,
    show (2 : ZMod 3).val = 2 from rfl]
  norm_num

private lemma generalizedBernoulli_one_chiNegFour :
    weylChiNegFour.generalizedBernoulli 1 = -1 / 2 := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one
    (odd_dirichlet_ne_one chiNegFour_apply_neg_one), sum_zmod_four]
  obtain ⟨h0, h1, h2, h3⟩ := chiNegFour_vals
  rw [h0, h1, h2, h3, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl,
    Algebra.algebraMap_self]
  norm_num

private lemma generalizedBernoulli_two_chiNegFour_sq :
    (weylChiNegFour ^ 2).generalizedBernoulli 2 = -1 / 6 := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide),
    sum_zmod_four]
  simp only [MulChar.pow_apply' weylChiNegFour two_ne_zero, Algebra.algebraMap_self,
    RingHom.id_apply, eval_bernoulli_two]
  obtain ⟨h0, h1, h2, h3⟩ := chiNegFour_vals
  rw [h0, h1, h2, h3, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  norm_num

/-- Exact motivic Bernoulli $L$-values for the Eisenstein unitary groups $\mathrm{U}_1$ ($1/3$) and
$\mathrm{U}_2$ ($1/18$) over $\mathbb{Q}(\sqrt{-3})/\mathbb{Q}$
(`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
theorem motiveBernoulliProduct_unitaryModThree_one_and_two :
    motiveBernoulliProduct (unitaryGrossMotive weylChiNegThree 1) = 1 / 3 ∧
      motiveBernoulliProduct (unitaryGrossMotive weylChiNegThree 2) = 1 / 18 := by
  have hr1 : List.range' 1 1 = [1] := rfl
  have hr2 : List.range' 1 2 = [1, 2] := rfl
  constructor
  · simp only [motiveBernoulliProduct, unitaryGrossMotive, hr1, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one, generalizedBernoulli_one_chiNegThree]
    norm_num
  · simp only [motiveBernoulliProduct, unitaryGrossMotive, hr2, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one, generalizedBernoulli_one_chiNegThree,
      generalizedBernoulli_two_chiNegThree_sq]
    norm_num

/-- Exact motivic Bernoulli $L$-values for the Gaussian unitary groups $\mathrm{U}_1$ ($1/2$) and
$\mathrm{U}_2$ ($1/24$) over $\mathbb{Q}(i)/\mathbb{Q}$
(`\label{prop:hl-concrete-quadratic-unitary-witnesses}`). -/
theorem motiveBernoulliProduct_unitaryModFour_one_and_two :
    motiveBernoulliProduct (unitaryGrossMotive weylChiNegFour 1) = 1 / 2 ∧
      motiveBernoulliProduct (unitaryGrossMotive weylChiNegFour 2) = 1 / 24 := by
  have hr1 : List.range' 1 1 = [1] := rfl
  have hr2 : List.range' 1 2 = [1, 2] := rfl
  constructor
  · simp only [motiveBernoulliProduct, unitaryGrossMotive, hr1, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one, generalizedBernoulli_one_chiNegFour]
    norm_num
  · simp only [motiveBernoulliProduct, unitaryGrossMotive, hr2, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one, generalizedBernoulli_one_chiNegFour,
      generalizedBernoulli_two_chiNegFour_sq]
    norm_num

end NumberTheory.HermitianLattices
