/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.ModEq
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.LocalHermitianDiscriminant

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kottwitz Sign Invariants, Landherr Existence, and Quadratic Base-Change Unobstruction

For unitary groups $G = \mathrm{U}(V)$ over a CM extension $E / F$ of a totally real number field
$F$ of degree $d = [F : \mathbb{Q}]$, this module develops the local-to-global theory of
Kottwitz's sign invariant $e(G_v) \in \{\pm 1\}$ (Kottwitz 1983), its connection to local relative
Hermitian discriminants and Landherr's global existence criterion (Landherr 1936; Jacobowitz 1962;
Clozel 1991), Labesse's even-degree base-change unobstruction mechanism (Labesse 2011, §2),
elliptic endoscopic split-rank sign ratios (Rogawski 1990), and Tamagawa/transfer-factor sign
consistency.

## Main definitions

* `unitarySymSpaceHalfDim`, `quasiSplitUnitaryHalfDim`, `kottwitzSignArch`, `kottwitzSignDefinite`:
  archimedean symmetric-space half-dimensions $q(\mathrm{U}(p, q)) = p q$ and
  $q(\mathrm{U}(n)^*) = \lfloor n^2 / 4 \rfloor$, archimedean Kottwitz sign $e(\mathrm{U}(p, q))$,
  and definite specialization $e(\mathrm{U}(n, 0))$.
* `CMPlaceSplitting`, `finiteSplitRankDrop`, `kottwitzSignFinite`, `LocalUnitaryPlace`:
  non-archimedean splitting types (split, inert, ramified), local split-rank drop, local finite
  Kottwitz sign $e(\mathrm{U}(V_v))$, and unified archimedean/finite local invariant carrier.
* `GlobalUnitaryInvariants`, `archKottwitzSignProd`, `finiteKottwitzSignAt`,
  `finiteKottwitzSignProd`, `globalKottwitzSignProd`, `SatisfiesLandherrCriterion`:
  global archimedean signatures and non-quasi-split finite places over a totally real base field,
  adelic Kottwitz sign product, and Landherr existence condition.
* `baseChangeInvariants`, `endoscopicDefiniteSignRatio`, `kottwitzRescale`:
  totally real base-change pullback, elliptic endoscopic definite sign ratio
  $e(\mathrm{U}(n_1 + n_2, 0)) / (e(\mathrm{U}(n_1, 0)) e(\mathrm{U}(n_2, 0)))$, and local
  Kottwitz-sign rescaling of Haar/Tamagawa and transfer factors.

## Main results

* `quasiSplitUnitaryHalfDim_eq_mul_ceil_div_two`,
  `quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four`, `kottwitzSignArch_of_odd`,
  `kottwitzSignArch_of_even`, `kottwitzSignArch_of_even_landherr`:
  exact algebraic reduction $\lfloor (p+q)^2/4 \rfloor - p q = \lfloor (p-q)^2/4 \rfloor$,
  odd-rank triviality $e(\mathrm{U}(p, q)) = +1$, and even-rank signature-discriminant bridge.
* `kottwitzSignDefinite_add_four`, `kottwitzSignDefinite_eq_neg_one_iff`,
  `kottwitzSignDefinite_eq_one_iff`:
  period-4 classification of $e(\mathrm{U}(n, 0))$ (`+1, +1, -1, +1` mod $4$).
* `kottwitzSignFinite_eq_neg_one_pow_rankDrop`, `LocalUnitaryPlace.kottwitzSign_of_odd`,
  `LocalUnitaryPlace.kottwitzSign_of_even`:
  unified local sign characterization across split, inert, ramified, and archimedean places.
* `globalKottwitzSignProd_eq_one_iff_of_even`, `satisfiesLandherrCriterion_definite_iff`,
  `satisfiesLandherrCriterion_definite_empty_iff`, `definite_empty_obstructed_of_mod_four_eq_two`:
  global Kottwitz product formula, Hilbert-reciprocity parity criterion, unobstructed definite
  criterion ($n$ odd, $4 \mid n$, or $2 \mid d$), and exact obstruction sharpness.
* `archKottwitzSignProd_baseChange_even_fiber`,
  `labesse_even_degree_baseChange_definite_unobstructed`,
  `endoscopicDefiniteSignRatio_eq_neg_one_iff`, `global_endoscopic_sign_ratio_prod_eq_one`,
  `prod_kottwitzRescale_eq_of_prod_eq_one`, `global_twisted_trace_invariant_under_kottwitzRescale`:
  Labesse even-degree base-change unobstruction, complete 16-case endoscopic sign-ratio parity
  classification, global endoscopic sign compatibility, and Tamagawa/trace invariance.

## References

* R. E. Kottwitz, *Sign changes in harmonic analysis on reductive groups*,
  *Trans. Amer. Math. Soc.* **278** (1983), no. 1, 289–297.
* L. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
  $\mathrm{GL}(n)$*, *Publ. Math. IHÉS* **73** (1991), 97–145.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, *Astérisque* **336**, SMF (2011), §§2–5.
* J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Annals of
  Mathematics Studies **123**, Princeton University Press (1990), Ch. 1–2.
* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  *Abh. Math. Sem. Univ. Hamburg* **11** (1936), 245–248.
* R. Jacobowitz, *Hermitian forms over local fields*, *Amer. J. Math.* **84** (1962), 441–465.
-/

public noncomputable section

open BigOperators Finset NumberField
open scoped ComplexOrder

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### Private `ℤˣ` Sign Helpers -/

private lemma units_int_eq_one_or_neg_one (u : ℤˣ) : u = 1 ∨ u = -1 :=
  (Int.isUnit_iff.mp u.isUnit).imp Units.ext Units.ext

private lemma neg_one_units_ne_one : (-1 : ℤˣ) ≠ 1 := fun h ↦ by
  have hv : (-1 : ℤ) = 1 := congrArg Units.val h; norm_num at hv

private lemma neg_one_units_sq : (-1 : ℤˣ) ^ 2 = 1 := Units.ext (by norm_num)

private lemma units_int_sq (u : ℤˣ) : u ^ 2 = 1 := by
  rcases units_int_eq_one_or_neg_one u with rfl | rfl <;> [simp; exact neg_one_units_sq]

private lemma units_int_inv (u : ℤˣ) : u⁻¹ = u := by
  rcases units_int_eq_one_or_neg_one u with rfl | rfl <;> [simp; exact Units.ext (by norm_num)]

private lemma units_int_div_eq_mul (u v : ℤˣ) : u / v = u * v := by
  rw [div_eq_mul_inv, units_int_inv]

private lemma neg_one_units_pow_two_mul (k : ℕ) : (-1 : ℤˣ) ^ (2 * k) = 1 := by
  rw [pow_mul, neg_one_units_sq, one_pow]

private lemma neg_one_units_pow_eq_one_iff (k : ℕ) : (-1 : ℤˣ) ^ k = 1 ↔ Even k := by
  refine ⟨fun hk ↦ ?_, fun ⟨m, hm⟩ ↦ by rw [hm, ← two_mul, neg_one_units_pow_two_mul]⟩
  rcases Nat.even_or_odd k with he | ⟨m, rfl⟩
  · exact he
  · rw [pow_succ, neg_one_units_pow_two_mul, one_mul] at hk
    exact absurd hk neg_one_units_ne_one

private lemma neg_one_units_pow_eq_neg_one_iff (k : ℕ) : (-1 : ℤˣ) ^ k = -1 ↔ Odd k := by
  refine ⟨fun hk ↦ ?_, fun ⟨m, hm⟩ ↦ by rw [hm, pow_succ, neg_one_units_pow_two_mul, one_mul]⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ho
  · rw [← two_mul, neg_one_units_pow_two_mul] at hk; exact absurd hk.symm neg_one_units_ne_one
  · exact ho

private lemma neg_one_units_pow_eq_of_modEq {a b : ℕ} (h : a ≡ b [MOD 2]) :
    (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add,
    neg_one_units_pow_two_mul, neg_one_units_pow_two_mul, one_mul, one_mul, h]

private lemma neg_one_units_zpow_two_mul (k : ℤ) : (-1 : ℤˣ) ^ (2 * k) = 1 := by
  rw [zpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 from neg_one_units_sq, one_zpow]

private lemma neg_one_units_zpow_eq_one_iff (k : ℤ) : (-1 : ℤˣ) ^ k = 1 ↔ Even k := by
  refine ⟨fun hk ↦ ?_, fun ⟨m, hm⟩ ↦ by rw [hm, ← two_mul, neg_one_units_zpow_two_mul]⟩
  rcases Int.even_or_odd k with he | ⟨m, rfl⟩
  · exact he
  · rw [zpow_add, neg_one_units_zpow_two_mul, one_mul, zpow_one] at hk
    exact absurd hk neg_one_units_ne_one

private lemma neg_one_units_zpow_eq_pow_natAbs (k : ℤ) :
    (-1 : ℤˣ) ^ k = (-1 : ℤˣ) ^ k.natAbs := by
  rcases Int.natAbs_eq k with hk | hk
  · conv_lhs => rw [hk]; rw [zpow_natCast]
  · conv_lhs => rw [hk]; rw [zpow_neg, zpow_natCast, units_int_inv]

private lemma prod_zpow_neg_one_units {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (-1 : ℤˣ) ^ (f i) = (-1 : ℤˣ) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

/-! ### 1. Archimedean Kottwitz Sign `e(U(p, q))` and Signature-Discriminant Bridge -/

section ArchimedeanKottwitzSign

/-- Real half-dimension $q(\mathrm{U}(p, q)) = \tfrac{1}{2} \dim_{\mathbb{R}}
(\mathrm{U}(p, q) / (\mathrm{U}(p) \times \mathrm{U}(q))) = p q$ of the Riemannian symmetric space
associated to the real unitary group $\mathrm{U}(p, q)$. -/
def unitarySymSpaceHalfDim (p q : ℕ) : ℕ :=
  p * q

/-- Real half-dimension $q(\mathrm{U}(n)^*) = \lfloor n^2 / 4 \rfloor$ of the symmetric space of
the quasi-split real unitary group $\mathrm{U}(\lceil n/2 \rceil, \lfloor n/2 \rfloor)$ of rank
$n$. -/
def quasiSplitUnitaryHalfDim (n : ℕ) : ℕ :=
  n ^ 2 / 4

@[simp] theorem unitarySymSpaceHalfDim_zero_right (p : ℕ) :
    unitarySymSpaceHalfDim p 0 = 0 := by simp [unitarySymSpaceHalfDim]

@[simp] theorem unitarySymSpaceHalfDim_zero_left (q : ℕ) :
    unitarySymSpaceHalfDim 0 q = 0 := by simp [unitarySymSpaceHalfDim]

theorem unitarySymSpaceHalfDim_comm (p q : ℕ) :
    unitarySymSpaceHalfDim p q = unitarySymSpaceHalfDim q p := Nat.mul_comm p q

@[simp] theorem quasiSplitUnitaryHalfDim_zero :
    quasiSplitUnitaryHalfDim 0 = 0 := by simp [quasiSplitUnitaryHalfDim]

@[simp] theorem quasiSplitUnitaryHalfDim_one :
    quasiSplitUnitaryHalfDim 1 = 0 := by simp [quasiSplitUnitaryHalfDim]

@[simp] theorem quasiSplitUnitaryHalfDim_two :
    quasiSplitUnitaryHalfDim 2 = 1 := by norm_num [quasiSplitUnitaryHalfDim]

/-- Exact factorization $q(\mathrm{U}(n)^*) = \lfloor n/2 \rfloor \cdot \lceil n/2 \rceil$,
verifying that $\lfloor n^2 / 4 \rfloor$ equals the symmetric-space half-dimension of the
quasi-split signature $(\lceil n/2 \rceil, \lfloor n/2 \rfloor)$. -/
theorem quasiSplitUnitaryHalfDim_eq_mul_ceil_div_two (n : ℕ) :
    quasiSplitUnitaryHalfDim n = unitarySymSpaceHalfDim ((n + 1) / 2) (n / 2) := by
  unfold quasiSplitUnitaryHalfDim unitarySymSpaceHalfDim
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h3 : (k + k) ^ 2 = 4 * (k * k) := by ring
    rw [show (k + k + 1) / 2 = k by omega, show (k + k) / 2 = k by omega, h3,
      Nat.mul_div_right _ (by norm_num)]
  · have h3 : (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 := by ring
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega, h3]
    omega

/-- Exact identity $(p + q)^2 = 4 p q + |p - q|^2$ in $\mathbb{N}$. -/
theorem add_sq_eq_four_mul_add_dist_sq (p q : ℕ) :
    (p + q) ^ 2 = 4 * (p * q) + (Nat.dist p q) ^ 2 := by
  rcases le_total p q with hpq | hqp
  · rw [Nat.dist_eq_sub_of_le hpq]; zify [hpq]; ring
  · rw [Nat.dist_eq_sub_of_le_right hqp]; zify [hqp]; ring

/-- The quasi-split symmetric-space half-dimension $\lfloor (p+q)^2/4 \rfloor$ dominates
$q(\mathrm{U}(p, q)) = p q$ for every signature $(p, q)$. -/
theorem unitarySymSpaceHalfDim_le_quasiSplit (p q : ℕ) :
    unitarySymSpaceHalfDim p q ≤ quasiSplitUnitaryHalfDim (p + q) := by
  unfold unitarySymSpaceHalfDim quasiSplitUnitaryHalfDim
  rw [add_sq_eq_four_mul_add_dist_sq]
  omega

/-- **Archimedean Half-Dimension Deficit Identity**: unconditionally for all $p, q \in \mathbb{N}$,
$\lfloor (p + q)^2 / 4 \rfloor - p q = \lfloor |p - q|^2 / 4 \rfloor$. -/
theorem quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four (p q : ℕ) :
    quasiSplitUnitaryHalfDim (p + q) - unitarySymSpaceHalfDim p q = (Nat.dist p q) ^ 2 / 4 := by
  unfold quasiSplitUnitaryHalfDim unitarySymSpaceHalfDim
  rw [add_sq_eq_four_mul_add_dist_sq]
  omega

/-- Integer-cast version of the half-dimension deficit identity:
$\lfloor (p + q)^2 / 4 \rfloor - p q = \lfloor (p - q)^2 / 4 \rfloor$ in $\mathbb{Z}$. -/
theorem quasiSplitUnitaryHalfDim_sub_eq_int_sq_div_four (p q : ℕ) :
    ((quasiSplitUnitaryHalfDim (p + q) - unitarySymSpaceHalfDim p q : ℕ) : ℤ) =
      ((p : ℤ) - q) ^ 2 / 4 := by
  rw [quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four]
  have hsq : ((Nat.dist p q : ℤ) ^ 2) = ((p : ℤ) - q) ^ 2 := by
    rcases le_total p q with hpq | hqp
    · rw [Nat.dist_eq_sub_of_le hpq, Nat.cast_sub hpq]; ring
    · rw [Nat.dist_eq_sub_of_le_right hqp, Nat.cast_sub hqp]
  rw [← hsq]
  norm_cast

/-- **Archimedean Kottwitz Sign Invariant** (Kottwitz 1983):
$e(\mathrm{U}(p, q)) = (-1)^{q(\mathrm{U}(p+q)^*) - q(\mathrm{U}(p, q))} \in \mathbb{Z}^\times$. -/
def kottwitzSignArch (p q : ℕ) : ℤˣ :=
  (-1 : ℤˣ) ^ (quasiSplitUnitaryHalfDim (p + q) - unitarySymSpaceHalfDim p q)

/-- Formula expressing $e(\mathrm{U}(p, q))$ directly via the signature difference $|p - q|$. -/
theorem kottwitzSignArch_eq_neg_one_pow_dist (p q : ℕ) :
    kottwitzSignArch p q = (-1 : ℤˣ) ^ ((Nat.dist p q) ^ 2 / 4) := by
  rw [kottwitzSignArch, quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four]

/-- Symmetry of the archimedean Kottwitz sign: $e(\mathrm{U}(p, q)) = e(\mathrm{U}(q, p))$. -/
theorem kottwitzSignArch_comm (p q : ℕ) : kottwitzSignArch p q = kottwitzSignArch q p := by
  rw [kottwitzSignArch, kottwitzSignArch, add_comm, unitarySymSpaceHalfDim_comm]

/-- Quasi-split normalization: $e(\mathrm{U}(\lceil n/2 \rceil, \lfloor n/2 \rfloor)) = +1$. -/
@[simp]
theorem kottwitzSignArch_quasiSplit (n : ℕ) :
    kottwitzSignArch ((n + 1) / 2) (n / 2) = 1 := by
  have hsum : (n + 1) / 2 + n / 2 = n := by omega
  rw [kottwitzSignArch, hsum, quasiSplitUnitaryHalfDim_eq_mul_ceil_div_two, Nat.sub_self, pow_zero]

/-- Reversed quasi-split normalization:
$e(\mathrm{U}(\lfloor n/2 \rfloor, \lceil n/2 \rceil)) = +1$. -/
@[simp]
theorem kottwitzSignArch_quasiSplit_symm (n : ℕ) :
    kottwitzSignArch (n / 2) ((n + 1) / 2) = 1 := by
  rw [kottwitzSignArch_comm, kottwitzSignArch_quasiSplit]

/-- Diagonal quasi-split normalization: $e(\mathrm{U}(m, m)) = +1$. -/
@[simp]
theorem kottwitzSignArch_self (m : ℕ) : kottwitzSignArch m m = 1 := by
  rw [kottwitzSignArch_eq_neg_one_pow_dist, Nat.dist_self]
  simp

/-- **Odd-Rank Half-Dimension Deficit Parity**: for every odd rank $p + q = 2k + 1$, the deficit
$\lfloor (p + q)^2 / 4 \rfloor - p q$ is always even. -/
theorem even_quasiSplitUnitaryHalfDim_sub_of_odd {p q : ℕ} (hodd : Odd (p + q)) :
    Even (quasiSplitUnitaryHalfDim (p + q) - unitarySymSpaceHalfDim p q) := by
  rw [quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four]
  have hd_odd : Odd (Nat.dist p q) := by
    obtain ⟨k, hk⟩ := hodd
    rcases le_total p q with hpq | hqp
    · rw [Nat.dist_eq_sub_of_le hpq]
      refine ⟨k - p, ?_⟩
      omega
    · rw [Nat.dist_eq_sub_of_le_right hqp]
      refine ⟨k - q, ?_⟩
      omega
  obtain ⟨t, ht⟩ := hd_odd
  have hdiv : (2 * t + 1) ^ 2 / 4 = t * (t + 1) := by
    have hsq : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [hsq]
    omega
  rw [ht, hdiv]
  exact Nat.even_mul_succ_self t

/-- **Odd-Rank Triviality Theorem** (Kottwitz 1983): for every odd rank $n = p + q$ and EVERY
archimedean signature $(p, q)$, $e(\mathrm{U}(p, q)) = +1$. -/
theorem kottwitzSignArch_of_odd {p q : ℕ} (hodd : Odd (p + q)) :
    kottwitzSignArch p q = 1 :=
  (neg_one_units_pow_eq_one_iff _).mpr (even_quasiSplitUnitaryHalfDim_sub_of_odd hodd)

/-- **Even-Rank Half-Dimension Deficit Formula**: for $p + q = 2m$, the deficit equals the exact
square $(|p - q| / 2)^2 = |m - q|^2$. -/
theorem quasiSplitUnitaryHalfDim_sub_of_even {p q m : ℕ} (h : p + q = 2 * m) :
    quasiSplitUnitaryHalfDim (p + q) - unitarySymSpaceHalfDim p q = (Nat.dist m q) ^ 2 := by
  rw [quasiSplitUnitaryHalfDim_sub_eq_dist_sq_div_four]
  have hd : Nat.dist p q = 2 * Nat.dist m q := by
    rcases le_total m q with hmq | hqm
    · have hpq : p ≤ q := by omega
      rw [Nat.dist_eq_sub_of_le hpq, Nat.dist_eq_sub_of_le hmq]
      omega
    · have hqp : q ≤ p := by omega
      rw [Nat.dist_eq_sub_of_le_right hqp, Nat.dist_eq_sub_of_le_right hqm]
      omega
  rw [hd]
  have hsq : (2 * Nat.dist m q) ^ 2 = 4 * (Nat.dist m q) ^ 2 := by ring
  rw [hsq, Nat.mul_div_right _ (by norm_num)]

/-- **Even-Rank Signature-Discriminant Bridge**: for every even rank $p + q = 2m$,
$e(\mathrm{U}(p, q)) = (-1)^{m - q}$, matching the relative Hermitian discriminant sign
$(-1)^q / (-1)^m$ against the quasi-split signature $(m, m)$. -/
theorem kottwitzSignArch_of_even {p q m : ℕ} (h : p + q = 2 * m) :
    kottwitzSignArch p q = (-1 : ℤˣ) ^ ((m : ℤ) - q) := by
  rw [kottwitzSignArch, quasiSplitUnitaryHalfDim_sub_of_even h]
  have hmod : (Nat.dist m q) ^ 2 ≡ Nat.dist m q [MOD 2] := by
    rw [Nat.ModEq]
    rcases Nat.mod_two_eq_zero_or_one (Nat.dist m q) with h0 | h1
    · rw [sq, Nat.mul_mod, h0]
    · rw [sq, Nat.mul_mod, h1]
  rw [neg_one_units_pow_eq_of_modEq hmod, neg_one_units_zpow_eq_pow_natAbs]
  congr 1
  rcases le_total m q with hmq | hqm
  · rw [Nat.dist_eq_sub_of_le hmq]
    have hsub : (m : ℤ) - q = -((q - m : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
  · rw [Nat.dist_eq_sub_of_le_right hqm]
    have hsub : (m : ℤ) - q = ((m - q : ℕ) : ℤ) := by omega
    rw [hsub, Int.natAbs_natCast]

/-- Relative-discriminant quotient form of the even-rank bridge:
$e(\mathrm{U}(p, q)) = (-1)^q / (-1)^m$ whenever $p + q = 2m$. -/
theorem kottwitzSignArch_of_even_relDisc {p q m : ℕ} (h : p + q = 2 * m) :
    kottwitzSignArch p q = (-1 : ℤˣ) ^ q / (-1 : ℤˣ) ^ m := by
  rw [kottwitzSignArch_of_even h, zpow_sub, zpow_natCast, zpow_natCast,
    units_int_inv, units_int_div_eq_mul, mul_comm]

/-- Signature-difference form of the even-rank bridge:
$e(\mathrm{U}(p, q)) = (-1)^{|p - q| / 2}$ whenever $p + q = 2m$. -/
theorem kottwitzSignArch_of_even_halfDist {p q m : ℕ} (h : p + q = 2 * m) :
    kottwitzSignArch p q = (-1 : ℤˣ) ^ (Nat.dist p q / 2) := by
  have hd : Nat.dist p q / 2 = Nat.dist m q := by
    rcases le_total m q with hmq | hqm
    · have hpq : p ≤ q := by omega
      rw [Nat.dist_eq_sub_of_le hpq, Nat.dist_eq_sub_of_le hmq]
      omega
    · have hqp : q ≤ p := by omega
      rw [Nat.dist_eq_sub_of_le_right hqp, Nat.dist_eq_sub_of_le_right hqm]
      omega
  rw [kottwitzSignArch, quasiSplitUnitaryHalfDim_sub_of_even h, hd]
  refine neg_one_units_pow_eq_of_modEq ?_
  rw [Nat.ModEq]
  rcases Nat.mod_two_eq_zero_or_one (Nat.dist m q) with h0 | h1
  · rw [sq, Nat.mul_mod, h0]
  · rw [sq, Nat.mul_mod, h1]

/-- **Landherr Signed-Discriminant Bridge**: for even rank $n = p + q = 2m$, the Landherr sign
exponent $n(n-1)/2$ satisfies $n(n-1)/2 \equiv m \pmod 2$, so
$e(\mathrm{U}(p, q)) = (-1)^{n(n-1)/2 + q}$. -/
theorem kottwitzSignArch_of_even_landherr {p q m : ℕ} (h : p + q = 2 * m) :
    kottwitzSignArch p q = (-1 : ℤˣ) ^ ((p + q) * ((p + q) - 1) / 2 + q) := by
  rw [kottwitzSignArch_of_even_relDisc h, units_int_div_eq_mul, ← pow_add, h]
  refine neg_one_units_pow_eq_of_modEq ?_
  have htri : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
    rw [mul_assoc, Nat.mul_div_right _ (by norm_num)]
  rw [htri, Nat.ModEq]
  rcases m with _ | m
  · simp
  · have hodd : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hodd]
    have hmul : (m + 1) * (2 * m + 1) = 2 * ((m + 1) * m) + (m + 1) := by ring
    rw [hmul]
    omega

/-- **Definite Archimedean Kottwitz Sign**: $e(\mathrm{U}(n, 0)) = e(\mathrm{U}(0, n))$. -/
def kottwitzSignDefinite (n : ℕ) : ℤˣ :=
  kottwitzSignArch n 0

/-- Exact exponent formula for definite unitary groups:
$e(\mathrm{U}(n, 0)) = (-1)^{\lfloor n^2 / 4 \rfloor}$. -/
theorem kottwitzSignDefinite_eq (n : ℕ) :
    kottwitzSignDefinite n = (-1 : ℤˣ) ^ (n ^ 2 / 4) := by
  simp [kottwitzSignDefinite, kottwitzSignArch, quasiSplitUnitaryHalfDim]

/-- Negative-definite unitary groups $\mathrm{U}(0, n)$ carry the same Kottwitz sign as
positive-definite $\mathrm{U}(n, 0)$. -/
theorem kottwitzSignArch_zero_left (n : ℕ) :
    kottwitzSignArch 0 n = kottwitzSignDefinite n := by
  rw [kottwitzSignArch_comm, kottwitzSignDefinite]

/-- Concrete integer value of $e(\mathrm{U}(n, 0))$. -/
theorem coe_kottwitzSignDefinite (n : ℕ) :
    ((kottwitzSignDefinite n : ℤˣ) : ℤ) = (-1 : ℤ) ^ (n ^ 2 / 4) := by
  rw [kottwitzSignDefinite_eq]
  simp

/-- Periodicity mod $4$ of the definite Kottwitz sign:
$e(\mathrm{U}(n + 4, 0)) = e(\mathrm{U}(n, 0))$. -/
@[simp]
theorem kottwitzSignDefinite_add_four (n : ℕ) :
    kottwitzSignDefinite (n + 4) = kottwitzSignDefinite n := by
  rw [kottwitzSignDefinite_eq, kottwitzSignDefinite_eq]
  refine neg_one_units_pow_eq_of_modEq ?_
  have hsq : (n + 4) ^ 2 = n ^ 2 + 4 * (2 * n + 4) := by ring
  rw [hsq, Nat.add_mul_div_left _ _ (by norm_num), Nat.ModEq]
  omega

/-- Reduction of `kottwitzSignDefinite n` to `n % 4`. -/
theorem kottwitzSignDefinite_mod_four (n : ℕ) :
    kottwitzSignDefinite n = kottwitzSignDefinite (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  induction (n / 4) with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) + n % 4 = (4 * k + n % 4) + 4 by ring,
      kottwitzSignDefinite_add_four, ih]

@[simp] theorem kottwitzSignDefinite_zero : kottwitzSignDefinite 0 = 1 := by
  rw [kottwitzSignDefinite_eq]; norm_num

@[simp] theorem kottwitzSignDefinite_one : kottwitzSignDefinite 1 = 1 := by
  rw [kottwitzSignDefinite_eq]; norm_num

@[simp] theorem kottwitzSignDefinite_two : kottwitzSignDefinite 2 = -1 := by
  rw [kottwitzSignDefinite_eq]; norm_num

@[simp] theorem kottwitzSignDefinite_three : kottwitzSignDefinite 3 = 1 := by
  rw [kottwitzSignDefinite_eq]; norm_num

theorem kottwitzSignDefinite_four : kottwitzSignDefinite 4 = 1 := by
  rw [show (4 : ℕ) = 0 + 4 by rfl, kottwitzSignDefinite_add_four, kottwitzSignDefinite_zero]

/-- Explicit values of $e(\mathrm{U}(n, 0))$ on each residue class modulo $4$:
`+1, +1, -1, +1` for $n \equiv 0, 1, 2, 3 \pmod 4$. -/
theorem kottwitzSignDefinite_four_mul (k : ℕ) :
    kottwitzSignDefinite (4 * k) = 1 ∧
      kottwitzSignDefinite (4 * k + 1) = 1 ∧
      kottwitzSignDefinite (4 * k + 2) = -1 ∧
      kottwitzSignDefinite (4 * k + 3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [kottwitzSignDefinite_mod_four]
  · rw [Nat.mul_mod_right, kottwitzSignDefinite_zero]
  · rw [show (4 * k + 1) % 4 = 1 by omega, kottwitzSignDefinite_one]
  · rw [show (4 * k + 2) % 4 = 2 by omega, kottwitzSignDefinite_two]
  · rw [show (4 * k + 3) % 4 = 3 by omega, kottwitzSignDefinite_three]

/-- For every odd rank $n$, $e(\mathrm{U}(n, 0)) = +1$. -/
theorem kottwitzSignDefinite_of_odd {n : ℕ} (hn : Odd n) : kottwitzSignDefinite n = 1 :=
  kottwitzSignArch_of_odd (by simpa using hn)

/-- For every even rank $n = 2m$, $e(\mathrm{U}(2m, 0)) = (-1)^m$. -/
theorem kottwitzSignDefinite_two_mul (m : ℕ) : kottwitzSignDefinite (2 * m) = (-1 : ℤˣ) ^ m := by
  rw [kottwitzSignDefinite, kottwitzSignArch_of_even (add_zero (2 * m)),
    Nat.cast_zero, sub_zero, zpow_natCast]

/-- Exact characterization of nontrivial definite Kottwitz sign:
$e(\mathrm{U}(n, 0)) = -1 \iff n \equiv 2 \pmod 4$. -/
theorem kottwitzSignDefinite_eq_neg_one_iff (n : ℕ) :
    kottwitzSignDefinite n = -1 ↔ n % 4 = 2 := by
  rw [kottwitzSignDefinite_mod_four]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases n % 4 <;> simp [neg_one_units_ne_one.symm]

/-- Exact characterization of trivial definite Kottwitz sign:
$e(\mathrm{U}(n, 0)) = +1 \iff n \not\equiv 2 \pmod 4 \iff (\text{$n$ is odd} \lor 4 \mid n)$. -/
theorem kottwitzSignDefinite_eq_one_iff (n : ℕ) :
    kottwitzSignDefinite n = 1 ↔ Odd n ∨ 4 ∣ n := by
  refine ⟨fun h1 ↦ ?_, fun h ↦ ?_⟩
  · have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    interval_cases hr : n % 4
    · exact Or.inr (Nat.dvd_of_mod_eq_zero hr)
    · exact Or.inl ⟨2 * (n / 4), by omega⟩
    · exact absurd (h1.symm.trans ((kottwitzSignDefinite_eq_neg_one_iff n).mpr hr))
        neg_one_units_ne_one.symm
    · exact Or.inl ⟨2 * (n / 4) + 1, by omega⟩
  · rcases h with hodd | ⟨k, rfl⟩
    · exact kottwitzSignDefinite_of_odd hodd
    · exact (kottwitzSignDefinite_four_mul k).1

end ArchimedeanKottwitzSign

/-! ### 2. Non-Archimedean Local Kottwitz Sign and Unified Place Invariants -/

section LocalKottwitzSign

/-- Splitting behavior of a finite place $v$ of the totally real field $F$ in the CM quadratic
extension $E / F$. -/
inductive CMPlaceSplitting where
  /-- $v$ splits in $E$ ($E_v \simeq F_v \times F_v$), so $\mathrm{U}(V_v) \simeq
  \mathrm{GL}_n(F_v)$. -/
  | split
  /-- $v$ is inert in $E$ ($E_v / F_v$ is unramified quadratic). -/
  | inert
  /-- $v$ ramifies in $E$ ($E_v / F_v$ is ramified quadratic). -/
  | ramified

/-- Predicate selecting non-split (inert or ramified) finite places of $E / F$. -/
def CMPlaceSplitting.isNonSplit : CMPlaceSplitting → Prop
  | .split => False
  | .inert => True
  | .ramified => True

/-- Local $F_v$-split-rank deficit $\mathrm{rk}_{F_v}(G_v^*) - \mathrm{rk}_{F_v}(G_v) \in \{0, 1\}$
of a $p$-adic unitary group $\mathrm{U}(V_v)$ of rank $n$ with relative Hermitian discriminant class
$\delta_v \in F_v^\times / N_{E_v / F_v}(E_v^\times) \cong \{\pm 1\}$ (relative to the quasi-split
discriminant $(-1)^{\lfloor n/2 \rfloor}$). -/
def finiteSplitRankDrop (n : ℕ) (pt : CMPlaceSplitting) (δ : ℤˣ) : ℕ :=
  match pt with
  | .split => 0
  | .inert | .ramified => if Even n ∧ δ = -1 then 1 else 0

/-- **Non-Archimedean Local Kottwitz Sign** $e_{\mathrm{fin}}(n, \text{pt}, \delta_v) \in
\mathbb{Z}^\times$ (Kottwitz 1983; Jacobowitz 1962):
always $+1$ at split places or for odd rank $n$, and equal to the relative Hermitian discriminant
class $\delta_v \in \{\pm 1\}$ for even rank $n$ at non-split places. -/
def kottwitzSignFinite (n : ℕ) (pt : CMPlaceSplitting) (δ : ℤˣ) : ℤˣ :=
  match pt with
  | .split => 1
  | .inert | .ramified => if Even n then δ else 1

@[simp]
theorem kottwitzSignFinite_split (n : ℕ) (δ : ℤˣ) :
    kottwitzSignFinite n .split δ = 1 := by
  unfold kottwitzSignFinite; rfl

@[simp]
theorem finiteSplitRankDrop_split (n : ℕ) (δ : ℤˣ) :
    finiteSplitRankDrop n .split δ = 0 := by
  unfold finiteSplitRankDrop; rfl

/-- At every non-archimedean place, odd rank forces $e(\mathrm{U}(V_v)) = +1$ (unique quasi-split
unitary group). -/
theorem kottwitzSignFinite_of_odd {n : ℕ} (hn : Odd n) (pt : CMPlaceSplitting) (δ : ℤˣ) :
    kottwitzSignFinite n pt δ = 1 := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  cases pt <;> simp [kottwitzSignFinite, hne]

/-- At every non-split finite place and even rank $n$, $e(\mathrm{U}(V_v))$ equals the relative
Hermitian discriminant class $\delta_v \in \{\pm 1\}$. -/
theorem kottwitzSignFinite_of_even_nonSplit {n : ℕ} (hn : Even n) {pt : CMPlaceSplitting}
    (hpt : pt.isNonSplit) (δ : ℤˣ) :
    kottwitzSignFinite n pt δ = δ := by
  cases pt with
  | split => exact False.elim hpt
  | inert => simp [kottwitzSignFinite, hn]
  | ramified => simp [kottwitzSignFinite, hn]

/-- **Kottwitz $p$-adic Rank-Drop Formula**: at every non-archimedean place $v$,
$e(\mathrm{U}(V_v)) = (-1)^{\mathrm{rk}_{F_v}(G_v^*) - \mathrm{rk}_{F_v}(G_v)}$. -/
theorem kottwitzSignFinite_eq_neg_one_pow_rankDrop (n : ℕ) (pt : CMPlaceSplitting) (δ : ℤˣ) :
    kottwitzSignFinite n pt δ = (-1 : ℤˣ) ^ finiteSplitRankDrop n pt δ := by
  cases pt with
  | split => simp
  | inert | ramified =>
    by_cases hn : Even n
    · rcases units_int_eq_one_or_neg_one δ with rfl | rfl
      · simp [kottwitzSignFinite, finiteSplitRankDrop, hn, neg_one_units_ne_one.symm]
      · simp [kottwitzSignFinite, finiteSplitRankDrop, hn]
    · simp [kottwitzSignFinite, finiteSplitRankDrop, hn]

/-- Unified local place invariant for a unitary group over $E / F$: either an archimedean real
place of signature $(p, q)$ or a finite place of rank $n$, splitting type, and relative Hermitian
discriminant class $\delta_v \in \{\pm 1\}$. -/
inductive LocalUnitaryPlace where
  | arch (p q : ℕ)
  | finite (n : ℕ) (splitting : CMPlaceSplitting) (relDisc : ℤˣ)

/-- Rank $n$ of the local unitary group at a place $v$. -/
def LocalUnitaryPlace.rank : LocalUnitaryPlace → ℕ
  | .arch p q => p + q
  | .finite n _ _ => n

/-- Local relative Hermitian discriminant character $\delta_v \in \{\pm 1\}$ relative to the
quasi-split form (equal to $(-1)^q / (-1)^{\lfloor (p+q)/2 \rfloor}$ at archimedean places, $+1$ at
split finite places, and $\delta_v$ at non-split finite places). -/
def LocalUnitaryPlace.relDiscSign : LocalUnitaryPlace → ℤˣ
  | .arch p q => (-1 : ℤˣ) ^ q / (-1 : ℤˣ) ^ ((p + q) / 2)
  | .finite _ .split _ => 1
  | .finite _ .inert δ => δ
  | .finite _ .ramified δ => δ

/-- Local Kottwitz sign $e_v(\mathrm{U}(V_v)) \in \mathbb{Z}^\times$ at an arbitrary (archimedean
or finite) place $v$. -/
def LocalUnitaryPlace.kottwitzSign : LocalUnitaryPlace → ℤˣ
  | .arch p q => kottwitzSignArch p q
  | .finite n pt δ => kottwitzSignFinite n pt δ

/-- Quasi-split condition at a local place $v$. -/
def LocalUnitaryPlace.isQuasiSplit : LocalUnitaryPlace → Prop
  | .arch p q => Nat.dist p q ≤ 1
  | .finite n pt δ => pt = .split ∨ Odd n ∨ δ = 1

/-- **Unified Odd-Rank Local Triviality**: at every place $v$ (archimedean or finite), if the rank
is odd then $e_v(\mathrm{U}(V_v)) = +1$. -/
theorem LocalUnitaryPlace.kottwitzSign_of_odd {v : LocalUnitaryPlace} (hodd : Odd v.rank) :
    v.kottwitzSign = 1 := by
  cases v with
  | arch p q => exact kottwitzSignArch_of_odd hodd
  | finite n pt δ => exact kottwitzSignFinite_of_odd hodd pt δ

/-- **Unified Quasi-Split Normalization**: every quasi-split local unitary group has
$e_v(\mathrm{U}(V_v)) = +1$. -/
theorem LocalUnitaryPlace.kottwitzSign_of_isQuasiSplit {v : LocalUnitaryPlace}
    (hqs : v.isQuasiSplit) : v.kottwitzSign = 1 := by
  cases v with
  | arch p q =>
    rw [LocalUnitaryPlace.kottwitzSign, kottwitzSignArch_eq_neg_one_pow_dist]
    have hle : Nat.dist p q ≤ 1 := hqs
    have hdiv : (Nat.dist p q) ^ 2 / 4 = 0 := by
      interval_cases Nat.dist p q <;> norm_num
    rw [hdiv, pow_zero]
  | finite n pt δ =>
    rcases hqs with rfl | hodd | rfl
    · rfl
    · exact kottwitzSignFinite_of_odd hodd pt δ
    · cases pt <;> simp [LocalUnitaryPlace.kottwitzSign, kottwitzSignFinite]

/-- **Unified Even-Rank Discriminant Identity**: at every place $v$ (archimedean or finite) of even
rank, $e_v(\mathrm{U}(V_v))$ equals the local relative Hermitian discriminant character
$\delta_v$ (which is $+1$ at split places). -/
theorem LocalUnitaryPlace.kottwitzSign_of_even {v : LocalUnitaryPlace} (heven : Even v.rank) :
    v.kottwitzSign = v.relDiscSign := by
  cases v with
  | arch p q =>
    obtain ⟨m, hm⟩ := heven
    have hsum : p + q = 2 * m := by rw [← two_mul] at hm; exact hm
    have hdiv : (p + q) / 2 = m := by omega
    simp only [LocalUnitaryPlace.kottwitzSign, LocalUnitaryPlace.relDiscSign, hdiv]
    exact kottwitzSignArch_of_even_relDisc hsum
  | finite n pt δ =>
    dsimp only [LocalUnitaryPlace.rank] at heven
    cases pt with
    | split => unfold LocalUnitaryPlace.kottwitzSign LocalUnitaryPlace.relDiscSign
                 kottwitzSignFinite; rfl
    | inert => simp [LocalUnitaryPlace.kottwitzSign, LocalUnitaryPlace.relDiscSign,
        kottwitzSignFinite, heven]
    | ramified => simp [LocalUnitaryPlace.kottwitzSign, LocalUnitaryPlace.relDiscSign,
        kottwitzSignFinite, heven]

/-- At every finite place $v$, $e_v(\mathrm{U}(V_v)) = +1$ holds if and only if $\mathrm{U}(V_v)$
is quasi-split. -/
theorem LocalUnitaryPlace.kottwitzSign_eq_one_iff_of_finite (n : ℕ) (pt : CMPlaceSplitting)
    (δ : ℤˣ) :
    (LocalUnitaryPlace.finite n pt δ).kottwitzSign = 1 ↔
      (LocalUnitaryPlace.finite n pt δ).isQuasiSplit := by
  constructor
  · intro h1
    cases pt with
    | split => exact Or.inl rfl
    | inert | ramified =>
      by_cases hn : Even n
      · right; right
        simpa [LocalUnitaryPlace.kottwitzSign, kottwitzSignFinite, hn] using h1
      · right; left
        exact Nat.not_even_iff_odd.mp hn
  · exact LocalUnitaryPlace.kottwitzSign_of_isQuasiSplit

/-- **Archimedean Non-Converse Sharpness**: unlike finite places, a non-quasi-split archimedean
unitary group can still have $e(\mathrm{U}(p, q)) = +1$, exemplified by definite $\mathrm{U}(4, 0)$
(and odd definite $\mathrm{U}(3, 0)$). -/
theorem arch_not_isQuasiSplit_with_kottwitzSign_one :
    ¬ (LocalUnitaryPlace.arch 4 0).isQuasiSplit ∧
      (LocalUnitaryPlace.arch 4 0).kottwitzSign = 1 ∧
      ¬ (LocalUnitaryPlace.arch 3 0).isQuasiSplit ∧
      (LocalUnitaryPlace.arch 3 0).kottwitzSign = 1 := by
  refine ⟨?_, kottwitzSignDefinite_four, ?_, kottwitzSignDefinite_three⟩
  · simp [LocalUnitaryPlace.isQuasiSplit, Nat.dist]
  · simp [LocalUnitaryPlace.isQuasiSplit, Nat.dist]

end LocalKottwitzSign

/-! ### 3. Global Kottwitz Product Formula and Landherr Definite-Unitary Existence Criterion -/

section GlobalKottwitzProduct

/-- Global local-invariant specification of a unitary group of rank `rank` over a CM extension
$E / F$ of a totally real base field $F$ with real-place index type `V` and finite-place index type
`W`: at each real place `v : V`, the signature is `(archPos v, archNeg v)` with sum `rank`, and
`nonQuasiSplit` is the finite set of non-split finite places where $\mathrm{U}(V_w)$ is
non-quasi-split. -/
structure GlobalUnitaryInvariants (V W : Type*) where
  /-- Rank $n$ of the global unitary group. -/
  rank : ℕ
  /-- Positive archimedean signature $p_v$ at each real place $v : V$. -/
  archPos : V → ℕ
  /-- Negative archimedean signature $q_v$ at each real place $v : V$. -/
  archNeg : V → ℕ
  /-- Compatibility $p_v + q_v = n$ at every real place $v : V$. -/
  rank_eq : ∀ v : V, archPos v + archNeg v = rank
  /-- Finite set of non-split finite places where the local unitary group is non-quasi-split. -/
  nonQuasiSplit : Finset W

/-- Definite unitary invariant specification of rank $n$ (signature $(n, 0)$ at every real place
$v : V$) with prescribed finite non-quasi-split set $S \subseteq W$. -/
def GlobalUnitaryInvariants.definite (V : Type*) {W : Type*} (n : ℕ) (S : Finset W) :
    GlobalUnitaryInvariants V W where
  rank := n
  archPos _ := n
  archNeg _ := 0
  rank_eq _ := add_zero n
  nonQuasiSplit := S

@[simp]
theorem GlobalUnitaryInvariants.definite_rank (V : Type*) {W : Type*} (n : ℕ) (S : Finset W) :
    (GlobalUnitaryInvariants.definite V n S).rank = n := by
  unfold GlobalUnitaryInvariants.definite; rfl

@[simp]
theorem GlobalUnitaryInvariants.definite_nonQuasiSplit (V : Type*) {W : Type*} (n : ℕ)
    (S : Finset W) :
    (GlobalUnitaryInvariants.definite V n S).nonQuasiSplit = S := by
  unfold GlobalUnitaryInvariants.definite; rfl

/-- Predicate asserting that a unitary group is positive-definite at every real place $v : V$. -/
def GlobalUnitaryInvariants.IsDefinite {V W : Type*} (G : GlobalUnitaryInvariants V W) : Prop :=
  ∀ v : V, G.archNeg v = 0

@[simp]
theorem GlobalUnitaryInvariants.isDefinite_definite (V : Type*) {W : Type*} (n : ℕ)
    (S : Finset W) : (GlobalUnitaryInvariants.definite V n S).IsDefinite := by
  unfold GlobalUnitaryInvariants.IsDefinite GlobalUnitaryInvariants.definite
  exact fun _ ↦ rfl

/-- Product of archimedean Kottwitz signs $\prod_{v \mid \infty} e(\mathrm{U}(p_v, q_v))$. -/
def archKottwitzSignProd {V W : Type*} [Fintype V] (G : GlobalUnitaryInvariants V W) : ℤˣ :=
  ∏ v : V, kottwitzSignArch (G.archPos v) (G.archNeg v)

/-- Local Kottwitz sign at a finite place $w : W$, equal to $-1$ precisely when $G$ has even rank
and $w \in S$. -/
def finiteKottwitzSignAt {V W : Type*} [DecidableEq W] (G : GlobalUnitaryInvariants V W)
    (w : W) : ℤˣ :=
  kottwitzSignFinite G.rank .inert (if w ∈ G.nonQuasiSplit then -1 else 1)

/-- Product of all non-archimedean local Kottwitz signs $\prod_{w \nmid \infty} e(G_w)$. -/
def finiteKottwitzSignProd {V W : Type*} [DecidableEq W] (G : GlobalUnitaryInvariants V W) : ℤˣ :=
  ∏ w ∈ G.nonQuasiSplit, finiteKottwitzSignAt G w

/-- **Global Kottwitz Sign Product** $\prod_v e(G_v) = \bigl(\prod_{v \mid \infty} e(G_v)\bigr)
\bigl(\prod_{w \nmid \infty} e(G_w)\bigr)$. -/
def globalKottwitzSignProd {V W : Type*} [Fintype V] [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) : ℤˣ :=
  archKottwitzSignProd G * finiteKottwitzSignProd G

/-- Outside `G.nonQuasiSplit`, the local finite Kottwitz sign is $+1$. -/
theorem finiteKottwitzSignAt_of_notMem {V W : Type*} [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) {w : W} (hw : w ∉ G.nonQuasiSplit) :
    finiteKottwitzSignAt G w = 1 := by
  simp [finiteKottwitzSignAt, kottwitzSignFinite, hw]

/-- For odd rank, the local finite Kottwitz sign is $+1$ at every finite place. -/
theorem finiteKottwitzSignAt_of_odd {V W : Type*} [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) (hodd : Odd G.rank) (w : W) :
    finiteKottwitzSignAt G w = 1 :=
  kottwitzSignFinite_of_odd hodd .inert _

/-- For even rank, the local finite Kottwitz sign is $-1$ on `G.nonQuasiSplit` and $+1$ outside. -/
theorem finiteKottwitzSignAt_of_even {V W : Type*} [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) (heven : Even G.rank) (w : W) :
    finiteKottwitzSignAt G w = if w ∈ G.nonQuasiSplit then -1 else 1 :=
  kottwitzSignFinite_of_even_nonSplit heven (by unfold CMPlaceSplitting.isNonSplit; trivial) _

/-- Adelic stabilization: taking the finite-place product over ANY finite superset
$T \supseteq S$ gives the same value as `finiteKottwitzSignProd G`. -/
theorem prod_finiteKottwitzSignAt_eq_of_subset {V W : Type*} [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) {T : Finset W} (hST : G.nonQuasiSplit ⊆ T) :
    ∏ w ∈ T, finiteKottwitzSignAt G w = finiteKottwitzSignProd G := by
  symm
  exact Finset.prod_subset hST fun w _ hw ↦ finiteKottwitzSignAt_of_notMem G hw

/-- For odd rank, the finite Kottwitz sign product is $+1$. -/
theorem finiteKottwitzSignProd_of_odd {V W : Type*} [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) (hodd : Odd G.rank) :
    finiteKottwitzSignProd G = 1 := by
  unfold finiteKottwitzSignProd
  exact Finset.prod_eq_one fun w _ ↦ finiteKottwitzSignAt_of_odd G hodd w

/-- For even rank, the finite Kottwitz sign product equals $(-1)^{|S|}$. -/
theorem finiteKottwitzSignProd_of_even {V W : Type*} [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) (heven : Even G.rank) :
    finiteKottwitzSignProd G = (-1 : ℤˣ) ^ G.nonQuasiSplit.card := by
  unfold finiteKottwitzSignProd
  calc
    ∏ w ∈ G.nonQuasiSplit, finiteKottwitzSignAt G w
        = ∏ _w ∈ G.nonQuasiSplit, (-1 : ℤˣ) :=
          Finset.prod_congr rfl fun w hw ↦ by
            rw [finiteKottwitzSignAt_of_even G heven w]
            simp [hw]
    _ = (-1 : ℤˣ) ^ G.nonQuasiSplit.card := Finset.prod_const _

/-- **Odd-Rank Global Kottwitz Product Triviality**: for every odd rank $n$, every degree $d$,
and arbitrary archimedean signatures, $\prod_{v \mid \infty} e(G_v) = 1$ and
$\prod_v e(G_v) = 1$ unconditionally. -/
theorem globalKottwitzSignProd_of_odd {V W : Type*} [Fintype V] [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) (hodd : Odd G.rank) :
    archKottwitzSignProd G = 1 ∧ globalKottwitzSignProd G = 1 := by
  have harch : archKottwitzSignProd G = 1 := by
    unfold archKottwitzSignProd
    exact Finset.prod_eq_one fun v _ ↦ kottwitzSignArch_of_odd (by rw [G.rank_eq v]; exact hodd)
  refine ⟨harch, ?_⟩
  rw [globalKottwitzSignProd, harch, finiteKottwitzSignProd_of_odd G hodd, mul_one]

/-- **Even-Rank Hilbert-Reciprocity Product Formula**: for even rank $n = 2m$, the global Kottwitz
sign product equals $(-1)^{\sum_{v \mid \infty} (m - q_v) + |S|}$, directly matching the Hilbert
reciprocity product of relative Hermitian discriminants across all places of $F$. -/
theorem globalKottwitzSignProd_of_even {V W : Type*} [Fintype V] [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) {m : ℕ} (h : G.rank = 2 * m) :
    globalKottwitzSignProd G =
      (-1 : ℤˣ) ^ ((∑ v : V, ((m : ℤ) - G.archNeg v)) + (G.nonQuasiSplit.card : ℤ)) := by
  have heven : Even G.rank := ⟨m, by omega⟩
  have harch : archKottwitzSignProd G = (-1 : ℤˣ) ^ (∑ v : V, ((m : ℤ) - G.archNeg v)) := by
    unfold archKottwitzSignProd
    calc
      ∏ v : V, kottwitzSignArch (G.archPos v) (G.archNeg v)
          = ∏ v : V, (-1 : ℤˣ) ^ ((m : ℤ) - G.archNeg v) :=
            Finset.prod_congr rfl fun v _ ↦ kottwitzSignArch_of_even (by rw [G.rank_eq v, h])
      _ = (-1 : ℤˣ) ^ (∑ v : V, ((m : ℤ) - G.archNeg v)) :=
            prod_zpow_neg_one_units Finset.univ _
  rw [globalKottwitzSignProd, harch, finiteKottwitzSignProd_of_even G heven,
    zpow_add, zpow_natCast]

/-- **Global Kottwitz Sign Product Theorem (Even Rank)**: for $n = 2m$,
$\prod_v e(G_v) = 1 \iff \sum_{v \mid \infty} (m - q_v) + |S| \equiv 0 \pmod 2$. -/
theorem globalKottwitzSignProd_eq_one_iff_of_even {V W : Type*} [Fintype V] [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) {m : ℕ} (h : G.rank = 2 * m) :
    globalKottwitzSignProd G = 1 ↔
      (∑ v : V, ((m : ℤ) - G.archNeg v)) + (G.nonQuasiSplit.card : ℤ) ≡ 0 [ZMOD 2] := by
  rw [globalKottwitzSignProd_of_even G h, neg_one_units_zpow_eq_one_iff,
    Int.modEq_zero_iff_dvd, even_iff_two_dvd]

/-- **Landherr Global Existence Criterion** (Landherr 1936; Kottwitz 1983; Clozel 1991):
local unitary invariants over $E / F$ assemble into a global unitary group iff every finite place
is quasi-split when $n$ is odd and Kottwitz's global product formula $\prod_v e(G_v) = 1$ holds. -/
def SatisfiesLandherrCriterion {V W : Type*} [Fintype V] [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) : Prop :=
  (Odd G.rank → G.nonQuasiSplit = ∅) ∧ globalKottwitzSignProd G = 1

/-- For odd rank $n$ and $S = \emptyset$, Landherr's global existence criterion holds
unconditionally for any totally real base field degree and any archimedean signatures. -/
theorem satisfiesLandherrCriterion_of_odd_empty {V W : Type*} [Fintype V] [DecidableEq W]
    (G : GlobalUnitaryInvariants V W) (hodd : Odd G.rank) (hS : G.nonQuasiSplit = ∅) :
    SatisfiesLandherrCriterion G :=
  ⟨fun _ ↦ hS, (globalKottwitzSignProd_of_odd G hodd).2⟩

/-- **Archimedean Sign Product for Definite Unitary Groups**: when $q_v = 0$ at all $d = |V|$ real
places, $\prod_{v \mid \infty} e(\mathrm{U}(n, 0)) = (-1)^{d \cdot \lfloor n^2 / 4 \rfloor}$. -/
theorem archKottwitzSignProd_of_isDefinite {V W : Type*} [Fintype V]
    {G : GlobalUnitaryInvariants V W} (hdef : G.IsDefinite) :
    archKottwitzSignProd G = (-1 : ℤˣ) ^ (Fintype.card V * (G.rank ^ 2 / 4)) := by
  unfold archKottwitzSignProd
  calc
    ∏ v : V, kottwitzSignArch (G.archPos v) (G.archNeg v)
        = ∏ _v : V, (-1 : ℤˣ) ^ (G.rank ^ 2 / 4) :=
          Finset.prod_congr rfl fun v _ ↦ by
            have hq : G.archNeg v = 0 := hdef v
            have hp : G.archPos v = G.rank := by
              have hr := G.rank_eq v
              omega
            rw [hp, hq, ← kottwitzSignDefinite, kottwitzSignDefinite_eq]
    _ = ((-1 : ℤˣ) ^ (G.rank ^ 2 / 4)) ^ Fintype.card V := by
          rw [Finset.prod_const, Finset.card_univ]
    _ = (-1 : ℤˣ) ^ (Fintype.card V * (G.rank ^ 2 / 4)) := by
          rw [← pow_mul, mul_comm]

/-- **Definite Unitary Parity Criterion** (Clozel 1991; Labesse 2011, §2.1): a definite unitary
group of rank $n$ over a totally real field of degree $d = |V|$ with non-quasi-split finite place
set $S$ satisfies the Landherr global existence criterion if and only if either $n$ is odd with
$S = \emptyset$, or $n = 2m$ is even with $|S| \equiv d \cdot m \pmod 2$. -/
theorem satisfiesLandherrCriterion_definite_iff {V W : Type*} [Fintype V] [DecidableEq W]
    {G : GlobalUnitaryInvariants V W} (hdef : G.IsDefinite) :
    SatisfiesLandherrCriterion G ↔
      (Odd G.rank ∧ G.nonQuasiSplit = ∅) ∨
        ∃ m : ℕ, G.rank = 2 * m ∧ G.nonQuasiSplit.card ≡ Fintype.card V * m [MOD 2] := by
  rcases Nat.even_or_odd G.rank with ⟨m, hm⟩ | hodd
  · have hrank : G.rank = 2 * m := by omega
    have hnotodd : ¬ Odd G.rank := Nat.not_odd_iff_even.mpr ⟨m, hm⟩
    have hsum : ∑ v : V, ((m : ℤ) - G.archNeg v) = (Fintype.card V * m : ℕ) := by
      calc
        ∑ v : V, ((m : ℤ) - G.archNeg v)
            = ∑ _v : V, (m : ℤ) := Finset.sum_congr rfl fun v _ ↦ by simp [hdef v]
        _ = (Fintype.card V : ℤ) * (m : ℤ) := by simp
        _ = ((Fintype.card V * m : ℕ) : ℤ) := by push_cast; rfl
    constructor
    · rintro ⟨_, hprod⟩
      right
      refine ⟨m, hrank, ?_⟩
      have hmod := (globalKottwitzSignProd_eq_one_iff_of_even G hrank).mp hprod
      rw [hsum] at hmod
      have hdvd : (2 : ℤ) ∣ ((Fintype.card V * m + G.nonQuasiSplit.card : ℕ) : ℤ) := by
        simpa [Nat.cast_add] using Int.modEq_zero_iff_dvd.mp hmod
      have _ : 2 ∣ Fintype.card V * m + G.nonQuasiSplit.card := Int.ofNat_dvd.mp hdvd
      rw [Nat.ModEq]
      omega
    · rintro (⟨ho, _⟩ | ⟨m', hm', hmod⟩)
      · exact absurd ho hnotodd
      · have hmm' : m' = m := by omega
        subst m'
        refine ⟨fun ho ↦ absurd ho hnotodd, ?_⟩
        rw [globalKottwitzSignProd_eq_one_iff_of_even G hrank, hsum, Int.modEq_zero_iff_dvd]
        have hdvdNat : 2 ∣ Fintype.card V * m + G.nonQuasiSplit.card := by
          rw [Nat.ModEq] at hmod
          omega
        simpa [Nat.cast_add] using Int.ofNat_dvd.mpr hdvdNat
  · constructor
    · rintro ⟨hS, _⟩
      exact Or.inl ⟨hodd, hS hodd⟩
    · rintro (⟨_, hS⟩ | ⟨m, hm, _⟩)
      · exact satisfiesLandherrCriterion_of_odd_empty G hodd hS
      · exact absurd ⟨m, by omega⟩ (Nat.not_even_iff_odd.mpr hodd)

/-- **Unobstructed Definite Unitary Criterion ($S = \emptyset$)**: a definite unitary group of rank
$n$ over a totally real field of degree $d = |V|$ that is quasi-split at EVERY finite place
($S = \emptyset$) exists globally iff $n$ is odd, OR $4 \mid n$, OR $2 \mid d$. -/
theorem satisfiesLandherrCriterion_definite_empty_iff {V W : Type*} [Fintype V] [DecidableEq W]
    {G : GlobalUnitaryInvariants V W} (hdef : G.IsDefinite) (hS : G.nonQuasiSplit = ∅) :
    SatisfiesLandherrCriterion G ↔ Odd G.rank ∨ 4 ∣ G.rank ∨ 2 ∣ Fintype.card V := by
  rw [satisfiesLandherrCriterion_definite_iff hdef, hS]
  simp only [Finset.card_empty, and_true]
  constructor
  · rintro (hodd | ⟨m, hrank, hmod⟩)
    · exact Or.inl hodd
    · right
      have hdvd : 2 ∣ Fintype.card V * m := Nat.dvd_of_mod_eq_zero hmod.symm
      rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hdvd with hd | hm2
      · exact Or.inr hd
      · obtain ⟨k, rfl⟩ := hm2
        exact Or.inl ⟨k, by omega⟩
  · rintro (hodd | ⟨k, h4⟩ | ⟨r, hd⟩)
    · exact Or.inl hodd
    · right
      refine ⟨2 * k, by omega, ?_⟩
      exact (Nat.modEq_zero_iff_dvd.mpr ⟨Fintype.card V * k, by ring⟩).symm
    · rcases Nat.even_or_odd G.rank with ⟨m, hm⟩ | hodd
      · right
        refine ⟨m, by omega, ?_⟩
        rw [hd]
        exact (Nat.modEq_zero_iff_dvd.mpr ⟨r * m, by ring⟩).symm
      · exact Or.inl hodd

/-- **Exact Obstruction Sharpness**: whenever $n \equiv 2 \pmod 4$ and $d = |V|$ is odd, a
definite unitary group of rank $n$ cannot be everywhere quasi-split at finite places
($\prod_v e(G_v) = -1 \ne 1$ for $S = \emptyset$); every globally existing definite unitary group
has odd $|S|$ and hence $|S| \ge 1$, while any singleton $S = \{w_0\}$ realizes the sharp minimum
$|S| = 1$. -/
theorem definite_empty_obstructed_of_mod_four_eq_two {V W : Type*} [Fintype V] [DecidableEq W]
    {n : ℕ} (hn : n % 4 = 2) (hd : Odd (Fintype.card V)) :
    globalKottwitzSignProd (GlobalUnitaryInvariants.definite V n (∅ : Finset W)) = -1 ∧
      ¬ SatisfiesLandherrCriterion (GlobalUnitaryInvariants.definite V n (∅ : Finset W)) ∧
      (∀ S : Finset W,
        SatisfiesLandherrCriterion (GlobalUnitaryInvariants.definite V n S) →
          Odd S.card ∧ 1 ≤ S.card) ∧
      (∀ w₀ : W,
        SatisfiesLandherrCriterion (GlobalUnitaryInvariants.definite V n ({w₀} : Finset W))) := by
  have hodd_m : Odd (n / 2) := ⟨n / 4, by omega⟩
  have hn_eq : n = 2 * (n / 2) := by omega
  have heven_n : Even n := ⟨n / 2, by omega⟩
  have hprod_empty :
      globalKottwitzSignProd (GlobalUnitaryInvariants.definite V n (∅ : Finset W)) = -1 := by
    rw [globalKottwitzSignProd, archKottwitzSignProd_of_isDefinite
        (GlobalUnitaryInvariants.isDefinite_definite V n ∅),
      finiteKottwitzSignProd_of_even _ (by simpa using heven_n)]
    simp only [GlobalUnitaryInvariants.definite_rank,
      GlobalUnitaryInvariants.definite_nonQuasiSplit, Finset.card_empty, pow_zero, mul_one]
    rw [neg_one_units_pow_eq_neg_one_iff]
    refine Odd.mul hd ?_
    set q := n / 4 with _hq_def
    have hq : n = 4 * q + 2 := by omega
    have hsq : n ^ 2 = 4 * (4 * q ^ 2 + 4 * q + 1) := by rw [hq]; ring
    rw [hsq, Nat.mul_div_right _ (by norm_num)]
    exact ⟨2 * q ^ 2 + 2 * q, by ring⟩
  refine ⟨hprod_empty, ?_, ?_, ?_⟩
  · intro hcrit
    have h1 := hcrit.2
    rw [hprod_empty] at h1
    exact neg_one_units_ne_one h1
  · intro S hcrit
    have hiff := (satisfiesLandherrCriterion_definite_iff
      (GlobalUnitaryInvariants.isDefinite_definite V n S)).mp hcrit
    simp only [GlobalUnitaryInvariants.definite_rank,
      GlobalUnitaryInvariants.definite_nonQuasiSplit] at hiff
    rcases hiff with ⟨hodd, _⟩ | ⟨m, hm, hmod⟩
    · exact absurd hodd (Nat.not_odd_iff_even.mpr heven_n)
    · have hm_eq : m = n / 2 := by omega
      subst hm_eq
      have hdm : Odd (Fintype.card V * (n / 2)) := hd.mul hodd_m
      obtain ⟨t, ht⟩ := hdm
      have hSodd : Odd S.card := by
        rw [Nat.ModEq, ht] at hmod
        refine ⟨S.card / 2, by omega⟩
      exact ⟨hSodd, by obtain ⟨k, hk⟩ := hSodd; omega⟩
  · intro w₀
    rw [satisfiesLandherrCriterion_definite_iff
      (GlobalUnitaryInvariants.isDefinite_definite V n {w₀})]
    simp only [GlobalUnitaryInvariants.definite_rank,
      GlobalUnitaryInvariants.definite_nonQuasiSplit, Finset.card_singleton]
    right
    refine ⟨n / 2, hn_eq, ?_⟩
    obtain ⟨t, ht⟩ := hd.mul hodd_m
    rw [ht, Nat.ModEq]
    omega

/-- Concrete $\mathrm{U}(2)$ over $\mathbb{Q}$ ($n = 2$, $d = 1$): $S = \emptyset$ is obstructed
with global sign $-1$, whereas any single non-split prime $\{w_0\}$ yields a globally existing
definite unitary group. -/
theorem u2_over_rat_obstruction_and_minimal_ramification {W : Type*} [DecidableEq W] (w₀ : W) :
    globalKottwitzSignProd (GlobalUnitaryInvariants.definite (Fin 1) 2 (∅ : Finset W)) = -1 ∧
      ¬ SatisfiesLandherrCriterion (GlobalUnitaryInvariants.definite (Fin 1) 2 (∅ : Finset W)) ∧
      SatisfiesLandherrCriterion
        (GlobalUnitaryInvariants.definite (Fin 1) 2 ({w₀} : Finset W)) := by
  have h := definite_empty_obstructed_of_mod_four_eq_two (V := Fin 1) (W := W) (n := 2)
    (by norm_num) (by simp)
  exact ⟨h.1, h.2.1, h.2.2.2 w₀⟩

/-- **CM Number Field Archimedean Sign Bridge**: for any CM number field $E$ with maximal totally
real subfield $E^+$ (`maximalRealSubfield E`) and any totally positive-definite CM-Hermitian matrix
$J \in M_n(E)$, the determinant of $J$ is totally positive at every real place $v$ of $E^+$ and the
archimedean Kottwitz sign product of the definite signature $(n, 0)$ over `InfinitePlace E⁺` equals
$(-1)^{[E^+ : \mathbb{Q}] \cdot \lfloor n^2 / 4 \rfloor}$ (trivial iff $n$ is odd, $4 \mid n$, or
$2 \mid |\mathrm{InfinitePlace}(E^+)|$). -/
theorem cmField_totallyPosDef_archKottwitzSignProd
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {W : Type*}
    {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : IsCMHermitian J)
    (hpos : ∀ τ : E →+* ℂ, (J.map τ).PosDef) (S : Finset W) :
    (∀ v : InfinitePlace (maximalRealSubfield E),
        0 < (v.embedding (cmHermitianDetReal J hJ)).re ∧
          (v.embedding (cmHermitianDetReal J hJ)).im = 0) ∧
      archKottwitzSignProd
          (GlobalUnitaryInvariants.definite (InfinitePlace (maximalRealSubfield E)) n S) =
        (-1 : ℤˣ) ^
          (Fintype.card (InfinitePlace (maximalRealSubfield E)) * (n ^ 2 / 4)) :=
  ⟨fun v ↦ det_real_embedding_pos_of_forall_posDef hJ hpos v,
    archKottwitzSignProd_of_isDefinite (GlobalUnitaryInvariants.isDefinite_definite _ n S)⟩

end GlobalKottwitzProduct

/-! ### 4. Quadratic Base-Change Unobstruction, Endoscopic Sign Ratios, and Tamagawa Consistency -/

section BaseChangeEndoscopyAndTamagawa

/-- Pullback of global unitary invariants along a real-place restriction map `π : V' → V` (for a
totally real field extension $F' / F$) with prescribed finite non-quasi-split set `S'`. -/
def baseChangeInvariants {V V' W W' : Type*} (G : GlobalUnitaryInvariants V W)
    (π : V' → V) (S' : Finset W') : GlobalUnitaryInvariants V' W' where
  rank := G.rank
  archPos v' := G.archPos (π v')
  archNeg v' := G.archNeg (π v')
  rank_eq v' := G.rank_eq (π v')
  nonQuasiSplit := S'

@[simp]
theorem baseChangeInvariants_rank {V V' W W' : Type*} (G : GlobalUnitaryInvariants V W)
    (π : V' → V) (S' : Finset W') :
    (baseChangeInvariants G π S').rank = G.rank := by
  unfold baseChangeInvariants; rfl

@[simp]
theorem baseChangeInvariants_nonQuasiSplit {V V' W W' : Type*} (G : GlobalUnitaryInvariants V W)
    (π : V' → V) (S' : Finset W') :
    (baseChangeInvariants G π S').nonQuasiSplit = S' := by
  unfold baseChangeInvariants; rfl

/-- **Constant-Fiber Base-Change Power Law**: if a totally real extension $F' / F$ splits every
real place $v \in V$ into exactly $m$ real places of $F'$ (constant fiber cardinality $m$), then
$\prod_{v' \mid \infty} e(G_{F', v'}) = \bigl(\prod_{v \mid \infty} e(G_{F, v})\bigr)^m$. -/
theorem archKottwitzSignProd_baseChange_of_fiberCard {V V' W W' : Type*}
    [Fintype V] [Fintype V'] [DecidableEq V] (G : GlobalUnitaryInvariants V W)
    (π : V' → V) (S' : Finset W') {m : ℕ}
    (hfib : ∀ v : V, (Finset.univ.filter fun v' : V' ↦ π v' = v).card = m) :
    archKottwitzSignProd (baseChangeInvariants G π S') = (archKottwitzSignProd G) ^ m := by
  unfold archKottwitzSignProd baseChangeInvariants
  dsimp only
  have hmaps : ∀ v' ∈ (Finset.univ : Finset V'), π v' ∈ (Finset.univ : Finset V) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.prod_fiberwise_of_maps_to hmaps
      (fun v' ↦ kottwitzSignArch (G.archPos (π v')) (G.archNeg (π v'))),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  calc
    ∏ v' ∈ Finset.univ.filter (fun v' : V' ↦ π v' = v),
        kottwitzSignArch (G.archPos (π v')) (G.archNeg (π v'))
        = ∏ _v' ∈ Finset.univ.filter (fun v' : V' ↦ π v' = v),
            kottwitzSignArch (G.archPos v) (G.archNeg v) :=
          Finset.prod_congr rfl fun v' hv' ↦ by
            have heq : π v' = v := (Finset.mem_filter.mp hv').2
            rw [heq]
    _ = kottwitzSignArch (G.archPos v) (G.archNeg v) ^ m := by
          rw [Finset.prod_const, hfib v]

/-- **Labesse Even-Degree Extension Unobstruction Theorem** (Labesse 2011, §2.1): lifting ANY
global unitary invariant specification (arbitrary rank and arbitrary archimedean signatures) along
a totally real extension $F' / F$ of even degree $[F' : F] = 2 r$ annihilates the archimedean
Kottwitz sign product and yields an unobstructed global unitary group with $S' = \emptyset$
(quasi-split at EVERY finite place of $F'$). -/
theorem archKottwitzSignProd_baseChange_even_fiber {V V' W W' : Type*}
    [Finite V] [Fintype V'] [DecidableEq V] [DecidableEq W']
    (G : GlobalUnitaryInvariants V W) (π : V' → V) {r : ℕ}
    (hfib : ∀ v : V, (Finset.univ.filter fun v' : V' ↦ π v' = v).card = 2 * r) :
    archKottwitzSignProd (baseChangeInvariants G π (∅ : Finset W')) = 1 ∧
      globalKottwitzSignProd (baseChangeInvariants G π (∅ : Finset W')) = 1 ∧
      SatisfiesLandherrCriterion (baseChangeInvariants G π (∅ : Finset W')) := by
  have := Fintype.ofFinite V
  have harch : archKottwitzSignProd (baseChangeInvariants G π (∅ : Finset W')) = 1 := by
    rw [archKottwitzSignProd_baseChange_of_fiberCard G π ∅ hfib, pow_mul, units_int_sq, one_pow]
  have hfin : finiteKottwitzSignProd (baseChangeInvariants G π (∅ : Finset W')) = 1 := by
    simp [finiteKottwitzSignProd]
  have hglob : globalKottwitzSignProd (baseChangeInvariants G π (∅ : Finset W')) = 1 := by
    rw [globalKottwitzSignProd, harch, hfin, mul_one]
  exact ⟨harch, hglob, ⟨fun _ ↦ rfl, hglob⟩⟩

/-- **Labesse Quadratic / Even-Degree Base Change for Definite Unitary Groups**: multiplying the
real-place degree $d \mapsto 2 r d$ via a totally real extension of degree $2 r$ (modeled by
`V × Fin (2 * r)` or any real-place set `V'` with `|V'| = 2 r |V|`) makes
$\prod_{w \mid \infty} e(\mathrm{U}(n, 0)) = +1$ for EVERY rank $n$ and permits $S' = \emptyset$. -/
theorem labesse_even_degree_baseChange_definite_unobstructed {V V' W' : Type*}
    [Fintype V] [Fintype V'] [DecidableEq W'] (n r : ℕ)
    (hcard : Fintype.card V' = 2 * r * Fintype.card V) :
    archKottwitzSignProd (GlobalUnitaryInvariants.definite V' n (∅ : Finset W')) = 1 ∧
      globalKottwitzSignProd (GlobalUnitaryInvariants.definite V' n (∅ : Finset W')) = 1 ∧
      SatisfiesLandherrCriterion (GlobalUnitaryInvariants.definite V' n (∅ : Finset W')) := by
  have harch :
      archKottwitzSignProd (GlobalUnitaryInvariants.definite V' n (∅ : Finset W')) = 1 := by
    rw [archKottwitzSignProd_of_isDefinite (GlobalUnitaryInvariants.isDefinite_definite V' n ∅),
      GlobalUnitaryInvariants.definite_rank, hcard, neg_one_units_pow_eq_one_iff]
    exact ⟨r * Fintype.card V * (n ^ 2 / 4), by ring⟩
  have hfin :
      finiteKottwitzSignProd (GlobalUnitaryInvariants.definite V' n (∅ : Finset W')) = 1 := by
    simp [finiteKottwitzSignProd]
  have hglob :
      globalKottwitzSignProd (GlobalUnitaryInvariants.definite V' n (∅ : Finset W')) = 1 := by
    rw [globalKottwitzSignProd, harch, hfin, mul_one]
  exact ⟨harch, hglob, ⟨fun _ ↦ rfl, hglob⟩⟩

/-- **Odd-Degree Base-Change Sharpness**: a totally real extension of odd degree $2 r + 1$
preserves the archimedean Kottwitz sign product verbatim, so it cannot resolve the $S = \emptyset$
obstruction when $n \equiv 2 \pmod 4$ and $d$ is odd. -/
theorem odd_degree_baseChange_preserves_archKottwitzSignProd {V V' W W' : Type*}
    [Fintype V] [Fintype V'] [DecidableEq V] (G : GlobalUnitaryInvariants V W)
    (π : V' → V) (S' : Finset W') {r : ℕ}
    (hfib : ∀ v : V, (Finset.univ.filter fun v' : V' ↦ π v' = v).card = 2 * r + 1) :
    archKottwitzSignProd (baseChangeInvariants G π S') = archKottwitzSignProd G := by
  rw [archKottwitzSignProd_baseChange_of_fiberCard G π S' hfib,
    pow_succ, pow_mul, units_int_sq, one_pow, one_mul]

/-- **Elliptic Endoscopic Definite Archimedean Sign Ratio**: for the elliptic endoscopic group
$H = \mathrm{U}(n_1) \times \mathrm{U}(n_2) \hookrightarrow G = \mathrm{U}(n_1 + n_2)$, the
definite archimedean Kottwitz sign ratio
$e(\mathrm{U}(n_1 + n_2, 0)) / (e(\mathrm{U}(n_1, 0)) e(\mathrm{U}(n_2, 0))) \in \mathbb{Z}^\times$.
-/
def endoscopicDefiniteSignRatio (n₁ n₂ : ℕ) : ℤˣ :=
  kottwitzSignDefinite (n₁ + n₂) / (kottwitzSignDefinite n₁ * kottwitzSignDefinite n₂)

/-- Superadditivity of the quasi-split symmetric-space half-dimension:
$\lfloor n_1^2 / 4 \rfloor + \lfloor n_2^2 / 4 \rfloor \le \lfloor (n_1 + n_2)^2 / 4 \rfloor$. -/
theorem quasiSplitUnitaryHalfDim_add_ge (n₁ n₂ : ℕ) :
    quasiSplitUnitaryHalfDim n₁ + quasiSplitUnitaryHalfDim n₂ ≤
      quasiSplitUnitaryHalfDim (n₁ + n₂) := by
  unfold quasiSplitUnitaryHalfDim
  have h1 : 4 * (n₁ ^ 2 / 4) ≤ n₁ ^ 2 := Nat.mul_div_le (n₁ ^ 2) 4
  have h2 : 4 * (n₂ ^ 2 / 4) ≤ n₂ ^ 2 := Nat.mul_div_le (n₂ ^ 2) 4
  have hsq : n₁ ^ 2 + n₂ ^ 2 ≤ (n₁ + n₂) ^ 2 := by rw [add_sq]; omega
  exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)

/-- Exact exponent formula for the elliptic endoscopic definite sign ratio:
$e(\mathrm{U}(n_1 + n_2, 0)) / (e(\mathrm{U}(n_1, 0))\,e(\mathrm{U}(n_2, 0)))$ equals
$(-1)^{\lfloor (n_1 + n_2)^2 / 4 \rfloor - \lfloor n_1^2 / 4 \rfloor - \lfloor n_2^2 / 4 \rfloor}$.
-/
theorem endoscopicDefiniteSignRatio_eq_neg_one_pow (n₁ n₂ : ℕ) :
    endoscopicDefiniteSignRatio n₁ n₂ =
      (-1 : ℤˣ) ^
        (quasiSplitUnitaryHalfDim (n₁ + n₂) -
          quasiSplitUnitaryHalfDim n₁ - quasiSplitUnitaryHalfDim n₂) := by
  have hle := quasiSplitUnitaryHalfDim_add_ge n₁ n₂
  set a := quasiSplitUnitaryHalfDim (n₁ + n₂)
  set b := quasiSplitUnitaryHalfDim n₁
  set c := quasiSplitUnitaryHalfDim n₂
  have hsplit : a = (a - b - c) + b + c := by omega
  unfold endoscopicDefiniteSignRatio
  rw [kottwitzSignDefinite_eq, kottwitzSignDefinite_eq, kottwitzSignDefinite_eq]
  change (-1 : ℤˣ) ^ a / ((-1 : ℤˣ) ^ b * (-1 : ℤˣ) ^ c) = (-1 : ℤˣ) ^ (a - b - c)
  conv_lhs => rw [hsplit]
  rw [pow_add, pow_add, mul_assoc, mul_div_cancel_right]

theorem endoscopicDefiniteSignRatio_comm (n₁ n₂ : ℕ) :
    endoscopicDefiniteSignRatio n₁ n₂ = endoscopicDefiniteSignRatio n₂ n₁ := by
  unfold endoscopicDefiniteSignRatio
  rw [add_comm, mul_comm (kottwitzSignDefinite n₁)]

/-- Periodicity mod $4$ in both ranks of `endoscopicDefiniteSignRatio`. -/
theorem endoscopicDefiniteSignRatio_mod_four (n₁ n₂ : ℕ) :
    endoscopicDefiniteSignRatio n₁ n₂ = endoscopicDefiniteSignRatio (n₁ % 4) (n₂ % 4) := by
  unfold endoscopicDefiniteSignRatio
  rw [kottwitzSignDefinite_mod_four (n₁ + n₂), kottwitzSignDefinite_mod_four n₁,
    kottwitzSignDefinite_mod_four n₂, kottwitzSignDefinite_mod_four (n₁ % 4 + n₂ % 4),
    Nat.add_mod]

/-- Whenever $4 \mid n_1$ or $4 \mid n_2$, the endoscopic definite sign ratio is trivial ($+1$). -/
theorem endoscopicDefiniteSignRatio_of_four_dvd {n₁ n₂ : ℕ} (h : 4 ∣ n₁ ∨ 4 ∣ n₂) :
    endoscopicDefiniteSignRatio n₁ n₂ = 1 := by
  rw [endoscopicDefiniteSignRatio_mod_four]
  rcases h with h1 | h2
  · rw [Nat.dvd_iff_mod_eq_zero.mp h1]
    simp [endoscopicDefiniteSignRatio]
  · rw [Nat.dvd_iff_mod_eq_zero.mp h2]
    simp [endoscopicDefiniteSignRatio]

/-- **Complete 16-Case Parity Classification of Endoscopic Definite Sign Ratios**: across all $16$
residue pairs $(n_1 \bmod 4, n_2 \bmod 4)$, the definite sign ratio
$e(\mathrm{U}(n_1 + n_2, 0)) / (e(\mathrm{U}(n_1, 0))\,e(\mathrm{U}(n_2, 0)))$ equals $-1$
precisely on the $6$ pairs $(1, 1), (3, 3)$ (odd ranks summing to $2 \bmod 4$) and
$(1, 2), (2, 1), (2, 3), (3, 2)$ (one rank $\equiv 2 \bmod 4$ and one odd), and equals $+1$ on the
remaining $10$ pairs (divisible by $4$, or $(1, 3), (3, 1), (2, 2)$ summing to $0 \bmod 4$). -/
theorem endoscopicDefiniteSignRatio_eq_neg_one_iff (n₁ n₂ : ℕ) :
    endoscopicDefiniteSignRatio n₁ n₂ = -1 ↔
      (n₁ % 4 = 1 ∧ n₂ % 4 = 1) ∨ (n₁ % 4 = 3 ∧ n₂ % 4 = 3) ∨
        (n₁ % 4 = 2 ∧ n₂ % 2 = 1) ∨ (n₁ % 2 = 1 ∧ n₂ % 4 = 2) := by
  rw [endoscopicDefiniteSignRatio_mod_four]
  have h1lt : n₁ % 4 < 4 := Nat.mod_lt n₁ (by norm_num)
  have h2lt : n₂ % 4 < 4 := Nat.mod_lt n₂ (by norm_num)
  have hm1 : n₁ % 2 = (n₁ % 4) % 2 := by omega
  have hm2 : n₂ % 2 = (n₂ % 4) % 2 := by omega
  rw [hm1, hm2]
  interval_cases n₁ % 4 <;> interval_cases n₂ % 4 <;>
    simp [endoscopicDefiniteSignRatio, kottwitzSignDefinite_eq, neg_one_units_ne_one.symm]

/-- Concrete low-rank evaluations of the endoscopic sign ratio:
$\mathrm{U}(1) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(2)$ and
$\mathrm{U}(1) \times \mathrm{U}(2) \hookrightarrow \mathrm{U}(3)$ carry sign ratio $-1$, whereas
$\mathrm{U}(1) \times \mathrm{U}(3) \hookrightarrow \mathrm{U}(4)$ and
$\mathrm{U}(2) \times \mathrm{U}(2) \hookrightarrow \mathrm{U}(4)$ carry sign ratio $+1$. -/
theorem endoscopicDefiniteSignRatio_low_rank_values :
    endoscopicDefiniteSignRatio 1 1 = -1 ∧
      endoscopicDefiniteSignRatio 1 2 = -1 ∧
      endoscopicDefiniteSignRatio 1 3 = 1 ∧
      endoscopicDefiniteSignRatio 2 2 = 1 ∧
      endoscopicDefiniteSignRatio 3 3 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [endoscopicDefiniteSignRatio, kottwitzSignDefinite_eq]

/-- **Global Endoscopic Sign Ratio Compatibility**: whenever an ambient unitary group $G$ and an
elliptic endoscopic product $H = H_1 \times H_2$ all satisfy Kottwitz's global sign product
formula, the product over all places (archimedean and finite) of the local sign ratios
$e(G_v) / (e(H_{1, v})\,e(H_{2, v}))$ equals $+1$. -/
theorem global_endoscopic_sign_ratio_prod_eq_one {V W : Type*} [Fintype V] [DecidableEq W]
    (G H₁ H₂ : GlobalUnitaryInvariants V W) {T : Finset W}
    (hG : G.nonQuasiSplit ⊆ T) (hH₁ : H₁.nonQuasiSplit ⊆ T) (hH₂ : H₂.nonQuasiSplit ⊆ T)
    (heG : globalKottwitzSignProd G = 1) (heH₁ : globalKottwitzSignProd H₁ = 1)
    (heH₂ : globalKottwitzSignProd H₂ = 1) :
    (∏ v : V,
        kottwitzSignArch (G.archPos v) (G.archNeg v) /
          (kottwitzSignArch (H₁.archPos v) (H₁.archNeg v) *
            kottwitzSignArch (H₂.archPos v) (H₂.archNeg v))) *
      (∏ w ∈ T,
        finiteKottwitzSignAt G w /
          (finiteKottwitzSignAt H₁ w * finiteKottwitzSignAt H₂ w)) = 1 := by
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [prod_finiteKottwitzSignAt_eq_of_subset G hG, prod_finiteKottwitzSignAt_eq_of_subset H₁ hH₁,
    prod_finiteKottwitzSignAt_eq_of_subset H₂ hH₂]
  have h1 : archKottwitzSignProd G * finiteKottwitzSignProd G = 1 := heG
  have h2 : archKottwitzSignProd H₁ * finiteKottwitzSignProd H₁ = 1 := heH₁
  have h3 : archKottwitzSignProd H₂ * finiteKottwitzSignProd H₂ = 1 := heH₂
  change (archKottwitzSignProd G / (archKottwitzSignProd H₁ * archKottwitzSignProd H₂)) *
    (finiteKottwitzSignProd G / (finiteKottwitzSignProd H₁ * finiteKottwitzSignProd H₂)) = 1
  rw [div_mul_div_comm, h1, mul_mul_mul_comm, h2, h3, mul_one, div_one]

/-- Multiplicative Haar/Tamagawa or transfer-factor sign rescaling $c \mapsto e \cdot c$ by a
Kottwitz sign $e \in \mathbb{Z}^\times$ in any commutative ring $R$. -/
def kottwitzRescale {R : Type*} [CommRing R] (e : ℤˣ) (c : R) : R :=
  ((e : ℤ) : R) * c

@[simp] theorem kottwitzRescale_one {R : Type*} [CommRing R] (c : R) :
    kottwitzRescale 1 c = c := by simp [kottwitzRescale]

@[simp] theorem kottwitzRescale_neg_one {R : Type*} [CommRing R] (c : R) :
    kottwitzRescale (-1) c = -c := by simp [kottwitzRescale]

theorem kottwitzRescale_mul {R : Type*} [CommRing R] (e₁ e₂ : ℤˣ) (c : R) :
    kottwitzRescale e₁ (kottwitzRescale e₂ c) = kottwitzRescale (e₁ * e₂) c := by
  unfold kottwitzRescale; rw [Units.val_mul, Int.cast_mul, mul_assoc]

@[simp] theorem kottwitzRescale_self {R : Type*} [CommRing R] (e : ℤˣ) (c : R) :
    kottwitzRescale e (kottwitzRescale e c) = c := by
  rw [kottwitzRescale_mul, ← sq, units_int_sq, kottwitzRescale_one]

/-- Multiplicativity of Kottwitz sign rescaling across products. -/
theorem kottwitzRescale_mul_kottwitzRescale {R : Type*} [CommRing R]
    (e₁ e₂ : ℤˣ) (c₁ c₂ : R) :
    kottwitzRescale e₁ c₁ * kottwitzRescale e₂ c₂ = kottwitzRescale (e₁ * e₂) (c₁ * c₂) := by
  unfold kottwitzRescale; rw [Units.val_mul, Int.cast_mul]; ring

/-- **Product Rule for Kottwitz Sign Rescaling**: rescaling every local factor $c_i$ by a sign
$e_i \in \mathbb{Z}^\times$ multiplies the product by $\prod_i e_i$. -/
theorem prod_kottwitzRescale {ι R : Type*} [CommRing R] (s : Finset ι) (e : ι → ℤˣ) (c : ι → R) :
    ∏ i ∈ s, kottwitzRescale (e i) (c i) = kottwitzRescale (∏ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
      kottwitzRescale_mul_kottwitzRescale]

/-- **Tamagawa Measure Sign Invariance**: whenever $\prod_{i \in s} e_i = 1$, rescaling local
Haar/Tamagawa factors $c_i \mapsto e_i c_i$ preserves the global product $\prod_i c_i$. -/
theorem prod_kottwitzRescale_eq_of_prod_eq_one {ι R : Type*} [CommRing R] (s : Finset ι)
    {e : ι → ℤˣ} (he : ∏ i ∈ s, e i = 1) (c : ι → R) :
    ∏ i ∈ s, kottwitzRescale (e i) (c i) = ∏ i ∈ s, c i := by
  rw [prod_kottwitzRescale, he, kottwitzRescale_one]

/-- **Adelic Archimedean-and-Finite Kottwitz Sign Rescaling Identity**: rescaling every local
factor (archimedean and finite over $T \supseteq S$) by $e(G_v)$ multiplies the adelic product by
$\prod_v e(G_v)$, leaving it invariant whenever $\prod_v e(G_v) = 1$. -/
theorem adelic_kottwitzRescale_prod_eq {V W R : Type*} [Fintype V] [DecidableEq W] [CommRing R]
    (G : GlobalUnitaryInvariants V W) {T : Finset W} (hST : G.nonQuasiSplit ⊆ T)
    (cInf : V → R) (cFin : W → R) :
    (∏ v : V, kottwitzRescale (kottwitzSignArch (G.archPos v) (G.archNeg v)) (cInf v)) *
      (∏ w ∈ T, kottwitzRescale (finiteKottwitzSignAt G w) (cFin w)) =
        kottwitzRescale (globalKottwitzSignProd G) ((∏ v : V, cInf v) * (∏ w ∈ T, cFin w)) := by
  rw [prod_kottwitzRescale, prod_kottwitzRescale, prod_finiteKottwitzSignAt_eq_of_subset G hST,
    kottwitzRescale_mul_kottwitzRescale]
  rfl

/-- **Global Twisted Trace Identity Invariance under Kottwitz Sign Rescaling**: modifying every
local archimedean and finite orbital/transfer factor by $e(G_v)$ leaves every finite global
factorizable trace sum $\sum_\gamma a(\gamma) \prod_v O_v(\gamma)$ unchanged whenever
$\prod_v e(G_v) = 1$. -/
theorem global_twisted_trace_invariant_under_kottwitzRescale {α V W R : Type*}
    [Fintype V] [DecidableEq W] [CommRing R] (G : GlobalUnitaryInvariants V W) {T : Finset W}
    (hST : G.nonQuasiSplit ⊆ T) (heG : globalKottwitzSignProd G = 1)
    (Γ : Finset α) (a : α → R) (OInf : α → V → R) (OFin : α → W → R) :
    ∑ γ ∈ Γ, a γ *
        ((∏ v : V, kottwitzRescale (kottwitzSignArch (G.archPos v) (G.archNeg v)) (OInf γ v)) *
          (∏ w ∈ T, kottwitzRescale (finiteKottwitzSignAt G w) (OFin γ w))) =
      ∑ γ ∈ Γ, a γ * ((∏ v : V, OInf γ v) * (∏ w ∈ T, OFin γ w)) := by
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [adelic_kottwitzRescale_prod_eq G hST (OInf γ) (OFin γ), heG, kottwitzRescale_one]

/-- **Global Endoscopic Transfer Sign-Ratio Invariance**: rescaling local endoscopic transfer
factors by the Kottwitz sign ratio $e(G_v) / (e(H_{1, v})\,e(H_{2, v}))$ preserves every global
factorizable endoscopic trace sum whenever $G, H_1, H_2$ all satisfy Kottwitz's product formula. -/
theorem global_endoscopic_trace_invariant_under_signRatio {α V W R : Type*}
    [Fintype V] [DecidableEq W] [CommRing R] (G H₁ H₂ : GlobalUnitaryInvariants V W)
    {T : Finset W} (hG : G.nonQuasiSplit ⊆ T) (hH₁ : H₁.nonQuasiSplit ⊆ T)
    (hH₂ : H₂.nonQuasiSplit ⊆ T) (heG : globalKottwitzSignProd G = 1)
    (heH₁ : globalKottwitzSignProd H₁ = 1) (heH₂ : globalKottwitzSignProd H₂ = 1)
    (Γ : Finset α) (a : α → R) (OInf : α → V → R) (OFin : α → W → R) :
    ∑ γ ∈ Γ, a γ *
        ((∏ v : V, kottwitzRescale
            (kottwitzSignArch (G.archPos v) (G.archNeg v) /
              (kottwitzSignArch (H₁.archPos v) (H₁.archNeg v) *
                kottwitzSignArch (H₂.archPos v) (H₂.archNeg v))) (OInf γ v)) *
          (∏ w ∈ T, kottwitzRescale
            (finiteKottwitzSignAt G w /
              (finiteKottwitzSignAt H₁ w * finiteKottwitzSignAt H₂ w)) (OFin γ w))) =
      ∑ γ ∈ Γ, a γ * ((∏ v : V, OInf γ v) * (∏ w ∈ T, OFin γ w)) := by
  have hratio := global_endoscopic_sign_ratio_prod_eq_one G H₁ H₂ hG hH₁ hH₂ heG heH₁ heH₂
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [prod_kottwitzRescale, prod_kottwitzRescale, kottwitzRescale_mul_kottwitzRescale,
    hratio, kottwitzRescale_one]

/-- **Sharpness Witness for Obstructed Sign Rescaling**: when Kottwitz's global product formula
fails (e.g., definite $\mathrm{U}(2)$ over $\mathbb{Q}$ with $S = \emptyset$), local sign
rescaling negates the unit adelic product ($-1 \ne 1$). -/
theorem kottwitzRescale_sharpness_u2_rat_empty :
    let G := GlobalUnitaryInvariants.definite (Fin 1) 2 (∅ : Finset ℕ)
    (∏ v : Fin 1, kottwitzRescale (kottwitzSignArch (G.archPos v) (G.archNeg v)) (1 : ℤ)) *
      (∏ w ∈ (∅ : Finset ℕ), kottwitzRescale (finiteKottwitzSignAt G w) (1 : ℤ)) = -1 := by
  intro G
  have h := adelic_kottwitzRescale_prod_eq G (T := (∅ : Finset ℕ)) (by simp [G])
    (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ))
  have hneg := (u2_over_rat_obstruction_and_minimal_ramification (0 : ℕ)).1
  simpa [G, hneg] using h

end BaseChangeEndoscopyAndTamagawa

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
