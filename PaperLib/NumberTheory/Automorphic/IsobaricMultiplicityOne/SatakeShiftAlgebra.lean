/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Isobaric Satake Inverse $L$-Polynomials, Multiset Rigidity, and Test-Pairing Transfer

Algebraic and complex-analytic properties of shifted single-block and isobaric Satake inverse
$L$-polynomials following Jacquet and Shalika (1981, §1.1–§2.2) and Langlands (1979):
* **Shifted local and isobaric Satake inverse $L$-polynomials**: `satakeLinearPoly`,
  `shiftedBlockInvPoly`, `isobaricSatakeInvPoly`, twisted eigenvalue multisets
  `shiftedBlockEigenMultiset` and `isobaricTwistedEigenMultiset`, constant-term normalization,
  formal power series invertibility in `PowerSeries ℂ`, Weyl and block permutation invariance,
  `Fin.addCases` direct-sum multiplicativity, and evaluation at $X = q^{-s}$ for $q > 0$;
* **Reciprocal-root multiset rigidity and test-pairing transfer**: elementary multiset rigidity
  `satakeLinearPoly_eq_iff_of_forall_ne_zero` over arbitrary fields, exact twisted eigenvalue
  multiset equality `isobaricTwistedEigenMultiset_eq_of_isobaricSatakeInvPoly_eq`, total rank
  equality `sum_ranks_eq_of_isobaricSatakeInvPoly_eq`, and universal local Rankin–Selberg transfer
  `prod_rankinSelbergFactor_eq_of_isobaricSatakeInvPoly_eq` against conjugated test families;
* **Global outside-finite-$S$ enlargement and concrete witnesses**: finite exceptional-set union
  transfer `localRankinSelbergEulerFactor_eq_of_notMem_enlarged` and partial Euler product equality
  `prod_localRankinSelbergEulerFactor_eq_of_disjoint`, a concrete shifted rank-$3$ witness
  ($\mathrm{GL}_2 \boxplus \mathrm{GL}_1$ versus $\mathrm{GL}_1 \boxplus \mathrm{GL}_2$), and a
  sharpness counterexample showing that nonvanishing of Satake parameters is strictly required.

## Main declarations

- `IsobaricMultiplicityOne.SatakeShift.satakeLinearPoly`,
  `IsobaricMultiplicityOne.SatakeShift.shiftedBlockInvPoly`,
  `IsobaricMultiplicityOne.SatakeShift.isobaricSatakeInvPoly`
- `IsobaricMultiplicityOne.SatakeShift.shiftedBlockEigenMultiset`,
  `IsobaricMultiplicityOne.SatakeShift.isobaricTwistedEigenMultiset`,
  `IsobaricMultiplicityOne.SatakeShift.isobaricDirectSumEigen`
- `IsobaricMultiplicityOne.SatakeShift.isUnit_coe_powerSeries_isobaricSatakeInvPoly`,
  `IsobaricMultiplicityOne.SatakeShift.isobaricSatakeInvPoly_blockPerm`,
  `IsobaricMultiplicityOne.SatakeShift.isobaricSatakeInvPoly_weylPerm`,
  `IsobaricMultiplicityOne.SatakeShift.isobaricSatakeInvPoly_addCases`,
  `IsobaricMultiplicityOne.SatakeShift.inv_eval_isobaricSatakeInvPoly_cpow_neg`
- `IsobaricMultiplicityOne.SatakeShift.satakeLinearPoly_eq_iff_of_forall_ne_zero`,
  `IsobaricMultiplicityOne.SatakeShift.isobaricTwistedEigenMultiset_eq_of_isobaricSatakeInvPoly_eq`,
  `IsobaricMultiplicityOne.SatakeShift.sum_ranks_eq_of_isobaricSatakeInvPoly_eq`,
  `IsobaricMultiplicityOne.SatakeShift.prod_rankinSelbergFactor_eq_of_isobaricSatakeInvPoly_eq`
- `IsobaricMultiplicityOne.SatakeShift.localRankinSelbergEulerFactor_eq_of_notMem_enlarged`,
  `IsobaricMultiplicityOne.SatakeShift.prod_localRankinSelbergEulerFactor_eq_of_disjoint`,
  `IsobaricMultiplicityOne.SatakeShift.sum_ranks_eq_of_agree_outside_finset`
- `IsobaricMultiplicityOne.SatakeShift.isobaricSatakeInvPoly_rank3Left_eq_rank3Right`,
  `IsobaricMultiplicityOne.SatakeShift.exists_ne_multiset_satakeLinearPoly_eq`
-/

public section

namespace PaperLib.IsobaricMultiplicityOne.SatakeShift

/-! ### 1. Shifted Local and Isobaric Satake Inverse $L$-Polynomials -/

/-- Linear inverse $L$-polynomial $\prod_{c \in M} (1 - c X) \in R[X]$ attached to a finite
multiset $M$ over a commutative ring $R$. -/
@[expose]
noncomputable def satakeLinearPoly {R : Type*} [CommRing R] (M : Multiset R) : Polynomial R :=
  (M.map fun c ↦ 1 - Polynomial.C c * Polynomial.X).prod

/-- Unfolding formula for `satakeLinearPoly`. -/
lemma satakeLinearPoly_def {R : Type*} [CommRing R] (M : Multiset R) :
    satakeLinearPoly M = (M.map fun c ↦ 1 - Polynomial.C c * Polynomial.X).prod := rfl

/-- Shifted single-block Satake inverse $L$-polynomial
$\prod_{a=0}^{n-1} (1 - \alpha_a q^{-u} X) \in \mathbb{C}[X]$. -/
@[expose]
noncomputable def shiftedBlockInvPoly (q : ℝ) (shift : ℂ) {n : ℕ}
    (α : Fin n → ℂ) : Polynomial ℂ :=
  ∏ a : Fin n, (1 - Polynomial.C (α a * (q : ℂ) ^ (-shift)) * Polynomial.X)

/-- Unfolding formula for `shiftedBlockInvPoly`. -/
lemma shiftedBlockInvPoly_def (q : ℝ) (shift : ℂ) {n : ℕ} (α : Fin n → ℂ) :
    shiftedBlockInvPoly q shift α =
      ∏ a : Fin n, (1 - Polynomial.C (α a * (q : ℂ) ^ (-shift)) * Polynomial.X) := rfl

/-- Isobaric Satake inverse $L$-polynomial
$\prod_{i=0}^{r-1} \prod_{a=0}^{n_i - 1} (1 - \alpha_{i, a} q^{-u_i} X) \in \mathbb{C}[X]$. -/
@[expose]
noncomputable def isobaricSatakeInvPoly (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) : Polynomial ℂ :=
  ∏ i : Fin r, shiftedBlockInvPoly q (shifts i) (α i)

/-- Unfolding formula for `isobaricSatakeInvPoly`. -/
lemma isobaricSatakeInvPoly_def (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) :
    isobaricSatakeInvPoly q ranks α shifts =
      ∏ i : Fin r, shiftedBlockInvPoly q (shifts i) (α i) := rfl

/-- The linear inverse $L$-polynomial of the empty multiset is $1$. -/
@[simp]
theorem satakeLinearPoly_zero {R : Type*} [CommRing R] :
    satakeLinearPoly (0 : Multiset R) = 1 := by
  simp [satakeLinearPoly]

/-- Prepending an element $c$ multiplies `satakeLinearPoly` by $1 - c X$. -/
@[simp]
theorem satakeLinearPoly_cons {R : Type*} [CommRing R] (c : R) (M : Multiset R) :
    satakeLinearPoly (c ::ₘ M) = (1 - Polynomial.C c * Polynomial.X) * satakeLinearPoly M := by
  simp [satakeLinearPoly]

/-- Singleton formula $P_{\{c\}}(X) = 1 - c X$. -/
theorem satakeLinearPoly_singleton {R : Type*} [CommRing R] (c : R) :
    satakeLinearPoly ({c} : Multiset R) = 1 - Polynomial.C c * Polynomial.X := by
  simp [satakeLinearPoly]

/-- Multiset sum maps to polynomial product under `satakeLinearPoly`. -/
theorem satakeLinearPoly_add {R : Type*} [CommRing R] (M₁ M₂ : Multiset R) :
    satakeLinearPoly (M₁ + M₂) = satakeLinearPoly M₁ * satakeLinearPoly M₂ := by
  simp [satakeLinearPoly, Multiset.map_add, Multiset.prod_add]

/-- Point evaluation formula $P_M(x) = \prod_{c \in M} (1 - c x)$. -/
theorem eval_satakeLinearPoly {R : Type*} [CommRing R] (M : Multiset R) (x : R) :
    (satakeLinearPoly M).eval x = (M.map fun c ↦ 1 - c * x).prod := by
  rw [satakeLinearPoly_def, Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun c _ ↦ ?_
  simp

private lemma satakeLinearPoly_multiset_sum {R : Type*} [CommRing R]
    (L : Multiset (Multiset R)) :
    satakeLinearPoly L.sum = (L.map satakeLinearPoly).prod := by
  induction L using Multiset.induction_on with
  | empty =>
    simp
  | @cons M L' ih =>
    rw [Multiset.sum_cons, satakeLinearPoly_add, Multiset.map_cons, Multiset.prod_cons, ih]

/-- Multiset of twisted eigenvalues $\{\!\{\alpha_a q^{-u} : a \in \mathrm{Fin}\,n\}\!\}$ of a
single shifted Satake block. -/
@[expose]
noncomputable def shiftedBlockEigenMultiset (q : ℝ) (shift : ℂ) {n : ℕ}
    (α : Fin n → ℂ) : Multiset ℂ :=
  (Finset.univ : Finset (Fin n)).val.map fun a ↦ α a * (q : ℂ) ^ (-shift)

/-- Unfolding formula for `shiftedBlockEigenMultiset`. -/
lemma shiftedBlockEigenMultiset_def (q : ℝ) (shift : ℂ) {n : ℕ} (α : Fin n → ℂ) :
    shiftedBlockEigenMultiset q shift α =
      (Finset.univ : Finset (Fin n)).val.map fun a ↦ α a * (q : ℂ) ^ (-shift) := rfl

/-- Combined multiset of twisted Satake eigenvalues
$\sum_{i=0}^{r-1} \{\!\{\alpha_{i, a} q^{-u_i} : a \in \mathrm{Fin}\,n_i\}\!\}$ of an isobaric
configuration. -/
@[expose]
noncomputable def isobaricTwistedEigenMultiset (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) : Multiset ℂ :=
  ∑ i : Fin r, shiftedBlockEigenMultiset q (shifts i) (α i)

/-- Unfolding formula for `isobaricTwistedEigenMultiset`. -/
lemma isobaricTwistedEigenMultiset_def (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) :
    isobaricTwistedEigenMultiset q ranks α shifts =
      ∑ i : Fin r, shiftedBlockEigenMultiset q (shifts i) (α i) := rfl

/-- Cardinality of `shiftedBlockEigenMultiset` equals the block rank $n$. -/
@[simp]
theorem card_shiftedBlockEigenMultiset (q : ℝ) (shift : ℂ) {n : ℕ} (α : Fin n → ℂ) :
    (shiftedBlockEigenMultiset q shift α).card = n := by
  simp [shiftedBlockEigenMultiset]

/-- Cardinality of `isobaricTwistedEigenMultiset` equals the total rank $\sum_i n_i$. -/
@[simp]
theorem card_isobaricTwistedEigenMultiset (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) :
    (isobaricTwistedEigenMultiset q ranks α shifts).card = ∑ i : Fin r, ranks i := by
  rw [isobaricTwistedEigenMultiset_def, Multiset.card_sum]
  simp

/-- Explicit membership characterization for `isobaricTwistedEigenMultiset`. -/
theorem mem_isobaricTwistedEigenMultiset_iff (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) (γ : ℂ) :
    γ ∈ isobaricTwistedEigenMultiset q ranks α shifts ↔
      ∃ (i : Fin r) (a : Fin (ranks i)), α i a * (q : ℂ) ^ (-shifts i) = γ := by
  rw [isobaricTwistedEigenMultiset_def, Multiset.mem_sum]
  constructor
  · rintro ⟨i, _, hγ⟩
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hγ
    exact ⟨i, a, rfl⟩
  · rintro ⟨i, a, rfl⟩
    exact ⟨i, Finset.mem_univ i, Multiset.mem_map.mpr ⟨a, Finset.mem_univ_val a, rfl⟩⟩

/-- `shiftedBlockInvPoly` is `satakeLinearPoly` of `shiftedBlockEigenMultiset`. -/
theorem shiftedBlockInvPoly_eq_satakeLinearPoly (q : ℝ) (shift : ℂ) {n : ℕ}
    (α : Fin n → ℂ) :
    shiftedBlockInvPoly q shift α =
      satakeLinearPoly (shiftedBlockEigenMultiset q shift α) := by
  rw [shiftedBlockInvPoly_def, satakeLinearPoly_def, shiftedBlockEigenMultiset_def,
    Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

/-- `isobaricSatakeInvPoly` is `satakeLinearPoly` of `isobaricTwistedEigenMultiset`. -/
theorem isobaricSatakeInvPoly_eq_satakeLinearPoly (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) :
    isobaricSatakeInvPoly q ranks α shifts =
      satakeLinearPoly (isobaricTwistedEigenMultiset q ranks α shifts) := by
  rw [isobaricSatakeInvPoly_def, isobaricTwistedEigenMultiset_def, Finset.sum_eq_multiset_sum,
    satakeLinearPoly_multiset_sum, Finset.prod_eq_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_apply]
  exact shiftedBlockInvPoly_eq_satakeLinearPoly q (shifts i) (α i)

/-- Evaluating `satakeLinearPoly` at $0$ yields $1$. -/
@[simp]
theorem eval_zero_satakeLinearPoly {R : Type*} [CommRing R] (M : Multiset R) :
    (satakeLinearPoly M).eval 0 = 1 := by
  rw [eval_satakeLinearPoly]
  simp

/-- Constant coefficient of `satakeLinearPoly` is $1$. -/
@[simp]
theorem coeff_zero_satakeLinearPoly {R : Type*} [CommRing R] (M : Multiset R) :
    (satakeLinearPoly M).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_satakeLinearPoly]

/-- `satakeLinearPoly M` defines a unit in the formal power series ring `PowerSeries R`. -/
theorem isUnit_coe_powerSeries_satakeLinearPoly {R : Type*} [CommRing R] (M : Multiset R) :
    IsUnit ((satakeLinearPoly M : Polynomial R) : PowerSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    coeff_zero_satakeLinearPoly]
  exact isUnit_one

/-- Evaluating `shiftedBlockInvPoly` at $0$ yields $1$. -/
@[simp]
theorem eval_zero_shiftedBlockInvPoly (q : ℝ) (shift : ℂ) {n : ℕ} (α : Fin n → ℂ) :
    (shiftedBlockInvPoly q shift α).eval 0 = 1 := by
  rw [shiftedBlockInvPoly_eq_satakeLinearPoly, eval_zero_satakeLinearPoly]

/-- Constant coefficient of `shiftedBlockInvPoly` is $1$. -/
@[simp]
theorem coeff_zero_shiftedBlockInvPoly (q : ℝ) (shift : ℂ) {n : ℕ} (α : Fin n → ℂ) :
    (shiftedBlockInvPoly q shift α).coeff 0 = 1 := by
  rw [shiftedBlockInvPoly_eq_satakeLinearPoly, coeff_zero_satakeLinearPoly]

/-- `shiftedBlockInvPoly` defines a unit in `PowerSeries ℂ`. -/
theorem isUnit_coe_powerSeries_shiftedBlockInvPoly (q : ℝ) (shift : ℂ) {n : ℕ}
    (α : Fin n → ℂ) :
    IsUnit ((shiftedBlockInvPoly q shift α : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [shiftedBlockInvPoly_eq_satakeLinearPoly]
  exact isUnit_coe_powerSeries_satakeLinearPoly _

/-- Evaluating `isobaricSatakeInvPoly` at $0$ yields $1$. -/
@[simp]
theorem eval_zero_isobaricSatakeInvPoly (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) :
    (isobaricSatakeInvPoly q ranks α shifts).eval 0 = 1 := by
  rw [isobaricSatakeInvPoly_eq_satakeLinearPoly, eval_zero_satakeLinearPoly]

/-- Constant coefficient of `isobaricSatakeInvPoly` is $1$. -/
@[simp]
theorem coeff_zero_isobaricSatakeInvPoly (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) :
    (isobaricSatakeInvPoly q ranks α shifts).coeff 0 = 1 := by
  rw [isobaricSatakeInvPoly_eq_satakeLinearPoly, coeff_zero_satakeLinearPoly]

/-- `isobaricSatakeInvPoly` defines a unit in `PowerSeries ℂ`. -/
theorem isUnit_coe_powerSeries_isobaricSatakeInvPoly (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) :
    IsUnit ((isobaricSatakeInvPoly q ranks α shifts : Polynomial ℂ) : PowerSeries ℂ) := by
  rw [isobaricSatakeInvPoly_eq_satakeLinearPoly]
  exact isUnit_coe_powerSeries_satakeLinearPoly _

/-- Single-block Satake polynomial invariance under a local Weyl permutation
`Equiv.Perm (Fin n)`. -/
theorem shiftedBlockInvPoly_comp_perm (q : ℝ) (shift : ℂ) {n : ℕ} (α : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    shiftedBlockInvPoly q shift (α ∘ σ) = shiftedBlockInvPoly q shift α := by
  rw [shiftedBlockInvPoly_def, shiftedBlockInvPoly_def]
  exact Equiv.prod_comp σ
    fun a ↦ 1 - Polynomial.C (α a * (q : ℂ) ^ (-shift)) * Polynomial.X

/-- Isobaric Satake polynomial invariance under permuting summand blocks via
`Equiv.Perm (Fin r)`. -/
theorem isobaricSatakeInvPoly_blockPerm (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ)
    (σ : Equiv.Perm (Fin r)) :
    isobaricSatakeInvPoly q (ranks ∘ σ) (fun i ↦ α (σ i)) (shifts ∘ σ) =
      isobaricSatakeInvPoly q ranks α shifts := by
  rw [isobaricSatakeInvPoly_def, isobaricSatakeInvPoly_def]
  exact Equiv.prod_comp σ fun i ↦ shiftedBlockInvPoly q (shifts i) (α i)

/-- Isobaric Satake polynomial invariance under independent local Weyl permutations on each
block. -/
theorem isobaricSatakeInvPoly_weylPerm (q : ℝ) {r : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ)
    (τ : (i : Fin r) → Equiv.Perm (Fin (ranks i))) :
    isobaricSatakeInvPoly q ranks (fun i ↦ α i ∘ τ i) shifts =
      isobaricSatakeInvPoly q ranks α shifts := by
  rw [isobaricSatakeInvPoly_def, isobaricSatakeInvPoly_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact shiftedBlockInvPoly_comp_perm q (shifts i) (α i) (τ i)

/-- Dependent concatenation of two block Satake parameter families along `Fin.addCases`. -/
@[expose]
def isobaricDirectSumEigen {r₁ r₂ : ℕ} (ranks₁ : Fin r₁ → ℕ) (ranks₂ : Fin r₂ → ℕ)
    (α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ)
    (α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ) :
    (k : Fin (r₁ + r₂)) → Fin (Fin.addCases ranks₁ ranks₂ k) → ℂ :=
  Fin.addCases
    (motive := fun k ↦ Fin (Fin.addCases ranks₁ ranks₂ k) → ℂ)
    (fun i a ↦ α₁ i (a.cast (Fin.addCases_left i)))
    (fun j b ↦ α₂ j (b.cast (Fin.addCases_right j)))

/-- Unfolding formula for `isobaricDirectSumEigen`. -/
lemma isobaricDirectSumEigen_def {r₁ r₂ : ℕ} (ranks₁ : Fin r₁ → ℕ) (ranks₂ : Fin r₂ → ℕ)
    (α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ)
    (α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ) :
    isobaricDirectSumEigen ranks₁ ranks₂ α₁ α₂ =
      Fin.addCases
        (motive := fun k ↦ Fin (Fin.addCases ranks₁ ranks₂ k) → ℂ)
        (fun i a ↦ α₁ i (a.cast (Fin.addCases_left i)))
        (fun j b ↦ α₂ j (b.cast (Fin.addCases_right j))) := rfl

private lemma isobaricDirectSumEigen_castAdd {r₁ r₂ : ℕ}
    (ranks₁ : Fin r₁ → ℕ) (ranks₂ : Fin r₂ → ℕ)
    (α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ)
    (α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ) (i : Fin r₁) :
    isobaricDirectSumEigen ranks₁ ranks₂ α₁ α₂ (Fin.castAdd r₂ i) =
      fun a ↦ α₁ i (a.cast (Fin.addCases_left i)) :=
  Fin.addCases_left i

private lemma isobaricDirectSumEigen_natAdd {r₁ r₂ : ℕ}
    (ranks₁ : Fin r₁ → ℕ) (ranks₂ : Fin r₂ → ℕ)
    (α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ)
    (α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ) (j : Fin r₂) :
    isobaricDirectSumEigen ranks₁ ranks₂ α₁ α₂ (Fin.natAdd r₁ j) =
      fun b ↦ α₂ j (b.cast (Fin.addCases_right j)) :=
  Fin.addCases_right j

/-- Splitting an $(r_1 + r_2)$-block isobaric Satake polynomial into initial and terminal blocks. -/
theorem isobaricSatakeInvPoly_split_add (q : ℝ) {r₁ r₂ : ℕ} (ranks : Fin (r₁ + r₂) → ℕ)
    (α : (k : Fin (r₁ + r₂)) → Fin (ranks k) → ℂ) (shifts : Fin (r₁ + r₂) → ℂ) :
    isobaricSatakeInvPoly q ranks α shifts =
      isobaricSatakeInvPoly q (fun i ↦ ranks (Fin.castAdd r₂ i))
        (fun i ↦ α (Fin.castAdd r₂ i)) (fun i ↦ shifts (Fin.castAdd r₂ i)) *
      isobaricSatakeInvPoly q (fun j ↦ ranks (Fin.natAdd r₁ j))
        (fun j ↦ α (Fin.natAdd r₁ j)) (fun j ↦ shifts (Fin.natAdd r₁ j)) := by
  rw [isobaricSatakeInvPoly_def, isobaricSatakeInvPoly_def, isobaricSatakeInvPoly_def]
  exact Fin.prod_univ_add fun k ↦ shiftedBlockInvPoly q (shifts k) (α k)

private lemma shiftedBlockInvPoly_cast_rank (q : ℝ) (shift : ℂ) {m n : ℕ} (h : m = n)
    (α : Fin n → ℂ) :
    shiftedBlockInvPoly q shift (fun a : Fin m ↦ α (a.cast h)) =
      shiftedBlockInvPoly q shift α := by
  subst h
  rfl

/-- Isobaric direct-sum multiplicativity of `isobaricSatakeInvPoly` under `Fin.addCases`. -/
theorem isobaricSatakeInvPoly_addCases (q : ℝ) {r₁ r₂ : ℕ}
    (ranks₁ : Fin r₁ → ℕ) (ranks₂ : Fin r₂ → ℕ)
    (α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ)
    (α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ)
    (shifts₁ : Fin r₁ → ℂ) (shifts₂ : Fin r₂ → ℂ) :
    isobaricSatakeInvPoly q (Fin.addCases ranks₁ ranks₂)
        (isobaricDirectSumEigen ranks₁ ranks₂ α₁ α₂) (Fin.addCases shifts₁ shifts₂) =
      isobaricSatakeInvPoly q ranks₁ α₁ shifts₁ *
        isobaricSatakeInvPoly q ranks₂ α₂ shifts₂ := by
  rw [isobaricSatakeInvPoly_split_add]
  congr 1
  · rw [isobaricSatakeInvPoly_def, isobaricSatakeInvPoly_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [isobaricDirectSumEigen_castAdd, Fin.addCases_left]
    exact shiftedBlockInvPoly_cast_rank q (shifts₁ i) (Fin.addCases_left i) (α₁ i)
  · rw [isobaricSatakeInvPoly_def, isobaricSatakeInvPoly_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [isobaricDirectSumEigen_natAdd, Fin.addCases_right]
    exact shiftedBlockInvPoly_cast_rank q (shifts₂ j) (Fin.addCases_right j) (α₂ j)

private lemma cpow_neg_mul_cpow_neg_of_pos {q : ℝ} (hq : 0 < q) (u v : ℂ) :
    (q : ℂ) ^ (-u) * (q : ℂ) ^ (-v) = (q : ℂ) ^ (-(v + u)) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [← Complex.cpow_add (-u) (-v) hq0]
  congr 1
  ring

/-- Evaluating `shiftedBlockInvPoly` at $X = q^{-s}$ for $q > 0$ yields
$\prod_a (1 - \alpha_a q^{-(s + u)})$. -/
theorem eval_shiftedBlockInvPoly_cpow_neg (q : ℝ) (hq : 0 < q) (shift : ℂ) {n : ℕ}
    (α : Fin n → ℂ) (s : ℂ) :
    (shiftedBlockInvPoly q shift α).eval ((q : ℂ) ^ (-s)) =
      ∏ a : Fin n, (1 - α a * (q : ℂ) ^ (-(s + shift))) := by
  rw [shiftedBlockInvPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [mul_assoc, cpow_neg_mul_cpow_neg_of_pos hq shift s]

/-- Evaluating `isobaricSatakeInvPoly` at $X = q^{-s}$ for $q > 0$ yields the product of shifted
local inverse Euler factors. -/
theorem eval_isobaricSatakeInvPoly_cpow_neg (q : ℝ) (hq : 0 < q) {r : ℕ}
    (ranks : Fin r → ℕ) (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) (s : ℂ) :
    (isobaricSatakeInvPoly q ranks α shifts).eval ((q : ℂ) ^ (-s)) =
      ∏ i : Fin r, ∏ a : Fin (ranks i), (1 - α i a * (q : ℂ) ^ (-(s + shifts i))) := by
  rw [isobaricSatakeInvPoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact eval_shiftedBlockInvPoly_cpow_neg q hq (shifts i) (α i) s

/-- Reciprocal of `(isobaricSatakeInvPoly q ranks α shifts).eval (q ^ (-s))` for $q > 0$ factors as
the product of shifted single-block local Euler factors. -/
theorem inv_eval_isobaricSatakeInvPoly_cpow_neg (q : ℝ) (hq : 0 < q) {r : ℕ}
    (ranks : Fin r → ℕ) (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ) (s : ℂ) :
    ((isobaricSatakeInvPoly q ranks α shifts).eval ((q : ℂ) ^ (-s)))⁻¹ =
      ∏ i : Fin r, (∏ a : Fin (ranks i), (1 - α i a * (q : ℂ) ^ (-(s + shifts i))))⁻¹ := by
  rw [eval_isobaricSatakeInvPoly_cpow_neg q hq ranks α shifts s, Finset.prod_inv_distrib]

/-! ### 2. Reciprocal-Root Multiset Rigidity and Rankin–Selberg Test-Pairing Transfer -/

/-- Over any field $K$, finite multisets of nonzero elements are uniquely determined by their
linear inverse $L$-polynomials $\prod_{c \in M} (1 - c X)$. -/
theorem satakeLinearPoly_eq_iff_of_forall_ne_zero {K : Type*} [Field K]
    {M₁ M₂ : Multiset K} (h₁ : ∀ c ∈ M₁, c ≠ 0) (h₂ : ∀ c ∈ M₂, c ≠ 0) :
    satakeLinearPoly M₁ = satakeLinearPoly M₂ ↔ M₁ = M₂ := by
  constructor
  · intro hpoly
    induction M₁ using Multiset.induction_on generalizing M₂ with
    | empty =>
      rw [satakeLinearPoly_zero] at hpoly
      by_contra hne
      obtain ⟨d₀, hd₀⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hne)
      have hd₀_ne : d₀ ≠ 0 := h₂ d₀ hd₀
      have heval := congrArg (Polynomial.eval d₀⁻¹) hpoly
      rw [Polynomial.eval_one, eval_satakeLinearPoly] at heval
      have hzero_mem : (0 : K) ∈ M₂.map (fun c ↦ 1 - c * d₀⁻¹) := by
        refine Multiset.mem_map.mpr ⟨d₀, hd₀, ?_⟩
        rw [mul_inv_cancel₀ hd₀_ne, sub_self]
      rw [Multiset.prod_eq_zero hzero_mem] at heval
      exact one_ne_zero heval
    | @cons c₀ M₁' ih =>
      have hc₀_ne : c₀ ≠ 0 := h₁ c₀ (Multiset.mem_cons_self c₀ M₁')
      have h₁' : ∀ c ∈ M₁', c ≠ 0 := fun c hc ↦ h₁ c (Multiset.mem_cons_of_mem hc)
      have heval := congrArg (Polynomial.eval c₀⁻¹) hpoly
      rw [satakeLinearPoly_cons, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_inv_cancel₀ hc₀_ne,
        sub_self, zero_mul, eval_satakeLinearPoly] at heval
      have hzero_mem : (0 : K) ∈ M₂.map (fun d ↦ 1 - d * c₀⁻¹) :=
        Multiset.prod_eq_zero_iff.mp heval.symm
      obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := Multiset.mem_map.mp hzero_mem
      have hd₀_c₀ : d₀ = c₀ := by
        have h1 : d₀ * c₀⁻¹ = 1 := (sub_eq_zero.mp hd₀_eq).symm
        calc
          d₀ = d₀ * c₀⁻¹ * c₀ := by rw [inv_mul_cancel_right₀ hc₀_ne]
          _ = 1 * c₀ := by rw [h1]
          _ = c₀ := one_mul c₀
      rw [hd₀_c₀] at hd₀_mem
      obtain ⟨M₂', rfl⟩ := Multiset.exists_cons_of_mem hd₀_mem
      have h₂' : ∀ d ∈ M₂', d ≠ 0 := fun d hd ↦ h₂ d (Multiset.mem_cons_of_mem hd)
      rw [satakeLinearPoly_cons, satakeLinearPoly_cons] at hpoly
      have hlin_ne : (1 - Polynomial.C c₀ * Polynomial.X : Polynomial K) ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
        simp at hc0
      exact congrArg (c₀ ::ₘ ·) (ih h₁' h₂' (mul_left_cancel₀ hlin_ne hpoly))
  · rintro rfl
    rfl

/-- When $q > 0$ and all local Satake eigenvalues $\alpha_{i, a}$ are nonzero, every element of
`isobaricTwistedEigenMultiset` is nonzero. -/
theorem forall_mem_isobaricTwistedEigenMultiset_ne_zero (q : ℝ) (hq : 0 < q) {r : ℕ}
    (ranks : Fin r → ℕ) {α : (i : Fin r) → Fin (ranks i) → ℂ} (shifts : Fin r → ℂ)
    (hα : ∀ (i : Fin r) (a : Fin (ranks i)), α i a ≠ 0) :
    ∀ γ ∈ isobaricTwistedEigenMultiset q ranks α shifts, γ ≠ 0 := by
  intro γ hγ
  obtain ⟨i, a, rfl⟩ := (mem_isobaricTwistedEigenMultiset_iff q ranks α shifts γ).mp hγ
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hpow : (q : ℂ) ^ (-shifts i) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hq0]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero (hα i a) hpow

/-- For $q > 0$ and invertible Satake parameters, equality of `isobaricSatakeInvPoly` is equivalent
to equality of the twisted eigenvalue multisets. -/
theorem isobaricSatakeInvPoly_eq_iff_isobaricTwistedEigenMultiset_eq (q : ℝ) (hq : 0 < q)
    {r₁ r₂ : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ} {α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hα₁ : ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ i a ≠ 0)
    (hα₂ : ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ j b ≠ 0) :
    isobaricSatakeInvPoly q ranks₁ α₁ shifts₁ =
      isobaricSatakeInvPoly q ranks₂ α₂ shifts₂ ↔
      isobaricTwistedEigenMultiset q ranks₁ α₁ shifts₁ =
        isobaricTwistedEigenMultiset q ranks₂ α₂ shifts₂ := by
  rw [isobaricSatakeInvPoly_eq_satakeLinearPoly, isobaricSatakeInvPoly_eq_satakeLinearPoly]
  exact satakeLinearPoly_eq_iff_of_forall_ne_zero
    (forall_mem_isobaricTwistedEigenMultiset_ne_zero q hq ranks₁ shifts₁ hα₁)
    (forall_mem_isobaricTwistedEigenMultiset_ne_zero q hq ranks₂ shifts₂ hα₂)

/-- Equality of `isobaricSatakeInvPoly` for $q > 0$ and nonzero Satake eigenvalues forces exact
equality of the twisted eigenvalue multisets. -/
theorem isobaricTwistedEigenMultiset_eq_of_isobaricSatakeInvPoly_eq (q : ℝ) (hq : 0 < q)
    {r₁ r₂ : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ} {α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hα₁ : ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ i a ≠ 0)
    (hα₂ : ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ j b ≠ 0)
    (hpoly : isobaricSatakeInvPoly q ranks₁ α₁ shifts₁ =
      isobaricSatakeInvPoly q ranks₂ α₂ shifts₂) :
    isobaricTwistedEigenMultiset q ranks₁ α₁ shifts₁ =
      isobaricTwistedEigenMultiset q ranks₂ α₂ shifts₂ :=
  (isobaricSatakeInvPoly_eq_iff_isobaricTwistedEigenMultiset_eq q hq hα₁ hα₂).mp hpoly

/-- Equality of `isobaricSatakeInvPoly` for $q > 0$ and nonzero Satake eigenvalues forces equality
of total isobaric ranks $\sum_i n^{(1)}_i = \sum_j n^{(2)}_j$. -/
theorem sum_ranks_eq_of_isobaricSatakeInvPoly_eq (q : ℝ) (hq : 0 < q)
    {r₁ r₂ : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ} {α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hα₁ : ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ i a ≠ 0)
    (hα₂ : ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ j b ≠ 0)
    (hpoly : isobaricSatakeInvPoly q ranks₁ α₁ shifts₁ =
      isobaricSatakeInvPoly q ranks₂ α₂ shifts₂) :
    ∑ i : Fin r₁, ranks₁ i = ∑ j : Fin r₂, ranks₂ j := by
  have hM := isobaricTwistedEigenMultiset_eq_of_isobaricSatakeInvPoly_eq q hq hα₁ hα₂ hpoly
  have hcard := congrArg Multiset.card hM
  simpa only [card_isobaricTwistedEigenMultiset] using hcard

/-- Local Rankin–Selberg inverse factor
$\prod_{i, a, c} (1 - \alpha_{i, a} \overline{\beta_c} q^{-(z + w + u_i)})$ pairing an isobaric
configuration against conjugated test parameters $(\overline{\beta}, w)$ at $z \in \mathbb{C}$. -/
@[expose]
noncomputable def localRankinSelbergInvFactor (q : ℝ) {r m : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ)
    (β : Fin m → ℂ) (w z : ℂ) : ℂ :=
  ∏ i : Fin r, ∏ a : Fin (ranks i), ∏ c : Fin m,
    (1 - α i a * star (β c) * (q : ℂ) ^ (-(z + w + shifts i)))

/-- Unfolding formula for `localRankinSelbergInvFactor`. -/
lemma localRankinSelbergInvFactor_def (q : ℝ) {r m : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ)
    (β : Fin m → ℂ) (w z : ℂ) :
    localRankinSelbergInvFactor q ranks α shifts β w z =
      ∏ i : Fin r, ∏ a : Fin (ranks i), ∏ c : Fin m,
        (1 - α i a * star (β c) * (q : ℂ) ^ (-(z + w + shifts i))) := rfl

/-- Local Rankin–Selberg Euler factor $D_q((n, \alpha, u), (\overline{\beta}, w); z)^{-1}$. -/
@[expose]
noncomputable def localRankinSelbergEulerFactor (q : ℝ) {r m : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ)
    (β : Fin m → ℂ) (w z : ℂ) : ℂ :=
  (localRankinSelbergInvFactor q ranks α shifts β w z)⁻¹

/-- Unfolding formula for `localRankinSelbergEulerFactor`. -/
lemma localRankinSelbergEulerFactor_def (q : ℝ) {r m : ℕ} (ranks : Fin r → ℕ)
    (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ)
    (β : Fin m → ℂ) (w z : ℂ) :
    localRankinSelbergEulerFactor q ranks α shifts β w z =
      (localRankinSelbergInvFactor q ranks α shifts β w z)⁻¹ := rfl

private lemma multiset_prod_sum_map {α β : Type*} [CommMonoid β]
    (L : Multiset (Multiset α)) (f : α → β) :
    (L.sum.map f).prod = (L.map fun M ↦ (M.map f).prod).prod := by
  induction L using Multiset.induction_on with
  | empty =>
    simp
  | @cons M L' ih =>
    rw [Multiset.sum_cons, Multiset.map_add, Multiset.prod_add, Multiset.map_cons,
      Multiset.prod_cons, ih]

/-- For $q > 0$, `localRankinSelbergInvFactor` depends on $(r, n, \alpha, u)$ solely through its
twisted eigenvalue multiset `isobaricTwistedEigenMultiset`. -/
theorem localRankinSelbergInvFactor_eq_multiset_prod (q : ℝ) (hq : 0 < q) {r m : ℕ}
    (ranks : Fin r → ℕ) (α : (i : Fin r) → Fin (ranks i) → ℂ) (shifts : Fin r → ℂ)
    (β : Fin m → ℂ) (w z : ℂ) :
    localRankinSelbergInvFactor q ranks α shifts β w z =
      ∏ c : Fin m,
        ((isobaricTwistedEigenMultiset q ranks α shifts).map
          fun γ ↦ 1 - γ * star (β c) * (q : ℂ) ^ (-(z + w))).prod := by
  rw [localRankinSelbergInvFactor_def]
  have hswap :
      (∏ i : Fin r, ∏ c : Fin m, ∏ a : Fin (ranks i),
          (1 - α i a * star (β c) * (q : ℂ) ^ (-(z + w + shifts i)))) =
        ∏ c : Fin m, ∏ i : Fin r, ∏ a : Fin (ranks i),
          (1 - α i a * star (β c) * (q : ℂ) ^ (-(z + w + shifts i))) :=
    Finset.prod_comm
  have hinner :
      (∏ i : Fin r, ∏ a : Fin (ranks i), ∏ c : Fin m,
          (1 - α i a * star (β c) * (q : ℂ) ^ (-(z + w + shifts i)))) =
        ∏ i : Fin r, ∏ c : Fin m, ∏ a : Fin (ranks i),
          (1 - α i a * star (β c) * (q : ℂ) ^ (-(z + w + shifts i))) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_comm
  rw [hinner, hswap]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [isobaricTwistedEigenMultiset_def, Finset.sum_eq_multiset_sum, multiset_prod_sum_map,
    Multiset.map_map, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [shiftedBlockEigenMultiset_def, Multiset.map_map, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  dsimp only [Function.comp_apply]
  have hexp :
      α i a * (q : ℂ) ^ (-shifts i) * star (β c) * (q : ℂ) ^ (-(z + w)) =
        α i a * star (β c) * (q : ℂ) ^ (-(z + w + shifts i)) := by
    calc
      α i a * (q : ℂ) ^ (-shifts i) * star (β c) * (q : ℂ) ^ (-(z + w)) =
          α i a * star (β c) * ((q : ℂ) ^ (-shifts i) * (q : ℂ) ^ (-(z + w))) := by ring
      _ = α i a * star (β c) * (q : ℂ) ^ (-(z + w + shifts i)) := by
          rw [cpow_neg_mul_cpow_neg_of_pos hq (shifts i) (z + w)]
  rw [hexp]

/-- Universal Rankin–Selberg test-pairing transfer: if $q > 0$ and two isobaric configurations
with nonzero Satake parameters have equal `isobaricSatakeInvPoly`, then pairing against any
conjugated test family $(\overline{\beta}, w)$ yields identical local Rankin–Selberg products. -/
theorem prod_rankinSelbergFactor_eq_of_isobaricSatakeInvPoly_eq (q : ℝ) (hq : 0 < q)
    {r₁ r₂ m : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ} {α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hα₁ : ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ i a ≠ 0)
    (hα₂ : ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ j b ≠ 0)
    (hpoly : isobaricSatakeInvPoly q ranks₁ α₁ shifts₁ =
      isobaricSatakeInvPoly q ranks₂ α₂ shifts₂)
    (β : Fin m → ℂ) (w z : ℂ) :
    (∏ i : Fin r₁, ∏ a : Fin (ranks₁ i), ∏ c : Fin m,
        (1 - α₁ i a * star (β c) * (q : ℂ) ^ (-(z + w + shifts₁ i)))) =
      ∏ j : Fin r₂, ∏ b : Fin (ranks₂ j), ∏ c : Fin m,
        (1 - α₂ j b * star (β c) * (q : ℂ) ^ (-(z + w + shifts₂ j))) := by
  have hM := isobaricTwistedEigenMultiset_eq_of_isobaricSatakeInvPoly_eq q hq hα₁ hα₂ hpoly
  rw [← localRankinSelbergInvFactor_def, ← localRankinSelbergInvFactor_def,
    localRankinSelbergInvFactor_eq_multiset_prod q hq,
    localRankinSelbergInvFactor_eq_multiset_prod q hq, hM]

/-- Subtracted-shift variant of `prod_rankinSelbergFactor_eq_of_isobaricSatakeInvPoly_eq` with
exponents $-(z - w + u_i)$ (specializing to $-z$ at $w = u_{i_0}$). -/
theorem prod_rankinSelbergFactor_sub_eq_of_isobaricSatakeInvPoly_eq (q : ℝ) (hq : 0 < q)
    {r₁ r₂ m : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ} {α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hα₁ : ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ i a ≠ 0)
    (hα₂ : ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ j b ≠ 0)
    (hpoly : isobaricSatakeInvPoly q ranks₁ α₁ shifts₁ =
      isobaricSatakeInvPoly q ranks₂ α₂ shifts₂)
    (β : Fin m → ℂ) (w z : ℂ) :
    (∏ i : Fin r₁, ∏ a : Fin (ranks₁ i), ∏ c : Fin m,
        (1 - α₁ i a * star (β c) * (q : ℂ) ^ (-(z - w + shifts₁ i)))) =
      ∏ j : Fin r₂, ∏ b : Fin (ranks₂ j), ∏ c : Fin m,
        (1 - α₂ j b * star (β c) * (q : ℂ) ^ (-(z - w + shifts₂ j))) := by
  simpa only [sub_eq_add_neg] using
    prod_rankinSelbergFactor_eq_of_isobaricSatakeInvPoly_eq q hq hα₁ hα₂ hpoly β (-w) z

/-- Transfer of `localRankinSelbergInvFactor` from equality of `isobaricSatakeInvPoly`. -/
theorem localRankinSelbergInvFactor_eq_of_isobaricSatakeInvPoly_eq (q : ℝ) (hq : 0 < q)
    {r₁ r₂ m : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ} {α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hα₁ : ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ i a ≠ 0)
    (hα₂ : ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ j b ≠ 0)
    (hpoly : isobaricSatakeInvPoly q ranks₁ α₁ shifts₁ =
      isobaricSatakeInvPoly q ranks₂ α₂ shifts₂)
    (β : Fin m → ℂ) (w z : ℂ) :
    localRankinSelbergInvFactor q ranks₁ α₁ shifts₁ β w z =
      localRankinSelbergInvFactor q ranks₂ α₂ shifts₂ β w z :=
  prod_rankinSelbergFactor_eq_of_isobaricSatakeInvPoly_eq q hq hα₁ hα₂ hpoly β w z

/-- Transfer of `localRankinSelbergEulerFactor` from equality of `isobaricSatakeInvPoly`. -/
theorem localRankinSelbergEulerFactor_eq_of_isobaricSatakeInvPoly_eq (q : ℝ) (hq : 0 < q)
    {r₁ r₂ m : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : (i : Fin r₁) → Fin (ranks₁ i) → ℂ} {α₂ : (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hα₁ : ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ i a ≠ 0)
    (hα₂ : ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ j b ≠ 0)
    (hpoly : isobaricSatakeInvPoly q ranks₁ α₁ shifts₁ =
      isobaricSatakeInvPoly q ranks₂ α₂ shifts₂)
    (β : Fin m → ℂ) (w z : ℂ) :
    localRankinSelbergEulerFactor q ranks₁ α₁ shifts₁ β w z =
      localRankinSelbergEulerFactor q ranks₂ α₂ shifts₂ β w z := by
  rw [localRankinSelbergEulerFactor_def, localRankinSelbergEulerFactor_def,
    localRankinSelbergInvFactor_eq_of_isobaricSatakeInvPoly_eq q hq hα₁ hα₂ hpoly β w z]

/-! ### 3. Global Outside-Finite-$S$ Enlargement of Exceptional Places -/

/-- Agreement of `isobaricSatakeInvPoly` outside `S₀` persists outside any enlarged finite set
`S₀ ∪ S₁ ∪ S₂ ∪ S₃`. -/
theorem isobaricSatakeInvPoly_eq_of_notMem_enlarged {Place : Type*} [DecidableEq Place]
    (S₀ S₁ S₂ S₃ : Finset Place) (q : Place → ℝ) {r₁ r₂ : ℕ}
    (ranks₁ : Fin r₁ → ℕ) (ranks₂ : Fin r₂ → ℕ)
    (α₁ : Place → (i : Fin r₁) → Fin (ranks₁ i) → ℂ)
    (α₂ : Place → (j : Fin r₂) → Fin (ranks₂ j) → ℂ)
    (shifts₁ : Fin r₁ → ℂ) (shifts₂ : Fin r₂ → ℂ)
    (hagree : ∀ v ∉ S₀,
      isobaricSatakeInvPoly (q v) ranks₁ (α₁ v) shifts₁ =
        isobaricSatakeInvPoly (q v) ranks₂ (α₂ v) shifts₂)
    {v : Place} (hv : v ∉ S₀ ∪ S₁ ∪ S₂ ∪ S₃) :
    isobaricSatakeInvPoly (q v) ranks₁ (α₁ v) shifts₁ =
      isobaricSatakeInvPoly (q v) ranks₂ (α₂ v) shifts₂ := by
  apply hagree v
  intro hv₀
  apply hv
  simp [hv₀]

/-- Pointwise equality of `localRankinSelbergInvFactor` at every place outside the enlarged finite
exceptional set `S₀ ∪ S₁ ∪ S₂ ∪ S₃`. -/
theorem localRankinSelbergInvFactor_eq_of_notMem_enlarged {Place : Type*} [DecidableEq Place]
    (S₀ S₁ S₂ S₃ : Finset Place) (q : Place → ℝ)
    (hq : ∀ v ∉ S₀ ∪ S₁ ∪ S₂ ∪ S₃, 0 < q v)
    {r₁ r₂ m : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : Place → (i : Fin r₁) → Fin (ranks₁ i) → ℂ}
    {α₂ : Place → (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hagree : ∀ v ∉ S₀,
      isobaricSatakeInvPoly (q v) ranks₁ (α₁ v) shifts₁ =
        isobaricSatakeInvPoly (q v) ranks₂ (α₂ v) shifts₂)
    (hα₁ : ∀ v ∉ S₁, ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ v i a ≠ 0)
    (hα₂ : ∀ v ∉ S₂, ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ v j b ≠ 0)
    (β : Place → Fin m → ℂ) (w z : ℂ)
    {v : Place} (hv : v ∉ S₀ ∪ S₁ ∪ S₂ ∪ S₃) :
    localRankinSelbergInvFactor (q v) ranks₁ (α₁ v) shifts₁ (β v) w z =
      localRankinSelbergInvFactor (q v) ranks₂ (α₂ v) shifts₂ (β v) w z := by
  have hv₁ : v ∉ S₁ := fun h ↦ hv (by simp [h])
  have hv₂ : v ∉ S₂ := fun h ↦ hv (by simp [h])
  exact localRankinSelbergInvFactor_eq_of_isobaricSatakeInvPoly_eq (q v) (hq v hv)
    (hα₁ v hv₁) (hα₂ v hv₂)
    (isobaricSatakeInvPoly_eq_of_notMem_enlarged S₀ S₁ S₂ S₃ q ranks₁ ranks₂ α₁ α₂
      shifts₁ shifts₂ hagree hv)
    (β v) w z

/-- Pointwise equality of unramified local Rankin–Selberg Euler factors at every single place
outside the enlarged finite exceptional set `S₀ ∪ S₁ ∪ S₂ ∪ S₃`. -/
theorem localRankinSelbergEulerFactor_eq_of_notMem_enlarged {Place : Type*} [DecidableEq Place]
    (S₀ S₁ S₂ S₃ : Finset Place) (q : Place → ℝ)
    (hq : ∀ v ∉ S₀ ∪ S₁ ∪ S₂ ∪ S₃, 0 < q v)
    {r₁ r₂ m : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : Place → (i : Fin r₁) → Fin (ranks₁ i) → ℂ}
    {α₂ : Place → (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hagree : ∀ v ∉ S₀,
      isobaricSatakeInvPoly (q v) ranks₁ (α₁ v) shifts₁ =
        isobaricSatakeInvPoly (q v) ranks₂ (α₂ v) shifts₂)
    (hα₁ : ∀ v ∉ S₁, ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ v i a ≠ 0)
    (hα₂ : ∀ v ∉ S₂, ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ v j b ≠ 0)
    (β : Place → Fin m → ℂ) (w z : ℂ)
    {v : Place} (hv : v ∉ S₀ ∪ S₁ ∪ S₂ ∪ S₃) :
    localRankinSelbergEulerFactor (q v) ranks₁ (α₁ v) shifts₁ (β v) w z =
      localRankinSelbergEulerFactor (q v) ranks₂ (α₂ v) shifts₂ (β v) w z := by
  rw [localRankinSelbergEulerFactor_def, localRankinSelbergEulerFactor_def,
    localRankinSelbergInvFactor_eq_of_notMem_enlarged S₀ S₁ S₂ S₃ q hq hagree hα₁ hα₂ β w z hv]

/-- Equality of finite partial Rankin–Selberg Euler products over any finite set of places `T`
disjoint from `S₀ ∪ S₁ ∪ S₂ ∪ S₃`. -/
theorem prod_localRankinSelbergEulerFactor_eq_of_disjoint {Place : Type*} [DecidableEq Place]
    (S₀ S₁ S₂ S₃ T : Finset Place) (hT : Disjoint T (S₀ ∪ S₁ ∪ S₂ ∪ S₃))
    (q : Place → ℝ) (hq : ∀ v ∉ S₀ ∪ S₁ ∪ S₂ ∪ S₃, 0 < q v)
    {r₁ r₂ m : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : Place → (i : Fin r₁) → Fin (ranks₁ i) → ℂ}
    {α₂ : Place → (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hagree : ∀ v ∉ S₀,
      isobaricSatakeInvPoly (q v) ranks₁ (α₁ v) shifts₁ =
        isobaricSatakeInvPoly (q v) ranks₂ (α₂ v) shifts₂)
    (hα₁ : ∀ v ∉ S₁, ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ v i a ≠ 0)
    (hα₂ : ∀ v ∉ S₂, ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ v j b ≠ 0)
    (β : Place → Fin m → ℂ) (w z : ℂ) :
    (∏ v ∈ T, localRankinSelbergEulerFactor (q v) ranks₁ (α₁ v) shifts₁ (β v) w z) =
      ∏ v ∈ T, localRankinSelbergEulerFactor (q v) ranks₂ (α₂ v) shifts₂ (β v) w z := by
  refine Finset.prod_congr rfl fun v hvT ↦ ?_
  have hv : v ∉ S₀ ∪ S₁ ∪ S₂ ∪ S₃ := Finset.disjoint_left.mp hT hvT
  exact localRankinSelbergEulerFactor_eq_of_notMem_enlarged
    S₀ S₁ S₂ S₃ q hq hagree hα₁ hα₂ β w z hv

/-- Over an infinite type of places, agreement of `isobaricSatakeInvPoly` outside a finite set
forces equality of global total ranks $\sum_i n^{(1)}_i = \sum_j n^{(2)}_j$. -/
theorem sum_ranks_eq_of_agree_outside_finset {Place : Type*} [DecidableEq Place] [Infinite Place]
    (S₀ S₁ S₂ : Finset Place) (q : Place → ℝ)
    (hq : ∀ v ∉ S₀ ∪ S₁ ∪ S₂, 0 < q v)
    {r₁ r₂ : ℕ} {ranks₁ : Fin r₁ → ℕ} {ranks₂ : Fin r₂ → ℕ}
    {α₁ : Place → (i : Fin r₁) → Fin (ranks₁ i) → ℂ}
    {α₂ : Place → (j : Fin r₂) → Fin (ranks₂ j) → ℂ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    (hagree : ∀ v ∉ S₀,
      isobaricSatakeInvPoly (q v) ranks₁ (α₁ v) shifts₁ =
        isobaricSatakeInvPoly (q v) ranks₂ (α₂ v) shifts₂)
    (hα₁ : ∀ v ∉ S₁, ∀ (i : Fin r₁) (a : Fin (ranks₁ i)), α₁ v i a ≠ 0)
    (hα₂ : ∀ v ∉ S₂, ∀ (j : Fin r₂) (b : Fin (ranks₂ j)), α₂ v j b ≠ 0) :
    ∑ i : Fin r₁, ranks₁ i = ∑ j : Fin r₂, ranks₂ j := by
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset (S₀ ∪ S₁ ∪ S₂)
  have hv₀_0 : v₀ ∉ S₀ := fun h ↦ hv₀ (by simp [h])
  have hv₀_1 : v₀ ∉ S₁ := fun h ↦ hv₀ (by simp [h])
  have hv₀_2 : v₀ ∉ S₂ := fun h ↦ hv₀ (by simp [h])
  exact sum_ranks_eq_of_isobaricSatakeInvPoly_eq (q v₀) (hq v₀ hv₀)
    (hα₁ v₀ hv₀_1) (hα₂ v₀ hv₀_2) (hagree v₀ hv₀_0)

/-! ### 4. Concrete Rank-$3$ Isobaric Witness and Zero-Parameter Sharpness Counterexample -/

/-- Block ranks $(2, 1)$ for the concrete $\mathrm{GL}_2 \boxplus \mathrm{GL}_1$ witness. -/
@[expose]
def rank3LeftRanks : Fin 2 → ℕ := ![2, 1]

/-- Block ranks $(1, 2)$ for the reordered $\mathrm{GL}_1 \boxplus \mathrm{GL}_2$ witness. -/
@[expose]
def rank3RightRanks : Fin 2 → ℕ := ![1, 2]

/-- Complex shifts $(1, 0)$ for the concrete $\mathrm{GL}_2 \boxplus \mathrm{GL}_1$ witness. -/
@[expose]
def rank3LeftShifts : Fin 2 → ℂ := ![1, 0]

/-- Complex shifts $(0, 1)$ for the reordered $\mathrm{GL}_1 \boxplus \mathrm{GL}_2$ witness. -/
@[expose]
def rank3RightShifts : Fin 2 → ℂ := ![0, 1]

/-- Satake parameters $((2, 6), (5))$ for the $\mathrm{GL}_2 \boxplus \mathrm{GL}_1$ witness. -/
@[expose]
def rank3LeftEigen : (i : Fin 2) → Fin (rank3LeftRanks i) → ℂ
  | 0 => ![2, 6]
  | 1 => ![5]

/-- Satake parameters $((5), (6, 2))$ for the $\mathrm{GL}_1 \boxplus \mathrm{GL}_2$ witness. -/
@[expose]
def rank3RightEigen : (j : Fin 2) → Fin (rank3RightRanks j) → ℂ
  | 0 => ![5]
  | 1 => ![6, 2]

/-- Explicit cubic evaluation of the $\mathrm{GL}_2 \boxplus \mathrm{GL}_1$ witness at $q = 2$. -/
theorem isobaricSatakeInvPoly_rank3Left :
    isobaricSatakeInvPoly 2 rank3LeftRanks rank3LeftEigen rank3LeftShifts =
      (1 - Polynomial.X) * (1 - Polynomial.C 3 * Polynomial.X) *
        (1 - Polynomial.C 5 * Polynomial.X) := by
  have hpow1 : ((2 : ℝ) : ℂ) ^ (-(1 : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [Complex.ofReal_ofNat, Complex.cpow_neg, Complex.cpow_one]
  have hpow0 : ((2 : ℝ) : ℂ) ^ (-(0 : ℂ)) = 1 := by
    simp
  rw [isobaricSatakeInvPoly_def, Fin.prod_univ_two]
  rw [shiftedBlockInvPoly_def, shiftedBlockInvPoly_def]
  change (∏ a : Fin 2,
      (1 - Polynomial.C (rank3LeftEigen 0 a * ((2 : ℝ) : ℂ) ^ (-(1 : ℂ))) * Polynomial.X)) *
    (∏ a : Fin 1,
      (1 - Polynomial.C (rank3LeftEigen 1 a * ((2 : ℝ) : ℂ) ^ (-(0 : ℂ))) * Polynomial.X)) = _
  rw [Fin.prod_univ_two, Fin.prod_univ_one, hpow1, hpow0]
  dsimp only [rank3LeftEigen, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
  have h6 : (6 : ℂ) * (2 : ℂ)⁻¹ = 3 := by norm_num
  rw [h2, h6, mul_one, map_one, one_mul]

/-- Explicit cubic evaluation of the $\mathrm{GL}_1 \boxplus \mathrm{GL}_2$ witness at $q = 2$. -/
theorem isobaricSatakeInvPoly_rank3Right :
    isobaricSatakeInvPoly 2 rank3RightRanks rank3RightEigen rank3RightShifts =
      (1 - Polynomial.X) * (1 - Polynomial.C 3 * Polynomial.X) *
        (1 - Polynomial.C 5 * Polynomial.X) := by
  have hpow1 : ((2 : ℝ) : ℂ) ^ (-(1 : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [Complex.ofReal_ofNat, Complex.cpow_neg, Complex.cpow_one]
  have hpow0 : ((2 : ℝ) : ℂ) ^ (-(0 : ℂ)) = 1 := by
    simp
  rw [isobaricSatakeInvPoly_def, Fin.prod_univ_two]
  rw [shiftedBlockInvPoly_def, shiftedBlockInvPoly_def]
  change (∏ a : Fin 1,
      (1 - Polynomial.C (rank3RightEigen 0 a * ((2 : ℝ) : ℂ) ^ (-(0 : ℂ))) * Polynomial.X)) *
    (∏ a : Fin 2,
      (1 - Polynomial.C (rank3RightEigen 1 a * ((2 : ℝ) : ℂ) ^ (-(1 : ℂ))) * Polynomial.X)) = _
  rw [Fin.prod_univ_one, Fin.prod_univ_two, hpow1, hpow0]
  dsimp only [rank3RightEigen, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h2 : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
  have h6 : (6 : ℂ) * (2 : ℂ)⁻¹ = 3 := by norm_num
  rw [h2, h6, mul_one, map_one, one_mul]
  ring

/-- Concrete rank-$3$ polynomial equality between $\mathrm{GL}_2 \boxplus \mathrm{GL}_1$ and
reordered Weyl-permuted $\mathrm{GL}_1 \boxplus \mathrm{GL}_2$ at $q = 2$. -/
theorem isobaricSatakeInvPoly_rank3Left_eq_rank3Right :
    isobaricSatakeInvPoly 2 rank3LeftRanks rank3LeftEigen rank3LeftShifts =
      isobaricSatakeInvPoly 2 rank3RightRanks rank3RightEigen rank3RightShifts := by
  rw [isobaricSatakeInvPoly_rank3Left, isobaricSatakeInvPoly_rank3Right]

/-- Total rank of the $\mathrm{GL}_2 \boxplus \mathrm{GL}_1$ witness equals $2 + 1 = 3$. -/
theorem sum_rank3LeftRanks_eq_three : ∑ i : Fin 2, rank3LeftRanks i = 3 := by
  rw [Fin.sum_univ_two]
  rfl

/-- Total rank of the $\mathrm{GL}_1 \boxplus \mathrm{GL}_2$ witness equals $1 + 2 = 3$. -/
theorem sum_rank3RightRanks_eq_three : ∑ j : Fin 2, rank3RightRanks j = 3 := by
  rw [Fin.sum_univ_two]
  rfl

/-- Sharpness evaluation: allowing $0$ in the multiset $\{2, 0\}$ collapses the second factor so
`satakeLinearPoly {2, 0} = 1 - 2 X`. -/
theorem satakeLinearPoly_pair_two_zero :
    satakeLinearPoly ({(2 : ℂ), 0} : Multiset ℂ) = 1 - Polynomial.C 2 * Polynomial.X := by
  rw [Multiset.insert_eq_cons, satakeLinearPoly_cons, satakeLinearPoly_singleton]
  simp

/-- Singleton evaluation `satakeLinearPoly {2} = 1 - 2 X`. -/
theorem satakeLinearPoly_singleton_two :
    satakeLinearPoly ({(2 : ℂ)} : Multiset ℂ) = 1 - Polynomial.C 2 * Polynomial.X :=
  satakeLinearPoly_singleton 2

/-- Sharpness equality `satakeLinearPoly {2, 0} = satakeLinearPoly {2}` over `ℂ`. -/
theorem satakeLinearPoly_pair_two_zero_eq_singleton_two :
    satakeLinearPoly ({(2 : ℂ), 0} : Multiset ℂ) =
      satakeLinearPoly ({(2 : ℂ)} : Multiset ℂ) := by
  rw [satakeLinearPoly_pair_two_zero, satakeLinearPoly_singleton_two]

/-- Cardinality mismatch `({2, 0} : Multiset ℂ).card = 2 ≠ 1 = ({2} : Multiset ℂ).card`. -/
theorem card_pair_two_zero_ne_card_singleton_two :
    ({(2 : ℂ), 0} : Multiset ℂ).card ≠ ({(2 : ℂ)} : Multiset ℂ).card := by
  simp

/-- Nonvanishing of Satake parameters is strictly necessary: there exist distinct multisets in `ℂ`
of unequal cardinality with identical `satakeLinearPoly`. -/
theorem exists_ne_multiset_satakeLinearPoly_eq :
    ∃ M₁ M₂ : Multiset ℂ,
      satakeLinearPoly M₁ = satakeLinearPoly M₂ ∧ M₁.card ≠ M₂.card ∧ M₁ ≠ M₂ := by
  refine ⟨{2, 0}, {2}, satakeLinearPoly_pair_two_zero_eq_singleton_two,
    card_pair_two_zero_ne_card_singleton_two, ?_⟩
  intro hEq
  exact card_pair_two_zero_ne_card_singleton_two (congrArg Multiset.card hEq)

end PaperLib.IsobaricMultiplicityOne.SatakeShift
