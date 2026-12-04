/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Homology.GradedEulerCharacteristic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.FrobeniusWeight
public import PaperLib.AlgebraicGeometry.ShimuraVarieties.AdelicQuotient
public import PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.HighestWeightParam
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Automorphic Local Systems, Discrete-Series Concentration, and Weil Purity Weights

This module formalizes core cohomological, sheaf-theoretic, and Weil-weight structures for
automorphic `ℓ`-adic local systems `ℒ_ξ` on unitary Shimura varieties:

1. **Vogan–Zuckerman middle-degree dimension models and Euler–Poincaré concentration**:
   discrete-series `L`-packet cardinalities `C(p + q, p)` and canonical graded `k`-vector space
   models `UnitaryCohomModel` of the middle-degree (`p * q`) cohomological dimension profile for
   general unitary signature `U(p, q)`, specialized to `U(1, n - 1)` with Hodge bidegrees
   `(r, n - 1 - r)` (`DiscreteSeriesCohomSpace`), Künneth concentration against compact-factor
   cohomology via `PaperLib.Algebra`, and the Betti-dimension model `TrivialUnitaryCohomSpace` of
   `ℙ^{n - 1}(ℂ)`.
2. **Smooth `ℓ`-adic local systems and canonical Hecke transitions**:
   pro-étale Shimura covers with commuting adelic and Galois actions, modules of sections of `ℒ_ξ`
   at level `U` (including continuous coefficient representations via `TauCeti.ContinuousRep`),
   functorial level pullbacks, and canonical Hecke sheaf transitions `g^*` landing in
   `U.heckeInterLevel g` with exact cocycle and Galois-commutation laws.
3. **Weil purity weights `w(ξ) + i`**:
   cohomological `ιC`-purity of weight `w(a) + i` built on `Module.End.IsIotaPunctuallyPure`,
   contragredient duality, Poincaré duality Tate-twist weight cancellation, and degree-separation
   rigidity.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `unitaryPacketSize`, `unitaryMiddleDegree`, `unitaryCohomDim`, `UnitaryCohomModel`:
  discrete-series `L`-packet size and canonical graded `k`-vector space model of the
  Vogan–Zuckerman middle-degree dimension profile for `U(p, q)`.
- `discreteSeriesBidegree`, `discreteSeriesCohomDim`, `DiscreteSeriesCohomSpace`,
  `trivialUnitaryCohomDim`, `TrivialUnitaryCohomSpace`:
  `U(1, n - 1)` discrete-series Hodge bidegrees, discrete-series dimension model, and
  `ℙ^{n - 1}(ℂ)` Betti-dimension model.
- `ProEtaleShimuraCover`, `localSystemSections`, `localSystemGaloisRep`, `localSystemPullback`,
  `heckeActionFun`, `localSystemTransitionIso`, `sheafTransitionMap`,
  `continuousLocalSystemSections`:
  pro-étale Shimura covers, sections of `ℒ_ξ` (including continuous coefficient representations via
  `TauCeti.ContinuousRep`), functorial pullbacks, and canonical Hecke sheaf transitions.
- `IsCohomologicallyPureOfWeight`: cohomological `ιC`-purity of weight `w(a) + i`.

## Main results

- `finrank_unitaryCohomModel`, `finrank_unitaryCohomModel_middle`,
  `finrank_unitaryCohomModel_eq_zero`, `signed_eulerPoincareChar_unitaryCohomModel`,
  `finrank_gradedTensor_unitaryCohomModel_compact`:
  middle-degree concentration, signed Euler–Poincaré identity, and Künneth product concentration for
  `UnitaryCohomModel` in general signature `(p, q)`.
- `unitaryPacketSize_one_pred`, `discreteSeriesBidegree_totalDegree`,
  `signed_eulerPoincareChar_discreteSeries`, `finrank_kunneth_discreteSeries_compact`,
  `eulerPoincareChar_trivialUnitaryCohomSpace`:
  `U(1, n - 1)` discrete-series concentration, Künneth concentration on `TauCeti.GradedTensor`,
  and Euler–Poincaré characteristic of `TrivialUnitaryCohomSpace`.
- `localSystem_heckeInterLevel_eq_inf_conjAct`, `localSystemPullback_comm_galois`,
  `heckeActionFun_comp`, `sheafTransitionMap_cocycle`, `sheafTransitionMap_comm_galois`:
  Hecke intersection compatibility, cocycle laws, and Galois commutation.
- `isCohomologicallyPureOfWeight_dual_inv`, `poincareDuality_tateTwist_weight_eq_neg`,
  `poincareDuality_weight_add_eq_zero`, `isIotaPunctuallyPure_poincareDual_tateTwist_iff`,
  `eq_zero_of_isCohomologicallyPureOfWeight_of_ne`:
  Weil-weight duality, Poincaré duality Tate-twist cancellation, and degree-separation rigidity.

## References

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs 67, AMS, 2000,
  DOI `10.1090/surv/067`.
- G. J. Zuckerman, *Continuous Cohomology and Unitary Representations of Real Reductive Groups*,
  Ann. of Math. (2) 107 (1978), 495–516, DOI `10.2307/1971126`.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, DOI `10.1515/9781400883974`.
- E. Freitag and R. Kiehl, *Etale Cohomology and the Weil Conjecture*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete 13, Springer, 1988, DOI `10.1007/978-3-662-02541-3`.
- R. E. Kottwitz, *Points on Some Shimura Varieties Over Finite Fields*, J. Amer. Math. Soc. 5
  (1992), 373–444, DOI `10.1090/s0894-0347-1992-1124982-1`.
- S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) 173 (2011), 1645–1741, DOI `10.4007/annals.2011.173.3.9`.
-/

public section

open scoped Pointwise

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem

open PaperLib.Algebra

/-! ### Section 1: Unitary Discrete-Series Parameter Dimension Models -/

section UnitaryDimensionModels

/-- Cardinality `|W(U(p + q)) / (W(U(p)) × W(U(q)))| = C(p + q, p)` of the discrete-series
cohomological `L`-packet for `U(p, q)`. -/
@[expose] def unitaryPacketSize (p q : ℕ) : ℕ := Nat.choose (p + q) p

theorem unitaryPacketSize_comm (p q : ℕ) :
    unitaryPacketSize p q = unitaryPacketSize q p := by
  rw [unitaryPacketSize, unitaryPacketSize, add_comm, Nat.choose_symm_add]

@[simp]
theorem unitaryPacketSize_zero_left (q : ℕ) : unitaryPacketSize 0 q = 1 := by
  simp [unitaryPacketSize]

/-- For signature `(1, n - 1)` (`n ≥ 1`), the discrete-series `L`-packet has exact size `n`. -/
theorem unitaryPacketSize_one_pred {n : ℕ} (hn : 1 ≤ n) :
    unitaryPacketSize 1 (n - 1) = n := by
  rw [unitaryPacketSize, Nat.add_sub_of_le hn, Nat.choose_one_right]

/-- Middle cohomological degree `p * q` of the symmetric space `U(p, q) / (U(p) × U(q))`
(whose real dimension is `2 * p * q`). -/
@[expose] def unitaryMiddleDegree (p q : ℕ) : ℕ := p * q

/-- For `n ≥ 1`, the middle cohomological degree of `U(1, n - 1)` is `n - 1`. -/
theorem unitaryMiddleDegree_one_pred (n : ℕ) :
    unitaryMiddleDegree 1 (n - 1) = n - 1 := by
  simp [unitaryMiddleDegree]

/-- Vogan–Zuckerman middle-degree cohomological dimension profile for a discrete-series parameter of
`U(p, q)`: dimension `1` in degree `p * q`, and `0` in all other degrees. -/
@[expose] def unitaryCohomDim (p q d : ℕ) : ℕ :=
  if d = unitaryMiddleDegree p q then 1 else 0

@[simp]
theorem unitaryCohomDim_middle (p q : ℕ) :
    unitaryCohomDim p q (unitaryMiddleDegree p q) = 1 := by
  simp [unitaryCohomDim]

theorem unitaryCohomDim_eq_zero {p q d : ℕ} (hd : d ≠ unitaryMiddleDegree p q) :
    unitaryCohomDim p q d = 0 := by
  simp [unitaryCohomDim, hd]

/-- Canonical graded `k`-vector space model `Fin (unitaryCohomDim p q d) → k` of the
Vogan–Zuckerman middle-degree dimension profile for `U(p, q)`, having rank `1` in degree `p * q`
and `0` in all other degrees. -/
abbrev UnitaryCohomModel (k : Type*) (p q d : ℕ) : Type _ :=
  Fin (unitaryCohomDim p q d) → k

theorem finrank_unitaryCohomModel (k : Type*) [Field k] (p q d : ℕ) :
    Module.finrank k (UnitaryCohomModel k p q d) = unitaryCohomDim p q d :=
  Module.finrank_fin_fun k

theorem finrank_unitaryCohomModel_middle (k : Type*) [Field k] (p q : ℕ) :
    Module.finrank k (UnitaryCohomModel k p q (unitaryMiddleDegree p q)) = 1 := by
  rw [finrank_unitaryCohomModel, unitaryCohomDim_middle]

theorem finrank_unitaryCohomModel_eq_zero (k : Type*) [Field k] (p q : ℕ) {d : ℕ}
    (hd : d ≠ unitaryMiddleDegree p q) :
    Module.finrank k (UnitaryCohomModel k p q d) = 0 := by
  rw [finrank_unitaryCohomModel, unitaryCohomDim_eq_zero hd]

/-- Signed truncated Euler–Poincaré identity for `UnitaryCohomModel`:
`(-1)^{p * q} χ_EP(UnitaryCohomModel k p q, 2 * (p * q)) = 1`. -/
theorem signed_eulerPoincareChar_unitaryCohomModel (k : Type*) [Field k] (p q : ℕ) :
    (-1 : ℤ) ^ unitaryMiddleDegree p q *
      eulerPoincareChar k (UnitaryCohomModel k p q) (2 * unitaryMiddleDegree p q) = 1 := by
  rw [signed_eulerPoincareChar_concentrated (by omega)
      (fun d _ hd => finrank_unitaryCohomModel_eq_zero k p q hd),
    finrank_unitaryCohomModel_middle]
  rfl

/-- Combined Künneth concentration for `UnitaryCohomModel k p q` tensored with a degree-`0`
concentrated graded space `B` (modeling compact archimedean factors). -/
theorem finrank_gradedTensor_unitaryCohomModel_compact (k : Type*) [Field k]
    (p q : ℕ) (B : ℕ → Type*)
    [∀ d, AddCommGroup (B d)] [∀ d, Module k (B d)] [∀ d, FiniteDimensional k (B d)]
    (hB : ∀ d ≠ 0, Module.finrank k (B d) = 0) :
    Module.finrank k
        (TauCeti.GradedTensor k (UnitaryCohomModel k p q) B (unitaryMiddleDegree p q)) =
        Module.finrank k (B 0) ∧
      (∀ d ≠ unitaryMiddleDegree p q,
        Module.finrank k (TauCeti.GradedTensor k (UnitaryCohomModel k p q) B d) = 0) := by
  have hA : ∀ j ≠ unitaryMiddleDegree p q, Module.finrank k (UnitaryCohomModel k p q j) = 0 :=
    fun _ hj => finrank_unitaryCohomModel_eq_zero k p q hj
  exact ⟨by rw [finrank_gradedTensor_concentrated hA, finrank_unitaryCohomModel_middle, one_mul],
    fun d hd => finrank_gradedTensor_eq_zero_of_concentrated hA hB hd⟩

/-- The Hodge bidegree `(r, n - 1 - r)` of the `r`-th discrete-series member of `U(1, n - 1)`. -/
@[expose] def discreteSeriesBidegree {n : ℕ} (r : Fin n) : ℕ × ℕ := (r.val, n - 1 - r.val)

@[simp]
theorem discreteSeriesBidegree_fst {n : ℕ} (r : Fin n) :
    (discreteSeriesBidegree r).1 = r.val := by rfl

@[simp]
theorem discreteSeriesBidegree_snd {n : ℕ} (r : Fin n) :
    (discreteSeriesBidegree r).2 = n - 1 - r.val := by rfl

/-- Every discrete-series member of `U(1, n - 1)` has total Hodge degree `p + q = n - 1`. -/
theorem discreteSeriesBidegree_totalDegree {n : ℕ} (r : Fin n) :
    (discreteSeriesBidegree r).1 + (discreteSeriesBidegree r).2 = n - 1 := by
  simp only [discreteSeriesBidegree_fst, discreteSeriesBidegree_snd]
  have hr : r.val ≤ n - 1 := Nat.le_sub_one_of_lt r.isLt; omega

theorem discreteSeriesBidegree_injective (n : ℕ) :
    Function.Injective (discreteSeriesBidegree (n := n)) :=
  fun _ _ h => Fin.ext (congrArg Prod.fst h)

theorem discreteSeriesBidegree_rev {n : ℕ} (r : Fin n) :
    discreteSeriesBidegree r.rev = (discreteSeriesBidegree r).swap := by
  have hr : r.val ≤ n - 1 := Nat.le_sub_one_of_lt r.isLt
  ext
  · simp only [discreteSeriesBidegree_fst, Prod.fst_swap, discreteSeriesBidegree_snd, Fin.val_rev]
    omega
  · simp only [discreteSeriesBidegree_snd, Prod.snd_swap, discreteSeriesBidegree_fst, Fin.val_rev]
    omega

/-- Cohomological dimension profile of the `r`-th discrete-series member of `U(1, n - 1)`:
dimension `1` in degree `p + q = n - 1`, and `0` in all other degrees. -/
@[expose] def discreteSeriesCohomDim (n : ℕ) (r : Fin n) (q : ℕ) : ℕ :=
  if q = (discreteSeriesBidegree r).1 + (discreteSeriesBidegree r).2 then 1 else 0

@[simp]
theorem discreteSeriesCohomDim_eq_one {n : ℕ} (r : Fin n) :
    discreteSeriesCohomDim n r (n - 1) = 1 := by
  rw [discreteSeriesCohomDim, discreteSeriesBidegree_totalDegree]
  exact ite_eq_left_iff.mpr (fun h => absurd rfl h)

theorem discreteSeriesCohomDim_eq_zero {n : ℕ} (r : Fin n) {q : ℕ} (hq : q ≠ n - 1) :
    discreteSeriesCohomDim n r q = 0 := by
  rw [discreteSeriesCohomDim, discreteSeriesBidegree_totalDegree]
  exact ite_eq_right_iff.mpr (fun h => absurd h hq)

/-- Canonical graded `k`-vector space model `Fin (discreteSeriesCohomDim n r q) → k` of the
cohomological dimension profile of the `r`-th discrete-series member of `U(1, n - 1)`. -/
abbrev DiscreteSeriesCohomSpace (k : Type*) (n : ℕ) (r : Fin n) (q : ℕ) : Type _ :=
  Fin (discreteSeriesCohomDim n r q) → k

theorem finrank_discreteSeriesCohomSpace (k : Type*) [Field k] (n : ℕ) (r : Fin n) (q : ℕ) :
    Module.finrank k (DiscreteSeriesCohomSpace k n r q) = discreteSeriesCohomDim n r q :=
  Module.finrank_fin_fun k

theorem finrank_discreteSeriesCohomSpace_eq_one (k : Type*) [Field k] {n : ℕ} (r : Fin n) :
    Module.finrank k (DiscreteSeriesCohomSpace k n r (n - 1)) = 1 := by
  rw [finrank_discreteSeriesCohomSpace, discreteSeriesCohomDim_eq_one]

theorem finrank_discreteSeriesCohomSpace_eq_zero (k : Type*) [Field k] {n : ℕ} (r : Fin n)
    {q : ℕ} (hq : q ≠ n - 1) :
    Module.finrank k (DiscreteSeriesCohomSpace k n r q) = 0 := by
  rw [finrank_discreteSeriesCohomSpace, discreteSeriesCohomDim_eq_zero r hq]

/-- **Signed Euler–Poincaré identity for `U(1, n - 1)` discrete-series dimension models**:
every member `r : Fin n` satisfies `(-1)^{n - 1} χ_EP = 1`. -/
theorem signed_eulerPoincareChar_discreteSeries (k : Type*) [Field k] {n : ℕ} (r : Fin n) :
    (-1 : ℤ) ^ (n - 1) *
      eulerPoincareChar k (DiscreteSeriesCohomSpace k n r) (2 * (n - 1)) = 1 := by
  rw [signed_eulerPoincareChar_concentrated (by omega)
      (fun q _ hq => finrank_discreteSeriesCohomSpace_eq_zero k r hq),
    finrank_discreteSeriesCohomSpace_eq_one]
  rfl

/-- Combined discrete-series and compact-factor Künneth concentration on `TauCeti.GradedTensor`:
with compact-factor cohomology `B` concentrated in degree `0`, the graded tensor product with
`DiscreteSeriesCohomSpace k n r` is concentrated in degree `n - 1` with middle-degree dimension
`dim_k B^0`. -/
theorem finrank_kunneth_discreteSeries_compact (k : Type*) [Field k]
    {n : ℕ} (r : Fin n) (B : ℕ → Type*)
    [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)] [∀ q, FiniteDimensional k (B q)]
    (hB : ∀ q ≠ 0, Module.finrank k (B q) = 0) :
    Module.finrank k (TauCeti.GradedTensor k (DiscreteSeriesCohomSpace k n r) B (n - 1)) =
        Module.finrank k (B 0) ∧
      (∀ q ≠ n - 1,
        Module.finrank k (TauCeti.GradedTensor k (DiscreteSeriesCohomSpace k n r) B q) = 0) := by
  have hA : ∀ j ≠ n - 1, Module.finrank k (DiscreteSeriesCohomSpace k n r j) = 0 :=
    fun _ hj => finrank_discreteSeriesCohomSpace_eq_zero k r hj
  exact ⟨by rw [finrank_gradedTensor_concentrated hA,
      finrank_discreteSeriesCohomSpace_eq_one, one_mul],
    fun q hq => finrank_gradedTensor_eq_zero_of_concentrated hA hB hq⟩

/-- Betti-dimension profile of `ℙ^{n - 1}(ℂ)` (dimension `1` in even degrees `q ≤ 2(n - 1)` and
`0` otherwise), modeling the cohomological dimensions of the trivial representation on
`U(1, n - 1)`. -/
@[expose] def trivialUnitaryCohomDim (n q : ℕ) : ℕ :=
  if Even q ∧ q ≤ 2 * (n - 1) then 1 else 0

@[simp]
theorem trivialUnitaryCohomDim_zero (n : ℕ) : trivialUnitaryCohomDim n 0 = 1 := by
  simp [trivialUnitaryCohomDim]

theorem trivialUnitaryCohomDim_of_even_le {n q : ℕ} (hq : Even q) (hle : q ≤ 2 * (n - 1)) :
    trivialUnitaryCohomDim n q = 1 := by
  simp [trivialUnitaryCohomDim, hq, hle]

theorem trivialUnitaryCohomDim_of_odd {n q : ℕ} (hq : Odd q) :
    trivialUnitaryCohomDim n q = 0 := by
  simp [trivialUnitaryCohomDim, Nat.not_even_iff_odd.mpr hq]

theorem trivialUnitaryCohomDim_of_gt {n q : ℕ} (hgt : 2 * (n - 1) < q) :
    trivialUnitaryCohomDim n q = 0 := by
  simp [trivialUnitaryCohomDim, Nat.not_le_of_gt hgt]

/-- Canonical graded `k`-vector space model `Fin (trivialUnitaryCohomDim n q) → k` of the
Betti-dimension profile of `ℙ^{n - 1}(ℂ)`. -/
abbrev TrivialUnitaryCohomSpace (k : Type*) (n q : ℕ) : Type _ :=
  Fin (trivialUnitaryCohomDim n q) → k

theorem finrank_trivialUnitaryCohomSpace (k : Type*) [Field k] (n q : ℕ) :
    Module.finrank k (TrivialUnitaryCohomSpace k n q) = trivialUnitaryCohomDim n q :=
  Module.finrank_fin_fun k

theorem finrank_trivialUnitaryCohomSpace_zero (k : Type*) [Field k] (n : ℕ) :
    Module.finrank k (TrivialUnitaryCohomSpace k n 0) = 1 := by
  rw [finrank_trivialUnitaryCohomSpace, trivialUnitaryCohomDim_zero]

private theorem eulerPoincareChar_trivialUnitaryCohomSpace_succ_eq (k : Type*) [Field k]
    (m : ℕ) : ∀ N ≤ 2 * m,
    eulerPoincareChar k (TrivialUnitaryCohomSpace k (m + 2)) N =
      eulerPoincareChar k (TrivialUnitaryCohomSpace k (m + 1)) N
  | 0, _ => by
    rw [eulerPoincareChar_zero, eulerPoincareChar_zero,
      finrank_trivialUnitaryCohomSpace_zero, finrank_trivialUnitaryCohomSpace_zero]
  | N + 1, hN => by
    rw [eulerPoincareChar_succ, eulerPoincareChar_succ,
      eulerPoincareChar_trivialUnitaryCohomSpace_succ_eq k m N (by omega)]
    have h1 : N + 1 ≤ 2 * ((m + 2) - 1) := by omega
    have h2 : N + 1 ≤ 2 * ((m + 1) - 1) := by omega
    simp only [finrank_trivialUnitaryCohomSpace, trivialUnitaryCohomDim, h1, h2, and_true]

/-- Exact Euler–Poincaré characteristic of `TrivialUnitaryCohomSpace`:
`χ_EP = χ(ℙ^{n - 1}(ℂ)) = n` for all `n ≥ 1`. -/
theorem eulerPoincareChar_trivialUnitaryCohomSpace (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    eulerPoincareChar k (TrivialUnitaryCohomSpace k n) (2 * (n - 1)) = (n : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  clear hn
  induction m with
  | zero =>
    rw [Nat.succ_sub_one, mul_zero, eulerPoincareChar_zero, finrank_trivialUnitaryCohomSpace_zero]
  | succ m ih =>
    have hsplit : 2 * ((m + 1).succ - 1) = (2 * m + 1) + 1 := by omega
    rw [hsplit, eulerPoincareChar_succ, eulerPoincareChar_succ]
    have hprev :
        eulerPoincareChar k (TrivialUnitaryCohomSpace k (m + 2)) (2 * m) =
          eulerPoincareChar k (TrivialUnitaryCohomSpace k (m + 1)) (2 * m) :=
      eulerPoincareChar_trivialUnitaryCohomSpace_succ_eq k m (2 * m) le_rfl
    rw [show 2 * (m + 1 - 1) = 2 * m by omega] at ih
    rw [hprev, ih]
    have hodd : ¬ Even (2 * m + 1) := (Nat.not_even_iff_odd).mpr (odd_two_mul_add_one m)
    have heven : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    have hpow : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
    have hle : 2 * m + 1 + 1 ≤ 2 * ((m + 1).succ - 1) := by omega
    simp only [finrank_trivialUnitaryCohomSpace, trivialUnitaryCohomDim,
      hodd, false_and, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero,
      heven, hle, and_self, hpow, one_mul, Nat.cast_one]
    push_cast; ring

end UnitaryDimensionModels

/-! ### Section 2: Smooth `ℓ`-adic local systems `ℒ_ξ` and canonical Hecke transitions -/

section SmoothLocalSystems

/-- A pro-étale Shimura cover carrying a right adelic action of `Gf` and a commuting left
Galois action of `ΓF`. -/
structure ProEtaleShimuraCover (Gf ΓF X : Type*) [Group Gf] [Group ΓF] where
  /-- Right adelic action `(x, g) ↦ x · g` of `Gf` on the pro-étale cover `X`. -/
  actAdelic : X → Gf → X
  /-- Right identity law for the adelic action. -/
  actAdelic_one : ∀ x : X, actAdelic x 1 = x
  /-- Right associativity law `(x · g₁) · g₂ = x · (g₁ * g₂)`. -/
  actAdelic_mul : ∀ (x : X) (g₁ g₂ : Gf), actAdelic (actAdelic x g₁) g₂ = actAdelic x (g₁ * g₂)
  /-- Left Galois action `(γ, x) ↦ γ · x` of `ΓF` on `X`. -/
  actGalois : ΓF → X → X
  /-- Left identity law for the Galois action. -/
  actGalois_one : ∀ x : X, actGalois 1 x = x
  /-- Left associativity law `γ₁ · (γ₂ · x) = (γ₁ * γ₂) · x`. -/
  actGalois_mul : ∀ (γ₁ γ₂ : ΓF) (x : X),
    actGalois γ₁ (actGalois γ₂ x) = actGalois (γ₁ * γ₂) x
  /-- Commutation of the left Galois and right adelic actions. -/
  comm_actions : ∀ (γ : ΓF) (x : X) (g : Gf),
    actGalois γ (actAdelic x g) = actAdelic (actGalois γ x) g

variable {Gf Gl ΓF E V X : Type*}
variable [Group Gf] [Group Gl] [Group ΓF] [Field E] [AddCommGroup V] [Module E V]

/-- Compatibility of `U.heckeInterLevel g` with pointwise conjugation
`U ⊓ (ConjAct.toConjAct g • U)`. -/
theorem localSystem_heckeInterLevel_eq_inf_conjAct (U : Subgroup Gf) (g : Gf) :
    U.heckeInterLevel g = U ⊓ (ConjAct.toConjAct g • U) := by
  ext x
  rw [Subgroup.mem_heckeInterLevel_iff, Subgroup.mem_inf,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [ConjAct.smul_def, mul_assoc]

section SectionsAndTransitions

variable (C : ProEtaleShimuraCover Gf ΓF X) (projL : Gf →* Gl) (ξ : Representation E Gl V)

/-- The `E`-module of sections of the automorphic local system `ℒ_ξ` at neat level `U ≤ Gf`,
defined by `U`-equivariant maps `s : X → V` with `s(x · u) = ξ(projL u)⁻¹ (s x)`. -/
def localSystemSections (U : Subgroup Gf) : Submodule E (X → V) where
  carrier := { s : X → V | ∀ (x : X) (u : U), s (C.actAdelic x u) = ξ (projL u)⁻¹ (s x) }
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {s₁ s₂} h₁ h₂ x u => by simp only [Pi.add_apply, map_add]; rw [h₁ x u, h₂ x u]
  smul_mem' := fun c {s} hs x u => by simp only [Pi.smul_apply, map_smul]; rw [hs x u]

theorem mem_localSystemSections_iff (U : Subgroup Gf) {s : X → V} :
    s ∈ localSystemSections C projL ξ U ↔
      ∀ (x : X) (u : U), s (C.actAdelic x u) = ξ (projL u)⁻¹ (s x) := by rfl

/-- Natural left Galois representation of `ΓF` on `localSystemSections C projL ξ U`, given by
`(γ • s)(x) = s(γ⁻¹ · x)`. -/
def localSystemGaloisRep (U : Subgroup Gf) :
    Representation E ΓF (localSystemSections C projL ξ U) where
  toFun γ :=
    { toFun := fun s =>
        ⟨fun x => s.1 (C.actGalois γ⁻¹ x), fun x u => by
          dsimp only; rw [C.comm_actions γ⁻¹ x u]; exact s.2 (C.actGalois γ⁻¹ x) u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext s x; simp [C.actGalois_one]
  map_mul' γ₁ γ₂ := by ext s x; simp [mul_inv_rev, C.actGalois_mul]

@[simp]
theorem localSystemGaloisRep_apply (U : Subgroup Gf) (γ : ΓF)
    (s : localSystemSections C projL ξ U) (x : X) :
    (localSystemGaloisRep C projL ξ U γ s).1 x = s.1 (C.actGalois γ⁻¹ x) := by rfl

/-- Functorial level pullback `localSystemSections ... U →ₗ[E] localSystemSections ... U'` for
an inclusion `U' ≤ U` of level subgroups. -/
def localSystemPullback {U' U : Subgroup Gf} (h : U' ≤ U) :
    localSystemSections C projL ξ U →ₗ[E] localSystemSections C projL ξ U' where
  toFun s := ⟨s.1, fun x u => s.2 x ⟨u.1, h u.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem localSystemPullback_apply {U' U : Subgroup Gf} (h : U' ≤ U)
    (s : localSystemSections C projL ξ U) (x : X) :
    (localSystemPullback C projL ξ h s).1 x = s.1 x := by rfl

theorem localSystemPullback_refl (U : Subgroup Gf) :
    localSystemPullback C projL ξ (le_refl U) = LinearMap.id := by ext s x; rfl

theorem localSystemPullback_comp {U'' U' U : Subgroup Gf} (h₁ : U'' ≤ U') (h₂ : U' ≤ U) :
    (localSystemPullback C projL ξ h₁).comp (localSystemPullback C projL ξ h₂) =
      localSystemPullback C projL ξ (h₁.trans h₂) := by ext s x; rfl

theorem localSystemPullback_comm_galois {U' U : Subgroup Gf} (h : U' ≤ U) (γ : ΓF) :
    (localSystemPullback C projL ξ h).comp (localSystemGaloisRep C projL ξ U γ) =
      (localSystemGaloisRep C projL ξ U' γ).comp (localSystemPullback C projL ξ h) := by
  ext s x; rfl

/-- Underlying Hecke translation on `V`-valued functions `(T_g s)(x) = ξ(projL g)(s(x · g))`. -/
def heckeActionFun (g : Gf) : (X → V) →ₗ[E] (X → V) where
  toFun s x := ξ (projL g) (s (C.actAdelic x g))
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

@[simp]
theorem heckeActionFun_apply (g : Gf) (s : X → V) (x : X) :
    heckeActionFun C projL ξ g s x = ξ (projL g) (s (C.actAdelic x g)) := by rfl

theorem heckeActionFun_one : heckeActionFun C projL ξ 1 = LinearMap.id := by
  ext s x; simp [C.actAdelic_one]

/-- Exact cocycle law `T_{g₁} ∘ T_{g₂} = T_{g₁ g₂}` for the Hecke sheaf action on functions. -/
theorem heckeActionFun_comp (g₁ g₂ : Gf) :
    (heckeActionFun C projL ξ g₁).comp (heckeActionFun C projL ξ g₂) =
      heckeActionFun C projL ξ (g₁ * g₂) := by
  ext s x
  simp only [LinearMap.coe_comp, Function.comp_apply, heckeActionFun_apply,
    C.actAdelic_mul, map_mul, mul_apply_eq_comp]

private theorem heckeActionFun_equivariant {U : Subgroup Gf} {s : X → V}
    (hs : s ∈ localSystemSections C projL ξ U) (g u : Gf) (hu : g⁻¹ * u * g ∈ U) (x : X) :
    heckeActionFun C projL ξ g s (C.actAdelic x u) =
      ξ (projL u)⁻¹ (heckeActionFun C projL ξ g s x) := by
  simp only [heckeActionFun_apply, C.actAdelic_mul]
  have hmul : u * g = g * (g⁻¹ * u * g) := by group
  rw [hmul, ← C.actAdelic_mul, hs (C.actAdelic x g) ⟨g⁻¹ * u * g, hu⟩]
  have hconj : projL g * (projL (g⁻¹ * u * g))⁻¹ = (projL u)⁻¹ * projL g := by
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv]; group
  calc
    ξ (projL g) (ξ (projL (g⁻¹ * u * g))⁻¹ (s (C.actAdelic x g)))
      = (ξ (projL g) * ξ (projL (g⁻¹ * u * g))⁻¹) (s (C.actAdelic x g)) := rfl
    _ = ξ (projL g * (projL (g⁻¹ * u * g))⁻¹) (s (C.actAdelic x g)) := by rw [← map_mul]
    _ = ξ ((projL u)⁻¹ * projL g) (s (C.actAdelic x g)) := by rw [hconj]
    _ = ξ (projL u)⁻¹ (ξ (projL g) (s (C.actAdelic x g))) := by rw [map_mul]; rfl

/-- Canonical sheaf transition isomorphism
`g^* : ℒ_ξ(g⁻¹ U g) ≃ₗ[E] ℒ_ξ(U)` induced by right multiplication by `g`. -/
def localSystemTransitionIso (U : Subgroup Gf) (g : Gf) :
    localSystemSections C projL ξ ((ConjAct.toConjAct g)⁻¹ • U) ≃ₗ[E]
      localSystemSections C projL ξ U where
  toFun s :=
    ⟨heckeActionFun C projL ξ g s.1, fun x u => by
      have hu : g⁻¹ * u.1 * g ∈ (ConjAct.toConjAct g)⁻¹ • U := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        simp [ConjAct.smul_def, mul_assoc]
      exact heckeActionFun_equivariant C projL ξ s.2 g u.1 hu x⟩
  invFun s :=
    ⟨heckeActionFun C projL ξ g⁻¹ s.1, fun x u => by
      have hu : (g⁻¹)⁻¹ * u.1 * g⁻¹ ∈ U := by
        have hmem := u.2
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem
        simpa [ConjAct.smul_def, mul_assoc] using hmem
      exact heckeActionFun_equivariant C projL ξ s.2 g⁻¹ u.1 hu x⟩
  map_add' _ _ := Subtype.ext (map_add (heckeActionFun C projL ξ g) _ _)
  map_smul' c s := Subtype.ext (map_smul (heckeActionFun C projL ξ g) c s.1)
  left_inv s := Subtype.ext <| by
    simpa [heckeActionFun_one] using congrArg (fun f => f s.1) (heckeActionFun_comp C projL ξ g⁻¹ g)
  right_inv s := Subtype.ext <| by
    simpa [heckeActionFun_one] using congrArg (fun f => f s.1) (heckeActionFun_comp C projL ξ g g⁻¹)

@[simp]
theorem localSystemTransitionIso_apply (U : Subgroup Gf) (g : Gf)
    (s : localSystemSections C projL ξ ((ConjAct.toConjAct g)⁻¹ • U)) (x : X) :
    (localSystemTransitionIso C projL ξ U g s).1 x = ξ (projL g) (s.1 (C.actAdelic x g)) := by rfl

/-- Canonical Hecke correspondence sheaf transition `g^* : ℒ_ξ(U) →ₗ[E] ℒ_ξ(U ∩ g U g⁻¹)`,
landing in the Hecke intersection level `U.heckeInterLevel g`. -/
def sheafTransitionMap (U : Subgroup Gf) (g : Gf) :
    localSystemSections C projL ξ U →ₗ[E]
      localSystemSections C projL ξ (U.heckeInterLevel g) where
  toFun s :=
    ⟨heckeActionFun C projL ξ g s.1, fun x u =>
      heckeActionFun_equivariant C projL ξ s.2 g u.1
        (Subgroup.mem_heckeInterLevel_iff.mp u.2).2 x⟩
  map_add' _ _ := Subtype.ext (map_add (heckeActionFun C projL ξ g) _ _)
  map_smul' c s := Subtype.ext (map_smul (heckeActionFun C projL ξ g) c s.1)

@[simp]
theorem sheafTransitionMap_apply (U : Subgroup Gf) (g : Gf)
    (s : localSystemSections C projL ξ U) (x : X) :
    (sheafTransitionMap C projL ξ U g s).1 x = ξ (projL g) (s.1 (C.actAdelic x g)) := by rfl

/-- Exact cocycle law for `sheafTransitionMap` on underlying section functions. -/
theorem sheafTransitionMap_cocycle (U : Subgroup Gf) (g₁ g₂ : Gf)
    (s : localSystemSections C projL ξ U) :
    (sheafTransitionMap C projL ξ (U.heckeInterLevel g₂) g₁
        (sheafTransitionMap C projL ξ U g₂ s)).1 =
      (sheafTransitionMap C projL ξ U (g₁ * g₂) s).1 := by
  ext x
  simp only [sheafTransitionMap_apply, C.actAdelic_mul, map_mul, mul_apply_eq_comp]

/-- Exact commutation of `sheafTransitionMap` with the Galois representation `ΓF`. -/
theorem sheafTransitionMap_comm_galois (U : Subgroup Gf) (g : Gf) (γ : ΓF) :
    (sheafTransitionMap C projL ξ U g).comp (localSystemGaloisRep C projL ξ U γ) =
      (localSystemGaloisRep C projL ξ (U.heckeInterLevel g) γ).comp
        (sheafTransitionMap C projL ξ U g) := by
  ext s x
  simp only [LinearMap.coe_comp, Function.comp_apply, sheafTransitionMap_apply,
    localSystemGaloisRep_apply, C.comm_actions]

end SectionsAndTransitions

/-- Local system sections associated to a continuous coefficient representation
`ξ : TauCeti.ContinuousRep Gl E V`: this restricts the coefficient representation to be continuous
for the topologies on `Gl` and `V`, while the underlying sections live in `X → V` as an algebraic
`U`-equivariant `E`-submodule. -/
def continuousLocalSystemSections [TopologicalSpace Gl] [TopologicalSpace V]
    (C : ProEtaleShimuraCover Gf ΓF X) (projL : Gf →* Gl)
    (ξ : TauCeti.ContinuousRep Gl E V) (U : Subgroup Gf) : Submodule E (X → V) :=
  localSystemSections C projL ξ.toRepresentation U

theorem mem_continuousLocalSystemSections_iff [TopologicalSpace Gl] [TopologicalSpace V]
    (C : ProEtaleShimuraCover Gf ΓF X) (projL : Gf →* Gl)
    (ξ : TauCeti.ContinuousRep Gl E V) (U : Subgroup Gf) {s : X → V} :
    s ∈ continuousLocalSystemSections C projL ξ U ↔
      ∀ (x : X) (u : U), s (C.actAdelic x u) = ξ (projL u)⁻¹ (s x) := by rfl

end SmoothLocalSystems

/-! ### Section 3: Weil purity weight `w(ξ) + i`, duality, and degree separation -/

section WeilPurityWeight

variable {ι E V V₁ V₂ : Type*} [Fintype ι] [Field E]
variable [AddCommGroup V] [Module E V]
variable [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]

/-- A Frobenius endomorphism `Frob` on degree-`i` cohomology with coefficients in `ℒ_{ξ_a}` is
cohomologically `ιC`-pure of weight `w(a) + i` if it is `ιC`-punctually pure of weight
`a.purityWeight + i` in the sense of `Module.End.IsIotaPunctuallyPure`. -/
def IsCohomologicallyPureOfWeight {n : ℕ} (a : UnitarySimilitudeWeight ι n) (i : ℕ)
    (ιC : E →+* ℂ) (q d : ℕ) (Frob : V →ₗ[E] V) : Prop :=
  Module.End.IsIotaPunctuallyPure ιC q d (a.purityWeight + (i : ℤ)) Frob

@[simp]
theorem isCohomologicallyPureOfWeight_iff {n : ℕ} (a : UnitarySimilitudeWeight ι n) (i : ℕ)
    (ιC : E →+* ℂ) (q d : ℕ) (Frob : V →ₗ[E] V) :
    IsCohomologicallyPureOfWeight a i ιC q d Frob ↔
      Module.End.IsIotaPunctuallyPure ιC q d (a.purityWeight + (i : ℤ)) Frob := by rfl

/-- **Weil-weight duality**: if `Frob` is invertible on a finite-dimensional space, then `Frob`
is cohomologically pure of weight `w(a) + i` iff its contragredient `(Frob⁻¹)^∨` is pure of
weight `w(a^∨) - i`. -/
theorem isCohomologicallyPureOfWeight_dual_inv [FiniteDimensional E V]
    {n : ℕ} (a : UnitarySimilitudeWeight ι n) (i : ℕ)
    {ιC : E →+* ℂ} {q d : ℕ} (hq : 1 ≤ q) (Frob : V ≃ₗ[E] V) :
    Module.End.IsIotaPunctuallyPure ιC q d (a.dual.purityWeight - (i : ℤ))
        Frob.symm.toLinearMap.dualMap ↔
      IsCohomologicallyPureOfWeight a i ιC q d Frob.toLinearMap := by
  have hw : a.dual.purityWeight - (i : ℤ) = -(a.purityWeight + (i : ℤ)) := by
    rw [UnitarySimilitudeWeight.purityWeight_dual]; ring
  rw [hw, isCohomologicallyPureOfWeight_iff]
  exact Module.End.isIotaPunctuallyPure_dualMap_symm_iff hq (a.purityWeight + (i : ℤ)) Frob

/-- Exact Weil weight arithmetic for the `(n - 1)`-Tate twist of complementary degree
`2(n - 1) - i` with dual coefficients `a.dual`. -/
theorem poincareDuality_tateTwist_weight_eq_neg {n : ℕ} (a : UnitarySimilitudeWeight ι n)
    {i : ℕ} (hi : i ≤ 2 * (n - 1)) :
    a.dual.purityWeight + ((2 * (n - 1) - i : ℕ) : ℤ) - 2 * ((n - 1 : ℕ) : ℤ) =
      -(a.purityWeight + (i : ℤ)) := by
  rw [UnitarySimilitudeWeight.purityWeight_dual, Int.ofNat_sub hi]; push_cast; ring

/-- **Poincaré duality Weil-weight cancellation**: the pairing between `H^i(ℒ_a)` and
`H^{2(n - 1) - i}(ℒ_{a^∨})(n - 1)` has total Weil weight `0`. -/
theorem poincareDuality_weight_add_eq_zero {n : ℕ} (a : UnitarySimilitudeWeight ι n)
    {i : ℕ} (hi : i ≤ 2 * (n - 1)) :
    (a.purityWeight + (i : ℤ)) +
      (a.dual.purityWeight + ((2 * (n - 1) - i : ℕ) : ℤ) - 2 * ((n - 1 : ℕ) : ℤ)) = 0 := by
  rw [poincareDuality_tateTwist_weight_eq_neg a hi]; ring

/-- **Tate-twist purity equivalence for Poincaré duality**: scaling `Frob` by
`q_E^{-(n - 1) d}` shifts the Weil weight from `w(a^∨) + (2(n - 1) - i)` to `-(w(a) + i)`. -/
theorem isIotaPunctuallyPure_poincareDual_tateTwist_iff {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) {i : ℕ} (hi : i ≤ 2 * (n - 1))
    {ιC : E →+* ℂ} {q d : ℕ} {q_E : E} (hq : 1 ≤ q) (hq_E : ιC q_E = q)
    (Frob : V →ₗ[E] V) :
    Module.End.IsIotaPunctuallyPure ιC q d (-(a.purityWeight + (i : ℤ)))
        ((q_E ^ (-(((n - 1 : ℕ) : ℤ) * (d : ℤ)))) • Frob) ↔
      IsCohomologicallyPureOfWeight a.dual (2 * (n - 1) - i) ιC q d Frob := by
  rw [← poincareDuality_tateTwist_weight_eq_neg a hi, isCohomologicallyPureOfWeight_iff]
  exact Module.End.isIotaPunctuallyPure_zpow_smul_iff hq hq_E
    (a.dual.purityWeight + ((2 * (n - 1) - i : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ) Frob

/-- **Degree-separation rigidity**: over an algebraically closed field `E`, any
Frobenius-equivariant linear map between cohomology groups of distinct degrees `i₁ ≠ i₂` for the
same highest weight `a` vanishes identically. -/
theorem eq_zero_of_isCohomologicallyPureOfWeight_of_ne [IsAlgClosed E] [FiniteDimensional E V₁]
    {n : ℕ} (a : UnitarySimilitudeWeight ι n) {i₁ i₂ : ℕ}
    (hi : i₁ ≠ i₂) {ιC : E →+* ℂ} {q d : ℕ} (hq : 1 < q) (hd : 1 ≤ d)
    {F₁ : V₁ →ₗ[E] V₁} {F₂ : V₂ →ₗ[E] V₂}
    (h₁ : IsCohomologicallyPureOfWeight a i₁ ιC q d F₁)
    (h₂ : IsCohomologicallyPureOfWeight a i₂ ιC q d F₂)
    {φ : V₁ →ₗ[E] V₂} (hφ : φ.comp F₁ = F₂.comp φ) :
    φ = 0 := by
  have hw : a.purityWeight + (i₁ : ℤ) ≠ a.purityWeight + (i₂ : ℤ) :=
    fun heq => hi (Int.ofNat.inj (add_left_cancel heq))
  exact Module.End.eq_zero_of_isIotaPunctuallyPure_of_ne hq hd hw h₁ h₂ hφ

end WeilPurityWeight

section NonVacuity

example :
    unitaryPacketSize 2 2 = 6 ∧
      unitaryMiddleDegree 2 2 = 4 ∧
      (-1 : ℤ) ^ unitaryMiddleDegree 2 2 *
        eulerPoincareChar ℂ (UnitaryCohomModel ℂ 2 2) (2 * unitaryMiddleDegree 2 2) = 1 ∧
      unitaryPacketSize 1 (3 - 1) = 3 ∧
      discreteSeriesBidegree (1 : Fin 3) = (1, 1) ∧
      (-1 : ℤ) ^ (3 - 1) *
        eulerPoincareChar ℂ (DiscreteSeriesCohomSpace ℂ 3 1) (2 * (3 - 1)) = 1 ∧
      eulerPoincareChar ℂ (TrivialUnitaryCohomSpace ℂ 3) (2 * (3 - 1)) = 3 :=
  ⟨by decide, rfl, signed_eulerPoincareChar_unitaryCohomModel ℂ 2 2,
    unitaryPacketSize_one_pred (by decide), rfl,
    signed_eulerPoincareChar_discreteSeries ℂ (1 : Fin 3),
    eulerPoincareChar_trivialUnitaryCohomSpace ℂ (by decide)⟩

example :
    let C : ProEtaleShimuraCover (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2))
        (Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)) :=
      { actAdelic := fun p g => (p.1 * g, p.2)
        actAdelic_one := fun _ => by simp
        actAdelic_mul := fun _ _ _ => by simp [mul_assoc]
        actGalois := fun γ p => (p.1, γ * p.2)
        actGalois_one := fun _ => by simp
        actGalois_mul := fun _ _ _ => by simp [mul_assoc]
        comm_actions := fun _ _ _ => rfl }
    let sgn : Representation ℚ (Equiv.Perm (Fin 3)) ℚ :=
      { toFun := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℚ) • LinearMap.id
        map_one' := by ext; simp
        map_mul' := fun _ _ => by ext; simp [map_mul, mul_comm] }
    let U : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let g : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
    let γ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let Frob : ℂ ≃ₗ[ℂ] ℂ :=
      LinearEquiv.smulOfNeZero ℂ ℂ ((4 : ℂ) ^ (-4 : ℤ)) (by norm_num)
    (∃ s : localSystemSections C (MonoidHom.id _) sgn U,
        s.1 (1, 1) = 1 ∧
        (sheafTransitionMap C (MonoidHom.id _) sgn U g s).1 (1, 1) = 1 ∧
        (sheafTransitionMap C (MonoidHom.id _) sgn U g
            (localSystemGaloisRep C (MonoidHom.id _) sgn U γ s)).1 =
          (localSystemGaloisRep C (MonoidHom.id _) sgn (U.heckeInterLevel g) γ
            (sheafTransitionMap C (MonoidHom.id _) sgn U g s)).1) ∧
      IsCohomologicallyPureOfWeight regularUnitaryWeightFin2Fin3 2 (RingHom.id ℂ) 4 1
        Frob.toLinearMap := by
  intro C sgn U g γ Frob
  let s : localSystemSections C (MonoidHom.id _) sgn U :=
    ⟨fun p => ((Equiv.Perm.sign p.1 : ℤ) : ℚ), fun p u => by
      change ((Equiv.Perm.sign (p.1 * u.1) : ℤ) : ℚ) =
        ((Equiv.Perm.sign u.1⁻¹ : ℤ) : ℚ) * ((Equiv.Perm.sign p.1 : ℤ) : ℚ)
      simp only [map_mul, map_inv, Units.val_mul, Int.cast_mul, Int.units_inv_eq_self]
      ring⟩
  have hgs : Equiv.Perm.sign g = -1 := Equiv.Perm.sign_swap (by decide)
  have hpure : IsCohomologicallyPureOfWeight regularUnitaryWeightFin2Fin3 2
      (RingHom.id ℂ) 4 1 Frob.toLinearMap := by
    rw [isCohomologicallyPureOfWeight_iff, Module.End.isIotaPunctuallyPure_iff]
    intro α hα
    rw [regularUnitaryWeightFin2Fin3_purityWeight]
    rcases hα.exists_hasEigenvector with ⟨v, hv⟩
    have hαeq : α = (4 : ℂ) ^ (-4 : ℤ) :=
      smul_left_injective ℂ hv.2 (hv.apply_eq_smul.symm.trans rfl)
    subst hαeq
    simp only [RingHom.id_apply, norm_zpow, Complex.norm_ofNat, Nat.cast_ofNat, Nat.cast_one,
      one_mul]
    norm_num
  refine ⟨⟨s, by simp [s], ?_, ?_⟩, hpure⟩
  · rw [sheafTransitionMap_apply]
    change ((Equiv.Perm.sign g : ℤ) : ℚ) * ((Equiv.Perm.sign (1 * g) : ℤ) : ℚ) = 1
    simp [hgs]
  · exact congrArg Subtype.val (congrArg (fun f => f s)
      (sheafTransitionMap_comm_galois C (MonoidHom.id _) sgn U g γ))

end NonVacuity

end PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem
