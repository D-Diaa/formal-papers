module

public import PaperLib.Algebra.Lie.Frobenius.Deformation
public import PaperLib.Algebra.Lie.Restricted.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.Parity
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Algebra.CharP.Two

/-!
# Characteristic-Two Restricted Formal Power-Series 2-Maps and Scalar Restriction

This module develops characteristic-`2` restricted Lie algebra structures on formal power series
over an arbitrary commutative ring `R` with `[CharP R 2]`, together with general
prime-characteristic scalar restriction and finite polynomial `2`-map expansions:

1. **Finite polynomial `2`-map sum and scalar restriction (`RestrictedLieAlgebra`)**:
   - `RestrictedLieAlgebra.pMap_sum_smul_pow` expands `pMap (∑ i ≤ n, c ^ i • x i)` in
     characteristic `2` as
     `∑ i, c ^ (2 * i) • pMap (x i) + ∑ i < j, c ^ (i + j) • ⁅x i, x j⁆`.
   - `RestrictedLieAlgebra.restrictScalars` restricts a `RestrictedLieAlgebra A p L` structure
     along an `R`-algebra `A` of the same prime characteristic `p` to `RestrictScalars R A L`,
     with definitional and evaluation API `pMap_restrictScalars_def` and
     `addEquiv_pMap_restrictScalars`.
2. **Characteristic-`2` formal power-series `2`-map (`FormalSeriesModule`,
   `LieAlgebra.FormalDeformation`)**:
   - On `FormalSeriesModule R L` equipped with the constant formal Lie bracket
     `LieAlgebra.trivialFormalSeries`, `FormalSeriesModule.pMapSeries` defines the `n`-th
     coefficient of `pMapSeries x` as `(if Even n then pMap (x.coeff (n / 2)) else 0) +`
     `∑_{i + j = n, i < j} ⁅x.coeff i, x.coeff j⁆`, satisfying `pMapSeries_add`,
     `pMapSeries_smul`, and `formalBracket_trivial_pMapSeries`.
   - `LieAlgebra.FormalDeformation.trivialRestrictedLieAlgebraPowerSeries` equips
     `LieAlgebra.FormalDeformation LieAlgebra.isFormalDeformation_trivialFormalSeries` with a
     `RestrictedLieAlgebra R⟦X⟧ 2` structure, and
     `LieAlgebra.FormalDeformation.instRestrictedLieAlgebraTrivialRestrictScalars` restricts
     scalars to `R`.
   - `LieAlgebra.FormalDeformation.pMapSeries_nonabelian_witness` provides a non-vacuity and
     separation witness over `Module.End (ZMod 2) (ZMod 2 × ZMod 2)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `RestrictedLieAlgebra.pMap_sum_smul_pow`, `RestrictedLieAlgebra.restrictScalars`,
  `RestrictedLieAlgebra.pMap_restrictScalars_def`,
  `RestrictedLieAlgebra.addEquiv_pMap_restrictScalars`.
* `FormalSeriesModule.instCharPPowerSeries`, `FormalSeriesModule.pMapSeries`,
  `FormalSeriesModule.pMapSeries_def`, `FormalSeriesModule.coeff_pMapSeries`,
  `FormalSeriesModule.coeff_pMapSeries_range`,
  `FormalSeriesModule.coeff_pMapSeries_natCast_smul`, `FormalSeriesModule.pMapSeries_zero`,
  `FormalSeriesModule.pMapSeries_single`, `FormalSeriesModule.pMapSeries_inl`,
  `FormalSeriesModule.pMapSeries_add`, `FormalSeriesModule.pMapSeries_smul`,
  `FormalSeriesModule.formalBracket_trivial_pMapSeries`.
* `LieAlgebra.FormalDeformation.trivialRestrictedLieAlgebraPowerSeries`,
  `LieAlgebra.FormalDeformation.toVal_pMap_trivialPowerSeries`,
  `LieAlgebra.FormalDeformation.instRestrictedLieAlgebraTrivialRestrictScalars`,
  `LieAlgebra.FormalDeformation.toVal_addEquiv_pMap_trivialRestrictScalars`,
  `LieAlgebra.FormalDeformation.pMapSeries_nonabelian_witness`.
-/

public section

open scoped PowerSeries

private lemma neg_eq_self_charTwo {R M : Type*} [CommRing R] [CharP R 2]
    [AddCommGroup M] [Module R M] (z : M) : -z = z := by
  rw [neg_eq_iff_add_eq_zero]
  exact TauCeti.add_self_eq_zero_of_charTwo R z

/-! ### Part 1: Finite Polynomial 2-Map Sum and Scalar Restriction -/

namespace RestrictedLieAlgebra

section PolynomialSum

variable {R L : Type*} [CommRing R] [CharP R 2]
  [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L]

/-- In characteristic `2`, the `2`-map of a polynomial sum
`∑ i ∈ Finset.range (n + 1), c ^ i • x i` expands as
`∑ i, c ^ (2 * i) • pMap (x i) + ∑ i < j, c ^ (i + j) • ⁅x i, x j⁆`. -/
theorem pMap_sum_smul_pow (c : R) (x : ℕ → L) (n : ℕ) :
    pMap (R := R) (p := 2) (∑ i ∈ Finset.range (n + 1), c ^ i • x i) =
      (∑ i ∈ Finset.range (n + 1), c ^ (2 * i) • pMap (R := R) (p := 2) (x i)) +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico (i + 1) (n + 1),
          c ^ (i + j) • ⁅x i, x j⁆ := by
  rw [pMap_sum_range_charTwo]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pMap_smul, ← pow_mul, mul_comm i 2]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_lie, lie_smul, smul_smul, ← pow_add]

end PolynomialSum

section RestrictScalars

/-- Restricting scalars along an `R`-algebra `A` of the same prime characteristic `p` preserves
restricted Lie algebra structures. -/
@[instance_reducible]
def restrictScalars (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A] (p : ℕ)
    [CharP R p] [CharP A p] [Fact p.Prime] [LieRing L] [LieAlgebra A L]
    [RestrictedLieAlgebra A p L] :
    RestrictedLieAlgebra R p (RestrictScalars R A L) where
  pMap x :=
    (RestrictScalars.addEquiv R A L).symm
      (pMap (R := A) (p := p) (RestrictScalars.addEquiv R A L x))
  pMap_smul' c x := by
    apply (RestrictScalars.addEquiv R A L).injective
    change pMap (R := A) (p := p) (algebraMap R A c • RestrictScalars.addEquiv R A L x) =
      algebraMap R A (c ^ p) • pMap (R := A) (p := p) (RestrictScalars.addEquiv R A L x)
    rw [pMap_smul, map_pow]
  lie_pMap' x y := by
    apply (RestrictScalars.addEquiv R A L).injective
    change ⁅RestrictScalars.addEquiv R A L x,
        pMap (R := A) (p := p) (RestrictScalars.addEquiv R A L y)⁆ =
      RestrictScalars.addEquiv R A L ((fun z ↦ ⁅z, y⁆)^[p] x)
    have hiter : ∀ k : ℕ,
        RestrictScalars.addEquiv R A L ((fun z ↦ ⁅z, y⁆)^[k] x) =
          (fun z ↦ ⁅z, RestrictScalars.addEquiv R A L y⁆)^[k]
            (RestrictScalars.addEquiv R A L x) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    rw [hiter p, lie_pMap]
  pMap_add' x y := by
    apply (RestrictScalars.addEquiv R A L).injective
    have hjac : RestrictScalars.addEquiv R A L
          (LieAlgebra.jacobsonSum (RestrictScalars R A L) p x y) =
        LieAlgebra.jacobsonSum L p
          (RestrictScalars.addEquiv R A L x) (RestrictScalars.addEquiv R A L y) := by
      let e : RestrictScalars R A L →+ L := (RestrictScalars.addEquiv R A L).toAddMonoidHom
      exact LieAlgebra.map_jacobsonSum_of_addMonoidHom e (fun _ _ ↦ rfl) p x y
    change pMap (R := A) (p := p)
          (RestrictScalars.addEquiv R A L x + RestrictScalars.addEquiv R A L y) =
        pMap (R := A) (p := p) (RestrictScalars.addEquiv R A L x) +
          pMap (R := A) (p := p) (RestrictScalars.addEquiv R A L y) +
          RestrictScalars.addEquiv R A L
            (LieAlgebra.jacobsonSum (RestrictScalars R A L) p x y)
    rw [pMap_add, hjac]

/-- Definitional unfolding of `pMap` on `RestrictScalars R A L`. -/
theorem pMap_restrictScalars_def {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] [CharP A p] [Fact p.Prime] [LieRing L] [LieAlgebra A L]
    [RestrictedLieAlgebra A p L] (x : RestrictScalars R A L) :
    let _ := restrictScalars R A L p
    pMap (R := R) (p := p) x =
      (RestrictScalars.addEquiv R A L).symm
        (pMap (R := A) (p := p) (RestrictScalars.addEquiv R A L x)) := by
  rfl

/-- Evaluation of `RestrictScalars.addEquiv` on `pMap` under
`RestrictedLieAlgebra.restrictScalars`. -/
@[simp]
theorem addEquiv_pMap_restrictScalars {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [CharP R p] [CharP A p] [Fact p.Prime] [LieRing L] [LieAlgebra A L]
    [RestrictedLieAlgebra A p L] (x : RestrictScalars R A L) :
    let _ := restrictScalars R A L p
    RestrictScalars.addEquiv R A L (pMap (R := R) (p := p) x) =
      pMap (R := A) (p := p) (RestrictScalars.addEquiv R A L x) := by
  rfl

end RestrictScalars

end RestrictedLieAlgebra

/-! ### Part 2: Characteristic-Two Formal Power-Series 2-Map -/

namespace FormalSeriesModule

section CharTwoPowerSeries

/-- Scoped characteristic-`p` instance on univariate formal power series `R⟦X⟧`. -/
scoped instance instCharPPowerSeries {R : Type*} [CommSemiring R] {p : ℕ} [CharP R p] :
    CharP R⟦X⟧ p :=
  charP_of_injective_ringHom PowerSeries.C_injective p

variable {R L : Type*} [CommRing R] [CharP R 2]
  [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L]

/-- The characteristic-`2` restricted `2`-map on formal power series `FormalSeriesModule R L`:
its `n`-th coefficient is `(x_{n/2})^[2]` (when `n` is even) plus
`∑_{i + j = n, i < j} ⁅x_i, x_j⁆`. -/
noncomputable def pMapSeries (x : FormalSeriesModule R L) : FormalSeriesModule R L :=
  ⟨fun n ↦
    (if Even n then RestrictedLieAlgebra.pMap (R := R) (p := 2) (x.coeff (n / 2)) else 0) +
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        if ij.1 < ij.2 then ⁅x.coeff ij.1, x.coeff ij.2⁆ else 0⟩

/-- Definitional unfolding of `FormalSeriesModule.pMapSeries`. -/
theorem pMapSeries_def (x : FormalSeriesModule R L) :
    pMapSeries x =
      ⟨fun n ↦
        (if Even n then
          RestrictedLieAlgebra.pMap (R := R) (p := 2) (x.coeff (n / 2))
        else 0) +
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            if ij.1 < ij.2 then ⁅x.coeff ij.1, x.coeff ij.2⁆ else 0⟩ := by
  rfl

/-- `n`-th coefficient formula for `FormalSeriesModule.pMapSeries`. -/
@[simp, grind =]
theorem coeff_pMapSeries (x : FormalSeriesModule R L) (n : ℕ) :
    (pMapSeries x).coeff n =
      (if Even n then RestrictedLieAlgebra.pMap (R := R) (p := 2) (x.coeff (n / 2)) else 0) +
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.1 < ij.2 then ⁅x.coeff ij.1, x.coeff ij.2⁆ else 0 := by
  rfl

/-- `Finset.range` expression for the `n`-th coefficient of `FormalSeriesModule.pMapSeries`. -/
theorem coeff_pMapSeries_range (x : FormalSeriesModule R L) (n : ℕ) :
    (pMapSeries x).coeff n =
      (if Even n then RestrictedLieAlgebra.pMap (R := R) (p := 2) (x.coeff (n / 2)) else 0) +
        ∑ i ∈ Finset.range n,
          if i < n - i then ⁅x.coeff i, x.coeff (n - i)⁆ else 0 := by
  rw [coeff_pMapSeries, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp

/-- Characteristic-`2` parity weight form `((n + 1 : ℕ) : R) • ...` for the `n`-th coefficient
of `FormalSeriesModule.pMapSeries`. -/
theorem coeff_pMapSeries_natCast_smul (x : FormalSeriesModule R L) (n : ℕ) :
    (pMapSeries x).coeff n =
      ((n + 1 : ℕ) : R) • RestrictedLieAlgebra.pMap (R := R) (p := 2) (x.coeff (n / 2)) +
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.1 < ij.2 then ⁅x.coeff ij.1, x.coeff ij.2⁆ else 0 := by
  rw [coeff_pMapSeries]
  congr 1
  by_cases hn : Even n <;> simp [hn, CharTwo.natCast_eq_ite, Nat.even_add_one]

@[simp, grind =]
theorem pMapSeries_zero : pMapSeries (0 : FormalSeriesModule R L) = 0 := by
  ext n
  simp [coeff_pMapSeries]

@[simp, grind =]
theorem pMapSeries_single (k : ℕ) (u : L) :
    pMapSeries (single (R := R) k u) =
      single (2 * k) (RestrictedLieAlgebra.pMap (R := R) (p := 2) u) := by
  ext n
  rw [coeff_pMapSeries, coeff_single]
  have hsum : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      if ij.1 < ij.2 then
        ⁅(single (R := R) k u).coeff ij.1, (single (R := R) k u).coeff ij.2⁆
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    split_ifs with hij
    · simp only [coeff_single]
      split_ifs with h1 h2
      · omega
      · exact lie_zero _
      · exact zero_lie _
      · exact zero_lie _
    · rfl
  rw [hsum, add_zero]
  by_cases hn : n = 2 * k
  · subst hn
    simp [coeff_single]
  · rw [coeff_single, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    by_cases hev : Even n
    · obtain ⟨m, rfl⟩ := hev
      have hdiv : (m + m) / 2 ≠ k := by omega
      simp [hdiv]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]

@[simp, grind =]
theorem pMapSeries_inl (u : L) :
    pMapSeries (inl (R := R) u) = inl (RestrictedLieAlgebra.pMap (R := R) (p := 2) u) :=
  pMapSeries_single 0 u

omit [CharP R 2] [RestrictedLieAlgebra R 2 L] in
private lemma coeff_formalBracket_trivial (x y : FormalSeriesModule R L) (n : ℕ) :
    (formalBracket LieAlgebra.trivialFormalSeries x y).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅x.coeff ij.1, y.coeff ij.2⁆ := by
  rw [coeff_formalBracket]
  refine Finset.sum_congr rfl fun pb _ ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [LieAlgebra.trivialFormalSeries_succ]
    simp
  · simp

private lemma coeff_pMapSeries_congr_of_le {x x' : FormalSeriesModule R L} {N n : ℕ}
    (hn : n ≤ N) (hx : ∀ k ≤ N, x.coeff k = x'.coeff k) :
    (pMapSeries x).coeff n = (pMapSeries x').coeff n := by
  simp only [coeff_pMapSeries]
  congr 1
  · split_ifs with hev
    · rw [hx (n / 2) (by omega)]
    · rfl
  · refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    split_ifs
    · rw [hx ij.1 (by omega), hx ij.2 (by omega)]
    · rfl

omit [CharP R 2] [RestrictedLieAlgebra R 2 L] in
private lemma coeff_smul_congr_of_le {φ φ' : R⟦X⟧} {x : FormalSeriesModule R L} {N n : ℕ}
    (hn : n ≤ N) (hφ : ∀ k ≤ N, PowerSeries.coeff k φ = PowerSeries.coeff k φ') :
    (φ • x).coeff n = (φ' • x).coeff n := by
  simp only [coeff_smul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hφ ij.1 (by omega)]

/-- Addition formula for `FormalSeriesModule.pMapSeries` under `trivialFormalSeries`. -/
theorem pMapSeries_add (x y : FormalSeriesModule R L) :
    pMapSeries (x + y) =
      pMapSeries x + pMapSeries y + formalBracket LieAlgebra.trivialFormalSeries x y := by
  ext n
  rw [coeff_pMapSeries, coeff_add, coeff_add, coeff_add, coeff_pMapSeries, coeff_pMapSeries,
    coeff_formalBracket_trivial]
  simp only [coeff_add]
  have heven : (if Even n then
        RestrictedLieAlgebra.pMap (R := R) (p := 2) (x.coeff (n / 2) + y.coeff (n / 2))
      else 0) =
      (if Even n then RestrictedLieAlgebra.pMap (R := R) (p := 2) (x.coeff (n / 2)) else 0) +
      (if Even n then RestrictedLieAlgebra.pMap (R := R) (p := 2) (y.coeff (n / 2)) else 0) +
      (if Even n then ⁅x.coeff (n / 2), y.coeff (n / 2)⁆ else 0) := by
    split_ifs
    · exact RestrictedLieAlgebra.pMap_add_charTwo _ _
    · simp
  have hoff : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        if ij.1 < ij.2 then
          ⁅x.coeff ij.1 + y.coeff ij.1, x.coeff ij.2 + y.coeff ij.2⁆
        else 0) =
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        if ij.1 < ij.2 then ⁅x.coeff ij.1, x.coeff ij.2⁆ else 0) +
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        if ij.1 < ij.2 then ⁅y.coeff ij.1, y.coeff ij.2⁆ else 0) +
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        if ij.1 < ij.2 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0) +
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        if ij.2 < ij.1 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0) := by
    have hsplit : ∀ ij : ℕ × ℕ,
        (if ij.1 < ij.2 then
          ⁅x.coeff ij.1 + y.coeff ij.1, x.coeff ij.2 + y.coeff ij.2⁆
        else 0) =
        (if ij.1 < ij.2 then ⁅x.coeff ij.1, x.coeff ij.2⁆ else 0) +
        (if ij.1 < ij.2 then ⁅y.coeff ij.1, y.coeff ij.2⁆ else 0) +
        (if ij.1 < ij.2 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0) +
        (if ij.1 < ij.2 then ⁅y.coeff ij.1, x.coeff ij.2⁆ else 0) := by
      intro ij
      split_ifs
      · simp only [add_lie, lie_add]; abel
      · simp
    have hswap : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.1 < ij.2 then ⁅y.coeff ij.1, x.coeff ij.2⁆ else 0) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.2 < ij.1 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0 := by
      rw [← Finset.Nat.sum_antidiagonal_swap (n := n)
        (f := fun ij ↦ if ij.1 < ij.2 then ⁅y.coeff ij.1, x.coeff ij.2⁆ else 0)]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      dsimp only [Prod.swap]
      split_ifs
      · rw [← lie_skew (x.coeff ij.1), neg_eq_self_charTwo (R := R)]
      · rfl
    simp_rw [hsplit, Finset.sum_add_distrib, hswap]
  have hdiag : (if Even n then ⁅x.coeff (n / 2), y.coeff (n / 2)⁆ else 0) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        if ij.1 = ij.2 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0 := by
    by_cases hev : Even n
    · obtain ⟨k, rfl⟩ := hev
      have hmem : (k, k) ∈ Finset.HasAntidiagonal.antidiagonal (k + k) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k, rfl⟩ h), Finset.sum_eq_single (k, k)]
      · simp [show (k + k) / 2 = k by omega]
      · intro ij hij hne
        have hij_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [ite_eq_right_iff]
        intro heq
        exact False.elim (hne (Prod.ext (by omega) (by omega)))
      · intro h; exact (h hmem).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), eq_comm]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hij_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [ite_eq_right_iff]
      intro heq
      exact False.elim (hev ⟨ij.1, by omega⟩)
  have hcomb : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        if ij.1 < ij.2 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0) +
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        if ij.1 = ij.2 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0) +
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        if ij.2 < ij.1 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅x.coeff ij.1, y.coeff ij.2⁆ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rcases lt_trichotomy ij.1 ij.2 with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne.symm, h.not_gt]
  rw [heven, hoff]
  have hreass : ((if Even n then RestrictedLieAlgebra.pMap (R := R) (p := 2) (x.coeff (n / 2))
        else 0) +
      (if Even n then RestrictedLieAlgebra.pMap (R := R) (p := 2) (y.coeff (n / 2)) else 0) +
      (if Even n then ⁅x.coeff (n / 2), y.coeff (n / 2)⁆ else 0)) +
      ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.1 < ij.2 then ⁅x.coeff ij.1, x.coeff ij.2⁆ else 0) +
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.1 < ij.2 then ⁅y.coeff ij.1, y.coeff ij.2⁆ else 0) +
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.1 < ij.2 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0) +
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.2 < ij.1 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0)) =
      ((if Even n then RestrictedLieAlgebra.pMap (R := R) (p := 2) (x.coeff (n / 2)) else 0) +
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.1 < ij.2 then ⁅x.coeff ij.1, x.coeff ij.2⁆ else 0) +
      ((if Even n then RestrictedLieAlgebra.pMap (R := R) (p := 2) (y.coeff (n / 2)) else 0) +
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.1 < ij.2 then ⁅y.coeff ij.1, y.coeff ij.2⁆ else 0) +
      ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.1 < ij.2 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0) +
        (if Even n then ⁅x.coeff (n / 2), y.coeff (n / 2)⁆ else 0) +
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          if ij.2 < ij.1 then ⁅x.coeff ij.1, y.coeff ij.2⁆ else 0)) := by
    abel
  rw [hreass, hdiag, hcomb]

omit [CharP R 2] [RestrictedLieAlgebra R 2 L] in
private lemma coeff_monomial_smul (i : ℕ) (a : R) (x : FormalSeriesModule R L) (k : ℕ) :
    ((PowerSeries.monomial i a : R⟦X⟧) • x).coeff k =
      if i ≤ k then a • x.coeff (k - i) else 0 := by
  rw [coeff_smul]
  by_cases hik : i ≤ k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h), Finset.sum_eq_single (i, k - i)]
    · rw [PowerSeries.coeff_monomial_same]
    · rintro ⟨p, q⟩ hpq hne
      rw [PowerSeries.coeff_monomial]
      split_ifs with hpi
      · have hpq_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
        exact False.elim (hne (Prod.ext hpi (by omega)))
      · rw [zero_smul]
    · intro hnot
      exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hpq_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    rw [PowerSeries.coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_smul]

private lemma pMapSeries_monomial_smul (i : ℕ) (a : R) (x : FormalSeriesModule R L) :
    pMapSeries ((PowerSeries.monomial i a : R⟦X⟧) • x) =
      ((PowerSeries.monomial i a : R⟦X⟧) ^ 2) • pMapSeries x := by
  ext k
  rw [PowerSeries.monomial_pow, coeff_monomial_smul, coeff_pMapSeries]
  by_cases hk : 2 * i ≤ k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * i + m := ⟨k - 2 * i, by omega⟩
    rw [Nat.add_sub_cancel_left]
    have hev : (if Even (2 * i + m) then
          RestrictedLieAlgebra.pMap (R := R) (p := 2)
            (((PowerSeries.monomial i a : R⟦X⟧) • x).coeff ((2 * i + m) / 2))
        else 0) =
        if Even m then
          a ^ 2 • RestrictedLieAlgebra.pMap (R := R) (p := 2) (x.coeff (m / 2))
        else 0 := by
      have hev_iff : Even (2 * i + m) ↔ Even m := by simp [Nat.even_add]
      by_cases hm : Even m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hev_iff.mpr hm) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hm h), coeff_monomial_smul,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
          show (2 * i + m) / 2 - i = m / 2 by omega, RestrictedLieAlgebra.pMap_smul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hev_iff.mp h) hm),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    have hfilterL : (∑ pq ∈ Finset.HasAntidiagonal.antidiagonal (2 * i + m),
          if pq.1 < pq.2 then
            ⁅((PowerSeries.monomial i a : R⟦X⟧) • x).coeff pq.1,
             ((PowerSeries.monomial i a : R⟦X⟧) • x).coeff pq.2⁆
          else 0) =
        ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (2 * i + m)).filter
            (fun pq ↦ i ≤ pq.1 ∧ pq.1 < pq.2),
          ⁅a • x.coeff (pq.1 - i), a • x.coeff (pq.2 - i)⁆ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      simp only [coeff_monomial_smul]
      by_cases h1 : i ≤ pq.1
      · by_cases h12 : pq.1 < pq.2
        · have h2 : i ≤ pq.2 := le_trans h1 h12.le
          simp [h1, h12, h2]
        · simp [h12]
      · by_cases h12 : pq.1 < pq.2
        · simp [h1, h12]
        · simp [h12]
    have hfilterR : (a ^ 2 • ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal m,
          if uv.1 < uv.2 then ⁅x.coeff uv.1, x.coeff uv.2⁆ else 0) =
        ∑ uv ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun uv ↦ uv.1 < uv.2),
          a ^ 2 • ⁅x.coeff uv.1, x.coeff uv.2⁆ := by
      rw [Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      split_ifs <;> simp
    have hsum : (∑ pq ∈ Finset.HasAntidiagonal.antidiagonal (2 * i + m),
          if pq.1 < pq.2 then
            ⁅((PowerSeries.monomial i a : R⟦X⟧) • x).coeff pq.1,
             ((PowerSeries.monomial i a : R⟦X⟧) • x).coeff pq.2⁆
          else 0) =
        a ^ 2 • ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal m,
          if uv.1 < uv.2 then ⁅x.coeff uv.1, x.coeff uv.2⁆ else 0 := by
      rw [hfilterL, hfilterR]
      refine Finset.sum_bij'
        (fun pq _ ↦ (pq.1 - i, pq.2 - i))
        (fun uv _ ↦ (i + uv.1, i + uv.2))
        (fun pq hpq ↦ ?_) (fun uv huv ↦ ?_)
        (fun pq hpq ↦ ?_) (fun uv huv ↦ ?_) (fun pq hpq ↦ ?_)
      · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hpq ⊢
        omega
      · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at huv ⊢
        omega
      · ext <;> simp only [Finset.mem_filter,
          Finset.HasAntidiagonal.mem_antidiagonal] at hpq <;> omega
      · ext <;> omega
      · rw [smul_lie, lie_smul, smul_smul, sq]
    rw [hev, hsum, coeff_pMapSeries, smul_add]
    congr 1
    split_ifs <;> simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    have hev0 : (if Even k then
          RestrictedLieAlgebra.pMap (R := R) (p := 2)
            (((PowerSeries.monomial i a : R⟦X⟧) • x).coeff (k / 2))
        else 0) = 0 := by
      split_ifs with hev
      · obtain ⟨m, rfl⟩ := hev
        rw [coeff_monomial_smul, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          RestrictedLieAlgebra.pMap_zero]
      · rfl
    have hsum0 : (∑ pq ∈ Finset.HasAntidiagonal.antidiagonal k,
          if pq.1 < pq.2 then
            ⁅((PowerSeries.monomial i a : R⟦X⟧) • x).coeff pq.1,
             ((PowerSeries.monomial i a : R⟦X⟧) • x).coeff pq.2⁆
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      have hpq_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      split_ifs with hlt
      · rw [coeff_monomial_smul, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_lie]
      · rfl
    rw [hev0, hsum0, add_zero]

private lemma pMapSeries_sum_monomial_smul (c : ℕ → R) (x : FormalSeriesModule R L) (n : ℕ) :
    pMapSeries ((∑ k ∈ Finset.range n, (PowerSeries.monomial k (c k) : R⟦X⟧)) • x) =
      ((∑ k ∈ Finset.range n, (PowerSeries.monomial k (c k) : R⟦X⟧)) ^ 2) • pMapSeries x := by
  let _ : CharP R⟦X⟧ 2 := instCharPPowerSeries
  have hself :
      formalBracket (LieAlgebra.trivialFormalSeries (R := R) (L := L)) x x = 0 :=
    (LieAlgebra.isFormalDeformation_trivialFormalSeries (R := R)
      (L := L)).isLieBracket_formalBracket.1 x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_smul, pMapSeries_add, ih, pMapSeries_monomial_smul]
    simp only [map_smul, LinearMap.smul_apply, hself, smul_zero, add_zero, add_pow_char,
      add_smul]

/-- `2`-semilinearity of `FormalSeriesModule.pMapSeries` under `R⟦X⟧`-scalar multiplication:
`pMapSeries (φ • x) = φ ^ 2 • pMapSeries x`. -/
theorem pMapSeries_smul (φ : R⟦X⟧) (x : FormalSeriesModule R L) :
    pMapSeries (φ • x) = φ ^ 2 • pMapSeries x := by
  ext n
  let ψ : R⟦X⟧ := ∑ k ∈ Finset.range (n + 1), PowerSeries.monomial k (PowerSeries.coeff k φ)
  have hcoeff : ∀ k ≤ n, PowerSeries.coeff k φ = PowerSeries.coeff k ψ := fun k hk ↦ by
    simp only [ψ, map_sum, PowerSeries.coeff_monomial]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk'; exact (hk' (Finset.mem_range.mpr (by omega))).elim
  have hcoeff2 : ∀ k ≤ n, PowerSeries.coeff k (φ ^ 2) = PowerSeries.coeff k (ψ ^ 2) :=
    fun k hk ↦ by
    rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [hcoeff ij.1 (by omega), hcoeff ij.2 (by omega)]
  calc (pMapSeries (φ • x)).coeff n
      = (pMapSeries (ψ • x)).coeff n :=
        coeff_pMapSeries_congr_of_le le_rfl
          (fun k hk ↦ coeff_smul_congr_of_le (N := k) le_rfl fun j hj ↦
            hcoeff j (le_trans hj hk))
    _ = (ψ ^ 2 • pMapSeries x).coeff n := by rw [pMapSeries_sum_monomial_smul]
    _ = (φ ^ 2 • pMapSeries x).coeff n :=
        coeff_smul_congr_of_le le_rfl fun k hk ↦ (hcoeff2 k hk).symm

omit [CharP R 2] [RestrictedLieAlgebra R 2 L] in
private lemma coeff_formalBracket_trivial_inl (y : FormalSeriesModule R L) (v : L) (n : ℕ) :
    (formalBracket LieAlgebra.trivialFormalSeries y (inl v)).coeff n = ⁅y.coeff n, v⁆ := by
  rw [coeff_formalBracket_trivial, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hnk : n - k ≠ 0 := by rw [Finset.mem_range_succ_iff] at hk; omega
    simp [hnk]
  · simp

private lemma formalBracket_trivial_pMapSeries_inl (x : FormalSeriesModule R L) (u : L) :
    formalBracket LieAlgebra.trivialFormalSeries x (pMapSeries (inl u)) =
      formalBracket LieAlgebra.trivialFormalSeries
        (formalBracket LieAlgebra.trivialFormalSeries x (inl u)) (inl u) := by
  ext n
  rw [pMapSeries_inl, coeff_formalBracket_trivial_inl, coeff_formalBracket_trivial_inl,
    coeff_formalBracket_trivial_inl, RestrictedLieAlgebra.lie_pMap]
  rfl

private lemma formalBracket_trivial_pMapSeries_trunc (x y : FormalSeriesModule R L) (N : ℕ) :
    formalBracket LieAlgebra.trivialFormalSeries x (pMapSeries (trunc N y)) =
      formalBracket LieAlgebra.trivialFormalSeries
        (formalBracket LieAlgebra.trivialFormalSeries x (trunc N y)) (trunc N y) := by
  let B := formalBracket (LieAlgebra.trivialFormalSeries (R := R) (L := L))
  have hdef :=
    (LieAlgebra.isFormalDeformation_trivialFormalSeries (R := R)
      (L := L)).isLieBracket_formalBracket
  have hstep : ∀ (y₁ y₂ : FormalSeriesModule R L),
      (∀ z, B z (pMapSeries y₁) = B (B z y₁) y₁) →
      (∀ z, B z (pMapSeries y₂) = B (B z y₂) y₂) →
      ∀ z, B z (pMapSeries (y₁ + y₂)) = B (B z (y₁ + y₂)) (y₁ + y₂) := by
    intro y₁ y₂ hy₁ hy₂ z
    have hadd : pMapSeries (y₁ + y₂) = pMapSeries y₁ + pMapSeries y₂ + B y₁ y₂ :=
      pMapSeries_add y₁ y₂
    rw [hadd, map_add (B z), map_add (B z), hy₁ z, hy₂ z,
      map_add (B z), map_add B, LinearMap.add_apply,
      map_add (B (B z y₁)), map_add (B (B z y₂))]
    have hjac : B z (B y₁ y₂) + B y₁ (B y₂ z) + B y₂ (B z y₁) = 0 := hdef.2 z y₁ y₂
    have hskew (a b : FormalSeriesModule R L) : B a b = B b a := by
      change formalBracket _ a b = formalBracket _ b a
      rw [hdef.skew a b, neg_eq_self_charTwo (R := R)]
    have hzb : B z (B y₁ y₂) = B (B z y₂) y₁ + B (B z y₁) y₂ := by
      rw [← neg_eq_self_charTwo (R := R) (B (B z y₂) y₁ + B (B z y₁) y₂),
        eq_neg_iff_add_eq_zero, ← add_assoc, hskew (B z y₂) y₁, hskew z y₂, hskew (B z y₁) y₂]
      exact hjac
    rw [hzb]; abel
  have hmon : ∀ (k : ℕ) (u : L) (z : FormalSeriesModule R L),
      B z (pMapSeries ((PowerSeries.X : R⟦X⟧) ^ k • inl u)) =
        B (B z ((PowerSeries.X : R⟦X⟧) ^ k • inl u))
          ((PowerSeries.X : R⟦X⟧) ^ k • inl u) := by
    intro k u z
    rw [pMapSeries_smul, map_smul (B z), formalBracket_trivial_pMapSeries_inl,
      map_smul (B z), map_smul B, LinearMap.smul_apply, map_smul, smul_smul, sq]
  induction N generalizing x with
  | zero =>
    rw [trunc_def, Finset.range_one, Finset.sum_singleton]
    exact hmon 0 (y.coeff 0) x
  | succ N ih =>
    rw [trunc_def, Finset.sum_range_succ, ← trunc_def]
    exact hstep (trunc N y) _ (fun z ↦ ih z) (fun z ↦ hmon (N + 1) (y.coeff (N + 1)) z) x

/-- Adjoint square identity for `FormalSeriesModule.pMapSeries` under `trivialFormalSeries`:
`⁅x, pMapSeries y⁆ = ⁅⁅x, y⁆, y⁆`. -/
theorem formalBracket_trivial_pMapSeries (x y : FormalSeriesModule R L) :
    formalBracket LieAlgebra.trivialFormalSeries x (pMapSeries y) =
      formalBracket LieAlgebra.trivialFormalSeries
        (formalBracket LieAlgebra.trivialFormalSeries x y) y := by
  ext n
  have h1 : (formalBracket LieAlgebra.trivialFormalSeries x (pMapSeries y)).coeff n =
      (formalBracket LieAlgebra.trivialFormalSeries x (pMapSeries (trunc n y))).coeff n :=
    coeff_formalBracket_congr_of_le le_rfl (fun _ _ ↦ rfl) fun k hk ↦
      coeff_pMapSeries_congr_of_le (N := k) le_rfl fun j hj ↦
        (coeff_trunc_of_le (le_trans hj hk) y).symm
  have h2 : (formalBracket LieAlgebra.trivialFormalSeries
        (formalBracket LieAlgebra.trivialFormalSeries x y) y).coeff n =
      (formalBracket LieAlgebra.trivialFormalSeries
        (formalBracket LieAlgebra.trivialFormalSeries x (trunc n y)) (trunc n y)).coeff n :=
    coeff_formalBracket_congr_of_le le_rfl
      (fun k hk ↦ coeff_formalBracket_congr_of_le (N := k) le_rfl (fun _ _ ↦ rfl) fun j hj ↦
        (coeff_trunc_of_le (le_trans hj hk) y).symm)
      (fun k hk ↦ (coeff_trunc_of_le hk y).symm)
  rw [h1, h2, formalBracket_trivial_pMapSeries_trunc]

end CharTwoPowerSeries

end FormalSeriesModule

namespace LieAlgebra.FormalDeformation

section CharTwoRestricted

open scoped FormalSeriesModule

/-- In characteristic `2`, the undeformed formal power-series Lie algebra
`FormalDeformation isFormalDeformation_trivialFormalSeries` is a restricted Lie algebra over
`R⟦X⟧` with `pMap` given by `FormalSeriesModule.pMapSeries`. -/
@[instance_reducible]
noncomputable def trivialRestrictedLieAlgebraPowerSeries
    {R L : Type*} [CommRing R] [CharP R 2]
    [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L] :
    RestrictedLieAlgebra R⟦X⟧ 2
      (FormalDeformation (isFormalDeformation_trivialFormalSeries (R := R) (L := L))) where
  pMap x := ⟨FormalSeriesModule.pMapSeries x.toVal⟩
  pMap_smul' c x := OfLieBracket.ext (FormalSeriesModule.pMapSeries_smul c x.toVal)
  lie_pMap' x y := OfLieBracket.ext <| by
    change FormalSeriesModule.formalBracket trivialFormalSeries x.toVal
        (FormalSeriesModule.pMapSeries y.toVal) =
      ((fun z ↦ ⁅z, y⁆)^[2] x).toVal
    rw [FormalSeriesModule.formalBracket_trivial_pMapSeries, Function.iterate_succ_apply',
      Function.iterate_one, OfLieBracket.toVal_bracket, OfLieBracket.toVal_bracket]
  pMap_add' x y := OfLieBracket.ext <| by
    let _ :=
      (isFormalDeformation_trivialFormalSeries (R := R) (L := L)).isLieBracket_formalBracket
    let _ : CharP R⟦X⟧ 2 := FormalSeriesModule.instCharPPowerSeries
    have h2 : ∀ z : FormalDeformation
        (isFormalDeformation_trivialFormalSeries (R := R) (L := L)), 2 • z = 0 := fun z ↦ by
      rw [two_nsmul, ← two_smul R⟦X⟧, CharTwo.two_eq_zero, zero_smul]
    rw [OfLieBracket.toVal_add, OfLieBracket.toVal_add, OfLieBracket.toVal_add,
      FormalSeriesModule.pMapSeries_add, LieAlgebra.jacobsonSum_two_eq_lie h2,
      OfLieBracket.toVal_bracket]

@[simp]
theorem toVal_pMap_trivialPowerSeries
    {R L : Type*} [CommRing R] [CharP R 2]
    [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L]
    (x : FormalDeformation (isFormalDeformation_trivialFormalSeries (R := R) (L := L))) :
    let _ := trivialRestrictedLieAlgebraPowerSeries (R := R) (L := L)
    (RestrictedLieAlgebra.pMap (R := R⟦X⟧) (p := 2) x).toVal =
      FormalSeriesModule.pMapSeries x.toVal := by
  rfl

/-- Base-ring `RestrictedLieAlgebra R 2` instance on
`RestrictScalars R R⟦X⟧ (FormalDeformation isFormalDeformation_trivialFormalSeries)`. -/
@[instance_reducible]
noncomputable instance instRestrictedLieAlgebraTrivialRestrictScalars
    {R L : Type*} [CommRing R] [CharP R 2]
    [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L] :
    RestrictedLieAlgebra R 2
      (RestrictScalars R R⟦X⟧
        (FormalDeformation (isFormalDeformation_trivialFormalSeries (R := R) (L := L)))) :=
  let _ := trivialRestrictedLieAlgebraPowerSeries (R := R) (L := L)
  RestrictedLieAlgebra.restrictScalars R R⟦X⟧ _ 2

@[grind =]
theorem toVal_addEquiv_pMap_trivialRestrictScalars
    {R L : Type*} [CommRing R] [CharP R 2]
    [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L]
    (x : RestrictScalars R R⟦X⟧
      (FormalDeformation (isFormalDeformation_trivialFormalSeries (R := R) (L := L)))) :
    ((RestrictScalars.addEquiv R R⟦X⟧ _
      (RestrictedLieAlgebra.pMap (R := R) (p := 2) x))).toVal =
      FormalSeriesModule.pMapSeries (RestrictScalars.addEquiv R R⟦X⟧ _ x).toVal := by
  rfl

section Witness

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] RestrictedLieAlgebra.ofAssociative

/-- Non-vacuity and separation witness for `FormalSeriesModule.pMapSeries` on the non-abelian
restricted Lie algebra `Module.End (ZMod 2) (ZMod 2 × ZMod 2)`: both the even diagonal term
(`coeff 0`) and the odd off-diagonal Lie-bracket term (`coeff 3`) contribute nontrivially. -/
theorem pMapSeries_nonabelian_witness :
    let L := Module.End (ZMod 2) (ZMod 2 × ZMod 2)
    let e₁₂ : L :=
      { toFun := fun v ↦ (v.2, 0)
        map_add' := fun _ _ ↦ (by ext <;> simp)
        map_smul' := fun _ _ ↦ (by ext <;> simp) }
    let e₂₁ : L :=
      { toFun := fun v ↦ (0, v.1)
        map_add' := fun _ _ ↦ (by ext <;> simp)
        map_smul' := fun _ _ ↦ (by ext <;> simp) }
    let s : FormalSeriesModule (ZMod 2) L :=
      FormalSeriesModule.inl (e₁₂ + e₂₁) +
        (PowerSeries.X : (ZMod 2)⟦X⟧) • FormalSeriesModule.inl e₁₂ +
        ((PowerSeries.X : (ZMod 2)⟦X⟧) ^ 2) • FormalSeriesModule.inl e₂₁
    (FormalSeriesModule.pMapSeries s).coeff 0 = 1 ∧
      (FormalSeriesModule.pMapSeries s).coeff 3 = 1 ∧
      (FormalSeriesModule.pMapSeries ((PowerSeries.X : (ZMod 2)⟦X⟧) • s)).coeff 5 = 1 ∧
      (FormalSeriesModule.pMapSeries s).coeff 0 ≠ 0 ∧
      (FormalSeriesModule.pMapSeries s).coeff 3 ≠ 0 := by
  intro L e₁₂ e₂₁ s
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : CharP (ZMod 2) 2 := inferInstance
  let _ := RestrictedLieAlgebra.ofAssociative (ZMod 2) 2 L
  have he12 : ∀ u v : ZMod 2, e₁₂ (u, v) = (v, 0) := fun _ _ ↦ rfl
  have he21 : ∀ u v : ZMod 2, e₂₁ (u, v) = (0, u) := fun _ _ ↦ rfl
  have hsum : RestrictedLieAlgebra.pMap (R := ZMod 2) (p := 2) (L := L) (e₁₂ + e₂₁) = 1 := by
    rw [RestrictedLieAlgebra.pMap_ofAssociative, sq]
    apply LinearMap.ext; rintro ⟨a, b⟩
    change e₁₂ (e₁₂ (a, b) + e₂₁ (a, b)) + e₂₁ (e₁₂ (a, b) + e₂₁ (a, b)) = (a, b)
    simp [he12, he21]
  have hbr : ⁅e₁₂, e₂₁⁆ = (1 : L) := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    change e₁₂ (e₂₁ (a, b)) - e₂₁ (e₁₂ (a, b)) = (a, b)
    simp [he12, he21, neg_eq_self_charTwo (R := ZMod 2)]
  have hs0 : s.coeff 0 = e₁₂ + e₂₁ := by
    simp only [s, FormalSeriesModule.coeff_add, FormalSeriesModule.coeff_inl,
      FormalSeriesModule.coeff_smul_inl, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp
  have hs1 : s.coeff 1 = e₁₂ := by
    simp only [s, FormalSeriesModule.coeff_add, FormalSeriesModule.coeff_inl,
      FormalSeriesModule.coeff_smul_inl, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp
  have hs2 : s.coeff 2 = e₂₁ := by
    simp only [s, FormalSeriesModule.coeff_add, FormalSeriesModule.coeff_inl,
      FormalSeriesModule.coeff_smul_inl, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp
  have hs3 : s.coeff 3 = 0 := by
    simp only [s, FormalSeriesModule.coeff_add, FormalSeriesModule.coeff_inl,
      FormalSeriesModule.coeff_smul_inl, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp
  have hc0 : (FormalSeriesModule.pMapSeries s).coeff 0 = 1 := by
    rw [FormalSeriesModule.coeff_pMapSeries,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : Even 0) h),
      Nat.zero_div, hs0, hsum]
    simp [Finset.HasAntidiagonal.antidiagonal]
  have hc3 : (FormalSeriesModule.pMapSeries s).coeff 3 = 1 := by
    rw [FormalSeriesModule.coeff_pMapSeries_range,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : ¬ Even 3)), zero_add,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [hs0, hs1, hs2, hs3, hbr]
  have hc5 :
      (FormalSeriesModule.pMapSeries ((PowerSeries.X : (ZMod 2)⟦X⟧) • s)).coeff 5 = 1 := by
    rw [FormalSeriesModule.pMapSeries_smul, FormalSeriesModule.coeff_smul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 2]
    · simp only [PowerSeries.coeff_X_pow, ite_true, show 5 - 2 = 3 by omega, one_smul, hc3]
    · intro k _ hk
      simp only [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_smul]
    · simp
  refine ⟨hc0, hc3, hc5, ?_, ?_⟩ <;> intro h
  · have h' := LinearMap.congr_fun (hc0.symm.trans h) (1, 0); simp at h'
  · have h' := LinearMap.congr_fun (hc3.symm.trans h) (1, 0); simp at h'

end Witness

end CharTwoRestricted

end LieAlgebra.FormalDeformation

end
