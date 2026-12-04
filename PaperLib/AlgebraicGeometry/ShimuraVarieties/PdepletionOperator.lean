module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The p-Depletion Projector on Serre-Tate Expansions over Unitary Shimura Varieties

Following N. M. Katz (*Invent. Math.* 49, 1978, Sections 5.1-5.3) and E. Eischen, M. Harris,
J.-S. Li, and C. Skinner (*Forum Math. Pi* 8, e9, 2020, Sections 4.5-4.6, Proposition 4.6.4),
this module formalizes the `p`-depletion projector `f ↦ f - V_p (U_p f)` on rank-`(r * s)`
Serre-Tate expansions in `MvPowerSeries (Fin r × Fin s) R` over unitary PEL Shimura varieties of
signature `(r, s)` (`2 ≤ r`, `2 ≤ s`, `4 ≤ r * s`) at an odd split prime `p ≥ 3`.

## Main declarations

- `DepletionGrid`, `IsPelGrid`, `pelGridFive`, `pelGridSeven`: unitary PEL signature grids with
  `4 ≤ gridDim G`, `Odd G.splitPrime`, and `81 ≤ gridTorsionCard G`.
- `gridIndexGcd`, `IsGridDivisible`, `IsPrimeGrid`, `IsStrictCoprime`, `divGridIndex`: lattice
  divisibility and `IsPrimeGrid p β ↔ Nat.Coprime p (gridIndexGcd β)`.
- `muFactorSum`, `muTorsionSum`, `depletionWeight`: `μ_p^(r × s)` character orthogonality sums.
- `uGridOp`, `vGridOp`, `vGridHom`, `pDepleteOp`: Hida-Igusa `U_p`/`V_p` algebra, exactness
  `range (pDepleteOp p) = ker (uGridOp p)`, complementarity `IsCompl`, and torsion-sum agreement.
- `coordDepleteOp`, `strictDepleteOp`, `qDerivOp`, `qLogDerivation`, `splitEulerPoly`,
  `heckeTwistOp`, `heckeStabOp`: inclusion-exclusion depletion, Katz logarithmic derivations mod
  `p ^ k`, split quadratic Euler factor stabilization, and three sharpness counterexamples.
-/

@[expose] public section

namespace AlgebraicGeometry.ShimuraVarieties.PdepletionOperator

/-! ### 1. Canonical PEL Unitary Depletion Grids and Multi-Index Lattice Dichotomy -/

/-- Pure algebraic parameters `(r, s, p)` for a unitary PEL Serre-Tate deformation grid of
signature `(r, s)` at a rational prime `p`. -/
structure DepletionGrid where
  /-- Holomorphic unitary signature component `r`. -/
  rankR : ℕ
  /-- Antiholomorphic unitary signature component `s`. -/
  rankS : ℕ
  /-- Rational prime `p` split in the CM quadratic imaginary field. -/
  splitPrime : ℕ

/-- Extensionality for `DepletionGrid` across its three arithmetic parameters. -/
@[scoped ext] theorem depletionGrid_ext {G H : DepletionGrid} (hr : G.rankR = H.rankR) (hs :
    G.rankS = H.rankS) (hp : G.splitPrime = H.splitPrime) : G = H := by
  cases G
  cases H
  simp only [DepletionGrid.mk.injEq]
  exact ⟨hr, hs, hp⟩
/-- Dimension `r * s` of the Serre-Tate formal deformation torus attached to `G`. -/
def gridDim (G : DepletionGrid) : ℕ := G.rankR * G.rankS
/-- Cardinality `p ^ (r * s)` of the `p`-torsion translation group `μ_p^(r × s)` on the
Serre-Tate torus attached to `G`. -/
def gridTorsionCard (G : DepletionGrid) : ℕ := G.splitPrime ^ gridDim G
/-- Canonical non-degenerate unitary PEL admissibility predicate: `2 ≤ r`, `2 ≤ s`, prime `p`,
and odd split prime `3 ≤ p`. -/
def IsPelGrid (G : DepletionGrid) : Prop := 2 ≤ G.rankR ∧ 2 ≤ G.rankS ∧ Nat.Prime G.splitPrime ∧ 3
    ≤ G.splitPrime
/-- Every admissible unitary PEL grid has Serre-Tate torus dimension at least `4`. -/
theorem isPelGrid_dim_ge_four {G : DepletionGrid} (hG : IsPelGrid G) : 4 ≤ gridDim G := by
  rcases hG with ⟨hr, hs, _, _⟩
  unfold gridDim
  exact Nat.mul_le_mul hr hs
/-- Every admissible unitary PEL grid has an odd rational split prime `p`. -/
theorem isPelGrid_odd_prime {G : DepletionGrid} (hG : IsPelGrid G) : Odd G.splitPrime := by
  rcases hG with ⟨_, _, hp, hp3⟩
  exact hp.odd_of_ne_two (by omega)
/-- Every admissible unitary PEL grid has `p`-torsion translation group of order at least `81`. -/
theorem isPelGrid_card_ge_eightyOne {G : DepletionGrid} (hG : IsPelGrid G) : 81 ≤ gridTorsionCard
    G := by
  have hdim : 4 ≤ gridDim G := isPelGrid_dim_ge_four hG
  rcases hG with ⟨_, _, _, hp3⟩
  unfold gridTorsionCard
  have h1 : 81 ≤ 3 ^ gridDim G := by
    calc
      81 = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ gridDim G := Nat.pow_le_pow_right (by norm_num) hdim
  exact le_trans h1 (Nat.pow_le_pow_left hp3 (gridDim G))
/-- First concrete unitary PEL depletion grid `(r, s, p) = (2, 3, 5)` of torus dimension `6`. -/
def pelGridFive : DepletionGrid := ⟨2, 3, 5⟩
/-- Second concrete unitary PEL depletion grid `(r, s, p) = (4, 6, 7)` of torus dimension `24`. -/
def pelGridSeven : DepletionGrid := ⟨4, 6, 7⟩
/-- `pelGridFive` satisfies the unitary PEL admissibility predicate `IsPelGrid`. -/
theorem isPelGrid_pelGridFive : IsPelGrid pelGridFive := ⟨by decide, by decide, by decide, by
    decide⟩
/-- `pelGridSeven` satisfies the unitary PEL admissibility predicate `IsPelGrid`. -/
theorem isPelGrid_pelGridSeven : IsPelGrid pelGridSeven := ⟨by decide, by decide, by decide, by
    decide⟩
/-- Signature, odd-prime, and torsion-cardinality bounds for `pelGridFive`. -/
theorem pelGridFive_bounds : 2 ≤ DepletionGrid.rankR pelGridFive ∧
    3 ≤ DepletionGrid.rankS pelGridFive ∧ Odd (DepletionGrid.splitPrime pelGridFive) ∧
    15000 < gridTorsionCard pelGridFive :=
  ⟨by decide, by decide, isPelGrid_odd_prime isPelGrid_pelGridFive,
    by norm_num [gridTorsionCard, gridDim, pelGridFive]⟩
/-- Signature, odd-prime, and Serre-Tate dimension bounds for `pelGridSeven`. -/
theorem pelGridSeven_bounds : 4 ≤ DepletionGrid.rankR pelGridSeven ∧
    6 ≤ DepletionGrid.rankS pelGridSeven ∧ Odd (DepletionGrid.splitPrime pelGridSeven) ∧
    24 ≤ gridDim pelGridSeven :=
  ⟨by decide, by decide, isPelGrid_odd_prime isPelGrid_pelGridSeven,
    by norm_num [gridDim, pelGridSeven]⟩
/-- The depletion grids `pelGridFive` and `pelGridSeven` are distinct. -/
theorem pelGridFive_ne_seven : pelGridFive ≠ pelGridSeven := by
  intro h
  have hr : pelGridFive.rankR = pelGridSeven.rankR := congrArg DepletionGrid.rankR h
  norm_num [pelGridFive, pelGridSeven] at hr
/-- Greatest common divisor of all `(r * s)` coordinates of a Serre-Tate character multi-index
`β : (Fin r × Fin s) →₀ ℕ`. -/
noncomputable def gridIndexGcd {r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) : ℕ := Finset.univ.gcd (fun ij
    : Fin r × Fin s => β ij)
/-- Predicate asserting that every coordinate `β (i, j)` of the Serre-Tate multi-index `β` is a
multiple of `p`, i.e. `β ∈ p • ((Fin r × Fin s) →₀ ℕ)`. -/
def IsGridDivisible (p : ℕ) {r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) : Prop := ∀ ij : Fin r × Fin s, p
    ∣ β ij
/-- At least one coordinate `β (i, j)` is not divisible by `p`. -/
def IsPrimeGrid (p : ℕ) {r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) : Prop := ∃ ij : Fin r × Fin s, ¬ (p
    ∣ β ij)
/-- Every coordinate `β (i, j)` is coprime to `p`. -/
def IsStrictCoprime (p : ℕ) {r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) : Prop := ∀ ij : Fin r × Fin s,
    Nat.Coprime p (β ij)
/-- Coordinatewise exact integer quotient `ij ↦ β ij / p` on Serre-Tate multi-indices. -/
noncomputable def divGridIndex (p : ℕ) {r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) : (Fin r × Fin s) →₀ ℕ
    := Finsupp.mapRange (fun n => n / p) (Nat.zero_div p) β
/-- Coordinate evaluation of `divGridIndex`. -/
@[scoped simp] theorem divGridIndex_apply (p : ℕ) {r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) (ij : Fin r
    × Fin s) : divGridIndex p β ij = β ij / p := rfl
/-- The zero multi-index is divisible by every `p : ℕ`. -/
theorem isGridDivisible_zero (p r s : ℕ) : IsGridDivisible p (0 : (Fin r × Fin s) →₀ ℕ) :=
  fun _ => dvd_zero p
/-- Every `p`-scaled multi-index `p • β` satisfies `IsGridDivisible p (p • β)`. -/
theorem isGridDivisible_smul (p : ℕ) {r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) :
    IsGridDivisible p (p • β) := fun ij => dvd_mul_right p (β ij)
/-- Any elementary unit multi-index `Finsupp.single ij 1` is lattice-primitive at a prime `p`. -/
theorem isPrimeGrid_single_one {p r s : ℕ} [Fact (Nat.Prime p)] (ij : Fin r × Fin s) : IsPrimeGrid
    p (Finsupp.single ij 1) := by
  have hp : Nat.Prime p := Fact.out
  refine ⟨ij, ?_⟩
  rw [Finsupp.single_eq_same]
  exact hp.not_dvd_one
/-- Divisibility of every grid entry by `p` is equivalent to `p ∣ gridIndexGcd β`. -/
theorem isGridDivisible_iff_dvd_gcd {p r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) :
    IsGridDivisible p β ↔ p ∣ gridIndexGcd β := by
  rw [gridIndexGcd, Finset.dvd_gcd_iff]
  exact ⟨fun h ij _ => h ij, fun h ij => h ij (Finset.mem_univ ij)⟩
/-- `IsPrimeGrid p β` is the exact logical complement of `IsGridDivisible p β`. -/
theorem isPrimeGrid_iff_not_divisible {p r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) :
    IsPrimeGrid p β ↔ ¬ IsGridDivisible p β := not_forall.symm
/-- For a prime `p`, a Serre-Tate character `β` satisfies `IsPrimeGrid p β` if and only if `p`
is coprime to the lattice gcd `gridIndexGcd β`. -/
theorem isPrimeGrid_iff_coprime {p r s : ℕ} [Fact (Nat.Prime p)] (β : (Fin r × Fin s) →₀ ℕ) :
    IsPrimeGrid p β ↔ Nat.Coprime p (gridIndexGcd β) := by
  have hp : Nat.Prime p := Fact.out
  rw [hp.coprime_iff_not_dvd, ← isGridDivisible_iff_dvd_gcd, isPrimeGrid_iff_not_divisible]
/-- At any prime `p`, the lattice gcd of a unit basis vector `Finsupp.single ij 1` is coprime
to `p`. -/
theorem coprime_gridIndexGcd_single {p r s : ℕ} [Fact (Nat.Prime p)] (ij : Fin r × Fin s) :
    Nat.Coprime p (gridIndexGcd (Finsupp.single ij 1)) := (isPrimeGrid_iff_coprime (Finsupp.single
    ij 1)).mp (isPrimeGrid_single_one ij)
/-- Entrywise coprimality holds whenever every coordinate of `β` equals `1`. -/
theorem isStrictCoprime_of_ones {p r s : ℕ} {β : (Fin r × Fin s) →₀ ℕ} (hβ : ∀ ij : Fin r × Fin s,
    β ij = 1) : IsStrictCoprime p β := by
  intro ij
  rw [hβ ij]
  exact Nat.coprime_one_right p
/-- On a nonempty grid (`1 ≤ r`, `1 ≤ s`), entrywise coprimality to a prime `p` implies lattice
primitivity `IsPrimeGrid p β`. -/
theorem isStrictCoprime_imp_primeGrid {p r s : ℕ} [Fact (Nat.Prime p)] (hr : 1 ≤ r) (hs : 1 ≤ s)
    {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsStrictCoprime p β) : IsPrimeGrid p β := by
  have hp : Nat.Prime p := Fact.out
  let ij₀ : Fin r × Fin s := (⟨0, hr⟩, ⟨0, hs⟩)
  refine ⟨ij₀, ?_⟩
  exact hp.coprime_iff_not_dvd.mp (hβ ij₀)
/-- Dividing `p • β` coordinatewise by `p > 0` recovers `β`. -/
@[scoped simp] theorem divGridIndex_smul {p r s : ℕ} (hp : 0 < p) (β : (Fin r × Fin s) →₀ ℕ) :
    divGridIndex p (p • β) = β := by
  ext ij
  simp [divGridIndex_apply, Nat.mul_div_right _ hp]
/-- Scaling `divGridIndex p β` by `p` recovers any `p`-divisible multi-index `β`. -/
theorem smul_divGridIndex {p r s : ℕ} {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsGridDivisible p β) : p •
    divGridIndex p β = β := by
  ext ij
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, divGridIndex_apply]
  exact Nat.mul_div_cancel' (hβ ij)
/-- Positive coordinate preservation for `divGridIndex` on `p • β`. -/
theorem divGridIndex_pos_at_smul {p r s : ℕ} (hp : 0 < p) {β : (Fin r × Fin s) →₀ ℕ} {ij : Fin r ×
    Fin s} (hpos : 0 < β ij) : 0 < divGridIndex p (p • β) ij := by
  rwa [divGridIndex_smul hp]
private theorem smul_grid_injective {p r s : ℕ} (hp : 0 < p) : Function.Injective (fun β : (Fin r
    × Fin s) →₀ ℕ => p • β) := by
  intro a b hab
  have h := congrArg (divGridIndex p) hab
  rwa [divGridIndex_smul hp, divGridIndex_smul hp] at h

/-! ### 2. Root-of-Unity Torsion-Translation Character Sums and Orthogonality -/

/-- One-variable `μ_p` character sum `∑_{c ∈ ZMod p} (ζ ^ b) ^ c.val` attached to an exponent
`b : ℕ` and root `ζ : R`. -/
def muFactorSum (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (ζ : R) (b : ℕ) : R := ∑ c : ZMod p,
    (ζ ^ b) ^ c.val
/-- Rank-`(r * s)` Serre-Tate `μ_p^(r × s)` torsion-translation character sum `∑_{u : Fin r ×
Fin s → ZMod p} ζ ^ (∑_{i,j} (u (i,j)).val * β (i,j))`. -/
def muTorsionSum (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (ζ : R) {r s : ℕ} (β : (Fin r × Fin
    s) →₀ ℕ) : R := ∑ u : (Fin r × Fin s → ZMod p), ζ ^ (∑ ij : Fin r × Fin s, (u ij).val * β ij)
/-- Normalized characteristic-zero `p`-depletion weight isolating `p`-primitive Fourier-Jacobi
and Serre-Tate modes via the unit `Units.mk0 ((p : K) ^ (r * s))`. -/
noncomputable def depletionWeight (p : ℕ) [NeZero p] {K : Type*} [Field K] [CharZero K] (ζ : K)
    {r s : ℕ} (β : (Fin r × Fin s) →₀ ℕ) : K :=
  1 - (((Units.mk0 ((p : K) ^ (r * s))
    (pow_ne_zero (r * s) (Nat.cast_ne_zero.mpr (NeZero.ne p))))⁻¹ : Kˣ) : K) * muTorsionSum p ζ β
private theorem sum_zmod_val_eq_range (p : ℕ) [NeZero p] {R : Type*} [AddCommMonoid R] (g : ℕ → R)
    : (∑ c : ZMod p, g c.val) = ∑ i ∈ Finset.range p, g i := by
  refine Finset.sum_bij (fun (c : ZMod p) _ => c.val) ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_range.mpr (ZMod.val_lt c)
  · intro c₁ _ c₂ _ hval
    have hcast : ((c₁.val : ℕ) : ZMod p) = ((c₂.val : ℕ) : ZMod p) := by
      rw [hval]
    rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
  · intro i hi
    refine ⟨(i : ZMod p), Finset.mem_univ _, ?_⟩
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  · intro c _
    rfl
/-- At exponent `b = 0`, `muFactorSum p ζ 0` evaluates to `(p : R)` for every `ζ : R`. -/
@[scoped simp] theorem muFactorSum_zero (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (ζ : R) :
    muFactorSum p ζ 0 = (p : R) := by
  unfold muFactorSum
  rw [sum_zmod_val_eq_range]
  simp
/-- When `p ∣ b` and `ζ` is a primitive `p`-th root of unity, `muFactorSum p ζ b = (p : R)`. -/
theorem muFactorSum_of_dvd {p : ℕ} [Fact (Nat.Prime p)] {R : Type*} [CommRing R] {ζ : R} (hζ :
    IsPrimitiveRoot ζ p) {b : ℕ} (hb : p ∣ b) : muFactorSum p ζ b = (p : R) := by
  unfold muFactorSum
  rw [sum_zmod_val_eq_range]
  rcases hb with ⟨k, rfl⟩
  have hpow : ζ ^ (p * k) = 1 := by
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  rw [hpow]
  simp
/-- Over an integral domain, when `¬ (p ∣ b)` and `ζ` is a primitive `p`-th root of unity for a
prime `p`, `muFactorSum p ζ b = 0`. -/
theorem muFactorSum_of_not_dvd {p : ℕ} [Fact (Nat.Prime p)] {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ p) {b : ℕ} (hb : ¬ (p ∣ b)) : muFactorSum p ζ b = 0 := by
  have hp : Nat.Prime p := Fact.out
  unfold muFactorSum
  rw [sum_zmod_val_eq_range]
  have hcop : b.Coprime p := (hp.coprime_iff_not_dvd.mpr hb).symm
  have hprim : IsPrimitiveRoot (ζ ^ b) p := hζ.pow_of_coprime b hcop
  exact hprim.geom_sum_eq_zero hp.one_lt
/-- Tensor-product factorization of `muTorsionSum` across the `r * s` coordinates of `Fin r ×
Fin s`. -/
theorem muTorsionSum_eq_prod (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (ζ : R) {r s : ℕ} (β :
    (Fin r × Fin s) →₀ ℕ) : muTorsionSum p ζ β = ∏ ij : Fin r × Fin s, muFactorSum p ζ (β ij) :=
    by
  unfold muTorsionSum muFactorSum
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl ?_
  intro ij _
  rw [← pow_mul, mul_comm]
/-- At the zero multi-index, `muTorsionSum p ζ 0 = (p : R) ^ (r * s)`. -/
@[scoped simp] theorem muTorsionSum_zero (p : ℕ) [NeZero p] {R : Type*} [CommRing R] (ζ : R) (r s
    : ℕ) : muTorsionSum p ζ (0 : (Fin r × Fin s) →₀ ℕ) = (p : R) ^ (r * s) := by
  rw [muTorsionSum_eq_prod]
  simp [Finset.card_univ, Fintype.card_prod]
/-- On any `p`-divisible multi-index `β`, the `μ_p^(r × s)` character sum equals `(p : R) ^ (r
* s)`. -/
theorem muTorsionSum_of_divisible {p r s : ℕ} [Fact (Nat.Prime p)] {R : Type*} [CommRing R] {ζ :
    R} (hζ : IsPrimitiveRoot ζ p) {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsGridDivisible p β) :
    muTorsionSum p ζ β = (p : R) ^ (r * s) := by
  rw [muTorsionSum_eq_prod]
  have hcongr :
      (∏ ij : Fin r × Fin s, muFactorSum p ζ (β ij)) =
        ∏ ij : Fin r × Fin s, (muFactorSum p ζ 0) := by
    refine Finset.prod_congr rfl ?_
    intro ij _
    rw [muFactorSum_of_dvd hζ (hβ ij), muFactorSum_zero]
  rw [hcongr]
  simp [Finset.card_univ, Fintype.card_prod]
/-- Orthogonality cancellation (Eischen-Harris-Li-Skinner Section 4.6): on any
lattice-primitive multi-index `IsPrimeGrid p β` over a domain, `muTorsionSum p ζ β = 0`. -/
theorem muTorsionSum_of_primeGrid {p r s : ℕ} [Fact (Nat.Prime p)] {R : Type*} [CommRing R]
    [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ p) {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsPrimeGrid p
    β) : muTorsionSum p ζ β = 0 := by
  rw [muTorsionSum_eq_prod]
  rcases hβ with ⟨ij₀, hij₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ ij₀) (muFactorSum_of_not_dvd hζ hij₀)
/-- Equivalent gcd-coprimality formulation of `μ_p^(r × s)` character orthogonality. -/
theorem muTorsionSum_of_coprime {p r s : ℕ} [Fact (Nat.Prime p)] {R : Type*} [CommRing R]
    [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ p) {β : (Fin r × Fin s) →₀ ℕ} (hcop : Nat.Coprime
    p (gridIndexGcd β)) : muTorsionSum p ζ β = 0 := muTorsionSum_of_primeGrid hζ
    ((isPrimeGrid_iff_coprime β).mpr hcop)
/-- In characteristic zero, `(p : K) ^ (r * s) ≠ 0` for any prime `p`. -/
theorem cast_prime_pow_ne_zero (p r s : ℕ) [Fact (Nat.Prime p)] {K : Type*} [Field K] [CharZero K]
    : (p : K) ^ (r * s) ≠ 0 := by
  have hp : Nat.Prime p := Fact.out
  exact pow_ne_zero (r * s) (Nat.cast_ne_zero.mpr hp.ne_zero)
/-- In characteristic zero, `muFactorSum p ζ 0` is a unit in `K`. -/
theorem isUnit_muFactorSum_zero (p : ℕ) [Fact (Nat.Prime p)] {K : Type*} [Field K] [CharZero K] (ζ
    : K) : IsUnit (muFactorSum p ζ 0) := by
  have hp : Nat.Prime p := Fact.out
  rw [muFactorSum_zero]
  exact Ne.isUnit (Nat.cast_ne_zero.mpr hp.ne_zero)
/-- In characteristic zero, `muTorsionSum p ζ 0` is a unit in `K`. -/
theorem isUnit_muTorsionSum_zero (p r s : ℕ) [Fact (Nat.Prime p)] {K : Type*} [Field K] [CharZero
    K] (ζ : K) : IsUnit (muTorsionSum p ζ (0 : (Fin r × Fin s) →₀ ℕ)) := by
  rw [muTorsionSum_zero]
  exact Ne.isUnit (cast_prime_pow_ne_zero p r s)
/-- Normalized torsion average equals `1` on `p`-divisible Serre-Tate character indices. -/
theorem inv_pow_mul_muTorsion_div {p r s : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K] [CharZero
    K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsGridDivisible p β) :
    ((p : K) ^ (r * s))⁻¹ * muTorsionSum p ζ β = 1 := by
  rw [muTorsionSum_of_divisible hζ hβ]
  exact inv_mul_cancel₀ (cast_prime_pow_ne_zero p r s)
/-- Normalized torsion average vanishes on `p`-primitive Serre-Tate character indices. -/
theorem inv_pow_mul_muTorsion_prime {p r s : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsPrimeGrid p
    β) : (p : K) ^ (r * s) ≠ 0 ∧ ((p : K) ^ (r * s))⁻¹ * muTorsionSum p ζ β = 0 := by
  refine ⟨cast_prime_pow_ne_zero p r s, ?_⟩
  rw [muTorsionSum_of_primeGrid hζ hβ, mul_zero]
/-- On `p`-divisible multi-indices, `depletionWeight p ζ β = 0`. -/
theorem depletionWeight_of_divisible {p r s : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {β : (Fin r × Fin s) →₀ ℕ} (hβ :
    IsGridDivisible p β) : depletionWeight p ζ β = 0 := by
  unfold depletionWeight
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow_mul_muTorsion_div hζ hβ, sub_self]
/-- On `p`-primitive multi-indices, `depletionWeight p ζ β = 1`. -/
theorem depletionWeight_of_primeGrid {p r s : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsPrimeGrid p
    β) : depletionWeight p ζ β = 1 := by
  unfold depletionWeight
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, (inv_pow_mul_muTorsion_prime hζ hβ).2, sub_zero]
/-- Equivalent gcd-coprimality characterization `depletionWeight p ζ β = 1`. -/
theorem depletionWeight_of_coprime {p r s : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {β : (Fin r × Fin s) →₀ ℕ} (hcop : Nat.Coprime
    p (gridIndexGcd β)) : depletionWeight p ζ β = 1 := depletionWeight_of_primeGrid hζ
    ((isPrimeGrid_iff_coprime β).mpr hcop)
/-- On any `p`-primitive multi-index in characteristic zero, `depletionWeight p ζ β` is a unit. -/
theorem isUnit_depletionWeight_prime {p r s : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsPrimeGrid p
    β) : IsUnit (depletionWeight p ζ β) := by
  rw [depletionWeight_of_primeGrid hζ hβ]
  exact isUnit_one
/-- Scalar idempotence `w ^ 2 = w` of `depletionWeight p ζ β` across all multi-indices `β`. -/
theorem depletionWeight_sq_eq_self {p r s : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) (β : (Fin r × Fin s) →₀ ℕ) : depletionWeight p
    ζ β ^ 2 = depletionWeight p ζ β := by
  by_cases hβ : IsGridDivisible p β
  · rw [depletionWeight_of_divisible hζ hβ]
    ring
  · have hpg : IsPrimeGrid p β := (isPrimeGrid_iff_not_divisible β).mpr hβ
    rw [depletionWeight_of_primeGrid hζ hpg]
    ring

/-! ### 3. Hida-Igusa U_p, V_p, and p-Depletion Operators on Serre-Tate Power Series -/

/-- Hida-Igusa `U_p` linear operator on `MvPowerSeries (Fin r × Fin s) R` extracting `p`-scaled
Serre-Tate character coefficients `β ↦ coeff (p • β) f`. -/
noncomputable def uGridOp (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] : MvPowerSeries (Fin r × Fin
    s) R →ₗ[R] MvPowerSeries (Fin r × Fin s) R where
  toFun f β := MvPowerSeries.coeff (p • β) f
  map_add' f g := funext fun β => map_add (MvPowerSeries.coeff (p • β)) f g
  map_smul' c f := funext fun β => map_smul (MvPowerSeries.coeff (p • β)) c f
/-- Coefficient formula for `uGridOp`. -/
@[scoped simp] theorem coeff_uGridOp (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] (f : MvPowerSeries
    (Fin r × Fin s) R) (β : (Fin r × Fin s) →₀ ℕ) : MvPowerSeries.coeff β (uGridOp p f) =
    MvPowerSeries.coeff (p • β) f := rfl
/-- Frobenius/Verschiebung `q`-expansion shift operator `V_p` on `MvPowerSeries (Fin r × Fin s)
R` sending `q^β` to `q^(p • β)`. -/
noncomputable def vGridOp (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] : MvPowerSeries (Fin r × Fin
    s) R →ₗ[R] MvPowerSeries (Fin r × Fin s) R := by
  classical
  exact
  { toFun := fun f γ =>
      if IsGridDivisible p γ then MvPowerSeries.coeff (divGridIndex p γ) f else 0
    map_add' := fun f g => funext fun γ => by
      classical
      change
        (if IsGridDivisible p γ then MvPowerSeries.coeff (divGridIndex p γ) (f + g) else 0) =
          (if IsGridDivisible p γ then MvPowerSeries.coeff (divGridIndex p γ) f else 0) +
            (if IsGridDivisible p γ then MvPowerSeries.coeff (divGridIndex p γ) g else 0)
      by_cases hγ : IsGridDivisible p γ
      · simp [hγ, map_add]
      · simp [hγ]
    map_smul' := fun c f => funext fun γ => by
      classical
      change
        (if IsGridDivisible p γ then MvPowerSeries.coeff (divGridIndex p γ) (c • f) else 0) =
          c * (if IsGridDivisible p γ then MvPowerSeries.coeff (divGridIndex p γ) f else 0)
      by_cases hγ : IsGridDivisible p γ
      · simp [hγ, map_smul]
      · simp [hγ] }
/-- On any `p`-divisible multi-index `γ`, `coeff γ (vGridOp p f) = coeff (divGridIndex p γ) f`. -/
theorem coeff_vGridOp_of_divisible {p r s : ℕ} {R : Type*} [CommRing R] (f : MvPowerSeries (Fin r
    × Fin s) R) {γ : (Fin r × Fin s) →₀ ℕ} (hγ : IsGridDivisible p γ) : MvPowerSeries.coeff γ
    (vGridOp p f) = MvPowerSeries.coeff (divGridIndex p γ) f := by
  classical
  change (if IsGridDivisible p γ then MvPowerSeries.coeff (divGridIndex p γ) f else 0) = _
  simp [hγ]
/-- For `0 < p`, `coeff (p • β) (vGridOp p f) = coeff β f`. -/
@[scoped simp] theorem coeff_vGridOp_smul {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] (f :
    MvPowerSeries (Fin r × Fin s) R) (β : (Fin r × Fin s) →₀ ℕ) : MvPowerSeries.coeff (p • β)
    (vGridOp p f) = MvPowerSeries.coeff β f := by
  rw [coeff_vGridOp_of_divisible f (isGridDivisible_smul p β), divGridIndex_smul hp]
/-- On any `p`-primitive multi-index `γ`, `coeff γ (vGridOp p f) = 0`. -/
theorem coeff_vGridOp_of_primeGrid {p r s : ℕ} {R : Type*} [CommRing R] (f : MvPowerSeries (Fin r
    × Fin s) R) {γ : (Fin r × Fin s) →₀ ℕ} (hγ : IsPrimeGrid p γ) : MvPowerSeries.coeff γ (vGridOp
    p f) = 0 := by
  classical
  have hndiv : ¬ IsGridDivisible p γ := (isPrimeGrid_iff_not_divisible γ).mp hγ
  change (if IsGridDivisible p γ then MvPowerSeries.coeff (divGridIndex p γ) f else 0) = 0
  simp [hndiv]
/-- `vGridOp p` preserves scalar constant series `MvPowerSeries.C c`. -/
@[scoped simp] theorem vGridOp_C (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] (c : R) : vGridOp p
    (MvPowerSeries.C c : MvPowerSeries (Fin r × Fin s) R) = MvPowerSeries.C c := by
  classical
  ext γ
  by_cases hγ0 : γ = 0
  · subst hγ0
    rw [coeff_vGridOp_of_divisible _ (isGridDivisible_zero p r s)]
    have hdiv0 : divGridIndex p (0 : (Fin r × Fin s) →₀ ℕ) = 0 := Finsupp.mapRange_zero
    rw [hdiv0]
  · by_cases hdiv : IsGridDivisible p γ
    · rw [coeff_vGridOp_of_divisible _ hdiv]
      have hdiv_ne : divGridIndex p γ ≠ 0 := by
        intro h0
        apply hγ0
        rw [← smul_divGridIndex hdiv, h0, smul_zero]
      rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
      simp [hγ0, hdiv_ne]
    · have hpg : IsPrimeGrid p γ := (isPrimeGrid_iff_not_divisible γ).mpr hdiv
      rw [coeff_vGridOp_of_primeGrid _ hpg, MvPowerSeries.coeff_C]
      simp [hγ0]
/-- `vGridOp p` preserves the multiplicative identity `1`. -/
@[scoped simp] theorem vGridOp_one (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] : vGridOp p (1 :
    MvPowerSeries (Fin r × Fin s) R) = 1 := by
  rw [← map_one (MvPowerSeries.C : R →+* MvPowerSeries (Fin r × Fin s) R)]
  exact vGridOp_C p 1
/-- Action of `vGridOp p` (`0 < p`) on a single monomial `MvPowerSeries.monomial β c`. -/
theorem vGridOp_monomial {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] (β : (Fin r × Fin s) →₀
    ℕ) (c : R) : vGridOp p (MvPowerSeries.monomial β c) = MvPowerSeries.monomial (p • β) c := by
  classical
  ext γ
  by_cases hdiv : IsGridDivisible p γ
  · rw [coeff_vGridOp_of_divisible _ hdiv, MvPowerSeries.coeff_monomial,
      MvPowerSeries.coeff_monomial]
    by_cases heq : divGridIndex p γ = β
    · have hγeq : γ = p • β := by
        rw [← heq, smul_divGridIndex hdiv]
      rw [ite_eq_left heq, ite_eq_left hγeq]
    · have hγne : γ ≠ p • β := by
        intro hγeq
        apply heq
        rw [hγeq, divGridIndex_smul hp]
      simp only [heq, hγne, ↓reduceIte]
  · have hpg : IsPrimeGrid p γ := (isPrimeGrid_iff_not_divisible γ).mpr hdiv
    rw [coeff_vGridOp_of_primeGrid _ hpg, MvPowerSeries.coeff_monomial]
    have hγne : γ ≠ p • β := by
      intro hγeq
      exact hdiv (hγeq ▸ isGridDivisible_smul p β)
    simp only [hγne, ↓reduceIte]
/-- Multiplicativity of `vGridOp p` on Cauchy products in `MvPowerSeries (Fin r × Fin s) R`
when `0 < p`. -/
theorem vGridOp_mul {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] (f g : MvPowerSeries (Fin r
    × Fin s) R) : vGridOp p (f * g) = vGridOp p f * vGridOp p g := by
  classical
  ext γ
  by_cases hγ : IsGridDivisible p γ
  · set β := divGridIndex p γ
    have hγeq : γ = p • β := (smul_divGridIndex hγ).symm
    rw [hγeq, coeff_vGridOp_smul hp, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    let Φ : ((Fin r × Fin s →₀ ℕ) × (Fin r × Fin s →₀ ℕ)) →
        ((Fin r × Fin s →₀ ℕ) × (Fin r × Fin s →₀ ℕ)) :=
      fun y => (p • y.1, p • y.2)
    have hsub : (Finset.antidiagonal β).image Φ ⊆ Finset.antidiagonal (p • β) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_antidiagonal] at hy ⊢
      change p • y.1 + p • y.2 = p • β
      rw [← smul_add, hy]
    have hzero : ∀ x ∈ Finset.antidiagonal (p • β), x ∉ (Finset.antidiagonal β).image Φ →
          MvPowerSeries.coeff x.1 (vGridOp p f) * MvPowerSeries.coeff x.2 (vGridOp p g) = 0 := by
      intro x hx hnot
      by_cases hx1 : IsGridDivisible p x.1
      · by_cases hx2 : IsGridDivisible p x.2
        · exfalso
          apply hnot
          refine Finset.mem_image.mpr ⟨(divGridIndex p x.1, divGridIndex p x.2), ?_, ?_⟩
          · rw [Finset.mem_antidiagonal] at hx ⊢
            apply smul_grid_injective hp
            change p • (divGridIndex p x.1 + divGridIndex p x.2) = p • β
            rw [smul_add, smul_divGridIndex hx1, smul_divGridIndex hx2, hx]
          · exact Prod.ext (smul_divGridIndex hx1) (smul_divGridIndex hx2)
        · have hp2 : IsPrimeGrid p x.2 := not_forall.mp hx2
          rw [coeff_vGridOp_of_primeGrid g hp2, mul_zero]
      · have hp1 : IsPrimeGrid p x.1 := not_forall.mp hx1
        rw [coeff_vGridOp_of_primeGrid f hp1, zero_mul]
    rw [← Finset.sum_subset hsub hzero]
    have hinj : Function.Injective Φ := by
      intro y₁ y₂ hy
      exact Prod.ext (smul_grid_injective hp (congrArg Prod.fst hy))
        (smul_grid_injective hp (congrArg Prod.snd hy))
    rw [Finset.sum_image (fun y₁ _ y₂ _ h => hinj h)]
    refine Finset.sum_congr rfl ?_
    intro y _
    change MvPowerSeries.coeff y.1 f * MvPowerSeries.coeff y.2 g =
      MvPowerSeries.coeff (p • y.1) (vGridOp p f) * MvPowerSeries.coeff (p • y.2) (vGridOp p g)
    rw [coeff_vGridOp_smul hp, coeff_vGridOp_smul hp]
  · rw [MvPowerSeries.coeff_mul]
    have hpg : IsPrimeGrid p γ := not_forall.mp hγ
    rw [coeff_vGridOp_of_primeGrid (f * g) hpg]
    symm
    refine Finset.sum_eq_zero ?_
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : IsGridDivisible p x.1
    · by_cases hx2 : IsGridDivisible p x.2
      · exfalso
        apply hγ
        intro ij
        have hsum : x.1 ij + x.2 ij = γ ij := by
          rw [← hx]
          rfl
        rw [← hsum]
        exact dvd_add (hx1 ij) (hx2 ij)
      · have hp2 : IsPrimeGrid p x.2 := not_forall.mp hx2
        rw [coeff_vGridOp_of_primeGrid g hp2, mul_zero]
    · have hp1 : IsPrimeGrid p x.1 := not_forall.mp hx1
      rw [coeff_vGridOp_of_primeGrid f hp1, zero_mul]
/-- `vGridOp p` (`0 < p`) promoted to an `R`-algebra endomorphism of `MvPowerSeries (Fin r ×
Fin s) R`. -/
noncomputable def vGridHom (p : ℕ) (hp : 0 < p) {r s : ℕ} {R : Type*} [CommRing R] : MvPowerSeries
    (Fin r × Fin s) R →ₐ[R] MvPowerSeries (Fin r × Fin s) R where
  toFun := vGridOp p
  map_one' := vGridOp_one p
  map_mul' := vGridOp_mul hp
  map_zero' := map_zero (vGridOp p)
  map_add' := map_add (vGridOp p)
  commutes' c := vGridOp_C p c
/-- Coercion of `vGridHom` agrees with `vGridOp`. -/
@[scoped simp] theorem vGridHom_apply {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] (f :
    MvPowerSeries (Fin r × Fin s) R) : vGridHom p hp f = vGridOp p f := rfl
/-- `vGridHom p hp` raises each coordinate indeterminate `MvPowerSeries.X ij` to its `p`-th
power. -/
theorem vGridHom_X {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] (ij : Fin r × Fin s) :
    vGridHom p hp (MvPowerSeries.X ij : MvPowerSeries (Fin r × Fin s) R) = (MvPowerSeries.X ij) ^
    p := by
  rw [vGridHom_apply, MvPowerSeries.X_pow_eq, MvPowerSeries.X_def, vGridOp_monomial hp]
  simp [Finsupp.smul_single]
/-- Fundamental left-inverse splitting `U_p ∘ V_p = id` for `0 < p`. -/
theorem uGridOp_comp_vGridOp {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] : (uGridOp p (r :=
    r) (s := s) (R := R)).comp (vGridOp p) = LinearMap.id := by
  ext f β
  simp [coeff_uGridOp, coeff_vGridOp_smul hp]
/-- Pointwise evaluation `uGridOp p (vGridOp p f) = f` for `0 < p`. -/
theorem uGridOp_vGridOp {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] (f : MvPowerSeries (Fin
    r × Fin s) R) : uGridOp p (vGridOp p f) = f := by
  have h := LinearMap.congr_fun (uGridOp_comp_vGridOp (r := r) (s := s) (R := R) hp) f
  simpa using h
/-- `vGridOp p` is injective whenever `0 < p`. -/
theorem injective_vGridOp {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] : Function.Injective
    (vGridOp p (r := r) (s := s) (R := R)) := Function.LeftInverse.injective (uGridOp_vGridOp hp)
/-- `vGridHom p hp` is injective whenever `0 < p`. -/
theorem injective_vGridHom {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] : Function.Injective
    (vGridHom p hp (r := r) (s := s) (R := R)) := injective_vGridOp hp
/-- `uGridOp p` is surjective whenever `0 < p`. -/
theorem surjective_uGridOp {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] : Function.Surjective
    (uGridOp p (r := r) (s := s) (R := R)) := Function.RightInverse.surjective (uGridOp_vGridOp
    hp)

/-! ### 4. The p-Depletion Projector, Exactness, and Torsion-Translation Agreement -/

/-- The Hida-Katz-Eischen-Harris-Li-Skinner `p`-depletion projector `f ↦ f - vGridOp p (uGridOp
p f)` on `MvPowerSeries (Fin r × Fin s) R`. -/
noncomputable def pDepleteOp (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] : MvPowerSeries (Fin r ×
    Fin s) R →ₗ[R] MvPowerSeries (Fin r × Fin s) R := LinearMap.id - (vGridOp p).comp (uGridOp p)
/-- Pointwise evaluation formula `pDepleteOp p f = f - vGridOp p (uGridOp p f)`. -/
theorem pDepleteOp_apply (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] (f : MvPowerSeries (Fin r ×
    Fin s) R) : pDepleteOp p f = f - vGridOp p (uGridOp p f) := rfl
/-- Coefficient dichotomy part (1): on any `p`-primitive multi-index `IsPrimeGrid p β`,
`pDepleteOp p` preserves `coeff β f` identically. -/
theorem coeff_pDepleteOp_of_primeGrid {p r s : ℕ} {R : Type*} [CommRing R] (f : MvPowerSeries (Fin
    r × Fin s) R) {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsPrimeGrid p β) : MvPowerSeries.coeff β
    (pDepleteOp p f) = MvPowerSeries.coeff β f := by
  rw [pDepleteOp_apply, map_sub, coeff_vGridOp_of_primeGrid (uGridOp p f) hβ, sub_zero]
/-- Equivalent gcd-coprimality coefficient preservation at prime `p` (EHLS Prop. 4.6.4). -/
theorem coeff_pDepleteOp_of_coprime {p r s : ℕ} [Fact (Nat.Prime p)] {R : Type*} [CommRing R] (f :
    MvPowerSeries (Fin r × Fin s) R) {β : (Fin r × Fin s) →₀ ℕ} (hcop : Nat.Coprime p
    (gridIndexGcd β)) : MvPowerSeries.coeff β (pDepleteOp p f) = MvPowerSeries.coeff β f :=
    coeff_pDepleteOp_of_primeGrid f ((isPrimeGrid_iff_coprime β).mpr hcop)
/-- Coefficient dichotomy part (2): on any `p`-divisible multi-index `IsGridDivisible p β`,
`pDepleteOp p f` has zero `β`-coefficient. -/
theorem coeff_pDepleteOp_of_divisible {p r s : ℕ} {R : Type*} [CommRing R] (f : MvPowerSeries (Fin
    r × Fin s) R) {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsGridDivisible p β) : MvPowerSeries.coeff β
    (pDepleteOp p f) = 0 := by
  rw [pDepleteOp_apply, map_sub, coeff_vGridOp_of_divisible (uGridOp p f) hβ, coeff_uGridOp,
    smul_divGridIndex hβ, sub_self]
/-- Every `p`-depleted Serre-Tate series has vanishing constant term (`β = 0`). -/
@[scoped simp] theorem constantCoeff_pDepleteOp (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] (f :
    MvPowerSeries (Fin r × Fin s) R) : MvPowerSeries.constantCoeff (pDepleteOp p f) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_pDepleteOp_of_divisible f (isGridDivisible_zero p r s)
/-- Constant scalar series are annihilated by `pDepleteOp p`. -/
@[scoped simp] theorem pDepleteOp_C (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] (c : R) :
    pDepleteOp p (MvPowerSeries.C c : MvPowerSeries (Fin r × Fin s) R) = 0 := by
  ext β
  rw [map_zero]
  by_cases hβ0 : β = 0
  · subst hβ0
    exact coeff_pDepleteOp_of_divisible _ (isGridDivisible_zero p r s)
  · by_cases hdiv : IsGridDivisible p β
    · exact coeff_pDepleteOp_of_divisible _ hdiv
    · have hpg : IsPrimeGrid p β := (isPrimeGrid_iff_not_divisible β).mpr hdiv
      rw [coeff_pDepleteOp_of_primeGrid _ hpg, MvPowerSeries.coeff_C]
      simp [hβ0]
/-- `pDepleteOp p` annihilates the image of `vGridOp p` whenever `0 < p`. -/
theorem pDepleteOp_comp_vGridOp {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] : (pDepleteOp p
    (r := r) (s := s) (R := R)).comp (vGridOp p) = 0 := by
  ext f β
  rw [LinearMap.comp_apply, pDepleteOp_apply, uGridOp_vGridOp hp, sub_self, LinearMap.zero_apply]
/-- `uGridOp p` annihilates every `p`-depleted series whenever `0 < p`. -/
theorem uGridOp_comp_pDepleteOp {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] : (uGridOp p (r
    := r) (s := s) (R := R)).comp (pDepleteOp p) = 0 := by
  ext f β
  rw [LinearMap.comp_apply, pDepleteOp_apply, map_sub, uGridOp_vGridOp hp, sub_self,
    LinearMap.zero_apply]
/-- Pointwise annihilation `uGridOp p (pDepleteOp p f) = 0` for `0 < p`. -/
@[scoped simp] theorem uGridOp_pDepleteOp {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] (f :
    MvPowerSeries (Fin r × Fin s) R) : uGridOp p (pDepleteOp p f) = 0 := by
  have h := LinearMap.congr_fun (uGridOp_comp_pDepleteOp (r := r) (s := s) (R := R) hp) f
  simpa using h
/-- Idempotence `(pDepleteOp p) ∘ₗ (pDepleteOp p) = pDepleteOp p` (`(f^{[p]})^{[p]} = f^{[p]}`)
for `0 < p`. -/
theorem pDepleteOp_idem {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] : (pDepleteOp p (r := r)
    (s := s) (R := R)).comp (pDepleteOp p) = pDepleteOp p := by
  ext f β
  rw [LinearMap.comp_apply, pDepleteOp_apply (p := p) (pDepleteOp p f),
    uGridOp_pDepleteOp hp, map_zero, sub_zero]
/-- Fixed points of `pDepleteOp p` (`0 < p`) are precisely the elements of `ker (uGridOp p)`. -/
theorem pDepleteOp_eq_self_iff_ker {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] (f :
    MvPowerSeries (Fin r × Fin s) R) : pDepleteOp p f = f ↔ f ∈ LinearMap.ker (uGridOp p) := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hf => hf ▸ uGridOp_pDepleteOp hp f, fun hf => ?_⟩
  rw [pDepleteOp_apply, hf, map_zero, sub_zero]
/-- Exactness on Hida's Igusa tower: for `0 < p`, the image of `pDepleteOp p` equals the kernel
of `uGridOp p`. -/
theorem range_pDepleteOp_eq_ker_uGrid {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] :
    LinearMap.range (pDepleteOp p (r := r) (s := s) (R := R)) = LinearMap.ker (uGridOp p) := by
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨fun ⟨g, hg⟩ => hg ▸ uGridOp_pDepleteOp hp g, fun hf => ⟨f, ?_⟩⟩
  rw [pDepleteOp_apply, hf, map_zero, sub_zero]
/-- Exactness dual to `range_pDepleteOp_eq_ker_uGrid`: for `0 < p`, the kernel of `pDepleteOp
p` equals the image of `vGridOp p`. -/
theorem ker_pDepleteOp_eq_range_vGrid {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] :
    LinearMap.ker (pDepleteOp p (r := r) (s := s) (R := R)) = LinearMap.range (vGridOp p) := by
  ext f
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun hf => ⟨uGridOp p f, (sub_eq_zero.mp hf).symm⟩, ?_⟩
  rintro ⟨g, rfl⟩
  simpa using LinearMap.congr_fun (pDepleteOp_comp_vGridOp (r := r) (s := s) (R := R) hp) g
/-- Internal direct-sum decomposition `ker (uGridOp p) ⊕ range (vGridOp p)` of formal
Serre-Tate expansions when `0 < p`. -/
theorem isCompl_ker_uGrid_range_vGrid {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] : IsCompl
    (LinearMap.ker (uGridOp p (r := r) (s := s) (R := R)))
      (LinearMap.range (vGridOp p)) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro f hf
    rcases hf with ⟨hker, ⟨g, rfl⟩⟩
    change uGridOp p (vGridOp p g) = 0 at hker
    rw [uGridOp_vGridOp hp] at hker
    rw [hker, map_zero]
    exact Submodule.zero_mem ⊥
  · rw [eq_top_iff]
    intro f _
    have hsplit : f = pDepleteOp p f + vGridOp p (uGridOp p f) := by
      rw [pDepleteOp_apply, sub_add_cancel]
    rw [hsplit]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [LinearMap.mem_ker]
      exact uGridOp_pDepleteOp hp f
    · exact LinearMap.mem_range_self (vGridOp p) (uGridOp p f)
/-- Direct-sum complementarity `IsCompl (range (pDepleteOp p)) (range (vGridOp p))` when `0 < p`. -/
theorem isCompl_range_pDeplete_vGrid {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] : IsCompl
    (LinearMap.range (pDepleteOp p (r := r) (s := s) (R := R)))
      (LinearMap.range (vGridOp p)) := by
  rw [range_pDepleteOp_eq_ker_uGrid hp]
  exact isCompl_ker_uGrid_range_vGrid hp
/-- Exact agreement between `pDepleteOp p` and multiplication of each `β`-coefficient by the
normalized `μ_p^(r × s)` torsion weight `depletionWeight p ζ β`. -/
theorem coeff_pDepleteOp_eq_weight {p r s : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) (f : MvPowerSeries (Fin r × Fin s) K) (β :
    (Fin r × Fin s) →₀ ℕ) : MvPowerSeries.coeff β (pDepleteOp p f) = MvPowerSeries.coeff β f *
    depletionWeight p ζ β := by
  by_cases hβ : IsGridDivisible p β
  · rw [coeff_pDepleteOp_of_divisible f hβ, depletionWeight_of_divisible hζ hβ, mul_zero]
  · have hpg : IsPrimeGrid p β := (isPrimeGrid_iff_not_divisible β).mpr hβ
    rw [coeff_pDepleteOp_of_primeGrid f hpg, depletionWeight_of_primeGrid hζ hpg, mul_one]
/-- Monomial torsion-translation formula (Eischen-Harris-Li-Skinner Section 4.6): on every
monomial `MvPowerSeries.monomial β c` over `[Field K] [CharZero K]`, `pDepleteOp p` scales `c`
by `1 - ((p : K) ^ (r * s))⁻¹ * muTorsionSum p ζ β`. -/
theorem coeff_pDepleteOp_monomial_sum {p r s : ℕ} [Fact (Nat.Prime p)] {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) (β : (Fin r × Fin s) →₀ ℕ) (c : K) :
    MvPowerSeries.coeff β (pDepleteOp p (MvPowerSeries.monomial β c)) = c * (1 - ((p : K) ^ (r *
    s))⁻¹ * muTorsionSum p ζ β) := by
  rw [coeff_pDepleteOp_eq_weight hζ, MvPowerSeries.coeff_monomial_same]
  unfold depletionWeight
  rw [Units.val_inv_eq_inv_val, Units.val_mk0]

/-! ### 5. Coordinatewise Inclusion-Exclusion, Katz Derivations, and Split Euler Factors -/

/-- Single-coordinate `p`-depletion operator at `ij : Fin r × Fin s`, annihilating every
multi-index `β` with `p ∣ β ij` and preserving all indices with `¬ (p ∣ β ij)`. -/
noncomputable def coordDepleteOp (p : ℕ) {r s : ℕ} (ij : Fin r × Fin s) {R : Type*} [CommRing R] :
    MvPowerSeries (Fin r × Fin s) R →ₗ[R] MvPowerSeries (Fin r × Fin s) R := by
  classical
  exact
  { toFun := fun f β => if p ∣ β ij then 0 else MvPowerSeries.coeff β f
    map_add' := fun f g => funext fun β => by
      classical
      change (if p ∣ β ij then 0 else MvPowerSeries.coeff β (f + g)) =
        (if p ∣ β ij then 0 else MvPowerSeries.coeff β f) +
          (if p ∣ β ij then 0 else MvPowerSeries.coeff β g)
      by_cases h : p ∣ β ij
      · simp [h]
      · simp [h, map_add]
    map_smul' := fun c f => funext fun β => by
      classical
      change (if p ∣ β ij then 0 else MvPowerSeries.coeff β (c • f)) =
        c * (if p ∣ β ij then 0 else MvPowerSeries.coeff β f)
      by_cases h : p ∣ β ij
      · simp [h]
      · simp [h, map_smul] }
/-- Coefficient of `coordDepleteOp p ij f` when `p ∣ β ij`. -/
theorem coeff_coordDeplete_of_dvd {p r s : ℕ} {ij : Fin r × Fin s} {R : Type*} [CommRing R] (f :
    MvPowerSeries (Fin r × Fin s) R) {β : (Fin r × Fin s) →₀ ℕ} (h : p ∣ β ij) :
    MvPowerSeries.coeff β (coordDepleteOp p ij f) = 0 := by
  classical
  change (if p ∣ β ij then 0 else MvPowerSeries.coeff β f) = 0
  simp [h]
/-- Coefficient of `coordDepleteOp p ij f` when `¬ (p ∣ β ij)`. -/
theorem coeff_coordDeplete_of_not_dvd {p r s : ℕ} {ij : Fin r × Fin s} {R : Type*} [CommRing R] (f
    : MvPowerSeries (Fin r × Fin s) R) {β : (Fin r × Fin s) →₀ ℕ} (h : ¬ (p ∣ β ij)) :
    MvPowerSeries.coeff β (coordDepleteOp p ij f) = MvPowerSeries.coeff β f := by
  classical
  change (if p ∣ β ij then 0 else MvPowerSeries.coeff β f) = _
  simp [h]
/-- Idempotence of each single-coordinate depletion operator `coordDepleteOp p ij`. -/
theorem coordDepleteOp_idem (p : ℕ) {r s : ℕ} (ij : Fin r × Fin s) {R : Type*} [CommRing R] :
    (coordDepleteOp p ij : Module.End R (MvPowerSeries (Fin r × Fin s) R)).comp (coordDepleteOp p
    ij) = coordDepleteOp p ij := by
  classical
  ext f β
  change (if p ∣ β ij then 0 else if p ∣ β ij then 0 else MvPowerSeries.coeff β f) =
    (if p ∣ β ij then 0 else MvPowerSeries.coeff β f)
  by_cases h : p ∣ β ij
  · simp [h]
  · simp [h]
/-- Pairwise commutativity of single-coordinate depletion operators across any two grid entries
`ij₁, ij₂ : Fin r × Fin s`. -/
theorem coordDepleteOp_comm (p : ℕ) {r s : ℕ} (ij₁ ij₂ : Fin r × Fin s) {R : Type*} [CommRing R] :
    Commute (coordDepleteOp p ij₁ : Module.End R (MvPowerSeries (Fin r × Fin s) R))
    (coordDepleteOp p ij₂) := by
  classical
  ext f β
  change (if p ∣ β ij₁ then 0 else if p ∣ β ij₂ then 0 else MvPowerSeries.coeff β f) =
    (if p ∣ β ij₂ then 0 else if p ∣ β ij₁ then 0 else MvPowerSeries.coeff β f)
  by_cases h1 : p ∣ β ij₁
  · simp [h1]
  · simp [h1]
/-- Entrywise-coprime inclusion-exclusion depletion projector formed as the commuting product
`∏_{ij} coordDepleteOp p ij` in `Module.End R (MvPowerSeries (Fin r × Fin s) R)`. -/
noncomputable def strictDepleteOp (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] : MvPowerSeries (Fin
    r × Fin s) R →ₗ[R] MvPowerSeries (Fin r × Fin s) R :=
  Finset.univ.noncommProd
    (fun ij : Fin r × Fin s =>
      (coordDepleteOp p ij : Module.End R (MvPowerSeries (Fin r × Fin s) R)))
    (fun ij₁ _ ij₂ _ _ => coordDepleteOp_comm p ij₁ ij₂)
private theorem coeff_noncommProd_coordDeplete (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] (S :
    Finset (Fin r × Fin s)) (f : MvPowerSeries (Fin r × Fin s) R) (β : (Fin r × Fin s) →₀ ℕ) :
    MvPowerSeries.coeff β ((S.noncommProd (fun ij : Fin r × Fin s => (coordDepleteOp p ij :
    Module.End R (MvPowerSeries (Fin r × Fin s) R))) (fun ij₁ _ ij₂ _ _ => coordDepleteOp_comm p
    ij₁ ij₂)) f) = if ∀ ij ∈ S, ¬ (p ∣ β ij) then MvPowerSeries.coeff β f else 0
    := by
  classical
  let hcomm : ∀ (T : Finset (Fin r × Fin s)), (↑T : Set (Fin r × Fin s)).Pairwise
        (Function.onFun Commute
          (fun ij : Fin r × Fin s =>
            (coordDepleteOp p ij : Module.End R (MvPowerSeries (Fin r × Fin s) R)))) :=
    fun _ ij₁ _ ij₂ _ _ => coordDepleteOp_comm p ij₁ ij₂
  change MvPowerSeries.coeff β
    ((S.noncommProd _ (hcomm S)) f) = _
  induction S using Finset.induction_on with
  | empty =>
    simp [Finset.noncommProd_empty]
  | @insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    change (if p ∣ β a then 0 else MvPowerSeries.coeff β
      ((S.noncommProd _ (hcomm S)) f)) = _
    rw [ih]
    by_cases hpa : p ∣ β a
    · simp [hpa]
    · simp [hpa]
/-- On an entrywise `p`-coprime multi-index `IsStrictCoprime p β`, `strictDepleteOp p`
preserves `coeff β f`. -/
theorem coeff_strictDeplete_coprime {p r s : ℕ} [Fact (Nat.Prime p)] {R : Type*} [CommRing R] (f :
    MvPowerSeries (Fin r × Fin s) R) {β : (Fin r × Fin s) →₀ ℕ} (hβ : IsStrictCoprime p β) :
    MvPowerSeries.coeff β (strictDepleteOp p f) = MvPowerSeries.coeff β f := by
  classical
  have hp : Nat.Prime p := Fact.out
  unfold strictDepleteOp
  rw [coeff_noncommProd_coordDeplete]
  have hall : ∀ ij ∈ (Finset.univ : Finset (Fin r × Fin s)), ¬ (p ∣ β ij) := by
    intro ij _
    exact hp.coprime_iff_not_dvd.mp (hβ ij)
  exact ite_eq_left hall
/-- Whenever `p ∣ β ij₀` at even a single coordinate `ij₀`, `strictDepleteOp p` annihilates
`coeff β f`. -/
theorem coeff_strictDeplete_of_dvd {p r s : ℕ} {R : Type*} [CommRing R] (f : MvPowerSeries (Fin r
    × Fin s) R) {β : (Fin r × Fin s) →₀ ℕ} {ij₀ : Fin r × Fin s} (hdvd : p ∣ β ij₀) :
    MvPowerSeries.coeff β (strictDepleteOp p f) = 0 := by
  classical
  unfold strictDepleteOp
  rw [coeff_noncommProd_coordDeplete]
  have hnot : ¬ (∀ ij ∈ (Finset.univ : Finset (Fin r × Fin s)), ¬ (p ∣ β ij)) := by
    intro hall
    exact hall ij₀ (Finset.mem_univ ij₀) hdvd
  exact ite_eq_right hnot
/-- Idempotence `(strictDepleteOp p) ∘ₗ (strictDepleteOp p) = strictDepleteOp p`. -/
theorem strictDepleteOp_idem (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] : (strictDepleteOp p (r :=
    r) (s := s) (R := R)).comp (strictDepleteOp p) = strictDepleteOp p := by
  classical
  ext f β
  rw [LinearMap.comp_apply]
  unfold strictDepleteOp
  rw [coeff_noncommProd_coordDeplete, coeff_noncommProd_coordDeplete]
  by_cases hall : ∀ ij ∈ (Finset.univ : Finset (Fin r × Fin s)), ¬ (p ∣ β ij)
  · rw [ite_eq_left hall, ite_eq_left hall]
  · rw [ite_eq_right hall, ite_eq_right hall]
/-- Every single-coordinate depleted subspace lies inside the lattice `p`-depleted subspace
`range (pDepleteOp p)` (`0 < p`). -/
theorem range_coordDeplete_le_pDeplete {p r s : ℕ} (hp : 0 < p) (ij : Fin r × Fin s) {R : Type*}
    [CommRing R] : LinearMap.range (coordDepleteOp p ij (R := R)) ≤
      LinearMap.range (pDepleteOp p) := by
  rw [range_pDepleteOp_eq_ker_uGrid hp]
  rintro _ ⟨f, rfl⟩
  rw [LinearMap.mem_ker]
  ext β
  rw [coeff_uGridOp, map_zero]
  exact coeff_coordDeplete_of_dvd f (dvd_mul_right p (β ij))
/-- On a nonempty grid (`1 ≤ r`, `1 ≤ s`), `pDepleteOp p` acts as the identity on the image of
`strictDepleteOp p`, i.e. `(pDepleteOp p) ∘ₗ (strictDepleteOp p) = strictDepleteOp p`. -/
theorem pDepleteOp_comp_strictDeplete {p r s : ℕ} (hp : 0 < p) (hr : 1 ≤ r) (hs : 1 ≤ s) {R :
    Type*} [CommRing R] : (pDepleteOp p (r := r) (s := s) (R := R)).comp (strictDepleteOp p) =
      strictDepleteOp p := by
  classical
  let ij₀ : Fin r × Fin s := (⟨0, hr⟩, ⟨0, hs⟩)
  ext f β
  rw [LinearMap.comp_apply]
  have hker : strictDepleteOp p f ∈ LinearMap.ker (uGridOp p) := by
    rw [LinearMap.mem_ker]
    ext γ
    rw [coeff_uGridOp, map_zero]
    exact coeff_strictDeplete_of_dvd f (ij₀ := ij₀) (dvd_mul_right p (γ ij₀))
  rw [(pDepleteOp_eq_self_iff_ker hp (strictDepleteOp p f)).mpr hker]
/-- Commutativity of `pDepleteOp p` and `strictDepleteOp p` on any nonempty grid (`0 < p`, `1 ≤
r`, `1 ≤ s`). -/
theorem commute_pDeplete_strictDeplete {p r s : ℕ} (hp : 0 < p) (hr : 1 ≤ r) (hs : 1 ≤ s) {R :
    Type*} [CommRing R] : Commute (pDepleteOp p : Module.End R (MvPowerSeries (Fin r × Fin s) R))
    (strictDepleteOp p) := by
  classical
  change (pDepleteOp p).comp (strictDepleteOp p) = (strictDepleteOp p).comp (pDepleteOp p)
  rw [pDepleteOp_comp_strictDeplete hp hr hs]
  symm
  ext f β
  rw [LinearMap.comp_apply]
  unfold strictDepleteOp
  rw [coeff_noncommProd_coordDeplete, coeff_noncommProd_coordDeplete]
  by_cases hall : ∀ ij ∈ (Finset.univ : Finset (Fin r × Fin s)), ¬ (p ∣ β ij)
  · have hpg : IsPrimeGrid p β :=
      ⟨(⟨0, hr⟩, ⟨0, hs⟩), hall (⟨0, hr⟩, ⟨0, hs⟩) (Finset.mem_univ _)⟩
    rw [ite_eq_left hall, ite_eq_left hall, coeff_pDepleteOp_of_primeGrid f hpg]
  · rw [ite_eq_right hall, ite_eq_right hall]
/-- Inclusion of the entrywise-coprime depleted subspace inside the lattice-primitive
`p`-depleted subspace (`0 < p`, `1 ≤ r`, `1 ≤ s`). -/
theorem range_strictDeplete_le_pDeplete {p r s : ℕ} (hp : 0 < p) (hr : 1 ≤ r) (hs : 1 ≤ s) {R :
    Type*} [CommRing R] : LinearMap.range (strictDepleteOp p (r := r) (s := s) (R := R)) ≤
      LinearMap.range (pDepleteOp p) := by
  rintro _ ⟨f, rfl⟩
  refine ⟨strictDepleteOp p f, ?_⟩
  have h := LinearMap.congr_fun (pDepleteOp_comp_strictDeplete (R := R) hp hr hs) f
  simpa using h
/-- Katz-Serre-Tate logarithmic differential operator `q_{i,j} ∂/∂q_{i,j}` on `MvPowerSeries
(Fin r × Fin s) R`, multiplying each `β`-coefficient by `(β ij : R)`. -/
noncomputable def qDerivOp {r s : ℕ} (ij : Fin r × Fin s) {R : Type*} [CommRing R] : MvPowerSeries
    (Fin r × Fin s) R →ₗ[R] MvPowerSeries (Fin r × Fin s) R where
  toFun f β := (β ij : R) * MvPowerSeries.coeff β f
  map_add' f g := funext fun β => by
    change (β ij : R) * MvPowerSeries.coeff β (f + g) =
      (β ij : R) * MvPowerSeries.coeff β f + (β ij : R) * MvPowerSeries.coeff β g
    rw [map_add, mul_add]
  map_smul' c f := funext fun β => by
    change (β ij : R) * MvPowerSeries.coeff β (c • f) = c * ((β ij : R) * MvPowerSeries.coeff β f)
    rw [map_smul, smul_eq_mul]
    ring
/-- Coefficient formula for `qDerivOp ij`. -/
@[scoped simp] theorem coeff_qDerivOp {r s : ℕ} (ij : Fin r × Fin s) {R : Type*} [CommRing R] (f :
    MvPowerSeries (Fin r × Fin s) R) (β : (Fin r × Fin s) →₀ ℕ) : MvPowerSeries.coeff β (qDerivOp
    ij f) = (β ij : R) * MvPowerSeries.coeff β f := rfl
/-- Leibniz product rule for the logarithmic differential operator `qDerivOp ij`. -/
theorem qDerivOp_leibniz {r s : ℕ} (ij : Fin r × Fin s) {R : Type*} [CommRing R] (f g :
    MvPowerSeries (Fin r × Fin s) R) : qDerivOp ij (f * g) = qDerivOp ij f * g + f * qDerivOp ij g
    := by
  classical
  ext γ
  rw [coeff_qDerivOp, map_add, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  have hsum : x.1 ij + x.2 ij = γ ij := by
    rw [← hx]
    rfl
  rw [coeff_qDerivOp, coeff_qDerivOp, ← hsum, Nat.cast_add]
  ring
/-- `qDerivOp ij` packaged as an `R`-algebra `Derivation` on `MvPowerSeries (Fin r × Fin s) R`. -/
noncomputable def qLogDerivation {r s : ℕ} (ij : Fin r × Fin s) {R : Type*} [CommRing R] :
    Derivation R (MvPowerSeries (Fin r × Fin s) R) (MvPowerSeries (Fin r × Fin s) R) where
  toLinearMap := qDerivOp ij
  map_one_eq_zero' := by
    classical
    ext β
    rw [coeff_qDerivOp, MvPowerSeries.coeff_one, map_zero]
    by_cases hβ : β = 0
    · subst hβ
      simp
    · simp [hβ]
  leibniz' f g := by
    rw [qDerivOp_leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, add_comm]

/-- Pairwise commutativity of Katz logarithmic derivations across any two grid entries. -/
theorem qDerivOp_comm {r s : ℕ} (ij₁ ij₂ : Fin r × Fin s) {R : Type*} [CommRing R] : Commute
    (qDerivOp ij₁ : Module.End R (MvPowerSeries (Fin r × Fin s) R)) (qDerivOp ij₂) := by
  ext f β
  change (β ij₁ : R) * ((β ij₂ : R) * MvPowerSeries.coeff β f) =
    (β ij₂ : R) * ((β ij₁ : R) * MvPowerSeries.coeff β f)
  ring

/-- Differential intertwining `qDerivOp ij (vGridOp p f) = (p : R) • vGridOp p (qDerivOp ij f)`. -/
theorem qDerivOp_vGridOp (p : ℕ) {r s : ℕ} (ij : Fin r × Fin s) {R : Type*} [CommRing R] (f :
    MvPowerSeries (Fin r × Fin s) R) : qDerivOp ij (vGridOp p f) = (p : R) • vGridOp p (qDerivOp
    ij f) := by
  classical
  ext γ
  rw [coeff_qDerivOp, map_smul, smul_eq_mul]
  by_cases hγ : IsGridDivisible p γ
  · rw [coeff_vGridOp_of_divisible f hγ, coeff_vGridOp_of_divisible (qDerivOp ij f) hγ,
      coeff_qDerivOp]
    have hmul : p * divGridIndex p γ ij = γ ij := Nat.mul_div_cancel' (hγ ij)
    have hcast : (γ ij : R) = (p : R) * (divGridIndex p γ ij : R) := by
      rw [← hmul, Nat.cast_mul]
    rw [hcast]
    ring
  · have hpg : IsPrimeGrid p γ := (isPrimeGrid_iff_not_divisible γ).mpr hγ
    rw [coeff_vGridOp_of_primeGrid f hpg, coeff_vGridOp_of_primeGrid (qDerivOp ij f) hpg]
    ring

/-- Divisibility of every coefficient of `qLogDerivation ij (vGridOp p f)` by `(p : R)`. -/
theorem dvd_coeff_qLogDeriv_vGrid (p : ℕ) {r s : ℕ} (ij : Fin r × Fin s) {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin r × Fin s) R) (β : (Fin r × Fin s) →₀ ℕ) : (p : R) ∣
    MvPowerSeries.coeff β (qLogDerivation ij (vGridOp p f)) := by
  change (p : R) ∣ MvPowerSeries.coeff β (qDerivOp ij (vGridOp p f))
  rw [qDerivOp_vGridOp, map_smul, smul_eq_mul]
  exact dvd_mul_right (p : R) _

/-- Iterated `k`-th order intertwining `(qDerivOp ij ^ k) (vGridOp p f) = p^k • vGridOp p (...)`. -/
theorem qDerivOp_pow_vGridOp (p k : ℕ) {r s : ℕ} (ij : Fin r × Fin s) {R : Type*} [CommRing R] (f
    : MvPowerSeries (Fin r × Fin s) R) : ((qDerivOp ij : Module.End R (MvPowerSeries (Fin r × Fin
    s) R)) ^ k) (vGridOp p f) = ((p : R) ^ k) • vGridOp p (((qDerivOp ij : Module.End R
    (MvPowerSeries (Fin r × Fin s) R)) ^ k) f) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ']
    change qDerivOp ij (((qDerivOp ij : Module.End R _) ^ k) (vGridOp p f)) =
      ((p : R) ^ (k + 1)) • vGridOp p (qDerivOp ij (((qDerivOp ij : Module.End R _) ^ k) f))
    rw [ih, map_smul, qDerivOp_vGridOp, smul_smul, pow_succ]

/-- Over any commutative ring `R`, the `k`-th iterated Katz derivative of `f` and of
`pDepleteOp p f` agree coefficientwise modulo `(p : R) ^ k`. -/
theorem dvd_coeff_qDeriv_pow_pDeplete (p k : ℕ) {r s : ℕ} (ij : Fin r × Fin s) {R : Type*}
    [CommRing R] (f : MvPowerSeries (Fin r × Fin s) R) (β : (Fin r × Fin s) →₀ ℕ) : ((p : R) ^ k)
    ∣ MvPowerSeries.coeff β (((qDerivOp ij : Module.End R (MvPowerSeries (Fin r × Fin s) R)) ^ k)
    f - ((qDerivOp ij : Module.End R (MvPowerSeries (Fin r × Fin s) R)) ^ k) (pDepleteOp p f)) :=
    by
  have hsub :
      ((qDerivOp ij : Module.End R _) ^ k) f -
          ((qDerivOp ij : Module.End R _) ^ k) (pDepleteOp p f) = ((p : R) ^ k) •
          vGridOp p (((qDerivOp ij : Module.End R _) ^ k) (uGridOp p f)) := by
    rw [pDepleteOp_apply, map_sub, qDerivOp_pow_vGridOp, sub_sub_cancel]
  rw [hsub, map_smul, smul_eq_mul]
  exact dvd_mul_right ((p : R) ^ k) _

/-- Exact mod-`p^k` congruence (Katz Sections 5.2-5.3): over `ZMod (p ^ k)` (`1 ≤ k`), `1 < p ^ k`
and `(qDerivOp ij ^ k) (pDepleteOp p f) = (qDerivOp ij ^ k) f`. -/
theorem qDerivOp_pow_pDepleteOp_mod {p k r s : ℕ} [Fact (Nat.Prime p)] (hk : 1 ≤ k) (ij : Fin r ×
    Fin s) (f : MvPowerSeries (Fin r × Fin s) (ZMod (p ^ k))) : 1 < p ^ k ∧ ((qDerivOp ij :
    Module.End (ZMod (p ^ k)) (MvPowerSeries (Fin r × Fin s) (ZMod (p ^ k)))) ^ k) (pDepleteOp p f)
    = ((qDerivOp ij : Module.End (ZMod (p ^ k))
      (MvPowerSeries (Fin r × Fin s) (ZMod (p ^ k)))) ^ k) f := by
  have hp : Nat.Prime p := Fact.out
  refine ⟨one_lt_pow₀ hp.one_lt (Nat.one_le_iff_ne_zero.mp hk), ?_⟩
  rw [pDepleteOp_apply, map_sub, qDerivOp_pow_vGridOp]
  have hzero : ((p : ZMod (p ^ k)) ^ k) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hzero, zero_smul, sub_zero]

/-- Quadratic reciprocal local Euler polynomial `(1 - α X) * (1 - δ X)` attached to invertible
Satake parameters `α, δ : Rˣ` at the split prime `p = u * bar u`. -/
noncomputable def splitEulerPoly {R : Type*} [CommRing R] (α δ : Rˣ) : Polynomial R := (1 -
    Polynomial.C (α : R) * Polynomial.X) * (1 - Polynomial.C (δ : R) * Polynomial.X)

/-- Expanded elementary-symmetric form `1 - (α + δ) X + (α * δ) X^2` of `splitEulerPoly α δ`. -/
theorem splitEulerPoly_expand {R : Type*} [CommRing R] (α δ : Rˣ) : splitEulerPoly α δ = 1 -
    Polynomial.C ((α : R) + (δ : R)) * Polynomial.X + Polynomial.C ((α * δ : Rˣ) : R) *
    Polynomial.X ^ 2 := by
  unfold splitEulerPoly
  rw [Units.val_mul]
  simp only [map_add, map_mul]
  ring

/-- Constant term `1` of `splitEulerPoly α δ`. -/
@[scoped simp] theorem splitEulerPoly_coeff_zero {R : Type*} [CommRing R] (α δ : Rˣ) :
    (splitEulerPoly α δ).coeff 0 = 1 := by
  rw [splitEulerPoly_expand]
  simp

/-- Embedded into formal `PowerSeries R`, `splitEulerPoly α δ` is invertible (`IsUnit`). -/
theorem isUnit_splitEuler_powerSeries {R : Type*} [CommRing R] (α δ : Rˣ) : IsUnit
    ((splitEulerPoly α δ : PowerSeries R)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    splitEulerPoly_coeff_zero]
  exact isUnit_one

/-- Over any nontrivial commutative ring, `splitEulerPoly α δ` has exact polynomial degree `2`. -/
theorem splitEulerPoly_degree {R : Type*} [CommRing R] [Nontrivial R] (α δ : Rˣ) : (splitEulerPoly
    α δ).degree = 2 := by
  rw [splitEulerPoly_expand]
  have hunit : ((α * δ : Rˣ) : R) ≠ 0 := Units.ne_zero (α * δ)
  compute_degree!

/-- Single-step Frobenius Hecke twist operator `I - α • V_p` on `MvPowerSeries (Fin r × Fin s)
R`. -/
noncomputable def heckeTwistOp (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] (α : Rˣ) : MvPowerSeries
    (Fin r × Fin s) R →ₗ[R] MvPowerSeries (Fin r × Fin s) R := LinearMap.id - (α : R) • vGridOp p

/-- Two-step Hecke stabilization operator `(I - α • V_p) ∘ₗ (I - δ • V_p)` matching the split
local Euler polynomial `splitEulerPoly α δ`. -/
noncomputable def heckeStabOp (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] (α δ : Rˣ) :
    MvPowerSeries (Fin r × Fin s) R →ₗ[R] MvPowerSeries (Fin r × Fin s) R := (heckeTwistOp p
    α).comp (heckeTwistOp p δ)

/-- Commutativity of single-step Frobenius Hecke twist operators `heckeTwistOp p α` and
`heckeTwistOp p δ`. -/
theorem heckeTwistOp_comm (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] (α δ : Rˣ) : (heckeTwistOp p
    α (r := r) (s := s)).comp (heckeTwistOp p δ) =
      (heckeTwistOp p δ).comp (heckeTwistOp p α) := by
  ext f β
  unfold heckeTwistOp
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
  ring

/-- Quadratic expansion of `heckeStabOp p α δ f` into `f - (α + δ) V_p f + (α δ) V_p^2 f`. -/
theorem heckeStabOp_expand (p : ℕ) {r s : ℕ} {R : Type*} [CommRing R] (α δ : Rˣ) (f :
    MvPowerSeries (Fin r × Fin s) R) : heckeStabOp p α δ f = f - ((α : R) + (δ : R)) • vGridOp p f
    + ((α * δ : Rˣ) : R) • vGridOp p (vGridOp p f) := by
  ext β
  unfold heckeStabOp heckeTwistOp
  rw [Units.val_mul]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, map_sub, map_add, map_smul, smul_eq_mul]
  ring

/-- Action of `uGridOp p` (`0 < p`) on the two-step stabilization `heckeStabOp p α δ f`. -/
theorem uGridOp_heckeStabOp {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] (α δ : Rˣ) (f :
    MvPowerSeries (Fin r × Fin s) R) : uGridOp p (heckeStabOp p α δ f) = uGridOp p f - ((α : R) +
    (δ : R)) • f + ((α * δ : Rˣ) : R) • vGridOp p f := by
  rw [heckeStabOp_expand, map_add, map_sub, map_smul, map_smul, uGridOp_vGridOp hp,
    uGridOp_vGridOp hp]

/-- Hecke eigenform depletion law (Eischen-Harris-Li-Skinner Proposition 4.6.4): if `f`
satisfies the unramified split-prime Hecke relation `U_p f + (α * δ) • V_p f = (α + δ) • f`,
then both `pDepleteOp p f` and `pDepleteOp p (heckeTwistOp p δ f)` equal `heckeStabOp p α δ f`. -/
theorem pDepleteOp_eq_heckeStab_eigen {p r s : ℕ} (hp : 0 < p) {R : Type*} [CommRing R] (α δ : Rˣ)
    {f : MvPowerSeries (Fin r × Fin s) R} (heigen : uGridOp p f + ((α * δ : Rˣ) : R) • vGridOp p f
    = ((α : R) + (δ : R)) • f) : pDepleteOp p f = heckeStabOp p α δ f ∧ pDepleteOp p (heckeTwistOp
    p δ f) = heckeStabOp p α δ f := by
  have hu : uGridOp p f = ((α : R) + (δ : R)) • f - ((α * δ : Rˣ) : R) • vGridOp p f :=
    eq_sub_of_add_eq heigen
  constructor
  · rw [pDepleteOp_apply, hu, map_sub, map_smul, map_smul, heckeStabOp_expand, sub_sub_eq_add_sub]
    ext β
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    ring
  · have htwist : uGridOp p (heckeTwistOp p δ f) = (α : R) • heckeTwistOp p δ f := by
      unfold heckeTwistOp
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub, map_smul,
        uGridOp_vGridOp hp, hu]
      ext β
      rw [Units.val_mul]
      simp only [map_sub, map_smul, smul_eq_mul]
      ring
    rw [pDepleteOp_apply, htwist, map_smul]
    rfl

private theorem sum_divGridIndex_lt {p r s : ℕ} (hp : 1 < p) {β : (Fin r × Fin s) →₀ ℕ} (hβ0 : β ≠
    0) : (∑ ij : Fin r × Fin s, divGridIndex p β ij) < ∑ ij : Fin r × Fin s, β ij := by
  have hex : ∃ ij₀ : Fin r × Fin s, β ij₀ ≠ 0 := by
    by_contra hall
    apply hβ0
    ext ij
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hij
    exact hall ⟨ij, hij⟩
  rcases hex with ⟨ij₀, hij₀⟩
  refine Finset.sum_lt_sum ?_ ⟨ij₀, Finset.mem_univ ij₀, ?_⟩
  · intro ij _
    exact Nat.div_le_self (β ij) p
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero hij₀) hp

/-- Injectivity of `heckeTwistOp p α` for `1 < p` whenever `1 - α` is invertible in `R`. -/
theorem injective_heckeTwistOp {p r s : ℕ} (hp : 1 < p) {R : Type*} [CommRing R] {α : Rˣ} (hα :
    IsUnit (1 - (α : R))) : Function.Injective (heckeTwistOp p α (r := r) (s := s)) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  suffices hdeg : ∀ (n : ℕ) (β : (Fin r × Fin s) →₀ ℕ),
      (∑ ij : Fin r × Fin s, β ij) ≤ n → MvPowerSeries.coeff β f = 0 by
    ext β
    rw [map_zero]
    exact hdeg (∑ ij : Fin r × Fin s, β ij) β le_rfl
  intro n
  induction n with
  | zero =>
    intro β hβle
    have hβ0 : β = 0 := by
      ext ij
      have hij : β ij ≤ ∑ k : Fin r × Fin s, β k :=
        Finset.single_le_sum (fun k _ => Nat.zero_le (β k)) (Finset.mem_univ ij)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst hβ0
    have hc0 : MvPowerSeries.coeff 0 (heckeTwistOp p α f) = 0 := by
      rw [hf, map_zero]
    have hmap0 : divGridIndex p (0 : (Fin r × Fin s) →₀ ℕ) = 0 := Finsupp.mapRange_zero
    have hv0 : MvPowerSeries.coeff 0 (vGridOp p f) = MvPowerSeries.coeff 0 f := by
      rw [coeff_vGridOp_of_divisible f (isGridDivisible_zero p r s), hmap0]
    unfold heckeTwistOp at hc0
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub,
      map_smul, smul_eq_mul, hv0] at hc0
    have hmul : (1 - (α : R)) * MvPowerSeries.coeff 0 f = 0 := by
      rw [sub_mul, one_mul]
      exact hc0
    exact hα.mul_right_eq_zero.mp hmul
  | succ n ih =>
    intro β hβle
    by_cases hβ0 : β = 0
    · subst hβ0
      exact ih 0 (by simp)
    · have hc : MvPowerSeries.coeff β (heckeTwistOp p α f) = 0 := by
        rw [hf, map_zero]
      unfold heckeTwistOp at hc
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sub,
        map_smul, smul_eq_mul] at hc
      by_cases hdiv : IsGridDivisible p β
      · have hlt : (∑ ij : Fin r × Fin s, divGridIndex p β ij) < ∑ ij : Fin r × Fin s, β ij :=
          sum_divGridIndex_lt hp hβ0
        have hsmall : (∑ ij : Fin r × Fin s, divGridIndex p β ij) ≤ n := by
          omega
        have hprev : MvPowerSeries.coeff (divGridIndex p β) f = 0 := ih (divGridIndex p β) hsmall
        rw [coeff_vGridOp_of_divisible f hdiv, hprev, mul_zero, sub_zero] at hc
        exact hc
      · have hpg : IsPrimeGrid p β := (isPrimeGrid_iff_not_divisible β).mpr hdiv
        rw [coeff_vGridOp_of_primeGrid f hpg, mul_zero, sub_zero] at hc
        exact hc

/-- Injectivity of the two-step stabilization operator `heckeStabOp p α δ` for `1 < p` when
both `1 - α` and `1 - δ` are invertible in `R`. -/
theorem injective_heckeStabOp {p r s : ℕ} (hp : 1 < p) {R : Type*} [CommRing R] {α δ : Rˣ} (hα :
    IsUnit (1 - (α : R))) (hδ : IsUnit (1 - (δ : R))) : Function.Injective (heckeStabOp p α δ (r
    := r) (s := s)) := (injective_heckeTwistOp hp hα).comp (injective_heckeTwistOp hp hδ)

/-! ### 6. Ground Evaluations and Sharpness Counterexamples -/

/-- Elementary multi-index `e_{(0, 0)}` on the `(2 × 2)` Serre-Tate grid. -/
noncomputable def unitGridExp : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single ((0 : Fin 2), (0 : Fin 2))
    1

/-- Mixed multi-index `3 e_{(0, 0)} + e_{(0, 1)}` on the `(2 × 2)` Serre-Tate grid, divisible
by `3` at `(0, 0)` yet lattice-primitive modulo `3`. -/
noncomputable def mixedGridExp : (Fin 2 × Fin 2) →₀ ℕ :=
  Finsupp.single ((0 : Fin 2), (0 : Fin 2)) 3 + Finsupp.single ((0 : Fin 2), (1 : Fin 2)) 1

/-- Positive lattice-primitivity witness for `unitGridExp` at `p = 3`. -/
theorem isPrimeGrid_unitGridExp : IsPrimeGrid 3 unitGridExp := by
  refine ⟨((0 : Fin 2), (0 : Fin 2)), ?_⟩
  unfold unitGridExp
  rw [Finsupp.single_eq_same]
  decide

/-- Positive lattice-primitivity witness for `mixedGridExp` at `p = 3`. -/
theorem isPrimeGrid_mixedGridExp : IsPrimeGrid 3 mixedGridExp := by
  refine ⟨((0 : Fin 2), (1 : Fin 2)), ?_⟩
  have hne : ((0 : Fin 2), (1 : Fin 2)) ≠ ((0 : Fin 2), (0 : Fin 2)) := by
    decide
  have hval : mixedGridExp ((0 : Fin 2), (1 : Fin 2)) = 1 := by
    unfold mixedGridExp
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same, zero_add]
  rw [hval]
  decide

/-- Sharpness counterexample 1 (Non-commutativity of `U_p` and `V_p` on `(2, 2), p = 3`): on `1
: MvPowerSeries (Fin 2 × Fin 2) ℚ`, both `U_3 (V_3 1)` and `V_3 (U_3 1)` equal `1`, whereas on
`X_{(0,0)}`, `U_3 (V_3 X_{(0,0)}) = X_{(0,0)} ≠ 0 = V_3 (U_3 X_{(0,0)})`, so `uGridOp 3 ∘ₗ
vGridOp 3 ≠ vGridOp 3 ∘ₗ uGridOp 3`. -/
theorem noncomm_uGrid_vGrid_three : uGridOp 3 (vGridOp 3 (1 : MvPowerSeries (Fin 2 × Fin 2) ℚ)) =
    1 ∧ vGridOp 3 (uGridOp 3 (MvPowerSeries.X ((0 : Fin 2), (0 : Fin 2)) : MvPowerSeries (Fin 2 ×
    Fin 2) ℚ)) = 0 ∧ (uGridOp 3 : Module.End ℚ (MvPowerSeries (Fin 2 × Fin 2) ℚ)).comp (vGridOp 3)
    ≠ (vGridOp 3).comp (uGridOp 3) := by
  have hp3 : 0 < (3 : ℕ) := by decide
  refine ⟨uGridOp_vGridOp hp3 1, ?_, ?_⟩
  · have hu0 : uGridOp 3 (MvPowerSeries.X ((0 : Fin 2), (0 : Fin 2)) :
        MvPowerSeries (Fin 2 × Fin 2) ℚ) = 0 := by
      ext β
      rw [coeff_uGridOp, MvPowerSeries.coeff_X, map_zero]
      have hne : (3 : ℕ) • β ≠ unitGridExp := by
        intro heq
        have h00 : ((3 : ℕ) • β) ((0 : Fin 2), (0 : Fin 2)) =
            unitGridExp ((0 : Fin 2), (0 : Fin 2)) :=
          congrArg (fun m : (Fin 2 × Fin 2) →₀ ℕ => m ((0 : Fin 2), (0 : Fin 2))) heq
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, unitGridExp,
          Finsupp.single_eq_same] at h00
        omega
      change (if (3 : ℕ) • β = unitGridExp then (1 : ℚ) else 0) = 0
      simp only [hne, ↓reduceIte]
    rw [hu0, map_zero]
  · intro hcomm
    let X00 : MvPowerSeries (Fin 2 × Fin 2) ℚ := MvPowerSeries.X ((0 : Fin 2), (0 : Fin 2))
    have heval := LinearMap.congr_fun hcomm X00
    rw [LinearMap.comp_apply, LinearMap.comp_apply, uGridOp_vGridOp hp3] at heval
    have hc := congrArg (MvPowerSeries.coeff unitGridExp) heval
    have hx : MvPowerSeries.coeff unitGridExp X00 = 1 := by
      rw [MvPowerSeries.coeff_X]
      change (if unitGridExp = unitGridExp then (1 : ℚ) else 0) = 1
      simp only [↓reduceIte]
    rw [hx, coeff_vGridOp_of_primeGrid _ isPrimeGrid_unitGridExp] at hc
    exact one_ne_zero hc

/-- Sharpness counterexample 2 (Strict subspace inclusion between `strictDepleteOp` and
`pDepleteOp` on `(2, 2), p = 3`): the mixed monomial `monomial mixedGridExp 1` is fixed by
`pDepleteOp 3` (`gcd = 1`) yet annihilated by `strictDepleteOp 3` (`3 ∣ mixedGridExp (0, 0)`),
witnessing strict containment `range (strictDepleteOp 3) < range (pDepleteOp 3)`. -/
theorem strict_lt_range_pDeplete_three : pDepleteOp 3 (MvPowerSeries.monomial mixedGridExp (1 :
    ℚ)) = MvPowerSeries.monomial mixedGridExp (1 : ℚ) ∧ strictDepleteOp 3 (MvPowerSeries.monomial
    mixedGridExp (1 : ℚ)) = 0 ∧ LinearMap.range (strictDepleteOp 3 (r := 2) (s := 2) (R := ℚ)) <
        LinearMap.range (pDepleteOp 3 (r := 2) (s := 2) (R := ℚ)) := by
  have hp3 : 0 < (3 : ℕ) := by decide
  have hm_fix : pDepleteOp 3 (MvPowerSeries.monomial mixedGridExp (1 : ℚ)) =
      MvPowerSeries.monomial mixedGridExp (1 : ℚ) := by
    ext β
    by_cases hβ : β = mixedGridExp
    · subst hβ
      exact coeff_pDepleteOp_of_primeGrid _ isPrimeGrid_mixedGridExp
    · by_cases hdiv : IsGridDivisible 3 β
      · rw [coeff_pDepleteOp_of_divisible _ hdiv, MvPowerSeries.coeff_monomial_ne hβ]
      · have hpg : IsPrimeGrid 3 β := (isPrimeGrid_iff_not_divisible β).mpr hdiv
        rw [coeff_pDepleteOp_of_primeGrid _ hpg]
  have hm_zero : strictDepleteOp 3 (MvPowerSeries.monomial mixedGridExp (1 : ℚ)) = 0 := by
    ext β
    rw [map_zero]
    by_cases hβ : β = mixedGridExp
    · subst hβ
      have hdvd00 : 3 ∣ mixedGridExp ((0 : Fin 2), (0 : Fin 2)) := by
        have hne : ((0 : Fin 2), (0 : Fin 2)) ≠ ((0 : Fin 2), (1 : Fin 2)) := by decide
        have hval : mixedGridExp ((0 : Fin 2), (0 : Fin 2)) = 3 := by
          unfold mixedGridExp
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
        rw [hval]
      exact coeff_strictDeplete_of_dvd _ hdvd00
    · classical
      unfold strictDepleteOp
      rw [coeff_noncommProd_coordDeplete, MvPowerSeries.coeff_monomial_ne hβ]
      simp
  refine ⟨hm_fix, hm_zero, ?_⟩
  refine lt_of_le_of_ne
    (range_strictDeplete_le_pDeplete hp3 (by decide) (by decide)) ?_
  intro heq
  have hmem_p : MvPowerSeries.monomial mixedGridExp (1 : ℚ) ∈
      LinearMap.range (pDepleteOp 3) := ⟨MvPowerSeries.monomial mixedGridExp (1 : ℚ), hm_fix⟩
  rw [← heq] at hmem_p
  rcases hmem_p with ⟨g, hg⟩
  have hidem : strictDepleteOp 3 (MvPowerSeries.monomial mixedGridExp (1 : ℚ)) =
      MvPowerSeries.monomial mixedGridExp (1 : ℚ) := by
    rw [← hg]
    exact LinearMap.congr_fun (strictDepleteOp_idem 3) g
  rw [hm_zero] at hidem
  have hc := congrArg (MvPowerSeries.coeff mixedGridExp) hidem
  rw [map_zero, MvPowerSeries.coeff_monomial_same] at hc
  exact zero_ne_one hc

/-- Sharpness counterexample 3 (Failure of `μ_p^(r × s)` orthogonality at the non-primitive
root `ζ = 1` on `(2, 2), p = 3`): although `IsPrimeGrid 3 unitGridExp` holds, replacing a
primitive cube root of unity by `ζ = 1` yields `muTorsionSum 3 (1 : ℚ) unitGridExp = 81 > 80`
(nonzero). -/
theorem muTorsionSum_nonprimitive_one : ¬ IsPrimitiveRoot (1 : ℚ) 3 ∧ muTorsionSum 3 (1 : ℚ)
    unitGridExp = 81 ∧ (80 : ℚ) < muTorsionSum 3 (1 : ℚ) unitGridExp := by
  have hnotprim : ¬ IsPrimitiveRoot (1 : ℚ) 3 := by
    intro hprim
    have h1 := hprim.ne_one (by decide : 1 < 3)
    exact h1 rfl
  have hsum : muTorsionSum 3 (1 : ℚ) unitGridExp = 81 := by
    unfold muTorsionSum
    simp [Finset.card_univ, Fintype.card_pi, Fintype.card_prod]
  refine ⟨hnotprim, hsum, ?_⟩
  rw [hsum]
  norm_num

end AlgebraicGeometry.ShimuraVarieties.PdepletionOperator
