/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Coefficientwise Stabilization, Summable Families, and Multipliable Families of Power Series

This module develops purely algebraic (topology-free) coefficientwise stabilization, summable
families, $X^n$-congruence, and finitely determined infinite products in `PowerSeries R`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Coefficientwise summability (`DeterminesSumCoeff`, `SummableFamily`, `formalSum`)**: A family
  `f : ι → R⟦X⟧` is coefficientwise essentially finite (`SummableFamily f`) when each degree-`n`
  support `{i | coeff n (f i) ≠ 0}` is finite, with formal sum `formalSum f := mk fun n ↦ ∑ᶠ i,
  coeff n (f i)`. Over a ring, `SummableFamily f` is equivalent to every degree-`n` sum
  coefficient being finitely determined (`summableFamily_iff_forall_exists_determinesSumCoeff`).
- **Truncation congruence (`ModPowEq`)**: Degree-`< n` agreement `ModPowEq n f g` is an equivalence
  relation respected by addition and multiplication, equivalent over a commutative ring to
  `X ^ n ∣ f - g`, and stable under multiplication by `1 + g` whenever `ModPowEq n g 0`.
- **Finitely determined infinite products (`DeterminesProdCoeff`, `MultipliableFamily`,
  `HasFormalProd`, `formalProd`)**: A family `f : ι → R⟦X⟧` is multipliable when for every `n`
  some finite subset `M : Finset ι` stabilizes `coeff n (∏ i ∈ J, f i)` across all finite supersets
  `J ⊇ M`. The stabilized limit series is unique (`HasFormalProd.unique`), agrees with `∏ i, f i`
  for finite index types, and satisfies `multipliableFamily_one_add_of_summableFamily`: if
  `SummableFamily g`, then `fun i ↦ 1 + g i` is multipliable.
- **Discrete coefficientwise stabilization of sequences (`CoeffTendsto`)**: Stabilization of each
  coefficient along `Filter.atTop` respects addition and multiplication, holds for polynomial
  truncations `trunc d f`, and links partial sums and partial products of `ℕ`-indexed families to
  `formalSum` and `formalProd`.

## Main definitions

- `PowerSeries.DeterminesSumCoeff`, `PowerSeries.SummableFamily`, `PowerSeries.formalSum`:
  coefficientwise finite determination, summable families, and formal infinite sums.
- `PowerSeries.ModPowEq`: congruence modulo $X^n$ (coefficient agreement in degrees `< n`).
- `PowerSeries.DeterminesProdCoeff`, `PowerSeries.MultipliableFamily`, `PowerSeries.HasFormalProd`,
  `PowerSeries.formalProd`: finitely determined formal infinite products.
- `PowerSeries.CoeffTendsto`: discrete coefficientwise stabilization of sequences along
  `Filter.atTop`.

## Main results

- `PowerSeries.summableFamily_iff_forall_exists_determinesSumCoeff`: over a ring, summability is
  equivalent to finite determination of every degree-`n` sum coefficient.
- `PowerSeries.modPowEq_iff_X_pow_dvd_sub`, `PowerSeries.modPowEq_mul_one_add_of_zero`:
  characterization of `ModPowEq` via $X^n$-divisibility and vanishing-factor irrelevance.
- `PowerSeries.multipliableFamily_iff_existsUnique_hasFormalProd`: multipliability is equivalent
  to existence and uniqueness of a formal infinite product.
- `PowerSeries.multipliableFamily_one_add_of_summableFamily`: if `g` is summable, then
  `fun i ↦ 1 + g i` is multipliable.
- `PowerSeries.SummableFamily.coeffTendsto_partialSum`,
  `PowerSeries.MultipliableFamily.coeffTendsto_partialProd`: partial sums and partial products of
  `ℕ`-indexed summable/multipliable families stabilize coefficientwise to `formalSum`/`formalProd`.

## References

* N. Bourbaki, *Elements of Mathematics: Algebra II, Chapters 4–7*, Springer-Verlag, Berlin,
  Ch. IV, §4–§5.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997, Ch. 1,
  `doi:10.1017/cbo9780511805967`.
* L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Co., Dordrecht, 1974, Ch. I,
  `doi:10.1007/978-94-010-2196-8`.

## Tags

formal power series, infinite product, formal sum, coefficientwise stabilization, X-adic congruence
-/

public section

open Finset Filter

namespace PowerSeries

universe u v w

/-! ### 1. Coefficientwise Summability and Formal Infinite Sums -/

section SummableFamily

/-- A finite subset `M : Finset ι` determines the degree-`n` sum coefficient of `f : ι → R⟦X⟧` if
every finite superset `J ⊇ M` yields the same degree-`n` partial-sum coefficient. -/
@[expose] def DeterminesSumCoeff {ι : Type u} {R : Type v} [Semiring R]
    (f : ι → R⟦X⟧) (n : ℕ) (M : Finset ι) : Prop :=
  ∀ J : Finset ι, M ⊆ J → coeff n (∑ i ∈ J, f i) = coeff n (∑ i ∈ M, f i)

theorem determinesSumCoeff_def {ι : Type u} {R : Type v} [Semiring R]
    (f : ι → R⟦X⟧) (n : ℕ) (M : Finset ι) :
    DeterminesSumCoeff f n M ↔
      ∀ J : Finset ι, M ⊆ J → coeff n (∑ i ∈ J, f i) = coeff n (∑ i ∈ M, f i) := Iff.rfl

/-- A family `f : ι → R⟦X⟧` is *summable* (coefficientwise essentially finite) if for every degree
`n : ℕ`, only finitely many indices `i : ι` have `coeff n (f i) ≠ 0`. -/
@[expose] def SummableFamily {ι : Type u} {R : Type v} [Semiring R] (f : ι → R⟦X⟧) : Prop :=
  ∀ n : ℕ, {i : ι | coeff n (f i) ≠ 0}.Finite

theorem summableFamily_def {ι : Type u} {R : Type v} [Semiring R] (f : ι → R⟦X⟧) :
    SummableFamily f ↔ ∀ n : ℕ, {i : ι | coeff n (f i) ≠ 0}.Finite := Iff.rfl

/-- Formal infinite sum of a family `f : ι → R⟦X⟧`, defined coefficientwise via `finsum`. -/
@[expose] noncomputable def formalSum {ι : Type u} {R : Type v} [Semiring R]
    (f : ι → R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ ∑ᶠ i : ι, coeff n (f i)

theorem formalSum_def {ι : Type u} {R : Type v} [Semiring R] (f : ι → R⟦X⟧) :
    formalSum f = mk fun n ↦ ∑ᶠ i : ι, coeff n (f i) := rfl

@[simp, grind =]
theorem coeff_formalSum {ι : Type u} {R : Type v} [Semiring R]
    (f : ι → R⟦X⟧) (n : ℕ) :
    coeff n (formalSum f) = ∑ᶠ i : ι, coeff n (f i) :=
  coeff_mk n _

/-- Every family indexed by a finite type is summable. -/
theorem summableFamily_of_finite {ι : Type u} {R : Type v} [Semiring R] [Finite ι]
    (f : ι → R⟦X⟧) : SummableFamily f :=
  fun _ ↦ Set.toFinite _

/-- On a `Fintype`, `formalSum f` coincides with `∑ i, f i`. -/
@[simp]
theorem formalSum_fintype {ι : Type u} {R : Type v} [Semiring R] [Fintype ι]
    (f : ι → R⟦X⟧) : formalSum f = ∑ i : ι, f i := by
  ext n
  simp [finsum_eq_sum_of_fintype, map_sum]

/-- Subfamilies (and injective reindexings) of summable families remain summable. -/
theorem SummableFamily.comp_injective {ι : Type u} {κ : Type w} {R : Type v} [Semiring R]
    {f : ι → R⟦X⟧} (hf : SummableFamily f) {g : κ → ι} (hg : Function.Injective g) :
    SummableFamily (f ∘ g) :=
  fun n ↦ (hf n).preimage hg.injOn

/-- Bijective reindexing preserves `SummableFamily`. -/
theorem summableFamily_equiv {ι : Type u} {κ : Type w} {R : Type v} [Semiring R]
    (e : κ ≃ ι) (f : ι → R⟦X⟧) :
    SummableFamily (f ∘ e) ↔ SummableFamily f :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_injective e.symm.injective,
   fun h ↦ h.comp_injective e.injective⟩

/-- Bijective reindexing preserves `formalSum`. -/
theorem formalSum_equiv {ι : Type u} {κ : Type w} {R : Type v} [Semiring R]
    (e : κ ≃ ι) (f : ι → R⟦X⟧) :
    formalSum (f ∘ e) = formalSum f := by
  ext n
  simpa [coeff_formalSum] using finsum_comp_equiv e (f := fun i ↦ coeff n (f i))

/-- Any finite set `M` containing the degree-`n` support determines the degree-`n` sum
coefficient. -/
theorem SummableFamily.determinesSumCoeff_of_support_subset {ι : Type u} {R : Type v}
    [Semiring R] {f : ι → R⟦X⟧} (n : ℕ) (M : Finset ι)
    (hM : {i : ι | coeff n (f i) ≠ 0} ⊆ (M : Set ι)) :
    DeterminesSumCoeff f n M := by
  intro J hMJ
  rw [map_sum, map_sum]
  refine (Finset.sum_subset hMJ fun i _ hiM ↦ ?_).symm
  by_contra hne
  exact hiM (Finset.mem_coe.mp (hM hne))

/-- If `f` is summable and `M` determines the degree-`n` sum coefficient, then `coeff n (formalSum
f)` equals `coeff n (∑ i ∈ M, f i)`. -/
theorem SummableFamily.coeff_formalSum_eq_sum_of_determinesSumCoeff {ι : Type u} {R : Type v}
    [Semiring R] {f : ι → R⟦X⟧} (hf : SummableFamily f) {n : ℕ} {M : Finset ι}
    (hM : DeterminesSumCoeff f n M) :
    coeff n (formalSum f) = coeff n (∑ i ∈ M, f i) := by
  classical
  let S := (hf n).toFinset
  have hsupp : Function.support (fun i ↦ coeff n (f i)) ⊆ ↑(M ∪ S) := by
    intro i hi
    exact Finset.mem_coe.mpr (Finset.mem_union_right M ((hf n).mem_toFinset.mpr hi))
  rw [coeff_formalSum, finsum_eq_sum_of_support_subset _ hsupp, ← map_sum]
  exact hM (M ∪ S) Finset.subset_union_left

/-- Over a ring, `SummableFamily f` holds if and only if every degree-`n` sum coefficient of `f`
is finitely determined. -/
theorem summableFamily_iff_forall_exists_determinesSumCoeff {ι : Type u} {R : Type v}
    [Ring R] (f : ι → R⟦X⟧) :
    SummableFamily f ↔ ∀ n : ℕ, ∃ M : Finset ι, DeterminesSumCoeff f n M := by
  constructor
  · intro hf n
    refine ⟨(hf n).toFinset, SummableFamily.determinesSumCoeff_of_support_subset n _ ?_⟩
    intro i hi
    exact Finset.mem_coe.mpr ((hf n).mem_toFinset.mpr hi)
  · intro h n
    classical
    obtain ⟨M, hM⟩ := h n
    refine M.finite_toSet.subset fun i hi ↦ ?_
    by_contra hiM
    have hins := hM (insert i M) (Finset.subset_insert i M)
    rw [map_sum, map_sum, Finset.sum_insert hiM] at hins
    have hzero : coeff n (f i) = 0 := by
      simpa using congr_arg (fun x ↦ x - ∑ j ∈ M, coeff n (f j)) hins
    exact hi hzero

/-- The monomial family `n ↦ C (coeff n f) * X ^ n` of any power series `f` is summable. -/
theorem summableFamily_monomial {R : Type v} [Semiring R] (f : R⟦X⟧) :
    SummableFamily (fun k : ℕ ↦ C (coeff k f) * X ^ k) := by
  intro n
  refine (Set.finite_singleton n).subset fun k hk ↦ ?_
  by_contra hkn
  apply hk
  simp [Ne.symm hkn]

/-- Every formal power series `f` equals the formal infinite sum of its monomials
`C (coeff k f) * X ^ k`. -/
theorem formalSum_monomial {R : Type v} [Semiring R] (f : R⟦X⟧) :
    formalSum (fun k : ℕ ↦ C (coeff k f) * X ^ k) = f := by
  ext n
  rw [coeff_formalSum, finsum_eq_single _ n]
  · simp
  · intro k hkn
    simp [Ne.symm hkn]

end SummableFamily

/-! ### 2. $X^n$-Congruence (`ModPowEq`) -/

section ModPowEq

/-- Two formal power series `f, g : R⟦X⟧` are congruent modulo $X^n$ (`ModPowEq n f g`) if their
coefficients agree in all degrees `k < n`. -/
@[expose] def ModPowEq {R : Type v} [Semiring R] (n : ℕ) (f g : R⟦X⟧) : Prop :=
  ∀ k < n, coeff k f = coeff k g

theorem modPowEq_def {R : Type v} [Semiring R] (n : ℕ) (f g : R⟦X⟧) :
    ModPowEq n f g ↔ ∀ k < n, coeff k f = coeff k g := Iff.rfl

/-- Congruence modulo $X^n$ is reflexive. -/
theorem ModPowEq.refl {R : Type v} [Semiring R] (n : ℕ) (f : R⟦X⟧) : ModPowEq n f f :=
  fun _ _ ↦ rfl

/-- Congruence modulo $X^n$ is symmetric. -/
theorem ModPowEq.symm {R : Type v} [Semiring R] {n : ℕ} {f g : R⟦X⟧} (h : ModPowEq n f g) :
    ModPowEq n g f :=
  fun k hk ↦ (h k hk).symm

/-- Congruence modulo $X^n$ is transitive. -/
theorem ModPowEq.trans {R : Type v} [Semiring R] {n : ℕ} {f g h : R⟦X⟧}
    (h₁ : ModPowEq n f g) (h₂ : ModPowEq n g h) : ModPowEq n f h :=
  fun k hk ↦ (h₁ k hk).trans (h₂ k hk)

/-- Congruence modulo $X^n$ is compatible with addition. -/
theorem ModPowEq.add {R : Type v} [Semiring R] {n : ℕ} {f₁ f₂ g₁ g₂ : R⟦X⟧}
    (hf : ModPowEq n f₁ f₂) (hg : ModPowEq n g₁ g₂) :
    ModPowEq n (f₁ + g₁) (f₂ + g₂) := by
  intro k hk
  simp [hf k hk, hg k hk]

/-- Congruence modulo $X^n$ is compatible with Cauchy multiplication. -/
theorem ModPowEq.mul {R : Type v} [Semiring R] {n : ℕ} {f₁ f₂ g₁ g₂ : R⟦X⟧}
    (hf : ModPowEq n f₁ f₂) (hg : ModPowEq n g₁ g₂) :
    ModPowEq n (f₁ * g₁) (f₂ * g₂) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_eq := Finset.mem_antidiagonal.mp hij
  rw [hf ij.1 (by omega), hg ij.2 (by omega)]

/-- Over a commutative ring, `ModPowEq n f g` holds if and only if `X ^ n` divides `f - g`. -/
theorem modPowEq_iff_X_pow_dvd_sub {R : Type v} [CommRing R] (n : ℕ) (f g : R⟦X⟧) :
    ModPowEq n f g ↔ X ^ n ∣ f - g := by
  rw [X_pow_dvd_iff, modPowEq_def]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  rw [map_sub, sub_eq_zero]

/-- Multiplying any series `a` by `1 + g` preserves all coefficients `< n` whenever `g` has
vanishing coefficients in degrees `< n`. -/
theorem modPowEq_mul_one_add_of_zero {R : Type v} [Semiring R] {n : ℕ} (a : R⟦X⟧) {g : R⟦X⟧}
    (hg : ModPowEq n g 0) : ModPowEq n (a * (1 + g)) a := by
  simpa using (ModPowEq.refl n a).mul ((ModPowEq.refl n 1).add hg)

end ModPowEq

/-! ### 3. Finitely Determined Infinite Products (`MultipliableFamily`, `formalProd`) -/

section MultipliableFamily

/-- A finite subset `M : Finset ι` determines the degree-`n` product coefficient of `f : ι → R⟦X⟧`
if every finite superset `J ⊇ M` has the same degree-`n` partial-product coefficient. -/
@[expose] def DeterminesProdCoeff {ι : Type u} {R : Type v} [CommSemiring R]
    (f : ι → R⟦X⟧) (n : ℕ) (M : Finset ι) : Prop :=
  ∀ J : Finset ι, M ⊆ J → coeff n (∏ i ∈ J, f i) = coeff n (∏ i ∈ M, f i)

theorem determinesProdCoeff_def {ι : Type u} {R : Type v} [CommSemiring R]
    (f : ι → R⟦X⟧) (n : ℕ) (M : Finset ι) :
    DeterminesProdCoeff f n M ↔
      ∀ J : Finset ι, M ⊆ J → coeff n (∏ i ∈ J, f i) = coeff n (∏ i ∈ M, f i) := Iff.rfl

/-- Well-definedness of stabilized product coefficients: any two finite subsets determining the
degree-`n` product coefficient yield identical degree-`n` partial-product coefficients. -/
theorem DeterminesProdCoeff.eq_of_determinesProdCoeff {ι : Type u} {R : Type v} [CommSemiring R]
    {f : ι → R⟦X⟧} {n : ℕ} {M₁ M₂ : Finset ι}
    (h₁ : DeterminesProdCoeff f n M₁) (h₂ : DeterminesProdCoeff f n M₂) :
    coeff n (∏ i ∈ M₁, f i) = coeff n (∏ i ∈ M₂, f i) := by
  classical
  rw [← h₁ (M₁ ∪ M₂) Finset.subset_union_left, ← h₂ (M₁ ∪ M₂) Finset.subset_union_right]

/-- A family `f : ι → R⟦X⟧` is *multipliable* if every degree-`n` product coefficient is finitely
determined. -/
@[expose] def MultipliableFamily {ι : Type u} {R : Type v} [CommSemiring R]
    (f : ι → R⟦X⟧) : Prop :=
  ∀ n : ℕ, ∃ M : Finset ι, DeterminesProdCoeff f n M

theorem multipliableFamily_def {ι : Type u} {R : Type v} [CommSemiring R] (f : ι → R⟦X⟧) :
    MultipliableFamily f ↔ ∀ n : ℕ, ∃ M : Finset ι, DeterminesProdCoeff f n M := Iff.rfl

/-- Relational predicate asserting that `p : R⟦X⟧` is the coefficientwise stabilized infinite
product of `f : ι → R⟦X⟧`. -/
@[expose] def HasFormalProd {ι : Type u} {R : Type v} [CommSemiring R]
    (f : ι → R⟦X⟧) (p : R⟦X⟧) : Prop :=
  ∀ n : ℕ, ∃ M : Finset ι, ∀ J : Finset ι, M ⊆ J → coeff n (∏ i ∈ J, f i) = coeff n p

theorem hasFormalProd_def {ι : Type u} {R : Type v} [CommSemiring R] (f : ι → R⟦X⟧) (p : R⟦X⟧) :
    HasFormalProd f p ↔
      ∀ n : ℕ, ∃ M : Finset ι, ∀ J : Finset ι, M ⊆ J → coeff n (∏ i ∈ J, f i) = coeff n p :=
  Iff.rfl

/-- Uniqueness of the formal infinite product of a family `f`. -/
theorem HasFormalProd.unique {ι : Type u} {R : Type v} [CommSemiring R] {f : ι → R⟦X⟧}
    {p₁ p₂ : R⟦X⟧} (h₁ : HasFormalProd f p₁) (h₂ : HasFormalProd f p₂) : p₁ = p₂ := by
  classical
  ext n
  obtain ⟨M₁, hM₁⟩ := h₁ n
  obtain ⟨M₂, hM₂⟩ := h₂ n
  rw [← hM₁ (M₁ ∪ M₂) Finset.subset_union_left, hM₂ (M₁ ∪ M₂) Finset.subset_union_right]

/-- `MultipliableFamily f` holds if and only if there exists a unique `p : R⟦X⟧` satisfying
`HasFormalProd f p`. -/
theorem multipliableFamily_iff_existsUnique_hasFormalProd {ι : Type u} {R : Type v}
    [CommSemiring R] (f : ι → R⟦X⟧) :
    MultipliableFamily f ↔ ∃! p : R⟦X⟧, HasFormalProd f p := by
  constructor
  · intro hf
    choose M hM using hf
    refine ⟨mk (fun n ↦ coeff n (∏ i ∈ M n, f i)), ?_, fun q hq ↦ ?_⟩
    · intro n
      refine ⟨M n, fun J hJ ↦ ?_⟩
      simpa using hM n J hJ
    · exact (hq.unique fun n ↦ ⟨M n, fun J hJ ↦ by simpa using hM n J hJ⟩)
  · rintro ⟨p, hp, _⟩ n
    obtain ⟨M, hM⟩ := hp n
    refine ⟨M, fun J hJ ↦ ?_⟩
    rw [hM J hJ, hM M Finset.Subset.rfl]

/-- Formal infinite product of a family `f : ι → R⟦X⟧`, equal to the unique `p` satisfying
`HasFormalProd f p` when `f` is multipliable and `1` otherwise. -/
@[expose] noncomputable def formalProd {ι : Type u} {R : Type v} [CommSemiring R]
    (f : ι → R⟦X⟧) : R⟦X⟧ := by
  classical
  exact if h : ∃ p : R⟦X⟧, HasFormalProd f p then h.choose else 1

/-- Every multipliable family satisfies `HasFormalProd f (formalProd f)`. -/
theorem MultipliableFamily.hasFormalProd_formalProd {ι : Type u} {R : Type v} [CommSemiring R]
    {f : ι → R⟦X⟧} (hf : MultipliableFamily f) :
    HasFormalProd f (formalProd f) := by
  classical
  obtain ⟨p, hp, _⟩ := (multipliableFamily_iff_existsUnique_hasFormalProd f).mp hf
  have hex : ∃ q : R⟦X⟧, HasFormalProd f q := ⟨p, hp⟩
  simpa [formalProd, hex] using hex.choose_spec

/-- If `HasFormalProd f p` holds, then `formalProd f = p`. -/
theorem HasFormalProd.formalProd_eq {ι : Type u} {R : Type v} [CommSemiring R] {f : ι → R⟦X⟧}
    {p : R⟦X⟧} (hp : HasFormalProd f p) : formalProd f = p := by
  have hf : MultipliableFamily f :=
    (multipliableFamily_iff_existsUnique_hasFormalProd f).mpr ⟨p, hp, fun q hq ↦ hq.unique hp⟩
  exact hf.hasFormalProd_formalProd.unique hp

/-- On a `Fintype`, every family is multipliable and `formalProd f` coincides with `∏ i, f i`. -/
@[simp]
theorem formalProd_fintype {ι : Type u} {R : Type v} [CommSemiring R] [Fintype ι]
    (f : ι → R⟦X⟧) : formalProd f = ∏ i : ι, f i := by
  apply HasFormalProd.formalProd_eq
  intro n
  refine ⟨Finset.univ, fun J hJ ↦ ?_⟩
  rw [Finset.eq_univ_of_forall fun x ↦ hJ (Finset.mem_univ x)]

private lemma modPowEq_prod_one_add {ι : Type u} {R : Type v} [CommSemiring R]
    {n : ℕ} (a : R⟦X⟧) (D : Finset ι) {g : ι → R⟦X⟧}
    (hD : ∀ i ∈ D, ModPowEq n (g i) 0) :
    ModPowEq n (a * ∏ i ∈ D, (1 + g i)) a := by
  classical
  induction D using Finset.induction_on generalizing a with
  | empty => simpa using ModPowEq.refl n a
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, ← mul_assoc]
    exact (ih (a * (1 + g j)) fun i hi ↦ hD i (Finset.mem_insert_of_mem hi)).trans
      (modPowEq_mul_one_add_of_zero a (hD j (Finset.mem_insert_self j S)))

/-- Fundamental criterion for infinite formal products: for any coefficientwise summable family
`g : ι → R⟦X⟧`, the shifted family `fun i ↦ 1 + g i` is multipliable. -/
theorem multipliableFamily_one_add_of_summableFamily {ι : Type u} {R : Type v} [CommSemiring R]
    {g : ι → R⟦X⟧} (hg : SummableFamily g) :
    MultipliableFamily (fun i ↦ 1 + g i) := by
  classical
  intro n
  let M : Finset ι := (Finset.range (n + 1)).biUnion fun k ↦ (hg k).toFinset
  refine ⟨M, fun J hMJ ↦ ?_⟩
  have hdisj : Disjoint M (J \ M) := Finset.disjoint_sdiff
  have hunion : M ∪ (J \ M) = J := Finset.union_sdiff_of_subset hMJ
  rw [← hunion, Finset.prod_union hdisj]
  have hvan : ∀ i ∈ J \ M, ModPowEq (n + 1) (g i) 0 := by
    intro i hi k hk
    rw [Finset.mem_sdiff] at hi
    simp only [map_zero]
    by_contra hne
    apply hi.2
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, (hg k).mem_toFinset.mpr hne⟩
  exact modPowEq_prod_one_add (∏ i ∈ M, (1 + g i)) (J \ M) hvan n (Nat.lt_succ_self n)

/-- Non-vacuity witness: the family `i ↦ 1 + X ^ i` (`i : ℕ`) is multipliable over every
commutative semiring `R`. -/
theorem multipliableFamily_one_add_X_pow (R : Type v) [CommSemiring R] :
    MultipliableFamily (fun i : ℕ ↦ (1 : R⟦X⟧) + X ^ i) := by
  apply multipliableFamily_one_add_of_summableFamily
  intro n
  refine (Set.finite_singleton n).subset fun i hi ↦ ?_
  by_contra hin
  apply hi
  simp [Ne.symm hin]

end MultipliableFamily

/-! ### 4. Discrete Coefficientwise Stabilization of Sequences (`CoeffTendsto`) -/

section CoeffTendsto

/-- A sequence `F : ℕ → R⟦X⟧` stabilizes coefficientwise to `f : R⟦X⟧` (`CoeffTendsto F f`) if for
every degree `d`, `coeff d (F i) = coeff d f` holds eventually as `i → ∞`. -/
@[expose] def CoeffTendsto {R : Type v} [Semiring R] (F : ℕ → R⟦X⟧) (f : R⟦X⟧) : Prop :=
  ∀ d : ℕ, ∀ᶠ i in atTop, coeff d (F i) = coeff d f

theorem coeffTendsto_def {R : Type v} [Semiring R] (F : ℕ → R⟦X⟧) (f : R⟦X⟧) :
    CoeffTendsto F f ↔ ∀ d : ℕ, ∀ᶠ i in atTop, coeff d (F i) = coeff d f := Iff.rfl

/-- Uniqueness of discrete coefficientwise sequence limits. -/
theorem CoeffTendsto.unique {R : Type v} [Semiring R] {F : ℕ → R⟦X⟧} {f g : R⟦X⟧}
    (hf : CoeffTendsto F f) (hg : CoeffTendsto F g) : f = g := by
  ext d
  obtain ⟨i, hfi, hgi⟩ := ((hf d).and (hg d)).exists
  exact hfi.symm.trans hgi

/-- Discrete coefficientwise stabilization is compatible with addition. -/
theorem CoeffTendsto.add {R : Type v} [Semiring R] {F G : ℕ → R⟦X⟧} {f g : R⟦X⟧}
    (hf : CoeffTendsto F f) (hg : CoeffTendsto G g) :
    CoeffTendsto (fun i ↦ F i + G i) (f + g) := by
  intro d
  filter_upwards [hf d, hg d] with i hfi hgi
  simp [hfi, hgi]

private lemma CoeffTendsto.eventually_modPowEq {R : Type v} [Semiring R] {F : ℕ → R⟦X⟧}
    {f : R⟦X⟧} (hf : CoeffTendsto F f) (m : ℕ) :
    ∀ᶠ i in atTop, ModPowEq m (F i) f := by
  induction m with
  | zero => exact Eventually.of_forall fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    filter_upwards [ih, hf m] with i hi hfm k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact hi k hlt
    · exact hfm

/-- Discrete coefficientwise stabilization is compatible with Cauchy multiplication. -/
theorem CoeffTendsto.mul {R : Type v} [Semiring R] {F G : ℕ → R⟦X⟧} {f g : R⟦X⟧}
    (hf : CoeffTendsto F f) (hg : CoeffTendsto G g) :
    CoeffTendsto (fun i ↦ F i * G i) (f * g) := by
  intro d
  filter_upwards [hf.eventually_modPowEq (d + 1), hg.eventually_modPowEq (d + 1)] with i hF hG
  exact (hF.mul hG) d (Nat.lt_succ_self d)

/-- Every formal power series `f` is the coefficientwise stabilization limit of its polynomial
truncations `trunc i f`. -/
theorem coeffTendsto_trunc {R : Type v} [CommSemiring R] (f : R⟦X⟧) :
    CoeffTendsto (fun i : ℕ ↦ (trunc i f : R⟦X⟧)) f := by
  intro d
  refine eventually_atTop.mpr ⟨d + 1, fun i hi ↦ ?_⟩
  simp [coeff_trunc, show d < i by omega]

/-- For a summable sequence `f : ℕ → R⟦X⟧`, the partial sums `∑ k ∈ range i, f k` stabilize
coefficientwise to `formalSum f`. -/
theorem SummableFamily.coeffTendsto_partialSum {R : Type v} [Semiring R] {f : ℕ → R⟦X⟧}
    (hf : SummableFamily f) :
    CoeffTendsto (fun i : ℕ ↦ ∑ k ∈ Finset.range i, f k) (formalSum f) := by
  classical
  intro d
  let S := (hf d).toFinset
  let N := S.sup id + 1
  refine eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
  have hsub : S ⊆ Finset.range i := by
    intro k hk
    rw [Finset.mem_range]
    have hle : k ≤ S.sup id := Finset.le_sup (f := id) hk
    omega
  have hdet : DeterminesSumCoeff f d (Finset.range i) := by
    refine SummableFamily.determinesSumCoeff_of_support_subset d _ fun k hk ↦ ?_
    exact Finset.mem_coe.mpr (hsub ((hf d).mem_toFinset.mpr hk))
  exact (hf.coeff_formalSum_eq_sum_of_determinesSumCoeff hdet).symm

/-- For a multipliable sequence `f : ℕ → R⟦X⟧`, the partial products `∏ k ∈ range i, f k`
stabilize coefficientwise to `formalProd f`. -/
theorem MultipliableFamily.coeffTendsto_partialProd {R : Type v} [CommSemiring R] {f : ℕ → R⟦X⟧}
    (hf : MultipliableFamily f) :
    CoeffTendsto (fun i : ℕ ↦ ∏ k ∈ range i, f k) (formalProd f) := by
  intro d
  obtain ⟨M, hM⟩ := hf.hasFormalProd_formalProd d
  refine eventually_atTop.mpr ⟨M.sup id + 1, fun i hi ↦ hM (Finset.range i) fun k hk ↦ ?_⟩
  rw [Finset.mem_range]
  have hle : k ≤ M.sup id := Finset.le_sup (f := id) hk
  omega

end CoeffTendsto

end PowerSeries
