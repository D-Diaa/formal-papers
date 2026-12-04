module

public import PaperLib.Combinatorics.Enumerative.DesignatedPartition.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Data.Set.Card

/-!
# Generating Series and Euler Product Identities for Partitions with Designated Summands

Formal power series generating functions, local cyclotomic factor identities, infinite product
expansions in `PowerSeries.WithPiTopology`, and the Andrews–Lewis–Lovejoy Euler product
factorizations for unrestricted partitions with designated summands (`PD(n)`), `A`-restricted
designated partitions (`PD_A(n)`), odd-part designated partitions (`PDO(n)`), and `ℓ`-regular
designated partitions (`PD_ℓ(n)`). All proofs use only standard Lean axioms.

## Main definitions

- `PaperLib.Nat.Partition.restrictedDesignatedPartitions`: finite set of `A`-restricted partitions
  of `n` with designated summands.
- `PaperLib.Nat.Partition.restrictedDesignatedPartitionCount`: counting function `PD_A(n)` of
  `A`-restricted designated partitions.
- `PaperLib.Nat.Partition.designatedPartitionSeries`,
  `PaperLib.Nat.Partition.restrictedDesignatedPartitionSeries`,
  `PaperLib.Nat.Partition.oddDesignatedPartitionSeries`,
  `PaperLib.Nat.Partition.regularDesignatedPartitionSeries`: ordinary generating series in `R⟦X⟧`
  over an arbitrary semiring `R`.
- `PaperLib.Nat.Partition.designatedLocalFactor`: explicit single-part local factor
  `1 + ∑_{j ≥ 1} j X^{i j}` in `R⟦X⟧`.

## Main results

- `PaperLib.Nat.Partition.restrictedDesignatedPartitionCount_eq_sum_prod_count`,
  `PaperLib.Nat.Partition.restrictedDesignatedPartitionCount_eq_sum_toFinsupp_prod`:
  fiberwise multiplicity-product and `Finsupp`-product formulas for `PD_A(n)`.
- `PaperLib.Nat.Partition.one_sub_sq_mul_one_add_sum_range_succ_smul_pow`,
  `PaperLib.Nat.Partition.one_add_tsum_succ_smul_pow_mul_cyclotomic`,
  `PaperLib.Nat.Partition.expand_designatedLocalFactor`,
  `PaperLib.Nat.Partition.designatedLocalFactor_one_mul_one_sub_X_sq`,
  `PaperLib.Nat.Partition.designatedLocalFactor_mul_cyclotomic`:
  local cyclotomic factor identities `g_m(X) (1 - X^m) (1 - X^{2m}) (1 - X^{3m}) = 1 - X^{6m}`.
- `PaperLib.Nat.Partition.designatedPartitionSeries_eq_genFun`,
  `PaperLib.Nat.Partition.restrictedDesignatedPartitionSeries_eq_genFun`,
  `PaperLib.Nat.Partition.oddDesignatedPartitionSeries_eq_genFun`,
  `PaperLib.Nat.Partition.regularDesignatedPartitionSeries_eq_genFun`,
  `PaperLib.Nat.Partition.hasProd_designatedLocalFactor_designatedPartitionSeries`,
  `PaperLib.Nat.Partition.hasProd_designatedLocalFactor_restrictedDesignatedPartitionSeries`,
  `PaperLib.Nat.Partition.hasProd_designatedLocalFactor_oddDesignatedPartitionSeries`,
  `PaperLib.Nat.Partition.hasProd_designatedLocalFactor_regularDesignatedPartitionSeries`,
  `PaperLib.Nat.Partition.hasProd_designatedPartitionSeries`,
  `PaperLib.Nat.Partition.hasProd_restrictedDesignatedPartitionSeries`,
  `PaperLib.Nat.Partition.hasProd_oddDesignatedPartitionSeries`,
  `PaperLib.Nat.Partition.hasProd_regularDesignatedPartitionSeries`:
  `Nat.Partition.genFun` bridges and infinite Euler product expansions.
- `PaperLib.Nat.Partition.designatedPartitionSeries_mul_pentagonalSeries`,
  `PaperLib.Nat.Partition.designatedPartitionSeries_eq_mul_inverse`,
  `PaperLib.Nat.Partition.designatedPartitionSeries_eq_regular_mul_expand`,
  `PaperLib.Nat.Partition.regularDesignatedPartitionSeries_mul_pentagonalSeries`,
  `PaperLib.Nat.Partition.regularDesignatedPartitionSeries_eq_mul_inverse`,
  `PaperLib.Nat.Partition.regularDesignatedPartitionSeries_two_mul_pentagonalSeries`,
  `PaperLib.Nat.Partition.regularDesignatedPartitionSeries_two_eq_mul_inverse`,
  `PaperLib.Nat.Partition.regularDesignatedPartitionSeries_three_mul_pentagonalSeries`,
  `PaperLib.Nat.Partition.oddDesignatedPartitionSeries_mul_pentagonalSeries`,
  `PaperLib.Nat.Partition.oddDesignatedPartitionSeries_eq_mul_inverse`:
  Andrews–Lewis–Lovejoy pentagonal generating-function identities and quotient forms.

## References

- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
- G. E. Andrews, R. P. Lewis, and J. Lovejoy, *Partitions with designated summands*,
  Discrete Math. 257 (2002).
- W. Y. C. Chen, K. Q. Ji, H.-T. Jin, and E. Y. Y. Shen, *On the number of partitions with
  designated summands*, J. Number Theory 133 (2013), 2929–2938,
  `doi:10.1016/j.jnt.2013.02.010`.
- E. X. W. Xia, *Arithmetic properties of partitions with designated summands*,
  J. Number Theory 159 (2016), 160–175 (online 2015), `doi:10.1016/j.jnt.2015.06.016`.
- R. da Silva and J. A. Sellers, *Infinitely many congruences for `k`-regular partitions with
  designated summands*, Bull. Braz. Math. Soc. (N.S.) 51 (2020), 357–372 (online 2019),
  `doi:10.1007/s00574-019-00156-x`.

## Tags

partitions, designated summands, generating series, Euler product, pentagonal numbers,
regular partitions
-/

public section

open PowerSeries (X expand pentagonalSeries)
open Nat (Partition)
open Nat.Partition
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace PaperLib.Nat.Partition

/-! ### Private Helpers -/

private theorem hasProd_of_eventually_coeff_eq {ι R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ι → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ι in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {ι R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ι → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ι in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d
  rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem constantCoeff_pentagonalSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (pentagonalSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal R 0

private theorem isUnit_expand_pentagonalSeries (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    IsUnit (expand m hm (pentagonalSeries R)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_expand,
    constantCoeff_pentagonalSeries]
  exact isUnit_one

private theorem continuous_expand {R : Type*} [CommRing R] [TopologicalSpace R]
    (p : ℕ) (hp : p ≠ 0) : Continuous (expand p hp : R⟦X⟧ → R⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  by_cases hd : p ∣ d
  · obtain ⟨k, rfl⟩ := hd
    have hcont := (PowerSeries.WithPiTopology.continuous_coeff R k).continuousAt (x := f).tendsto
    simpa only [PowerSeries.coeff_expand_mul] using hcont
  · have hconst : (fun g : R⟦X⟧ ↦ PowerSeries.coeff d (expand p hp g)) = fun _ ↦ (0 : R) := by
      funext g
      exact PowerSeries.coeff_expand_of_not_dvd p hp g hd
    rw [hconst, PowerSeries.coeff_expand_of_not_dvd p hp f hd]
    exact tendsto_const_nhds

private theorem hasProd_expand_comp {ι R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ι → R⟦X⟧} {g : R⟦X⟧} (hf : HasProd f g) (p : ℕ) (hp : p ≠ 0) :
    HasProd (fun i ↦ expand p hp (f i)) (expand p hp g) :=
  hf.map (expand p hp).toRingHom.toMonoidHom (continuous_expand p hp)

private theorem expand_tsum {ι R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f : ι → R⟦X⟧} (hf : Summable f) (p : ℕ) (hp : p ≠ 0) :
    expand p hp (∑' i, f i) = ∑' i, expand p hp (f i) :=
  (hf.hasSum.map (expand p hp).toRingHom.toAddMonoidHom (continuous_expand p hp)).tsum_eq.symm

private theorem hasProd_one_sub_X_pow_mul_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    (m : ℕ) (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 - X ^ (m * (n + 1)) : R⟦X⟧)) (expand m hm (pentagonalSeries R)) :=
  (hasProd_expand_comp
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) m hm).congr_fun fun _ ↦ by
      simp [← pow_mul]

private theorem expand_congr {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p = q) (f : R⟦X⟧) : expand p hp f = expand q hq f := by
  subst h; rfl

private theorem eq_mul_ringInverse_of_mul_eq {R : Type*} [CommRing R] {d b e : R⟦X⟧}
    (hb : IsUnit b) (h : d * b = e) : d = e * Ring.inverse b := by
  calc d = d * (b * Ring.inverse b) := by rw [Ring.mul_inverse_cancel b hb, mul_one]
    _ = (d * b) * Ring.inverse b := (mul_assoc d b _).symm
    _ = e * Ring.inverse b := by rw [h]

private theorem eq_mul_inv_of_mul_eq {K : Type*} [Field K] {d b e : K⟦X⟧}
    (hb : b.constantCoeff ≠ 0) (h : d * b = e) : d = e * b⁻¹ := by
  calc d = d * (b * b⁻¹) := by rw [PowerSeries.mul_inv_cancel b hb, mul_one]
    _ = (d * b) * b⁻¹ := (mul_assoc d b _).symm
    _ = e * b⁻¹ := by rw [h]

private theorem series_eq_genFun_of_count_eq {R : Type*} [CommSemiring R]
    (s : R⟦X⟧) (c : ℕ → ℕ) (w : ℕ → ℕ → R)
    (hs : ∀ n : ℕ, s.coeff n = (c n : R))
    (hc : ∀ n : ℕ, (c n : R) = ∑ p : Partition n, p.parts.toFinsupp.prod w) :
    s = genFun w := by
  ext n; rw [hs n, hc n, coeff_genFun]

private theorem card_filter_designatedPartitions_fst_mem {n : ℕ} (s : Finset (Partition n)) :
    ((designatedPartitions n).filter (fun x ↦ x.1 ∈ s)).card =
      ∑ p ∈ s, ∏ a ∈ p.parts.toFinset, p.parts.count a := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (designatedPartitions n).filter (fun x ↦ x.1 ∈ s))
    (t := s) (f := Prod.fst) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
  rw [hfib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.filter_filter]
  have heq :
      (designatedPartitions n).filter (fun x ↦ x.1 ∈ s ∧ x.1 = p) =
        (designatedPartitions n).filter (fun x ↦ x.1 = p) := by
    refine Finset.filter_congr fun x _ ↦ ?_
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hp, h⟩⟩
  rw [heq, card_filter_designatedPartitions_fst]

/-! ### `A`-Restricted Designated Partitions -/

section RestrictedDesignated

/-- The finite set of `A`-restricted partitions of `n` with designated summands, consisting of
pairs `(p, d)` with `IsDesignatedPartition p d` whose parts all lie in `A`. -/
noncomputable def restrictedDesignatedPartitions (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    Finset (Partition n × (ℕ →₀ ℕ)) :=
  (designatedPartitions n).filter fun x ↦ ∀ a ∈ x.1.parts, a ∈ A

@[simp, grind =]
theorem mem_restrictedDesignatedPartitions {A : Set ℕ} [DecidablePred (· ∈ A)] {n : ℕ}
    {x : Partition n × (ℕ →₀ ℕ)} :
    x ∈ restrictedDesignatedPartitions A n ↔
      (∀ a ∈ x.1.parts, a ∈ A) ∧ IsDesignatedPartition x.1 x.2 := by
  rw [restrictedDesignatedPartitions, Finset.mem_filter, mem_designatedPartitions, and_comm]

/-- The counting function `PD_A(n)` of `A`-restricted partitions of `n` with designated
summands. -/
noncomputable def restrictedDesignatedPartitionCount (A : Set ℕ) (n : ℕ) : ℕ :=
  {x : Partition n × (ℕ →₀ ℕ) | (∀ a ∈ x.1.parts, a ∈ A) ∧ IsDesignatedPartition x.1 x.2}.ncard

/-- For a decidable membership predicate `(· ∈ A)`, `restrictedDesignatedPartitionCount A n` equals
the cardinality of `restrictedDesignatedPartitions A n`. -/
theorem restrictedDesignatedPartitionCount_eq_card (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    restrictedDesignatedPartitionCount A n = (restrictedDesignatedPartitions A n).card := by
  have hEq :
      {x : Partition n × (ℕ →₀ ℕ) | (∀ a ∈ x.1.parts, a ∈ A) ∧ IsDesignatedPartition x.1 x.2} =
        (restrictedDesignatedPartitions A n : Set (Partition n × (ℕ →₀ ℕ))) := by
    ext x; simp
  rw [restrictedDesignatedPartitionCount, hEq, Set.ncard_coe_finset]

/-- Allowing all natural numbers recovers `designatedPartitionCount n`. -/
@[simp, grind =]
theorem restrictedDesignatedPartitionCount_univ (n : ℕ) :
    restrictedDesignatedPartitionCount Set.univ n = designatedPartitionCount n := by
  rw [restrictedDesignatedPartitionCount_eq_card, designatedPartitionCount_def]
  congr 1
  ext x
  simp

/-- Removing `0` from `A` does not change `restrictedDesignatedPartitionCount`, since partition
parts are strictly positive. -/
@[simp, grind =]
theorem restrictedDesignatedPartitionCount_diff_zero (A : Set ℕ) (n : ℕ) :
    restrictedDesignatedPartitionCount (A \ {0}) n = restrictedDesignatedPartitionCount A n := by
  simp only [restrictedDesignatedPartitionCount]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hA, hd⟩ ↦ ⟨fun a ha ↦ (hA a ha).1, hd⟩,
    fun ⟨hA, hd⟩ ↦ ⟨fun a ha ↦ ⟨hA a ha, (x.1.parts_pos ha).ne'⟩, hd⟩⟩

/-- Expressing `regularDesignatedPartitionCount ℓ n` as the `A`-restricted count on
`{a | ¬ ℓ ∣ a}`. -/
theorem regularDesignatedPartitionCount_eq_restrictedDesignatedPartitionCount (ℓ n : ℕ) :
    regularDesignatedPartitionCount ℓ n = restrictedDesignatedPartitionCount {a | ¬ ℓ ∣ a} n := by
  classical
  rw [restrictedDesignatedPartitionCount_eq_card, regularDesignatedPartitionCount_def]
  congr 1
  ext x
  simp [isRegularDesignatedPartition_iff]

/-- With no allowed parts, `PD_∅(n)` equals `1` if `n = 0` and `0` otherwise. -/
@[simp, grind =]
theorem restrictedDesignatedPartitionCount_empty (n : ℕ) :
    restrictedDesignatedPartitionCount ∅ n = if n = 0 then 1 else 0 := by
  rw [← regularDesignatedPartitionCount_one_left,
    regularDesignatedPartitionCount_eq_restrictedDesignatedPartitionCount]
  have hset : ({a : ℕ | ¬ 1 ∣ a} : Set ℕ) = ∅ := by ext a; simp
  rw [hset]

/-- For every set `A ⊆ ℕ`, `PD_A(0) = 1`. -/
@[simp, grind =]
theorem restrictedDesignatedPartitionCount_zero (A : Set ℕ) :
    restrictedDesignatedPartitionCount A 0 = 1 := by
  classical
  rw [restrictedDesignatedPartitionCount_eq_card, ← designatedPartitionCount_zero,
    designatedPartitionCount_def]
  refine congrArg Finset.card ?_
  ext x
  simp [Subsingleton.elim x.1 default]

/-- Multiplicity-product formula expressing `PD_A(n)` as the sum over `p ∈ restricted n (· ∈ A)`
of `∏ a ∈ p.parts.toFinset, p.parts.count a`. -/
theorem restrictedDesignatedPartitionCount_eq_sum_prod_count (A : Set ℕ)
    [DecidablePred (· ∈ A)] (n : ℕ) :
    restrictedDesignatedPartitionCount A n =
      ∑ p ∈ restricted n (· ∈ A), ∏ a ∈ p.parts.toFinset, p.parts.count a := by
  rw [restrictedDesignatedPartitionCount_eq_card, ← card_filter_designatedPartitions_fst_mem]
  refine congrArg Finset.card ?_
  ext x
  simp [restricted, and_comm]

/-- Finsupp-product formula expressing `PD_A(n)` as
`∑ p : Partition n, p.parts.toFinsupp.prod (fun i c ↦ if i ∈ A then c else 0)`. -/
theorem restrictedDesignatedPartitionCount_eq_sum_toFinsupp_prod (A : Set ℕ)
    [DecidablePred (· ∈ A)] (n : ℕ) :
    restrictedDesignatedPartitionCount A n =
      ∑ p : Partition n, p.parts.toFinsupp.prod (fun i c ↦ if i ∈ A then c else 0) := by
  rw [restrictedDesignatedPartitionCount_eq_sum_prod_count, restricted, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp_rw [Multiset.toFinsupp_apply]
  split_ifs with hp
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    simp [hp a (Multiset.mem_toFinset.mp ha)]
  · push Not at hp
    obtain ⟨a, ha, hna⟩ := hp
    symm
    refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr ha) ?_
    simp [hna]

end RestrictedDesignated

/-! ### Ordinary Generating Series -/

section GeneratingSeries

/-- Ordinary generating series `∑_{n ≥ 0} PD(n) X^n ∈ R⟦X⟧` of partitions with designated
summands. -/
@[expose] noncomputable def designatedPartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (designatedPartitionCount n : R)

/-- Definitional unfolding of `designatedPartitionSeries`. -/
theorem designatedPartitionSeries_def (R : Type*) [Semiring R] :
    designatedPartitionSeries R = PowerSeries.mk fun n ↦ (designatedPartitionCount n : R) := rfl

@[simp, grind =]
theorem coeff_designatedPartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (designatedPartitionSeries R).coeff n = (designatedPartitionCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_designatedPartitionSeries (R : Type*) [Semiring R] :
    (designatedPartitionSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_designatedPartitionSeries,
    designatedPartitionCount_zero, Nat.cast_one]

@[simp]
theorem map_designatedPartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (designatedPartitionSeries R) = designatedPartitionSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} PD_A(n) X^n ∈ R⟦X⟧` of `A`-restricted partitions with
designated summands. -/
noncomputable def restrictedDesignatedPartitionSeries (A : Set ℕ) (R : Type*) [Semiring R] :
    R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (restrictedDesignatedPartitionCount A n : R)

@[simp, grind =]
theorem coeff_restrictedDesignatedPartitionSeries (A : Set ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (restrictedDesignatedPartitionSeries A R).coeff n =
      (restrictedDesignatedPartitionCount A n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_restrictedDesignatedPartitionSeries (A : Set ℕ) (R : Type*) [Semiring R] :
    (restrictedDesignatedPartitionSeries A R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_restrictedDesignatedPartitionSeries,
    restrictedDesignatedPartitionCount_zero, Nat.cast_one]

@[simp]
theorem map_restrictedDesignatedPartitionSeries (A : Set ℕ) {R S : Type*} [Semiring R]
    [Semiring S] (f : R →+* S) :
    PowerSeries.map f (restrictedDesignatedPartitionSeries A R) =
      restrictedDesignatedPartitionSeries A S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Restricting to `Set.univ` recovers `designatedPartitionSeries R`. -/
@[simp]
theorem restrictedDesignatedPartitionSeries_univ (R : Type*) [Semiring R] :
    restrictedDesignatedPartitionSeries Set.univ R = designatedPartitionSeries R := by
  ext n; simp

/-- Removing `0` from `A` leaves `restrictedDesignatedPartitionSeries A R` unchanged. -/
@[simp]
theorem restrictedDesignatedPartitionSeries_diff_zero (A : Set ℕ) (R : Type*) [Semiring R] :
    restrictedDesignatedPartitionSeries (A \ {0}) R = restrictedDesignatedPartitionSeries A R := by
  ext n; simp

/-- With no allowed parts, `restrictedDesignatedPartitionSeries ∅ R = 1`. -/
@[simp]
theorem restrictedDesignatedPartitionSeries_empty (R : Type*) [Semiring R] :
    restrictedDesignatedPartitionSeries ∅ R = 1 := by
  ext n
  rw [coeff_restrictedDesignatedPartitionSeries, restrictedDesignatedPartitionCount_empty,
    PowerSeries.coeff_one]
  split_ifs <;> simp

/-- Ordinary generating series `∑_{n ≥ 0} PDO(n) X^n ∈ R⟦X⟧` of partitions with designated
summands into odd parts. -/
@[expose] noncomputable def oddDesignatedPartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddDesignatedPartitionCount n : R)

/-- Definitional unfolding of `oddDesignatedPartitionSeries`. -/
theorem oddDesignatedPartitionSeries_def (R : Type*) [Semiring R] :
    oddDesignatedPartitionSeries R =
      PowerSeries.mk fun n ↦ (oddDesignatedPartitionCount n : R) := rfl

@[simp, grind =]
theorem coeff_oddDesignatedPartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (oddDesignatedPartitionSeries R).coeff n = (oddDesignatedPartitionCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_oddDesignatedPartitionSeries (R : Type*) [Semiring R] :
    (oddDesignatedPartitionSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oddDesignatedPartitionSeries,
    oddDesignatedPartitionCount_zero, Nat.cast_one]

@[simp]
theorem map_oddDesignatedPartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (oddDesignatedPartitionSeries R) = oddDesignatedPartitionSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} PD_ℓ(n) X^n ∈ R⟦X⟧` of `ℓ`-regular partitions with
designated summands. -/
@[expose] noncomputable def regularDesignatedPartitionSeries (ℓ : ℕ) (R : Type*)
    [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (regularDesignatedPartitionCount ℓ n : R)

/-- Definitional unfolding of `regularDesignatedPartitionSeries`. -/
theorem regularDesignatedPartitionSeries_def (ℓ : ℕ) (R : Type*) [Semiring R] :
    regularDesignatedPartitionSeries ℓ R =
      PowerSeries.mk fun n ↦ (regularDesignatedPartitionCount ℓ n : R) := rfl

@[simp, grind =]
theorem coeff_regularDesignatedPartitionSeries (ℓ : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (regularDesignatedPartitionSeries ℓ R).coeff n = (regularDesignatedPartitionCount ℓ n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_regularDesignatedPartitionSeries (ℓ : ℕ) (R : Type*) [Semiring R] :
    (regularDesignatedPartitionSeries ℓ R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_regularDesignatedPartitionSeries,
    regularDesignatedPartitionCount_zero_right, Nat.cast_one]

@[simp]
theorem map_regularDesignatedPartitionSeries (ℓ : ℕ) {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) :
    PowerSeries.map f (regularDesignatedPartitionSeries ℓ R) =
      regularDesignatedPartitionSeries ℓ S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Expressing `regularDesignatedPartitionSeries ℓ R` as the restricted generating series on
`{a | ¬ ℓ ∣ a}`. -/
theorem regularDesignatedPartitionSeries_eq_restrictedDesignatedPartitionSeries (ℓ : ℕ)
    (R : Type*) [Semiring R] :
    regularDesignatedPartitionSeries ℓ R =
      restrictedDesignatedPartitionSeries {a | ¬ ℓ ∣ a} R := by
  ext n
  simp [regularDesignatedPartitionCount_eq_restrictedDesignatedPartitionCount]

/-- At modulus `ℓ = 0`, `regularDesignatedPartitionSeries 0 R = designatedPartitionSeries R`. -/
@[simp]
theorem regularDesignatedPartitionSeries_zero (R : Type*) [Semiring R] :
    regularDesignatedPartitionSeries 0 R = designatedPartitionSeries R := by
  ext n; simp

/-- At modulus `ℓ = 1`, `regularDesignatedPartitionSeries 1 R = 1`. -/
@[simp]
theorem regularDesignatedPartitionSeries_one (R : Type*) [Semiring R] :
    regularDesignatedPartitionSeries 1 R = 1 := by
  ext n
  rw [coeff_regularDesignatedPartitionSeries, regularDesignatedPartitionCount_one_left,
    PowerSeries.coeff_one]
  split_ifs <;> simp

/-- At modulus `ℓ = 2`, `regularDesignatedPartitionSeries 2 R = oddDesignatedPartitionSeries R`. -/
@[simp, grind =]
theorem regularDesignatedPartitionSeries_two (R : Type*) [Semiring R] :
    regularDesignatedPartitionSeries 2 R = oddDesignatedPartitionSeries R := by
  ext n; simp

end GeneratingSeries

section GeneratingSeriesUnits

variable (R : Type*) [Ring R]

/-- Over any ring `R`, `designatedPartitionSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_designatedPartitionSeries : IsUnit (designatedPartitionSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Over any ring `R`, `restrictedDesignatedPartitionSeries A R` is a unit in `R⟦X⟧`. -/
theorem isUnit_restrictedDesignatedPartitionSeries (A : Set ℕ) :
    IsUnit (restrictedDesignatedPartitionSeries A R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Over any ring `R`, `oddDesignatedPartitionSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_oddDesignatedPartitionSeries : IsUnit (oddDesignatedPartitionSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Over any ring `R`, `regularDesignatedPartitionSeries ℓ R` is a unit in `R⟦X⟧`. -/
theorem isUnit_regularDesignatedPartitionSeries (ℓ : ℕ) :
    IsUnit (regularDesignatedPartitionSeries ℓ R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

end GeneratingSeriesUnits

/-! ### Local Cyclotomic Factor Identity -/

section LocalCyclotomicFactor

private theorem le_order_succ_smul_pow {R : Type*} [CommSemiring R] {q : R⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 0) (j : ℕ) :
    ((j + 1 : ℕ) : ℕ∞) ≤ (((j + 1 : ℕ) : R) • q ^ (j + 1)).order :=
  (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (j + 1) hq).trans PowerSeries.le_order_smul

private theorem coeff_succ_smul_pow_eq_zero {R : Type*} [CommSemiring R] {q : R⟦X⟧}
    (hq : PowerSeries.constantCoeff q = 0) {d j : ℕ} (hdj : d ≤ j) :
    PowerSeries.coeff d (((j + 1 : ℕ) : R) • q ^ (j + 1)) = 0 :=
  PowerSeries.coeff_of_lt_order d <|
    lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_of_le hdj)) (le_order_succ_smul_pow hq j)

/-- Exact finite partial-sum telescoping identity for
`(1 - q) ^ 2 * (1 + ∑_{j < N} (j + 1) q^{j+1})` in `R⟦X⟧` over any commutative ring `R`. -/
theorem one_sub_sq_mul_one_add_sum_range_succ_smul_pow {R : Type*} [CommRing R]
    (q : R⟦X⟧) (N : ℕ) :
    (1 - q) ^ 2 * (1 + ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : R) • q ^ (j + 1)) =
      1 - q + q ^ 2 - ((N + 1 : ℕ) : R) • q ^ (N + 1) + ((N : ℕ) : R) • q ^ (N + 2) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_one, zero_add, Nat.cast_one,
      one_smul, pow_one, Nat.cast_zero, zero_smul]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
    simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    push_cast
    ring

/-- Topology-free stabilization of the `d`-th coefficient of the partial local cyclotomic product
for all `N ≥ d` whenever `constantCoeff q = 0`. -/
theorem coeff_one_add_sum_range_succ_smul_pow_mul_cyclotomic {R : Type*} [CommRing R]
    {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) {d N : ℕ} (hN : d ≤ N) :
    PowerSeries.coeff d
        ((1 + ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : R) • q ^ (j + 1)) *
          (1 - q) * (1 - q ^ 2) * (1 - q ^ 3)) =
      PowerSeries.coeff d (1 - q ^ 6) := by
  set S : R⟦X⟧ := 1 + ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : R) • q ^ (j + 1)
  have hprod : S * (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) =
      ((1 - q) ^ 2 * S) * (1 + q) * (1 - q ^ 3) := by ring
  have h1 : (1 - q) ^ 2 * S =
      (1 - q + q ^ 2) + (-(((N + 1 : ℕ) : R) • q ^ (N + 1)) + ((N : ℕ) : R) • q ^ (N + 2)) := by
    rw [one_sub_sq_mul_one_add_sum_range_succ_smul_pow q N]; ring
  have htail :
      PowerSeries.coeff d
          ((-(((N + 1 : ℕ) : R) • q ^ (N + 1)) + ((N : ℕ) : R) • q ^ (N + 2)) *
            ((1 + q) * (1 - q ^ 3))) = 0 := by
    rw [mul_comm]
    refine PowerSeries.coeff_mul_of_lt_order <|
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_of_le hN))
        (le_trans (le_min ?_ ?_) (PowerSeries.min_order_le_order_add _ _))
    · rw [PowerSeries.order_neg]; exact le_order_succ_smul_pow hq N
    · exact le_trans (by norm_cast; omega)
        ((PowerSeries.le_order_pow_of_constantCoeff_eq_zero (N + 2) hq).trans
          PowerSeries.le_order_smul)
  rw [hprod, h1, mul_assoc _ (1 + q) (1 - q ^ 3), add_mul, map_add, htail, add_zero]
  congr 1; ring

/-- Coefficientwise unconditional convergence of `∑_{j ≥ 0} (j + 1) • q^{j + 1}` in
`PowerSeries.WithPiTopology` when `constantCoeff q = 0`. -/
theorem hasSum_succ_smul_pow {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : R) • q ^ (j + 1))
      (PowerSeries.mk fun d ↦
        PowerSeries.coeff d (∑ j ∈ Finset.range d, ((j + 1 : ℕ) : R) • q ^ (j + 1))) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d; rw [PowerSeries.coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦
    coeff_succ_smul_pow_eq_zero hq (Nat.le_of_not_lt (Finset.mem_range.not.mp hj))

/-- Summability of `j ↦ (j + 1) • q^{j + 1}` in `PowerSeries.WithPiTopology` whenever
`constantCoeff q = 0`. -/
theorem summable_succ_smul_pow {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : R) • q ^ (j + 1)) :=
  (hasSum_succ_smul_pow hq).summable

/-- Local quadratic cancellation identity
`(1 - q) ^ 2 * (1 + ∑' j, (j + 1) • q ^ (j + 1)) = 1 - q + q ^ 2` when `constantCoeff q = 0`. -/
theorem one_sub_sq_mul_one_add_tsum_succ_smul_pow {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    (1 - q) ^ 2 * (1 + ∑' j : ℕ, ((j + 1 : ℕ) : R) • q ^ (j + 1)) = 1 - q + q ^ 2 := by
  set A : R⟦X⟧ := PowerSeries.mk fun d ↦
    PowerSeries.coeff d (∑ j ∈ Finset.range d, ((j + 1 : ℕ) : R) • q ^ (j + 1))
  rw [(hasSum_succ_smul_pow hq).tsum_eq]
  ext d
  set T : R⟦X⟧ := ∑ j ∈ Finset.range d, ((j + 1 : ℕ) : R) • q ^ (j + 1)
  have hdvd : X ^ (d + 1) ∣ (1 + A) - (1 + T) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, map_add, map_add, PowerSeries.coeff_mk, sub_eq_zero]
    congr 1; rw [map_sum, map_sum]
    exact Finset.sum_subset (Finset.range_mono (Nat.lt_succ_iff.mp hk)) fun j _ hj ↦
      coeff_succ_smul_pow_eq_zero hq (Nat.le_of_not_lt (Finset.mem_range.not.mp hj))
  have hdvd_mul : X ^ (d + 1) ∣ (1 - q) ^ 2 * (1 + A) - (1 - q) ^ 2 * (1 + T) := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right hdvd _
  have hcoeff_eq : PowerSeries.coeff d ((1 - q) ^ 2 * (1 + A)) =
      PowerSeries.coeff d ((1 - q) ^ 2 * (1 + T)) := by
    have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd_mul d (Nat.lt_succ_self d)
    rwa [map_sub, sub_eq_zero] at h0
  rw [hcoeff_eq, one_sub_sq_mul_one_add_sum_range_succ_smul_pow q d]
  have h1 : PowerSeries.coeff d (q ^ (d + 1)) = 0 := PowerSeries.coeff_of_lt_order d <|
    lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self d))
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (d + 1) hq)
  have h2 : PowerSeries.coeff d (q ^ (d + 2)) = 0 := PowerSeries.coeff_of_lt_order d <|
    lt_of_lt_of_le (Nat.cast_lt.mpr (by omega))
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (d + 2) hq)
  simp [h1, h2]

/-- Local cyclotomic factor identity: for any commutative ring `R` with a Hausdorff topology and
any `q ∈ R⟦X⟧` with `constantCoeff q = 0`,
`(1 + ∑' j, (j + 1) • q ^ (j + 1)) * (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) = 1 - q ^ 6`. -/
theorem one_add_tsum_succ_smul_pow_mul_cyclotomic {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    (1 + ∑' j : ℕ, ((j + 1 : ℕ) : R) • q ^ (j + 1)) *
        (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) = 1 - q ^ 6 := by
  calc
    (1 + ∑' j : ℕ, ((j + 1 : ℕ) : R) • q ^ (j + 1)) * (1 - q) * (1 - q ^ 2) * (1 - q ^ 3)
      = ((1 - q) ^ 2 * (1 + ∑' j : ℕ, ((j + 1 : ℕ) : R) • q ^ (j + 1))) *
          (1 + q) * (1 - q ^ 3) := by ring
    _ = (1 - q + q ^ 2) * (1 + q) * (1 - q ^ 3) := by
      rw [one_sub_sq_mul_one_add_tsum_succ_smul_pow hq]
    _ = 1 - q ^ 6 := by ring

end LocalCyclotomicFactor

/-! ### Bridges to `Nat.Partition.genFun` and Infinite Products -/

section GenFunAndInfiniteProducts

/-- Bridge expressing `designatedPartitionSeries R` as `Nat.Partition.genFun`. -/
theorem designatedPartitionSeries_eq_genFun (R : Type*) [CommSemiring R] :
    designatedPartitionSeries R = genFun (fun _ c ↦ (c : R)) := by
  refine series_eq_genFun_of_count_eq _ designatedPartitionCount _
    (coeff_designatedPartitionSeries R) fun n ↦ ?_
  rw [designatedPartitionCount_eq_sum_toFinsupp_prod, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finsupp.prod, Finsupp.prod, Nat.cast_prod]

/-- Bridge expressing `restrictedDesignatedPartitionSeries A R` as
`Nat.Partition.genFun (fun i c ↦ if i ∈ A then (c : R) else 0)`. -/
theorem restrictedDesignatedPartitionSeries_eq_genFun (A : Set ℕ) [DecidablePred (· ∈ A)]
    (R : Type*) [CommSemiring R] :
    restrictedDesignatedPartitionSeries A R = genFun (fun i c ↦ if i ∈ A then (c : R) else 0) := by
  refine series_eq_genFun_of_count_eq _ (restrictedDesignatedPartitionCount A) _
    (coeff_restrictedDesignatedPartitionSeries A R) fun n ↦ ?_
  rw [restrictedDesignatedPartitionCount_eq_sum_toFinsupp_prod, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Finsupp.prod, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Bridge expressing `oddDesignatedPartitionSeries R` as
`Nat.Partition.genFun (fun i c ↦ if ¬ Even i then (c : R) else 0)`. -/
theorem oddDesignatedPartitionSeries_eq_genFun (R : Type*) [CommSemiring R] :
    oddDesignatedPartitionSeries R = genFun (fun i c ↦ if ¬ Even i then (c : R) else 0) := by
  refine series_eq_genFun_of_count_eq _ oddDesignatedPartitionCount _
    (coeff_oddDesignatedPartitionSeries R) fun n ↦ ?_
  rw [oddDesignatedPartitionCount_eq_sum_toFinsupp_prod, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Finsupp.prod, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Bridge expressing `regularDesignatedPartitionSeries ℓ R` as
`Nat.Partition.genFun (fun i c ↦ if ¬ ℓ ∣ i then (c : R) else 0)`. -/
theorem regularDesignatedPartitionSeries_eq_genFun (ℓ : ℕ) (R : Type*) [CommSemiring R] :
    regularDesignatedPartitionSeries ℓ R = genFun (fun i c ↦ if ¬ ℓ ∣ i then (c : R) else 0) := by
  refine series_eq_genFun_of_count_eq _ (regularDesignatedPartitionCount ℓ) _
    (coeff_regularDesignatedPartitionSeries ℓ R) fun n ↦ ?_
  rw [regularDesignatedPartitionCount_eq_sum_toFinsupp_prod, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Finsupp.prod, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Explicit canonical local factor `g_i(X) = 1 + ∑_{j ≥ 1} j X^{i j} ∈ R⟦X⟧` (equal to `1` at
`i = 0`), defined coefficientwise without requiring a topology on `R`. -/
@[expose] noncomputable def designatedLocalFactor (i : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ if k = 0 then 1 else if i ≠ 0 ∧ i ∣ k then ((k / i : ℕ) : R) else 0

/-- Definitional unfolding of `designatedLocalFactor`. -/
theorem designatedLocalFactor_def (i : ℕ) (R : Type*) [Semiring R] :
    designatedLocalFactor i R = PowerSeries.mk fun k ↦
      if k = 0 then 1 else if i ≠ 0 ∧ i ∣ k then ((k / i : ℕ) : R) else 0 := rfl

@[simp, grind =]
theorem coeff_designatedLocalFactor (i : ℕ) (R : Type*) [Semiring R] (k : ℕ) :
    (designatedLocalFactor i R).coeff k =
      if k = 0 then 1 else if i ≠ 0 ∧ i ∣ k then ((k / i : ℕ) : R) else 0 :=
  PowerSeries.coeff_mk k _

@[simp, grind =]
theorem constantCoeff_designatedLocalFactor (i : ℕ) (R : Type*) [Semiring R] :
    (designatedLocalFactor i R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_designatedLocalFactor]; simp

@[simp]
theorem map_designatedLocalFactor (i : ℕ) {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (designatedLocalFactor i R) = designatedLocalFactor i S := by
  ext k; rw [PowerSeries.coeff_map, coeff_designatedLocalFactor, coeff_designatedLocalFactor]
  split_ifs <;> simp

/-- Expanding `designatedLocalFactor m R` by `k ≠ 0` (for `m ≠ 0`) yields
`designatedLocalFactor (k * m) R`. -/
theorem expand_designatedLocalFactor {R : Type*} [CommRing R] {k m : ℕ} (hk : k ≠ 0)
    (hm : m ≠ 0) :
    expand k hk (designatedLocalFactor m R) = designatedLocalFactor (k * m) R := by
  ext n
  rw [PowerSeries.coeff_expand, coeff_designatedLocalFactor]
  by_cases hkn : k ∣ n
  · obtain ⟨q, rfl⟩ := hkn
    have hdiv : (k * q) / k = q := Nat.mul_div_right q (Nat.pos_of_ne_zero hk)
    simp only [dvd_mul_right, ↓reduceIte, hdiv, coeff_designatedLocalFactor]
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hkq : k * q ≠ 0 := mul_ne_zero hk hq
      simp only [hq, hkq, ↓reduceIte]
      by_cases hmq : m ∣ q
      · obtain ⟨c, rfl⟩ := hmq
        have hkm : k * m ∣ k * (m * c) := ⟨c, by ring⟩
        have hdivkm : (k * (m * c)) / (k * m) = c := by
          rw [← mul_assoc]
          exact Nat.mul_div_right c (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hm))
        have hdivm : (m * c) / m = c := Nat.mul_div_right c (Nat.pos_of_ne_zero hm)
        simp [hk, hm, hkm, hdivkm, hdivm]
      · have hkm : ¬ k * m ∣ k * q := fun ⟨r, hr⟩ ↦ hmq ⟨r, by
          rw [mul_assoc] at hr
          exact mul_left_cancel₀ hk hr⟩
        simp [hmq, hkm]
  · have hkm : ¬ k * m ∣ n := fun ⟨r, hr⟩ ↦ hkn ⟨m * r, by rw [hr, mul_assoc]⟩
    have hn0 : n ≠ 0 := fun h0 ↦ hkn (h0 ▸ dvd_zero k)
    simp [hkn, hn0, hkm]

/-- Coefficientwise unconditional convergence of `∑_{j ≥ 0} (j + 1) X^{i (j + 1)}` to the
positive-degree tail series of `designatedLocalFactor i R` for every `i ≠ 0` and every
topological commutative semiring `R`. -/
theorem hasSum_designatedLocalFactor {i : ℕ} (hi : i ≠ 0) (R : Type*) [CommSemiring R]
    [TopologicalSpace R] :
    HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : R) • (X : R⟦X⟧) ^ (i * (j + 1)))
      (PowerSeries.mk fun k ↦ if k = 0 then 0 else if i ∣ k then ((k / i : ℕ) : R) else 0) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro k; rw [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [↓reduceIte]
    refine hasSum_zero.congr_fun fun j ↦ ?_
    rw [map_smul, PowerSeries.coeff_X_pow]
    have hne : 0 ≠ i * (j + 1) := fun h ↦ by
      rcases mul_eq_zero.mp h.symm with rfl | h0
      · exact hi rfl
      · omega
    simp [hne]
  · simp only [hk.ne', ↓reduceIte]
    by_cases hdvd : i ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      have hq : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
      simp only [dvd_mul_right, ↓reduceIte]; rw [Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hi)]
      have hsing :
          (fun j : ℕ ↦ PowerSeries.coeff (i * q)
            (((j + 1 : ℕ) : R) • (X : R⟦X⟧) ^ (i * (j + 1)))) = Pi.single (q - 1) (q : R) := by
        ext j; rw [map_smul, PowerSeries.coeff_X_pow, Pi.single_apply]
        by_cases hj : j = q - 1
        · subst hj; have hqq : i * q = i * (q - 1 + 1) := by rw [Nat.sub_add_cancel hq]
          simp [hqq, Nat.sub_add_cancel hq]
        · have hne : i * q ≠ i * (j + 1) := fun heq ↦
            hj (by have := Nat.mul_left_cancel (Nat.pos_of_ne_zero hi) heq; omega)
          simp [hj, hne]
      rw [hsing]
      simpa using hasSum_single (q - 1) (f := Pi.single (q - 1) (q : R)) fun j hj ↦
        Pi.single_eq_of_ne hj _
    · simp only [hdvd, ↓reduceIte]
      refine hasSum_zero.congr_fun fun j ↦ ?_
      rw [map_smul, PowerSeries.coeff_X_pow]
      have hne : k ≠ i * (j + 1) := fun h ↦ hdvd ⟨j + 1, h⟩
      simp [hne]

/-- Over a Hausdorff topological commutative semiring `R`, for `i ≠ 0`,
`designatedLocalFactor i R = 1 + ∑' j, (j + 1) • X ^ (i * (j + 1))`. -/
theorem designatedLocalFactor_eq_one_add_tsum {i : ℕ} (hi : i ≠ 0) (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    designatedLocalFactor i R =
      1 + ∑' j : ℕ, ((j + 1 : ℕ) : R) • (X : R⟦X⟧) ^ (i * (j + 1)) := by
  rw [(hasSum_designatedLocalFactor hi R).tsum_eq]
  ext k; rw [coeff_designatedLocalFactor, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [hk.ne', hi]

/-- Topology-free quadratic cancellation identity for the base local factor
`designatedLocalFactor 1`: `designatedLocalFactor 1 R * (1 - X) ^ 2 = 1 - X + X ^ 2` over any
commutative ring `R`. -/
theorem designatedLocalFactor_one_mul_one_sub_X_sq (R : Type*) [CommRing R] :
    designatedLocalFactor 1 R * (1 - X) ^ 2 = 1 - X + X ^ 2 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [mul_comm, designatedLocalFactor_eq_one_add_tsum one_ne_zero R]
  simpa using one_sub_sq_mul_one_add_tsum_succ_smul_pow (R := R) (q := X) (by simp)

/-- Topology-free local cyclotomic factorization over any commutative ring `R`:
`designatedLocalFactor m R * (1 - X ^ m) * (1 - X ^ (2 * m)) * (1 - X ^ (3 * m)) = 1 - X ^ (6 * m)`
for every `m ≠ 0`. -/
theorem designatedLocalFactor_mul_cyclotomic (R : Type*) [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    designatedLocalFactor m R * (1 - X ^ m) * (1 - X ^ (2 * m)) * (1 - X ^ (3 * m)) =
      1 - X ^ (6 * m) := by
  have h1 : designatedLocalFactor 1 R * (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) =
      1 - (X : R⟦X⟧) ^ 6 := by
    calc designatedLocalFactor 1 R * (1 - X) * (1 - X ^ 2) * (1 - X ^ 3)
        = (designatedLocalFactor 1 R * (1 - X) ^ 2) * (1 + X) * (1 - X ^ 3) := by ring
      _ = (1 - X + X ^ 2) * (1 + X) * (1 - X ^ 3) := by
            rw [designatedLocalFactor_one_mul_one_sub_X_sq]
      _ = 1 - X ^ 6 := by ring
  have hExp := congrArg (expand m hm) h1
  simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.expand_X,
    expand_designatedLocalFactor hm one_ne_zero, mul_one, ← pow_mul] at hExp
  simpa only [mul_comm _ m] using hExp

/-- Infinite product expansion `HasProd (fun i ↦ 1 + ∑' j, (j + 1) • X ^ ((i + 1) * (j + 1)))
(designatedPartitionSeries R)` in `PowerSeries.WithPiTopology` over a Hausdorff semiring `R`. -/
theorem hasProd_designatedPartitionSeries (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    HasProd
      (fun i : ℕ ↦ (1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ ((i + 1) * (j + 1)))
      (designatedPartitionSeries R) := by
  rw [designatedPartitionSeries_eq_genFun]; exact hasProd_genFun (fun _ c ↦ (c : R))

/-- Infinite product equality
`designatedPartitionSeries R = ∏' i, (1 + ∑' j, (j + 1) • X ^ ((i + 1) * (j + 1)))`. -/
theorem designatedPartitionSeries_eq_tprod (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    designatedPartitionSeries R =
      ∏' i : ℕ, ((1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ ((i + 1) * (j + 1))) :=
  (hasProd_designatedPartitionSeries R).tprod_eq.symm

/-- Infinite product expansion of `restrictedDesignatedPartitionSeries A R` over a Hausdorff
topological commutative semiring `R`. -/
theorem hasProd_restrictedDesignatedPartitionSeries (A : Set ℕ) [DecidablePred (· ∈ A)]
    (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    HasProd
      (fun i : ℕ ↦
        if i + 1 ∈ A then
          (1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ ((i + 1) * (j + 1))
        else 1)
      (restrictedDesignatedPartitionSeries A R) := by
  rw [restrictedDesignatedPartitionSeries_eq_genFun]
  refine (hasProd_genFun (fun i c ↦ if i ∈ A then (c : R) else 0)).congr_fun fun i ↦ ?_
  by_cases hi : i + 1 ∈ A <;> simp [hi]

/-- Infinite product equality for `restrictedDesignatedPartitionSeries A R` over a Hausdorff
topological commutative semiring `R`. -/
theorem restrictedDesignatedPartitionSeries_eq_tprod (A : Set ℕ) [DecidablePred (· ∈ A)]
    (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R] :
    restrictedDesignatedPartitionSeries A R =
      ∏' i : ℕ,
        if i + 1 ∈ A then
          (1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ ((i + 1) * (j + 1))
        else 1 :=
  (hasProd_restrictedDesignatedPartitionSeries A R).tprod_eq.symm

/-- Infinite product expansion of `oddDesignatedPartitionSeries R`, reindexed over odd part sizes
`m ↦ 2 * m + 1`. -/
theorem hasProd_oddDesignatedPartitionSeries (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    HasProd
      (fun m : ℕ ↦ (1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ ((2 * m + 1) * (j + 1)))
      (oddDesignatedPartitionSeries R) := by
  have hgf :
      HasProd
        (fun i : ℕ ↦
          if ¬ Even (i + 1) then
            (1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ ((i + 1) * (j + 1))
          else 1)
        (oddDesignatedPartitionSeries R) := by
    rw [oddDesignatedPartitionSeries_eq_genFun]
    refine (hasProd_genFun (fun i c ↦ if ¬ Even i then (c : R) else 0)).congr_fun fun i ↦ ?_
    by_cases hi : Even (i + 1) <;> simp [hi]
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b hab ↦ by dsimp at hab; omega
  refine ((hinj.hasProd_iff fun i hi ↦ ?_).mpr hgf).congr_fun fun m ↦ ?_
  · have hnot : ¬ Even i := fun ⟨k, hk⟩ ↦ hi ⟨k, by dsimp; omega⟩
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot
    simp [show Even (2 * k + 1 + 1) from ⟨k + 1, by ring⟩]
  · simp

/-- Infinite product equality
`oddDesignatedPartitionSeries R = ∏' m, (1 + ∑' j, (j + 1) • X ^ ((2 * m + 1) * (j + 1)))`. -/
theorem oddDesignatedPartitionSeries_eq_tprod (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    oddDesignatedPartitionSeries R =
      ∏' m : ℕ, ((1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ ((2 * m + 1) * (j + 1))) :=
  (hasProd_oddDesignatedPartitionSeries R).tprod_eq.symm

/-- Indicator form of the infinite product for `regularDesignatedPartitionSeries ℓ R`. -/
theorem hasProd_regularDesignatedPartitionSeries_ite (ℓ : ℕ) (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    HasProd
      (fun i : ℕ ↦
        if ¬ ℓ ∣ (i + 1) then
          (1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ ((i + 1) * (j + 1))
        else 1)
      (regularDesignatedPartitionSeries ℓ R) := by
  rw [regularDesignatedPartitionSeries_eq_genFun]
  refine (hasProd_genFun (fun i c ↦ if ¬ ℓ ∣ i then (c : R) else 0)).congr_fun fun i ↦ ?_
  by_cases hi : ℓ ∣ (i + 1) <;> simp [hi]

/-- Infinite product expansion of `regularDesignatedPartitionSeries ℓ R` over part sizes `i ≥ 1`
not divisible by `ℓ`. -/
theorem hasProd_regularDesignatedPartitionSeries (ℓ : ℕ) (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    HasProd
      (fun i : {i : ℕ // 1 ≤ i ∧ ¬ ℓ ∣ i} ↦
        (1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ (i.1 * (j + 1)))
      (regularDesignatedPartitionSeries ℓ R) := by
  let e : {i : ℕ // 1 ≤ i ∧ ¬ ℓ ∣ i} → ℕ := fun i ↦ i.1 - 1
  have hinj : Function.Injective e := fun a b hab ↦ Subtype.ext <| by
    dsimp [e] at hab
    rw [← Nat.sub_add_cancel a.2.1, ← Nat.sub_add_cancel b.2.1, hab]
  refine ((hinj.hasProd_iff fun j hj ↦ ?_).mpr
    (hasProd_regularDesignatedPartitionSeries_ite ℓ R)).congr_fun fun i ↦ ?_
  · have hdvd : ℓ ∣ (j + 1) := by_contra fun hnd ↦
      hj ⟨⟨j + 1, Nat.succ_le_succ (Nat.zero_le j), hnd⟩, by simp [e]⟩
    simp [hdvd]
  · have hsucc : e i + 1 = i.1 := Nat.sub_add_cancel i.2.1
    simp [hsucc, i.2.2]

/-- Infinite product equality
`regularDesignatedPartitionSeries ℓ R =
∏' i : {i : ℕ // 1 ≤ i ∧ ¬ ℓ ∣ i}, (1 + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ (i.1 * (j + 1)))`. -/
theorem regularDesignatedPartitionSeries_eq_tprod (ℓ : ℕ) (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    regularDesignatedPartitionSeries ℓ R =
      ∏' i : {i : ℕ // 1 ≤ i ∧ ¬ ℓ ∣ i},
        ((1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ (i.1 * (j + 1))) :=
  (hasProd_regularDesignatedPartitionSeries ℓ R).tprod_eq.symm

private theorem eventually_coeff_prod_pd (R : Type*) [CommSemiring R] (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop,
      (∏ i ∈ s, designatedLocalFactor (i + 1) R).coeff d =
        (designatedPartitionSeries R).coeff d := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete ((hasProd_designatedPartitionSeries R).congr_fun
    fun i ↦ designatedLocalFactor_eq_one_add_tsum (Nat.add_one_ne_zero i) R) d

/-- Unconditional infinite product expansion of `designatedPartitionSeries R` in terms of
`designatedLocalFactor`, valid for any topology on `R` without requiring `T2Space R`. -/
theorem hasProd_designatedLocalFactor_designatedPartitionSeries (R : Type*) [CommSemiring R]
    [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ designatedLocalFactor (i + 1) R) (designatedPartitionSeries R) :=
  hasProd_of_eventually_coeff_eq fun d ↦ eventually_coeff_prod_pd R d

private theorem eventually_coeff_prod_restricted (A : Set ℕ) [DecidablePred (· ∈ A)]
    (R : Type*) [CommSemiring R] (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop,
      (∏ i ∈ s, if i + 1 ∈ A then designatedLocalFactor (i + 1) R else 1).coeff d =
        (restrictedDesignatedPartitionSeries A R).coeff d := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  refine eventually_coeff_of_hasProd_discrete
    ((hasProd_restrictedDesignatedPartitionSeries A R).congr_fun fun i ↦ ?_) d
  by_cases hi : i + 1 ∈ A
  · simp [hi, designatedLocalFactor_eq_one_add_tsum (Nat.add_one_ne_zero i) R]
  · simp [hi]

/-- Unconditional infinite product expansion of `restrictedDesignatedPartitionSeries A R` in terms
of `designatedLocalFactor`, valid for any topology on `R` without requiring `T2Space R`. -/
theorem hasProd_designatedLocalFactor_restrictedDesignatedPartitionSeries (A : Set ℕ)
    [DecidablePred (· ∈ A)] (R : Type*) [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ if i + 1 ∈ A then designatedLocalFactor (i + 1) R else 1)
      (restrictedDesignatedPartitionSeries A R) :=
  hasProd_of_eventually_coeff_eq fun d ↦ eventually_coeff_prod_restricted A R d

private theorem eventually_coeff_prod_pdo (R : Type*) [CommSemiring R] (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop,
      (∏ m ∈ s, designatedLocalFactor (2 * m + 1) R).coeff d =
        (oddDesignatedPartitionSeries R).coeff d := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete ((hasProd_oddDesignatedPartitionSeries R).congr_fun
    fun m ↦ designatedLocalFactor_eq_one_add_tsum (Nat.add_one_ne_zero (2 * m)) R) d

/-- Unconditional infinite product expansion of `oddDesignatedPartitionSeries R` in terms of
`designatedLocalFactor`, valid for any topology on `R` without requiring `T2Space R`. -/
theorem hasProd_designatedLocalFactor_oddDesignatedPartitionSeries (R : Type*) [CommSemiring R]
    [TopologicalSpace R] :
    HasProd (fun m : ℕ ↦ designatedLocalFactor (2 * m + 1) R)
      (oddDesignatedPartitionSeries R) :=
  hasProd_of_eventually_coeff_eq fun d ↦ eventually_coeff_prod_pdo R d

private theorem eventually_coeff_prod_reg (ℓ : ℕ) (R : Type*) [CommSemiring R] (d : ℕ) :
    ∀ᶠ s : Finset {i : ℕ // 1 ≤ i ∧ ¬ ℓ ∣ i} in Filter.atTop,
      (∏ i ∈ s, designatedLocalFactor i.1 R).coeff d =
        (regularDesignatedPartitionSeries ℓ R).coeff d := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete
    ((hasProd_regularDesignatedPartitionSeries ℓ R).congr_fun fun i ↦
      designatedLocalFactor_eq_one_add_tsum (Nat.ne_zero_of_lt i.2.1) R) d

/-- Unconditional infinite product expansion of `regularDesignatedPartitionSeries ℓ R` in terms of
`designatedLocalFactor`, valid for any topology on `R` without requiring `T2Space R`. -/
theorem hasProd_designatedLocalFactor_regularDesignatedPartitionSeries (ℓ : ℕ) (R : Type*)
    [CommSemiring R] [TopologicalSpace R] :
    HasProd (fun i : {i : ℕ // 1 ≤ i ∧ ¬ ℓ ∣ i} ↦ designatedLocalFactor i.1 R)
      (regularDesignatedPartitionSeries ℓ R) :=
  hasProd_of_eventually_coeff_eq fun d ↦ eventually_coeff_prod_reg ℓ R d

end GenFunAndInfiniteProducts

/-! ### Andrews–Lewis–Lovejoy Euler Product Factorizations -/

section EulerProducts

/-- **Andrews–Lewis–Lovejoy Euler product identity for `PD`**:
`designatedPartitionSeries R * E(X) * E(X^2) * E(X^3) = E(X^6)` over any commutative ring `R`. -/
theorem designatedPartitionSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    designatedPartitionSeries R * pentagonalSeries R *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul :=
    (((hasProd_designatedPartitionSeries R).mul
      (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)).mul
      (hasProd_one_sub_X_pow_mul_succ (R := R) 2 (NeZero.ne 2))).mul
      (hasProd_one_sub_X_pow_mul_succ (R := R) 3 (NeZero.ne 3))
  refine hmul.unique ((hasProd_one_sub_X_pow_mul_succ (R := R) 6 (NeZero.ne 6)).congr_fun
    fun i ↦ ?_)
  have hq : PowerSeries.constantCoeff ((X : R⟦X⟧) ^ (i + 1)) = 0 := by simp
  have hpow : ∀ m : ℕ, ((X : R⟦X⟧) ^ (i + 1)) ^ m = (X : R⟦X⟧) ^ (m * (i + 1)) := fun m ↦ by
    rw [← pow_mul, mul_comm]
  have hsum :
      (∑' j : ℕ, ((j + 1 : ℕ) : R) • ((X : R⟦X⟧) ^ (i + 1)) ^ (j + 1)) =
        ∑' j : ℕ, ((j + 1 : ℕ) : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) := by
    congr 1; funext j; rw [← pow_mul]
  rw [← hsum, ← hpow 2, ← hpow 3, ← hpow 6]
  exact one_add_tsum_succ_smul_pow_mul_cyclotomic hq

/-- Quotient inverse form of the Andrews–Lewis–Lovejoy identity for `PD`:
`designatedPartitionSeries R = E(X^6) * Ring.inverse (E(X) * E(X^2) * E(X^3))`. -/
theorem designatedPartitionSeries_eq_mul_inverse (R : Type*) [CommRing R] :
    designatedPartitionSeries R =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        Ring.inverse
          (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
  eq_mul_ringInverse_of_mul_eq
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [constantCoeff_pentagonalSeries])) <| by
    calc _ = designatedPartitionSeries R * pentagonalSeries R *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) := by ring
      _ = _ := designatedPartitionSeries_mul_pentagonalSeries R

/-- Product-splitting identity `F_{PD}(X) = F_{PD,ℓ}(X) * F_{PD}(X^ℓ)` for every `ℓ ≠ 0` over any
commutative ring `R`. -/
theorem designatedPartitionSeries_eq_regular_mul_expand {ℓ : ℕ} (hℓ : ℓ ≠ 0) (R : Type*)
    [CommRing R] :
    designatedPartitionSeries R =
      regularDesignatedPartitionSeries ℓ R * expand ℓ hℓ (designatedPartitionSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let g : ℕ → R⟦X⟧ := fun i ↦
    (1 : R⟦X⟧) + ∑' j : ℕ, ((j + 1 : ℕ) : R) • X ^ ((i + 1) * (j + 1))
  let s : Set ℕ := {i : ℕ | ¬ ℓ ∣ (i + 1)}
  have hreg_sub : HasProd (g ∘ (↑) : s → R⟦X⟧) (regularDesignatedPartitionSeries ℓ R) := by
    rw [hasProd_subtype_iff_mulIndicator]
    refine (hasProd_regularDesignatedPartitionSeries_ite ℓ R).congr_fun fun i ↦ ?_
    by_cases hi : ¬ ℓ ∣ (i + 1)
    · have his : i ∈ s := hi; simp [Set.mulIndicator_of_mem his, hi, g]
    · have his : i ∉ s := hi; simp [Set.mulIndicator_of_notMem his, hi]
  have hexp_raw :
      HasProd (fun m : ℕ ↦ expand ℓ hℓ (g m)) (expand ℓ hℓ (designatedPartitionSeries R)) :=
    hasProd_expand_comp (hasProd_designatedPartitionSeries R) ℓ hℓ
  have hexp_eq : (fun m : ℕ ↦ expand ℓ hℓ (g m)) = fun m : ℕ ↦ g (ℓ * (m + 1) - 1) := by
    funext m
    have hs : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : R) • (X : R⟦X⟧) ^ ((m + 1) * (j + 1))) := by
      simpa [pow_mul] using summable_succ_smul_pow (by simp : PowerSeries.constantCoeff
        ((X : R⟦X⟧) ^ (m + 1)) = 0)
    dsimp [g]; rw [map_add, map_one, expand_tsum hs]
    congr 1; congr 1; funext j
    rw [PowerSeries.expand_smul, map_pow, PowerSeries.expand_X, ← pow_mul]; congr 2
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hℓ) (Nat.succ_pos m))]
    simp only [Nat.succ_eq_add_one]; ring
  rw [hexp_eq] at hexp_raw
  let e : ℕ ≃ (sᶜ : Set ℕ) :=
    { toFun := fun m ↦ ⟨ℓ * (m + 1) - 1, by
        change ¬ ¬ ℓ ∣ (ℓ * (m + 1) - 1 + 1)
        rw [not_not, Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hℓ) (Nat.succ_pos m))]
        exact dvd_mul_right ℓ (m + 1)⟩
      invFun := fun i ↦ (i.1 + 1) / ℓ - 1
      left_inv := fun m ↦ by
        dsimp only
        rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hℓ) (Nat.succ_pos m)),
          Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓ)]; simp
      right_inv := fun i ↦ by
        apply Subtype.ext
        have hi : ℓ ∣ (i.1 + 1) := not_not.mp i.2; have ⟨k, hk⟩ := hi
        have hqpos : 1 ≤ (i.1 + 1) / ℓ := by
          have hkpos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hk
          rwa [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hℓ)]
        dsimp only; rw [Nat.sub_add_cancel hqpos, Nat.mul_div_cancel' hi, Nat.add_sub_cancel] }
  exact (hasProd_designatedPartitionSeries R).unique
    (hreg_sub.mul_compl ((e.hasProd_iff).mp hexp_raw))

/-- `2`-adic splitting identity `F_{PD}(X) = F_{PDO}(X) * F_{PD}(X^2)` over any commutative ring
`R`. -/
theorem oddDesignatedPartitionSeries_mul_expand_two_designatedPartitionSeries (R : Type*)
    [CommRing R] :
    designatedPartitionSeries R =
      oddDesignatedPartitionSeries R *
        expand 2 (NeZero.ne 2) (designatedPartitionSeries R) := by
  simpa [regularDesignatedPartitionSeries_two] using
    designatedPartitionSeries_eq_regular_mul_expand (NeZero.ne 2) R

/-- **Andrews–Lewis–Lovejoy Euler product identity for `ℓ`-regular `PD_ℓ`**:
for every `ℓ ≠ 0`,
`F_{PD,ℓ}(X) E(X) E(X^2) E(X^3) E(X^{6ℓ}) = E(X^6) E(X^ℓ) E(X^{2ℓ}) E(X^{3ℓ})`. -/
theorem regularDesignatedPartitionSeries_mul_pentagonalSeries {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (R : Type*) [CommRing R] :
    regularDesignatedPartitionSeries ℓ R *
        (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand (6 * ℓ) (mul_ne_zero (NeZero.ne 6) hℓ) (pentagonalSeries R)) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand ℓ hℓ (pentagonalSeries R) *
        expand (2 * ℓ) (mul_ne_zero (NeZero.ne 2) hℓ) (pentagonalSeries R) *
        expand (3 * ℓ) (mul_ne_zero (NeZero.ne 3) hℓ) (pentagonalSeries R) := by
  have h1 := designatedPartitionSeries_mul_pentagonalSeries R
  have h_split := designatedPartitionSeries_eq_regular_mul_expand hℓ R
  have h_exp := congrArg (expand ℓ hℓ) h1
  simp only [map_mul, ← PowerSeries.expand_mul] at h_exp
  rw [expand_congr _ (mul_ne_zero (NeZero.ne 2) hℓ) (Nat.mul_comm ℓ 2),
    expand_congr _ (mul_ne_zero (NeZero.ne 3) hℓ) (Nat.mul_comm ℓ 3),
    expand_congr _ (mul_ne_zero (NeZero.ne 6) hℓ) (Nat.mul_comm ℓ 6)] at h_exp
  calc regularDesignatedPartitionSeries ℓ R *
        (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand (6 * ℓ) (mul_ne_zero (NeZero.ne 6) hℓ) (pentagonalSeries R))
      = (regularDesignatedPartitionSeries ℓ R *
          (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R))) *
          (expand ℓ hℓ (designatedPartitionSeries R) * expand ℓ hℓ (pentagonalSeries R) *
            expand (2 * ℓ) (mul_ne_zero (NeZero.ne 2) hℓ) (pentagonalSeries R) *
            expand (3 * ℓ) (mul_ne_zero (NeZero.ne 3) hℓ) (pentagonalSeries R)) := by
        rw [← h_exp]; ring
    _ = (designatedPartitionSeries R * pentagonalSeries R *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
          (expand ℓ hℓ (pentagonalSeries R) *
            expand (2 * ℓ) (mul_ne_zero (NeZero.ne 2) hℓ) (pentagonalSeries R) *
            expand (3 * ℓ) (mul_ne_zero (NeZero.ne 3) hℓ) (pentagonalSeries R)) := by
        conv_rhs => rw [h_split]
        ring
    _ = _ := by rw [h1]; ring

/-- Quotient inverse form of the Andrews–Lewis–Lovejoy identity for `PD_ℓ` (`ℓ ≠ 0`). -/
theorem regularDesignatedPartitionSeries_eq_mul_inverse {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (R : Type*) [CommRing R] :
    regularDesignatedPartitionSeries ℓ R =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) *
        expand ℓ hℓ (pentagonalSeries R) *
        expand (2 * ℓ) (mul_ne_zero (NeZero.ne 2) hℓ) (pentagonalSeries R) *
        expand (3 * ℓ) (mul_ne_zero (NeZero.ne 3) hℓ) (pentagonalSeries R) *
        Ring.inverse
          (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand (6 * ℓ) (mul_ne_zero (NeZero.ne 6) hℓ) (pentagonalSeries R)) :=
  eq_mul_ringInverse_of_mul_eq
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [constantCoeff_pentagonalSeries]))
    (regularDesignatedPartitionSeries_mul_pentagonalSeries hℓ R)

/-- **Andrews–Lewis–Lovejoy Euler product identity for `PDO`**:
`oddDesignatedPartitionSeries R * (E(X) * E(X^3) * E(X^{12})) = E(X^4) * E(X^6)^2` over any
commutative ring `R`. -/
theorem oddDesignatedPartitionSeries_mul_pentagonalSeries (R : Type*) [CommRing R] :
    oddDesignatedPartitionSeries R *
        (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
  have h2 := regularDesignatedPartitionSeries_mul_pentagonalSeries (NeZero.ne 2) R
  rw [regularDesignatedPartitionSeries_two] at h2
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
  calc _ = oddDesignatedPartitionSeries R * (pentagonalSeries R *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand (6 * 2) (mul_ne_zero (NeZero.ne 6) (NeZero.ne 2)) (pentagonalSeries R)) := by ring
    _ = _ := by rw [h2]; ring

/-- Quotient inverse form of the Andrews–Lewis–Lovejoy identity for `PDO`:
`oddDesignatedPartitionSeries R = E(X^4) * E(X^6)^2 * Ring.inverse (E(X) * E(X^3) * E(X^{12}))`.
-/
theorem oddDesignatedPartitionSeries_eq_mul_inverse (R : Type*) [CommRing R] :
    oddDesignatedPartitionSeries R =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse
          (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) :=
  eq_mul_ringInverse_of_mul_eq
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [constantCoeff_pentagonalSeries]))
    (oddDesignatedPartitionSeries_mul_pentagonalSeries R)

/-- Cancelled `2`-regular Euler product identity:
`regularDesignatedPartitionSeries 2 R * (E(X) * E(X^3) * E(X^{12})) = E(X^4) * E(X^6)^2`. -/
theorem regularDesignatedPartitionSeries_two_mul_pentagonalSeries (R : Type*) [CommRing R] :
    regularDesignatedPartitionSeries 2 R *
        (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
          expand 12 (NeZero.ne 12) (pentagonalSeries R)) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
  rw [regularDesignatedPartitionSeries_two]
  exact oddDesignatedPartitionSeries_mul_pentagonalSeries R

/-- Quotient inverse form of the cancelled `2`-regular Euler product identity:
`regularDesignatedPartitionSeries 2 R =
E(X^4) * E(X^6)^2 * Ring.inverse (E(X) * E(X^3) * E(X^{12}))`. -/
theorem regularDesignatedPartitionSeries_two_eq_mul_inverse (R : Type*) [CommRing R] :
    regularDesignatedPartitionSeries 2 R =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse
          (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 12 (NeZero.ne 12) (pentagonalSeries R)) := by
  rw [regularDesignatedPartitionSeries_two]
  exact oddDesignatedPartitionSeries_eq_mul_inverse R

/-- Cancelled `3`-regular Euler product identity:
`regularDesignatedPartitionSeries 3 R * (E(X) * E(X^2) * E(X^{18})) = E(X^6)^2 * E(X^9)`. -/
theorem regularDesignatedPartitionSeries_three_mul_pentagonalSeries (R : Type*) [CommRing R] :
    regularDesignatedPartitionSeries 3 R *
        (pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 18 (NeZero.ne 18) (pentagonalSeries R)) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) := by
  have h3 := regularDesignatedPartitionSeries_mul_pentagonalSeries (NeZero.ne 3) R
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 3)).mul_right_cancel ?_
  calc _ = regularDesignatedPartitionSeries 3 R * (pentagonalSeries R *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        expand (6 * 3) (mul_ne_zero (NeZero.ne 6) (NeZero.ne 3)) (pentagonalSeries R)) := by ring
    _ = _ := by rw [h3]; ring

section FieldQuotients

variable (K : Type*) [Field K]

/-- Over a field `K`, quotient form of `designatedPartitionSeries K`. -/
theorem designatedPartitionSeries_eq_mul_inv :
    designatedPartitionSeries K =
      expand 6 (NeZero.ne 6) (pentagonalSeries K) *
        (pentagonalSeries K * expand 2 (NeZero.ne 2) (pentagonalSeries K) *
          expand 3 (NeZero.ne 3) (pentagonalSeries K))⁻¹ :=
  eq_mul_inv_of_mul_eq (by simp [constantCoeff_pentagonalSeries]) <| by
    calc _ = designatedPartitionSeries K * pentagonalSeries K *
          expand 2 (NeZero.ne 2) (pentagonalSeries K) *
          expand 3 (NeZero.ne 3) (pentagonalSeries K) := by ring
      _ = _ := designatedPartitionSeries_mul_pentagonalSeries K

/-- Over a field `K`, quotient form of `oddDesignatedPartitionSeries K`. -/
theorem oddDesignatedPartitionSeries_eq_mul_inv :
    oddDesignatedPartitionSeries K =
      expand 4 (NeZero.ne 4) (pentagonalSeries K) *
        expand 6 (NeZero.ne 6) (pentagonalSeries K) ^ 2 *
        (pentagonalSeries K * expand 3 (NeZero.ne 3) (pentagonalSeries K) *
          expand 12 (NeZero.ne 12) (pentagonalSeries K))⁻¹ :=
  eq_mul_inv_of_mul_eq (by simp [constantCoeff_pentagonalSeries])
    (oddDesignatedPartitionSeries_mul_pentagonalSeries K)

/-- Over a field `K`, quotient form of `regularDesignatedPartitionSeries ℓ K` for `ℓ ≠ 0`. -/
theorem regularDesignatedPartitionSeries_eq_mul_inv {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    regularDesignatedPartitionSeries ℓ K =
      expand 6 (NeZero.ne 6) (pentagonalSeries K) *
        expand ℓ hℓ (pentagonalSeries K) *
        expand (2 * ℓ) (mul_ne_zero (NeZero.ne 2) hℓ) (pentagonalSeries K) *
        expand (3 * ℓ) (mul_ne_zero (NeZero.ne 3) hℓ) (pentagonalSeries K) *
        (pentagonalSeries K * expand 2 (NeZero.ne 2) (pentagonalSeries K) *
          expand 3 (NeZero.ne 3) (pentagonalSeries K) *
          expand (6 * ℓ) (mul_ne_zero (NeZero.ne 6) hℓ) (pentagonalSeries K))⁻¹ :=
  eq_mul_inv_of_mul_eq (by simp [constantCoeff_pentagonalSeries])
    (regularDesignatedPartitionSeries_mul_pentagonalSeries hℓ K)

end FieldQuotients

/-- Non-vacuity separation witness in `ℤ⟦X⟧`:
`designatedPartitionSeries ℤ ≠ oddDesignatedPartitionSeries ℤ`. -/
theorem designatedPartitionSeries_ne_oddDesignatedPartitionSeries_int :
    designatedPartitionSeries ℤ ≠ oddDesignatedPartitionSeries ℤ := fun h ↦ by
  have hc := congrArg (PowerSeries.coeff 2) h
  rw [coeff_designatedPartitionSeries, coeff_oddDesignatedPartitionSeries,
    designatedPartitionCount_two, oddDesignatedPartitionCount_two] at hc
  omega

end EulerProducts

end PaperLib.Nat.Partition
