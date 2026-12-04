module

public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sylvester Denumerants and Asymptotics of Restricted Integer Partitions

This module formalizes Sylvester's denumerant (restricted integer partition count) for a finite
weight family $w : \iota \to \mathbb{N}$, establishes its canonical algebraic and combinatorial
bridges, and proves Schur's quantitative remainder bound and asymptotic theorem via elementary
inductive convolution (Flajolet–Sedgewick, *Analytic Combinatorics*, IV.1, p. 258):

1. **Restricted partitions and structural API (`Combinatorics`)**: the multiplicity solution set
   `restrictedPartitions w N = {c | ∑ i, c i * w i = N}`, finiteness for positive weights, the
   counting function `restrictedPartitionCount w N = Nat.card (restrictedPartitions w N)`,
   reindexing invariance, base cases (`N = 0`, empty and singleton index types), divisibility
   obstruction, scaling invariance, and the `Fin.snoc` / `Fin.cons` convolution recurrences.
2. **Canonical bridges (`PowerSeries`, `Nat.Partition`, `weightedPartitionCountOn`)**:
   - The generating-series reciprocal identity
     $(\prod_{i} (1 - X^{w(i)})) \sum_{N \ge 0} p_w(N) X^N = 1$ and coefficient extraction
     $[X^N] \prod_{i} (1 - X^{w(i)})^{-1} = p_w(N)$ over every commutative ring $R$.
   - The explicit equivalence `partitionRestrictedEquiv` between integer partitions of $N$ whose
     parts lie in a finite set $S \subseteq \mathbb{N}_{>0}$ and `restrictedPartitions` on $S$,
     yielding cardinality bridges to `Nat.Partition.restricted` and
     `Combinatorics.weightedPartitionCountOn`.
3. **Schur's quantitative remainder bound and asymptotic theorem**: for any nonempty finite index
   type $\iota$ of size $r$ and positive weights $w : \iota \to \mathbb{N}_{>0}$ with
   $d = \gcd_{i} w(i)$, exact constancy $p_w(d m) = 1$ when $r = 1$ and the quantitative bound
   $|p_w(d m) - \frac{d}{\prod_i w(i)} \frac{(d m)^{r - 1}}{(r - 1)!}| \le B (d m + 1)^{r - 2}$
   when $r \ge 2$, yielding Schur's asymptotic equivalence `isEquivalent_restrictedPartitionCount`
   for coprime weights, its fixed-shift stability `isEquivalent_restrictedPartitionCount_sub`, and
   finite-set `Nat.Partition` corollaries.
4. **Non-vacuity and sharpness witnesses**: exact formula `restrictedPartitionCount ![1, 2] N =
   N / 2 + 1`, membership/non-membership witness, and the sharpness counterexample `![2, 4]`
   refuting the coprime asymptotic when $\gcd(w) \ne 1$.

## Main declarations

- `Combinatorics.restrictedPartitions`, `Combinatorics.finite_restrictedPartitions`,
  `Combinatorics.restrictedPartitionCount`, `Combinatorics.restrictedPartitionsEquivOfEquiv`,
  `Combinatorics.restrictedPartitionCount_comp_equiv`,
  `Combinatorics.restrictedPartitionCount_of_isEmpty`,
  `Combinatorics.restrictedPartitionCount_zero`,
  `Combinatorics.restrictedPartitionCount_fin_one`,
  `Combinatorics.restrictedPartitionCount_eq_zero_of_not_dvd`,
  `Combinatorics.restrictedPartitionCount_mul_left`,
  `Combinatorics.restrictedPartitionCount_snoc`,
  `Combinatorics.restrictedPartitionCount_cons`.
- `Combinatorics.prod_one_sub_X_pow_mul_mk_restrictedPartitionCount`,
  `Combinatorics.prod_ringInverse_one_sub_X_pow`,
  `Combinatorics.coeff_prod_ringInverse_one_sub_X_pow`,
  `Combinatorics.partitionRestrictedEquiv`,
  `Combinatorics.natCard_partition_restricted_eq`,
  `Combinatorics.card_partition_restricted_eq`,
  `Combinatorics.restrictedPartitionCount_eq_weightedPartitionCountOn`.
- `Combinatorics.restrictedPartitionCount_fin_one_gcd_mul`,
  `Combinatorics.restrictedPartitionCount_gcd_mul_of_card_eq_one`,
  `Combinatorics.exists_abs_restrictedPartitionCount_sub_le`,
  `Combinatorics.isEquivalent_restrictedPartitionCount`,
  `Combinatorics.isEquivalent_restrictedPartitionCount_gcd_mul`,
  `Combinatorics.isEquivalent_restrictedPartitionCount_sub`,
  `Combinatorics.isEquivalent_natCard_partition_restricted`,
  `Combinatorics.isEquivalent_card_partition_restricted`,
  `Combinatorics.isEquivalent_weightedPartitionCountOn_const_one`.
- `Combinatorics.restrictedPartitionCount_one_two`,
  `Combinatorics.exists_restrictedPartitions_witness`,
  `Combinatorics.restrictedPartitionCount_two_four_odd`,
  `Combinatorics.not_isEquivalent_restrictedPartitionCount_two_four`.
-/

public section

open Filter Asymptotics
open scoped Finset Topology Asymptotics PowerSeries

namespace Combinatorics

/-! ### Sylvester Denumerants and Structural Properties -/

section Core

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The set of restricted partitions (nonnegative integer multiplicity vectors) representing `N`
as a weighted sum `∑ i, c i * w i = N` with respect to a weight family `w : ι → ℕ`. -/
def restrictedPartitions (w : ι → ℕ) (N : ℕ) : Set (ι → ℕ) :=
  {c | ∑ i, c i * w i = N}

/-- Definitional unfolding of `Combinatorics.restrictedPartitions`. -/
theorem restrictedPartitions_def (w : ι → ℕ) (N : ℕ) :
    restrictedPartitions w N = {c | ∑ i, c i * w i = N} := by rfl

/-- Membership characterization of `Combinatorics.restrictedPartitions`. -/
@[simp, grind =]
theorem mem_restrictedPartitions_iff {w : ι → ℕ} {N : ℕ} {c : ι → ℕ} :
    c ∈ restrictedPartitions w N ↔ ∑ i, c i * w i = N := by rfl

/-- When all weights `w i` are strictly positive, the solution set `restrictedPartitions w N` is
finite for every `N : ℕ`. -/
theorem finite_restrictedPartitions {w : ι → ℕ} (hw : ∀ i, 0 < w i) (N : ℕ) :
    (restrictedPartitions w N).Finite := by
  have hsub : restrictedPartitions w N ⊆ Set.pi Set.univ fun _ : ι ↦ Set.Iic N := by
    intro c hc i _
    have hsum : ∑ j, c j * w j = N := hc
    have hle1 : c i ≤ c i * w i := Nat.le_mul_of_pos_right (c i) (hw i)
    have hle2 : c i * w i ≤ ∑ j, c j * w j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c j * w j)) (Finset.mem_univ i)
    exact hle1.trans (hle2.trans_eq hsum)
  exact (Set.Finite.pi fun _ ↦ Set.finite_Iic N).subset hsub

/-- Sylvester's denumerant (restricted partition count) `restrictedPartitionCount w N`: the number
of nonnegative integer vectors `c : ι → ℕ` satisfying `∑ i, c i * w i = N`. -/
noncomputable def restrictedPartitionCount (w : ι → ℕ) (N : ℕ) : ℕ :=
  Nat.card (restrictedPartitions w N)

/-- Definitional unfolding of `Combinatorics.restrictedPartitionCount`. -/
theorem restrictedPartitionCount_def (w : ι → ℕ) (N : ℕ) :
    restrictedPartitionCount w N = Nat.card (restrictedPartitions w N) := by rfl

/-- Reindexing equivalence on restricted partition solution sets induced by an index bijection
`e : ι' ≃ ι`. -/
def restrictedPartitionsEquivOfEquiv (e : ι' ≃ ι) (w : ι → ℕ) (N : ℕ) :
    restrictedPartitions (w ∘ e) N ≃ restrictedPartitions w N where
  toFun c := ⟨c.1 ∘ e.symm, by
    rw [mem_restrictedPartitions_iff]
    exact (Fintype.sum_equiv e (fun i' ↦ c.1 i' * w (e i'))
      (fun i ↦ c.1 (e.symm i) * w i) fun i' ↦ by simp).symm.trans c.2⟩
  invFun c := ⟨c.1 ∘ e, by
    rw [mem_restrictedPartitions_iff]
    exact (Fintype.sum_equiv e (fun i' ↦ c.1 (e i') * w (e i'))
      (fun i ↦ c.1 i * w i) fun _ ↦ rfl).trans c.2⟩
  left_inv c := Subtype.ext <| funext fun i' ↦ by simp
  right_inv c := Subtype.ext <| funext fun i ↦ by simp

@[simp]
theorem restrictedPartitionsEquivOfEquiv_apply (e : ι' ≃ ι) (w : ι → ℕ) (N : ℕ)
    (c : restrictedPartitions (w ∘ e) N) :
    (restrictedPartitionsEquivOfEquiv e w N c).1 = c.1 ∘ e.symm := by rfl

@[simp]
theorem restrictedPartitionsEquivOfEquiv_symm_apply (e : ι' ≃ ι) (w : ι → ℕ) (N : ℕ)
    (c : restrictedPartitions w N) :
    ((restrictedPartitionsEquivOfEquiv e w N).symm c).1 = c.1 ∘ e := by rfl

/-- Reindexing invariance of `restrictedPartitionCount` under any equivalence `e : ι' ≃ ι`. -/
theorem restrictedPartitionCount_comp_equiv (e : ι' ≃ ι) (w : ι → ℕ) (N : ℕ) :
    restrictedPartitionCount (w ∘ e) N = restrictedPartitionCount w N :=
  Nat.card_congr (restrictedPartitionsEquivOfEquiv e w N)

/-- On an empty index type, `restrictedPartitionCount w N` is `1` at `N = 0` and `0` otherwise. -/
theorem restrictedPartitionCount_of_isEmpty [IsEmpty ι] (w : ι → ℕ) (N : ℕ) :
    restrictedPartitionCount w N = if N = 0 then 1 else 0 := by
  rw [restrictedPartitionCount_def]
  split_ifs with hN
  · subst hN
    have _ : Unique (restrictedPartitions w 0) :=
      { default := ⟨fun i ↦ isEmptyElim i, by simp⟩
        uniq := fun c ↦ Subtype.ext <| funext fun i ↦ isEmptyElim i }
    exact Nat.card_unique
  · have _ : IsEmpty (restrictedPartitions w N) :=
      ⟨fun c ↦ hN (by simpa using c.2.symm)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- For strictly positive weights, there is a unique restricted partition of `0` (the zero
multiplicity vector). -/
@[simp]
theorem restrictedPartitionCount_zero (w : ι → ℕ) (hw : ∀ i, 0 < w i) :
    restrictedPartitionCount w 0 = 1 := by
  rw [restrictedPartitionCount_def]
  have _ : Unique (restrictedPartitions w 0) :=
    { default := ⟨0, by simp⟩
      uniq := fun c ↦ by
        refine Subtype.ext <| funext fun i ↦ ?_
        have hsum : ∑ j, c.1 j * w j = 0 := c.2
        have hmul : c.1 i * w i = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
        exact (Nat.mul_eq_zero.mp hmul).resolve_right (hw i).ne' }
  exact Nat.card_unique

/-- Divisibility obstruction: if a common divisor `d` divides every weight `w i` but does not
divide `N`, then `restrictedPartitionCount w N = 0`. -/
theorem restrictedPartitionCount_eq_zero_of_not_dvd {w : ι → ℕ} {d : ℕ} (hd : ∀ i, d ∣ w i)
    {N : ℕ} (hN : ¬ d ∣ N) : restrictedPartitionCount w N = 0 := by
  rw [restrictedPartitionCount_def]
  have _ : IsEmpty (restrictedPartitions w N) :=
    ⟨fun c ↦ hN <| by
      rw [← c.2]
      exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hd i) (c.1 i)⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Scaling invariance: multiplying all weights and the target `N` by a positive integer `d`
preserves `restrictedPartitionCount`. -/
theorem restrictedPartitionCount_mul_left {d : ℕ} (hd : 0 < d) (w : ι → ℕ) (N : ℕ) :
    restrictedPartitionCount (fun i ↦ d * w i) (d * N) = restrictedPartitionCount w N := by
  have hset : restrictedPartitions (fun i ↦ d * w i) (d * N) = restrictedPartitions w N := by
    ext c
    simp only [mem_restrictedPartitions_iff]
    have hsum : (∑ i, c i * (d * w i)) = d * ∑ i, c i * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, mul_right_inj' hd.ne']
  rw [restrictedPartitionCount_def, restrictedPartitionCount_def, hset]

end Core

/-- Single-weight evaluation: for a positive weight on `Fin 1`, `restrictedPartitionCount w N` is
`1` when `w 0 ∣ N` and `0` otherwise. -/
theorem restrictedPartitionCount_fin_one {w : Fin 1 → ℕ} (hw : 0 < w 0) (N : ℕ) :
    restrictedPartitionCount w N = if w 0 ∣ N then 1 else 0 := by
  rw [restrictedPartitionCount_def]
  split_ifs with hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have _ : Unique (restrictedPartitions w N) :=
      { default := ⟨fun _ ↦ k, by simp [hk, mul_comm]⟩
        uniq := fun c ↦ by
          refine Subtype.ext <| funext fun i ↦ ?_
          fin_cases i
          have hc : c.1 0 * w 0 = w 0 * k := by simpa [hk] using c.2
          exact Nat.eq_of_mul_eq_mul_right hw (by simpa [mul_comm] using hc) }
    exact Nat.card_unique
  · have _ : IsEmpty (restrictedPartitions w N) :=
      ⟨fun c ↦ hdvd ⟨c.1 0, by simpa [mul_comm] using c.2.symm⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Convolution recurrence under appending a positive weight `a` via `Fin.snoc`:
$p_{(w, a)}(N) = \sum_{j = 0}^{\lfloor N / a \rfloor} p_w(N - j a)$. -/
theorem restrictedPartitionCount_snoc {r : ℕ} {w : Fin r → ℕ} (hw : ∀ i, 0 < w i)
    {a : ℕ} (ha : 0 < a) (N : ℕ) :
    restrictedPartitionCount (Fin.snoc w a) N =
      ∑ j ∈ Finset.range (N / a + 1), restrictedPartitionCount w (N - j * a) := by
  have hlast_mem : ∀ c : restrictedPartitions (Fin.snoc w a) N,
      c.1 (Fin.last r) ∈ Finset.range (N / a + 1) := by
    intro c
    have hc : ∑ i : Fin (r + 1), c.1 i * (Fin.snoc (α := fun _ ↦ ℕ) w a) i = N :=
      mem_restrictedPartitions_iff.mp c.2
    rw [Fin.sum_univ_castSucc] at hc
    have hsum : (∑ i : Fin r, c.1 i.castSucc * w i) + c.1 (Fin.last r) * a = N := by
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using hc
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le ha]
    omega
  have hinit_mem : ∀ c : restrictedPartitions (Fin.snoc w a) N,
      Fin.init c.1 ∈ restrictedPartitions w (N - c.1 (Fin.last r) * a) := by
    intro c
    have hc : ∑ i : Fin (r + 1), c.1 i * (Fin.snoc (α := fun _ ↦ ℕ) w a) i = N :=
      mem_restrictedPartitions_iff.mp c.2
    rw [Fin.sum_univ_castSucc] at hc
    have hsum : (∑ i : Fin r, c.1 i.castSucc * w i) + c.1 (Fin.last r) * a = N := by
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using hc
    rw [mem_restrictedPartitions_iff]
    change ∑ i : Fin r, c.1 i.castSucc * w i = N - c.1 (Fin.last r) * a
    omega
  have heq :
      restrictedPartitions (Fin.snoc w a) N ≃
        Σ j : Finset.range (N / a + 1), restrictedPartitions w (N - j.1 * a) :=
    { toFun := fun c ↦ ⟨⟨c.1 (Fin.last r), hlast_mem c⟩, ⟨Fin.init c.1, hinit_mem c⟩⟩
      invFun := fun ⟨j, c'⟩ ↦ ⟨Fin.snoc c'.1 j.1, by
        have hj_le : j.1 * a ≤ N :=
          (Nat.le_div_iff_mul_le ha).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))
        have hc' : ∑ i : Fin r, c'.1 i * w i = N - j.1 * a :=
          mem_restrictedPartitions_iff.mp c'.2
        rw [mem_restrictedPartitions_iff, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega⟩
      left_inv := fun c ↦ Subtype.ext <| Fin.snoc_init_self c.1
      right_inv := fun ⟨j, c'⟩ ↦ by
        refine Sigma.ext (Subtype.ext ?_) ?_
        · exact Fin.snoc_last (α := fun _ ↦ ℕ) j.1 c'.1
        · refine (Subtype.heq_iff_coe_eq ?_).mpr (Fin.init_snoc (α := fun _ ↦ ℕ) j.1 c'.1)
          intro x
          dsimp only
          rw [Fin.snoc_last (α := fun _ ↦ ℕ) j.1 c'.1] }
  have _ : ∀ j : Finset.range (N / a + 1), Finite (restrictedPartitions w (N - j.1 * a)) :=
    fun j ↦ (finite_restrictedPartitions hw (N - j.1 * a)).to_subtype
  rw [restrictedPartitionCount_def, Nat.card_congr heq, Nat.card_sigma]
  simpa [restrictedPartitionCount_def] using
    Finset.sum_coe_sort (Finset.range (N / a + 1)) fun j ↦ restrictedPartitionCount w (N - j * a)

/-- Convolution recurrence under prepending a positive weight `a` via `Fin.cons`:
$p_{(a, w)}(N) = \sum_{j = 0}^{\lfloor N / a \rfloor} p_w(N - j a)$. -/
theorem restrictedPartitionCount_cons {r : ℕ} {a : ℕ} (ha : 0 < a) {w : Fin r → ℕ}
    (hw : ∀ i, 0 < w i) (N : ℕ) :
    restrictedPartitionCount (Fin.cons a w) N =
      ∑ j ∈ Finset.range (N / a + 1), restrictedPartitionCount w (N - j * a) := by
  let e : Fin (r + 1) ≃ Fin (r + 1) :=
    { toFun := Fin.lastCases 0 Fin.succ
      invFun := Fin.cases (Fin.last r) Fin.castSucc
      left_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun i ↦ by refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
  have hcomp : Fin.cons a w ∘ e = Fin.snoc w a := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [e]
  rw [← restrictedPartitionCount_comp_equiv e (Fin.cons a w) N, hcomp]
  exact restrictedPartitionCount_snoc hw ha N

/-! ### Canonical Bridges: Power Series, `Nat.Partition`, and `weightedPartitionCountOn` -/

private lemma restrictedPartitionCount_snoc_sub {r : ℕ} {w : Fin r → ℕ} (hw : ∀ i, 0 < w i)
    {a : ℕ} (ha : 0 < a) (N : ℕ) :
    restrictedPartitionCount (Fin.snoc w a) N =
      restrictedPartitionCount w N +
        if a ≤ N then restrictedPartitionCount (Fin.snoc w a) (N - a) else 0 := by
  rw [restrictedPartitionCount_snoc hw ha N]
  split_ifs with hle
  · have hdiv : N / a = (N - a) / a + 1 := by
      have h1 : N = N - a + a := (Nat.sub_add_cancel hle).symm
      conv_lhs => rw [h1]
      exact Nat.add_div_right (N - a) ha
    rw [hdiv, Finset.sum_range_succ', restrictedPartitionCount_snoc hw ha (N - a)]
    simp only [zero_mul, Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [show (j + 1) * a = a + j * a by ring, ← Nat.sub_sub]
  · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge hle), Finset.sum_range_one, zero_mul, Nat.sub_zero,
      add_zero]

private lemma one_sub_X_pow_mul_mk_snoc {r : ℕ} {R : Type*} [CommRing R] {w : Fin r → ℕ}
    (hw : ∀ i, 0 < w i) {a : ℕ} (ha : 0 < a) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ a) *
        PowerSeries.mk (fun N ↦ (restrictedPartitionCount (Fin.snoc w a) N : R)) =
      PowerSeries.mk (fun N ↦ (restrictedPartitionCount w N : R)) := by
  ext N
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk]
  have hrec := congrArg (Nat.cast (R := R)) (restrictedPartitionCount_snoc_sub hw ha N)
  split_ifs at hrec ⊢ with hle
  · simp only [PowerSeries.coeff_mk, Nat.cast_add] at hrec ⊢
    rw [hrec, add_sub_cancel_right]
  · simp only [add_zero] at hrec
    rw [hrec, sub_zero, PowerSeries.coeff_mk]

private lemma prod_one_sub_X_pow_mul_mk_fin {r : ℕ} {R : Type*} [CommRing R] :
    ∀ {w : Fin r → ℕ}, (∀ i, 0 < w i) →
      (∏ i : Fin r, (1 - (PowerSeries.X : R⟦X⟧) ^ w i)) *
          PowerSeries.mk (fun N ↦ (restrictedPartitionCount w N : R)) = 1 := by
  induction r with
  | zero =>
    intro w _
    ext N
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul, PowerSeries.coeff_mk,
      restrictedPartitionCount_of_isEmpty, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ r ih =>
    intro w hw
    have hw_init : ∀ i : Fin r, 0 < Fin.init w i := fun i ↦ hw i.castSucc
    rw [Fin.prod_univ_castSucc, mul_assoc]
    have hsnoc := one_sub_X_pow_mul_mk_snoc (R := R) hw_init (hw (Fin.last r))
    rw [Fin.snoc_init_self w] at hsnoc
    rw [hsnoc]
    exact ih hw_init

/-- **Formal generating series identity** over any commutative ring `R`: for positive weights
`w : ι → ℕ`, the product `∏ i, (1 - X ^ w i)` is the exact multiplicative inverse of
`∑ N, restrictedPartitionCount w N * X ^ N` in `R⟦X⟧`. -/
theorem prod_one_sub_X_pow_mul_mk_restrictedPartitionCount {ι : Type*} [Fintype ι] {R : Type*}
    [CommRing R] {w : ι → ℕ} (hw : ∀ i, 0 < w i) :
    (∏ i : ι, (1 - (PowerSeries.X : PowerSeries R) ^ w i)) *
        PowerSeries.mk (fun N ↦ (restrictedPartitionCount w N : R)) = 1 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hprod :
      (∏ i : ι, (1 - (PowerSeries.X : R⟦X⟧) ^ w i)) =
        ∏ j : Fin (Fintype.card ι), (1 - (PowerSeries.X : R⟦X⟧) ^ (w ∘ e) j) :=
    (Fintype.prod_equiv e (fun j ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (w ∘ e) j)
      (fun i ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ w i) fun _ ↦ rfl).symm
  have hmk :
      (PowerSeries.mk fun N ↦ (restrictedPartitionCount w N : R)) =
        PowerSeries.mk fun N ↦ (restrictedPartitionCount (w ∘ e) N : R) := by
    ext N; simp [restrictedPartitionCount_comp_equiv e w N]
  rw [hprod, hmk]
  exact prod_one_sub_X_pow_mul_mk_fin fun j ↦ hw (e j)

/-- Series-level inverse product identity: over any commutative ring `R` and positive weights
`w : ι → ℕ`, the product of `Ring.inverse (1 - X ^ w i)` equals the restricted partition
generating series `PowerSeries.mk (fun N ↦ (restrictedPartitionCount w N : R))`. -/
theorem prod_ringInverse_one_sub_X_pow {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) :
    (∏ i : ι, Ring.inverse (1 - (PowerSeries.X : PowerSeries R) ^ w i)) =
      PowerSeries.mk (fun N ↦ (restrictedPartitionCount w N : R)) := by
  have hu : ∀ i : ι, IsUnit (1 - (PowerSeries.X : R⟦X⟧) ^ w i) := fun i ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (hw i).ne', sub_zero]
    exact isUnit_one
  have hinv :
      (∏ i : ι, Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ w i)) *
          (∏ i : ι, (1 - (PowerSeries.X : R⟦X⟧) ^ w i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ Ring.inverse_mul_cancel _ (hu i)
  calc
    (∏ i : ι, Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ w i))
        = (∏ i : ι, Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ w i)) *
            ((∏ i : ι, (1 - (PowerSeries.X : R⟦X⟧) ^ w i)) *
              PowerSeries.mk (fun N ↦ (restrictedPartitionCount w N : R))) := by
          rw [prod_one_sub_X_pow_mul_mk_restrictedPartitionCount hw, mul_one]
    _ = ((∏ i : ι, Ring.inverse (1 - (PowerSeries.X : R⟦X⟧) ^ w i)) *
          (∏ i : ι, (1 - (PowerSeries.X : R⟦X⟧) ^ w i))) *
          PowerSeries.mk (fun N ↦ (restrictedPartitionCount w N : R)) := by
          rw [mul_assoc]
    _ = PowerSeries.mk (fun N ↦ (restrictedPartitionCount w N : R)) := by
          rw [hinv, one_mul]

/-- Coefficient extraction from the rational generating function over any commutative ring `R`:
`[X ^ N] ∏ i, Ring.inverse (1 - X ^ w i) = restrictedPartitionCount w N`. -/
theorem coeff_prod_ringInverse_one_sub_X_pow {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (N : ℕ) :
    PowerSeries.coeff N (∏ i : ι, Ring.inverse (1 - (PowerSeries.X : PowerSeries R) ^ w i)) =
      (restrictedPartitionCount w N : R) := by
  rw [prod_ringInverse_one_sub_X_pow hw, PowerSeries.coeff_mk]

private lemma mem_finset_sum_replicate_iff {S : Finset ℕ} (c : S → ℕ) {m : ℕ} :
    m ∈ (∑ x : S, Multiset.replicate (c x) x.1) ↔ ∃ x : S, c x ≠ 0 ∧ m = x.1 := by
  rw [← Multiset.count_pos, Multiset.count_sum',
    Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp only [Finset.mem_univ, true_and, Multiset.count_replicate]
  constructor
  · rintro ⟨x, hx⟩
    split_ifs at hx with h
    · exact ⟨x, by omega, h.symm⟩
    · omega
  · rintro ⟨x, hcx, rfl⟩
    exact ⟨x, by simp [Nat.pos_of_ne_zero hcx]⟩

/-- Explicit bijection between integer partitions of `N` with parts in a finite set `S` of positive
integers and `restrictedPartitions (fun x : S ↦ x.1) N`. The forward map records part
multiplicities; the inverse reconstructs the multiset `∑ x : S, Multiset.replicate (c x) x`. -/
def partitionRestrictedEquiv (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) (N : ℕ) :
    {p : Nat.Partition N // ∀ x ∈ p.parts, x ∈ S} ≃
      restrictedPartitions (fun x : S ↦ x.1) N where
  toFun p := ⟨fun x ↦ p.1.parts.count x.1, by
    rw [mem_restrictedPartitions_iff, Finset.sum_coe_sort S fun x ↦ p.1.parts.count x * x]
    have hsub : p.1.parts.toFinset ⊆ S := fun x hx ↦ p.2 x (Multiset.mem_toFinset.mp hx)
    have hsum : ∑ x ∈ S, p.1.parts.count x * x =
        ∑ x ∈ p.1.parts.toFinset, p.1.parts.count x * x := by
      refine (Finset.sum_subset hsub fun x _ hx ↦ ?_).symm
      rw [Multiset.count_eq_zero.mpr (by simpa using hx), zero_mul]
    rw [hsum]
    simpa [smul_eq_mul] using (Finset.sum_multiset_count p.1.parts).symm.trans p.1.parts_sum⟩
  invFun c := ⟨⟨∑ x : S, Multiset.replicate (c.1 x) x.1,
    fun {m} hm ↦ by
      obtain ⟨x, _, rfl⟩ := (mem_finset_sum_replicate_iff c.1).mp hm
      exact hS x.1 x.2,
    by
      have hsum : (∑ x : S, Multiset.replicate (c.1 x) x.1).sum =
          ∑ x : S, (Multiset.replicate (c.1 x) x.1).sum :=
        map_sum Multiset.sumAddMonoidHom _ _
      rw [hsum]
      have hrep : (∑ x : S, (Multiset.replicate (c.1 x) x.1).sum) = ∑ x : S, c.1 x * x.1 :=
        Finset.sum_congr rfl fun x _ ↦ by simp
      exact hrep.trans c.2⟩,
    fun m hm ↦ by
      obtain ⟨x, _, rfl⟩ := (mem_finset_sum_replicate_iff c.1).mp hm
      exact x.2⟩
  left_inv p := by
    refine Subtype.ext <| Nat.Partition.ext <| Multiset.ext.mpr fun m ↦ ?_
    change Multiset.count m (∑ x : S, Multiset.replicate (p.1.parts.count x.1) x.1) =
      p.1.parts.count m
    rw [Multiset.count_sum']
    simp_rw [Multiset.count_replicate]
    by_cases hm : m ∈ S
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro x _ hne
        have hval : x.1 ≠ m := fun h ↦ hne (Subtype.ext h)
        simp [hval]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · exact (Multiset.count_eq_zero.mpr fun hmp ↦ hm (p.2 m hmp)).symm
      · intro x _
        have hval : x.1 ≠ m := fun h ↦ hm (h ▸ x.2)
        simp [hval]
  right_inv c := by
    refine Subtype.ext <| funext fun y ↦ ?_
    change Multiset.count y.1 (∑ x : S, Multiset.replicate (c.1 x) x.1) = c.1 y
    rw [Multiset.count_sum']
    simp_rw [Multiset.count_replicate]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hne
      have hval : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
      simp [hval]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

@[simp, grind =]
theorem partitionRestrictedEquiv_apply (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) (N : ℕ)
    (p : {p : Nat.Partition N // ∀ x ∈ p.parts, x ∈ S}) (x : S) :
    (partitionRestrictedEquiv S hS N p).1 x = p.1.parts.count x.1 := by rfl

@[simp, grind =]
theorem partitionRestrictedEquiv_symm_apply_parts (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) (N : ℕ)
    (c : restrictedPartitions (fun x : S ↦ x.1) N) :
    ((partitionRestrictedEquiv S hS N).symm c).1.parts =
      ∑ x : S, Multiset.replicate (c.1 x) x.1 := by rfl

/-- Cardinality bridge between `{p : Nat.Partition N // ∀ x ∈ p.parts, x ∈ S}` and
`restrictedPartitionCount` on `S`. -/
theorem natCard_partition_restricted_eq (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) (N : ℕ) :
    Nat.card {p : Nat.Partition N // ∀ x ∈ p.parts, x ∈ S} =
      restrictedPartitionCount (fun x : S ↦ x.1) N :=
  Nat.card_congr (partitionRestrictedEquiv S hS N)

/-- `Finset.card` bridge between Mathlib's `Nat.Partition.restricted N (· ∈ S)` and
`restrictedPartitionCount` on `S`. -/
theorem card_partition_restricted_eq (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) (N : ℕ) :
    #(Nat.Partition.restricted N (· ∈ S)) = restrictedPartitionCount (fun x : S ↦ x.1) N := by
  rw [← natCard_partition_restricted_eq S hS N, Nat.card_eq_fintype_card,
    Nat.Partition.restricted]
  simp [Fintype.card_subtype]

/-- Canonical bridge to `Combinatorics.weightedPartitionCountOn`: for any finite set `S` of
positive integers, `restrictedPartitionCount (fun x : S ↦ x.1) N` equals the unit-weight
subset-restricted partition count `weightedPartitionCountOn (S : Set ℕ) (fun _ ↦ 1) N`. -/
theorem restrictedPartitionCount_eq_weightedPartitionCountOn (S : Finset ℕ)
    (hS : ∀ x ∈ S, 0 < x) (N : ℕ) :
    restrictedPartitionCount (fun x : S ↦ x.1) N =
      weightedPartitionCountOn (S : Set ℕ) (fun _ ↦ 1) N := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [← coeff_prod_ringInverse_one_sub_X_pow (R := ℤ) (fun x : S ↦ hS x.1 x.2) N,
    weightedPartitionCountOn_def, ← PowerSeries.coeff_weightedPartitionSeries ℤ]
  set M : ℕ := max N (S.sup id)
  rw [PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod _ (le_max_left N (S.sup id))]
  congr 1
  have hprod_eq :
      (∏ m ∈ Finset.range M,
        (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
          ((S : Set ℕ).indicator (fun _ ↦ 1) (m + 1)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) =
        ∏ m ∈ (Finset.range M).filter (fun m ↦ m + 1 ∈ S),
          Ring.inverse (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m + 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range M) (fun m ↦ m + 1 ∈ S)]
    have hnot :
        (∏ m ∈ (Finset.range M).filter (fun m ↦ ¬ m + 1 ∈ S),
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
            ((S : Set ℕ).indicator (fun _ ↦ 1) (m + 1)) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) = 1 := by
      refine Finset.prod_eq_one fun m hm ↦ ?_
      have hmem : m + 1 ∉ (S : Set ℕ) := by simpa using (Finset.mem_filter.mp hm).2
      rw [Set.indicator_of_notMem hmem, pow_zero, Units.val_one]
    rw [hnot, mul_one]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hmem : m + 1 ∈ (S : Set ℕ) := by simpa using (Finset.mem_filter.mp hm).2
    rw [Set.indicator_of_mem hmem, pow_one,
      ← Ring.inverse_unit (PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero),
      PowerSeries.val_oneSubXPowUnit]
  rw [hprod_eq, Finset.prod_coe_sort S fun x ↦ Ring.inverse (1 - (PowerSeries.X : ℤ⟦X⟧) ^ x)]
  refine Finset.prod_bij (fun x _ ↦ x - 1) ?_ ?_ ?_ ?_
  · intro x hx
    have hxpos : 0 < x := hS x hx
    have hxle : x ≤ M := (Finset.le_sup (f := id) hx).trans (le_max_right N (S.sup id))
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rwa [Nat.sub_add_cancel hxpos]⟩
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 := hS x₁ hx₁; have h2 := hS x₂ hx₂; omega
  · intro m hm
    rw [Finset.mem_filter] at hm
    exact ⟨m + 1, hm.2, Nat.add_sub_cancel m 1⟩
  · intro x hx
    rw [Nat.sub_add_cancel (hS x hx)]

/-! ### Schur's Quantitative Remainder Bound and Asymptotic Theorem -/

private lemma finset_gcd_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (w : ι → ℕ) :
    Finset.univ.gcd (w ∘ e) = Finset.univ.gcd w := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact Finset.dvd_gcd fun i _ ↦ by
      simpa using Finset.gcd_dvd (f := w ∘ e) (Finset.mem_univ (e.symm i))
  · exact Finset.dvd_gcd fun j _ ↦ Finset.gcd_dvd (f := w) (Finset.mem_univ (e j))

private lemma finset_gcd_snoc {r : ℕ} (w : Fin r → ℕ) (a : ℕ) :
    Finset.univ.gcd (Fin.snoc w a) = Nat.gcd (Finset.univ.gcd w) a := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd (Finset.dvd_gcd fun i _ ↦ ?_) ?_
    · simpa [Fin.snoc_castSucc] using
        Finset.gcd_dvd (f := Fin.snoc w a) (Finset.mem_univ i.castSucc)
    · simpa [Fin.snoc_last] using
        Finset.gcd_dvd (f := Fin.snoc w a) (Finset.mem_univ (Fin.last r))
  · refine Finset.dvd_gcd fun i _ ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Fin.snoc_last] using Nat.gcd_dvd_right (Finset.univ.gcd w) a
    · simp only [Fin.snoc_castSucc]
      exact (Nat.gcd_dvd_left (Finset.univ.gcd w) a).trans
        (Finset.gcd_dvd (f := w) (Finset.mem_univ j))

private lemma finset_gcd_pos {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) : 0 < Finset.univ.gcd w := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ i₀)) (hw i₀)

private lemma exists_modEq_mul_of_coprime {d' a : ℕ} (hd' : 0 < d')
    (hcop : Nat.Coprime d' a) (N : ℕ) :
    ∃ j₀ : ℕ, j₀ < d' ∧ (j₀ * a) % d' = N % d' := by
  have hd'_int : (0 : ℤ) < d' := Int.natCast_pos.mpr hd'
  let r : ℤ := ((N : ℤ) * Nat.gcdA a d') % (d' : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hd'_int.ne'
  have hr_lt : r < d' := Int.emod_lt_of_pos _ hd'_int
  refine ⟨r.toNat, by omega, ?_⟩
  have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have hbez : (a : ℤ) * Nat.gcdA a d' + (d' : ℤ) * Nat.gcdB a d' = 1 := by
    have h := Nat.gcd_eq_gcd_ab a d'
    rw [Nat.coprime_comm.mp hcop] at h
    exact_mod_cast h.symm
  have hmod_int : ((r.toNat : ℤ) * a) ≡ (N : ℤ) [ZMOD (d' : ℤ)] := by
    rw [hcast]
    have h1 : r ≡ (N : ℤ) * Nat.gcdA a d' [ZMOD (d' : ℤ)] := Int.mod_modEq _ _
    have h2 : r * a ≡ ((N : ℤ) * Nat.gcdA a d') * a [ZMOD (d' : ℤ)] := h1.mul_right a
    have h3 : ((N : ℤ) * Nat.gcdA a d') * a = (N : ℤ) - (d' : ℤ) * ((N : ℤ) * Nat.gcdB a d') := by
      linear_combination (N : ℤ) * hbez
    rw [h3] at h2
    refine h2.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨(N : ℤ) * Nat.gcdB a d', by ring⟩
  exact Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_mul] using hmod_int)

private lemma pow_sub_pow_bounds {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) {p : ℕ} (hp : 1 ≤ p) :
    h * u ^ (p - 1) ≤ ((u + h) ^ p - u ^ p) / (p : ℝ) ∧
      ((u + h) ^ p - u ^ p) / (p : ℝ) ≤ h * (u + h) ^ (p - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hgeom : (u + h) ^ p - u ^ p =
      h * ∑ j ∈ Finset.range p, (u + h) ^ j * u ^ (p - 1 - j) := by
    have h1 := geom_sum₂_mul (u + h) u p
    rw [add_sub_cancel_left] at h1
    rw [← h1, mul_comm]
  have hlow : (p : ℝ) * u ^ (p - 1) ≤ ∑ j ∈ Finset.range p, (u + h) ^ j * u ^ (p - 1 - j) := by
    calc (p : ℝ) * u ^ (p - 1)
        = ∑ _j ∈ Finset.range p, u ^ (p - 1) := by simp
      _ ≤ ∑ j ∈ Finset.range p, (u + h) ^ j * u ^ (p - 1 - j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjp : j ≤ p - 1 := by rw [Finset.mem_range] at hj; omega
          have hexp : j + (p - 1 - j) = p - 1 := by omega
          calc u ^ (p - 1) = u ^ j * u ^ (p - 1 - j) := by rw [← pow_add, hexp]
            _ ≤ (u + h) ^ j * u ^ (p - 1 - j) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ hu (le_add_of_nonneg_right hh) j) (pow_nonneg hu _)
  have hup : ∑ j ∈ Finset.range p, (u + h) ^ j * u ^ (p - 1 - j) ≤
      (p : ℝ) * (u + h) ^ (p - 1) := by
    calc ∑ j ∈ Finset.range p, (u + h) ^ j * u ^ (p - 1 - j)
        ≤ ∑ _j ∈ Finset.range p, (u + h) ^ (p - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjp : j ≤ p - 1 := by rw [Finset.mem_range] at hj; omega
          have hexp : j + (p - 1 - j) = p - 1 := by omega
          calc (u + h) ^ j * u ^ (p - 1 - j)
              ≤ (u + h) ^ j * (u + h) ^ (p - 1 - j) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hu (le_add_of_nonneg_right hh) _)
                  (pow_nonneg (add_nonneg hu hh) _)
            _ = (u + h) ^ (p - 1) := by rw [← pow_add, hexp]
      _ = (p : ℝ) * (u + h) ^ (p - 1) := by simp
  constructor
  · rw [le_div_iff₀ hp_pos, hgeom]
    nlinarith [mul_le_mul_of_nonneg_left hlow hh]
  · rw [div_le_iff₀ hp_pos, hgeom]
    nlinarith [mul_le_mul_of_nonneg_left hup hh]

private lemma abs_sum_arithmetic_prog_sub_div_le {r₀ h N : ℝ} {q p : ℕ}
    (hr₀_nonneg : 0 ≤ r₀) (hr₀_le : r₀ ≤ h) (hh : 0 ≤ h) (hp : 1 ≤ p)
    (hxq_le : r₀ + (q : ℝ) * h ≤ N) (hN_le : N ≤ r₀ + (q : ℝ) * h + h) :
    |(∑ s ∈ Finset.range (q + 1), h * (r₀ + (s : ℝ) * h) ^ (p - 1)) - N ^ p / (p : ℝ)| ≤
      2 * h * (N + h) ^ (p - 1) := by
  have hN_nonneg : 0 ≤ N :=
    (add_nonneg hr₀_nonneg (mul_nonneg (Nat.cast_nonneg q) hh)).trans hxq_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let x : ℕ → ℝ := fun s ↦ r₀ + (s : ℝ) * h
  have hx_nonneg : ∀ s, 0 ≤ x s := fun s ↦
    add_nonneg hr₀_nonneg (mul_nonneg (Nat.cast_nonneg s) hh)
  have hx_succ : ∀ s, x (s + 1) = x s + h := fun s ↦ by
    simp only [x, Nat.cast_add, Nat.cast_one]; ring
  have hxq_plus : x q + h ≤ N + h := by dsimp only [x]; linarith
  have hupper : (∑ s ∈ Finset.range (q + 1), h * (x s) ^ (p - 1)) - N ^ p / (p : ℝ) ≤
      2 * h * (N + h) ^ (p - 1) := by
    have hstep : ∀ s ∈ Finset.range (q + 1),
        h * (x s) ^ (p - 1) ≤ ((x (s + 1)) ^ p - (x s) ^ p) / (p : ℝ) := fun s _ ↦ by
      rw [hx_succ]; exact (pow_sub_pow_bounds (hx_nonneg s) hh hp).1
    have htele :
        (∑ s ∈ Finset.range (q + 1), (((x (s + 1)) ^ p - (x s) ^ p) / (p : ℝ))) =
          ((x (q + 1)) ^ p - (x 0) ^ p) / (p : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_range_sub (fun s ↦ (x s) ^ p) (q + 1)]
    have hsum_le : (∑ s ∈ Finset.range (q + 1), h * (x s) ^ (p - 1)) ≤ (N + h) ^ p / (p : ℝ) := by
      calc (∑ s ∈ Finset.range (q + 1), h * (x s) ^ (p - 1))
          ≤ ((x (q + 1)) ^ p - (x 0) ^ p) / (p : ℝ) :=
            (Finset.sum_le_sum hstep).trans_eq htele
        _ ≤ (x (q + 1)) ^ p / (p : ℝ) :=
            div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg (hx_nonneg 0) p)) hp_pos.le
        _ ≤ (N + h) ^ p / (p : ℝ) :=
            div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (hx_nonneg (q + 1)) (by rw [hx_succ]; exact hxq_plus) p) hp_pos.le
    have hdiff : (N + h) ^ p / (p : ℝ) - N ^ p / (p : ℝ) ≤ h * (N + h) ^ (p - 1) := by
      rw [← sub_div]; exact (pow_sub_pow_bounds hN_nonneg hh hp).2
    have hnonneg : 0 ≤ h * (N + h) ^ (p - 1) :=
      mul_nonneg hh (pow_nonneg (add_nonneg hN_nonneg hh) _)
    linarith
  have hlower : N ^ p / (p : ℝ) - (∑ s ∈ Finset.range (q + 1), h * (x s) ^ (p - 1)) ≤
      2 * h * (N + h) ^ (p - 1) := by
    have hstep : ∀ s ∈ Finset.range q,
        ((x (s + 1)) ^ p - (x s) ^ p) / (p : ℝ) ≤ h * (x (s + 1)) ^ (p - 1) := fun s _ ↦ by
      rw [hx_succ]; exact (pow_sub_pow_bounds (hx_nonneg s) hh hp).2
    have htele :
        (∑ s ∈ Finset.range q, (((x (s + 1)) ^ p - (x s) ^ p) / (p : ℝ))) =
          ((x q) ^ p - (x 0) ^ p) / (p : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_range_sub (fun s ↦ (x s) ^ p) q]
    have hsum_ge : ((x q) ^ p - (x 0) ^ p) / (p : ℝ) ≤
        ∑ s ∈ Finset.range (q + 1), h * (x s) ^ (p - 1) := by
      calc ((x q) ^ p - (x 0) ^ p) / (p : ℝ)
          ≤ ∑ s ∈ Finset.range q, h * (x (s + 1)) ^ (p - 1) :=
            htele.symm.trans_le (Finset.sum_le_sum hstep)
        _ ≤ (∑ s ∈ Finset.range q, h * (x (s + 1)) ^ (p - 1)) + h * (x 0) ^ (p - 1) :=
            le_add_of_nonneg_right (mul_nonneg hh (pow_nonneg (hx_nonneg 0) _))
        _ = ∑ s ∈ Finset.range (q + 1), h * (x s) ^ (p - 1) :=
            (Finset.sum_range_succ' (fun s ↦ h * (x s) ^ (p - 1)) q).symm
    have htail : (N ^ p - (x q) ^ p) / (p : ℝ) ≤ h * (N + h) ^ (p - 1) := by
      calc (N ^ p - (x q) ^ p) / (p : ℝ)
          ≤ ((x q + h) ^ p - (x q) ^ p) / (p : ℝ) :=
            div_le_div_of_nonneg_right
              (sub_le_sub_right (pow_le_pow_left₀ hN_nonneg hN_le p) _) hp_pos.le
        _ ≤ h * (x q + h) ^ (p - 1) := (pow_sub_pow_bounds (hx_nonneg q) hh hp).2
        _ ≤ h * (N + h) ^ (p - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (add_nonneg (hx_nonneg q) hh) hxq_plus _) hh
    have hhead : (x 0) ^ p / (p : ℝ) ≤ h * (N + h) ^ (p - 1) := by
      have hx0 : x 0 = r₀ := by simp [x]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hexp : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
      calc (x 0) ^ p / (p : ℝ)
          ≤ (x 0) ^ p := div_le_self (pow_nonneg (hx_nonneg 0) p) hp1
        _ ≤ h ^ p := by rw [hx0]; exact pow_le_pow_left₀ hr₀_nonneg hr₀_le p
        _ = h * h ^ (p - 1) := by conv_lhs => rw [hexp, pow_succ']
        _ ≤ h * (N + h) ^ (p - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh (le_add_of_nonneg_left hN_nonneg) _) hh
    have hsplit : N ^ p / (p : ℝ) - ((x q) ^ p - (x 0) ^ p) / (p : ℝ) =
        (N ^ p - (x q) ^ p) / (p : ℝ) + (x 0) ^ p / (p : ℝ) := by ring
    linarith
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Exact formula for a single positive weight on `Fin 1`: along multiples of `d = w 0`,
`restrictedPartitionCount w (d * m) = 1`. -/
theorem restrictedPartitionCount_fin_one_gcd_mul {w : Fin 1 → ℕ} (hw : ∀ i, 0 < w i) (m : ℕ) :
    restrictedPartitionCount w (Finset.univ.gcd w * m) = 1 := by
  have hgcd : Finset.univ.gcd w = w 0 := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.gcd_singleton]
    simp
  rw [hgcd, restrictedPartitionCount_fin_one (hw 0), ite_eq_left (dvd_mul_right (w 0) m)]

/-- Exact formula for any singleton index type `ι` (`Fintype.card ι = 1`): along multiples of
`d = Finset.univ.gcd w`, `restrictedPartitionCount w (d * m) = 1`. -/
theorem restrictedPartitionCount_gcd_mul_of_card_eq_one {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 1) {w : ι → ℕ} (hw : ∀ i, 0 < w i) (m : ℕ) :
    restrictedPartitionCount w (Finset.univ.gcd w * m) = 1 := by
  let e : Fin 1 ≃ ι := (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin ι).symm
  rw [← restrictedPartitionCount_comp_equiv e w, ← finset_gcd_comp_equiv e w]
  exact restrictedPartitionCount_fin_one_gcd_mul (fun i ↦ hw (e i)) m

private lemma dvd_sub_mul_iff_mod_eq {d' a j₀ N : ℕ} (hcop : Nat.Coprime d' a) (hj₀_lt : j₀ < d')
    (hj₀_mod : (j₀ * a) % d' = N % d') {j : ℕ} (hj_le : j * a ≤ N) :
    d' ∣ N - j * a ↔ j % d' = j₀ := by
  constructor
  · intro hdvd
    have hmod1 : (j * a) % d' = N % d' := by
      obtain ⟨t, ht⟩ := hdvd
      rw [show N = j * a + d' * t by omega, Nat.add_mul_mod_self_left]
    have hmod3 : j ≡ j₀ [MOD d'] :=
      Nat.ModEq.cancel_right_of_coprime hcop (hmod1.trans hj₀_mod.symm)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hj₀_lt] at hmod3
  · intro hmod
    have h1 : j ≡ j₀ [MOD d'] := by rw [Nat.ModEq, Nat.mod_eq_of_lt hj₀_lt]; exact hmod
    have h3 : (N - j * a) + j * a ≡ 0 + j * a [MOD d'] := by
      rw [Nat.sub_add_cancel hj_le, zero_add]
      exact ((h1.mul_right a).trans hj₀_mod).symm
    exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' (j * a) h3)

private lemma restrictedPartitionCount_snoc_eq_sum_arithProg {r : ℕ} {w' : Fin (r + 1) → ℕ}
    (hw' : ∀ i, 0 < w' i) {a : ℕ} (ha : 0 < a) (hcop : Nat.Coprime (Finset.univ.gcd w') a)
    {j₀ N : ℕ} (hj₀_lt : j₀ < Finset.univ.gcd w')
    (hj₀_mod : (j₀ * a) % Finset.univ.gcd w' = N % Finset.univ.gcd w')
    (hN_ge : j₀ * a ≤ N) :
    restrictedPartitionCount (Fin.snoc w' a) N =
      ∑ s ∈ Finset.range ((N - j₀ * a) / (Finset.univ.gcd w' * a) + 1),
        restrictedPartitionCount w'
          ((N - j₀ * a) % (Finset.univ.gcd w' * a) + s * (Finset.univ.gcd w' * a)) := by
  set d' : ℕ := Finset.univ.gcd w'
  have hd' : 0 < d' := finset_gcd_pos hw'
  set h : ℕ := d' * a
  have hh_pos : 0 < h := Nat.mul_pos hd' ha
  set q : ℕ := (N - j₀ * a) / h
  set r₀ : ℕ := (N - j₀ * a) % h
  have hdiv_mod : q * h + r₀ = N - j₀ * a := by
    have hdm := Nat.div_add_mod (N - j₀ * a) h
    rw [mul_comm] at hdm
    exact hdm
  rw [restrictedPartitionCount_snoc hw' ha N,
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (N / a + 1)) (fun j ↦ j % d' = j₀)]
  have hzero_rest :
      (∑ j ∈ (Finset.range (N / a + 1)).filter (fun j ↦ ¬ j % d' = j₀),
        restrictedPartitionCount w' (N - j * a)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hj_le : j * a ≤ N := (Nat.le_div_iff_mul_le ha).mp (Nat.lt_succ_iff.mp hj.1)
    exact restrictedPartitionCount_eq_zero_of_not_dvd
      (fun i ↦ Finset.gcd_dvd (Finset.mem_univ i))
      (by rw [dvd_sub_mul_iff_mod_eq hcop hj₀_lt hj₀_mod hj_le]; exact hj.2)
  rw [hzero_rest, add_zero]
  refine (Finset.sum_bij (fun s _ ↦ j₀ + (q - s) * d') ?_ ?_ ?_ ?_).symm
  · intro s hs
    have hsq : s ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le ha]
    refine ⟨?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₀_lt]⟩
    have hmul : (j₀ + (q - s) * d') * a = j₀ * a + (q - s) * h := by simp only [h]; ring
    have hle1 : (q - s) * h ≤ q * h := Nat.mul_le_mul_right h (Nat.sub_le q s)
    omega
  · intro s₁ hs₁ s₂ hs₂ heq
    have h1 : s₁ ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    have h2 : s₂ ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₂)
    have h4 : q - s₁ = q - s₂ := Nat.eq_of_mul_eq_mul_right hd' (Nat.add_left_cancel heq)
    omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hj_le : j * a ≤ N := (Nat.le_div_iff_mul_le ha).mp (Nat.lt_succ_iff.mp hj.1)
    set t : ℕ := j / d'
    have hj_eq : j = j₀ + t * d' := by
      have h1 : d' * t + j % d' = j := Nat.div_add_mod j d'
      rw [hj.2, mul_comm] at h1; omega
    have ht_le : t ≤ q := by
      rw [Nat.le_div_iff_mul_le hh_pos]
      have hmul : j₀ * a + t * h = j * a := by rw [hj_eq]; simp only [h]; ring
      omega
    refine ⟨q - t, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le q t)), ?_⟩
    rw [Nat.sub_sub_self ht_le, hj_eq]
  · intro s hs
    have hsq : s ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    congr 1
    have hmul : (j₀ + (q - s) * d') * a = j₀ * a + (q - s) * h := by simp only [h]; ring
    have hsplit : (q - s) * h + s * h = q * h := by rw [← Nat.add_mul, Nat.sub_add_cancel hsq]
    change r₀ + s * h = N - (j₀ + (q - s) * d') * a
    omega

private lemma restrictedPartitionCount_snoc_eq_zero_of_lt {r : ℕ} {w' : Fin (r + 1) → ℕ}
    (hw' : ∀ i, 0 < w' i) {a : ℕ} (ha : 0 < a) (hcop : Nat.Coprime (Finset.univ.gcd w') a)
    {j₀ N : ℕ} (hj₀_lt : j₀ < Finset.univ.gcd w')
    (hj₀_mod : (j₀ * a) % Finset.univ.gcd w' = N % Finset.univ.gcd w')
    (hN_small : N < j₀ * a) :
    restrictedPartitionCount (Fin.snoc w' a) N = 0 := by
  rw [restrictedPartitionCount_snoc hw' ha N]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j * a ≤ N :=
    (Nat.le_div_iff_mul_le ha).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hj_lt : j < j₀ := by nlinarith
  exact restrictedPartitionCount_eq_zero_of_not_dvd
    (fun i ↦ Finset.gcd_dvd (Finset.mem_univ i))
    (by rw [dvd_sub_mul_iff_mod_eq hcop hj₀_lt hj₀_mod hj_le,
          Nat.mod_eq_of_lt (hj_lt.trans hj₀_lt)]; exact hj_lt.ne)

private lemma abs_sub_main_term_le_of_small {k h N : ℕ} {P B' : ℝ}
    (hP_pos : 0 < P) (hB'_nonneg : 0 ≤ B') (hN_lt : N < h) :
    |(0 : ℝ) - (1 / P) * ((N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))| ≤
      (B' + 2 * (h : ℝ) ^ (k + 1) / (P * (k.factorial : ℝ))) * ((N : ℝ) + 1) ^ k := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hN_lt_h : (N : ℝ) ≤ (h : ℝ) := by exact_mod_cast hN_lt.le
  have hfac_le : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hC_nonneg : 0 ≤ 2 * (h : ℝ) ^ (k + 1) / (P * (k.factorial : ℝ)) := by positivity
  rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  have hbound1 :
      (1 / P) * ((N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) ≤
        2 * (h : ℝ) ^ (k + 1) / (P * (k.factorial : ℝ)) := by
    calc (1 / P) * ((N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))
        = (N : ℝ) ^ (k + 1) / (P * ((k + 1).factorial : ℝ)) := by ring
      _ ≤ (h : ℝ) ^ (k + 1) / (P * (k.factorial : ℝ)) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_lt_h _)
            (mul_pos hP_pos hfac_pos) (mul_le_mul_of_nonneg_left hfac_le hP_pos.le)
      _ ≤ 2 * (h : ℝ) ^ (k + 1) / (P * (k.factorial : ℝ)) := by
          have hq : 0 ≤ (h : ℝ) ^ (k + 1) / (P * (k.factorial : ℝ)) := by positivity
          have h2 : 2 * (h : ℝ) ^ (k + 1) / (P * (k.factorial : ℝ)) =
              2 * ((h : ℝ) ^ (k + 1) / (P * (k.factorial : ℝ))) := by ring
          linarith
  exact (hbound1.trans (le_add_of_nonneg_left hB'_nonneg)).trans
    (le_mul_of_one_le_right (add_nonneg hB'_nonneg hC_nonneg)
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])))

private lemma exists_nonneg_abs_restrictedPartitionCount_sub_le_fin_coprime
    {k : ℕ}
    (ih : ∀ (w' : Fin (k + 1) → ℕ), (∀ i, 0 < w' i) →
      ∃ B' : ℝ, 0 ≤ B' ∧ ∀ m : ℕ,
        |(restrictedPartitionCount w' (Finset.univ.gcd w' * m) : ℝ) -
          ((Finset.univ.gcd w' : ℕ) : ℝ) / (∏ i : Fin (k + 1), (w' i : ℝ)) *
            ((((Finset.univ.gcd w' : ℕ) : ℝ) * (m : ℝ)) ^ k / (k.factorial : ℝ))| ≤
          B' * ((((Finset.univ.gcd w' : ℕ) : ℝ) * (m : ℝ)) + 1) ^ (k - 1))
    {w : Fin (k + 2) → ℕ} (hw : ∀ i, 0 < w i) (hgcd : Finset.univ.gcd w = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ,
      |(restrictedPartitionCount w N : ℝ) -
        (1 / ∏ i : Fin (k + 2), (w i : ℝ)) *
          ((N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))| ≤
        B * ((N : ℝ) + 1) ^ k := by
  let w' : Fin (k + 1) → ℕ := Fin.init w
  let a : ℕ := w (Fin.last (k + 1))
  have hw' : ∀ i, 0 < w' i := fun i ↦ hw i.castSucc
  have ha : 0 < a := hw (Fin.last (k + 1))
  let d' : ℕ := Finset.univ.gcd w'
  have hd' : 0 < d' := finset_gcd_pos hw'
  have hsnoc_w : Fin.snoc w' a = w := Fin.snoc_init_self w
  have hcop : Nat.Coprime d' a := by
    change Nat.gcd d' a = 1; rw [← finset_gcd_snoc w' a, hsnoc_w, hgcd]
  obtain ⟨B', hB'_nonneg, hB'⟩ := ih w' hw'
  let P' : ℝ := ∏ i : Fin (k + 1), (w' i : ℝ)
  let P : ℝ := ∏ i : Fin (k + 2), (w i : ℝ)
  have hP'_pos : 0 < P' := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hw' i)
  have hP_eq : P = P' * (a : ℝ) := by simp only [P, P', w', a, Fin.prod_univ_castSucc]; rfl
  have hP_pos : 0 < P := hP_eq ▸ mul_pos hP'_pos (Nat.cast_pos.mpr ha)
  let h : ℕ := d' * a
  have hh_pos : 0 < h := Nat.mul_pos hd' ha
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  let C : ℝ := 2 * (h : ℝ) ^ (k + 1) / (P * (k.factorial : ℝ))
  refine ⟨B' + C, add_nonneg hB'_nonneg (div_nonneg (by positivity) (mul_pos hP_pos hfac_pos).le),
    fun N ↦ ?_⟩
  obtain ⟨j₀, hj₀_lt, hj₀_mod⟩ := exists_modEq_mul_of_coprime hd' hcop N
  by_cases hN_small : N < j₀ * a
  · have hzero : restrictedPartitionCount w N = 0 :=
      hsnoc_w ▸ restrictedPartitionCount_snoc_eq_zero_of_lt hw' ha hcop hj₀_lt hj₀_mod hN_small
    rw [hzero, Nat.cast_zero]
    exact abs_sub_main_term_le_of_small hP_pos hB'_nonneg
      (hN_small.trans (Nat.mul_lt_mul_of_pos_right hj₀_lt ha))
  · push Not at hN_small
    set q : ℕ := (N - j₀ * a) / h
    set r₀ : ℕ := (N - j₀ * a) % h
    have hdiv_mod : q * h + r₀ = N - j₀ * a := by
      simpa [mul_comm] using Nat.div_add_mod (N - j₀ * a) h
    have hr₀_lt : r₀ < h := Nat.mod_lt _ hh_pos
    have hd'_dvd_r₀ : d' ∣ r₀ := by
      have hd1 : d' ∣ N - j₀ * a :=
        (dvd_sub_mul_iff_mod_eq hcop hj₀_lt hj₀_mod hN_small).mpr (Nat.mod_eq_of_lt hj₀_lt)
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right d' a) q)).mp
        (hdiv_mod.symm ▸ hd1)
    have hsum_reindex : restrictedPartitionCount w N =
        ∑ s ∈ Finset.range (q + 1), restrictedPartitionCount w' (r₀ + s * h) :=
      hsnoc_w ▸ restrictedPartitionCount_snoc_eq_sum_arithProg hw' ha hcop hj₀_lt hj₀_mod hN_small
    let x : ℕ → ℕ := fun s ↦ r₀ + s * h
    have hx_dvd : ∀ s, d' ∣ x s := fun s ↦
      dvd_add hd'_dvd_r₀ (dvd_mul_of_dvd_right (dvd_mul_right d' a) s)
    have hcoeff_eq : (d' : ℝ) / P' = (h : ℝ) / P := by
      rw [hP_eq]
      have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      have hh_cast : (h : ℝ) = (d' : ℝ) * (a : ℝ) := by simp [h]
      rw [hh_cast]; field_simp
    have hterm_eq : ∀ s : ℕ,
        (d' : ℝ) / P' * ((x s : ℝ) ^ k / (k.factorial : ℝ)) =
          (1 / (P * (k.factorial : ℝ))) * ((h : ℝ) * ((r₀ : ℝ) + (s : ℝ) * (h : ℝ)) ^ k) := by
      intro s; rw [hcoeff_eq, show (x s : ℝ) = (r₀ : ℝ) + (s : ℝ) * (h : ℝ) by simp [x]]; ring
    have hmain_eq :
        (1 / P) * ((N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
          (1 / (P * (k.factorial : ℝ))) * ((N : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; ring
    let E₁ : ℝ := ∑ s ∈ Finset.range (q + 1),
      ((restrictedPartitionCount w' (x s) : ℝ) -
        (d' : ℝ) / P' * ((x s : ℝ) ^ k / (k.factorial : ℝ)))
    let E₂ : ℝ := (1 / (P * (k.factorial : ℝ))) *
      ((∑ s ∈ Finset.range (q + 1), (h : ℝ) * ((r₀ : ℝ) + (s : ℝ) * (h : ℝ)) ^ k) -
        (N : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
    have hdecomp :
        (restrictedPartitionCount w N : ℝ) -
          (1 / P) * ((N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) = E₁ + E₂ := by
      rw [hsum_reindex, Nat.cast_sum, hmain_eq]
      simp only [E₁, E₂, Finset.sum_sub_distrib, hterm_eq, ← Finset.mul_sum]; ring
    have hE₁ : |E₁| ≤ B' * ((N : ℝ) + 1) ^ k := by
      cases k with
      | zero =>
        have hE₁_zero : E₁ = 0 := Finset.sum_eq_zero fun s _ ↦ by
          obtain ⟨m, hm⟩ := hx_dvd s
          have hcnt : restrictedPartitionCount w' (x s) = 1 :=
            hm ▸ restrictedPartitionCount_fin_one_gcd_mul hw' m
          have hP'1 : P' = (d' : ℝ) := by simp [P', d', Finset.univ_unique, Fin.default_eq_zero]
          rw [hcnt, hP'1, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
            div_self (Nat.cast_ne_zero.mpr hd'.ne'), mul_one, sub_self]
        rw [hE₁_zero, abs_zero]; exact mul_nonneg hB'_nonneg (by positivity)
      | succ k' =>
        have hterm_le : ∀ s ∈ Finset.range (q + 1),
            |(restrictedPartitionCount w' (x s) : ℝ) -
              (d' : ℝ) / P' * ((x s : ℝ) ^ (k' + 1) / ((k' + 1).factorial : ℝ))| ≤
              B' * ((N : ℝ) + 1) ^ k' := fun s hs ↦ by
          have hsq : s ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          obtain ⟨m, hm⟩ := hx_dvd s
          have hxs_le : (x s : ℝ) ≤ (N : ℝ) := by
            have h1 : s * h ≤ q * h := Nat.mul_le_mul_right h hsq
            exact_mod_cast (show r₀ + s * h ≤ N by omega)
          have hih := hB' m
          change |(restrictedPartitionCount w' (d' * m) : ℝ) -
            (d' : ℝ) / P' * (((d' : ℝ) * (m : ℝ)) ^ (k' + 1) / ((k' + 1).factorial : ℝ))| ≤
            B' * (((d' : ℝ) * (m : ℝ)) + 1) ^ k' at hih
          calc |(restrictedPartitionCount w' (x s) : ℝ) -
                (d' : ℝ) / P' * ((x s : ℝ) ^ (k' + 1) / ((k' + 1).factorial : ℝ))|
              ≤ B' * ((x s : ℝ) + 1) ^ k' := by rw [hm, Nat.cast_mul]; exact hih
            _ ≤ B' * ((N : ℝ) + 1) ^ k' :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) (by linarith) k') hB'_nonneg
        have hq_le : (q : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Nat.div_le_self (N - j₀ * a) h).trans (Nat.sub_le N (j₀ * a))
        calc |E₁|
            ≤ ∑ s ∈ Finset.range (q + 1),
                |(restrictedPartitionCount w' (x s) : ℝ) -
                  (d' : ℝ) / P' * ((x s : ℝ) ^ (k' + 1) / ((k' + 1).factorial : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _s ∈ Finset.range (q + 1), B' * ((N : ℝ) + 1) ^ k' := Finset.sum_le_sum hterm_le
          _ = ((q : ℝ) + 1) * (B' * ((N : ℝ) + 1) ^ k') := by simp
          _ ≤ ((N : ℝ) + 1) * (B' * ((N : ℝ) + 1) ^ k') :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB'_nonneg (by positivity))
          _ = B' * ((N : ℝ) + 1) ^ (k' + 1) := by rw [pow_succ']; ring
    have hE₂ : |E₂| ≤ C * ((N : ℝ) + 1) ^ k := by
      have hxq_le : (r₀ : ℝ) + (q : ℝ) * (h : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show r₀ + q * h ≤ N by omega)
      have hN_le : (N : ℝ) ≤ (r₀ : ℝ) + (q : ℝ) * (h : ℝ) + (h : ℝ) := by
        have hj_lt_h : j₀ * a < h := Nat.mul_lt_mul_of_pos_right hj₀_lt ha
        exact_mod_cast (show N ≤ r₀ + q * h + h by omega)
      have hprog := abs_sum_arithmetic_prog_sub_div_le (p := k + 1)
        (Nat.cast_nonneg r₀) (by exact_mod_cast hr₀_lt.le) (Nat.cast_nonneg h) (Nat.succ_pos k)
        hxq_le hN_le
      have hNh_le : (N : ℝ) + (h : ℝ) ≤ (h : ℝ) * ((N : ℝ) + 1) := by
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hpow_le : ((N : ℝ) + (h : ℝ)) ^ k ≤ (h : ℝ) ^ k * ((N : ℝ) + 1) ^ k :=
        (pow_le_pow_left₀ (by positivity) hNh_le k).trans_eq (mul_pow _ _ _)
      simp only [E₂, abs_mul, abs_of_pos (div_pos one_pos (mul_pos hP_pos hfac_pos))]
      calc (1 / (P * (k.factorial : ℝ))) *
            |(∑ s ∈ Finset.range (q + 1), (h : ℝ) * ((r₀ : ℝ) + (s : ℝ) * (h : ℝ)) ^ k) -
              (N : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)|
          ≤ (1 / (P * (k.factorial : ℝ))) * (2 * (h : ℝ) * ((N : ℝ) + (h : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left
              (by simpa only [Nat.add_sub_cancel] using hprog) (by positivity)
        _ ≤ (1 / (P * (k.factorial : ℝ))) *
              (2 * (h : ℝ) * ((h : ℝ) ^ k * ((N : ℝ) + 1) ^ k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              (by positivity)
        _ = C * ((N : ℝ) + 1) ^ k := by simp only [C, pow_succ']; ring
    rw [hdecomp]
    calc |E₁ + E₂| ≤ |E₁| + |E₂| := abs_add_le E₁ E₂
      _ ≤ B' * ((N : ℝ) + 1) ^ k + C * ((N : ℝ) + 1) ^ k := add_le_add hE₁ hE₂
      _ = (B' + C) * ((N : ℝ) + 1) ^ k := by ring

private lemma exists_nonneg_abs_restrictedPartitionCount_sub_le_fin :
    ∀ (r : ℕ) (w : Fin (r + 1) → ℕ), (∀ i, 0 < w i) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ,
        |(restrictedPartitionCount w (Finset.univ.gcd w * m) : ℝ) -
          ((Finset.univ.gcd w : ℕ) : ℝ) / (∏ i : Fin (r + 1), (w i : ℝ)) *
            ((((Finset.univ.gcd w : ℕ) : ℝ) * (m : ℝ)) ^ r / (r.factorial : ℝ))| ≤
          B * ((((Finset.univ.gcd w : ℕ) : ℝ) * (m : ℝ)) + 1) ^ (r - 1) := by
  intro r
  induction r with
  | zero =>
    intro w hw
    refine ⟨0, le_rfl, fun m ↦ ?_⟩
    have hcnt : restrictedPartitionCount w (Finset.univ.gcd w * m) = 1 :=
      restrictedPartitionCount_fin_one_gcd_mul hw m
    have hgcd : Finset.univ.gcd w = w 0 := by
      change (Finset.univ : Finset (Fin 1)).gcd w = w 0
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.gcd_singleton]
      simp
    have hprod : (∏ i : Fin 1, (w i : ℝ)) = (w 0 : ℝ) := by simp
    have hw0 : (w 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hw 0).ne'
    change |(restrictedPartitionCount w (Finset.univ.gcd w * m) : ℝ) -
      ((Finset.univ.gcd w : ℕ) : ℝ) / (∏ i : Fin 1, (w i : ℝ)) *
        ((((Finset.univ.gcd w : ℕ) : ℝ) * (m : ℝ)) ^ 0 / ((0 : ℕ).factorial : ℝ))| ≤
      0 * ((((Finset.univ.gcd w : ℕ) : ℝ) * (m : ℝ)) + 1) ^ (0 - 1)
    rw [hcnt, hgcd, hprod]
    simp [hw0]
  | succ k ih =>
    intro w hw
    let d : ℕ := Finset.univ.gcd w
    have hd : 0 < d := finset_gcd_pos hw
    let v : Fin (k + 2) → ℕ := fun i ↦ w i / d
    have hmul_v : ∀ i, d * v i = w i := fun i ↦
      Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
    have hv : ∀ i, 0 < v i := fun i ↦ by
      have h := hmul_v i; have hwi := hw i
      by_contra h0; push Not at h0
      rw [Nat.eq_zero_of_le_zero h0, mul_zero] at h; omega
    have hgcd_v : Finset.univ.gcd v = 1 :=
      Finset.gcd_div_eq_one (Finset.mem_univ (0 : Fin (k + 2))) (hw 0).ne'
    obtain ⟨B, hB_nonneg, hB⟩ :=
      exists_nonneg_abs_restrictedPartitionCount_sub_le_fin_coprime ih hv hgcd_v
    refine ⟨B, hB_nonneg, fun m ↦ ?_⟩
    have hcnt : restrictedPartitionCount w (d * m) = restrictedPartitionCount v m := by
      have hw_eq : w = fun i ↦ d * v i := funext fun i ↦ (hmul_v i).symm
      conv_lhs => rw [hw_eq]
      exact restrictedPartitionCount_mul_left hd v m
    have hprod_w : (∏ i : Fin (k + 2), (w i : ℝ)) =
        (d : ℝ) ^ (k + 2) * ∏ i : Fin (k + 2), (v i : ℝ) := by
      calc (∏ i : Fin (k + 2), (w i : ℝ))
          = ∏ i : Fin (k + 2), ((d : ℝ) * (v i : ℝ)) :=
            Finset.prod_congr rfl fun i _ ↦ by exact_mod_cast (hmul_v i).symm
        _ = (∏ _i : Fin (k + 2), (d : ℝ)) * ∏ i : Fin (k + 2), (v i : ℝ) :=
            Finset.prod_mul_distrib
        _ = (d : ℝ) ^ (k + 2) * ∏ i : Fin (k + 2), (v i : ℝ) := by simp
    have hmain :
        (d : ℝ) / (∏ i : Fin (k + 2), (w i : ℝ)) *
          (((d : ℝ) * (m : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        (1 / ∏ i : Fin (k + 2), (v i : ℝ)) *
          ((m : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      rw [hprod_w, mul_pow, pow_succ']; field_simp
    have hm_le : (m : ℝ) + 1 ≤ (d : ℝ) * (m : ℝ) + 1 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    calc |(restrictedPartitionCount w (d * m) : ℝ) -
          (d : ℝ) / (∏ i : Fin (k + 2), (w i : ℝ)) *
            (((d : ℝ) * (m : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ))|
        = |(restrictedPartitionCount v m : ℝ) -
          (1 / ∏ i : Fin (k + 2), (v i : ℝ)) *
            ((m : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))| := by rw [hcnt, hmain]
      _ ≤ B * ((m : ℝ) + 1) ^ k := hB m
      _ ≤ B * ((d : ℝ) * (m : ℝ) + 1) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm_le k) hB_nonneg

/-- **Schur's quantitative remainder bound** for restricted integer partitions: for any finite
index type `ι` of cardinality `r ≥ 2` and positive weights `w : ι → ℕ` with `d = Finset.univ.gcd w`,
there exists a uniform constant `B : ℝ` such that along all multiples `d * m`,
`|p_w(d m) - (d / ∏ w_i) * ((d m)^(r - 1) / (r - 1)!) | ≤ B * (d m + 1)^(r - 2)`. -/
theorem exists_abs_restrictedPartitionCount_sub_le {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {w : ι → ℕ} (hw : ∀ i, 0 < w i) :
    ∃ B : ℝ, ∀ m : ℕ,
      |(restrictedPartitionCount w (Finset.univ.gcd w * m) : ℝ) -
        ((Finset.univ.gcd w : ℕ) : ℝ) / (∏ i : ι, (w i : ℝ)) *
          ((((Finset.univ.gcd w : ℕ) : ℝ) * (m : ℝ)) ^ (Fintype.card ι - 1) /
            ((Fintype.card ι - 1).factorial : ℝ))| ≤
        B * ((((Finset.univ.gcd w : ℕ) : ℝ) * (m : ℝ)) + 1) ^ (Fintype.card ι - 2) := by
  set r : ℕ := Fintype.card ι - 1
  have hr_eq : r + 1 = Fintype.card ι := Nat.sub_add_cancel (by omega)
  let e : Fin (r + 1) ≃ ι := (Fin.castOrderIso hr_eq).toEquiv.trans (Fintype.equivFin ι).symm
  obtain ⟨B, _, hB⟩ :=
    exists_nonneg_abs_restrictedPartitionCount_sub_le_fin r (w ∘ e) (fun i ↦ hw (e i))
  refine ⟨B, fun m ↦ ?_⟩
  have hgcd : Finset.univ.gcd (w ∘ e) = Finset.univ.gcd w := finset_gcd_comp_equiv e w
  have hprod : (∏ i : Fin (r + 1), ((w ∘ e) i : ℝ)) = ∏ i : ι, (w i : ℝ) :=
    Fintype.prod_equiv e (fun j ↦ ((w ∘ e) j : ℝ)) (fun i ↦ (w i : ℝ)) fun _ ↦ rfl
  have hcnt : restrictedPartitionCount (w ∘ e) (Finset.univ.gcd w * m) =
      restrictedPartitionCount w (Finset.univ.gcd w * m) :=
    restrictedPartitionCount_comp_equiv e w _
  have hsub2 : r - 1 = Fintype.card ι - 2 := by omega
  simpa only [hgcd, hprod, hcnt, hsub2] using hB m

/-- **Schur's asymptotic theorem** for restricted integer partitions (Flajolet–Sedgewick,
*Analytic Combinatorics*, IV.1, p. 258): for any nonempty finite index type `ι` and coprime
positive weights `w : ι → ℕ` (`Finset.univ.gcd w = 1`),
`restrictedPartitionCount w N ~ (1 / ∏ i, w i) * (N ^ (|ι| - 1) / (|ι| - 1)!)` as `N → ∞`. -/
theorem isEquivalent_restrictedPartitionCount {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (hgcd : Finset.univ.gcd w = 1) :
    (fun N : ℕ ↦ (restrictedPartitionCount w N : ℝ)) ~[Filter.atTop]
      (fun N : ℕ ↦ (1 / ∏ i : ι, (w i : ℝ)) *
        ((N : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ))) := by
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  rcases eq_or_lt_of_le hcard_pos with h1 | h2
  · have hcard1 : Fintype.card ι = 1 := h1.symm
    have huniq : Unique ι := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp hcard1)
    have hprod1 : (∏ i : ι, (w i : ℝ)) = 1 := by
      have hw1 : w default = 1 := by
        have h := hgcd
        rw [Finset.univ_unique, Finset.gcd_singleton] at h
        simpa using h
      rw [Finset.univ_unique, Finset.prod_singleton, hw1, Nat.cast_one]
    have hconst : ∀ N : ℕ,
        (restrictedPartitionCount w N : ℝ) =
          (1 / ∏ i : ι, (w i : ℝ)) *
            ((N : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ)) := by
      intro N
      have hcnt := restrictedPartitionCount_gcd_mul_of_card_eq_one hcard1 hw N
      rw [hgcd, one_mul] at hcnt
      rw [hcnt, hprod1, hcard1]; simp
    simp_rw [hconst]
    exact IsEquivalent.refl
  · obtain ⟨B, hB⟩ := exists_abs_restrictedPartitionCount_sub_le (by omega : 2 ≤ Fintype.card ι) hw
    set r : ℕ := Fintype.card ι
    set c : ℝ := (1 / ∏ i : ι, (w i : ℝ)) / ((r - 1).factorial : ℝ)
    have hc_pos : 0 < c :=
      div_pos (div_pos one_pos (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hw i)))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hsub_tendsto :
        Tendsto (fun N : ℕ ↦
          (restrictedPartitionCount w N : ℝ) /
            ((1 / ∏ i : ι, (w i : ℝ)) * ((N : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ))) - 1)
          atTop (𝓝 0) := by
      have hbound_tendsto :
          Tendsto (fun N : ℕ ↦ (|B| / c) * ((1 + (N : ℝ)⁻¹) ^ (r - 2) * (N : ℝ)⁻¹))
            atTop (𝓝 0) := by
        have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)⁻¹) ^ (r - 2)) atTop (𝓝 ((1 + 0) ^ (r - 2))) :=
          (tendsto_const_nhds.add hinv).pow (r - 2)
        simpa using tendsto_const_nhds.mul (h1.mul hinv)
      refine squeeze_zero_norm' ?_ hbound_tendsto
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hden_eq :
          (1 / ∏ i : ι, (w i : ℝ)) * ((N : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) =
            c * (N : ℝ) ^ (r - 1) := by simp only [c]; ring
      have hden_pos : 0 < c * (N : ℝ) ^ (r - 1) := mul_pos hc_pos (pow_pos hN_pos _)
      rw [Real.norm_eq_abs, hden_eq, div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos]
      have hBN := hB N
      simp only [hgcd, one_mul, Nat.cast_one] at hBN
      rw [hden_eq] at hBN
      have hpow_split : (N : ℝ) ^ (r - 1) = (N : ℝ) ^ (r - 2) * (N : ℝ) := by
        rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
      calc |(restrictedPartitionCount w N : ℝ) - c * (N : ℝ) ^ (r - 1)| / (c * (N : ℝ) ^ (r - 1))
          ≤ (B * ((N : ℝ) + 1) ^ (r - 2)) / (c * (N : ℝ) ^ (r - 1)) :=
            div_le_div_of_nonneg_right hBN hden_pos.le
        _ ≤ (|B| * ((N : ℝ) + 1) ^ (r - 2)) / (c * (N : ℝ) ^ (r - 1)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)) hden_pos.le
        _ = (|B| / c) * ((1 + (N : ℝ)⁻¹) ^ (r - 2) * (N : ℝ)⁻¹) := by
            rw [hpow_split]
            have hadd : ((N : ℝ) + 1) / (N : ℝ) = 1 + (N : ℝ)⁻¹ := by
              rw [add_div, div_self hN_pos.ne', one_div]
            rw [← hadd, div_pow]
            field_simp [hc_pos.ne', hN_pos.ne']
    simpa [Pi.div_def] using hsub_tendsto.add_const 1

/-- General-gcd version of Schur's asymptotic theorem along multiples of `d = Finset.univ.gcd w`:
`p_w(d m) ~ (d / ∏ w_i) * ((d m) ^ (|ι| - 1) / (|ι| - 1)!)` as `m → ∞`. -/
theorem isEquivalent_restrictedPartitionCount_gcd_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) :
    (fun m : ℕ ↦ (restrictedPartitionCount w (Finset.univ.gcd w * m) : ℝ)) ~[Filter.atTop]
      (fun m : ℕ ↦ ((Finset.univ.gcd w : ℕ) : ℝ) / (∏ i : ι, (w i : ℝ)) *
        ((((Finset.univ.gcd w : ℕ) : ℝ) * (m : ℝ)) ^ (Fintype.card ι - 1) /
          ((Fintype.card ι - 1).factorial : ℝ))) := by
  set d : ℕ := Finset.univ.gcd w
  have hd : 0 < d := finset_gcd_pos hw
  let v : ι → ℕ := fun i ↦ w i / d
  have hmul_v : ∀ i, d * v i = w i := fun i ↦
    Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hv : ∀ i, 0 < v i := fun i ↦ by
    have h := hmul_v i; have hwi := hw i
    by_contra h0; push Not at h0
    rw [Nat.eq_zero_of_le_zero h0, mul_zero] at h; omega
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hgcd_v : Finset.univ.gcd v = 1 :=
    Finset.gcd_div_eq_one (Finset.mem_univ i₀) (hw i₀).ne'
  have heq := isEquivalent_restrictedPartitionCount hv hgcd_v
  have hleft : ∀ m : ℕ,
      (restrictedPartitionCount w (d * m) : ℝ) = (restrictedPartitionCount v m : ℝ) := fun m ↦ by
    have hw_eq : w = fun i ↦ d * v i := funext fun i ↦ (hmul_v i).symm
    conv_lhs => rw [hw_eq]
    rw [restrictedPartitionCount_mul_left hd v m]
  have hright : ∀ m : ℕ,
      (1 / ∏ i : ι, (v i : ℝ)) *
        ((m : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ)) =
      (d : ℝ) / (∏ i : ι, (w i : ℝ)) *
        (((d : ℝ) * (m : ℝ)) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ)) := by
    intro m
    have hprod_w : (∏ i : ι, (w i : ℝ)) =
        (d : ℝ) ^ Fintype.card ι * ∏ i : ι, (v i : ℝ) := by
      calc (∏ i : ι, (w i : ℝ))
          = ∏ i : ι, ((d : ℝ) * (v i : ℝ)) :=
            Finset.prod_congr rfl fun i _ ↦ by exact_mod_cast (hmul_v i).symm
        _ = (∏ _i : ι, (d : ℝ)) * ∏ i : ι, (v i : ℝ) := Finset.prod_mul_distrib
        _ = (d : ℝ) ^ Fintype.card ι * ∏ i : ι, (v i : ℝ) := by simp
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hpow_d : (d : ℝ) ^ Fintype.card ι = (d : ℝ) * (d : ℝ) ^ (Fintype.card ι - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel Fintype.card_pos, pow_succ']
    rw [hprod_w, hpow_d, mul_pow]; field_simp
  simp_rw [hleft, ← hright]
  exact heq

/-- **Shifted Schur asymptotic theorem**: for any fixed shift `c : ℕ` and coprime positive weights
`w : ι → ℕ`, the shifted count `restrictedPartitionCount w (N - c)` has the exact same leading
asymptotic as `restrictedPartitionCount w N`. -/
theorem isEquivalent_restrictedPartitionCount_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℕ} (hw : ∀ i, 0 < w i) (hgcd : Finset.univ.gcd w = 1) (c : ℕ) :
    (fun N : ℕ ↦ (restrictedPartitionCount w (N - c) : ℝ)) ~[Filter.atTop]
      (fun N : ℕ ↦ (1 / ∏ i : ι, (w i : ℝ)) *
        ((N : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ))) := by
  have hsub_atTop : Tendsto (fun N : ℕ ↦ N - c) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + c, fun n hn ↦ by omega⟩
  have hcomp := (isEquivalent_restrictedPartitionCount hw hgcd).comp_tendsto hsub_atTop
  have hshift_nat : (fun N : ℕ ↦ ((N - c : ℕ) : ℝ)) ~[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hlim : Tendsto (fun N : ℕ ↦ 1 - (c : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max c 1)] with N hN
    have hcN : c ≤ N := (le_max_left c 1).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr ((le_max_right c 1).trans hN)
    rw [Pi.div_apply, Nat.cast_sub hcN, sub_div, div_self hNpos.ne', div_eq_mul_inv]
  have hpow : (fun N : ℕ ↦ ((N - c : ℕ) : ℝ) ^ (Fintype.card ι - 1)) ~[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (Fintype.card ι - 1)) :=
    hshift_nat.pow (Fintype.card ι - 1)
  have hrhs :
      (fun N : ℕ ↦ (1 / ∏ i : ι, (w i : ℝ)) *
        (((N - c : ℕ) : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ)))
      ~[Filter.atTop]
      (fun N : ℕ ↦ (1 / ∏ i : ι, (w i : ℝ)) *
        ((N : ℝ) ^ (Fintype.card ι - 1) / ((Fintype.card ι - 1).factorial : ℝ))) :=
    IsEquivalent.refl.mul (hpow.div IsEquivalent.refl)
  exact hcomp.trans hrhs

private lemma finset_gcd_coe_sort (S : Finset ℕ) :
    Finset.univ.gcd (fun x : S ↦ x.1) = S.gcd id := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact Finset.dvd_gcd fun x hx ↦
      Finset.gcd_dvd (f := fun y : S ↦ y.1) (Finset.mem_univ (⟨x, hx⟩ : S))
  · exact Finset.dvd_gcd fun x _ ↦ Finset.gcd_dvd (f := id) x.2

/-- **Schur's asymptotic theorem for `Nat.Partition` (`Nat.card` form)**: for any nonempty finite
set `S : Finset ℕ` of positive integers with `S.gcd id = 1`, the number of integer partitions of
`N` with all parts in `S` satisfies
`Nat.card {p : Nat.Partition N // ∀ x ∈ p.parts, x ∈ S} ~`
`(1 / ∏ x ∈ S, x) * (N ^ (#S - 1) / (#S - 1)!)`. -/
theorem isEquivalent_natCard_partition_restricted {S : Finset ℕ} (hSne : S.Nonempty)
    (hS : ∀ x ∈ S, 0 < x) (hgcd : S.gcd id = 1) :
    (fun N : ℕ ↦ (Nat.card {p : Nat.Partition N // ∀ x ∈ p.parts, x ∈ S} : ℝ)) ~[Filter.atTop]
      (fun N : ℕ ↦ (1 / ∏ x ∈ S, (x : ℝ)) *
        ((N : ℝ) ^ (S.card - 1) / ((S.card - 1).factorial : ℝ))) := by
  have _ : Nonempty S := hSne.coe_sort
  have hbase := isEquivalent_restrictedPartitionCount (ι := S) (w := fun x : S ↦ x.1)
    (fun x ↦ hS x.1 x.2) (by rw [finset_gcd_coe_sort, hgcd])
  have hprod : (∏ x : S, (x.1 : ℝ)) = ∏ x ∈ S, (x : ℝ) := Finset.prod_coe_sort S fun x ↦ (x : ℝ)
  simp_rw [natCard_partition_restricted_eq S hS]
  simpa only [hprod, Fintype.card_coe] using hbase

/-- **Schur's asymptotic theorem for `Nat.Partition.restricted` (`Finset.card` form)**: for any
nonempty finite set `S : Finset ℕ` of positive integers with `S.gcd id = 1`,
`#(Nat.Partition.restricted N (· ∈ S)) ~ (1 / ∏ x ∈ S, x) * (N ^ (#S - 1) / (#S - 1)!)`. -/
theorem isEquivalent_card_partition_restricted {S : Finset ℕ} (hSne : S.Nonempty)
    (hS : ∀ x ∈ S, 0 < x) (hgcd : S.gcd id = 1) :
    (fun N : ℕ ↦ (#(Nat.Partition.restricted N (· ∈ S)) : ℝ)) ~[Filter.atTop]
      (fun N : ℕ ↦ (1 / ∏ x ∈ S, (x : ℝ)) *
        ((N : ℝ) ^ (S.card - 1) / ((S.card - 1).factorial : ℝ))) := by
  simp_rw [card_partition_restricted_eq S hS, ← natCard_partition_restricted_eq S hS]
  exact isEquivalent_natCard_partition_restricted hSne hS hgcd

/-- **Schur's asymptotic theorem for `weightedPartitionCountOn`**: for any nonempty finite set
`S : Finset ℕ` of positive integers with `S.gcd id = 1`, `weightedPartitionCountOn (S : Set ℕ)
(fun _ ↦ 1) N` is asymptotically equivalent to `(1 / ∏ x ∈ S, x) * (N ^ (#S - 1) / (#S - 1)!)`. -/
theorem isEquivalent_weightedPartitionCountOn_const_one {S : Finset ℕ} (hSne : S.Nonempty)
    (hS : ∀ x ∈ S, 0 < x) (hgcd : S.gcd id = 1) :
    (fun N : ℕ ↦ (weightedPartitionCountOn (S : Set ℕ) (fun _ ↦ 1) N : ℝ)) ~[Filter.atTop]
      (fun N : ℕ ↦ (1 / ∏ x ∈ S, (x : ℝ)) *
        ((N : ℝ) ^ (S.card - 1) / ((S.card - 1).factorial : ℝ))) := by
  simp_rw [← restrictedPartitionCount_eq_weightedPartitionCountOn S hS,
    ← natCard_partition_restricted_eq S hS]
  exact isEquivalent_natCard_partition_restricted hSne hS hgcd

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Explicit closed form for weights `![1, 2]`: `restrictedPartitionCount ![1, 2] N = N / 2 + 1`
for every `N : ℕ`. -/
theorem restrictedPartitionCount_one_two (N : ℕ) :
    restrictedPartitionCount ![1, 2] N = N / 2 + 1 := by
  have hsnoc : Fin.snoc ![1] 2 = (![1, 2] : Fin 2 → ℕ) := by
    funext i; fin_cases i <;> rfl
  rw [← hsnoc, restrictedPartitionCount_snoc (fun i ↦ by fin_cases i; decide) (by decide) N]
  have hterm : ∀ j ∈ Finset.range (N / 2 + 1),
      restrictedPartitionCount (![1] : Fin 1 → ℕ) (N - j * 2) = 1 := fun j _ ↦ by
    rw [restrictedPartitionCount_fin_one (by decide)]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Non-vacuity witness for `restrictedPartitions`: on the nontrivial carrier `Fin 2 → ℕ`, the
solution set `restrictedPartitions ![1, 2] 3` is neither empty nor universal. -/
theorem exists_restrictedPartitions_witness :
    (∃ c, c ∈ restrictedPartitions ![1, 2] 3) ∧
      (∃ c, c ∉ restrictedPartitions ![1, 2] 3) :=
  ⟨⟨![1, 1], by rw [mem_restrictedPartitions_iff]; decide⟩,
    ⟨![0, 0], by rw [mem_restrictedPartitions_iff]; decide⟩⟩

/-- Odd-index vanishing for non-coprime weights `![2, 4]`:
`restrictedPartitionCount ![2, 4] (2 * m + 1) = 0` for every `m : ℕ`. -/
theorem restrictedPartitionCount_two_four_odd (m : ℕ) :
    restrictedPartitionCount ![2, 4] (2 * m + 1) = 0 :=
  restrictedPartitionCount_eq_zero_of_not_dvd (d := 2) (fun i ↦ by fin_cases i <;> decide)
    (by omega)

/-- **Sharpness of the coprimality hypothesis** `Finset.univ.gcd w = 1`: for the positive weights
`![2, 4]` (which have `gcd = 2 ≠ 1`), `restrictedPartitionCount ![2, 4] N` vanishes on all odd `N`
and therefore cannot be asymptotically equivalent to the coprime Schur formula
`(1 / ∏ i, ![2, 4] i) * (N ^ 1 / 1!) = N / 8`. -/
theorem not_isEquivalent_restrictedPartitionCount_two_four :
    ¬ ((fun N : ℕ ↦ (restrictedPartitionCount ![2, 4] N : ℝ)) ~[Filter.atTop]
      (fun N : ℕ ↦ (1 / ∏ i : Fin 2, (![2, 4] i : ℝ)) *
        ((N : ℝ) ^ (Fintype.card (Fin 2) - 1) / ((Fintype.card (Fin 2) - 1).factorial : ℝ)))) := by
  intro heq
  have hrhs_pos : ∀ᶠ N : ℕ in Filter.atTop,
      0 < (1 / ∏ i : Fin 2, (![2, 4] i : ℝ)) *
        ((N : ℝ) ^ (Fintype.card (Fin 2) - 1) / ((Fintype.card (Fin 2) - 1).factorial : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hprod : (∏ i : Fin 2, (![2, 4] i : ℝ)) = 8 := by
      rw [Fin.prod_univ_two]; norm_num
    rw [hprod, Fintype.card_fin]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    norm_num
    positivity
  have hpos := heq.eventually_pos hrhs_pos
  rw [Filter.eventually_atTop] at hpos
  obtain ⟨M, hM⟩ := hpos
  have hodd := hM (2 * M + 1) (by omega)
  rw [restrictedPartitionCount_two_four_odd M, Nat.cast_zero] at hodd
  exact lt_irrefl 0 hodd

end Combinatorics
