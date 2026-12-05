module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import PaperLib.Probability.Exchangeability.Randomization
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.HasLaw

import Mathlib.Data.Fin.Embedding
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Tuple Ranks, Two-Sample Linear Rank Statistics, and Exact Finite-Population Moments

Finite-sample rank algebra, Borel measurability, uniform permutation laws, and exact null first and
second moments of subset and two-sample linear rank statistics on $\mathbb{R}^N$:

1. **Tuple rank permutations (`ProbabilityTheory.tupleRank`)**: inverse `(Tuple.sort z).symm` of
   the stable ascending sort on `Fin N`, strict-order rank counting `(tupleRank z i : ℕ) =
   #{j | z j < z i}` and equivariance `tupleRank (z ∘ σ) = tupleRank z * σ` on injective tuples,
   tie-safe monotone and positive-affine invariance, and Borel measurability.
2. **Subset and two-sample linear rank statistics (`ProbabilityTheory.linearRankStat`,
   `ProbabilityTheory.twoSampleRankStat`)**: score sums over subsets and first-sample blocks with
   partition identities, positive affine invariance, measurability, and $L^p$ integrability.
3. **Null moments, standardized $Z$-statistics, and symmetric centered expansion
   (`ProbabilityTheory.linearRankMean`, `ProbabilityTheory.linearRankVar`,
   `ProbabilityTheory.linearRankZStat`)**: population-averaged rank mean, finite-population
   sampling variance, positivity characterization, score scaling invariance, and the two-sample
   zero-sum weight expansion `ProbabilityTheory.twoSampleRankStat_sub_linearRankMean`.
4. **Uniform rank laws and exact null moments**: expectation and variance under
   `Equiv.Perm.uniformMeasure (Fin (m + n))`, uniform rank law under exchangeability plus
   almost-sure injectivity, almost-sure injectivity under heterogeneous atomless independent
   marginals, uniform rank law under i.i.d. atomless laws and independent uniform permutations,
   exact null mean and variance of `twoSampleRankStat` and `linearRankZStat`, and atomic tie
   sharpness on `Fin 2 → ℝ`.

## Main declarations

- `ProbabilityTheory.instMeasurableSpacePermFin`,
  `ProbabilityTheory.instDiscreteMeasurableSpacePermFin`.
- `ProbabilityTheory.tupleRank`, `ProbabilityTheory.val_tupleRank_of_injective`,
  `ProbabilityTheory.tupleRank_comp_perm_of_injective`,
  `ProbabilityTheory.tupleRank_comp_strictMonoOn`, `ProbabilityTheory.measurable_tupleRank`.
- `ProbabilityTheory.linearRankStat`, `ProbabilityTheory.twoSampleRankStat`,
  `ProbabilityTheory.linearRankMean`, `ProbabilityTheory.linearRankVar`,
  `ProbabilityTheory.linearRankZStat`, `ProbabilityTheory.twoSampleRankStat_sub_linearRankMean`.
- `ProbabilityTheory.integral_sum_castAdd_uniformMeasure`,
  `ProbabilityTheory.variance_sum_castAdd_uniformMeasure`,
  `ProbabilityTheory.hasLaw_tupleRank_of_isExchangeable`,
  `ProbabilityTheory.ae_injective_of_iIndepFun_noAtoms`,
  `ProbabilityTheory.hasLaw_tupleRank_of_iIndepFun_noAtoms`,
  `ProbabilityTheory.hasLaw_tupleRank_of_indep_uniformPerm`,
  `ProbabilityTheory.not_hasLaw_tupleRank_uniformMeasure_dirac_fin_two`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Finset
open scoped ENNReal ProbabilityTheory

/-- Scoped discrete $\sigma$-algebra on the finite symmetric group $\mathrm{Perm}(\mathrm{Fin}\,N)$,
matching `Fin.instMeasurableSpace`. -/
scoped instance instMeasurableSpacePermFin (N : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

/-- Scoped discrete measurable-space structure on $\mathrm{Perm}(\mathrm{Fin}\,N)$. -/
scoped instance instDiscreteMeasurableSpacePermFin (N : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin N)) := inferInstance

/-! ### 1. Tuple rank permutations and deterministic rank algebra -/

section TupleRank

/-- The 0-based tuple rank permutation $\pi_z = \sigma_z^{-1} \in \mathrm{Perm}(\mathrm{Fin}\,N)$
of a real tuple $z : \mathrm{Fin}\,N \to \mathbb{R}$, defined as the inverse of `Tuple.sort z`. -/
noncomputable def tupleRank {N : ℕ} (z : Fin N → ℝ) : Equiv.Perm (Fin N) := (Tuple.sort z).symm

/-- Definitional expansion of `ProbabilityTheory.tupleRank` as `(Tuple.sort z).symm`. -/
theorem tupleRank_def {N : ℕ} (z : Fin N → ℝ) : tupleRank z = (Tuple.sort z).symm := rfl

/-- The inverse equivalence of `ProbabilityTheory.tupleRank z` is `Tuple.sort z`. -/
@[simp, grind =] theorem symm_tupleRank {N : ℕ} (z : Fin N → ℝ) :
    (tupleRank z).symm = Tuple.sort z := rfl

/-- Evaluating `tupleRank z` at the $r$-th sorted index `Tuple.sort z r` returns $r$. -/
@[simp, grind =] theorem tupleRank_sort_apply {N : ℕ} (z : Fin N → ℝ) (r : Fin N) :
    tupleRank z (Tuple.sort z r) = r := (Tuple.sort z).symm_apply_apply r

/-- Evaluating `Tuple.sort z` at the rank `tupleRank z i` returns the original index $i$. -/
@[simp, grind =] theorem sort_tupleRank_apply {N : ℕ} (z : Fin N → ℝ) (i : Fin N) :
    Tuple.sort z (tupleRank z i) = i := (Tuple.sort z).apply_symm_apply i

/-- The tuple rank permutation of $z$ is `1` if and only if $z$ is monotone. -/
theorem tupleRank_eq_one_iff_monotone {N : ℕ} {z : Fin N → ℝ} :
    tupleRank z = 1 ↔ Monotone z := by
  rw [tupleRank_def, ← Equiv.Perm.inv_def, inv_eq_one, Equiv.Perm.one_def,
    Tuple.sort_eq_refl_iff_monotone]

private lemma strictMono_comp_sort_of_injective {N : ℕ} {z : Fin N → ℝ}
    (hz : Function.Injective z) : StrictMono (z ∘ Tuple.sort z) :=
  (Tuple.monotone_sort z).strictMono_of_injective (hz.comp (Tuple.sort z).injective)

/-- When $z$ has pairwise distinct entries, `tupleRank z` strictly preserves and reflects `<`. -/
theorem tupleRank_lt_iff_of_injective {N : ℕ} {z : Fin N → ℝ} (hz : Function.Injective z)
    {i j : Fin N} : tupleRank z i < tupleRank z j ↔ z i < z j := by
  simpa only [Function.comp_apply, sort_tupleRank_apply] using
    ((strictMono_comp_sort_of_injective hz).lt_iff_lt (a := tupleRank z i)
      (b := tupleRank z j)).symm

/-- When $z$ has pairwise distinct entries, `tupleRank z` preserves and reflects `≤`. -/
theorem tupleRank_le_iff_of_injective {N : ℕ} {z : Fin N → ℝ} (hz : Function.Injective z)
    {i j : Fin N} : tupleRank z i ≤ tupleRank z j ↔ z i ≤ z j := by
  simpa only [Function.comp_apply, sort_tupleRank_apply] using
    ((strictMono_comp_sort_of_injective hz).le_iff_le (a := tupleRank z i)
      (b := tupleRank z j)).symm

/-- When $z : \mathrm{Fin}\,N \to \mathbb{R}$ is injective, the 0-based rank `(tupleRank z i : ℕ)`
equals the number of coordinates $j$ with $z_j < z_i$. -/
theorem val_tupleRank_of_injective {N : ℕ} {z : Fin N → ℝ} (hz : Function.Injective z)
    (i : Fin N) : (tupleRank z i : ℕ) = #{j | z j < z i} := by
  have hcard : #{j : Fin N | z j < z i} = #{r : Fin N | r < tupleRank z i} :=
    Finset.card_equiv (tupleRank z) fun j ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tupleRank_lt_iff_of_injective hz]
  have hio : ({r : Fin N | r < tupleRank z i} : Finset (Fin N)) = Finset.Iio (tupleRank z i) := by
    ext r; simp
  rw [hcard, hio, Fin.card_Iio]

/-- Right-multiplication equivariance of `ProbabilityTheory.tupleRank` on injective tuples:
for $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$, `tupleRank (z ∘ σ) = tupleRank z * σ`. -/
theorem tupleRank_comp_perm_of_injective {N : ℕ} {z : Fin N → ℝ} (hz : Function.Injective z)
    (σ : Equiv.Perm (Fin N)) : tupleRank (z ∘ σ) = tupleRank z * σ := by
  have hcomp := Tuple.comp_perm_comp_sort_eq_comp_sort (f := z) (σ := σ)
  rw [Function.comp_assoc] at hcomp
  have hsort : σ * Tuple.sort (z ∘ σ) = Tuple.sort z :=
    Equiv.Perm.ext (congrFun (hz.comp_left hcomp))
  rw [tupleRank_def, tupleRank_def, ← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def,
    eq_inv_mul_iff_mul_eq.mpr hsort, mul_inv_rev, inv_inv]

/-- Pointwise evaluation of `ProbabilityTheory.tupleRank` on an injective tuple permuted by
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\,N)$. -/
theorem tupleRank_comp_perm_apply_of_injective {N : ℕ} {z : Fin N → ℝ} (hz : Function.Injective z)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) : tupleRank (z ∘ σ) i = tupleRank z (σ i) :=
  congrArg (· i) (tupleRank_comp_perm_of_injective hz σ)

/-- Tie-safe invariance of `ProbabilityTheory.tupleRank` under any map $g : \mathbb{R} \to
\mathbb{R}$ strictly increasing on a set containing all entries of $z$. -/
theorem tupleRank_comp_strictMonoOn {N : ℕ} {s : Set ℝ} {z : Fin N → ℝ} {g : ℝ → ℝ}
    (hg : StrictMonoOn g s) (hz : ∀ i, z i ∈ s) : tupleRank (g ∘ z) = tupleRank z := by
  have hsort : Tuple.sort z = Tuple.sort (g ∘ z) :=
    Tuple.eq_sort_iff.mpr ⟨fun _ _ hij ↦ hg.monotoneOn (hz _) (hz _) (Tuple.monotone_sort z hij),
      fun _ _ hij hgz ↦ Tuple.isStable_sort z hij (hg.injOn (hz _) (hz _) hgz)⟩
  rw [tupleRank_def, tupleRank_def, hsort]

/-- Post-composing $z$ with a strictly increasing map $g : \mathbb{R} \to \mathbb{R}$ leaves
`ProbabilityTheory.tupleRank` unchanged. -/
theorem tupleRank_comp_strictMono {N : ℕ} {g : ℝ → ℝ} (hg : StrictMono g) (z : Fin N → ℝ) :
    tupleRank (g ∘ z) = tupleRank z :=
  tupleRank_comp_strictMonoOn (hg.strictMonoOn Set.univ) fun _ ↦ Set.mem_univ _

/-- Adding a constant shift $z_i \mapsto z_i + c$ leaves `ProbabilityTheory.tupleRank` unchanged. -/
@[simp] theorem tupleRank_add_const {N : ℕ} (z : Fin N → ℝ) (c : ℝ) :
    tupleRank (fun i ↦ z i + c) = tupleRank z :=
  tupleRank_comp_strictMono (fun _ _ h ↦ add_lt_add_left h c) z

/-- Multiplying every coordinate of $z$ by $c > 0$ leaves `tupleRank` unchanged. -/
theorem tupleRank_const_mul_of_pos {N : ℕ} {c : ℝ} (hc : 0 < c) (z : Fin N → ℝ) :
    tupleRank (fun i ↦ c * z i) = tupleRank z :=
  tupleRank_comp_strictMono (strictMono_mul_left_of_pos hc) z

/-- Borel measurability of `tupleRank` from $\mathbb{R}^N$ into $\mathrm{Perm}(\mathrm{Fin}\,N)$. -/
@[fun_prop] theorem measurable_tupleRank {N : ℕ} :
    Measurable (tupleRank : (Fin N → ℝ) → Equiv.Perm (Fin N)) := by
  refine measurable_to_countable' fun π ↦ ?_
  let σ : Equiv.Perm (Fin N) := π.symm
  have hpre : tupleRank ⁻¹' ({π} : Set (Equiv.Perm (Fin N))) =
      ({z : Fin N → ℝ | ∀ i j : Fin N, i ≤ j → z (σ i) ≤ z (σ j)} ∩
        {z : Fin N → ℝ | ∀ i j : Fin N, i ≤ j → z (σ i) ≠ z (σ j) ∨ σ i ≤ σ j}) := by
    ext z
    have hsymm : tupleRank z = π ↔ σ = Tuple.sort z :=
      ⟨fun h ↦ by dsimp [σ]; rw [← h, symm_tupleRank],
        fun h ↦ by rw [tupleRank_def, ← h]; rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, hsymm, Tuple.eq_sort_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    refine and_congr (by rfl) (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_)
    exact ⟨fun h ↦ if heq : z (σ i) = z (σ j) then Or.inr (h heq) else Or.inl heq,
      by rintro (hne | hle) heq; exacts [absurd heq hne, hle]⟩
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl.union
          (MeasurableSet.const _)

end TupleRank

/-! ### 2. Subset and two-sample linear rank statistics -/

section LinearRankStat

/-- The subset linear rank statistic $S_a(z; S) = \sum_{i \in S} a(\pi_z(i))$ associated with a
score vector $a : \mathrm{Fin}\,N \to \mathbb{R}$ and index subset $S \subseteq \mathrm{Fin}\,N$. -/
noncomputable def linearRankStat {N : ℕ} (a : Fin N → ℝ) (S : Finset (Fin N))
    (z : Fin N → ℝ) : ℝ := ∑ i ∈ S, a (tupleRank z i)

/-- Definitional expansion of `ProbabilityTheory.linearRankStat`. -/
theorem linearRankStat_def {N : ℕ} (a : Fin N → ℝ) (S : Finset (Fin N)) (z : Fin N → ℝ) :
    linearRankStat a S z = ∑ i ∈ S, a (tupleRank z i) := rfl

@[simp, grind =] theorem linearRankStat_empty {N : ℕ} (a : Fin N → ℝ) (z : Fin N → ℝ) :
    linearRankStat a ∅ z = 0 := by simp [linearRankStat_def]

/-- Summing scores over `Finset.univ` recovers $\sum_{r : \mathrm{Fin}\,N} a_r$ for every $z$. -/
@[simp, grind =] theorem linearRankStat_univ {N : ℕ} (a : Fin N → ℝ) (z : Fin N → ℝ) :
    linearRankStat a Finset.univ z = ∑ r : Fin N, a r :=
  Fintype.sum_equiv (tupleRank z) _ _ fun _ ↦ rfl

/-- Invariance of `linearRankStat` under a map strictly increasing on all entries of $z$. -/
theorem linearRankStat_comp_strictMonoOn {N : ℕ} (a : Fin N → ℝ) (S : Finset (Fin N))
    {s : Set ℝ} {z : Fin N → ℝ} {g : ℝ → ℝ} (hg : StrictMonoOn g s) (hz : ∀ i, z i ∈ s) :
    linearRankStat a S (g ∘ z) = linearRankStat a S z := by
  simp only [linearRankStat_def, tupleRank_comp_strictMonoOn hg hz]

/-- Invariance of `linearRankStat` under a strictly increasing map $g : \mathbb{R} \to
\mathbb{R}$. -/
theorem linearRankStat_comp_strictMono {N : ℕ} (a : Fin N → ℝ) (S : Finset (Fin N))
    {g : ℝ → ℝ} (hg : StrictMono g) (z : Fin N → ℝ) :
    linearRankStat a S (g ∘ z) = linearRankStat a S z := by
  simp only [linearRankStat_def, tupleRank_comp_strictMono hg z]

@[simp] theorem linearRankStat_add_const {N : ℕ} (a : Fin N → ℝ) (S : Finset (Fin N))
    (z : Fin N → ℝ) (c : ℝ) : linearRankStat a S (fun i ↦ z i + c) = linearRankStat a S z := by
  simp only [linearRankStat_def, tupleRank_add_const]

/-- Positive scale invariance of `ProbabilityTheory.linearRankStat` for $c > 0$. -/
theorem linearRankStat_const_mul_of_pos {N : ℕ} (a : Fin N → ℝ) (S : Finset (Fin N))
    {c : ℝ} (hc : 0 < c) (z : Fin N → ℝ) :
    linearRankStat a S (fun i ↦ c * z i) = linearRankStat a S z := by
  simp only [linearRankStat_def, tupleRank_const_mul_of_pos hc z]

/-- Borel measurability of `ProbabilityTheory.linearRankStat a S`. -/
@[fun_prop] theorem measurable_linearRankStat {N : ℕ} (a : Fin N → ℝ) (S : Finset (Fin N)) :
    Measurable (linearRankStat a S) :=
  (measurable_of_countable fun σ : Equiv.Perm (Fin N) ↦ ∑ i ∈ S, a (σ i)).comp measurable_tupleRank

/-- The two-sample linear rank statistic
$T_{m,n}(z; a) = \sum_{i : \mathrm{Fin}\,m} a(\pi_z(\mathrm{castAdd}\,n\,i))$ summing the scores of
the first $m$ coordinates in a pooled sample $z : \mathrm{Fin}\,(m + n) \to \mathbb{R}$. -/
noncomputable def twoSampleRankStat (m n : ℕ) (a : Fin (m + n) → ℝ) (z : Fin (m + n) → ℝ) : ℝ :=
  ∑ i : Fin m, a (tupleRank z (Fin.castAdd n i))

/-- Definitional expansion of `ProbabilityTheory.twoSampleRankStat`. -/
theorem twoSampleRankStat_def (m n : ℕ) (a : Fin (m + n) → ℝ) (z : Fin (m + n) → ℝ) :
    twoSampleRankStat m n a z = ∑ i : Fin m, a (tupleRank z (Fin.castAdd n i)) := rfl

/-- Representation of `ProbabilityTheory.twoSampleRankStat` as `ProbabilityTheory.linearRankStat`
over the initial index block `Finset.univ.map (Fin.castAddEmb n)`. -/
theorem twoSampleRankStat_eq_linearRankStat (m n : ℕ) (a : Fin (m + n) → ℝ)
    (z : Fin (m + n) → ℝ) :
    twoSampleRankStat m n a z = linearRankStat a (Finset.univ.map (Fin.castAddEmb n)) z := by
  simp [twoSampleRankStat_def, linearRankStat_def]

@[simp, grind =]
theorem twoSampleRankStat_zero_left (n : ℕ) (a : Fin (0 + n) → ℝ) (z : Fin (0 + n) → ℝ) :
    twoSampleRankStat 0 n a z = 0 := by simp [twoSampleRankStat_def]

/-- Two-sample rank-sum partition: the first-sample rank sum plus the second-sample rank sum equals
the total score sum $\sum_{r : \mathrm{Fin}\,(m + n)} a_r$. -/
theorem twoSampleRankStat_add_secondSample (m n : ℕ) (a : Fin (m + n) → ℝ)
    (z : Fin (m + n) → ℝ) :
    twoSampleRankStat m n a z + ∑ j : Fin n, a (tupleRank z (Fin.natAdd m j)) =
      ∑ r : Fin (m + n), a r := by
  rw [twoSampleRankStat_def, ← Fin.sum_univ_add (f := fun k ↦ a (tupleRank z k)),
    ← linearRankStat_def, linearRankStat_univ]

/-- Invariance of `twoSampleRankStat` under a map strictly increasing on all entries of $z$. -/
theorem twoSampleRankStat_comp_strictMonoOn (m n : ℕ) (a : Fin (m + n) → ℝ)
    {s : Set ℝ} {z : Fin (m + n) → ℝ} {g : ℝ → ℝ} (hg : StrictMonoOn g s) (hz : ∀ i, z i ∈ s) :
    twoSampleRankStat m n a (g ∘ z) = twoSampleRankStat m n a z := by
  simp only [twoSampleRankStat_def, tupleRank_comp_strictMonoOn hg hz]

/-- Invariance of `twoSampleRankStat` under a strictly increasing map $g : \mathbb{R} \to
\mathbb{R}$. -/
theorem twoSampleRankStat_comp_strictMono (m n : ℕ) (a : Fin (m + n) → ℝ)
    {g : ℝ → ℝ} (hg : StrictMono g) (z : Fin (m + n) → ℝ) :
    twoSampleRankStat m n a (g ∘ z) = twoSampleRankStat m n a z := by
  simp only [twoSampleRankStat_def, tupleRank_comp_strictMono hg z]

@[simp] theorem twoSampleRankStat_add_const (m n : ℕ) (a : Fin (m + n) → ℝ) (z : Fin (m + n) → ℝ)
    (c : ℝ) : twoSampleRankStat m n a (fun i ↦ z i + c) = twoSampleRankStat m n a z := by
  simp only [twoSampleRankStat_def, tupleRank_add_const]

/-- Positive scale invariance of `ProbabilityTheory.twoSampleRankStat` for $c > 0$. -/
theorem twoSampleRankStat_const_mul_of_pos (m n : ℕ) (a : Fin (m + n) → ℝ) {c : ℝ} (hc : 0 < c)
    (z : Fin (m + n) → ℝ) :
    twoSampleRankStat m n a (fun i ↦ c * z i) = twoSampleRankStat m n a z := by
  simp only [twoSampleRankStat_def, tupleRank_const_mul_of_pos hc z]

/-- Linearity of `ProbabilityTheory.twoSampleRankStat` under scalar multiplication of scores. -/
theorem twoSampleRankStat_score_const_mul (m n : ℕ) (c : ℝ) (a : Fin (m + n) → ℝ)
    (z : Fin (m + n) → ℝ) :
    twoSampleRankStat m n (fun r ↦ c * a r) z = c * twoSampleRankStat m n a z := by
  rw [twoSampleRankStat_def, twoSampleRankStat_def, Finset.mul_sum]

/-- Borel measurability of `ProbabilityTheory.twoSampleRankStat m n a`. -/
@[fun_prop] theorem measurable_twoSampleRankStat (m n : ℕ) (a : Fin (m + n) → ℝ) :
    Measurable (twoSampleRankStat m n a) := by
  rw [funext (twoSampleRankStat_eq_linearRankStat m n a)]; exact measurable_linearRankStat a _

/-- Every two-sample linear rank statistic of an a.e.-measurable vector on a finite measure space
belongs to $L^p$ for all $p \in [0, \infty]$. -/
theorem memLp_twoSampleRankStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (m n : ℕ) (a : Fin (m + n) → ℝ) {Z : Ω → Fin (m + n) → ℝ} (hZ : AEMeasurable Z P)
    (p : ℝ≥0∞) : MemLp (fun ω ↦ twoSampleRankStat m n a (Z ω)) p P := by
  let B : ℝ := ∑ r : Fin (m + n), |a r|
  have haesm : AEStronglyMeasurable (fun ω ↦ twoSampleRankStat m n a (Z ω)) P :=
    ((measurable_twoSampleRankStat m n a).comp_aemeasurable hZ).aestronglyMeasurable
  refine MemLp.of_bound haesm B (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, twoSampleRankStat_def]
  calc
    |∑ i : Fin m, a (tupleRank (Z ω) (Fin.castAdd n i))|
        ≤ ∑ i : Fin m, |a (tupleRank (Z ω) (Fin.castAdd n i))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.univ.map (Fin.castAddEmb n), |a (tupleRank (Z ω) j)| :=
        (Finset.sum_map Finset.univ (Fin.castAddEmb n) fun j ↦ |a (tupleRank (Z ω) j)|).symm
    _ ≤ ∑ j : Fin (m + n), |a (tupleRank (Z ω) j)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    _ = B := Fintype.sum_equiv (tupleRank (Z ω)) _ _ fun _ ↦ rfl

/-- Integrability of `ProbabilityTheory.twoSampleRankStat` on any finite measure space. -/
theorem integrable_twoSampleRankStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (m n : ℕ) (a : Fin (m + n) → ℝ) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : AEMeasurable Z P) : Integrable (fun ω ↦ twoSampleRankStat m n a (Z ω)) P :=
  memLp_one_iff_integrable.mp (memLp_twoSampleRankStat m n a hZ 1)

end LinearRankStat

/-! ### 3. Null rank mean, finite-population variance, $Z$-statistic, and centered expansion -/

section MomentsAndZStat

/-- The null rank mean $\mu_m(a) = m \bigl(\sum_{r : \mathrm{Fin}\,N} a_r\bigr) / N$ of an
$m$-element linear rank statistic in a pooled population of size $N$. -/
noncomputable def linearRankMean {N : ℕ} (m : ℕ) (a : Fin N → ℝ) : ℝ :=
  (m : ℝ) * (∑ r : Fin N, a r) / (N : ℝ)

/-- Definitional expansion of `ProbabilityTheory.linearRankMean`. -/
theorem linearRankMean_def {N : ℕ} (m : ℕ) (a : Fin N → ℝ) :
    linearRankMean m a = (m : ℝ) * (∑ r : Fin N, a r) / (N : ℝ) := rfl

@[simp, grind =] theorem linearRankMean_zero_left {N : ℕ} (a : Fin N → ℝ) :
    linearRankMean 0 a = 0 := by simp [linearRankMean_def]

/-- Homogeneity of `ProbabilityTheory.linearRankMean` in the score array. -/
theorem linearRankMean_score_const_mul {N : ℕ} (m : ℕ) (c : ℝ) (a : Fin N → ℝ) :
    linearRankMean m (fun r ↦ c * a r) = c * linearRankMean m a := by
  rw [linearRankMean_def, linearRankMean_def, ← Finset.mul_sum]; ring

/-- The exact finite-population sampling variance
$\sigma_{m,n}^2(a) = \frac{mn}{(m+n)(m+n-1)} \sum_{r=0}^{m+n-1} (a_r - \bar{a})^2$ of the
two-sample linear rank statistic without replacement. -/
noncomputable def linearRankVar (m n : ℕ) (a : Fin (m + n) → ℝ) : ℝ :=
  (m : ℝ) * (n : ℝ) / (((m + n : ℕ) : ℝ) * (((m + n : ℕ) : ℝ) - 1)) *
    ∑ r : Fin (m + n), (a r - (∑ s : Fin (m + n), a s) / ((m + n : ℕ) : ℝ)) ^ 2

/-- Definitional expansion of `ProbabilityTheory.linearRankVar`. -/
theorem linearRankVar_def (m n : ℕ) (a : Fin (m + n) → ℝ) :
    linearRankVar m n a =
      (m : ℝ) * (n : ℝ) / (((m + n : ℕ) : ℝ) * (((m + n : ℕ) : ℝ) - 1)) *
        ∑ r : Fin (m + n), (a r - (∑ s : Fin (m + n), a s) / ((m + n : ℕ) : ℝ)) ^ 2 := rfl

@[simp, grind =] theorem linearRankVar_zero_left (n : ℕ) (a : Fin (0 + n) → ℝ) :
    linearRankVar 0 n a = 0 := by simp [linearRankVar_def]

@[simp, grind =] theorem linearRankVar_zero_right (m : ℕ) (a : Fin (m + 0) → ℝ) :
    linearRankVar m 0 a = 0 := by simp [linearRankVar_def]

@[simp] theorem linearRankVar_const (m n : ℕ) (c : ℝ) :
    linearRankVar m n (fun _ : Fin (m + n) ↦ c) = 0 := by
  rcases Nat.eq_zero_or_pos (m + n) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
    simp [linearRankVar_def]
  · have hN0 : (((m + n : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hterm : c - (∑ _s : Fin (m + n), c) / ((m + n : ℕ) : ℝ) = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ c hN0, sub_self]
    rw [linearRankVar_def, Finset.sum_congr rfl fun _ _ ↦ by rw [hterm]]
    simp

/-- The finite-population sampling variance `ProbabilityTheory.linearRankVar m n a` is always
nonnegative. -/
theorem linearRankVar_nonneg (m n : ℕ) (a : Fin (m + n) → ℝ) : 0 ≤ linearRankVar m n a := by
  rcases lt_or_ge (m + n) 2 with hsmall | h2
  · have h01 : m + n = 0 ∨ m + n = 1 := by omega
    rcases h01 with h0 | h1
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
      simp [linearRankVar_def]
    · have hden : (((m + n : ℕ) : ℝ) - 1) = 0 := by rw [h1]; norm_num
      rw [linearRankVar_def, hden, mul_zero, div_zero, zero_mul]
  · rw [linearRankVar_def]
    have hN1 : (1 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast h2
    refine mul_nonneg (div_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))) ?_
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For $m > 0$ and $n > 0$, `linearRankVar m n a > 0` if and only if $a$ is nonconstant. -/
theorem linearRankVar_pos_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : Fin (m + n) → ℝ) :
    0 < linearRankVar m n a ↔ ∃ r s : Fin (m + n), a r ≠ a s := by
  have h2 : 2 ≤ m + n := by omega
  have hN0 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by positivity
  have hN1 : (0 : ℝ) < ((m + n : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hcoef : 0 < (m : ℝ) * (n : ℝ) / (((m + n : ℕ) : ℝ) * (((m + n : ℕ) : ℝ) - 1)) :=
    div_pos (mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)) (mul_pos hN0 hN1)
  rw [linearRankVar_def, mul_pos_iff_of_pos_left hcoef]
  let μa : ℝ := (∑ s : Fin (m + n), a s) / ((m + n : ℕ) : ℝ)
  constructor
  · intro hpos
    change 0 < ∑ k : Fin (m + n), (a k - μa) ^ 2 at hpos
    have hlt : ∑ _k : Fin (m + n), (0 : ℝ) < ∑ k : Fin (m + n), (a k - μa) ^ 2 := by
      rwa [Finset.sum_const_zero]
    obtain ⟨r, -, hr⟩ := Finset.exists_lt_of_sum_lt hlt
    have hne_mean : a r ≠ μa := fun heq ↦ hr.ne' (by simp [heq])
    by_contra! hall
    have hconst : ∑ s : Fin (m + n), a s = (((m + n : ℕ) : ℝ)) * a r := by
      rw [Finset.sum_congr rfl fun s _ ↦ hall s r, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hμa_eq : μa = a r := by
      dsimp [μa]
      rw [hconst, mul_div_cancel_left₀ (a r) hN0.ne']
    exact hne_mean hμa_eq.symm
  · rintro ⟨r, s, hrs⟩
    have hex : ∃ k : Fin (m + n), a k ≠ μa := by
      by_contra! h
      exact hrs ((h r).trans (h s).symm)
    obtain ⟨k, hk⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j - μa)) (Finset.mem_univ k))

/-- Quadratic scaling of `ProbabilityTheory.linearRankVar` under scalar multiplication of scores. -/
theorem linearRankVar_score_const_mul (m n : ℕ) (c : ℝ) (a : Fin (m + n) → ℝ) :
    linearRankVar m n (fun r ↦ c * a r) = c ^ 2 * linearRankVar m n a := by
  rw [linearRankVar_def, linearRankVar_def, ← Finset.mul_sum]
  have hsq : ∀ r : Fin (m + n),
      (c * a r - c * (∑ s : Fin (m + n), a s) / ((m + n : ℕ) : ℝ)) ^ 2 =
        c ^ 2 * (a r - (∑ s : Fin (m + n), a s) / ((m + n : ℕ) : ℝ)) ^ 2 := fun _ ↦ by ring
  simp_rw [hsq, ← Finset.mul_sum]; ring

/-- The standardized two-sample linear rank $Z$-statistic
$Z_{m,n}(z; a) = (T_{m,n}(z; a) - \mu_m(a)) / \sqrt{\sigma_{m,n}^2(a)}$. -/
noncomputable def linearRankZStat (m n : ℕ) (a : Fin (m + n) → ℝ) (z : Fin (m + n) → ℝ) : ℝ :=
  (twoSampleRankStat m n a z - linearRankMean m a) / √(linearRankVar m n a)

/-- Definitional expansion of `ProbabilityTheory.linearRankZStat`. -/
theorem linearRankZStat_def (m n : ℕ) (a : Fin (m + n) → ℝ) (z : Fin (m + n) → ℝ) :
    linearRankZStat m n a z =
      (twoSampleRankStat m n a z - linearRankMean m a) / √(linearRankVar m n a) := rfl

/-- Invariance of `linearRankZStat` under a map strictly increasing on all entries of $z$. -/
theorem linearRankZStat_comp_strictMonoOn (m n : ℕ) (a : Fin (m + n) → ℝ)
    {s : Set ℝ} {z : Fin (m + n) → ℝ} {g : ℝ → ℝ} (hg : StrictMonoOn g s) (hz : ∀ i, z i ∈ s) :
    linearRankZStat m n a (g ∘ z) = linearRankZStat m n a z := by
  simp only [linearRankZStat_def, twoSampleRankStat_comp_strictMonoOn m n a hg hz]

/-- Invariance of `linearRankZStat` under a strictly increasing map $g : \mathbb{R} \to
\mathbb{R}$. -/
theorem linearRankZStat_comp_strictMono (m n : ℕ) (a : Fin (m + n) → ℝ)
    {g : ℝ → ℝ} (hg : StrictMono g) (z : Fin (m + n) → ℝ) :
    linearRankZStat m n a (g ∘ z) = linearRankZStat m n a z := by
  simp only [linearRankZStat_def, twoSampleRankStat_comp_strictMono m n a hg z]

@[simp] theorem linearRankZStat_add_const (m n : ℕ) (a : Fin (m + n) → ℝ) (z : Fin (m + n) → ℝ)
    (c : ℝ) : linearRankZStat m n a (fun i ↦ z i + c) = linearRankZStat m n a z := by
  simp only [linearRankZStat_def, twoSampleRankStat_add_const]

/-- Positive scale invariance of `linearRankZStat` in the observations ($c > 0$). -/
theorem linearRankZStat_const_mul_of_pos (m n : ℕ) (a : Fin (m + n) → ℝ) {c : ℝ} (hc : 0 < c)
    (z : Fin (m + n) → ℝ) :
    linearRankZStat m n a (fun i ↦ c * z i) = linearRankZStat m n a z := by
  simp only [linearRankZStat_def, twoSampleRankStat_const_mul_of_pos m n a hc z]

/-- Positive scale invariance of `linearRankZStat` in the score array ($c > 0$). -/
theorem linearRankZStat_score_const_mul_of_pos (m n : ℕ) {c : ℝ} (hc : 0 < c)
    (a : Fin (m + n) → ℝ) (z : Fin (m + n) → ℝ) :
    linearRankZStat m n (fun r ↦ c * a r) z = linearRankZStat m n a z := by
  rw [linearRankZStat_def, linearRankZStat_def, twoSampleRankStat_score_const_mul,
    linearRankMean_score_const_mul, linearRankVar_score_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc.le, ← mul_sub, mul_div_mul_left _ _ hc.ne']

/-- Borel measurability of `ProbabilityTheory.linearRankZStat m n a`. -/
@[fun_prop] theorem measurable_linearRankZStat (m n : ℕ) (a : Fin (m + n) → ℝ) :
    Measurable (linearRankZStat m n a) :=
  ((measurable_twoSampleRankStat m n a).sub measurable_const).div_const _

/-- Symmetric centered two-sample expansion ($0 < m + n$):
$T_{m,n}(z; a) - \mu_m(a) = \sum_{i : \mathrm{Fin}\,(m + n)} c_{m,n}(i)\,(a(\pi_z(i)) - \bar{a})$
with weights $n / (m + n)$ on the first $m$ indices and $-m / (m + n)$ on the remaining $n$
indices. -/
theorem twoSampleRankStat_sub_linearRankMean {m n : ℕ} (hmn : 0 < m + n)
    (a : Fin (m + n) → ℝ) (z : Fin (m + n) → ℝ) :
    twoSampleRankStat m n a z - linearRankMean m a =
      ∑ i : Fin (m + n),
        (if i.val < m then (n : ℝ) / (m + n : ℝ) else -(m : ℝ) / (m + n : ℝ)) *
          (a (tupleRank z i) - (∑ s : Fin (m + n), a s) / (m + n : ℝ)) := by
  have hN0 : (m + n : ℝ) ≠ 0 := by exact_mod_cast hmn.ne'
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin m, (Fin.castAdd n i).val < m := fun i ↦ i.2
  have h2 : ∀ j : Fin n, ¬ (Fin.natAdd m j).val < m := fun _ ↦ by simp
  simp only [h1, ↓reduceIte, h2]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsecond : ∑ j : Fin n, a (tupleRank z (Fin.natAdd m j)) =
      (∑ r : Fin (m + n), a r) - twoSampleRankStat m n a z :=
    eq_sub_of_add_eq' (twoSampleRankStat_add_secondSample m n a z)
  rw [hsecond, ← twoSampleRankStat_def, linearRankMean_def, Nat.cast_add]
  field_simp [hN0]; ring

end MomentsAndZStat

/-! ### 4. Finite-population permutation moments, uniform rank laws, and tie sharpness -/

section UniformRankAndMoments

private lemma integral_ite_eq_uniformMeasure_real {N : ℕ} (p : Equiv.Perm (Fin N) → Prop)
    [DecidablePred p] :
    (∫ σ : Equiv.Perm (Fin N), (if p σ then (1 : ℝ) else 0)
        ∂Equiv.Perm.uniformMeasure (Fin N)) =
      (Equiv.Perm.uniformMeasure (Fin N)).real {σ | p σ} := by
  have heq : (fun σ : Equiv.Perm (Fin N) ↦ if p σ then (1 : ℝ) else 0) =
      {σ : Equiv.Perm (Fin N) | p σ}.indicator (1 : Equiv.Perm (Fin N) → ℝ) := by
    ext σ; by_cases h : p σ <;> simp [h]
  rw [heq, integral_indicator_one MeasurableSet.of_discrete]

/-- Single-coordinate expectation under `Equiv.Perm.uniformMeasure (Fin N)`:
$\mathbb{E}[a(\sigma(i))] = (\sum_r a_r) / N$. -/
theorem integral_apply_uniformMeasure {N : ℕ} (a : Fin N → ℝ) (i : Fin N) :
    (∫ σ : Equiv.Perm (Fin N), a (σ i) ∂Equiv.Perm.uniformMeasure (Fin N)) =
      (∑ r : Fin N, a r) / (N : ℝ) := by
  have hexp : ∀ σ : Equiv.Perm (Fin N),
      a (σ i) = ∑ r : Fin N, a r * (if σ i = r then (1 : ℝ) else 0) := fun _ ↦ by simp
  simp_rw [hexp]
  rw [integral_finsetSum _ fun r _ ↦ Equiv.Perm.integrable_uniformMeasure _]
  have hterm : ∀ r : Fin N,
      (∫ σ : Equiv.Perm (Fin N), a r * (if σ i = r then (1 : ℝ) else 0)
          ∂Equiv.Perm.uniformMeasure (Fin N)) = a r * (N : ℝ)⁻¹ := fun r ↦ by
    rw [integral_const_mul, integral_ite_eq_uniformMeasure_real,
      Equiv.Perm.uniformMeasure_real_apply_eq, Fintype.card_fin]
  simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv]

/-- Subset linear expectation under `Equiv.Perm.uniformMeasure (Fin N)` ($0 < N$):
$\mathbb{E}[\sum_{i \in S} a(\sigma(i))] = \mathrm{linearRankMean}\;|S|\;a$. -/
theorem integral_sum_finset_uniformMeasure {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    (S : Finset (Fin N)) :
    (∫ σ : Equiv.Perm (Fin N), (∑ i ∈ S, a (σ i)) ∂Equiv.Perm.uniformMeasure (Fin N)) =
      linearRankMean #S a := by
  obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hN
  rw [integral_finsetSum S fun i _ ↦ Equiv.Perm.integrable_uniformMeasure _]
  have hcongr : ∀ i ∈ S,
      (∫ σ : Equiv.Perm (Fin N), a (σ i) ∂Equiv.Perm.uniformMeasure (Fin N)) =
        (∫ σ : Equiv.Perm (Fin N), a (σ i₀) ∂Equiv.Perm.uniformMeasure (Fin N)) := fun i _ ↦ by
    rw [integral_apply_uniformMeasure, integral_apply_uniformMeasure]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
    integral_apply_uniformMeasure a i₀, linearRankMean_def, mul_div_assoc]

/-- First-block expectation under `Equiv.Perm.uniformMeasure (Fin (m + n))` ($0 < m + n$):
$\mathbb{E}[\sum_{i : \mathrm{Fin}\,m} a(\sigma(\mathrm{castAdd}\,n\,i))] =
\mathrm{linearRankMean}\;m\;a$. -/
theorem integral_sum_castAdd_uniformMeasure {m n : ℕ} (hmn : 0 < m + n) (a : Fin (m + n) → ℝ) :
    (∫ σ : Equiv.Perm (Fin (m + n)),
        (∑ i : Fin m, a (σ (Fin.castAdd n i))) ∂Equiv.Perm.uniformMeasure (Fin (m + n))) =
      linearRankMean m a := by
  have heq : ∀ σ : Equiv.Perm (Fin (m + n)),
      (∑ i : Fin m, a (σ (Fin.castAdd n i))) =
        ∑ j ∈ Finset.univ.map (Fin.castAddEmb n), a (σ j) := fun _ ↦ by simp
  simp_rw [heq, integral_sum_finset_uniformMeasure hmn a, Finset.card_map, Finset.card_fin]

private lemma sq_sum_eq_sum_sq_add_erase {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = (∑ i ∈ s, f i ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [← Finset.add_sum_erase s _ hi, sq]

private lemma integral_mul_apply_ne_uniformMeasure {N : ℕ}
    {b : Fin N → ℝ} (hb : ∑ r : Fin N, b r = 0) {i j : Fin N} (hij : i ≠ j) :
    (∫ σ : Equiv.Perm (Fin N), b (σ i) * b (σ j) ∂Equiv.Perm.uniformMeasure (Fin N)) =
      -(∑ r : Fin N, b r ^ 2) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hexp : ∀ σ : Equiv.Perm (Fin N), b (σ i) * b (σ j) =
      ∑ r : Fin N, ∑ s : Fin N, (b r * b s) * (if σ i = r ∧ σ j = s then (1 : ℝ) else 0) :=
    fun σ ↦ by
      have h1 : b (σ i) = ∑ r : Fin N, if σ i = r then b r else 0 := by simp
      have h2 : b (σ j) = ∑ s : Fin N, if σ j = s then b s else 0 := by simp
      conv_lhs => rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs <;> simp_all
  simp_rw [hexp]
  rw [integral_finsetSum _ fun r _ ↦ Equiv.Perm.integrable_uniformMeasure _]
  have houter : ∀ r : Fin N,
      (∫ σ : Equiv.Perm (Fin N),
          (∑ s : Fin N, (b r * b s) * (if σ i = r ∧ σ j = s then (1 : ℝ) else 0))
          ∂Equiv.Perm.uniformMeasure (Fin N)) =
        ∑ s ∈ Finset.univ.erase r, b r * b s / ((N : ℝ) * ((N : ℝ) - 1)) := fun r ↦ by
    rw [integral_finsetSum _ fun s _ ↦ Equiv.Perm.integrable_uniformMeasure _,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
    have hdiag : (∫ σ : Equiv.Perm (Fin N),
        (b r * b r) * (if σ i = r ∧ σ j = r then (1 : ℝ) else 0)
        ∂Equiv.Perm.uniformMeasure (Fin N)) = 0 := by
      have himp : ∀ σ : Equiv.Perm (Fin N), ¬ (σ i = r ∧ σ j = r) :=
        fun σ ⟨h1, h2⟩ ↦ hij (σ.injective (h1.trans h2.symm))
      simp [himp]
    rw [hdiag, add_zero]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [integral_const_mul, integral_ite_eq_uniformMeasure_real,
      Equiv.Perm.uniformMeasure_real_apply_pair_eq hij (Finset.ne_of_mem_erase hs).symm,
      Fintype.card_fin]
    ring
  simp_rw [houter]
  have hsum_off : ∑ r : Fin N, ∑ s ∈ Finset.univ.erase r, b r * b s = -(∑ r : Fin N, b r ^ 2) := by
    have hsq := sq_sum_eq_sum_sq_add_erase Finset.univ b
    rw [hb, zero_pow two_ne_zero] at hsq; linarith
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_off]

/-- Subset linear sampling variance under `Equiv.Perm.uniformMeasure (Fin N)` ($1 < N$):
$\mathrm{Var}(\sum_{i \in S} a(\sigma(i))) =
\frac{|S|(N - |S|)}{N(N - 1)} \sum_{r : \mathrm{Fin}\,N} (a_r - \bar{a})^2$. -/
theorem variance_sum_finset_uniformMeasure {N : ℕ} (hN : 1 < N) (a : Fin N → ℝ)
    (S : Finset (Fin N)) :
    variance (fun σ : Equiv.Perm (Fin N) ↦ ∑ i ∈ S, a (σ i))
        (Equiv.Perm.uniformMeasure (Fin N)) =
      (#S : ℝ) * ((N - #S : ℕ) : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) *
        ∑ r : Fin N, (a r - (∑ s : Fin N, a s) / (N : ℝ)) ^ 2 := by
  have hN_pos : 0 < N := zero_lt_one.trans hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hN))
  let μa : ℝ := (∑ s : Fin N, a s) / (N : ℝ)
  let b : Fin N → ℝ := fun r ↦ a r - μa
  have hb_sum : ∑ r : Fin N, b r = 0 := by
    simp only [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, μa]
    field_simp [hN0]; ring
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable,
    integral_sum_finset_uniformMeasure hN_pos a S]
  have hcent : ∀ σ : Equiv.Perm (Fin N),
      (∑ i ∈ S, a (σ i)) - linearRankMean #S a = ∑ i ∈ S, b (σ i) := fun _ ↦ by
    simp only [b, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, μa, linearRankMean_def,
      mul_div_assoc]
  simp_rw [hcent]
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  have hcard_ge : 1 ≤ #S := Finset.one_le_card.mpr hSne
  have hcard_le : #S ≤ N := by simpa using Finset.card_le_univ S
  simp_rw [fun σ : Equiv.Perm (Fin N) ↦ sq_sum_eq_sum_sq_add_erase S (fun i ↦ b (σ i))]
  rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _),
    integral_finsetSum S fun i _ ↦ Equiv.Perm.integrable_uniformMeasure _,
    integral_finsetSum S fun i _ ↦ Equiv.Perm.integrable_uniformMeasure _]
  let V : ℝ := ∑ r : Fin N, b r ^ 2
  have hdiag : ∀ i ∈ S,
      (∫ σ : Equiv.Perm (Fin N), b (σ i) ^ 2 ∂Equiv.Perm.uniformMeasure (Fin N)) =
        V / (N : ℝ) := fun i _ ↦ integral_apply_uniformMeasure (fun r ↦ b r ^ 2) i
  have hoff : ∀ i ∈ S,
      (∫ σ : Equiv.Perm (Fin N), (∑ j ∈ S.erase i, b (σ i) * b (σ j))
          ∂Equiv.Perm.uniformMeasure (Fin N)) =
        (((#S : ℝ) - 1) * (-V / ((N : ℝ) * ((N : ℝ) - 1)))) := fun i hi ↦ by
    rw [integral_finsetSum (S.erase i) fun j _ ↦ Equiv.Perm.integrable_uniformMeasure _]
    have hpair : ∀ j ∈ S.erase i,
        (∫ σ : Equiv.Perm (Fin N), b (σ i) * b (σ j) ∂Equiv.Perm.uniformMeasure (Fin N)) =
          -V / ((N : ℝ) * ((N : ℝ) - 1)) :=
      fun j hj ↦ integral_mul_apply_ne_uniformMeasure hb_sum (Finset.ne_of_mem_erase hj).symm
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul,
      Nat.cast_sub hcard_ge, Nat.cast_one]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hcard_le]
  change (#S : ℝ) * (V / (N : ℝ)) +
      (#S : ℝ) * (((#S : ℝ) - 1) * (-V / ((N : ℝ) * ((N : ℝ) - 1)))) =
    ((#S : ℝ) * ((N : ℝ) - (#S : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) * V
  field_simp [hN0, hN1]; ring

/-- Two-sample linear rank variance under `Equiv.Perm.uniformMeasure (Fin (m + n))` ($1 < m + n$):
$\mathrm{Var}(\sum_{i : \mathrm{Fin}\,m} a(\sigma(\mathrm{castAdd}\,n\,i))) =
\mathrm{linearRankVar}\;m\;n\;a$. -/
theorem variance_sum_castAdd_uniformMeasure {m n : ℕ} (hmn : 1 < m + n) (a : Fin (m + n) → ℝ) :
    variance (fun σ : Equiv.Perm (Fin (m + n)) ↦ ∑ i : Fin m, a (σ (Fin.castAdd n i)))
        (Equiv.Perm.uniformMeasure (Fin (m + n))) = linearRankVar m n a := by
  have heq : (fun σ : Equiv.Perm (Fin (m + n)) ↦ ∑ i : Fin m, a (σ (Fin.castAdd n i))) =
      fun σ ↦ ∑ j ∈ Finset.univ.map (Fin.castAddEmb n), a (σ j) := by ext σ; simp
  rw [heq, variance_sum_finset_uniformMeasure hmn a, Finset.card_map, Finset.card_fin,
    Nat.add_sub_cancel_left, linearRankVar_def]

/-- If $Z : \Omega \to \mathrm{Fin}\,N \to \mathbb{R}$ on a probability space $(\Omega, P)$ is
$P$-a.e. measurable, exchangeable, and $P$-a.s. injective, then `fun ω ↦ tupleRank (Z ω)` has law
`Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem hasLaw_tupleRank_of_isExchangeable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {Z : Ω → Fin N → ℝ} (hZ_meas : AEMeasurable Z P)
    (hZ_exch : IsExchangeable Z P) (hZ_inj : ∀ᵐ ω ∂P, Function.Injective (Z ω)) :
    HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin N)) P where
  aemeasurable := measurable_tupleRank.comp_aemeasurable hZ_meas
  map_eq := by
    let ν : Measure (Equiv.Perm (Fin N)) := P.map (fun ω ↦ tupleRank (Z ω))
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_tupleRank.comp_aemeasurable hZ_meas)).mpr ‹_›
    have h_inv : ∀ τ : Equiv.Perm (Fin N), ν.map (· * τ) = ν := fun τ ↦ by
      have hae : (fun ω ↦ tupleRank (Z ω ∘ τ)) =ᵐ[P] (fun ω ↦ tupleRank (Z ω) * τ) :=
        hZ_inj.mono fun ω hω ↦ tupleRank_comp_perm_of_injective hω τ
      calc
        ν.map (· * τ)
            = P.map ((· * τ) ∘ fun ω ↦ tupleRank (Z ω)) :=
              AEMeasurable.map_map_of_aemeasurable
                (measurable_of_countable fun ρ : Equiv.Perm (Fin N) ↦ ρ * τ).aemeasurable
                (measurable_tupleRank.comp_aemeasurable hZ_meas)
        _ = P.map (fun ω ↦ tupleRank (Z ω ∘ τ)) := Measure.map_congr hae.symm
        _ = (P.map (fun ω j ↦ Z ω (τ j))).map tupleRank :=
              (AEMeasurable.map_map_of_aemeasurable measurable_tupleRank.aemeasurable
                (aemeasurable_comp_perm hZ_meas τ)).symm
        _ = (P.map Z).map tupleRank := by rw [hZ_exch.map_comp_perm τ]
        _ = ν := AEMeasurable.map_map_of_aemeasurable measurable_tupleRank.aemeasurable hZ_meas
    have h_const : ∀ σ : Equiv.Perm (Fin N), ν {σ} = ν {1} := fun σ ↦ by
      have h1 : ν {1} = (ν.map (· * σ⁻¹)) {1} := congrArg (· {1}) (h_inv σ⁻¹).symm
      rw [h1, Measure.map_apply
        (measurable_of_countable fun ρ : Equiv.Perm (Fin N) ↦ ρ * σ⁻¹) MeasurableSet.of_discrete]
      congr 1; ext ρ; simp
    have hsum : (N.factorial : ℝ≥0∞) * ν {1} = 1 := by
      let u : Finset (Equiv.Perm (Fin N)) := Finset.univ
      calc
        (N.factorial : ℝ≥0∞) * ν {1} = ∑ _σ ∈ u, ν {1} := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
        _ = ∑ σ ∈ u, ν {σ} := Finset.sum_congr rfl fun σ _ ↦ (h_const σ).symm
        _ = ν (⋃ σ ∈ u, ({σ} : Set (Equiv.Perm (Fin N)))) :=
            (measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
              (fun _ _ ↦ MeasurableSet.of_discrete)).symm
        _ = ν Set.univ := by congr 1; ext σ; simp [u]
        _ = 1 := measure_univ
    have hν1 : ν {1} = (N.factorial : ℝ≥0∞)⁻¹ :=
      ENNReal.eq_inv_of_mul_eq_one_left (mul_comm (N.factorial : ℝ≥0∞) (ν {1}) ▸ hsum)
    refine Measure.ext_of_singleton fun σ ↦ ?_
    rw [h_const σ, hν1, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]

/-- Any countable family of mutually independent real random variables $X : \iota \to \Omega \to
\mathbb{R}$ with (possibly heterogeneous) atomless marginal laws $\mu_i$ (`NullSingletonClass`) has
almost surely pairwise distinct values. -/
theorem ae_injective_of_iIndepFun_noAtoms {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} {μ : ι → Measure ℝ} [∀ i, NullSingletonClass (μ i)] {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) (μ i) P) :
    ∀ᵐ ω ∂P, Function.Injective (fun i ↦ X i ω) := by
  have hP_prob : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hpair : ∀ i j : ι, ∀ᵐ ω ∂P, i ≠ j → X i ω ≠ X j ω := fun i j ↦ by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne hij)
    · have hμi : IsProbabilityMeasure (μ i) := (h_law i).isProbabilityMeasure_iff.mp hP_prob
      have hμj : IsProbabilityMeasure (μ j) := (h_law j).isProbabilityMeasure_iff.mp hP_prob
      have hprod : HasLaw (fun ω ↦ (X i ω, X j ω)) ((μ i).prod (μ j)) P :=
        (indepFun_iff_hasLaw_prodMk_prod (h_law i) (h_law j)).mp (h_indep.indepFun hij)
      have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      have hnull : P {ω | X i ω = X j ω} = 0 := by
        rw [hprod.measure_eq (p := fun q : ℝ × ℝ ↦ q.1 = q.2) hdiag_meas,
          Measure.prod_apply hdiag_meas]
        have hslice : ∀ x : ℝ, μ j (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
          have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) := by
            ext y; simp [eq_comm]
          rw [hset, measure_singleton]
        simp_rw [hslice, lintegral_zero]
      have hae : ∀ᵐ ω ∂P, X i ω ≠ X j ω := by
        rw [ae_iff]; simpa only [Classical.not_not] using hnull
      exact hae.mono fun _ h _ ↦ h
  have hall : ∀ᵐ ω ∂P, ∀ i j : ι, i ≠ j → X i ω ≠ X j ω :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hpair i j
  exact hall.mono fun ω hω i j heq ↦ by_contra fun hne ↦ hω i j hne heq

/-- If $X_0, \dots, X_{N-1} : \Omega \to \mathbb{R}$ are mutually independent with a common atomless
law $\mu$, then `fun ω ↦ tupleRank (fun i ↦ X i ω)` has law `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem hasLaw_tupleRank_of_iIndepFun_noAtoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [NullSingletonClass μ] {N : ℕ} {X : Fin N → Ω → ℝ}
    (h_indep : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) μ P) :
    HasLaw (fun ω ↦ tupleRank (fun i ↦ X i ω)) (Equiv.Perm.uniformMeasure (Fin N)) P := by
  have hP_prob : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hZ_meas : AEMeasurable (fun ω i ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (h_law i).aemeasurable
  have h_ident : ∀ i j : Fin N, IdentDistrib (X i) (X j) P P := fun i j ↦
    { aemeasurable_fst := (h_law i).aemeasurable
      aemeasurable_snd := (h_law j).aemeasurable
      map_eq := (h_law i).map_eq.trans (h_law j).map_eq.symm }
  exact hasLaw_tupleRank_of_isExchangeable hZ_meas
    (IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident)
    (ae_injective_of_iIndepFun_noAtoms h_indep h_law)

/-- On the canonical product space $\mu^{\otimes N}$ of any atomless probability measure $\mu$ on
$\mathbb{R}$, `tupleRank` has law `Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem hasLaw_tupleRank_pi_noAtoms (N : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    HasLaw tupleRank (Equiv.Perm.uniformMeasure (Fin N)) (Measure.pi fun _ : Fin N ↦ μ) :=
  hasLaw_tupleRank_of_iIndepFun_noAtoms (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ μ) i).hasLaw

private lemma hasLaw_tupleRank_mul_prod {N : ℕ} (μZ : Measure (Fin N → ℝ))
    [IsProbabilityMeasure μZ] :
    HasLaw (fun p : (Fin N → ℝ) × Equiv.Perm (Fin N) ↦ tupleRank p.1 * p.2)
      (Equiv.Perm.uniformMeasure (Fin N))
      (μZ.prod (Equiv.Perm.uniformMeasure (Fin N))) := by
  let F : (Fin N → ℝ) × Equiv.Perm (Fin N) → Equiv.Perm (Fin N) :=
    (fun q : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦ q.1 * q.2) ∘ Prod.map tupleRank id
  have hF_meas : Measurable F :=
    (measurable_of_countable _).comp (measurable_tupleRank.prodMap measurable_id)
  refine ⟨hF_meas.aemeasurable, Measure.ext_of_singleton fun ρ ↦ ?_⟩
  change (μZ.prod (Equiv.Perm.uniformMeasure (Fin N))).map F {ρ} =
    Equiv.Perm.uniformMeasure (Fin N) {ρ}
  rw [Measure.map_apply hF_meas MeasurableSet.of_discrete,
    Measure.prod_apply (hF_meas MeasurableSet.of_discrete)]
  have hslice : ∀ z : Fin N → ℝ,
      Equiv.Perm.uniformMeasure (Fin N) (Prod.mk z ⁻¹' (F ⁻¹' {ρ})) =
        (N.factorial : ℝ≥0∞)⁻¹ := fun z ↦ by
    have hset : Prod.mk z ⁻¹' (F ⁻¹' {ρ}) = {(tupleRank z)⁻¹ * ρ} := by
      ext τ
      change tupleRank z * τ = ρ ↔ τ = (tupleRank z)⁻¹ * ρ
      exact ⟨fun h ↦ by rw [← h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩
    rw [hset, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]
  simp_rw [hslice]
  rw [lintegral_const, measure_univ, mul_one, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]

/-- If $Z : \Omega \to \mathrm{Fin}\,N \to \mathbb{R}$ is a.e. measurable and a.s. injective, and
$\sigma : \Omega \to \mathrm{Perm}(\mathrm{Fin}\,N)$ is independent of $Z$ with law
`Equiv.Perm.uniformMeasure (Fin N)`, then $Z(\omega) \circ \sigma(\omega)$ has uniform tuple rank
`Equiv.Perm.uniformMeasure (Fin N)`. -/
theorem hasLaw_tupleRank_of_indep_uniformPerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {Z : Ω → Fin N → ℝ} {σ : Ω → Equiv.Perm (Fin N)} (hZ_meas : AEMeasurable Z P)
    (hZ_inj : ∀ᵐ ω ∂P, Function.Injective (Z ω)) (h_indep : IndepFun Z σ P)
    (hσ : HasLaw σ (Equiv.Perm.uniformMeasure (Fin N)) P) :
    HasLaw (fun ω ↦ tupleRank (Z ω ∘ σ ω)) (Equiv.Perm.uniformMeasure (Fin N)) P := by
  have hP_prob : IsProbabilityMeasure P := hσ.isProbabilityMeasure
  have hμZ_prob : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas).mpr hP_prob
  have hprod : HasLaw (fun ω ↦ (Z ω, σ ω))
      ((P.map Z).prod (Equiv.Perm.uniformMeasure (Fin N))) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hZ_meas) hσ).mp h_indep
  have hmul : HasLaw ((fun p : (Fin N → ℝ) × Equiv.Perm (Fin N) ↦ tupleRank p.1 * p.2) ∘
      fun ω ↦ (Z ω, σ ω)) (Equiv.Perm.uniformMeasure (Fin N)) P :=
    (hasLaw_tupleRank_mul_prod (P.map Z)).comp hprod
  exact hmul.congr (hZ_inj.mono fun ω hω ↦ tupleRank_comp_perm_of_injective hω (σ ω))

/-- Pushforward law of `twoSampleRankStat m n a ∘ Z` when `tupleRank ∘ Z` follows
`Equiv.Perm.uniformMeasure (Fin (m + n))`. -/
theorem hasLaw_twoSampleRankStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m n : ℕ) (a : Fin (m + n) → ℝ) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    HasLaw (fun ω ↦ twoSampleRankStat m n a (Z ω))
      ((Equiv.Perm.uniformMeasure (Fin (m + n))).map
        fun σ : Equiv.Perm (Fin (m + n)) ↦ ∑ i : Fin m, a (σ (Fin.castAdd n i))) P :=
  (hasLaw_map (measurable_of_countable
    fun σ : Equiv.Perm (Fin (m + n)) ↦ ∑ i : Fin m, a (σ (Fin.castAdd n i))).aemeasurable).comp hZ

/-- Pushforward law of `linearRankZStat m n a ∘ Z` when `tupleRank ∘ Z` follows
`Equiv.Perm.uniformMeasure (Fin (m + n))`. -/
theorem hasLaw_linearRankZStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m n : ℕ) (a : Fin (m + n) → ℝ) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    HasLaw (fun ω ↦ linearRankZStat m n a (Z ω))
      ((Equiv.Perm.uniformMeasure (Fin (m + n))).map fun σ : Equiv.Perm (Fin (m + n)) ↦
        ((∑ i : Fin m, a (σ (Fin.castAdd n i))) - linearRankMean m a) /
          √(linearRankVar m n a)) P :=
  (hasLaw_map (measurable_of_countable fun σ : Equiv.Perm (Fin (m + n)) ↦
    ((∑ i : Fin m, a (σ (Fin.castAdd n i))) - linearRankMean m a) /
      √(linearRankVar m n a)).aemeasurable).comp hZ

/-- Exact null expectation $\mathbb{E}[T_{m,n}(Z; a)] = \mu_m(a)$ ($0 < m + n$) whenever
`tupleRank ∘ Z` follows `Equiv.Perm.uniformMeasure (Fin (m + n))`. -/
theorem integral_twoSampleRankStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hmn : 0 < m + n) (a : Fin (m + n) → ℝ) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    (∫ ω, twoSampleRankStat m n a (Z ω) ∂P) = linearRankMean m a := by
  let g : Equiv.Perm (Fin (m + n)) → ℝ := fun σ ↦ ∑ i : Fin m, a (σ (Fin.castAdd n i))
  change (∫ ω, (g ∘ fun ω' ↦ tupleRank (Z ω')) ω ∂P) = linearRankMean m a
  rw [hZ.integral_comp (measurable_of_countable g).aestronglyMeasurable,
    integral_sum_castAdd_uniformMeasure hmn a]

/-- Exact null expectation $\mathbb{E}[T_{m,n}(X; a)] = \mu_m(a)$ ($0 < m + n$) for mutually
independent coordinates with a common atomless real law $\mu$. -/
theorem integral_twoSampleRankStat_of_iIndepFun_noAtoms {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [NullSingletonClass μ] {m n : ℕ} (hmn : 0 < m + n)
    (a : Fin (m + n) → ℝ) {X : Fin (m + n) → Ω → ℝ} (h_indep : iIndepFun X P)
    (h_law : ∀ i, HasLaw (X i) μ P) :
    (∫ ω, twoSampleRankStat m n a (fun i ↦ X i ω) ∂P) = linearRankMean m a :=
  integral_twoSampleRankStat_of_hasLaw_uniformMeasure hmn a
    (hasLaw_tupleRank_of_iIndepFun_noAtoms h_indep h_law)

/-- Exact null variance $\mathrm{Var}(T_{m,n}(Z; a)) = \sigma_{m,n}^2(a)$ ($1 < m + n$) whenever
`tupleRank ∘ Z` follows `Equiv.Perm.uniformMeasure (Fin (m + n))`. -/
theorem variance_twoSampleRankStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hmn : 1 < m + n) (a : Fin (m + n) → ℝ) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    variance (fun ω ↦ twoSampleRankStat m n a (Z ω)) P = linearRankVar m n a := by
  let g : Equiv.Perm (Fin (m + n)) → ℝ := fun σ ↦ ∑ i : Fin m, a (σ (Fin.castAdd n i))
  change variance (g ∘ fun ω ↦ tupleRank (Z ω)) P = linearRankVar m n a
  rw [← variance_map (hZ.map_eq ▸ (measurable_of_countable g).aemeasurable) hZ.aemeasurable,
    hZ.map_eq, variance_sum_castAdd_uniformMeasure hmn a]

/-- Exact null variance $\mathrm{Var}(T_{m,n}(X; a)) = \sigma_{m,n}^2(a)$ ($1 < m + n$) for
mutually independent coordinates with a common atomless real law $\mu$. -/
theorem variance_twoSampleRankStat_of_iIndepFun_noAtoms {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [NullSingletonClass μ] {m n : ℕ} (hmn : 1 < m + n)
    (a : Fin (m + n) → ℝ) {X : Fin (m + n) → Ω → ℝ} (h_indep : iIndepFun X P)
    (h_law : ∀ i, HasLaw (X i) μ P) :
    variance (fun ω ↦ twoSampleRankStat m n a (fun i ↦ X i ω)) P = linearRankVar m n a :=
  variance_twoSampleRankStat_of_hasLaw_uniformMeasure hmn a
    (hasLaw_tupleRank_of_iIndepFun_noAtoms h_indep h_law)

/-- Under a uniform rank law ($0 < m + n$), the standardized $Z$-statistic has expectation $0$. -/
theorem integral_linearRankZStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hmn : 0 < m + n) (a : Fin (m + n) → ℝ) {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    (∫ ω, linearRankZStat m n a (Z ω) ∂P) = 0 := by
  have hP_prob : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hint : Integrable (fun ω ↦ twoSampleRankStat m n a (Z ω)) P := by
    let g : Equiv.Perm (Fin (m + n)) → ℝ := fun σ ↦ ∑ i : Fin m, a (σ (Fin.castAdd n i))
    exact hZ.integrable_comp (Equiv.Perm.integrable_uniformMeasure g)
  simp only [linearRankZStat_def]
  rw [integral_div, integral_sub hint (integrable_const _),
    integral_twoSampleRankStat_of_hasLaw_uniformMeasure hmn a hZ]
  simp

/-- Under a uniform rank law with $\sigma_{m,n}^2(a) > 0$, the standardized $Z$-statistic has exact
unit variance $1$. -/
theorem variance_linearRankZStat_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (a : Fin (m + n) → ℝ) (hvar : 0 < linearRankVar m n a)
    {Z : Ω → Fin (m + n) → ℝ}
    (hZ : HasLaw (fun ω ↦ tupleRank (Z ω)) (Equiv.Perm.uniformMeasure (Fin (m + n))) P) :
    variance (fun ω ↦ linearRankZStat m n a (Z ω)) P = 1 := by
  have hP_prob : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmn : 1 < m + n := by
    by_contra! hle
    have h01 : m + n = 0 ∨ m + n = 1 := by omega
    rcases h01 with h0 | h1
    · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
      simp at hvar
    · have hden : (((m + n : ℕ) : ℝ) - 1) = 0 := by rw [h1]; norm_num
      rw [linearRankVar_def, hden, mul_zero, div_zero, zero_mul] at hvar
      exact lt_irrefl 0 hvar
  have haesm : AEStronglyMeasurable (fun ω ↦ twoSampleRankStat m n a (Z ω)) P := by
    let g : Equiv.Perm (Fin (m + n)) → ℝ := fun σ ↦ ∑ i : Fin m, a (σ (Fin.castAdd n i))
    exact ((measurable_of_countable g).comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
  simp only [linearRankZStat_def, div_eq_inv_mul]
  rw [variance_const_mul, variance_sub_const haesm,
    variance_twoSampleRankStat_of_hasLaw_uniformMeasure hmn a hZ, inv_pow,
    Real.sq_sqrt hvar.le, inv_mul_cancel₀ hvar.ne']

/-- Atomic tie sharpness counterexample on $\mathbb{R}^2$: under `Measure.dirac (0 : Fin 2 → ℝ)`
(whose identity map is exchangeable), coordinate ties force `tupleRank 0 = 1`, breaking uniformity
on $\mathrm{Perm}(\mathrm{Fin}\,2)$. -/
theorem not_hasLaw_tupleRank_uniformMeasure_dirac_fin_two :
    ¬ HasLaw tupleRank (Equiv.Perm.uniformMeasure (Fin 2)) (Measure.dirac (0 : Fin 2 → ℝ)) := by
  intro h
  have h0 : tupleRank (0 : Fin 2 → ℝ) = 1 := tupleRank_eq_one_iff_monotone.mpr monotone_const
  have hmass := h.measure_eq (p := (· = (1 : Equiv.Perm (Fin 2)))) MeasurableSet.of_discrete
  rw [Measure.dirac_apply' _ (measurableSet_eq_fun measurable_tupleRank measurable_const),
    Set.indicator_of_mem (by simpa using h0), Pi.one_apply, Set.ofPred_eq_eq_singleton,
    Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin] at hmass
  have htwo : (2 : ℝ≥0∞) = 1 := ENNReal.inv_eq_one.mp hmass.symm
  norm_num at htwo

/-- Product-measure form of the atomic tie sharpness counterexample: under the i.i.d. product
$\delta_0 \otimes \delta_0$ on `Fin 2 → ℝ`, `tupleRank` does not follow
`Equiv.Perm.uniformMeasure (Fin 2)`. -/
theorem not_hasLaw_tupleRank_uniformMeasure_pi_dirac_fin_two :
    ¬ HasLaw tupleRank (Equiv.Perm.uniformMeasure (Fin 2))
        (Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)) := by
  have hpi : (Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)) =
      Measure.dirac (0 : Fin 2 → ℝ) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases h0 : ∀ i : Fin 2, (0 : ℝ) ∈ s i
    · simp [h0]
    · obtain ⟨i, hi⟩ := not_forall.mp h0
      rw [Set.indicator_of_notMem (by simpa using h0),
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
  rw [hpi]
  exact not_hasLaw_tupleRank_uniformMeasure_dirac_fin_two

end UniformRankAndMoments

end ProbabilityTheory
