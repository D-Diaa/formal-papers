module

public import CslibFrontier.Foundations.Combinatorics.ErdosSzekeres
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone Subsequence Decompositions of Finite Sequences

This module develops the combinatorial theory of decomposing a finite sequence `f : Fin n → α`
valued in a linear order into monotone (non-decreasing or non-increasing) subsequences, together
with the greedy logarithmic approximation bound of Fomin, Kratsch, and Novelli (2002) and the
$O(n^{3/2})$ total-length potential bound derived from the Erdős–Szekeres theorem.

## Main definitions

* `PaperLib.Order.IsMonotoneSubseq`: predicate that a subset of indices supports a monotone or
  antitone restriction of `f`.
* `PaperLib.Order.IsMonotoneCover`: predicate that an indexed family of index subsets covers all
  positions of `f` by monotone subsequences.
* `PaperLib.Order.monotoneDecompNumber`: the minimum number $\mathrm{mon}(f)$ of monotone
  subsequences covering `f`.
* `PaperLib.Order.greedyMonotoneDecomp`: list of monotone subsequences produced by iteratively
  removing a maximum-cardinality monotone subsequence from the remaining indices.
* `PaperLib.Order.greedyMonotoneWork`: total remaining-size work $\sum_j |R_j|$ over the steps
  of `greedyMonotoneDecomp`.

## Main results

* `PaperLib.Order.exists_monotone_subset_card_ge_sqrt`: every nonempty subset of `Fin n` contains
  a monotone subsequence of size at least $\sqrt{|R|}$ (via Erdős–Szekeres).
* `PaperLib.Order.exists_monotone_subset_card_ge_div`: pigeonhole lower bound for a cover by `k`
  monotone subsequences.
* `PaperLib.Order.greedyMonotoneDecomp_cover`: `greedyMonotoneDecomp` partitions `R` into
  monotone subsequences.
* `PaperLib.Order.greedyMonotoneDecomp_length_le`: greedy extraction produces at most
  $\mathrm{mon}(f) \cdot (\lfloor \log_2 n \rfloor + 1)$ subsequences.
* `PaperLib.Order.greedyMonotoneWork_le_rpow`: the total remaining-length sum across greedy
  steps satisfies $\sum_j |R_j| \le |R|^{3/2}$, yielding an $O(n^{3/2} \log n)$ bound on
  $\sum_j |R_j| (\lfloor \log_2 |R_j| \rfloor + 1)$.

## References

* P. Erdős and G. Szekeres, *A combinatorial problem in geometry*, Compositio Mathematica 2 (1935),
  463–470.
* F. V. Fomin, D. Kratsch, and J. Novelli, *Approximating minimum cocolorings*, Information
  Processing Letters 84 (2002), 285–290, doi:10.1016/S0020-0190(02)00288-0.
* B. Yang, J. Chen, E. Lu, and S. Q. Zheng, *A comparative study of efficient algorithms for
  partitioning a sequence into monotone subsequences*, Proc. 4th TAMC, LNCS 4484 (2007), 46–57.
-/

public section

namespace PaperLib.Order

variable {α : Type*} [LinearOrder α]

/-- A finite subset `S ⊆ Fin n` of positions is a monotone subsequence of `f : Fin n → α`
if `f` is either non-decreasing (`MonotoneOn`) or non-increasing (`AntitoneOn`) on `S`. -/
def IsMonotoneSubseq {n : ℕ} (f : Fin n → α) (S : Finset (Fin n)) : Prop :=
  MonotoneOn f S ∨ AntitoneOn f S

/-- An indexed family `D : Fin m → Finset (Fin n)` is a monotone cover of `f : Fin n → α`
if every position belongs to some `D j` and each `D j` is a monotone subsequence of `f`. -/
def IsMonotoneCover {n m : ℕ} (f : Fin n → α) (D : Fin m → Finset (Fin n)) : Prop :=
  (∀ i : Fin n, ∃ j : Fin m, i ∈ D j) ∧ ∀ j : Fin m, IsMonotoneSubseq f (D j)

/-- A subset `R ⊆ Fin n` is covered by `m` monotone subsequences of `f`. -/
def IsMonotoneCoverOn {n : ℕ} (f : Fin n → α) (R : Finset (Fin n)) (m : ℕ) : Prop :=
  ∃ D : Fin m → Finset (Fin n),
    (∀ i ∈ R, ∃ j : Fin m, i ∈ D j) ∧ ∀ j : Fin m, IsMonotoneSubseq f (D j)

/-- The minimum number of monotone subsequences covering `f : Fin n → α`. -/
noncomputable def monotoneDecompNumber {n : ℕ} (f : Fin n → α) : ℕ :=
  sInf {m : ℕ | ∃ D : Fin m → Finset (Fin n), IsMonotoneCover f D}

/-- Characterization of `IsMonotoneSubseq`. -/
theorem isMonotoneSubseq_iff {n : ℕ} (f : Fin n → α) (S : Finset (Fin n)) :
    IsMonotoneSubseq f S ↔ MonotoneOn f S ∨ AntitoneOn f S :=
  Iff.rfl

/-- Any subset of a monotone subsequence is again a monotone subsequence. -/
theorem IsMonotoneSubseq.subset {n : ℕ} {f : Fin n → α} {S T : Finset (Fin n)}
    (hT : IsMonotoneSubseq f T) (hST : S ⊆ T) : IsMonotoneSubseq f S := by
  rcases hT with hm | ha
  · exact Or.inl (hm.mono (Finset.coe_subset.mpr hST))
  · exact Or.inr (ha.mono (Finset.coe_subset.mpr hST))

/-- The empty subset is a monotone subsequence of any sequence. -/
@[simp]
theorem isMonotoneSubseq_empty {n : ℕ} (f : Fin n → α) :
    IsMonotoneSubseq f (∅ : Finset (Fin n)) :=
  Or.inl (by simp [MonotoneOn])

/-- Every singleton subset is a monotone subsequence of any sequence. -/
@[simp]
theorem isMonotoneSubseq_singleton {n : ℕ} (f : Fin n → α) (i : Fin n) :
    IsMonotoneSubseq f ({i} : Finset (Fin n)) :=
  Or.inl (by simp [MonotoneOn])

/-- Every sequence `f : Fin n → α` admits a trivial cover by `n` singleton subsequences. -/
theorem exists_monotoneCover_self {n : ℕ} (f : Fin n → α) :
    ∃ D : Fin n → Finset (Fin n), IsMonotoneCover f D :=
  ⟨fun i => {i}, ⟨fun i => ⟨i, Finset.mem_singleton_self i⟩,
    fun i => isMonotoneSubseq_singleton f i⟩⟩

/-- There exists a monotone cover attaining `monotoneDecompNumber f`. -/
theorem exists_monotoneCover_monotoneDecompNumber {n : ℕ} (f : Fin n → α) :
    ∃ D : Fin (monotoneDecompNumber f) → Finset (Fin n), IsMonotoneCover f D :=
  Nat.sInf_mem (⟨n, exists_monotoneCover_self f⟩ :
    {m : ℕ | ∃ D : Fin m → Finset (Fin n), IsMonotoneCover f D}.Nonempty)

/-- Any monotone cover of size `m` bounds `monotoneDecompNumber f` from above. -/
theorem monotoneDecompNumber_le_of_cover {n m : ℕ} {f : Fin n → α}
    {D : Fin m → Finset (Fin n)} (hD : IsMonotoneCover f D) :
    monotoneDecompNumber f ≤ m :=
  Nat.sInf_le ⟨D, hD⟩

/-- `monotoneDecompNumber f` never exceeds the length `n`. -/
theorem monotoneDecompNumber_le {n : ℕ} (f : Fin n → α) :
    monotoneDecompNumber f ≤ n :=
  Nat.sInf_le (exists_monotoneCover_self f)

/-- Every nonempty sequence requires at least one monotone subsequence. -/
theorem one_le_monotoneDecompNumber {n : ℕ} (hn : 0 < n) (f : Fin n → α) :
    1 ≤ monotoneDecompNumber f := by
  obtain ⟨D, hcov, _⟩ := exists_monotoneCover_monotoneDecompNumber f
  obtain ⟨j, _⟩ := hcov ⟨0, hn⟩
  exact Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ j)

/-- A full monotone cover of `f` restricts to a cover on every subset `R`. -/
theorem isMonotoneCoverOn_of_cover {n m : ℕ} {f : Fin n → α}
    {D : Fin m → Finset (Fin n)} (hD : IsMonotoneCover f D) (R : Finset (Fin n)) :
    IsMonotoneCoverOn f R m :=
  ⟨D, fun i _ => hD.1 i, hD.2⟩

/-- Monotonicity of `IsMonotoneCoverOn` under subsets. -/
theorem IsMonotoneCoverOn.subset {n m : ℕ} {f : Fin n → α} {R₁ R₂ : Finset (Fin n)}
    (h : IsMonotoneCoverOn f R₂ m) (hsub : R₁ ⊆ R₂) : IsMonotoneCoverOn f R₁ m := by
  obtain ⟨D, hcov, hmono⟩ := h
  exact ⟨D, fun i hi => hcov i (hsub hi), hmono⟩

/-- **Pigeonhole lower bound**: if `R` is covered by `k` monotone subsequences of `f` with
`0 < k`, then `R` contains a monotone subsequence `S` satisfying `R.card ≤ k * S.card`. -/
theorem exists_monotone_subset_card_ge_div {n k : ℕ} {f : Fin n → α} {R : Finset (Fin n)}
    (hk : 0 < k) (hcov : IsMonotoneCoverOn f R k) :
    ∃ S ⊆ R, IsMonotoneSubseq f S ∧ R.card ≤ k * S.card := by
  classical
  obtain ⟨D, hDcov, hDmono⟩ := hcov
  have hsub : R ⊆ Finset.univ.biUnion (fun j : Fin k => R ∩ D j) := by
    intro i hi
    obtain ⟨j, hj⟩ := hDcov i hi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_inter.mpr ⟨hi, hj⟩⟩
  have hcard : R.card ≤ ∑ j : Fin k, (R ∩ D j).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨j, -, hjmax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin k => (R ∩ D j).card) hne
  refine ⟨R ∩ D j, Finset.inter_subset_left, (hDmono j).subset Finset.inter_subset_right, ?_⟩
  calc R.card ≤ ∑ t : Fin k, (R ∩ D t).card := hcard
    _ ≤ ∑ _t : Fin k, (R ∩ D j).card := Finset.sum_le_sum fun t _ => hjmax t (Finset.mem_univ t)
    _ = k * (R ∩ D j).card := by simp

/-- **Erdős–Szekeres square-root bound on subsets**: every finite subset `R ⊆ Fin n` contains
a monotone subsequence `S ⊆ R` with `(R.card : ℝ).sqrt ≤ S.card` (equivalently
`R.card ≤ S.card ^ 2`). -/
theorem exists_monotone_subset_sq_ge {n : ℕ} (f : Fin n → α) (R : Finset (Fin n)) :
    ∃ S ⊆ R, IsMonotoneSubseq f S ∧ R.card ≤ S.card ^ 2 := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | hR
  · exact ⟨∅, Finset.Subset.refl _, isMonotoneSubseq_empty f, by simp⟩
  let e : Fin R.card ≃o R := R.orderIsoOfFin rfl
  let g : Fin R.card → α := fun i => f (e i).1
  set r := Nat.sqrt (R.card - 1)
  have hlt : r * r < R.card := by
    have hpos : 0 < R.card := Finset.card_pos.mpr hR
    have hle : r * r ≤ R.card - 1 := Nat.sqrt_le (R.card - 1)
    omega
  have hsq : R.card ≤ (r + 1) ^ 2 := by
    have hlt' : R.card - 1 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt (R.card - 1)
    have hpos : 0 < R.card := Finset.card_pos.mpr hR
    rw [sq]
    omega
  rcases exists_monotoneOn_or_strictAntiOn_of_mul_lt g hlt with
    ⟨t, ht, hmono⟩ | ⟨t, ht, hanti⟩
  · let S : Finset (Fin n) := t.image (fun i => (e i).1)
    have hSR : S ⊆ R := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).2
    have hScard : S.card = t.card :=
      Finset.card_image_of_injective t fun i j hij => e.injective (Subtype.ext hij)
    have hSmono : MonotoneOn f S := by
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hij : i ≤ j := e.le_iff_le.mp (Subtype.mk_le_mk.mpr hxy)
      exact hmono (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij
    refine ⟨S, hSR, Or.inl hSmono, hsq.trans (Nat.pow_le_pow_left ?_ 2)⟩
    omega
  · let S : Finset (Fin n) := t.image (fun i => (e i).1)
    have hSR : S ⊆ R := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).2
    have hScard : S.card = t.card :=
      Finset.card_image_of_injective t fun i j hij => e.injective (Subtype.ext hij)
    have hSanti : AntitoneOn f S := by
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hij : i ≤ j := e.le_iff_le.mp (Subtype.mk_le_mk.mpr hxy)
      exact hanti.antitoneOn (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij
    refine ⟨S, hSR, Or.inr hSanti, hsq.trans (Nat.pow_le_pow_left ?_ 2)⟩
    omega

/-- Real square-root form of `exists_monotone_subset_sq_ge`. -/
theorem exists_monotone_subset_card_ge_sqrt {n : ℕ} (f : Fin n → α) (R : Finset (Fin n)) :
    ∃ S ⊆ R, IsMonotoneSubseq f S ∧ Real.sqrt (R.card : ℝ) ≤ (S.card : ℝ) := by
  obtain ⟨S, hSR, hmono, hsq⟩ := exists_monotone_subset_sq_ge f R
  refine ⟨S, hSR, hmono, ?_⟩
  rw [Real.sqrt_le_left (Nat.cast_nonneg S.card)]
  exact_mod_cast hsq

/-! ### Greedy Longest-Monotone-Subsequence Decomposition -/

/-- A greedy monotone-subsequence extractor for `f : Fin n → α` selects, for every subset
`R : Finset (Fin n)`, a maximum-cardinality monotone subsequence `step R ⊆ R`. -/
structure IsMaxMonotoneStep {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) : Prop where
  /-- The extracted subsequence lies inside the remaining index set. -/
  subset : ∀ R, step R ⊆ R
  /-- The extracted subsequence is monotone (non-decreasing or non-increasing). -/
  isMonotone : ∀ R, IsMonotoneSubseq f (step R)
  /-- The extracted subsequence has maximum cardinality among all monotone subsequences in `R`. -/
  max_card : ∀ R S, S ⊆ R → IsMonotoneSubseq f S → S.card ≤ (step R).card

/-- Every nonempty remaining set loses at least one element under a maximum monotone step. -/
theorem IsMaxMonotoneStep.card_sdiff_lt {n : ℕ} {f : Fin n → α}
    {step : Finset (Fin n) → Finset (Fin n)} (hstep : IsMaxMonotoneStep f step)
    {R : Finset (Fin n)} (hR : R.Nonempty) :
    (R \ step R).card < R.card := by
  obtain ⟨i, hi⟩ := hR
  have h1 : 1 ≤ (step R).card := by
    have := hstep.max_card R {i} (Finset.singleton_subset_iff.mpr hi)
      (isMonotoneSubseq_singleton f i)
    simpa using this
  have hle : (step R).card ≤ R.card := Finset.card_le_card (hstep.subset R)
  rw [Finset.card_sdiff_of_subset (hstep.subset R)]
  omega

/-- Iteratively extract `step R` from `R` until empty, returning the list of extracted
monotone subsequences. -/
def greedyMonotoneDecomp {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step)
    (R : Finset (Fin n)) : List (Finset (Fin n)) :=
  if _hR : R.Nonempty then
    step R :: greedyMonotoneDecomp f step hstep (R \ step R)
  else
    []
termination_by R.card
decreasing_by exact hstep.card_sdiff_lt _hR

/-- Total remaining-length work $\sum_j |R_j|$ accumulated across all steps of
`greedyMonotoneDecomp`. -/
def greedyMonotoneWork {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step)
    (R : Finset (Fin n)) : ℕ :=
  if _hR : R.Nonempty then
    R.card + greedyMonotoneWork f step hstep (R \ step R)
  else
    0
termination_by R.card
decreasing_by exact hstep.card_sdiff_lt _hR

/-- Total weighted work $\sum_j |R_j| (\lfloor \log_2 |R_j| \rfloor + 1)$ across all steps of
`greedyMonotoneDecomp`. -/
def greedyMonotoneLogWork {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step)
    (R : Finset (Fin n)) : ℕ :=
  if _hR : R.Nonempty then
    R.card * (Nat.log 2 R.card + 1) + greedyMonotoneLogWork f step hstep (R \ step R)
  else
    0
termination_by R.card
decreasing_by exact hstep.card_sdiff_lt _hR

/-- Unfolding equation for `greedyMonotoneDecomp` on an empty set. -/
@[simp]
theorem greedyMonotoneDecomp_empty {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step) :
    greedyMonotoneDecomp f step hstep ∅ = [] := by
  rw [greedyMonotoneDecomp]
  simp

/-- Unfolding equation for `greedyMonotoneDecomp` on a nonempty set. -/
theorem greedyMonotoneDecomp_nonempty {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step)
    {R : Finset (Fin n)} (hR : R.Nonempty) :
    greedyMonotoneDecomp f step hstep R =
      step R :: greedyMonotoneDecomp f step hstep (R \ step R) := by
  rw [greedyMonotoneDecomp]
  simp [hR]

/-- Unfolding equation for `greedyMonotoneWork` on an empty set. -/
@[simp]
theorem greedyMonotoneWork_empty {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step) :
    greedyMonotoneWork f step hstep ∅ = 0 := by
  rw [greedyMonotoneWork]
  simp

/-- Unfolding equation for `greedyMonotoneWork` on a nonempty set. -/
theorem greedyMonotoneWork_nonempty {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step)
    {R : Finset (Fin n)} (hR : R.Nonempty) :
    greedyMonotoneWork f step hstep R =
      R.card + greedyMonotoneWork f step hstep (R \ step R) := by
  rw [greedyMonotoneWork]
  simp [hR]

/-- Unfolding equation for `greedyMonotoneLogWork` on an empty set. -/
@[simp]
theorem greedyMonotoneLogWork_empty {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step) :
    greedyMonotoneLogWork f step hstep ∅ = 0 := by
  rw [greedyMonotoneLogWork]
  simp

/-- Unfolding equation for `greedyMonotoneLogWork` on a nonempty set. -/
theorem greedyMonotoneLogWork_nonempty {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step)
    {R : Finset (Fin n)} (hR : R.Nonempty) :
    greedyMonotoneLogWork f step hstep R =
      R.card * (Nat.log 2 R.card + 1) + greedyMonotoneLogWork f step hstep (R \ step R) := by
  rw [greedyMonotoneLogWork]
  simp [hR]

/-- Every subsequence returned by `greedyMonotoneDecomp` is monotone, and together they cover
every element of `R` (and lie inside `R`). -/
theorem greedyMonotoneDecomp_cover {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step)
    (R : Finset (Fin n)) :
    (∀ i ∈ R, ∃ S ∈ greedyMonotoneDecomp f step hstep R, i ∈ S) ∧
    (∀ S ∈ greedyMonotoneDecomp f step hstep R, S ⊆ R ∧ IsMonotoneSubseq f S) := by
  classical
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | _ m ih =>
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp
    · rw [greedyMonotoneDecomp_nonempty f step hstep hR]
      have hlt : (R \ step R).card < m := hcard ▸ hstep.card_sdiff_lt hR
      obtain ⟨ihcov, ihmem⟩ := ih (R \ step R).card hlt (R \ step R) rfl
      refine ⟨fun i hi => ?_, fun S hS => ?_⟩
      · by_cases his : i ∈ step R
        · exact ⟨step R, List.mem_cons_self, his⟩
        · obtain ⟨S, hSm, hiS⟩ := ihcov i (Finset.mem_sdiff.mpr ⟨hi, his⟩)
          exact ⟨S, List.mem_cons_of_mem _ hSm, hiS⟩
      · rcases List.mem_cons.mp hS with rfl | hSm
        · exact ⟨hstep.subset R, hstep.isMonotone R⟩
        · obtain ⟨hSR', hSmono⟩ := ihmem S hSm
          exact ⟨hSR'.trans Finset.sdiff_subset, hSmono⟩

/-- Helper lemma: after `t` greedy removals from `R` covered by `k ≥ 1` monotone subsequences,
the remaining set after `t` steps has cardinality `|R_t|`. -/
private def greedyRem {n : ℕ} (step : Finset (Fin n) → Finset (Fin n)) :
    ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, R => R
  | t + 1, R => greedyRem step t (R \ step R)

private theorem greedyRem_subset {n : ℕ} (step : Finset (Fin n) → Finset (Fin n)) :
    ∀ (t : ℕ) (R : Finset (Fin n)), greedyRem step t R ⊆ R
  | 0, _ => Finset.Subset.refl _
  | t + 1, R => (greedyRem_subset step t (R \ step R)).trans Finset.sdiff_subset

private theorem greedyDecomp_length_le_add {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step) :
    ∀ (t : ℕ) (R : Finset (Fin n)),
      (greedyMonotoneDecomp f step hstep R).length ≤
        t + (greedyMonotoneDecomp f step hstep (greedyRem step t R)).length
  | 0, _ => by simp [greedyRem]
  | t + 1, R => by
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp
    · rw [greedyMonotoneDecomp_nonempty f step hstep hR, List.length_cons, greedyRem]
      have := greedyDecomp_length_le_add f step hstep t (R \ step R)
      omega

/-- After one greedy step from `R` covered by `k ≥ 1` monotone subsequences, the remaining
cardinality satisfies `k * (R \ step R).card ≤ (k - 1) * R.card`. -/
private theorem greedy_one_step_shrink {n k : ℕ} {f : Fin n → α}
    {step : Finset (Fin n) → Finset (Fin n)} (hstep : IsMaxMonotoneStep f step)
    {R : Finset (Fin n)} (hk : 1 ≤ k) (hcov : IsMonotoneCoverOn f R k) :
    k * (R \ step R).card ≤ (k - 1) * R.card := by
  obtain ⟨S, hSR, hSmono, hScard⟩ := exists_monotone_subset_card_ge_div (by omega) hcov
  have hmax : S.card ≤ (step R).card := hstep.max_card R S hSR hSmono
  have hle : (step R).card ≤ R.card := Finset.card_le_card (hstep.subset R)
  rw [Finset.card_sdiff_of_subset (hstep.subset R)]
  have hks : R.card ≤ k * (step R).card := hScard.trans (Nat.mul_le_mul_left k hmax)
  have hsub : k * (R.card - (step R).card) + k * (step R).card = k * R.card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hkm : (k - 1) * R.card + R.card = k * R.card := by
    calc (k - 1) * R.card + R.card = (k - 1 + 1) * R.card := by rw [Nat.add_mul, Nat.one_mul]
      _ = k * R.card := by rw [Nat.sub_add_cancel hk]
  omega

/-- After `k` greedy steps from `R` covered by `k ≥ 1` monotone subsequences, the remaining
cardinality satisfies `2 * (greedyRem step k R).card ≤ R.card` (and is `0` when `R.card = 1`). -/
private theorem greedy_k_steps_halve {n k : ℕ} {f : Fin n → α}
    {step : Finset (Fin n) → Finset (Fin n)} (hstep : IsMaxMonotoneStep f step)
    {R : Finset (Fin n)} (hk : 1 ≤ k) (hcov : IsMonotoneCoverOn f R k) :
    2 * (greedyRem step k R).card ≤ R.card := by
  have hpow : ∀ t, k ^ t * (greedyRem step t R).card ≤ (k - 1) ^ t * R.card := by
    intro t
    induction t generalizing R with
    | zero => simp [greedyRem]
    | succ t ih =>
      rw [greedyRem]
      have h1 := greedy_one_step_shrink hstep hk hcov
      have h2 := ih (R := R \ step R) (hcov.subset Finset.sdiff_subset)
      calc k ^ (t + 1) * (greedyRem step t (R \ step R)).card
          = k * (k ^ t * (greedyRem step t (R \ step R)).card) := by ring
        _ ≤ k * ((k - 1) ^ t * (R \ step R).card) := Nat.mul_le_mul_left k h2
        _ = (k - 1) ^ t * (k * (R \ step R).card) := by ring
        _ ≤ (k - 1) ^ t * ((k - 1) * R.card) := Nat.mul_le_mul_left _ h1
        _ = (k - 1) ^ (t + 1) * R.card := by ring
  have hkk := hpow k
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, one_pow, one_mul, zero_pow (by omega : 1 ≠ 0), zero_mul,
      Nat.le_zero] at hkk
    simp [hkk]
  · have hbern : 2 * (k - 1) ^ k ≤ k ^ k := by
      have hreal : (2 : ℝ) * ((k - 1 : ℕ) : ℝ) ^ k ≤ (k : ℝ) ^ k := by
        have hk1 : (1 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
        have hpos : (0 : ℝ) < (k - 1 : ℕ) := by positivity
        have hnonneg_div : (0 : ℝ) ≤ 1 / ((k - 1 : ℕ) : ℝ) := by positivity
        have hratio : (1 + 1 / ((k - 1 : ℕ) : ℝ)) ^ k = ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ k := by
          congr 1
          have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
          field_simp
          linarith
        have hb : (1 : ℝ) + (k : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)) ≤
            (1 + 1 / ((k - 1 : ℕ) : ℝ)) ^ k := by
          have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((k - 1 : ℕ) : ℝ) by linarith) k
          simpa using this
        have h2le : (2 : ℝ) ≤ 1 + (k : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)) := by
          have hkge : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          have : (1 : ℝ) ≤ (k : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)) := by
            rw [mul_one_div, one_le_div hpos]
            exact hkge
          linarith
        have h2pow : (2 : ℝ) ≤ ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ k := by linarith
        rw [div_pow, le_div_iff₀ (pow_pos hpos k)] at h2pow
        linarith
      exact_mod_cast hreal
    have hmul : 2 * (k ^ k * (greedyRem step k R).card) ≤ k ^ k * R.card := by
      calc 2 * (k ^ k * (greedyRem step k R).card)
          ≤ 2 * ((k - 1) ^ k * R.card) := Nat.mul_le_mul_left 2 hkk
        _ = (2 * (k - 1) ^ k) * R.card := by ring
        _ ≤ k ^ k * R.card := Nat.mul_le_mul_right R.card hbern
    have hkpow_pos : 0 < k ^ k := pow_pos (by omega) k
    have hmul' : k ^ k * (2 * (greedyRem step k R).card) ≤ k ^ k * R.card := by
      simpa [mul_left_comm, mul_assoc] using hmul
    exact Nat.le_of_mul_le_mul_left hmul' hkpow_pos

/-- **Fomin–Kratsch–Novelli logarithmic approximation bound**: if `R` is covered by `k ≥ 1`
monotone subsequences of `f`, then `greedyMonotoneDecomp` extracts at most
`k * (Nat.log 2 R.card + 1)` monotone subsequences. -/
theorem greedyMonotoneDecomp_length_le_of_coverOn {n k : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step)
    (R : Finset (Fin n)) (hk : 1 ≤ k) (hcov : IsMonotoneCoverOn f R k) :
    (greedyMonotoneDecomp f step hstep R).length ≤ k * (Nat.log 2 R.card + 1) := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | _ m ih =>
    subst hcard
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp
    · by_cases hm1 : R.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hm1
        have h1le : 1 ≤ (step {i}).card := by
          have h := hstep.max_card {i} {i} (Finset.Subset.refl _) (isMonotoneSubseq_singleton f i)
          simpa using h
        have hstep_eq : step {i} = {i} :=
          Finset.eq_of_subset_of_card_le (hstep.subset {i}) (by simpa using h1le)
        rw [greedyMonotoneDecomp_nonempty f step hstep ⟨i, Finset.mem_singleton_self i⟩,
          hstep_eq, Finset.sdiff_self, greedyMonotoneDecomp_empty]
        simpa using hk
      · have hm2 : 2 ≤ R.card := by
          have : 0 < R.card := Finset.card_pos.mpr hR
          omega
        set R' := greedyRem step k R
        have hhalve : 2 * R'.card ≤ R.card := greedy_k_steps_halve hstep hk hcov
        have hlt : R'.card < R.card := by omega
        have hrec := ih R'.card hlt R' (hcov.subset (greedyRem_subset step k R)) rfl
        have hstep_len :
            (greedyMonotoneDecomp f step hstep R).length ≤
              k + (greedyMonotoneDecomp f step hstep R').length :=
          greedyDecomp_length_le_add f step hstep k R
        rcases R'.eq_empty_or_nonempty with hR'0 | hR'ne
        · simp only [hR'0, greedyMonotoneDecomp_empty, List.length_nil, add_zero] at hstep_len
          exact hstep_len.trans (Nat.le_mul_of_pos_right k (Nat.succ_pos _))
        · have hlog : Nat.log 2 R'.card + 1 ≤ Nat.log 2 R.card := by
            have h2le : 2 * R'.card ≤ R.card := hhalve
            have hR'pos : 0 < R'.card := Finset.card_pos.mpr hR'ne
            calc Nat.log 2 R'.card + 1 = Nat.log 2 (2 * R'.card) := by
                  rw [mul_comm, Nat.log_mul_base (by decide) hR'pos.ne']
              _ ≤ Nat.log 2 R.card := Nat.log_mono_right h2le
          calc (greedyMonotoneDecomp f step hstep R).length
              ≤ k + (greedyMonotoneDecomp f step hstep R').length := hstep_len
            _ ≤ k + k * (Nat.log 2 R'.card + 1) := Nat.add_le_add_left hrec k
            _ ≤ k + k * Nat.log 2 R.card := Nat.add_le_add_left (Nat.mul_le_mul_left k hlog) k
            _ = k * (Nat.log 2 R.card + 1) := by ring

/-- **Fomin–Kratsch–Novelli bound on full sequences**: for every `f : Fin n → α` with `0 < n`,
`greedyMonotoneDecomp` extracts at most `monotoneDecompNumber f * (Nat.log 2 n + 1)`
monotone subsequences. -/
theorem greedyMonotoneDecomp_length_le {n : ℕ} (hn : 0 < n) (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step) :
    (greedyMonotoneDecomp f step hstep Finset.univ).length ≤
      monotoneDecompNumber f * (Nat.log 2 n + 1) := by
  obtain ⟨D, hD⟩ := exists_monotoneCover_monotoneDecompNumber f
  have h := greedyMonotoneDecomp_length_le_of_coverOn f step hstep Finset.univ
    (one_le_monotoneDecompNumber hn f) (isMonotoneCoverOn_of_cover hD Finset.univ)
  simpa using h

/-- **Potential-function $O(n^{3/2})$ total-length bound**: across all iterations of
`greedyMonotoneDecomp` starting from `R`, the sum of remaining set sizes satisfies
$\sum_j |R_j| \le |R|^{3/2}$. -/
theorem greedyMonotoneWork_le_rpow {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step)
    (R : Finset (Fin n)) :
    (greedyMonotoneWork f step hstep R : ℝ) ≤ (R.card : ℝ) ^ (3 / 2 : ℝ) := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | _ m ih =>
    subst hcard
    rcases R.eq_empty_or_nonempty with rfl | hR
    · norm_num
    · rw [greedyMonotoneWork_nonempty f step hstep hR]
      have hlt : (R \ step R).card < R.card := hstep.card_sdiff_lt hR
      have hih := ih (R \ step R).card hlt (R \ step R) rfl
      obtain ⟨S, hSR, hSmono, hSsqrt⟩ := exists_monotone_subset_card_ge_sqrt f R
      have hmax : (S.card : ℝ) ≤ ((step R).card : ℝ) :=
        Nat.cast_le.mpr (hstep.max_card R S hSR hSmono)
      have hstep_ge : Real.sqrt (R.card : ℝ) ≤ ((step R).card : ℝ) := hSsqrt.trans hmax
      set x : ℝ := Real.sqrt (R.card : ℝ)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hR))
      have hx_ge1 : 1 ≤ x := by
        have h1 : (1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hR
        simpa [x] using Real.sqrt_le_sqrt h1
      have hx_sq : x ^ 2 = (R.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg R.card)
      have hdiff_le : ((R \ step R).card : ℝ) ≤ x * (x - 1) := by
        have hsub : (step R).card ≤ R.card := Finset.card_le_card (hstep.subset R)
        rw [Finset.card_sdiff_of_subset (hstep.subset R), Nat.cast_sub hsub]
        have : x * (x - 1) = (R.card : ℝ) - x := by nlinarith [hx_sq]
        linarith
      have hpot : (x * (x - 1)) ^ (3 / 2 : ℝ) ≤ x ^ 3 - x ^ 2 := by
        have hnonneg : 0 ≤ x * (x - 1) := mul_nonneg hx_pos.le (by linarith)
        have hsqrt_le : Real.sqrt (x * (x - 1)) ≤ x := by
          rw [Real.sqrt_le_left hx_pos.le]
          nlinarith
        have h32 : (x * (x - 1)) ^ (3 / 2 : ℝ) =
            (x * (x - 1)) * Real.sqrt (x * (x - 1)) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hnonneg
            zero_le_one (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
        rw [h32]
        have hmul := mul_le_mul_of_nonneg_left hsqrt_le hnonneg
        nlinarith
      have hx3 : (R.card : ℝ) ^ (3 / 2 : ℝ) = x ^ 3 := by
        rw [← hx_sq, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]
        norm_num
      have hmon : ((R \ step R).card : ℝ) ^ (3 / 2 : ℝ) ≤ (x * (x - 1)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hdiff_le (by norm_num)
      push_cast
      linarith [hih, hmon, hpot, hx_sq, hx3]

/-- **Log-weighted total work bound**: across all iterations of `greedyMonotoneDecomp` starting
from `R`, the log-weighted work satisfies
$\sum_j |R_j| (\lfloor \log_2 |R_j| \rfloor + 1) \le |R|^{3/2} (\lfloor \log_2 |R| \rfloor + 1)$. -/
theorem greedyMonotoneLogWork_le_rpow {n : ℕ} (f : Fin n → α)
    (step : Finset (Fin n) → Finset (Fin n)) (hstep : IsMaxMonotoneStep f step)
    (R : Finset (Fin n)) :
    (greedyMonotoneLogWork f step hstep R : ℝ) ≤
      (R.card : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 R.card + 1 : ℝ) := by
  have hle : greedyMonotoneLogWork f step hstep R ≤
      greedyMonotoneWork f step hstep R * (Nat.log 2 R.card + 1) := by
    induction hcard : R.card using Nat.strong_induction_on generalizing R with
    | _ m ih =>
      subst hcard
      rcases R.eq_empty_or_nonempty with rfl | hR
      · simp
      · rw [greedyMonotoneLogWork_nonempty f step hstep hR,
          greedyMonotoneWork_nonempty f step hstep hR]
        have hlt : (R \ step R).card < R.card := hstep.card_sdiff_lt hR
        have hih := ih (R \ step R).card hlt (R \ step R) rfl
        have hlog : Nat.log 2 (R \ step R).card + 1 ≤ Nat.log 2 R.card + 1 :=
          Nat.add_le_add_right (Nat.log_mono_right (Finset.card_le_card Finset.sdiff_subset)) 1
        calc R.card * (Nat.log 2 R.card + 1) + greedyMonotoneLogWork f step hstep (R \ step R)
            ≤ R.card * (Nat.log 2 R.card + 1) +
                greedyMonotoneWork f step hstep (R \ step R) *
                  (Nat.log 2 (R \ step R).card + 1) := Nat.add_le_add_left hih _
          _ ≤ R.card * (Nat.log 2 R.card + 1) +
                greedyMonotoneWork f step hstep (R \ step R) *
                  (Nat.log 2 R.card + 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hlog) _
          _ = (R.card + greedyMonotoneWork f step hstep (R \ step R)) *
                (Nat.log 2 R.card + 1) := by ring
  calc (greedyMonotoneLogWork f step hstep R : ℝ)
      ≤ ((greedyMonotoneWork f step hstep R * (Nat.log 2 R.card + 1) : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ = (greedyMonotoneWork f step hstep R : ℝ) * (Nat.log 2 R.card + 1 : ℝ) := by push_cast; rfl
    _ ≤ (R.card : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 R.card + 1 : ℝ) :=
        mul_le_mul_of_nonneg_right (greedyMonotoneWork_le_rpow f step hstep R) (by positivity)

/-! ### Private Non-Degenerate Sanity Example -/

private example : monotoneDecompNumber (fun i : Fin 4 => if i.1 % 2 = 0 then (0 : ℤ) else 1) ≤ 2 :=
  monotoneDecompNumber_le_of_cover (D := fun j : Fin 2 =>
    if j.1 = 0 then ({0, 2} : Finset (Fin 4)) else ({1, 3} : Finset (Fin 4)))
    ⟨fun i => by
      fin_cases i
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩,
     fun j => by
      fin_cases j <;> left <;> intro a ha b hb _ <;>
        fin_cases a <;> fin_cases b <;> simp at ha hb ⊢⟩

end PaperLib.Order
