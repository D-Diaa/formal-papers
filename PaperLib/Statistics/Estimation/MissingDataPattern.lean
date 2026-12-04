module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Missing Data Response Patterns, Observed Subvectors, and Masking Operators

Finite response-pattern combinatorics, type-safe observed coordinate projections into optional
coordinate tuples `(i : ι) → Option (α i)`, masking operators on partially observed records,
discrete response-pattern reparameterization identities, and induced observation σ-algebras.

## Main declarations

- `Statistics.subpatternMasks`, `Statistics.mem_subpatternMasks_iff`,
  `Statistics.sum_card_subpatternMasks`: bounded-cardinality nonempty sub-masks $J_K(r)$ of a
  response pattern $r$ and evaluation multiplicity count.
- `Statistics.superpatternTargets`, `Statistics.mem_superpatternTargets_iff`,
  `Statistics.mem_superpatternTargets_one_iff`: bounded-increment target super-patterns
  $\mathbb{U}_K(r, j)$ containing an unmasked coordinate $j \notin r$.
- `Statistics.erase_eq_erase_iff_forall_ne`, `Statistics.mem_erase_eq_iff_insert_notMem`,
  `Statistics.sum_pattern_erase_insert`, `Statistics.mem_subpatternMasks_and_sdiff_eq_iff`,
  `Statistics.sum_subpatternMasks_pair`: single-coordinate and multi-coordinate pattern
  reparameterization identities exchanging observation-level and pattern-level sums.
- `Statistics.obsProjection`, `Statistics.maskRecord`, `Statistics.obsSupport`: observed coordinate
  projection `r ↦ (i ↦ if i ∈ r then some (x i) else none)` guaranteeing non-access to unobserved
  entries, pattern masking on optional records, and recovery of the observed index set.
- `Statistics.obsPatternMap`, `Statistics.obsMaskedMap`, `Statistics.obsPatternSigma`,
  `Statistics.obsMaskedSigma`: measurability and sub-σ-algebra inclusions for full observed records
  and leave-one-out masked records $(X_{R \ominus e_j}, R_{-j})$.
-/

public section

open MeasureTheory

namespace Statistics

/-! ### Bounded Sub-Masks, Target Super-Patterns, and Reparameterization -/

section PatternCombinatorics

variable {ι : Type*}

/-- Nonempty sub-masks of `r` with cardinality at most `K`, corresponding to $J_K(r)$. -/
def subpatternMasks (r : Finset ι) (K : ℕ) : Finset (Finset ι) :=
  r.powerset.filter fun s ↦ s.Nonempty ∧ s.card ≤ K

/-- Definitional unfolding of `Statistics.subpatternMasks`. -/
lemma subpatternMasks_def (r : Finset ι) (K : ℕ) :
    subpatternMasks r K = r.powerset.filter fun s ↦ s.Nonempty ∧ s.card ≤ K := by rfl

@[simp]
lemma mem_subpatternMasks_iff {r s : Finset ι} {K : ℕ} :
    s ∈ subpatternMasks r K ↔ s ⊆ r ∧ s.Nonempty ∧ s.card ≤ K := by
  simp [subpatternMasks_def]

@[simp]
lemma subpatternMasks_zero (r : Finset ι) :
    subpatternMasks r 0 = ∅ := by
  ext s
  simp only [mem_subpatternMasks_iff, nonpos_iff_eq_zero, Finset.card_eq_zero, Finset.notMem_empty,
    iff_false, not_and]
  intro _ hs hcard
  exact hs.ne_empty hcard

lemma mem_subpatternMasks_one_iff {r s : Finset ι} :
    s ∈ subpatternMasks r 1 ↔ ∃ j ∈ r, s = {j} := by
  simp only [mem_subpatternMasks_iff]
  constructor
  · rintro ⟨hsr, ⟨j, hj⟩, hcard⟩
    refine ⟨j, hsr hj, ?_⟩
    exact Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hj, fun x hx ↦ Finset.card_le_one.mp hcard x hx j hj⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Finset.singleton_subset_iff.mpr hj, Finset.singleton_nonempty j, by simp⟩

/-- Super-patterns `s` containing `insert j r` with at most `K` additional indices beyond `r`,
corresponding to $\mathbb{U}_K(r, j)$. -/
def superpatternTargets [Fintype ι] [DecidableEq ι] (r : Finset ι) (j : ι) (K : ℕ) :
    Finset (Finset ι) :=
  Finset.univ.filter fun s ↦ insert j r ⊆ s ∧ (s \ r).card ≤ K

/-- Definitional unfolding of `Statistics.superpatternTargets`. -/
lemma superpatternTargets_def [Fintype ι] [DecidableEq ι] (r : Finset ι) (j : ι) (K : ℕ) :
    superpatternTargets r j K =
      Finset.univ.filter fun s ↦ insert j r ⊆ s ∧ (s \ r).card ≤ K := by rfl

@[simp]
lemma mem_superpatternTargets_iff [Fintype ι] [DecidableEq ι] {r s : Finset ι} {j : ι} {K : ℕ} :
    s ∈ superpatternTargets r j K ↔ insert j r ⊆ s ∧ (s \ r).card ≤ K := by
  simp [superpatternTargets_def]

lemma mem_superpatternTargets_one_iff [Fintype ι] [DecidableEq ι]
    {r s : Finset ι} {j : ι} (hj : j ∉ r) :
    s ∈ superpatternTargets r j 1 ↔ s = insert j r := by
  rw [mem_superpatternTargets_iff]
  constructor
  · rintro ⟨hsub, hcard⟩
    have hj_sdiff : j ∈ s \ r := Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_self j r), hj⟩
    have hsdiff_eq : s \ r = {j} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hj_sdiff, fun x hx ↦ Finset.card_le_one.mp hcard x hx j hj_sdiff⟩
    ext i
    by_cases hir : i ∈ r
    · simp [hsub (Finset.mem_insert_of_mem hir), hir]
    · have : i ∈ s ↔ i ∈ s \ r := by simp [hir]
      rw [this, hsdiff_eq]
      simp [hir]
  · rintro rfl
    refine ⟨Finset.Subset.rfl, ?_⟩
    have hsdiff : insert j r \ r = {j} := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hi, hni⟩ <;> tauto
      · rintro rfl; exact ⟨Or.inl rfl, hj⟩
    simp [hsdiff]

lemma erase_eq_erase_iff_forall_ne [DecidableEq ι] (r₁ r₂ : Finset ι) (j : ι) :
    r₁.erase j = r₂.erase j ↔ ∀ k ≠ j, (k ∈ r₁ ↔ k ∈ r₂) := by
  simp only [Finset.ext_iff, Finset.mem_erase]
  constructor
  · intro h k hk
    simpa [hk] using h k
  · intro h k
    by_cases hk : k = j
    · simp [hk]
    · simp [hk, h k hk]

lemma mem_erase_eq_iff_insert_notMem [DecidableEq ι] (r s : Finset ι) (j : ι) :
    (j ∈ s ∧ r = s.erase j) ↔ (j ∉ r ∧ s = insert j r) := by
  constructor
  · rintro ⟨hjs, rfl⟩
    exact ⟨Finset.notMem_erase j s, (Finset.insert_erase hjs).symm⟩
  · rintro ⟨hjr, rfl⟩
    exact ⟨Finset.mem_insert_self j r, (Finset.erase_insert hjr).symm⟩

/-- Pointwise reparameterization exchanging an individual-pattern sum over `j ∈ s` with a
target-pattern sum over `r` and unmasked indices `j ∉ r` satisfying `s = insert j r`. -/
theorem sum_pattern_erase_insert [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : Finset ι → ι → M) :
    ∑ j ∈ s, f (s.erase j) j =
      ∑ r : Finset ι, ∑ j ∈ rᶜ, if s = insert j r then f r j else 0 := by
  classical
  have hlhs : ∑ j ∈ s, f (s.erase j) j =
      ∑ j : ι, if j ∈ s then f (s.erase j) j else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext j; simp
  have hrhs1 : (∑ r : Finset ι, ∑ j ∈ rᶜ, if s = insert j r then f r j else 0) =
      ∑ r : Finset ι, ∑ j : ι, if j ∉ r ∧ s = insert j r then f r j else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hc : rᶜ = Finset.univ.filter (fun j : ι ↦ j ∉ r) := by ext j; simp
    rw [hc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ r
    · simp [hj]
    · simp [hj]
  have hrhs : (∑ r : Finset ι, ∑ j ∈ rᶜ, if s = insert j r then f r j else 0) =
      ∑ j : ι, ∑ r : Finset ι, if j ∉ r ∧ s = insert j r then f r j else 0 := by
    rw [hrhs1, Finset.sum_comm]
  rw [hrhs, hlhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjs : j ∈ s
  · simp only [hjs, ↓reduceIte]
    have hex : ∀ r : Finset ι, (j ∉ r ∧ s = insert j r) ↔ r = s.erase j := by
      intro r
      rw [← mem_erase_eq_iff_insert_notMem r s j]
      exact ⟨fun ⟨_, hr⟩ ↦ hr, fun hr ↦ ⟨hjs, hr⟩⟩
    simp_rw [hex]
    simp
  · simp only [hjs, ↓reduceIte]
    refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
    split_ifs with h
    · exact absurd (h.2 ▸ Finset.mem_insert_self j r) hjs
    · rfl

/-- Multi-coordinate masking reparameterization equivalence between sub-masks of `s` and target
super-patterns of `r`. -/
lemma mem_subpatternMasks_and_sdiff_eq_iff [DecidableEq ι] (r s m : Finset ι) (K : ℕ) :
    (m ∈ subpatternMasks s K ∧ r = s \ m) ↔
      (Disjoint m r ∧ m.Nonempty ∧ m.card ≤ K ∧ s = r ∪ m) := by
  simp only [mem_subpatternMasks_iff]
  constructor
  · rintro ⟨⟨hms, hmne, hmcard⟩, rfl⟩
    refine ⟨Finset.disjoint_left.mpr fun k hk hs ↦ (Finset.mem_sdiff.mp hs).2 hk,
      hmne, hmcard, ?_⟩
    exact (Finset.sdiff_union_of_subset hms).symm
  · rintro ⟨hdisj, hmne, hmcard, rfl⟩
    refine ⟨⟨Finset.subset_union_right, hmne, hmcard⟩, ?_⟩
    exact (Finset.union_sdiff_cancel_right hdisj.symm).symm

/-- Alias for `Statistics.mem_subpatternMasks_and_sdiff_eq_iff`. -/
lemma mko_reparameterization_iff [DecidableEq ι] (r s m : Finset ι) (K : ℕ) :
    (m ∈ subpatternMasks s K ∧ r = s \ m) ↔
      (Disjoint m r ∧ m.Nonempty ∧ m.card ≤ K ∧ s = r ∪ m) :=
  mem_subpatternMasks_and_sdiff_eq_iff r s m K

/-- Triple-index reparameterization relating bounded sub-mask sums on `s` to target-pattern
sums indexed by `r`, masked coordinate `j ∉ r`, and masks `m ⊆ rᶜ` with `j ∈ m`, `|m| ≤ K`. -/
theorem sum_subpatternMasks_pair [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (s : Finset ι) (K : ℕ) (f : Finset ι → ι → M) :
    ∑ m ∈ subpatternMasks s K, ∑ j ∈ m, f (s \ m) j =
      ∑ r : Finset ι, ∑ j ∈ rᶜ,
        ∑ m ∈ (rᶜ.powerset.filter fun m ↦ j ∈ m ∧ m.card ≤ K),
          if s = r ∪ m then f r j else 0 := by
  classical
  calc
    ∑ m ∈ subpatternMasks s K, ∑ j ∈ m, f (s \ m) j
        = ∑ m : Finset ι,
            if m ⊆ s ∧ m.Nonempty ∧ m.card ≤ K then ∑ j ∈ m, f (s \ m) j else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext m
            simp
    _ = ∑ m : Finset ι, ∑ j : ι,
          if m ⊆ s ∧ j ∈ m ∧ m.card ≤ K then f (s \ m) j else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm : m ⊆ s ∧ m.card ≤ K
          · by_cases hne : m.Nonempty
            · simp only [hm, hne, true_and, and_true, ↓reduceIte]
              rw [← Finset.sum_filter]
              congr 1; ext j; simp
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              subst hne
              simp
          · simp only [not_and] at hm
            by_cases hsub : m ⊆ s
            · have hcard : ¬ m.card ≤ K := hm hsub
              simp [hsub, hcard]
            · simp [hsub]
    _ = ∑ m : Finset ι, ∑ j : ι, ∑ r : Finset ι,
          if r ⊆ s \ m ∧ s \ m ⊆ r ∧ m ⊆ s ∧ j ∈ m ∧ m.card ≤ K then f r j else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          symm
          have huniq : ∀ r : Finset ι,
              (r ⊆ s \ m ∧ s \ m ⊆ r ∧ m ⊆ s ∧ j ∈ m ∧ m.card ≤ K) ↔
                (r = s \ m ∧ m ⊆ s ∧ j ∈ m ∧ m.card ≤ K) := by
            intro r
            constructor
            · rintro ⟨h1, h2, h3, h4, h5⟩
              exact ⟨Finset.Subset.antisymm h1 h2, h3, h4, h5⟩
            · rintro ⟨rfl, h3, h4, h5⟩
              exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, h3, h4, h5⟩
          simp_rw [huniq]
          by_cases hcond : m ⊆ s ∧ j ∈ m ∧ m.card ≤ K
          · simp only [hcond, and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
          · simp only [hcond, and_false, ↓reduceIte, Finset.sum_const_zero]
    _ = ∑ m : Finset ι, ∑ r : Finset ι, ∑ j : ι,
          if r ⊆ s \ m ∧ s \ m ⊆ r ∧ m ⊆ s ∧ j ∈ m ∧ m.card ≤ K then f r j else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
    _ = ∑ r : Finset ι, ∑ m : Finset ι, ∑ j : ι,
          if r ⊆ s \ m ∧ s \ m ⊆ r ∧ m ⊆ s ∧ j ∈ m ∧ m.card ≤ K then f r j else 0 :=
          Finset.sum_comm
    _ = ∑ r : Finset ι, ∑ j : ι, ∑ m : Finset ι,
          if r ⊆ s \ m ∧ s \ m ⊆ r ∧ m ⊆ s ∧ j ∈ m ∧ m.card ≤ K then f r j else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    _ = ∑ r : Finset ι, ∑ j ∈ rᶜ,
          ∑ m ∈ (rᶜ.powerset.filter fun m ↦ j ∈ m ∧ m.card ≤ K),
            if s = r ∪ m then f r j else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have houter :
              (∑ j : ι, ∑ m : Finset ι,
                if r ⊆ s \ m ∧ s \ m ⊆ r ∧ m ⊆ s ∧ j ∈ m ∧ m.card ≤ K then f r j else 0) =
                ∑ j ∈ rᶜ, ∑ m : Finset ι,
                  if m ⊆ rᶜ ∧ j ∈ m ∧ m.card ≤ K ∧ s = r ∪ m then f r j else 0 := by
            have hcompl : (Finset.univ.filter fun j : ι ↦ j ∉ r) = rᶜ := by
              ext j; simp
            rw [← hcompl, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hjr : j ∈ r
            · simp only [hjr, not_true_eq_false, ↓reduceIte]
              refine Finset.sum_eq_zero fun m _ ↦ ?_
              split_ifs with h
              · exact absurd h.2.2.2.1 (Finset.mem_sdiff.mp (h.1 hjr)).2
              · rfl
            · simp only [hjr, not_false_eq_true, ↓reduceIte]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hcond_eq :
                  (r ⊆ s \ m ∧ s \ m ⊆ r ∧ m ⊆ s ∧ j ∈ m ∧ m.card ≤ K) ↔
                    (m ⊆ rᶜ ∧ j ∈ m ∧ m.card ≤ K ∧ s = r ∪ m) := by
                constructor
                · rintro ⟨h1, h2, h3, h4, h5⟩
                  have hrs : r = s \ m := Finset.Subset.antisymm h1 h2
                  subst hrs
                  refine ⟨?_, h4, h5, (Finset.sdiff_union_of_subset h3).symm⟩
                  intro k hk
                  simp [Finset.mem_sdiff, hk]
                · rintro ⟨hmc, hjm, hcard, rfl⟩
                  have hdisj : Disjoint m r :=
                    Finset.disjoint_left.mpr fun k hk hkr ↦ (Finset.mem_compl.mp (hmc hk)) hkr
                  have hsr : (r ∪ m) \ m = r := Finset.union_sdiff_cancel_right hdisj.symm
                  rw [hsr]
                  exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.subset_union_right,
                    hjm, hcard⟩
              simp only [hcond_eq, hcompl]
          rw [houter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hfil :
              rᶜ.powerset.filter (fun m ↦ j ∈ m ∧ m.card ≤ K) =
                Finset.univ.filter (fun m ↦ m ⊆ rᶜ ∧ j ∈ m ∧ m.card ≤ K) := by
            ext m
            simp [Finset.mem_filter, Finset.mem_powerset]
          rw [hfil, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm1 : m ⊆ rᶜ ∧ j ∈ m ∧ m.card ≤ K <;> by_cases hm2 : s = r ∪ m <;>
            simp [hm1, hm2]

/-- Total coordinate evaluations across all masks in $J_K(r)$ equal
$\sum_{k=1}^{\min(K,|r|)} \binom{|r|}{k} k$. -/
theorem sum_card_subpatternMasks (r : Finset ι) (K : ℕ) :
    ∑ m ∈ subpatternMasks r K, m.card =
      ∑ k ∈ Finset.Icc 1 (min K r.card), r.card.choose k * k := by
  classical
  have hpart :
      ∑ m ∈ subpatternMasks r K, m.card =
        ∑ k ∈ Finset.Icc 1 (min K r.card),
          ∑ _m ∈ r.powersetCard k, k := by
    have hs_eq : subpatternMasks r K =
        (Finset.Icc 1 (min K r.card)).biUnion (fun k ↦ r.powersetCard k) := by
      ext m
      simp only [mem_subpatternMasks_iff, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_powersetCard, Finset.nonempty_iff_ne_empty]
      constructor
      · rintro ⟨hmr, hne, hmK⟩
        refine ⟨m.card, ⟨Nat.succ_le_of_lt (Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr hne)), le_min hmK (Finset.card_le_card hmr)⟩, hmr, rfl⟩
      · rintro ⟨k, ⟨hk1, hkmin⟩, hmr, rfl⟩
        exact ⟨hmr, (Finset.card_pos.mp hk1).ne_empty, le_trans hkmin (min_le_left K r.card)⟩
    rw [hs_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      rw [(Finset.mem_powersetCard.mp hm).2]
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne ?_
      rw [← (Finset.mem_powersetCard.mp hm₁).2, ← (Finset.mem_powersetCard.mp hm₂).2]
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

end PatternCombinatorics

/-! ### Observed Coordinate Projections and Record Masking -/

section ObsProjection

variable {ι : Type*} {α : ι → Type*}

/-- Projection of a full vector `x : (i : ι) → α i` onto the observed pattern `r : Finset ι`,
mapping observed indices `i ∈ r` to `some (x i)` and missing indices `i ∉ r` to `none`.
Because the codomain depends only on `r`, downstream functions of `obsProjection r x` cannot
inspect unobserved entries `x j` for `j ∉ r`. -/
def obsProjection [DecidableEq ι] (r : Finset ι) (x : (i : ι) → α i) (i : ι) : Option (α i) :=
  if i ∈ r then some (x i) else none

/-- Definitional unfolding of `Statistics.obsProjection`. -/
lemma obsProjection_def [DecidableEq ι] (r : Finset ι) (x : (i : ι) → α i) :
    obsProjection r x = fun i ↦ if i ∈ r then some (x i) else none := by rfl

@[simp, grind =]
lemma obsProjection_apply [DecidableEq ι] (r : Finset ι) (x : (i : ι) → α i) (i : ι) :
    obsProjection r x i = if i ∈ r then some (x i) else none := by rfl

lemma obsProjection_of_mem [DecidableEq ι] {r : Finset ι} {i : ι} (hi : i ∈ r)
    (x : (i : ι) → α i) :
    obsProjection r x i = some (x i) := by
  simp [hi]

lemma obsProjection_of_notMem [DecidableEq ι] {r : Finset ι} {i : ι} (hi : i ∉ r)
    (x : (i : ι) → α i) :
    obsProjection r x i = none := by
  simp [hi]

@[simp]
lemma obsProjection_univ [DecidableEq ι] [Fintype ι] (x : (i : ι) → α i) :
    obsProjection Finset.univ x = fun i ↦ some (x i) := by
  ext i; simp

@[simp]
lemma obsProjection_empty [DecidableEq ι] (x : (i : ι) → α i) :
    obsProjection (∅ : Finset ι) x = fun _ ↦ none := by
  ext i; simp

lemma obsProjection_isSome_iff [DecidableEq ι] (r : Finset ι) (x : (i : ι) → α i) (i : ι) :
    (obsProjection r x i).isSome ↔ i ∈ r := by
  by_cases hi : i ∈ r <;> simp [hi]

lemma obsProjection_eq_on_mem [DecidableEq ι] {r : Finset ι} {x y : (i : ι) → α i} :
    obsProjection r x = obsProjection r y ↔ ∀ i ∈ r, x i = y i := by
  simp only [funext_iff, obsProjection_apply]
  constructor
  · intro h i hi
    have := h i
    simpa [hi] using this
  · intro h i
    by_cases hi : i ∈ r <;> simp [hi, h]

/-- Mask a partially observed record `u : (i : ι) → Option (α i)` by clearing the entries indexed
by `m : Finset ι` to `none`. -/
def maskRecord [DecidableEq ι] (m : Finset ι) (u : (i : ι) → Option (α i)) (i : ι) :
    Option (α i) :=
  if i ∈ m then none else u i

/-- Definitional unfolding of `Statistics.maskRecord`. -/
lemma maskRecord_def [DecidableEq ι] (m : Finset ι) (u : (i : ι) → Option (α i)) :
    maskRecord m u = fun i ↦ if i ∈ m then none else u i := by rfl

@[simp, grind =]
lemma maskRecord_apply [DecidableEq ι] (m : Finset ι) (u : (i : ι) → Option (α i)) (i : ι) :
    maskRecord m u i = if i ∈ m then none else u i := by rfl

@[simp]
lemma maskRecord_obsProjection [DecidableEq ι] (m r : Finset ι) (x : (i : ι) → α i) :
    maskRecord m (obsProjection r x) = obsProjection (r \ m) x := by
  ext i
  by_cases him : i ∈ m <;> by_cases hir : i ∈ r <;> simp [him, hir]

lemma maskRecord_singleton_obsProjection [DecidableEq ι] (j : ι) (r : Finset ι)
    (x : (i : ι) → α i) :
    maskRecord {j} (obsProjection r x) = obsProjection (r.erase j) x := by
  rw [maskRecord_obsProjection, Finset.sdiff_singleton_eq_erase]

/-- Observed index set recovered from a partially observed record `u : (i : ι) → Option (α i)`. -/
def obsSupport [Fintype ι] (u : (i : ι) → Option (α i)) : Finset ι :=
  Finset.univ.filter fun i ↦ (u i).isSome

/-- Definitional unfolding of `Statistics.obsSupport`. -/
lemma obsSupport_def [Fintype ι] (u : (i : ι) → Option (α i)) :
    obsSupport u = Finset.univ.filter fun i ↦ (u i).isSome := by rfl

@[simp]
lemma mem_obsSupport_iff [Fintype ι] (u : (i : ι) → Option (α i)) (i : ι) :
    i ∈ obsSupport u ↔ (u i).isSome := by
  simp [obsSupport_def]

@[simp]
lemma obsSupport_obsProjection [Fintype ι] [DecidableEq ι] (r : Finset ι)
    (x : (i : ι) → α i) :
    obsSupport (obsProjection r x) = r := by
  ext i
  simp

@[simp]
lemma obsSupport_maskRecord [Fintype ι] [DecidableEq ι] (m : Finset ι)
    (u : (i : ι) → Option (α i)) :
    obsSupport (maskRecord m u) = obsSupport u \ m := by
  ext i
  by_cases him : i ∈ m <;> simp [him]

end ObsProjection

/-! ### Measurability and Induced Observation σ-Algebras -/

section Measurability

variable {Ω ι : Type*} {α : ι → Type*}
  [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)] [DecidableEq ι]

theorem measurable_obsProjection (r : Finset ι) :
    Measurable (obsProjection (α := α) r) := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i ∈ r
  · have hfn : (fun x : (k : ι) → α k ↦ obsProjection r x i) = fun x ↦ some (x i) := by
      ext x; simp [hi]
    rw [hfn]
    exact Option.measurable_some.comp (measurable_pi_apply i)
  · have hfn : (fun x : (k : ι) → α k ↦ obsProjection r x i) = fun _ ↦ none := by
      ext x; simp [hi]
    rw [hfn]
    exact measurable_const

theorem measurable_maskRecord (m : Finset ι) :
    Measurable (maskRecord (α := α) m) := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i ∈ m
  · have hfn : (fun u : (k : ι) → Option (α k) ↦ maskRecord m u i) = fun _ ↦ none := by
      ext u; simp [hi]
    rw [hfn]
    exact measurable_const
  · have hfn : (fun u : (k : ι) → Option (α k) ↦ maskRecord m u i) = fun u ↦ u i := by
      ext u; simp [hi]
    rw [hfn]
    exact measurable_pi_apply i

omit [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)] in
/-- Full observed-data map `ω ↦ (obsProjection (R ω) (X ω), R ω)`. -/
def obsPatternMap (R : Ω → Finset ι) (X : Ω → (i : ι) → α i) (ω : Ω) :
    ((i : ι) → Option (α i)) × Finset ι :=
  (obsProjection (R ω) (X ω), R ω)

omit [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)] in
/-- Definitional unfolding of `Statistics.obsPatternMap`. -/
lemma obsPatternMap_def (R : Ω → Finset ι) (X : Ω → (i : ι) → α i) :
    obsPatternMap R X = fun ω ↦ (obsProjection (R ω) (X ω), R ω) := by rfl

omit [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)] in
@[simp]
lemma obsPatternMap_apply (R : Ω → Finset ι) (X : Ω → (i : ι) → α i) (ω : Ω) :
    obsPatternMap R X ω = (obsProjection (R ω) (X ω), R ω) := by rfl

omit [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)] in
/-- Leave-one-out masked-data map `ω ↦ (obsProjection ((R ω).erase j) (X ω), (R ω).erase j)`
representing $(X_{R \ominus e_j}, R_{-j})$. -/
def obsMaskedMap (R : Ω → Finset ι) (X : Ω → (i : ι) → α i) (j : ι) (ω : Ω) :
    ((i : ι) → Option (α i)) × Finset ι :=
  (obsProjection ((R ω).erase j) (X ω), (R ω).erase j)

omit [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)] in
/-- Definitional unfolding of `Statistics.obsMaskedMap`. -/
lemma obsMaskedMap_def (R : Ω → Finset ι) (X : Ω → (i : ι) → α i) (j : ι) :
    obsMaskedMap R X j = fun ω ↦ (obsProjection ((R ω).erase j) (X ω), (R ω).erase j) := by rfl

omit [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)] in
@[simp]
lemma obsMaskedMap_apply (R : Ω → Finset ι) (X : Ω → (i : ι) → α i) (j : ι) (ω : Ω) :
    obsMaskedMap R X j ω = (obsProjection ((R ω).erase j) (X ω), (R ω).erase j) := by rfl

private lemma measurable_obsProjection_random [MeasurableSpace (Finset ι)]
    [DiscreteMeasurableSpace (Finset ι)] {R : Ω → Finset ι} {X : Ω → (i : ι) → α i}
    (hR : Measurable R) (hX : Measurable X) :
    Measurable fun ω ↦ obsProjection (R ω) (X ω) := by
  rw [measurable_pi_iff]
  intro i
  have hmem : MeasurableSet {ω : Ω | i ∈ R ω} :=
    hR (MeasurableSet.of_discrete (s := {r : Finset ι | i ∈ r}))
  refine Measurable.ite hmem (Option.measurable_some.comp ((measurable_pi_apply i).comp hX))
    measurable_const

theorem measurable_obsPatternMap [MeasurableSpace (Finset ι)]
    [DiscreteMeasurableSpace (Finset ι)] {R : Ω → Finset ι} {X : Ω → (i : ι) → α i}
    (hR : Measurable R) (hX : Measurable X) :
    Measurable (obsPatternMap R X) :=
  (measurable_obsProjection_random hR hX).prodMk hR

theorem measurable_obsMaskedMap [MeasurableSpace (Finset ι)]
    [DiscreteMeasurableSpace (Finset ι)] {R : Ω → Finset ι} {X : Ω → (i : ι) → α i}
    (hR : Measurable R) (hX : Measurable X) (j : ι) :
    Measurable (obsMaskedMap R X j) := by
  have hR' : Measurable fun ω ↦ (R ω).erase j :=
    (Measurable.of_discrete (f := fun r : Finset ι ↦ r.erase j)).comp hR
  exact measurable_obsPatternMap hR' hX

omit [MeasurableSpace Ω] in
/-- Sub-σ-algebra on `Ω` generated by the full observed record `(X_R, R)`. -/
@[instance_reducible]
def obsPatternSigma [MeasurableSpace (Finset ι)]
    (R : Ω → Finset ι) (X : Ω → (i : ι) → α i) : MeasurableSpace Ω :=
  MeasurableSpace.comap (obsPatternMap R X) inferInstance

omit [MeasurableSpace Ω] in
/-- Definitional unfolding of `Statistics.obsPatternSigma`. -/
lemma obsPatternSigma_def [MeasurableSpace (Finset ι)]
    (R : Ω → Finset ι) (X : Ω → (i : ι) → α i) :
    obsPatternSigma R X = MeasurableSpace.comap (obsPatternMap R X) inferInstance := by rfl

lemma obsPatternSigma_le [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)]
    {R : Ω → Finset ι} {X : Ω → (i : ι) → α i}
    (hR : Measurable R) (hX : Measurable X) :
    obsPatternSigma R X ≤ ‹MeasurableSpace Ω› :=
  (measurable_obsPatternMap hR hX).comap_le

omit [MeasurableSpace Ω] in
/-- Sub-σ-algebra on `Ω` generated by the leave-one-out masked record `(X_{R ⊖ e_j}, R_{-j})`. -/
@[instance_reducible]
def obsMaskedSigma [MeasurableSpace (Finset ι)]
    (R : Ω → Finset ι) (X : Ω → (i : ι) → α i) (j : ι) : MeasurableSpace Ω :=
  MeasurableSpace.comap (obsMaskedMap R X j) inferInstance

omit [MeasurableSpace Ω] in
/-- Definitional unfolding of `Statistics.obsMaskedSigma`. -/
lemma obsMaskedSigma_def [MeasurableSpace (Finset ι)]
    (R : Ω → Finset ι) (X : Ω → (i : ι) → α i) (j : ι) :
    obsMaskedSigma R X j = MeasurableSpace.comap (obsMaskedMap R X j) inferInstance := by rfl

lemma obsMaskedSigma_le [MeasurableSpace (Finset ι)] [DiscreteMeasurableSpace (Finset ι)]
    {R : Ω → Finset ι} {X : Ω → (i : ι) → α i}
    (hR : Measurable R) (hX : Measurable X) (j : ι) :
    obsMaskedSigma R X j ≤ ‹MeasurableSpace Ω› :=
  (measurable_obsMaskedMap hR hX j).comap_le

end Measurability

end Statistics
