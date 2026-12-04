module

public import PaperLib.Combinatorics.IPSet.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Tactic.Linarith

/-!
# Hindman's Sumsequence Theorem and IP-Sets in Semigroups

This module formalizes ordered finite subset sums, sumsequences, the Hindman--Strauss
sumsequence partition theorem (`[HS, Theorem 5.14]`), and Furstenberg--Galvin--Hindman IP-set
partition regularity (`[Furst, Proposition 8.13]`) over arbitrary additive semigroups, bridging
`Finset ℕ`-indexed finite-sum sets `Hindman.finiteSums` with the canonical `Set.IsIPSet` carrier
from `PaperLib.Combinatorics.IPSet.Basic`:

1. **Ordered finite subset sums (`Hindman.finsetSum`)**: For any additive semigroup `(S, +)`,
   sequence `a : ℕ → S`, and nonempty finite index set `F : Finset ℕ`, `Hindman.finsetSum a F hF`
   sums `a i` in strictly increasing index order `i ∈ F` via `WithZero S`, together with
   singleton, ordered-union, insertion, `max'`/`min'` decomposition, semigroup homomorphism, and
   congruence lemmas.
2. **Finite-sum sets (`Hindman.finiteSums`, `Hindman.finiteSumsFrom`, `Hindman.finiteSumsBelow`)**:
   Full, tail, and bounded finite-sum sets, the finite-tail decomposition
   `Hindman.finiteSums_eq_union_split`, and preservation of infinitude under tail restriction
   `Hindman.infinite_finiteSumsFrom`.
3. **Sumsequences (`Hindman.IsSumsequence`)**: Block-sum subsequences `b` of `a`, reflexivity,
   transitivity, strict-monotone and shift extraction, finite-sum inclusion, tail membership, and
   greedy injective sumsequence extraction (`Hindman.exists_injective_sumsequence_of_infinite`).
4. **Hindman--Strauss sumsequence partition theorem (`Hindman.exists_sumsequence_mono`)**: Every
   finite coloring of an arbitrary additive semigroup admits a sumsequence `b` of `a` whose
   entire set of finite sums `Hindman.finiteSums b` is monochromatic, proved in Lean with standard
   axioms via an idempotent ultrafilter `p + p = p` in the compact right-topological semigroup of
   cofinite-tail ultrafilters on `Finset ℕ` (Galvin--Glazer--Ellis).
5. **Bridge to canonical `Set.IsIPSet` and Furstenberg--Galvin--Hindman partition regularity
   (`Set.isIPSet_iff_exists_finiteSums`, `Set.IsIPSet.exists_mono_subset`)**: Equivalence between
   stream-based `Mathlib.Combinatorics.Hindman` `Hindman.FS` / `Set.IsIPSet` and
   `Hindman.finiteSums`, nonemptiness, partition regularity of IP-sets under finite colorings,
   additive subsemigroup IP-set witnesses, and separation witnesses.

## Main declarations

- `Hindman.finsetSum`, `Hindman.finsetSum_def`, `Hindman.coe_finsetSum`,
  `Hindman.finsetSum_singleton`, `Hindman.finsetSum_union_of_lt`, `Hindman.finsetSum_insert_of_lt`,
  `Hindman.finsetSum_insert_of_gt`, `Hindman.finsetSum_eq_add_max'`,
  `Hindman.finsetSum_eq_min'_add`, `Hindman.map_finsetSum`, `Hindman.finsetSum_congr`.
- `Hindman.finiteSums`, `Hindman.finiteSums_def`, `Hindman.mem_finiteSums_iff`,
  `Hindman.finiteSumsFrom`, `Hindman.finiteSumsFrom_def`, `Hindman.mem_finiteSumsFrom_iff`,
  `Hindman.finiteSumsFrom_zero`, `Hindman.finiteSumsFrom_anti`, `Hindman.finiteSumsBelow`,
  `Hindman.finiteSumsBelow_def`, `Hindman.mem_finiteSumsBelow_iff`,
  `Hindman.finite_finiteSumsBelow`, `Hindman.finiteSums_eq_union_split`,
  `Hindman.infinite_finiteSumsFrom`.
- `Hindman.IsSumsequence`, `Hindman.isSumsequence_def`, `Hindman.isSumsequence_iff`,
  `Hindman.IsSumsequence.refl`, `Hindman.IsSumsequence.trans`,
  `Hindman.IsSumsequence.of_strictMono`, `Hindman.IsSumsequence.tail`,
  `Hindman.IsSumsequence.finiteSums_subset`, `Hindman.IsSumsequence.finsetSum_mem_finiteSumsFrom`,
  `Hindman.exists_injective_sumsequence_of_infinite`.
- `Hindman.exists_sumsequence_mono`: Hindman--Strauss sumsequence partition theorem.
- `Hindman.fs_iff_mem_finiteSums`, `Set.isIPSet_iff_exists_finiteSums`,
  `Set.IsIPSet.nonempty`, `Set.IsIPSet.exists_mono_subset`.
- `AddSubsemigroup.coe_isIPSet`, `Set.Ici_one_isIPSet_nat`, `Set.not_isIPSet_odd_nat`,
  `Hindman.exists_nat_coloring_no_mono_sumsequence`: positive and negative sharpness witnesses.
-/

@[expose] public section

open scoped Finset

/-! ### 1. Ordered finite subset sums in an additive semigroup -/

namespace Hindman

section FinsetSum

variable {S : Type*} [AddSemigroup S]

/-- For a nonempty finite index set `F : Finset ℕ`, the ordered sum of `(a i : WithZero S)` over
`F.sort (· ≤ ·)` is nonzero in `WithZero S`. -/
theorem sum_map_coe_sort_ne_zero (a : ℕ → S) {F : Finset ℕ} (hF : F.Nonempty) :
    ((F.sort (· ≤ ·)).map (fun i ↦ (a i : WithZero S))).sum ≠ 0 := by
  have hne : F.sort (· ≤ ·) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [hF.ne_empty] at hlen
  cases hl : F.sort (· ≤ ·) with
  | nil => exact (hne hl).elim
  | cons k l =>
    simp only [List.map_cons, List.sum_cons]
    cases ((l.map (fun i ↦ (a i : WithZero S))).sum) with
    | zero => simp
    | coe s =>
      rw [← WithZero.coe_add]
      exact WithZero.coe_ne_zero

/-- The ordered finite subset sum `∑_{i ∈ F} a i` in an additive semigroup `(S, +)`, computed in
strictly increasing index order `i ∈ F` via `WithZero S`. -/
def finsetSum (a : ℕ → S) (F : Finset ℕ) (hF : F.Nonempty) : S :=
  WithZero.unzero (sum_map_coe_sort_ne_zero a hF)

/-- Definitional equality for `Hindman.finsetSum`. -/
theorem finsetSum_def (a : ℕ → S) (F : Finset ℕ) (hF : F.Nonempty) :
    finsetSum a F hF = WithZero.unzero (sum_map_coe_sort_ne_zero a hF) :=
  rfl

/-- Embedding `Hindman.finsetSum a F hF` into `WithZero S` yields the ordered list sum along
`F.sort (· ≤ ·)`. -/
@[simp, grind =]
theorem coe_finsetSum (a : ℕ → S) (F : Finset ℕ) (hF : F.Nonempty) :
    ((finsetSum a F hF : S) : WithZero S) =
      ((F.sort (· ≤ ·)).map (fun i ↦ (a i : WithZero S))).sum :=
  WithZero.coe_unzero (sum_map_coe_sort_ne_zero a hF)

/-- The ordered finite subset sum over a singleton `{i}` equals `a i`. -/
@[simp, grind =]
theorem finsetSum_singleton (a : ℕ → S) (i : ℕ) :
    finsetSum a {i} (Finset.singleton_nonempty i) = a i := by
  apply WithZero.coe_inj.mp
  simp

private theorem sort_union_of_lt {F₁ F₂ : Finset ℕ} (hlt : ∀ i ∈ F₁, ∀ j ∈ F₂, i < j) :
    (F₁ ∪ F₂).sort (· ≤ ·) = F₁.sort (· ≤ ·) ++ F₂.sort (· ≤ ·) := by
  let l := F₁.sort (· ≤ ·) ++ F₂.sort (· ≤ ·)
  have hnodup : l.Nodup := by
    refine List.nodup_append.mpr ⟨F₁.sort_nodup _, F₂.sort_nodup _, ?_⟩
    intro i hi j hj hij
    subst hij
    exact (lt_irrefl i) (hlt i ((F₁.mem_sort _).mp hi) i ((F₂.mem_sort _).mp hj))
  have hpair : l.Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨F₁.pairwise_sort _, F₂.pairwise_sort _, ?_⟩
    intro i hi j hj
    exact le_of_lt (hlt i ((F₁.mem_sort _).mp hi) j ((F₂.mem_sort _).mp hj))
  have hto : l.toFinset = F₁ ∪ F₂ := by
    ext x
    simp [l]
  rw [← hto]
  exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair

/-- If every element of `F₁` is strictly less than every element of `F₂`, then the ordered sum
over `F₁ ∪ F₂` splits as `finsetSum a F₁ hF₁ + finsetSum a F₂ hF₂`. -/
theorem finsetSum_union_of_lt (a : ℕ → S) {F₁ F₂ : Finset ℕ} (hF₁ : F₁.Nonempty) (hF₂ : F₂.Nonempty)
    (hlt : ∀ i ∈ F₁, ∀ j ∈ F₂, i < j) :
    finsetSum a (F₁ ∪ F₂) (hF₁.mono Finset.subset_union_left) =
      finsetSum a F₁ hF₁ + finsetSum a F₂ hF₂ := by
  apply WithZero.coe_inj.mp
  rw [WithZero.coe_add, coe_finsetSum, coe_finsetSum, coe_finsetSum, sort_union_of_lt hlt,
    List.map_append, List.sum_append]

/-- Inserting an index `k` strictly smaller than all elements of `F` prepends `a k`. -/
theorem finsetSum_insert_of_lt (a : ℕ → S) {F : Finset ℕ} (hF : F.Nonempty) {k : ℕ}
    (hk : ∀ i ∈ F, k < i) :
    finsetSum a (insert k F) (hF.mono (Finset.subset_insert k F)) = a k + finsetSum a F hF := by
  have hlt : ∀ i ∈ ({k} : Finset ℕ), ∀ j ∈ F, i < j := by
    intro i hi j hj
    rw [Finset.mem_singleton] at hi
    exact hi ▸ hk j hj
  have h := finsetSum_union_of_lt a (Finset.singleton_nonempty k) hF hlt
  simpa [Finset.singleton_union] using h

/-- Inserting an index `k` strictly larger than all elements of `F` appends `a k`. -/
theorem finsetSum_insert_of_gt (a : ℕ → S) {F : Finset ℕ} (hF : F.Nonempty) {k : ℕ}
    (hk : ∀ i ∈ F, i < k) :
    finsetSum a (insert k F) (hF.mono (Finset.subset_insert k F)) = finsetSum a F hF + a k := by
  have hlt : ∀ i ∈ F, ∀ j ∈ ({k} : Finset ℕ), i < j := by
    intro i hi j hj
    rw [Finset.mem_singleton] at hj
    exact hj ▸ hk i hi
  have h := finsetSum_union_of_lt a hF (Finset.singleton_nonempty k) hlt
  simpa [Finset.union_singleton] using h

/-- Splitting off the maximum element of a finite set of cardinality at least `2`. -/
theorem finsetSum_eq_add_max' (a : ℕ → S) {F : Finset ℕ} (hF2 : 2 ≤ F.card) :
    have hF : F.Nonempty := Finset.card_pos.mp (by omega)
    have hF' : (F.erase (F.max' hF)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (F.max'_mem hF)]; omega)
    finsetSum a F hF = finsetSum a (F.erase (F.max' hF)) hF' + a (F.max' hF) := by
  intro hF hF'
  have hlt : ∀ i ∈ F.erase (F.max' hF), i < F.max' hF := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hiF⟩
    exact lt_of_le_of_ne (F.le_max' i hiF) hne
  have h := finsetSum_insert_of_gt a hF' hlt
  simpa [Finset.insert_erase (F.max'_mem hF)] using h

/-- Splitting off the minimum element of a finite set of cardinality at least `2`. -/
theorem finsetSum_eq_min'_add (a : ℕ → S) {F : Finset ℕ} (hF2 : 2 ≤ F.card) :
    have hF : F.Nonempty := Finset.card_pos.mp (by omega)
    have hF' : (F.erase (F.min' hF)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (F.min'_mem hF)]; omega)
    finsetSum a F hF = a (F.min' hF) + finsetSum a (F.erase (F.min' hF)) hF' := by
  intro hF hF'
  have hlt : ∀ i ∈ F.erase (F.min' hF), F.min' hF < i := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hiF⟩
    exact lt_of_le_of_ne (F.min'_le i hiF) hne.symm
  have h := finsetSum_insert_of_lt a hF' hlt
  simpa [Finset.insert_erase (F.min'_mem hF)] using h

private def withZeroAddMonoidHom {T : Type*} [AddSemigroup T] (f : S →ₙ+ T) :
    WithZero S →+ WithZero T where
  toFun := WithZero.recZeroCoe 0 fun s ↦ (f s : WithZero T)
  map_zero' := rfl
  map_add' x y := by
    cases x with
    | zero => simp
    | coe s =>
      cases y with
      | zero => simp
      | coe t => simp [← WithZero.coe_add, map_add]

private theorem withZeroAddMonoidHom_coe {T : Type*} [AddSemigroup T] (f : S →ₙ+ T) (s : S) :
    withZeroAddMonoidHom f (s : WithZero S) = (f s : WithZero T) :=
  rfl

/-- Semigroup homomorphisms commute with `Hindman.finsetSum`. -/
theorem map_finsetSum {T : Type*} [AddSemigroup T] (f : S →ₙ+ T) (a : ℕ → S)
    (F : Finset ℕ) (hF : F.Nonempty) :
    f (finsetSum a F hF) = finsetSum (f ∘ a) F hF := by
  apply WithZero.coe_inj.mp
  rw [← withZeroAddMonoidHom_coe, coe_finsetSum, coe_finsetSum,
    ← List.sum_hom _ (withZeroAddMonoidHom f), List.map_map]
  rfl

/-- Congruence for `Hindman.finsetSum` on elements of `F`. -/
theorem finsetSum_congr {a b : ℕ → S} {F : Finset ℕ} (hF : F.Nonempty)
    (h : ∀ i ∈ F, a i = b i) :
    finsetSum a F hF = finsetSum b F hF := by
  apply WithZero.coe_inj.mp
  simp only [coe_finsetSum]
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i ((F.mem_sort _).mp hi)]

end FinsetSum

/-! ### 2. Finite-sum sets, tail restrictions, and bounded-index decompositions -/

section FiniteSums

variable {S : Type*} [AddSemigroup S]

/-- The set `FS(a)` of all nonempty ordered finite subset sums of `a : ℕ → S`. -/
def finiteSums (a : ℕ → S) : Set S :=
  {s | ∃ (F : Finset ℕ) (hF : F.Nonempty), finsetSum a F hF = s}

/-- Definitional equality for `Hindman.finiteSums`. -/
theorem finiteSums_def (a : ℕ → S) :
    finiteSums a = {s | ∃ (F : Finset ℕ) (hF : F.Nonempty), finsetSum a F hF = s} :=
  rfl

/-- Membership characterization for `Hindman.finiteSums`. -/
@[simp, grind =]
theorem mem_finiteSums_iff {a : ℕ → S} {s : S} :
    s ∈ finiteSums a ↔ ∃ (F : Finset ℕ) (hF : F.Nonempty), finsetSum a F hF = s :=
  Iff.rfl

/-- The set `FS_n(a)` of nonempty ordered finite subset sums of `a` using indices `≥ n`. -/
def finiteSumsFrom (a : ℕ → S) (n : ℕ) : Set S :=
  {s | ∃ (F : Finset ℕ) (hF : F.Nonempty), (∀ i ∈ F, n ≤ i) ∧ finsetSum a F hF = s}

/-- Definitional equality for `Hindman.finiteSumsFrom`. -/
theorem finiteSumsFrom_def (a : ℕ → S) (n : ℕ) :
    finiteSumsFrom a n =
      {s | ∃ (F : Finset ℕ) (hF : F.Nonempty), (∀ i ∈ F, n ≤ i) ∧ finsetSum a F hF = s} :=
  rfl

/-- Membership characterization for `Hindman.finiteSumsFrom`. -/
@[simp, grind =]
theorem mem_finiteSumsFrom_iff {a : ℕ → S} {n : ℕ} {s : S} :
    s ∈ finiteSumsFrom a n ↔
      ∃ (F : Finset ℕ) (hF : F.Nonempty), (∀ i ∈ F, n ≤ i) ∧ finsetSum a F hF = s :=
  Iff.rfl

/-- At `n = 0`, `finiteSumsFrom a 0` coincides with `finiteSums a`. -/
@[simp]
theorem finiteSumsFrom_zero (a : ℕ → S) : finiteSumsFrom a 0 = finiteSums a := by
  ext s
  simp

/-- `finiteSumsFrom a` is antitone in the lower index cutoff `n`. -/
theorem finiteSumsFrom_anti (a : ℕ → S) : Antitone (finiteSumsFrom a) := by
  intro m n hmn s ⟨F, hF, hF_ge, hs⟩
  exact ⟨F, hF, fun i hi ↦ le_trans hmn (hF_ge i hi), hs⟩

/-- The set of nonempty ordered finite subset sums of `a` using indices `< n`. -/
def finiteSumsBelow (a : ℕ → S) (n : ℕ) : Set S :=
  {s | ∃ (F : Finset ℕ) (hF : F.Nonempty), (∀ i ∈ F, i < n) ∧ finsetSum a F hF = s}

/-- Definitional equality for `Hindman.finiteSumsBelow`. -/
theorem finiteSumsBelow_def (a : ℕ → S) (n : ℕ) :
    finiteSumsBelow a n =
      {s | ∃ (F : Finset ℕ) (hF : F.Nonempty), (∀ i ∈ F, i < n) ∧ finsetSum a F hF = s} :=
  rfl

/-- Membership characterization for `Hindman.finiteSumsBelow`. -/
@[simp, grind =]
theorem mem_finiteSumsBelow_iff {a : ℕ → S} {n : ℕ} {s : S} :
    s ∈ finiteSumsBelow a n ↔
      ∃ (F : Finset ℕ) (hF : F.Nonempty), (∀ i ∈ F, i < n) ∧ finsetSum a F hF = s :=
  Iff.rfl

/-- For every cutoff `n`, `finiteSumsBelow a n` is finite. -/
theorem finite_finiteSumsBelow (a : ℕ → S) (n : ℕ) : (finiteSumsBelow a n).Finite := by
  let dom : Finset (Finset ℕ) := (Finset.range n).powerset.filter Finset.Nonempty
  have hsub : finiteSumsBelow a n ⊆
      (dom : Set (Finset ℕ)).image fun F ↦
        if hF : F.Nonempty then finsetSum a F hF else a 0 := by
    rintro s ⟨F, hF, hF_lt, rfl⟩
    refine ⟨F, ?_, by simp [hF]⟩
    simp only [dom, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset]
    exact ⟨fun i hi ↦ Finset.mem_range.mpr (hF_lt i hi), hF⟩
  exact (dom.finite_toSet.image _).subset hsub

/-- Every nonempty finite subset sum splits according to indices `< n` and indices `≥ n`. -/
theorem finiteSums_eq_union_split (a : ℕ → S) (n : ℕ) :
    finiteSums a =
      finiteSumsBelow a n ∪ finiteSumsFrom a n ∪
        {s | ∃ x ∈ finiteSumsBelow a n, ∃ y ∈ finiteSumsFrom a n, x + y = s} := by
  ext s
  simp only [mem_finiteSums_iff, Set.mem_union, mem_finiteSumsBelow_iff, mem_finiteSumsFrom_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨F, hF, rfl⟩
    let F₁ := F.filter fun i ↦ i < n
    let F₂ := F.filter fun i ↦ n ≤ i
    have hunion : F₁ ∪ F₂ = F := by
      ext i
      simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun h ↦ if hi : i < n then Or.inl ⟨h, hi⟩ else Or.inr ⟨h, Nat.le_of_not_lt hi⟩⟩
    have hlt : ∀ i ∈ F₁, ∀ j ∈ F₂, i < j := by
      intro i hi j hj
      rcases Finset.mem_filter.mp hi with ⟨_, hlt_i⟩
      rcases Finset.mem_filter.mp hj with ⟨_, hge_j⟩
      exact lt_of_lt_of_le hlt_i hge_j
    rcases F₁.eq_empty_or_nonempty with h1 | h1
    · have hF2_eq : F₂ = F := by simpa [h1] using hunion
      refine Or.inl (Or.inr ⟨F₂, hF2_eq ▸ hF, fun j hj ↦ (Finset.mem_filter.mp hj).2, ?_⟩)
      congr 1
    · rcases F₂.eq_empty_or_nonempty with h2 | h2
      · have hF1_eq : F₁ = F := by simpa [h2] using hunion
        refine Or.inl (Or.inl ⟨F₁, h1, fun i hi ↦ (Finset.mem_filter.mp hi).2, ?_⟩)
        congr 1
      · refine Or.inr ⟨finsetSum a F₁ h1, ⟨F₁, h1, fun i hi ↦ (Finset.mem_filter.mp hi).2, rfl⟩,
          finsetSum a F₂ h2, ⟨F₂, h2, fun j hj ↦ (Finset.mem_filter.mp hj).2, rfl⟩, ?_⟩
        have hsum := finsetSum_union_of_lt a h1 h2 hlt
        rw [← hsum]
        congr 1
  · rintro ((⟨F, hF, _, rfl⟩ | ⟨F, hF, _, rfl⟩) |
        ⟨x, ⟨F₁, hF₁, hlt₁, rfl⟩, y, ⟨F₂, hF₂, hge₂, rfl⟩, rfl⟩)
    · exact ⟨F, hF, rfl⟩
    · exact ⟨F, hF, rfl⟩
    · refine ⟨F₁ ∪ F₂, hF₁.mono Finset.subset_union_left, ?_⟩
      exact finsetSum_union_of_lt a hF₁ hF₂ fun i hi j hj ↦ lt_of_lt_of_le (hlt₁ i hi) (hge₂ j hj)

/-- If `finiteSums a` is infinite, then `finiteSumsFrom a n` is infinite for every `n : ℕ`. -/
theorem infinite_finiteSumsFrom {a : ℕ → S} (hinf : (finiteSums a).Infinite) (n : ℕ) :
    (finiteSumsFrom a n).Infinite := by
  intro hfin
  have hbelow : (finiteSumsBelow a n).Finite := finite_finiteSumsBelow a n
  have hsumset : {s | ∃ x ∈ finiteSumsBelow a n, ∃ y ∈ finiteSumsFrom a n, x + y = s}.Finite := by
    have hsub : {s | ∃ x ∈ finiteSumsBelow a n, ∃ y ∈ finiteSumsFrom a n, x + y = s} ⊆
        (fun p : S × S ↦ p.1 + p.2) '' (finiteSumsBelow a n ×ˢ finiteSumsFrom a n) := by
      rintro s ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    exact ((hbelow.prod hfin).image _).subset hsub
  have hall : (finiteSums a).Finite := by
    rw [finiteSums_eq_union_split a n]
    exact (hbelow.union hfin).union hsumset
  exact hinf hall

end FiniteSums

/-! ### 3. Sumsequences and greedy injective extraction -/

section Sumsequence

variable {S : Type*} [AddSemigroup S]

/-- `b : ℕ → S` is a *sumsequence* of `a : ℕ → S` if there exists a sequence of nonempty finite
blocks `F k : Finset ℕ` with `max (F k) < min (F (k + 1))` and `b k = finsetSum a (F k) (hF k)`. -/
def IsSumsequence (a b : ℕ → S) : Prop :=
  ∃ (F : ℕ → Finset ℕ) (hF : ∀ k, (F k).Nonempty),
    (∀ k, ∀ i ∈ F k, ∀ j ∈ F (k + 1), i < j) ∧
      ∀ k, b k = finsetSum a (F k) (hF k)

/-- Definitional equality for `Hindman.IsSumsequence`. -/
theorem isSumsequence_def (a b : ℕ → S) :
    IsSumsequence a b =
      (∃ (F : ℕ → Finset ℕ) (hF : ∀ k, (F k).Nonempty),
        (∀ k, ∀ i ∈ F k, ∀ j ∈ F (k + 1), i < j) ∧
          ∀ k, b k = finsetSum a (F k) (hF k)) :=
  rfl

/-- Characterization of `Hindman.IsSumsequence`. -/
@[simp, grind =]
theorem isSumsequence_iff {a b : ℕ → S} :
    IsSumsequence a b ↔
      ∃ (F : ℕ → Finset ℕ) (hF : ∀ k, (F k).Nonempty),
        (∀ k, ∀ i ∈ F k, ∀ j ∈ F (k + 1), i < j) ∧
          ∀ k, b k = finsetSum a (F k) (hF k) :=
  Iff.rfl

private theorem block_lt_of_lt {F : ℕ → Finset ℕ} (hF : ∀ k, (F k).Nonempty)
    (hstep : ∀ k, ∀ i ∈ F k, ∀ j ∈ F (k + 1), i < j) {k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    ∀ i ∈ F k₁, ∀ j ∈ F k₂, i < j := by
  induction k₂, hk using Nat.le_induction with
  | base => exact hstep k₁
  | succ m hkm ih =>
    intro i hi j hj
    rcases hF m with ⟨z, hz⟩
    exact lt_trans (ih i hi z hz) (hstep m z hz j hj)

private theorem block_ge_index {F : ℕ → Finset ℕ} (hF : ∀ k, (F k).Nonempty)
    (hstep : ∀ k, ∀ i ∈ F k, ∀ j ∈ F (k + 1), i < j) :
    ∀ k, ∀ i ∈ F k, k ≤ i := by
  intro k
  induction k with
  | zero => intro _ _; exact Nat.zero_le _
  | succ m ih =>
    intro i hi
    rcases hF m with ⟨z, hz⟩
    have hzm : m ≤ z := ih z hz
    have hzi : z < i := hstep m z hz i hi
    omega

private theorem finsetSum_eq_finsetSum_biUnion {a b : ℕ → S} {F : ℕ → Finset ℕ}
    (hF : ∀ k, (F k).Nonempty) (hstep : ∀ k, ∀ i ∈ F k, ∀ j ∈ F (k + 1), i < j)
    (hb : ∀ k, b k = finsetSum a (F k) (hF k)) {G : Finset ℕ} (hG : G.Nonempty) :
    finsetSum b G hG = finsetSum a (G.biUnion F) (hG.biUnion fun k _ ↦ hF k) := by
  suffices ∀ n (G : Finset ℕ) (hG : G.Nonempty), G.card = n →
      finsetSum b G hG = finsetSum a (G.biUnion F) (hG.biUnion fun k _ ↦ hF k) from
    this G.card G hG rfl
  intro n
  induction n with
  | zero =>
    intro G hG hcard
    exact absurd (Finset.card_pos.mpr hG) (by omega)
  | succ m ih =>
    intro G hG hcard
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hG)) with h1 | hm
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1.symm
      rw [finsetSum_singleton, hb k]
      congr 1
      simp
    · have hG2 : 2 ≤ G.card := by omega
      let k := G.min' hG
      let G' := G.erase k
      have hG' : G'.Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (G.min'_mem hG)]; omega)
      have hcard' : G'.card = m := by
        rw [Finset.card_erase_of_mem (G.min'_mem hG)]
        omega
      have hsplit : finsetSum b G hG = b k + finsetSum b G' hG' := finsetSum_eq_min'_add b hG2
      have hbi : G.biUnion F = F k ∪ G'.biUnion F := by
        have hins : insert k G' = G := Finset.insert_erase (G.min'_mem hG)
        rw [← hins, Finset.biUnion_insert]
      have hlt : ∀ i ∈ F k, ∀ j ∈ G'.biUnion F, i < j := by
        intro i hi j hj
        rcases Finset.mem_biUnion.mp hj with ⟨k', hk', hjk'⟩
        rcases Finset.mem_erase.mp hk' with ⟨hne, hk'G⟩
        have hkk' : k < k' := lt_of_le_of_ne (G.min'_le k' hk'G) hne.symm
        exact block_lt_of_lt hF hstep hkk' i hi j hjk'
      rw [hsplit, hb k, ih G' hG' hcard', ← finsetSum_union_of_lt a (hF k)
        (hG'.biUnion fun r _ ↦ hF r) hlt]
      congr 1
      exact hbi.symm

/-- Every sequence is a sumsequence of itself via singleton blocks `{k}`. -/
theorem IsSumsequence.refl (a : ℕ → S) : IsSumsequence a a :=
  ⟨fun k ↦ {k}, fun k ↦ Finset.singleton_nonempty k,
    fun k _ hi _ hj ↦ by simp only [Finset.mem_singleton] at hi hj; omega,
    fun k ↦ (finsetSum_singleton a k).symm⟩

/-- Being a sumsequence is transitive. -/
theorem IsSumsequence.trans {a b c : ℕ → S} (hab : IsSumsequence a b) (hbc : IsSumsequence b c) :
    IsSumsequence a c := by
  rcases hab with ⟨F, hF, hF_lt, hb⟩
  rcases hbc with ⟨G, hG, hG_lt, hc⟩
  refine ⟨fun k ↦ (G k).biUnion F, fun k ↦ (hG k).biUnion fun r _ ↦ hF r, ?_, ?_⟩
  · intro k i hi j hj
    rcases Finset.mem_biUnion.mp hi with ⟨r₁, hr₁, hir₁⟩
    rcases Finset.mem_biUnion.mp hj with ⟨r₂, hr₂, hjr₂⟩
    exact block_lt_of_lt hF hF_lt (hG_lt k r₁ hr₁ r₂ hr₂) i hir₁ j hjr₂
  · intro k
    rw [hc k, finsetSum_eq_finsetSum_biUnion hF hF_lt hb (hG k)]

/-- Any strictly monotone subsequence is a sumsequence. -/
theorem IsSumsequence.of_strictMono {a : ℕ → S} {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsSumsequence a (a ∘ φ) :=
  ⟨fun k ↦ {φ k}, fun k ↦ Finset.singleton_nonempty (φ k),
    fun k _ hi _ hj ↦ by
      simp only [Finset.mem_singleton] at hi hj
      rw [hi, hj]
      exact hφ (Nat.lt_succ_self k),
    fun k ↦ (finsetSum_singleton a (φ k)).symm⟩

/-- Every tail `fun k ↦ a (k + n)` is a sumsequence of `a`. -/
theorem IsSumsequence.tail (a : ℕ → S) (n : ℕ) : IsSumsequence a (fun k ↦ a (k + n)) :=
  IsSumsequence.of_strictMono fun _ _ h ↦ Nat.add_lt_add_right h n

/-- If `b` is a sumsequence of `a`, then `finiteSums b ⊆ finiteSums a`. -/
theorem IsSumsequence.finiteSums_subset {a b : ℕ → S} (hab : IsSumsequence a b) :
    finiteSums b ⊆ finiteSums a := by
  rcases hab with ⟨F, hF, hF_lt, hb⟩
  rintro s ⟨G, hG, rfl⟩
  exact ⟨G.biUnion F, hG.biUnion fun r _ ↦ hF r,
    (finsetSum_eq_finsetSum_biUnion hF hF_lt hb hG).symm⟩

/-- If `b` is a sumsequence of `a` and `G` is nonempty, then `finsetSum b G hG` lies in
`finiteSumsFrom a (G.min' hG)`. -/
theorem IsSumsequence.finsetSum_mem_finiteSumsFrom {a b : ℕ → S} (hab : IsSumsequence a b)
    {G : Finset ℕ} (hG : G.Nonempty) :
    finsetSum b G hG ∈ finiteSumsFrom a (G.min' hG) := by
  rcases hab with ⟨F, hF, hF_lt, hb⟩
  refine ⟨G.biUnion F, hG.biUnion fun r _ ↦ hF r, ?_,
    (finsetSum_eq_finsetSum_biUnion hF hF_lt hb hG).symm⟩
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨k, hkG, hxk⟩
  exact le_trans (G.min'_le k hkG) (block_ge_index hF hF_lt k x hxk)

private def prefixSeq {α : Type*} (x₀ : α) (step : ℕ → (ℕ → α) → α) : ℕ → (ℕ → α) :=
  Nat.rec (fun _ ↦ x₀) fun k prev r ↦ if r ≤ k then prev r else step k prev

private theorem prefixSeq_agree {α : Type*} (x₀ : α) (step : ℕ → (ℕ → α) → α)
    {m k : ℕ} (hmk : m ≤ k) :
    prefixSeq x₀ step k m = prefixSeq x₀ step m m := by
  induction k, hmk using Nat.le_induction with
  | base => rfl
  | succ r hmr ih =>
    change (if m ≤ r then prefixSeq x₀ step r m else _) = prefixSeq x₀ step m m
    simp [hmr, ih]

private theorem prefixSeq_succ_self {α : Type*} (x₀ : α) (step : ℕ → (ℕ → α) → α) (k : ℕ) :
    prefixSeq x₀ step (k + 1) (k + 1) = step k (prefixSeq x₀ step k) := by
  have hnot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
  change (if k + 1 ≤ k then _ else step k (prefixSeq x₀ step k)) = _
  simp [hnot]

/-- If `finiteSums a` is infinite, then `a` admits an injective sumsequence `b`. -/
theorem exists_injective_sumsequence_of_infinite {a : ℕ → S} (hinf : (finiteSums a).Infinite) :
    ∃ b : ℕ → S, IsSumsequence a b ∧ Function.Injective b := by
  classical
  let Block := Σ' (F : Finset ℕ), F.Nonempty
  have hex : ∀ (prev : Finset S) (N : ℕ),
      ∃ p : Block, (∀ i ∈ p.1, N ≤ i) ∧ finsetSum a p.1 p.2 ∉ prev := by
    intro prev N
    have hdiff : (finiteSumsFrom a N \ (prev : Set S)).Infinite :=
      (infinite_finiteSumsFrom hinf N).sdiff prev.finite_toSet
    rcases hdiff.nonempty with ⟨s, ⟨F, hF, hFN, rfl⟩, hs_not⟩
    exact ⟨⟨F, hF⟩, hFN, by simpa using hs_not⟩
  let step : ℕ → (ℕ → Block) → Block := fun k prev ↦
    let Sprev := (Finset.range (k + 1)).image fun m ↦ finsetSum a (prev m).1 (prev m).2
    let N := (prev k).1.max' (prev k).2 + 1
    (hex Sprev N).choose
  let B : ℕ → Block := fun k ↦ prefixSeq (hex ∅ 0).choose step k k
  have hB_succ : ∀ k, B (k + 1) = step k (prefixSeq (hex ∅ 0).choose step k) :=
    prefixSeq_succ_self _ _
  have hB_lt : ∀ k, ∀ i ∈ (B k).1, ∀ j ∈ (B (k + 1)).1, i < j := by
    intro k i hi j hj
    rw [hB_succ k] at hj
    have hspec := (hex _ ((prefixSeq (hex ∅ 0).choose step k k).1.max'
      (prefixSeq (hex ∅ 0).choose step k k).2 + 1)).choose_spec.1 j hj
    have hi_le : i ≤ (B k).1.max' (B k).2 := (B k).1.le_max' i hi
    change (B k).1.max' (B k).2 + 1 ≤ j at hspec
    omega
  refine ⟨fun k ↦ finsetSum a (B k).1 (B k).2,
    ⟨fun k ↦ (B k).1, fun k ↦ (B k).2, hB_lt, fun _ ↦ rfl⟩, ?_⟩
  suffices hlt_ne : ∀ m r, m < r →
      finsetSum a (B r).1 (B r).2 ≠ finsetSum a (B m).1 (B m).2 by
    intro i j hij
    dsimp only at hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hlt_ne i j hlt).symm
    · rfl
    · exact absurd hij (hlt_ne j i hgt)
  intro m r hmr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmr
  let k := m + d
  let Sprev : Finset S := (Finset.range (k + 1)).image fun u ↦
    finsetSum a (prefixSeq (hex ∅ 0).choose step k u).1
      (prefixSeq (hex ∅ 0).choose step k u).2
  have hspec : finsetSum a (step k (prefixSeq (hex ∅ 0).choose step k)).1
      (step k (prefixSeq (hex ∅ 0).choose step k)).2 ∉ Sprev :=
    (hex Sprev ((prefixSeq (hex ∅ 0).choose step k k).1.max'
      (prefixSeq (hex ∅ 0).choose step k k).2 + 1)).choose_spec.2
  rw [← hB_succ k] at hspec
  intro heq
  apply hspec
  rw [heq]
  refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
  rw [prefixSeq_agree _ _ (by omega : m ≤ k)]

end Sumsequence

/-! ### 4. Galvin--Glazer idempotent ultrafilters and Hindman--Strauss (`[HS, Theorem 5.14]`) -/

section GalvinGlazer

open Filter Set

private def ufUnion (p q : Ultrafilter (Finset ℕ)) : Ultrafilter (Finset ℕ) :=
  p.bind fun F ↦ q.map fun G ↦ F ∪ G

private theorem mem_ufUnion_iff {p q : Ultrafilter (Finset ℕ)} {A : Set (Finset ℕ)} :
    A ∈ ufUnion p q ↔ {F : Finset ℕ | {G : Finset ℕ | F ∪ G ∈ A} ∈ q} ∈ p :=
  Iff.rfl

private theorem ufUnion_assoc (p q r : Ultrafilter (Finset ℕ)) :
    ufUnion (ufUnion p q) r = ufUnion p (ufUnion q r) := by
  apply Ultrafilter.coe_injective
  refine Filter.ext fun A ↦ ?_
  simp only [Ultrafilter.mem_coe, mem_ufUnion_iff]
  apply iff_of_eq
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq]
  apply iff_of_eq
  congr 1
  ext G
  simp only [Set.mem_ofPred_eq, Finset.union_assoc]

private theorem continuous_ufUnion_left (q : Ultrafilter (Finset ℕ)) :
    Continuous fun p : Ultrafilter (Finset ℕ) ↦ ufUnion p q := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨A, rfl⟩
  exact ultrafilter_isOpen_basic {F : Finset ℕ | {G : Finset ℕ | F ∪ G ∈ A} ∈ q}

private def tailFinsets (n : ℕ) : Set (Finset ℕ) :=
  {F : Finset ℕ | F.Nonempty ∧ ∀ x ∈ F, n ≤ x}

private def tailUltrafilters : Set (Ultrafilter (Finset ℕ)) :=
  {p | ∀ n : ℕ, tailFinsets n ∈ p}

private theorem isClosed_tailUltrafilters : IsClosed tailUltrafilters := by
  have heq : tailUltrafilters = ⋂ n : ℕ, {p : Ultrafilter (Finset ℕ) | tailFinsets n ∈ p} := by
    ext p
    simp [tailUltrafilters]
  rw [heq]
  exact isClosed_iInter fun n ↦ ultrafilter_isClosed_basic (tailFinsets n)

private theorem nonempty_tailUltrafilters : tailUltrafilters.Nonempty := by
  let S : Set (Set (Finset ℕ)) := Set.range tailFinsets
  have hfip : ∀ T : Finset (Set (Finset ℕ)),
      (↑T : Set (Set (Finset ℕ))) ⊆ S → (⋂₀ (↑T : Set (Set (Finset ℕ)))).Nonempty := by
    intro T hTS
    suffices ∃ N : ℕ, ∀ A ∈ T, ({N} : Finset ℕ) ∈ A by
      rcases this with ⟨N, hN⟩
      exact ⟨{N}, Set.mem_sInter.mpr fun A hAT ↦ hN A hAT⟩
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert A T' _ ih =>
      obtain ⟨N', hN'⟩ := ih fun B hBT' ↦ hTS (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_coe.mp hBT')))
      rcases hTS (Finset.mem_coe.mpr (Finset.mem_insert_self A T')) with ⟨n, rfl⟩
      refine ⟨max n N', fun B hB ↦ ?_⟩
      rcases Finset.mem_insert.mp hB with rfl | hBT'
      · exact ⟨Finset.singleton_nonempty _, fun x hx ↦ by simp at hx; omega⟩
      · rcases hTS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hBT')) with ⟨m, rfl⟩
        have hm : ({N'} : Finset ℕ) ∈ tailFinsets m := hN' (tailFinsets m) hBT'
        have hmN' : m ≤ N' := hm.2 N' (Finset.mem_singleton_self N')
        exact ⟨Finset.singleton_nonempty _, fun x hx ↦ by simp at hx; omega⟩
  obtain ⟨p, hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hfip
  exact ⟨p, fun n ↦ hp ⟨n, rfl⟩⟩

private theorem ufUnion_mem_tailUltrafilters {p q : Ultrafilter (Finset ℕ)}
    (hp : p ∈ tailUltrafilters) (hq : q ∈ tailUltrafilters) :
    ufUnion p q ∈ tailUltrafilters := by
  intro n
  rw [mem_ufUnion_iff]
  refine Filter.mem_of_superset (hp n) ?_
  intro F hF
  refine Filter.mem_of_superset (hq n) ?_
  intro G hG
  refine ⟨hF.1.mono Finset.subset_union_left, ?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hxF | hxG
  · exact hF.2 x hxF
  · exact hG.2 x hxG

private theorem exists_idempotent_in_tailUltrafilters :
    ∃ p ∈ tailUltrafilters, ufUnion p p = p := by
  let Semigroups : Set (Set (Ultrafilter (Finset ℕ))) :=
    {L | L ⊆ tailUltrafilters ∧ L.Nonempty ∧ IsClosed L ∧
      ∀ p ∈ L, ∀ q ∈ L, ufUnion p q ∈ L}
  have hK : tailUltrafilters ∈ Semigroups :=
    ⟨Subset.rfl, nonempty_tailUltrafilters, isClosed_tailUltrafilters,
      fun _ hp _ hq ↦ ufUnion_mem_tailUltrafilters hp hq⟩
  obtain ⟨M, hMK, hM_min⟩ := zorn_superset_nonempty Semigroups (fun C hCS hC ⟨L₀, hL₀C⟩ ↦ by
    refine ⟨⋂₀ C, ⟨?_, ?_, isClosed_sInter fun L hL ↦ (hCS hL).2.2.1, ?_⟩,
      fun L hL ↦ Set.sInter_subset_of_mem hL⟩
    · exact (Set.sInter_subset_of_mem hL₀C).trans (hCS hL₀C).1
    · by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      let U : Set (Set (Ultrafilter (Finset ℕ))) := (fun L ↦ Lᶜ) '' C
      have hUo : ∀ u ∈ U, IsOpen u := by
        rintro _ ⟨L, hL, rfl⟩
        exact (hCS hL).2.2.1.isOpen_compl
      have hcov : (Set.univ : Set (Ultrafilter (Finset ℕ))) ⊆ ⋃₀ U := by
        intro x _
        have hx : x ∉ ⋂₀ C := by simp [hemp]
        rw [Set.mem_sInter, not_forall] at hx
        rcases hx with ⟨L, hL⟩
        rw [not_imp] at hL
        exact Set.mem_sUnion.mpr ⟨Lᶜ, ⟨L, hL.1, rfl⟩, hL.2⟩
      have hdir : DirectedOn (· ⊆ ·) U := by
        rintro _ ⟨L₁, hL₁, rfl⟩ _ ⟨L₂, hL₂, rfl⟩
        rcases eq_or_ne L₁ L₂ with rfl | hne
        · exact ⟨L₁ᶜ, ⟨L₁, hL₁, rfl⟩, Subset.rfl, Subset.rfl⟩
        · rcases hC hL₁ hL₂ hne with h12 | h21
          · exact ⟨L₁ᶜ, ⟨L₁, hL₁, rfl⟩, Subset.rfl, Set.compl_subset_compl.mpr h12⟩
          · exact ⟨L₂ᶜ, ⟨L₂, hL₂, rfl⟩, Set.compl_subset_compl.mpr h21, Subset.rfl⟩
      obtain ⟨_, ⟨L, hL, rfl⟩, huniv⟩ :=
        isCompact_univ.elim_directedOn_cover U hUo hcov hdir ⟨L₀ᶜ, L₀, hL₀C, rfl⟩
      rcases (hCS hL).2.1 with ⟨x, hxL⟩
      exact huniv (Set.mem_univ x) hxL
    · intro p hp q hq
      exact Set.mem_sInter.mpr fun L hL ↦
        (hCS hL).2.2.2 p (Set.mem_sInter.mp hp L hL) q (Set.mem_sInter.mp hq L hL))
    tailUltrafilters hK
  rcases hM_min.prop with ⟨hM_sub, ⟨p, hpM⟩, hM_closed, hM_mul⟩
  let Mp : Set (Ultrafilter (Finset ℕ)) := (fun x ↦ ufUnion x p) '' M
  have hMp_mem : Mp ∈ Semigroups := by
    refine ⟨?_, ⟨ufUnion p p, p, hpM, rfl⟩,
      (hM_closed.isCompact.image (continuous_ufUnion_left p)).isClosed, ?_⟩
    · rintro _ ⟨x, hxM, rfl⟩
      exact hM_sub (hM_mul x hxM p hpM)
    · rintro _ ⟨x, hxM, rfl⟩ _ ⟨y, hyM, rfl⟩
      refine ⟨ufUnion (ufUnion x p) y, hM_mul _ (hM_mul x hxM p hpM) y hyM, ?_⟩
      exact ufUnion_assoc _ _ _
  have hMp_sub : Mp ⊆ M := by
    rintro _ ⟨x, hxM, rfl⟩
    exact hM_mul x hxM p hpM
  have hMp_eq : Mp = M := hM_min.eq_of_subset hMp_mem hMp_sub
  have hp_in_Mp : p ∈ Mp := hMp_eq.symm ▸ hpM
  rcases hp_in_Mp with ⟨x₀, hx₀M, hx₀p⟩
  let Mpp : Set (Ultrafilter (Finset ℕ)) := {x ∈ M | ufUnion x p = p}
  have hMpp_mem : Mpp ∈ Semigroups := by
    refine ⟨fun x hx ↦ hM_sub hx.1, ⟨x₀, hx₀M, hx₀p⟩, ?_, ?_⟩
    · have heq : Mpp = M ∩ (fun x ↦ ufUnion x p) ⁻¹' {p} := by
        ext x
        simp [Mpp]
      rw [heq]
      exact hM_closed.inter (isClosed_singleton.preimage (continuous_ufUnion_left p))
    · intro x hx y hy
      refine ⟨hM_mul x hx.1 y hy.1, ?_⟩
      rw [ufUnion_assoc, hy.2, hx.2]
  have hMpp_eq : Mpp = M := hM_min.eq_of_subset hMpp_mem fun _ hx ↦ hx.1
  have hp_in_Mpp : p ∈ Mpp := hMpp_eq.symm ▸ hpM
  exact ⟨p, hM_sub hpM, hp_in_Mpp.2⟩

/-- **Hindman--Strauss Sumsequence Partition Theorem (`[HS, Theorem 5.14]`)**:
For any additive semigroup `(S, +)`, any sequence `a : ℕ → S`, and any finite coloring `c : S → κ`,
there exist a sumsequence `b` of `a` and a color `i : κ` such that every element of
`Hindman.finiteSums b` has color `i`. -/
theorem exists_sumsequence_mono {S κ : Type*} [AddSemigroup S] [Finite κ]
    (a : ℕ → S) (c : S → κ) :
    ∃ (b : ℕ → S) (i : κ), IsSumsequence a b ∧ ∀ s ∈ finiteSums b, c s = i := by
  classical
  obtain ⟨p, hpK, hpidem⟩ := exists_idempotent_in_tailUltrafilters
  have hex_color : ∃ i : κ,
      {F : Finset ℕ | ∃ (hF : F.Nonempty), c (finsetSum a F hF) = i} ∈ p := by
    by_cases hκ : Nonempty κ
    · let i₀ := Classical.arbitrary κ
      let col : Finset ℕ → κ := fun F ↦ if hF : F.Nonempty then c (finsetSum a F hF) else i₀
      have hev : ∀ᶠ F in p, ∃ i : κ, col F = i :=
        Filter.Eventually.of_forall fun F ↦ ⟨col F, rfl⟩
      obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp hev
      refine ⟨i, Filter.mem_of_superset (Filter.inter_mem (hpK 0) hi) ?_⟩
      intro F ⟨hF0, hcol⟩
      simp only [col, Set.mem_ofPred_eq] at hcol
      split_ifs at hcol with hF
      · exact ⟨hF, hcol⟩
      · exact absurd hF0.1 hF
    · exfalso
      have h0 : (tailFinsets 0).Nonempty := p.nonempty_of_mem (hpK 0)
      rcases h0 with ⟨F, hF, _⟩
      exact hκ ⟨c (finsetSum a F hF)⟩
  obtain ⟨i, hi⟩ := hex_color
  let star : Set (Finset ℕ) → Set (Finset ℕ) :=
    fun A ↦ {F : Finset ℕ | {G : Finset ℕ | F ∪ G ∈ A} ∈ p}
  have hstar_mem : ∀ {A : Set (Finset ℕ)}, A ∈ p → star A ∈ p := by
    intro A hA
    have hA' : A ∈ ufUnion p p := hpidem.symm ▸ hA
    exact mem_ufUnion_iff.mp hA'
  let A₀ : Set (Finset ℕ) :=
    {F : Finset ℕ | ∃ (hF : F.Nonempty), c (finsetSum a F hF) = i}
  let Good : Set (Finset ℕ) := A₀ ∩ star A₀
  have hGood_mem : Good ∈ p := Filter.inter_mem hi (hstar_mem hi)
  have hGood_step : ∀ {F : Finset ℕ}, F ∈ Good →
      {G : Finset ℕ | F ∪ G ∈ Good} ∈ p := by
    intro F hF
    let B : Set (Finset ℕ) := {G : Finset ℕ | F ∪ G ∈ A₀}
    have hB : B ∈ p := hF.2
    have hBstar : star B ∈ p := hstar_mem hB
    refine Filter.mem_of_superset (Filter.inter_mem hB hBstar) ?_
    intro G ⟨hGB, hGBstar⟩
    refine ⟨hGB, ?_⟩
    have heq : {H : Finset ℕ | G ∪ H ∈ B} = {H : Finset ℕ | F ∪ G ∪ H ∈ A₀} := by
      ext H
      simp only [B, Set.mem_ofPred_eq, Finset.union_assoc]
    change {H : Finset ℕ | F ∪ G ∪ H ∈ A₀} ∈ p
    rw [← heq]
    exact hGBstar
  have hex_next : ∀ (prev : Finset (Finset ℕ)) (N : ℕ),
      (∀ U ∈ prev, U ∈ Good) →
      ∃ F : Finset ℕ, F.Nonempty ∧ (∀ x ∈ F, N ≤ x) ∧ F ∈ Good ∧
        ∀ U ∈ prev, U ∪ F ∈ Good := by
    intro prev N hprev
    let W : Set (Finset ℕ) :=
      tailFinsets N ∩ Good ∩ ⋂ U ∈ prev, {G : Finset ℕ | U ∪ G ∈ Good}
    have hW : W ∈ p := by
      refine Filter.inter_mem (Filter.inter_mem (hpK N) hGood_mem) ?_
      exact (Filter.biInter_finset_mem prev).mpr fun U hU ↦ hGood_step (hprev U hU)
    obtain ⟨F, hFW⟩ := p.nonempty_of_mem hW
    simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hFW
    exact ⟨F, hFW.1.1.1, hFW.1.1.2, hFW.1.2, hFW.2⟩
  let h0 := hex_next ∅ 0 (by simp)
  let step : ℕ → (ℕ → Finset ℕ) → Finset ℕ := fun k prev ↦
    let prevU :=
      ((Finset.range (k + 1)).powerset.filter Finset.Nonempty).image fun I ↦ I.biUnion prev
    let N := (prev k).sup id + 1
    if h : ∀ U ∈ prevU, U ∈ Good then (hex_next prevU N h).choose else ∅
  let F : ℕ → Finset ℕ := fun k ↦ prefixSeq h0.choose step k k
  have hinv : ∀ k,
      (F k).Nonempty ∧
      (∀ r < k, ∀ x ∈ F r, ∀ y ∈ F (r + 1), x < y) ∧
      (∀ I : Finset ℕ, I.Nonempty → (∀ r ∈ I, r ≤ k) → I.biUnion F ∈ Good) := by
    intro k
    induction k with
    | zero =>
      refine ⟨h0.choose_spec.1, fun _ hr ↦ absurd hr (Nat.not_lt_zero _), fun I hI hI0 ↦ ?_⟩
      have hIeq : I = {0} := by
        ext r
        simp only [Finset.mem_singleton]
        refine ⟨fun hr ↦ Nat.le_zero.mp (hI0 r hr), fun hr ↦ ?_⟩
        rcases hI with ⟨z, hz⟩
        have hz0 : z = 0 := Nat.le_zero.mp (hI0 z hz)
        rwa [hr, ← hz0]
      subst hIeq
      simpa [F, prefixSeq] using h0.choose_spec.2.2.1
    | succ k ih =>
      rcases ih with ⟨hFk_ne, hlt_prev, hgood_prev⟩
      let prev := prefixSeq h0.choose step k
      let prevU :=
        ((Finset.range (k + 1)).powerset.filter Finset.Nonempty).image fun I ↦ I.biUnion prev
      have hprevU : ∀ U ∈ prevU, U ∈ Good := by
        intro U hU
        rcases Finset.mem_image.mp hU with ⟨I, hI, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_powerset] at hI
        have hbi_eq : I.biUnion prev = I.biUnion F :=
          Finset.biUnion_congr rfl fun r hr ↦
            prefixSeq_agree _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hI.1 hr)))
        rw [hbi_eq]
        exact hgood_prev I hI.2 fun r hr ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (hI.1 hr))
      have hFk1 : F (k + 1) = (hex_next prevU ((prev k).sup id + 1) hprevU).choose := by
        rw [show F (k + 1) = step k prev from prefixSeq_succ_self _ _ k]
        dsimp only [step, prevU, prev]
        split_ifs with h
        · rfl
        · exact absurd hprevU h
      have hspec := (hex_next prevU ((prev k).sup id + 1) hprevU).choose_spec
      refine ⟨hFk1 ▸ hspec.1, ?_, ?_⟩
      · intro r hr x hx y hy
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hrk | rfl
        · exact hlt_prev r hrk x hx y hy
        · rw [hFk1] at hy
          have hx_le : x ≤ (prev r).sup id := Finset.le_sup (f := id) hx
          have hy_ge : (prev r).sup id + 1 ≤ y := hspec.2.1 y hy
          omega
      · intro I hI hIle
        by_cases hmem : k + 1 ∈ I
        · let I' := I.erase (k + 1)
          have hins : insert (k + 1) I' = I := Finset.insert_erase hmem
          rw [← hins, Finset.biUnion_insert, Finset.union_comm]
          by_cases hI' : I'.Nonempty
          · have hI'_mem : I'.biUnion prev ∈ prevU := by
              refine Finset.mem_image.mpr ⟨I', ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_powerset]
              refine ⟨fun r hr ↦ Finset.mem_range.mpr ?_, hI'⟩
              rcases Finset.mem_erase.mp hr with ⟨_, hrI⟩
              have := hIle r hrI
              omega
            have hI'_eq : I'.biUnion F = I'.biUnion prev := by
              refine Finset.biUnion_congr rfl fun r hr ↦ ?_
              rcases Finset.mem_erase.mp hr with ⟨_, hrI⟩
              have := hIle r hrI
              exact (prefixSeq_agree _ _ (by omega : r ≤ k)).symm
            rw [hI'_eq, hFk1]
            exact hspec.2.2.2 _ hI'_mem
          · rw [Finset.not_nonempty_iff_eq_empty] at hI'
            simp [hI', hFk1, hspec.2.2.1]
        · refine hgood_prev I hI fun r hr ↦ ?_
          have := hIle r hr
          have : r ≠ k + 1 := fun h ↦ hmem (h ▸ hr)
          omega
  have hF : ∀ k, (F k).Nonempty := fun k ↦ (hinv k).1
  have hF_lt : ∀ k, ∀ x ∈ F k, ∀ y ∈ F (k + 1), x < y :=
    fun k ↦ (hinv (k + 1)).2.1 k (Nat.lt_succ_self k)
  let b : ℕ → S := fun k ↦ finsetSum a (F k) (hF k)
  refine ⟨b, i, ⟨F, hF, hF_lt, fun _ ↦ rfl⟩, ?_⟩
  rintro s ⟨G, hG, rfl⟩
  rcases ((hinv (G.max' hG)).2.2 G hG fun r hr ↦ G.le_max' r hr).1 with ⟨_, hcol⟩
  rw [finsetSum_eq_finsetSum_biUnion hF hF_lt (fun _ ↦ rfl) hG]
  exact hcol

end GalvinGlazer

end Hindman

/-! ### 5. Bridge to canonical `Set.IsIPSet` (`[Furst, Proposition 8.13]`) -/

section Bridge

variable {S : Type*} [AddSemigroup S]

private theorem fs_drop_add (x : Stream' S) (k d : ℕ) {s : S}
    (h : Hindman.FS (x.drop (k + d)) s) : Hindman.FS (x.drop k) s := by
  induction d generalizing k with
  | zero => simpa using h
  | succ d ih =>
    have h1 : Hindman.FS (x.drop (k + 1)) s := by
      apply ih (k + 1)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
    have h2 : Hindman.FS (x.drop k).tail s := by
      simpa [Stream'.tail_drop'] using h1
    exact Hindman.FS.of_tail (x.drop k) s h2

private theorem fs_drop_of_finset (x : Stream' S) :
    ∀ (n k : ℕ) (F : Finset ℕ) (hF : F.Nonempty),
      F.card = n → (∀ i ∈ F, k ≤ i) →
        Hindman.FS (x.drop k) (Hindman.finsetSum x.get F hF)
  | 0, _, F, hF, hcard, _ => absurd (Finset.card_pos.mpr hF) (by omega)
  | 1, k, F, hF, hcard, hge => by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Hindman.finsetSum_singleton]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hge i (Finset.mem_singleton_self i))
    exact fs_drop_add x k d (by simpa [Stream'.head] using Hindman.FS.head (x.drop (k + d)))
  | m + 2, k, F, hF, hcard, hge => by
    have hF2 : 2 ≤ F.card := by omega
    let i₀ := F.min' hF
    let F' := F.erase i₀
    have hF' : F'.Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (F.min'_mem hF)]; omega)
    have hcard' : F'.card = m + 1 := by
      rw [Finset.card_erase_of_mem (F.min'_mem hF)]
      omega
    have hge' : ∀ j ∈ F', i₀ + 1 ≤ j := by
      intro j hj
      rcases Finset.mem_erase.mp hj with ⟨hne, hjF⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (F.min'_le j hjF) hne.symm)
    have hrec : Hindman.FS (x.drop i₀).tail (Hindman.finsetSum x.get F' hF') := by
      have h := fs_drop_of_finset x (m + 1) (i₀ + 1) F' hF' hcard' hge'
      simpa [Stream'.tail_drop'] using h
    have hcons : Hindman.FS (x.drop i₀) (Hindman.finsetSum x.get F hF) := by
      rw [Hindman.finsetSum_eq_min'_add x.get hF2]
      simpa [Stream'.head, i₀] using Hindman.FS.cons (x.drop i₀) _ hrec
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hge i₀ (F.min'_mem hF))
    exact fs_drop_add x k d (hd ▸ hcons)

private theorem finsetSum_map_succ (a : ℕ → S) (F : Finset ℕ) (hF : F.Nonempty) :
    let emb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
    Hindman.finsetSum a (F.map emb) hF.map = Hindman.finsetSum (fun n ↦ a (n + 1)) F hF := by
  intro emb
  apply WithZero.coe_inj.mp
  rw [Hindman.coe_finsetSum, Hindman.coe_finsetSum]
  have hsort : (F.map emb).sort (· ≤ ·) = (F.sort (· ≤ ·)).map Nat.succ := by
    let l := (F.sort (· ≤ ·)).map Nat.succ
    have hnodup : l.Nodup := (F.sort_nodup (· ≤ ·)).map Nat.succ_injective
    have hpair : l.Pairwise (· ≤ ·) :=
      (F.pairwise_sort (· ≤ ·)).map Nat.succ (fun _ _ h ↦ Nat.succ_le_succ h)
    have hto : l.toFinset = F.map emb := by
      ext x
      simp [l, emb]
    rw [← hto]
    exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rw [hsort, List.map_map]
  rfl

/-- Stream-based ordered finite sums `Hindman.FS` coincide with membership in
`Hindman.finiteSums`. -/
theorem Hindman.fs_iff_mem_finiteSums (a : ℕ → S) (s : S) :
    Hindman.FS (a : Stream' S) s ↔ s ∈ Hindman.finiteSums a := by
  constructor
  · intro h
    induction h with
    | head y =>
      exact ⟨{0}, Finset.singleton_nonempty 0, Hindman.finsetSum_singleton y.get 0⟩
    | of_tail y m _ ih =>
      obtain ⟨F, hF, rfl⟩ := ih
      let emb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
      refine ⟨F.map emb, hF.map, ?_⟩
      exact finsetSum_map_succ y.get F hF
    | cons y m _ ih =>
      obtain ⟨F, hF, rfl⟩ := ih
      let emb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
      have hlt : ∀ i ∈ F.map emb, 0 < i := by
        intro i hi
        rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
        exact Nat.succ_pos j
      refine ⟨insert 0 (F.map emb), hF.map.mono (Finset.subset_insert 0 _), ?_⟩
      rw [Hindman.finsetSum_insert_of_lt y hF.map hlt]
      exact congrArg (y.head + ·) (finsetSum_map_succ y F hF)
  · rintro ⟨F, hF, rfl⟩
    exact fs_drop_of_finset (a : Stream' S) F.card 0 F hF rfl (fun _ _ ↦ Nat.zero_le _)

/-- A subset `A : Set S` is an IP-set in the sense of `PaperLib.Combinatorics.IPSet.Basic` if
and only if `Hindman.finiteSums a ⊆ A` for some sequence `a : ℕ → S`. -/
theorem Set.isIPSet_iff_exists_finiteSums {A : Set S} :
    A.IsIPSet ↔ ∃ a : ℕ → S, Hindman.finiteSums a ⊆ A := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun s hs ↦ hx s ?_⟩
    exact (Hindman.fs_iff_mem_finiteSums x s).mpr hs
  · rintro ⟨a, ha⟩
    refine ⟨a, fun s hs ↦ ha ?_⟩
    exact (Hindman.fs_iff_mem_finiteSums a s).mp hs

/-- Every IP-set is nonempty. -/
theorem Set.IsIPSet.nonempty {A : Set S} (hA : A.IsIPSet) : A.Nonempty :=
  let ⟨x, hx⟩ := hA
  ⟨x.head, hx x.head (Hindman.FS.head x)⟩

/-- **Furstenberg--Galvin--Hindman Partition Regularity (`[Furst, Proposition 8.13]`)**:
Every finite coloring of an IP-set `A` in an additive semigroup contains a monochromatic IP-set
`B ⊆ A`. -/
theorem Set.IsIPSet.exists_mono_subset {κ : Type*} [Finite κ] {A : Set S} (hA : A.IsIPSet)
    (c : S → κ) :
    ∃ (B : Set S) (i : κ), B ⊆ A ∧ B.IsIPSet ∧ ∀ x ∈ B, c x = i := by
  obtain ⟨a, ha⟩ := Set.isIPSet_iff_exists_finiteSums.mp hA
  obtain ⟨b, i, hab, hb⟩ := Hindman.exists_sumsequence_mono a c
  refine ⟨Hindman.finiteSums b, i, hab.finiteSums_subset.trans ha, ?_, hb⟩
  exact Set.isIPSet_iff_exists_finiteSums.mpr ⟨b, Set.Subset.rfl⟩

end Bridge

/-! ### 6. Sharpness and concrete witnesses -/

section Witnesses

/-- Every nonempty additive subsemigroup `M` of an additive semigroup `S` is an IP-set. -/
theorem AddSubsemigroup.coe_isIPSet {S : Type*} [AddSemigroup S] (M : AddSubsemigroup S)
    [hM : Nonempty M] :
    (M : Set S).IsIPSet := by
  rw [Set.isIPSet_iff_exists_finiteSums]
  refine ⟨fun _ ↦ hM.some.1, ?_⟩
  rintro s ⟨F, hF, rfl⟩
  suffices ∀ n (F : Finset ℕ) (hF : F.Nonempty), F.card = n →
      Hindman.finsetSum (fun _ ↦ hM.some.1) F hF ∈ M from
    this F.card F hF rfl
  intro n
  induction n with
  | zero =>
    intro F hF hcard
    exact absurd (Finset.card_pos.mpr hF) (by omega)
  | succ m ih =>
    intro F hF hcard
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hF)) with h1 | hm
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1.symm
      rw [Hindman.finsetSum_singleton]
      exact hM.some.2
    · have hF2 : 2 ≤ F.card := by omega
      have hF' : (F.erase (F.min' hF)).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (F.min'_mem hF)]; omega)
      have hcard' : (F.erase (F.min' hF)).card = m := by
        rw [Finset.card_erase_of_mem (F.min'_mem hF)]
        omega
      rw [Hindman.finsetSum_eq_min'_add (fun _ ↦ hM.some.1) hF2]
      exact add_mem hM.some.2 (ih (F.erase (F.min' hF)) hF' hcard')

/-- The set of positive natural numbers `Set.Ici (1 : ℕ)` is an IP-set in `ℕ`. -/
theorem Set.Ici_one_isIPSet_nat : (Set.Ici (1 : ℕ)).IsIPSet := by
  let M : AddSubsemigroup ℕ :=
    { carrier := Set.Ici 1
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_Ici] at ha hb ⊢
        omega }
  have : Nonempty M := ⟨⟨1, by change (1 : ℕ) ∈ Set.Ici 1; simp⟩⟩
  exact M.coe_isIPSet

/-- The set of odd natural numbers is not an IP-set in `ℕ`, witnessing that IP-sets cannot be
captured by arbitrary arithmetic progressions. -/
theorem Set.not_isIPSet_odd_nat : ¬ ({n : ℕ | Odd n}).IsIPSet := by
  rw [Set.isIPSet_iff_exists_finiteSums]
  rintro ⟨a, ha⟩
  have h0 : Odd (a 0) := ha ⟨{0}, Finset.singleton_nonempty 0, Hindman.finsetSum_singleton a 0⟩
  have h1 : Odd (a 1) := ha ⟨{1}, Finset.singleton_nonempty 1, Hindman.finsetSum_singleton a 1⟩
  have h01 : a 0 + a 1 ∈ Hindman.finiteSums a := by
    refine ⟨{0, 1}, ⟨0, by simp⟩, ?_⟩
    have hlt : ∀ i ∈ ({1} : Finset ℕ), 0 < i := by simp
    have h := Hindman.finsetSum_insert_of_lt a (Finset.singleton_nonempty 1) hlt
    simpa using h
  have hodd : Odd (a 0 + a 1) := ha h01
  exact (Nat.not_odd_iff_even.mpr (h0.add_odd h1)) hodd

/-- Finiteness of the palette `κ` in `Hindman.exists_sumsequence_mono` is sharp: on `ℕ`, the
sequence `a n = n + 1` colored by `c = id` admits no monochromatic sumsequence. -/
theorem Hindman.exists_nat_coloring_no_mono_sumsequence :
    ∃ (a : ℕ → ℕ) (c : ℕ → ℕ),
      ∀ (b : ℕ → ℕ) (i : ℕ), IsSumsequence a b → ¬ ∀ s ∈ finiteSums b, c s = i := by
  refine ⟨fun n ↦ n + 1, id, fun b i hab hmono ↦ ?_⟩
  have hb0_mem : b 0 ∈ finiteSums b :=
    ⟨{0}, Finset.singleton_nonempty 0, finsetSum_singleton b 0⟩
  have hb1_mem : b 1 ∈ finiteSums b :=
    ⟨{1}, Finset.singleton_nonempty 1, finsetSum_singleton b 1⟩
  have hb01_mem : b 0 + b 1 ∈ finiteSums b := by
    refine ⟨{0, 1}, ⟨0, by simp⟩, ?_⟩
    have hlt : ∀ j ∈ ({1} : Finset ℕ), 0 < j := by simp
    have h := finsetSum_insert_of_lt b (Finset.singleton_nonempty 1) hlt
    simpa using h
  have hb1_ge : 1 ≤ b 1 := by
    rcases hab.finiteSums_subset hb1_mem with ⟨F, hF, hF_eq⟩
    have hmem : F.min' hF ∈ F := F.min'_mem hF
    have hge : 1 ≤ F.min' hF + 1 := Nat.succ_le_succ (Nat.zero_le _)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hF)) with h1 | hm
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1.symm
      rw [finsetSum_singleton] at hF_eq
      omega
    · have hF2 : 2 ≤ F.card := by omega
      rw [finsetSum_eq_min'_add (fun n ↦ n + 1) hF2] at hF_eq
      omega
  have hc0 : b 0 = i := hmono (b 0) hb0_mem
  have hc01 : b 0 + b 1 = i := hmono (b 0 + b 1) hb01_mem
  omega

end Witnesses
