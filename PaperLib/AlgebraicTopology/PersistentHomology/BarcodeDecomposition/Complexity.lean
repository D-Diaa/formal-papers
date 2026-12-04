/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries

/-!
# Persistent-Homology Complexity Equivalence and Asymptotic Lifetime Witnesses

This module establishes the persistent-homology complexity equivalence between the upper growth rate
of superlevel bar-counting functions `N(ε) = |{i | ε < l i}|` as `ε → 0⁺` and the infimum of
convergence exponents `α ≥ 0` of `∑' i, (l i) ^ α`, together with the harmonic `p`-series benchmark
and a dyadic oscillating witness strictly separating `liminf` growth from `limsup` growth.

## Main definitions

- `PaperLib.CategoryTheory.Preorder.phComplexitySet`: upper-level (`limsup`) complexity exponent
  set `{c ≥ 0 | ∀ M, ∃ᶠ ε in 𝓝[>] 0, M ≤ ε ^ c * N(ε)}`.
- `PaperLib.CategoryTheory.Preorder.phSummableSet`: `α`-summability exponent set
  `{α ≥ 0 | Summable (fun i ↦ (l i) ^ α)}`.
- `PaperLib.CategoryTheory.Preorder.phLiminfSet`: `liminf`-counterpart exponent set
  `{c ≥ 0 | ∀ M, ∀ᶠ ε in 𝓝[>] 0, M ≤ ε ^ c * N(ε)}`.
- `PaperLib.CategoryTheory.Preorder.harmonicLifetimes`,
  `PaperLib.CategoryTheory.Preorder.dyadicOscillatingLifetimes`: harmonic `p`-series lifetime
  family `n ↦ (n + 1)⁻¹` and dyadic oscillating lifetime family separating `liminf` from `limsup`.

## Main results

- `PaperLib.CategoryTheory.Preorder.phLiminfSet_subset_phComplexitySet`,
  `PaperLib.CategoryTheory.Preorder.mem_phComplexitySet_of_le`,
  `PaperLib.CategoryTheory.Preorder.mem_phLiminfSet_of_le`,
  `PaperLib.CategoryTheory.Preorder.mem_phSummableSet_of_le`,
  `PaperLib.CategoryTheory.Preorder.phComplexitySet_of_finite`,
  `PaperLib.CategoryTheory.Preorder.phLiminfSet_of_finite`,
  `PaperLib.CategoryTheory.Preorder.phSummableSet_of_finite`: inclusion, order-convexity, and
  finite-index characterizations of the exponent sets.
- `PaperLib.CategoryTheory.Preorder.phComplexitySet_le_phSummableSet`,
  `PaperLib.CategoryTheory.Preorder.summable_rpow_of_notMem_phComplexitySet`: Markov upper bound
  and dyadic shell summation converse.
- `PaperLib.CategoryTheory.Preorder.phComplexity_eq_sInf_summable_ennreal`,
  `PaperLib.CategoryTheory.Preorder.phComplexity_eq_sInf_summable`,
  `PaperLib.CategoryTheory.Preorder.zero_mem_phComplexitySet_of_infinite`,
  `PaperLib.CategoryTheory.Preorder.phComplexitySet_eq_Ici_of_not_exists_summable`: general
  persistent-homology complexity equivalence in `ℝ≥0∞` and `ℝ`.
- `PaperLib.CategoryTheory.Preorder.phSummableSet_harmonicLifetimes`,
  `PaperLib.CategoryTheory.Preorder.harmonicLifetimes_phComplexity`,
  `PaperLib.CategoryTheory.Preorder.phSummableSet_dyadicOscillatingLifetimes`,
  `PaperLib.CategoryTheory.Preorder.dyadicOscillatingLifetimes_lim_lt_limsup`: exact exponent
  evaluations and strict separation `sSup (phLiminfSet) ≤ 1 / 2 < 1` on the benchmark families.

## References

- D. Cohen-Steiner, H. Edelsbrunner, J. Harer, and Y. Mileyko, *Lipschitz Functions Have
  L_p-Stable Persistence*, Found. Comput. Math. **10** (2010), 127–139,
  doi:10.1007/s10208-010-9060-6.
- F. Chazal, V. de Silva, M. Glisse, and S. Y. Oudot, *The Structure and Stability of Persistence
  Modules*, SpringerBriefs in Mathematics, Springer, 2016, doi:10.1007/978-3-319-42545-0.
- H. Edelsbrunner and J. L. Harer, *Computational Topology: An Introduction*, American
  Mathematical Society, 2010, Ch. VII–VIII.
- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed., John
  Wiley & Sons, Chichester, 2014, Ch. 2–3, ISBN 978-1-119-94239-9, MR3236784.
- [P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*][mattila1995], Cambridge Studies
  in Advanced Mathematics **44**, Cambridge University Press, 1995, Ch. 5, ISBN 0-521-46576-1,
  doi:10.1017/CBO9780511623813.
- [W. Rudin, *Real and Complex Analysis*][rudin1987], 3rd ed., McGraw-Hill, 1987, Ch. 1 & Ch. 3,
  ISBN 0-07-100276-6.

## Tags

persistent homology, barcode complexity, total persistence, dyadic shell summation, limsup
-/

public section

open Filter
open scoped Topology

namespace PaperLib.CategoryTheory.Preorder

/-! ### Exponent Sets and Order-Convexity API -/

section ExponentSets

/-- The PH-complexity upper-level set: exponents `c ≥ 0` for which `ε ^ c * N(ε)` is unbounded
along `𝓝[>] 0`.

Note: the superlevel count uses `Set.ncard`, which evaluates to `0` on infinite sets; accordingly,
this definition is intended for lifetime families satisfying `∀ ε > 0, {i | ε < l i}.Finite`. -/
@[expose] def phComplexitySet {ι : Type*} (l : ι → ℝ) : Set ℝ :=
  {c : ℝ | 0 ≤ c ∧ ∀ M : ℝ, ∃ᶠ ε in 𝓝[>] (0 : ℝ), M ≤ ε ^ c * ({i : ι | ε < l i}.ncard : ℝ)}

/-- The `α`-summability set: exponents `α ≥ 0` for which `∑' i, (l i) ^ α` converges. -/
@[expose] def phSummableSet {ι : Type*} (l : ι → ℝ) : Set ℝ :=
  {α : ℝ | 0 ≤ α ∧ Summable fun i : ι ↦ (l i) ^ α}

/-- The `liminf`-counterpart set: exponents `c ≥ 0` for which `ε ^ c * N(ε) → ∞` along `𝓝[>] 0`.

Note: the superlevel count uses `Set.ncard`, which evaluates to `0` on infinite sets; accordingly,
this definition is intended for lifetime families satisfying `∀ ε > 0, {i | ε < l i}.Finite`. -/
@[expose] def phLiminfSet {ι : Type*} (l : ι → ℝ) : Set ℝ :=
  {c : ℝ | 0 ≤ c ∧ ∀ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), M ≤ ε ^ c * ({i : ι | ε < l i}.ncard : ℝ)}

/-- Characterization of membership in `phComplexitySet`. -/
theorem mem_phComplexitySet_iff {ι : Type*} (l : ι → ℝ) (c : ℝ) : c ∈ phComplexitySet l ↔
    0 ≤ c ∧ ∀ M : ℝ, ∃ᶠ ε in 𝓝[>] (0 : ℝ), M ≤ ε ^ c * ({i : ι | ε < l i}.ncard : ℝ) :=
  Iff.rfl

/-- Characterization of membership in `phSummableSet`. -/
theorem mem_phSummableSet_iff {ι : Type*} (l : ι → ℝ) (α : ℝ) :
    α ∈ phSummableSet l ↔ 0 ≤ α ∧ Summable fun i : ι ↦ (l i) ^ α :=
  Iff.rfl

/-- Characterization of membership in `phLiminfSet`. -/
theorem mem_phLiminfSet_iff {ι : Type*} (l : ι → ℝ) (c : ℝ) : c ∈ phLiminfSet l ↔
    0 ≤ c ∧ ∀ M : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), M ≤ ε ^ c * ({i : ι | ε < l i}.ncard : ℝ) :=
  Iff.rfl

/-- Any member of `phComplexitySet l` is nonnegative. -/
theorem nonneg_of_mem_phComplexitySet {ι : Type*} {l : ι → ℝ} {c : ℝ}
    (hc : c ∈ phComplexitySet l) : 0 ≤ c :=
  hc.1

/-- Membership in `phComplexitySet l` implies frequent unboundedness of `ε ^ c * N(ε)` along
`𝓝[>] 0`. -/
theorem frequently_of_mem_phComplexitySet {ι : Type*} {l : ι → ℝ} {c : ℝ}
    (hc : c ∈ phComplexitySet l) (M : ℝ) :
    ∃ᶠ ε in 𝓝[>] (0 : ℝ), M ≤ ε ^ c * ({i : ι | ε < l i}.ncard : ℝ) :=
  hc.2 M

/-- Any member of `phSummableSet l` is nonnegative. -/
theorem nonneg_of_mem_phSummableSet {ι : Type*} {l : ι → ℝ} {α : ℝ}
    (hα : α ∈ phSummableSet l) : 0 ≤ α :=
  hα.1

/-- Membership in `phSummableSet l` yields summability of `i ↦ (l i) ^ α`. -/
theorem summable_of_mem_phSummableSet {ι : Type*} {l : ι → ℝ} {α : ℝ}
    (hα : α ∈ phSummableSet l) : Summable fun i : ι ↦ (l i) ^ α :=
  hα.2

/-- Any member of `phLiminfSet l` is nonnegative. -/
theorem nonneg_of_mem_phLiminfSet {ι : Type*} {l : ι → ℝ} {c : ℝ}
    (hc : c ∈ phLiminfSet l) : 0 ≤ c :=
  hc.1

/-- Membership in `phLiminfSet l` yields eventual lower bounds on `ε ^ c * N(ε)` along
`𝓝[>] 0`. -/
theorem eventually_of_mem_phLiminfSet {ι : Type*} {l : ι → ℝ} {c : ℝ}
    (hc : c ∈ phLiminfSet l) (M : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), M ≤ ε ^ c * ({i : ι | ε < l i}.ncard : ℝ) :=
  hc.2 M

/-- Every `liminf`-exponent in `phLiminfSet l` lies in `phComplexitySet l`. -/
theorem phLiminfSet_subset_phComplexitySet {ι : Type*} (l : ι → ℝ) :
    phLiminfSet l ⊆ phComplexitySet l :=
  fun _ hc ↦ ⟨hc.1, fun M ↦ (hc.2 M).frequently⟩

private lemma eventually_rpow_mul_ncard_le_of_le {ι : Type*} (l : ι → ℝ) {c' c : ℝ}
    (hcc : c' ≤ c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ^ c * ({i : ι | ε < l i}.ncard : ℝ) ≤ ε ^ c' * ({i : ι | ε < l i}.ncard : ℝ) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le hcc) (Nat.cast_nonneg _)

/-- `phComplexitySet l` is downward closed in `[0, ∞)`. -/
theorem mem_phComplexitySet_of_le {ι : Type*} {l : ι → ℝ} {c' c : ℝ}
    (hc' : 0 ≤ c') (hcc : c' ≤ c) (hc : c ∈ phComplexitySet l) : c' ∈ phComplexitySet l := by
  refine ⟨hc', fun M ↦ ?_⟩
  exact ((hc.2 M).and_eventually (eventually_rpow_mul_ncard_le_of_le l hcc)).mono
    fun _ h ↦ h.1.trans h.2

/-- `phLiminfSet l` is downward closed in `[0, ∞)`. -/
theorem mem_phLiminfSet_of_le {ι : Type*} {l : ι → ℝ} {c' c : ℝ}
    (hc' : 0 ≤ c') (hcc : c' ≤ c) (hc : c ∈ phLiminfSet l) : c' ∈ phLiminfSet l := by
  refine ⟨hc', fun M ↦ ?_⟩
  filter_upwards [hc.2 M, eventually_rpow_mul_ncard_le_of_le l hcc] with _ hM hle
  exact hM.trans hle

/-- For nonnegative families `l`, `phSummableSet l` is upward closed in `[0, ∞)`. -/
theorem mem_phSummableSet_of_le {ι : Type*} {l : ι → ℝ} (hnonneg : ∀ i, 0 ≤ l i) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hsum : α ∈ phSummableSet l) : β ∈ phSummableSet l := by
  refine ⟨hα.trans hαβ, ?_⟩
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hconst : Summable fun _ : ι ↦ (1 : ℝ) := by simpa using hsum.2
    have hfin : Finite ι := by
      by_contra hinf
      let instInf : Infinite ι := not_finite_iff_infinite.mp hinf
      exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp hconst)
    exact Summable.of_finite
  · have hlt_one : ∀ᶠ i in Filter.cofinite, (l i) ^ α < 1 :=
      hsum.2.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)
    have hle_pow : ∀ᶠ i in Filter.cofinite, (l i) ^ β ≤ (l i) ^ α := by
      refine hlt_one.mono fun i hi ↦ ?_
      have hli_le : l i ≤ 1 := by
        by_contra! hgt
        exact (Real.one_lt_rpow hgt hα_pos).not_ge hi.le
      rcases eq_or_lt_of_le (hnonneg i) with hzero | hpos
      · rw [← hzero, Real.zero_rpow (hα_pos.trans_le hαβ).ne', Real.zero_rpow hα_pos.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hli_le hαβ
    let s : Finset ι := (Filter.eventually_cofinite.mp hle_pow).toFinset
    refine (Finset.summable_compl_iff s).mp ?_
    refine Summable.of_nonneg_of_le (fun x ↦ Real.rpow_nonneg (hnonneg x.1) β) (fun x ↦ ?_)
      ((Finset.summable_compl_iff s).mpr hsum.2)
    have hx : ¬ ¬ (l x.1) ^ β ≤ (l x.1) ^ α := by
      simpa [s] using x.2
    exact not_not.mp hx

/-- For any finite index type `ι`, `phComplexitySet l` is empty. -/
@[simp]
theorem phComplexitySet_of_finite {ι : Type*} [Finite ι] (l : ι → ℝ) :
    phComplexitySet l = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false, mem_phComplexitySet_iff, not_and, not_forall,
    Filter.not_frequently, not_le]
  intro hc
  refine ⟨(Nat.card ι : ℝ) + 1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hrpow : ε ^ c ≤ 1 := Real.rpow_le_one hε.1.le hε.2.le hc
  have hcard : ({i : ι | ε < l i}.ncard : ℝ) ≤ (Nat.card ι : ℝ) := by
    rw [← Set.ncard_univ (α := ι)]
    exact_mod_cast Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  calc ε ^ c * ({i : ι | ε < l i}.ncard : ℝ)
      ≤ 1 * (Nat.card ι : ℝ) := mul_le_mul hrpow hcard (Nat.cast_nonneg _) zero_le_one
    _ < (Nat.card ι : ℝ) + 1 := by linarith

/-- For any finite index type `ι`, `phLiminfSet l` is empty. -/
@[simp]
theorem phLiminfSet_of_finite {ι : Type*} [Finite ι] (l : ι → ℝ) :
    phLiminfSet l = ∅ :=
  Set.eq_empty_of_subset_empty
    ((phLiminfSet_subset_phComplexitySet l).trans_eq (phComplexitySet_of_finite l))

/-- For any finite index type `ι`, every `α ≥ 0` belongs to `phSummableSet l`. -/
@[simp]
theorem phSummableSet_of_finite {ι : Type*} [Finite ι] (l : ι → ℝ) :
    phSummableSet l = Set.Ici 0 := by
  ext α
  simp only [mem_phSummableSet_iff, Set.mem_Ici]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Summable.of_finite⟩⟩

end ExponentSets

/-! ### General PH-Complexity Equivalence -/

section ComplexityEquivalence

/-- Every exponent in `phComplexitySet l` is bounded above by every exponent in
`phSummableSet l`. -/
theorem phComplexitySet_le_phSummableSet {ι : Type*} {l : ι → ℝ} (hpos : ∀ i, 0 < l i)
    (hfin : ∀ ε > 0, {i : ι | ε < l i}.Finite) {c α : ℝ}
    (hc : c ∈ phComplexitySet l) (hα : α ∈ phSummableSet l) : c ≤ α := by
  by_contra! hlt
  let S : ℝ := ∑' i : ι, (l i) ^ α
  have hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ c * ({i : ι | ε < l i}.ncard : ℝ) < S + 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hcard_le : ε ^ α * ({i : ι | ε < l i}.ncard : ℝ) ≤ S := by
      let F := (hfin ε hε.1).toFinset
      rw [Set.ncard_eq_toFinset_card _ (hfin ε hε.1), mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow hε.1.le
        ((hfin ε hε.1).mem_toFinset.mp hi).le hα.1).trans
        (hα.2.sum_le_tsum F fun i _ ↦ Real.rpow_nonneg (hpos i).le α)
    calc ε ^ c * ({i : ι | ε < l i}.ncard : ℝ)
        ≤ ε ^ α * ({i : ι | ε < l i}.ncard : ℝ) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le hlt.le) (Nat.cast_nonneg _)
      _ < S + 1 := hcard_le.trans_lt (lt_add_one S)
  exact hc.2 (S + 1) (hS.mono fun _ h hM ↦ h.not_ge hM)

private lemma exists_dyadic_shell {x δ₀ : ℝ} (hx : 0 < x) (hxδ : x ≤ δ₀) :
    ∃ n : ℕ, δ₀ * (1 / 2 : ℝ) ^ (n + 1) < x ∧ x ≤ δ₀ * (1 / 2 : ℝ) ^ n := by
  classical
  have hlt_0 : ∃ n : ℕ, δ₀ * (1 / 2 : ℝ) ^ (n + 1) < x := by
    have htend : Tendsto (fun n : ℕ ↦ δ₀ * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1))
    exact (htend.eventually (gt_mem_nhds hx)).exists
  refine ⟨Nat.find hlt_0, Nat.find_spec hlt_0, ?_⟩
  cases hn : Nat.find hlt_0 with
  | zero => simpa using hxδ
  | succ m =>
    have hmin := Nat.find_min hlt_0 (show m < Nat.find hlt_0 by rw [hn]; exact Nat.lt_succ_self m)
    simpa [not_lt] using hmin

private lemma sum_biUnion_le_sum_of_nonneg {ι : Type*} [DecidableEq ι] (shell : ℕ → Finset ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (s : Finset ℕ) :
    ∑ i ∈ s.biUnion shell, f i ≤ ∑ n ∈ s, ∑ i ∈ shell n, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    calc ∑ i ∈ shell a ∪ s.biUnion shell, f i
        = ∑ i ∈ shell a, f i + ∑ i ∈ s.biUnion shell \ shell a, f i := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
      _ ≤ ∑ i ∈ shell a, f i + ∑ i ∈ s.biUnion shell, f i :=
          add_le_add (le_refl _) (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun _ _ _ ↦ hf _)
      _ ≤ ∑ i ∈ shell a, f i + ∑ n ∈ s, ∑ i ∈ shell n, f i := add_le_add (le_refl _) ih

private lemma dyadic_shell_sum_le {ι : Type*} {l : ι → ℝ} (hpos : ∀ i, 0 < l i)
    (hfin : ∀ ε > 0, {i : ι | ε < l i}.Finite) {c α δ M₀ : ℝ} (hc0 : 0 ≤ c) (hca : c < α)
    (hM₀ : 0 ≤ M₀) (hδ : 0 < δ)
    (hsub : ∀ ε ∈ Set.Ioo 0 δ, ε ^ c * ({i : ι | ε < l i}.ncard : ℝ) < M₀) (n : ℕ) :
    let δ₀ := δ / 2
    let shell :=
      (hfin (δ₀ * (1 / 2 : ℝ) ^ (n + 1)) (by positivity)).toFinset.filter
        fun i ↦ l i ≤ δ₀ * (1 / 2 : ℝ) ^ n
    ∑ i ∈ shell, (l i) ^ α ≤
      M₀ * (2 : ℝ) ^ α * δ₀ ^ (α - c) * ((1 / 2 : ℝ) ^ (α - c)) ^ n := by
  intro δ₀ shell
  have hδ₀ : 0 < δ₀ := half_pos hδ
  let ε := δ₀ * (1 / 2 : ℝ) ^ (n + 1)
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := calc
    δ₀ * (1 / 2 : ℝ) ^ (n + 1) ≤ δ₀ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num)) hδ₀.le
    _ < δ := by rw [mul_one]; exact half_lt_self hδ
  have hcard_bound : ({i : ι | ε < l i}.ncard : ℝ) < M₀ * ε ^ (-c) := by
    have hm0 : ε ^ c * ({i : ι | ε < l i}.ncard : ℝ) < M₀ := hsub ε ⟨hε0, hεδ⟩
    rw [Real.rpow_neg hε0.le, ← div_eq_mul_inv, lt_div_iff₀ (Real.rpow_pos_of_pos hε0 c)]
    linarith [mul_comm (ε ^ c) ({i : ι | ε < l i}.ncard : ℝ)]
  have hshell_card : shell.card ≤ {i : ι | ε < l i}.ncard := by
    rw [Set.ncard_eq_toFinset_card _ (hfin ε hε0)]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hterm : ∀ i ∈ shell, (l i) ^ α ≤ (2 * ε) ^ α := fun i hi ↦
    Real.rpow_le_rpow (hpos i).le
      (by calc l i ≤ δ₀ * (1 / 2 : ℝ) ^ n := (Finset.mem_filter.mp hi).2
            _ = 2 * ε := by simp only [ε]; ring) (hc0.trans hca.le)
  calc ∑ i ∈ shell, (l i) ^ α ≤ ∑ _ ∈ shell, (2 * ε) ^ α := Finset.sum_le_sum hterm
    _ = (shell.card : ℝ) * (2 * ε) ^ α := by simp
    _ ≤ ({i : ι | ε < l i}.ncard : ℝ) * (2 * ε) ^ α :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hshell_card) (by positivity)
    _ ≤ (M₀ * ε ^ (-c)) * (2 * ε) ^ α :=
        mul_le_mul_of_nonneg_right hcard_bound.le (by positivity)
    _ = M₀ * (2 : ℝ) ^ α * ε ^ (α - c) := by
        rw [Real.mul_rpow (by norm_num) hε0.le,
          show M₀ * ε ^ (-c) * ((2 : ℝ) ^ α * ε ^ α) =
            M₀ * (2 : ℝ) ^ α * (ε ^ (-c) * ε ^ α) by ring,
          ← Real.rpow_add hε0, neg_add_eq_sub]
    _ ≤ M₀ * (2 : ℝ) ^ α * (δ₀ * (1 / 2 : ℝ) ^ n) ^ (α - c) := by
        gcongr
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)) hδ₀.le
    _ = M₀ * (2 : ℝ) ^ α * δ₀ ^ (α - c) * ((1 / 2 : ℝ) ^ (α - c)) ^ n := by
        rw [Real.mul_rpow hδ₀.le (by positivity), ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (α - c)) n,
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) n,
          ← Real.rpow_mul (by positivity), mul_comm (n : ℝ) (α - c)]
        ring

/-- Any exponent strictly above a non-member `c ≥ 0` of `phComplexitySet l` lies in
`phSummableSet l`. -/
theorem summable_rpow_of_notMem_phComplexitySet {ι : Type*} {l : ι → ℝ} (hpos : ∀ i, 0 < l i)
    (hfin : ∀ ε > 0, {i : ι | ε < l i}.Finite) {c α : ℝ} (hc0 : 0 ≤ c)
    (hc : c ∉ phComplexitySet l) (hca : c < α) : α ∈ phSummableSet l := by
  classical
  refine ⟨hc0.trans hca.le, ?_⟩
  -- Step 1: Extract a uniform upper bound `M₀` on `(0, δ)` and geometric shell parameters.
  rw [mem_phComplexitySet_iff, not_and_or, not_forall] at hc
  obtain ⟨M, hM⟩ := hc.resolve_left (not_not.mpr hc0)
  simp only [Filter.not_frequently, not_le] at hM
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hM
  let M₀ : ℝ := max M 0
  let δ₀ : ℝ := δ / 2
  have hδ₀ : 0 < δ₀ := half_pos hδ
  let F₀ : Finset ι := (hfin δ₀ hδ₀).toFinset
  let r : ℝ := (1 / 2 : ℝ) ^ (α - c)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := Real.rpow_lt_one (by positivity) (by norm_num) (sub_pos.mpr hca)
  let C : ℝ := M₀ * (2 : ℝ) ^ α * δ₀ ^ (α - c)
  have hsum_r : Summable fun n : ℕ ↦ C * r ^ n :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left C
  -- Step 2: Uniformly bound every finite partial sum by `F₀` plus the dyadic shell series.
  refine summable_of_sum_le (c := (∑ i ∈ F₀, (l i) ^ α) + ∑' n : ℕ, C * r ^ n)
    (fun i ↦ Real.rpow_nonneg (hpos i).le α) fun u ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not u (· ∈ F₀) fun i ↦ (l i) ^ α,
    Finset.filter_mem_eq_inter]
  have h1 : ∑ i ∈ u ∩ F₀, (l i) ^ α ≤ ∑ i ∈ F₀, (l i) ^ α :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun _ _ _ ↦ Real.rpow_nonneg (hpos _).le α
  have hsub_sdiff : u.filter (· ∉ F₀) ⊆ u \ F₀ := fun i hi ↦ by
    rw [Finset.mem_filter] at hi; exact Finset.mem_sdiff.mpr hi
  have hshell_find : ∀ i ∈ u \ F₀, ∃ n : ℕ, δ₀ * (1 / 2 : ℝ) ^ (n + 1) < l i ∧
      l i ≤ δ₀ * (1 / 2 : ℝ) ^ n := fun i hi ↦ by
    have hiF : l i ≤ δ₀ := by
      by_contra! hgt
      exact (Finset.mem_sdiff.mp hi).2 ((hfin δ₀ hδ₀).mem_toFinset.mpr hgt)
    exact exists_dyadic_shell (hpos i) hiF
  let N : ℕ :=
    ((u \ F₀).sup fun i ↦ if hi : i ∈ u \ F₀ then (hshell_find i hi).choose else 0) + 1
  let shell : ℕ → Finset ι := fun n ↦
    (hfin (δ₀ * (1 / 2 : ℝ) ^ (n + 1)) (by positivity)).toFinset.filter
      fun i ↦ l i ≤ δ₀ * (1 / 2 : ℝ) ^ n
  have hsub_biUnion : u \ F₀ ⊆ (Finset.range N).biUnion shell := fun i hi ↦
    Finset.mem_biUnion.mpr ⟨(hshell_find i hi).choose, Finset.mem_range.mpr (Nat.lt_succ_of_le
      (le_trans (by rw [dite_eq_left hi]) (Finset.le_sup hi))),
      by rw [Finset.mem_filter, (hfin _ (by positivity)).mem_toFinset]
         exact (hshell_find i hi).choose_spec⟩
  -- Step 3: Sum the dyadic shell estimates and bound by the convergent geometric series.
  have h2 : ∑ i ∈ u.filter (· ∉ F₀), (l i) ^ α ≤
      ∑ n ∈ Finset.range N, ∑ i ∈ shell n, (l i) ^ α :=
    (Finset.sum_le_sum_of_subset_of_nonneg (hsub_sdiff.trans hsub_biUnion) fun _ _ _ ↦
      Real.rpow_nonneg (hpos _).le α).trans
      (sum_biUnion_le_sum_of_nonneg shell (fun i ↦ (l i) ^ α)
        (fun i ↦ Real.rpow_nonneg (hpos i).le α) (Finset.range N))
  have hshell_bound : ∀ n : ℕ, ∑ i ∈ shell n, (l i) ^ α ≤ C * r ^ n := fun n ↦
    dyadic_shell_sum_le hpos hfin hc0 hca (le_max_right M 0) hδ
      (fun ε hε ↦ lt_of_lt_of_le (hsub hε) (le_max_left M 0)) n
  have h3 : ∑ n ∈ Finset.range N, C * r ^ n ≤ ∑' n : ℕ, C * r ^ n :=
    hsum_r.sum_le_tsum (Finset.range N) fun n _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (le_max_right M 0) (by positivity)) (Real.rpow_nonneg hδ₀.le _)) (pow_nonneg hr_nonneg n)
  exact add_le_add h1 ((h2.trans (Finset.sum_le_sum fun n _ ↦ hshell_bound n)).trans h3)

/-- **General PH-Complexity Equivalence (`ℝ≥0∞` form)**: for any positive family `l : ι → ℝ`
with finite superlevel counts `{i | ε < l i}.Finite`, the extended supremum of `phComplexitySet l`
equals the extended infimum of `phSummableSet l`. -/
theorem phComplexity_eq_sInf_summable_ennreal {ι : Type*} {l : ι → ℝ} (hpos : ∀ i, 0 < l i)
    (hfin : ∀ ε > 0, {i : ι | ε < l i}.Finite) :
    sSup (ENNReal.ofReal '' phComplexitySet l) = sInf (ENNReal.ofReal '' phSummableSet l) := by
  -- Step 1: Upper bound `sSup ≤ sInf` via Markov's inequality.
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_; rintro _ ⟨c, hc, rfl⟩
    refine le_sInf ?_; rintro _ ⟨α, hα, rfl⟩
    exact ENNReal.ofReal_le_ofReal (phComplexitySet_le_phSummableSet hpos hfin hc hα)
  -- Step 2: Lower bound `sInf ≤ sSup` by Dedekind-cut interpolation.
  · by_contra! hlt
    set b := sSup (ENNReal.ofReal '' phComplexitySet l)
    set a := sInf (ENNReal.ofReal '' phSummableSet l)
    have hb_top : b ≠ ⊤ := hlt.ne_top
    by_cases ha : a = ⊤
    · let c := b.toReal + 1
      let α := b.toReal + 2
      have hc0 : 0 ≤ c := by dsimp only [c]; positivity
      have hca : c < α := by dsimp only [c, α]; linarith
      have hc_not : c ∉ phComplexitySet l := fun hc ↦
        ((ENNReal.lt_ofReal_iff_toReal_lt hb_top).mpr (lt_add_one b.toReal)).not_ge
          (le_sSup ⟨c, hc, rfl⟩)
      have hα_mem := summable_rpow_of_notMem_phComplexitySet hpos hfin hc0 hc_not hca
      exact (ha ▸ ENNReal.ofReal_lt_top).not_ge (sInf_le ⟨α, hα_mem, rfl⟩)
    · have hltR : b.toReal < a.toReal := (ENNReal.toReal_lt_toReal hb_top ha).mpr hlt
      let c := (2 * b.toReal + a.toReal) / 3
      let α := (b.toReal + 2 * a.toReal) / 3
      have hc0 : 0 ≤ c := by dsimp only [c]; linarith [ENNReal.toReal_nonneg (a := b)]
      have hca : c < α := by dsimp only [c, α]; linarith
      have hc_not : c ∉ phComplexitySet l := fun hc ↦
        ((ENNReal.lt_ofReal_iff_toReal_lt hb_top).mpr
          (by dsimp only [c]; linarith)).not_ge (le_sSup ⟨c, hc, rfl⟩)
      have hα_mem := summable_rpow_of_notMem_phComplexitySet hpos hfin hc0 hc_not hca
      exact ((ENNReal.ofReal_lt_iff_lt_toReal (by dsimp only [α]; positivity) ha).mpr
        (by dsimp only [α]; linarith)).not_ge (sInf_le ⟨α, hα_mem, rfl⟩)

/-- If `ι` is infinite and `{i | ε < l i}.Finite` for `ε > 0`, then `0 ∈ phComplexitySet l`. -/
theorem zero_mem_phComplexitySet_of_infinite {ι : Type*} [Infinite ι] {l : ι → ℝ}
    (hpos : ∀ i, 0 < l i) (hfin : ∀ ε > 0, {i : ι | ε < l i}.Finite) :
    (0 : ℝ) ∈ phComplexitySet l := by
  refine ⟨le_rfl, fun M ↦ ?_⟩
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 1)
  have hNpos : 0 < N := by
    exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hN.le
  obtain ⟨F, -, hFN⟩ := Set.Infinite.exists_subset_card_eq (Set.infinite_univ (α := ι)) N
  have hFne : F.Nonempty := Finset.card_pos.mp (hFN.symm ▸ hNpos)
  let m := F.inf' hFne l
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hFne).mpr fun i _ ↦ hpos i
  let ε := min (δ / 2) (m / 2)
  have hε0 : 0 < ε := lt_min (half_pos hδ) (half_pos hm_pos)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hFsub : (F : Set ι) ⊆ {i : ι | ε < l i} := fun i hi ↦
    (min_le_right _ _).trans_lt ((half_lt_self hm_pos).trans_le (Finset.inf'_le l hi))
  refine ⟨ε, hsub ⟨hε0, hεδ⟩, ?_⟩
  rw [Real.rpow_zero, one_mul]
  have hcard : N ≤ {i : ι | ε < l i}.ncard := by
    rw [← hFN, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hFsub (hfin ε hε0)
  exact (le_max_left M 1).trans (hN.le.trans (Nat.cast_le.mpr hcard))

/-- **General PH-Complexity Equivalence (`ℝ` form)**: whenever `phComplexitySet l` and
`phSummableSet l` are nonempty, `sSup (phComplexitySet l) = sInf (phSummableSet l)`. -/
theorem phComplexity_eq_sInf_summable {ι : Type*} {l : ι → ℝ} (hpos : ∀ i, 0 < l i)
    (hfin : ∀ ε > 0, {i : ι | ε < l i}.Finite) (hneC : (phComplexitySet l).Nonempty)
    (hneS : (phSummableSet l).Nonempty) :
    sSup (phComplexitySet l) = sInf (phSummableSet l) := by
  have hbC : BddAbove (phComplexitySet l) :=
    let ⟨α, hα⟩ := hneS; ⟨α, fun _ hc ↦ phComplexitySet_le_phSummableSet hpos hfin hc hα⟩
  have hbS : BddBelow (phSummableSet l) := ⟨0, fun _ hα ↦ hα.1⟩
  refine le_antisymm (csSup_le hneC fun _ hc ↦ le_csInf hneS fun _ hα ↦
    phComplexitySet_le_phSummableSet hpos hfin hc hα) ?_
  by_contra! hlt
  have h0_le : 0 ≤ sSup (phComplexitySet l) :=
    let ⟨c₀, hc₀⟩ := hneC; hc₀.1.trans (le_csSup hbC hc₀)
  let c := (2 * sSup (phComplexitySet l) + sInf (phSummableSet l)) / 3
  let α := (sSup (phComplexitySet l) + 2 * sInf (phSummableSet l)) / 3
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith
  have hca : c < α := by dsimp only [c, α]; linarith
  have hc_not : c ∉ phComplexitySet l := fun hc ↦
    (show sSup (phComplexitySet l) < c by dsimp only [c]; linarith).not_ge (le_csSup hbC hc)
  have hα_mem := summable_rpow_of_notMem_phComplexitySet hpos hfin hc0 hc_not hca
  exact (show α < sInf (phSummableSet l) by dsimp only [α]; linarith).not_ge (csInf_le hbS hα_mem)

/-- If no `α`-sum converges, then `phComplexitySet l = Set.Ici 0` and its extended supremum is
`⊤`. -/
theorem phComplexitySet_eq_Ici_of_not_exists_summable {ι : Type*} {l : ι → ℝ}
    (hpos : ∀ i, 0 < l i) (hfin : ∀ ε > 0, {i : ι | ε < l i}.Finite)
    (hnone : ¬ (phSummableSet l).Nonempty) :
    phComplexitySet l = Set.Ici 0 ∧ sSup (ENNReal.ofReal '' phComplexitySet l) = ⊤ := by
  have hset : phComplexitySet l = Set.Ici 0 := Set.ext fun c ↦
    ⟨fun hc ↦ hc.1, fun hc0 ↦ by
      by_contra hc_not
      exact hnone ⟨c + 1, summable_rpow_of_notMem_phComplexitySet hpos hfin hc0 hc_not
        (lt_add_one c)⟩⟩
  refine ⟨hset, ?_⟩
  rw [phComplexity_eq_sInf_summable_ennreal hpos hfin]
  have hemp : phSummableSet l = ∅ := Set.not_nonempty_iff_eq_empty.mp hnone
  simp [hemp]

end ComplexityEquivalence

/-! ### Harmonic and Dyadic Oscillating Lifetime Witnesses -/

section Witnesses

/-- Harmonic persistence lifetime family `n ↦ (n + 1)⁻¹`. -/
@[expose] noncomputable def harmonicLifetimes (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- The initial harmonic lifetime equals `1`. -/
@[simp]
theorem harmonicLifetimes_zero : harmonicLifetimes 0 = 1 := by
  simp [harmonicLifetimes]

/-- Every lifetime in `harmonicLifetimes` is strictly positive. -/
theorem harmonicLifetimes_pos (n : ℕ) : 0 < harmonicLifetimes n := by
  unfold harmonicLifetimes
  positivity

/-- `harmonicLifetimes` is antitone in the index `n`. -/
@[gcongr]
theorem harmonicLifetimes_le_harmonicLifetimes {m n : ℕ} (h : m ≤ n) :
    harmonicLifetimes n ≤ harmonicLifetimes m := by
  unfold harmonicLifetimes
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

/-- For every `ε > 0`, only finitely many indices exceed `ε` in `harmonicLifetimes`. -/
theorem finite_lt_harmonicLifetimes (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | ε < harmonicLifetimes n}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine (Set.finite_lt_nat (N + 1)).subset fun n hn ↦ ?_
  change ε < ((n : ℝ) + 1)⁻¹ at hn
  change n < N + 1
  by_contra! hle
  have h1 : (N + 1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hle
  have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
    rw [one_div]; exact inv_anti₀ (by positivity) h1
  linarith

/-- The summability exponent set of `harmonicLifetimes` is `Set.Ioi 1`. -/
@[simp]
theorem phSummableSet_harmonicLifetimes : phSummableSet harmonicLifetimes = Set.Ioi 1 := by
  ext α
  simp only [mem_phSummableSet_iff, Set.mem_Ioi]
  have hiff : Summable (fun n : ℕ ↦ (harmonicLifetimes n) ^ α) ↔ 1 < α := by
    have heq : (fun n : ℕ ↦ (harmonicLifetimes n) ^ α) =
        fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ α)⁻¹ := by
      ext n
      simp only [harmonicLifetimes]
      rw [Real.inv_rpow (by positivity)]
      push_cast
      rfl
    rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹) 1,
      Real.summable_nat_rpow_inv]
  exact ⟨fun ⟨_, hs⟩ ↦ hiff.mp hs, fun hα ↦ ⟨zero_le_one.trans hα.le, hiff.mpr hα⟩⟩

/-- Base-case witness: `harmonicLifetimes` satisfies
`sSup (phComplexitySet) = 1 = sInf (phSummableSet)`. -/
theorem harmonicLifetimes_phComplexity :
    sSup (phComplexitySet harmonicLifetimes) = 1 ∧
      sInf (phSummableSet harmonicLifetimes) = 1 := by
  have hsInf : sInf (phSummableSet harmonicLifetimes) = 1 := by
    rw [phSummableSet_harmonicLifetimes, csInf_Ioi]
  have hneC : (phComplexitySet harmonicLifetimes).Nonempty :=
    ⟨0, zero_mem_phComplexitySet_of_infinite harmonicLifetimes_pos finite_lt_harmonicLifetimes⟩
  have hneS : (phSummableSet harmonicLifetimes).Nonempty := by
    rw [phSummableSet_harmonicLifetimes]; exact ⟨2, by norm_num⟩
  exact ⟨(phComplexity_eq_sInf_summable harmonicLifetimes_pos finite_lt_harmonicLifetimes
    hneC hneS).trans hsInf, hsInf⟩

/-- Dyadic oscillating persistence lifetime family separating `lim` (`phLiminfSet`) from
`limsup` (`phComplexitySet`). -/
@[expose] noncomputable def dyadicOscillatingLifetimes :
    (Σ k : ℕ, Fin (2 ^ (4 ^ k))) → ℝ :=
  fun p ↦ (1 / 2 : ℝ) ^ (4 ^ p.1)

private lemma two_pow_eq_half_rpow_neg (m : ℕ) :
    (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (-(m : ℕ) : ℝ) := by
  rw [one_div, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
    Real.rpow_natCast]

/-- Every lifetime in `dyadicOscillatingLifetimes` is strictly positive. -/
theorem dyadicOscillatingLifetimes_pos (p : Σ k : ℕ, Fin (2 ^ (4 ^ k))) :
    0 < dyadicOscillatingLifetimes p := by
  dsimp only [dyadicOscillatingLifetimes]
  positivity

/-- For every `ε > 0`, only finitely many indices exceed `ε` in `dyadicOscillatingLifetimes`. -/
theorem finite_lt_dyadicOscillatingLifetimes (ε : ℝ) (hε : 0 < ε) :
    {p | ε < dyadicOscillatingLifetimes p}.Finite := by
  obtain ⟨K, hK⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)).eventually (gt_mem_nhds hε) |>.exists
  have hsub : {p | ε < dyadicOscillatingLifetimes p} ⊆ {p | p.1 < K} := fun p hp ↦ by
    change p.1 < K
    by_contra! hle
    have hpow : dyadicOscillatingLifetimes p ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by positivity) (by norm_num)
        (hle.trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le)
    exact (hp.trans_le hpow).not_ge hK.le
  refine Set.Finite.subset ?_ hsub
  let e : {p : Σ k : ℕ, Fin (2 ^ (4 ^ k)) | p.1 < K} ≃
      Σ k : Fin K, Fin (2 ^ (4 ^ k.1)) :=
    { toFun := fun ⟨⟨k, r⟩, hk⟩ ↦ ⟨⟨k, hk⟩, r⟩
      invFun := fun ⟨⟨k, hk⟩, r⟩ ↦ ⟨⟨k, r⟩, hk⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  exact Finite.of_equiv _ e.symm

/-- The summability exponent set of `dyadicOscillatingLifetimes` is `Set.Ioi 1`. -/
@[simp]
theorem phSummableSet_dyadicOscillatingLifetimes :
    phSummableSet dyadicOscillatingLifetimes = Set.Ioi 1 := by
  ext α
  simp only [mem_phSummableSet_iff, Set.mem_Ioi]
  have hterm_eq : ∀ k : ℕ, ∑ b : Fin (2 ^ (4 ^ k)), (dyadicOscillatingLifetimes ⟨k, b⟩) ^ α =
      ((1 / 2 : ℝ) ^ (α - 1)) ^ (4 ^ k) := fun k ↦ by
    simp only [dyadicOscillatingLifetimes]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Real.rpow_natCast (1 / 2 : ℝ) (4 ^ k), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (α - 1)) (4 ^ k), ← Real.rpow_mul (by positivity)]
    have h2 : ((2 ^ (4 ^ k) : ℕ) : ℝ) = (1 / 2 : ℝ) ^ (-(4 ^ k : ℕ) : ℝ) := by
      simpa using two_pow_eq_half_rpow_neg (4 ^ k)
    rw [h2, ← Real.rpow_add (by positivity)]
    congr 1
    ring
  have hσ : Summable (fun p ↦ (dyadicOscillatingLifetimes p) ^ α) ↔
      Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (α - 1)) ^ (4 ^ k)) := by
    rw [summable_sigma_of_nonneg
      (fun p ↦ Real.rpow_nonneg (dyadicOscillatingLifetimes_pos p).le α)]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨fun _ ↦ Summable.of_finite, ?_⟩⟩
    · convert h using 1; ext k; rw [tsum_fintype]; exact (hterm_eq k).symm
    · convert h using 1; ext k; rw [tsum_fintype]; exact hterm_eq k
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hα ↦ ⟨zero_le_one.trans hα.le, hσ.mpr ?_⟩⟩
  · by_contra! hle
    have hα_sub : α - 1 ≤ 0 := by linarith
    have hterm : ∀ k : ℕ, 1 ≤ ((1 / 2 : ℝ) ^ (α - 1)) ^ (4 ^ k) := fun k ↦ by
      refine one_le_pow₀ ?_
      calc (1 : ℝ) = (1 / 2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (1 / 2 : ℝ) ^ (α - 1) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα_sub
    have htend := (hσ.mp h).tendsto_atTop_zero
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists
    exact (hterm k).not_gt hk
  · have hr0 : 0 ≤ (1 / 2 : ℝ) ^ (α - 1) := by positivity
    have hr1 : (1 / 2 : ℝ) ^ (α - 1) < 1 :=
      Real.rpow_lt_one (by positivity) (by norm_num) (sub_pos.mpr hα)
    refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hr0 _) (fun k ↦ ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    exact pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_pow_self (by norm_num : 1 < 4)).le

private lemma sum_two_pow_four_le (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), 2 ^ (4 ^ j) ≤ 2 * 2 ^ (4 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 * 2 ^ (4 ^ n) ≤ 2 ^ (4 ^ (n + 1)) := by
      rw [← pow_succ']
      refine Nat.pow_le_pow_right (by norm_num) ?_
      rw [pow_succ]
      have : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
      omega
    omega

private lemma dyadicOscillatingLifetimes_liminf_le_half :
    ∀ c ∈ phLiminfSet dyadicOscillatingLifetimes, c ≤ 1 / 2 := by
  intro c hc
  by_contra! hgt
  -- Step 1: Extract a neighborhood `(0, δ)` on which `ε ^ c * N(ε) ≥ 1`, and pick large `k`.
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hc.2 1)
  let ε_k : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (3 * 4 ^ k)
  have hr1 : (1 / 2 : ℝ) ^ (3 * c - 1) < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) (by linarith)
  obtain ⟨k1, hk1⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds hδ) |>.exists
  obtain ⟨k2, hk2⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr1).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)) |>.exists
  let k := max k1 k2
  have hεk_lt : ε_k k < δ := by
    have hk14 : k1 ≤ 3 * 4 ^ k := by
      have : k1 ≤ k := le_max_left k1 k2
      have : k ≤ 4 ^ k := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      omega
    exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hk14).trans_lt hk1
  have hk2' : 2 * ((1 / 2 : ℝ) ^ (3 * c - 1)) ^ (4 ^ k) < 1 / 2 := by
    have hle4 : k2 ≤ 4 ^ k :=
      (le_max_right k1 k2).trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le
    have hpow := pow_le_pow_of_le_one (by positivity) hr1.le hle4
    linarith [hpow.trans_lt hk2]
  -- Step 2: Count active blocks `j ≤ k` at threshold `ε_k k` and derive a contradiction.
  have hεk_pos : 0 < ε_k k := by unfold ε_k; positivity
  have hbound1 : 1 ≤ ε_k k ^ c * ({p | ε_k k < dyadicOscillatingLifetimes p}.ncard : ℝ) :=
    hsub ⟨hεk_pos, hεk_lt⟩
  have hncard_le : {p | ε_k k < dyadicOscillatingLifetimes p}.ncard ≤
      ∑ j ∈ Finset.range (k + 1), 2 ^ (4 ^ j) := by
    have hsub_p : {p | ε_k k < dyadicOscillatingLifetimes p} ⊆ {p | p.1 < k + 1} := fun p hp ↦ by
      change p.1 < k + 1
      by_contra! hle
      have h4 : 3 * 4 ^ k < 4 ^ p.1 := by
        have hk1' : 4 ^ (k + 1) ≤ 4 ^ p.1 := Nat.pow_le_pow_right (by norm_num) hle
        have h1k : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
        have h4k : 3 * 4 ^ k < 4 ^ (k + 1) := by rw [pow_succ]; omega
        exact h4k.trans_le hk1'
      change ε_k k < (1 / 2 : ℝ) ^ (4 ^ p.1) at hp
      exact hp.not_ge
        (pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) h4.le)
    let Sfin : Finset (Σ k : ℕ, Fin (2 ^ (4 ^ k))) :=
      (Finset.range (k + 1)).sigma fun j ↦ Finset.univ
    have hSfin_eq : (Sfin : Set (Σ k : ℕ, Fin (2 ^ (4 ^ k)))) = {p | p.1 < k + 1} := by
      ext ⟨j, r⟩; simp [Sfin]
    calc {p | ε_k k < dyadicOscillatingLifetimes p}.ncard ≤ Sfin.card := by
          rw [← Set.ncard_coe_finset, hSfin_eq]
          exact Set.ncard_le_ncard hsub_p (hSfin_eq ▸ Sfin.finite_toSet)
      _ = ∑ j ∈ Finset.range (k + 1), 2 ^ (4 ^ j) := by simp [Sfin]
  have hcard_r :
      ({p | ε_k k < dyadicOscillatingLifetimes p}.ncard : ℝ) ≤ 2 * (2 : ℝ) ^ (4 ^ k) := by
    exact_mod_cast hncard_le.trans (sum_two_pow_four_le k)
  have hprod : ε_k k ^ c * ({p | ε_k k < dyadicOscillatingLifetimes p}.ncard : ℝ) ≤
      2 * ((1 / 2 : ℝ) ^ (3 * c - 1)) ^ (4 ^ k) := by
    calc ε_k k ^ c * ({p | ε_k k < dyadicOscillatingLifetimes p}.ncard : ℝ)
        ≤ ε_k k ^ c * (2 * (2 : ℝ) ^ (4 ^ k)) :=
          mul_le_mul_of_nonneg_left hcard_r (Real.rpow_nonneg hεk_pos.le c)
      _ = 2 * ((1 / 2 : ℝ) ^ (3 * c - 1)) ^ (4 ^ k) := by
          simp only [ε_k]
          rw [← Real.rpow_natCast (1 / 2 : ℝ) (3 * 4 ^ k),
            ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 * c - 1)) (4 ^ k),
            ← Real.rpow_mul (by positivity), two_pow_eq_half_rpow_neg (4 ^ k),
            mul_left_comm, ← Real.rpow_add (by positivity)]
          congr 2; push_cast; ring
  linarith [hbound1, hprod, hk2']

private lemma zero_mem_phLiminfSet_dyadicOscillatingLifetimes :
    (0 : ℝ) ∈ phLiminfSet dyadicOscillatingLifetimes := by
  refine ⟨le_rfl, fun M ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt M
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨(1 / 2 : ℝ) ^ (4 ^ K),
    (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) ^ (4 ^ K)), fun ε hε ↦ ?_⟩
  change M ≤ ε ^ (0 : ℝ) * ({p | ε < dyadicOscillatingLifetimes p}.ncard : ℝ)
  rw [Real.rpow_zero, one_mul]
  have hsub : Set.range (fun r : Fin (2 ^ (4 ^ K)) ↦ (⟨K, r⟩ : Σ k : ℕ, Fin (2 ^ (4 ^ k)))) ⊆
      {p | ε < dyadicOscillatingLifetimes p} := by
    rintro _ ⟨r, rfl⟩; exact hε.2
  have hcard : 2 ^ (4 ^ K) ≤ {p | ε < dyadicOscillatingLifetimes p}.ncard := by
    have hinj : Function.Injective
        (fun r : Fin (2 ^ (4 ^ K)) ↦ (⟨K, r⟩ : Σ k : ℕ, Fin (2 ^ (4 ^ k)))) :=
      fun _ _ h ↦ by cases h; rfl
    calc 2 ^ (4 ^ K) = Fintype.card (Fin (2 ^ (4 ^ K))) := (Fintype.card_fin _).symm
      _ = (Set.range (fun r : Fin (2 ^ (4 ^ K)) ↦
            (⟨K, r⟩ : Σ k : ℕ, Fin (2 ^ (4 ^ k))))).ncard := by
          rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
      _ ≤ {p | ε < dyadicOscillatingLifetimes p}.ncard :=
          Set.ncard_le_ncard hsub (finite_lt_dyadicOscillatingLifetimes ε hε.1)
  have hK_le : K ≤ 2 ^ (4 ^ K) :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  exact hK.le.trans (Nat.cast_le.mpr (hK_le.trans hcard))

/-- Separation witness: `dyadicOscillatingLifetimes` has
`sSup (phLiminfSet) ≤ 1 / 2 < 1 = sSup (phComplexitySet)`. -/
theorem dyadicOscillatingLifetimes_lim_lt_limsup :
    sSup (phLiminfSet dyadicOscillatingLifetimes) ≤ 1 / 2 ∧
      sSup (phComplexitySet dyadicOscillatingLifetimes) = 1 ∧
      sSup (phLiminfSet dyadicOscillatingLifetimes) <
        sSup (phComplexitySet dyadicOscillatingLifetimes) := by
  have hneC : (phComplexitySet dyadicOscillatingLifetimes).Nonempty :=
    ⟨0, zero_mem_phComplexitySet_of_infinite dyadicOscillatingLifetimes_pos
      finite_lt_dyadicOscillatingLifetimes⟩
  have hneS : (phSummableSet dyadicOscillatingLifetimes).Nonempty := by
    rw [phSummableSet_dyadicOscillatingLifetimes]; exact ⟨2, by norm_num⟩
  have hsupC : sSup (phComplexitySet dyadicOscillatingLifetimes) = 1 := by
    rw [phComplexity_eq_sInf_summable dyadicOscillatingLifetimes_pos
      finite_lt_dyadicOscillatingLifetimes hneC hneS,
      phSummableSet_dyadicOscillatingLifetimes, csInf_Ioi]
  have hsupL : sSup (phLiminfSet dyadicOscillatingLifetimes) ≤ 1 / 2 :=
    csSup_le ⟨0, zero_mem_phLiminfSet_dyadicOscillatingLifetimes⟩
      dyadicOscillatingLifetimes_liminf_le_half
  exact ⟨hsupL, hsupC, hsupL.trans_lt (by rw [hsupC]; norm_num)⟩

end Witnesses

/-! ### Examples -/

section Examples

-- `phComplexity_eq_sInf_summable_ennreal` applied to `harmonicLifetimes` yields `1`.
example : sSup (ENNReal.ofReal '' phComplexitySet harmonicLifetimes) = 1 := by
  rw [phComplexity_eq_sInf_summable_ennreal harmonicLifetimes_pos finite_lt_harmonicLifetimes,
    phSummableSet_harmonicLifetimes]
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    refine (sInf_le (⟨1 + (ε : ℝ), Set.mem_Ioi.mpr (lt_add_of_pos_right 1 hε), rfl⟩ :
      ENNReal.ofReal (1 + (ε : ℝ)) ∈ ENNReal.ofReal '' Set.Ioi 1)).trans ?_
    rw [ENNReal.ofReal_add zero_le_one ε.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  · refine le_sInf ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Set.mem_Ioi.mp hα).le

-- A slowly decaying positive family `(Nat.clog 2 (n + 2))⁻¹` has empty `phSummableSet`,
-- so `phComplexitySet = Set.Ici 0` and its extended complexity is `⊤`.
example :
    let l : ℕ → ℝ := fun n ↦ (Nat.clog 2 (n + 2) : ℝ)⁻¹
    phComplexitySet l = Set.Ici 0 ∧ sSup (ENNReal.ofReal '' phComplexitySet l) = ⊤ := by
  intro l
  have hpos : ∀ n : ℕ, 0 < l n := fun n ↦ by
    have hclog : 0 < Nat.clog 2 (n + 2) := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
    dsimp only [l]
    positivity
  have hfin : ∀ ε > 0, {n : ℕ | ε < l n}.Finite := fun ε hε ↦ by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine (Set.finite_lt_nat (2 ^ (K + 1))).subset fun n hn ↦ ?_
    change ε < (Nat.clog 2 (n + 2) : ℝ)⁻¹ at hn
    change n < 2 ^ (K + 1)
    by_contra! hle
    have hclog_ge : K + 1 ≤ Nat.clog 2 (n + 2) := by
      have hpowK : 2 ^ K < n + 2 :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)) (by omega)
      exact Nat.succ_le_iff.mpr ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr hpowK)
    have hle_inv : (Nat.clog 2 (n + 2) : ℝ)⁻¹ ≤ 1 / ((K : ℝ) + 1) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hclog_ge)
    linarith
  have hnone : ¬ (phSummableSet l).Nonempty := by
    rintro ⟨α, hα0, hsum⟩
    let S : ℝ := ∑' n : ℕ, (l n) ^ α
    obtain ⟨m, hm⟩ := exists_nat_ge α
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (S + 1)
    let t : ℕ := max 4 (max (2 * (m + 1) + 1) N₀)
    have ht4 : 4 ≤ t := le_max_left _ _
    have hsq_le : ∀ k : ℕ, 4 ≤ k → k ^ 2 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ']
    let K : ℕ := (m + 1) * t
    have hK_le_pow : K + 1 ≤ 2 ^ t := by
      have hm_le : m + 1 ≤ t / 2 := by omega
      calc K + 1 ≤ (t / 2) * t + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right t hm_le)
        _ ≤ t ^ 2 := by nlinarith [Nat.div_mul_le_self t 2]
        _ ≤ 2 ^ t := hsq_le t ht4
    have hpow_m : (K + 1) ^ m ≤ 2 ^ (m * t) := by
      calc (K + 1) ^ m ≤ (2 ^ t) ^ m := Nat.pow_le_pow_left hK_le_pow m
        _ = 2 ^ (m * t) := by rw [← pow_mul, mul_comm]
    have hlt_pow : N₀ < 2 ^ t :=
      ((le_max_right _ N₀).trans (le_max_right _ _)).trans_lt (Nat.lt_pow_self one_lt_two)
    have hnat_bound : N₀ * (K + 1) ^ m ≤ 2 ^ K := by
      calc N₀ * (K + 1) ^ m ≤ 2 ^ t * 2 ^ (m * t) := Nat.mul_le_mul hlt_pow.le hpow_m
        _ = 2 ^ K := by rw [← pow_add, show t + m * t = (m + 1) * t by ring]
    have hsum_range : ((2 ^ K : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-α) ≤
        ∑ n ∈ Finset.range (2 ^ K), (l n) ^ α := by
      have hterm : ∀ n ∈ Finset.range (2 ^ K), ((K + 1 : ℕ) : ℝ) ^ (-α) ≤ (l n) ^ α := by
        intro n hn
        have hn_lt : n < 2 ^ K := Finset.mem_range.mp hn
        have hclog_le : Nat.clog 2 (n + 2) ≤ K + 1 := by
          by_contra! hgt
          have hpow : 2 ^ (K + 1) < n + 2 := (Nat.lt_clog_iff_pow_lt one_lt_two).mp hgt
          rw [pow_succ'] at hpow
          omega
        have hclog_pos : (0 : ℝ) < (Nat.clog 2 (n + 2) : ℝ) := by
          exact_mod_cast (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
        have hinv : ((K + 1 : ℕ) : ℝ)⁻¹ ≤ l n :=
          inv_anti₀ hclog_pos (by exact_mod_cast hclog_le)
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hinv hα0
      calc ((2 ^ K : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-α)
          = ∑ _ ∈ Finset.range (2 ^ K), ((K + 1 : ℕ) : ℝ) ^ (-α) := by simp
        _ ≤ ∑ n ∈ Finset.range (2 ^ K), (l n) ^ α := Finset.sum_le_sum hterm
    have hle_S : ∑ n ∈ Finset.range (2 ^ K), (l n) ^ α ≤ S :=
      hsum.sum_le_tsum (Finset.range (2 ^ K)) fun n _ ↦ Real.rpow_nonneg (hpos n).le α
    have hpow_alpha : ((K + 1 : ℕ) : ℝ) ^ α ≤ ((K + 1 : ℕ) : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos K) hm
    have hbig : S < ((2 ^ K : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-α) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
      have hN₀_le : (S + 1) * ((K + 1 : ℕ) : ℝ) ^ α ≤ (N₀ : ℝ) * ((K + 1 : ℕ) : ℝ) ^ m := by
        gcongr
      have hnat_r : ((N₀ : ℝ) * ((K + 1 : ℕ) : ℝ) ^ m) ≤ (2 ^ K : ℕ) := by
        exact_mod_cast hnat_bound
      have h1_le : 1 ≤ ((K + 1 : ℕ) : ℝ) ^ α :=
        Real.one_le_rpow (by exact_mod_cast Nat.succ_pos K) hα0
      linarith
    exact hbig.not_ge (hsum_range.trans hle_S)
  exact phComplexitySet_eq_Ici_of_not_exists_summable hpos hfin hnone

end Examples

end PaperLib.CategoryTheory.Preorder
