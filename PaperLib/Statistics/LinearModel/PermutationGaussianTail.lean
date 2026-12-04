module

public import Mathlib.GroupTheory.Perm.Support
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Probability.Moments.Basic

/-!
# Balanced Permutation Cycle Partitions and Gaussian Permutation-Cancellation Lower Tails

Combinatorial balanced 3-colorings of finite permutations and non-asymptotic exponential lower-tail
inequalities for squared Euclidean distances $\sum_i (x_i - x_{\pi(i)})^2$ and sums
$\sum_i (x_i + x_{\pi(i)})^2$ under i.i.d. standard Gaussian vectors:

1. **Balanced 3-coloring of moved points**: For any permutation $\sigma$ of a finite type $\alpha$,
   `Equiv.Perm.exists_three_partition_moved_card_ge` partitions the moved-point set
   $\mathrm{supp}(\sigma) = \{x \mid \sigma(x) \ne x\}$ into three pairwise disjoint subsets
   $I_0, I_1, I_2$ such that $\sigma(j) \notin I_\ell$ for every $j \in I_\ell$ and
   $\lfloor h / 3 \rfloor \le |I_\ell|$ with $|I_\ell| \le |I_m| + 1$, where
   $h = |\mathrm{supp}(\sigma)|$.
2. **Pairwise-disjoint Gaussian difference and sum $\chi^2$ laws**: Whenever $I$ satisfies
   $\sigma(j) \ne j$ and $\sigma(j) \notin I$ for all $j \in I$, the unordered pairs
   $\{j, \sigma(j)\}$ ($j \in I$) are pairwise disjoint, so $(X_j - X_{\sigma(j)}) / \sqrt{2}$ and
   $(X_j + X_{\sigma(j)}) / \sqrt{2}$ are i.i.d. $\mathcal{N}(0, 1)$ and half the sum of their
   squares follows $\chi^2(|I|)$.
3. **Permutation-cancellation lower tail bounds**: Combining the balanced 3-partition with a
   weighted pigeonhole argument and the exact exponential $\chi^2$ lower Chernoff bound yields
   `ProbabilityTheory.stdGaussian_norm_sq_sub_perm_le_le_exp`,
   `ProbabilityTheory.stdGaussian_norm_sq_add_perm_le_le_exp`, and
   `ProbabilityTheory.stdGaussian_min_sub_add_perm_le_le_exp` with rate
   $\frac{h}{10}(\log\frac{\vartheta}{2h} - \frac{\vartheta}{2h} + 1)$ for $2 \le h$ and
   $0 < \vartheta \le 2h$ (alongside `0 ≤ ϑ` versions handling $\vartheta = 0$).
4. **Non-vacuity witness**: Concrete 3-cycle witness on `Fin 3` (`h = 3`) exercising both the
   balanced 3-partition and the permutation Gaussian lower-tail inequality.

## Main declarations

- `Equiv.Perm.exists_three_partition_moved_card_ge`
- `ProbabilityTheory.iIndepFun.hasLaw_half_sum_sq_sub_of_disjoint_pairs`
- `ProbabilityTheory.iIndepFun.hasLaw_half_sum_sq_add_of_disjoint_pairs`
- `ProbabilityTheory.stdGaussian_norm_sq_sub_perm_le_le_exp`
- `ProbabilityTheory.stdGaussian_norm_sq_add_perm_le_le_exp`
- `ProbabilityTheory.stdGaussian_min_sub_add_perm_le_le_exp`
- `ProbabilityTheory.stdGaussian_norm_sq_sub_perm_le_le_exp_of_nonneg`
- `ProbabilityTheory.stdGaussian_norm_sq_add_perm_le_le_exp_of_nonneg`
- `ProbabilityTheory.stdGaussian_min_sub_add_perm_le_le_exp_of_nonneg`
- `ProbabilityTheory.permutationGaussianTail_fin_three_witness`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators

/-! ### Part 1: Balanced 3-Coloring of Moved Points of a Finite Permutation -/

namespace Equiv.Perm

section BalancedThreePartition

/-- Canonical 3-coloring of a finite cycle of length `L ≥ 2` at step `k < L`:
position `k` receives color `k % 3`, except that when `L % 3 = 1` and `k = L - 1` (which would
otherwise clash with position `0` of color `0`), we recolor the last vertex to `1` (`L ≥ 4` so
`(L - 2) % 3 = 2 ≠ 1` and `0` has color `0 ≠ 1`). -/
private def cycleColor (L k : ℕ) : Fin 3 :=
  if L % 3 = 1 ∧ k + 1 = L then 1 else ⟨k % 3, Nat.mod_lt k (by decide)⟩

private lemma cycleColor_ne_next {L k : ℕ} (hL : 2 ≤ L) (hk : k < L) :
    cycleColor L k ≠ cycleColor L ((k + 1) % L) := by
  dsimp [cycleColor]
  by_cases hmod : L % 3 = 1
  · have hL4 : 4 ≤ L := by omega
    by_cases hlast : k + 1 = L
    · have hk_next : (k + 1) % L = 0 := by rw [hlast, Nat.mod_self]
      have h0 : ¬(L % 3 = 1 ∧ 0 + 1 = L) := by omega
      rw [ite_eq_left ⟨hmod, hlast⟩, hk_next, ite_eq_right h0]
      decide
    · have hk1 : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hk1, ite_eq_right (fun h ↦ hlast h.2)]
      by_cases hpen : k + 2 = L
      · rw [ite_eq_left ⟨hmod, by omega⟩]
        intro heq
        have hv : k % 3 = 1 := congrArg Fin.val heq
        omega
      · rw [ite_eq_right (fun h ↦ hpen (by omega))]
        intro heq
        have hv : k % 3 = (k + 1) % 3 := congrArg Fin.val heq
        omega
  · rw [ite_eq_right (fun h ↦ hmod h.1), ite_eq_right (fun h ↦ hmod h.1)]
    intro heq
    have hv : k % 3 = ((k + 1) % L) % 3 := congrArg Fin.val heq
    by_cases hlast : k + 1 = L
    · have hk_next : (k + 1) % L = 0 := by rw [hlast, Nat.mod_self]
      rw [hk_next, Nat.zero_mod] at hv
      omega
    · have hk1 : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hk1] at hv
      omega

private lemma cycleColor_balanced {L : ℕ} (hL : 2 ≤ L) (ℓ m : Fin 3) :
    ((Finset.range L).filter (fun k ↦ cycleColor L k = ℓ)).card ≤
      ((Finset.range L).filter (fun k ↦ cycleColor L k = m)).card + 1 := by
  have hind : ∀ (n : ℕ) (c : Fin 3),
      ((Finset.range (3 * n)).filter (fun k ↦ k % 3 = c.1)).card = n := by
    intro n c
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.range (3 * (n + 1)) =
          Finset.range (3 * n) ∪ {3 * n, 3 * n + 1, 3 * n + 2} := by
        ext a
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
      · rw [ih]
        have h3 : ({3 * n, 3 * n + 1, 3 * n + 2} : Finset ℕ).filter
            (fun k ↦ k % 3 = c.1) = {3 * n + c.1} := by
          fin_cases c <;>
            ext a <;>
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] <;>
            omega
        rw [h3, Finset.card_singleton]
      · rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton] at ha1 ha2
        omega
  set q := L / 3
  set r := L % 3
  have hdiv : 3 * q + r = L := Nat.div_add_mod L 3
  have hr_lt : r < 3 := Nat.mod_lt L (by decide)
  have hbase : ∀ c : Fin 3,
      ((Finset.range L).filter (fun k ↦ k % 3 = c.1)).card =
        q + if c.1 < r then 1 else 0 := by
    intro c
    have hsplit : Finset.range L =
        Finset.range (3 * q) ∪ (Finset.range r).image (fun i ↦ 3 * q + i) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ha
        by_cases ha3 : a < 3 * q
        · exact Or.inl ha3
        · exact Or.inr ⟨a - 3 * q, by omega, by omega⟩
      · rintro (ha | ⟨i, hi, rfl⟩) <;> omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
    · rw [hind q c]
      congr 1
      by_cases hlt : c.1 < r
      · rw [ite_eq_left hlt]
        have h1 : ((Finset.range r).image (fun i ↦ 3 * q + i)).filter
            (fun k ↦ k % 3 = c.1) = {3 * q + c.1} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨i, hi, rfl⟩, hcol⟩
            omega
          · rintro rfl
            exact ⟨⟨c.1, hlt, rfl⟩, by omega⟩
        rw [h1, Finset.card_singleton]
      · rw [ite_eq_right hlt]
        have h0 : ((Finset.range r).image (fun i ↦ 3 * q + i)).filter
            (fun k ↦ k % 3 = c.1) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range,
            Finset.notMem_empty, iff_false, not_and]
          rintro ⟨i, hi, rfl⟩ hcol
          omega
        rw [h0, Finset.card_empty]
    · rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at ha1 ha2
      omega
  have hrew : ∀ c : Fin 3,
      (Finset.range L).filter (fun k ↦ cycleColor L k = c) =
        (Finset.range L).filter
          (fun k ↦ (if L % 3 = 1 ∧ k + 1 = L then 1 else k % 3) = c.1) := by
    intro c
    refine Finset.filter_congr fun k _ ↦ ?_
    dsimp [cycleColor]
    split_ifs <;> simp [Fin.ext_iff]
  rw [hrew ℓ, hrew m]
  by_cases hr1 : r = 1
  · have hr1' : L % 3 = 1 := hr1
    have hcard_mod : ∀ c : Fin 3,
        ((Finset.range L).filter
          (fun k ↦ (if L % 3 = 1 ∧ k + 1 = L then 1 else k % 3) = c.1)).card =
          if c = 1 then q + 1 else q := by
      intro c
      fin_cases c <;> dsimp only
      · have heq0 : (Finset.range L).filter
            (fun k ↦ (if L % 3 = 1 ∧ k + 1 = L then 1 else k % 3) = 0) =
            ((Finset.range L).filter (fun k ↦ k % 3 = 0)).erase (L - 1) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
          by_cases hk1 : k + 1 = L
          · rw [ite_eq_left ⟨hr1', hk1⟩]; omega
          · rw [ite_eq_right (fun h ↦ hk1 h.2)]; omega
        have hmem : L - 1 ∈ (Finset.range L).filter (fun k ↦ k % 3 = 0) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        have hb0 := hbase 0
        simp only [Fin.val_zero] at hb0 ⊢
        rw [heq0, Finset.card_erase_of_mem hmem, hb0]
        simp [hr1]
      · have heq1 : (Finset.range L).filter
            (fun k ↦ (if L % 3 = 1 ∧ k + 1 = L then 1 else k % 3) = 1) =
            insert (L - 1) ((Finset.range L).filter (fun k ↦ k % 3 = 1)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          by_cases hk1 : k + 1 = L
          · rw [ite_eq_left ⟨hr1', hk1⟩]; omega
          · rw [ite_eq_right (fun h ↦ hk1 h.2)]; omega
        have hnotmem : L - 1 ∉ (Finset.range L).filter (fun k ↦ k % 3 = 1) := by
          simp only [Finset.mem_filter, Finset.mem_range, not_and]
          omega
        have hb1 := hbase 1
        simp only [Fin.val_one] at hb1 ⊢
        rw [heq1, Finset.card_insert_of_notMem hnotmem, hb1]
        simp [hr1]
      · have heq2 : (Finset.range L).filter
            (fun k ↦ (if L % 3 = 1 ∧ k + 1 = L then 1 else k % 3) = 2) =
            (Finset.range L).filter (fun k ↦ k % 3 = 2) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          by_cases hk1 : k + 1 = L
          · rw [ite_eq_left ⟨hr1', hk1⟩]; omega
          · rw [ite_eq_right (fun h ↦ hk1 h.2)]
        have hb2 := hbase 2
        simp only [Fin.val_two] at hb2 ⊢
        rw [heq2, hb2]
        simp [hr1]
    rw [hcard_mod ℓ, hcard_mod m]
    split_ifs <;> omega
  · have hcol_eq : ∀ c : Fin 3,
        (Finset.range L).filter
          (fun k ↦ (if L % 3 = 1 ∧ k + 1 = L then 1 else k % 3) = c.1) =
          (Finset.range L).filter (fun k ↦ k % 3 = c.1) := by
      intro c
      refine Finset.filter_congr fun k _ ↦ ?_
      rw [ite_eq_right (fun h ↦ hr1 h.1)]
    rw [hcol_eq ℓ, hcol_eq m, hbase ℓ, hbase m]
    split_ifs <;> omega

private lemma exists_balanced_three_coloring_cycle {α : Type*} [Fintype α] [DecidableEq α]
    (c : Perm α) (hc : c.IsCycle) :
    ∃ C : Fin 3 → Finset α,
      (Pairwise fun ℓ m ↦ _root_.Disjoint (C ℓ) (C m)) ∧
      (C 0 ∪ C 1 ∪ C 2 = c.support) ∧
      (∀ (ℓ : Fin 3) (j : α), j ∈ C ℓ → c j ∉ C ℓ) ∧
      (∀ ℓ m : Fin 3, (C ℓ).card ≤ (C m).card + 1) := by
  classical
  obtain ⟨x, hx⟩ := hc.nonempty_support
  have hL : 2 ≤ c.support.card := hc.two_le_card_support
  have hcycOn : c.IsCycleOn c.support := by
    convert hc.isCycleOn using 1
    ext y
    simp [mem_support]
  let idxOf : {y : α // y ∈ c.support} → ℕ := fun y ↦
    Classical.choose (hcycOn.exists_pow_eq hx y.2)
  let colorOf : {y : α // y ∈ c.support} → Fin 3 := fun y ↦
    cycleColor c.support.card (idxOf y)
  let C : Fin 3 → Finset α := fun ℓ ↦
    Finset.univ.filter fun j ↦ ∃ hj : j ∈ c.support, colorOf ⟨j, hj⟩ = ℓ
  have hmem_C : ∀ (ℓ : Fin 3) (j : α),
      j ∈ C ℓ ↔ ∃ hj : j ∈ c.support, colorOf ⟨j, hj⟩ = ℓ := by
    intro ℓ j
    simp [C]
  have hidx_spec : ∀ (j : α) (hj : j ∈ c.support),
      idxOf ⟨j, hj⟩ < c.support.card ∧ (c ^ idxOf ⟨j, hj⟩) x = j := fun j hj ↦
    Classical.choose_spec (hcycOn.exists_pow_eq hx hj)
  have hstep : ∀ (j : α) (hj : j ∈ c.support),
      idxOf ⟨c j, apply_mem_support.mpr hj⟩ = (idxOf ⟨j, hj⟩ + 1) % c.support.card := by
    intro j hj
    let k := idxOf ⟨j, hj⟩
    let k' := idxOf ⟨c j, apply_mem_support.mpr hj⟩
    have hk := hidx_spec j hj
    have hk' := hidx_spec (c j) (apply_mem_support.mpr hj)
    have hpow : (c ^ k') x = (c ^ ((k + 1) % c.support.card)) x := by
      rw [hk'.2, ← hk.2, ← mul_apply, ← pow_succ']
      have hmod : c ^ (k + 1) = c ^ ((k + 1) % c.support.card) := by
        rw [← hc.orderOf, pow_mod_orderOf]
      rw [hmod]
    have hmod_lt : (k + 1) % c.support.card < c.support.card := Nat.mod_lt _ (by omega)
    exact hcycOn.injOn_pow_apply hx hk'.1 hmod_lt hpow
  have hC_disj : Pairwise fun ℓ m ↦ _root_.Disjoint (C ℓ) (C m) := by
    intro ℓ m hℓm
    rw [Finset.disjoint_left]
    intro j hjℓ hjm
    rw [hmem_C] at hjℓ hjm
    obtain ⟨hj1, hcol1⟩ := hjℓ
    obtain ⟨hj2, hcol2⟩ := hjm
    exact hℓm (hcol1.symm.trans hcol2)
  have hC_union : C 0 ∪ C 1 ∪ C 2 = c.support := by
    ext j
    simp only [Finset.mem_union, hmem_C]
    constructor
    · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
    · intro hj
      generalize hcol : colorOf ⟨j, hj⟩ = col
      rcases col with ⟨_ | _ | _ | _, _⟩
      · exact Or.inl (Or.inl ⟨hj, hcol⟩)
      · exact Or.inl (Or.inr ⟨hj, hcol⟩)
      · exact Or.inr ⟨hj, hcol⟩
      · omega
  have hC_indep : ∀ (ℓ : Fin 3) (j : α), j ∈ C ℓ → c j ∉ C ℓ := by
    intro ℓ j hjℓ hcjℓ
    rw [hmem_C] at hjℓ hcjℓ
    obtain ⟨hj, hcol1⟩ := hjℓ
    obtain ⟨_, hcol2⟩ := hcjℓ
    have hne := cycleColor_ne_next hL (hidx_spec j hj).1
    have hnext : colorOf ⟨c j, apply_mem_support.mpr hj⟩ =
        cycleColor c.support.card ((idxOf ⟨j, hj⟩ + 1) % c.support.card) := by
      dsimp [colorOf]
      rw [hstep j hj]
    change cycleColor c.support.card (idxOf ⟨j, hj⟩) = ℓ at hcol1
    rw [hnext] at hcol2
    exact hne (hcol1.trans hcol2.symm)
  have hC_card : ∀ ℓ : Fin 3,
      (C ℓ).card =
        ((Finset.range c.support.card).filter
          (fun k ↦ cycleColor c.support.card k = ℓ)).card := by
    intro ℓ
    refine Finset.card_bij (fun j hj ↦ idxOf ⟨j, (hmem_C ℓ j).mp hj |>.1⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj_supp, hcol⟩ := (hmem_C ℓ j).mp hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨(hidx_spec j hj_supp).1, hcol⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have hk₁ := hidx_spec j₁ ((hmem_C ℓ j₁).mp hj₁).1
      have hk₂ := hidx_spec j₂ ((hmem_C ℓ j₂).mp hj₂).1
      rw [← hk₁.2, ← hk₂.2, heq]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      let j := (c ^ k) x
      have hj_supp : j ∈ c.support := pow_apply_mem_support.mpr hx
      have hk_eq : idxOf ⟨j, hj_supp⟩ = k :=
        hcycOn.injOn_pow_apply hx (hidx_spec j hj_supp).1 hk.1 (hidx_spec j hj_supp).2
      refine ⟨j, (hmem_C ℓ j).mpr ⟨hj_supp, ?_⟩, hk_eq⟩
      dsimp [colorOf]
      rw [hk_eq]
      exact hk.2
  refine ⟨C, hC_disj, hC_union, hC_indep, fun ℓ m ↦ ?_⟩
  rw [hC_card ℓ, hC_card m]
  exact cycleColor_balanced hL ℓ m

/-- Any 3-tuple of natural numbers `(f 0, f 1, f 2)` admits a sorting permutation
`q : Equiv.Perm (Fin 3)` such that `f (q 0) ≤ f (q 1) ≤ f (q 2)`. -/
private lemma exists_sort_perm_fin3 (f : Fin 3 → ℕ) :
    ∃ q : Equiv.Perm (Fin 3), f (q 0) ≤ f (q 1) ∧ f (q 1) ≤ f (q 2) := by
  by_cases h1 : f 0 ≤ f 1 ∧ f 1 ≤ f 2
  · exact ⟨1, h1⟩
  by_cases h2 : f 0 ≤ f 2 ∧ f 2 ≤ f 1
  · exact ⟨Equiv.swap 1 2, h2⟩
  by_cases h3 : f 1 ≤ f 0 ∧ f 0 ≤ f 2
  · exact ⟨Equiv.swap 0 1, h3⟩
  by_cases h4 : f 1 ≤ f 2 ∧ f 2 ≤ f 0
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, h4⟩
  by_cases h5 : f 2 ≤ f 0 ∧ f 0 ≤ f 1
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, h5⟩
  · have hsw0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have hsw1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have hsw2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
    refine ⟨Equiv.swap 0 2, ?_, ?_⟩ <;>
      simp only [hsw0, hsw1, hsw2] <;>
      omega

/-- Helper: given two balanced 3-partitions `(A, B)` of disjoint sets, pairing `A` against `B` in
opposite size orders preserves the property that every part differs from every other by at most
`1`. -/
private lemma combine_balanced_three {α : Type*} [DecidableEq α] (A B : Fin 3 → Finset α)
    (hAB : ∀ ℓ m : Fin 3, _root_.Disjoint (A ℓ) (B m))
    (hA_disj : Pairwise fun ℓ m ↦ _root_.Disjoint (A ℓ) (A m))
    (hB_disj : Pairwise fun ℓ m ↦ _root_.Disjoint (B ℓ) (B m))
    (hA_bal : ∀ ℓ m : Fin 3, (A ℓ).card ≤ (A m).card + 1)
    (hB_bal : ∀ ℓ m : Fin 3, (B ℓ).card ≤ (B m).card + 1) :
    ∃ p : Equiv.Perm (Fin 3),
      (Pairwise fun ℓ m ↦ _root_.Disjoint (A ℓ ∪ B (p ℓ)) (A m ∪ B (p m))) ∧
      (∀ ℓ m : Fin 3, (A ℓ ∪ B (p ℓ)).card ≤ (A m ∪ B (p m)).card + 1) := by
  obtain ⟨qA, hA01, hA12⟩ := exists_sort_perm_fin3 (fun i ↦ (A i).card)
  obtain ⟨qB, hB01, hB12⟩ := exists_sort_perm_fin3 (fun i ↦ (B i).card)
  let rev : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let p : Equiv.Perm (Fin 3) := qB * rev * qA⁻¹
  have hp_eval : ∀ i : Fin 3, p (qA i) = qB (rev i) := by
    intro i
    simp [p, Equiv.Perm.mul_apply]
  have hsorted_bal : ∀ i j : Fin 3,
      (A (qA i)).card + (B (p (qA i))).card ≤ (A (qA j)).card + (B (p (qA j))).card + 1 := by
    intro i j
    rw [hp_eval i, hp_eval j]
    have hA_end : (A (qA 2)).card ≤ (A (qA 0)).card + 1 := hA_bal (qA 2) (qA 0)
    have hB_end : (B (qB 2)).card ≤ (B (qB 0)).card + 1 := hB_bal (qB 2) (qB 0)
    have hrev0 : rev 0 = 2 := by decide
    have hrev1 : rev 1 = 1 := by decide
    have hrev2 : rev 2 = 0 := by decide
    have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by
      intro k; fin_cases k <;> decide
    rcases hfin3 i with rfl | rfl | rfl <;>
      rcases hfin3 j with rfl | rfl | rfl <;>
      simp only [hrev0, hrev1, hrev2] <;>
      omega
  refine ⟨p, ?_, fun ℓ m ↦ ?_⟩
  · intro ℓ m hℓm
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hA_disj hℓm, hAB ℓ (p m)⟩, ⟨(hAB m (p ℓ)).symm, hB_disj (p.injective.ne hℓm)⟩⟩
  · rw [Finset.card_union_of_disjoint (hAB ℓ (p ℓ)), Finset.card_union_of_disjoint (hAB m (p m))]
    simpa using hsorted_bal (qA⁻¹ ℓ) (qA⁻¹ m)

/-- **Balanced 3-partition of moved points of a finite permutation**: for any `σ : Equiv.Perm α`,
there exist pairwise disjoint finsets `I : Fin 3 → Finset α` partitioning `σ.support` such that
`σ j ∉ I ℓ` for every `ℓ : Fin 3` and `j ∈ I ℓ`, with `σ.support.card / 3 ≤ (I ℓ).card` and
`(I ℓ).card ≤ (I m).card + 1` for all `ℓ, m : Fin 3`. -/
theorem exists_three_partition_moved_card_ge {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    ∃ I : Fin 3 → Finset α,
      (Pairwise fun ℓ m ↦ _root_.Disjoint (I ℓ) (I m)) ∧
      (I 0 ∪ I 1 ∪ I 2 = σ.support) ∧
      (∀ (ℓ : Fin 3) (j : α), j ∈ I ℓ → σ j ∉ I ℓ) ∧
      (∀ ℓ : Fin 3, σ.support.card / 3 ≤ (I ℓ).card) ∧
      (∀ ℓ m : Fin 3, (I ℓ).card ≤ (I m).card + 1) := by
  classical
  have hmain : ∀ τ : Equiv.Perm α,
      ∃ I : Fin 3 → Finset α,
        (Pairwise fun ℓ m ↦ _root_.Disjoint (I ℓ) (I m)) ∧
        (I 0 ∪ I 1 ∪ I 2 = τ.support) ∧
        (∀ (ℓ : Fin 3) (j : α), j ∈ I ℓ → τ j ∉ I ℓ) ∧
        (∀ ℓ m : Fin 3, (I ℓ).card ≤ (I m).card + 1) := by
    intro τ
    refine cycle_induction_on
      (P := fun ρ : Equiv.Perm α ↦
        ∃ I : Fin 3 → Finset α,
          (Pairwise fun ℓ m ↦ _root_.Disjoint (I ℓ) (I m)) ∧
          (I 0 ∪ I 1 ∪ I 2 = ρ.support) ∧
          (∀ (ℓ : Fin 3) (j : α), j ∈ I ℓ → ρ j ∉ I ℓ) ∧
          (∀ ℓ m : Fin 3, (I ℓ).card ≤ (I m).card + 1)) τ ?_ ?_ ?_
    · refine ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.disjoint_empty_left _, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
    · exact exists_balanced_three_coloring_cycle
    · rintro ρ₁ ρ₂ hdisj _ ⟨I₁, h1_disj, h1_union, h1_indep, h1_bal⟩
        ⟨I₂, h2_disj, h2_union, h2_indep, h2_bal⟩
      have hsupp_disj : _root_.Disjoint ρ₁.support ρ₂.support := hdisj.disjoint_support
      have h1sub : ∀ m, I₁ m ⊆ ρ₁.support := fun m x hx ↦ by
        rw [← h1_union]
        fin_cases m <;> simp only [Finset.mem_union] <;> tauto
      have h2sub : ∀ m, I₂ m ⊆ ρ₂.support := fun m x hx ↦ by
        rw [← h2_union]
        fin_cases m <;> simp only [Finset.mem_union] <;> tauto
      have hAB : ∀ ℓ m : Fin 3, _root_.Disjoint (I₁ ℓ) (I₂ m) := fun ℓ m ↦
        hsupp_disj.mono (h1sub ℓ) (h2sub m)
      obtain ⟨p, hp_disj, hp_bal⟩ :=
        combine_balanced_three I₁ I₂ hAB h1_disj h2_disj h1_bal h2_bal
      refine ⟨fun ℓ ↦ I₁ ℓ ∪ I₂ (p ℓ), hp_disj, ?_, ?_, hp_bal⟩
      · have hI₂ : I₂ (p 0) ∪ I₂ (p 1) ∪ I₂ (p 2) = ρ₂.support := by
          rw [← h2_union]
          ext x
          simp only [Finset.mem_union]
          constructor
          · rintro ((h | h) | h)
            · have hm := h2sub (p 0) h
              rw [← h2_union] at hm; simp only [Finset.mem_union] at hm; exact hm
            · have hm := h2sub (p 1) h
              rw [← h2_union] at hm; simp only [Finset.mem_union] at hm; exact hm
            · have hm := h2sub (p 2) h
              rw [← h2_union] at hm; simp only [Finset.mem_union] at hm; exact hm
          · rintro ((h | h) | h)
            · have h0 : (0 : Fin 3) = p (p.symm 0) := (p.apply_symm_apply 0).symm
              rw [h0] at h
              generalize p.symm 0 = k at h
              fin_cases k <;> tauto
            · have h1 : (1 : Fin 3) = p (p.symm 1) := (p.apply_symm_apply 1).symm
              rw [h1] at h
              generalize p.symm 1 = k at h
              fin_cases k <;> tauto
            · have h2 : (2 : Fin 3) = p (p.symm 2) := (p.apply_symm_apply 2).symm
              rw [h2] at h
              generalize p.symm 2 = k at h
              fin_cases k <;> tauto
        rw [hdisj.support_mul, ← h1_union, ← hI₂]
        ext x
        simp only [Finset.mem_union]
        tauto
      · intro ℓ j hj hmem
        simp only [Finset.mem_union] at hj hmem
        rcases hj with hj1 | hj2
        · have hj_supp1 : j ∈ ρ₁.support := h1sub ℓ hj1
          have hρ₂j : ρ₂ j = j := notMem_support.mp (hdisj.mem_imp hj_supp1)
          have hmul : (ρ₁ * ρ₂) j = ρ₁ j := by rw [mul_apply, hρ₂j]
          rw [hmul] at hmem
          rcases hmem with hm1 | hm2
          · exact h1_indep ℓ j hj1 hm1
          · exact Finset.disjoint_left.mp hsupp_disj (apply_mem_support.mpr hj_supp1)
              (h2sub (p ℓ) hm2)
        · have hj_supp2 : j ∈ ρ₂.support := h2sub (p ℓ) hj2
          have hρ₂j_supp : ρ₂ j ∈ ρ₂.support := apply_mem_support.mpr hj_supp2
          have hρ₁_fix : ρ₁ (ρ₂ j) = ρ₂ j :=
            notMem_support.mp (hdisj.symm.mem_imp hρ₂j_supp)
          have hmul : (ρ₁ * ρ₂) j = ρ₂ j := by rw [mul_apply, hρ₁_fix]
          rw [hmul] at hmem
          rcases hmem with hm1 | hm2
          · exact Finset.disjoint_left.mp hsupp_disj (h1sub ℓ hm1) hρ₂j_supp
          · exact h2_indep (p ℓ) j hj2 hm2
  obtain ⟨I, hdisj, hunion, hindep, hbal⟩ := hmain σ
  refine ⟨I, hdisj, hunion, hindep, fun ℓ ↦ ?_, hbal⟩
  have hsum : (I 0).card + (I 1).card + (I 2).card = σ.support.card := by
    rw [← hunion, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact hdisj (by decide)
    · rw [Finset.disjoint_union_left]
      exact ⟨hdisj (by decide), hdisj (by decide)⟩
  rcases ℓ with ⟨_ | _ | _ | _, _⟩
  · have h1 := hbal 1 0; have h2 := hbal 2 0
    change σ.support.card / 3 ≤ (I 0).card; omega
  · have h0 := hbal 0 1; have h2 := hbal 2 1
    change σ.support.card / 3 ≤ (I 1).card; omega
  · have h0 := hbal 0 2; have h1 := hbal 1 2
    change σ.support.card / 3 ≤ (I 2).card; omega
  · omega

end BalancedThreePartition

end Equiv.Perm

/-! ### Part 2: Pairwise-Disjoint Gaussian Difference and Sum $\chi^2$ Laws -/

namespace ProbabilityTheory

section DisjointPairsChiSquared

/-- Mutually independent random variables grouped along pairwise disjoint finite index blocks
remain mutually independent as block-valued random vectors. -/
private lemma iIndepFun_block_of_pairwiseDisjoint
    {α κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : α → Ω → ℝ} (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    {B : κ → Finset α} (hB : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂)) :
    iIndepFun (fun (j : κ) (ω : Ω) (a : B j) ↦ X a.1 ω) P := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    intro sets hsets
    rw [Finset.set_biInter_insert, Finset.prod_insert hk]
    have hdisj_union : Disjoint (B k) (s.biUnion B) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hB (ne_of_mem_of_not_mem hj hk).symm
    have hind_fin := hindep.indepFun_finset₀ (B k) (s.biUnion B) hdisj_union hmeas
    let restrict_s : (↥(s.biUnion B) → ℝ) → ∀ j : s, (B j.1) → ℝ :=
      fun p j a ↦ p ⟨a.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, a.2⟩⟩
    have hrestrict_meas : Measurable restrict_s :=
      Measurable.of_eval fun j ↦ Measurable.of_eval fun a ↦ measurable_pi_apply _
    have hind_s : IndepFun (fun ω (a : B k) ↦ X a.1 ω)
        (fun ω (j : s) (a : B j.1) ↦ X a.1 ω) P :=
      hind_fin.comp measurable_id hrestrict_meas
    let T_s : Set (∀ j : s, (B j.1) → ℝ) := ⋂ j : s, {y | y j ∈ sets j.1}
    have hT_s_meas : MeasurableSet T_s :=
      MeasurableSet.iInter fun j ↦
        (measurable_pi_apply j) (hsets j.1 (Finset.mem_insert_of_mem j.2))
    have hpre_s : (⋂ j ∈ s, (fun ω (a : B j) ↦ X a.1 ω) ⁻¹' sets j) =
        (fun ω (j : s) (a : B j.1) ↦ X a.1 ω) ⁻¹' T_s := by
      ext ω
      simp [T_s]
    rw [hpre_s, hind_s.measure_inter_preimage_eq_mul _ _ (hsets k (Finset.mem_insert_self k s))
      hT_s_meas, ← hpre_s, ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]

/-- Difference `(X - Y) / √2` of two independent standard normal variables is standard normal. -/
private lemma IndepFun.hasLaw_sub_div_sqrt_two_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (X ω - Y ω) / √2) (gaussianReal 0 1) P := by
  have hnegY : HasLaw (-Y) (gaussianReal 0 1) P := by
    simpa using gaussianReal_neg hY
  have hsum_map : P.map (X + (-Y)) = gaussianReal 0 2 := by
    have hm := gaussianReal_add_gaussianReal_of_indepFun hXY.neg_right hX hnegY
    have h2 : (1 : ℝ≥0) + 1 = 2 := by norm_num
    simpa [h2] using hm
  have hsum_law : HasLaw (fun ω ↦ X ω - Y ω) (gaussianReal 0 2) P := by
    have heq : (fun ω ↦ X ω - Y ω) = X + (-Y) := by
      ext ω; simp [sub_eq_add_neg]
    rw [heq]
    exact ⟨hX.aemeasurable.add hnegY.aemeasurable, hsum_map⟩
  have hdiv := gaussianReal_div_const hsum_law (√2)
  have hv : (2 : ℝ≥0) / NNReal.mk (√2 ^ 2) (sq_nonneg _) = 1 := by
    apply NNReal.coe_injective
    simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  rw [hv, zero_div] at hdiv
  exact hdiv

/-- Sum `(X + Y) / √2` of two independent standard normal variables is standard normal. -/
private lemma IndepFun.hasLaw_add_div_sqrt_two_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (X ω + Y ω) / √2) (gaussianReal 0 1) P := by
  have hsum_map : P.map (X + Y) = gaussianReal 0 2 := by
    have hm := gaussianReal_add_gaussianReal_of_indepFun hXY hX hY
    have h2 : (1 : ℝ≥0) + 1 = 2 := by norm_num
    simpa [h2] using hm
  have hsum_law : HasLaw (fun ω ↦ X ω + Y ω) (gaussianReal 0 2) P :=
    ⟨hX.aemeasurable.add hY.aemeasurable, hsum_map⟩
  have hdiv := gaussianReal_div_const hsum_law (√2)
  have hv : (2 : ℝ≥0) / NNReal.mk (√2 ^ 2) (sq_nonneg _) = 1 := by
    apply NNReal.coe_injective
    simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  rw [hv, zero_div] at hdiv
  exact hdiv

/-- If `X : α → Ω → ℝ` are independent standard Gaussian variables and `I : Finset α` satisfies
`σ j ≠ j` and `σ j ∉ I` for all `j ∈ I`, then the pairs `{j, σ j}` (`j ∈ I`) are pairwise
disjoint, so the normalized differences `(X j - X (σ j)) / √2` are i.i.d. `N(0, 1)` and half
their sum of squares has law `chiSquaredMeasure I.card`. -/
theorem iIndepFun.hasLaw_half_sum_sq_sub_of_disjoint_pairs
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : α → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (σ : Equiv.Perm α) {I : Finset α}
    (hindep_I : ∀ j ∈ I, σ j ∉ I) :
    HasLaw (fun ω ↦ ∑ j ∈ I, (X j ω - X (σ j) ω) ^ 2 / 2)
      (chiSquaredMeasure I.card) P := by
  classical
  let B : I → Finset α := fun j ↦ {j.1, σ j.1}
  have hB_disj : Pairwise fun j₁ j₂ : I ↦ Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hj12 : j₁.1 ≠ j₂.1 := fun h ↦ hne (Subtype.ext h)
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with hx2 | hx2
    · exact hj12 hx2
    · exact hindep_I j₂.1 j₂.2 (hx2 ▸ j₁.2)
    · exact hindep_I j₁.1 j₁.2 (hx2.symm ▸ j₂.2)
    · exact hj12 (σ.injective hx2)
  have hblocks := iIndepFun_block_of_pairwiseDisjoint hindep (fun i ↦ (hlaw i).aemeasurable) hB_disj
  let g : ∀ j : I, (B j → ℝ) → ℝ := fun j y ↦
    (y ⟨j.1, Finset.mem_insert_self _ _⟩ -
      y ⟨σ j.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) / √2
  have hg_meas : ∀ j : I, Measurable (g j) := fun j ↦
    ((measurable_pi_apply (⟨j.1, Finset.mem_insert_self _ _⟩ : B j)).sub
      (measurable_pi_apply
        (⟨σ j.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ : B j))).div_const _
  have hindep_Y : iIndepFun (fun (j : I) (ω : Ω) ↦ (X j.1 ω - X (σ j.1) ω) / √2) P :=
    hblocks.comp g hg_meas
  have hlaw_Y : ∀ j : I,
      HasLaw (fun ω ↦ (X j.1 ω - X (σ j.1) ω) / √2) (gaussianReal 0 1) P := fun j ↦ by
    have hne : j.1 ≠ σ j.1 := fun h ↦ hindep_I j.1 j.2 (h ▸ j.2)
    exact (hindep.indepFun hne).hasLaw_sub_div_sqrt_two_gaussianReal (hlaw j.1) (hlaw (σ j.1))
  have hsq := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep_Y hlaw_Y
  have heq : (fun ω ↦ ∑ j : I, ((X j.1 ω - X (σ j.1) ω) / √2) ^ 2) =
      fun ω ↦ ∑ j ∈ I, (X j ω - X (σ j) ω) ^ 2 / 2 := by
    ext ω
    rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  rw [heq, Fintype.card_coe] at hsq
  exact hsq

/-- Sum-version of `iIndepFun.hasLaw_half_sum_sq_sub_of_disjoint_pairs`: under the same hypotheses,
half the sum of `(X j + X (σ j)) ^ 2` over `j ∈ I` has law `chiSquaredMeasure I.card`. -/
theorem iIndepFun.hasLaw_half_sum_sq_add_of_disjoint_pairs
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : α → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (σ : Equiv.Perm α) {I : Finset α}
    (hindep_I : ∀ j ∈ I, σ j ∉ I) :
    HasLaw (fun ω ↦ ∑ j ∈ I, (X j ω + X (σ j) ω) ^ 2 / 2)
      (chiSquaredMeasure I.card) P := by
  classical
  let B : I → Finset α := fun j ↦ {j.1, σ j.1}
  have hB_disj : Pairwise fun j₁ j₂ : I ↦ Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hj12 : j₁.1 ≠ j₂.1 := fun h ↦ hne (Subtype.ext h)
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with hx2 | hx2
    · exact hj12 hx2
    · exact hindep_I j₂.1 j₂.2 (hx2 ▸ j₁.2)
    · exact hindep_I j₁.1 j₁.2 (hx2.symm ▸ j₂.2)
    · exact hj12 (σ.injective hx2)
  have hblocks := iIndepFun_block_of_pairwiseDisjoint hindep (fun i ↦ (hlaw i).aemeasurable) hB_disj
  let g : ∀ j : I, (B j → ℝ) → ℝ := fun j y ↦
    (y ⟨j.1, Finset.mem_insert_self _ _⟩ +
      y ⟨σ j.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) / √2
  have hg_meas : ∀ j : I, Measurable (g j) := fun j ↦
    ((measurable_pi_apply (⟨j.1, Finset.mem_insert_self _ _⟩ : B j)).add
      (measurable_pi_apply
        (⟨σ j.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ : B j))).div_const _
  have hindep_Y : iIndepFun (fun (j : I) (ω : Ω) ↦ (X j.1 ω + X (σ j.1) ω) / √2) P :=
    hblocks.comp g hg_meas
  have hlaw_Y : ∀ j : I,
      HasLaw (fun ω ↦ (X j.1 ω + X (σ j.1) ω) / √2) (gaussianReal 0 1) P := fun j ↦ by
    have hne : j.1 ≠ σ j.1 := fun h ↦ hindep_I j.1 j.2 (h ▸ j.2)
    exact (hindep.indepFun hne).hasLaw_add_div_sqrt_two_gaussianReal (hlaw j.1) (hlaw (σ j.1))
  have hsq := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep_Y hlaw_Y
  have heq : (fun ω ↦ ∑ j : I, ((X j.1 ω + X (σ j.1) ω) / √2) ^ 2) =
      fun ω ↦ ∑ j ∈ I, (X j ω + X (σ j) ω) ^ 2 / 2 := by
    ext ω
    rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  rw [heq, Fintype.card_coe] at hsq
  exact hsq

end DisjointPairsChiSquared

/-! ### Part 3: Permutation-Cancellation Lower Tail Inequalities -/

section PermutationGaussianTail

/-- Exact Dasgupta–Gupta exponential lower Chernoff bound for `chiSquaredMeasure k` at level
`α * k` (`0 < α ≤ 1`). Kept private to avoid FQN overlap with sibling concentration modules. -/
private lemma hasLaw_chiSquared_le_mul_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {k : ℝ} (hZ : HasLaw Z (chiSquaredMeasure k) P) (hk : 0 < k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    P.real {ω | Z ω ≤ α * k} ≤ Real.exp ((k / 2) * (Real.log α - α + 1)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) := isProbabilityMeasure_chiSquaredMeasure hk.le
  set t : ℝ := -(1 - α) / (2 * α)
  have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have ht_half : t < 2⁻¹ := lt_of_le_of_lt ht0 (by norm_num)
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (chiSquaredMeasure k) := by
    have hmem : t ∈ integrableExpSet id (chiSquaredMeasure k) := by
      rw [integrableExpSet_id_chiSquaredMeasure hk, mem_Iio]
      rwa [one_div]
    simpa [integrableExpSet] using hmem
  have h12t : 1 - 2 * t = α⁻¹ := by
    dsimp [t]
    field_simp
    ring
  have hchernoff := measure_le_le_exp_mul_mgf (μ := chiSquaredMeasure k) (X := id) (α * k) ht0 hint
  have hset : {ω | Z ω ≤ α * k} = Z ⁻¹' Iic (α * k) := rfl
  have hpre : P.real (Z ⁻¹' Iic (α * k)) = (chiSquaredMeasure k).real (Iic (α * k)) := by
    rw [measureReal_def, measureReal_def, ← hZ.map_eq,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iic]
  rw [hset, hpre]
  refine hchernoff.trans ?_
  rw [mgf_id_chiSquaredMeasure hk.le ht_half, h12t, Real.inv_rpow hα0.le, Real.rpow_neg hα0.le,
    inv_inv, Real.rpow_def_of_pos hα0, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlin : -t * (α * k) + Real.log α * (k / 2) = (k / 2) * (Real.log α - α + 1) := by
    dsimp [t]
    field_simp
    ring
  rw [hlin]

/-- Elementary concavity bound `log α - α + 1 ≤ 0` for `0 < α`. -/
private lemma log_sub_add_one_nonpos {α : ℝ} (hα : 0 < α) :
    Real.log α - α + 1 ≤ 0 := by
  linarith [Real.log_le_sub_one_of_pos hα]

/-- Core weighted-pigeonhole + union-bound engine for permutation sums over the 3-partition
`I : Fin 3 → Finset ι` of `σ.support`. -/
private theorem measureReal_sum_perm_pair_sq_le_exp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hh : 2 ≤ σ.support.card)
    {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 2 * (σ.support.card : ℝ))
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {x : ι → ℝ | ∑ i : ι, (x i + s * x (σ i)) ^ 2 ≤ ϑ} ≤
      3 * Real.exp (((σ.support.card : ℝ) / 10) *
        (Real.log (ϑ / (2 * (σ.support.card : ℝ))) - ϑ / (2 * (σ.support.card : ℝ)) + 1)) := by
  let P : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  let _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  obtain ⟨I, hI_disj, hI_union, hI_indep, hI_ge, hI_bal⟩ :=
    σ.exists_three_partition_moved_card_ge
  set h : ℕ := σ.support.card
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  set α : ℝ := ϑ / (2 * (h : ℝ))
  have hα0 : 0 < α := div_pos hϑ0 (by positivity)
  have hα1 : α ≤ 1 := (div_le_one (by positivity)).mpr hϑ1
  have hlog_nonpos : Real.log α - α + 1 ≤ 0 := log_sub_add_one_nonpos hα0
  have hcard_sum : (I 0).card + (I 1).card + (I 2).card = h := by
    dsimp [h]
    rw [← hI_union, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact hI_disj (by decide)
    · rw [Finset.disjoint_union_left]
      exact ⟨hI_disj (by decide), hI_disj (by decide)⟩
  -- Every nonempty `I ℓ` satisfies `h ≤ 5 * (I ℓ).card`:
  -- for `h = 2`, `(I ℓ).card ≥ 1`; for `h ≥ 3`, `(I ℓ).card ≥ h / 3`.
  have hcard_five : ∀ ℓ : Fin 3, 1 ≤ (I ℓ).card → h ≤ 5 * (I ℓ).card := by
    intro ℓ hpos
    have hge := hI_ge ℓ
    omega
  -- Partition sum inequality: `2 * (Z 0 x + Z 1 x + Z 2 x) ≤ ∑ i, (x i + s * x (σ i))^2`.
  let Z : Fin 3 → (ι → ℝ) → ℝ := fun ℓ x ↦ ∑ j ∈ I ℓ, (x j + s * x (σ j)) ^ 2 / 2
  have hdecomp : ∀ x : ι → ℝ,
      2 * (Z 0 x + Z 1 x + Z 2 x) ≤ ∑ i : ι, (x i + s * x (σ i)) ^ 2 := by
    intro x
    have hsub_sum : ∑ i ∈ σ.support, (x i + s * x (σ i)) ^ 2 ≤
        ∑ i : ι, (x i + s * x (σ i)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
    have hpart : ∑ i ∈ σ.support, (x i + s * x (σ i)) ^ 2 =
        2 * (Z 0 x + Z 1 x + Z 2 x) := by
      rw [← hI_union, Finset.sum_union, Finset.sum_union]
      · dsimp [Z]
        simp only [← Finset.sum_div]
        ring
      · exact hI_disj (by decide)
      · rw [Finset.disjoint_union_left]
        exact ⟨hI_disj (by decide), hI_disj (by decide)⟩
    linarith
  -- Weighted pigeonhole inclusion: if `∑ i, ... ≤ ϑ`, then
  -- `∃ ℓ, 1 ≤ (I ℓ).card ∧ Z ℓ x ≤ α * (I ℓ).card`.
  let active : Finset (Fin 3) := Finset.univ.filter fun ℓ ↦ 1 ≤ (I ℓ).card
  have hsub_union : {x : ι → ℝ | ∑ i : ι, (x i + s * x (σ i)) ^ 2 ≤ ϑ} ⊆
      ⋃ ℓ ∈ active, {x : ι → ℝ | Z ℓ x ≤ α * ((I ℓ).card : ℝ)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have hx' : 2 * (Z 0 x + Z 1 x + Z 2 x) ≤ ϑ := (hdecomp x).trans hx
    rw [Set.mem_iUnion₂]
    by_contra hnot
    push Not at hnot
    have hall : ∀ ℓ : Fin 3, α * ((I ℓ).card : ℝ) ≤ Z ℓ x := by
      intro ℓ
      by_cases hpos : 1 ≤ (I ℓ).card
      · have hm : ℓ ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hpos⟩
        exact (not_le.mp (hnot ℓ hm)).le
      · have h0 : I ℓ = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [Z, h0]
    have hex : ∃ ℓ₀ : Fin 3, 1 ≤ (I ℓ₀).card := by
      by_contra hnone
      push Not at hnone
      have h0 := hnone 0
      have h1 := hnone 1
      have h2 := hnone 2
      omega
    obtain ⟨ℓ₀, hℓ₀⟩ := hex
    have hstrict : α * ((I ℓ₀).card : ℝ) < Z ℓ₀ x :=
      not_le.mp (hnot ℓ₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ₀, hℓ₀⟩))
    have hsum_gt : α * (h : ℝ) < Z 0 x + Z 1 x + Z 2 x := by
      have hcast : ((I 0).card : ℝ) + ((I 1).card : ℝ) + ((I 2).card : ℝ) = (h : ℝ) := by
        exact_mod_cast hcard_sum
      have hdist : α * (h : ℝ) =
          α * ((I 0).card : ℝ) + α * ((I 1).card : ℝ) + α * ((I 2).card : ℝ) := by
        rw [← hcast]
        ring
      have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by
        intro k; fin_cases k <;> decide
      rcases hfin3 ℓ₀ with rfl | rfl | rfl <;>
        linarith [hall 0, hall 1, hall 2, hstrict]
    have h2α : 2 * (α * (h : ℝ)) = ϑ := by
      dsimp [α]
      field_simp [hh_pos.ne']
    linarith
  -- Each active `Z ℓ` has law `chiSquaredMeasure (I ℓ).card`.
  have hhindep_pi : iIndepFun (fun (i : ι) (x : ι → ℝ) ↦ x i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw_pi : ∀ i : ι, HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hZ_law : ∀ ℓ : Fin 3, HasLaw (Z ℓ) (chiSquaredMeasure (I ℓ).card) P := by
    intro ℓ
    rcases hs with rfl | rfl
    · simpa [Z, one_mul] using
        hhindep_pi.hasLaw_half_sum_sq_add_of_disjoint_pairs hlaw_pi σ (hI_indep ℓ)
    · simpa [Z, neg_one_mul, ← sub_eq_add_neg] using
        hhindep_pi.hasLaw_half_sum_sq_sub_of_disjoint_pairs hlaw_pi σ (hI_indep ℓ)
  have hactive_card : (active.card : ℝ) ≤ 3 := by
    have hle : active.card ≤ 3 :=
      (Finset.card_le_univ active).trans_eq (Fintype.card_fin 3)
    exact_mod_cast hle
  calc P.real {x : ι → ℝ | ∑ i : ι, (x i + s * x (σ i)) ^ 2 ≤ ϑ}
      ≤ P.real (⋃ ℓ ∈ active, {x : ι → ℝ | Z ℓ x ≤ α * ((I ℓ).card : ℝ)}) :=
        measureReal_mono hsub_union (measure_ne_top P _)
    _ ≤ ∑ ℓ ∈ active, P.real {x : ι → ℝ | Z ℓ x ≤ α * ((I ℓ).card : ℝ)} :=
        measureReal_biUnion_finset_le active _
    _ ≤ ∑ _ℓ ∈ active, Real.exp (((h : ℝ) / 10) * (Real.log α - α + 1)) := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hpos : 1 ≤ (I ℓ).card := (Finset.mem_filter.mp hℓ).2
        have hk_pos : (0 : ℝ) < ((I ℓ).card : ℝ) := Nat.cast_pos.mpr hpos
        refine (hasLaw_chiSquared_le_mul_le_exp (hZ_law ℓ) hk_pos hα0 hα1).trans ?_
        refine Real.exp_le_exp.mpr ?_
        have hfive : (h : ℝ) / 10 ≤ ((I ℓ).card : ℝ) / 2 := by
          have h5 : (h : ℝ) ≤ 5 * ((I ℓ).card : ℝ) := by exact_mod_cast hcard_five ℓ hpos
          linarith
        exact mul_le_mul_of_nonpos_right hfive hlog_nonpos
    _ = (active.card : ℝ) * Real.exp (((h : ℝ) / 10) * (Real.log α - α + 1)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * Real.exp (((h : ℝ) / 10) * (Real.log α - α + 1)) :=
        mul_le_mul_of_nonneg_right hactive_card (Real.exp_nonneg _)

/-- **Gaussian permutation-difference lower tail bound**: for any permutation `σ : Equiv.Perm ι`
on a finite index type `ι` with `2 ≤ σ.support.card` and `0 < ϑ ≤ 2 * σ.support.card`,
under the product standard Gaussian law on `ι → ℝ`,
`P {x | ∑ i, (x i - x (σ i)) ^ 2 ≤ ϑ} ≤ 3 * exp ((h / 10) * (log (ϑ / (2 * h)) - ϑ / (2 * h) + 1))`
where `h = σ.support.card`. -/
theorem stdGaussian_norm_sq_sub_perm_le_le_exp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hh : 2 ≤ σ.support.card)
    {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 2 * (σ.support.card : ℝ)) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {x : ι → ℝ | ∑ i : ι, (x i - x (σ i)) ^ 2 ≤ ϑ} ≤
      3 * Real.exp (((σ.support.card : ℝ) / 10) *
        (Real.log (ϑ / (2 * (σ.support.card : ℝ))) - ϑ / (2 * (σ.support.card : ℝ)) + 1)) := by
  simpa [neg_one_mul, ← sub_eq_add_neg] using
    measureReal_sum_perm_pair_sq_le_exp σ hh hϑ0 hϑ1 (-1) (Or.inr rfl)

/-- **Gaussian permutation-sum lower tail bound**: for any permutation `σ : Equiv.Perm ι`
on a finite index type `ι` with `2 ≤ σ.support.card` and `0 < ϑ ≤ 2 * σ.support.card`,
under the product standard Gaussian law on `ι → ℝ`,
`P {x | ∑ i, (x i + x (σ i)) ^ 2 ≤ ϑ} ≤ 3 * exp ((h / 10) * (log (ϑ / (2 * h)) - ϑ / (2 * h) + 1))`
where `h = σ.support.card`. -/
theorem stdGaussian_norm_sq_add_perm_le_le_exp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hh : 2 ≤ σ.support.card)
    {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 2 * (σ.support.card : ℝ)) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {x : ι → ℝ | ∑ i : ι, (x i + x (σ i)) ^ 2 ≤ ϑ} ≤
      3 * Real.exp (((σ.support.card : ℝ) / 10) *
        (Real.log (ϑ / (2 * (σ.support.card : ℝ))) - ϑ / (2 * (σ.support.card : ℝ)) + 1)) := by
  simpa [one_mul] using
    measureReal_sum_perm_pair_sq_le_exp σ hh hϑ0 hϑ1 1 (Or.inl rfl)

/-- **Gaussian permutation minimum difference/sum lower tail bound**: for any permutation
`σ : Equiv.Perm ι` with `2 ≤ σ.support.card` and `0 < ϑ ≤ 2 * σ.support.card`,
`P {x | min (∑ i, (x i - x (σ i)) ^ 2) (∑ i, (x i + x (σ i)) ^ 2) ≤ ϑ} ≤ 6 * exp (...)`. -/
theorem stdGaussian_min_sub_add_perm_le_le_exp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hh : 2 ≤ σ.support.card)
    {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 2 * (σ.support.card : ℝ)) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {x : ι → ℝ |
          min (∑ i : ι, (x i - x (σ i)) ^ 2) (∑ i : ι, (x i + x (σ i)) ^ 2) ≤ ϑ} ≤
      6 * Real.exp (((σ.support.card : ℝ) / 10) *
        (Real.log (ϑ / (2 * (σ.support.card : ℝ))) - ϑ / (2 * (σ.support.card : ℝ)) + 1)) := by
  have hsub :
      {x : ι → ℝ | min (∑ i : ι, (x i - x (σ i)) ^ 2) (∑ i : ι, (x i + x (σ i)) ^ 2) ≤ ϑ} ⊆
        {x : ι → ℝ | ∑ i : ι, (x i - x (σ i)) ^ 2 ≤ ϑ} ∪
          {x : ι → ℝ | ∑ i : ι, (x i + x (σ i)) ^ 2 ≤ ϑ} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, min_le_iff, Set.mem_union] at hx ⊢
    exact hx
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [stdGaussian_norm_sq_sub_perm_le_le_exp σ hh hϑ0 hϑ1,
    stdGaussian_norm_sq_add_perm_le_le_exp σ hh hϑ0 hϑ1]

/-- Nonnegative-threshold (`0 ≤ ϑ ≤ 2 * h`) version of `stdGaussian_norm_sq_sub_perm_le_le_exp`:
at `ϑ = 0` the event has probability `0` because `chiSquaredMeasure k` (`k ≥ 1`) has no atoms. -/
theorem stdGaussian_norm_sq_sub_perm_le_le_exp_of_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hh : 2 ≤ σ.support.card)
    {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 2 * (σ.support.card : ℝ)) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {x : ι → ℝ | ∑ i : ι, (x i - x (σ i)) ^ 2 ≤ ϑ} ≤
      3 * Real.exp (((σ.support.card : ℝ) / 10) *
        (Real.log (ϑ / (2 * (σ.support.card : ℝ))) - ϑ / (2 * (σ.support.card : ℝ)) + 1)) := by
  rcases hϑ0.eq_or_lt with rfl | hpos
  · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < σ.support.card)
    have hne : σ i₀ ≠ i₀ := Equiv.Perm.mem_support.mp hi₀
    let I : Finset ι := {i₀}
    have hindep_I : ∀ j ∈ I, σ j ∉ I := by
      intro j hj
      rw [Finset.mem_singleton] at hj ⊢
      subst hj
      exact hne
    let P : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
    have hpi : iIndepFun (fun (i : ι) (x : ι → ℝ) ↦ x i) P :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hlaw : ∀ i : ι, HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal 0 1) P := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    have hZ := hpi.hasLaw_half_sum_sq_sub_of_disjoint_pairs hlaw σ hindep_I
    have hsub : {x : ι → ℝ | ∑ i : ι, (x i - x (σ i)) ^ 2 ≤ 0} ⊆
        {x : ι → ℝ | (x i₀ - x (σ i₀)) ^ 2 / 2 = 0} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hle : (x i₀ - x (σ i₀)) ^ 2 ≤ ∑ i : ι, (x i - x (σ i)) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ (x i - x (σ i)) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      have hsq0 : (x i₀ - x (σ i₀)) ^ 2 = 0 := le_antisymm (hle.trans hx) (sq_nonneg _)
      simp [hsq0]
    have hmeas0 : P.real {x : ι → ℝ | (x i₀ - x (σ i₀)) ^ 2 / 2 = 0} = 0 := by
      have heq : {x : ι → ℝ | (x i₀ - x (σ i₀)) ^ 2 / 2 = 0} =
          (fun x : ι → ℝ ↦ ∑ j ∈ I, (x j - x (σ j)) ^ 2 / 2) ⁻¹' {0} := by
        ext x; simp [I]
      rw [heq, measureReal_def,
        ← Measure.map_apply_of_aemeasurable hZ.aemeasurable (MeasurableSet.singleton 0),
        hZ.map_eq]
      simp [I, chiSquaredMeasure_singleton zero_lt_one]
    have hzero : P.real {x : ι → ℝ | ∑ i : ι, (x i - x (σ i)) ^ 2 ≤ 0} = 0 :=
      le_antisymm ((measureReal_mono hsub).trans_eq hmeas0) measureReal_nonneg
    rw [hzero]
    positivity
  · exact stdGaussian_norm_sq_sub_perm_le_le_exp σ hh hpos hϑ1

/-- Nonnegative-threshold (`0 ≤ ϑ ≤ 2 * h`) version of `stdGaussian_norm_sq_add_perm_le_le_exp`. -/
theorem stdGaussian_norm_sq_add_perm_le_le_exp_of_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hh : 2 ≤ σ.support.card)
    {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 2 * (σ.support.card : ℝ)) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {x : ι → ℝ | ∑ i : ι, (x i + x (σ i)) ^ 2 ≤ ϑ} ≤
      3 * Real.exp (((σ.support.card : ℝ) / 10) *
        (Real.log (ϑ / (2 * (σ.support.card : ℝ))) - ϑ / (2 * (σ.support.card : ℝ)) + 1)) := by
  rcases hϑ0.eq_or_lt with rfl | hpos
  · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < σ.support.card)
    have hne : σ i₀ ≠ i₀ := Equiv.Perm.mem_support.mp hi₀
    let I : Finset ι := {i₀}
    have hindep_I : ∀ j ∈ I, σ j ∉ I := by
      intro j hj
      rw [Finset.mem_singleton] at hj ⊢
      subst hj
      exact hne
    let P : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
    have hpi : iIndepFun (fun (i : ι) (x : ι → ℝ) ↦ x i) P :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hlaw : ∀ i : ι, HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal 0 1) P := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    have hZ := hpi.hasLaw_half_sum_sq_add_of_disjoint_pairs hlaw σ hindep_I
    have hsub : {x : ι → ℝ | ∑ i : ι, (x i + x (σ i)) ^ 2 ≤ 0} ⊆
        {x : ι → ℝ | (x i₀ + x (σ i₀)) ^ 2 / 2 = 0} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hle : (x i₀ + x (σ i₀)) ^ 2 ≤ ∑ i : ι, (x i + x (σ i)) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ (x i + x (σ i)) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      have hsq0 : (x i₀ + x (σ i₀)) ^ 2 = 0 := le_antisymm (hle.trans hx) (sq_nonneg _)
      simp [hsq0]
    have hmeas0 : P.real {x : ι → ℝ | (x i₀ + x (σ i₀)) ^ 2 / 2 = 0} = 0 := by
      have heq : {x : ι → ℝ | (x i₀ + x (σ i₀)) ^ 2 / 2 = 0} =
          (fun x : ι → ℝ ↦ ∑ j ∈ I, (x j + x (σ j)) ^ 2 / 2) ⁻¹' {0} := by
        ext x; simp [I]
      rw [heq, measureReal_def,
        ← Measure.map_apply_of_aemeasurable hZ.aemeasurable (MeasurableSet.singleton 0),
        hZ.map_eq]
      simp [I, chiSquaredMeasure_singleton zero_lt_one]
    have hzero : P.real {x : ι → ℝ | ∑ i : ι, (x i + x (σ i)) ^ 2 ≤ 0} = 0 :=
      le_antisymm ((measureReal_mono hsub).trans_eq hmeas0) measureReal_nonneg
    rw [hzero]
    positivity
  · exact stdGaussian_norm_sq_add_perm_le_le_exp σ hh hpos hϑ1

/-- Nonnegative-threshold (`0 ≤ ϑ ≤ 2 * h`) version of `stdGaussian_min_sub_add_perm_le_le_exp`. -/
theorem stdGaussian_min_sub_add_perm_le_le_exp_of_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hh : 2 ≤ σ.support.card)
    {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 2 * (σ.support.card : ℝ)) :
    (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).real
        {x : ι → ℝ |
          min (∑ i : ι, (x i - x (σ i)) ^ 2) (∑ i : ι, (x i + x (σ i)) ^ 2) ≤ ϑ} ≤
      6 * Real.exp (((σ.support.card : ℝ) / 10) *
        (Real.log (ϑ / (2 * (σ.support.card : ℝ))) - ϑ / (2 * (σ.support.card : ℝ)) + 1)) := by
  have hsub :
      {x : ι → ℝ | min (∑ i : ι, (x i - x (σ i)) ^ 2) (∑ i : ι, (x i + x (σ i)) ^ 2) ≤ ϑ} ⊆
        {x : ι → ℝ | ∑ i : ι, (x i - x (σ i)) ^ 2 ≤ ϑ} ∪
          {x : ι → ℝ | ∑ i : ι, (x i + x (σ i)) ^ 2 ≤ ϑ} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, min_le_iff, Set.mem_union] at hx ⊢
    exact hx
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [stdGaussian_norm_sq_sub_perm_le_le_exp_of_nonneg σ hh hϑ0 hϑ1,
    stdGaussian_norm_sq_add_perm_le_le_exp_of_nonneg σ hh hϑ0 hϑ1]

end PermutationGaussianTail

/-! ### Part 4: Concrete 3-Cycle Witness on `Fin 3` -/

section Examples

/-- Concrete non-vacuity witness on `Fin 3` with the 3-cycle `(0 1 2)` (`h = 3`) and threshold
`ϑ = 1`: verifies `exists_three_partition_moved_card_ge` and the permutation Gaussian lower tail
bound. -/
theorem permutationGaussianTail_fin_three_witness :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    σ.support.card = 3 ∧
      (∃ I : Fin 3 → Finset (Fin 3),
        (Pairwise fun ℓ m ↦ _root_.Disjoint (I ℓ) (I m)) ∧
        (I 0 ∪ I 1 ∪ I 2 = σ.support) ∧
        (∀ (ℓ : Fin 3) (j : Fin 3), j ∈ I ℓ → σ j ∉ I ℓ) ∧
        (∀ ℓ : Fin 3, 1 ≤ (I ℓ).card)) ∧
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal (0 : ℝ) 1).real
          {x : Fin 3 → ℝ |
            min (∑ i : Fin 3, (x i - x (σ i)) ^ 2) (∑ i : Fin 3, (x i + x (σ i)) ^ 2) ≤ 1} ≤
        6 * Real.exp ((3 / 10 : ℝ) * (Real.log (1 / 6) - 1 / 6 + 1)) := by
  intro σ
  have hcard : σ.support.card = 3 := by decide
  obtain ⟨I, hdisj, hunion, hindep, hge, _⟩ := σ.exists_three_partition_moved_card_ge
  have htail := stdGaussian_min_sub_add_perm_le_le_exp σ (by omega : 2 ≤ σ.support.card)
    (ϑ := 1) zero_lt_one (by rw [hcard]; norm_num)
  rw [hcard] at htail
  refine ⟨hcard, ⟨I, hdisj, hunion, hindep, fun ℓ ↦ by simpa [hcard] using hge ℓ⟩, ?_⟩
  refine htail.trans_eq ?_
  norm_num

end Examples

end ProbabilityTheory

end
