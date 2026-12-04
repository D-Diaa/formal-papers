module

public import PaperLib.Combinatorics.WienerIndex.Caterpillar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# V-Shaped Spine Optimality and Exact Regimes for Greedy Caterpillars

This file formalizes the spine-degree parameterization of caterpillars (`caterpillarOfSpineDegs`),
derives the exact Wiener-index difference under adjacent spine-degree swaps, proves that every
Wiener-maximizing spine degree ordering is **V-shaped (valley-ordered)** (`IsValleyOrdered`), and
proves that Wang's greedy caterpillar (`greedyCaterpillarSpineDegs`) maximizes the Wiener index
whenever all internal degrees after the two largest are equal (in particular whenever `r ≤ 3`).

## Main declarations

- `SimpleGraph.spineDegPendants` (`spineDegPendants_def`): converts a spine degree tuple
  `d : Fin r → ℕ` into pendant leaf counts (`d i` for `r = 1`, `d i - 1` at spine endpoints,
  `d i - 2` in the spine interior).
- `SimpleGraph.caterpillarOfSpineDegs`: `caterpillarGraph (spineDegPendants d)`.
- `SimpleGraph.degree_caterpillarOfSpineDegs_inl`: every spine vertex `.inl i` has exact degree
  `d i` (`2 ≤ d i`).
- `SimpleGraph.degreeMultiset_caterpillarOfSpineDegs_comp`: permuting spine degrees preserves
  `degreeMultiset`.
- `SimpleGraph.wienerIndex_caterpillarOfSpineDegs_swap_sub`: exact Wiener-index difference when
  swapping two adjacent spine degrees `d k` and `d (k + 1)`.
- `SimpleGraph.IsValleyOrdered` (`isValleyOrdered_iff`): `d` decreases to a minimum at some valley
  index `m : Fin r` and increases thereafter (`d_0 ≥ … ≥ d_m ≤ … ≤ d_{r-1}`).
- `SimpleGraph.isValleyOrdered_of_caterpillar_wienerIndex_maximal`: every permutation-optimal spine
  degree tuple `d : Fin r → ℕ` (`2 ≤ d i`) satisfies `IsValleyOrdered d`.
- `SimpleGraph.caterpillarGraphRevIso`: reversal isomorphism
  `caterpillarGraph (p ∘ Fin.rev) ≃g caterpillarGraph p`.
- `SimpleGraph.greedyCaterpillarPerm`, `SimpleGraph.greedyCaterpillarSpineDegs`: Wang's alternating
  end-to-center greedy caterpillar spine ordering `(d_0, d_2, d_4, …, d_3, d_1)`.
- `SimpleGraph.wienerIndex_caterpillarOfSpineDegs_le_greedy_of_tail_const`: whenever
  `∀ k, 2 ≤ k.val → d k = d ⟨r - 1, _⟩`, `greedyCaterpillarSpineDegs d` maximizes `wienerIndex`
  across all spine permutations `d ∘ σ`.
- `SimpleGraph.wienerIndex_caterpillarOfSpineDegs_le_greedy_of_le_three`: unconditional greedy
  caterpillar maximization for `r ≤ 3` non-leaf vertices.
- `SimpleGraph.isValleyOrdered_counterexample_fin4`: concrete `[Nontrivial]` witness confirming
  `![3, 3, 2, 4]` is valley-ordered and strictly beats `greedyCaterpillarSpineDegs ![4, 3, 3, 2]`.
-/

@[expose] public section

namespace SimpleGraph

section SpineDegreeParameterization

/-- Pendant leaf count needed at spine index `i : Fin r` so that `.inl i` has degree `d i` in
`caterpillarGraph (spineDegPendants d)`. -/
def spineDegPendants {r : ℕ} (d : Fin r → ℕ) (i : Fin r) : ℕ :=
  if r = 1 then d i
  else if i.val = 0 ∨ i.val + 1 = r then d i - 1
  else d i - 2

/-- Definitional case split for `SimpleGraph.spineDegPendants`. -/
theorem spineDegPendants_def {r : ℕ} (d : Fin r → ℕ) (i : Fin r) :
    spineDegPendants d i =
      if r = 1 then d i
      else if i.val = 0 ∨ i.val + 1 = r then d i - 1
      else d i - 2 := rfl

/-- Parameterized caterpillar realizing a prescribed spine degree sequence `d : Fin r → ℕ`. -/
abbrev caterpillarOfSpineDegs {r : ℕ} (d : Fin r → ℕ) :
    SimpleGraph (Fin r ⊕ (Σ i : Fin r, Fin (spineDegPendants d i))) :=
  caterpillarGraph (spineDegPendants d)

/-- Every spine vertex `.inl i` of `caterpillarOfSpineDegs d` has exact degree `d i` whenever
`(2 ≤ r → 2 ≤ d i)`. -/
theorem degree_caterpillarOfSpineDegs_inl {r : ℕ} (d : Fin r → ℕ)
    (hd : 2 ≤ r → ∀ i : Fin r, 2 ≤ d i) (i : Fin r) :
    (caterpillarOfSpineDegs d).degree (.inl i) = d i := by
  have _hr_pos : 1 ≤ r := Nat.one_le_of_lt i.isLt
  by_cases hr1 : r = 1
  · rw [degree_caterpillarGraph_inl_of_eq_one _ hr1 i]
    simp [spineDegPendants, hr1]
  · have hr2 : 2 ≤ r := by omega
    have hdi : 2 ≤ d i := hd hr2 i
    by_cases hend : i.val = 0 ∨ i.val + 1 = r
    · rw [degree_caterpillarGraph_inl_of_endpoint _ hr2 hend]
      simp only [spineDegPendants, hr1, hend, ↓reduceIte]
      omega
    · push Not at hend
      have hint : 0 < i.val ∧ i.val + 1 < r := ⟨Nat.pos_of_ne_zero hend.1, by
        have := i.isLt; omega⟩
      rw [degree_caterpillarGraph_inl_of_interior _ hint.1 hint.2]
      have hne_end : ¬(i.val = 0 ∨ i.val + 1 = r) := by omega
      simp only [spineDegPendants, hr1, hne_end, ↓reduceIte]
      omega

/-- Prefix component size `S_j = 1 + ∑_{i ≤ j} (d i - 1)` for `caterpillarOfSpineDegs d`
(`2 ≤ r`). -/
theorem caterpillarPrefixSize_spineDegPendants {r : ℕ} (hr2 : 2 ≤ r) {d : Fin r → ℕ}
    (hd : ∀ i : Fin r, 2 ≤ d i) (j : Fin (r - 1)) :
    caterpillarPrefixSize (spineDegPendants d) j =
      1 + ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val), (d i - 1) := by
  rw [caterpillarPrefixSize_def]
  have hr1 : r ≠ 1 := by omega
  have hj_lt : j.val + 1 < r := by have := j.isLt; omega
  let i0 : Fin r := ⟨0, by omega⟩
  have hi0_mem : i0 ∈ Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i0, Nat.zero_le _⟩
  rw [← Finset.add_sum_erase _ _ hi0_mem]
  conv_rhs => rw [← Finset.add_sum_erase _ _ hi0_mem]
  have h0_eq : spineDegPendants d i0 + 1 = 1 + (d i0 - 1) := by
    simp [spineDegPendants, hr1, i0]; omega
  have hrest_eq : ∑ x ∈ (Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val)).erase i0,
      (spineDegPendants d x + 1) =
      ∑ x ∈ (Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val)).erase i0, (d x - 1) :=
    Finset.sum_congr rfl fun x hx ↦ by
      obtain ⟨hx_ne, hx_le⟩ := Finset.mem_erase.mp hx
      have hle : x.val ≤ j.val := (Finset.mem_filter.mp hx_le).2
      have hx0 : x.val ≠ 0 := fun hz ↦ hx_ne (Fin.ext hz)
      have hx_end : ¬(x.val = 0 ∨ x.val + 1 = r) := by omega
      have hdx := hd x
      simp only [spineDegPendants, hr1, hx_end, ↓reduceIte]
      omega
  rw [h0_eq, hrest_eq, add_assoc]

/-- Total vertex count `r + ∑ spineDegPendants d i = 2 + ∑ (d i - 1)` (`2 ≤ r`). -/
theorem card_caterpillarOfSpineDegs {r : ℕ} (hr2 : 2 ≤ r) {d : Fin r → ℕ}
    (hd : ∀ i : Fin r, 2 ≤ d i) :
    r + ∑ i : Fin r, spineDegPendants d i = 2 + ∑ i : Fin r, (d i - 1) := by
  let jL : Fin (r - 1) := ⟨r - 2, by omega⟩
  let iL : Fin r := ⟨r - 1, by omega⟩
  have hpref := caterpillarPrefixSize_spineDegPendants hr2 hd jL
  rw [caterpillarPrefixSize_def] at hpref
  have hall : Finset.univ.filter (fun i : Fin r ↦ i.val ≤ jL.val) =
      Finset.univ.erase iL := by
    ext i
    have hi_lt := i.isLt
    exact ⟨fun h ↦ Finset.mem_erase.mpr ⟨fun heq ↦ by
        have hv : i.val = r - 1 := congrArg Fin.val heq
        have hle : i.val ≤ r - 2 := (Finset.mem_filter.mp h).2
        omega, Finset.mem_univ i⟩,
      fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
        change i.val ≤ r - 2
        have hne : i.val ≠ r - 1 := fun hv ↦ (Finset.mem_erase.mp h).1 (Fin.ext hv)
        omega⟩⟩
  rw [hall] at hpref
  have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ spineDegPendants d i + 1)
    (Finset.mem_univ iL)
  have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ d i - 1) (Finset.mem_univ iL)
  have hsum_one :
      ∑ x : Fin r, (spineDegPendants d x + 1) = r + ∑ x : Fin r, spineDegPendants d x := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, add_comm]
  have hpL : spineDegPendants d iL + 1 = d iL := by
    have hr1 : r ≠ 1 := by omega
    have hLr : iL.val + 1 = r := by dsimp [iL]; omega
    have hdL := hd iL
    simp only [spineDegPendants, hr1, hLr, or_true, ↓reduceIte]
    omega
  have hdL := hd iL
  omega

/-- Permuting spine degrees `d ∘ σ` preserves `degreeMultiset` of `caterpillarOfSpineDegs`. -/
theorem degreeMultiset_caterpillarOfSpineDegs_comp {r : ℕ} {d : Fin r → ℕ}
    (hd : 2 ≤ r → ∀ i : Fin r, 2 ≤ d i) (σ : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDegs (d ∘ σ)).degreeMultiset =
      (caterpillarOfSpineDegs d).degreeMultiset := by
  by_cases hr0 : r = 0
  · subst hr0
    have he1 : IsEmpty (Fin 0 ⊕ (Σ i : Fin 0, Fin (spineDegPendants (d ∘ σ) i))) := by
      refine ⟨fun x ↦ ?_⟩; cases x with | inl i => exact Fin.elim0 i | inr s => exact Fin.elim0 s.1
    have he2 : IsEmpty (Fin 0 ⊕ (Σ i : Fin 0, Fin (spineDegPendants d i))) := by
      refine ⟨fun x ↦ ?_⟩; cases x with | inl i => exact Fin.elim0 i | inr s => exact Fin.elim0 s.1
    rw [degreeMultiset_eq_map, degreeMultiset_eq_map]
    simp
  · by_cases hr1 : r = 1
    · subst hr1
      have hσ : d ∘ σ = d := funext fun i ↦ congrArg d (Subsingleton.elim (σ i) i)
      rw [hσ]
    · have hr2 : 2 ≤ r := by omega
      have hd' : ∀ i : Fin r, 2 ≤ (d ∘ σ) i := fun i ↦ hd hr2 (σ i)
      have hn_eq : r + ∑ i : Fin r, spineDegPendants (d ∘ σ) i =
          r + ∑ i : Fin r, spineDegPendants d i := by
        rw [card_caterpillarOfSpineDegs hr2 hd', card_caterpillarOfSpineDegs hr2 (hd hr2)]
        congr 1
        exact Equiv.sum_comp σ (fun i ↦ d i - 1)
      have hleaf_card : Fintype.card (Σ i : Fin r, Fin (spineDegPendants (d ∘ σ) i)) =
          Fintype.card (Σ i : Fin r, Fin (spineDegPendants d i)) := by
        simp only [Fintype.card_sigma, Fintype.card_fin]
        omega
      let leafEqv : (Σ i : Fin r, Fin (spineDegPendants (d ∘ σ) i)) ≃
          (Σ i : Fin r, Fin (spineDegPendants d i)) :=
        (Fintype.equivFin _).trans ((finCongr hleaf_card).trans (Fintype.equivFin _).symm)
      refine degreeMultiset_eq_of_equiv_degree (Equiv.sumCongr σ leafEqv) fun v ↦ ?_
      cases v with
      | inl i =>
        change (caterpillarOfSpineDegs d).degree (.inl (σ i)) =
          (caterpillarOfSpineDegs (d ∘ σ)).degree (.inl i)
        rw [degree_caterpillarOfSpineDegs_inl d (fun _ ↦ hd hr2) (σ i),
          degree_caterpillarOfSpineDegs_inl (d ∘ σ) (fun _ ↦ hd') i]
        rfl
      | inr x =>
        change (caterpillarOfSpineDegs d).degree (.inr (leafEqv x)) =
          (caterpillarOfSpineDegs (d ∘ σ)).degree (.inr x)
        rw [degree_caterpillarGraph_inr, degree_caterpillarGraph_inr]

end SpineDegreeParameterization

section ValleyOptimality

private lemma sum_swap_invariant {r : ℕ} {d : Fin r → ℕ} (k : Fin (r - 1))
    {j : Fin (r - 1)} (hgt : k.val < j.val) :
    let k₀ : Fin r := ⟨k.val, by have := k.isLt; omega⟩
    let k₁ : Fin r := ⟨k.val + 1, by have := k.isLt; omega⟩
    let σ : Equiv.Perm (Fin r) := Equiv.swap k₀ k₁
    ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val), ((d ∘ σ) i - 1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val), (d i - 1) := by
  intro k₀ k₁ σ
  refine Finset.sum_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun i hi ↦ ⟨σ i, ?_, Equiv.swap_apply_self k₀ k₁ i⟩)
    (fun _ _ ↦ rfl)
  · have hi_le := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases h0 : i = k₀
    · rw [h0]; simp only [σ, Equiv.swap_apply_left, k₁]; omega
    · by_cases h1 : i = k₁
      · rw [h1]; simp only [σ, Equiv.swap_apply_right, k₀]; omega
      · simp [σ, Equiv.swap_apply_of_ne_of_ne h0 h1, hi_le]
  · have hi_le := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases h0 : i = k₀
    · rw [h0]; simp only [σ, Equiv.swap_apply_left, k₁]; omega
    · by_cases h1 : i = k₁
      · rw [h1]; simp only [σ, Equiv.swap_apply_right, k₀]; omega
      · simp [σ, Equiv.swap_apply_of_ne_of_ne h0 h1, hi_le]

/-- **Exact Wiener-Index Difference Under an Adjacent Spine-Degree Swap**:
swapping `d k` and `d (k + 1)` (`2 ≤ r`, `∀ i, 2 ≤ d i`) changes the Wiener index by
`(d (k + 1) - d k) * ((1 + ∑_{i > k + 1} (d i - 1)) - (1 + ∑_{i < k} (d i - 1)))`. -/
theorem wienerIndex_caterpillarOfSpineDegs_swap_sub {r : ℕ} (hr2 : 2 ≤ r)
    {d : Fin r → ℕ} (hd : ∀ i : Fin r, 2 ≤ d i) (k : Fin (r - 1)) :
    let k₀ : Fin r := ⟨k.val, by have := k.isLt; omega⟩
    let k₁ : Fin r := ⟨k.val + 1, by have := k.isLt; omega⟩
    let σ : Equiv.Perm (Fin r) := Equiv.swap k₀ k₁
    (((caterpillarOfSpineDegs (d ∘ σ)).wienerIndex : ℤ) -
      (caterpillarOfSpineDegs d).wienerIndex) =
      ((d k₁ : ℤ) - d k₀) *
        ((1 + ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ k.val + 1 < i.val),
            ((d i - 1 : ℕ) : ℤ)) -
          (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k.val),
            ((d i - 1 : ℕ) : ℤ))) := by
  classical
  let k₀ : Fin r := ⟨k.val, by have := k.isLt; omega⟩
  let k₁ : Fin r := ⟨k.val + 1, by have := k.isLt; omega⟩
  have hk_ne : k₀ ≠ k₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [k₀, k₁] at hv; omega
  let σ : Equiv.Perm (Fin r) := Equiv.swap k₀ k₁
  have hd' : ∀ i : Fin r, 2 ≤ (d ∘ σ) i := fun i ↦ hd (σ i)
  have hr1 : 1 ≤ r := by omega
  have hp_sum_eq : ∑ i : Fin r, spineDegPendants (d ∘ σ) i = ∑ i : Fin r, spineDegPendants d i := by
    have h1 := card_caterpillarOfSpineDegs hr2 hd'
    have h2 := card_caterpillarOfSpineDegs hr2 hd
    have h3 : ∑ i : Fin r, ((d ∘ σ) i - 1) = ∑ i : Fin r, (d i - 1) :=
      Equiv.sum_comp σ (fun i ↦ d i - 1)
    omega
  let n := r + ∑ i : Fin r, spineDegPendants d i
  change (((caterpillarOfSpineDegs (d ∘ σ)).wienerIndex : ℤ) -
    (caterpillarOfSpineDegs d).wienerIndex) = _
  rw [wienerIndex_caterpillarGraph hr1 (spineDegPendants (d ∘ σ)),
    wienerIndex_caterpillarGraph hr1 (spineDegPendants d), hp_sum_eq]
  rw [show r + ∑ i : Fin r, spineDegPendants d i = n from rfl]
  rw [Nat.cast_add, Nat.cast_add]
  have hcancel : ∀ (L S1 S2 : ℤ), (L + S1) - (L + S2) = S1 - S2 := fun _ _ _ ↦ by ring
  rw [hcancel, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hother_zero : ∑ j ∈ Finset.univ.erase k,
      (((caterpillarPrefixSize (spineDegPendants (d ∘ σ)) j *
          (n - caterpillarPrefixSize (spineDegPendants (d ∘ σ)) j) : ℕ) : ℤ) -
        ((caterpillarPrefixSize (spineDegPendants d) j *
          (n - caterpillarPrefixSize (spineDegPendants d) j) : ℕ) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ne : j ≠ k := (Finset.mem_erase.mp hj).1
    have hpref_eq : caterpillarPrefixSize (spineDegPendants (d ∘ σ)) j =
        caterpillarPrefixSize (spineDegPendants d) j := by
      rw [caterpillarPrefixSize_spineDegPendants hr2 hd' j,
        caterpillarPrefixSize_spineDegPendants hr2 hd j]
      congr 1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj_ne) with hlt | hgt
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
        have hik₀ : i ≠ k₀ := fun h ↦ by rw [h] at hi_le; dsimp [k₀] at hi_le; omega
        have hik₁ : i ≠ k₁ := fun h ↦ by rw [h] at hi_le; dsimp [k₁] at hi_le; omega
        simp [σ, Equiv.swap_apply_of_ne_of_ne hik₀ hik₁]
      · exact sum_swap_invariant k hgt
    rw [hpref_eq, sub_self]
  rw [hother_zero, add_zero]
  let A : ℕ := 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k.val), (d i - 1)
  let C : ℕ := 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ k.val + 1 < i.val), (d i - 1)
  have hset_k : Finset.univ.filter (fun i : Fin r ↦ i.val ≤ k.val) =
      insert k₀ (Finset.univ.filter (fun i : Fin r ↦ i.val < k.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀]
    exact ⟨fun h ↦ by
        rcases eq_or_lt_of_le h with heq | hlt
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr hlt,
      fun h ↦ by
        rcases h with rfl | hlt
        · exact le_rfl
        · exact le_of_lt hlt⟩
  have hnot_k : k₀ ∉ Finset.univ.filter (fun i : Fin r ↦ i.val < k.val) := by simp [k₀]
  have hSk : caterpillarPrefixSize (spineDegPendants d) k = A + (d k₀ - 1) := by
    rw [caterpillarPrefixSize_spineDegPendants hr2 hd k, hset_k, Finset.sum_insert hnot_k]
    dsimp only [A]; omega
  have hSk' : caterpillarPrefixSize (spineDegPendants (d ∘ σ)) k = A + (d k₁ - 1) := by
    rw [caterpillarPrefixSize_spineDegPendants hr2 hd' k, hset_k, Finset.sum_insert hnot_k]
    have h0_swap : (d ∘ σ) k₀ = d k₁ := by simp [σ]
    have hlt_eq : ∑ x ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k.val), ((d ∘ σ) x - 1) =
        ∑ x ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k.val), (d x - 1) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hlt := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ k₀ := fun h ↦ by rw [h] at hlt; dsimp [k₀] at hlt; omega
        have hx1 : x ≠ k₁ := fun h ↦ by rw [h] at hlt; dsimp [k₁] at hlt; omega
        simp [σ, Equiv.swap_apply_of_ne_of_ne hx0 hx1]
    rw [h0_swap, hlt_eq]; dsimp only [A]; omega
  have hn_decomp : n = A + (d k₀ - 1) + (d k₁ - 1) + C := by
    have hn_card := card_caterpillarOfSpineDegs hr2 hd
    let F_lt := Finset.univ.filter (fun i : Fin r ↦ i.val < k.val)
    let F_gt := Finset.univ.filter (fun i : Fin r ↦ k.val + 1 < i.val)
    have hpart : (Finset.univ : Finset (Fin r)) = insert k₀ (insert k₁ (F_lt ∪ F_gt)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, F_lt, F_gt,
        Finset.mem_filter, true_and, true_iff]
      by_cases h0 : i.val = k.val
      · exact Or.inl (Fin.ext h0)
      · by_cases h1 : i.val = k.val + 1
        · exact Or.inr (Or.inl (Fin.ext h1))
        · rcases lt_trichotomy i.val k.val with hlt | heq | hgt
          · exact Or.inr (Or.inr (Or.inl hlt))
          · exact (h0 heq).elim
          · exact Or.inr (Or.inr (Or.inr (by omega)))
    have h0_nin : k₀ ∉ insert k₁ (F_lt ∪ F_gt) := by simp [hk_ne, F_lt, F_gt, k₀]
    have h1_nin : k₁ ∉ F_lt ∪ F_gt := by simp [F_lt, F_gt, k₁]
    have hdisj_lg : Disjoint F_lt F_gt :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        have v1 := (Finset.mem_filter.mp h1).2
        have v2 := (Finset.mem_filter.mp h2).2
        omega
    have htot_d1 : ∑ i : Fin r, (d i - 1) =
        (d k₀ - 1) + (d k₁ - 1) + (∑ i ∈ F_lt, (d i - 1)) + ∑ i ∈ F_gt, (d i - 1) := by
      conv_lhs => rw [hpart, Finset.sum_insert h0_nin, Finset.sum_insert h1_nin,
        Finset.sum_union hdisj_lg]
      ring
    dsimp only [n, A, C, F_lt, F_gt] at htot_d1 ⊢
    omega
  rw [hSk, hSk']
  have hsub1 : n - (A + (d k₁ - 1)) = (d k₀ - 1) + C := by omega
  have hsub2 : n - (A + (d k₀ - 1)) = (d k₁ - 1) + C := by omega
  rw [hsub1, hsub2]
  have hd0_ge : 1 ≤ d k₀ := by have := hd k₀; omega
  have hd1_ge : 1 ≤ d k₁ := by have := hd k₁; omega
  push_cast
  have hcast0 : (((d k₀ - 1 : ℕ) : ℤ)) = (d k₀ : ℤ) - 1 := Nat.cast_sub hd0_ge
  have hcast1 : (((d k₁ - 1 : ℕ) : ℤ)) = (d k₁ : ℤ) - 1 := Nat.cast_sub hd1_ge
  rw [hcast0, hcast1]
  dsimp only [A, C]
  push_cast
  ring

/-- A sequence `d : Fin r → ℕ` is **valley-ordered (V-shaped)** if it decreases down to some index
`m : Fin r` and increases thereafter. -/
def IsValleyOrdered {r : ℕ} (d : Fin r → ℕ) : Prop :=
  1 ≤ r → ∃ m : Fin r,
    (∀ i j : Fin r, i ≤ j → j ≤ m → d j ≤ d i) ∧
    (∀ i j : Fin r, m ≤ i → i ≤ j → d i ≤ d j)

/-- Definitional unfolding of `SimpleGraph.IsValleyOrdered`. -/
theorem isValleyOrdered_iff {r : ℕ} (d : Fin r → ℕ) :
    IsValleyOrdered d ↔
      (1 ≤ r → ∃ m : Fin r,
        (∀ i j : Fin r, i ≤ j → j ≤ m → d j ≤ d i) ∧
        (∀ i j : Fin r, m ≤ i → i ≤ j → d i ≤ d j)) := Iff.rfl

private lemma valley_of_downward_closed_set {r : ℕ} (hr2 : 2 ≤ r) {d : Fin r → ℕ}
    (S : Finset (Fin (r - 1)))
    (hdown : ∀ {k₁ k₂ : Fin (r - 1)}, k₁ < k₂ → k₂ ∈ S → k₁ ∈ S)
    (hleft : ∀ k ∈ S,
      d ⟨k.val + 1, by have := k.isLt; omega⟩ ≤ d ⟨k.val, by have := k.isLt; omega⟩)
    (hright : ∀ k : Fin (r - 1), k ∉ S →
      d ⟨k.val, by have := k.isLt; omega⟩ ≤ d ⟨k.val + 1, by have := k.isLt; omega⟩) :
    ∃ m : Fin r,
      (∀ i j : Fin r, i ≤ j → j ≤ m → d j ≤ d i) ∧
      (∀ i j : Fin r, m ≤ i → i ≤ j → d i ≤ d j) := by
  have _ := hr2
  let m : Fin r := ⟨S.card, by
    have hc : S.card ≤ Fintype.card (Fin (r - 1)) := Finset.card_le_univ S
    rw [Fintype.card_fin] at hc; omega⟩
  have hS_iff : ∀ k : Fin (r - 1), k ∈ S ↔ k.val < S.card := fun k ↦ by
    constructor
    · intro hk
      have hsub : Finset.univ.filter (fun j : Fin (r - 1) ↦ j ≤ k) ⊆ S := fun j hj ↦ by
        rcases eq_or_lt_of_le (Finset.mem_filter.mp hj).2 with rfl | hlt
        · exact hk
        · exact hdown hlt hk
      have hcard_le := Finset.card_le_card hsub
      have hc_pref : (Finset.univ.filter (fun j : Fin (r - 1) ↦ j ≤ k)).card = k.val + 1 := by
        refine Finset.card_bij (fun j _ ↦ j.val)
          (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun t ht ↦ ⟨⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) (by have := k.isLt; omega)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp ht)⟩,
            rfl⟩) |>.trans (Finset.card_range (k.val + 1))
      omega
    · intro hlt_c
      by_contra hnot_S
      have hsub : S ⊆ Finset.univ.filter (fun j : Fin (r - 1) ↦ j.val < k.val) := fun j hj ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        rcases eq_or_lt_of_le (Fin.le_def.mpr (not_lt.mp hge)) with rfl | hlt_kj
        · exact hnot_S hj
        · exact hnot_S (hdown hlt_kj hj)
      have hcard_le := Finset.card_le_card hsub
      have hc_lt : (Finset.univ.filter (fun j : Fin (r - 1) ↦ j.val < k.val)).card = k.val := by
        refine Finset.card_bij (fun j _ ↦ j.val)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun t ht ↦ ⟨⟨t, lt_trans (Finset.mem_range.mp ht) k.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩) |>.trans
          (Finset.card_range k.val)
      omega
  refine ⟨m, fun i j hij hjm ↦ ?_, fun i j him hij ↦ ?_⟩
  · suffices ∀ (s : ℕ) (a b : Fin r), b.val - a.val = s → a ≤ b → b ≤ m → d b ≤ d a from
      this (j.val - i.val) i j rfl hij hjm
    intro s
    induction s with
    | zero =>
      intro a b h0 hab _
      have heq : a = b := Fin.ext (by have := Fin.le_def.mp hab; omega)
      rw [heq]
    | succ s ih =>
      intro a b hs hab hbm
      have hab_lt : a.val < b.val := by have := Fin.le_def.mp hab; omega
      have hb_le : b.val ≤ S.card := Fin.le_def.mp hbm
      have ha_r1 : a.val < r - 1 := by have := b.isLt; omega
      let a' : Fin r := ⟨a.val + 1, by have := b.isLt; omega⟩
      have hstep := hleft ⟨a.val, ha_r1⟩ ((hS_iff ⟨a.val, ha_r1⟩).mpr (by dsimp; omega))
      exact (ih a' b (by dsimp [a']; omega) (Fin.le_def.mpr (by dsimp [a']; omega)) hbm).trans hstep
  · suffices ∀ (s : ℕ) (a b : Fin r), b.val - a.val = s → m ≤ a → a ≤ b → d a ≤ d b from
      this (j.val - i.val) i j rfl him hij
    intro s
    induction s with
    | zero =>
      intro a b h0 _ hab
      have heq : a = b := Fin.ext (by have := Fin.le_def.mp hab; omega)
      rw [heq]
    | succ s ih =>
      intro a b hs hma hab
      have hab_lt : a.val < b.val := by have := Fin.le_def.mp hab; omega
      have ha_ge : S.card ≤ a.val := Fin.le_def.mp hma
      have ha_lt_r1 : a.val < r - 1 := by have := b.isLt; omega
      let a' : Fin r := ⟨a.val + 1, by have := b.isLt; omega⟩
      have hstep := hright ⟨a.val, ha_lt_r1⟩
        (fun hin ↦ not_lt_of_ge ha_ge ((hS_iff ⟨a.val, ha_lt_r1⟩).mp hin))
      exact hstep.trans (ih a' b (by dsimp [a']; omega)
        (Fin.le_def.mpr (by dsimp [m, a']; omega))
        (Fin.le_def.mpr (by dsimp [a']; omega)))

/-- **V-Shaped (Valley-Ordered) Spine Optimality**: every spine degree tuple `d : Fin r → ℕ`
(`∀ i, 2 ≤ d i`) that maximizes `wienerIndex` across all permutations `d ∘ σ` satisfies
`IsValleyOrdered d`. -/
theorem isValleyOrdered_of_caterpillar_wienerIndex_maximal {r : ℕ} {d : Fin r → ℕ}
    (hd : ∀ i : Fin r, 2 ≤ d i)
    (hmax : ∀ σ : Equiv.Perm (Fin r),
      (caterpillarOfSpineDegs (d ∘ σ)).wienerIndex ≤ (caterpillarOfSpineDegs d).wienerIndex) :
    IsValleyOrdered d := by
  intro hr
  by_cases hr1 : r = 1
  · refine ⟨⟨0, hr⟩, fun i j _ _ ↦ ?_, fun i j _ _ ↦ ?_⟩ <;>
      · subst hr1; rw [Subsingleton.elim i j]
  · have hr2 : 2 ≤ r := by omega
    let bal : Fin (r - 1) → ℤ := fun k ↦
      (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k.val), ((d i - 1 : ℕ) : ℤ)) -
        (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ k.val + 1 < i.val), ((d i - 1 : ℕ) : ℤ))
    have hbal_strict : StrictMono bal := fun k₁ k₂ hlt ↦ by
      have hk12 : k₁.val < k₂.val := Fin.lt_def.mp hlt
      have hsub1 : Finset.univ.filter (fun i : Fin r ↦ i.val < k₁.val) ⊂
          Finset.univ.filter (fun i : Fin r ↦ i.val < k₂.val) :=
        Finset.ssubset_iff_of_subset (fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hi).2 hk12⟩)
          |>.mpr ⟨⟨k₁.val, by have := k₁.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk12⟩, by simp⟩
      obtain ⟨x, hx2, hx1⟩ := Finset.exists_of_ssubset hsub1
      have hsum1_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k₁.val),
            ((d i - 1 : ℕ) : ℤ) <
          ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k₂.val), ((d i - 1 : ℕ) : ℤ) := by
        rw [← Finset.add_sum_erase _ _ hx2]
        have hsub_er : Finset.univ.filter (fun i : Fin r ↦ i.val < k₁.val) ⊆
            (Finset.univ.filter (fun i : Fin r ↦ i.val < k₂.val)).erase x :=
          fun i hi ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hx1 (heq ▸ hi), hsub1.1 hi⟩
        have hle_er := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i : Fin r ↦ ((d i - 1 : ℕ) : ℤ)) hsub_er fun _ _ _ ↦ Int.natCast_nonneg _
        have hdx : (1 : ℤ) ≤ ((d x - 1 : ℕ) : ℤ) := by have := hd x; omega
        linarith
      have hsub2 : Finset.univ.filter (fun i : Fin r ↦ k₂.val + 1 < i.val) ⊆
          Finset.univ.filter (fun i : Fin r ↦ k₁.val + 1 < i.val) :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hi).2; omega⟩
      have hsum2_le := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i : Fin r ↦ ((d i - 1 : ℕ) : ℤ)) hsub2 fun _ _ _ ↦ Int.natCast_nonneg _
      dsimp only [bal]; linarith
    have hadj_opt : ∀ k : Fin (r - 1),
        (bal k < 0 →
          d ⟨k.val + 1, by have := k.isLt; omega⟩ ≤ d ⟨k.val, by have := k.isLt; omega⟩) ∧
        (0 < bal k →
          d ⟨k.val, by have := k.isLt; omega⟩ ≤ d ⟨k.val + 1, by have := k.isLt; omega⟩) :=
      fun k ↦ by
        let k₀ : Fin r := ⟨k.val, by have := k.isLt; omega⟩
        let k₁ : Fin r := ⟨k.val + 1, by have := k.isLt; omega⟩
        have hle := hmax (Equiv.swap k₀ k₁)
        have hdiff := wienerIndex_caterpillarOfSpineDegs_swap_sub hr2 hd k
        have hprod_nonpos : ((d k₁ : ℤ) - d k₀) * (-bal k) ≤ 0 := by
          dsimp only [bal]
          have hd' : (((caterpillarOfSpineDegs (d ∘ Equiv.swap k₀ k₁)).wienerIndex : ℤ) -
              (caterpillarOfSpineDegs d).wienerIndex) ≤ 0 := by omega
          linarith
        exact ⟨fun hneg ↦ by by_contra hgt; nlinarith,
               fun hpos ↦ by by_contra hgt; nlinarith⟩
    classical
    let P : Fin (r - 1) → Prop := fun k ↦
      bal k < 0 ∨ (bal k = 0 ∧ d ⟨k.val + 1, by have := k.isLt; omega⟩ ≤
        d ⟨k.val, by have := k.isLt; omega⟩)
    let S := Finset.univ.filter P
    refine valley_of_downward_closed_set hr2 S
      (fun {k₁ k₂} hlt hk₂ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun k hk ↦ ?_) (fun k hk_not ↦ ?_)
    · have hb_lt := hbal_strict hlt
      rcases (Finset.mem_filter.mp hk₂).2 with hneg | ⟨hzero, _⟩ <;> exact Or.inl (by omega)
    · rcases (Finset.mem_filter.mp hk).2 with hneg | ⟨_, hle⟩
      · exact (hadj_opt k).1 hneg
      · exact hle
    · have hnot_P : ¬ P k := fun hp ↦ hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      rcases lt_trichotomy (bal k) 0 with hneg | hzero | hpos
      · exact (hnot_P (Or.inl hneg)).elim
      · exact le_of_lt (not_le.mp fun hle ↦ hnot_P (Or.inr ⟨hzero, hle⟩))
      · exact (hadj_opt k).2 hpos

end ValleyOptimality

section GreedyCaterpillarRegimes

/-- Reversing the spine `i ↦ i.rev` gives a graph isomorphism on `caterpillarGraph`. -/
def caterpillarGraphRevIso {r : ℕ} (p : Fin r → ℕ) :
    caterpillarGraph (p ∘ Fin.rev) ≃g caterpillarGraph p where
  toFun
    | .inl i => .inl i.rev
    | .inr ⟨i, k⟩ => .inr ⟨i.rev, k⟩
  invFun
    | .inl i => .inl i.rev
    | .inr ⟨i, k⟩ => .inr ⟨i.rev, by simpa [Function.comp_apply, Fin.rev_rev] using k⟩
  left_inv
    | .inl _ => by simp
    | .inr ⟨i, _⟩ => congrArg Sum.inr (Sigma.ext (Fin.rev_rev i) (by simp))
  right_inv
    | .inl _ => by simp
    | .inr ⟨i, _⟩ => congrArg Sum.inr (Sigma.ext (Fin.rev_rev i) (by simp))
  map_rel_iff' {a b} := by
    cases a with
    | inl ia =>
      cases b with
      | inl ib =>
        change (pathGraph r).Adj ia.rev ib.rev ↔ (pathGraph r).Adj ia ib
        simp only [pathGraph_adj, Fin.val_rev]
        have := ia.isLt; have := ib.isLt; omega
      | inr sb =>
        rcases sb with ⟨ib, _⟩
        simp [Fin.rev_inj]
    | inr sa =>
      rcases sa with ⟨ia, _⟩
      cases b with
      | inl ib => simp [Fin.rev_inj]
      | inr _ => simp

/-- Alternating-end spine permutation placing sorted degrees from both ends inward. -/
def greedyCaterpillarPerm (r : ℕ) : Equiv.Perm (Fin r) where
  toFun i :=
    if h : i.val < (r + 1) / 2 then ⟨2 * i.val, by omega⟩
    else ⟨2 * (r - 1 - i.val) + 1, by have := i.isLt; omega⟩
  invFun j :=
    if j.val % 2 = 0 then ⟨j.val / 2, by have := j.isLt; omega⟩
    else ⟨r - 1 - j.val / 2, by have := j.isLt; omega⟩
  left_inv i := by
    have := i.isLt
    by_cases h : i.val < (r + 1) / 2
    · simp only [h, ↓reduceDIte]
      have hev : (2 * i.val) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
    · simp only [h, ↓reduceDIte]
      have hod : (2 * (r - 1 - i.val) + 1) % 2 ≠ 0 := by omega
      simp only [hod, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
  right_inv j := by
    have := j.isLt
    by_cases hev : j.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hlt : j.val / 2 < (r + 1) / 2 := by omega
      simp only [hlt, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    · simp only [hev, ↓reduceIte]
      have hge : ¬(r - 1 - j.val / 2 < (r + 1) / 2) := by omega
      simp only [hge, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)

/-- Wang's greedy caterpillar spine degree sequence `d ∘ greedyCaterpillarPerm r`. -/
def greedyCaterpillarSpineDegs {r : ℕ} (d : Fin r → ℕ) : Fin r → ℕ :=
  d ∘ greedyCaterpillarPerm r

private lemma tail_const_prefix_product_eq {r : ℕ} (hr2 : 2 ≤ r) {d : Fin r → ℕ}
    (hd2 : ∀ i : Fin r, 2 ≤ d i)
    (htail : ∀ k : Fin r, 2 ≤ k.val → d k = d ⟨r - 1, by omega⟩) :
    let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, hr2⟩
    let iL : Fin r := ⟨r - 1, by omega⟩
    let c := d iL
    let a : ℤ := (d i0 : ℤ) - c
    let b : ℤ := (d i1 : ℤ) - c
    let bonus : Fin r → ℤ := fun k ↦ if k.val = 0 then a else if k.val = 1 then b else 0
    let X : Fin (r - 1) → ℤ := fun j ↦ 1 + (j.val + 1 : ℤ) * ((c - 1 : ℕ) : ℤ)
    let Y : Fin (r - 1) → ℤ := fun j ↦ 1 + (r - 1 - j.val : ℤ) * ((c - 1 : ℕ) : ℤ)
    let U : Equiv.Perm (Fin r) → Fin (r - 1) → ℤ := fun π j ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val), bonus (π i)
    let n := r + ∑ i : Fin r, spineDegPendants (greedyCaterpillarSpineDegs d) i
    (∀ (π : Equiv.Perm (Fin r)) (j : Fin (r - 1)),
      ((caterpillarPrefixSize (spineDegPendants (d ∘ π)) j *
        (n - caterpillarPrefixSize (spineDegPendants (d ∘ π)) j) : ℕ) : ℤ) =
        (X j + U π j) * (Y j + (a + b - U π j))) ∧
    (∀ j : Fin (r - 1), U (greedyCaterpillarPerm r) j = a) := by
  classical
  intro i0 i1 iL c a b bonus X Y U n
  have hc2 : 2 ≤ c := hd2 iL
  have hd_g : ∀ i : Fin r, 2 ≤ greedyCaterpillarSpineDegs d i :=
    fun i ↦ hd2 (greedyCaterpillarPerm r i)
  have hd_decomp : ∀ k : Fin r, ((d k - 1 : ℕ) : ℤ) = ((c - 1 : ℕ) : ℤ) + bonus k := fun k ↦ by
    have hdk2 := hd2 k
    by_cases hk0 : k.val = 0
    · have hkeq : k = i0 := Fin.ext hk0
      have hd0 : 2 ≤ d i0 := hd2 i0
      simp only [bonus, a, hk0, ↓reduceIte]
      rw [hkeq]
      dsimp only [c] at hc2 ⊢
      omega
    · by_cases hk1 : k.val = 1
      · have hkeq : k = i1 := Fin.ext hk1
        have hd1 : 2 ≤ d i1 := hd2 i1
        simp only [bonus, b, hk1, one_ne_zero, ↓reduceIte]
        rw [hkeq]
        dsimp only [c] at hc2 ⊢
        omega
      · have hkeq := htail k (by omega)
        simp only [bonus, c, iL, hk0, hk1, ↓reduceIte, add_zero]
        rw [hkeq]
  have hn_eq : (n : ℤ) = 2 + r * ((c - 1 : ℕ) : ℤ) + a + b := by
    have hnc := card_caterpillarOfSpineDegs hr2 hd_g
    have hsum_g : ∑ i : Fin r, (greedyCaterpillarSpineDegs d i - 1) = ∑ i : Fin r, (d i - 1) :=
      Equiv.sum_comp (greedyCaterpillarPerm r) (fun i ↦ d i - 1)
    have hsum_d1 : ∑ i : Fin r, ((d i - 1 : ℕ) : ℤ) =
        r * ((c - 1 : ℕ) : ℤ) + ∑ i : Fin r, bonus i := by
      rw [Finset.sum_congr rfl fun i _ ↦ hd_decomp i, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum_bon : ∑ i : Fin r, bonus i = a + b := by
      have hi01_ne : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; simp [i0, i1] at hv
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01_ne.symm, Finset.mem_univ i1⟩)]
      have hz : ∑ x ∈ (Finset.univ.erase i0).erase i1, bonus x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          obtain ⟨hx1, hx0_m⟩ := Finset.mem_erase.mp hx
          have hx0 : x ≠ i0 := (Finset.mem_erase.mp hx0_m).1
          have hv0 : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
          have hv1 : x.val ≠ 1 := fun h ↦ hx1 (Fin.ext h)
          simp [bonus, hv0, hv1]
      rw [hz, add_zero]; simp [bonus, i0, i1]
    have hnc_z : (n : ℤ) = 2 + ∑ i : Fin r, ((d i - 1 : ℕ) : ℤ) := by
      dsimp only [n]; rw [hnc, hsum_g]; push_cast; rfl
    linarith
  have hS_form : ∀ (π : Equiv.Perm (Fin r)) (j : Fin (r - 1)),
      ((caterpillarPrefixSize (spineDegPendants (d ∘ π)) j : ℕ) : ℤ) = X j + U π j := by
    intro π j
    have hd_π : ∀ i : Fin r, 2 ≤ (d ∘ π) i := fun i ↦ hd2 (π i)
    rw [caterpillarPrefixSize_spineDegPendants hr2 hd_π j]
    push_cast
    have hcard_j : (Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val)).card = j.val + 1 := by
      refine Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun t ht ↦ ⟨⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) (by have := j.isLt; omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp ht)⟩,
          rfl⟩) |>.trans (Finset.card_range (j.val + 1))
    have hsum_j : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val),
        (((d (π i) - 1 : ℕ) : ℤ)) =
        (j.val + 1 : ℤ) * ((c - 1 : ℕ) : ℤ) + U π j := by
      rw [Finset.sum_congr rfl fun i _ ↦ hd_decomp (π i), Finset.sum_add_distrib,
        Finset.sum_const, hcard_j, nsmul_eq_mul]
      push_cast; rfl
    dsimp only [Function.comp_apply, X]; linarith
  refine ⟨fun π j ↦ ?_, fun j ↦ ?_⟩
  · have hle_n : caterpillarPrefixSize (spineDegPendants (d ∘ π)) j ≤ n := by
      have hj_lt := j.isLt
      have hc_sp := card_edgeSide_caterpillarGraph_spine (spineDegPendants (d ∘ π)) j
      have hcard_le : ((caterpillarGraph (spineDegPendants (d ∘ π))).edgeSide
          (.inl ⟨j.val, by omega⟩) (.inl ⟨j.val + 1, by omega⟩)).card ≤
          Fintype.card _ := Finset.card_le_univ _
      rw [card_caterpillarGraph_vertex] at hcard_le
      have hd_π : ∀ i : Fin r, 2 ≤ (d ∘ π) i := fun i ↦ hd2 (π i)
      have h1 := card_caterpillarOfSpineDegs hr2 hd_π
      have h2 := card_caterpillarOfSpineDegs hr2 hd_g
      have h3 : ∑ i : Fin r, ((d ∘ π) i - 1) = ∑ i : Fin r, (d i - 1) :=
        Equiv.sum_comp π (fun i ↦ d i - 1)
      have h4 : ∑ i : Fin r, (greedyCaterpillarSpineDegs d i - 1) = ∑ i : Fin r, (d i - 1) :=
        Equiv.sum_comp (greedyCaterpillarPerm r) (fun i ↦ d i - 1)
      dsimp only [n]; omega
    rw [Nat.cast_mul, Nat.cast_sub hle_n, hS_form π j]
    congr 1
    have hj_lt := j.isLt
    dsimp only [X, Y]
    rw [hn_eq]
    linarith
  · dsimp only [U]
    have hi0_in : i0 ∈ Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
    rw [← Finset.add_sum_erase _ _ hi0_in]
    have hgp0 : (greedyCaterpillarPerm r i0).val = 0 := by
      simp only [greedyCaterpillarPerm, i0, Equiv.coe_fn_mk]
      have hpos : 0 < (r + 1) / 2 := by omega
      simp [hpos]
    have hb0 : bonus (greedyCaterpillarPerm r i0) = a := by simp [bonus, hgp0]
    have hrest0 : ∑ x ∈ (Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val)).erase i0,
        bonus (greedyCaterpillarPerm r x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        obtain ⟨hx_ne0, hx_le⟩ := Finset.mem_erase.mp hx
        have hle_j : x.val ≤ j.val := (Finset.mem_filter.mp hx_le).2
        have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun hz ↦ hx_ne0 (Fin.ext hz)
        have hx_lt_r1 : x.val < r - 1 := lt_of_le_of_lt hle_j j.isLt
        have hval_ge2 : 2 ≤ (greedyCaterpillarPerm r x).val := by
          simp only [greedyCaterpillarPerm, Equiv.coe_fn_mk]
          split_ifs <;> dsimp <;> omega
        have hv0 : (greedyCaterpillarPerm r x).val ≠ 0 := by omega
        have hv1 : (greedyCaterpillarPerm r x).val ≠ 1 := by omega
        simp [bonus, hv0, hv1]
    rw [hb0, hrest0, add_zero]

/-- **Exact Optimality of Wang's Greedy Caterpillar Under Uniform Tail Degrees**:
for any antitone spine degree tuple `d : Fin r → ℕ` (`∀ i, 2 ≤ d i`) whose entries at indices
`k ≥ 2` are constant (`∀ k, 2 ≤ k.val → d k = d ⟨r - 1, _⟩`),
`caterpillarOfSpineDegs (greedyCaterpillarSpineDegs d)` maximizes `wienerIndex` across all spine
permutations `d ∘ σ`. -/
theorem wienerIndex_caterpillarOfSpineDegs_le_greedy_of_tail_const {r : ℕ}
    {d : Fin r → ℕ} (hd_anti : Antitone d) (hd2 : ∀ i : Fin r, 2 ≤ d i)
    (htail : ∀ (hr : 1 ≤ r) (k : Fin r), 2 ≤ k.val → d k = d ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)
    (σ : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDegs (d ∘ σ)).wienerIndex ≤
      (caterpillarOfSpineDegs (greedyCaterpillarSpineDegs d)).wienerIndex := by
  classical
  by_cases hr0 : r = 0
  · subst hr0
    rw [show d ∘ σ = greedyCaterpillarSpineDegs d from funext fun i ↦ Fin.elim0 i]
  · have hr1_le : 1 ≤ r := Nat.pos_of_ne_zero hr0
    by_cases hr1 : r = 1
    · subst hr1
      rw [show d ∘ σ = greedyCaterpillarSpineDegs d from
        funext fun _ ↦ congrArg d (Subsingleton.elim _ _)]
    · have hr2 : 2 ≤ r := by omega
      let i0 : Fin r := ⟨0, hr1_le⟩
      let i1 : Fin r := ⟨1, hr2⟩
      let iL : Fin r := ⟨r - 1, Nat.sub_lt hr1_le zero_lt_one⟩
      let g := greedyCaterpillarSpineDegs d
      have hd_σ : ∀ i : Fin r, 2 ≤ (d ∘ σ) i := fun i ↦ hd2 (σ i)
      have hd_g : ∀ i : Fin r, 2 ≤ g i := fun i ↦ hd2 (greedyCaterpillarPerm r i)
      have hp_eq : ∑ i : Fin r, spineDegPendants (d ∘ σ) i =
          ∑ i : Fin r, spineDegPendants g i := by
        have h1 := card_caterpillarOfSpineDegs hr2 hd_σ
        have h2 := card_caterpillarOfSpineDegs hr2 hd_g
        have h3 : ∑ i : Fin r, ((d ∘ σ) i - 1) = ∑ i : Fin r, (d i - 1) :=
          Equiv.sum_comp σ (fun i ↦ d i - 1)
        have h4 : ∑ i : Fin r, (g i - 1) = ∑ i : Fin r, (d i - 1) :=
          Equiv.sum_comp (greedyCaterpillarPerm r) (fun i ↦ d i - 1)
        omega
      let n := r + ∑ i : Fin r, spineDegPendants g i
      let c := d iL
      have hc2 : 2 ≤ c := hd2 iL
      have hc_le : ∀ k : Fin r, c ≤ d k := fun k ↦
        hd_anti (Fin.le_def.mpr (by have := k.isLt; dsimp [iL]; omega))
      let a : ℤ := (d i0 : ℤ) - c
      let b : ℤ := (d i1 : ℤ) - c
      have ha_nonneg : 0 ≤ a := by have := hc_le i0; dsimp [a]; omega
      have hb_nonneg : 0 ≤ b := by have := hc_le i1; dsimp [b]; omega
      let bonus : Fin r → ℤ := fun k ↦ if k.val = 0 then a else if k.val = 1 then b else 0
      let X : Fin (r - 1) → ℤ := fun j ↦ 1 + (j.val + 1 : ℤ) * ((c - 1 : ℕ) : ℤ)
      let Y : Fin (r - 1) → ℤ := fun j ↦ 1 + (r - 1 - j.val : ℤ) * ((c - 1 : ℕ) : ℤ)
      let U : Equiv.Perm (Fin r) → Fin (r - 1) → ℤ := fun π j ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val), bonus (π i)
      obtain ⟨hterm_eq, hU_greedy⟩ := tail_const_prefix_product_eq hr2 hd2 (htail hr1_le)
      have hU_quad_nonneg : ∀ j : Fin (r - 1), 0 ≤ (U σ j - a) * (U σ j - b) := fun j ↦ by
        have hcases : U σ j = 0 ∨ U σ j = a ∨ U σ j = b ∨ U σ j = a + b := by
          dsimp only [U]
          let p0 := σ.symm i0
          let p1 := σ.symm i1
          have hp01_ne : p0 ≠ p1 := σ.symm.injective.ne fun h ↦ by
            have hv := congrArg Fin.val h; simp [i0, i1] at hv
          have hbon_σ : ∀ x : Fin r, bonus (σ x) =
              (if x = p0 then a else 0) + (if x = p1 then b else 0) := fun x ↦ by
            by_cases hx0 : x = p0
            · subst hx0; simp [p0, hp01_ne, bonus, i0]
            · by_cases hx1 : x = p1
              · subst hx1; simp [p1, hp01_ne.symm, bonus, i1]
              · have hs0 : (σ x).val ≠ 0 :=
                  fun h ↦ hx0 (σ.injective (by simpa [p0] using Fin.ext h))
                have hs1 : (σ x).val ≠ 1 :=
                  fun h ↦ hx1 (σ.injective (by simpa [p1] using Fin.ext h))
                simp [hx0, hx1, bonus, hs0, hs1]
          rw [Finset.sum_congr rfl fun x _ ↦ hbon_σ x, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h0_le : p0.val ≤ j.val <;> by_cases h1_le : p1.val ≤ j.val <;>
            simp [h0_le, h1_le]
        rcases hcases with h | h | h | h
        · rw [h]; nlinarith
        · rw [h]; ring_nf; exact le_rfl
        · rw [h]; ring_nf; exact le_rfl
        · rw [h]; have hab_prod : (a + b - a) * (a + b - b) = a * b := by ring
          rw [hab_prod]; nlinarith
      have hU_mono : Monotone (U σ) := fun j₁ j₂ hle ↦
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hi).2.trans (Fin.le_def.mp hle)⟩)
          fun _ _ _ ↦ by dsimp only [bonus]; split_ifs <;> linarith
      rw [wienerIndex_caterpillarGraph hr1_le (spineDegPendants (d ∘ σ)),
        wienerIndex_caterpillarGraph hr1_le (spineDegPendants g), hp_eq]
      refine Nat.add_le_add_left ?_ _
      suffices h2z : 2 * (∑ j : Fin (r - 1),
          ((caterpillarPrefixSize (spineDegPendants (d ∘ σ)) j *
            (n - caterpillarPrefixSize (spineDegPendants (d ∘ σ)) j) : ℕ) : ℤ)) ≤
          2 * (∑ j : Fin (r - 1),
            ((caterpillarPrefixSize (spineDegPendants g) j *
              (n - caterpillarPrefixSize (spineDegPendants g) j) : ℕ) : ℤ)) by
        have h1 : ∑ j : Fin (r - 1),
            ((caterpillarPrefixSize (spineDegPendants (d ∘ σ)) j *
              (n - caterpillarPrefixSize (spineDegPendants (d ∘ σ)) j) : ℕ) : ℤ) ≤
          ∑ j : Fin (r - 1),
            ((caterpillarPrefixSize (spineDegPendants g) j *
              (n - caterpillarPrefixSize (spineDegPendants g) j) : ℕ) : ℤ) := by linarith
        rw [← Nat.cast_sum, ← Nat.cast_sum] at h1
        exact Nat.cast_le.mp h1
      have hsum_double : ∀ f : Fin (r - 1) → ℤ,
          2 * ∑ j : Fin (r - 1), f j = ∑ j : Fin (r - 1), (f j + f j.rev) := fun f ↦ by
        rw [Finset.sum_add_distrib, two_mul]
        congr 1
        exact (Equiv.sum_comp Fin.revPerm f).symm
      rw [hsum_double, hsum_double]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hg_def : g = d ∘ greedyCaterpillarPerm r := rfl
      rw [hg_def, hterm_eq σ j, hterm_eq σ j.rev,
        hterm_eq (greedyCaterpillarPerm r) j, hterm_eq (greedyCaterpillarPerm r) j.rev]
      change (X j + U σ j) * (Y j + (a + b - U σ j)) +
          (X j.rev + U σ j.rev) * (Y j.rev + (a + b - U σ j.rev)) ≤
        (X j + U (greedyCaterpillarPerm r) j) * (Y j + (a + b - U (greedyCaterpillarPerm r) j)) +
          (X j.rev + U (greedyCaterpillarPerm r) j.rev) *
            (Y j.rev + (a + b - U (greedyCaterpillarPerm r) j.rev))
      have hUg1 : U (greedyCaterpillarPerm r) j = a := hU_greedy j
      have hUg2 : U (greedyCaterpillarPerm r) j.rev = a := hU_greedy j.rev
      rw [hUg1, hUg2]
      have hj_lt := j.isLt
      have hX_rev : X j.rev = Y j := by
        dsimp only [X, Y]; rw [Fin.val_rev]
        have h1 : ((r - 1 - (j.val + 1) : ℕ) : ℤ) + 1 = (r : ℤ) - 1 - j.val := by omega
        rw [h1]
      have hY_rev : Y j.rev = X j := by
        dsimp only [X, Y]; rw [Fin.val_rev]
        have h1 : (r : ℤ) - 1 - ((r - 1 - (j.val + 1) : ℕ) : ℤ) = (j.val : ℤ) + 1 := by omega
        rw [h1]
      rw [hX_rev, hY_rev]
      let u := U σ j
      let u' := U σ j.rev
      have hid : ((X j + a) * (Y j + (a + b - a)) + (Y j + a) * (X j + (a + b - a))) -
          ((X j + u) * (Y j + (a + b - u)) + (Y j + u') * (X j + (a + b - u'))) =
          (Y j - X j) * (u' - u) + (u - a) * (u - b) + (u' - a) * (u' - b) := by ring
      have hq1 : 0 ≤ (u - a) * (u - b) := hU_quad_nonneg j
      have hq2 : 0 ≤ (u' - a) * (u' - b) := hU_quad_nonneg j.rev
      have hYX_prod : 0 ≤ (Y j - X j) * (u' - u) := by
        have hc1_pos : (1 : ℤ) ≤ ((c - 1 : ℕ) : ℤ) := by omega
        rcases le_total j j.rev with hle | hge
        · have hu_le : u ≤ u' := hU_mono hle
          have hj_le : j.val ≤ j.rev.val := Fin.le_def.mp hle
          rw [Fin.val_rev] at hj_le
          have hYX_ge : 0 ≤ Y j - X j := by
            dsimp only [X, Y]
            have hdiff_z : (j.val + 1 : ℤ) ≤ (r : ℤ) - 1 - j.val := by omega
            nlinarith
          nlinarith
        · have hu'_le : u' ≤ u := hU_mono hge
          have hj_ge : j.rev.val ≤ j.val := Fin.le_def.mp hge
          rw [Fin.val_rev] at hj_ge
          have hYX_le : Y j - X j ≤ 0 := by
            dsimp only [X, Y]
            have hdiff_z : (r : ℤ) - 1 - j.val ≤ (j.val + 1 : ℤ) := by omega
            nlinarith
          nlinarith
      linarith

/-- **Unconditional Optimality of Wang's Greedy Caterpillar for `r ≤ 3` Non-Leaf Vertices**:
for any antitone spine degree tuple `d : Fin r → ℕ` (`∀ i, 2 ≤ d i`) with `r ≤ 3`,
`caterpillarOfSpineDegs (greedyCaterpillarSpineDegs d)` maximizes `wienerIndex` across all spine
permutations `d ∘ σ`. -/
theorem wienerIndex_caterpillarOfSpineDegs_le_greedy_of_le_three {r : ℕ} (hr3 : r ≤ 3)
    {d : Fin r → ℕ} (hd_anti : Antitone d) (hd2 : ∀ i : Fin r, 2 ≤ d i)
    (σ : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDegs (d ∘ σ)).wienerIndex ≤
      (caterpillarOfSpineDegs (greedyCaterpillarSpineDegs d)).wienerIndex :=
  wienerIndex_caterpillarOfSpineDegs_le_greedy_of_tail_const hd_anti hd2
    (fun hr k hk2 ↦ congrArg d (Fin.ext (by have := k.isLt; dsimp; omega))) σ

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 4`: `![3, 3, 2, 4]` satisfies
`IsValleyOrdered` and strictly exceeds `greedyCaterpillarSpineDegs ![4, 3, 3, 2]`
(`123 < 124`). -/
theorem isValleyOrdered_counterexample_fin4 :
    IsValleyOrdered (![3, 3, 2, 4] : Fin 4 → ℕ) ∧
      (caterpillarOfSpineDegs
        (greedyCaterpillarSpineDegs (![4, 3, 3, 2] : Fin 4 → ℕ))).wienerIndex <
        (caterpillarOfSpineDegs (![3, 3, 2, 4] : Fin 4 → ℕ)).wienerIndex := by
  refine ⟨fun _ ↦ ⟨2, fun i j hij hjm ↦ ?_, fun i j him hij ↦ ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij hjm ⊢
  · fin_cases i <;> fin_cases j <;> simp at him hij ⊢
  · have hp1 : spineDegPendants (greedyCaterpillarSpineDegs (![4, 3, 3, 2] : Fin 4 → ℕ)) =
        (![3, 1, 0, 2] : Fin 4 → ℕ) := by
      ext i; fin_cases i <;> rfl
    have hp2 : spineDegPendants (![3, 3, 2, 4] : Fin 4 → ℕ) = (![2, 1, 0, 3] : Fin 4 → ℕ) := by
      ext i; fin_cases i <;> rfl
    obtain ⟨hw1, hw2, _⟩ := wienerIndex_caterpillar_counterexample_fin10
    change (caterpillarGraph (spineDegPendants _)).wienerIndex <
      (caterpillarGraph (spineDegPendants _)).wienerIndex
    rw [hp1, hp2, hw1, hw2]
    decide

/-- Concrete `[Nontrivial]` non-vacuity witness for `caterpillarGraphRevIso` on `Fin 4`. -/
theorem caterpillarGraphRevIso_fin4_witness :
    (caterpillarGraph ((![2, 1, 0, 3] : Fin 4 → ℕ) ∘ Fin.rev)).wienerIndex =
      (caterpillarGraph (![2, 1, 0, 3] : Fin 4 → ℕ)).wienerIndex :=
  (caterpillarGraphRevIso (![2, 1, 0, 3] : Fin 4 → ℕ)).wienerIndex_eq

end GreedyCaterpillarRegimes

end SimpleGraph
