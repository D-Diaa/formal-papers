/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Unconditionally Summable Sequences in Topological Additive Groups

Equivalences for unconditional summability in Hausdorff commutative topological groups (and in
particular Hausdorff locally convex spaces): convergence of all permutations (`Equiv.Perm ℕ`) of
partial sums without completeness, the disjoint finite block partition criterion characterizing
unconditional Cauchy nets, the full five-way equivalence in sequentially complete and complete
spaces, and a sharpness witness on `TauCeti.finiteSupportL2 ℂ` showing sequential completeness is
essential for the block-partition converse.

## Main declarations

- `hasSum_of_tendsto_range_of_forall_equiv_tendsto_sum`,
  `summable_iff_forall_equiv_tendsto_sum`, `hasSum_iff_forall_equiv_tendsto_sum`:
  unconditional summability is equivalent to convergence of all `Equiv.Perm ℕ` rearrangements in
  any commutative topological additive group (with no completeness assumption).
- `HasSum.hasSum_finsetSum_of_pairwise_disjoint`,
  `Summable.tendsto_finsetSum_zero_of_pairwise_disjoint`:
  summable series remain summable (and have block sums tending to zero) over every pairwise
  disjoint partition into finite sets.
- `cauchySeq_finsetSum_iff_forall_disjoint_tendsto_zero`,
  `cauchySeq_finsetSum_iff_forall_disjoint_tendsto`:
  in any Hausdorff commutative uniform additive group, the net of finite partial sums is Cauchy
  iff every countable pairwise disjoint cover of `ℕ` by finite sets has block sums converging (to
  `0`).
- `summable_tfae_of_seqComplete`, `summable_tfae`,
  `summable_tfae_of_topological_seqComplete`:
  five-way equivalences combining `Summable`, disjoint finite covers (general and nonempty
  converging to `0`), all permutation rearrangements, and Cauchyness of finite partial sums.
- `exists_cauchySeq_not_summable_finiteSupportL2`:
  completeness-sharpness counterexample on `TauCeti.finiteSupportL2 ℂ`.

## Source correspondence

- Manuscript Section `4.1.2` (`On Absolute Schauder Bases and duality`), citing
  Jarchow, *Locally Convex Spaces*, Part II, Ch. 14, §14.6, p. 305.
-/

@[expose] public section

open Filter Finset Function Set Topology

/-! ### Block-interleaving permutation helpers -/

section PermHelpers

private noncomputable def intervalBlockPerm (a b : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ico a b) :
    Equiv.Perm ℕ := by
  classical
  let B : Finset ℕ := Finset.Ico a b \ A
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hunion : A ∪ B = Finset.Ico a b := Finset.union_sdiff_of_subset hA
  have hcard : #A + #B = b - a := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Ico]
  have hcard_le : #A ≤ b - a := by omega
  let iA : Fin #A ≃o A := A.orderIsoOfFin rfl
  let iB : Fin #B ≃o B := B.orderIsoOfFin rfl
  let f : ℕ → ℕ := fun n ↦
    if h1 : a ≤ n ∧ n < a + #A then (iA ⟨n - a, by omega⟩ : ℕ)
    else if h2 : a + #A ≤ n ∧ n < b then (iB ⟨n - (a + #A), by omega⟩ : ℕ)
    else n
  let g : ℕ → ℕ := fun m ↦
    if hmA : m ∈ A then a + (iA.symm ⟨m, hmA⟩).1
    else if hmB : m ∈ B then a + #A + (iB.symm ⟨m, hmB⟩).1
    else m
  have hf_mem_A : ∀ {n}, a ≤ n → n < a + #A → f n ∈ A := fun {n} hn1 hn2 ↦ by
    simp only [f, hn1, hn2, and_self, ↓reduceDIte]
    exact (iA _).2
  have hf_mem_B : ∀ {n}, a + #A ≤ n → n < b → f n ∈ B := fun {n} hn1 hn2 ↦ by
    have hnot : ¬(a ≤ n ∧ n < a + #A) := fun h ↦ by omega
    simp only [f, hnot, ↓reduceDIte, hn1, hn2, and_self]
    exact (iB _).2
  refine ⟨f, g, ?_, ?_⟩
  · intro n
    by_cases h1 : a ≤ n ∧ n < a + #A
    · have hmA : f n ∈ A := hf_mem_A h1.1 h1.2
      simp only [g, hmA, ↓reduceDIte]
      have hfn : f n = (iA ⟨n - a, by omega⟩ : ℕ) := by simp [f, h1]
      have hEq : (⟨f n, hmA⟩ : A) = iA ⟨n - a, by omega⟩ := Subtype.ext hfn
      have hsymm : (iA.symm ⟨f n, hmA⟩).1 = n - a := by
        rw [hEq, OrderIso.symm_apply_apply]
      rw [hsymm]
      omega
    · by_cases h2 : a + #A ≤ n ∧ n < b
      · have hmB : f n ∈ B := hf_mem_B h2.1 h2.2
        have hmA : f n ∉ A := Finset.disjoint_right.mp hdisj hmB
        simp only [g, hmA, hmB, ↓reduceDIte]
        have hfn : f n = (iB ⟨n - (a + #A), by omega⟩ : ℕ) := by simp [f, h1, h2]
        have hEq : (⟨f n, hmB⟩ : B) = iB ⟨n - (a + #A), by omega⟩ := Subtype.ext hfn
        have hsymm : (iB.symm ⟨f n, hmB⟩).1 = n - (a + #A) := by
          rw [hEq, OrderIso.symm_apply_apply]
        rw [hsymm]
        omega
      · have hfn : f n = n := by simp [f, h1, h2]
        have hnot_ico : n ∉ Finset.Ico a b := by rw [Finset.mem_Ico]; omega
        rw [← hunion, Finset.mem_union] at hnot_ico
        simp only [g, hfn, (not_or.mp hnot_ico).1, (not_or.mp hnot_ico).2, ↓reduceDIte]
  · intro m
    by_cases hmA : m ∈ A
    · let idx := iA.symm ⟨m, hmA⟩
      have hgm : g m = a + idx.1 := by simp [g, hmA, idx]
      have h1 : a ≤ g m ∧ g m < a + #A := ⟨by omega, by rw [hgm]; exact Nat.add_lt_add_left idx.2 a⟩
      simp only [f, h1.1, h1.2, and_self, ↓reduceDIte]
      have hsub : g m - a = idx.1 := by omega
      have harg : (⟨g m - a, by omega⟩ : Fin #A) = idx := Fin.ext hsub
      rw [harg]
      exact congr_arg Subtype.val (iA.apply_symm_apply ⟨m, hmA⟩)
    · by_cases hmB : m ∈ B
      · let idx := iB.symm ⟨m, hmB⟩
        have hgm : g m = a + #A + idx.1 := by simp [g, hmA, hmB, idx]
        have h1 : ¬(a ≤ g m ∧ g m < a + #A) := fun h ↦ by omega
        have h2 : a + #A ≤ g m ∧ g m < b := ⟨by omega, by omega⟩
        simp only [f, h1, ↓reduceDIte, h2.1, h2.2, and_self]
        have hsub : g m - (a + #A) = idx.1 := by omega
        have harg : (⟨g m - (a + #A), by omega⟩ : Fin #B) = idx := Fin.ext hsub
        rw [harg]
        exact congr_arg Subtype.val (iB.apply_symm_apply ⟨m, hmB⟩)
      · have hgm : g m = m := by simp [g, hmA, hmB]
        have hm_not : m ∉ Finset.Ico a b := by
          rw [← hunion, Finset.mem_union]; exact not_or.mpr ⟨hmA, hmB⟩
        have h1 : ¬(a ≤ m ∧ m < a + #A) := fun h ↦
          hm_not (Finset.mem_Ico.mpr ⟨h.1, by omega⟩)
        have h2 : ¬(a + #A ≤ m ∧ m < b) := fun h ↦
          hm_not (Finset.mem_Ico.mpr ⟨by omega, h.2⟩)
        simp only [f, hgm, h1, ↓reduceDIte, h2]

private lemma intervalBlockPerm_apply_of_not_mem {a b : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Ico a b) {n : ℕ} (hn : n ∉ Finset.Ico a b) :
    intervalBlockPerm a b A hA n = n := by
  classical
  rw [Finset.mem_Ico] at hn
  have hcard : #A ≤ b - a := by simpa [Nat.card_Ico] using Finset.card_le_card hA
  change (if h1 : a ≤ n ∧ n < a + #A then _
    else if h2 : a + #A ≤ n ∧ n < b then _ else n) = n
  have h1 : ¬(a ≤ n ∧ n < a + #A) := fun h ↦ hn ⟨h.1, by omega⟩
  have h2 : ¬(a + #A ≤ n ∧ n < b) := fun h ↦ hn ⟨by omega, h.2⟩
  simp [h1, h2]

private lemma intervalBlockPerm_mem_iff {a b : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Ico a b)
    {n : ℕ} : intervalBlockPerm a b A hA n ∈ Finset.Ico a b ↔ n ∈ Finset.Ico a b := by
  constructor
  · intro hn
    by_contra hnot
    rw [intervalBlockPerm_apply_of_not_mem hA hnot] at hn
    exact hnot hn
  · intro hn
    by_contra hnot
    have hfix := intervalBlockPerm_apply_of_not_mem hA hnot
    have hinj := (intervalBlockPerm a b A hA).injective
    exact hnot ((hinj hfix.symm) ▸ hn)

private lemma intervalBlockPerm_image_Ico {a b : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Ico a b) :
    (Finset.Ico a (a + #A)).image (intervalBlockPerm a b A hA) = A := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
    rw [Finset.mem_Ico] at hn
    change (if h1 : a ≤ n ∧ n < a + #A then (A.orderIsoOfFin rfl ⟨n - a, _⟩ : ℕ) else _) ∈ A
    simp only [hn.1, hn.2, and_self, ↓reduceDIte]
    exact (A.orderIsoOfFin rfl _).2
  · rw [Finset.card_image_of_injective _ (intervalBlockPerm a b A hA).injective,
      Nat.card_Ico, Nat.add_sub_cancel_left]

private noncomputable def disjointIntervalPerm (S : ℕ → Finset ℕ)
    (hdisj : Pairwise (Disjoint on S)) (P : ℕ → Equiv.Perm ℕ)
    (hfix : ∀ k n, n ∉ S k → P k n = n) : Equiv.Perm ℕ := by
  classical
  have hmem_equiv : ∀ k n, P k n ∈ S k ↔ n ∈ S k := fun k n ↦ by
    constructor
    · intro hPn
      by_contra hn
      rw [hfix k n hn] at hPn
      exact hn hPn
    · intro hn
      by_contra hPn
      exact hPn (((P k).injective (hfix k (P k n) hPn).symm) ▸ hn)
  have hsymm_mem_equiv : ∀ k n, (P k).symm n ∈ S k ↔ n ∈ S k := fun k n ↦ by
    simpa using (hmem_equiv k ((P k).symm n)).symm
  let f : ℕ → ℕ := fun n ↦ if h : ∃ k, n ∈ S k then P h.choose n else n
  let g : ℕ → ℕ := fun m ↦ if h : ∃ k, m ∈ S k then (P h.choose).symm m else m
  have hf_unique : ∀ {k n}, n ∈ S k → f n = P k n := fun {k n} hn ↦ by
    have hex : ∃ j, n ∈ S j := ⟨k, hn⟩
    have hEq : hex.choose = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec hn
    simp [f, hex, hEq]
  have hg_unique : ∀ {k m}, m ∈ S k → g m = (P k).symm m := fun {k m} hm ↦ by
    have hex : ∃ j, m ∈ S j := ⟨k, hm⟩
    have hEq : hex.choose = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec hm
    simp [g, hex, hEq]
  refine ⟨f, g, ?_, ?_⟩
  · intro n
    by_cases hex : ∃ k, n ∈ S k
    · rcases hex with ⟨k, hk⟩
      have hfn : f n = P k n := hf_unique hk
      have hmem : P k n ∈ S k := (hmem_equiv k n).mpr hk
      rw [hfn, hg_unique hmem, Equiv.symm_apply_apply]
    · have hfn : f n = n := by simp [f, hex]
      simp [g, hfn, hex]
  · intro m
    by_cases hex : ∃ k, m ∈ S k
    · rcases hex with ⟨k, hk⟩
      have hgm : g m = (P k).symm m := hg_unique hk
      have hmem : (P k).symm m ∈ S k := (hsymm_mem_equiv k m).mpr hk
      rw [hgm, hf_unique hmem, Equiv.apply_symm_apply]
    · have hgm : g m = m := by simp [g, hex]
      simp [f, hgm, hex]

private lemma disjointIntervalPerm_apply_mem {S : ℕ → Finset ℕ}
    (hdisj : Pairwise (Disjoint on S)) {P : ℕ → Equiv.Perm ℕ}
    (hfix : ∀ k n, n ∉ S k → P k n = n) {k n : ℕ} (hn : n ∈ S k) :
    disjointIntervalPerm S hdisj P hfix n = P k n := by
  classical
  have hex : ∃ j, n ∈ S j := ⟨k, hn⟩
  have hEq : hex.choose = k := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec hn
  change (if h : ∃ j, n ∈ S j then P h.choose n else n) = P k n
  simp [hex, hEq]

private lemma disjointIntervalPerm_apply_not_mem {S : ℕ → Finset ℕ}
    (hdisj : Pairwise (Disjoint on S)) {P : ℕ → Equiv.Perm ℕ}
    (hfix : ∀ k n, n ∉ S k → P k n = n) {n : ℕ} (hn : ∀ k, n ∉ S k) :
    disjointIntervalPerm S hdisj P hfix n = n := by
  classical
  have hex : ¬∃ k, n ∈ S k := not_exists.mpr hn
  change (if h : ∃ j, n ∈ S j then P h.choose n else n) = n
  simp [hex]

end PermHelpers

/-! ### Permutations and unconditional summability -/

section Permutations

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- If the natural partial sums `∑ m ∈ range N, x m` tend to `a` and every `Equiv.Perm ℕ`
rearrangement of `x` has convergent partial sums in a commutative topological additive group `E`,
then `HasSum x a`. No completeness or `T2Space` assumption is required. -/
theorem hasSum_of_tendsto_range_of_forall_equiv_tendsto_sum {x : ℕ → E} {a : E}
    (hnat : Tendsto (fun N ↦ ∑ m ∈ range N, x m) atTop (𝓝 a))
    (hperm : ∀ σ : Equiv.Perm ℕ, ∃ y : E,
      Tendsto (fun N ↦ ∑ m ∈ range N, x (σ m)) atTop (𝓝 y)) : HasSum x a := by
  classical
  by_contra hnot
  rw [HasSum, SummationFilter.unconditional_filter, Filter.tendsto_atTop'] at hnot
  push Not at hnot
  rcases hnot with ⟨V, hVa, hV_not⟩
  have hV₀ : {z : E | z + a ∈ V} ∈ 𝓝 (0 : E) := by
    have hcont : Continuous (fun z : E ↦ z + a) := continuous_id.add continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hVa)
  obtain ⟨U, hU_nhds, hUU⟩ := exists_nhds_zero_half hV₀
  have hstep : ∀ n₀ : ℕ, ∃ (N M : ℕ) (A : Finset ℕ),
      n₀ ≤ N ∧ N < M ∧ A ⊆ Finset.Ico N M ∧ (∑ m ∈ A, x m) ∉ U := by
    intro n₀
    have hdiff : Tendsto (fun N ↦ (∑ m ∈ range N, x m) - a) atTop (𝓝 (0 : E)) := by
      simpa using hnat.sub (tendsto_const_nhds (x := a))
    obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop'.mp hdiff U hU_nhds
    let N : ℕ := max n₀ N₁
    have hN_ge : n₀ ≤ N := le_max_left _ _
    have hNU : (∑ m ∈ range N, x m) - a ∈ U := hN₁ N (le_max_right _ _)
    obtain ⟨s, hs_sub, hs_not⟩ := hV_not (range N)
    let M : ℕ := max (N + 1) (if hs : s.Nonempty then s.max' hs + 1 else N + 1)
    have hNM : N < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _)
    have hs_range : s ⊆ range M := by
      intro m hm
      rw [Finset.mem_range]
      have hsne : s.Nonempty := ⟨m, hm⟩
      have hm_le : m ≤ s.max' hsne := s.le_max' m hm
      have hmax_lt : s.max' hsne + 1 ≤ M := by
        simp only [M, hsne, ↓reduceDIte, le_max_right]
      omega
    let A : Finset ℕ := s \ range N
    have hA_sub : A ⊆ Finset.Ico N M := by
      intro m hm
      rw [Finset.mem_sdiff, Finset.mem_range] at hm
      rw [Finset.mem_Ico]
      exact ⟨le_of_not_gt hm.2, Finset.mem_range.mp (hs_range hm.1)⟩
    have hsum_eq : ∑ m ∈ s, x m = (∑ m ∈ range N, x m) + ∑ m ∈ A, x m := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs_sub]
    refine ⟨N, M, A, hN_ge, hNM, hA_sub, fun hAU ↦ hs_not ?_⟩
    have hsum_mem : ((∑ m ∈ range N, x m) - a) + ∑ m ∈ A, x m + a ∈ V := hUU _ hNU _ hAU
    simpa [hsum_eq, sub_add_add_cancel, add_assoc] using hsum_mem
  let stepFn : ℕ → Σ' N M : ℕ,
      {A : Finset ℕ // N < M ∧ A ⊆ Finset.Ico N M ∧ (∑ m ∈ A, x m) ∉ U} :=
    fun n₀ ↦
      let N := (hstep n₀).choose
      let M := (hstep n₀).choose_spec.choose
      let A := (hstep n₀).choose_spec.choose_spec.choose
      let hP := (hstep n₀).choose_spec.choose_spec.choose_spec
      ⟨N, M, ⟨A, hP.2.1, hP.2.2.1, hP.2.2.2⟩⟩
  let seq : ℕ → ℕ × ℕ × Finset ℕ := Nat.rec
    (let c := stepFn 0; (c.1, c.2.1, c.2.2.1))
    (fun _ prev ↦ let c := stepFn prev.2.1; (c.1, c.2.1, c.2.2.1))
  let Nseq : ℕ → ℕ := fun k ↦ (seq k).1
  let Mseq : ℕ → ℕ := fun k ↦ (seq k).2.1
  let Aseq : ℕ → Finset ℕ := fun k ↦ (seq k).2.2
  have hprop : ∀ k, Nseq k < Mseq k ∧ Aseq k ⊆ Finset.Ico (Nseq k) (Mseq k) ∧
      (∑ m ∈ Aseq k, x m) ∉ U := by
    intro k
    induction k with
    | zero =>
      exact (stepFn 0).2.2.2
    | succ k _ =>
      exact (stepFn (seq k).2.1).2.2.2
  have hmono_NM : ∀ k, Mseq k ≤ Nseq (k + 1) := fun k ↦ by
    exact (hstep (seq k).2.1).choose_spec.choose_spec.choose_spec.1
  have hN_strict : StrictMono Nseq :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (hprop k).1 (hmono_NM k)
  have hIco_disj : Pairwise (Disjoint on fun k ↦ Finset.Ico (Nseq k) (Mseq k)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j with H
    · exact (H (hij.symm) (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hle : Mseq i ≤ Nseq j := by
      refine le_trans (hmono_NM i) ?_
      exact hN_strict.monotone (Nat.succ_le_of_lt hlt)
    change Disjoint (Finset.Ico (Nseq i) (Mseq i)) (Finset.Ico (Nseq j) (Mseq j))
    rw [Finset.disjoint_left]
    intro n hni hnj
    rw [Finset.mem_Ico] at hni hnj
    omega
  let P : ℕ → Equiv.Perm ℕ :=
    fun k ↦ intervalBlockPerm (Nseq k) (Mseq k) (Aseq k) (hprop k).2.1
  have hfix : ∀ k n, n ∉ Finset.Ico (Nseq k) (Mseq k) → P k n = n :=
    fun k n hn ↦ intervalBlockPerm_apply_of_not_mem (hprop k).2.1 hn
  let σ : Equiv.Perm ℕ :=
    disjointIntervalPerm (fun k ↦ Finset.Ico (Nseq k) (Mseq k)) hIco_disj P hfix
  have hσ_mem_Ico : ∀ k n, n ∈ Finset.Ico (Nseq k) (Mseq k) →
      σ n ∈ Finset.Ico (Nseq k) (Mseq k) := by
    intro k n hn
    rw [disjointIntervalPerm_apply_mem hIco_disj hfix hn]
    exact (intervalBlockPerm_mem_iff (hprop k).2.1).mpr hn
  have hσ_image_range : ∀ k, (range (Nseq k)).image σ = range (Nseq k) := by
    intro k
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      rw [Finset.mem_range] at hn ⊢
      by_cases hex : ∃ j, n ∈ Finset.Ico (Nseq j) (Mseq j)
      · rcases hex with ⟨j, hj⟩
        have hjlt : j < k := by
          by_contra hle
          have hk_le : Nseq k ≤ Nseq j := hN_strict.monotone (not_lt.mp hle)
          rw [Finset.mem_Ico] at hj
          omega
        have hM_le : Mseq j ≤ Nseq k :=
          le_trans (hmono_NM j) (hN_strict.monotone (Nat.succ_le_of_lt hjlt))
        have hmem := hσ_mem_Ico j n hj
        rw [Finset.mem_Ico] at hmem
        omega
      · rw [disjointIntervalPerm_apply_not_mem hIco_disj hfix (not_exists.mp hex)]
        exact hn
    · rw [Finset.card_image_of_injective _ σ.injective]
  have hσ_image_A : ∀ k, (Finset.Ico (Nseq k) (Nseq k + #(Aseq k))).image σ = Aseq k := by
    intro k
    have hcard_le : #(Aseq k) ≤ Mseq k - Nseq k := by
      simpa [Nat.card_Ico] using Finset.card_le_card (hprop k).2.1
    nth_rw 2 [← intervalBlockPerm_image_Ico (hprop k).2.1]
    refine Finset.image_congr fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Ico] at hn
    exact disjointIntervalPerm_apply_mem hIco_disj hfix
      (Finset.mem_Ico.mpr ⟨hn.1, by omega⟩)
  have hdiff_eq : ∀ k,
      ∑ m ∈ range (Nseq k + #(Aseq k)), x (σ m) - ∑ m ∈ range (Nseq k), x (σ m) =
      ∑ m ∈ Aseq k, x m := by
    intro k
    have hdisj_k : Disjoint (range (Nseq k)) (Finset.Ico (Nseq k) (Nseq k + #(Aseq k))) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_range] at hm1
      rw [Finset.mem_Ico] at hm2
      omega
    have hunion_k : range (Nseq k) ∪ Finset.Ico (Nseq k) (Nseq k + #(Aseq k)) =
        range (Nseq k + #(Aseq k)) := by
      ext m
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← hunion_k, Finset.sum_union hdisj_k, add_sub_cancel_left]
    rw [← Finset.sum_image (f := x) (g := σ) (fun a _ b _ h ↦ σ.injective h), hσ_image_A k]
  obtain ⟨y, hy⟩ := hperm σ
  have hlim1 : Tendsto (fun k ↦ ∑ m ∈ range (Nseq k + #(Aseq k)), x (σ m)) atTop (𝓝 y) :=
    hy.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ _) hN_strict.tendsto_atTop)
  have hlim2 : Tendsto (fun k ↦ ∑ m ∈ range (Nseq k), x (σ m)) atTop (𝓝 y) :=
    hy.comp hN_strict.tendsto_atTop
  have hlim0 : Tendsto (fun k ↦ ∑ m ∈ Aseq k, x m) atTop (𝓝 (0 : E)) := by
    have hsub := hlim1.sub hlim2
    simpa [hdiff_eq] using hsub
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop'.mp hlim0 U hU_nhds
  exact (hprop K).2.2 (hK K le_rfl)

/-- A sequence `x : ℕ → E` in a commutative topological additive group is unconditionally summable
(`Summable x`) iff every `Equiv.Perm ℕ` rearrangement has convergent partial sums. -/
theorem summable_iff_forall_equiv_tendsto_sum {x : ℕ → E} :
    Summable x ↔ ∀ σ : Equiv.Perm ℕ, ∃ y : E,
      Tendsto (fun N ↦ ∑ m ∈ range N, x (σ m)) atTop (𝓝 y) := by
  refine ⟨fun hx σ ↦ ?_, fun hperm ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (Equiv.summable_iff σ).mpr hx
    exact ⟨y, hy.tendsto_sum_nat⟩
  · obtain ⟨a, ha⟩ := hperm (Equiv.refl ℕ)
    have ha' : Tendsto (fun N ↦ ∑ m ∈ range N, x m) atTop (𝓝 a) := by
      simpa using ha
    exact ⟨a, hasSum_of_tendsto_range_of_forall_equiv_tendsto_sum ha' hperm⟩

/-- In a commutative topological additive group, `HasSum x a` iff every permutation
rearrangement `∑ m ∈ range N, x (σ m)` converges to `a`. -/
theorem hasSum_iff_forall_equiv_tendsto_sum {x : ℕ → E} {a : E} :
    HasSum x a ↔ ∀ σ : Equiv.Perm ℕ,
      Tendsto (fun N ↦ ∑ m ∈ range N, x (σ m)) atTop (𝓝 a) := by
  refine ⟨fun hx σ ↦ ((Equiv.hasSum_iff σ).mpr hx).tendsto_sum_nat, fun hperm ↦ ?_⟩
  exact hasSum_of_tendsto_range_of_forall_equiv_tendsto_sum (by simpa using hperm (Equiv.refl ℕ))
    fun σ ↦ ⟨a, hperm σ⟩

end Permutations

/-! ### Disjoint finite block partitions -/

section DisjointBlocks

section Monoid

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E]

/-- Summable series retain their sum when grouped along any pairwise disjoint countable cover of
`ℕ` by finite sets. -/
theorem HasSum.hasSum_finsetSum_of_pairwise_disjoint {x : ℕ → E} {a : E} (hx : HasSum x a)
    {F : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on F))
    (hcov : (⋃ k, (F k : Set ℕ)) = Set.univ) :
    HasSum (fun k ↦ ∑ m ∈ F k, x m) a := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Filter.tendsto_atTop'] at hx ⊢
  intro U hU
  obtain ⟨s, hs⟩ := hx U hU
  have hcover : ∀ m ∈ s, ∃ k : ℕ, m ∈ F k := fun m _ ↦ by
    have : m ∈ ⋃ k, (F k : Set ℕ) := hcov ▸ Set.mem_univ m
    simpa [Set.mem_iUnion] using this
  let u₀ : Finset ℕ := s.biUnion fun m ↦ if h : ∃ k, m ∈ F k then {h.choose} else ∅
  refine ⟨u₀, fun u hu ↦ ?_⟩
  have hsub : s ⊆ u.biUnion F := fun m hm ↦ by
    obtain ⟨k, hk⟩ := hcover m hm
    have hex : ∃ j, m ∈ F j := ⟨k, hk⟩
    have hmem_u₀ : hex.choose ∈ u₀ := Finset.mem_biUnion.mpr ⟨m, hm, by simp [hex]⟩
    exact Finset.mem_biUnion.mpr ⟨hex.choose, hu hmem_u₀, hex.choose_spec⟩
  have hsum_eq : ∑ k ∈ u, ∑ m ∈ F k, x m = ∑ m ∈ u.biUnion F, x m :=
    (Finset.sum_biUnion fun i _ j _ hij ↦ hdisj hij).symm
  rw [hsum_eq]
  exact hs (u.biUnion F) hsub

end Monoid

section Group

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- If `x : ℕ → E` is summable in a commutative topological additive group, then the block sums
`k ↦ ∑ m ∈ F k, x m` of any pairwise disjoint sequence of finite sets converge to `0`. -/
theorem Summable.tendsto_finsetSum_zero_of_pairwise_disjoint {x : ℕ → E} (hx : Summable x)
    {F : ℕ → Finset ℕ} (hdisj : Pairwise (Disjoint on F)) :
    Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 (0 : E)) := by
  classical
  rw [Filter.tendsto_atTop']
  intro V hV
  obtain ⟨s, hs⟩ := hx.vanishing hV
  let hit : Finset ℕ := s.biUnion fun i ↦ if h : ∃ k, i ∈ F k then {h.choose} else ∅
  let K : ℕ := if h : hit.Nonempty then hit.max' h + 1 else 0
  refine ⟨K, fun k hk ↦ hs (F k) ?_⟩
  rw [Finset.disjoint_left]
  intro i hik his
  have hex : ∃ j, i ∈ F j := ⟨k, hik⟩
  have hchoose_eq : hex.choose = k := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec hik
  have hk_hit : k ∈ hit := Finset.mem_biUnion.mpr ⟨i, his, by simp [hex, hchoose_eq]⟩
  have hk_lt : k ≤ hit.max' ⟨k, hk_hit⟩ := hit.le_max' k hk_hit
  have hK_eq : K = hit.max' ⟨k, hk_hit⟩ + 1 := by
    dsimp only [K]
    split_ifs with hne
    · rfl
    · exact (hne ⟨k, hk_hit⟩).elim
  omega

end Group

section UniformGroup

variable {E : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]

private lemma cauchySeq_finsetSum_tendsto_finsetSum_zero {x : ℕ → E}
    (hc : CauchySeq fun s : Finset ℕ ↦ ∑ m ∈ s, x m) {F : ℕ → Finset ℕ}
    (hdisj : Pairwise (Disjoint on F)) :
    Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 (0 : E)) := by
  classical
  rw [Filter.tendsto_atTop']
  intro V hV
  obtain ⟨s, hs⟩ := cauchySeq_finset_iff_sum_vanishing.mp hc V hV
  let hit : Finset ℕ := s.biUnion fun i ↦ if h : ∃ k, i ∈ F k then {h.choose} else ∅
  let K : ℕ := if h : hit.Nonempty then hit.max' h + 1 else 0
  refine ⟨K, fun k hk ↦ hs (F k) ?_⟩
  rw [Finset.disjoint_left]
  intro i hik his
  have hex : ∃ j, i ∈ F j := ⟨k, hik⟩
  have hchoose_eq : hex.choose = k := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec hik
  have hk_hit : k ∈ hit := Finset.mem_biUnion.mpr ⟨i, his, by simp [hex, hchoose_eq]⟩
  have hk_lt : k ≤ hit.max' ⟨k, hk_hit⟩ := hit.le_max' k hk_hit
  have hK_eq : K = hit.max' ⟨k, hk_hit⟩ + 1 := by
    dsimp only [K]
    split_ifs with hne
    · rfl
    · exact (hne ⟨k, hk_hit⟩).elim
  omega

private lemma cauchySeq_finsetSum_of_forall_disjoint_tendsto_zero {x : ℕ → E}
    (h : ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) → (∀ k, (F k).Nonempty) →
      (⋃ k, (F k : Set ℕ)) = Set.univ →
      Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 (0 : E))) :
    CauchySeq fun s : Finset ℕ ↦ ∑ m ∈ s, x m := by
  classical
  rw [cauchySeq_finset_iff_sum_vanishing]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨V, hV, hV_not⟩
  have hstep : ∀ n : ℕ, ∃ (M : ℕ) (A : Finset ℕ),
      n < M ∧ A.Nonempty ∧ A ⊆ Finset.Ico n M ∧ (∑ m ∈ A, x m) ∉ V := by
    intro n
    obtain ⟨A, hdisj, hA_not⟩ := hV_not (range n)
    have hA_ne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hA_not (by simpa using mem_of_mem_nhds hV)
    let M : ℕ := max (n + 1) (A.max' hA_ne + 1)
    have hnM : n < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
    have hA_sub : A ⊆ Finset.Ico n M := fun m hm ↦ by
      rw [Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · exact le_of_not_gt fun hlt ↦ Finset.disjoint_left.mp hdisj hm (Finset.mem_range.mpr hlt)
      · have hm_le : m ≤ A.max' hA_ne := A.le_max' m hm
        have : A.max' hA_ne + 1 ≤ M := le_max_right (n + 1) _
        omega
    exact ⟨M, A, hnM, hA_ne, hA_sub, hA_not⟩
  let seq : ℕ → ℕ × ℕ × Finset ℕ := Nat.rec
    (let M := (hstep 0).choose; let A := (hstep 0).choose_spec.choose; (0, M, A))
    (fun _ prev ↦ let n := prev.2.1; let M := (hstep n).choose
      let A := (hstep n).choose_spec.choose; (n, M, A))
  let Nseq : ℕ → ℕ := fun k ↦ (seq k).1
  let Mseq : ℕ → ℕ := fun k ↦ (seq k).2.1
  let Aseq : ℕ → Finset ℕ := fun k ↦ (seq k).2.2
  have hN0 : Nseq 0 = 0 := rfl
  have hN_succ : ∀ k, Nseq (k + 1) = Mseq k := fun _ ↦ rfl
  have hprop : ∀ k, Nseq k < Mseq k ∧ (Aseq k).Nonempty ∧
      Aseq k ⊆ Finset.Ico (Nseq k) (Mseq k) ∧ (∑ m ∈ Aseq k, x m) ∉ V := by
    intro k
    induction k with
    | zero => exact (hstep 0).choose_spec.choose_spec
    | succ k _ => exact (hstep (seq k).2.1).choose_spec.choose_spec
  have hN_strict : StrictMono Nseq :=
    strictMono_nat_of_lt_succ fun k ↦ (hN_succ k).symm ▸ (hprop k).1
  let segs : ℕ → List (Finset ℕ) := fun k ↦
    Aseq k :: ((Finset.Ico (Nseq k) (Mseq k) \ Aseq k).sort (· ≤ ·)).map singleton
  have hsegs_pos : ∀ k, 0 < (segs k).length := fun k ↦ by simp [segs]
  let off : ℕ → ℕ := Nat.rec 0 fun k acc ↦ acc + (segs k).length
  have hoff_zero : off 0 = 0 := rfl
  have hoff_succ : ∀ k, off (k + 1) = off k + (segs k).length := fun _ ↦ rfl
  have hoff_strict : StrictMono off :=
    strictMono_nat_of_lt_succ fun k ↦ by rw [hoff_succ]; exact Nat.lt_add_of_pos_right (hsegs_pos k)
  have hoff_ge : ∀ j, ∃ k, off k ≤ j ∧ j < off (k + 1) := by
    intro j
    have hex : ∃ k, j < off (k + 1) :=
      ⟨j, lt_of_le_of_lt (hoff_strict.id_le _) (hoff_strict (Nat.lt_succ_self j))⟩
    let k := Nat.find hex
    have hk_lt : j < off (k + 1) := Nat.find_spec hex
    have hk_le : off k ≤ j := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp [hk0, hoff_zero]
      · have hnot := Nat.find_min hex (Nat.sub_lt hkpos Nat.zero_lt_one)
        change ¬(j < off (k - 1 + 1)) at hnot
        rw [Nat.sub_add_cancel hkpos] at hnot
        exact not_lt.mp hnot
    exact ⟨k, hk_le, hk_lt⟩
  let blk : ℕ → ℕ := fun j ↦ (hoff_ge j).choose
  have hblk_spec : ∀ j, off (blk j) ≤ j ∧ j < off (blk j + 1) := fun j ↦ (hoff_ge j).choose_spec
  have hblk_unique : ∀ {j k}, off k ≤ j → j < off (k + 1) → blk j = k := by
    intro j k hk1 hk2
    have hbj := hblk_spec j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : off (blk j + 1) ≤ off k := hoff_strict.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have : off (k + 1) ≤ off (blk j) := hoff_strict.monotone (Nat.succ_le_of_lt hgt)
      omega
  let Ffun : ℕ → Finset ℕ := fun j ↦
    (segs (blk j)).get ⟨j - off (blk j), by
      have := hblk_spec j
      rw [hoff_succ] at this
      omega⟩
  have hF_get : ∀ {k j} (hj : blk j = k) (hi : j - off k < (segs k).length),
      Ffun j = (segs k).get ⟨j - off k, hi⟩ := by
    intro k j hj hi
    subst hj
    rfl
  have hF_off : ∀ k, Ffun (off k) = Aseq k := fun k ↦ by
    have hbk : blk (off k) = k :=
      hblk_unique le_rfl (hoff_strict (Nat.lt_succ_self k))
    change (segs (blk (off k))).get ⟨off k - off (blk (off k)), _⟩ = Aseq k
    simp [hbk, segs]
  have hF_sub : ∀ j, Ffun j ⊆ Finset.Ico (Nseq (blk j)) (Mseq (blk j)) := fun j ↦ by
    change (segs (blk j)).get ⟨j - off (blk j), _⟩ ⊆ Finset.Ico (Nseq (blk j)) (Mseq (blk j))
    have hmem : (segs (blk j)).get ⟨j - off (blk j), by
        have := hblk_spec j; rw [hoff_succ] at this; omega⟩ ∈ segs (blk j) :=
      List.get_mem _ _
    simp only [segs, List.mem_cons, List.mem_map] at hmem
    rcases hmem with hmem0 | ⟨b, hb, hbeq⟩
    · rw [hmem0]; exact (hprop _).2.2.1
    · rw [Finset.mem_sort, Finset.mem_sdiff] at hb
      rw [← hbeq]
      exact Finset.singleton_subset_iff.mpr hb.1
  have hF_ne : ∀ j, (Ffun j).Nonempty := fun j ↦ by
    change ((segs (blk j)).get ⟨j - off (blk j), _⟩).Nonempty
    have hmem : (segs (blk j)).get ⟨j - off (blk j), by
        have := hblk_spec j; rw [hoff_succ] at this; omega⟩ ∈ segs (blk j) :=
      List.get_mem _ _
    simp only [segs, List.mem_cons, List.mem_map] at hmem
    rcases hmem with hmem0 | ⟨b, _, hbeq⟩
    · rw [hmem0]; exact (hprop _).2.1
    · rw [← hbeq]; exact Finset.singleton_nonempty b
  have hF_disj : Pairwise (Disjoint on Ffun) := by
    intro j₁ j₂ hj
    by_cases hbk : blk j₁ = blk j₂
    · have hid : j₁ - off (blk j₁) ≠ j₂ - off (blk j₂) := by
        have h1 := (hblk_spec j₁).1
        have h2 := (hblk_spec j₂).1
        rw [← hbk] at h2 ⊢
        omega
      let k := blk j₁
      have hk1 : blk j₁ = k := rfl
      have hk2 : blk j₂ = k := hbk.symm
      let i₁ : Fin (segs k).length := ⟨j₁ - off k, by
        have h1' := hblk_spec j₁
        change off k ≤ j₁ ∧ j₁ < off (k + 1) at h1'
        rw [hoff_succ] at h1'
        omega⟩
      let i₂ : Fin (segs k).length := ⟨j₂ - off k, by
        have h2' := hblk_spec j₂
        rw [hk2, hoff_succ] at h2'
        omega⟩
      have hi : i₁ ≠ i₂ := fun heq ↦ hid (by
        have : i₁.1 = i₂.1 := congr_arg Fin.val heq
        simpa [i₁, i₂, k, hbk] using this)
      have hnodup : (segs k).Nodup := by
        simp only [segs, List.nodup_cons, List.mem_map, Finset.mem_sort, Finset.mem_sdiff,
          not_exists, not_and]
        refine ⟨fun b hb heq ↦ ?_, ?_⟩
        · have hb_in : b ∈ Aseq k := heq ▸ Finset.mem_singleton_self b
          exact hb.2 hb_in
        · refine List.Nodup.map (fun _ _ h ↦ Finset.singleton_injective h) ?_
          exact Finset.sort_nodup _ _
      change Disjoint (Ffun j₁) (Ffun j₂)
      rw [hF_get hk1 i₁.2, hF_get hk2 i₂.2]
      change Disjoint ((segs k).get i₁) ((segs k).get i₂)
      rcases Fin.eq_zero_or_eq_succ i₁ with h01 | ⟨p₁, hp1⟩ <;>
        rcases Fin.eq_zero_or_eq_succ i₂ with h02 | ⟨p₂, hp2⟩
      · exact (hi (h01.trans h02.symm)).elim
      · rw [h01, hp2]
        let L : List (Finset ℕ) :=
          ((Finset.Ico (Nseq k) (Mseq k) \ Aseq k).sort (· ≤ ·)).map singleton
        change Disjoint (Aseq k) (L.get p₂)
        have htail : L.get p₂ ∈ L := List.get_mem _ _
        rcases List.mem_map.mp htail with ⟨b, hb, hbeq⟩
        rw [Finset.mem_sort, Finset.mem_sdiff] at hb
        rw [← hbeq, Finset.disjoint_singleton_right]
        exact hb.2
      · rw [hp1, h02]
        let L : List (Finset ℕ) :=
          ((Finset.Ico (Nseq k) (Mseq k) \ Aseq k).sort (· ≤ ·)).map singleton
        change Disjoint (L.get p₁) (Aseq k)
        have htail : L.get p₁ ∈ L := List.get_mem _ _
        rcases List.mem_map.mp htail with ⟨b, hb, hbeq⟩
        rw [Finset.mem_sort, Finset.mem_sdiff] at hb
        rw [← hbeq, Finset.disjoint_singleton_left]
        exact hb.2
      · rw [hp1, hp2]
        have hne_get : (segs k).get p₁.succ ≠ (segs k).get p₂.succ :=
          hnodup.get_inj_iff.ne.mpr (by rw [← hp1, ← hp2]; exact hi)
        let L : List (Finset ℕ) :=
          ((Finset.Ico (Nseq k) (Mseq k) \ Aseq k).sort (· ≤ ·)).map singleton
        change Disjoint (L.get p₁) (L.get p₂)
        change L.get p₁ ≠ L.get p₂ at hne_get
        rcases List.mem_map.mp (List.get_mem L p₁) with ⟨b₁, _, hb₁⟩
        rcases List.mem_map.mp (List.get_mem L p₂) with ⟨b₂, _, hb₂⟩
        rw [← hb₁, ← hb₂] at hne_get ⊢
        rw [Finset.disjoint_singleton_left, Finset.mem_singleton]
        exact fun h ↦ hne_get (by rw [h])
    · wlog hlt : blk j₁ < blk j₂ generalizing j₁ j₂ with H
      · exact (H hj.symm (Ne.symm hbk) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hbk))).symm
      have hM_le : Mseq (blk j₁) ≤ Nseq (blk j₂) := by
        rw [← hN_succ]
        exact hN_strict.monotone (Nat.succ_le_of_lt hlt)
      refine Finset.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
      have hi1 := Finset.mem_Ico.mp (hF_sub j₁ hm1)
      have hi2 := Finset.mem_Ico.mp (hF_sub j₂ hm2)
      omega
  have hF_cov : (⋃ j, (Ffun j : Set ℕ)) = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    have hex_N : ∃ k, n < Nseq (k + 1) :=
      ⟨n, lt_of_le_of_lt (hN_strict.id_le _) (hN_strict (Nat.lt_succ_self n))⟩
    let k := Nat.find hex_N
    have hn_lt : n < Mseq k := by rw [← hN_succ]; exact Nat.find_spec hex_N
    have hn_ge : Nseq k ≤ n := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp [hk0, hN0]
      · have hnot := Nat.find_min hex_N (Nat.sub_lt hkpos Nat.zero_lt_one)
        change ¬(n < Nseq (k - 1 + 1)) at hnot
        rw [Nat.sub_add_cancel hkpos] at hnot
        exact not_lt.mp hnot
    by_cases hnA : n ∈ Aseq k
    · exact ⟨off k, by rw [hF_off k]; exact hnA⟩
    · have hmem_B : n ∈ Finset.Ico (Nseq k) (Mseq k) \ Aseq k :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hn_ge, hn_lt⟩, hnA⟩
      have hmem_segs : ({n} : Finset ℕ) ∈ segs k :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n, (Finset.mem_sort _).mpr hmem_B, rfl⟩)
      obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hmem_segs
      let j := off k + i.1
      have hbk_j : blk j = k := by
        apply hblk_unique (Nat.le_add_right _ _)
        rw [hoff_succ]
        exact Nat.add_lt_add_left i.2 _
      have hsub_j : j - off k = i.1 := Nat.add_sub_cancel_left (off k) i.1
      refine ⟨j, ?_⟩
      have hi_lt : j - off k < (segs k).length := hsub_j ▸ i.2
      rw [hF_get hbk_j hi_lt]
      have hfin_eq : (⟨j - off k, hi_lt⟩ : Fin (segs k).length) = i := Fin.ext hsub_j
      rw [hfin_eq, hi_eq]
      exact Finset.mem_singleton_self n
  have hlim : Tendsto (fun j ↦ ∑ m ∈ Ffun j, x m) atTop (𝓝 (0 : E)) :=
    h Ffun hF_disj hF_ne hF_cov
  have hlimA : Tendsto (fun k ↦ ∑ m ∈ Aseq k, x m) atTop (𝓝 (0 : E)) := by
    have := hlim.comp hoff_strict.tendsto_atTop
    simpa [Function.comp_def, hF_off] using this
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop'.mp hlimA V hV
  exact (hprop K).2.2.2 (hK K le_rfl)

/-- In a commutative uniform additive group, the finite partial sums of `x : ℕ → E`
form a Cauchy net iff for every countable pairwise disjoint cover `{F k}` of `ℕ` by nonempty
finite sets, the block sums `∑ m ∈ F k, x m` converge to `0`. -/
theorem cauchySeq_finsetSum_iff_forall_disjoint_tendsto_zero {x : ℕ → E} :
    (CauchySeq fun s : Finset ℕ ↦ ∑ m ∈ s, x m) ↔
      ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) → (∀ k, (F k).Nonempty) →
        (⋃ k, (F k : Set ℕ)) = Set.univ →
        Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 (0 : E)) :=
  ⟨fun hc _ hdisj _ _ ↦ cauchySeq_finsetSum_tendsto_finsetSum_zero hc hdisj,
    cauchySeq_finsetSum_of_forall_disjoint_tendsto_zero⟩

/-- In a Hausdorff commutative uniform additive group, the finite partial sums of `x : ℕ → E`
form a Cauchy net iff for every countable pairwise disjoint cover `{F k}` of `ℕ` by finite sets,
the sequence of block sums `k ↦ ∑ m ∈ F k, x m` converges in `E`. -/
theorem cauchySeq_finsetSum_iff_forall_disjoint_tendsto [T2Space E] {x : ℕ → E} :
    (CauchySeq fun s : Finset ℕ ↦ ∑ m ∈ s, x m) ↔
      ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) →
        (⋃ k, (F k : Set ℕ)) = Set.univ →
        ∃ y : E, Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 y) := by
  refine ⟨fun hc F hdisj _ ↦ ⟨0, cauchySeq_finsetSum_tendsto_finsetSum_zero hc hdisj⟩, fun h ↦ ?_⟩
  rw [cauchySeq_finsetSum_iff_forall_disjoint_tendsto_zero]
  intro F hdisj _ hcov
  obtain ⟨y, hy⟩ := h F hdisj hcov
  let Ω : ℕ → Finset ℕ := fun m ↦
    if Even m then F (3 * (m / 2)) else F (3 * (m / 2) + 1) ∪ F (3 * (m / 2) + 2)
  have hΩ_disj : Pairwise (Disjoint on Ω) := by
    intro m₁ m₂ hm
    dsimp only [Function.onFun, Ω]
    rcases Nat.even_or_odd m₁ with ⟨r₁, rfl⟩ | ⟨r₁, rfl⟩ <;>
      rcases Nat.even_or_odd m₂ with ⟨r₂, rfl⟩ | ⟨r₂, rfl⟩
    · have he1 : Even (r₁ + r₁) := ⟨r₁, rfl⟩
      have he2 : Even (r₂ + r₂) := ⟨r₂, rfl⟩
      have hne' : 3 * ((r₁ + r₁) / 2) ≠ 3 * ((r₂ + r₂) / 2) := by omega
      simp only [he1, he2, ↓reduceIte]
      exact hdisj hne'
    · have he1 : Even (r₁ + r₁) := ⟨r₁, rfl⟩
      have ho2 : ¬Even (2 * r₂ + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨r₂, rfl⟩
      simp only [he1, ho2, ↓reduceIte, Finset.disjoint_union_right]
      exact ⟨hdisj (by omega), hdisj (by omega)⟩
    · have ho1 : ¬Even (2 * r₁ + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨r₁, rfl⟩
      have he2 : Even (r₂ + r₂) := ⟨r₂, rfl⟩
      simp only [ho1, he2, ↓reduceIte, Finset.disjoint_union_left]
      exact ⟨hdisj (by omega), hdisj (by omega)⟩
    · have ho1 : ¬Even (2 * r₁ + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨r₁, rfl⟩
      have ho2 : ¬Even (2 * r₂ + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨r₂, rfl⟩
      simp only [ho1, ho2, ↓reduceIte, Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hdisj (by omega), hdisj (by omega)⟩, ⟨hdisj (by omega), hdisj (by omega)⟩⟩
  have hΩ_cov : (⋃ m, (Ω m : Set ℕ)) = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    have hn : n ∈ ⋃ k, (F k : Set ℕ) := hcov ▸ Set.mem_univ n
    rcases Set.mem_iUnion.mp hn with ⟨k, hk⟩
    have hk_mod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk_mod with hr | hr | hr
    · refine ⟨2 * (k / 3), ?_⟩
      have hev : Even (2 * (k / 3)) := even_two_mul _
      have hidx : 3 * ((2 * (k / 3)) / 2) = k := by omega
      simp only [Ω, hev, ↓reduceIte]
      rw [hidx]
      exact hk
    · refine ⟨2 * (k / 3) + 1, ?_⟩
      have hodd : ¬Even (2 * (k / 3) + 1) := by simp
      have hidx : 3 * ((2 * (k / 3) + 1) / 2) + 1 = k := by omega
      simp only [Ω, hodd, ↓reduceIte]
      rw [hidx]
      exact Finset.mem_union_left _ hk
    · refine ⟨2 * (k / 3) + 1, ?_⟩
      have hodd : ¬Even (2 * (k / 3) + 1) := by simp
      have hidx : 3 * ((2 * (k / 3) + 1) / 2) + 2 = k := by omega
      simp only [Ω, hodd, ↓reduceIte]
      rw [hidx]
      exact Finset.mem_union_right _ hk
  obtain ⟨z, hz⟩ := h Ω hΩ_disj hΩ_cov
  have hev_tend : Tendsto (fun j ↦ ∑ m ∈ Ω (2 * j), x m) atTop (𝓝 z) :=
    hz.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩)
  have hev_eq : (fun j ↦ ∑ m ∈ Ω (2 * j), x m) = fun j ↦ ∑ m ∈ F (3 * j), x m := by
    ext j
    have hev : Even (2 * j) := even_two_mul j
    simp [Ω, hev, Nat.mul_div_right _ zero_lt_two]
  have hy_sub : Tendsto (fun j ↦ ∑ m ∈ F (3 * j), x m) atTop (𝓝 y) :=
    hy.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩)
  have hzy : z = y := tendsto_nhds_unique (hev_eq ▸ hev_tend) hy_sub
  have hodd_tend : Tendsto (fun j ↦ ∑ m ∈ Ω (2 * j + 1), x m) atTop (𝓝 z) :=
    hz.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩)
  have hodd_eq : (fun j ↦ ∑ m ∈ Ω (2 * j + 1), x m) =
      fun j ↦ (∑ m ∈ F (3 * j + 1), x m) + ∑ m ∈ F (3 * j + 2), x m := by
    ext j
    have hodd : ¬Even (2 * j + 1) := by simp
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simp only [Ω, hodd, ↓reduceIte, hdiv]
    exact Finset.sum_union (hdisj (by omega))
  have hy1 : Tendsto (fun j ↦ ∑ m ∈ F (3 * j + 1), x m) atTop (𝓝 y) :=
    hy.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩)
  have hy2 : Tendsto (fun j ↦ ∑ m ∈ F (3 * j + 2), x m) atTop (𝓝 y) :=
    hy.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩)
  have hyy : z = y + y := tendsto_nhds_unique (hodd_eq ▸ hodd_tend) (hy1.add hy2)
  have hy0 : y = 0 := by
    have : y = y + y := hzy.symm.trans hyy
    simpa using (congr_arg (fun w ↦ w - y) this).symm
  exact hy0 ▸ hy

end UniformGroup

/-! ### Full equivalences in sequentially complete and complete spaces -/

section TFAE

variable {E : Type*} [AddCommGroup E]

/-- Five-way equivalence for unconditional summability in any sequentially complete Hausdorff
commutative uniform additive group (in particular, any sequentially complete Hausdorff locally
convex space). -/
theorem summable_tfae_of_seqComplete [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    (hseq : ∀ u : ℕ → E, CauchySeq u → ∃ a : E, Tendsto u atTop (𝓝 a)) (x : ℕ → E) :
    List.TFAE
      [ Summable x
      , ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) → (⋃ k, (F k : Set ℕ)) = Set.univ →
          ∃ y : E, Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 y)
      , ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) → (∀ k, (F k).Nonempty) →
          (⋃ k, (F k : Set ℕ)) = Set.univ →
          Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 (0 : E))
      , ∀ σ : Equiv.Perm ℕ, ∃ y : E,
          Tendsto (fun N ↦ ∑ m ∈ range N, x (σ m)) atTop (𝓝 y)
      , CauchySeq (fun s : Finset ℕ ↦ ∑ m ∈ s, x m) ] := by
  tfae_have 1 → 5 := fun hx ↦ hx.hasSum.cauchySeq
  tfae_have 5 → 2 := fun hc ↦ cauchySeq_finsetSum_iff_forall_disjoint_tendsto.mp hc
  tfae_have 2 → 3 := fun h2 ↦
    cauchySeq_finsetSum_iff_forall_disjoint_tendsto_zero.mp
      (cauchySeq_finsetSum_iff_forall_disjoint_tendsto.mpr h2)
  tfae_have 3 → 5 := fun h3 ↦ cauchySeq_finsetSum_iff_forall_disjoint_tendsto_zero.mpr h3
  tfae_have 5 → 1 := fun hc ↦ by
    have hnat_c : CauchySeq (fun N ↦ ∑ m ∈ range N, x m) := hc.comp_tendsto tendsto_finset_range
    obtain ⟨a, ha⟩ := hseq _ hnat_c
    exact ⟨a, tendsto_nhds_of_cauchySeq_of_subseq hc tendsto_finset_range ha⟩
  tfae_have 1 ↔ 4 := summable_iff_forall_equiv_tendsto_sum
  tfae_finish

/-- Five-way equivalence for unconditional summability in any complete Hausdorff commutative
uniform additive group. -/
theorem summable_tfae [UniformSpace E] [IsUniformAddGroup E] [T2Space E] [CompleteSpace E]
    (x : ℕ → E) :
    List.TFAE
      [ Summable x
      , ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) → (⋃ k, (F k : Set ℕ)) = Set.univ →
          ∃ y : E, Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 y)
      , ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) → (∀ k, (F k).Nonempty) →
          (⋃ k, (F k : Set ℕ)) = Set.univ →
          Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 (0 : E))
      , ∀ σ : Equiv.Perm ℕ, ∃ y : E,
          Tendsto (fun N ↦ ∑ m ∈ range N, x (σ m)) atTop (𝓝 y)
      , CauchySeq (fun s : Finset ℕ ↦ ∑ m ∈ s, x m) ] :=
  summable_tfae_of_seqComplete (fun _ hu ↦ cauchySeq_tendsto_of_complete hu) x

/-- Five-way equivalence for unconditional summability in a sequentially complete Hausdorff
commutative topological additive group (with sequential completeness stated directly via
`0`-neighborhoods). -/
theorem summable_tfae_of_topological_seqComplete [TopologicalSpace E] [IsTopologicalAddGroup E]
    [T2Space E]
    (hseq : ∀ u : ℕ → E,
      (∀ V ∈ 𝓝 (0 : E), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, u m - u n ∈ V) →
      ∃ a : E, Tendsto u atTop (𝓝 a))
    (x : ℕ → E) :
    List.TFAE
      [ Summable x
      , ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) → (⋃ k, (F k : Set ℕ)) = Set.univ →
          ∃ y : E, Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 y)
      , ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) → (∀ k, (F k).Nonempty) →
          (⋃ k, (F k : Set ℕ)) = Set.univ →
          Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 (0 : E))
      , ∀ σ : Equiv.Perm ℕ, ∃ y : E,
          Tendsto (fun N ↦ ∑ m ∈ range N, x (σ m)) atTop (𝓝 y)
      , ∀ V ∈ 𝓝 (0 : E), ∃ s : Finset ℕ, ∀ t, Disjoint t s → (∑ m ∈ t, x m) ∈ V ] := by
  let u : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have hu : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have hseq' : ∀ v : ℕ → E, @CauchySeq E _ u _ v → ∃ a : E, Tendsto v atTop (𝓝 a) := by
    intro v hv
    apply hseq v
    intro V hV
    have hmem : {p : E × E | p.2 - p.1 ∈ V} ∈ @uniformity E u := by
      rw [@uniformity_eq_comap_nhds_zero' E _ _]
      exact Filter.mem_comap.mpr ⟨V, hV, fun p hp ↦ by simpa [sub_eq_add_neg] using hp⟩
    obtain ⟨t, ht_map, hprod⟩ := ((@cauchy_iff E u (Filter.map v atTop)).mp hv).2 _ hmem
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp ht_map
    exact ⟨N, fun m hm n hn ↦ hprod (Set.mk_mem_prod (Set.mem_preimage.mp (hN n hn))
      (Set.mem_preimage.mp (hN m hm)))⟩
  have htfae := @summable_tfae_of_seqComplete E _ u hu _ hseq' x
  have h5_equiv : @CauchySeq E (Finset ℕ) u _ (fun s : Finset ℕ ↦ ∑ m ∈ s, x m) ↔
      ∀ V ∈ 𝓝 (0 : E), ∃ s : Finset ℕ, ∀ t, Disjoint t s → (∑ m ∈ t, x m) ∈ V :=
    @cauchySeq_finset_iff_sum_vanishing E ℕ u _ hu x
  tfae_have 1 ↔ 2 := htfae.out 1 2
  tfae_have 1 ↔ 3 := htfae.out 1 3
  tfae_have 1 ↔ 4 := htfae.out 1 4
  tfae_have 1 ↔ 5 := (htfae.out 1 5).trans h5_equiv
  tfae_finish

/-- In a sequentially complete Hausdorff commutative uniform additive group, `Summable x` iff
for every countable pairwise disjoint cover `{F k}` of `ℕ` by finite sets, `∑ m ∈ F k, x m`
converges in `E`. -/
theorem summable_iff_forall_disjoint_tendsto_of_seqComplete [UniformSpace E] [IsUniformAddGroup E]
    [T2Space E] (hseq : ∀ u : ℕ → E, CauchySeq u → ∃ a : E, Tendsto u atTop (𝓝 a))
    {x : ℕ → E} :
    Summable x ↔
      ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) → (⋃ k, (F k : Set ℕ)) = Set.univ →
        ∃ y : E, Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 y) :=
  (summable_tfae_of_seqComplete hseq x).out 1 2

/-- In a complete Hausdorff commutative uniform additive group, `Summable x` iff for every
countable pairwise disjoint cover `{F k}` of `ℕ` by finite sets, `∑ m ∈ F k, x m` converges in
`E`. -/
theorem summable_iff_forall_disjoint_tendsto [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    [CompleteSpace E] {x : ℕ → E} :
    Summable x ↔
      ∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) → (⋃ k, (F k : Set ℕ)) = Set.univ →
        ∃ y : E, Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 y) :=
  (summable_tfae x).out 1 2

end TFAE

/-! ### Completeness sharpness witness on `TauCeti.finiteSupportL2 ℂ` -/

section CompletenessWitness

/-- Completeness sharpness witness on the incomplete normed space `TauCeti.finiteSupportL2 ℂ`:
there exists a non-zero sequence whose finite partial sums form a Cauchy net (and hence whose
block sums over every pairwise disjoint family of finite subsets converge to `0`), yet the
sequence is not summable in `TauCeti.finiteSupportL2 ℂ`. -/
theorem exists_cauchySeq_not_summable_finiteSupportL2 :
    ∃ x : ℕ → TauCeti.finiteSupportL2 ℂ, x 0 ≠ 0 ∧
      CauchySeq (fun s : Finset ℕ ↦ ∑ m ∈ s, x m) ∧
      (∀ F : ℕ → Finset ℕ, Pairwise (Disjoint on F) →
        Tendsto (fun k ↦ ∑ m ∈ F k, x m) atTop (𝓝 0)) ∧
      ¬ Summable x := by
  have he_mem : ∀ m : ℕ, lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1 ∈ TauCeti.finiteSupportL2 ℂ := by
    intro m
    rw [TauCeti.mem_finiteSupportL2_iff]
    refine (Set.finite_singleton m).subset fun k hk ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hkm
    rw [Function.mem_support] at hk
    exact hk (by rw [lp.single_apply, Pi.single_eq_of_ne hkm])
  let x : ℕ → TauCeti.finiteSupportL2 ℂ := fun m ↦
    ((2 : ℂ)⁻¹ ^ m) • ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1, he_mem m⟩
  have hx_norm : ∀ m : ℕ, ‖x m‖ = (2⁻¹ : ℝ) ^ m := fun m ↦ by
    have hnorm1 : ‖(⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1, he_mem m⟩ :
        TauCeti.finiteSupportL2 ℂ)‖ = 1 := by
      change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1‖ = 1
      rw [lp.norm_single (by norm_num)]
      simp
    simp only [x, norm_smul, hnorm1, mul_one, norm_pow, norm_inv, Complex.norm_ofNat]
  have hsum_real : Summable (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ m) := by
    simpa using summable_geometric_two
  have hcauchy : CauchySeq (fun s : Finset ℕ ↦ ∑ m ∈ s, x m) := by
    rw [cauchySeq_finset_iff_sum_vanishing]
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨s, hs⟩ := hsum_real.vanishing (Metric.ball_mem_nhds (0 : ℝ) hε)
    refine ⟨s, fun t ht ↦ hball ?_⟩
    have hle : ‖∑ m ∈ t, x m‖ ≤ ∑ m ∈ t, (2⁻¹ : ℝ) ^ m :=
      (norm_sum_le t x).trans_eq (Finset.sum_congr rfl fun m _ ↦ hx_norm m)
    have hlt : ∑ m ∈ t, (2⁻¹ : ℝ) ^ m < ε :=
      lt_of_le_of_lt (le_abs_self _) (by simpa [Metric.mem_ball, Real.dist_eq] using hs t ht)
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hle hlt
  have hx0 : x 0 ≠ 0 := by
    intro h0
    have h0' := congr_arg (fun z : TauCeti.finiteSupportL2 ℂ ↦ (z : lp (fun _ : ℕ ↦ ℂ) 2) 0) h0
    simp [x, lp.single_apply] at h0'
  have hnot : ¬ Summable x := by
    rintro ⟨a, ha⟩
    let ι : TauCeti.finiteSupportL2 ℂ →+ lp (fun _ : ℕ ↦ ℂ) 2 :=
      (TauCeti.finiteSupportL2 ℂ).subtype.toAddMonoidHom
    have ha' : HasSum (fun m ↦ (x m : lp (fun _ : ℕ ↦ ℂ) 2)) (a : lp (fun _ : ℕ ↦ ℂ) 2) :=
      ha.map ι continuous_subtype_val
    have hcoord : ∀ n : ℕ, (a : lp (fun _ : ℕ ↦ ℂ) 2) n = (2 : ℂ)⁻¹ ^ n := fun n ↦ by
      let evCLM := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n
      have hn_sum : HasSum (fun m ↦ evCLM (x m : lp (fun _ : ℕ ↦ ℂ) 2)) (evCLM a.1) :=
        ha'.map evCLM.toAddMonoidHom evCLM.continuous
      have hsingle : HasSum (fun m ↦ if m = n then (2 : ℂ)⁻¹ ^ n else 0)
          ((2 : ℂ)⁻¹ ^ n) := hasSum_ite_eq n ((2 : ℂ)⁻¹ ^ n)
      have hfun_eq : (fun m ↦ evCLM (x m : lp (fun _ : ℕ ↦ ℂ) 2)) =
          fun m ↦ if m = n then (2 : ℂ)⁻¹ ^ n else 0 := by
        ext m
        have hev_apply : evCLM (x m : lp (fun _ : ℕ ↦ ℂ) 2) =
            (x m : lp (fun _ : ℕ ↦ ℂ) 2) n := rfl
        rw [hev_apply]
        change (((2 : ℂ)⁻¹ ^ m) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1) n = _
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
        by_cases hmn : m = n
        · subst hmn; simp
        · rw [Pi.single_eq_of_ne (Ne.symm hmn)]
          simp [hmn]
      rw [hfun_eq] at hn_sum
      exact hn_sum.unique hsingle
    have hsup : Function.support (fun n ↦ (a : lp (fun _ : ℕ ↦ ℂ) 2) n) = Set.univ := by
      ext n
      simp [hcoord n]
    have hfin := (TauCeti.mem_finiteSupportL2_iff ℂ a.1).mp a.2
    rw [hsup] at hfin
    exact Set.infinite_univ hfin
  exact ⟨x, hx0, hcauchy, fun F hdisj ↦ cauchySeq_finsetSum_tendsto_finsetSum_zero hcauchy hdisj,
    hnot⟩

end CompletenessWitness
