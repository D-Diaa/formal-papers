module

public import PaperLib.Combinatorics.Ramsey.Barrier.Basic

import Mathlib.Order.Lattice.Nat

/-!
# Uniform Fronts, Uniform Barriers, and the Schreier Barrier

Extends `PaperLib.Combinatorics.Ramsey.Barrier.Basic` with the transfinite inductive theory of
uniform fronts and uniform barriers on infinite subsets of `ℕ`:

1. **Uniform fronts**: `Combinatorics.IsUniformFront` defined by transfinite recursion on ordinal
   rank `α : Ordinal.{0}` (`0`, successor, and limit cases), characterization lemmas
   (`isUniformFront_zero`, `isUniformFront_add_one`, `isUniformFront_succ`,
   `isUniformFront_of_isSuccLimit`), infinitude, frontness (`IsUniformFront.isFront`), exact rank
   identification (`IsUniformFront.rank_eq`, `IsUniformFront.lt_omega1`), closure under
   extensions (`IsUniformFront.extensions`), and permanence under infinite restrictions
   (`IsUniformFront.restrict`).
2. **Uniform barriers**: `Combinatorics.IsUniformBarrier` (uniform Sperner fronts) with full API
   (`IsUniformBarrier.isBarrier`, `IsUniformBarrier.rank_eq`, `IsUniformBarrier.extensions`,
   `IsUniformBarrier.restrict`), and uniformity of finite-size barriers
   (`isUniformBarrier_uniformBarrier`).
3. **The Schreier barrier**: `Combinatorics.schreierBarrier`, singleton-extension identification
   (`extensions_schreierBarrier_singleton`), and proof that it is a uniform barrier of rank `ω`
   (`isUniformBarrier_schreierBarrier`, `isBarrier_schreierBarrier`, `rank_schreierBarrier`).

## Main declarations

- `Combinatorics.IsUniformFront`, `Combinatorics.isUniformFront_zero`,
  `Combinatorics.isUniformFront_add_one`, `Combinatorics.isUniformFront_succ`,
  `Combinatorics.isUniformFront_of_isSuccLimit`, `Combinatorics.IsUniformFront.infinite`,
  `Combinatorics.IsUniformFront.isFront`, `Combinatorics.IsUniformFront.rank_eq`,
  `Combinatorics.IsUniformFront.lt_omega1`, `Combinatorics.IsUniformFront.extensions`,
  `Combinatorics.IsUniformFront.restrict`
- `Combinatorics.IsUniformBarrier`, `Combinatorics.isUniformBarrier_def`,
  `Combinatorics.isUniformBarrier_iff`, `Combinatorics.IsUniformBarrier.isUniformFront`,
  `Combinatorics.IsUniformBarrier.isSperner`, `Combinatorics.IsUniformBarrier.isFront`,
  `Combinatorics.IsUniformBarrier.isBarrier`, `Combinatorics.IsUniformBarrier.infinite`,
  `Combinatorics.IsUniformBarrier.rank_eq`, `Combinatorics.IsUniformBarrier.extensions`,
  `Combinatorics.IsUniformBarrier.restrict`, `Combinatorics.isUniformBarrier_uniformBarrier`
- `Combinatorics.schreierBarrier`, `Combinatorics.schreierBarrier_def`,
  `Combinatorics.mem_schreierBarrier_iff`, `Combinatorics.extensions_schreierBarrier_singleton`,
  `Combinatorics.isUniformBarrier_schreierBarrier`, `Combinatorics.isBarrier_schreierBarrier`,
  `Combinatorics.rank_schreierBarrier`
-/

@[expose] public section

namespace Combinatorics

/-! ### 1. Uniform Fronts -/

section UniformFront

/-- A family `ℱ : Set (Finset ℕ)` is a **uniform front** of ordinal rank `α : Ordinal.{0}` on
`M : Set ℕ` (`M` infinite), defined by transfinite recursion on `α`. -/
def IsUniformFront (α : Ordinal.{0}) (ℱ : Set (Finset ℕ)) (M : Set ℕ) : Prop :=
  Ordinal.limitRecOn (motive := fun _ ↦ Set (Finset ℕ) → Set ℕ → Prop) α
    (fun ℱ M ↦ M.Infinite ∧ ℱ = {∅})
    (fun _ ih ℱ M ↦ M.Infinite ∧ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ ∅ ∉ ℱ ∧
      ∀ n ∈ M, ih (Combinatorics.extensions ℱ {n}) (tailAbove M n))
    (fun α _ ih ℱ M ↦ M.Infinite ∧ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ ∅ ∉ ℱ ∧
      (∀ n ∈ M, ∃ αn, ∃ _ : αn < α, ih αn ‹_› (Combinatorics.extensions ℱ {n}) (tailAbove M n)) ∧
      StrictMonoOn (fun n ↦ rank (Combinatorics.extensions ℱ {n}) (tailAbove M n)) M ∧
      (⨆ n : M, rank (Combinatorics.extensions ℱ {n.1}) (tailAbove M n.1)) = α)
    ℱ M

lemma isUniformFront_def (α : Ordinal.{0}) (ℱ : Set (Finset ℕ)) (M : Set ℕ) :
    IsUniformFront α ℱ M =
      Ordinal.limitRecOn (motive := fun _ ↦ Set (Finset ℕ) → Set ℕ → Prop) α
        (fun ℱ M ↦ M.Infinite ∧ ℱ = {∅})
        (fun _ ih ℱ M ↦ M.Infinite ∧ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ ∅ ∉ ℱ ∧
          ∀ n ∈ M, ih (Combinatorics.extensions ℱ {n}) (tailAbove M n))
        (fun α _ ih ℱ M ↦ M.Infinite ∧ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ ∅ ∉ ℱ ∧
          (∀ n ∈ M, ∃ αn, ∃ _ : αn < α,
            ih αn ‹_› (Combinatorics.extensions ℱ {n}) (tailAbove M n)) ∧
          StrictMonoOn (fun n ↦ rank (Combinatorics.extensions ℱ {n}) (tailAbove M n)) M ∧
          (⨆ n : M, rank (Combinatorics.extensions ℱ {n.1}) (tailAbove M n.1)) = α)
        ℱ M := rfl

/-- Characterization of uniform fronts of rank `0`. -/
@[simp, grind =] theorem isUniformFront_zero {ℱ : Set (Finset ℕ)} {M : Set ℕ} :
    IsUniformFront 0 ℱ M ↔ M.Infinite ∧ ℱ = {∅} := by
  rw [isUniformFront_def, Ordinal.limitRecOn_zero]

/-- Characterization of uniform fronts of successor rank `β + 1`. -/
@[simp, grind =] theorem isUniformFront_add_one {β : Ordinal.{0}} {ℱ : Set (Finset ℕ)}
    {M : Set ℕ} :
    IsUniformFront (β + 1) ℱ M ↔
      M.Infinite ∧ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ ∅ ∉ ℱ ∧
        ∀ n ∈ M, IsUniformFront β (Combinatorics.extensions ℱ {n}) (tailAbove M n) := by
  rw [isUniformFront_def, Ordinal.limitRecOn_add_one]
  rfl

/-- Characterization of uniform fronts of successor rank `Order.succ β`. -/
theorem isUniformFront_succ {β : Ordinal.{0}} {ℱ : Set (Finset ℕ)} {M : Set ℕ} :
    IsUniformFront (Order.succ β) ℱ M ↔
      M.Infinite ∧ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ ∅ ∉ ℱ ∧
        ∀ n ∈ M, IsUniformFront β (Combinatorics.extensions ℱ {n}) (tailAbove M n) := by
  rw [Order.succ_eq_add_one, isUniformFront_add_one]

/-- Characterization of uniform fronts at a limit ordinal `α`. -/
theorem isUniformFront_of_isSuccLimit {α : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    {ℱ : Set (Finset ℕ)} {M : Set ℕ} :
    IsUniformFront α ℱ M ↔
      M.Infinite ∧ (∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) ∧ ∅ ∉ ℱ ∧
        (∀ n ∈ M, ∃ αn < α,
          IsUniformFront αn (Combinatorics.extensions ℱ {n}) (tailAbove M n)) ∧
        StrictMonoOn (fun n ↦ rank (Combinatorics.extensions ℱ {n}) (tailAbove M n)) M ∧
        (⨆ n : M, rank (Combinatorics.extensions ℱ {n.1}) (tailAbove M n.1)) = α := by
  rw [isUniformFront_def, Ordinal.limitRecOn_limit _ _ _ _ hα]
  simp only [← isUniformFront_def, exists_prop]

/-- The ambient set `M` of a uniform front is infinite. -/
theorem IsUniformFront.infinite {α : Ordinal.{0}} {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsUniformFront α ℱ M) : M.Infinite := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (isUniformFront_zero.mp hℱ).1
  | add_one _ _ => exact (isUniformFront_add_one.mp hℱ).1
  | limit _ hα _ => exact ((isUniformFront_of_isSuccLimit hα).mp hℱ).1

private lemma isFront_of_forall_extensions {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hsub : ∀ s ∈ ℱ, (s : Set ℕ) ⊆ M) (hempty : ∅ ∉ ℱ)
    (hext : ∀ n ∈ M, IsFront (extensions ℱ {n}) (tailAbove M n)) : IsFront ℱ M := by
  refine ⟨hsub, fun s t hs ht hst ↦ ?_, fun N hNM hNinf ↦ ?_⟩
  · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ hs)
    have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ ht)
    let n : ℕ := s.min' hs_ne
    have hn_s : n ∈ s := Finset.min'_mem s hs_ne
    have hn_t : n ∈ t := hst.subset hn_s
    have hnM : n ∈ M := hsub s hs hn_s
    have hinit_s : IsInitSeg {n} s := ⟨Finset.singleton_subset_iff.mpr hn_s, fun a b ha _ hab hb ↦
      False.elim ((Finset.mem_singleton.mp hb ▸ hab).not_ge (Finset.min'_le s a ha))⟩
    have hinit_t : IsInitSeg {n} t := ⟨Finset.singleton_subset_iff.mpr hn_t, fun a b ha _ hab hb ↦
      let han : a < n := Finset.mem_singleton.mp hb ▸ hab
      False.elim ((Finset.min'_le s a (hst.mem_of_lt ha hn_s han)).not_gt han)⟩
    have hs'_mem : s \ {n} ∈ extensions ℱ {n} := mem_extensions_iff.mpr ⟨s, hs, hinit_s, rfl⟩
    have ht'_mem : t \ {n} ∈ extensions ℱ {n} := mem_extensions_iff.mpr ⟨t, ht, hinit_t, rfl⟩
    have hst' : IsInitSeg (s \ {n}) (t \ {n}) := by
      refine ⟨Finset.sdiff_subset_sdiff hst.subset Finset.Subset.rfl, fun a b ha _ hab hb ↦ ?_⟩
      have ha' := Finset.mem_sdiff.mp ha
      exact Finset.mem_sdiff.mpr ⟨hst.mem_of_lt ha'.1 (Finset.mem_sdiff.mp hb).1 hab, ha'.2⟩
    have heq := (hext n hnM).isThin hs'_mem ht'_mem hst'
    rw [← Finset.insert_erase hn_s, ← Finset.insert_erase hn_t,
      ← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase, heq]
  · let n : ℕ := sInf N
    have hnN : n ∈ N := Nat.sInf_mem hNinf.nonempty
    have hnM : n ∈ M := hNM hnN
    let N' : Set ℕ := N \ {n}
    have hN'_sub : N' ⊆ tailAbove M n := fun m ⟨hmN, hmn⟩ ↦
      ⟨hNM hmN, lt_of_le_of_ne (Nat.sInf_le hmN) (Ne.symm hmn)⟩
    obtain ⟨u, hu_ext, huN'⟩ := (hext n hnM).exists_isSetInitSeg hN'_sub
      (hNinf.sdiff (Set.finite_singleton n))
    obtain ⟨hlt, hmem⟩ := mem_extensions_iff_union.mp hu_ext
    refine ⟨{n} ∪ u, hmem, ?_, fun x y hxN _ hxy hy ↦ ?_⟩
    · rw [Finset.coe_union, Finset.coe_singleton]
      exact Set.union_subset (Set.singleton_subset_iff.mpr hnN) (huN'.subset.trans Set.sdiff_subset)
    · by_cases hxn : x = n
      · exact Finset.mem_union_left u (Finset.mem_singleton.mpr hxn)
      · have hxN' : x ∈ N' := ⟨hxN, hxn⟩
        have hnx : n < x := lt_of_le_of_ne (Nat.sInf_le hxN) (Ne.symm hxn)
        have hyu : y ∈ u := (Finset.mem_union.mp hy).resolve_left fun hyn ↦
          (hnx.trans hxy).ne (Finset.mem_singleton.mp hyn).symm
        exact Finset.mem_union_right {n} (huN'.mem_of_lt hxN' hyu hxy)

/-- Every uniform front on `M` is a front on `M`. -/
theorem IsUniformFront.isFront {α : Ordinal.{0}} {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsUniformFront α ℱ M) : IsFront ℱ M := by
  induction α using Ordinal.limitRecOn generalizing ℱ M with
  | zero =>
    obtain ⟨_, rfl⟩ := isUniformFront_zero.mp hℱ
    rw [← uniformBarrier_zero M]
    exact isFront_uniformBarrier M 0
  | add_one β ih =>
    obtain ⟨_, hsub, hempty, hext⟩ := isUniformFront_add_one.mp hℱ
    exact isFront_of_forall_extensions hsub hempty fun n hn ↦ ih (hext n hn)
  | limit α hα ih =>
    obtain ⟨_, hsub, hempty, hext, _⟩ := (isUniformFront_of_isSuccLimit hα).mp hℱ
    exact isFront_of_forall_extensions hsub hempty fun n hn ↦
      let ⟨_, hlt, h_unif⟩ := hext n hn
      ih _ hlt h_unif

private lemma IsFront.singleton_mem_treeOf {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsFront ℱ M) (hM : M.Infinite) (hempty : ∅ ∉ ℱ) {n : ℕ} (hn : n ∈ M) :
    ({n} : Finset ℕ) ∈ treeOf ℱ := by
  let N : Set ℕ := (({n} : Finset ℕ) : Set ℕ) ∪ tailAbove M n
  have hNM : N ⊆ M := Set.union_subset (by simpa using hn) (tailAbove_subset M n)
  obtain ⟨t, htℱ, htN⟩ :=
    hℱ.exists_isSetInitSeg hNM ((tailAbove_infinite hM n).mono Set.subset_union_right)
  have hinit : IsSetInitSeg {n} N := by
    simpa [N, tailAfter_singleton] using
      isSetInitSeg_union_of_subset_tailAfter (A := M) (s := {n}) Set.Subset.rfl
  rcases hinit.linear htN with h | h
  · exact ⟨t, htℱ, h⟩
  · rcases Finset.subset_singleton_iff.mp h.subset with rfl | rfl
    · exact False.elim (hempty htℱ)
    · exact ⟨{n}, htℱ, isInitSeg_refl {n}⟩

private lemma rank_eq_iSup_tail {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsFront ℱ M) (hM : M.Infinite) (hempty : ∅ ∉ ℱ) :
    rank ℱ M = ⨆ n : M, (rank (Combinatorics.extensions ℱ {n.1}) (tailAbove M n.1) + 1) := by
  rw [rank_def, hℱ.frontRank_eq_iSup (hℱ.empty_mem_treeOf hM)]
  apply le_antisymm
  · rw [Ordinal.iSup_le_iff]
    rintro ⟨n, hn_tail, hn_tree⟩
    rw [tailAfter_empty] at hn_tail
    have hn_eq : insert n ∅ = ({n} : Finset ℕ) := rfl
    rw [hn_eq] at hn_tree ⊢
    rw [← hℱ.rank_extensions_eq hn_tree, tailAfter_singleton]
    exact Ordinal.le_iSup
      (fun m : M ↦ rank (Combinatorics.extensions ℱ {m.1}) (tailAbove M m.1) + 1) ⟨n, hn_tail⟩
  · rw [Ordinal.iSup_le_iff]
    rintro ⟨n, hnM⟩
    have hn_tree : ({n} : Finset ℕ) ∈ treeOf ℱ := hℱ.singleton_mem_treeOf hM hempty hnM
    dsimp only
    rw [← tailAfter_singleton M n, hℱ.rank_extensions_eq hn_tree]
    exact Ordinal.le_iSup (fun m : {m : ℕ // m ∈ tailAfter M ∅ ∧ insert m ∅ ∈ treeOf ℱ} ↦
      frontRank ℱ M (insert m.1 ∅) + 1) ⟨n, by simpa using hnM, hn_tree⟩

/-- A uniform front of ordinal index `α` has ordinal rank `rank ℱ M = α`. -/
theorem IsUniformFront.rank_eq {α : Ordinal.{0}} {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsUniformFront α ℱ M) : rank ℱ M = α := by
  induction α using Ordinal.limitRecOn generalizing ℱ M with
  | zero =>
    obtain ⟨hM, rfl⟩ := isUniformFront_zero.mp hℱ
    exact hℱ.isFront.rank_eq_zero_iff_empty_mem hM |>.mpr rfl
  | add_one β ih =>
    obtain ⟨hM, _, hempty, hext⟩ := isUniformFront_add_one.mp hℱ
    rw [rank_eq_iSup_tail hℱ.isFront hM hempty]
    have hterm : ∀ n : M, rank (Combinatorics.extensions ℱ {n.1}) (tailAbove M n.1) + 1 = β + 1 :=
      fun n ↦ by rw [ih (hext n.1 n.2)]
    have hne : Nonempty M := hM.nonempty.to_subtype
    simp_rw [hterm]
    exact ciSup_const
  | limit α hα ih =>
    obtain ⟨hM, _, hempty, _, hmono, hsup⟩ := (isUniformFront_of_isSuccLimit hα).mp hℱ
    rw [rank_eq_iSup_tail hℱ.isFront hM hempty]
    have hnomax : NoMaxOrder M := ⟨fun ⟨n, _⟩ ↦
      let ⟨m, hmM, hnm⟩ := (tailAbove_infinite hM n).nonempty
      ⟨⟨m, hmM⟩, hnm⟩⟩
    have hf_strict :
        StrictMono (fun n : M ↦ rank (Combinatorics.extensions ℱ {n.1}) (tailAbove M n.1)) :=
      fun a b hab ↦ hmono a.2 b.2 hab
    rw [Ordinal.iSup_add_one hf_strict, hsup]

/-- The rank ordinal of any uniform front is strictly below `ω₁`. -/
theorem IsUniformFront.lt_omega1 {α : Ordinal.{0}} {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsUniformFront α ℱ M) : α < Ordinal.omega.{0} 1 :=
  hℱ.rank_eq ▸ rank_lt_omega1 ℱ M

private lemma isProperInitSeg_insert_of_forall_lt {s : Finset ℕ} {n : ℕ} (h : ∀ a ∈ s, a < n) :
    IsProperInitSeg s (insert n s) :=
  ⟨⟨Finset.subset_insert n s, fun _ _ ha _ hab hb ↦ (Finset.mem_insert.mp ha).elim
    (fun heq ↦ False.elim ((h _ hb).asymm (heq ▸ hab))) id⟩,
    fun heq ↦ (h n (heq ▸ Finset.mem_insert_self n s)).false⟩

/-- Extensions of a uniform front at any node `s ∈ treeOf ℱ` form a uniform front of rank
`frontRank ℱ M s` on `tailAfter M s`. -/
theorem IsUniformFront.extensions {α : Ordinal.{0}} {ℱ : Set (Finset ℕ)} {M : Set ℕ}
    (hℱ : IsUniformFront α ℱ M) {s : Finset ℕ} (hs : s ∈ treeOf ℱ) :
    IsUniformFront (frontRank ℱ M s) (Combinatorics.extensions ℱ s) (tailAfter M s) := by
  have haux : ∀ k : ℕ, ∀ {α : Ordinal.{0}} {ℱ : Set (Finset ℕ)} {M : Set ℕ} {s : Finset ℕ},
      s.card = k → IsUniformFront α ℱ M → s ∈ treeOf ℱ →
      IsUniformFront (frontRank ℱ M s) (Combinatorics.extensions ℱ s) (tailAfter M s) := by
    intro k
    induction k with
    | zero =>
      intro α ℱ M s hcard hℱ hs
      obtain rfl := Finset.card_eq_zero.mp hcard
      rw [← rank_def, hℱ.rank_eq, extensions_zero, tailAfter_empty]
      exact hℱ
    | succ m ih =>
      intro α ℱ M s hcard hℱ hs
      have hs_ne : s.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos m)
      let n : ℕ := s.min' hs_ne
      let s' : Finset ℕ := s.erase n
      have hn_mem : n ∈ s := Finset.min'_mem s hs_ne
      have hnM : n ∈ M := hℱ.isFront.subset_of_mem_treeOf hs hn_mem
      have hα_ne : α ≠ 0 := by
        intro h0; subst h0
        obtain ⟨_, rfl⟩ := isUniformFront_zero.mp hℱ
        obtain ⟨t, ht, hst⟩ := hs
        rw [Set.mem_singleton_iff.mp ht] at hst
        exact hs_ne.ne_empty (isInitSeg_empty_right.mp hst)
      have h_n : ∃ αn : Ordinal.{0},
          IsUniformFront αn (Combinatorics.extensions ℱ {n}) (tailAbove M n) := by
        rcases Ordinal.zero_or_succ_or_isSuccLimit α with h0 | ⟨β, hβ⟩ | hlim
        · exact False.elim (hα_ne h0)
        · rw [← hβ] at hℱ
          exact ⟨β, (isUniformFront_succ.mp hℱ).2.2.2 n hnM⟩
        · obtain ⟨αn, _, h_unif⟩ := (isUniformFront_of_isSuccLimit hlim).mp hℱ |>.2.2.2.1 n hnM
          exact ⟨αn, h_unif⟩
      obtain ⟨αn, h_unif⟩ := h_n
      have hs'_card : s'.card = m := by
        rw [Finset.card_erase_of_mem hn_mem, hcard, Nat.add_sub_cancel]
      have hlt : SetLt {n} s' := fun a ha b hb ↦ by
        rw [Finset.mem_singleton.mp ha]
        have hb' := Finset.mem_erase.mp hb
        exact lt_of_le_of_ne (Finset.min'_le s b hb'.2) (Ne.symm hb'.1)
      have hs_eq : {n} ∪ s' = s := by rw [Finset.singleton_union, Finset.insert_erase hn_mem]
      have hs'_tree : s' ∈ treeOf (Combinatorics.extensions ℱ {n}) := by
        rw [treeOf_extensions, mem_extensions_iff_union]; exact ⟨hlt, hs_eq ▸ hs⟩
      have hn_tree : ({n} : Finset ℕ) ∈ treeOf ℱ := by
        refine isInitSeg_closed_treeOf hs ⟨Finset.singleton_subset_iff.mpr hn_mem, ?_⟩
        intro a b ha _ hab hb
        exact False.elim ((Finset.mem_singleton.mp hb ▸ hab).not_ge (Finset.min'_le s a ha))
      have hres := ih hs'_card h_unif hs'_tree
      have hrank_eq : frontRank (Combinatorics.extensions ℱ {n}) (tailAbove M n) s' =
          frontRank ℱ M s := by
        rw [← tailAfter_singleton M n, ← hℱ.isFront.frontRank_union_eq hn_tree hs'_tree, hs_eq]
      have hext_eq : Combinatorics.extensions (Combinatorics.extensions ℱ {n}) s' =
          Combinatorics.extensions ℱ s := by
        rw [extensions_extensions ℱ hlt, hs_eq]
      have htail_eq : tailAfter (tailAbove M n) s' = tailAfter M s := by
        rw [← tailAfter_singleton M n, tailAfter_union, hs_eq]
      rwa [hrank_eq, hext_eq, htail_eq] at hres
  exact haux s.card rfl hℱ hs

private lemma extensions_restrict_singleton {ℱ : Set (Finset ℕ)} {N : Set ℕ} {n : ℕ}
    (hn : n ∈ N) :
    extensions (Combinatorics.restrict ℱ N) {n} =
      Combinatorics.restrict (extensions ℱ {n}) (tailAbove N n) := by
  ext u
  rw [mem_extensions_iff_union, mem_restrict_iff, mem_restrict_iff, mem_extensions_iff_union]
  constructor
  · rintro ⟨hlt, huℱ, huN⟩
    refine ⟨⟨hlt, huℱ⟩, fun m hm ↦ ⟨huN (Finset.mem_union_right {n} hm),
      hlt n (Finset.mem_singleton_self n) m hm⟩⟩
  · rintro ⟨⟨hlt, huℱ⟩, hu_tail⟩
    refine ⟨hlt, huℱ, ?_⟩
    rw [Finset.coe_union, Finset.coe_singleton]
    exact Set.union_subset (Set.singleton_subset_iff.mpr hn) (hu_tail.trans (tailAbove_subset N n))

/-- Restrictions of a uniform front to any infinite subset `N ⊆ M` remain uniform fronts of the
same ordinal rank `α`. -/
theorem IsUniformFront.restrict {α : Ordinal.{0}} {ℱ : Set (Finset ℕ)} {M N : Set ℕ}
    (hℱ : IsUniformFront α ℱ M) (hNM : N ⊆ M) (hN : N.Infinite) :
    IsUniformFront α (Combinatorics.restrict ℱ N) N := by
  induction α using Ordinal.limitRecOn generalizing ℱ M N with
  | zero =>
    obtain ⟨_, rfl⟩ := isUniformFront_zero.mp hℱ
    refine isUniformFront_zero.mpr ⟨hN, ?_⟩
    exact restrict_eq_self_of_subset fun s hs ↦ by rw [Set.mem_singleton_iff.mp hs]; simp
  | add_one β ih =>
    obtain ⟨_, _, hempty, hext⟩ := isUniformFront_add_one.mp hℱ
    refine isUniformFront_add_one.mpr ⟨hN, fun _ hs ↦ hs.2, fun h0 ↦ hempty h0.1, fun n hnN ↦ ?_⟩
    rw [extensions_restrict_singleton hnN]
    exact ih (hext n (hNM hnN)) (tailAbove_mono hNM n) (tailAbove_infinite hN n)
  | limit α hα ih =>
    obtain ⟨_, _, hempty, hext, hmono, hsup⟩ := (isUniformFront_of_isSuccLimit hα).mp hℱ
    have h_unif : ∀ n ∈ N, IsUniformFront (rank (Combinatorics.extensions ℱ {n}) (tailAbove M n))
        (Combinatorics.extensions (Combinatorics.restrict ℱ N) {n}) (tailAbove N n) := by
      intro n hnN
      obtain ⟨αn, hlt, h_ext⟩ := hext n (hNM hnN)
      rw [h_ext.rank_eq, extensions_restrict_singleton hnN]
      exact ih αn hlt h_ext (tailAbove_mono hNM n) (tailAbove_infinite hN n)
    have hrank_eq : ∀ n ∈ N,
        rank (Combinatorics.extensions (Combinatorics.restrict ℱ N) {n}) (tailAbove N n) =
          rank (Combinatorics.extensions ℱ {n}) (tailAbove M n) :=
      fun n hnN ↦ (h_unif n hnN).rank_eq
    refine (isUniformFront_of_isSuccLimit hα).mpr ⟨hN, fun _ hs ↦ hs.2, fun h0 ↦ hempty h0.1,
      fun n hnN ↦ ?_, ?_, ?_⟩
    · obtain ⟨αn, hlt, h_ext⟩ := hext n (hNM hnN)
      exact ⟨αn, hlt, (h_ext.rank_eq ▸ h_unif n hnN)⟩
    · intro a ha b hb hab
      dsimp only
      rw [hrank_eq a ha, hrank_eq b hb]
      exact hmono (hNM ha) (hNM hb) hab
    · apply le_antisymm
      · rw [Ordinal.iSup_le_iff]
        rintro ⟨n, hnN⟩
        rw [hrank_eq n hnN, ← hsup]
        exact Ordinal.le_iSup
          (fun m : M ↦ rank (Combinatorics.extensions ℱ {m.1}) (tailAbove M m.1)) ⟨n, hNM hnN⟩
      · rw [← hsup, Ordinal.iSup_le_iff]
        rintro ⟨m, hmM⟩
        obtain ⟨n, hnN, hmn⟩ := (hN.sdiff (Set.finite_Iic m)).nonempty
        have hlt_mn : m < n := not_le.mp hmn
        have hlt_rk : rank (Combinatorics.extensions ℱ {m}) (tailAbove M m) <
            rank (Combinatorics.extensions ℱ {n}) (tailAbove M n) :=
          hmono hmM (hNM hnN) hlt_mn
        rw [← hrank_eq n hnN] at hlt_rk
        exact hlt_rk.le.trans (Ordinal.le_iSup
          (fun k : N ↦ rank (Combinatorics.extensions (Combinatorics.restrict ℱ N) {k.1})
            (tailAbove N k.1)) ⟨n, hnN⟩)

end UniformFront

/-! ### 2. Uniform Barriers and Finite-Size Uniform Barriers -/

section UniformBarrier

/-- A family `ℬ : Set (Finset ℕ)` is a **uniform barrier** of rank `α : Ordinal.{0}` on
`M : Set ℕ` if it is a Sperner uniform front of rank `α` on `M`. -/
def IsUniformBarrier (α : Ordinal.{0}) (ℬ : Set (Finset ℕ)) (M : Set ℕ) : Prop :=
  IsUniformFront α ℬ M ∧ IsSperner ℬ

lemma isUniformBarrier_def (α : Ordinal.{0}) (ℬ : Set (Finset ℕ)) (M : Set ℕ) :
    IsUniformBarrier α ℬ M = (IsUniformFront α ℬ M ∧ IsSperner ℬ) := rfl

@[simp, grind =] lemma isUniformBarrier_iff {α : Ordinal.{0}} {ℬ : Set (Finset ℕ)} {M : Set ℕ} :
    IsUniformBarrier α ℬ M ↔ IsUniformFront α ℬ M ∧ IsSperner ℬ := Iff.rfl

lemma IsUniformBarrier.isUniformFront {α : Ordinal.{0}} {ℬ : Set (Finset ℕ)} {M : Set ℕ}
    (hℬ : IsUniformBarrier α ℬ M) : IsUniformFront α ℬ M := hℬ.1

lemma IsUniformBarrier.isSperner {α : Ordinal.{0}} {ℬ : Set (Finset ℕ)} {M : Set ℕ}
    (hℬ : IsUniformBarrier α ℬ M) : IsSperner ℬ := hℬ.2

lemma IsUniformBarrier.isFront {α : Ordinal.{0}} {ℬ : Set (Finset ℕ)} {M : Set ℕ}
    (hℬ : IsUniformBarrier α ℬ M) : IsFront ℬ M := hℬ.isUniformFront.isFront

lemma IsUniformBarrier.isBarrier {α : Ordinal.{0}} {ℬ : Set (Finset ℕ)} {M : Set ℕ}
    (hℬ : IsUniformBarrier α ℬ M) : IsBarrier ℬ M := ⟨hℬ.isFront, hℬ.isSperner⟩

lemma IsUniformBarrier.infinite {α : Ordinal.{0}} {ℬ : Set (Finset ℕ)} {M : Set ℕ}
    (hℬ : IsUniformBarrier α ℬ M) : M.Infinite := hℬ.isUniformFront.infinite

/-- Every uniform barrier of ordinal index `α` on `M` has ordinal rank `α`. -/
theorem IsUniformBarrier.rank_eq {α : Ordinal.{0}} {ℬ : Set (Finset ℕ)} {M : Set ℕ}
    (hℬ : IsUniformBarrier α ℬ M) : rank ℬ M = α := hℬ.isUniformFront.rank_eq

/-- Extensions of a uniform barrier at `s ∈ treeOf ℬ` form a uniform barrier of rank
`frontRank ℬ M s` on `tailAfter M s`. -/
theorem IsUniformBarrier.extensions {α : Ordinal.{0}} {ℬ : Set (Finset ℕ)} {M : Set ℕ}
    (hℬ : IsUniformBarrier α ℬ M) {s : Finset ℕ} (hs : s ∈ treeOf ℬ) :
    IsUniformBarrier (frontRank ℬ M s) (Combinatorics.extensions ℬ s) (tailAfter M s) :=
  ⟨hℬ.isUniformFront.extensions hs, hℬ.isSperner.extensions s⟩

/-- Restrictions of a uniform barrier to an infinite subset `N ⊆ M` remain uniform barriers of the
same rank `α`. -/
theorem IsUniformBarrier.restrict {α : Ordinal.{0}} {ℬ : Set (Finset ℕ)} {M N : Set ℕ}
    (hℬ : IsUniformBarrier α ℬ M) (hNM : N ⊆ M) (hN : N.Infinite) :
    IsUniformBarrier α (Combinatorics.restrict ℬ N) N :=
  ⟨hℬ.isUniformFront.restrict hNM hN, hℬ.isSperner.restrict N⟩

private lemma extensions_uniformBarrier_singleton {M : Set ℕ} {a n : ℕ} (ha : a ∈ M) :
    extensions (uniformBarrier M (n + 1)) {a} = uniformBarrier (tailAbove M a) n := by
  ext u
  rw [mem_extensions_iff_union, mem_uniformBarrier_iff, mem_uniformBarrier_iff]
  constructor
  · rintro ⟨hlt, huM, hcard⟩
    have ha_not : a ∉ u := fun h ↦ (hlt a (Finset.mem_singleton_self a) a h).false
    rw [Finset.singleton_union, Finset.card_insert_of_notMem ha_not] at hcard
    refine ⟨fun x hx ↦ ⟨huM (Finset.mem_union_right {a} hx),
      hlt a (Finset.mem_singleton_self a) x hx⟩, Nat.succ.inj hcard⟩
  · rintro ⟨hu_tail, hcard⟩
    have hlt : SetLt {a} u := fun x hx y hy ↦ by
      rw [Finset.mem_singleton.mp hx]; exact (mem_tailAbove_iff.mp (hu_tail hy)).2
    have ha_not : a ∉ u := fun h ↦ (hlt a (Finset.mem_singleton_self a) a h).false
    refine ⟨hlt, ?_, ?_⟩
    · rw [Finset.coe_union, Finset.coe_singleton]
      exact Set.union_subset (Set.singleton_subset_iff.mpr ha)
        (hu_tail.trans (tailAbove_subset M a))
    · rw [Finset.singleton_union, Finset.card_insert_of_notMem ha_not, hcard]

/-- Every finite-size uniform barrier `uniformBarrier M n` on an infinite `M ⊆ ℕ` is a uniform
barrier of rank `n`. -/
theorem isUniformBarrier_uniformBarrier {M : Set ℕ} (hM : M.Infinite) (n : ℕ) :
    IsUniformBarrier (n : Ordinal.{0}) (uniformBarrier M n) M := by
  refine ⟨?_, isSperner_uniformBarrier M n⟩
  induction n generalizing M with
  | zero =>
    rw [Nat.cast_zero, isUniformFront_zero, uniformBarrier_zero]
    exact ⟨hM, rfl⟩
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, isUniformFront_add_one]
    refine ⟨hM, fun _ hs ↦ (mem_uniformBarrier_iff.mp hs).1, ?_, fun a ha ↦ ?_⟩
    · intro h0
      have hcard := (mem_uniformBarrier_iff.mp h0).2
      rw [Finset.card_empty] at hcard
      exact Nat.succ_ne_zero k hcard.symm
    · rw [extensions_uniformBarrier_singleton ha]
      exact ih (tailAbove_infinite hM a)

end UniformBarrier

/-! ### 3. The Schreier Barrier -/

section SchreierBarrier

/-- The **Schreier barrier** `{s : Finset ℕ | s.Nonempty ∧ min s + 1 = s.card}` on `ℕ`. -/
def schreierBarrier : Set (Finset ℕ) :=
  {s : Finset ℕ | ∃ n, n ∈ s ∧ (∀ m ∈ s, n ≤ m) ∧ n + 1 = s.card}

lemma schreierBarrier_def :
    schreierBarrier = {s : Finset ℕ | ∃ n, n ∈ s ∧ (∀ m ∈ s, n ≤ m) ∧ n + 1 = s.card} := rfl

@[simp, grind =] lemma mem_schreierBarrier_iff {s : Finset ℕ} :
    s ∈ schreierBarrier ↔ ∃ n, n ∈ s ∧ (∀ m ∈ s, n ≤ m) ∧ n + 1 = s.card := Iff.rfl

/-- Extending `schreierBarrier` past a singleton `{n}` yields `uniformBarrier (tailAbove univ n) n`.
-/
theorem extensions_schreierBarrier_singleton (n : ℕ) :
    extensions schreierBarrier {n} = uniformBarrier (tailAbove Set.univ n) n := by
  ext u
  rw [mem_extensions_iff_union, mem_schreierBarrier_iff, mem_uniformBarrier_iff]
  constructor
  · rintro ⟨hlt, k, hk_mem, hk_le, hk_card⟩
    have hkn : k = n := le_antisymm
      (hk_le n (Finset.mem_union_left u (Finset.mem_singleton_self n)))
      ((Finset.mem_union.mp hk_mem).elim (fun h ↦ (Finset.mem_singleton.mp h).ge) fun hu ↦
        (hlt n (Finset.mem_singleton_self n) k hu).le)
    rw [hkn] at hk_le hk_card
    have hn_not : n ∉ u := fun h ↦ (hlt n (Finset.mem_singleton_self n) n h).false
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hn_not] at hk_card
    exact ⟨fun m hm ↦ ⟨trivial, hlt n (Finset.mem_singleton_self n) m hm⟩,
      (Nat.succ.inj hk_card).symm⟩
  · rintro ⟨hu_tail, hucard⟩
    have hlt : SetLt {n} u := fun x hx y hy ↦ by
      rw [Finset.mem_singleton.mp hx]; exact (mem_tailAbove_iff.mp (hu_tail hy)).2
    have hn_not : n ∉ u := fun h ↦ (hlt n (Finset.mem_singleton_self n) n h).false
    refine ⟨hlt, n, Finset.mem_union_left u (Finset.mem_singleton_self n), fun m hm ↦ ?_, ?_⟩
    · exact (Finset.mem_union.mp hm).elim (fun h ↦ (Finset.mem_singleton.mp h).ge)
        fun hmu ↦ (hlt n (Finset.mem_singleton_self n) m hmu).le
    · rw [Finset.singleton_union, Finset.card_insert_of_notMem hn_not, hucard]

/-- `schreierBarrier` is Sperner. -/
theorem isSperner_schreierBarrier : IsSperner schreierBarrier := by
  rintro s t ⟨ns, hns, hns_le, hns_card⟩ ⟨nt, hnt, hnt_le, hnt_card⟩ hst
  have hle1 : nt ≤ ns := hnt_le ns (hst hns)
  have hle2 : ns + 1 ≤ nt + 1 := hns_card.symm ▸ hnt_card.symm ▸ Finset.card_le_card hst
  have heq_card : t.card ≤ s.card := by rw [← hns_card, ← hnt_card]; omega
  exact Finset.eq_of_subset_of_card_le hst heq_card

/-- `schreierBarrier` is a uniform barrier of rank `ω` (`Ordinal.omega0`) on `Set.univ`. -/
theorem isUniformBarrier_schreierBarrier :
    IsUniformBarrier Ordinal.omega0 schreierBarrier Set.univ := by
  refine ⟨(isUniformFront_of_isSuccLimit Ordinal.isSuccLimit_omega0).mpr ?_,
    isSperner_schreierBarrier⟩
  have h_ext : ∀ n : ℕ, IsUniformFront (n : Ordinal.{0})
      (extensions schreierBarrier {n}) (tailAbove Set.univ n) := fun n ↦ by
    rw [extensions_schreierBarrier_singleton n]
    exact (isUniformBarrier_uniformBarrier
      (tailAbove_infinite Set.infinite_univ n) n).isUniformFront
  have h_rk : ∀ n : ℕ, rank (extensions schreierBarrier {n}) (tailAbove Set.univ n) = n :=
    fun n ↦ (h_ext n).rank_eq
  refine ⟨Set.infinite_univ, fun _ _ ↦ Set.subset_univ _, fun ⟨_, hn, _⟩ ↦ Finset.notMem_empty _ hn,
    fun n _ ↦ ⟨n, Ordinal.natCast_lt_omega0 n, h_ext n⟩, ?_, ?_⟩
  · intro a _ b _ hab
    dsimp only
    rw [h_rk a, h_rk b]
    exact Nat.cast_lt.mpr hab
  · simp_rw [h_rk]
    apply le_antisymm
    · exact Ordinal.iSup_le fun n ↦ (Ordinal.natCast_lt_omega0 n.1).le
    · rw [← Ordinal.iSup_natCast]
      exact Ordinal.iSup_le fun n ↦
        Ordinal.le_iSup (fun m : (Set.univ : Set ℕ) ↦ (m.1 : Ordinal.{0})) ⟨n, trivial⟩

/-- `schreierBarrier` is a barrier on `Set.univ`. -/
theorem isBarrier_schreierBarrier : IsBarrier schreierBarrier Set.univ :=
  isUniformBarrier_schreierBarrier.isBarrier

/-- The ordinal rank of `schreierBarrier` on `Set.univ` is `ω` (`Ordinal.omega0`). -/
theorem rank_schreierBarrier : rank schreierBarrier Set.univ = Ordinal.omega0 :=
  isUniformBarrier_schreierBarrier.rank_eq

end SchreierBarrier

end Combinatorics
