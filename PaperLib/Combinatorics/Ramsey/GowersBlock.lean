module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
# Gowers' $\mathrm{FIN}_k$ Block Spaces and Partial Subsemigroups

This module defines the canonical structures and operations for Gowers' $\mathrm{FIN}_k$ Ramsey
spaces (Gowers 1992; Todorčević 2010):

1. **Subblocks (`Combinatorics.SubBlock`) and blocks (`Combinatorics.FinBlock`)**: finitely
   supported maps `ℕ →₀ ℕ` bounded by `k : ℕ`, and blocks attaining `k > 0`, equipped with the
   tetris operation $T(p)(n) = \max(p(n) - 1, 0)$, support ordering `BlockLt`
   ($\max \mathrm{supp}(p) < \min \mathrm{supp}(q)$), partial disjoint addition, and pointwise
   supremum $p \sqcup q$.
2. **Finite and infinite block sequences (`Combinatorics.FinBlockSeq`, `Combinatorics.BlockSeq`)**:
   strictly support-ordered block sequences $\mathrm{FIN}_k^{[N]}$ and $\mathrm{FIN}_k^{[\infty]}$,
   tails $P / n$, generated partial subsemigroups $\langle P \rangle$ and subblock spans
   $\langle P \rangle^*$, unique representation of elements in $\langle P \rangle$, and subsequence
   preorder $Q \le P$.
3. **Relativization morphisms**: the canonical block-sequence homomorphism $\Phi_P$ mapping
   $\mathrm{FIN}_k$ into $\langle P \rangle$ while preserving `BlockLt`, $\sqcup$, and $T$.

## Main declarations

- `Combinatorics.SubBlock`, `Combinatorics.SubBlock.support`, `Combinatorics.SubBlock.tetris`,
  `Combinatorics.SubBlock.disjointAdd`, `Combinatorics.SubBlock.BlockLt`,
  `Combinatorics.SubBlock.maxVal`, `Combinatorics.SubBlock.toFinBlock`
- `Combinatorics.FinBlock`, `Combinatorics.FinBlock.support`, `Combinatorics.FinBlock.disjointAdd`,
  `Combinatorics.FinBlock.tetris`, `Combinatorics.FinBlock.BlockLt`,
  `Combinatorics.FinBlock.singleton`, `Combinatorics.exists_tetris_iterate_eq_of_subBlock`
- `Combinatorics.FinBlockSeq`, `Combinatorics.FinBlockSeq.ofSucc`, `Combinatorics.FinBlockSeq.comb`,
  `Combinatorics.FinBlockSeq.span`, `Combinatorics.FinBlockSeq.subSpan`,
  `Combinatorics.FinBlockSeq.comb_injOn`,
  `Combinatorics.FinBlockSeq.mem_span_iff_exists_strictMono`
- `Combinatorics.BlockSeq`, `Combinatorics.BlockSeq.ofSucc`, `Combinatorics.BlockSeq.singletonSeq`,
  `Combinatorics.BlockSeq.take`, `Combinatorics.BlockSeq.tail`, `Combinatorics.BlockSeq.span`,
  `Combinatorics.BlockSeq.subSpan`, `Combinatorics.BlockSeq.IsSubseq`,
  `Combinatorics.BlockSeq.IsSubseq.span_subset`, `Combinatorics.BlockSeq.IsSubseq.trans`,
  `Combinatorics.BlockSeq.pullbackSubBlock`, `Combinatorics.BlockSeq.pullbackFinBlock`,
  `Combinatorics.BlockSeq.pullbackSeq`, `Combinatorics.BlockSeq.pullbackSeq_isSubseq`,
  `Combinatorics.BlockSeq.span_pullbackSeq_subset`
-/

namespace Combinatorics

section CoreStructures

@[expose] public section

/-- A subblock of height at most `k : ℕ`: a finitely supported function `ℕ →₀ ℕ` taking values in
`{0, ..., k}`. -/
structure SubBlock (k : ℕ) where
  /-- Underlying finitely supported function `ℕ →₀ ℕ`. -/
  toFinsupp : ℕ →₀ ℕ
  /-- Every coordinate value is bounded above by `k`. -/
  le_top : ∀ n : ℕ, toFinsupp n ≤ k

/-- An element of Gowers' block space $\mathrm{FIN}_k$ ($k \ge 1$): a subblock bounded by `k` that
attains the top value `k > 0`. -/
structure FinBlock (k : ℕ) where
  /-- Underlying subblock. -/
  toSubBlock : SubBlock k
  /-- The top value is positive (`k ≥ 1`). -/
  pos : 0 < k
  /-- The top value `k` is attained at some coordinate. -/
  exists_eq : ∃ n : ℕ, toSubBlock.toFinsupp n = k

/-- Support order `BlockLt p q` on `SubBlock k`: every coordinate in `p.toFinsupp.support` is
strictly less than every coordinate in `q.toFinsupp.support`. -/
def SubBlock.BlockLt {k : ℕ} (p q : SubBlock k) : Prop :=
  ∀ a ∈ p.toFinsupp.support, ∀ b ∈ q.toFinsupp.support, a < b

/-- Support order `BlockLt p q` on `FinBlock k`
($\max \mathrm{supp}(p) < \min \mathrm{supp}(q)$). -/
def FinBlock.BlockLt {k : ℕ} (p q : FinBlock k) : Prop :=
  p.toSubBlock.BlockLt q.toSubBlock

/-- A finite block sequence $P = (p_0, \dots, p_{N-1}) \in \mathrm{FIN}_k^{[N]}$. -/
structure FinBlockSeq (k N : ℕ) where
  /-- Underlying tuple of blocks. -/
  seq : Fin N → FinBlock k
  /-- Strict support order $p_i < p_j$ for $i < j$. -/
  strictMono_support : ∀ ⦃i j : Fin N⦄, i < j → (seq i).BlockLt (seq j)

/-- An infinite block sequence $P = (p_n)_{n < \omega} \in \mathrm{FIN}_k^{[\infty]}$. -/
structure BlockSeq (k : ℕ) where
  /-- Underlying infinite sequence of blocks. -/
  seq : ℕ → FinBlock k
  /-- Strict support order $p_i < p_j$ for $i < j$. -/
  strictMono_support : ∀ ⦃i j : ℕ⦄, i < j → (seq i).BlockLt (seq j)

instance SubBlock.instFunLike {k : ℕ} : FunLike (SubBlock k) ℕ ℕ where
  coe p := p.toFinsupp
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by congr 1; exact DFunLike.coe_injective h

instance FinBlock.instFunLike {k : ℕ} : FunLike (FinBlock k) ℕ ℕ where
  coe p := p.toSubBlock
  coe_injective
    | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by congr 1; exact DFunLike.coe_injective h

instance FinBlockSeq.instCoeFun {k N : ℕ} :
    CoeFun (FinBlockSeq k N) (fun _ ↦ Fin N → FinBlock k) := ⟨FinBlockSeq.seq⟩

instance BlockSeq.instCoeFun {k : ℕ} :
    CoeFun (BlockSeq k) (fun _ ↦ ℕ → FinBlock k) := ⟨BlockSeq.seq⟩

@[ext]
lemma SubBlock.ext {k : ℕ} {p q : SubBlock k} (h : ∀ n : ℕ, p n = q n) : p = q :=
  DFunLike.ext p q h

@[ext]
lemma FinBlock.ext {k : ℕ} {p q : FinBlock k} (h : ∀ n : ℕ, p n = q n) : p = q :=
  DFunLike.ext p q h

@[ext]
lemma FinBlockSeq.ext {k N : ℕ} {P Q : FinBlockSeq k N} (h : ∀ i : Fin N, P i = Q i) : P = Q := by
  cases P; cases Q; congr 1; exact funext h

@[ext]
lemma BlockSeq.ext {k : ℕ} {P Q : BlockSeq k} (h : ∀ n : ℕ, P n = Q n) : P = Q := by
  cases P; cases Q; congr 1; exact funext h

end

end CoreStructures

public section

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (x : ℕ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-! ### 1. Subblocks `SubBlock k` -/

namespace SubBlock

variable {k : ℕ}

lemma coe_eq (p : SubBlock k) : (p : ℕ → ℕ) = p.toFinsupp := by rfl

@[simp, grind =]
lemma toFinsupp_apply (p : SubBlock k) (n : ℕ) : p.toFinsupp n = p n := by rfl

lemma toFinsupp_injective : Function.Injective (toFinsupp : SubBlock k → ℕ →₀ ℕ) :=
  fun _ _ h ↦ SubBlock.ext fun n ↦ congrArg (fun f ↦ f n) h

@[simp]
lemma toFinsupp_inj {p q : SubBlock k} : p.toFinsupp = q.toFinsupp ↔ p = q :=
  toFinsupp_injective.eq_iff

/-- Decidable equality on `SubBlock k`. -/
noncomputable instance instDecidableEq : DecidableEq (SubBlock k) :=
  fun p q ↦ decidable_of_iff (p.toFinsupp = q.toFinsupp) toFinsupp_inj

/-- The finite support `{n : ℕ | p n ≠ 0}` of a subblock `p : SubBlock k`. -/
def support (p : SubBlock k) : Finset ℕ := p.toFinsupp.support

lemma support_def (p : SubBlock k) : p.support = p.toFinsupp.support := by rfl

@[simp, grind =]
lemma mem_support_iff {p : SubBlock k} {n : ℕ} : n ∈ p.support ↔ p n ≠ 0 :=
  Finsupp.mem_support_iff

lemma apply_le (p : SubBlock k) (n : ℕ) : p n ≤ k := p.le_top n

/-- The zero subblock `0 : SubBlock k`. -/
instance instZero : Zero (SubBlock k) := ⟨⟨0, fun _ ↦ Nat.zero_le k⟩⟩

@[simp] lemma toFinsupp_zero : (0 : SubBlock k).toFinsupp = 0 := by rfl

@[simp, grind =] lemma zero_apply (n : ℕ) : (0 : SubBlock k) n = 0 := by rfl

@[simp, grind =] lemma support_zero : (0 : SubBlock k).support = ∅ := Finsupp.support_zero

@[simp]
lemma support_eq_empty_iff {p : SubBlock k} : p.support = ∅ ↔ p = 0 := by
  simp [support_def, ← toFinsupp_inj]

lemma support_nonempty_iff {p : SubBlock k} : p.support.Nonempty ↔ p ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, support_eq_empty_iff]

/-- Pointwise maximum $p \sqcup q$ of two subblocks in `SubBlock k`. -/
noncomputable instance instMax : Max (SubBlock k) :=
  ⟨fun p q ↦ ⟨p.toFinsupp ⊔ q.toFinsupp, fun n ↦ max_le (p.le_top n) (q.le_top n)⟩⟩

@[simp]
lemma toFinsupp_max (p q : SubBlock k) : (p ⊔ q).toFinsupp = p.toFinsupp ⊔ q.toFinsupp := by rfl

@[simp, grind =]
lemma max_apply (p q : SubBlock k) (n : ℕ) : (p ⊔ q) n = max (p n) (q n) := by rfl

@[simp, grind =]
lemma support_max (p q : SubBlock k) : (p ⊔ q).support = p.support ∪ q.support := by
  classical exact Finsupp.support_sup p.toFinsupp q.toFinsupp

lemma max_comm (p q : SubBlock k) : p ⊔ q = q ⊔ p := by ext n; simp [Nat.max_comm]

lemma max_assoc (p q r : SubBlock k) : (p ⊔ q) ⊔ r = p ⊔ (q ⊔ r) := by ext n; simp [Nat.max_assoc]

lemma max_idem (p : SubBlock k) : p ⊔ p = p := by ext n; simp

@[simp] lemma zero_max (p : SubBlock k) : 0 ⊔ p = p := by ext n; simp

@[simp] lemma max_zero (p : SubBlock k) : p ⊔ 0 = p := by ext n; simp

/-- The tetris operation $T(p)(n) = \max(p(n) - 1, 0)$ on `SubBlock k`. -/
noncomputable def tetris (p : SubBlock k) : SubBlock k :=
  ⟨p.toFinsupp.mapRange (· - 1) rfl, fun n ↦ le_trans (Nat.sub_le (p n) 1) (p.le_top n)⟩

lemma tetris_def (p : SubBlock k) :
    p.tetris = ⟨p.toFinsupp.mapRange (· - 1) rfl,
      fun n ↦ le_trans (Nat.sub_le (p n) 1) (p.le_top n)⟩ := by rfl

@[simp, grind =]
lemma tetris_apply (p : SubBlock k) (n : ℕ) : p.tetris n = p n - 1 := by rfl

@[simp, grind =]
lemma tetris_iterate_apply (p : SubBlock k) (i n : ℕ) : (tetris^[i] p) n = p n - i := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ih, tetris_apply]; omega

@[simp] lemma tetris_zero : tetris (0 : SubBlock k) = 0 := by ext n; simp

@[simp] lemma tetris_iterate_zero (i : ℕ) : tetris^[i] (0 : SubBlock k) = 0 := by ext n; simp

lemma tetris_iterate_eq_zero_of_le {p : SubBlock k} {i : ℕ} (hi : k ≤ i) :
    tetris^[i] p = 0 := by
  ext n; have := p.apply_le n; simp; omega

@[simp] lemma tetris_max (p q : SubBlock k) : (p ⊔ q).tetris = p.tetris ⊔ q.tetris := by
  ext n; simp; omega

@[simp]
lemma tetris_iterate_max (p q : SubBlock k) (i : ℕ) :
    tetris^[i] (p ⊔ q) = tetris^[i] p ⊔ tetris^[i] q := by
  ext n; simp; omega

lemma support_tetris_subset (p : SubBlock k) : p.tetris.support ⊆ p.support := by
  intro n hn; simp only [mem_support_iff, tetris_apply] at hn ⊢; omega

lemma support_tetris_iterate_subset (p : SubBlock k) (i : ℕ) :
    (tetris^[i] p).support ⊆ p.support := by
  intro n hn; simp only [mem_support_iff, tetris_iterate_apply] at hn ⊢; omega

/-- Partial disjoint addition on `SubBlock k` when `Disjoint p.support q.support`. -/
noncomputable def disjointAdd (p q : SubBlock k) (h : Disjoint p.support q.support) : SubBlock k :=
  ⟨p.toFinsupp + q.toFinsupp, fun n ↦ by
    by_cases hp : n ∈ p.support
    · have hq := Finset.disjoint_left.mp h hp
      rw [mem_support_iff, not_not] at hq
      simpa [hq] using p.le_top n
    · rw [mem_support_iff, not_not] at hp
      simpa [hp] using q.le_top n⟩

lemma disjointAdd_eq_max {p q : SubBlock k} (h : Disjoint p.support q.support) :
    disjointAdd p q h = p ⊔ q := by
  ext n; change p n + q n = max (p n) (q n)
  by_cases hp : n ∈ p.support
  · have hq := Finset.disjoint_left.mp h hp
    rw [mem_support_iff, not_not] at hq; simp [hq]
  · rw [mem_support_iff, not_not] at hp; simp [hp]

lemma disjointAdd_apply {p q : SubBlock k} (h : Disjoint p.support q.support) (n : ℕ) :
    disjointAdd p q h n = if n ∈ p.support then p n else if n ∈ q.support then q n else 0 := by
  rw [disjointAdd_eq_max, max_apply]
  by_cases hp : n ∈ p.support
  · have hq := Finset.disjoint_left.mp h hp
    rw [mem_support_iff, not_not] at hq; simp [hp, hq]
  · rw [mem_support_iff, not_not] at hp
    by_cases hq : n ∈ q.support <;> simp_all [mem_support_iff]

lemma blockLt_def (p q : SubBlock k) :
    p.BlockLt q = (∀ a ∈ p.support, ∀ b ∈ q.support, a < b) := by rfl

@[simp, grind =]
theorem blockLt_iff {p q : SubBlock k} :
    p.BlockLt q ↔ ∀ a ∈ p.support, ∀ b ∈ q.support, a < b := by rfl

lemma BlockLt.disjoint {p q : SubBlock k} (h : p.BlockLt q) : Disjoint p.support q.support :=
  Finset.disjoint_left.mpr fun a hap haq ↦ Nat.lt_irrefl a (h a hap a haq)

lemma blockLt_zero_left (q : SubBlock k) : (0 : SubBlock k).BlockLt q :=
  fun _ ha ↦ by simp at ha

lemma blockLt_zero_right (p : SubBlock k) : p.BlockLt 0 :=
  fun _ _ _ hb ↦ by simp at hb

lemma BlockLt.iff_max'_lt_min' {p q : SubBlock k} (hp : p.support.Nonempty)
    (hq : q.support.Nonempty) :
    p.BlockLt q ↔ p.support.max' hp < q.support.min' hq := by
  rw [blockLt_iff]
  refine ⟨fun h ↦ h _ (Finset.max'_mem _ hp) _ (Finset.min'_mem _ hq), fun h a ha b hb ↦ ?_⟩
  exact (p.support.le_max' a ha).trans_lt (h.trans_le (q.support.min'_le b hb))

lemma BlockLt.mono_support {p p' q q' : SubBlock k} (hp : p'.support ⊆ p.support)
    (hq : q'.support ⊆ q.support) (h : p.BlockLt q) : p'.BlockLt q' :=
  fun a ha b hb ↦ h a (hp ha) b (hq hb)

lemma BlockLt.tetris_left {p q : SubBlock k} (h : p.BlockLt q) : p.tetris.BlockLt q :=
  h.mono_support p.support_tetris_subset Finset.Subset.rfl

lemma BlockLt.tetris_right {p q : SubBlock k} (h : p.BlockLt q) : p.BlockLt q.tetris :=
  h.mono_support Finset.Subset.rfl q.support_tetris_subset

lemma BlockLt.tetris_iterate_left {p q : SubBlock k} (h : p.BlockLt q) (i : ℕ) :
    (tetris^[i] p).BlockLt q :=
  h.mono_support (p.support_tetris_iterate_subset i) Finset.Subset.rfl

lemma BlockLt.tetris_iterate_right {p q : SubBlock k} (h : p.BlockLt q) (i : ℕ) :
    p.BlockLt (tetris^[i] q) :=
  h.mono_support Finset.Subset.rfl (q.support_tetris_iterate_subset i)

lemma BlockLt.max_left {p₁ p₂ q : SubBlock k} (h₁ : p₁.BlockLt q) (h₂ : p₂.BlockLt q) :
    (p₁ ⊔ p₂).BlockLt q := by
  rw [blockLt_iff] at h₁ h₂ ⊢; intro a ha b hb
  rw [support_max, Finset.mem_union] at ha
  exact ha.elim (fun h ↦ h₁ a h b hb) (fun h ↦ h₂ a h b hb)

lemma BlockLt.max_right {p q₁ q₂ : SubBlock k} (h₁ : p.BlockLt q₁) (h₂ : p.BlockLt q₂) :
    p.BlockLt (q₁ ⊔ q₂) := by
  rw [blockLt_iff] at h₁ h₂ ⊢; intro a ha b hb
  rw [support_max, Finset.mem_union] at hb
  exact hb.elim (fun h ↦ h₁ a ha b h) (fun h ↦ h₂ a ha b h)

lemma BlockLt.trans_of_ne_zero {p q r : SubBlock k} (hq : q ≠ 0)
    (hpq : p.BlockLt q) (hqr : q.BlockLt r) : p.BlockLt r := by
  rw [blockLt_iff] at hpq hqr ⊢; intro a ha c hc
  obtain ⟨b, hb⟩ := support_nonempty_iff.mpr hq
  exact (hpq a ha b hb).trans (hqr b hb c hc)

/-- Maximum coordinate value attained by a subblock `p : SubBlock k`. -/
def maxVal (p : SubBlock k) : ℕ := p.support.sup p

lemma maxVal_def (p : SubBlock k) : p.maxVal = p.support.sup p := by rfl

lemma apply_le_maxVal (p : SubBlock k) (n : ℕ) : p n ≤ p.maxVal := by
  rw [maxVal_def]
  by_cases hn : n ∈ p.support
  · exact Finset.le_sup hn
  · rw [mem_support_iff, not_not] at hn; simp [hn]

lemma maxVal_le (p : SubBlock k) : p.maxVal ≤ k := by
  rw [maxVal_def]; exact Finset.sup_le fun n _ ↦ p.le_top n

@[simp] lemma maxVal_zero : (0 : SubBlock k).maxVal = 0 := by simp [maxVal_def]

lemma exists_apply_eq_maxVal {p : SubBlock k} (hp : p ≠ 0) : ∃ n, p n = p.maxVal := by
  obtain ⟨m, hm⟩ := support_nonempty_iff.mpr hp
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup p.support ⟨m, hm⟩ p
  exact ⟨n, hn.symm⟩

lemma maxVal_pos_iff {p : SubBlock k} : 0 < p.maxVal ↔ p ≠ 0 := by
  refine ⟨fun h hp ↦ by subst hp; simp at h, fun hp ↦ ?_⟩
  obtain ⟨n, hn⟩ := support_nonempty_iff.mpr hp; rw [mem_support_iff] at hn
  exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hn) (p.apply_le_maxVal n)

lemma maxVal_eq_zero_iff {p : SubBlock k} : p.maxVal = 0 ↔ p = 0 := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← Nat.pos_iff_ne_zero]; exact maxVal_pos_iff

@[simp]
lemma maxVal_max (p q : SubBlock k) : (p ⊔ q).maxVal = max p.maxVal q.maxVal := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [maxVal_def]
    exact Finset.sup_le fun n _ ↦ by
      rw [max_apply]
      exact max_le (le_trans (p.apply_le_maxVal n) (le_max_left _ _))
        (le_trans (q.apply_le_maxVal n) (le_max_right _ _))
  · by_cases hp : p = 0
    · subst hp; simp
    · obtain ⟨n, hn⟩ := p.exists_apply_eq_maxVal hp
      calc p.maxVal = p n := hn.symm
        _ ≤ (p ⊔ q) n := by simp
        _ ≤ (p ⊔ q).maxVal := (p ⊔ q).apply_le_maxVal n
  · by_cases hq : q = 0
    · subst hq; simp
    · obtain ⟨n, hn⟩ := q.exists_apply_eq_maxVal hq
      calc q.maxVal = q n := hn.symm
        _ ≤ (p ⊔ q) n := by simp
        _ ≤ (p ⊔ q).maxVal := (p ⊔ q).apply_le_maxVal n

@[simp]
lemma maxVal_tetris (p : SubBlock k) : p.tetris.maxVal = p.maxVal - 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxVal_def]
    exact Finset.sup_le fun n _ ↦ by
      rw [tetris_apply]; exact Nat.sub_le_sub_right (p.apply_le_maxVal n) 1
  · by_cases hp : p = 0
    · subst hp; simp
    · obtain ⟨n, hn⟩ := p.exists_apply_eq_maxVal hp
      calc p.maxVal - 1 = p n - 1 := by rw [hn]
        _ = p.tetris n := rfl
        _ ≤ p.tetris.maxVal := p.tetris.apply_le_maxVal n

@[simp]
lemma maxVal_tetris_iterate (p : SubBlock k) (i : ℕ) :
    (tetris^[i] p).maxVal = p.maxVal - i := by
  induction i generalizing p with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih, maxVal_tetris]; omega

/-- View a subblock attaining `k > 0` as a block in `FinBlock k`. -/
def toFinBlock (s : SubBlock k) (hk : 0 < k) (hs : s.maxVal = k) : FinBlock k :=
  ⟨s, hk, by
    have hpos : 0 < s.maxVal := hs.symm ▸ hk
    obtain ⟨n, hn⟩ := s.exists_apply_eq_maxVal (maxVal_pos_iff.mp hpos)
    exact ⟨n, by simpa [hs] using hn⟩⟩

end SubBlock

/-! ### 2. Blocks `FinBlock k` ($\mathrm{FIN}_k$) -/

namespace FinBlock

variable {k : ℕ}

lemma coe_eq (p : FinBlock k) : (p : ℕ → ℕ) = p.toSubBlock := by rfl

@[simp, grind =] lemma toSubBlock_apply (p : FinBlock k) (n : ℕ) : p.toSubBlock n = p n := by rfl

lemma toSubBlock_injective : Function.Injective (toSubBlock : FinBlock k → SubBlock k) :=
  fun _ _ h ↦ FinBlock.ext fun n ↦ congrArg (fun f ↦ f n) h

@[simp] lemma toSubBlock_inj {p q : FinBlock k} : p.toSubBlock = q.toSubBlock ↔ p = q :=
  toSubBlock_injective.eq_iff

/-- Decidable equality on `FinBlock k`. -/
noncomputable instance instDecidableEq : DecidableEq (FinBlock k) :=
  fun p q ↦ decidable_of_iff (p.toSubBlock = q.toSubBlock) toSubBlock_inj

instance instIsEmptyZero : IsEmpty (FinBlock 0) := ⟨fun p ↦ Nat.lt_irrefl 0 p.pos⟩

/-- The finite support `{n : ℕ | p n ≠ 0}` of a block `p : FinBlock k`. -/
def support (p : FinBlock k) : Finset ℕ := p.toSubBlock.support

lemma support_def (p : FinBlock k) : p.support = p.toSubBlock.support := by rfl

@[simp, grind =] lemma mem_support_iff {p : FinBlock k} {n : ℕ} : n ∈ p.support ↔ p n ≠ 0 :=
  SubBlock.mem_support_iff

lemma apply_le (p : FinBlock k) (n : ℕ) : p n ≤ k := p.toSubBlock.apply_le n

lemma support_nonempty (p : FinBlock k) : p.support.Nonempty := by
  obtain ⟨n, hn⟩ := p.exists_eq
  refine ⟨n, ?_⟩
  rw [mem_support_iff]; have hpn : p n = k := hn; rw [hpn]; exact Nat.ne_of_gt p.pos

lemma toSubBlock_ne_zero (p : FinBlock k) : p.toSubBlock ≠ 0 :=
  SubBlock.support_nonempty_iff.mp p.support_nonempty

@[simp]
lemma maxVal_toSubBlock (p : FinBlock k) : p.toSubBlock.maxVal = k := by
  refine le_antisymm p.toSubBlock.maxVal_le ?_
  obtain ⟨n, hn⟩ := p.exists_eq
  have h : p.toSubBlock n = k := hn
  simpa [h] using p.toSubBlock.apply_le_maxVal n

/-- Pointwise maximum $p \star q$ of two blocks in $\mathrm{FIN}_k$. -/
noncomputable instance instMax : Max (FinBlock k) :=
  ⟨fun p q ↦ ⟨p.toSubBlock ⊔ q.toSubBlock, p.pos, by
    obtain ⟨n, hn⟩ := p.exists_eq; have h : p.toSubBlock n = k := hn
    exact ⟨n, by simp [h, Nat.max_eq_left (q.apply_le n)]⟩⟩⟩

@[simp] lemma toSubBlock_max (p q : FinBlock k) :
    (p ⊔ q).toSubBlock = p.toSubBlock ⊔ q.toSubBlock := by rfl

@[simp, grind =] lemma max_apply (p q : FinBlock k) (n : ℕ) : (p ⊔ q) n = max (p n) (q n) := by rfl

@[simp, grind =] lemma support_max (p q : FinBlock k) : (p ⊔ q).support = p.support ∪ q.support :=
  SubBlock.support_max p.toSubBlock q.toSubBlock

lemma max_comm (p q : FinBlock k) : p ⊔ q = q ⊔ p := toSubBlock_injective (SubBlock.max_comm _ _)

lemma max_assoc (p q r : FinBlock k) : (p ⊔ q) ⊔ r = p ⊔ (q ⊔ r) :=
  toSubBlock_injective (SubBlock.max_assoc _ _ _)

/-- Partial disjoint addition on `FinBlock k` when `Disjoint p.support q.support`. -/
noncomputable def disjointAdd (p q : FinBlock k) (h : Disjoint p.support q.support) :
    FinBlock k :=
  ⟨p.toSubBlock.disjointAdd q.toSubBlock (by simpa only [support_def] using h), p.pos, by
    rw [SubBlock.disjointAdd_eq_max]
    obtain ⟨n, hn⟩ := p.exists_eq; have hpn : p.toSubBlock n = k := hn
    exact ⟨n, by simp [hpn, Nat.max_eq_left (q.apply_le n)]⟩⟩

lemma toSubBlock_disjointAdd {p q : FinBlock k} (h : Disjoint p.support q.support) :
    (disjointAdd p q h).toSubBlock =
      p.toSubBlock.disjointAdd q.toSubBlock (by simpa only [support_def] using h) := by rfl

lemma disjointAdd_eq_max {p q : FinBlock k} (h : Disjoint p.support q.support) :
    disjointAdd p q h = p ⊔ q :=
  toSubBlock_injective (SubBlock.disjointAdd_eq_max (by simpa only [support_def] using h))

lemma disjointAdd_apply {p q : FinBlock k} (h : Disjoint p.support q.support) (n : ℕ) :
    disjointAdd p q h n = if n ∈ p.support then p n else if n ∈ q.support then q n else 0 :=
  SubBlock.disjointAdd_apply (by simpa only [support_def] using h) n

/-- The tetris map $T : \mathrm{FIN}_{k+2} \to \mathrm{FIN}_{k+1}$ sending $p$ to
$n \mapsto \max(p(n) - 1, 0)$. -/
noncomputable def tetris (p : FinBlock (k + 2)) : FinBlock (k + 1) :=
  ⟨⟨p.toSubBlock.tetris.toFinsupp, fun n ↦ by
    have := p.apply_le n
    simp only [SubBlock.toFinsupp_apply, SubBlock.tetris_apply, toSubBlock_apply]; omega⟩,
    Nat.succ_pos k, by
      obtain ⟨n, hn⟩ := p.exists_eq; have hpn : p.toSubBlock n = k + 2 := hn
      exact ⟨n, by simp [SubBlock.tetris_apply, hpn]⟩⟩

@[simp, grind =] lemma tetris_apply (p : FinBlock (k + 2)) (n : ℕ) : p.tetris n = p n - 1 := by rfl

lemma blockLt_def (p q : FinBlock k) : p.BlockLt q = p.toSubBlock.BlockLt q.toSubBlock := by rfl

@[simp, grind =]
theorem blockLt_iff {p q : FinBlock k} :
    p.BlockLt q ↔ ∀ a ∈ p.support, ∀ b ∈ q.support, a < b := by rfl

lemma BlockLt.disjoint {p q : FinBlock k} (h : p.BlockLt q) : Disjoint p.support q.support :=
  SubBlock.BlockLt.disjoint h

lemma BlockLt.irrefl (p : FinBlock k) : ¬ p.BlockLt p := fun h ↦ by
  obtain ⟨a, ha⟩ := p.support_nonempty; exact Nat.lt_irrefl a (h a ha a ha)

lemma BlockLt.trans {p q r : FinBlock k} (hpq : p.BlockLt q) (hqr : q.BlockLt r) : p.BlockLt r :=
  SubBlock.BlockLt.trans_of_ne_zero q.toSubBlock_ne_zero hpq hqr

lemma BlockLt.asymm {p q : FinBlock k} (h : p.BlockLt q) : ¬ q.BlockLt p :=
  fun h' ↦ BlockLt.irrefl p (h.trans h')

lemma BlockLt.ne {p q : FinBlock k} (h : p.BlockLt q) : p ≠ q :=
  fun heq ↦ BlockLt.irrefl p (heq ▸ h)

lemma BlockLt.iff_max'_lt_min' (p q : FinBlock k) :
    p.BlockLt q ↔ p.support.max' p.support_nonempty < q.support.min' q.support_nonempty :=
  SubBlock.BlockLt.iff_max'_lt_min' p.support_nonempty q.support_nonempty

/-- Singleton block supported at `{n}` with value `k` (for `0 < k`). -/
noncomputable def singleton (k n : ℕ) (hk : 0 < k) : FinBlock k :=
  ⟨⟨Finsupp.single n k, fun m ↦ by
    by_cases hm : m = n <;> simp [hm, Finsupp.single_eq_of_ne]⟩, hk, ⟨n, by simp⟩⟩

@[simp, grind =]
lemma singleton_apply (k n m : ℕ) (hk : 0 < k) :
    singleton k n hk m = if m = n then k else 0 := by
  change Finsupp.single n k m = _; by_cases h : m = n <;> simp [h]

@[simp, grind =]
lemma support_singleton (k n : ℕ) (hk : 0 < k) : (singleton k n hk).support = {n} := by
  ext m; simp [mem_support_iff, Nat.ne_of_gt hk]

lemma singleton_blockLt_singleton {k m n : ℕ} (hk : 0 < k) (hmn : m < n) :
    (singleton k m hk).BlockLt (singleton k n hk) := by
  rw [blockLt_iff]; intro a ha b hb
  simp only [support_singleton, Finset.mem_singleton] at ha hb; subst ha hb; exact hmn

end FinBlock

/-- Every subblock `s : SubBlock k` (with `1 ≤ k`) is of the form `tetris^[i] p.toSubBlock` for
some block `p : FinBlock k` and `i ≤ k`. -/
theorem exists_tetris_iterate_eq_of_subBlock {k : ℕ} (hk : 0 < k) (s : SubBlock k) :
    ∃ p : FinBlock k, ∃ i ≤ k, SubBlock.tetris^[i] p.toSubBlock = s := by
  by_cases hs : s = 0
  · subst hs
    exact ⟨FinBlock.singleton k 0 hk, k, le_rfl, SubBlock.tetris_iterate_eq_zero_of_le le_rfl⟩
  · let m := s.maxVal
    have hm_pos : 0 < m := SubBlock.maxVal_pos_iff.mpr hs
    have hm_le : m ≤ k := s.maxVal_le
    let i := k - m
    let f : ℕ →₀ ℕ := s.toFinsupp.mapRange (fun v ↦ if v = 0 then 0 else v + i) (by simp)
    have hf_le : ∀ n, f n ≤ k := fun n ↦ by
      change (if s n = 0 then 0 else s n + i) ≤ k
      split_ifs with h0
      · exact Nat.zero_le k
      · have hle := s.apply_le_maxVal n; change s n ≤ m at hle; omega
    obtain ⟨n₀, hn₀⟩ := s.exists_apply_eq_maxVal hs
    let p : FinBlock k := ⟨⟨f, hf_le⟩, hk, ⟨n₀, by
      change (if s n₀ = 0 then 0 else s n₀ + i) = k
      split_ifs with h0
      · exact False.elim (Nat.ne_of_gt hm_pos (by change s.maxVal = 0; rw [← hn₀, h0]))
      · change s n₀ + (k - s.maxVal) = k; rw [hn₀]; omega⟩⟩
    refine ⟨p, i, Nat.sub_le k m, ?_⟩
    ext n
    simp only [SubBlock.tetris_iterate_apply, FinBlock.toSubBlock_apply]
    change (if s n = 0 then 0 else s n + i) - i = s n
    split_ifs with h0
    · simp [h0]
    · omega

/-! ### 3. Finite and Infinite Block Sequences and Spans -/

namespace FinBlockSeq

variable {k N : ℕ}

/-- Construct a `FinBlockSeq` from the adjacent ordering condition $p_n < p_{n+1}$. -/
def ofSucc (seq : Fin N → FinBlock k)
    (hadj : ∀ (n : ℕ) (hn : n + 1 < N),
      (seq ⟨n, Nat.lt_of_succ_lt hn⟩).BlockLt (seq ⟨n + 1, hn⟩)) : FinBlockSeq k N where
  seq := seq
  strictMono_support := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hij; change a < b at hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij; clear hij
    induction d with
    | zero => exact hadj a hb
    | succ d ih => exact (ih (Nat.lt_of_succ_lt hb)).trans (hadj (a + d + 1) hb)

lemma blockLt_of_lt (P : FinBlockSeq k N) {i j : Fin N} (hij : i < j) :
    (P i).BlockLt (P j) := P.strictMono_support hij

lemma pairwise_disjoint (P : FinBlockSeq k N) :
    Pairwise (fun i j : Fin N ↦ Disjoint (P i).support (P j).support) := fun i j hij ↦ by
  rcases lt_or_gt_of_ne hij with h | h
  · exact (P.blockLt_of_lt h).disjoint
  · exact (P.blockLt_of_lt h).disjoint.symm

lemma eq_of_mem_support {P : FinBlockSeq k N} {i j : Fin N} {x : ℕ}
    (hi : x ∈ (P i).support) (hj : x ∈ (P j).support) : i = j := by
  by_contra hne; exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) hi hj

lemma le_of_mem_support (P : FinBlockSeq k N) {i : Fin N} {x : ℕ} (hx : x ∈ (P i).support) :
    i.1 ≤ x := by
  rcases i with ⟨n, hn⟩
  induction n generalizing x with
  | zero => exact Nat.zero_le x
  | succ n ih =>
    obtain ⟨y, hy⟩ := (P ⟨n, Nat.lt_of_succ_lt hn⟩).support_nonempty
    have hlt : y < x := P.blockLt_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n)) y hy x hx
    have hle := ih (Nat.lt_of_succ_lt hn) hy
    change n ≤ y at hle; change n + 1 ≤ x; omega

private lemma sum_eq_single (P : FinBlockSeq k N) (f : Fin N → SubBlock k)
    (hf : ∀ n, (f n).support ⊆ (P n).support) {n₀ : Fin N} {x : ℕ}
    (hx : x ∈ (P n₀).support) :
    (∑ n : Fin N, (f n).toFinsupp) x = f n₀ x := by
  rw [finsupp_sum_apply]
  refine Finset.sum_eq_single n₀ (fun n _ hn ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))
  by_contra hnz; exact hn (P.eq_of_mem_support (hf n (SubBlock.mem_support_iff.mpr hnz)) hx)

private lemma sum_eq_zero (P : FinBlockSeq k N) (f : Fin N → SubBlock k)
    (hf : ∀ n, (f n).support ⊆ (P n).support) {x : ℕ}
    (hx : ∀ n : Fin N, x ∉ (P n).support) :
    (∑ n : Fin N, (f n).toFinsupp) x = 0 := by
  rw [finsupp_sum_apply]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  by_contra hnz; exact hx n (hf n (SubBlock.mem_support_iff.mpr hnz))

/-- Linear combination $\bigsqcup_{n < N} T^{\mathrm{exp}(n)}(p_n)$ in `SubBlock k` associated to an
exponent vector `exp : Fin N → ℕ` (where exponents `≥ k` contribute `0`). -/
noncomputable def comb (P : FinBlockSeq k N) (exp : Fin N → ℕ) : SubBlock k :=
  ⟨∑ n : Fin N, (SubBlock.tetris^[exp n] (P n).toSubBlock).toFinsupp, fun x ↦ by
    let f : Fin N → SubBlock k := fun n ↦ SubBlock.tetris^[exp n] (P n).toSubBlock
    have hf : ∀ n, (f n).support ⊆ (P n).support :=
      fun n ↦ SubBlock.support_tetris_iterate_subset _ _
    by_cases hx : ∃ n : Fin N, x ∈ (P n).support
    · obtain ⟨n₀, hn₀⟩ := hx; rw [P.sum_eq_single f hf hn₀]; exact (f n₀).apply_le x
    · push Not at hx; rw [P.sum_eq_zero f hf hx]; exact Nat.zero_le k⟩

lemma toFinsupp_comb (P : FinBlockSeq k N) (exp : Fin N → ℕ) :
    (P.comb exp).toFinsupp = ∑ n : Fin N, (SubBlock.tetris^[exp n] (P n).toSubBlock).toFinsupp :=
  by rfl

lemma comb_apply (P : FinBlockSeq k N) (exp : Fin N → ℕ) (x : ℕ) :
    P.comb exp x = ∑ n : Fin N, ((P n) x - exp n) := by
  rw [← SubBlock.toFinsupp_apply, toFinsupp_comb, finsupp_sum_apply]
  simp [SubBlock.tetris_iterate_apply]

lemma comb_apply_of_mem_support (P : FinBlockSeq k N) (exp : Fin N → ℕ) {n₀ : Fin N} {x : ℕ}
    (hx : x ∈ (P n₀).support) : P.comb exp x = (P n₀) x - exp n₀ := by
  let f : Fin N → SubBlock k := fun n ↦ SubBlock.tetris^[exp n] (P n).toSubBlock
  rw [← SubBlock.toFinsupp_apply, toFinsupp_comb,
    P.sum_eq_single f (fun n ↦ SubBlock.support_tetris_iterate_subset _ _) hx]
  simp [f]

lemma comb_apply_of_not_exists_mem_support (P : FinBlockSeq k N) (exp : Fin N → ℕ) {x : ℕ}
    (hx : ∀ n : Fin N, x ∉ (P n).support) : P.comb exp x = 0 := by
  rw [← SubBlock.toFinsupp_apply, toFinsupp_comb]
  exact P.sum_eq_zero _ (fun n ↦ SubBlock.support_tetris_iterate_subset _ _) hx

lemma support_comb_subset (P : FinBlockSeq k N) (exp : Fin N → ℕ) :
    (P.comb exp).support ⊆ Finset.univ.biUnion (fun n ↦ (P n).support) := by
  intro x hx; rw [SubBlock.mem_support_iff] at hx
  by_contra hnot
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hnot
  exact hx (P.comb_apply_of_not_exists_mem_support exp hnot)

lemma tetris_comb (P : FinBlockSeq k N) (exp : Fin N → ℕ) :
    (P.comb exp).tetris = P.comb (fun n ↦ exp n + 1) := by
  ext x; rw [SubBlock.tetris_apply]
  by_cases hx : ∃ n : Fin N, x ∈ (P n).support
  · obtain ⟨n₀, hn₀⟩ := hx
    rw [P.comb_apply_of_mem_support _ hn₀, P.comb_apply_of_mem_support _ hn₀]; omega
  · push Not at hx; simp [P.comb_apply_of_not_exists_mem_support _ hx]

lemma tetris_iterate_comb (P : FinBlockSeq k N) (exp : Fin N → ℕ) (i : ℕ) :
    SubBlock.tetris^[i] (P.comb exp) = P.comb (fun n ↦ exp n + i) := by
  induction i generalizing exp with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, tetris_comb]; simp [add_assoc]

lemma comb_max (P : FinBlockSeq k N) (exp₁ exp₂ : Fin N → ℕ) :
    P.comb exp₁ ⊔ P.comb exp₂ = P.comb (fun n ↦ min (exp₁ n) (exp₂ n)) := by
  ext x; rw [SubBlock.max_apply]
  by_cases hx : ∃ n : Fin N, x ∈ (P n).support
  · obtain ⟨n₀, hn₀⟩ := hx
    rw [P.comb_apply_of_mem_support _ hn₀, P.comb_apply_of_mem_support _ hn₀,
      P.comb_apply_of_mem_support _ hn₀]; omega
  · push Not at hx; simp [P.comb_apply_of_not_exists_mem_support _ hx]

lemma comb_congr_of_min_eq {P : FinBlockSeq k N} {exp₁ exp₂ : Fin N → ℕ}
    (h : ∀ n, min (exp₁ n) k = min (exp₂ n) k) : P.comb exp₁ = P.comb exp₂ := by
  ext x; rw [comb_apply, comb_apply]
  exact Finset.sum_congr rfl fun n _ ↦ by have := (P n).apply_le x; have := h n; omega

/-- Uniqueness of truncated exponents `exp : Fin N → ℕ` (with values `≤ k`) representing a subblock
`P.comb exp`. -/
lemma comb_injOn (P : FinBlockSeq k N) :
    Set.InjOn P.comb {exp : Fin N → ℕ | ∀ n, exp n ≤ k} := by
  intro exp₁ h₁ exp₂ h₂ heq; ext n
  obtain ⟨x, hx⟩ := (P n).exists_eq; have hpx : P n x = k := hx
  have hx_supp : x ∈ (P n).support := by
    rw [FinBlock.mem_support_iff, hpx]; exact Nat.ne_of_gt (P n).pos
  have hval : P.comb exp₁ x = P.comb exp₂ x := congrArg (fun q ↦ q x) heq
  rw [P.comb_apply_of_mem_support exp₁ hx_supp,
    P.comb_apply_of_mem_support exp₂ hx_supp, hpx] at hval
  have := h₁ n; have := h₂ n; omega

/-- The partial subsemigroup $\langle p_0, \dots, p_{N-1} \rangle \subseteq \mathrm{FIN}_k$
generated by a finite block sequence `P : FinBlockSeq k N`. -/
def span (P : FinBlockSeq k N) : Set (FinBlock k) :=
  { p : FinBlock k |
    ∃ exp : Fin N → ℕ, (∃ n : Fin N, exp n = 0) ∧ p.toSubBlock = P.comb exp }

lemma span_def (P : FinBlockSeq k N) :
    P.span = { p : FinBlock k |
      ∃ exp : Fin N → ℕ, (∃ n : Fin N, exp n = 0) ∧ p.toSubBlock = P.comb exp } := by rfl

@[simp, grind =]
theorem mem_span_iff {P : FinBlockSeq k N} {p : FinBlock k} :
    p ∈ P.span ↔ ∃ exp : Fin N → ℕ, (∃ n : Fin N, exp n = 0) ∧ p.toSubBlock = P.comb exp :=
  by rfl

theorem mem_span_iff_le_k {P : FinBlockSeq k N} {p : FinBlock k} :
    p ∈ P.span ↔
      ∃ exp : Fin N → ℕ, (∀ n, exp n ≤ k) ∧ (∃ n : Fin N, exp n = 0) ∧
        p.toSubBlock = P.comb exp := by
  refine ⟨fun ⟨exp, ⟨n₀, hn₀⟩, hp⟩ ↦ ?_, fun ⟨exp, _, h0, hp⟩ ↦ ⟨exp, h0, hp⟩⟩
  exact ⟨fun n ↦ min (exp n) k, fun n ↦ min_le_right _ _, ⟨n₀, by simp [hn₀]⟩,
    hp.trans (P.comb_congr_of_min_eq fun n ↦ by simp)⟩

lemma mem_span_self (P : FinBlockSeq k N) (n : Fin N) : P n ∈ P.span := by
  classical
  refine ⟨fun m ↦ if m = n then 0 else k, ⟨n, by simp⟩, ?_⟩
  ext x; rw [FinBlock.toSubBlock_apply]
  by_cases hx : ∃ m : Fin N, x ∈ (P m).support
  · obtain ⟨m, hm⟩ := hx; rw [P.comb_apply_of_mem_support _ hm]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hnot : x ∉ (P n).support := fun h ↦ hmn (P.eq_of_mem_support hm h)
      rw [FinBlock.mem_support_iff, not_not] at hnot
      have := (P m).apply_le x; simp [hmn, hnot]; omega
  · push Not at hx; rw [P.comb_apply_of_not_exists_mem_support _ hx]
    have hnot := hx n; rw [FinBlock.mem_support_iff, not_not] at hnot; exact hnot

/-- Exact match with the index-subset presentation of $\langle p_0, \dots, p_{N-1} \rangle$:
sums $\sum_{r=0}^m T^{j_r}(p_{n_r})$ with $n_0 < \dots < n_m < N$, $j_r < k$, and
$\min_r j_r = 0$. -/
theorem mem_span_iff_exists_strictMono {P : FinBlockSeq k N} {p : FinBlock k} :
    p ∈ P.span ↔
      ∃ (m : ℕ) (idx : Fin (m + 1) → Fin N) (j : Fin (m + 1) → ℕ),
        StrictMono idx ∧ (∀ r, j r < k) ∧ (∃ r, j r = 0) ∧
        p.toSubBlock.toFinsupp =
          ∑ r : Fin (m + 1), (SubBlock.tetris^[j r] (P (idx r)).toSubBlock).toFinsupp := by
  classical
  constructor
  · intro hp
    obtain ⟨exp, _, ⟨n₀, hn₀⟩, hp_eq⟩ := mem_span_iff_le_k.mp hp
    let S : Finset (Fin N) := Finset.univ.filter (fun n ↦ exp n < k)
    have hn₀S : n₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn₀ ▸ p.pos⟩
    let m := S.card - 1
    have hSm : S.card = m + 1 := (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨n₀, hn₀S⟩)).symm
    let idx := S.orderEmbOfFin hSm
    obtain ⟨r₀, hr₀⟩ :=
      Set.mem_range.mp ((Finset.range_orderEmbOfFin S hSm).ge (Finset.mem_coe.mpr hn₀S))
    refine ⟨m, idx, fun r ↦ exp (idx r), idx.strictMono,
      fun r ↦ (Finset.mem_filter.mp (S.orderEmbOfFin_mem hSm r)).2,
      ⟨r₀, by dsimp; rw [show idx r₀ = n₀ from hr₀, hn₀]⟩, ?_⟩
    rw [hp_eq, toFinsupp_comb,
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun n ↦ exp n < k)]
    have hzero : ∑ n ∈ Finset.univ.filter (fun n ↦ ¬ exp n < k),
        (SubBlock.tetris^[exp n] (P n).toSubBlock).toFinsupp = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        rw [SubBlock.tetris_iterate_eq_zero_of_le (not_lt.mp (Finset.mem_filter.mp hn).2),
          SubBlock.toFinsupp_zero]
    rw [hzero, add_zero]; symm
    refine Finset.sum_of_injOn idx (fun _ _ _ _ h ↦ idx.injective h)
      (fun r _ ↦ S.orderEmbOfFin_mem hSm r) (fun n hn hnot ↦ False.elim <| hnot <| by
        obtain ⟨r, hr⟩ :=
          Set.mem_range.mp ((Finset.range_orderEmbOfFin S hSm).ge (Finset.mem_coe.mpr hn))
        exact ⟨r, Finset.mem_coe.mpr (Finset.mem_univ r), hr⟩)
      (fun _ _ ↦ rfl)
  · rintro ⟨m, idx, j, hidx, _, ⟨r₀, hr₀⟩, hp_eq⟩
    let exp : Fin N → ℕ := fun n ↦ if h : ∃ r, idx r = n then j h.choose else k
    have hexp_at : ∀ r, exp (idx r) = j r := fun r ↦ by
      have hex : ∃ r', idx r' = idx r := ⟨r, rfl⟩
      simp only [exp, hex, ↓reduceDIte, hidx.injective hex.choose_spec]
    refine ⟨exp, ⟨idx r₀, by rw [hexp_at r₀, hr₀]⟩, SubBlock.toFinsupp_injective ?_⟩
    rw [hp_eq, toFinsupp_comb]
    let S : Finset (Fin N) := Finset.univ.image idx
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun n ↦ n ∈ S)]
    have hzero : ∑ n ∈ Finset.univ.filter (fun n ↦ n ∉ S),
        (SubBlock.tetris^[exp n] (P n).toSubBlock).toFinsupp = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hno : ¬ ∃ r, idx r = n := fun ⟨r, hr⟩ ↦
          (Finset.mem_filter.mp hn).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
        have hexp : exp n = k := by simp [exp, hno]
        rw [hexp, SubBlock.tetris_iterate_eq_zero_of_le le_rfl, SubBlock.toFinsupp_zero]
    rw [hzero, add_zero]
    refine Finset.sum_of_injOn idx (fun _ _ _ _ h ↦ hidx.injective h)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩)
      (fun n hn hnot ↦ False.elim <| by
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hn).2
        exact hnot ⟨r, Finset.mem_coe.mpr (Finset.mem_univ _), hr⟩)
      (fun r _ ↦ by rw [hexp_at r])

/-- The subblock span $\langle p_0, \dots, p_{N-1} \rangle^* = \{ T^i(p) : p \in \langle p_0, \dots,
p_{N-1} \rangle, i \ge 0 \}$. -/
def subSpan (P : FinBlockSeq k N) : Set (SubBlock k) :=
  { s : SubBlock k | ∃ p ∈ P.span, ∃ i : ℕ, SubBlock.tetris^[i] p.toSubBlock = s }

lemma subSpan_def (P : FinBlockSeq k N) :
    P.subSpan =
      { s : SubBlock k | ∃ p ∈ P.span, ∃ i : ℕ, SubBlock.tetris^[i] p.toSubBlock = s } :=
  by rfl

@[simp, grind =]
theorem mem_subSpan_iff {P : FinBlockSeq k N} {s : SubBlock k} :
    s ∈ P.subSpan ↔ ∃ p ∈ P.span, ∃ i : ℕ, SubBlock.tetris^[i] p.toSubBlock = s := by rfl

lemma span_subset_subSpan (P : FinBlockSeq k N) {p : FinBlock k} (hp : p ∈ P.span) :
    p.toSubBlock ∈ P.subSpan := ⟨p, hp, 0, rfl⟩

lemma mem_subSpan_iff_comb (P : FinBlockSeq k N) (hN : 0 < N) {s : SubBlock k} :
    s ∈ P.subSpan ↔ ∃ exp : Fin N → ℕ, s = P.comb exp := by
  constructor
  · rintro ⟨p, ⟨exp, _, hp_eq⟩, i, rfl⟩
    exact ⟨fun n ↦ exp n + i, by rw [hp_eq, P.tetris_iterate_comb]⟩
  · rintro ⟨exp, rfl⟩
    by_cases h0 : ∃ n : Fin N, exp n < k
    · let exp' : Fin N → ℕ := fun n ↦ min (exp n) k
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      let m := Finset.inf' Finset.univ hne exp'
      have hm_le : ∀ n, m ≤ exp' n := fun n ↦ Finset.inf'_le exp' (Finset.mem_univ n)
      obtain ⟨n₀, _, hn₀⟩ := Finset.exists_mem_eq_inf' hne exp'
      let baseExp : Fin N → ℕ := fun n ↦ exp' n - m
      have hbase0 : baseExp n₀ = 0 := by dsimp only [baseExp]; rw [← hn₀, Nat.sub_self]
      obtain ⟨x₀, hx₀⟩ := (P n₀).exists_eq; have hx₀' : P n₀ x₀ = k := hx₀
      have hx₀_supp : x₀ ∈ (P n₀).support := by
        rw [FinBlock.mem_support_iff, hx₀']; exact Nat.ne_of_gt (P n₀).pos
      let p : FinBlock k := ⟨P.comb baseExp, (P n₀).pos, ⟨x₀, by
        change P.comb baseExp x₀ = k
        rw [P.comb_apply_of_mem_support baseExp hx₀_supp, hbase0, hx₀', Nat.sub_zero]⟩⟩
      refine ⟨p, ⟨baseExp, ⟨n₀, hbase0⟩, rfl⟩, m, ?_⟩
      change SubBlock.tetris^[m] (P.comb baseExp) = P.comb exp
      rw [P.tetris_iterate_comb]
      exact P.comb_congr_of_min_eq fun n ↦ by
        rw [Nat.sub_add_cancel (hm_le n)]; simp [exp']
    · push Not at h0
      have hcomb0 : P.comb exp = 0 := by
        ext x; rw [comb_apply, SubBlock.zero_apply]
        exact Finset.sum_eq_zero fun n _ ↦ by have := (P n).apply_le x; have := h0 n; omega
      refine ⟨P ⟨0, hN⟩, P.mem_span_self ⟨0, hN⟩, k, ?_⟩
      rw [hcomb0]; exact SubBlock.tetris_iterate_eq_zero_of_le le_rfl

end FinBlockSeq

namespace BlockSeq

variable {k : ℕ}

/-- Construct a `BlockSeq` from the adjacent ordering condition $p_n < p_{n+1}$. -/
def ofSucc (seq : ℕ → FinBlock k) (hadj : ∀ n : ℕ, (seq n).BlockLt (seq (n + 1))) :
    BlockSeq k where
  seq := seq
  strictMono_support := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij; clear hij
    induction d with
    | zero => exact hadj i
    | succ d ih => exact ih.trans (hadj (i + d + 1))

lemma blockLt_of_lt (P : BlockSeq k) {i j : ℕ} (hij : i < j) : (P i).BlockLt (P j) :=
  P.strictMono_support hij

lemma pairwise_disjoint (P : BlockSeq k) :
    Pairwise (fun i j : ℕ ↦ Disjoint (P i).support (P j).support) := fun i j hij ↦ by
  rcases lt_or_gt_of_ne hij with h | h
  · exact (P.blockLt_of_lt h).disjoint
  · exact (P.blockLt_of_lt h).disjoint.symm

lemma eq_of_mem_support {P : BlockSeq k} {i j x : ℕ}
    (hi : x ∈ (P i).support) (hj : x ∈ (P j).support) : i = j := by
  by_contra hne; exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) hi hj

lemma le_of_mem_support (P : BlockSeq k) {n x : ℕ} (hx : x ∈ (P n).support) : n ≤ x := by
  induction n generalizing x with
  | zero => exact Nat.zero_le x
  | succ n ih =>
    obtain ⟨y, hy⟩ := (P n).support_nonempty
    have hlt : y < x := P.blockLt_of_lt (Nat.lt_succ_self n) y hy x hx
    have := ih hy; omega

lemma exists_blockLt (P : BlockSeq k) (s : SubBlock k) :
    ∃ n : ℕ, s.BlockLt (P n).toSubBlock := by
  by_cases hs : s.support.Nonempty
  · let M := s.support.max' hs
    refine ⟨M + 1, fun a ha b hb ↦ ?_⟩
    have := s.support.le_max' a ha; have := P.le_of_mem_support hb; omega
  · rw [Finset.not_nonempty_iff_eq_empty, SubBlock.support_eq_empty_iff] at hs
    subst hs; exact ⟨0, SubBlock.blockLt_zero_left _⟩

lemma exists_finBlock_blockLt (P : BlockSeq k) (p : FinBlock k) :
    ∃ n : ℕ, p.BlockLt (P n) := P.exists_blockLt p.toSubBlock

/-- Canonical singleton infinite block sequence `fun n ↦ singleton k n hk`. -/
noncomputable def singletonSeq (k : ℕ) (hk : 0 < k) : BlockSeq k :=
  ofSucc (fun n ↦ FinBlock.singleton k n hk)
    (fun n ↦ FinBlock.singleton_blockLt_singleton hk (Nat.lt_succ_self n))

/-- The length-`N` initial segment $(p_0, \dots, p_{N-1})$ of `P : BlockSeq k`. -/
def take (P : BlockSeq k) (N : ℕ) : FinBlockSeq k N where
  seq i := P i.1
  strictMono_support _ _ h := P.strictMono_support h

@[simp] lemma take_apply (P : BlockSeq k) (N : ℕ) (i : Fin N) : P.take N i = P i.1 := by rfl

/-- The tail sequence $P / n = (p_{n+m})_{m < \omega}$ of `P : BlockSeq k`. -/
def tail (P : BlockSeq k) (n : ℕ) : BlockSeq k where
  seq m := P (n + m)
  strictMono_support _ _ hij := P.strictMono_support (Nat.add_lt_add_left hij n)

@[simp] lemma tail_apply (P : BlockSeq k) (n m : ℕ) : P.tail n m = P (n + m) := by rfl

lemma tail_zero (P : BlockSeq k) : P.tail 0 = P := by ext n; simp [tail_apply]

lemma tail_tail (P : BlockSeq k) (m n : ℕ) : (P.tail m).tail n = P.tail (m + n) := by
  ext r; simp [tail_apply, add_assoc]

/-- The partial subsemigroup $\langle P \rangle = \bigcup_{N < \omega} \langle p_0, \dots,
p_{N-1} \rangle$ generated by `P : BlockSeq k`. -/
def span (P : BlockSeq k) : Set (FinBlock k) := ⋃ N : ℕ, (P.take N).span

lemma span_def (P : BlockSeq k) : P.span = ⋃ N : ℕ, (P.take N).span := by rfl

@[simp, grind =]
theorem mem_span_iff {P : BlockSeq k} {p : FinBlock k} :
    p ∈ P.span ↔ ∃ N : ℕ, p ∈ (P.take N).span := by rw [span_def, Set.mem_iUnion]

lemma take_span_subset_of_le (P : BlockSeq k) {M N : ℕ} (hMN : M ≤ N) :
    (P.take M).span ⊆ (P.take N).span := by
  rintro p ⟨exp, ⟨n₀, hn₀⟩, hp⟩
  let exp' : Fin N → ℕ := fun i ↦ if hi : i.1 < M then exp ⟨i.1, hi⟩ else k
  refine ⟨exp', ⟨⟨n₀.1, lt_of_lt_of_le n₀.2 hMN⟩, by simp [exp', n₀.2, hn₀]⟩, ?_⟩
  rw [hp]; ext x
  by_cases hx : ∃ i : Fin N, x ∈ (P i.1).support
  · obtain ⟨i, hi⟩ := hx
    rw [(P.take N).comb_apply_of_mem_support exp' (n₀ := i) hi, take_apply]
    by_cases him : i.1 < M
    · rw [(P.take M).comb_apply_of_mem_support exp (n₀ := ⟨i.1, him⟩) hi, take_apply]
      simp [exp', him]
    · have hnot : ∀ j : Fin M, x ∉ (P.take M j).support := fun j hj ↦
        him (P.eq_of_mem_support hj hi ▸ j.2)
      rw [(P.take M).comb_apply_of_not_exists_mem_support exp hnot]
      have hle := (P i.1).apply_le x
      simp [exp', him]; omega
  · push Not at hx
    rw [(P.take M).comb_apply_of_not_exists_mem_support exp
        (fun j ↦ hx ⟨j.1, lt_of_lt_of_le j.2 hMN⟩),
      (P.take N).comb_apply_of_not_exists_mem_support exp' hx]

lemma mem_span_self (P : BlockSeq k) (n : ℕ) : P n ∈ P.span :=
  mem_span_iff.mpr ⟨n + 1, (P.take (n + 1)).mem_span_self ⟨n, Nat.lt_succ_self n⟩⟩

lemma span_infinite (P : BlockSeq k) : P.span.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n ↦ P n) ?_ P.mem_span_self
  intro m n hmn; by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (P.blockLt_of_lt h).ne hmn
  · exact (P.blockLt_of_lt h).ne hmn.symm

/-- Subblock span $\langle P \rangle^* = \bigcup_{N < \omega} \langle p_0, \dots,
p_{N-1} \rangle^*$ of `P : BlockSeq k`. -/
def subSpan (P : BlockSeq k) : Set (SubBlock k) := ⋃ N : ℕ, (P.take N).subSpan

lemma subSpan_def (P : BlockSeq k) : P.subSpan = ⋃ N : ℕ, (P.take N).subSpan := by rfl

@[simp, grind =]
theorem mem_subSpan_iff {P : BlockSeq k} {s : SubBlock k} :
    s ∈ P.subSpan ↔ ∃ N : ℕ, s ∈ (P.take N).subSpan := by rw [subSpan_def, Set.mem_iUnion]

lemma mem_subSpan_iff_exists_span {P : BlockSeq k} {s : SubBlock k} :
    s ∈ P.subSpan ↔ ∃ p ∈ P.span, ∃ i : ℕ, SubBlock.tetris^[i] p.toSubBlock = s := by
  constructor
  · intro hs; obtain ⟨N, p, hp, i, rfl⟩ := mem_subSpan_iff.mp hs
    exact ⟨p, mem_span_iff.mpr ⟨N, hp⟩, i, rfl⟩
  · rintro ⟨p, hp, i, rfl⟩; obtain ⟨N, hpN⟩ := mem_span_iff.mp hp
    exact mem_subSpan_iff.mpr ⟨N, p, hpN, i, rfl⟩

lemma span_subset_subSpan (P : BlockSeq k) {p : FinBlock k} (hp : p ∈ P.span) :
    p.toSubBlock ∈ P.subSpan := mem_subSpan_iff_exists_span.mpr ⟨p, hp, 0, rfl⟩

lemma take_tail_comb_eq {P : BlockSeq k} {n M : ℕ} (exp : Fin M → ℕ) :
    ((P.tail n).take M).comb exp =
      (P.take (n + M)).comb (fun i ↦ if hi : n ≤ i.1 then exp ⟨i.1 - n, by omega⟩ else k) := by
  let exp' : Fin (n + M) → ℕ := fun i ↦ if hi : n ≤ i.1 then exp ⟨i.1 - n, by omega⟩ else k
  ext x
  by_cases hx : ∃ i : Fin (n + M), x ∈ (P i.1).support
  · obtain ⟨i, hi⟩ := hx
    rw [(P.take (n + M)).comb_apply_of_mem_support exp' (n₀ := i) hi, take_apply]
    by_cases hin : n ≤ i.1
    · rw [((P.tail n).take M).comb_apply_of_mem_support exp (n₀ := ⟨i.1 - n, by omega⟩) (by
        simpa [Nat.add_sub_cancel' hin] using hi), take_apply, tail_apply, Nat.add_sub_cancel' hin]
      simp [exp', hin]
    · have hnot : ∀ m : Fin M, x ∉ ((P.tail n).take M m).support := fun m hm ↦ by
        simp only [take_apply, tail_apply] at hm
        have := P.eq_of_mem_support hm hi; omega
      rw [((P.tail n).take M).comb_apply_of_not_exists_mem_support exp hnot]
      have hle := (P i.1).apply_le x; simp [exp', hin]; omega
  · push Not at hx
    rw [((P.tail n).take M).comb_apply_of_not_exists_mem_support exp (fun m ↦ by
        simpa using hx ⟨n + m.1, by omega⟩),
      (P.take (n + M)).comb_apply_of_not_exists_mem_support exp' hx]

lemma span_tail_subset (P : BlockSeq k) (n : ℕ) : (P.tail n).span ⊆ P.span := by
  intro p hp; obtain ⟨M, exp, ⟨m₀, hm₀⟩, hp_eq⟩ := mem_span_iff.mp hp
  refine mem_span_iff.mpr ⟨n + M, fun i ↦ if hi : n ≤ i.1 then exp ⟨i.1 - n, by omega⟩ else k,
    ⟨⟨n + m₀.1, by omega⟩, ?_⟩, hp_eq.trans (take_tail_comb_eq exp)⟩
  simp [hm₀]

lemma span_tail_anti (P : BlockSeq k) {m n : ℕ} (hmn : m ≤ n) :
    (P.tail n).span ⊆ (P.tail m).span := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [← P.tail_tail m d]; exact (P.tail m).span_tail_subset d

lemma mem_span_tail_of_blockLt {P : BlockSeq k} {n : ℕ} {p : FinBlock k}
    (hp : p ∈ P.span) (hlt : ∀ j < n, (P j).BlockLt p) : p ∈ (P.tail n).span := by
  rcases n with _ | n
  · simpa [tail_zero] using hp
  · obtain ⟨N, hN⟩ := mem_span_iff.mp hp
    obtain ⟨exp, hexp_le, ⟨n₀, hn₀⟩, hp_eq⟩ := FinBlockSeq.mem_span_iff_le_k.mp hN
    let M := N - (n + 1)
    have hlt_exp : ∀ i : Fin N, i.1 < n + 1 → exp i = k := fun i hi ↦ by
      by_contra hne
      have hilt : exp i < k := lt_of_le_of_ne (hexp_le i) hne
      obtain ⟨x, hx⟩ := (P i.1).exists_eq; have hpx : P i.1 x = k := hx
      have hx_supp : x ∈ (P i.1).support := by
        rw [FinBlock.mem_support_iff, hpx]; exact Nat.ne_of_gt (P i.1).pos
      have hp_val : p x = k - exp i := by
        rw [← FinBlock.toSubBlock_apply, hp_eq, FinBlockSeq.comb_apply_of_mem_support _ _ hx_supp]
        simp [hpx]
      have hx_p : x ∈ p.support := by rw [FinBlock.mem_support_iff, hp_val]; omega
      exact Nat.lt_irrefl x ((hlt i.1 hi) x hx_supp x hx_p)
    have hn₀_ge : n + 1 ≤ n₀.1 := by
      by_contra hnot
      have heq := hlt_exp n₀ (not_le.mp hnot); rw [hn₀] at heq
      exact Nat.ne_of_gt p.pos heq.symm
    let exp' : Fin M → ℕ := fun m ↦ exp ⟨n + 1 + m.1, by omega⟩
    refine mem_span_iff.mpr ⟨M, exp', ⟨⟨n₀.1 - (n + 1), by omega⟩, ?_⟩, ?_⟩
    · simp only [exp']; convert hn₀ using 2; exact Fin.ext (Nat.add_sub_cancel' hn₀_ge)
    · rw [hp_eq]; apply SubBlock.ext; intro x; rw [take_tail_comb_eq]
      by_cases hx : ∃ i : Fin N, x ∈ (P i.1).support
      · obtain ⟨i, hi⟩ := hx
        have hNM : n + 1 + M = N := Nat.add_sub_cancel' (by omega : n + 1 ≤ N)
        rw [(P.take N).comb_apply_of_mem_support exp (n₀ := i) hi,
          (P.take (n + 1 + M)).comb_apply_of_mem_support _ (n₀ := i.cast hNM.symm)
            (by simpa using hi)]
        simp only [take_apply, Fin.val_cast]
        split_ifs with hin
        · simp only [exp']
          rw [show (⟨n + 1 + (i.1 - (n + 1)), by omega⟩ : Fin N) = i from
            Fin.ext (Nat.add_sub_cancel' hin)]
        · have heq := hlt_exp i (not_le.mp hin); rw [heq]
      · push Not at hx
        rw [(P.take N).comb_apply_of_not_exists_mem_support exp hx,
          (P.take (n + 1 + M)).comb_apply_of_not_exists_mem_support _ (fun i ↦ hx ⟨i.1, by omega⟩)]

lemma mem_span_tail_of_pred_blockLt {P : BlockSeq k} {n : ℕ} {p : FinBlock k}
    (hp : p ∈ P.span) (hlt : (P n).BlockLt p) : p ∈ (P.tail (n + 1)).span :=
  P.mem_span_tail_of_blockLt hp fun j hj ↦ by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | rfl
    · exact (P.blockLt_of_lt h).trans hlt
    · exact hlt

/-- Subsequence relation $Q \le P$ between infinite block sequences: every block $q_n$ lies in
$\langle P \rangle$. -/
def IsSubseq (Q P : BlockSeq k) : Prop := ∀ n : ℕ, Q n ∈ P.span

lemma isSubseq_def (Q P : BlockSeq k) : Q.IsSubseq P = (∀ n : ℕ, Q n ∈ P.span) := by rfl

@[simp, grind =]
theorem isSubseq_iff {Q P : BlockSeq k} : Q.IsSubseq P ↔ ∀ n : ℕ, Q n ∈ P.span := by rfl

lemma IsSubseq.refl (P : BlockSeq k) : P.IsSubseq P := P.mem_span_self

lemma IsSubseq.tail (P : BlockSeq k) (n : ℕ) : (P.tail n).IsSubseq P :=
  fun m ↦ P.mem_span_self (n + m)

/-- If $Q \le P$, then the entire partial subsemigroup $\langle Q \rangle$ is contained in
$\langle P \rangle$. -/
theorem IsSubseq.span_subset {Q P : BlockSeq k} (hQP : Q.IsSubseq P) : Q.span ⊆ P.span := by
  classical
  intro r hr; obtain ⟨M, hrM⟩ := mem_span_iff.mp hr
  obtain ⟨exp, hexp_le, ⟨m₀, hm₀⟩, hr_eq⟩ := FinBlockSeq.mem_span_iff_le_k.mp hrM
  choose N_of hN_of using fun m : Fin M ↦ mem_span_iff.mp (hQP m.1)
  let N := Finset.univ.sup N_of
  choose e_of he_le he_0 he_eq using fun m : Fin M ↦
    FinBlockSeq.mem_span_iff_le_k.mp
      (P.take_span_subset_of_le (Finset.le_sup (Finset.mem_univ m)) (hN_of m))
  have hdisj_e :
      ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∀ i : Fin N, ¬ (e_of m₁ i < k ∧ e_of m₂ i < k) := by
    intro m₁ m₂ hm i ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := (P i.1).exists_eq; have hpx : P i.1 x = k := hx
    have hx_supp : x ∈ (P i.1).support := by
      rw [FinBlock.mem_support_iff, hpx]; exact Nat.ne_of_gt (P i.1).pos
    have hv : ∀ m, Q m.1 x = k - e_of m i := fun m ↦ by
      rw [← FinBlock.toSubBlock_apply, he_eq m, FinBlockSeq.comb_apply_of_mem_support _ _ hx_supp]
      simp [hpx]
    have hx1 : x ∈ (Q m₁.1).support := by rw [FinBlock.mem_support_iff, hv m₁]; omega
    have hx2 : x ∈ (Q m₂.1).support := by rw [FinBlock.mem_support_iff, hv m₂]; omega
    exact Finset.disjoint_left.mp ((Q.take M).pairwise_disjoint hm) hx1 hx2
  let E : Fin N → ℕ :=
    fun i ↦ Finset.univ.inf' ⟨m₀, Finset.mem_univ m₀⟩ (fun m ↦ e_of m i + exp m)
  obtain ⟨i₀, hi₀⟩ := he_0 m₀
  refine mem_span_iff.mpr ⟨N, E, ⟨i₀, Nat.eq_zero_of_le_zero <| by
    calc E i₀ ≤ e_of m₀ i₀ + exp m₀ := Finset.inf'_le _ (Finset.mem_univ m₀)
      _ = 0 := by rw [hi₀, hm₀]⟩, ?_⟩
  rw [hr_eq]; ext x; rw [FinBlockSeq.comb_apply, FinBlockSeq.comb_apply]
  have hQ_comb : ∀ m : Fin M, Q m.1 x - exp m =
      ∑ i : Fin N, ((P i.1 x - e_of m i) - exp m) := fun m ↦ by
    by_cases hx : ∃ i : Fin N, x ∈ (P i.1).support
    · obtain ⟨i, hi⟩ := hx
      have hQm : Q m.1 x = P i.1 x - e_of m i := by
        rw [← FinBlock.toSubBlock_apply, he_eq m, FinBlockSeq.comb_apply_of_mem_support _ _ hi]; rfl
      rw [hQm]; symm
      refine Finset.sum_eq_single i (fun i' _ hii' ↦ ?_)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
      have hnot : x ∉ (P i'.1).support := fun h ↦ hii' ((P.take N).eq_of_mem_support h hi)
      rw [FinBlock.mem_support_iff, not_not] at hnot; simp [hnot]
    · push Not at hx
      have hQm : Q m.1 x = 0 := by
        rw [← FinBlock.toSubBlock_apply, he_eq m,
          FinBlockSeq.comb_apply_of_not_exists_mem_support _ _ hx]
      rw [hQm, Nat.zero_sub]; symm
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hnot := hx i; rw [FinBlock.mem_support_iff, not_not] at hnot; simp [hnot]
  simp_rw [take_apply, hQ_comb]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hlt : ∃ m : Fin M, e_of m i < k
  · obtain ⟨m₁, hm₁⟩ := hlt
    have hother : ∀ m : Fin M, m ≠ m₁ → e_of m i = k := fun m hm ↦ by
      have := he_le m i; have := hdisj_e m₁ m hm.symm i; omega
    have hE : min (E i) k = min (e_of m₁ i + exp m₁) k := by
      refine le_antisymm
        (min_le_min_right k (Finset.inf'_le (fun m ↦ e_of m i + exp m) (Finset.mem_univ m₁)))
        (le_min (Finset.le_inf' _ _ fun m _ ↦ ?_) (min_le_right _ _))
      by_cases hmm : m = m₁
      · subst hmm; exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (by rw [hother m hmm]; exact Nat.le_add_right _ _)
    have hsum : ∑ m : Fin M, ((P i.1 x - e_of m i) - exp m) =
        (P i.1 x - e_of m₁ i) - exp m₁ := by
      refine Finset.sum_eq_single m₁ (fun m _ hm ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))
      have := (P i.1).apply_le x; have := hother m hm; omega
    rw [hsum]; have := (P i.1).apply_le x; omega
  · push Not at hlt
    have hE : k ≤ E i := Finset.le_inf' _ _ fun m _ ↦ le_trans (hlt m) (Nat.le_add_right _ _)
    have hle := (P i.1).apply_le x
    have hsum : ∑ m : Fin M, ((P i.1 x - e_of m i) - exp m) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by have := hlt m; omega
    rw [hsum]; omega

lemma IsSubseq.trans {R Q P : BlockSeq k} (hRQ : R.IsSubseq Q) (hQP : Q.IsSubseq P) :
    R.IsSubseq P := fun n ↦ hQP.span_subset (hRQ n)

/-! ### 4. Relativization Morphisms `pullbackSubBlock` and `pullbackSeq` -/

private lemma sum_finset_eq_single (P : BlockSeq k) (S : Finset ℕ) (f : ℕ → SubBlock k)
    (hf : ∀ n, (f n).support ⊆ (P n).support) {n₀ x : ℕ}
    (hn₀ : n₀ ∈ S) (hx : x ∈ (P n₀).support) : (∑ n ∈ S, (f n).toFinsupp) x = f n₀ x := by
  rw [finsupp_sum_apply]
  refine Finset.sum_eq_single n₀ (fun n _ hn ↦ ?_) (fun h ↦ False.elim (h hn₀))
  by_contra hnz; exact hn (P.eq_of_mem_support (hf n (SubBlock.mem_support_iff.mpr hnz)) hx)

private lemma sum_finset_eq_zero (P : BlockSeq k) (S : Finset ℕ) (f : ℕ → SubBlock k)
    (hf : ∀ n, (f n).support ⊆ (P n).support) {x : ℕ}
    (hx : ∀ n ∈ S, x ∉ (P n).support) : (∑ n ∈ S, (f n).toFinsupp) x = 0 := by
  rw [finsupp_sum_apply]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  by_contra hnz; exact hx n hn (hf n (SubBlock.mem_support_iff.mpr hnz))

/-- Relativization map $\Phi_P : \mathrm{SubBlock}\,k \to \mathrm{SubBlock}\,k$ defined by
$\Phi_P(a) = \sum_{n \in \mathrm{supp}(a)} T^{k - a(n)}(p_n)$. -/
noncomputable def pullbackSubBlock (P : BlockSeq k) (a : SubBlock k) : SubBlock k :=
  ⟨∑ n ∈ a.support, (SubBlock.tetris^[k - a n] (P n).toSubBlock).toFinsupp, fun x ↦ by
    let f : ℕ → SubBlock k := fun n ↦ SubBlock.tetris^[k - a n] (P n).toSubBlock
    have hf : ∀ n, (f n).support ⊆ (P n).support :=
      fun n ↦ SubBlock.support_tetris_iterate_subset _ _
    by_cases hx : ∃ n ∈ a.support, x ∈ (P n).support
    · obtain ⟨n₀, hn₀, hx₀⟩ := hx; rw [P.sum_finset_eq_single a.support f hf hn₀ hx₀]
      exact (f n₀).apply_le x
    · push Not at hx; rw [P.sum_finset_eq_zero a.support f hf hx]; exact Nat.zero_le k⟩

lemma toFinsupp_pullbackSubBlock (P : BlockSeq k) (a : SubBlock k) :
    (P.pullbackSubBlock a).toFinsupp =
      ∑ n ∈ a.support, (SubBlock.tetris^[k - a n] (P n).toSubBlock).toFinsupp := by rfl

lemma pullbackSubBlock_apply (P : BlockSeq k) (a : SubBlock k) (x : ℕ) :
    P.pullbackSubBlock a x = ∑ n ∈ a.support, (P n x - (k - a n)) := by
  rw [← SubBlock.toFinsupp_apply, toFinsupp_pullbackSubBlock, finsupp_sum_apply]
  simp [SubBlock.tetris_iterate_apply]

lemma pullbackSubBlock_apply_of_mem_support (P : BlockSeq k) (a : SubBlock k) {n₀ x : ℕ}
    (hx : x ∈ (P n₀).support) :
    P.pullbackSubBlock a x = P n₀ x - (k - a n₀) := by
  let f : ℕ → SubBlock k := fun n ↦ SubBlock.tetris^[k - a n] (P n).toSubBlock
  have hf : ∀ n, (f n).support ⊆ (P n).support :=
    fun n ↦ SubBlock.support_tetris_iterate_subset _ _
  rw [← SubBlock.toFinsupp_apply, toFinsupp_pullbackSubBlock]
  by_cases hn₀ : n₀ ∈ a.support
  · rw [P.sum_finset_eq_single a.support f hf hn₀ hx]
    simp [f]
  · rw [P.sum_finset_eq_zero a.support f hf
      (fun n hn hmem ↦ hn₀ (P.eq_of_mem_support hmem hx ▸ hn))]
    rw [SubBlock.mem_support_iff, not_not] at hn₀
    have := (P n₀).apply_le x; rw [hn₀, Nat.sub_zero]; omega

lemma pullbackSubBlock_apply_of_not_exists_mem_support (P : BlockSeq k) (a : SubBlock k) {x : ℕ}
    (hx : ∀ n : ℕ, x ∉ (P n).support) : P.pullbackSubBlock a x = 0 := by
  rw [pullbackSubBlock_apply]
  exact Finset.sum_eq_zero fun n _ ↦ by
    have hnot := hx n; rw [FinBlock.mem_support_iff, not_not] at hnot; simp [hnot]

lemma support_pullbackSubBlock_subset (P : BlockSeq k) (a : SubBlock k) :
    (P.pullbackSubBlock a).support ⊆ a.support.biUnion (fun n ↦ (P n).support) := by
  intro x hx; rw [SubBlock.mem_support_iff] at hx
  by_contra hnot; simp only [Finset.mem_biUnion, not_exists, not_and] at hnot
  apply hx; rw [pullbackSubBlock_apply]
  exact Finset.sum_eq_zero fun n hn ↦ by
    have hnot' := hnot n hn; rw [FinBlock.mem_support_iff, not_not] at hnot'; simp [hnot']

@[simp] lemma pullbackSubBlock_zero (P : BlockSeq k) : P.pullbackSubBlock 0 = 0 := by
  ext x; simp [pullbackSubBlock_apply]

lemma pullbackSubBlock_max (P : BlockSeq k) (a b : SubBlock k) :
    P.pullbackSubBlock (a ⊔ b) = P.pullbackSubBlock a ⊔ P.pullbackSubBlock b := by
  ext x; rw [SubBlock.max_apply]
  by_cases hx : ∃ n : ℕ, x ∈ (P n).support
  · obtain ⟨n₀, hn₀⟩ := hx
    rw [P.pullbackSubBlock_apply_of_mem_support _ hn₀,
      P.pullbackSubBlock_apply_of_mem_support _ hn₀,
      P.pullbackSubBlock_apply_of_mem_support _ hn₀, SubBlock.max_apply]; omega
  · push Not at hx; simp [P.pullbackSubBlock_apply_of_not_exists_mem_support _ hx]

lemma pullbackSubBlock_tetris (P : BlockSeq k) (a : SubBlock k) :
    P.pullbackSubBlock a.tetris = (P.pullbackSubBlock a).tetris := by
  ext x; rw [SubBlock.tetris_apply]
  by_cases hx : ∃ n : ℕ, x ∈ (P n).support
  · obtain ⟨n₀, hn₀⟩ := hx
    rw [P.pullbackSubBlock_apply_of_mem_support _ hn₀,
      P.pullbackSubBlock_apply_of_mem_support _ hn₀, SubBlock.tetris_apply]
    have ha := a.apply_le n₀; have hP := (P n₀).apply_le x; omega
  · push Not at hx; simp [P.pullbackSubBlock_apply_of_not_exists_mem_support _ hx]

lemma pullbackSubBlock_tetris_iterate (P : BlockSeq k) (a : SubBlock k) (i : ℕ) :
    P.pullbackSubBlock (SubBlock.tetris^[i] a) = SubBlock.tetris^[i] (P.pullbackSubBlock a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply' SubBlock.tetris i a, pullbackSubBlock_tetris, ih,
      Function.iterate_succ_apply' SubBlock.tetris i]

lemma BlockLt.pullbackSubBlock (P : BlockSeq k) {a b : SubBlock k} (hab : a.BlockLt b) :
    (P.pullbackSubBlock a).BlockLt (P.pullbackSubBlock b) := by
  intro x hx y hy
  have hx' := P.support_pullbackSubBlock_subset a hx
  have hy' := P.support_pullbackSubBlock_subset b hy
  rw [Finset.mem_biUnion] at hx' hy'
  obtain ⟨n, hn, hxn⟩ := hx'; obtain ⟨m, hm, hym⟩ := hy'
  exact (P.blockLt_of_lt (hab n hn m hm)) x hxn y hym

/-- Restriction of `pullbackSubBlock P` to `FinBlock k → FinBlock k`, mapping into `P.span`. -/
noncomputable def pullbackFinBlock (P : BlockSeq k) (a : FinBlock k) : FinBlock k :=
  ⟨P.pullbackSubBlock a.toSubBlock, a.pos, by
    obtain ⟨n, hn⟩ := a.exists_eq; obtain ⟨x, hx⟩ := (P n).exists_eq; have hpx : P n x = k := hx
    have hx_supp : x ∈ (P n).support := by
      rw [FinBlock.mem_support_iff, hpx]; exact Nat.ne_of_gt (P n).pos
    refine ⟨x, ?_⟩
    rw [SubBlock.toFinsupp_apply, P.pullbackSubBlock_apply_of_mem_support _ hx_supp]
    have han : a.toSubBlock n = k := hn; rw [han, hpx]; simp⟩

lemma pullbackFinBlock_mem_span (P : BlockSeq k) (a : FinBlock k) :
    P.pullbackFinBlock a ∈ P.span := by
  classical
  let N := a.support.sup id + 1
  obtain ⟨n, hn⟩ := a.exists_eq; have han : a n = k := hn
  have hn_supp : n ∈ a.support := by
    rw [FinBlock.mem_support_iff, han]; exact Nat.ne_of_gt a.pos
  have hn_lt : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn_supp)
  refine mem_span_iff.mpr ⟨N, fun i ↦ k - a i.1, ⟨⟨n, hn_lt⟩, by simp [han]⟩, ?_⟩
  ext x; change P.pullbackSubBlock a.toSubBlock x = (P.take N).comb (fun i ↦ k - a i.1) x
  by_cases hx : ∃ n : ℕ, x ∈ (P n).support
  · obtain ⟨n₀, hn₀⟩ := hx; rw [P.pullbackSubBlock_apply_of_mem_support _ hn₀]
    by_cases hlt : n₀ < N
    · rw [FinBlockSeq.comb_apply_of_mem_support _ _ (n₀ := ⟨n₀, hlt⟩) hn₀]; rfl
    · have hn₀_not : n₀ ∉ a.support :=
        fun h ↦ hlt (Nat.lt_succ_of_le (Finset.le_sup (f := id) h))
      rw [FinBlock.mem_support_iff, not_not] at hn₀_not
      have hle := (P n₀).apply_le x; have ha_val : a.toSubBlock n₀ = 0 := hn₀_not
      rw [FinBlockSeq.comb_apply_of_not_exists_mem_support _ _ (fun i h ↦
        (show i.1 ≠ n₀ by omega) (P.eq_of_mem_support h hn₀)), ha_val, Nat.sub_zero]; omega
  · push Not at hx
    rw [P.pullbackSubBlock_apply_of_not_exists_mem_support _ hx,
      FinBlockSeq.comb_apply_of_not_exists_mem_support _ _ fun i ↦ hx i.1]

lemma pullbackFinBlock_blockLt (P : BlockSeq k) {a b : FinBlock k} (hab : a.BlockLt b) :
    (P.pullbackFinBlock a).BlockLt (P.pullbackFinBlock b) :=
  BlockLt.pullbackSubBlock P hab

/-- Pushed-forward infinite block sequence $\Phi_P(R) = (\Phi_P(r_n))_{n < \omega} \le P$. -/
noncomputable def pullbackSeq (P R : BlockSeq k) : BlockSeq k where
  seq n := P.pullbackFinBlock (R n)
  strictMono_support _ _ hij := P.pullbackFinBlock_blockLt (R.blockLt_of_lt hij)

@[simp]
lemma pullbackSeq_apply (P R : BlockSeq k) (n : ℕ) :
    P.pullbackSeq R n = P.pullbackFinBlock (R n) := by rfl

lemma pullbackSeq_isSubseq (P R : BlockSeq k) : (P.pullbackSeq R).IsSubseq P :=
  fun n ↦ P.pullbackFinBlock_mem_span (R n)

lemma span_pullbackSeq_subset (P R : BlockSeq k) :
    (P.pullbackSeq R).span ⊆ P.pullbackFinBlock '' R.span := by
  intro q hq
  obtain ⟨N, hqN⟩ := mem_span_iff.mp hq
  obtain ⟨exp, ⟨n₀, hn₀⟩, hq_eq⟩ := FinBlockSeq.mem_span_iff.mp hqN
  let rSub : SubBlock k := (R.take N).comb exp
  obtain ⟨x₀, hx₀⟩ := (R n₀.1).exists_eq; have hRx₀ : R n₀.1 x₀ = k := hx₀
  have hx₀_supp : x₀ ∈ (R n₀.1).support := by
    rw [FinBlock.mem_support_iff, hRx₀]; exact Nat.ne_of_gt (R n₀.1).pos
  let r : FinBlock k := ⟨rSub, (R n₀.1).pos, ⟨x₀, by
    change (R.take N).comb exp x₀ = k
    rw [FinBlockSeq.comb_apply_of_mem_support _ _ hx₀_supp, take_apply, hRx₀, hn₀, Nat.sub_zero]⟩⟩
  refine ⟨r, mem_span_iff.mpr ⟨N, exp, ⟨n₀, hn₀⟩, rfl⟩, ?_⟩
  apply FinBlock.toSubBlock_injective; change P.pullbackSubBlock rSub = q.toSubBlock; rw [hq_eq]
  ext x
  by_cases hx : ∃ m : ℕ, x ∈ (P m).support
  · obtain ⟨m₀, hm₀⟩ := hx
    rw [P.pullbackSubBlock_apply_of_mem_support _ hm₀,
      FinBlockSeq.comb_apply ((P.pullbackSeq R).take N) exp x]
    by_cases hm_mem : ∃ n : Fin N, m₀ ∈ (R n.1).support
    · obtain ⟨n₁, hn₁⟩ := hm_mem
      rw [(R.take N).comb_apply_of_mem_support exp hn₁, take_apply]; symm
      rw [Finset.sum_eq_single n₁]
      · change P.pullbackSubBlock (R n₁.1).toSubBlock x - exp n₁ = _
        rw [P.pullbackSubBlock_apply_of_mem_support _ hm₀]
        have := (P m₀).apply_le x; have := (R n₁.1).apply_le m₀
        change P m₀ x - (k - R n₁.1 m₀) - exp n₁ = P m₀ x - (k - (R n₁.1 m₀ - exp n₁)); omega
      · intro n _ hnn
        change P.pullbackSubBlock (R n.1).toSubBlock x - exp n = 0
        rw [P.pullbackSubBlock_apply_of_mem_support _ hm₀]
        have hnot : m₀ ∉ (R n.1).support := fun h ↦ hnn ((R.take N).eq_of_mem_support h hn₁)
        rw [FinBlock.mem_support_iff, not_not] at hnot
        have := (P m₀).apply_le x; have hRn : (R n.1).toSubBlock m₀ = 0 := hnot
        rw [hRn, Nat.sub_zero]; omega
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · push Not at hm_mem
      rw [(R.take N).comb_apply_of_not_exists_mem_support exp hm_mem, Nat.sub_zero]
      have hleP := (P m₀).apply_le x; have hLHS : P m₀ x - k = 0 := by omega
      rw [hLHS]; symm
      exact Finset.sum_eq_zero fun n _ ↦ by
        change P.pullbackSubBlock (R n.1).toSubBlock x - exp n = 0
        rw [P.pullbackSubBlock_apply_of_mem_support _ hm₀]
        have hnot := hm_mem n; rw [FinBlock.mem_support_iff, not_not] at hnot
        have hRn : (R n.1).toSubBlock m₀ = 0 := hnot; rw [hRn, Nat.sub_zero]; omega
  · push Not at hx
    rw [P.pullbackSubBlock_apply_of_not_exists_mem_support _ hx, FinBlockSeq.comb_apply]; symm
    exact Finset.sum_eq_zero fun n _ ↦ by
      change P.pullbackSubBlock (R n.1).toSubBlock x - exp n = 0
      rw [P.pullbackSubBlock_apply_of_not_exists_mem_support _ hx, Nat.zero_sub]

end BlockSeq

end

end Combinatorics
