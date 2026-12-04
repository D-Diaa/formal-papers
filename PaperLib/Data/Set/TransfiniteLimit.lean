/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.LiminfLimsup

import Mathlib.Order.Cover

/-!
# Transfinite Set Limits and Monotone-Antitone Convergence

This module develops lower and upper transfinite set limits (`PaperLib.Set.transfiniteLimInf`,
`PaperLib.Set.transfiniteLimSup`), transfinite set convergence (`PaperLib.Set.IsTransfiniteLimit`,
`PaperLib.Set.HasTransfiniteLimit`, `PaperLib.Set.transfiniteLimit`), minimal-index boundary
behavior, immediate predecessor (`CovBy`) successor limits, Boolean algebra closure, convergence of
families decomposing into an increasing part and a decreasing part, finite-subset stabilization,
concrete convergence and parity-alternating non-convergence examples on `WithTop ℕ`, and
compatibility with `Filter.liminf` and `Filter.limsup` along `Filter.atTop`.

## Main definitions

- `PaperLib.Set.transfiniteLimInf`: lower transfinite set limit
  `⋃ b < a, ⋂ c ∈ Set.Ico b a, E c` over a preordered index type.
- `PaperLib.Set.transfiniteLimSup`: upper transfinite set limit
  `⋂ b < a, ⋃ c ∈ Set.Ico b a, E c` over a preordered index type.
- `PaperLib.Set.IsTransfiniteLimit`: pointwise tail convergence predicate of a family `E` to `L`
  below `a`.
- `PaperLib.Set.HasTransfiniteLimit`: existence predicate for a transfinite set limit of `E` at
  `a`.
- `PaperLib.Set.transfiniteLimit`: canonical transfinite set limit operator (defined as
  `PaperLib.Set.transfiniteLimInf`).

## Main results

- `PaperLib.Set.transfiniteLimInf_eq_iUnion_biInter_Ioo`,
  `PaperLib.Set.transfiniteLimSup_eq_iInter_biUnion_Ioo`,
  `PaperLib.Set.isTransfiniteLimit_iff_subset_limInf_and_limSup_subset`,
  `PaperLib.Set.transfiniteLimInf_subset_transfiniteLimSup`,
  `PaperLib.Set.isTransfiniteLimit_iff_eq_limInf_and_limSup`,
  `PaperLib.Set.IsTransfiniteLimit.unique`: order-theoretic characterizations and uniqueness.
- `PaperLib.Set.transfiniteLimInf_eq_empty_of_forall_not_lt`,
  `PaperLib.Set.transfiniteLimSup_eq_univ_of_forall_not_lt`,
  `PaperLib.Set.not_hasTransfiniteLimit_of_forall_not_lt`: minimal-index boundary guards.
- `PaperLib.Set.transfiniteLimInf_eq_of_covBy`, `PaperLib.Set.transfiniteLimSup_eq_of_covBy`,
  `PaperLib.Set.isTransfiniteLimit_of_covBy`, `PaperLib.Set.transfiniteLimit_eq_of_covBy`:
  immediate-predecessor successor limits.
- `PaperLib.Set.IsTransfiniteLimit.compl`, `PaperLib.Set.IsTransfiniteLimit.union`,
  `PaperLib.Set.IsTransfiniteLimit.inter`, `PaperLib.Set.IsTransfiniteLimit.sdiff`: Boolean algebra
  closure of transfinite set limits.
- `PaperLib.Set.isTransfiniteLimit_union_iUnion_iInter_of_monotone_antitone`,
  `PaperLib.Set.hasTransfiniteLimit_of_monotone_antitone`,
  `PaperLib.Set.transfiniteLimit_eq_union_iUnion_iInter_of_monotone_antitone`,
  `PaperLib.Set.isTransfiniteLimit_iUnion_of_monotone`,
  `PaperLib.Set.isTransfiniteLimit_iInter_of_antitone`: convergence of decomposed increasing and
  decreasing families.
- `PaperLib.Set.IsTransfiniteLimit.eventually_subset_of_finite`,
  `PaperLib.Set.IsTransfiniteLimit.eventually_disjoint_of_finite`: finite-subset stabilization.
- `PaperLib.Set.transfiniteLimInf_withTop_eq_liminf_atTop`,
  `PaperLib.Set.transfiniteLimSup_withTop_eq_limsup_atTop`,
  `PaperLib.Set.iUnion_biInter_Ioi_eq_liminf_atTop`,
  `PaperLib.Set.iInter_biUnion_Ioi_eq_limsup_atTop`,
  `PaperLib.Set.transfiniteLimInf_eq_liminf_atTop_Iio`,
  `PaperLib.Set.transfiniteLimSup_eq_limsup_atTop_Iio`: bridges to `Filter.liminf` and
  `Filter.limsup` along `Filter.atTop`.

## References

* [P. R. Halmos, *Measure Theory*][halmos1950measure] (1950), Springer-Verlag New York, Section 3,
  doi:10.1007/978-1-4684-9440-2, ISBN 978-1-4684-9440-2.

## Tags

transfinite set limit, liminf, limsup, monotone convergence, order filter
-/

public section

namespace PaperLib.Set

open _root_.Set

section Preorder

variable {ι α : Type*} [Preorder ι] {E : ι → Set α} {a : ι} {L A B : Set α} {x : α}

variable (E a) in
/-- Over a preordered index type $\iota$, the lower transfinite set limit
$\bigcup_{b < a} \bigcap_{b \le c < a} E_c$ of a family $E : \iota \to \mathcal{P}(\alpha)$ at
$a \in \iota$. -/
def transfiniteLimInf : Set α :=
  ⋃ b < a, ⋂ c ∈ Ico b a, E c

variable (E a) in
/-- Explicit formula for `PaperLib.Set.transfiniteLimInf` as an indexed union of intersections over
half-open order intervals $[b, a)$. -/
lemma transfiniteLimInf_def :
    transfiniteLimInf E a = ⋃ b < a, ⋂ c ∈ Ico b a, E c := by rfl

/-- Membership characterization for `PaperLib.Set.transfiniteLimInf` of $E$ at $a$ over a preorder
$\iota$: $x$ belongs to the lower transfinite set limit if and only if $x \in E_c$ for all
$c \in [b, a)$ from some threshold $b < a$ onward. -/
@[grind =]
lemma mem_transfiniteLimInf_iff :
    x ∈ transfiniteLimInf E a ↔ ∃ b < a, ∀ c, b ≤ c → c < a → x ∈ E c := by
  simp only [transfiniteLimInf, mem_iUnion, mem_iInter, mem_Ico, exists_prop, and_imp]

variable (E a) in
/-- Over a preordered index type $\iota$, the upper transfinite set limit
$\bigcap_{b < a} \bigcup_{b \le c < a} E_c$ of a family $E : \iota \to \mathcal{P}(\alpha)$ at
$a \in \iota$. -/
def transfiniteLimSup : Set α :=
  ⋂ b < a, ⋃ c ∈ Ico b a, E c

variable (E a) in
/-- Explicit formula for `PaperLib.Set.transfiniteLimSup` as an indexed intersection of unions over
half-open order intervals $[b, a)$. -/
lemma transfiniteLimSup_def :
    transfiniteLimSup E a = ⋂ b < a, ⋃ c ∈ Ico b a, E c := by rfl

/-- Membership characterization for `PaperLib.Set.transfiniteLimSup` of $E$ at $a$ over a preorder
$\iota$: $x$ belongs to the upper transfinite set limit if and only if for every $b < a$ there
exists $c \in [b, a)$ with $x \in E_c$. -/
@[grind =]
lemma mem_transfiniteLimSup_iff :
    x ∈ transfiniteLimSup E a ↔ ∀ b < a, ∃ c, b ≤ c ∧ c < a ∧ x ∈ E c := by
  simp only [transfiniteLimSup, mem_iInter, mem_iUnion, mem_Ico, exists_prop, and_assoc]

/-- Non-membership characterization for `PaperLib.Set.transfiniteLimSup` of $E$ at $a$ over a
preorder $\iota$: $x$ lies outside the upper transfinite set limit if and only if there exists
$b < a$ such that $x \notin E_c$ for all $c \in [b, a)$. -/
lemma notMem_transfiniteLimSup_iff :
    x ∉ transfiniteLimSup E a ↔ ∃ b < a, ∀ c, b ≤ c → c < a → x ∉ E c := by
  simp only [mem_transfiniteLimSup_iff, not_forall, not_exists, not_and, exists_prop]

/-- Over a preorder $\iota$, when $a$ has no immediate predecessor
($\forall b < a, \exists c, b < c \land c < a$), `PaperLib.Set.transfiniteLimInf` for $E$ at $a$
coincides with the strict-interval formula $\bigcup_{b < a} \bigcap_{b < c < a} E_c$. -/
theorem transfiniteLimInf_eq_iUnion_biInter_Ioo (h_lim : ∀ b < a, ∃ c, b < c ∧ c < a) :
    transfiniteLimInf E a = ⋃ b < a, ⋂ c ∈ Ioo b a, E c := by
  ext y
  simp only [mem_transfiniteLimInf_iff, mem_iUnion, mem_iInter, mem_Ioo, exists_prop, and_imp]
  refine ⟨fun ⟨b, hba, hb⟩ ↦ ⟨b, hba, fun c hbc hca ↦ hb c hbc.le hca⟩, fun ⟨b, hba, hb⟩ ↦ ?_⟩
  obtain ⟨b', hbb', hb'a⟩ := h_lim b hba
  exact ⟨b', hb'a, fun c hb'c hca ↦ hb c (hbb'.trans_le hb'c) hca⟩

/-- Over a preorder $\iota$, when $a$ has no immediate predecessor
($\forall b < a, \exists c, b < c \land c < a$), `PaperLib.Set.transfiniteLimSup` for $E$ at $a$
coincides with the strict-interval formula $\bigcap_{b < a} \bigcup_{b < c < a} E_c$. -/
theorem transfiniteLimSup_eq_iInter_biUnion_Ioo (h_lim : ∀ b < a, ∃ c, b < c ∧ c < a) :
    transfiniteLimSup E a = ⋂ b < a, ⋃ c ∈ Ioo b a, E c := by
  ext y
  simp only [mem_transfiniteLimSup_iff, mem_iInter, mem_iUnion, mem_Ioo, exists_prop]
  refine ⟨fun h b hba ↦ ?_, fun h b hba ↦ ?_⟩
  · obtain ⟨b', hbb', hb'a⟩ := h_lim b hba
    obtain ⟨c, hb'c, hca, hyc⟩ := h b' hb'a
    exact ⟨c, ⟨hbb'.trans_le hb'c, hca⟩, hyc⟩
  · obtain ⟨c, ⟨hbc, hca⟩, hyc⟩ := h b hba
    exact ⟨c, hbc.le, hca, hyc⟩

variable (E a L) in
/-- Over a preordered index type $\iota$, a set $L \subseteq \alpha$ is a transfinite limit of
$E$ at $a$ if every $x \in L$ belongs to $E_c$ on some tail $[b, a)$ with $b < a$ and every
$x \notin L$ lies outside $E_c$ on some tail $[b, a)$ with $b < a$. -/
def IsTransfiniteLimit : Prop :=
  (∀ x ∈ L, ∃ b < a, ∀ c, b ≤ c → c < a → x ∈ E c) ∧
    (∀ x ∉ L, ∃ b < a, ∀ c, b ≤ c → c < a → x ∉ E c)

/-- Pointwise tail characterization of `PaperLib.Set.IsTransfiniteLimit` over a preorder $\iota$. -/
@[grind =]
lemma isTransfiniteLimit_iff :
    IsTransfiniteLimit E a L ↔
      (∀ x ∈ L, ∃ b < a, ∀ c, b ≤ c → c < a → x ∈ E c) ∧
        (∀ x ∉ L, ∃ b < a, ∀ c, b ≤ c → c < a → x ∉ E c) := by rfl

/-- Over a preorder $\iota$, `PaperLib.Set.IsTransfiniteLimit` for $E$, $a$, and $L$ holds if and
only if $L \subseteq \underline{\lim}_{b < a} E_b$ and $\overline{\lim}_{b < a} E_b \subseteq L$. -/
theorem isTransfiniteLimit_iff_subset_limInf_and_limSup_subset :
    IsTransfiniteLimit E a L ↔ L ⊆ transfiniteLimInf E a ∧ transfiniteLimSup E a ⊆ L := by
  simp only [IsTransfiniteLimit, subset_def, mem_transfiniteLimInf_iff]
  refine and_congr_right' ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · by_contra hyL
    exact (notMem_transfiniteLimSup_iff.2 (h y hyL)) hy
  · exact notMem_transfiniteLimSup_iff.1 fun hyS ↦ hy (h y hyS)

variable (E a) in
/-- Over a preordered index type $\iota$, a family $E : \iota \to \mathcal{P}(\alpha)$ has a
transfinite limit at $a \in \iota$ if $\overline{\lim}_{b < a} E_b \subseteq
\underline{\lim}_{b < a} E_b$. -/
def HasTransfiniteLimit : Prop :=
  transfiniteLimSup E a ⊆ transfiniteLimInf E a

/-- Inclusion characterization of `PaperLib.Set.HasTransfiniteLimit` over a preorder $\iota$. -/
@[grind =]
lemma hasTransfiniteLimit_iff :
    HasTransfiniteLimit E a ↔ transfiniteLimSup E a ⊆ transfiniteLimInf E a := by rfl

variable (E a) in
/-- Over a preordered index type $\iota$, the transfinite limit operator $\lim_{b < a} E_b$ of a
family $E : \iota \to \mathcal{P}(\alpha)$ at $a \in \iota$, defined as
`PaperLib.Set.transfiniteLimInf`. -/
def transfiniteLimit : Set α :=
  transfiniteLimInf E a

variable (E a) in
/-- Explicit definition of `PaperLib.Set.transfiniteLimit` as `PaperLib.Set.transfiniteLimInf`. -/
lemma transfiniteLimit_def :
    transfiniteLimit E a = transfiniteLimInf E a := by rfl

/-- Membership characterization for `PaperLib.Set.transfiniteLimit` of $E$ at $a$ over a preorder
$\iota$. -/
@[grind =]
lemma mem_transfiniteLimit_iff :
    x ∈ transfiniteLimit E a ↔ ∃ b < a, ∀ c, b ≤ c → c < a → x ∈ E c :=
  mem_transfiniteLimInf_iff

/-- Over a preorder $\iota$, if $L$ is a transfinite limit of $E$ at $a$, then $E$ has a
transfinite limit at $a$. -/
theorem IsTransfiniteLimit.hasTransfiniteLimit (h : IsTransfiniteLimit E a L) :
    HasTransfiniteLimit E a := by
  rw [isTransfiniteLimit_iff_subset_limInf_and_limSup_subset] at h
  exact h.2.trans h.1

/-- Over a preorder $\iota$, if $E$ has a transfinite limit at $a$, then
`PaperLib.Set.transfiniteLimit` is a transfinite limit of $E$ at $a$. -/
theorem HasTransfiniteLimit.isTransfiniteLimit (h : HasTransfiniteLimit E a) :
    IsTransfiniteLimit E a (transfiniteLimit E a) :=
  isTransfiniteLimit_iff_subset_limInf_and_limSup_subset.2 ⟨Subset.rfl, h⟩

/-- Over a preorder $\iota$, a family $E$ has a transfinite limit at $a$ if and only if there
exists a set $L$ that is a transfinite limit of $E$ at $a$. -/
theorem hasTransfiniteLimit_iff_exists_isTransfiniteLimit :
    HasTransfiniteLimit E a ↔ ∃ L, IsTransfiniteLimit E a L :=
  ⟨fun h ↦ ⟨transfiniteLimit E a, h.isTransfiniteLimit⟩, fun ⟨_, h⟩ ↦ h.hasTransfiniteLimit⟩

/-- Over a preorder $\iota$, any element $x \in L$ of a transfinite limit $L$ of $E$ at $a$
belongs to $E_c$ for all $c \in [b, a)$ from some threshold $b < a$ onward. -/
theorem IsTransfiniteLimit.eventually_mem (h : IsTransfiniteLimit E a L) (hx : x ∈ L) :
    ∃ b < a, ∀ c, b ≤ c → c < a → x ∈ E c :=
  h.1 x hx

/-- Over a preorder $\iota$, any element $x \notin L$ outside a transfinite limit $L$ of $E$ at $a$
lies outside $E_c$ for all $c \in [b, a)$ from some threshold $b < a$ onward. -/
theorem IsTransfiniteLimit.eventually_notMem (h : IsTransfiniteLimit E a L) (hx : x ∉ L) :
    ∃ b < a, ∀ c, b ≤ c → c < a → x ∉ E c :=
  h.2 x hx

/-- At a minimal index $a$ ($\forall b, \neg\, b < a$) of a preorder $\iota$, the lower transfinite
set limit `PaperLib.Set.transfiniteLimInf` is empty. -/
theorem transfiniteLimInf_eq_empty_of_forall_not_lt (hmin : ∀ b, ¬ b < a) :
    transfiniteLimInf E a = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨b, hba, -⟩ := mem_transfiniteLimInf_iff.1 hy
  exact hmin b hba

/-- At a minimal index $a$ ($\forall b, \neg\, b < a$) of a preorder $\iota$, the upper transfinite
set limit `PaperLib.Set.transfiniteLimSup` equals `Set.univ`. -/
theorem transfiniteLimSup_eq_univ_of_forall_not_lt (hmin : ∀ b, ¬ b < a) :
    transfiniteLimSup E a = univ := by
  rw [eq_univ_iff_forall]
  intro y
  rw [mem_transfiniteLimSup_iff]
  intro b hba
  exact (hmin b hba).elim

/-- Over a nonempty carrier $\alpha$, at a minimal index $a$ ($\forall b, \neg\, b < a$) of a
preorder $\iota$, no family $E : \iota \to \mathcal{P}(\alpha)$ has a transfinite limit at $a$. -/
theorem not_hasTransfiniteLimit_of_forall_not_lt [Nonempty α] (hmin : ∀ b, ¬ b < a) :
    ¬ HasTransfiniteLimit E a := by
  intro h
  rw [hasTransfiniteLimit_iff, transfiniteLimSup_eq_univ_of_forall_not_lt hmin,
    transfiniteLimInf_eq_empty_of_forall_not_lt hmin, univ_subset_iff] at h
  exact univ_nonempty.ne_empty h.symm

/-- Over a preorder $\iota$, the complement of `PaperLib.Set.transfiniteLimInf` of $E$ at $a$ equals
`PaperLib.Set.transfiniteLimSup` of the pointwise complement family $b \mapsto E_b^{\mathrm{c}}$ at
$a$. -/
theorem compl_transfiniteLimInf :
    (transfiniteLimInf E a)ᶜ = transfiniteLimSup (fun b ↦ (E b)ᶜ) a := by
  simp only [transfiniteLimInf_def, transfiniteLimSup_def, compl_iUnion, compl_iInter]

/-- Over a preorder $\iota$, the complement of `PaperLib.Set.transfiniteLimSup` of $E$ at $a$ equals
`PaperLib.Set.transfiniteLimInf` of the pointwise complement family $b \mapsto E_b^{\mathrm{c}}$ at
$a$. -/
theorem compl_transfiniteLimSup :
    (transfiniteLimSup E a)ᶜ = transfiniteLimInf (fun b ↦ (E b)ᶜ) a := by
  simp only [transfiniteLimSup_def, transfiniteLimInf_def, compl_iInter, compl_iUnion]

/-- Over a preorder $\iota$, transfinite set limits commute with complementation: if $L$ is a
transfinite limit of $E$ at $a$, then $L^{\mathrm{c}}$ is a transfinite limit of
$b \mapsto E_b^{\mathrm{c}}$ at $a$. -/
theorem IsTransfiniteLimit.compl (h : IsTransfiniteLimit E a L) :
    IsTransfiniteLimit (fun b ↦ (E b)ᶜ) a Lᶜ := by
  refine ⟨fun y hy ↦ h.eventually_notMem hy, fun y hy ↦ ?_⟩
  obtain ⟨b, hba, hb⟩ := h.eventually_mem (notMem_compl_iff.1 hy)
  exact ⟨b, hba, fun c hbc hca ↦ notMem_compl_iff.2 (hb c hbc hca)⟩

/-- Over a preorder $\iota$, the pointwise complement family $b \mapsto E_b^{\mathrm{c}}$ has a
transfinite limit at $a$ if and only if $E$ has a transfinite limit at $a$. -/
@[simp]
theorem hasTransfiniteLimit_compl_iff :
    HasTransfiniteLimit (fun b ↦ (E b)ᶜ) a ↔ HasTransfiniteLimit E a := by
  rw [hasTransfiniteLimit_iff, hasTransfiniteLimit_iff, ← compl_transfiniteLimInf,
    ← compl_transfiniteLimSup, compl_subset_compl]

/-- Over a preorder $\iota$, if $L$ is a transfinite limit of $E$ at $a$ and $E_b \subseteq A$ for
all $b < a$, then $L \subseteq A$. -/
theorem IsTransfiniteLimit.subset_of_forall_subset
    (hL : IsTransfiniteLimit E a L) (h_sub : ∀ b < a, E b ⊆ A) : L ⊆ A := by
  intro y hyL
  obtain ⟨b, hba, hb⟩ := hL.eventually_mem hyL
  exact h_sub b hba (hb b le_rfl hba)

/-- Over a preorder $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), if
$E_b \subseteq A \cup B$ for all $b < a$, $E_b \cap A$ is $\subseteq$-increasing in $b < a$, and
$E_b \cap B$ is $\subseteq$-decreasing in $b < a$, then $E$ has transfinite limit
$\bigl(\bigcup_{b < a} (E_b \cap A)\bigr) \cup \bigl(\bigcap_{b < a} (E_b \cap B)\bigr)$ at $a$. -/
theorem isTransfiniteLimit_union_iUnion_iInter_of_monotone_antitone (ha : ∃ b, b < a)
    (h_sub : ∀ b < a, E b ⊆ A ∪ B)
    (h_inc : ∀ ⦃b c⦄, b ≤ c → c < a → E b ∩ A ⊆ E c ∩ A)
    (h_dec : ∀ ⦃b c⦄, b ≤ c → c < a → E c ∩ B ⊆ E b ∩ B) :
    IsTransfiniteLimit E a ((⋃ b < a, E b ∩ A) ∪ (⋂ b < a, E b ∩ B)) := by
  obtain ⟨b₀, hb₀a⟩ := ha
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hy with hyA | hyB
    · simp only [mem_iUnion, exists_prop] at hyA
      obtain ⟨b, hba, hyb⟩ := hyA
      exact ⟨b, hba, fun c hbc hca ↦ (h_inc hbc hca hyb).1⟩
    · simp only [mem_iInter] at hyB
      exact ⟨b₀, hb₀a, fun c _ hca ↦ (hyB c hca).1⟩
  · rw [mem_union, not_or] at hy
    have hyA : ∀ b < a, y ∉ E b ∩ A := fun b hba hybA ↦
      hy.1 (mem_iUnion₂.2 ⟨b, hba, hybA⟩)
    have hyB_ex : ∃ b₁ < a, y ∉ E b₁ ∩ B := by
      by_contra! h_all
      exact hy.2 (mem_iInter₂.2 h_all)
    obtain ⟨b₁, hb₁a, hyB⟩ := hyB_ex
    refine ⟨b₁, hb₁a, fun c hbc hca hyc ↦ ?_⟩
    rcases h_sub c hca hyc with hy_in_A | hy_in_B
    · exact hyA c hca ⟨hyc, hy_in_A⟩
    · exact hyB (h_dec hbc hca ⟨hyc, hy_in_B⟩)

/-- Over a preorder $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), if
$E_b \subseteq A \cup B$ for all $b < a$, $E_b \cap A$ is $\subseteq$-increasing in $b < a$, and
$E_b \cap B$ is $\subseteq$-decreasing in $b < a$, then $E$ has a transfinite limit at $a$. -/
theorem hasTransfiniteLimit_of_monotone_antitone (ha : ∃ b, b < a)
    (h_sub : ∀ b < a, E b ⊆ A ∪ B)
    (h_inc : ∀ ⦃b c⦄, b ≤ c → c < a → E b ∩ A ⊆ E c ∩ A)
    (h_dec : ∀ ⦃b c⦄, b ≤ c → c < a → E c ∩ B ⊆ E b ∩ B) :
    HasTransfiniteLimit E a :=
  (isTransfiniteLimit_union_iUnion_iInter_of_monotone_antitone ha h_sub h_inc
    h_dec).hasTransfiniteLimit

/-- Over a preorder $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), when $A$ and $B$ are
disjoint, intersecting
$\bigl(\bigcup_{b < a} (E_b \cap A)\bigr) \cup \bigl(\bigcap_{b < a} (E_b \cap B)\bigr)$ with $A$
recovers $\bigcup_{b < a} (E_b \cap A)$. -/
theorem union_iUnion_iInter_inter_left_of_disjoint (ha : ∃ b, b < a) (hdj : Disjoint A B) :
    ((⋃ b < a, E b ∩ A) ∪ (⋂ b < a, E b ∩ B)) ∩ A = ⋃ b < a, E b ∩ A := by
  obtain ⟨b₀, hb₀a⟩ := ha
  ext y
  simp only [mem_inter_iff, mem_union, mem_iUnion, mem_iInter]
  refine ⟨?_, fun ⟨b, hba, hyE, hyA⟩ ↦ ⟨Or.inl ⟨b, hba, hyE, hyA⟩, hyA⟩⟩
  rintro ⟨⟨b, hba, hyE, hyA⟩ | hyB, hyA⟩
  · exact ⟨b, hba, hyE, hyA⟩
  · exact (hdj.ne_of_mem hyA (hyB b₀ hb₀a).2 rfl).elim

/-- Over a preorder $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), when $A$ and $B$ are
disjoint, intersecting
$\bigl(\bigcup_{b < a} (E_b \cap A)\bigr) \cup \bigl(\bigcap_{b < a} (E_b \cap B)\bigr)$ with $B$
recovers $\bigcap_{b < a} (E_b \cap B)$. -/
theorem union_iUnion_iInter_inter_right_of_disjoint (ha : ∃ b, b < a) (hdj : Disjoint A B) :
    ((⋃ b < a, E b ∩ A) ∪ (⋂ b < a, E b ∩ B)) ∩ B = ⋂ b < a, E b ∩ B := by
  obtain ⟨b₀, hb₀a⟩ := ha
  ext y
  simp only [mem_inter_iff, mem_union, mem_iUnion, mem_iInter]
  refine ⟨?_, fun hyB ↦ ⟨Or.inr hyB, (hyB b₀ hb₀a).2⟩⟩
  rintro ⟨⟨_, _, _, hyA⟩ | hyB, hyB'⟩
  · exact (hdj.ne_of_mem hyA hyB' rfl).elim
  · exact hyB

/-- Over a preorder $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), if $E_b$ is
$\subseteq$-increasing for $b < a$, then $E$ has transfinite limit $\bigcup_{b < a} E_b$ at $a$. -/
theorem isTransfiniteLimit_iUnion_of_monotone (ha : ∃ b, b < a)
    (h_inc : ∀ ⦃b c⦄, b ≤ c → c < a → E b ⊆ E c) :
    IsTransfiniteLimit E a (⋃ b < a, E b) := by
  obtain ⟨b₀, hb₀a⟩ := ha
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨b, hba, hyb⟩ := mem_iUnion₂.1 hy
    exact ⟨b, hba, fun c hbc hca ↦ h_inc hbc hca hyb⟩
  · exact ⟨b₀, hb₀a, fun c _ hca hyc ↦ hy (mem_iUnion₂.2 ⟨c, hca, hyc⟩)⟩

/-- Over a preorder $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), if $E_b$ is
$\subseteq$-decreasing for $b < a$, then $E$ has transfinite limit $\bigcap_{b < a} E_b$ at $a$. -/
theorem isTransfiniteLimit_iInter_of_antitone (ha : ∃ b, b < a)
    (h_dec : ∀ ⦃b c⦄, b ≤ c → c < a → E c ⊆ E b) :
    IsTransfiniteLimit E a (⋂ b < a, E b) := by
  obtain ⟨b₀, hb₀a⟩ := ha
  refine ⟨fun y hy ↦ ⟨b₀, hb₀a, fun c _ hca ↦ mem_iInter₂.1 hy c hca⟩, fun y hy ↦ ?_⟩
  have hex : ∃ b < a, y ∉ E b := by
    by_contra! h_all
    exact hy (mem_iInter₂.2 h_all)
  obtain ⟨b, hba, hyb⟩ := hex
  exact ⟨b, hba, fun c hbc hca hyc ↦ hyb (h_dec hbc hca hyc)⟩

end Preorder

section LinearOrder

variable {ι α : Type*} [LinearOrder ι] {E E₁ E₂ : ι → Set α} {a : ι} {L L₁ L₂ A B F : Set α}
  {x : α}

/-- In a linear order $\iota$, the lower transfinite set limit is contained in the upper
transfinite set limit: $\underline{\lim}_{b < a} E_b \subseteq \overline{\lim}_{b < a} E_b$. -/
theorem transfiniteLimInf_subset_transfiniteLimSup :
    transfiniteLimInf E a ⊆ transfiniteLimSup E a := by
  intro y hy
  rw [mem_transfiniteLimInf_iff] at hy
  rw [mem_transfiniteLimSup_iff]
  obtain ⟨b₁, hb₁a, hb₁⟩ := hy
  intro b₂ hb₂a
  exact ⟨max b₁ b₂, le_max_right b₁ b₂, max_lt hb₁a hb₂a,
    hb₁ (max b₁ b₂) (le_max_left b₁ b₂) (max_lt hb₁a hb₂a)⟩

/-- In a linear order $\iota$, $L$ is a transfinite limit of $E$ at $a$ if and only if both
`PaperLib.Set.transfiniteLimInf` and `PaperLib.Set.transfiniteLimSup` equal $L$. -/
theorem isTransfiniteLimit_iff_eq_limInf_and_limSup :
    IsTransfiniteLimit E a L ↔ transfiniteLimInf E a = L ∧ L = transfiniteLimSup E a := by
  rw [isTransfiniteLimit_iff_subset_limInf_and_limSup_subset]
  have hsub := transfiniteLimInf_subset_transfiniteLimSup (E := E) (a := a)
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨subset_antisymm (hsub.trans h₂) h₁, subset_antisymm (h₁.trans hsub) h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm.subset, h₂.symm.subset⟩⟩

/-- In a linear order $\iota$, $E$ has a transfinite limit at $a$ if and only if
`PaperLib.Set.transfiniteLimInf` and `PaperLib.Set.transfiniteLimSup` coincide. -/
theorem hasTransfiniteLimit_iff_limInf_eq_limSup :
    HasTransfiniteLimit E a ↔ transfiniteLimInf E a = transfiniteLimSup E a :=
  ⟨subset_antisymm transfiniteLimInf_subset_transfiniteLimSup, fun h ↦ h.symm.subset⟩

/-- In a linear order $\iota$, a transfinite limit of $E$ at $a$ is unique whenever it exists. -/
theorem IsTransfiniteLimit.unique (h₁ : IsTransfiniteLimit E a L₁)
    (h₂ : IsTransfiniteLimit E a L₂) : L₁ = L₂ := by
  rw [(isTransfiniteLimit_iff_eq_limInf_and_limSup.1 h₁).1.symm,
    (isTransfiniteLimit_iff_eq_limInf_and_limSup.1 h₂).1.symm]

/-- In a linear order $\iota$, if $L$ is a transfinite limit of $E$ at $a$, then $L$ equals
`PaperLib.Set.transfiniteLimit`. -/
theorem IsTransfiniteLimit.eq_transfiniteLimit (h : IsTransfiniteLimit E a L) :
    L = transfiniteLimit E a :=
  (isTransfiniteLimit_iff_eq_limInf_and_limSup.1 h).1.symm

/-- In a linear order $\iota$, $L$ is a transfinite limit of $E$ at $a$ if and only if $E$ has a
transfinite limit at $a$ and $L$ equals `PaperLib.Set.transfiniteLimit`. -/
theorem isTransfiniteLimit_iff_hasTransfiniteLimit_and_eq :
    IsTransfiniteLimit E a L ↔ HasTransfiniteLimit E a ∧ L = transfiniteLimit E a :=
  ⟨fun h ↦ ⟨h.hasTransfiniteLimit, h.eq_transfiniteLimit⟩,
    fun ⟨h, hEq⟩ ↦ hEq ▸ h.isTransfiniteLimit⟩

/-- In a linear order $\iota$, an element $x$ belongs to a transfinite limit $L$ of $E$ at $a$ if
and only if $x \in E_c$ for all $c \in [b, a)$ from some threshold $b < a$ onward. -/
theorem IsTransfiniteLimit.mem_iff_eventually_mem (h : IsTransfiniteLimit E a L) :
    x ∈ L ↔ ∃ b < a, ∀ c, b ≤ c → c < a → x ∈ E c := by
  rw [h.eq_transfiniteLimit, mem_transfiniteLimit_iff]

/-- In a linear order $\iota$, an element $x$ belongs to a transfinite limit $L$ of $E$ at $a$ if
and only if for every $b < a$ there exists $c \in [b, a)$ with $x \in E_c$. -/
theorem IsTransfiniteLimit.mem_iff_frequently_mem (h : IsTransfiniteLimit E a L) :
    x ∈ L ↔ ∀ b < a, ∃ c, b ≤ c ∧ c < a ∧ x ∈ E c := by
  rw [(isTransfiniteLimit_iff_eq_limInf_and_limSup.1 h).2, mem_transfiniteLimSup_iff]

/-- In a linear order $\iota$, if $a$ covers $b$ ($b \lessdot a$, so $b$ is the immediate
predecessor of $a$), then the lower transfinite set limit of $E$ at $a$ equals $E_b$. -/
theorem transfiniteLimInf_eq_of_covBy {b : ι} (hba : b ⋖ a) :
    transfiniteLimInf E a = E b := by
  ext y
  rw [transfiniteLimInf_def]
  simp only [mem_iUnion, mem_iInter, exists_prop]
  refine ⟨fun ⟨c, hca, hc⟩ ↦ hc b ⟨hba.le_of_lt hca, hba.lt⟩, fun hyb ↦ ⟨b, hba.lt, fun c hc ↦ ?_⟩⟩
  rw [hba.Ico_eq, mem_singleton_iff] at hc
  exact hc ▸ hyb

/-- In a linear order $\iota$, if $a$ covers $b$ ($b \lessdot a$, so $b$ is the immediate
predecessor of $a$), then the upper transfinite set limit of $E$ at $a$ equals $E_b$. -/
theorem transfiniteLimSup_eq_of_covBy {b : ι} (hba : b ⋖ a) :
    transfiniteLimSup E a = E b := by
  ext y
  rw [transfiniteLimSup_def]
  simp only [mem_iInter, mem_iUnion, exists_prop]
  refine ⟨fun hy ↦ ?_, fun hyb c hca ↦ ⟨b, ⟨hba.le_of_lt hca, hba.lt⟩, hyb⟩⟩
  obtain ⟨c, hc, hyc⟩ := hy b hba.lt
  rw [hba.Ico_eq, mem_singleton_iff] at hc
  exact hc ▸ hyc

/-- In a linear order $\iota$, if $a$ covers $b$ ($b \lessdot a$), then $E$ has transfinite limit
$E_b$ at the successor index $a$. -/
theorem isTransfiniteLimit_of_covBy {b : ι} (hba : b ⋖ a) :
    IsTransfiniteLimit E a (E b) :=
  isTransfiniteLimit_iff_eq_limInf_and_limSup.2
    ⟨transfiniteLimInf_eq_of_covBy hba, (transfiniteLimSup_eq_of_covBy hba).symm⟩

/-- In a linear order $\iota$, if $a$ covers $b$ ($b \lessdot a$), then $E$ has a transfinite limit
at the successor index $a$. -/
theorem hasTransfiniteLimit_of_covBy {b : ι} (hba : b ⋖ a) :
    HasTransfiniteLimit E a :=
  (isTransfiniteLimit_of_covBy hba).hasTransfiniteLimit

/-- In a linear order $\iota$, if $a$ covers $b$ ($b \lessdot a$), then
`PaperLib.Set.transfiniteLimit` of $E$ at $a$ equals $E_b$. -/
theorem transfiniteLimit_eq_of_covBy {b : ι} (hba : b ⋖ a) :
    transfiniteLimit E a = E b :=
  (isTransfiniteLimit_of_covBy hba).eq_transfiniteLimit.symm

/-- In a linear order $\iota$, transfinite set limits are closed under binary unions: if $L_1$ and
$L_2$ are transfinite limits of $E_1$ and $E_2$ at $a$, then $L_1 \cup L_2$ is the transfinite
limit of $b \mapsto E_1(b) \cup E_2(b)$ at $a$. -/
theorem IsTransfiniteLimit.union (h₁ : IsTransfiniteLimit E₁ a L₁)
    (h₂ : IsTransfiniteLimit E₂ a L₂) :
    IsTransfiniteLimit (fun b ↦ E₁ b ∪ E₂ b) a (L₁ ∪ L₂) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hy with hy₁ | hy₂
    · obtain ⟨b, hba, hb⟩ := h₁.eventually_mem hy₁
      exact ⟨b, hba, fun c hbc hca ↦ Or.inl (hb c hbc hca)⟩
    · obtain ⟨b, hba, hb⟩ := h₂.eventually_mem hy₂
      exact ⟨b, hba, fun c hbc hca ↦ Or.inr (hb c hbc hca)⟩
  · rw [mem_union, not_or] at hy
    obtain ⟨b₁, hb₁a, hb₁⟩ := h₁.eventually_notMem hy.1
    obtain ⟨b₂, hb₂a, hb₂⟩ := h₂.eventually_notMem hy.2
    refine ⟨max b₁ b₂, max_lt hb₁a hb₂a, fun c hbc hca hyc ↦ ?_⟩
    rcases hyc with hyc₁ | hyc₂
    · exact hb₁ c ((le_max_left b₁ b₂).trans hbc) hca hyc₁
    · exact hb₂ c ((le_max_right b₁ b₂).trans hbc) hca hyc₂

/-- In a linear order $\iota$, transfinite set limits are closed under binary intersections: if
$L_1$ and $L_2$ are transfinite limits of $E_1$ and $E_2$ at $a$, then $L_1 \cap L_2$ is the
transfinite limit of $b \mapsto E_1(b) \cap E_2(b)$ at $a$. -/
theorem IsTransfiniteLimit.inter (h₁ : IsTransfiniteLimit E₁ a L₁)
    (h₂ : IsTransfiniteLimit E₂ a L₂) :
    IsTransfiniteLimit (fun b ↦ E₁ b ∩ E₂ b) a (L₁ ∩ L₂) := by
  simpa only [compl_union, compl_compl] using (h₁.compl.union h₂.compl).compl

/-- In a linear order $\iota$, transfinite set limits are closed under set difference: if $L_1$ and
$L_2$ are transfinite limits of $E_1$ and $E_2$ at $a$, then $L_1 \setminus L_2$ is the transfinite
limit of $b \mapsto E_1(b) \setminus E_2(b)$ at $a$. -/
theorem IsTransfiniteLimit.sdiff (h₁ : IsTransfiniteLimit E₁ a L₁)
    (h₂ : IsTransfiniteLimit E₂ a L₂) :
    IsTransfiniteLimit (fun b ↦ E₁ b \ E₂ b) a (L₁ \ L₂) := by
  simpa only [← sdiff_eq] using h₁.inter h₂.compl

/-- In a linear order $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), if
$E_b \subseteq A \cup B$ for all $b < a$, $E_b \cap A$ is $\subseteq$-increasing in $b < a$, and
$E_b \cap B$ is $\subseteq$-decreasing in $b < a$, then `PaperLib.Set.transfiniteLimit` of $E$ at
$a$ equals $\bigl(\bigcup_{b < a} (E_b \cap A)\bigr) \cup \bigl(\bigcap_{b < a} (E_b \cap B)\bigr)$.
-/
theorem transfiniteLimit_eq_union_iUnion_iInter_of_monotone_antitone (ha : ∃ b, b < a)
    (h_sub : ∀ b < a, E b ⊆ A ∪ B)
    (h_inc : ∀ ⦃b c⦄, b ≤ c → c < a → E b ∩ A ⊆ E c ∩ A)
    (h_dec : ∀ ⦃b c⦄, b ≤ c → c < a → E c ∩ B ⊆ E b ∩ B) :
    transfiniteLimit E a = (⋃ b < a, E b ∩ A) ∪ (⋂ b < a, E b ∩ B) :=
  (isTransfiniteLimit_union_iUnion_iInter_of_monotone_antitone ha h_sub h_inc
    h_dec).eq_transfiniteLimit.symm

/-- In a linear order $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), if $E_b$ is
$\subseteq$-increasing for $b < a$, then `PaperLib.Set.transfiniteLimit` of $E$ at $a$ equals
$\bigcup_{b < a} E_b$. -/
theorem transfiniteLimit_eq_iUnion_of_monotone (ha : ∃ b, b < a)
    (h_inc : ∀ ⦃b c⦄, b ≤ c → c < a → E b ⊆ E c) :
    transfiniteLimit E a = ⋃ b < a, E b :=
  (isTransfiniteLimit_iUnion_of_monotone ha h_inc).eq_transfiniteLimit.symm

/-- In a linear order $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), if $E_b$ is
$\subseteq$-decreasing for $b < a$, then `PaperLib.Set.transfiniteLimit` of $E$ at $a$ equals
$\bigcap_{b < a} E_b$. -/
theorem transfiniteLimit_eq_iInter_of_antitone (ha : ∃ b, b < a)
    (h_dec : ∀ ⦃b c⦄, b ≤ c → c < a → E c ⊆ E b) :
    transfiniteLimit E a = ⋂ b < a, E b :=
  (isTransfiniteLimit_iInter_of_antitone ha h_dec).eq_transfiniteLimit.symm

/-- In a linear order $\iota$, if $L_1$ and $L_2$ are transfinite limits of $E_1$ and $E_2$ at $a$
and $E_{1, b}$ is disjoint from $E_{2, b}$ for all $b < a$, then $L_1$ is disjoint from $L_2$. -/
theorem IsTransfiniteLimit.disjoint_of_forall_disjoint
    (h₁ : IsTransfiniteLimit E₁ a L₁) (h₂ : IsTransfiniteLimit E₂ a L₂)
    (hdj : ∀ b < a, Disjoint (E₁ b) (E₂ b)) : Disjoint L₁ L₂ := by
  rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
  rintro y ⟨hy₁, hy₂⟩
  obtain ⟨b₁, hb₁a, hb₁⟩ := h₁.eventually_mem hy₁
  obtain ⟨b₂, hb₂a, hb₂⟩ := h₂.eventually_mem hy₂
  have hma : max b₁ b₂ < a := max_lt hb₁a hb₂a
  exact (hdj (max b₁ b₂) hma).ne_of_mem
    (hb₁ (max b₁ b₂) (le_max_left b₁ b₂) hma)
    (hb₂ (max b₁ b₂) (le_max_right b₁ b₂) hma) rfl

/-- In a linear order $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), every finite subset
$F \subseteq L$ of the transfinite limit $L$ of $E$ at $a$ satisfies $F \subseteq E_c$ for all
$c \in [b, a)$ from some threshold $b < a$ onward. -/
theorem IsTransfiniteLimit.eventually_subset_of_finite (ha : ∃ b, b < a)
    (hL : IsTransfiniteLimit E a L) (hF : F.Finite) (hFL : F ⊆ L) :
    ∃ b < a, ∀ c, b ≤ c → c < a → F ⊆ E c := by
  refine Finite.induction_on_subset F hF ?_ fun {y s} hyF _ _ ⟨b₁, hb₁a, hb₁⟩ ↦ ?_
  · obtain ⟨b₀, hb₀a⟩ := ha
    exact ⟨b₀, hb₀a, fun _ _ _ ↦ empty_subset _⟩
  · obtain ⟨b₂, hb₂a, hb₂⟩ := hL.eventually_mem (hFL hyF)
    refine ⟨max b₁ b₂, max_lt hb₁a hb₂a, fun c hbc hca ↦ insert_subset ?_ ?_⟩
    · exact hb₂ c ((le_max_right b₁ b₂).trans hbc) hca
    · exact hb₁ c ((le_max_left b₁ b₂).trans hbc) hca

/-- In a linear order $\iota$ at a non-minimal index $a$ ($\exists b, b < a$), every finite subset
$F \subseteq \alpha$ disjoint from the transfinite limit $L$ of $E$ at $a$ is disjoint from $E_c$
for all $c \in [b, a)$ from some threshold $b < a$ onward. -/
theorem IsTransfiniteLimit.eventually_disjoint_of_finite (ha : ∃ b, b < a)
    (hL : IsTransfiniteLimit E a L) (hF : F.Finite) (hdj : Disjoint F L) :
    ∃ b < a, ∀ c, b ≤ c → c < a → Disjoint F (E c) := by
  refine Finite.induction_on_subset F hF ?_ fun {y s} hyF _ _ ⟨b₁, hb₁a, hb₁⟩ ↦ ?_
  · obtain ⟨b₀, hb₀a⟩ := ha
    exact ⟨b₀, hb₀a, fun _ _ _ ↦ empty_disjoint _⟩
  · have hyL : y ∉ L := disjoint_left.1 hdj hyF
    obtain ⟨b₂, hb₂a, hb₂⟩ := hL.eventually_notMem hyL
    refine ⟨max b₁ b₂, max_lt hb₁a hb₂a, fun c hbc hca ↦ disjoint_insert_left.2 ⟨?_, ?_⟩⟩
    · exact hb₂ c ((le_max_right b₁ b₂).trans hbc) hca
    · exact hb₁ c ((le_max_left b₁ b₂).trans hbc) hca

end LinearOrder

section Examples

/-- Non-vacuity example for `PaperLib.Set.IsTransfiniteLimit`: on `WithTop ℕ` at the limit point
$\top$, the family equal to $\{0, 1\}$ at $0$ and $\{0\}$ away from $0$ has transfinite limit
$\{0\}$. -/
theorem isTransfiniteLimit_ite_zero_withTop :
    IsTransfiniteLimit
      (fun x : WithTop ℕ ↦ if x = (0 : ℕ) then ({0, 1} : Set ℕ) else {0})
      (⊤ : WithTop ℕ) ({0} : Set ℕ) := by
  have hc0 : ∀ c : WithTop ℕ, ((1 : ℕ) : WithTop ℕ) ≤ c → c ≠ (0 : ℕ) := by
    rintro _ h1c rfl
    exact Nat.not_succ_le_zero 0 (WithTop.coe_le_coe.1 h1c)
  exact ⟨fun x hx ↦ ⟨(1 : ℕ), WithTop.coe_lt_top 1, fun c h1c _ ↦ by simpa [hc0 c h1c] using hx⟩,
    fun x hx ↦ ⟨(1 : ℕ), WithTop.coe_lt_top 1, fun c h1c _ ↦ by simpa [hc0 c h1c] using hx⟩⟩

/-- Non-tautology example for `PaperLib.Set.IsTransfiniteLimit`: on `WithTop ℕ` at $\top$, the
family equal to $\{0, 1\}$ at $0$ and $\{0\}$ away from $0$ does not have transfinite limit
$\emptyset$. -/
theorem not_isTransfiniteLimit_ite_zero_withTop_empty :
    ¬ IsTransfiniteLimit
      (fun x : WithTop ℕ ↦ if x = (0 : ℕ) then ({0, 1} : Set ℕ) else {0})
      (⊤ : WithTop ℕ) ∅ := by
  intro h
  exact singleton_ne_empty 0 (isTransfiniteLimit_ite_zero_withTop.unique h)

/-- Non-vacuity example for `PaperLib.Set.HasTransfiniteLimit`: on `WithTop ℕ` at $\top$, the
family equal to $\{0, 1\}$ at $0$ and $\{0\}$ away from $0$ has a transfinite limit. -/
theorem hasTransfiniteLimit_ite_zero_withTop :
    HasTransfiniteLimit
      (fun x : WithTop ℕ ↦ if x = (0 : ℕ) then ({0, 1} : Set ℕ) else {0})
      (⊤ : WithTop ℕ) :=
  isTransfiniteLimit_ite_zero_withTop.hasTransfiniteLimit

/-- Non-tautology example for `PaperLib.Set.HasTransfiniteLimit`: for the parity-alternating family
on `WithTop ℕ` equal to `Set.univ` on even naturals and $\emptyset$ on odd naturals and at $\top$,
the transfinite limit at $\top$ does not exist. -/
theorem not_hasTransfiniteLimit_even_univ_withTop :
    ¬ HasTransfiniteLimit
      (fun x : WithTop ℕ ↦ match x with
        | (n : ℕ) => if n % 2 = 0 then (univ : Set ℕ) else ∅
        | ⊤ => ∅)
      (⊤ : WithTop ℕ) := by
  intro h
  have h0_sup : (0 : ℕ) ∈ transfiniteLimSup
      (fun x : WithTop ℕ ↦ match x with
        | (n : ℕ) => if n % 2 = 0 then (univ : Set ℕ) else ∅
        | ⊤ => ∅) (⊤ : WithTop ℕ) := by
    rw [mem_transfiniteLimSup_iff]
    intro b hb
    rcases WithTop.ne_top_iff_exists.1 hb.ne with ⟨m, rfl⟩
    have hm : m ≤ 2 * m := by omega
    refine ⟨((2 * m : ℕ) : WithTop ℕ), WithTop.coe_le_coe.2 hm, WithTop.coe_lt_top (2 * m), ?_⟩
    simp
  have h0_inf := mem_transfiniteLimInf_iff.1 (h h0_sup)
  rcases h0_inf with ⟨b, hb, hb_all⟩
  rcases WithTop.ne_top_iff_exists.1 hb.ne with ⟨m, rfl⟩
  have hm : m ≤ 2 * m + 1 := by omega
  have h_odd := hb_all ((2 * m + 1 : ℕ) : WithTop ℕ) (WithTop.coe_le_coe.2 hm)
    (WithTop.coe_lt_top (2 * m + 1))
  simp at h_odd

end Examples

section FilterWithTop

variable {ι α : Type*} [SemilatticeSup ι] [Nonempty ι]

/-- Over a nonempty join-semilattice $\iota$, the lower transfinite set limit of a family
$E : \mathrm{WithTop}\,\iota \to \mathcal{P}(\alpha)$ at $\top$ coincides with `Filter.liminf` of
$i \mapsto E(i)$ along `Filter.atTop`. -/
theorem transfiniteLimInf_withTop_eq_liminf_atTop (E : WithTop ι → Set α) :
    transfiniteLimInf E (⊤ : WithTop ι) = Filter.liminf (fun i : ι ↦ E i) Filter.atTop := by
  ext x
  simp only [mem_transfiniteLimInf_iff, Filter.mem_liminf_iff_eventually_mem,
    Filter.eventually_atTop]
  constructor
  · rintro ⟨b, hbt, hb⟩
    rcases WithTop.ne_top_iff_exists.1 hbt.ne with ⟨i, rfl⟩
    exact ⟨i, fun j hij ↦ hb j (WithTop.coe_le_coe.2 hij) (WithTop.coe_lt_top j)⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, WithTop.coe_lt_top i, fun c hic hct ↦ ?_⟩
    rcases WithTop.ne_top_iff_exists.1 hct.ne with ⟨j, rfl⟩
    exact hi j (WithTop.coe_le_coe.1 hic)

/-- Over a nonempty join-semilattice $\iota$, the upper transfinite set limit of a family
$E : \mathrm{WithTop}\,\iota \to \mathcal{P}(\alpha)$ at $\top$ coincides with `Filter.limsup` of
$i \mapsto E(i)$ along `Filter.atTop`. -/
theorem transfiniteLimSup_withTop_eq_limsup_atTop (E : WithTop ι → Set α) :
    transfiniteLimSup E (⊤ : WithTop ι) = Filter.limsup (fun i : ι ↦ E i) Filter.atTop := by
  ext x
  simp only [mem_transfiniteLimSup_iff, Filter.mem_limsup_iff_frequently_mem,
    Filter.frequently_atTop]
  constructor
  · intro h i
    obtain ⟨c, hic, hct, hxc⟩ := h i (WithTop.coe_lt_top i)
    rcases WithTop.ne_top_iff_exists.1 hct.ne with ⟨j, rfl⟩
    exact ⟨j, WithTop.coe_le_coe.1 hic, hxc⟩
  · intro h b hbt
    rcases WithTop.ne_top_iff_exists.1 hbt.ne with ⟨i, rfl⟩
    obtain ⟨j, hij, hxj⟩ := h i
    exact ⟨j, WithTop.coe_le_coe.2 hij, WithTop.coe_lt_top j, hxj⟩

end FilterWithTop

section FilterNoMaxOrder

variable {ι α : Type*} [SemilatticeSup ι] [NoMaxOrder ι] [Nonempty ι]

/-- Over a nonempty join-semilattice $\iota$ without greatest element, the strict tail
union-intersection $\bigcup_{i \in \iota} \bigcap_{j > i} E_j$ coincides with `Filter.liminf` along
`Filter.atTop`. -/
theorem iUnion_biInter_Ioi_eq_liminf_atTop (E : ι → Set α) :
    (⋃ i : ι, ⋂ j > i, E j) = Filter.liminf E Filter.atTop := by
  ext x
  simp only [mem_iUnion, mem_iInter, Filter.mem_liminf_iff_eventually_mem, Filter.eventually_atTop]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i, fun j hj ↦ hi j hj.le⟩⟩
  obtain ⟨k, hik⟩ := exists_gt i
  exact ⟨k, fun j hkj ↦ hi j (hik.trans_le hkj)⟩

/-- Over a nonempty join-semilattice $\iota$ without greatest element, the strict tail
intersection-union $\bigcap_{i \in \iota} \bigcup_{j > i} E_j$ coincides with `Filter.limsup` along
`Filter.atTop`. -/
theorem iInter_biUnion_Ioi_eq_limsup_atTop (E : ι → Set α) :
    (⋂ i : ι, ⋃ j > i, E j) = Filter.limsup E Filter.atTop := by
  ext x
  simp only [mem_iInter, mem_iUnion, exists_prop, Filter.mem_limsup_iff_frequently_mem,
    Filter.frequently_atTop]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨j, hij, hxj⟩ := h i
    exact ⟨j, hij.le, hxj⟩
  · obtain ⟨k, hik⟩ := exists_gt i
    obtain ⟨j, hkj, hxj⟩ := h k
    exact ⟨j, hik.trans_le hkj, hxj⟩

end FilterNoMaxOrder

section FilterIio

variable {ι α : Type*} [LinearOrder ι] {E : ι → Set α} {a : ι}

/-- In a linear order $\iota$ at any non-minimal element $a \in \iota$ ($\exists b, b < a$),
`PaperLib.Set.transfiniteLimInf` of $E$ at $a$ coincides with `Filter.liminf` of $b \mapsto E_b$
along `Filter.atTop` on the initial segment $(-\infty, a)$. -/
theorem transfiniteLimInf_eq_liminf_atTop_Iio (ha : ∃ b, b < a) :
    transfiniteLimInf E a = Filter.liminf (fun b : Iio a ↦ E b) Filter.atTop := by
  have : Nonempty (Iio a) := let ⟨b, hb⟩ := ha; ⟨⟨b, hb⟩⟩
  ext x
  simp only [mem_transfiniteLimInf_iff, Filter.mem_liminf_iff_eventually_mem,
    Filter.eventually_atTop, Subtype.exists, Subtype.forall, Subtype.mk_le_mk, mem_Iio]
  exact ⟨fun ⟨b, hba, hb⟩ ↦ ⟨b, hba, fun c hca hbc ↦ hb c hbc hca⟩,
    fun ⟨b, hba, hb⟩ ↦ ⟨b, hba, fun c hbc hca ↦ hb c hca hbc⟩⟩

/-- In a linear order $\iota$ at any non-minimal element $a \in \iota$ ($\exists b, b < a$),
`PaperLib.Set.transfiniteLimSup` of $E$ at $a$ coincides with `Filter.limsup` of $b \mapsto E_b$
along `Filter.atTop` on the initial segment $(-\infty, a)$. -/
theorem transfiniteLimSup_eq_limsup_atTop_Iio (ha : ∃ b, b < a) :
    transfiniteLimSup E a = Filter.limsup (fun b : Iio a ↦ E b) Filter.atTop := by
  have : Nonempty (Iio a) := let ⟨b, hb⟩ := ha; ⟨⟨b, hb⟩⟩
  ext x
  simp only [mem_transfiniteLimSup_iff, Filter.mem_limsup_iff_frequently_mem,
    Filter.frequently_atTop, Subtype.forall, Subtype.exists, Subtype.mk_le_mk, mem_Iio]
  exact ⟨fun h b hba ↦ let ⟨c, hbc, hca, hxc⟩ := h b hba; ⟨c, hca, hbc, hxc⟩,
    fun h b hba ↦ let ⟨c, hca, hbc, hxc⟩ := h b hba; ⟨c, hbc, hca, hxc⟩⟩

end FilterIio

end PaperLib.Set
