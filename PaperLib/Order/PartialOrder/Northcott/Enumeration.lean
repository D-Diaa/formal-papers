module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Northcott

import TauCeti.Order.Northcott.Enumeration
import TauCeti.Order.Northcott.Sequence

/-!
# Canonical Nondecreasing Enumeration and Variational Duality for Northcott Functions

Every Northcott function `f : ι → α` from an infinite index type `ι` into a linear order `α` admits
a bijection `ℕ ≃ ι` listing the values of `f` in nondecreasing order with multiplicity and tending
to `Filter.atTop`. Although the bijection `PaperLib.Northcott.monotoneEnum f` itself depends on how
ties among equal values are broken, the resulting sequence `PaperLib.Northcott.nthValue f : ℕ → α`
is uniquely determined, satisfies counting-function duality against `{i | f i ≤ b}.ncard`, and
admits discrete Courant–Fischer min-max and max-min variational characterizations over finite
subsets of `ι`.

## Main declarations

- `PaperLib.Northcott.exists_equiv_monotone_comp`: existence of a bijection `e : ℕ ≃ ι` with
  `Monotone (f ∘ e)`.
- `PaperLib.Northcott.monotoneEnum`: extracted bijection `ℕ ≃ ι` enumerating `ι` in nondecreasing
  order of `f`.
- `PaperLib.Northcott.nthValue`: the canonical `n`-th value `f (monotoneEnum f n)` in
  nondecreasing order.
- `PaperLib.Northcott.tendsto_comp_atTop`, `PaperLib.Northcott.tendsto_nthValue_atTop`: divergence
  to `Filter.atTop` along any injective sequence and along `nthValue`.
- `PaperLib.Northcott.comp_eq_of_monotone_equiv`,
  `PaperLib.Northcott.comp_eq_nthValue_of_monotone`, `PaperLib.Northcott.nthValue_eq_of_monotone`:
  uniqueness of the nondecreasing value sequence across all monotone bijections `ℕ ≃ ι`.
- `PaperLib.Northcott.isLeast_range_nthValue_zero`: `nthValue f 0` is the minimum of `Set.range f`.
- `PaperLib.Northcott.nthValue_le_iff_lt_ncard`, `PaperLib.Northcott.lt_nthValue_iff_ncard_le`:
  exact duality between `nthValue f n` and the sublevel counting function `{i | f i ≤ b}.ncard`.
- `PaperLib.Northcott.isLeast_nthValue_finset_card_gt`,
  `PaperLib.Northcott.isGreatest_nthValue_compl_finset_card_le`: discrete Courant–Fischer min-max
  and max-min characterizations of `nthValue f n`.
- `PaperLib.Northcott.exists_strictMono_seq_mem`: extraction of an injective sequence in any
  infinite subset along which a Northcott function strictly increases above an arbitrary threshold.
- `PaperLib.Northcott.exists_nthValue_strictMono`: concrete non-vacuity witness on `ℕ`.
-/

public section

namespace PaperLib.Northcott

/-! ### Nondecreasing enumeration and divergence -/

section Tendsto

variable {ι α : Type*} [LinearOrder α] (f : ι → α) [Northcott f]

/-- Along any injective sequence `e : ℕ → ι`, a Northcott function `f : ι → α` into a linear order
tends to `Filter.atTop`. -/
theorem tendsto_comp_atTop {e : ℕ → ι} (he : Function.Injective e) :
    Filter.Tendsto (f ∘ e) Filter.atTop Filter.atTop :=
  TauCeti.tendsto_comp_atTop_of_finite_setOf_le _root_.Northcott.finite_le he

end Tendsto

section Enumeration

variable {ι α : Type*} [Infinite ι] [LinearOrder α] (f : ι → α) [Northcott f]

/-- Every Northcott function `f : ι → α` from an infinite index type `ι` into a linear order `α`
admits a bijection `e : ℕ ≃ ι` along which `f` is nondecreasing. -/
theorem exists_equiv_monotone_comp : ∃ e : ℕ ≃ ι, Monotone (f ∘ e) :=
  TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le f _root_.Northcott.finite_le

/-- Extracted bijection `ℕ ≃ ι` enumerating an infinite index type `ι` in nondecreasing order of a
Northcott function `f : ι → α`. -/
noncomputable def monotoneEnum : ℕ ≃ ι :=
  (exists_equiv_monotone_comp f).choose

/-- Definitional unfolding of `PaperLib.Northcott.monotoneEnum` via classical choice. -/
theorem monotoneEnum_def : monotoneEnum f = (exists_equiv_monotone_comp f).choose := by
  rfl

/-- The `n`-th value (0-indexed, counted with multiplicity) of a Northcott function `f : ι → α` on
an infinite index type `ι` when arranged in nondecreasing order. -/
noncomputable def nthValue (n : ℕ) : α :=
  f (monotoneEnum f n)

/-- Function-level unfolding of `PaperLib.Northcott.nthValue` as `f ∘ monotoneEnum f`. -/
theorem nthValue_def : nthValue f = f ∘ monotoneEnum f := by
  rfl

/-- Evaluating `PaperLib.Northcott.nthValue f` at `n` gives `f (monotoneEnum f n)`. -/
@[simp, grind =]
theorem nthValue_apply (n : ℕ) : nthValue f n = f (monotoneEnum f n) := by
  rfl

/-- Composing a Northcott function `f` with `monotoneEnum f` yields a nondecreasing sequence. -/
theorem monotone_comp_monotoneEnum : Monotone (f ∘ monotoneEnum f) :=
  (exists_equiv_monotone_comp f).choose_spec

/-- The enumerated value sequence `nthValue f` of a Northcott function is nondecreasing. -/
theorem monotone_nthValue : Monotone (nthValue f) :=
  monotone_comp_monotoneEnum f

/-- The enumerated value sequence `nthValue f` of a Northcott function on an infinite index type
tends to `Filter.atTop`. -/
theorem tendsto_nthValue_atTop :
    Filter.Tendsto (nthValue f) Filter.atTop Filter.atTop :=
  tendsto_comp_atTop f (monotoneEnum f).injective

/-- The range of `nthValue f` coincides with the full range of `f`. -/
@[simp]
theorem range_nthValue : Set.range (nthValue f) = Set.range f := by
  rw [nthValue_def]
  exact (monotoneEnum f).surjective.range_comp f

end Enumeration

/-! ### Uniqueness of nondecreasing enumerations -/

section UniquenessPartialOrder

variable {ι α : Type*} [PartialOrder α]

private lemma apply_le_of_monotone_equiv (f : ι → α) {e₁ e₂ : ℕ ≃ ι}
    (h₁ : Monotone (f ∘ e₁)) (h₂ : Monotone (f ∘ e₂)) (n : ℕ) :
    f (e₂ n) ≤ f (e₁ n) := by
  let emb : ℕ ↪ ℕ := e₁.toEmbedding.trans e₂.symm.toEmbedding
  let T : Finset ℕ := (Finset.range (n + 1)).map emb
  have hnot_sub : ¬ T ⊆ Finset.range n := fun hsub ↦ by
    have hcard := Finset.card_le_card hsub
    simp only [T, Finset.card_map, Finset.card_range] at hcard
    omega
  obtain ⟨m, hmT, hmn⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hmT
  have hnm : n ≤ emb k := Nat.not_lt.mp (mt Finset.mem_range.mpr hmn)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have heq : e₂ (emb k) = e₁ k := e₂.apply_symm_apply (e₁ k)
  calc
    f (e₂ n) ≤ f (e₂ (emb k)) := h₂ hnm
    _ = f (e₁ k) := congr_arg f heq
    _ ≤ f (e₁ n) := h₁ hkn

/-- Any two bijections `e₁ e₂ : ℕ ≃ ι` along which `f : ι → α` into a partial order `α` is
nondecreasing determine the exact same sequence `f ∘ e₁ = f ∘ e₂`. -/
theorem comp_eq_of_monotone_equiv (f : ι → α) {e₁ e₂ : ℕ ≃ ι}
    (h₁ : Monotone (f ∘ e₁)) (h₂ : Monotone (f ∘ e₂)) :
    f ∘ e₁ = f ∘ e₂ := by
  funext n
  exact le_antisymm (apply_le_of_monotone_equiv f h₂ h₁ n) (apply_le_of_monotone_equiv f h₁ h₂ n)

end UniquenessPartialOrder

section UniquenessNorthcott

variable {ι α : Type*} [Infinite ι] [LinearOrder α] (f : ι → α) [Northcott f]

/-- Every bijection `e : ℕ ≃ ι` along which a Northcott function `f` is nondecreasing produces the
canonical value sequence `nthValue f`. -/
theorem comp_eq_nthValue_of_monotone {e : ℕ ≃ ι} (he : Monotone (f ∘ e)) :
    f ∘ e = nthValue f :=
  comp_eq_of_monotone_equiv f he (monotone_comp_monotoneEnum f)

/-- Pointwise form of `comp_eq_nthValue_of_monotone`: any nondecreasing bijection `e : ℕ ≃ ι`
evaluates `f (e n)` to `nthValue f n`. -/
theorem apply_eq_nthValue_of_monotone {e : ℕ ≃ ι} (he : Monotone (f ∘ e)) (n : ℕ) :
    f (e n) = nthValue f n :=
  congr_fun (comp_eq_nthValue_of_monotone f he) n

/-- The initial enumerated value `nthValue f 0` is the least element of `Set.range f`. -/
theorem isLeast_range_nthValue_zero : IsLeast (Set.range f) (nthValue f 0) := by
  refine ⟨⟨monotoneEnum f 0, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  have h0 : nthValue f 0 ≤ nthValue f ((monotoneEnum f).symm i) :=
    monotone_nthValue f (Nat.zero_le _)
  simpa using h0

/-! ### Sublevel counting duality and discrete Courant–Fischer min-max principle -/

/-- Initial finite segment `(Finset.range m).map (monotoneEnum f).toEmbedding` of the canonical
enumeration, of cardinality `m`. -/
private noncomputable def initialEnumFinset (m : ℕ) : Finset ι :=
  (Finset.range m).map (monotoneEnum f).toEmbedding

private lemma card_initialEnumFinset (m : ℕ) : (initialEnumFinset f m).card = m := by
  simp [initialEnumFinset]

private lemma mem_initialEnumFinset {m : ℕ} {i : ι} :
    i ∈ initialEnumFinset f m ↔ (monotoneEnum f).symm i < m := by
  simp only [initialEnumFinset, Finset.mem_map, Finset.mem_range, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using hk
  · intro hi
    exact ⟨(monotoneEnum f).symm i, hi, (monotoneEnum f).apply_symm_apply i⟩

/-- **Sublevel counting duality.** For any Northcott function `f : ι → α` on an infinite index type
`ι` into a linear order `α`, the `n`-th enumerated value satisfies `nthValue f n ≤ b` if and only
if the finite sublevel set `{i : ι | f i ≤ b}` has cardinality strictly greater than `n`. -/
theorem nthValue_le_iff_lt_ncard (n : ℕ) (b : α) :
    nthValue f n ≤ b ↔ n < {i : ι | f i ≤ b}.ncard := by
  constructor
  · intro hle
    have hsub : ((initialEnumFinset f (n + 1) : Finset ι) : Set ι) ⊆ {i : ι | f i ≤ b} := by
      intro i hi
      rw [Finset.mem_coe, mem_initialEnumFinset, Nat.lt_succ_iff] at hi
      have hmono := monotone_nthValue f hi
      rw [nthValue_apply f ((monotoneEnum f).symm i), (monotoneEnum f).apply_symm_apply] at hmono
      exact hmono.trans hle
    have hcard := Set.ncard_le_ncard hsub (_root_.Northcott.finite_le (h := f) b)
    rw [Set.ncard_coe_finset, card_initialEnumFinset] at hcard
    omega
  · intro hlt
    by_contra hnot
    have hgt : b < nthValue f n := lt_of_not_ge hnot
    have hsub : {i : ι | f i ≤ b} ⊆ ((initialEnumFinset f n : Finset ι) : Set ι) := by
      intro i hi
      rw [Finset.mem_coe, mem_initialEnumFinset]
      by_contra hge
      have hmono := monotone_nthValue f (Nat.not_lt.mp hge)
      rw [nthValue_apply f ((monotoneEnum f).symm i), (monotoneEnum f).apply_symm_apply] at hmono
      exact (hgt.trans_le hmono).not_ge hi
    have hcard := Set.ncard_le_ncard hsub (initialEnumFinset f n).finite_toSet
    rw [Set.ncard_coe_finset, card_initialEnumFinset] at hcard
    omega

/-- Strict contrapositive form of `nthValue_le_iff_lt_ncard`: `b < nthValue f n` if and only if at
most `n` indices satisfy `f i ≤ b`. -/
theorem lt_nthValue_iff_ncard_le (n : ℕ) (b : α) :
    b < nthValue f n ↔ {i : ι | f i ≤ b}.ncard ≤ n := by
  rw [← not_le, nthValue_le_iff_lt_ncard, not_lt]

/-- **Discrete Courant–Fischer min-max characterization.** The `n`-th enumerated value
`nthValue f n` is the least upper bound `b` attained on some finite subset `S : Finset ι` of
cardinality strictly exceeding `n`. -/
theorem isLeast_nthValue_finset_card_gt (n : ℕ) :
    IsLeast {b : α | ∃ S : Finset ι, n < S.card ∧ ∀ i ∈ S, f i ≤ b} (nthValue f n) := by
  refine ⟨⟨initialEnumFinset f (n + 1), ?_, ?_⟩, ?_⟩
  · rw [card_initialEnumFinset]
    exact Nat.lt_succ_self n
  · intro i hi
    rw [mem_initialEnumFinset, Nat.lt_succ_iff] at hi
    have hmono := monotone_nthValue f hi
    rwa [nthValue_apply f ((monotoneEnum f).symm i), (monotoneEnum f).apply_symm_apply] at hmono
  · rintro b ⟨S, hcard, hS⟩
    rw [nthValue_le_iff_lt_ncard]
    have hsub : (S : Set ι) ⊆ {i : ι | f i ≤ b} := fun i hi ↦ hS i hi
    have hle := Set.ncard_le_ncard hsub (_root_.Northcott.finite_le (h := f) b)
    rw [Set.ncard_coe_finset] at hle
    exact hcard.trans_le hle

/-- **Discrete Courant–Fischer max-min characterization.** The `n`-th enumerated value
`nthValue f n` is the greatest lower bound `b` valid outside some finite subset `F : Finset ι` of
cardinality at most `n`. -/
theorem isGreatest_nthValue_compl_finset_card_le (n : ℕ) :
    IsGreatest {b : α | ∃ F : Finset ι, F.card ≤ n ∧ ∀ i ∉ F, b ≤ f i} (nthValue f n) := by
  refine ⟨⟨initialEnumFinset f n, (card_initialEnumFinset f n).le, ?_⟩, ?_⟩
  · intro i hi
    rw [mem_initialEnumFinset, not_lt] at hi
    have hmono := monotone_nthValue f hi
    rwa [nthValue_apply f ((monotoneEnum f).symm i), (monotoneEnum f).apply_symm_apply] at hmono
  · rintro b ⟨F, hcard, hF⟩
    have hnot_sub : ¬ initialEnumFinset f (n + 1) ⊆ F := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      rw [card_initialEnumFinset] at hle
      omega
    obtain ⟨i, hiS, hiF⟩ := Finset.not_subset.mp hnot_sub
    rw [mem_initialEnumFinset, Nat.lt_succ_iff] at hiS
    have hmono := monotone_nthValue f hiS
    rw [nthValue_apply f ((monotoneEnum f).symm i), (monotoneEnum f).apply_symm_apply] at hmono
    exact (hF i hiF).trans hmono

end UniquenessNorthcott

/-- For a nondecreasing Northcott sequence `f : ℕ → α`, the canonical enumeration `nthValue f`
coincides pointwise with `f` itself. -/
theorem nthValue_eq_of_monotone {α : Type*} [LinearOrder α] (f : ℕ → α) [Northcott f]
    (hf : Monotone f) (n : ℕ) :
    nthValue f n = f n :=
  (apply_eq_nthValue_of_monotone f (e := Equiv.refl ℕ) hf n).symm

/-! ### Injective strictly increasing sequences and concrete witness -/

section Sequence

/-- Every infinite subset `s : Set α` under a Northcott function `h : α → β` into a linear order
contains an injective sequence `x : ℕ → α` in `s` with `b < h (x 0)` and `StrictMono (h ∘ x)`. -/
theorem exists_strictMono_seq_mem {α β : Type*} [LinearOrder β] (h : α → β) [Northcott h]
    {s : Set α} (hs : s.Infinite) (b : β) :
    ∃ x : ℕ → α, (∀ k, x k ∈ s) ∧ Function.Injective x ∧ b < h (x 0) ∧ StrictMono (h ∘ x) := by
  obtain ⟨x, hxs, hb, hstep⟩ := _root_.Northcott.exists_seq_mem_lt h h hs b
  have hstrict : StrictMono (h ∘ x) := strictMono_nat_of_lt_succ hstep
  exact ⟨x, hxs, hstrict.injective.of_comp, hb, hstrict⟩

/-- Concrete non-vacuity witness on `ℕ`: the doubling map `n ↦ 2 * n` is Northcott and its
canonical nondecreasing enumeration recovers `2 * n` for every `n`. -/
theorem exists_nthValue_strictMono :
    ∃ (f : ℕ → ℕ) (hf : Northcott f), ∀ n, @nthValue ℕ ℕ _ _ f hf n = 2 * n := by
  let f : ℕ → ℕ := fun n ↦ 2 * n
  have hf : Northcott f :=
    ⟨fun b ↦ (Finset.range (b + 1)).finite_toSet.subset fun n hn ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp [f] at hn; omega))⟩
  have hmono : Monotone f := fun m n hmn ↦ by dsimp [f]; omega
  exact ⟨f, hf, fun n ↦ @nthValue_eq_of_monotone ℕ _ f hf hmono n⟩

end Sequence

end PaperLib.Northcott
