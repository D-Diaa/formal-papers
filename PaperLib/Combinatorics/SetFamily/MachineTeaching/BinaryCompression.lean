module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.UpperLower.Basic

import PaperLib.Combinatorics.SetFamily.Shifting
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise

/-!
# Binary Representation, Down-Compression, and Extremal Trace Minimization

This module formalizes the extremal binary-trace theorem of Sunde, Håvardstun, Kratochvíl, and
Telle (2024), extending Hart's hypercube edge-isoperimetric theorem (1976) and the
Bollobás–Radcliffe face-isoperimetric framework (1990) to `d`-dimensional projections
(`projTraceCount`) of finite concept classes `C : Finset (Finset (Fin n))`:

1. **Binary representation and binary class `C_{k,n}`**: maps `i : ℕ` to its `n`-bit support
   `binaryConcept n i` and defines `binaryClass k n = (range k).image (binaryConcept n)`, proving
   injectivity on `i < 2 ^ n`, exact cardinality `#(binaryClass k n) = k` for `k ≤ 2 ^ n`,
   downward-closedness (`IsLowerSet`), equivalence between `projTraceCount C d` and the number
   of `C`-realizable labeled samples of size `d` (`projTraceCount_eq_card_realizable`), and the
   binary-weight characterization of `binaryClass k n`-realizable samples
   (`realizable_binaryClass_iff`).
2. **Down-compression monotonicity**: shows `(Down.compression a C).image (· ∩ U) ⊆
   Down.compression a (C.image (· ∩ U))`, deduces `projTraceCount (Down.compression a C) d ≤
   projTraceCount C d`, and terminates iterated down-compression at a lower set `B` with
   `#B = #C` and `∀ d, projTraceCount B d ≤ projTraceCount C d`.
3. **Exact lower-set trace formula and 3-part induction**: establishes
   `projTraceCount B d = ∑ T ∈ B with #T ≤ d, (n - #T).choose (d - #T)` for any lower set `B`,
   evaluates `projTraceCount (binaryClass k n) d = binTraceMin n d k` for `k ≤ 2 ^ n`, proves
   two-level recurrences for `binTraceMin`, proves the 3-part subadditivity/superadditivity
   inequalities by simultaneous induction on `m`, splits a lower set on `Fin (n + 1)` at
   `Fin.last n`, and concludes `projTraceCount (binaryClass k n) d ≤ projTraceCount C d` for
   every `C` with `#C = k`, alongside concrete optimality and strict-separation witnesses.

## Main definitions

- `PaperLib.Finset.binaryConcept`: maps `i : ℕ` to its `n`-bit support in `Finset (Fin n)`.
- `PaperLib.Finset.binaryClass`: the initial binary concept class `C_{k,n}`.
- `PaperLib.Finset.projTraceCount`: total size of all `d`-element coordinate projections of `C`.
- `PaperLib.Finset.isFinSample`: validity predicate for labeled partial-function samples.
- `PaperLib.Finset.binTraceMin`: candidate minimum `d`-dimensional projection trace count.

## Main results

- `PaperLib.Finset.binaryConcept_injOn`, `PaperLib.Finset.card_binaryClass`,
  `PaperLib.Finset.isLowerSet_binaryClass`.
- `PaperLib.Finset.projTraceCount_eq_card_realizable`,
  `PaperLib.Finset.realizable_binaryClass_iff`.
- `PaperLib.Finset.image_inter_compression_subset`,
  `PaperLib.Finset.card_image_inter_compression_le`,
  `PaperLib.Finset.projTraceCount_compression_le`,
  `PaperLib.Finset.exists_isLowerSet_card_eq_projTraceCount_le`.
- `PaperLib.Finset.projTraceCount_of_isLowerSet`, `PaperLib.Finset.projTraceCount_binaryClass`,
  `PaperLib.Finset.binTraceMin_succ_of_le`, `PaperLib.Finset.binTraceMin_succ_two_pow_add`,
  `PaperLib.Finset.binTraceMin_add_le`, `PaperLib.Finset.binTraceMin_two_pow_add_le`,
  `PaperLib.Finset.binTraceMin_succ_add_le`, `PaperLib.Finset.binTraceMin_card_le_projTraceCount`,
  `PaperLib.Finset.projTraceCount_binaryClass_le`,
  `PaperLib.Finset.exists_projTraceCount_binaryClass_lt_fin_three`.

## References

- Sergiu Hart, *A note on the edges of the $n$-cube*, Discrete Mathematics **14** (1976),
  no. 2, 157–163, `doi:10.1016/0012-365x(76)90058-3`.
- Béla Bollobás and A. J. Radcliffe, *Isoperimetric inequalities for faces of the cube and the
  grid*, European Journal of Combinatorics **11** (1990), no. 4, 323–333,
  `doi:10.1016/s0195-6698(13)80134-5`.
- Sunde, Håvardstun, Kratochvíl, and Telle (2024), extremal binary-trace theorem on hypercube
  projections (extending Hart's theorem).
- Béla Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors and Combinatorial
  Probability*, Cambridge University Press, 1986.
- Stasys Jukna, *Extremal Combinatorics*, Springer, 2011, `doi:10.1007/978-3-642-17364-6`.
-/

public section

open Finset
open scoped FinsetFamily

namespace PaperLib.Finset

/-! ### 1. Binary representation and binary class `C_{k,n}` -/

section BinaryClass

/-- The subset of `Fin n` consisting of bit positions `j` where bit `j.1` of `i` is `1`. -/
@[expose] def binaryConcept (n i : ℕ) : Finset (Fin n) :=
  univ.filter fun j : Fin n ↦ Nat.testBit i j.1

/-- Definitional unfolding of `PaperLib.Finset.binaryConcept`. -/
theorem binaryConcept_def (n i : ℕ) :
    binaryConcept n i = univ.filter fun j : Fin n ↦ Nat.testBit i j.1 := rfl

/-- Membership characterization for `PaperLib.Finset.binaryConcept`. -/
@[simp, grind =] theorem mem_binaryConcept {n i : ℕ} {j : Fin n} :
    j ∈ binaryConcept n i ↔ i.testBit j.1 = true := by simp [binaryConcept_def]

/-- The binary concept for `0` is the empty set. -/
@[simp] theorem binaryConcept_zero (n : ℕ) : binaryConcept n 0 = ∅ := by ext j; simp

private lemma image_val_binaryConcept_subset {n i : ℕ} :
    (binaryConcept n i).image Fin.val ⊆ i.bitIndices.toFinset := by
  intro m hm; rcases mem_image.mp hm with ⟨j, hj, rfl⟩
  rw [List.mem_toFinset, Nat.mem_bitIndices]; exact mem_binaryConcept.mp hj

private lemma image_val_binaryConcept_of_lt {n i : ℕ} (hi : i < 2 ^ n) :
    (binaryConcept n i).image Fin.val = i.bitIndices.toFinset := by
  refine Subset.antisymm image_val_binaryConcept_subset fun m hm ↦ ?_
  rw [List.mem_toFinset] at hm
  have hlt : m < n := by
    by_contra! hge
    exact (Nat.two_pow_le_of_mem_bitIndices hm).not_gt
      (hi.trans_le (Nat.pow_le_pow_right (by omega) hge))
  rw [Nat.mem_bitIndices] at hm; exact mem_image.mpr ⟨⟨m, hlt⟩, mem_binaryConcept.mpr hm, rfl⟩

/-- On `i < 2 ^ n`, summing `2 ^ j.1` over `binaryConcept n i` recovers `i`. -/
theorem sum_two_pow_binaryConcept_of_lt {n i : ℕ} (hi : i < 2 ^ n) :
    ∑ j ∈ binaryConcept n i, 2 ^ j.1 = i := by
  rw [← sum_image (f := fun m : ℕ ↦ 2 ^ m) fun a _ b _ h ↦ Fin.val_injective h,
    image_val_binaryConcept_of_lt hi, sum_toFinset_bitIndices_two_pow]

/-- For every `n i : ℕ`, summing `2 ^ j.1` over `binaryConcept n i` is at most `i`. -/
theorem sum_two_pow_binaryConcept_le (n i : ℕ) : ∑ j ∈ binaryConcept n i, 2 ^ j.1 ≤ i := by
  rw [← sum_image (f := fun m : ℕ ↦ 2 ^ m) fun a _ b _ h ↦ Fin.val_injective h]
  exact (sum_le_sum_of_subset image_val_binaryConcept_subset).trans_eq
    (sum_toFinset_bitIndices_two_pow i)

/-- Every subset `B : Finset (Fin n)` is `binaryConcept n (∑ j ∈ B, 2 ^ j.1)`. -/
theorem binaryConcept_sum_two_pow {n : ℕ} (B : Finset (Fin n)) :
    binaryConcept n (∑ j ∈ B, 2 ^ j.1) = B := by
  have hsum : ∑ j ∈ B, 2 ^ j.1 = ∑ m ∈ B.image Fin.val, 2 ^ m :=
    (sum_image (f := fun m : ℕ ↦ 2 ^ m) fun a _ b _ h ↦ Fin.val_injective h).symm
  ext j; rw [mem_binaryConcept, ← Nat.mem_bitIndices, ← List.mem_toFinset, hsum,
    toFinset_bitIndices_sum_two_pow, mem_image]
  exact ⟨fun ⟨a, ha, haj⟩ ↦ (Fin.val_injective haj) ▸ ha, fun hj ↦ ⟨j, hj, rfl⟩⟩

/-- For every `B : Finset (Fin n)`, the binary weight `∑ j ∈ B, 2 ^ j.1` is `< 2 ^ n`. -/
theorem sum_two_pow_lt_two_pow {n : ℕ} (B : Finset (Fin n)) : ∑ j ∈ B, 2 ^ j.1 < 2 ^ n := by
  rw [← sum_image (f := fun m : ℕ ↦ 2 ^ m) fun a _ b _ h ↦ Fin.val_injective h]
  refine Nat.geomSum_lt (le_refl 2) fun m hm ↦ ?_
  rcases mem_image.mp hm with ⟨j, _, rfl⟩; exact j.2

/-- Injectivity of `binaryConcept n` on `{i : ℕ | i < 2 ^ n}`. -/
theorem binaryConcept_injOn (n : ℕ) : Set.InjOn (binaryConcept n) {i : ℕ | i < 2 ^ n} :=
  fun i₁ hi₁ i₂ hi₂ heq ↦ by
  calc i₁ = ∑ j ∈ binaryConcept n i₁, 2 ^ j.1 := (sum_two_pow_binaryConcept_of_lt hi₁).symm
    _ = ∑ j ∈ binaryConcept n i₂, 2 ^ j.1 := by rw [heq]
    _ = i₂ := sum_two_pow_binaryConcept_of_lt hi₂

/-- The initial binary concept class `C_{k,n}` of the first `k` binary concepts on `Fin n`. -/
@[expose] def binaryClass (k n : ℕ) : Finset (Finset (Fin n)) := (range k).image (binaryConcept n)

/-- Definitional unfolding of `PaperLib.Finset.binaryClass`. -/
theorem binaryClass_def (k n : ℕ) : binaryClass k n = (range k).image (binaryConcept n) := rfl

/-- Membership characterization for `PaperLib.Finset.binaryClass`. -/
@[simp, grind =] theorem mem_binaryClass {k n : ℕ} {c : Finset (Fin n)} :
    c ∈ binaryClass k n ↔ ∃ i < k, binaryConcept n i = c := by simp [binaryClass_def]

/-- The empty binary class `binaryClass 0 n` is empty. -/
@[simp] theorem binaryClass_zero (n : ℕ) : binaryClass 0 n = ∅ := by simp [binaryClass_def]

/-- Exact cardinality of `binaryClass k n` whenever `k ≤ 2 ^ n`. -/
theorem card_binaryClass {k n : ℕ} (hk : k ≤ 2 ^ n) : #(binaryClass k n) = k := by
  rw [binaryClass_def, card_image_of_injOn, card_range]
  exact (binaryConcept_injOn n).mono fun _ hi ↦ (mem_range.mp (mem_coe.mp hi)).trans_le hk

/-- Every binary class `binaryClass k n` is downward-closed (`IsLowerSet`). -/
theorem isLowerSet_binaryClass (k n : ℕ) :
    IsLowerSet (binaryClass k n : Set (Finset (Fin n))) := by
  intro A B hBA hA; rcases mem_binaryClass.mp (mem_coe.mp hA) with ⟨i, hik, rfl⟩
  refine mem_coe.mpr (mem_binaryClass.mpr ⟨∑ j ∈ B, 2 ^ j.1, ?_, binaryConcept_sum_two_pow B⟩)
  exact ((sum_le_sum_of_subset hBA).trans (sum_two_pow_binaryConcept_le n i)).trans_lt hik

end BinaryClass

section TraceAndSamples

/-- Total size of all `d`-element coordinate projections of `C : Finset (Finset (Fin n))`:
`∑ U ∈ univ.powersetCard d, #(C.image fun c ↦ c ∩ U)`. -/
@[expose] def projTraceCount {n : ℕ} (C : Finset (Finset (Fin n))) (d : ℕ) : ℕ :=
  ∑ U ∈ (univ : Finset (Fin n)).powersetCard d, #(C.image fun c ↦ c ∩ U)

/-- Definitional unfolding of `PaperLib.Finset.projTraceCount`. -/
theorem projTraceCount_def {n : ℕ} (C : Finset (Finset (Fin n))) (d : ℕ) :
    projTraceCount C d =
      ∑ U ∈ (univ : Finset (Fin n)).powersetCard d, #(C.image fun c ↦ c ∩ U) := rfl

/-- The empty concept class has `projTraceCount` equal to `0`. -/
@[simp] theorem projTraceCount_empty {n : ℕ} (d : ℕ) :
    projTraceCount (∅ : Finset (Finset (Fin n))) d = 0 := by simp [projTraceCount_def]

/-- A finite set of labeled examples `S : Finset (Fin n × Bool)` is a valid partial-function sample
if no coordinate `x : Fin n` appears with both labels `true` and `false`. -/
@[expose] def isFinSample {n : ℕ} (S : Finset (Fin n × Bool)) : Prop :=
  ∀ x b₁ b₂, (x, b₁) ∈ S → (x, b₂) ∈ S → b₁ = b₂

/-- Definitional unfolding of `PaperLib.Finset.isFinSample`. -/
theorem isFinSample_def {n : ℕ} (S : Finset (Fin n × Bool)) :
    isFinSample S = ∀ x b₁ b₂, (x, b₁) ∈ S → (x, b₂) ∈ S → b₁ = b₂ := rfl

/-- Characterization of `PaperLib.Finset.isFinSample`. -/
@[grind =] theorem isFinSample_iff {n : ℕ} {S : Finset (Fin n × Bool)} :
    isFinSample S ↔ ∀ x b₁ b₂, (x, b₁) ∈ S → (x, b₂) ∈ S → b₁ = b₂ := Iff.rfl

/-- Decidability of `PaperLib.Finset.isFinSample`. -/
instance instDecidablePredIsFinSample (n : ℕ) : DecidablePred (@isFinSample n) :=
  fun S ↦ decidable_of_iff (∀ x b₁ b₂, (x, b₁) ∈ S → (x, b₂) ∈ S → b₁ = b₂) isFinSample_iff.symm

/-- The empty set of labeled pairs is a valid sample. -/
@[simp] theorem isFinSample_empty (n : ℕ) : isFinSample (∅ : Finset (Fin n × Bool)) := by
  simp [isFinSample_iff]

/-- Every singleton labeled pair is a valid sample. -/
@[simp] theorem isFinSample_singleton {n : ℕ} (p : Fin n × Bool) :
    isFinSample ({p} : Finset (Fin n × Bool)) := fun _ _ _ h₁ h₂ ↦
  (Prod.ext_iff.mp ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm)).2

/-- Any subset of a valid sample is a valid sample. -/
theorem isFinSample.mono {n : ℕ} {S₁ S₂ : Finset (Fin n × Bool)} (h : S₁ ⊆ S₂)
    (hS₂ : isFinSample S₂) : isFinSample S₁ := fun x b₁ b₂ h₁ h₂ ↦ hS₂ x b₁ b₂ (h h₁) (h h₂)

/-- `projTraceCount C d` equals the number of `C`-realizable labeled samples of size `d` over
`Fin n`. -/
theorem projTraceCount_eq_card_realizable {n : ℕ} (C : Finset (Finset (Fin n))) (d : ℕ) :
    projTraceCount C d =
      #{S ∈ (univ : Finset (Fin n × Bool)).powersetCard d |
        isFinSample S ∧ ∃ c ∈ C, ∀ p ∈ S, decide (p.1 ∈ c) = p.2} := by
  let R : Finset (Finset (Fin n × Bool)) :=
    {S ∈ (univ : Finset (Fin n × Bool)).powersetCard d |
      isFinSample S ∧ ∃ c ∈ C, ∀ p ∈ S, decide (p.1 ∈ c) = p.2}
  have hmaps : ∀ S ∈ R, S.image Prod.fst ∈ (univ : Finset (Fin n)).powersetCard d := by
    intro S hS; rw [mem_filter, mem_powersetCard] at hS
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rw [card_image_of_injOn, hS.1.2]
    rintro ⟨x₁, b₁⟩ hp₁ ⟨x₂, b₂⟩ hp₂ hfst; dsimp only at hfst; subst hfst
    exact Prod.ext rfl (hS.2.1 x₁ b₁ b₂ hp₁ hp₂)
  symm; rw [projTraceCount_def, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun U hU ↦ ?_
  have hUcard : #U = d := (mem_powersetCard.mp hU).2
  let ψ : Finset (Fin n × Bool) → Finset (Fin n) := fun S ↦ (S.filter (·.2 = true)).image Prod.fst
  let φ : Finset (Fin n) → Finset (Fin n × Bool) := fun T ↦ U.image fun x ↦ (x, decide (x ∈ T))
  refine card_nbij' ψ φ ?_ ?_ ?_ ?_
  · intro S hS
    rcases mem_filter.mp (mem_coe.mp hS) with ⟨hSR, hfst⟩
    rcases (mem_filter.mp hSR).2 with ⟨_, c, hc, hreal⟩
    have hψ : ψ S = c ∩ U := by
      ext x; simp only [ψ, mem_image, mem_filter, mem_inter]
      constructor
      · rintro ⟨⟨y, b⟩, ⟨hyS, hb⟩, hy⟩; dsimp only at hb hy; subst hb hy
        exact ⟨decide_eq_true_iff.mp (hreal (y, true) hyS), hfst ▸ mem_image_of_mem Prod.fst hyS⟩
      · rintro ⟨hxc, hxU⟩; rw [← hfst, mem_image] at hxU
        rcases hxU with ⟨⟨y, b⟩, hyS, rfl⟩
        have hb : b = true := (hreal (y, b) hyS).symm.trans (decide_eq_true_iff.mpr hxc)
        subst hb; exact ⟨(y, true), ⟨hyS, rfl⟩, rfl⟩
    exact hψ ▸ mem_coe.mpr (mem_image_of_mem _ hc)
  · intro T hT
    rcases mem_image.mp (mem_coe.mp hT) with ⟨c, hc, rfl⟩
    rw [mem_coe, mem_filter, mem_filter, mem_powersetCard]
    refine ⟨⟨⟨subset_univ _, ?_⟩, ?_, c, hc, ?_⟩, ?_⟩
    · rw [card_image_of_injOn, hUcard]; exact fun _ _ _ _ heq ↦ (Prod.ext_iff.mp heq).1
    · intro x b₁ b₂ h₁ h₂
      rcases mem_image.mp h₁ with ⟨x₁, _, hx₁⟩; rcases mem_image.mp h₂ with ⟨x₂, _, hx₂⟩
      simp only [Prod.mk.injEq] at hx₁ hx₂
      rcases hx₁ with ⟨rfl, rfl⟩; rcases hx₂ with ⟨rfl, rfl⟩; rfl
    · intro p hp; rcases mem_image.mp hp with ⟨x, hxU, rfl⟩; simp [hxU]
    · ext x; simp only [φ, mem_image, Prod.exists, exists_and_right, exists_eq_right]
      refine ⟨fun ⟨b, y, hyU, hy⟩ ↦ ?_, fun hxU ↦ ⟨decide (x ∈ c ∩ U), x, hxU, rfl⟩⟩
      simp only [Prod.mk.injEq] at hy; exact hy.1 ▸ hyU
  · intro S hS
    rcases mem_filter.mp (mem_coe.mp hS) with ⟨hSR, hfst⟩
    have hfin : isFinSample S := (mem_filter.mp hSR).2.1
    ext ⟨x, b⟩; simp only [φ, mem_image]
    constructor
    · rintro ⟨y, hyU, hy⟩; simp only [Prod.mk.injEq] at hy; rcases hy with ⟨rfl, rfl⟩
      rw [← hfst, mem_image] at hyU; rcases hyU with ⟨⟨z, bz⟩, hzS, rfl⟩
      have hmem : z ∈ ψ S ↔ bz = true := by
        simp only [ψ, mem_image, mem_filter]
        refine ⟨?_, fun h ↦ h ▸ ⟨(z, bz), ⟨hzS, rfl⟩, rfl⟩⟩
        rintro ⟨⟨w, bw⟩, ⟨hwS, rfl⟩, rfl⟩; exact (hfin w true bz hwS hzS).symm
      cases hbz : bz
      · have hnot : z ∉ ψ S := fun h ↦ Bool.noConfusion (hbz ▸ hmem.mp h)
        simpa [hnot, hbz] using hzS
      · simpa [hmem.mpr hbz, hbz] using hzS
    · intro hxb; refine ⟨x, hfst ▸ mem_image_of_mem Prod.fst hxb, Prod.ext rfl ?_⟩
      cases b
      · refine decide_eq_false_iff_not.mpr fun hxψ ↦ ?_
        rcases mem_image.mp hxψ with ⟨⟨y, _⟩, hy, rfl⟩
        rcases mem_filter.mp hy with ⟨hyS, rfl⟩
        exact Bool.noConfusion (hfin y true false hyS hxb)
      · exact decide_eq_true_iff.mpr (mem_image.mpr ⟨(x, true), mem_filter.mpr ⟨hxb, rfl⟩, rfl⟩)
  · intro T hT
    rcases mem_image.mp (mem_coe.mp hT) with ⟨c, _, rfl⟩
    ext x; simp only [ψ, φ, mem_image, mem_filter]
    refine ⟨?_, fun hx ↦ ⟨(x, true), ⟨⟨x, (mem_inter.mp hx).2,
      Prod.ext rfl (by simp [hx])⟩, rfl⟩, rfl⟩⟩
    rintro ⟨⟨y, b⟩, ⟨⟨z, _, hz⟩, hb⟩, hy⟩; dsimp only at hb hy; subst hb hy
    simp only [Prod.mk.injEq] at hz; rcases hz with ⟨rfl, hdec⟩; exact decide_eq_true_iff.mp hdec

/-- Characterization of `binaryClass k n`-realizable samples: a valid sample `S` is realizable by
`binaryClass k n` if and only if the binary weight of its positively labeled instances is strictly
less than `k`. -/
theorem realizable_binaryClass_iff {k n : ℕ} {S : Finset (Fin n × Bool)} (hS : isFinSample S) :
    (∃ c ∈ binaryClass k n, ∀ p ∈ S, decide (p.1 ∈ c) = p.2) ↔
      ∑ j ∈ (S.filter fun p ↦ p.2 = true).image Prod.fst, 2 ^ j.1 < k := by
  let P : Finset (Fin n) := (S.filter fun p ↦ p.2 = true).image Prod.fst
  constructor
  · rintro ⟨c, hc, hreal⟩; rcases mem_binaryClass.mp hc with ⟨i, hik, rfl⟩
    have hsub : P ⊆ binaryConcept n i := fun j hj ↦ by
      rcases mem_image.mp hj with ⟨⟨x, b⟩, hx, rfl⟩
      rcases mem_filter.mp hx with ⟨hxS, rfl⟩; exact decide_eq_true_iff.mp (hreal (x, true) hxS)
    exact ((sum_le_sum_of_subset hsub).trans (sum_two_pow_binaryConcept_le n i)).trans_lt hik
  · intro hlt
    refine ⟨binaryConcept n (∑ j ∈ P, 2 ^ j.1), mem_binaryClass.mpr ⟨_, hlt, rfl⟩, ?_⟩
    rintro ⟨x, b⟩ hp; rw [binaryConcept_sum_two_pow]; cases b
    · refine decide_eq_false_iff_not.mpr fun hxP ↦ ?_
      rcases mem_image.mp hxP with ⟨⟨y, _⟩, hy, rfl⟩
      rcases mem_filter.mp hy with ⟨hyS, rfl⟩; exact Bool.noConfusion (hS y true false hyS hp)
    · exact decide_eq_true_iff.mpr (mem_image.mpr ⟨(x, true), mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)

end TraceAndSamples

/-! ### 2. Down-compression monotonicity -/

section DownCompression

/-- Coordinate projection commutes up to subset inclusion with elementwise down-compression:
`(Down.compression a C).image (· ∩ U) ⊆ Down.compression a (C.image (· ∩ U))`. -/
theorem image_inter_compression_subset {α : Type*} [DecidableEq α] (a : α) (U : Finset α)
    (C : Finset (Finset α)) :
    (Down.compression a C).image (· ∩ U) ⊆ Down.compression a (C.image (· ∩ U)) := by
  intro T hT; rcases mem_image.mp hT with ⟨s, hs, rfl⟩; rw [Down.mem_compression] at hs ⊢
  rcases hs with ⟨hsC, hser⟩ | ⟨hsC, hsins⟩
  · refine Or.inl ⟨mem_image_of_mem _ hsC, ?_⟩; rw [← erase_inter]; exact mem_image_of_mem _ hser
  · have ha_not_s : a ∉ s := fun ha ↦ hsC (by rwa [insert_eq_of_mem ha] at hsins)
    have ha_not_inter : a ∉ s ∩ U := fun ha ↦ ha_not_s (mem_inter.mp ha).1
    by_cases haU : a ∈ U
    · have hins : insert a (s ∩ U) ∈ C.image (· ∩ U) :=
        mem_image.mpr ⟨insert a s, hsins, insert_inter_of_mem haU⟩
      by_cases hmem : s ∩ U ∈ C.image (· ∩ U)
      · exact Or.inl ⟨hmem, by rwa [erase_eq_of_notMem ha_not_inter]⟩
      · exact Or.inr ⟨hmem, hins⟩
    · have hmem : s ∩ U ∈ C.image (· ∩ U) :=
        mem_image.mpr ⟨insert a s, hsins, insert_inter_of_notMem haU⟩
      exact Or.inl ⟨hmem, by rwa [erase_eq_of_notMem ha_not_inter]⟩

/-- Down-compression does not increase the size of any coordinate projection `C.image (· ∩ U)`. -/
theorem card_image_inter_compression_le {α : Type*} [DecidableEq α] (a : α) (U : Finset α)
    (C : Finset (Finset α)) : #((Down.compression a C).image (· ∩ U)) ≤ #(C.image (· ∩ U)) :=
  (card_le_card (image_inter_compression_subset a U C)).trans (Down.card_compression a _).le

/-- Down-compression does not increase `projTraceCount`. -/
theorem projTraceCount_compression_le {n : ℕ} (a : Fin n) (C : Finset (Finset (Fin n))) (d : ℕ) :
    projTraceCount (Down.compression a C) d ≤ projTraceCount C d := by
  rw [projTraceCount_def, projTraceCount_def]
  exact sum_le_sum fun U _ ↦ card_image_inter_compression_le a U C

/-- Iterated down-compression yields a downward-closed family `B` of the same cardinality as `C`
with `projTraceCount B d ≤ projTraceCount C d` simultaneously for all `d : ℕ`. -/
theorem exists_isLowerSet_card_eq_projTraceCount_le {n : ℕ} (C : Finset (Finset (Fin n))) :
    ∃ B : Finset (Finset (Fin n)), IsLowerSet (B : Set (Finset (Fin n))) ∧
      #B = #C ∧ ∀ d, projTraceCount B d ≤ projTraceCount C d := by
  let w := ∑ c ∈ C, #c; have hw : ∑ c ∈ C, #c = w := rfl; clear_value w
  induction w using Nat.strong_induction_on generalizing C with
  | ind w ih =>
    by_cases hlow : IsLowerSet (C : Set (Finset (Fin n)))
    · exact ⟨C, hlow, rfl, fun _ ↦ le_rfl⟩
    · rw [Down.isLowerSet_iff_forall_isCompressed] at hlow; push Not at hlow
      obtain ⟨a, ha⟩ := hlow
      have hlt : ∑ c ∈ 𝓓 a C, #c < w := hw ▸ Down.sum_card_compression_lt_of_not_isCompressed ha
      obtain ⟨B, hBlow, hBcard, hBproj⟩ := ih _ hlt (𝓓 a C) rfl
      exact ⟨B, hBlow, hBcard.trans (Down.card_compression a C),
        fun d ↦ (hBproj d).trans (projTraceCount_compression_le a C d)⟩

end DownCompression

/-! ### 3. Exact lower-set formula, recurrences, 3-part induction, and main theorem -/

section LowerSetAndInduction

private lemma card_filter_powersetCard_superset {n : ℕ} {T : Finset (Fin n)} {d : ℕ} :
    #{U ∈ (univ : Finset (Fin n)).powersetCard d | T ⊆ U} =
      if #T ≤ d then (n - #T).choose (d - #T) else 0 := by
  split_ifs with hTd
  · have hbij : #{U ∈ (univ : Finset (Fin n)).powersetCard d | T ⊆ U} =
        #((univ \ T : Finset (Fin n)).powersetCard (d - #T)) := by
      refine card_nbij' (fun U ↦ U \ T) (fun V ↦ T ∪ V) ?_ ?_
        (fun U hU ↦ union_sdiff_of_subset (mem_filter.mp (mem_coe.mp hU)).2) ?_
      · intro U hU; rw [mem_coe, mem_filter, mem_powersetCard] at hU
        rw [mem_coe, mem_powersetCard, card_sdiff_of_subset hU.2, hU.1.2]
        exact ⟨sdiff_subset_sdiff (subset_univ U) Subset.rfl, rfl⟩
      · intro V hV; rw [mem_coe, mem_powersetCard] at hV
        have hdisj : Disjoint T V := disjoint_left.mpr fun _ hxT hxV ↦
          (mem_sdiff.mp (hV.1 hxV)).2 hxT
        rw [mem_coe, mem_filter, mem_powersetCard, card_union_of_disjoint hdisj, hV.2,
          Nat.add_sub_cancel' hTd]
        exact ⟨⟨subset_univ _, rfl⟩, subset_union_left⟩
      · intro V hV; rw [mem_coe, mem_powersetCard] at hV
        dsimp only; rw [union_sdiff_cancel_left (disjoint_left.mpr fun _ hxT hxV ↦
          (mem_sdiff.mp (hV.1 hxV)).2 hxT)]
    rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
  · rw [card_eq_zero, filter_eq_empty_iff]
    exact fun U hU hTU ↦ hTd ((card_le_card hTU).trans_eq (mem_powersetCard.mp hU).2)

/-- Exact trace-counting formula on any downward-closed family `B : Finset (Finset (Fin n))`:
`projTraceCount B d = ∑ T ∈ B with #T ≤ d, (n - #T).choose (d - #T)`. -/
theorem projTraceCount_of_isLowerSet {n : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsLowerSet (B : Set (Finset (Fin n)))) (d : ℕ) :
    projTraceCount B d = ∑ T ∈ B with #T ≤ d, (n - #T).choose (d - #T) := by
  have himg : ∀ U : Finset (Fin n), (B.image fun c ↦ c ∩ U) = {T ∈ B | T ⊆ U} := fun U ↦ by
    ext T; rw [mem_image, mem_filter]
    exact ⟨fun ⟨c, hc, h⟩ ↦ h ▸ ⟨hB inter_subset_left hc, inter_subset_right⟩,
      fun ⟨hTB, hTU⟩ ↦ ⟨T, hTB, inter_eq_left.mpr hTU⟩⟩
  rw [projTraceCount_def]
  simp_rw [himg, card_filter, sum_comm (s := (univ : Finset (Fin n)).powersetCard d) (t := B)]
  have hterm : ∀ T ∈ B, (∑ U ∈ (univ : Finset (Fin n)).powersetCard d, if T ⊆ U then 1 else 0) =
      if #T ≤ d then (n - #T).choose (d - #T) else 0 := fun T _ ↦ by
    rw [← card_filter, card_filter_powersetCard_superset]
  rw [sum_congr rfl hterm, ← sum_filter]

/-- The candidate minimum `d`-dimensional projection trace count for size `k` over `Fin n`,
achieved by `binaryClass k n` when `k ≤ 2 ^ n`. -/
@[expose] def binTraceMin (n d k : ℕ) : ℕ :=
  ∑ i ∈ range k, if (binaryConcept n i).card ≤ d then
    (n - (binaryConcept n i).card).choose (d - (binaryConcept n i).card) else 0

/-- Definitional unfolding of `PaperLib.Finset.binTraceMin`. -/
theorem binTraceMin_def (n d k : ℕ) :
    binTraceMin n d k = ∑ i ∈ range k, if (binaryConcept n i).card ≤ d then
      (n - (binaryConcept n i).card).choose (d - (binaryConcept n i).card) else 0 := rfl

/-- `binTraceMin` vanishes at `k = 0`. -/
@[simp] theorem binTraceMin_zero (n d : ℕ) : binTraceMin n d 0 = 0 := by simp [binTraceMin_def]

/-- Monotonicity of `binTraceMin` in `k`. -/
theorem binTraceMin_mono {n d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    binTraceMin n d k₁ ≤ binTraceMin n d k₂ := by
  rw [binTraceMin_def, binTraceMin_def]; exact sum_le_sum_of_subset (range_mono hk)

/-- Exact evaluation of `binTraceMin n 0 k` for `k ≤ 2 ^ n`. -/
theorem binTraceMin_zero_right {n k : ℕ} (hk : k ≤ 2 ^ n) :
    binTraceMin n 0 k = if k = 0 then 0 else 1 := by
  rw [binTraceMin_def]; cases k with
  | zero => simp
  | succ k' =>
    have h0 : 0 ∈ range (k' + 1) := mem_range.mpr (Nat.zero_lt_succ k')
    rw [← add_sum_erase _ _ h0, ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero k'))]
    have hzero : #(binaryConcept n 0) = 0 := by simp
    have hrest : ∑ i ∈ (range (k' + 1)).erase 0, (if #(binaryConcept n i) ≤ 0 then
        (n - #(binaryConcept n i)).choose (0 - #(binaryConcept n i)) else 0) = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_; rw [mem_erase, mem_range] at hi
      have hpos : 0 < #(binaryConcept n i) := card_pos.mpr (nonempty_iff_ne_empty.mpr fun hempty ↦
        hi.1 ((sum_two_pow_binaryConcept_of_lt (hi.2.trans_le hk)).symm.trans
          (by rw [hempty, sum_empty])))
      exact ite_eq_right fun h ↦ absurd h (by omega)
    rw [hrest, add_zero, ite_eq_left hzero.le, hzero, Nat.sub_zero, Nat.choose_zero_right]

/-- Exact evaluation of `projTraceCount` on `binaryClass k n` for `k ≤ 2 ^ n`. -/
theorem projTraceCount_binaryClass {n d k : ℕ} (hk : k ≤ 2 ^ n) :
    projTraceCount (binaryClass k n) d = binTraceMin n d k := by
  rw [projTraceCount_of_isLowerSet (isLowerSet_binaryClass k n), sum_filter, binaryClass_def,
    sum_image, binTraceMin_def]
  exact (binaryConcept_injOn n).mono fun _ hi ↦ (mem_range.mp (mem_coe.mp hi)).trans_le hk

private lemma mem_map_castSuccEmb {n : ℕ} {s : Finset (Fin n)} {j : Fin n} :
    j.castSucc ∈ s.map Fin.castSuccEmb ↔ j ∈ s := by
  simp only [mem_map, Fin.castSuccEmb, Fin.coe_castAddEmb]
  refine ⟨fun ⟨a, ha, haj⟩ ↦ ?_, fun hj ↦ ⟨j, hj, rfl⟩⟩
  exact Fin.ext (by simpa using congrArg Fin.val haj) ▸ ha

private lemma last_notMem_map_castSuccEmb {n : ℕ} (s : Finset (Fin n)) :
    Fin.last n ∉ s.map Fin.castSuccEmb := by
  intro h; rcases mem_map.mp h with ⟨j, _, hj⟩
  exact j.2.ne (by simpa [Fin.castSuccEmb] using congrArg Fin.val hj)

private lemma binaryConcept_succ_of_lt {m i : ℕ} (hi : i < 2 ^ m) :
    binaryConcept (m + 1) i = (binaryConcept m i).map Fin.castSuccEmb := by
  ext x; refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · simp [Nat.testBit_eq_false_of_lt hi]
  · rw [mem_binaryConcept, Fin.val_castSucc, mem_map_castSuccEmb, mem_binaryConcept]

private lemma binaryConcept_succ_two_pow_add {m i : ℕ} (hi : i < 2 ^ m) :
    binaryConcept (m + 1) (2 ^ m + i) =
      insert (Fin.last m) ((binaryConcept m i).map Fin.castSuccEmb) := by
  have hbits : (2 ^ m + i).bitIndices.toFinset = insert m i.bitIndices.toFinset := by
    have hnot : m ∉ i.bitIndices.toFinset := fun hm ↦
      (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hm)).not_gt hi
    have hsum : ∑ a ∈ insert m i.bitIndices.toFinset, 2 ^ a = 2 ^ m + i := by
      rw [sum_insert hnot, sum_toFinset_bitIndices_two_pow]
    rw [← hsum, toFinset_bitIndices_sum_two_pow]
  ext x; refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · rw [mem_binaryConcept, Fin.val_last, ← Nat.mem_bitIndices, ← List.mem_toFinset, hbits]; simp
  · rw [mem_binaryConcept, Fin.val_castSucc, ← Nat.mem_bitIndices, ← List.mem_toFinset, hbits,
      mem_insert, List.mem_toFinset, Nat.mem_bitIndices, mem_insert, mem_map_castSuccEmb,
      mem_binaryConcept]
    simp [(Fin.castSucc_lt_last j).ne, j.2.ne]

private lemma choose_succ_term {n t d : ℕ} (htn : t ≤ n) :
    (if t ≤ d then (n + 1 - t).choose (d - t) else 0) =
      (if t ≤ d then (n - t).choose (d - t) else 0) +
        (if d = 0 then 0 else if t ≤ d - 1 then (n - t).choose (d - 1 - t) else 0) := by
  cases d with
  | zero => by_cases ht : t = 0 <;> [ (subst ht; simp); simp [show ¬ t ≤ 0 by omega] ]
  | succ d' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_one_sub_one]
    by_cases htd' : t ≤ d'
    · have htd : t ≤ d' + 1 := htd'.trans (Nat.le_succ d')
      simp only [htd, htd', ↓reduceIte]
      rw [show n + 1 - t = (n - t) + 1 by omega, show d' + 1 - t = (d' - t) + 1 by omega,
        Nat.choose_succ_succ, add_comm]
    · by_cases htd : t ≤ d' + 1
      · have hteq : t = d' + 1 := by omega
        rw [ite_eq_left htd, ite_eq_left htd, ite_eq_right htd', hteq, Nat.sub_self,
          Nat.choose_zero_right, Nat.choose_zero_right, add_zero]
      · simp only [htd, htd', ↓reduceIte, add_zero]

/-- Recurrence for `binTraceMin (m + 1) d k` when `k ≤ 2 ^ m`. -/
theorem binTraceMin_succ_of_le {m d k : ℕ} (hk : k ≤ 2 ^ m) :
    binTraceMin (m + 1) d k =
      binTraceMin m d k + (if d = 0 then 0 else binTraceMin m (d - 1) k) := by
  rw [binTraceMin_def, binTraceMin_def]
  have hterm : ∀ i ∈ range k,
      (if #(binaryConcept (m + 1) i) ≤ d then
        (m + 1 - #(binaryConcept (m + 1) i)).choose (d - #(binaryConcept (m + 1) i)) else 0) =
      (if #(binaryConcept m i) ≤ d then (m - #(binaryConcept m i)).choose (d - #(binaryConcept m i))
        else 0) + (if d = 0 then 0 else if #(binaryConcept m i) ≤ d - 1 then
        (m - #(binaryConcept m i)).choose (d - 1 - #(binaryConcept m i)) else 0) := fun i hi ↦ by
    rw [binaryConcept_succ_of_lt ((mem_range.mp hi).trans_le hk), card_map]
    exact choose_succ_term ((card_le_univ _).trans_eq (Fintype.card_fin m))
  rw [sum_congr rfl hterm, sum_add_distrib]; congr 1
  split_ifs with hd <;> [simp; rw [binTraceMin_def]]

/-- Recurrence for `binTraceMin (m + 1) d (2 ^ m + k')` when `k' ≤ 2 ^ m`. -/
theorem binTraceMin_succ_two_pow_add {m d k' : ℕ} (hk' : k' ≤ 2 ^ m) :
    binTraceMin (m + 1) d (2 ^ m + k') =
      binTraceMin (m + 1) d (2 ^ m) + (if d = 0 then 0 else binTraceMin m (d - 1) k') := by
  rw [binTraceMin_def, sum_range_add, ← binTraceMin_def]; congr 1; split_ifs with hd
  · subst hd; refine sum_eq_zero fun i hi ↦ ?_
    rw [binaryConcept_succ_two_pow_add ((mem_range.mp hi).trans_le hk'),
      card_insert_of_notMem (last_notMem_map_castSuccEmb _)]; simp
  · rw [binTraceMin_def]; refine sum_congr rfl fun i hi ↦ ?_
    rw [binaryConcept_succ_two_pow_add ((mem_range.mp hi).trans_le hk'),
      card_insert_of_notMem (last_notMem_map_castSuccEmb _), card_map]
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd; simp

private lemma binTraceMin_succ_add_one {m d k : ℕ} (hk : k ≤ 2 ^ m) :
    binTraceMin (m + 1) (d + 1) k = binTraceMin m (d + 1) k + binTraceMin m d k := by
  simpa using binTraceMin_succ_of_le (d := d + 1) hk

private lemma binTraceMin_succ_two_pow_add_succ {m d k' : ℕ} (hk' : k' ≤ 2 ^ m) :
    binTraceMin (m + 1) (d + 1) (2 ^ m + k') =
      binTraceMin (m + 1) (d + 1) (2 ^ m) + binTraceMin m d k' := by
  simpa using binTraceMin_succ_two_pow_add (d := d + 1) hk'

private lemma binTraceMin_succ2_two_pow_add {m d x : ℕ} (hx : x ≤ 2 ^ m) :
    binTraceMin (m + 2) (d + 1) (2 ^ m + x) =
      binTraceMin (m + 1) (d + 1) (2 ^ m) + binTraceMin (m + 1) d (2 ^ m) +
        binTraceMin (m + 1) d x := by
  have hle : 2 ^ m + x ≤ 2 ^ (m + 1) := by rw [pow_succ, mul_two]; omega
  rw [binTraceMin_succ_add_one hle, binTraceMin_succ_two_pow_add_succ hx,
    binTraceMin_succ_two_pow_add hx, binTraceMin_succ_of_le hx]; omega

private lemma binTraceMin_step1 {m : ℕ}
    (ih1 : ∀ d a b, a + b ≤ 2 ^ m →
      binTraceMin m d (a + b) ≤ binTraceMin m d a + binTraceMin m d b)
    (ih2 : ∀ d a b, a ≤ 2 ^ m → b ≤ 2 ^ m → 2 ^ m < a + b →
      binTraceMin m d (2 ^ m) + binTraceMin m d (a + b - 2 ^ m) ≤
        binTraceMin m d a + binTraceMin m d b) :
    ∀ d a b, a + b ≤ 2 ^ (m + 1) →
      binTraceMin (m + 1) d (a + b) ≤ binTraceMin (m + 1) d a + binTraceMin (m + 1) d b := by
  suffices hsymm : ∀ d a b, b ≤ a → a + b ≤ 2 ^ (m + 1) →
      binTraceMin (m + 1) d (a + b) ≤ binTraceMin (m + 1) d a + binTraceMin (m + 1) d b by
    intro d a b hab; rcases le_total b a with hba | hab'
    · exact hsymm d a b hba hab
    · rw [add_comm a b, add_comm (binTraceMin (m + 1) d a)]; exact hsymm d b a hab' (by omega)
  intro d a b hba hab
  cases d with
  | zero =>
    rw [binTraceMin_zero_right hab, binTraceMin_zero_right (by omega),
      binTraceMin_zero_right (by omega)]
    split_ifs <;> omega
  | succ d' =>
    by_cases ha : a ≤ 2 ^ m
    · by_cases habm : a + b ≤ 2 ^ m
      · rw [binTraceMin_succ_add_one habm, binTraceMin_succ_add_one ha,
          binTraceMin_succ_add_one (hba.trans ha)]
        have h1 := ih1 (d' + 1) a b habm; have h2 := ih1 d' a b habm; omega
      · have hlt : 2 ^ m < a + b := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hlt.le
        rw [hr, binTraceMin_succ_two_pow_add_succ (by omega), binTraceMin_succ_add_one le_rfl,
          binTraceMin_succ_add_one ha, binTraceMin_succ_add_one (hba.trans ha)]
        have h1 := ih2 (d' + 1) a b ha (hba.trans ha) hlt
        have h2 := ih2 d' a b ha (hba.trans ha) hlt
        rw [hr, Nat.add_sub_cancel_left] at h1 h2; omega
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ m < a by omega).le
      have hb : b ≤ 2 ^ m := by omega
      rw [add_assoc, binTraceMin_succ_two_pow_add_succ (by omega),
        binTraceMin_succ_two_pow_add_succ (by omega), binTraceMin_succ_add_one hb]
      have h2 := ih1 d' a' b (by omega); omega

private lemma binTraceMin_step2 {m : ℕ}
    (ih1 : ∀ d a b, a + b ≤ 2 ^ m →
      binTraceMin m d (a + b) ≤ binTraceMin m d a + binTraceMin m d b)
    (ih2 : ∀ d a b, a ≤ 2 ^ m → b ≤ 2 ^ m → 2 ^ m < a + b →
      binTraceMin m d (2 ^ m) + binTraceMin m d (a + b - 2 ^ m) ≤
        binTraceMin m d a + binTraceMin m d b) :
    ∀ d a b, a ≤ 2 ^ (m + 1) → b ≤ 2 ^ (m + 1) → 2 ^ (m + 1) < a + b →
      binTraceMin (m + 1) d (2 ^ (m + 1)) + binTraceMin (m + 1) d (a + b - 2 ^ (m + 1)) ≤
        binTraceMin (m + 1) d a + binTraceMin (m + 1) d b := by
  suffices hsymm : ∀ d a b, b ≤ a → a ≤ 2 ^ (m + 1) → b ≤ 2 ^ (m + 1) → 2 ^ (m + 1) < a + b →
      binTraceMin (m + 1) d (2 ^ (m + 1)) + binTraceMin (m + 1) d (a + b - 2 ^ (m + 1)) ≤
        binTraceMin (m + 1) d a + binTraceMin (m + 1) d b by
    intro d a b ha hb hab; rcases le_total b a with hba | hab'
    · exact hsymm d a b hba ha hb hab
    · rw [add_comm a b, add_comm (binTraceMin (m + 1) d a)]; exact hsymm d b a hab' hb ha (by omega)
  intro d a b hba ha hb hab
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  cases d with
  | zero =>
    rw [binTraceMin_zero_right le_rfl, binTraceMin_zero_right (by omega),
      binTraceMin_zero_right ha, binTraceMin_zero_right hb]
    split_ifs <;> omega
  | succ d' =>
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ m < a by omega).le
    have ha' : a' ≤ 2 ^ m := by omega
    have hfull : binTraceMin (m + 1) (d' + 1) (2 ^ (m + 1)) =
        binTraceMin (m + 1) (d' + 1) (2 ^ m) + binTraceMin m d' (2 ^ m) := by
      rw [hpow, binTraceMin_succ_two_pow_add_succ le_rfl]
    rw [hfull, binTraceMin_succ_two_pow_add_succ ha']
    by_cases hb_gt : 2 ^ m < b
    · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb_gt.le
      have hb' : b' ≤ 2 ^ m := by omega
      rw [binTraceMin_succ_two_pow_add_succ hb',
        show 2 ^ m + a' + (2 ^ m + b') - 2 ^ (m + 1) = a' + b' by omega]
      by_cases hsum' : a' + b' ≤ 2 ^ m
      · rw [binTraceMin_succ_add_one hsum', binTraceMin_succ_add_one (m := m) le_rfl]
        have hmono := binTraceMin_mono (n := m) (d := d' + 1) hsum'
        have h1 := ih1 d' a' b' hsum'; omega
      · have hlt' : 2 ^ m < a' + b' := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hlt'.le
        rw [hr, binTraceMin_succ_two_pow_add_succ (by omega)]
        have h2 := ih2 d' a' b' ha' hb' hlt'; rw [hr, Nat.add_sub_cancel_left] at h2; omega
    · have hbm : b ≤ 2 ^ m := by omega
      have hlt' : 2 ^ m < a' + b := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hlt'.le
      have hr_le_b : r ≤ b := by omega
      rw [show 2 ^ m + a' + b - 2 ^ (m + 1) = r by omega, binTraceMin_succ_add_one hbm,
        binTraceMin_succ_add_one (hr_le_b.trans hbm)]
      have hmono := binTraceMin_mono (n := m) (d := d' + 1) hr_le_b
      have h2 := ih2 d' a' b ha' hbm hlt'; rw [hr, Nat.add_sub_cancel_left] at h2; omega

private lemma binTraceMin_step3 {m : ℕ}
    (ih1 : ∀ d a b, a + b ≤ 2 ^ m →
      binTraceMin m d (a + b) ≤ binTraceMin m d a + binTraceMin m d b)
    (ih2 : ∀ d a b, a ≤ 2 ^ m → b ≤ 2 ^ m → 2 ^ m < a + b →
      binTraceMin m d (2 ^ m) + binTraceMin m d (a + b - 2 ^ m) ≤
        binTraceMin m d a + binTraceMin m d b)
    (ih3 : ∀ d a b, b ≤ a → a ≤ 2 ^ m →
      binTraceMin (m + 1) d (a + b) ≤
        binTraceMin (m + 1) d a + (if d = 0 then 0 else binTraceMin m (d - 1) b)) :
    ∀ d a b, b ≤ a → a ≤ 2 ^ (m + 1) →
      binTraceMin (m + 2) d (a + b) ≤
        binTraceMin (m + 2) d a + (if d = 0 then 0 else binTraceMin (m + 1) (d - 1) b) := by
  intro d a b hba ha
  have hpow1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  have hpow2 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ, mul_two]
  cases d with
  | zero =>
    rw [binTraceMin_zero_right (by omega), binTraceMin_zero_right (by omega)]
    simp only [↓reduceIte, add_zero]; split_ifs <;> omega
  | succ d' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_one_sub_one]
    by_cases ham : a ≤ 2 ^ m
    · rw [binTraceMin_succ_add_one (by omega : a + b ≤ 2 ^ (m + 1)),
        binTraceMin_succ_add_one (by omega : a ≤ 2 ^ (m + 1)),
        binTraceMin_succ_of_le (hba.trans ham)]
      have h3a := ih3 (d' + 1) a b hba ham
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_one_sub_one] at h3a
      have h3b := ih3 d' a b hba ham; omega
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ m < a by omega).le
      have ha' : a' ≤ 2 ^ m := by omega
      rw [binTraceMin_succ2_two_pow_add ha']
      by_cases habm : a' + b ≤ 2 ^ m
      · rw [add_assoc, binTraceMin_succ2_two_pow_add habm]
        have hstep1 := binTraceMin_step1 ih1 ih2 d' a' b (habm.trans (by rw [hpow1]; omega)); omega
      · have hlt' : 2 ^ m < a' + b := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hlt'.le
        have hfull : binTraceMin (m + 2) (d' + 1) (2 ^ (m + 1)) =
            binTraceMin (m + 1) (d' + 1) (2 ^ m) + binTraceMin (m + 1) d' (2 ^ m) +
              binTraceMin (m + 1) d' (2 ^ m) := by rw [hpow1, binTraceMin_succ2_two_pow_add le_rfl]
        rw [show 2 ^ m + a' + b = 2 ^ (m + 1) + r by omega,
          binTraceMin_succ_two_pow_add_succ (by omega), hfull]
        suffices hgoal : binTraceMin (m + 1) d' (2 ^ m) + binTraceMin (m + 1) d' r ≤
            binTraceMin (m + 1) d' a' + binTraceMin (m + 1) d' b by omega
        by_cases hbm : b ≤ 2 ^ m
        · rw [binTraceMin_succ_of_le (m := m) le_rfl, binTraceMin_succ_of_le (by omega),
            binTraceMin_succ_of_le ha', binTraceMin_succ_of_le hbm]
          have h2d := ih2 d' a' b ha' hbm hlt'; rw [hr, Nat.add_sub_cancel_left] at h2d
          cases d' with
          | zero => simp; omega
          | succ d'' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_one_sub_one]
            have h2d' := ih2 d'' a' b ha' hbm hlt'; rw [hr, Nat.add_sub_cancel_left] at h2d'; omega
        · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ m < b by omega).le
          have hb' : b' ≤ a' := by omega
          rw [binTraceMin_succ_two_pow_add (hb'.trans ha'), show r = a' + b' by omega]
          have h3 := ih3 d' a' b' hb' ha'; omega

private lemma binTraceMin_three_part (m : ℕ) :
    (∀ d a b, a + b ≤ 2 ^ m →
      binTraceMin m d (a + b) ≤ binTraceMin m d a + binTraceMin m d b) ∧
    (∀ d a b, a ≤ 2 ^ m → b ≤ 2 ^ m → 2 ^ m < a + b →
      binTraceMin m d (2 ^ m) + binTraceMin m d (a + b - 2 ^ m) ≤
        binTraceMin m d a + binTraceMin m d b) ∧
    (∀ d a b, b ≤ a → a ≤ 2 ^ m →
      binTraceMin (m + 1) d (a + b) ≤
        binTraceMin (m + 1) d a + (if d = 0 then 0 else binTraceMin m (d - 1) b)) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro d a b hab; rw [Nat.pow_zero] at hab
      rcases Nat.eq_zero_or_pos a with rfl | _ <;> rcases Nat.eq_zero_or_pos b with rfl | _ <;>
        simp_all; omega
    · intro d a b ha hb hab; rw [Nat.pow_zero] at ha hb hab
      have ha1 : a = 1 := by omega
      have hb1 : b = 1 := by omega
      subst ha1 hb1; simp
    · intro d a b hba ha; rw [Nat.pow_zero] at ha
      rcases Nat.eq_zero_or_pos b with rfl | _
      · simp
      · have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        subst ha1 hb1
        exact (binTraceMin_succ_two_pow_add (m := 0) (d := d) (k' := 1) le_rfl).le
  | succ m ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    exact ⟨binTraceMin_step1 ih1 ih2, binTraceMin_step2 ih1 ih2, binTraceMin_step3 ih1 ih2 ih3⟩

/-- Subadditivity of `binTraceMin m d` on `a + b ≤ 2 ^ m`. -/
theorem binTraceMin_add_le {m d a b : ℕ} (hab : a + b ≤ 2 ^ m) :
    binTraceMin m d (a + b) ≤ binTraceMin m d a + binTraceMin m d b :=
  (binTraceMin_three_part m).1 d a b hab

/-- Superadditivity of `binTraceMin m d` when `a, b ≤ 2 ^ m` and `2 ^ m < a + b`. -/
theorem binTraceMin_two_pow_add_le {m d a b : ℕ} (ha : a ≤ 2 ^ m) (hb : b ≤ 2 ^ m)
    (hab : 2 ^ m < a + b) :
    binTraceMin m d (2 ^ m) + binTraceMin m d (a + b - 2 ^ m) ≤
      binTraceMin m d a + binTraceMin m d b :=
  (binTraceMin_three_part m).2.1 d a b ha hb hab

/-- Two-slice subadditivity of `binTraceMin (m + 1) d` when `b ≤ a ≤ 2 ^ m`. -/
theorem binTraceMin_succ_add_le {m d a b : ℕ} (hba : b ≤ a) (ha : a ≤ 2 ^ m) :
    binTraceMin (m + 1) d (a + b) ≤
      binTraceMin (m + 1) d a + (if d = 0 then 0 else binTraceMin m (d - 1) b) :=
  (binTraceMin_three_part m).2.2 d a b hba ha

private def dropLast {n : ℕ} (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun j : Fin n ↦ j.castSucc ∈ s

private lemma dropLast_insert_last_map {n : ℕ} (t : Finset (Fin n)) :
    dropLast (insert (Fin.last n) (t.map Fin.castSuccEmb)) = t := by
  ext j; simp [dropLast]

private lemma map_castSucc_dropLast_of_notMem {n : ℕ} {s : Finset (Fin (n + 1))}
    (hs : Fin.last n ∉ s) : (dropLast s).map Fin.castSuccEmb = s := by
  ext x; refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · simp [hs]
  · simp [dropLast]

private lemma insert_last_map_castSucc_dropLast {n : ℕ} {s : Finset (Fin (n + 1))}
    (hs : Fin.last n ∈ s) : insert (Fin.last n) ((dropLast s).map Fin.castSuccEmb) = s := by
  have hdrop : dropLast (s.erase (Fin.last n)) = dropLast s := by
    ext j; simp [dropLast, mem_erase]
  rw [← hdrop, map_castSucc_dropLast_of_notMem (notMem_erase _ _), insert_erase hs]

private def sliceZero {n : ℕ} (B : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  univ.filter fun t ↦ t.map Fin.castSuccEmb ∈ B

private def sliceOne {n : ℕ} (B : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  univ.filter fun t ↦ insert (Fin.last n) (t.map Fin.castSuccEmb) ∈ B

private lemma split_isLowerSet_fin_succ {n : ℕ} {B : Finset (Finset (Fin (n + 1)))}
    (hB : IsLowerSet (B : Set (Finset (Fin (n + 1))))) :
    IsLowerSet (sliceZero B : Set (Finset (Fin n))) ∧
      IsLowerSet (sliceOne B : Set (Finset (Fin n))) ∧
      sliceOne B ⊆ sliceZero B ∧ #B = #(sliceZero B) + #(sliceOne B) ∧
      ∀ d : ℕ, projTraceCount B d =
        projTraceCount (sliceZero B) d +
          (if d = 0 then 0 else projTraceCount (sliceZero B) (d - 1)) +
          (if d = 0 then 0 else projTraceCount (sliceOne B) (d - 1)) := by
  have hB₀ : IsLowerSet (sliceZero B : Set (Finset (Fin n))) := fun _ _ ht ht₁ ↦ by
    rw [mem_coe, sliceZero, mem_filter] at ht₁ ⊢
    exact ⟨mem_univ _, hB (map_subset_map.mpr ht) ht₁.2⟩
  have hB₁ : IsLowerSet (sliceOne B : Set (Finset (Fin n))) := fun _ _ ht ht₁ ↦ by
    rw [mem_coe, sliceOne, mem_filter] at ht₁ ⊢
    exact ⟨mem_univ _, hB (insert_subset_insert _ (map_subset_map.mpr ht)) ht₁.2⟩
  have hsub : sliceOne B ⊆ sliceZero B := fun _ ht ↦ by
    rw [sliceOne, mem_filter] at ht; rw [sliceZero, mem_filter]
    exact ⟨mem_univ _, hB (subset_insert _ _) ht.2⟩
  have hmap₀ : {s ∈ B | Fin.last n ∉ s} = (sliceZero B).image (fun t ↦ t.map Fin.castSuccEmb) := by
    ext s; simp only [mem_filter, mem_image, sliceZero, mem_univ, true_and]
    refine ⟨fun ⟨hsB, hnot⟩ ↦ ⟨dropLast s, by rwa [map_castSucc_dropLast_of_notMem hnot],
      map_castSucc_dropLast_of_notMem hnot⟩,
      fun ⟨t, htB, h⟩ ↦ h ▸ ⟨htB, last_notMem_map_castSuccEmb t⟩⟩
  have hmap₁ : {s ∈ B | Fin.last n ∈ s} =
      (sliceOne B).image (fun t ↦ insert (Fin.last n) (t.map Fin.castSuccEmb)) := by
    ext s; simp only [mem_filter, mem_image, sliceOne, mem_univ, true_and]
    refine ⟨fun ⟨hsB, hmem⟩ ↦ ⟨dropLast s, by rwa [insert_last_map_castSucc_dropLast hmem],
      insert_last_map_castSucc_dropLast hmem⟩, fun ⟨t, htB, h⟩ ↦ h ▸ ⟨htB, mem_insert_self _ _⟩⟩
  have hinj₀ : Set.InjOn (fun t : Finset (Fin n) ↦ t.map Fin.castSuccEmb) (sliceZero B) :=
    fun _ _ _ _ h ↦ Finset.map_injective Fin.castSuccEmb h
  have hinj₁ : Set.InjOn (fun t : Finset (Fin n) ↦ insert (Fin.last n) (t.map Fin.castSuccEmb))
      (sliceOne B) := fun _ _ _ _ h ↦ by
    have hdrop := congrArg dropLast h
    rwa [dropLast_insert_last_map, dropLast_insert_last_map] at hdrop
  have hcard : #B = #(sliceZero B) + #(sliceOne B) := by
    have hpart := card_filter_add_card_filter_not (s := B) (fun s ↦ Fin.last n ∈ s)
    rw [hmap₁, card_image_of_injOn hinj₁, hmap₀, card_image_of_injOn hinj₀] at hpart; omega
  refine ⟨hB₀, hB₁, hsub, hcard, fun d ↦ ?_⟩
  rw [projTraceCount_of_isLowerSet hB d, sum_filter]
  have hsplit := sum_filter_add_sum_filter_not B (fun s ↦ Fin.last n ∈ s)
    (fun T ↦ if #T ≤ d then (n + 1 - #T).choose (d - #T) else 0)
  have hsum₀ :
      (∑ T ∈ {s ∈ B | Fin.last n ∉ s}, if #T ≤ d then (n + 1 - #T).choose (d - #T) else 0) =
        projTraceCount (sliceZero B) d +
          (if d = 0 then 0 else projTraceCount (sliceZero B) (d - 1)) := by
    rw [hmap₀, sum_image hinj₀, projTraceCount_of_isLowerSet hB₀ d, sum_filter]
    have hterm₀ : ∀ t ∈ sliceZero B,
        (if #(t.map Fin.castSuccEmb) ≤ d then
          (n + 1 - #(t.map Fin.castSuccEmb)).choose (d - #(t.map Fin.castSuccEmb)) else 0) =
        (if #t ≤ d then (n - #t).choose (d - #t) else 0) +
          (if d = 0 then 0 else if #t ≤ d - 1 then (n - #t).choose (d - 1 - #t) else 0) :=
      fun t _ ↦ by
        rw [card_map]; exact choose_succ_term ((card_le_univ t).trans_eq (Fintype.card_fin n))
    rw [sum_congr rfl hterm₀, sum_add_distrib]; congr 1
    split_ifs with hd <;> [simp; rw [projTraceCount_of_isLowerSet hB₀ (d - 1), sum_filter]]
  have hsum₁ :
      (∑ T ∈ {s ∈ B | Fin.last n ∈ s}, if #T ≤ d then (n + 1 - #T).choose (d - #T) else 0) =
        if d = 0 then 0 else projTraceCount (sliceOne B) (d - 1) := by
    rw [hmap₁, sum_image hinj₁]; split_ifs with hd
    · subst hd; refine sum_eq_zero fun t _ ↦ ?_
      rw [card_insert_of_notMem (last_notMem_map_castSuccEmb t)]; simp
    · rw [projTraceCount_of_isLowerSet hB₁ (d - 1), sum_filter]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [card_insert_of_notMem (last_notMem_map_castSuccEmb t), card_map]
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd; simp
  omega

/-- Lower bound on `projTraceCount B d` for any downward-closed family
`B : Finset (Finset (Fin n))`: `binTraceMin n d #B ≤ projTraceCount B d`. -/
theorem binTraceMin_card_le_projTraceCount {n : ℕ} {B : Finset (Finset (Fin n))}
    (hB : IsLowerSet (B : Set (Finset (Fin n)))) (d : ℕ) :
    binTraceMin n d #B ≤ projTraceCount B d := by
  induction n generalizing d with
  | zero =>
    by_cases hne : B.Nonempty
    · obtain ⟨s, hs⟩ := hne; have hempty : ∅ ∈ B := hB (empty_subset _) hs
      have hBeq : B = {∅} := by ext t; rw [Subsingleton.elim t ∅]; simp [hempty]
      have hbin : binaryClass 1 0 = {∅} := by ext t; simp [mem_binaryClass, Subsingleton.elim t ∅]
      rw [hBeq, card_singleton, ← hbin, projTraceCount_binaryClass (by decide : 1 ≤ 2 ^ 0)]
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, binTraceMin_zero]; exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨hB₀, hB₁, hsub, hcard, hproj⟩ := split_isLowerSet_fin_succ hB
    have hB₀_le : #(sliceZero B) ≤ 2 ^ n :=
      (card_le_univ _).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])
    have ih₀ := ih hB₀ d
    have ih₀' : (if d = 0 then 0 else binTraceMin n (d - 1) #(sliceZero B)) ≤
        if d = 0 then 0 else projTraceCount (sliceZero B) (d - 1) := by
      split_ifs <;> [exact le_rfl; exact ih hB₀ (d - 1)]
    have ih₁' : (if d = 0 then 0 else binTraceMin n (d - 1) #(sliceOne B)) ≤
        if d = 0 then 0 else projTraceCount (sliceOne B) (d - 1) := by
      split_ifs <;> [exact le_rfl; exact ih hB₁ (d - 1)]
    calc binTraceMin (n + 1) d #B
        = binTraceMin (n + 1) d (#(sliceZero B) + #(sliceOne B)) := congrArg _ hcard
      _ ≤ binTraceMin (n + 1) d #(sliceZero B) +
          (if d = 0 then 0 else binTraceMin n (d - 1) #(sliceOne B)) :=
        binTraceMin_succ_add_le (card_le_card hsub) hB₀_le
      _ = (binTraceMin n d #(sliceZero B) +
            (if d = 0 then 0 else binTraceMin n (d - 1) #(sliceZero B))) +
          (if d = 0 then 0 else binTraceMin n (d - 1) #(sliceOne B)) := by
        rw [binTraceMin_succ_of_le hB₀_le]
      _ ≤ projTraceCount (sliceZero B) d +
          (if d = 0 then 0 else projTraceCount (sliceZero B) (d - 1)) +
          (if d = 0 then 0 else projTraceCount (sliceOne B) (d - 1)) := by omega
      _ = projTraceCount B d := (hproj d).symm

/-- **Main Theorem (Sunde–Håvardstun–Kratochvíl–Telle, generalizing Hart's theorem)**:
among all concept classes `C : Finset (Finset (Fin n))` of size `#C = k`, `binaryClass k n`
minimizes the `d`-dimensional projected trace count `projTraceCount C d`. -/
theorem projTraceCount_binaryClass_le {n d k : ℕ} (C : Finset (Finset (Fin n))) (hC : #C = k) :
    projTraceCount (binaryClass k n) d ≤ projTraceCount C d := by
  have hk : k ≤ 2 ^ n :=
    hC ▸ (card_le_univ C).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])
  obtain ⟨B, hBlow, hBcard, hBproj⟩ := exists_isLowerSet_card_eq_projTraceCount_le C
  calc projTraceCount (binaryClass k n) d = binTraceMin n d k := projTraceCount_binaryClass hk
    _ = binTraceMin n d #B := by rw [hBcard, hC]
    _ ≤ projTraceCount B d := binTraceMin_card_le_projTraceCount hBlow d
    _ ≤ projTraceCount C d := hBproj d

end LowerSetAndInduction

/-! ### 4. Optimality, sharpness, and sample-realizability witnesses -/

section Witnesses

/-- Positive optimality and strict-separation witness at `n = 3, k = 4, d = 1`: `binaryClass 4 3`
achieves `projTraceCount = 5`, strictly below `{∅, {0}, {1}, {2}}` which achieves `6`. -/
theorem exists_projTraceCount_binaryClass_lt_fin_three :
    let C : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {2}};
    #(binaryClass 4 3) = 4 ∧ #C = 4 ∧
      projTraceCount (binaryClass 4 3) 1 = 5 ∧ projTraceCount C 1 = 6 ∧
      projTraceCount (binaryClass 4 3) 1 < projTraceCount C 1 := by
  dsimp only
  refine ⟨card_binaryClass (by decide : 4 ≤ 2 ^ 3), by decide, ?_, by decide, ?_⟩
  · rw [projTraceCount_binaryClass (by decide : 4 ≤ 2 ^ 3)]; decide
  · rw [projTraceCount_binaryClass (by decide : 4 ≤ 2 ^ 3)]; decide

/- Concrete positive and negative witnesses for `isFinSample` and `realizable_binaryClass_iff`
on `binaryClass 4 3`: `{(0, true), (1, true)}` is a realizable sample (binary weight `3 < 4`),
`{(2, true)}` is a valid sample that is not realizable (binary weight `4 ≥ 4`), and
`{(0, true), (0, false)}` is not a valid sample. -/
example :
    let S₁ : Finset (Fin 3 × Bool) := {(0, true), (1, true)};
    let S₂ : Finset (Fin 3 × Bool) := {(2, true)};
    let S₃ : Finset (Fin 3 × Bool) := {(0, true), (0, false)};
    isFinSample S₁ ∧ (∃ c ∈ binaryClass 4 3, ∀ p ∈ S₁, decide (p.1 ∈ c) = p.2) ∧
      isFinSample S₂ ∧ ¬ (∃ c ∈ binaryClass 4 3, ∀ p ∈ S₂, decide (p.1 ∈ c) = p.2) ∧
      ¬ isFinSample S₃ := by
  dsimp only
  have hS₁ : isFinSample ({(0, true), (1, true)} : Finset (Fin 3 × Bool)) := by decide
  have hS₂ : isFinSample ({(2, true)} : Finset (Fin 3 × Bool)) := isFinSample_singleton _
  refine ⟨hS₁, (realizable_binaryClass_iff hS₁).mpr (by decide), hS₂, ?_, by decide⟩
  rw [realizable_binaryClass_iff hS₂]
  decide

end Witnesses

end PaperLib.Finset
