module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.RBell
public import PaperLib.Combinatorics.Enumerative.Touchard
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Finpartition
public import TauCeti.Probability.FreeProbability.Cumulant.Basic

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Fiber Partitions, Map-to-Partition Resummation, Touchard Moments, and Falling-Factorial Limits

This module develops a unified toolkit bridging finite set partitions (`Finpartition`),
Touchard/Bell polynomials, Weyl normal ordering, Poisson exponential moments over `ℝ` and `ℂ`,
and falling-factorial asymptotic limits:

1. **Fiber partitions and resummation (`Finpartition.fiberPartition`)**: defines the fiber
   partition `(⊥ : Finpartition (s.image f)).comap f` of `s : Finset α` along `f : α → β`,
   proves its complete block/membership/extremal API (`parts_fiberPartition`,
   `card_parts_fiberPartition`, `part_fiberPartition_of_mem`, `mem_part_fiberPartition_iff`,
   `fiberPartition_eq_bot_iff`, `fiberPartition_eq_top_iff`), establishes the canonical
   equivalence `Finpartition.fiberEquivEmbedding` to embeddings `P.parts ↪ t`, proves the
   master map-to-partition resummation formulas `Finpartition.sum_fiberPartition_smul`,
   `Finpartition.sum_fiberPartition_mul_prod`, and
   `Finpartition.sum_eq_sum_finpartition_embedding_prod`, and connects them to
   `TauCeti.partitionMoment` (`Finpartition.sum_fiberPartition_partitionMoment`).
2. **Touchard/Bell polynomials, Stirling identities, and Weyl normal ordering**: links
   `Combinatorics.touchardBellPoly` to `Polynomial.touchardPoly` and `Finpartition` sums over
   arbitrary commutative semirings, proves the Touchard binomial addition identity
   `Combinatorics.touchardBellPoly_binomial_add` and ascending-index recurrence
   `Combinatorics.touchardBellPoly_succ_eq_sum_choose`, establishes elementary Bell bounds
   (`Nat.bell_le_factorial` and `Nat.bell_le_pow`), proves the positive-part multinomial
   expansion of `m! * n.stirlingSecond m` (`Nat.factorial_mul_stirlingSecond_eq_sum_pos`), and
   proves the noncommutative Weyl normal-ordering formula
   `Combinatorics.pow_mul_eq_sum_stirlingSecond_mul_pow`.
3. **Poisson moments, complex Touchard series, and falling-factorial asymptotics**: proves
   real and complex Poisson moment identities (`Real.hasSum_pow_mul_exp_neg_div_factorial`,
   `Complex.hasSum_pow_mul_exp_neg_div_factorial`, and `tsum` corollaries), the complex
   exponential generating series for Touchard polynomials
   (`Complex.hasSum_touchardBellPoly_div_factorial`,
   `Complex.hasSum_exp_neg_mul_pow_div_factorial`), and asymptotic limits
   `Nat.tendsto_descFactorial_div_pow`, `Nat.tendsto_factorial_mul_choose_div_pow`, and
   `Real.tendsto_choose_mul_div_pow_mul_one_sub_div`.
4. **Non-vacuity and sharpness witnesses**: concrete checks on `Fin 3 → Fin 2`
   (`Finpartition.fiberPartition_fin_three_witness`), Touchard binomial addition and the
   positive-part Stirling sum at `(n, m) = (3, 2)`
   (`Combinatorics.touchard_stirling_pos_witness`), and a negative separation witness showing
   that relaxing `1 ≤ p j` to `0 ≤ p j` fails at `(n, m) = (2, 2)`
   (`Combinatorics.not_factorial_mul_stirlingSecond_eq_sum_nonneg`).

## Main declarations

- `Finpartition.fiberPartition`, `Finpartition.fiberPartition_def`,
  `Finpartition.mem_parts_fiberPartition_iff`, `Finpartition.parts_fiberPartition`,
  `Finpartition.card_parts_fiberPartition`, `Finpartition.part_fiberPartition_of_mem`,
  `Finpartition.mem_part_fiberPartition_iff`, `Finpartition.part_fiberPartition_eq_part_iff`,
  `Finpartition.fiberPartition_eq_bot_iff`, `Finpartition.fiberPartition_eq_top_iff`.
- `Finpartition.fiberEquivEmbedding`, `Finpartition.fiberEquivEmbedding_apply`,
  `Finpartition.fiberEquivEmbedding_symm_apply`, `Finpartition.card_filter_fiberPartition_eq`,
  `Finpartition.sum_fiberPartition_smul`, `Finpartition.sum_fiberPartition_mul_prod`,
  `Finpartition.sum_eq_sum_finpartition_embedding_prod`,
  `Finpartition.sum_fiberPartition_partitionMoment`.
- `Combinatorics.touchardBellPoly_eq_eval_touchardPoly`,
  `Combinatorics.touchardBellPoly_eq_sum_finpartition`,
  `Combinatorics.touchardBellPoly_binomial_add`,
  `Combinatorics.touchardBellPoly_succ_eq_sum_choose`, `Nat.bell_le_factorial`,
  `Nat.bell_le_pow`, `Nat.factorial_mul_stirlingSecond_eq_sum_pos`,
  `Combinatorics.pow_mul_eq_sum_stirlingSecond_mul_pow`.
- `Real.hasSum_pow_mul_exp_neg_div_factorial`, `Real.tsum_pow_mul_exp_neg_div_factorial`,
  `Complex.hasSum_pow_mul_exp_neg_div_factorial`,
  `Complex.tsum_pow_mul_exp_neg_div_factorial`,
  `Complex.hasSum_touchardBellPoly_div_factorial`, `Complex.tsum_touchardBellPoly_div_factorial`,
  `Complex.hasSum_exp_neg_mul_pow_div_factorial`,
  `Complex.tsum_exp_neg_mul_pow_div_factorial`, `Nat.tendsto_descFactorial_div_pow`,
  `Nat.tendsto_factorial_mul_choose_div_pow`,
  `Real.tendsto_choose_mul_div_pow_mul_one_sub_div`.
- `Finpartition.fiberPartition_fin_three_witness`, `Combinatorics.touchard_stirling_pos_witness`,
  `Combinatorics.not_factorial_mul_stirlingSecond_eq_sum_nonneg`.
-/

public section

open Filter Finset
open scoped Topology

/-! ### 1. Fiber partitions and map-to-partition resummation -/

namespace Finpartition

section FiberAPI

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The finite partition of a finset `s : Finset α` into the nonempty fibers of `f : α → β`,
defined as the pullback `(⊥ : Finpartition (s.image f)).comap f`. -/
@[expose]
def fiberPartition (s : Finset α) (f : α → β) : Finpartition s :=
  (⊥ : Finpartition (s.image f)).comap f

/-- Definitional unfolding of `Finpartition.fiberPartition`. -/
theorem fiberPartition_def (s : Finset α) (f : α → β) :
    fiberPartition s f = (⊥ : Finpartition (s.image f)).comap f :=
  rfl

/-- The parts of `Finpartition.fiberPartition s f` are the fibers `{x ∈ s | f x = b}` for
`b ∈ s.image f`. -/
theorem parts_fiberPartition (s : Finset α) (f : α → β) :
    (fiberPartition s f).parts = (s.image f).image fun b ↦ {x ∈ s | f x = b} := by
  rw [fiberPartition_def, parts_comap, parts_bot, Finset.map_eq_image, Finset.image_image]
  refine Finset.image_congr fun b _ ↦ ?_
  ext x
  simp only [Function.comp_apply, Function.Embedding.coeFn_mk, Finset.mem_filter,
    Finset.mem_singleton]

/-- A finset `B : Finset α` is a block of `Finpartition.fiberPartition s f` if and only if
`B = {x ∈ s | f x = b}` for some `b ∈ s.image f`. -/
theorem mem_parts_fiberPartition_iff {s : Finset α} {f : α → β} {B : Finset α} :
    B ∈ (fiberPartition s f).parts ↔ ∃ b ∈ s.image f, {x ∈ s | f x = b} = B := by
  rw [parts_fiberPartition, Finset.mem_image]

/-- The number of blocks of `Finpartition.fiberPartition s f` equals `#(s.image f)`. -/
@[simp, grind =]
theorem card_parts_fiberPartition (s : Finset α) (f : α → β) :
    #(fiberPartition s f).parts = #(s.image f) := by
  rw [parts_fiberPartition, Finset.card_image_of_injOn]
  intro b₁ hb₁ b₂ hb₂ hEq
  dsimp only at hEq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb₁
  have hx' : x ∈ {y ∈ s | f y = b₂} := by
    rw [← hEq]
    exact Finset.mem_filter.mpr ⟨hx, rfl⟩
  exact (Finset.mem_filter.mp hx').2

/-- The block of `Finpartition.fiberPartition s f` containing `a ∈ s` is `{y ∈ s | f y = f a}`. -/
theorem part_fiberPartition_of_mem {s : Finset α} {f : α → β} {a : α} (ha : a ∈ s) :
    (fiberPartition s f).part a = {y ∈ s | f y = f a} :=
  part_comap_bot ha

/-- An element `y` lies in `(fiberPartition s f).part a` if and only if `a ∈ s`, `y ∈ s`, and
`f y = f a`. -/
@[simp, grind =]
theorem mem_part_fiberPartition_iff {s : Finset α} {f : α → β} {a y : α} :
    y ∈ (fiberPartition s f).part a ↔ a ∈ s ∧ y ∈ s ∧ f y = f a := by
  by_cases ha : a ∈ s
  · rw [part_fiberPartition_of_mem ha, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨ha, h⟩, fun h ↦ h.2⟩
  · rw [(part_eq_empty (fiberPartition s f)).mpr ha]
    simp [ha]

/-- Two points `a, b ∈ s` belong to the same block of `Finpartition.fiberPartition s f` if and
only if `f a = f b`. -/
theorem part_fiberPartition_eq_part_iff {s : Finset α} {f : α → β} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) :
    (fiberPartition s f).part a = (fiberPartition s f).part b ↔ f a = f b := by
  rw [← mem_part_iff_part_eq_part _ ha hb, mem_part_fiberPartition_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hb, ha, h⟩⟩

/-- `Finpartition.fiberPartition s f = ⊥` if and only if `f` is injective on `s`. -/
theorem fiberPartition_eq_bot_iff {s : Finset α} {f : α → β} :
    fiberPartition s f = ⊥ ↔ Set.InjOn f s := by
  rw [eq_bot_iff_forall_card_eq_one]
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h B hB ↦ ?_⟩
  · have hmem : {x ∈ s | f x = f a} ∈ (fiberPartition s f).parts :=
      mem_parts_fiberPartition_iff.mpr ⟨f a, Finset.mem_image_of_mem f ha, rfl⟩
    have hcard : #{x ∈ s | f x = f a} = 1 := h _ hmem
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have ha_mem : a ∈ ({z} : Finset α) := by rw [← hz]; exact Finset.mem_filter.mpr ⟨ha, rfl⟩
    have hb_mem : b ∈ ({z} : Finset α) := by
      rw [← hz]; exact Finset.mem_filter.mpr ⟨hb, hab.symm⟩
    exact (Finset.mem_singleton.mp ha_mem).trans (Finset.mem_singleton.mp hb_mem).symm
  · obtain ⟨b, hb, rfl⟩ := mem_parts_fiberPartition_iff.mp hB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.card_eq_one.mpr ⟨a, Finset.ext fun y ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hy ↦ h hy.1 ha hy.2, by rintro rfl; exact ⟨ha, rfl⟩⟩

/-- `Finpartition.fiberPartition s f = ⊤` if and only if either `s = ∅` or `f` is constant
on `s`. -/
theorem fiberPartition_eq_top_iff {s : Finset α} {f : α → β} :
    fiberPartition s f = ⊤ ↔ s = ∅ ∨ ∀ x ∈ s, ∀ y ∈ s, f x = f y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
    exact Finpartition.ext
      (by rw [parts_eq_empty_iff.mpr rfl, parts_eq_empty_iff.mpr rfl])
  · have hsne : s ≠ ∅ := hs.ne_empty
    refine ⟨fun h ↦ Or.inr fun x hx y hy ↦ ?_, ?_⟩
    · have hpart : (fiberPartition s f).part x = s := by rw [h, part_top hx]
      have hy_mem : y ∈ (fiberPartition s f).part x := by rw [hpart]; exact hy
      exact ((mem_part_fiberPartition_iff.mp hy_mem).2.2).symm
    · rintro (h0 | hconst)
      · exact absurd h0 hsne
      · refine ext_of_part fun a ha ↦ ?_
        rw [part_top ha, part_fiberPartition_of_mem ha]
        ext y
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, hconst y hy a ha⟩⟩

end FiberAPI

section Resummation

/-- Canonical equivalence between functions `f : ι → t` whose fiber partition is a fixed
partition `P : Finpartition (Finset.univ : Finset ι)` and injective assignments `P.parts ↪ t` of
distinct codomain values to the blocks of `P`. -/
@[expose]
noncomputable def fiberEquivEmbedding {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (P : Finpartition (Finset.univ : Finset ι)) (t : Finset β) :
    { f : ι → t // fiberPartition Finset.univ (fun i ↦ (f i : β)) = P } ≃ (P.parts ↪ t) where
  toFun f :=
    { toFun := fun B ↦ f.1 (P.nonempty_of_mem_parts B.2).choose
      inj' := fun B₁ B₂ hEq ↦ by
        let i₁ := (P.nonempty_of_mem_parts B₁.2).choose
        let i₂ := (P.nonempty_of_mem_parts B₂.2).choose
        have hi₁ : i₁ ∈ B₁.1 := (P.nonempty_of_mem_parts B₁.2).choose_spec
        have hi₂ : i₂ ∈ B₂.1 := (P.nonempty_of_mem_parts B₂.2).choose_spec
        have hval : (f.1 i₁ : β) = (f.1 i₂ : β) := congrArg Subtype.val hEq
        have hpart_eq :
            (fiberPartition Finset.univ (fun i ↦ (f.1 i : β))).part i₁ =
              (fiberPartition Finset.univ (fun i ↦ (f.1 i : β))).part i₂ :=
          (part_fiberPartition_eq_part_iff (Finset.mem_univ i₁) (Finset.mem_univ i₂)).mpr hval
        rw [f.2, P.part_eq_of_mem B₁.2 hi₁, P.part_eq_of_mem B₂.2 hi₂] at hpart_eq
        exact Subtype.ext hpart_eq }
  invFun e :=
    ⟨fun i ↦ e ⟨P.part i, P.part_mem.2 (Finset.mem_univ i)⟩, by
      refine ext_of_part fun i _ ↦ ?_
      rw [part_fiberPartition_of_mem (Finset.mem_univ i)]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hval
        have hpart : P.part j = P.part i :=
          congrArg Subtype.val (e.injective (Subtype.ext hval))
        rw [← hpart]
        exact P.mem_part (Finset.mem_univ j)
      · intro hj
        have hpart : P.part j = P.part i :=
          P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ i)) hj
        exact congrArg (fun B ↦ (e B : β)) (Subtype.ext hpart)⟩
  left_inv f := by
    ext i
    dsimp only
    let B : P.parts := ⟨P.part i, P.part_mem.2 (Finset.mem_univ i)⟩
    let j := (P.nonempty_of_mem_parts B.2).choose
    have hjB : j ∈ B.1 := (P.nonempty_of_mem_parts B.2).choose_spec
    have hj_part : P.part j = P.part i := P.part_eq_of_mem B.2 hjB
    have hfp :
        (fiberPartition Finset.univ (fun x ↦ (f.1 x : β))).part j =
          (fiberPartition Finset.univ (fun x ↦ (f.1 x : β))).part i := by
      rw [f.2]; exact hj_part
    exact (part_fiberPartition_eq_part_iff (Finset.mem_univ j) (Finset.mem_univ i)).mp hfp
  right_inv e := by
    ext B
    dsimp only
    let j := (P.nonempty_of_mem_parts B.2).choose
    have hjB : j ∈ B.1 := (P.nonempty_of_mem_parts B.2).choose_spec
    have hpart : (⟨P.part j, P.part_mem.2 (Finset.mem_univ j)⟩ : P.parts) = B :=
      Subtype.ext (P.part_eq_of_mem B.2 hjB)
    exact congrArg (fun C ↦ (e C : β)) hpart

/-- Evaluation of `Finpartition.fiberEquivEmbedding` on `f` and `B : P.parts`. -/
@[simp, grind =]
theorem fiberEquivEmbedding_apply {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (P : Finpartition (Finset.univ : Finset ι)) (t : Finset β)
    (f : { g : ι → t // fiberPartition Finset.univ (fun i ↦ (g i : β)) = P }) (B : P.parts) :
    fiberEquivEmbedding P t f B = f.1 (P.nonempty_of_mem_parts B.2).choose :=
  rfl

/-- Evaluation of the inverse of `Finpartition.fiberEquivEmbedding` on `e : P.parts ↪ t`. -/
@[simp, grind =]
theorem fiberEquivEmbedding_symm_apply {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (P : Finpartition (Finset.univ : Finset ι)) (t : Finset β) (e : P.parts ↪ t) (i : ι) :
    ((fiberEquivEmbedding P t).symm e).1 i = e ⟨P.part i, P.part_mem.2 (Finset.mem_univ i)⟩ :=
  rfl

/-- For `P : Finpartition (Finset.univ : Finset ι)` and `t : Finset β`, the number of maps
`f : ι → t` whose fiber partition equals `P` is `(#t).descFactorial #P.parts`. -/
theorem card_filter_fiberPartition_eq {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (P : Finpartition (Finset.univ : Finset ι)) (t : Finset β) :
    #{f : ι → t | fiberPartition Finset.univ (fun i ↦ (f i : β)) = P} =
      (#t).descFactorial #P.parts := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fiberEquivEmbedding P t),
    Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]

/-- Master map-to-partition resummation over an additive commutative monoid `M`: summing any
weight `w (fiberPartition Finset.univ (fun i ↦ (f i : β)))` over `f : ι → t` yields the
falling-factorial weighted sum over all partitions of `Finset.univ : Finset ι`. -/
theorem sum_fiberPartition_smul {ι β M : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    [AddCommMonoid M] (t : Finset β) (w : Finpartition (Finset.univ : Finset ι) → M) :
    ∑ f : ι → t, w (fiberPartition Finset.univ (fun i ↦ (f i : β))) =
      ∑ P : Finpartition (Finset.univ : Finset ι), (#t).descFactorial #P.parts • w P := by
  have hmaps :
      ∀ f ∈ (Finset.univ : Finset (ι → t)),
        fiberPartition Finset.univ (fun i ↦ (f i : β)) ∈
          (Finset.univ : Finset (Finpartition (Finset.univ : Finset ι))) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hcongr :
      ∑ f ∈ (Finset.univ : Finset (ι → t)) with
          fiberPartition Finset.univ (fun i ↦ (f i : β)) = P,
          w (fiberPartition Finset.univ (fun i ↦ (f i : β))) =
        ∑ _f ∈ (Finset.univ : Finset (ι → t)) with
          fiberPartition Finset.univ (fun i ↦ (_f i : β)) = P, w P :=
    Finset.sum_congr rfl fun f hf ↦ congrArg w (Finset.mem_filter.mp hf).2
  rw [hcongr, Finset.sum_const, card_filter_fiberPartition_eq]

/-- Semiring multiplication form of `Finpartition.sum_fiberPartition_smul` specialized to
block-size products `∏ B ∈ P.parts, g #B`. -/
theorem sum_fiberPartition_mul_prod {ι β R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    [CommSemiring R] (t : Finset β) (g : ℕ → R) :
    ∑ f : ι → t, ∏ B ∈ (fiberPartition Finset.univ (fun i ↦ (f i : β))).parts, g #B =
      ∑ P : Finpartition (Finset.univ : Finset ι),
        ((#t).descFactorial #P.parts : R) * ∏ B ∈ P.parts, g #B := by
  simpa only [nsmul_eq_mul] using
    sum_fiberPartition_smul t (fun P ↦ ∏ B ∈ P.parts, g #B)

/-- Value-dependent fiber-partition resummation factoring through injective block-to-color maps
`e : P.parts ↪ t`: for any block-value weight `h : Finset ι → β → R`,
`∑ f : ι → t, ∏ B : (fiberPartition univ f).parts, h B.1 (common value of f on B)` equals
`∑ P, ∑ e : P.parts ↪ t, ∏ B : P.parts, h B.1 (e B)`. -/
theorem sum_eq_sum_finpartition_embedding_prod {ι β R : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] [CommSemiring R] (t : Finset β) (h : Finset ι → β → R) :
    ∑ f : ι → t,
        ∏ B : (fiberPartition Finset.univ (fun i ↦ (f i : β))).parts,
          h B.1 (f ((fiberPartition Finset.univ
            (fun i ↦ (f i : β))).nonempty_of_mem_parts B.2).choose : β) =
      ∑ P : Finpartition (Finset.univ : Finset ι),
        ∑ e : P.parts ↪ t, ∏ B : P.parts, h B.1 (e B : β) := by
  have hmaps :
      ∀ f ∈ (Finset.univ : Finset (ι → t)),
        fiberPartition Finset.univ (fun i ↦ (f i : β)) ∈
          (Finset.univ : Finset (Finpartition (Finset.univ : Finset ι))) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  refine Finset.sum_bij
    (fun f hf ↦ fiberEquivEmbedding P t ⟨f, (Finset.mem_filter.mp hf).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    ?_ ?_ ?_
  · intro f₁ hf₁ f₂ hf₂ hEq
    exact congrArg Subtype.val ((fiberEquivEmbedding P t).injective hEq)
  · intro e _
    let f := (fiberEquivEmbedding P t).symm e
    refine ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩, ?_⟩
    exact (fiberEquivEmbedding P t).apply_symm_apply e
  · intro f hf
    have hP' : fiberPartition Finset.univ (fun i ↦ (f i : β)) = P := (Finset.mem_filter.mp hf).2
    subst hP'
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    simp only [fiberEquivEmbedding_apply]

/-- Bridge to `TauCeti.partitionMoment`: summing a constant-word partition moment
`TauCeti.partitionMoment φ (fun _ ↦ x) (fiberPartition Finset.univ f)` over all `f : ι → t`
equals `∑ P, ((#t).descFactorial #P.parts : R) * TauCeti.partitionMoment φ (fun _ ↦ x) P`. -/
theorem sum_fiberPartition_partitionMoment {ι β R A : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq β] [CommSemiring R] [Monoid A] (t : Finset β) (φ : A → R) (x : A) :
    ∑ f : ι → t,
        TauCeti.partitionMoment φ (fun _ ↦ x)
          (fiberPartition Finset.univ (fun i ↦ (f i : β))) =
      ∑ P : Finpartition (Finset.univ : Finset ι),
        ((#t).descFactorial #P.parts : R) * TauCeti.partitionMoment φ (fun _ ↦ x) P := by
  simp_rw [TauCeti.partitionMoment_const]
  exact sum_fiberPartition_mul_prod t (fun k ↦ φ (x ^ k))

end Resummation

end Finpartition

/-! ### 2. Touchard/Bell polynomials, Stirling identities, and Weyl normal ordering -/

namespace Combinatorics

/-- Over any commutative ring `R`, `Combinatorics.touchardBellPoly n x` equals the polynomial
evaluation `(Polynomial.touchardPoly R n).eval x`. -/
theorem touchardBellPoly_eq_eval_touchardPoly {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    touchardBellPoly n x = (Polynomial.touchardPoly R n).eval x := by
  rw [touchardBellPoly_def, Polynomial.touchardPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Over any commutative semiring `R` and finset `s`, the Touchard polynomial
`touchardBellPoly #s x` equals the block-count partition sum
`∑ P : Finpartition s, x ^ #P.parts`. -/
theorem touchardBellPoly_eq_sum_finpartition {α R : Type*} [DecidableEq α] [CommSemiring R]
    (s : Finset α) (x : R) :
    touchardBellPoly #s x = ∑ P : Finpartition s, x ^ #P.parts := by
  rw [touchardBellPoly_def]
  have hmaps :
      ∀ P ∈ (Finset.univ : Finset (Finpartition s)), #P.parts ∈ Finset.range (#s + 1) :=
    fun P _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ P ∈ (Finset.univ : Finset (Finpartition s)) with #P.parts = k, x ^ #P.parts =
      ∑ _P ∈ (Finset.univ : Finset (Finpartition s)) with #_P.parts = k, x ^ k :=
    Finset.sum_congr rfl fun P hP ↦ congrArg (x ^ ·) (Finset.mem_filter.mp hP).2
  rw [hcongr, Finset.sum_const, Finpartition.card_filter_card_parts_eq, nsmul_eq_mul]

/-- Binomial addition identity for Touchard polynomials over any commutative semiring `R`:
$T_n(x + y) = \sum_{k=0}^{n} \binom{n}{k} T_k(x) T_{n - k}(y)$. -/
theorem touchardBellPoly_binomial_add {R : Type*} [CommSemiring R] (n : ℕ) (x y : R) :
    touchardBellPoly n (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * touchardBellPoly k x * touchardBellPoly (n - k) y := by
  let s : Finset (Fin n) := Finset.univ
  have hcard : #s = n := by simp [s]
  rw [← hcard, touchardBellPoly_eq_sum_finpartition s (x + y)]
  have hsplit : ∀ P : Finpartition s, (x + y) ^ #P.parts =
      ∑ u ∈ P.parts.powerset, x ^ #u * y ^ (#P.parts - #u) := by
    intro P
    rw [add_pow]
    have hcomm :
        ∑ m ∈ Finset.range (#P.parts + 1),
            x ^ m * y ^ (#P.parts - m) * ↑((#P.parts).choose m) =
          ∑ m ∈ Finset.range (#P.parts + 1),
            (#P.parts).choose m • (x ^ m * y ^ (#P.parts - m)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [nsmul_eq_mul, mul_comm]
    rw [hcomm, ← Finset.sum_powerset_apply_card (fun k ↦ x ^ k * y ^ (#P.parts - k))]
  simp_rw [hsplit]
  let S : Finset (Σ P : Finpartition s, Finset (Finset (Fin n))) :=
    Finset.univ.sigma (fun P ↦ P.parts.powerset)
  have hL : (∑ P : Finpartition s, ∑ u ∈ P.parts.powerset, x ^ #u * y ^ (#P.parts - #u)) =
      ∑ p ∈ S, x ^ #p.2 * y ^ (#p.1.parts - #p.2) := by
    rw [Finset.sum_sigma']
  have hR : (∑ k ∈ Finset.range (#s + 1),
        ((#s).choose k : R) * touchardBellPoly k x * touchardBellPoly (#s - k) y) =
      ∑ A ∈ s.powerset,
        ∑ Q : Finpartition A, ∑ R' : Finpartition (s \ A), x ^ #Q.parts * y ^ #R'.parts := by
    have hpow_card :
        (∑ A ∈ s.powerset,
          ∑ Q : Finpartition A, ∑ R' : Finpartition (s \ A), x ^ #Q.parts * y ^ #R'.parts) =
        ∑ A ∈ s.powerset, touchardBellPoly #A x * touchardBellPoly (#s - #A) y := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hAs : A ⊆ s := Finset.mem_powerset.mp hA
      rw [← Finset.sum_mul_sum, ← touchardBellPoly_eq_sum_finpartition A x,
        ← touchardBellPoly_eq_sum_finpartition (s \ A) y, Finset.card_sdiff_of_subset hAs]
    rw [hpow_card,
      Finset.sum_powerset_apply_card (fun k ↦ touchardBellPoly k x * touchardBellPoly (#s - k) y)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nsmul_eq_mul, mul_assoc]
  rw [hL, hR]
  let T : Finset (Σ A : Finset (Fin n), Finpartition A × Finpartition (s \ A)) :=
    s.powerset.sigma fun A ↦ (Finset.univ : Finset (Finpartition A)) ×ˢ
      (Finset.univ : Finset (Finpartition (s \ A)))
  have hR' : (∑ A ∈ s.powerset,
        ∑ Q : Finpartition A, ∑ R' : Finpartition (s \ A), x ^ #Q.parts * y ^ #R'.parts) =
      ∑ q ∈ T, x ^ #q.2.1.parts * y ^ #q.2.2.parts := by
    calc
      (∑ A ∈ s.powerset,
          ∑ Q : Finpartition A, ∑ R' : Finpartition (s \ A), x ^ #Q.parts * y ^ #R'.parts) =
        ∑ A ∈ s.powerset,
          ∑ q ∈ (Finset.univ : Finset (Finpartition A)) ×ˢ
            (Finset.univ : Finset (Finpartition (s \ A))),
            x ^ #q.1.parts * y ^ #q.2.parts := by
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        exact (Finset.sum_product' (Finset.univ : Finset (Finpartition A))
          (Finset.univ : Finset (Finpartition (s \ A)))
          (fun Q R' ↦ x ^ #Q.parts * y ^ #R'.parts)).symm
      _ = ∑ q ∈ T, x ^ #q.2.1.parts * y ^ #q.2.2.parts := Finset.sum_sigma' _ _ _
  rw [hR']
  refine Finset.sum_bij
    (fun p hp ↦
      let u := p.2
      let A := u.biUnion id
      have hu : u ⊆ p.1.parts := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2
      have hdisj_compl : ∀ B ∈ p.1.parts \ u, B ⊆ s \ A := fun B hB z hzB ↦ by
        obtain ⟨hBp, hBu⟩ := Finset.mem_sdiff.mp hB
        refine Finset.mem_sdiff.mpr ⟨p.1.le hBp hzB, ?_⟩
        rw [Finset.mem_biUnion]
        rintro ⟨C, hCu, hzC⟩
        have hBC : B = C := p.1.eq_of_mem_parts hBp (hu hCu) hzB hzC
        exact hBu (hBC ▸ hCu)
      let Q : Finpartition A :=
        { parts := u
          supIndep := p.1.supIndep.subset hu
          sup_parts := by rw [Finset.sup_eq_biUnion]
          bot_notMem := fun h ↦ p.1.bot_notMem (hu h) }
      let R' : Finpartition (s \ A) :=
        { parts := p.1.parts \ u
          supIndep := p.1.supIndep.subset Finset.sdiff_subset
          sup_parts := by
            rw [Finset.sup_eq_biUnion]
            ext z
            simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff]
            refine ⟨?_, ?_⟩
            · rintro ⟨B, hB, hzB⟩
              exact Finset.mem_sdiff.mp (hdisj_compl B (Finset.mem_sdiff.mpr hB) hzB)
            · rintro ⟨hzs, hzA⟩
              obtain ⟨B, hBp, hzB⟩ := p.1.exists_mem hzs
              refine ⟨B, ⟨hBp, fun hBu ↦ hzA ?_⟩, hzB⟩
              exact Finset.mem_biUnion.mpr ⟨B, hBu, hzB⟩
          bot_notMem := fun h ↦ p.1.bot_notMem (Finset.mem_sdiff.mp h).1 }
      ⟨A, (Q, R')⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    have hu : p.2 ⊆ p.1.parts := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2
    have hAs : p.2.biUnion id ⊆ s := Finset.biUnion_subset.mpr fun B hB ↦ p.1.le (hu hB)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr hAs,
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  · rintro ⟨P₁, u₁⟩ hp₁ ⟨P₂, u₂⟩ hp₂ hEq
    have hu₁ : u₁ ⊆ P₁.parts := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).2
    have hu₂ : u₂ ⊆ P₂.parts := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).2
    have hu_eq : u₁ = u₂ :=
      congrArg (fun q : Σ A : Finset (Fin n), Finpartition A × Finpartition (s \ A) ↦
        q.2.1.parts) hEq
    have hsdiff_eq : P₁.parts \ u₁ = P₂.parts \ u₂ :=
      congrArg (fun q : Σ A : Finset (Fin n), Finpartition A × Finpartition (s \ A) ↦
        q.2.2.parts) hEq
    have hparts_eq : P₁.parts = P₂.parts := by
      rw [← Finset.union_sdiff_of_subset hu₁, ← Finset.union_sdiff_of_subset hu₂, hsdiff_eq, hu_eq]
    exact Sigma.ext (Finpartition.ext hparts_eq) (heq_of_eq hu_eq)
  · rintro ⟨A, ⟨Q, R'⟩⟩ hq
    have hAs : A ⊆ s := Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).1
    have hdisj_parts : Disjoint Q.parts R'.parts := by
      rw [Finset.disjoint_left]
      intro B hBQ hBR
      obtain ⟨z, hzB⟩ := Q.nonempty_of_mem_parts hBQ
      exact (Finset.mem_sdiff.mp (R'.le hBR hzB)).2 (Q.le hBQ hzB)
    let P : Finpartition s :=
      { parts := Q.parts ∪ R'.parts
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro B hB C hC hBC
          rcases Finset.mem_union.mp hB with hBQ | hBR <;>
            rcases Finset.mem_union.mp hC with hCQ | hCR
          · exact Q.supIndep.pairwiseDisjoint hBQ hCQ hBC
          · change Disjoint B C
            rw [Finset.disjoint_left]
            intro z hzB hzC
            exact (Finset.mem_sdiff.mp (R'.le hCR hzC)).2 (Q.le hBQ hzB)
          · change Disjoint B C
            rw [Finset.disjoint_left]
            intro z hzB hzC
            exact (Finset.mem_sdiff.mp (R'.le hBR hzB)).2 (Q.le hCQ hzC)
          · exact R'.supIndep.pairwiseDisjoint hBR hCR hBC
        sup_parts := by
          rw [Finset.sup_union, Q.sup_parts, R'.sup_parts, Finset.union_sdiff_of_subset hAs]
        bot_notMem := by
          rw [bot_eq_empty, Finset.mem_union, not_or]
          exact ⟨Q.bot_notMem, R'.bot_notMem⟩ }
    refine ⟨⟨P, Q.parts⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_powerset.mpr Finset.subset_union_left⟩, ?_⟩
    have hA_eq : Q.parts.biUnion id = A := by
      rw [← Finset.sup_eq_biUnion, Q.sup_parts]
    have hR_parts : P.parts \ Q.parts = R'.parts := by
      change (Q.parts ∪ R'.parts) \ Q.parts = R'.parts
      exact Finset.union_sdiff_cancel_left hdisj_parts
    have hsigma_eq :
        ∀ (A' : Finset (Fin n)) (Q' : Finpartition A') (R'' : Finpartition (s \ A')),
          A' = A → Q'.parts = Q.parts → R''.parts = R'.parts →
          (⟨A', (Q', R'')⟩ : Σ B : Finset (Fin n), Finpartition B × Finpartition (s \ B)) =
            ⟨A, (Q, R')⟩ := by
      rintro _ Q' R'' rfl hQ hR
      simp only [Finpartition.ext hQ, Finpartition.ext hR]
    exact hsigma_eq _ _ _ hA_eq rfl hR_parts
  · intro p hp
    have hu : p.2 ⊆ p.1.parts := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2
    rw [Finset.card_sdiff_of_subset hu]

/-- Ascending-index recurrence for Touchard polynomials over any commutative semiring `R`:
$T_{n + 1}(x) = x \sum_{k=0}^{n} \binom{n}{k} T_k(x)$. -/
theorem touchardBellPoly_succ_eq_sum_choose {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    touchardBellPoly (n + 1) x =
      x * ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * touchardBellPoly k x := by
  rw [Combinatorics.touchardBellPoly_succ, ← Finset.sum_range_reflect]
  refine congrArg (x * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, Nat.sub_sub_self hk', Nat.choose_symm hk']

private lemma weyl_pow_mul_comm {R : Type*} [Ring R] {x y : R} (hyx : y * x = x * y + 1) (k : ℕ) :
    y ^ (k + 1) * x = x * y ^ (k + 1) + ((k + 1 : ℕ) : R) * y ^ k := by
  induction k with
  | zero =>
    simpa [pow_one, pow_zero] using hyx
  | succ k ih =>
    have hcomm : y * (((k + 1 : ℕ) : R) * y ^ k) = ((k + 1 : ℕ) : R) * (y * y ^ k) := by
      rw [← mul_assoc, ← Nat.cast_comm, mul_assoc]
    have hcast : ((k + 2 : ℕ) : R) = 1 + ((k + 1 : ℕ) : R) := by
      rw [show k + 2 = 1 + (k + 1) by omega, Nat.cast_add, Nat.cast_one]
    calc
      y ^ (k + 2) * x = y * (y ^ (k + 1) * x) := by rw [pow_succ', mul_assoc]
      _ = y * (x * y ^ (k + 1) + ((k + 1 : ℕ) : R) * y ^ k) := by rw [ih]
      _ = (y * x) * y ^ (k + 1) + ((k + 1 : ℕ) : R) * (y * y ^ k) := by
        rw [mul_add, mul_assoc, hcomm]
      _ = (x * y + 1) * y ^ (k + 1) + ((k + 1 : ℕ) : R) * y ^ (k + 1) := by
        rw [hyx, ← pow_succ']
      _ = x * y ^ (k + 2) + ((k + 2 : ℕ) : R) * y ^ (k + 1) := by
        rw [add_mul, one_mul, mul_assoc, ← pow_succ', add_assoc, hcast, add_mul, one_mul]

private lemma weyl_monomial_mul {R : Type*} [Ring R] {x y : R} (hyx : y * x = x * y + 1) (k : ℕ) :
    (x ^ k * y ^ k) * (x * y) = (k : R) * (x ^ k * y ^ k) + x ^ (k + 1) * y ^ (k + 1) := by
  cases k with
  | zero =>
    simp
  | succ k =>
    have hcomm1 : (((k + 1 : ℕ) : R) * y ^ k) * y = ((k + 1 : ℕ) : R) * (y ^ k * y) := by
      rw [mul_assoc]
    have hcomm2 : x ^ (k + 1) * (((k + 1 : ℕ) : R) * y ^ (k + 1)) =
        ((k + 1 : ℕ) : R) * (x ^ (k + 1) * y ^ (k + 1)) := by
      rw [← mul_assoc, ← Nat.cast_comm, mul_assoc]
    calc
      (x ^ (k + 1) * y ^ (k + 1)) * (x * y) = x ^ (k + 1) * ((y ^ (k + 1) * x) * y) := by
        simp only [mul_assoc]
      _ = x ^ (k + 1) * ((x * y ^ (k + 1) + ((k + 1 : ℕ) : R) * y ^ k) * y) := by
        rw [weyl_pow_mul_comm hyx k]
      _ = x ^ (k + 1) * (x * (y ^ (k + 1) * y) + ((k + 1 : ℕ) : R) * (y ^ k * y)) := by
        rw [add_mul, mul_assoc, hcomm1]
      _ = x ^ (k + 2) * y ^ (k + 2) + ((k + 1 : ℕ) : R) * (x ^ (k + 1) * y ^ (k + 1)) := by
        rw [mul_add, ← mul_assoc (x ^ (k + 1)), ← pow_succ, ← pow_succ, ← pow_succ, hcomm2]
      _ = ((k + 1 : ℕ) : R) * (x ^ (k + 1) * y ^ (k + 1)) + x ^ (k + 2) * y ^ (k + 2) := by
        rw [add_comm]

/-- Weyl normal-ordering formula over any (possibly noncommutative) ring `R`: if
`y * x = x * y + 1`, then $(xy)^n = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} x^k y^k$. -/
theorem pow_mul_eq_sum_stirlingSecond_mul_pow {R : Type*} [Ring R] {x y : R}
    (hyx : y * x = x * y + 1) (n : ℕ) :
    (x * y) ^ n = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * (x ^ k * y ^ k) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    calc
      (x * y) ^ (n + 1) = (x * y) ^ n * (x * y) := pow_succ _ n
      _ = (∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : R) * (x ^ k * y ^ k)) * (x * y) := by rw [ih]
      _ = ∑ k ∈ Finset.range (n + 1),
            ((Nat.stirlingSecond n k : R) * (k : R)) * (x ^ k * y ^ k) +
          ∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : R) * (x ^ (k + 1) * y ^ (k + 1)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, weyl_monomial_mul hyx k, mul_add, mul_assoc]
      _ = (∑ k ∈ Finset.range n,
            ((Nat.stirlingSecond n (k + 1) : R) * ((k + 1 : ℕ) : R)) *
              (x ^ (k + 1) * y ^ (k + 1))) +
          ∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : R) * (x ^ (k + 1) * y ^ (k + 1)) := by
        congr 1
        rw [Finset.sum_range_succ']
        simp
      _ = ∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond (n + 1) (k + 1) : R) * (x ^ (k + 1) * y ^ (k + 1)) := by
        rw [Finset.sum_range_succ (fun k ↦
            (Nat.stirlingSecond (n + 1) (k + 1) : R) * (x ^ (k + 1) * y ^ (k + 1))),
          Finset.sum_range_succ (fun k ↦
            (Nat.stirlingSecond n k : R) * (x ^ (k + 1) * y ^ (k + 1))),
          ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Nat.stirlingSecond_succ_succ, Nat.mul_comm (k + 1), Nat.cast_add,
            Nat.cast_mul, Nat.cast_one, add_mul]
        · rw [Nat.stirlingSecond_self, Nat.stirlingSecond_self]
      _ = ∑ k ∈ Finset.range (n + 2),
            (Nat.stirlingSecond (n + 1) k : R) * (x ^ k * y ^ k) := by
        rw [Finset.sum_range_succ' (fun k ↦
          (Nat.stirlingSecond (n + 1) k : R) * (x ^ k * y ^ k))]
        simp

end Combinatorics

namespace Nat

/-- Every Bell number is bounded above by the corresponding factorial: `n.bell ≤ n !`. -/
theorem bell_le_factorial (n : ℕ) : n.bell ≤ n ! := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp
    | succ m =>
      have hbell : (m + 1).bell = ∑ k ∈ Finset.range (m + 1), m.choose k * k.bell := by
        have h1 := Combinatorics.touchardBellPoly_succ_eq_sum_choose (R := ℕ) m 1
        simpa only [Combinatorics.touchardBellPoly_one, Nat.cast_id, one_mul] using h1
      rw [hbell]
      have hterm : ∀ k ∈ Finset.range (m + 1), m.choose k * k.bell ≤ m ! := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc
          m.choose k * k.bell ≤ m.choose k * k ! :=
            Nat.mul_le_mul_left _ (ih k (Finset.mem_range.mp hk))
          _ ≤ m.choose k * k ! * (m - k)! :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
          _ = m ! := Nat.choose_mul_factorial_mul_factorial hkm
      calc
        ∑ k ∈ Finset.range (m + 1), m.choose k * k.bell ≤
            ∑ _k ∈ Finset.range (m + 1), m ! := Finset.sum_le_sum hterm
        _ = (m + 1) * m ! := by simp
        _ = (m + 1)! := (Nat.factorial_succ m).symm

/-- Every Bell number is bounded above by `n ^ n`: `n.bell ≤ n ^ n`. -/
theorem bell_le_pow (n : ℕ) : n.bell ≤ n ^ n := by
  refine (bell_le_factorial n).trans ?_
  induction n with
  | zero =>
    simp
  | succ m ih =>
    calc
      (m + 1)! = (m + 1) * m ! := Nat.factorial_succ m
      _ ≤ (m + 1) * m ^ m := Nat.mul_le_mul_left _ ih
      _ ≤ (m + 1) * (m + 1) ^ m :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) m)
      _ = (m + 1) ^ (m + 1) := by rw [← pow_succ']

section MultinomialStirling

private lemma sum_card_fiber_eq {n m : ℕ} (f : Fin n → Fin m) :
    ∑ j : Fin m, #{i : Fin n | f i = j} = n := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), f i ∈ (Finset.univ : Finset (Fin m)) :=
    fun _ _ ↦ Finset.mem_univ _
  have hsum := Finset.sum_fiberwise_of_maps_to hmaps (fun _ : Fin n ↦ (1 : ℕ))
  simpa using hsum

private lemma orderIsoOfFin_val_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α} {k : ℕ}
    (hs : s₁ = s₂) (h₁ : #s₁ = k) (h₂ : #s₂ = k) (i : Fin k) :
    (s₁.orderIsoOfFin h₁ i).1 = (s₂.orderIsoOfFin h₂ i).1 := by
  subst hs
  rfl

private def fiberEquivStepToFun {a n' k : ℕ} (p' : Fin k → ℕ)
    (f : { f : Fin (a + n') → Fin (k + 1) //
        #{i : Fin (a + n') | f i = 0} = a ∧
          ∀ j : Fin k, #{i : Fin (a + n') | f i = j.succ} = p' j }) :
    Σ _S : (Finset.univ : Finset (Fin (a + n'))).powersetCard a,
      { g : Fin n' → Fin k // ∀ j : Fin k, #{r : Fin n' | g r = j} = p' j } :=
  let U : Finset (Fin (a + n')) := Finset.univ
  let S : Finset (Fin (a + n')) := U.filter fun i ↦ f.1 i = 0
  have hScard : #S = a := f.2.1
  have hcompl_card : #(U \ S) = n' := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hScard, Nat.add_sub_cancel_left]
  let eS : Fin n' ≃o ↥(U \ S) := (U \ S).orderIsoOfFin hcompl_card
  let g : Fin n' → Fin k := fun r ↦
    have hne0 : f.1 (eS r).1 ≠ 0 := by
      have hmem := (eS r).2
      simp only [S, U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hmem
      exact hmem
    (f.1 (eS r).1).pred hne0
  ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩, ⟨g, fun j ↦ by
    rw [← f.2.2 j]
    refine Finset.card_bij (fun r _ ↦ (eS r).1) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsucc : ((g r).succ) = f.1 (eS r).1 := Fin.succ_pred _ _
      rw [← hsucc, hr.2]
    · intro r₁ _ r₂ _ hEq
      exact eS.injective (Subtype.ext hEq)
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hiS : i ∈ U \ S := by
        simp only [S, U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, hi.2,
          Fin.succ_ne_zero, not_false_eq_true]
      refine ⟨eS.symm ⟨i, hiS⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Fin.succ_injective
      have hsucc : ((g (eS.symm ⟨i, hiS⟩)).succ) = f.1 (eS (eS.symm ⟨i, hiS⟩)).1 :=
        Fin.succ_pred _ _
      simpa [hi.2] using hsucc⟩⟩

private def fiberEquivStepInvFun {a n' k : ℕ} (p' : Fin k → ℕ)
    (q : Σ _S : (Finset.univ : Finset (Fin (a + n'))).powersetCard a,
      { g : Fin n' → Fin k // ∀ j : Fin k, #{r : Fin n' | g r = j} = p' j }) :
    { f : Fin (a + n') → Fin (k + 1) //
        #{i : Fin (a + n') | f i = 0} = a ∧
          ∀ j : Fin k, #{i : Fin (a + n') | f i = j.succ} = p' j } :=
  let U : Finset (Fin (a + n')) := Finset.univ
  let S : Finset (Fin (a + n')) := q.1.1
  have hScard : #S = a := (Finset.mem_powersetCard.mp q.1.2).2
  have hcompl_card : #(U \ S) = n' := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hScard, Nat.add_sub_cancel_left]
  let eS : Fin n' ≃o ↥(U \ S) := (U \ S).orderIsoOfFin hcompl_card
  let f : Fin (a + n') → Fin (k + 1) := fun i ↦
    if hi : i ∈ S then 0
    else (q.2.1 (eS.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)).succ
  have hf0 : #{i : Fin (a + n') | f i = 0} = a := by
    have hfilt : (U.filter fun i : Fin (a + n') ↦ f i = 0) = S := by
      ext i
      simp only [f, U, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ S <;> simp [hi]
    rw [hfilt, hScard]
  ⟨f, hf0, fun j ↦ by
    rw [← q.2.2 j]
    refine (Finset.card_bij (fun r _ ↦ (eS r).1) ?_ ?_ ?_).symm
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      have hrS : (eS r).1 ∉ S := (Finset.mem_sdiff.mp (eS r).2).2
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [f, hrS, ↓reduceDIte]
      have hsub : (⟨(eS r).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrS⟩⟩ : ↥(U \ S)) =
          eS r := Subtype.ext rfl
      rw [hsub, eS.symm_apply_apply, hr.2]
    · intro r₁ _ r₂ _ hEq
      exact eS.injective (Subtype.ext hEq)
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hiS : i ∉ S := by
        intro hiS
        exact (Fin.succ_ne_zero j) (by simpa [f, hiS] using hi.2.symm)
      refine ⟨eS.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hval : (q.2.1 (eS.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩⟩)).succ =
          j.succ := by
        simpa [f, hiS] using hi.2
      exact Fin.succ_injective k hval⟩

private lemma fiberEquivStepInvFun_apply {a n' k : ℕ} (p' : Fin k → ℕ)
    (S : (Finset.univ : Finset (Fin (a + n'))).powersetCard a)
    (g : { g : Fin n' → Fin k // ∀ j : Fin k, #{r : Fin n' | g r = j} = p' j })
    (i : Fin (a + n')) :
    (fiberEquivStepInvFun p' ⟨S, g⟩).1 i =
      if hi : i ∈ S.1 then 0
      else (g.1 (((Finset.univ \ S.1).orderIsoOfFin
        (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S.1), Finset.card_univ,
            Fintype.card_fin, (Finset.mem_powersetCard.mp S.2).2, Nat.add_sub_cancel_left])).symm
        ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)).succ :=
  rfl

private lemma fiberEquivStep_left_inv {a n' k : ℕ} (p' : Fin k → ℕ)
    (f : { f : Fin (a + n') → Fin (k + 1) //
        #{i : Fin (a + n') | f i = 0} = a ∧
          ∀ j : Fin k, #{i : Fin (a + n') | f i = j.succ} = p' j }) :
    fiberEquivStepInvFun p' (fiberEquivStepToFun p' f) = f := by
  ext i
  dsimp only [fiberEquivStepToFun, fiberEquivStepInvFun]
  by_cases hi : f.1 i = 0
  · have hiS : i ∈ Finset.univ.filter (fun x ↦ f.1 x = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    simp [hiS, hi]
  · have hiS : i ∉ Finset.univ.filter (fun x ↦ f.1 x = 0) := by
      simp [hi]
    simp only [hiS, ↓reduceDIte]
    rw [Fin.succ_pred]
    simp

private lemma fiberEquivStep_right_inv {a n' k : ℕ} (p' : Fin k → ℕ)
    (q : Σ _S : (Finset.univ : Finset (Fin (a + n'))).powersetCard a,
      { g : Fin n' → Fin k // ∀ j : Fin k, #{r : Fin n' | g r = j} = p' j }) :
    fiberEquivStepToFun p' (fiberEquivStepInvFun p' q) = q := by
  obtain ⟨⟨S, hS⟩, ⟨g, hg⟩⟩ := q
  have hS_eq :
      (Finset.univ.filter fun i : Fin (a + n') ↦
        (fiberEquivStepInvFun p' ⟨⟨S, hS⟩, ⟨g, hg⟩⟩).1 i = 0) = S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiberEquivStepInvFun_apply]
    by_cases hi : i ∈ S <;> simp [hi]
  refine Sigma.ext (Subtype.ext hS_eq) (heq_of_eq (Subtype.ext (funext fun i ↦ ?_)))
  dsimp only [fiberEquivStepToFun]
  apply Fin.ext
  rw [Fin.val_pred]
  have hcard : #((Finset.univ : Finset (Fin (a + n'))) \ S) = n' := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2, Nat.add_sub_cancel_left]
  have hcard' :
      #((Finset.univ : Finset (Fin (a + n'))) \
          (Finset.univ.filter fun x ↦
            (fiberEquivStepInvFun p' ⟨⟨S, hS⟩, ⟨g, hg⟩⟩).1 x = 0)) = n' := by
    rw [hS_eq]
    exact hcard
  rw [orderIsoOfFin_val_congr (congrArg (Finset.univ \ ·) hS_eq) hcard' hcard i,
    fiberEquivStepInvFun_apply]
  set eS := ((Finset.univ : Finset (Fin (a + n'))) \ S).orderIsoOfFin hcard
  have heSi : (eS i).1 ∉ S := (Finset.mem_sdiff.mp (eS i).2).2
  simp only [heSi, ↓reduceDIte]
  have hsub : (⟨(eS i).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heSi⟩⟩ :
      ↥((Finset.univ : Finset (Fin (a + n'))) \ S)) = eS i := Subtype.ext rfl
  rw [hsub, eS.symm_apply_apply]
  simp

private def fiberEquivStep {a n' k : ℕ} (p' : Fin k → ℕ) :
    { f : Fin (a + n') → Fin (k + 1) //
        #{i : Fin (a + n') | f i = 0} = a ∧
          ∀ j : Fin k, #{i : Fin (a + n') | f i = j.succ} = p' j } ≃
      Σ _S : (Finset.univ : Finset (Fin (a + n'))).powersetCard a,
        { g : Fin n' → Fin k // ∀ j : Fin k, #{r : Fin n' | g r = j} = p' j } where
  toFun := fiberEquivStepToFun p'
  invFun := fiberEquivStepInvFun p'
  left_inv := fiberEquivStep_left_inv p'
  right_inv := fiberEquivStep_right_inv p'

private theorem card_filter_fiber_eq_multinomial :
    ∀ (m n : ℕ) (p : Fin m → ℕ),
      ∑ j : Fin m, p j = n →
      #{f : Fin n → Fin m | ∀ j : Fin m, #{i : Fin n | f i = j} = p j} =
        Nat.multinomial Finset.univ p
  | 0, n, p, hsum => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    subst hsum
    have hcard : #{f : Fin 0 → Fin 0 | ∀ j : Fin 0, #{i : Fin 0 | f i = j} = p j} = 1 := by
      have hfilt : (Finset.univ.filter fun f : Fin 0 → Fin 0 ↦
          ∀ j : Fin 0, #{i : Fin 0 | f i = j} = p j) = Finset.univ := by
        ext f
        simp
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    rw [hcard, Finset.univ_eq_empty, Nat.multinomial_empty]
  | k + 1, n, p, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    set a := p 0
    let p' : Fin k → ℕ := fun j ↦ p j.succ
    set n' := ∑ j : Fin k, p' j
    have hn : a + n' = n := hsum
    subst hn
    have hcard_equiv :
        #{f : Fin (a + n') → Fin (k + 1) | ∀ j : Fin (k + 1), #{i | f i = j} = p j} =
          (a + n').choose a * Nat.multinomial Finset.univ p' := by
      have hpred : (Finset.univ.filter fun f : Fin (a + n') → Fin (k + 1) ↦
            ∀ j : Fin (k + 1), #{i | f i = j} = p j) =
          (Finset.univ.filter fun f : Fin (a + n') → Fin (k + 1) ↦
            #{i | f i = 0} = a ∧ ∀ j : Fin k, #{i | f i = j.succ} = p' j) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, p']
        exact ⟨fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩, fun h j ↦ Fin.cases h.1 h.2 j⟩
      rw [hpred, ← Fintype.card_subtype, Fintype.card_congr (fiberEquivStep p'),
        Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Fintype.card_subtype,
        card_filter_fiber_eq_multinomial k n' p' rfl, smul_eq_mul]
    rw [hcard_equiv]
    have hspec_all :
        (a ! * ∏ j : Fin k, (p' j)!) * Nat.multinomial Finset.univ p = (a + n')! := by
      have h := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin (k + 1)))) (f := p)
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ] at h
      exact h
    have hspec_rhs :
        (a ! * ∏ j : Fin k, (p' j)!) * ((a + n').choose a * Nat.multinomial Finset.univ p') =
          (a + n')! := by
      calc
        (a ! * ∏ j : Fin k, (p' j)!) * ((a + n').choose a * Nat.multinomial Finset.univ p') =
            (a + n').choose a * a ! * ((∏ j : Fin k,
              (p' j)!) * Nat.multinomial Finset.univ p') := by
          ring
        _ = (a + n').choose a * a ! * n' ! := by
          rw [Nat.multinomial_spec]
        _ = (a + n')! := by
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a n')
          rwa [Nat.add_sub_cancel_left] at h
    have hprod_pos : 0 < a ! * ∏ j : Fin k, (p' j)! :=
      Nat.mul_pos (Nat.factorial_pos a) (Finset.prod_pos fun j _ ↦ Nat.factorial_pos _)
    exact (Nat.eq_of_mul_eq_mul_left hprod_pos (hspec_all.trans hspec_rhs.symm)).symm

end MultinomialStirling

/-- Positive-part multinomial expansion of `m! * n.stirlingSecond m`: the number of surjections
from `Fin n` onto `Fin m` decomposes according to the `m`-tuple of positive fiber sizes
`p : Fin m → ℕ` summing to `n`. -/
theorem factorial_mul_stirlingSecond_eq_sum_pos (n m : ℕ) :
    m ! * n.stirlingSecond m =
      ∑ p ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter
        (fun p ↦ ∑ j, p j = n),
        n ! / ∏ j : Fin m, (p j)! := by
  let S_pos : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter (fun p ↦ ∑ j, p j = n)
  let fiberSizes : (Fin n → Fin m) → (Fin m → ℕ) := fun f j ↦ #{i : Fin n | f i = j}
  have hsurj_iff : ∀ f : Fin n → Fin m, Function.Surjective f ↔ fiberSizes f ∈ S_pos := by
    intro f
    simp only [S_pos, fiberSizes, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    rw [sum_card_fiber_eq]
    simp only [and_true]
    constructor
    · intro hsurj j
      obtain ⟨i, hi⟩ := hsurj j
      refine ⟨Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, ?_⟩
      exact (Finset.card_filter_le _ _).trans (by simp)
    · intro hbounds j
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (hbounds j).1
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hcard_surj : #{f : Fin n → Fin m | Function.Surjective f} = m ! * n.stirlingSecond m := by
    simpa [Fintype.card_fin] using
      (Finset.card_filter_surjective (α := Fin n) (β := Fin m))
  rw [← hcard_surj]
  have hfilt_eq :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ Function.Surjective f) =
        Finset.univ.filter fun f : Fin n → Fin m ↦ fiberSizes f ∈ S_pos := by
    ext f
    simp [hsurj_iff]
  rw [hfilt_eq, Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := fiberSizes) (t := S_pos) fun _ hf ↦
      (Finset.mem_filter.mp hf).2]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_sum : ∑ j : Fin m, p j = n := (Finset.mem_filter.mp hp).2
  have hfib_filt :
      (Finset.univ.filter fun f : Fin n → Fin m ↦ fiberSizes f ∈ S_pos ∧ fiberSizes f = p) =
        Finset.univ.filter fun f : Fin n → Fin m ↦ ∀ j : Fin m, #{i : Fin n | f i = j} = p j := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, fiberSizes]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨funext h ▸ hp, h⟩⟩
  rw [← Finset.card_eq_sum_ones, Finset.filter_filter, hfib_filt,
    card_filter_fiber_eq_multinomial m n p hp_sum]
  have hprod_pos : 0 < ∏ j : Fin m, (p j)! :=
    Finset.prod_pos fun j _ ↦ Nat.factorial_pos _
  have hspec := Nat.multinomial_spec (s := (Finset.univ : Finset (Fin m))) (f := p)
  rw [hp_sum] at hspec
  rw [← hspec, Nat.mul_div_cancel_left _ hprod_pos]

end Nat

/-! ### 3. Poisson moments, complex Touchard series, and falling-factorial asymptotics -/

section PoissonMoments

private lemma natCast_pow_eq_sum_stirlingSecond_mul_descFactorial {R : Type*} [CommRing R]
    (m n : ℕ) :
    (m : R) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * (m.descFactorial k : R) := by
  have h := add_pow_eq_sum_rStirlingSecond_mul_descPochhammer_eval (R := R) 0 n (m : R)
  simpa only [Nat.cast_zero, add_zero, Nat.rStirlingSecond_zero_left,
    descPochhammer_eval_eq_descFactorial] using h

private lemma descFactorial_div_factorial_eq_of_le {m k : ℕ} (hkm : k ≤ m) :
    (m.descFactorial k : ℚ) / (m.factorial : ℚ) = 1 / ((m - k).factorial : ℚ) := by
  have hdesc : m.descFactorial k * (m - k).factorial = m.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial,
      Nat.choose_mul_factorial_mul_factorial hkm]
  have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmkf : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hdescQ : (m.descFactorial k : ℚ) * ((m - k).factorial : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast hdesc
  field_simp [hmf, hmkf]
  linarith [hdescQ]

private lemma real_hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).congr_fun fun m ↦ ?_
  rw [smul_eq_mul, inv_mul_eq_div]

private lemma complex_hasSum_pow_div_factorial_exp (z : ℂ) :
    HasSum (fun m : ℕ ↦ z ^ m / (m.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).congr_fun fun m ↦ ?_
  rw [smul_eq_mul, inv_mul_eq_div]

private lemma real_hasSum_descFactorial_mul_exp_neg_div_factorial (μ : ℝ) (k : ℕ) :
    HasSum (fun m : ℕ ↦ Real.exp (-μ) * μ ^ m * (m.descFactorial k : ℝ) / (m.factorial : ℝ))
      (μ ^ k) := by
  rw [← hasSum_nat_add_iff' k]
  have hhead : ∑ i ∈ Finset.range k,
      Real.exp (-μ) * μ ^ i * (i.descFactorial k : ℝ) / (i.factorial : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero, zero_div]
  rw [hhead, sub_zero]
  have hbase : HasSum (fun m : ℕ ↦ (μ ^ k * Real.exp (-μ)) * (μ ^ m / (m.factorial : ℝ)))
      ((μ ^ k * Real.exp (-μ)) * Real.exp μ) :=
    (real_hasSum_pow_div_factorial_exp μ).mul_left (μ ^ k * Real.exp (-μ))
  have htarget : (μ ^ k * Real.exp (-μ)) * Real.exp μ = μ ^ k := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [htarget] at hbase
  refine hbase.congr_fun fun m ↦ ?_
  have hratio : ((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ) =
    1 / (m.factorial : ℝ) := by
    have hq := descFactorial_div_factorial_eq_of_le (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel_right] at hq
    simpa using congrArg ((↑) : ℚ → ℝ) hq
  calc
    Real.exp (-μ) * μ ^ (m + k) * ((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ) =
        Real.exp (-μ) * μ ^ (m + k) *
          (((m + k).descFactorial k : ℝ) / ((m + k).factorial : ℝ)) := by
      ring
    _ = Real.exp (-μ) * μ ^ (m + k) * (1 / (m.factorial : ℝ)) := by
      rw [hratio]
    _ = (μ ^ k * Real.exp (-μ)) * (μ ^ m / (m.factorial : ℝ)) := by
      rw [pow_add]
      ring

private lemma complex_hasSum_descFactorial_mul_exp_neg_div_factorial (z : ℂ) (k : ℕ) :
    HasSum (fun m : ℕ ↦ Complex.exp (-z) * z ^ m * (m.descFactorial k : ℂ) / (m.factorial : ℂ))
      (z ^ k) := by
  rw [← hasSum_nat_add_iff' k]
  have hhead : ∑ i ∈ Finset.range k,
      Complex.exp (-z) * z ^ i * (i.descFactorial k : ℂ) / (i.factorial : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero, zero_div]
  rw [hhead, sub_zero]
  have hbase : HasSum (fun m : ℕ ↦ (z ^ k * Complex.exp (-z)) * (z ^ m / (m.factorial : ℂ)))
      ((z ^ k * Complex.exp (-z)) * Complex.exp z) :=
    (complex_hasSum_pow_div_factorial_exp z).mul_left (z ^ k * Complex.exp (-z))
  have htarget : (z ^ k * Complex.exp (-z)) * Complex.exp z = z ^ k := by
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [htarget] at hbase
  refine hbase.congr_fun fun m ↦ ?_
  have hratio : ((m + k).descFactorial k : ℂ) / ((m + k).factorial : ℂ) =
    1 / (m.factorial : ℂ) := by
    have hq := descFactorial_div_factorial_eq_of_le (Nat.le_add_left k m)
    rw [Nat.add_sub_cancel_right] at hq
    simpa using congrArg ((↑) : ℚ → ℂ) hq
  calc
    Complex.exp (-z) * z ^ (m + k) * ((m + k).descFactorial k : ℂ) / ((m + k).factorial : ℂ) =
        Complex.exp (-z) * z ^ (m + k) *
          (((m + k).descFactorial k : ℂ) / ((m + k).factorial : ℂ)) := by
      ring
    _ = Complex.exp (-z) * z ^ (m + k) * (1 / (m.factorial : ℂ)) := by
      rw [hratio]
    _ = (z ^ k * Complex.exp (-z)) * (z ^ m / (m.factorial : ℂ)) := by
      rw [pow_add]
      ring

end PoissonMoments

namespace Real

/-- Real Poisson $n$-th moment identity (Dobinski-type expectation): for every $\mu \in \mathbb{R}$
and $n \in \mathbb{N}$,
$\sum_{m=0}^{\infty} e^{-\mu} \frac{\mu^m}{m!} m^n = T_n(\mu)$. -/
theorem hasSum_pow_mul_exp_neg_div_factorial (μ : ℝ) (n : ℕ) :
    HasSum (fun m : ℕ ↦ Real.exp (-μ) * μ ^ m * (m : ℝ) ^ n / (m.factorial : ℝ))
      (Combinatorics.touchardBellPoly n μ) := by
  rw [Combinatorics.touchardBellPoly_def]
  have hsum := hasSum_sum fun k (_ : k ∈ Finset.range (n + 1)) ↦
    (real_hasSum_descFactorial_mul_exp_neg_div_factorial μ k).mul_left
      (Nat.stirlingSecond n k : ℝ)
  refine hsum.congr_fun fun m ↦ ?_
  rw [natCast_pow_eq_sum_stirlingSecond_mul_descFactorial (R := ℝ) m n, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `tsum` form of `Real.hasSum_pow_mul_exp_neg_div_factorial`. -/
theorem tsum_pow_mul_exp_neg_div_factorial (μ : ℝ) (n : ℕ) :
    ∑' m : ℕ, Real.exp (-μ) * μ ^ m * (m : ℝ) ^ n / (m.factorial : ℝ) =
      Combinatorics.touchardBellPoly n μ :=
  (hasSum_pow_mul_exp_neg_div_factorial μ n).tsum_eq

end Real

namespace Complex

/-- Complex Poisson $n$-th moment identity: for every $z \in \mathbb{C}$ and $n \in \mathbb{N}$,
$\sum_{m=0}^{\infty} e^{-z} \frac{z^m}{m!} m^n = T_n(z)$. -/
theorem hasSum_pow_mul_exp_neg_div_factorial (z : ℂ) (n : ℕ) :
    HasSum (fun m : ℕ ↦ Complex.exp (-z) * z ^ m * (m : ℂ) ^ n / (m.factorial : ℂ))
      (Combinatorics.touchardBellPoly n z) := by
  rw [Combinatorics.touchardBellPoly_def]
  have hsum := hasSum_sum fun k (_ : k ∈ Finset.range (n + 1)) ↦
    (complex_hasSum_descFactorial_mul_exp_neg_div_factorial z k).mul_left
      (Nat.stirlingSecond n k : ℂ)
  refine hsum.congr_fun fun m ↦ ?_
  rw [natCast_pow_eq_sum_stirlingSecond_mul_descFactorial (R := ℂ) m n, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `tsum` form of `Complex.hasSum_pow_mul_exp_neg_div_factorial`. -/
theorem tsum_pow_mul_exp_neg_div_factorial (z : ℂ) (n : ℕ) :
    ∑' m : ℕ, Complex.exp (-z) * z ^ m * (m : ℂ) ^ n / (m.factorial : ℂ) =
      Combinatorics.touchardBellPoly n z :=
  (hasSum_pow_mul_exp_neg_div_factorial z n).tsum_eq

/-- Complex exponential generating series for Touchard polynomials: for all $z, w \in \mathbb{C}$,
$\sum_{n=0}^{\infty} T_n(z) \frac{w^n}{n!} = \exp(z (e^w - 1))$. -/
theorem hasSum_touchardBellPoly_div_factorial (z w : ℂ) :
    HasSum (fun n : ℕ ↦ Combinatorics.touchardBellPoly n z * w ^ n / (n.factorial : ℂ))
      (Complex.exp (z * (Complex.exp w - 1))) := by
  let b : ℕ × ℕ → ℂ := fun p ↦
    (Nat.stirlingSecond p.2 p.1 : ℂ) * z ^ p.1 * w ^ p.2 / (p.2.factorial : ℂ)
  have hk (k : ℕ) : HasSum (fun n : ℕ ↦ b (k, n))
      ((z * (Complex.exp w - 1)) ^ k / (k.factorial : ℂ)) := by
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine (((Complex.hasSum_stirlingSecond_div_factorial k w).mul_left (z ^ k)).congr_fun
      fun n ↦ by dsimp [b]; ring).trans_eq ?_
    rw [mul_pow]; field_simp [hkf]
  have hk_norm (k : ℕ) : HasSum (fun n : ℕ ↦ ‖b (k, n)‖)
      ((‖z‖ * (Real.exp ‖w‖ - 1)) ^ k / (k.factorial : ℝ)) := by
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine (((Real.hasSum_stirlingSecond_div_factorial k ‖w‖).mul_left (‖z‖ ^ k)).congr_fun
      fun n ↦ ?_).trans_eq (by rw [mul_pow]; field_simp [hkf])
    simp only [b, norm_div, norm_mul, norm_pow, Complex.norm_natCast]; ring
  have hsum_k_norm := (real_hasSum_pow_div_factorial_exp (‖z‖ * (Real.exp ‖w‖ - 1))).summable
  have hb : Summable b := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
    ⟨fun k ↦ (hk_norm k).summable, hsum_k_norm.congr fun k ↦ (hk_norm k).tsum_eq.symm⟩).of_norm
  have hS_eq : ∑' p, b p = Complex.exp (z * (Complex.exp w - 1)) :=
    (hb.hasSum.prod_fiberwise hk).unique
      (complex_hasSum_pow_div_factorial_exp (z * (Complex.exp w - 1)))
  rw [← hS_eq]
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hb.hasSum).prod_fiberwise fun n ↦ ?_
  rw [Combinatorics.touchardBellPoly_def, Finset.sum_mul, Finset.sum_div]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
  dsimp [b]
  rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul, zero_div]

/-- `tsum` form of `Complex.hasSum_touchardBellPoly_div_factorial`. -/
theorem tsum_touchardBellPoly_div_factorial (z w : ℂ) :
    ∑' n : ℕ, Combinatorics.touchardBellPoly n z * w ^ n / (n.factorial : ℂ) =
      Complex.exp (z * (Complex.exp w - 1)) :=
  (hasSum_touchardBellPoly_div_factorial z w).tsum_eq

/-- Complex Poisson moment generating function: for all $z, w \in \mathbb{C}$,
$\sum_{m=0}^{\infty} e^{-z} \frac{z^m}{m!} e^{m w} = \exp(z (e^w - 1))$. -/
theorem hasSum_exp_neg_mul_pow_div_factorial (z w : ℂ) :
    HasSum (fun m : ℕ ↦ Complex.exp (-z) * z ^ m * Complex.exp ((m : ℂ) * w) / (m.factorial : ℂ))
      (Complex.exp (z * (Complex.exp w - 1))) := by
  have hbase := (complex_hasSum_pow_div_factorial_exp (z * Complex.exp w)).mul_left
    (Complex.exp (-z))
  have htarget : Complex.exp (-z) * Complex.exp (z * Complex.exp w) =
      Complex.exp (z * (Complex.exp w - 1)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [htarget] at hbase
  refine hbase.congr_fun fun m ↦ ?_
  rw [mul_pow, ← Complex.exp_nat_mul]
  ring

/-- `tsum` form of `Complex.hasSum_exp_neg_mul_pow_div_factorial`. -/
theorem tsum_exp_neg_mul_pow_div_factorial (z w : ℂ) :
    ∑' m : ℕ, Complex.exp (-z) * z ^ m * Complex.exp ((m : ℂ) * w) / (m.factorial : ℂ) =
      Complex.exp (z * (Complex.exp w - 1)) :=
  (hasSum_exp_neg_mul_pow_div_factorial z w).tsum_eq

end Complex

namespace Nat

/-- Falling-factorial normalization limit: for every fixed $k \in \mathbb{N}$,
$\lim_{M \to \infty} M^{\underline{k}} / M^k = 1$. -/
theorem tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun M : ℕ ↦ ((M.descFactorial k : ℝ) / (M : ℝ) ^ k)) atTop (𝓝 1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hfactor : Tendsto (fun M : ℕ ↦ 1 - (k : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun M : ℕ ↦ (k : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    have hmul : Tendsto (fun M : ℕ ↦
        ((M.descFactorial k : ℝ) / (M : ℝ) ^ k) * (1 - (k : ℝ) / (M : ℝ))) atTop (𝓝 1) := by
      simpa using ih.mul hfactor
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k + 1)] with M hM
    have hkm : k ≤ M := Nat.le_of_succ_le hM
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkm, pow_succ]
    field_simp [hMne]

/-- Binomial normalization limit: for every fixed $k \in \mathbb{N}$,
$\lim_{M \to \infty} k! \binom{M}{k} / M^k = 1$. -/
theorem tendsto_factorial_mul_choose_div_pow (k : ℕ) :
    Tendsto (fun M : ℕ ↦ ((k.factorial * M.choose k : ℝ) / (M : ℝ) ^ k)) atTop (𝓝 1) := by
  refine (tendsto_descFactorial_div_pow k).congr fun M ↦ ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

end Nat

namespace Real

/-- Poisson limit of binomial probabilities: for every $\mu \in \mathbb{R}$ and $k \in \mathbb{N}$,
$\lim_{M \to \infty} \binom{M}{k} (\mu / M)^k (1 - \mu / M)^{M - k} = e^{-\mu} \mu^k / k!$. -/
theorem tendsto_choose_mul_div_pow_mul_one_sub_div (μ : ℝ) (k : ℕ) :
    Tendsto (fun M : ℕ ↦ (M.choose k : ℝ) * (μ / M) ^ k * (1 - μ / M) ^ (M - k))
      atTop (𝓝 (Real.exp (-μ) * μ ^ k / (k.factorial : ℝ))) := by
  have h1 : Tendsto (fun M : ℕ ↦ ((k.factorial * M.choose k : ℝ) / (M : ℝ) ^ k)) atTop (𝓝 1) :=
    Nat.tendsto_factorial_mul_choose_div_pow k
  have h2 : Tendsto (fun _ : ℕ ↦ μ ^ k / (k.factorial : ℝ)) atTop (𝓝 (μ ^ k / (k.factorial : ℝ))) :=
    tendsto_const_nhds
  have h3 : Tendsto (fun M : ℕ ↦ (1 - μ / (M : ℝ)) ^ M) atTop (𝓝 (Real.exp (-μ))) := by
    refine (Real.tendsto_one_add_div_pow_exp (-μ)).congr fun M ↦ ?_
    ring
  have h4 : Tendsto (fun M : ℕ ↦ ((1 - μ / (M : ℝ)) ^ k)⁻¹) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun M : ℕ ↦ μ / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hbase : Tendsto (fun M : ℕ ↦ (1 - μ / (M : ℝ)) ^ k) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).pow k
    simpa using hbase.inv₀ one_ne_zero
  have hprod := ((h1.mul h2).mul h3).mul h4
  have hlim : (1 * (μ ^ k / (k.factorial : ℝ))) * Real.exp (-μ) * 1 =
      Real.exp (-μ) * μ ^ k / (k.factorial : ℝ) := by
    ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (k + 1)] with M hM
  have hkm : k ≤ M := Nat.le_of_succ_le hM
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow_sub : (1 - μ / (M : ℝ)) ^ M =
      (1 - μ / (M : ℝ)) ^ (M - k) * (1 - μ / (M : ℝ)) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  by_cases hbase0 : (1 - μ / (M : ℝ)) ^ k = 0
  · have hM_pos : 0 < M - k := Nat.sub_pos_of_lt (Nat.lt_of_succ_le hM)
    have h1_sub : 1 - μ / (M : ℝ) = 0 := eq_zero_of_pow_eq_zero hbase0
    rw [hbase0, inv_zero, mul_zero, h1_sub, zero_pow (Nat.ne_of_gt hM_pos), mul_zero]
  · rw [hpow_sub]
    calc
      ((k.factorial * M.choose k : ℝ) / (M : ℝ) ^ k) * (μ ^ k / (k.factorial : ℝ)) *
          ((1 - μ / (M : ℝ)) ^ (M - k) * (1 - μ / (M : ℝ)) ^ k) *
          ((1 - μ / (M : ℝ)) ^ k)⁻¹ =
        ((k.factorial * M.choose k : ℝ) / (M : ℝ) ^ k) * (μ ^ k / (k.factorial : ℝ)) *
          (1 - μ / (M : ℝ)) ^ (M - k) *
          ((1 - μ / (M : ℝ)) ^ k * ((1 - μ / (M : ℝ)) ^ k)⁻¹) := by ring
      _ = (M.choose k : ℝ) * (μ / (M : ℝ)) ^ k * (1 - μ / (M : ℝ)) ^ (M - k) := by
        rw [mul_inv_cancel₀ hbase0, mul_one, div_pow]
        field_simp [hMne, hkf]

end Real

/-! ### 4. Non-vacuity and sharpness witnesses -/

namespace Finpartition

/-- Non-vacuity witness for `Finpartition.fiberPartition` and map-to-partition resummation on
`Fin 3 → Fin 2`: the fiber partition of `![0, 0, 1]` has `2` blocks, is neither `⊥` nor `⊤`, and
the total block count summed over all `8` maps `Fin 3 → Fin 2` matches the partition sum. -/
theorem fiberPartition_fin_three_witness :
    Nontrivial (Fin 3) ∧
    Nontrivial (Fin 2) ∧
    #(fiberPartition (Finset.univ : Finset (Fin 3)) (![0, 0, 1] : Fin 3 → Fin 2)).parts = 2 ∧
    fiberPartition (Finset.univ : Finset (Fin 3)) (![0, 0, 1] : Fin 3 → Fin 2) ≠ ⊥ ∧
    fiberPartition (Finset.univ : Finset (Fin 3)) (![0, 0, 1] : Fin 3 → Fin 2) ≠ ⊤ ∧
    (∑ f : Fin 3 → Fin 2,
      #(fiberPartition (Finset.univ : Finset (Fin 3)) f).parts) = 14 := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [card_parts_fiberPartition]
    decide
  · intro hbot
    have h2 :
        #(fiberPartition (Finset.univ : Finset (Fin 3)) (![0, 0, 1] : Fin 3 →
          Fin 2)).parts = 2 := by
      rw [card_parts_fiberPartition]
      decide
    rw [hbot, parts_bot, Finset.card_map, Finset.card_univ, Fintype.card_fin] at h2
    omega
  · intro htop
    have h2 :
        #(fiberPartition (Finset.univ : Finset (Fin 3)) (![0, 0, 1] : Fin 3 →
          Fin 2)).parts = 2 := by
      rw [card_parts_fiberPartition]
      decide
    rw [htop, parts_top (by decide), Finset.card_singleton] at h2
    omega
  · simp_rw [card_parts_fiberPartition]
    decide

end Finpartition

namespace Combinatorics

/-- Non-vacuity witness for Touchard binomial addition and the positive-part multinomial expansion
of `m! * n.stirlingSecond m` at `(n, m) = (3, 2)`. -/
theorem touchard_stirling_pos_witness :
    Nontrivial ℚ ∧
    touchardBellPoly 3 ((2 : ℚ) + 3) = 205 ∧
    (∑ k ∈ Finset.range 4,
      (Nat.choose 3 k : ℚ) * touchardBellPoly k 2 * touchardBellPoly (3 - k) 3) = 205 ∧
    Nat.factorial 2 * Nat.stirlingSecond 3 2 = 6 ∧
    (∑ p ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc 1 3).filter
      (fun p ↦ ∑ j, p j = 3),
      Nat.factorial 3 / ∏ j : Fin 2, (p j).factorial) = 6 := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · have hnat : touchardBellPoly 3 (2 + 3) = 205 := by decide
    have hq := congrArg (Nat.castRingHom ℚ) hnat
    simp only [map_add, Combinatorics.map_touchardBellPoly] at hq
    exact hq
  · have hnat : (∑ k ∈ Finset.range 4,
        Nat.choose 3 k * touchardBellPoly k 2 * touchardBellPoly (3 - k) 3) = 205 := by decide
    have hq := congrArg (Nat.castRingHom ℚ) hnat
    simp only [map_sum, map_mul, Combinatorics.map_touchardBellPoly] at hq
    exact hq
  · decide
  · decide

/-- Sharpness witness showing that relaxing the positivity constraint `1 ≤ p j` (`Finset.Icc 1 n`)
to `0 ≤ p j` (`Finset.range (n + 1)`) in `Nat.factorial_mul_stirlingSecond_eq_sum_pos` fails at
`(n, m) = (2, 2)` (`2 ! * 2.stirlingSecond 2 = 2 ≠ 4`). -/
theorem not_factorial_mul_stirlingSecond_eq_sum_nonneg :
    ¬ ∀ n m : ℕ,
      m.factorial * n.stirlingSecond m =
        ∑ p ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (n + 1)).filter
          (fun p ↦ ∑ j, p j = n),
          n.factorial / ∏ j : Fin m, (p j).factorial := by
  intro h
  have h22 := h 2 2
  revert h22
  decide

end Combinatorics

