module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Defs

import PaperLib.Combinatorics.Ramsey.BergelsonLeibman
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Topology.MetricSpace.Basic

/-!
# IP-Rings, IP* Sets, and the IP Bergelson--Leibman Polynomial Recurrence Theorem

This module develops Furstenberg families and duals on `ℤ`, IP-rings and Hindman's finite-union
partition regularity theorem, IP and IP* sets, the combinatorial IP Bergelson--Leibman polynomial
subset-sum Ramsey theorem via Walters' color-focusing induction, and the topological IP* multiple
polynomial recurrence theorem for commuting homeomorphisms of compact metric spaces:

1. **Furstenberg families and duals**: Upward-closed families (`Combinatorics.IsFurstenbergFamily`),
   proper families (`Combinatorics.IsProperFurstenbergFamily`), dual families
   (`Combinatorics.dualFamily`), double-duality (`Combinatorics.dualFamily_dualFamily`), and the
   equivalence between the Ramsey property (`Combinatorics.HasRamseyProperty`) and binary
   intersection closure of the dual (`Combinatorics.hasRamseyProperty_iff_inter_mem_dualFamily`).
2. **IP-rings, IP-sets, $\mathcal{G}_A$, $\mathcal{G}_A^*$, and Hindman's theorem**: Strictly
   ordered block-generated IP-rings (`Combinatorics.IPRing`), sub-IP-ring composition
   (`Combinatorics.IPRing.subRing`), partition regularity of IP-rings via
   `Hindman.FP_partition_regular` (`Combinatorics.exists_sub_ipRing_of_finite_partition`),
   IP-families (`Combinatorics.ipFamily`, `Combinatorics.ipDualFamily`), non-degenerate
   IP-sequences and IP-sets (`Combinatorics.IsIPSeq`, `Combinatorics.IsIPSet`,
   `Combinatorics.IsIPSet.infinite`), and IP* sets (`Combinatorics.IsIPStarSet`,
   `Combinatorics.IsIPStarSet.of_compl_finite`, `Combinatorics.IsIPStarSet.mem_ipDualFamily`,
   `Combinatorics.isIPStarSet_of_forall_mem_ipDualFamily`).
3. **IP Bergelson--Leibman combinatorial and topological polynomial recurrence**: The IP polynomial
   subset-sum Ramsey theorem (`Combinatorics.exists_mono_poly_subsetSum`) proved via Walters'
   color-focusing induction and Dershowitz--Manna multiset well-foundedness, integer-valued rational
   polynomials (`Combinatorics.IsIntegralPoly`, `Combinatorics.integralPolyEval`), and the
   topological IP* multiple polynomial recurrence theorem
   (`Combinatorics.mem_ipDualFamily_multiple_poly_recurrence`,
   `Combinatorics.ipStar_multiple_poly_recurrence`), together with sharpness counterexamples.

## Main declarations

- `Combinatorics.IsFurstenbergFamily`, `Combinatorics.IsProperFurstenbergFamily`,
  `Combinatorics.dualFamily`, `Combinatorics.mem_dualFamily_iff_compl_notMem`,
  `Combinatorics.dualFamily_dualFamily`, `Combinatorics.HasRamseyProperty`,
  `Combinatorics.hasRamseyProperty_iff_inter_mem_dualFamily`,
  `Combinatorics.inter_mem_of_hasRamseyProperty`: Furstenberg families, duals, and partition
  regularity.
- `Combinatorics.IPRing`, `Combinatorics.IPRing.univ`, `Combinatorics.IPRing.mem_univ_iff`,
  `Combinatorics.IPRing.nonempty_of_mem`, `Combinatorics.IPRing.union_mem`,
  `Combinatorics.IPRing.subRing`, `Combinatorics.exists_sub_ipRing_of_finite_partition`: IP-rings
  and Hindman's sub-IP-ring partition regularity theorem.
- `Combinatorics.ipSeqSum`, `Combinatorics.ipFamily`, `Combinatorics.ipDualFamily`,
  `Combinatorics.mem_ipDualFamily_iff`, `Combinatorics.isProperFurstenbergFamily_ipFamily`,
  `Combinatorics.hasRamseyProperty_ipFamily`, `Combinatorics.inter_mem_ipDualFamily`,
  `Combinatorics.IsIPSeq`, `Combinatorics.IsIPSet`, `Combinatorics.IsIPSet.infinite`,
  `Combinatorics.IsIPStarSet`, `Combinatorics.IsIPStarSet.of_compl_finite`,
  `Combinatorics.IsIPStarSet.mem_ipDualFamily`,
  `Combinatorics.isIPStarSet_of_forall_mem_ipDualFamily`: IP-families, non-degenerate IP-sets, and
  IP* sets.
- `Combinatorics.exists_mono_poly_subsetSum`, `Combinatorics.IsIntegralPoly`,
  `Combinatorics.integralPolyEval`, `Combinatorics.mem_ipDualFamily_multiple_poly_recurrence`,
  `Combinatorics.ipStar_multiple_poly_recurrence`,
  `Combinatorics.not_isIPStarSet_const_one_recurrence`: IP polynomial van der Waerden theorem,
  topological IP* multiple polynomial recurrence, and zero-constant-term sharpness.
-/

public section

namespace Combinatorics

/-! ### 1. Furstenberg families and duals -/

/-- A family `𝒢` of subsets of `ℤ` is a *Furstenberg family* if it is upward-closed under
inclusion: `A ⊆ B` and `A ∈ 𝒢` imply `B ∈ 𝒢`. -/
@[expose] def IsFurstenbergFamily (𝒢 : Set (Set ℤ)) : Prop :=
  ∀ ⦃A B : Set ℤ⦄, A ⊆ B → A ∈ 𝒢 → B ∈ 𝒢

/-- Unfolding characterization of `Combinatorics.IsFurstenbergFamily`. -/
theorem isFurstenbergFamily_def {𝒢 : Set (Set ℤ)} :
    IsFurstenbergFamily 𝒢 ↔ ∀ ⦃A B : Set ℤ⦄, A ⊆ B → A ∈ 𝒢 → B ∈ 𝒢 :=
  Iff.rfl

/-- A Furstenberg family `𝒢` is *proper* if `Set.univ ∈ 𝒢` and `∅ ∉ 𝒢`. -/
@[expose] def IsProperFurstenbergFamily (𝒢 : Set (Set ℤ)) : Prop :=
  IsFurstenbergFamily 𝒢 ∧ Set.univ ∈ 𝒢 ∧ ∅ ∉ 𝒢

/-- Unfolding characterization of `Combinatorics.IsProperFurstenbergFamily`. -/
theorem isProperFurstenbergFamily_def {𝒢 : Set (Set ℤ)} :
    IsProperFurstenbergFamily 𝒢 ↔ IsFurstenbergFamily 𝒢 ∧ Set.univ ∈ 𝒢 ∧ ∅ ∉ 𝒢 :=
  Iff.rfl

/-- The *dual family* of a family `𝒢` of subsets of `ℤ`, consisting of all sets `B ⊆ ℤ` that
intersect every member `A ∈ 𝒢`. -/
@[expose] def dualFamily (𝒢 : Set (Set ℤ)) : Set (Set ℤ) :=
  {B : Set ℤ | ∀ A ∈ 𝒢, (B ∩ A).Nonempty}

/-- Membership characterization in `Combinatorics.dualFamily`. -/
@[simp]
theorem mem_dualFamily_iff {𝒢 : Set (Set ℤ)} {B : Set ℤ} :
    B ∈ dualFamily 𝒢 ↔ ∀ A ∈ 𝒢, (B ∩ A).Nonempty :=
  Iff.rfl

/-- For an upward-closed family `𝒢`, `B ∈ dualFamily 𝒢` holds if and only if `Bᶜ ∉ 𝒢`. -/
theorem mem_dualFamily_iff_compl_notMem {𝒢 : Set (Set ℤ)} (h𝒢 : IsFurstenbergFamily 𝒢)
    {B : Set ℤ} : B ∈ dualFamily 𝒢 ↔ Bᶜ ∉ 𝒢 := by
  constructor
  · intro hB hBc; obtain ⟨x, hxB, hxBc⟩ := hB Bᶜ hBc; exact hxBc hxB
  · intro hBc A hA; by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hBc (h𝒢 (Set.subset_compl_iff_disjoint_left.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr hemp)) hA)

private lemma isFurstenbergFamily_dualFamily (𝒢 : Set (Set ℤ)) :
    IsFurstenbergFamily (dualFamily 𝒢) := by
  intro A B hAB hA C hC
  obtain ⟨x, hxA, hxC⟩ := hA C hC
  exact ⟨x, hAB hxA, hxC⟩

/-- Double duality: `dualFamily (dualFamily 𝒢) = 𝒢` for every Furstenberg family `𝒢`. -/
theorem dualFamily_dualFamily {𝒢 : Set (Set ℤ)} (h𝒢 : IsFurstenbergFamily 𝒢) :
    dualFamily (dualFamily 𝒢) = 𝒢 := by
  ext A
  rw [mem_dualFamily_iff_compl_notMem (isFurstenbergFamily_dualFamily 𝒢),
    mem_dualFamily_iff_compl_notMem h𝒢, compl_compl, Classical.not_not]

/-- A family `𝒢` has the *Ramsey property* (partition regularity) if whenever `A ∈ 𝒢` satisfies
`A ⊆ B₁ ∪ B₂`, at least one of `B₁` or `B₂` belongs to `𝒢`. -/
@[expose] def HasRamseyProperty (𝒢 : Set (Set ℤ)) : Prop :=
  ∀ ⦃A : Set ℤ⦄, A ∈ 𝒢 → ∀ ⦃B₁ B₂ : Set ℤ⦄, A ⊆ B₁ ∪ B₂ → B₁ ∈ 𝒢 ∨ B₂ ∈ 𝒢

/-- Unfolding characterization of `Combinatorics.HasRamseyProperty`. -/
theorem hasRamseyProperty_def {𝒢 : Set (Set ℤ)} :
    HasRamseyProperty 𝒢 ↔
      ∀ ⦃A : Set ℤ⦄, A ∈ 𝒢 → ∀ ⦃B₁ B₂ : Set ℤ⦄, A ⊆ B₁ ∪ B₂ → B₁ ∈ 𝒢 ∨ B₂ ∈ 𝒢 :=
  Iff.rfl

/-- A Furstenberg family `𝒢` has the Ramsey property if and only if `dualFamily 𝒢` is closed under
binary intersections. -/
theorem hasRamseyProperty_iff_inter_mem_dualFamily {𝒢 : Set (Set ℤ)}
    (h𝒢 : IsFurstenbergFamily 𝒢) :
    HasRamseyProperty 𝒢 ↔
      ∀ ⦃S₁ S₂ : Set ℤ⦄, S₁ ∈ dualFamily 𝒢 → S₂ ∈ dualFamily 𝒢 → S₁ ∩ S₂ ∈ dualFamily 𝒢 := by
  constructor
  · intro hR S₁ S₂ h₁ h₂
    rw [mem_dualFamily_iff_compl_notMem h𝒢] at h₁ h₂ ⊢
    rw [Set.compl_inter]
    intro hunion
    rcases hR hunion Set.Subset.rfl with h | h
    · exact h₁ h
    · exact h₂ h
  · intro hInter A hA B₁ B₂ hsub
    by_contra hneither
    push Not at hneither
    have h₁ : B₁ᶜ ∈ dualFamily 𝒢 := by
      rw [mem_dualFamily_iff_compl_notMem h𝒢, compl_compl]; exact hneither.1
    have h₂ : B₂ᶜ ∈ dualFamily 𝒢 := by
      rw [mem_dualFamily_iff_compl_notMem h𝒢, compl_compl]; exact hneither.2
    have hinter := hInter h₁ h₂
    rw [← Set.compl_union, mem_dualFamily_iff_compl_notMem h𝒢, compl_compl] at hinter
    exact hinter (h𝒢 hsub hA)

/-- Binary intersection closure of `dualFamily 𝒢` for a Ramsey Furstenberg family `𝒢`. -/
theorem inter_mem_of_hasRamseyProperty {𝒢 : Set (Set ℤ)} (h𝒢 : IsFurstenbergFamily 𝒢)
    (hR : HasRamseyProperty 𝒢) {S₁ S₂ : Set ℤ} (h₁ : S₁ ∈ dualFamily 𝒢)
    (h₂ : S₂ ∈ dualFamily 𝒢) : S₁ ∩ S₂ ∈ dualFamily 𝒢 :=
  (hasRamseyProperty_iff_inter_mem_dualFamily h𝒢).mp hR h₁ h₂

/-! ### 2. IP-rings, IP-sets, IP-families, and Hindman's theorem -/

/-- An *IP-ring* generated by a strictly ordered sequence of nonempty finite index blocks
`seq : ℕ → Finset ℕ`, consisting of all nonempty finite unions of generating blocks. -/
@[ext]
structure IPRing : Type where
  /-- Generating sequence of nonempty finite blocks. -/
  seq : ℕ → Finset ℕ
  /-- Every generating block is nonempty. -/
  nonempty_seq : ∀ i, (seq i).Nonempty
  /-- Generating blocks are strictly ordered: `max (seq i) < min (seq (i + 1))`. -/
  lt_seq : ∀ i, ∀ x ∈ seq i, ∀ y ∈ seq (i + 1), x < y

/-- Membership `α ∈ R` means `α` is a nonempty finite union of generating blocks of `R`. -/
instance : Membership (Finset ℕ) IPRing where
  mem R α := ∃ β : Finset ℕ, β.Nonempty ∧ α = β.biUnion R.seq

/-- Unfolding characterization of membership in an `IPRing`. -/
theorem IPRing.mem_def {R : IPRing} {α : Finset ℕ} :
    α ∈ R ↔ ∃ β : Finset ℕ, β.Nonempty ∧ α = β.biUnion R.seq :=
  Iff.rfl

/-- Every generating block `R.seq i` belongs to `R`. -/
theorem IPRing.seq_mem (R : IPRing) (i : ℕ) : R.seq i ∈ R :=
  ⟨{i}, Finset.singleton_nonempty i, by simp⟩

/-- The full IP-ring generated by singletons `{i}` (`i ∈ ℕ`). -/
def IPRing.univ : IPRing where
  seq i := {i}
  nonempty_seq i := Finset.singleton_nonempty i
  lt_seq i x hx y hy := by simp only [Finset.mem_singleton] at hx hy; omega

/-- `IPRing.univ` consists precisely of all nonempty finite subsets of `ℕ`. -/
@[simp]
theorem IPRing.mem_univ_iff (α : Finset ℕ) : α ∈ IPRing.univ ↔ α.Nonempty := by
  constructor
  · rintro ⟨β, ⟨i, hi⟩, rfl⟩
    exact ⟨i, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_singleton_self i⟩⟩
  · intro hα
    exact ⟨α, hα, by ext x; simp [IPRing.univ]⟩

/-- Every member of an IP-ring is nonempty. -/
theorem IPRing.nonempty_of_mem {R : IPRing} {α : Finset ℕ} (hα : α ∈ R) : α.Nonempty := by
  rcases hα with ⟨β, ⟨i, hi⟩, rfl⟩
  exact (R.nonempty_seq i).mono (Finset.subset_biUnion_of_mem R.seq hi)

/-- An IP-ring is closed under binary unions. -/
theorem IPRing.union_mem {R : IPRing} {α₁ α₂ : Finset ℕ} (h₁ : α₁ ∈ R) (h₂ : α₂ ∈ R) :
    α₁ ∪ α₂ ∈ R := by
  rcases h₁ with ⟨β₁, hβ₁, rfl⟩
  rcases h₂ with ⟨β₂, hβ₂, rfl⟩
  refine ⟨β₁ ∪ β₂, hβ₁.inl, ?_⟩
  ext x; simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
    exacts [⟨a, Or.inl ha, hx⟩, ⟨a, Or.inr ha, hx⟩]
  · rintro ⟨a, ha | ha, hx⟩
    exacts [Or.inl ⟨a, ha, hx⟩, Or.inr ⟨a, ha, hx⟩]

private lemma ipRing_lt_seq_of_lt (R : IPRing) {i j : ℕ} (hij : i < j) :
    ∀ x ∈ R.seq i, ∀ y ∈ R.seq j, x < y := by
  induction j, hij using Nat.le_induction with
  | base => exact R.lt_seq i
  | succ k hik ih =>
    intro x hx y hy
    obtain ⟨z, hz⟩ := R.nonempty_seq k
    exact lt_trans (ih x hx z hz) (R.lt_seq k z hz y hy)

private lemma ipRing_pairwiseDisjoint (R : IPRing) :
    (Set.univ : Set ℕ).PairwiseDisjoint R.seq := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Finset.disjoint_left.mpr fun x hx hy ↦
      Nat.ne_of_lt (ipRing_lt_seq_of_lt R hlt x hx x hy) rfl
  · exact Finset.disjoint_left.mpr fun x hx hy ↦
      Nat.ne_of_gt (ipRing_lt_seq_of_lt R hgt x hy x hx) rfl

/-- Composition `R.subRing R'` of an IP-ring `R` with an indexing IP-ring `R'`, forming a
sub-IP-ring of `R` whose `i`-th generating block is `(R'.seq i).biUnion R.seq`. -/
def IPRing.subRing (R R' : IPRing) : IPRing where
  seq i := (R'.seq i).biUnion R.seq
  nonempty_seq i := by
    obtain ⟨j, hj⟩ := R'.nonempty_seq i
    exact (R.nonempty_seq j).mono (Finset.subset_biUnion_of_mem R.seq hj)
  lt_seq i x hx y hy := by
    rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
    rcases Finset.mem_biUnion.mp hy with ⟨b, hb, hyb⟩
    exact ipRing_lt_seq_of_lt R (R'.lt_seq i a ha b hb) x hxa y hyb

/-- Every member of `R.subRing R'` belongs to `R`. -/
theorem IPRing.mem_subRing {R R' : IPRing} {α : Finset ℕ} (hα : α ∈ R.subRing R') : α ∈ R := by
  rcases hα with ⟨β, ⟨i, hi⟩, rfl⟩
  refine ⟨β.biUnion R'.seq, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := R'.nonempty_seq i
    exact ⟨j, Finset.mem_biUnion.mpr ⟨i, hi, hj⟩⟩
  · ext x; simp only [IPRing.subRing, Finset.mem_biUnion]
    exact ⟨by rintro ⟨a, ha, b, hb, hxb⟩; exact ⟨b, ⟨a, ha, hb⟩, hxb⟩,
      by rintro ⟨b, ⟨a, ha, hb⟩, hxb⟩; exact ⟨a, ha, b, hb, hxb⟩⟩

private structure OrdBlock where
  α : Finset ℕ
  lo : ℕ
  hi : ℕ

private def ordBlockMul : Option OrdBlock → Option OrdBlock → Option OrdBlock
  | some b₁, some b₂ =>
      if b₁.hi < b₂.lo then some ⟨b₁.α ∪ b₂.α, b₁.lo, b₂.hi⟩ else none
  | _, _ => none

private lemma ordBlockMul_none_right (x : Option OrdBlock) : ordBlockMul x none = none := by
  cases x <;> rfl

private instance instSemigroupOptionOrdBlock : Semigroup (Option OrdBlock) where
  mul := ordBlockMul
  mul_assoc a b c := by
    rcases a with _ | b₁; · rfl
    rcases b with _ | b₂; · rfl
    rcases c with _ | b₃
    · simp only [HMul.hMul, Mul.mul, ordBlockMul_none_right]
    · simp only [HMul.hMul, Mul.mul, ordBlockMul]
      by_cases h12 : b₁.hi < b₂.lo <;> by_cases h23 : b₂.hi < b₃.lo <;>
        simp [h12, h23, Finset.union_assoc]

private def ordBlockStream (R : IPRing) (f : ℕ → ℕ) : Stream' (Option OrdBlock) :=
  fun k ↦ some ⟨R.seq (f k),
    (R.seq (f k)).min' (R.nonempty_seq (f k)),
    (R.seq (f k)).max' (R.nonempty_seq (f k))⟩

private lemma fp_ordBlockStream_spec (R : IPRing) {m : Option OrdBlock}
    {s : Stream' (Option OrdBlock)} (hm : Hindman.FP s m) :
    ∀ {f : ℕ → ℕ}, StrictMono f → s = ordBlockStream R f →
    ∃ (b : OrdBlock) (k : ℕ), f 0 ≤ k ∧ m = some b ∧ b.α ∈ R ∧ b.lo ∈ R.seq k ∧
      b.lo ≤ b.hi ∧ ∀ x ∈ b.α, b.lo ≤ x ∧ x ≤ b.hi := by
  induction hm with
  | head a =>
    intro f _ rfl
    set b₀ : OrdBlock := ⟨R.seq (f 0), (R.seq (f 0)).min' (R.nonempty_seq (f 0)),
      (R.seq (f 0)).max' (R.nonempty_seq (f 0))⟩
    refine ⟨b₀, f 0, le_rfl, rfl, R.seq_mem (f 0), Finset.min'_mem _ (R.nonempty_seq (f 0)),
      Finset.min'_le _ _ (Finset.max'_mem _ (R.nonempty_seq (f 0))),
      fun x hx ↦ ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩⟩
  | of_tail a m _ ih =>
    intro f hf rfl
    have hf' : StrictMono (f ∘ Nat.succ) := hf.comp (fun _ _ h ↦ Nat.succ_lt_succ h)
    obtain ⟨b, k, hk, hm_eq, hbR, hblo, hlohi, hbnd⟩ := ih hf' rfl
    exact ⟨b, k, le_trans (hf.monotone (Nat.zero_le 1)) hk, hm_eq, hbR, hblo, hlohi, hbnd⟩
  | cons a m _ ih =>
    intro f hf rfl
    have hf' : StrictMono (f ∘ Nat.succ) := hf.comp (fun _ _ h ↦ Nat.succ_lt_succ h)
    obtain ⟨b₂, k, hk, hm_eq, hb₂R, hb₂lo, hb₂lohi, hb₂bnd⟩ := ih hf' rfl
    set b₁ : OrdBlock := ⟨R.seq (f 0), (R.seq (f 0)).min' (R.nonempty_seq (f 0)),
      (R.seq (f 0)).max' (R.nonempty_seq (f 0))⟩
    have hlt : b₁.hi < b₂.lo :=
      ipRing_lt_seq_of_lt R (lt_of_lt_of_le (hf Nat.zero_lt_one) hk)
        b₁.hi (Finset.max'_mem _ (R.nonempty_seq (f 0))) b₂.lo hb₂lo
    have hmul : (ordBlockStream R f).head * m = some ⟨b₁.α ∪ b₂.α, b₁.lo, b₂.hi⟩ := by
      change ordBlockMul (some b₁) m = _; rw [hm_eq]; simp [ordBlockMul, hlt]
    have hb₁lohi : b₁.lo ≤ b₁.hi :=
      Finset.min'_le _ _ (Finset.max'_mem _ (R.nonempty_seq (f 0)))
    refine ⟨⟨b₁.α ∪ b₂.α, b₁.lo, b₂.hi⟩, f 0, le_rfl, hmul,
      R.union_mem (R.seq_mem (f 0)) hb₂R, Finset.min'_mem _ (R.nonempty_seq (f 0)),
      by dsimp only; omega, ?_⟩
    intro x hx
    dsimp only at hx ⊢
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact ⟨Finset.min'_le _ x hx₁,
        le_trans (Finset.le_max' _ x hx₁) (by change b₁.hi ≤ b₂.hi; omega)⟩
    · exact ⟨le_trans (by change b₁.lo ≤ b₂.lo; omega) (hb₂bnd x hx₂).1, (hb₂bnd x hx₂).2⟩

private def streamSeqProd {M : Type*} [Semigroup M] (d : Stream' M) : ℕ → List ℕ → M
  | i, [] => d.get i
  | i, j :: js => d.get i * streamSeqProd d j js

private lemma fp_streamSeqProd {M : Type*} [Semigroup M] (d : Stream' M) (i : ℕ) (js : List ℕ) :
    (i :: js).Pairwise (· < ·) → Hindman.FP d (streamSeqProd d i js) := by
  suffices ∀ (n : ℕ) (d : Stream' M) (i : ℕ) (js : List ℕ),
      js.length = n → (i :: js).Pairwise (· < ·) → Hindman.FP d (streamSeqProd d i js) from
    this js.length d i js rfl
  intro n
  induction n with
  | zero =>
    intro d i js hlen _
    cases js with
    | nil => exact Hindman.FP.singleton d i
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro d i js hlen hpair
    cases js with
    | nil => simp at hlen
    | cons j js =>
      rw [List.pairwise_cons] at hpair
      have hge : ∀ x ∈ j :: js, i + 1 ≤ x := fun x hx ↦ Nat.succ_le_of_lt (hpair.1 x hx)
      have hshift : ∀ (k : ℕ) (ks : List ℕ), (∀ x ∈ k :: ks, i + 1 ≤ x) →
          streamSeqProd d k ks =
            streamSeqProd (d.drop (i + 1)) (k - (i + 1)) (ks.map (· - (i + 1))) := by
        intro k ks
        induction ks generalizing k with
        | nil =>
          intro hk
          have hkm : i + 1 + (k - (i + 1)) = k := by
            have := hk k (List.mem_cons_self ..); omega
          simp [streamSeqProd, Stream'.get_drop, hkm]
        | cons l ls ihk =>
          intro hk
          have hkm : i + 1 + (k - (i + 1)) = k := by
            have := hk k (List.mem_cons_self ..); omega
          simp only [streamSeqProd, Stream'.get_drop, hkm, List.map_cons]
          congr 1; exact ihk l fun x hx ↦ hk x (List.mem_cons_of_mem k hx)
      have hpair' : ((j - (i + 1)) :: js.map (· - (i + 1))).Pairwise (· < ·) := by
        have hmap : List.Pairwise (· < ·) ((j :: js).map (· - (i + 1))) :=
          (List.pairwise_map (R := (· < ·))).mpr (hpair.2.imp_of_mem fun {a b} ha hb hab ↦ by
            have ha' := hge a ha; have hb' := hge b hb; omega)
        simpa [List.map_cons] using hmap
      have htail := ih (d.drop (i + 1)) (j - (i + 1)) (js.map (· - (i + 1)))
        (by simp only [List.length_cons, List.length_map] at hlen ⊢; omega) hpair'
      rw [← hshift j js hge] at htail
      refine Hindman.FP_drop_subset_FP d i ?_
      rw [streamSeqProd, ← Stream'.head_drop]
      apply Hindman.FP.cons
      rw [Stream'.tail_eq_drop, Stream'.drop_drop]
      exact htail

private lemma mem_foldr_union {α : Type*} [DecidableEq α] (f : ℕ → Finset α) (l : List ℕ) (x : α) :
    x ∈ l.foldr (fun k acc ↦ f k ∪ acc) ∅ ↔ ∃ k ∈ l, x ∈ f k := by
  induction l with
  | nil => simp
  | cons k ks ih => simp [ih, or_and_right, exists_or]

private lemma exists_strict_list_of_nonempty (β : Finset ℕ) (hβ : β.Nonempty) :
    ∃ (i : ℕ) (js : List ℕ), (i :: js).Pairwise (· < ·) ∧ ∀ x, x ∈ i :: js ↔ x ∈ β := by
  induction hcard : β.card generalizing β with
  | zero => exact absurd (Finset.card_eq_zero.mp hcard) hβ.ne_empty
  | succ n ih =>
    let i := β.min' hβ
    have hi : i ∈ β := β.min'_mem hβ
    rcases (β.erase i).eq_empty_or_nonempty with hemp | hne'
    · refine ⟨i, [], List.pairwise_singleton _ _, fun x ↦ ?_⟩
      simp only [List.mem_singleton]
      refine ⟨by rintro rfl; exact hi, fun hx ↦ ?_⟩
      by_contra hne
      have : x ∈ β.erase i := Finset.mem_erase.mpr ⟨hne, hx⟩
      rw [hemp] at this; exact Finset.notMem_empty x this
    · have hcard' : (β.erase i).card = n := by rw [Finset.card_erase_of_mem hi, hcard]; omega
      obtain ⟨j, js, hpair, hmem⟩ := ih (β.erase i) hne' hcard'
      refine ⟨i, j :: js, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hpair⟩, fun x ↦ ?_⟩
      · obtain ⟨hne, hxβ⟩ := Finset.mem_erase.mp ((hmem x).mp hx)
        exact lt_of_le_of_ne (β.min'_le x hxβ) (Ne.symm hne)
      · simp only [List.mem_cons, hmem, Finset.mem_erase]
        exact ⟨fun h ↦ h.elim (fun hxi ↦ hxi ▸ hi) And.right,
          fun hx ↦ if h : x = i then Or.inl h else Or.inr ⟨h, hx⟩⟩

/-- **Hindman's sub-IP-ring partition regularity theorem**: for every finite coloring `c` of
`Finset ℕ` and every IP-ring `R`, there exist a color `col` and an IP-ring `R'` contained in `R`
such that `c α = col` for all `α ∈ R'`. -/
theorem exists_sub_ipRing_of_finite_partition {κ : Type*} [Finite κ] (R : IPRing)
    (c : Finset ℕ → κ) :
    ∃ (col : κ) (R' : IPRing), (∀ α ∈ R', α ∈ R) ∧ ∀ α ∈ R', c α = col := by
  classical
  let P : κ → Set (Option OrdBlock) := fun k ↦
    {m | ∃ b : OrdBlock, m = some b ∧ b.α ∈ R ∧ b.lo ≤ b.hi ∧
      (∀ x ∈ b.α, b.lo ≤ x ∧ x ≤ b.hi) ∧ c b.α = k}
  have hfin : (Set.range P).Finite := Set.finite_range P
  have hcov : ∀ m, Hindman.FP (ordBlockStream R id) m → m ∈ ⋃₀ Set.range P := by
    intro m hm
    obtain ⟨b, _, _, hm_eq, hbR, _, hlohi, hbnd⟩ :=
      fp_ordBlockStream_spec R hm strictMono_id rfl
    exact Set.mem_sUnion.mpr ⟨P (c b.α), ⟨c b.α, rfl⟩, ⟨b, hm_eq, hbR, hlohi, hbnd, rfl⟩⟩
  obtain ⟨_, ⟨col, rfl⟩, d, hd⟩ := Hindman.FP_partition_regular (ordBlockStream R id) _ hfin hcov
  have hget : ∀ i : ℕ, ∃ b : OrdBlock, d.get i = some b ∧ b.α ∈ R ∧ b.lo ≤ b.hi ∧
      (∀ x ∈ b.α, b.lo ≤ x ∧ x ≤ b.hi) ∧ c b.α = col :=
    fun i ↦ hd (d.get i) (Hindman.FP.singleton d i)
  let b : ℕ → OrdBlock := fun i ↦ (hget i).choose
  have hb_spec : ∀ i : ℕ, d.get i = some (b i) ∧ (b i).α ∈ R ∧ (b i).lo ≤ (b i).hi ∧
      (∀ x ∈ (b i).α, (b i).lo ≤ x ∧ x ≤ (b i).hi) ∧ c (b i).α = col :=
    fun i ↦ (hget i).choose_spec
  let R' : IPRing :=
    { seq := fun i ↦ (b i).α
      nonempty_seq := fun i ↦ IPRing.nonempty_of_mem (hb_spec i).2.1
      lt_seq := fun i x hx y hy ↦ by
        obtain ⟨b', hmul, _, _, _, _⟩ := hd (d.get i * d.get (i + 1))
          (Hindman.FP.mul_two d i (i + 1) (Nat.lt_succ_self i))
        rw [(hb_spec i).1, (hb_spec (i + 1)).1] at hmul
        change ordBlockMul (some (b i)) (some (b (i + 1))) = some b' at hmul
        simp only [ordBlockMul] at hmul; split_ifs at hmul with hlt
        have hx' := ((hb_spec i).2.2.2.1 x hx).2
        have hy' := ((hb_spec (i + 1)).2.2.2.1 y hy).1; omega }
  have hlist_prod : ∀ (i : ℕ) (js : List ℕ), (i :: js).Pairwise (· < ·) →
      ∃ b_l : OrdBlock, streamSeqProd d i js = some b_l ∧
        b_l.α = (i :: js).foldr (fun k acc ↦ (b k).α ∪ acc) ∅ := by
    intro i js hpair
    induction js generalizing i with
    | nil => exact ⟨b i, (hb_spec i).1, by simp⟩
    | cons j js ih =>
      rw [List.pairwise_cons] at hpair
      obtain ⟨b_tail, htail_eq, htail_α⟩ := ih j hpair.2
      obtain ⟨b', hprod', _, _, _, _⟩ :=
        hd (streamSeqProd d i (j :: js))
          (fp_streamSeqProd d i (j :: js) (List.pairwise_cons.mpr hpair))
      rw [streamSeqProd, (hb_spec i).1, htail_eq] at hprod'
      change ordBlockMul (some (b i)) (some b_tail) = some b' at hprod'
      simp only [ordBlockMul] at hprod'; split_ifs at hprod' with hlt; cases hprod'
      refine ⟨⟨(b i).α ∪ b_tail.α, (b i).lo, b_tail.hi⟩, ?_, by simp [htail_α]⟩
      rw [streamSeqProd, (hb_spec i).1, htail_eq]
      change ordBlockMul (some (b i)) (some b_tail) = _; simp [ordBlockMul, hlt]
  have hbeta_spec : ∀ {β : Finset ℕ}, β.Nonempty →
      ∃ b_β : OrdBlock, b_β.α = β.biUnion (fun i ↦ (b i).α) ∧ b_β.α ∈ R ∧ c b_β.α = col := by
    intro β hβ
    obtain ⟨i, js, hpair, hmem⟩ := exists_strict_list_of_nonempty β hβ
    obtain ⟨b_l, hprod_l, hα_l⟩ := hlist_prod i js hpair
    obtain ⟨b'', hprod'', hb''R, _, _, hc_eq⟩ :=
      hd (streamSeqProd d i js) (fp_streamSeqProd d i js hpair)
    rw [hprod_l] at hprod''; cases hprod''
    have hα_biUnion : b_l.α = β.biUnion (fun k ↦ (b k).α) := by
      rw [hα_l]; ext x; rw [mem_foldr_union, Finset.mem_biUnion]
      exact ⟨fun ⟨k, hk, hx⟩ ↦ ⟨k, (hmem k).mp hk, hx⟩,
        fun ⟨k, hk, hx⟩ ↦ ⟨k, (hmem k).mpr hk, hx⟩⟩
    exact ⟨b_l, hα_biUnion, hb''R, hc_eq⟩
  refine ⟨col, R', ?_, ?_⟩
  · intro α ⟨β, hβ, hα⟩
    obtain ⟨b_β, hb_eq, hbR, _⟩ := hbeta_spec hβ; simpa [R', hα, hb_eq] using hbR
  · intro α ⟨β, hβ, hα⟩
    obtain ⟨b_β, hb_eq, _, hc_eq⟩ := hbeta_spec hβ; simpa [R', hα, hb_eq] using hc_eq

/-- Finite subset sum `∑ i ∈ α, n i` along a sequence `n : ℕ → ℤ`. -/
@[expose] def ipSeqSum (n : ℕ → ℤ) (α : Finset ℕ) : ℤ :=
  ∑ i ∈ α, n i

/-- Unfolding characterization of `Combinatorics.ipSeqSum`. -/
theorem ipSeqSum_def (n : ℕ → ℤ) (α : Finset ℕ) : ipSeqSum n α = ∑ i ∈ α, n i :=
  rfl

/-- Evaluation of `Combinatorics.ipSeqSum` on a singleton `{i}`. -/
@[simp]
theorem ipSeqSum_singleton (n : ℕ → ℤ) (i : ℕ) : ipSeqSum n {i} = n i := by
  simp [ipSeqSum]

/-- The IP-family `𝒢_n` of subsets of `ℤ` containing `{ipSeqSum n α | α ∈ R}` for some IP-ring
`R`. -/
@[expose] def ipFamily (n : ℕ → ℤ) : Set (Set ℤ) :=
  {B : Set ℤ | ∃ R : IPRing, ∀ α ∈ R, ipSeqSum n α ∈ B}

/-- Unfolding characterization of `Combinatorics.ipFamily`. -/
theorem ipFamily_def (n : ℕ → ℤ) :
    ipFamily n = {B : Set ℤ | ∃ R : IPRing, ∀ α ∈ R, ipSeqSum n α ∈ B} :=
  rfl

/-- Membership characterization in `Combinatorics.ipFamily`. -/
@[simp]
theorem mem_ipFamily_iff {n : ℕ → ℤ} {B : Set ℤ} :
    B ∈ ipFamily n ↔ ∃ R : IPRing, ∀ α ∈ R, ipSeqSum n α ∈ B :=
  Iff.rfl

/-- The dual IP-family `𝒢_n* := dualFamily (ipFamily n)`. -/
@[expose] def ipDualFamily (n : ℕ → ℤ) : Set (Set ℤ) :=
  dualFamily (ipFamily n)

/-- Unfolding characterization of `Combinatorics.ipDualFamily`. -/
theorem ipDualFamily_def (n : ℕ → ℤ) : ipDualFamily n = dualFamily (ipFamily n) :=
  rfl

/-- `S ∈ ipDualFamily n` if and only if every IP-ring `R` contains a block `α ∈ R` with
`ipSeqSum n α ∈ S`. -/
theorem mem_ipDualFamily_iff {n : ℕ → ℤ} {S : Set ℤ} :
    S ∈ ipDualFamily n ↔ ∀ R : IPRing, ∃ α ∈ R, ipSeqSum n α ∈ S := by
  constructor
  · intro hS R
    obtain ⟨x, hxS, α, hαR, rfl⟩ :=
      hS {x : ℤ | ∃ α ∈ R, ipSeqSum n α = x} ⟨R, fun α hα ↦ ⟨α, hα, rfl⟩⟩
    exact ⟨α, hαR, hxS⟩
  · intro h A ⟨R, hR⟩
    obtain ⟨α, hαR, hαS⟩ := h R
    exact ⟨ipSeqSum n α, hαS, hR α hαR⟩

/-- `ipFamily n` is a proper Furstenberg family for every sequence `n : ℕ → ℤ`. -/
theorem isProperFurstenbergFamily_ipFamily (n : ℕ → ℤ) :
    IsProperFurstenbergFamily (ipFamily n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B hAB ⟨R, hR⟩
    exact ⟨R, fun α hα ↦ hAB (hR α hα)⟩
  · exact ⟨IPRing.univ, fun _ _ ↦ trivial⟩
  · rintro ⟨R, hR⟩
    exact hR (R.seq 0) (R.seq_mem 0)

/-- `ipFamily n` has the Ramsey property for every sequence `n : ℕ → ℤ`. -/
theorem hasRamseyProperty_ipFamily (n : ℕ → ℤ) : HasRamseyProperty (ipFamily n) := by
  classical
  intro A ⟨R, hR⟩ B₁ B₂ hsub
  obtain ⟨col, R', hsubR, hcol⟩ :=
    exists_sub_ipRing_of_finite_partition R (fun α ↦ decide (ipSeqSum n α ∈ B₁))
  cases col
  · right
    refine ⟨R', fun α hα ↦ ?_⟩
    have hnot : ipSeqSum n α ∉ B₁ := of_decide_eq_false (hcol α hα)
    rcases hsub (hR α (hsubR α hα)) with h1 | h2
    · exact absurd h1 hnot
    · exact h2
  · left
    exact ⟨R', fun α hα ↦ of_decide_eq_true (hcol α hα)⟩

/-- `ipDualFamily n` is closed under binary intersections. -/
theorem inter_mem_ipDualFamily (n : ℕ → ℤ) {S₁ S₂ : Set ℤ} (h₁ : S₁ ∈ ipDualFamily n)
    (h₂ : S₂ ∈ ipDualFamily n) : S₁ ∩ S₂ ∈ ipDualFamily n :=
  inter_mem_of_hasRamseyProperty (isProperFurstenbergFamily_ipFamily n).1
    (hasRamseyProperty_ipFamily n) h₁ h₂

/-- A sequence `n : ℕ → ℤ` is a *non-degenerate IP-sequence* if every nonempty finite subset sum
`ipSeqSum n α` is nonzero. -/
@[expose] def IsIPSeq (n : ℕ → ℤ) : Prop :=
  ∀ α : Finset ℕ, α.Nonempty → ipSeqSum n α ≠ 0

/-- Unfolding characterization of `Combinatorics.IsIPSeq`. -/
theorem isIPSeq_def {n : ℕ → ℤ} :
    IsIPSeq n ↔ ∀ α : Finset ℕ, α.Nonempty → ipSeqSum n α ≠ 0 :=
  Iff.rfl

/-- Every non-degenerate IP-sequence has infinitely many nonzero terms. -/
theorem IsIPSeq.frequently_ne_zero {n : ℕ → ℤ} (hn : IsIPSeq n) :
    ∃ᶠ i in Filter.atTop, n i ≠ 0 := by
  rw [Filter.frequently_atTop]
  intro N
  exact ⟨N, le_rfl, by simpa using hn {N} (Finset.singleton_nonempty N)⟩

/-- A subset `A ⊆ ℤ` is an *IP-set* if it is the set of all nonempty finite subset sums of some
non-degenerate IP-sequence `n : ℕ → ℤ`. -/
@[expose] def IsIPSet (A : Set ℤ) : Prop :=
  ∃ n : ℕ → ℤ, IsIPSeq n ∧
    A = Set.range (fun α : {α : Finset ℕ // α.Nonempty} ↦ ipSeqSum n α.1)

/-- Unfolding characterization of `Combinatorics.IsIPSet`. -/
theorem isIPSet_def {A : Set ℤ} :
    IsIPSet A ↔ ∃ n : ℕ → ℤ, IsIPSeq n ∧
      A = Set.range (fun α : {α : Finset ℕ // α.Nonempty} ↦ ipSeqSum n α.1) :=
  Iff.rfl

/-- Every IP-set in `ℤ` is infinite. -/
theorem IsIPSet.infinite {A : Set ℤ} (hA : IsIPSet A) : A.Infinite := by
  classical
  intro hfin
  rcases hA with ⟨n, hn, rfl⟩
  have hbdd : ∃ R : ℕ, ∀ α : Finset ℕ, α.Nonempty → |ipSeqSum n α| ≤ (R : ℤ) := by
    rcases hfin.bddAbove with ⟨U, hU⟩
    rcases hfin.bddBelow with ⟨L, hL⟩
    refine ⟨max U.natAbs L.natAbs, fun α hα ↦ ?_⟩
    have hmem : ipSeqSum n α ∈ Set.range
        (fun β : {β : Finset ℕ // β.Nonempty} ↦ ipSeqSum n β.1) := ⟨⟨α, hα⟩, rfl⟩
    have hleU := hU hmem
    have hgeL := hL hmem
    rw [abs_le]
    omega
  obtain ⟨R, hR⟩ := hbdd
  let S : Finset ℕ := Finset.range (2 * R + 1)
  let Spos : Finset ℕ := S.filter (fun i ↦ 0 < n i)
  let Sneg : Finset ℕ := S.filter (fun i ↦ n i < 0)
  have hcover : S ⊆ Spos ∪ Sneg := by
    intro i hi
    have hne : n i ≠ 0 := by simpa using hn {i} (Finset.singleton_nonempty i)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_trichotomy (n i) 0 with hlt | heq | hgt
    · exact Or.inr ⟨hi, hlt⟩
    · exact absurd heq hne
    · exact Or.inl ⟨hi, hgt⟩
  have hcard : 2 * R + 1 ≤ Spos.card + Sneg.card := by
    calc 2 * R + 1 = S.card := (Finset.card_range _).symm
      _ ≤ (Spos ∪ Sneg).card := Finset.card_le_card hcover
      _ ≤ Spos.card + Sneg.card := Finset.card_union_le Spos Sneg
  by_cases hpos_big : R + 1 ≤ Spos.card
  · have hne : Spos.Nonempty := Finset.card_pos.mp (by omega)
    have hsum : ((R + 1 : ℕ) : ℤ) ≤ ipSeqSum n Spos := by
      calc ((R + 1 : ℕ) : ℤ) ≤ (Spos.card : ℤ) := Int.ofNat_le.mpr hpos_big
        _ = ∑ _ ∈ Spos, (1 : ℤ) := by simp
        _ ≤ ∑ i ∈ Spos, n i := Finset.sum_le_sum fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2; omega
    have hb := hR Spos hne; rw [abs_le] at hb; omega
  · have hneg_big : R + 1 ≤ Sneg.card := by omega
    have hne : Sneg.Nonempty := Finset.card_pos.mp (by omega)
    have hsum : ipSeqSum n Sneg ≤ -((R + 1 : ℕ) : ℤ) := by
      calc ∑ i ∈ Sneg, n i ≤ ∑ _ ∈ Sneg, (-1 : ℤ) := Finset.sum_le_sum fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2; omega
        _ = -(Sneg.card : ℤ) := by simp
        _ ≤ -((R + 1 : ℕ) : ℤ) := by omega
    have hb := hR Sneg hne; rw [abs_le] at hb; omega

/-- A subset `S ⊆ ℤ` is an *IP* set* if it intersects every IP-set in `ℤ`. -/
@[expose] def IsIPStarSet (S : Set ℤ) : Prop :=
  ∀ ⦃A : Set ℤ⦄, IsIPSet A → (S ∩ A).Nonempty

/-- Unfolding characterization of `Combinatorics.IsIPStarSet`. -/
theorem isIPStarSet_def {S : Set ℤ} :
    IsIPStarSet S ↔ ∀ ⦃A : Set ℤ⦄, IsIPSet A → (S ∩ A).Nonempty :=
  Iff.rfl

/-- Every cofinite subset of `ℤ` is an IP* set. -/
theorem IsIPStarSet.of_compl_finite {S : Set ℤ} (hS : Sᶜ.Finite) : IsIPStarSet S := by
  intro A hA
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hA.infinite (hS.subset (Set.subset_compl_iff_disjoint_left.mpr
    (Set.disjoint_iff_inter_eq_empty.mpr hemp)))

/-- Every IP* set belongs to `ipDualFamily n` for every non-degenerate IP-sequence `n`. -/
theorem IsIPStarSet.mem_ipDualFamily {S : Set ℤ} (hS : IsIPStarSet S) {n : ℕ → ℤ}
    (hn : IsIPSeq n) : S ∈ ipDualFamily n := by
  rw [mem_ipDualFamily_iff]
  intro R
  let m : ℕ → ℤ := fun i ↦ ipSeqSum n (R.seq i)
  have hm_sum : ∀ β : Finset ℕ, ipSeqSum m β = ipSeqSum n (β.biUnion R.seq) := fun β ↦ by
    simp only [ipSeqSum, m]
    rw [Finset.sum_biUnion (fun i _ j _ hij ↦ ipRing_pairwiseDisjoint R trivial trivial hij)]
  have hm_ip : IsIPSeq m := fun β hβ ↦ by
    rw [hm_sum β]
    exact hn (β.biUnion R.seq) (IPRing.nonempty_of_mem ⟨β, hβ, rfl⟩)
  obtain ⟨x, hxS, β, rfl⟩ := hS ⟨m, hm_ip, rfl⟩
  refine ⟨β.1.biUnion R.seq, ⟨β.1, β.2, rfl⟩, ?_⟩
  rwa [← hm_sum β.1]

/-- Any set belonging to `ipDualFamily n` for every `n : ℕ → ℤ` is an IP* set. -/
theorem isIPStarSet_of_forall_mem_ipDualFamily {S : Set ℤ}
    (h : ∀ n : ℕ → ℤ, S ∈ ipDualFamily n) : IsIPStarSet S := by
  intro A ⟨n, _, hA⟩
  obtain ⟨α, hαU, hαS⟩ := (mem_ipDualFamily_iff.mp (h n)) IPRing.univ
  rw [IPRing.mem_univ_iff] at hαU
  exact ⟨ipSeqSum n α, hαS, hA ▸ ⟨⟨α, hαU⟩, rfl⟩⟩

/-! ### 3. IP Bergelson--Leibman combinatorial and topological polynomial recurrence -/

private lemma isDershowitzMannaLT_of_count_lt {M N : Multiset ℕ} {k₀ : ℕ}
    (hk₀ : M.count k₀ < N.count k₀) (hgt : ∀ k, k₀ < k → M.count k ≤ N.count k) :
    Multiset.IsDershowitzMannaLT M N := by
  refine ⟨M ∩ N, M - N, N - M, ?_, ?_, ?_, ?_⟩
  · intro hZ
    have hmem : k₀ ∈ N - M := Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
    rw [hZ] at hmem; exact Multiset.notMem_zero k₀ hmem
  · ext k; rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
  · ext k; rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
  · intro y hy
    have hpos : 0 < (M - N).count y := Multiset.count_pos.mpr hy
    rw [Multiset.count_sub] at hpos
    have hlt : y < k₀ := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with h | rfl
      · exact absurd (hgt y h) (by omega)
      · omega
    exact ⟨k₀, Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega), hlt⟩

private lemma map_fst_count_eq_card {β : Type*} (s : Finset (ℕ × β)) (k : ℕ) :
    (s.val.map Prod.fst).count k = (s.filter (fun x ↦ x.1 = k)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases h : a.1 = k
    · have ha' : a ∉ s.filter (fun x ↦ x.1 = k) := fun hx ↦ ha (Finset.mem_filter.mp hx).1
      simp [h, Finset.card_insert_of_notMem ha', ih]
    · simp [h, Ne.symm h, ih]

private def evalTuple {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) (x : ℤ) : Fin ℓ → ℤ :=
  fun j ↦ (p j).eval x

private def IsZeroConst {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) : Prop :=
  ∀ j, (p j).eval 0 = 0

private noncomputable def tupleNatDeg {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) : ℕ :=
  Finset.univ.sup (fun j ↦ (p j).natDegree)

private noncomputable def coeffTuple {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) (k : ℕ) : Fin ℓ → ℤ :=
  fun j ↦ (p j).coeff k

private noncomputable def shiftPoly (p : Polynomial ℤ) (s : ℤ) : Polynomial ℤ :=
  p.comp (Polynomial.X + Polynomial.C s) - Polynomial.C (p.eval s)

private noncomputable def shiftSub {ℓ : ℕ} (q p : Fin ℓ → Polynomial ℤ) (s : ℤ) :
    Fin ℓ → Polynomial ℤ :=
  fun j ↦ shiftPoly (p j) s - q j

private noncomputable def leadSet {ℓ : ℕ} (F : Finset (Fin ℓ → Polynomial ℤ)) :
    Finset (ℕ × (Fin ℓ → ℤ)) := by
  classical
  exact (F.filter (· ≠ 0)).image (fun p ↦ (tupleNatDeg p, coeffTuple p (tupleNatDeg p)))

private noncomputable def leadVecs {ℓ : ℕ} (F : Finset (Fin ℓ → Polynomial ℤ)) (k : ℕ) :
    Finset (Fin ℓ → ℤ) := by
  classical
  exact (F.filter (fun p ↦ p ≠ 0 ∧ tupleNatDeg p = k)).image (fun p ↦ coeffTuple p k)

private noncomputable def polyWeight {ℓ : ℕ} (F : Finset (Fin ℓ → Polynomial ℤ)) : Multiset ℕ :=
  (leadSet F).val.map Prod.fst

private lemma natDegree_le_tupleNatDeg {ℓ : ℕ} (p : Fin ℓ → Polynomial ℤ) (j : Fin ℓ) :
    (p j).natDegree ≤ tupleNatDeg p :=
  Finset.le_sup (f := fun j ↦ (p j).natDegree) (Finset.mem_univ j)

private lemma tupleNatDeg_pos_of_ne_zero {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ}
    (h0 : IsZeroConst p) (hne : p ≠ 0) : 0 < tupleNatDeg p := by
  by_contra hd
  have hd0 : tupleNatDeg p = 0 := Nat.eq_zero_of_not_pos hd
  apply hne; funext j
  have hj : (p j).natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ natDegree_le_tupleNatDeg p j)
  have hC : p j = Polynomial.C ((p j).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hj
  have hc0 : (p j).coeff 0 = 0 := by have hev := h0 j; rw [hC, Polynomial.eval_C] at hev; exact hev
  rw [hC, hc0, map_zero]; rfl

private lemma coeffTuple_tupleNatDeg_ne_zero {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ} (hne : p ≠ 0) :
    coeffTuple p (tupleNatDeg p) ≠ 0 := by
  have hne_univ : (Finset.univ : Finset (Fin ℓ)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; funext j
    exact absurd (Finset.mem_univ j) (by rw [hemp]; exact Finset.notMem_empty j)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ (fun i ↦ (p i).natDegree)
  by_cases hpj : p j = 0
  · have hdeg0 : tupleNatDeg p = 0 := by rw [tupleNatDeg, hj, hpj, Polynomial.natDegree_zero]
    have hne_some : ∃ i, p i ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hne_some
    have hi_deg : (p i).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (hdeg0 ▸ natDegree_le_tupleNatDeg p i)
    intro hc0
    have hci : (p i).coeff 0 = 0 := by have := congrFun hc0 i; simpa [coeffTuple, hdeg0] using this
    exact hi (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, hi_deg, hci]))
  · intro hc0
    have hcj : (p j).coeff (p j).natDegree = 0 := by
      have := congrFun hc0 j; simpa [coeffTuple, tupleNatDeg, hj] using this
    exact hpj (Polynomial.leadingCoeff_eq_zero.mp hcj)

private lemma coeffTuple_eq_zero_of_gt {ℓ : ℕ} {p : Fin ℓ → Polynomial ℤ} {k : ℕ}
    (hk : tupleNatDeg p < k) : coeffTuple p k = 0 := by
  funext j
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_le_tupleNatDeg p j) hk)

private lemma natDegree_comp_X_add_C (p : Polynomial ℤ) (s : ℤ) :
    (p.comp (Polynomial.X + Polynomial.C s)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

private lemma coeff_shiftPoly_of_natDegree_le {p : Polynomial ℤ} {s : ℤ} {k : ℕ}
    (hk : 0 < k) (hdeg : p.natDegree ≤ k) :
    (shiftPoly p s).coeff k = p.coeff k := by
  rw [shiftPoly, Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (Nat.ne_of_gt hk), sub_zero]
  rcases lt_or_eq_of_le hdeg with hlt | rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_comp_X_add_C]),
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  · have hX : (Polynomial.X + Polynomial.C s).natDegree ≠ 0 := by
      rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero
    have hlead := Polynomial.leadingCoeff_comp (p := p) (q := Polynomial.X + Polynomial.C s) hX
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, natDegree_comp_X_add_C,
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one] at hlead
    exact hlead

private lemma shiftSub_of_gt {ℓ : ℕ} {q p : Fin ℓ → Polynomial ℤ} (s : ℤ)
    (hlt : tupleNatDeg q < tupleNatDeg p) (hp_ne : p ≠ 0) :
    tupleNatDeg (shiftSub q p s) = tupleNatDeg p ∧
    coeffTuple (shiftSub q p s) (tupleNatDeg p) = coeffTuple p (tupleNatDeg p) := by
  set d := tupleNatDeg p
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hle : tupleNatDeg (shiftSub q p s) ≤ d := by
    simp only [tupleNatDeg, Finset.sup_le_iff, Finset.mem_univ, true_implies]
    intro j
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      rw [natDegree_comp_X_add_C, Polynomial.natDegree_C]
      exact max_le (natDegree_le_tupleNatDeg p j) (Nat.zero_le _)
    · exact le_trans (natDegree_le_tupleNatDeg q j) (le_of_lt hlt)
  have hcoeff : coeffTuple (shiftSub q p s) d = coeffTuple p d := by
    funext j; simp only [coeffTuple, shiftSub, Polynomial.coeff_sub]
    rw [coeff_shiftPoly_of_natDegree_le hd_pos (natDegree_le_tupleNatDeg p j),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_le_tupleNatDeg q j) hlt),
      sub_zero]
  refine ⟨?_, hcoeff⟩
  by_contra hne_deg
  exact (hcoeff ▸ coeffTuple_tupleNatDeg_ne_zero hp_ne)
    (coeffTuple_eq_zero_of_gt (lt_of_le_of_ne hle hne_deg))

private lemma shiftSub_of_eq {ℓ : ℕ} {q p : Fin ℓ → Polynomial ℤ} (s : ℤ)
    (hq_pos : 0 < tupleNatDeg q) (heq : tupleNatDeg p = tupleNatDeg q) :
    tupleNatDeg (shiftSub q p s) ≤ tupleNatDeg q ∧
    coeffTuple (shiftSub q p s) (tupleNatDeg q) =
      coeffTuple p (tupleNatDeg q) - coeffTuple q (tupleNatDeg q) := by
  set k₀ := tupleNatDeg q
  have hle : tupleNatDeg (shiftSub q p s) ≤ k₀ := by
    simp only [tupleNatDeg, Finset.sup_le_iff, Finset.mem_univ, true_implies]
    intro j
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (natDegree_le_tupleNatDeg q j))
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [natDegree_comp_X_add_C, Polynomial.natDegree_C]
    exact max_le (heq ▸ natDegree_le_tupleNatDeg p j) (Nat.zero_le _)
  have hcoeff : coeffTuple (shiftSub q p s) k₀ = coeffTuple p k₀ - coeffTuple q k₀ := by
    funext j; simp only [coeffTuple, shiftSub, Pi.sub_apply, Polynomial.coeff_sub]
    rw [coeff_shiftPoly_of_natDegree_le hq_pos (heq ▸ natDegree_le_tupleNatDeg p j)]
  exact ⟨hle, hcoeff⟩

private lemma polyWeight_count_eq_card_leadVecs {ℓ : ℕ}
    (F : Finset (Fin ℓ → Polynomial ℤ)) (k : ℕ) :
    (polyWeight F).count k = (leadVecs F k).card := by
  classical
  rw [polyWeight, map_fst_count_eq_card]
  have himg : ((leadSet F).filter (fun x ↦ x.1 = k)).image Prod.snd = leadVecs F k := by
    ext v; simp only [Finset.mem_image, Finset.mem_filter, leadSet, leadVecs, Prod.exists]
    constructor
    · rintro ⟨d, w, ⟨⟨p, ⟨hpF, hpne⟩, hp_eq⟩, rfl⟩, rfl⟩
      rcases Prod.mk.inj hp_eq with ⟨hdeg, hcoeff⟩
      exact ⟨p, ⟨hpF, hpne, hdeg⟩, hdeg ▸ hcoeff⟩
    · rintro ⟨p, ⟨hpF, hpne, hdeg⟩, rfl⟩
      exact ⟨k, coeffTuple p k, ⟨⟨p, ⟨hpF, hpne⟩, by simp [hdeg]⟩, rfl⟩, rfl⟩
  rw [← himg]; symm
  exact Finset.card_image_of_injOn fun x hx y hy hxy ↦
    Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy

private lemma polyWeight_shiftSub_lt {ℓ : ℕ}
    {F : Finset (Fin ℓ → Polynomial ℤ)} (hF : ∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p)
    {q : Fin ℓ → Polynomial ℤ} (hqF : q ∈ F)
    (hq_min : ∀ p ∈ F, tupleNatDeg q ≤ tupleNatDeg p)
    (S : Finset ℤ) [DecidableEq (Fin ℓ → Polynomial ℤ)] :
    let G := ((F ×ˢ S).image (fun ps ↦ shiftSub q ps.1 ps.2)).erase 0
    Multiset.IsDershowitzMannaLT (polyWeight G) (polyWeight F) := by
  classical
  set G := ((F ×ˢ S).image (fun ps ↦ shiftSub q ps.1 ps.2)).erase 0
  set k₀ := tupleNatDeg q
  have hq_ne : q ≠ 0 := (hF q hqF).1
  have hq_pos : 0 < k₀ := tupleNatDeg_pos_of_ne_zero (hF q hqF).2 hq_ne
  refine isDershowitzMannaLT_of_count_lt (k₀ := k₀) ?_ ?_
  · rw [polyWeight_count_eq_card_leadVecs, polyWeight_count_eq_card_leadVecs]
    have hq_mem : coeffTuple q k₀ ∈ leadVecs F k₀ := by
      simp only [leadVecs, Finset.mem_image, Finset.mem_filter]
      exact ⟨q, ⟨hqF, hq_ne, rfl⟩, rfl⟩
    have hsub : (leadVecs G k₀).image (fun v ↦ v + coeffTuple q k₀) ⊆
        (leadVecs F k₀).erase (coeffTuple q k₀) := by
      intro w hw; simp only [Finset.mem_image, leadVecs, Finset.mem_filter] at hw
      rcases hw with ⟨v, ⟨g, ⟨hgG, hg_ne, hg_deg⟩, rfl⟩, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hgG).2 with ⟨⟨p, s⟩, hps, rfl⟩
      have hpF : p ∈ F := (Finset.mem_product.mp hps).1
      have hp_ne : p ≠ 0 := (hF p hpF).1
      have hp_deg_eq : tupleNatDeg p = k₀ := by
        rcases lt_or_eq_of_le (hq_min p hpF) with hlt | heq
        · have hdeg := (shiftSub_of_gt s hlt hp_ne).1; dsimp only at hg_deg; omega
        · exact heq.symm
      have hshift := shiftSub_of_eq s hq_pos hp_deg_eq
      rw [hshift.2, sub_add_cancel, Finset.mem_erase]
      refine ⟨fun hpeq ↦ coeffTuple_tupleNatDeg_ne_zero hg_ne
        (hg_deg.symm ▸ by rw [hshift.2, hpeq, sub_self]), ?_⟩
      simp only [leadVecs, Finset.mem_image, Finset.mem_filter]
      exact ⟨p, ⟨hpF, hp_ne, hp_deg_eq⟩, rfl⟩
    have hcard_le : (leadVecs G k₀).card ≤ ((leadVecs F k₀).erase (coeffTuple q k₀)).card := by
      rw [← Finset.card_image_of_injective (leadVecs G k₀) (add_left_injective (coeffTuple q k₀))]
      exact Finset.card_le_card hsub
    exact lt_of_le_of_lt hcard_le (Finset.card_erase_lt_of_mem hq_mem)
  · intro k hk
    rw [polyWeight_count_eq_card_leadVecs, polyWeight_count_eq_card_leadVecs]
    refine Finset.card_le_card fun v hv ↦ ?_
    simp only [leadVecs, Finset.mem_image, Finset.mem_filter] at hv ⊢
    rcases hv with ⟨g, ⟨hgG, -, hg_deg⟩, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hgG).2 with ⟨⟨p, s⟩, hps, rfl⟩
    have hpF : p ∈ F := (Finset.mem_product.mp hps).1
    have hp_ne : p ≠ 0 := (hF p hpF).1
    rcases lt_or_eq_of_le (hq_min p hpF) with hlt | heq
    · have ⟨hdeg, hcoeff⟩ := shiftSub_of_gt s hlt hp_ne
      dsimp only at hg_deg
      have hp_deg : tupleNatDeg p = k := hdeg.symm.trans hg_deg
      refine ⟨p, ⟨hpF, hp_ne, hp_deg⟩, ?_⟩
      rw [← hp_deg, ← hcoeff, hp_deg]
    · have hle := (shiftSub_of_eq s hq_pos heq.symm).1; dsimp only at hg_deg; omega

private lemma finite_intBox (ℓ R : ℕ) :
    Finite {u : Fin ℓ → ℤ // ∀ j, |u j| ≤ (R : ℤ)} :=
  Finite.of_injective (f := fun u (j : Fin ℓ) ↦
    (⟨u.1 j, Finset.mem_Icc.mpr (abs_le.mp (u.2 j))⟩ : Finset.Icc (-(R : ℤ)) (R : ℤ)))
    fun _ _ huv ↦ Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun huv j))

private lemma fin_snoc_injective {α : Type*} {t : ℕ} {f : Fin t → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ i, f i ≠ x) :
    Function.Injective (Fin.snoc f x) := by
  intro k₁ k₂
  refine Fin.lastCases ?_ ?_ k₁ <;> refine Fin.lastCases ?_ ?_ k₂
  · intro _; rfl
  · intro i h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (hx i)
  · intro i h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h (hx i)
  · intro i₁ i₂ h; simp only [Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (hf h)

private lemma ip_color_focusing_induction.{u} {ℓ : ℕ} (v : ℕ → ℤ)
    {F : Finset (Fin ℓ → Polynomial ℤ)} (hF : ∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p)
    {q : Fin ℓ → Polynomial ℤ} (hqF : q ∈ F)
    (hq_min : ∀ p ∈ F, tupleNatDeg q ≤ tupleNatDeg p)
    {κ : Type u} [Finite κ]
    (hIH : ∀ (G : Finset (Fin ℓ → Polynomial ℤ)),
      Multiset.IsDershowitzMannaLT (polyWeight G) (polyWeight F) →
      (∀ g ∈ G, g ≠ 0 ∧ IsZeroConst g) →
      ∀ (κ' : Type u) [Finite κ'] (M : ℕ),
        ∃ B M' : ℕ, M ≤ M' ∧ ∀ C : (Fin ℓ → ℤ) → κ',
          ∃ (a : Fin ℓ → ℤ) (W : Finset ℕ) (col : κ'),
            (∀ j, |a j| ≤ (B : ℤ)) ∧ W.Nonempty ∧ W ⊆ Finset.Ico M M' ∧
            C a = col ∧ ∀ g ∈ G, C (a + evalTuple g (∑ r ∈ W, v r)) = col)
    (M t : ℕ) :
    ∃ B M' : ℕ, M ≤ M' ∧ ∀ c : (Fin ℓ → ℤ) → κ,
      (∃ (a : Fin ℓ → ℤ) (W : Finset ℕ) (col : κ),
        (∀ j, |a j| ≤ (B : ℤ)) ∧ W.Nonempty ∧ W ⊆ Finset.Ico M M' ∧
        c a = col ∧ ∀ p ∈ F, c (a + evalTuple p (∑ r ∈ W, v r)) = col) ∨
      (∃ (a : Fin ℓ → ℤ) (W : Fin t → Finset ℕ) (cols : Fin t → κ),
        (∀ j, |a j| ≤ (B : ℤ)) ∧ (∀ i, (W i).Nonempty ∧ W i ⊆ Finset.Ico M M') ∧
        Function.Injective cols ∧
        ∀ i, ∀ p ∈ F, c (a + evalTuple p (∑ r ∈ W i, v r)) = cols i) := by
  classical
  induction t with
  | zero =>
    refine ⟨0, M, le_rfl, fun _ ↦ Or.inr ⟨0, Fin.elim0, Fin.elim0,
      fun _ ↦ by simp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  | succ t ih =>
    obtain ⟨B_t, M_t, hM_t, hFocus_t⟩ := ih
    let S_t : Finset ℤ := (Finset.Ico M M_t).powerset.image (fun W ↦ ∑ r ∈ W, v r)
    let R_t : ℕ :=
      (F ×ˢ S_t).sup (fun ps ↦ Finset.univ.sup (fun j ↦ ((ps.1 j).eval ps.2).natAbs))
    have hR_t : ∀ p ∈ F, ∀ z ∈ S_t, ∀ j, |(p j).eval z| ≤ (R_t : ℤ) := fun p hp z hz j ↦ by
      have h1 : ((p j).eval z).natAbs ≤ R_t :=
        le_trans (Finset.le_sup (f := fun i ↦ ((p i).eval z).natAbs) (Finset.mem_univ j))
          (Finset.le_sup (b := (p, z)) (f := fun ps : (Fin ℓ → Polynomial ℤ) × ℤ ↦
            Finset.univ.sup (fun i ↦ ((ps.1 i).eval ps.2).natAbs))
            (Finset.mem_product.mpr ⟨hp, hz⟩))
      simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr h1
    let G_t : Finset (Fin ℓ → Polynomial ℤ) :=
      ((F ×ˢ S_t).image (fun ps ↦ shiftSub q ps.1 ps.2)).erase 0
    have hG_zero : ∀ g ∈ G_t, g ≠ 0 ∧ IsZeroConst g := fun g hg ↦ by
      refine ⟨(Finset.mem_erase.mp hg).1, fun j ↦ ?_⟩
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hg).2 with ⟨⟨p, s⟩, -, rfl⟩
      simp [shiftSub, shiftPoly, Polynomial.eval_comp, (hF q hqF).2 j]
    let Box := {u : Fin ℓ → ℤ // ∀ j, |u j| ≤ ((B_t + R_t : ℕ) : ℤ)}
    have hBox_fin : Finite Box := finite_intBox ℓ (B_t + R_t)
    have hPal_fin : Finite (Box → κ) := Pi.finite
    obtain ⟨B_G, M_G, hM_G, hG_ramsey⟩ :=
      hIH G_t (polyWeight_shiftSub_lt hF hqF hq_min S_t) hG_zero (Box → κ) M_t
    let Q_max : ℕ :=
      (Finset.Ico M_t M_G).powerset.sup
        (fun W ↦ Finset.univ.sup (fun j ↦ ((q j).eval (∑ r ∈ W, v r)).natAbs))
    have hQ_max : ∀ W ⊆ Finset.Ico M_t M_G, ∀ j, |(q j).eval (∑ r ∈ W, v r)| ≤ (Q_max : ℤ) :=
      fun W hW j ↦ by
        have h1 : ((q j).eval (∑ r ∈ W, v r)).natAbs ≤ Q_max :=
          le_trans (Finset.le_sup (f := fun i ↦ ((q i).eval (∑ r ∈ W, v r)).natAbs)
            (Finset.mem_univ j))
            (Finset.le_sup (b := W) (f := fun U : Finset ℕ ↦
              Finset.univ.sup (fun i ↦ ((q i).eval (∑ r ∈ U, v r)).natAbs))
              (Finset.mem_powerset.mpr hW))
        simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr h1
    refine ⟨B_G + B_t + Q_max, M_G, le_trans hM_t hM_G, fun c ↦ ?_⟩
    obtain ⟨b, Y, colC, hb, hY_ne, hY_sub, hCb, hCg⟩ :=
      hG_ramsey (fun x (u : Box) ↦ c (x + u.1))
    set y : ℤ := ∑ r ∈ Y, v r
    have hShiftEq : ∀ p ∈ F, ∀ z ∈ S_t, ∀ u : Box,
        c (b + evalTuple (shiftSub q p z) y + u.1) = c (b + u.1) := by
      intro p hp z hz u
      by_cases h0 : shiftSub q p z = 0
      · have hev : evalTuple (shiftSub q p z) y = 0 := by funext j; simp [evalTuple, h0]
        rw [hev, add_zero]
      · have hmem : shiftSub q p z ∈ G_t :=
          Finset.mem_erase.mpr
            ⟨h0, Finset.mem_image.mpr ⟨⟨p, z⟩, Finset.mem_product.mpr ⟨hp, hz⟩, rfl⟩⟩
        exact congrFun ((hCg _ hmem).trans hCb.symm) u
    have hIco_L : Finset.Ico M M_t ⊆ Finset.Ico M M_G := fun r hr ↦ by
      rw [Finset.mem_Ico] at hr ⊢; exact ⟨hr.1, lt_of_lt_of_le hr.2 hM_G⟩
    have hIco_R : Finset.Ico M_t M_G ⊆ Finset.Ico M M_G := fun r hr ↦ by
      rw [Finset.mem_Ico] at hr ⊢; exact ⟨le_trans hM_t hr.1, hr.2⟩
    rcases hFocus_t (fun x ↦ c (b + x)) with
      ⟨a', W, col, ha', hW_ne, hW_sub, hca', hcp⟩ |
      ⟨a', W, cols, ha', hW, hcols_inj, hcs⟩
    · refine Or.inl ⟨b + a', W, col,
        fun j ↦ le_trans (abs_add_le _ _) (by have := hb j; have := ha' j; omega),
        hW_ne, hW_sub.trans hIco_L, hca', fun p hp ↦ by simpa [add_assoc] using hcp p hp⟩
    · by_cases hhit : ∃ i : Fin t, cols i = c (b + a')
      · obtain ⟨i, hi⟩ := hhit
        refine Or.inl ⟨b + a', W i, c (b + a'),
          fun j ↦ le_trans (abs_add_le _ _) (by have := hb j; have := ha' j; omega),
          (hW i).1, (hW i).2.trans hIco_L, rfl,
          fun p hp ↦ by simpa [add_assoc, hi] using hcs i p hp⟩
      · push Not at hhit
        have h0_mem : (0 : ℤ) ∈ S_t :=
          Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset _, by simp⟩
        let a_new : Fin ℓ → ℤ := b + a' - evalTuple q y
        let W_new : Fin (t + 1) → Finset ℕ := Fin.snoc (fun i ↦ Y ∪ W i) Y
        let cols_new : Fin (t + 1) → κ := Fin.snoc cols (c (b + a'))
        refine Or.inr ⟨a_new, W_new, cols_new, fun j ↦ ?_, ?_,
          fin_snoc_injective hcols_inj hhit, ?_⟩
        · have h1 := hb j; have h2 := ha' j
          have h3 : |evalTuple q y j| ≤ (Q_max : ℤ) := hQ_max Y hY_sub j
          exact le_trans (abs_sub _ _)
            (le_trans (add_le_add_left (abs_add_le _ _) _) (by omega))
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · simp only [W_new, Fin.snoc_last]; exact ⟨hY_ne, hY_sub.trans hIco_R⟩
          · intro i; simp only [W_new, Fin.snoc_castSucc]
            exact ⟨hY_ne.inl, Finset.union_subset (hY_sub.trans hIco_R) ((hW i).2.trans hIco_L)⟩
        · intro k p hp
          refine Fin.lastCases ?_ ?_ k
          · simp only [W_new, cols_new, Fin.snoc_last]
            have hu : ∀ j, |a' j| ≤ ((B_t + R_t : ℕ) : ℤ) := fun j ↦ by have := ha' j; omega
            have hpt : a_new + evalTuple p y = b + evalTuple (shiftSub q p 0) y + a' := by
              funext j; have hp0 := (hF p hp).2 j
              simp only [a_new, Pi.add_apply, Pi.sub_apply, evalTuple, shiftSub, shiftPoly,
                Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
                Polynomial.eval_X, Polynomial.eval_C, add_zero, hp0, sub_zero]
              omega
            rw [hpt]; exact hShiftEq p hp 0 h0_mem ⟨a', hu⟩
          · intro i; simp only [W_new, cols_new, Fin.snoc_castSucc]
            have hsi_mem : (∑ r ∈ W i, v r) ∈ S_t :=
              Finset.mem_image.mpr ⟨W i, Finset.mem_powerset.mpr (hW i).2, rfl⟩
            have hdisj : Disjoint Y (W i) := Finset.disjoint_left.mpr fun r hrY hrW ↦ by
              have := (Finset.mem_Ico.mp (hY_sub hrY)).1
              have := (Finset.mem_Ico.mp ((hW i).2 hrW)).2; omega
            have hsum_union : ∑ r ∈ Y ∪ W i, v r = y + ∑ r ∈ W i, v r := Finset.sum_union hdisj
            have hu : ∀ j, |(a' + evalTuple p (∑ r ∈ W i, v r)) j| ≤ ((B_t + R_t : ℕ) : ℤ) :=
              fun j ↦ by
                have h3 : |evalTuple p (∑ r ∈ W i, v r) j| ≤ (R_t : ℤ) :=
                  hR_t p hp _ hsi_mem j
                exact le_trans (abs_add_le _ _) (by have := ha' j; omega)
            have hpt : a_new + evalTuple p (∑ r ∈ Y ∪ W i, v r) =
                b + evalTuple (shiftSub q p (∑ r ∈ W i, v r)) y +
                  (a' + evalTuple p (∑ r ∈ W i, v r)) := by
              funext j
              simp only [a_new, Pi.add_apply, Pi.sub_apply, hsum_union, evalTuple, shiftSub,
                shiftPoly, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
                Polynomial.eval_X, Polynomial.eval_C]
              omega
            rw [hpt, hShiftEq p hp _ hsi_mem ⟨a' + evalTuple p (∑ r ∈ W i, v r), hu⟩]
            exact hcs i p hp

private lemma exists_mono_poly_subsetSum_pi_nonzero.{u} {ℓ : ℕ}
    (F : Finset (Fin ℓ → Polynomial ℤ)) (hF : ∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p)
    (v : ℕ → ℤ) (κ : Type u) [Finite κ] (c : (Fin ℓ → ℤ) → κ) :
    ∃ (u : Fin ℓ → ℤ) (W : Finset ℕ) (col : κ),
      W.Nonempty ∧ c u = col ∧
      ∀ p ∈ F, c (fun j ↦ u j + (p j).eval (∑ r ∈ W, v r)) = col := by
  classical
  let P : Multiset ℕ → Prop := fun w ↦
    ∀ (F : Finset (Fin ℓ → Polynomial ℤ)),
      polyWeight F = w → (∀ p ∈ F, p ≠ 0 ∧ IsZeroConst p) →
      ∀ (κ' : Type u) [Finite κ'] (M : ℕ),
        ∃ B M' : ℕ, M ≤ M' ∧ ∀ c' : (Fin ℓ → ℤ) → κ',
          ∃ (a : Fin ℓ → ℤ) (W : Finset ℕ) (col : κ'),
            (∀ j, |a j| ≤ (B : ℤ)) ∧ W.Nonempty ∧ W ⊆ Finset.Ico M M' ∧
            c' a = col ∧ ∀ p ∈ F, c' (a + evalTuple p (∑ r ∈ W, v r)) = col
  have hmain : ∀ w, P w := fun w ↦
    Multiset.wellFounded_isDershowitzMannaLT.induction (C := P) w fun w ih F hw hF κ' _ M ↦ by
      rcases F.eq_empty_or_nonempty with rfl | hne
      · refine ⟨0, M + 1, Nat.le_succ M, fun c' ↦
          ⟨0, {M}, c' 0, fun _ ↦ by simp, Finset.singleton_nonempty M, ?_, rfl,
            fun _ hp ↦ absurd hp (Finset.notMem_empty _)⟩⟩
        intro r hr; simp only [Finset.mem_singleton] at hr; rw [hr, Finset.mem_Ico]
        exact ⟨le_rfl, Nat.lt_succ_self M⟩
      · obtain ⟨q, hqF, hq_min⟩ := Finset.exists_min_image F tupleNatDeg hne
        let instFintype : Fintype κ' := Fintype.ofFinite κ'
        obtain ⟨B, M', hMM', hFocus⟩ :=
          ip_color_focusing_induction v (κ := κ') hF hqF hq_min
            (fun G hG_lt hG_zero κ'' _ M₀ ↦ ih (polyWeight G) (hw ▸ hG_lt) G rfl hG_zero κ'' M₀)
            M (Fintype.card κ' + 1)
        refine ⟨B, M', hMM', fun c' ↦ ?_⟩
        rcases hFocus c' with hWin | ⟨_, _, cols, _, _, hcols_inj, _⟩
        · exact hWin
        · have hle := Fintype.card_le_of_injective cols hcols_inj
          rw [Fintype.card_fin] at hle; omega
  obtain ⟨_, _, _, hres⟩ := hmain (polyWeight F) F rfl hF κ 0
  obtain ⟨u, W, col, _, hW_ne, _, hcu, hcp⟩ := hres c
  exact ⟨u, W, col, hW_ne, hcu, hcp⟩

/-- **IP Bergelson--Leibman polynomial subset-sum Ramsey theorem**: for every finite color type
`κ`, finite coordinate type `ι`, finite family `F` of zero-constant integer polynomial tuples
`ι → ℤ[X]`, sequence `v : ℕ → ℤ`, and coloring `c : (ι → ℤ) → κ`, there exist a basepoint
`u : ι → ℤ`, a nonempty finite index set `W : Finset ℕ`, and a color `col : κ` such that `c u = col`
and `c (fun i ↦ u i + (p i).eval (∑ r ∈ W, v r)) = col` for all `p ∈ F`. -/
theorem exists_mono_poly_subsetSum {κ ι : Type*} [Finite κ] [Finite ι]
    (F : Finset (ι → Polynomial ℤ)) (hF : ∀ p ∈ F, ∀ i, (p i).eval 0 = 0)
    (v : ℕ → ℤ) (c : (ι → ℤ) → κ) :
    ∃ (u : ι → ℤ) (W : Finset ℕ) (col : κ),
      W.Nonempty ∧ c u = col ∧
      ∀ p ∈ F, c (fun i ↦ u i + (p i).eval (∑ r ∈ W, v r)) = col := by
  classical
  let instFintype : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let F' : Finset (Fin (Fintype.card ι) → Polynomial ℤ) :=
    (F.image (fun p ↦ p ∘ e.symm)).erase 0
  have hF' : ∀ q ∈ F', q ≠ 0 ∧ IsZeroConst q := fun q hq ↦ by
    refine ⟨(Finset.mem_erase.mp hq).1, fun j ↦ ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hq).2 with ⟨p, hp, rfl⟩
    exact hF p hp (e.symm j)
  obtain ⟨a, W, col, hW_ne, hca, hcp⟩ :=
    exists_mono_poly_subsetSum_pi_nonzero F' hF' v κ (fun x ↦ c (fun i ↦ x (e i)))
  refine ⟨fun i ↦ a (e i), W, col, hW_ne, hca, fun p hp ↦ ?_⟩
  by_cases hp0 : p ∘ e.symm = 0
  · have hp_zero : ∀ i, p i = 0 := fun i ↦ by
      have := congrFun hp0 (e i); simpa using this
    simpa [hp_zero] using hca
  · have hmem : p ∘ e.symm ∈ F' :=
      Finset.mem_erase.mpr ⟨hp0, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    simpa [Function.comp_apply, e.symm_apply_apply] using hcp (p ∘ e.symm) hmem

/-- A rational polynomial `p : ℚ[X]` is *integer-valued* if `p(n) ∈ ℤ` for every `n : ℤ`. -/
@[expose] def IsIntegralPoly (p : Polynomial ℚ) : Prop :=
  ∀ n : ℤ, ∃ m : ℤ, p.eval (n : ℚ) = (m : ℚ)

/-- Unfolding characterization of `Combinatorics.IsIntegralPoly`. -/
theorem isIntegralPoly_def {p : Polynomial ℚ} :
    IsIntegralPoly p ↔ ∀ n : ℤ, ∃ m : ℤ, p.eval (n : ℚ) = (m : ℚ) :=
  Iff.rfl

/-- The zero polynomial is integer-valued. -/
theorem IsIntegralPoly.zero : IsIntegralPoly 0 :=
  fun _ ↦ ⟨0, by simp⟩

/-- The sum of two integer-valued rational polynomials is integer-valued. -/
theorem IsIntegralPoly.add {p q : Polynomial ℚ} (hp : IsIntegralPoly p) (hq : IsIntegralPoly q) :
    IsIntegralPoly (p + q) := by
  intro n; obtain ⟨a, ha⟩ := hp n; obtain ⟨b, hb⟩ := hq n; exact ⟨a + b, by simp [ha, hb]⟩

/-- The difference of two integer-valued rational polynomials is integer-valued. -/
theorem IsIntegralPoly.sub {p q : Polynomial ℚ} (hp : IsIntegralPoly p) (hq : IsIntegralPoly q) :
    IsIntegralPoly (p - q) := by
  intro n; obtain ⟨a, ha⟩ := hp n; obtain ⟨b, hb⟩ := hq n; exact ⟨a - b, by simp [ha, hb]⟩

/-- Integer evaluation `integralPolyEval p n : ℤ` of a rational polynomial `p : ℚ[X]` at `n : ℤ`,
defined as the numerator of `p.eval (n : ℚ)`. -/
@[expose] noncomputable def integralPolyEval (p : Polynomial ℚ) (n : ℤ) : ℤ :=
  (p.eval (n : ℚ)).num

/-- Unfolding characterization of `Combinatorics.integralPolyEval`. -/
theorem integralPolyEval_def (p : Polynomial ℚ) (n : ℤ) :
    integralPolyEval p n = (p.eval (n : ℚ)).num :=
  rfl

/-- Casting `integralPolyEval p n` back to `ℚ` recovers `p.eval (n : ℚ)` when `p` is
integer-valued. -/
@[simp]
theorem intCast_integralPolyEval {p : Polynomial ℚ} (hp : IsIntegralPoly p) (n : ℤ) :
    (integralPolyEval p n : ℚ) = p.eval (n : ℚ) := by
  obtain ⟨m, hm⟩ := hp n; simp [integralPolyEval, hm]

/-- Integer evaluation of the zero polynomial is `0`. -/
@[simp]
theorem integralPolyEval_zero (n : ℤ) : integralPolyEval 0 n = 0 := by
  simp [integralPolyEval]

/-- Integer evaluation distributes over sums of integer-valued rational polynomials. -/
@[simp]
theorem integralPolyEval_add {p q : Polynomial ℚ} (hp : IsIntegralPoly p)
    (hq : IsIntegralPoly q) (n : ℤ) :
    integralPolyEval (p + q) n = integralPolyEval p n + integralPolyEval q n := by
  apply Int.cast_injective (α := ℚ)
  rw [intCast_integralPolyEval (hp.add hq), Int.cast_add, intCast_integralPolyEval hp,
    intCast_integralPolyEval hq, Polynomial.eval_add]

/-- Integer evaluation distributes over differences of integer-valued rational polynomials. -/
@[simp]
theorem integralPolyEval_sub {p q : Polynomial ℚ} (hp : IsIntegralPoly p)
    (hq : IsIntegralPoly q) (n : ℤ) :
    integralPolyEval (p - q) n = integralPolyEval p n - integralPolyEval q n := by
  apply Int.cast_injective (α := ℚ)
  rw [intCast_integralPolyEval (hp.sub hq), Int.cast_sub, intCast_integralPolyEval hp,
    intCast_integralPolyEval hq, Polynomial.eval_sub]

/-- Integer evaluation commutes with polynomial translation `X + C s`. -/
theorem integralPolyEval_comp_add (p : Polynomial ℚ) (s x : ℤ) :
    integralPolyEval (p.comp (Polynomial.X + Polynomial.C (s : ℚ))) x =
      integralPolyEval p (x + s) := by
  simp [integralPolyEval, Polynomial.eval_comp]

private lemma exists_denom_clear_poly {d k : ℕ} (p : Fin k → Fin d → Polynomial ℚ)
    (hp_int : ∀ i j, IsIntegralPoly (p i j)) (hp_zero : ∀ i j, (p i j).eval 0 = 0) :
    ∃ (D : ℕ) (q : Fin k → Fin d → Polynomial ℤ), 0 < D ∧
      (∀ i j, (q i j).eval 0 = 0) ∧
      ∀ i j (y : ℤ), (q i j).eval y = (D : ℤ) * integralPolyEval (p i j) y := by
  let D : ℕ := ∏ i : Fin k, ∏ j : Fin d, ∏ m ∈ (p i j).support, ((p i j).coeff m).den
  have hD_pos : 0 < D := by
    refine Nat.pos_of_ne_zero ?_
    simp only [D, ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists]
    intro i j m ⟨_, h0⟩
    exact Rat.den_nz _ h0
  have hden_dvd : ∀ i j m, ((p i j).coeff m).den ∣ D := by
    intro i j m
    by_cases hm : m ∈ (p i j).support
    · have h1 : ((p i j).coeff m).den ∣ ∏ m' ∈ (p i j).support, ((p i j).coeff m').den :=
        Finset.dvd_prod_of_mem _ hm
      have h2 : (∏ m' ∈ (p i j).support, ((p i j).coeff m').den) ∣
          ∏ j' : Fin d, ∏ m' ∈ (p i j').support, ((p i j').coeff m').den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have h3 : (∏ j' : Fin d, ∏ m' ∈ (p i j').support, ((p i j').coeff m').den) ∣ D :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      exact dvd_trans h1 (dvd_trans h2 h3)
    · rw [Polynomial.notMem_support_iff.mp hm]; simp
  let q : Fin k → Fin d → Polynomial ℤ := fun i j ↦
    ∑ m ∈ (p i j).support, Polynomial.monomial m (((D : ℚ) * (p i j).coeff m).num)
  have heval_sum_monomial : ∀ (s : Finset ℕ) (f : ℕ → ℤ) (y : ℤ),
      (∑ m ∈ s, Polynomial.monomial m (f m)).eval y = ∑ m ∈ s, f m * y ^ m := by
    intro s f y; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm, Polynomial.eval_add,
        Polynomial.eval_monomial, ih]
  have hq_cast : ∀ i j (y : ℤ), (((q i j).eval y : ℤ) : ℚ) = (D : ℚ) * (p i j).eval (y : ℚ) := by
    intro i j y
    rw [heval_sum_monomial, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    obtain ⟨c, hc⟩ := hden_dvd i j m
    set r : ℚ := (p i j).coeff m
    have hD_eq : (D : ℚ) = (c : ℚ) * (r.den : ℚ) := by
      rw [← Nat.cast_mul, mul_comm, ← hc]
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz r)
    have hr_mul : (r.den : ℚ) * r = (r.num : ℚ) := by
      have hdiv : (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) = (r.num : ℚ) :=
        mul_div_cancel₀ _ hden_ne
      calc (r.den : ℚ) * r = (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by
            congr 1; exact (Rat.num_div_den r).symm
        _ = (r.num : ℚ) := hdiv
    have hrat : (D : ℚ) * r = ((c : ℤ) * r.num : ℚ) := by
      calc (D : ℚ) * r = (c : ℚ) * ((r.den : ℚ) * r) := by rw [hD_eq]; ring
        _ = (c : ℚ) * (r.num : ℚ) := by rw [hr_mul]
        _ = ((c : ℤ) * r.num : ℚ) := by push_cast; ring
    have hnum : (((D : ℚ) * r).num : ℚ) = (D : ℚ) * r := by
      rw [hrat, ← Int.cast_mul, Rat.num_intCast]
    rw [hnum]; ring
  refine ⟨D, q, hD_pos, ?_, ?_⟩
  · intro i j
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, hq_cast, Int.cast_zero, hp_zero i j, mul_zero]
  · intro i j y
    apply Int.cast_injective (α := ℚ)
    rw [hq_cast, Int.cast_mul, Int.cast_natCast, intCast_integralPolyEval (hp_int i j) y]

private lemma homeomorph_list_prod_add {X : Type*} [TopologicalSpace X] :
    ∀ {d : ℕ} (T : Fin d → (X ≃ₜ X)),
      (∀ i j, Commute (T i) (T j)) → ∀ (u m : Fin d → ℤ),
      (List.ofFn (fun j : Fin d ↦ T j ^ (u j + m j))).prod =
        (List.ofFn (fun j : Fin d ↦ T j ^ u j)).prod *
          (List.ofFn (fun j : Fin d ↦ T j ^ m j)).prod
  | 0, _, _, _, _ => by simp
  | d + 1, T, hcomm, u, m => by
    simp only [List.ofFn_succ, List.prod_cons]
    rw [homeomorph_list_prod_add (fun j : Fin d ↦ T j.succ)
      (fun i j ↦ hcomm i.succ j.succ) (fun j ↦ u j.succ) (fun j ↦ m j.succ), zpow_add]
    have hcomm_prod : Commute (T 0 ^ m 0)
        (List.ofFn (fun j : Fin d ↦ T j.succ ^ u j.succ)).prod := by
      refine Commute.list_prod_right _ _ fun g hg ↦ ?_
      rcases List.mem_ofFn.mp hg with ⟨j, rfl⟩
      exact (hcomm 0 j.succ).zpow_zpow (m 0) (u j.succ)
    calc (T 0 ^ u 0 * T 0 ^ m 0) *
          ((List.ofFn (fun j : Fin d ↦ T j.succ ^ u j.succ)).prod *
            (List.ofFn (fun j : Fin d ↦ T j.succ ^ m j.succ)).prod)
        = T 0 ^ u 0 * (T 0 ^ m 0 *
            (List.ofFn (fun j : Fin d ↦ T j.succ ^ u j.succ)).prod) *
          (List.ofFn (fun j : Fin d ↦ T j.succ ^ m j.succ)).prod := by simp only [mul_assoc]
      _ = T 0 ^ u 0 * ((List.ofFn (fun j : Fin d ↦ T j.succ ^ u j.succ)).prod *
            T 0 ^ m 0) *
          (List.ofFn (fun j : Fin d ↦ T j.succ ^ m j.succ)).prod := by rw [hcomm_prod.eq]
      _ = (T 0 ^ u 0 * (List.ofFn (fun j : Fin d ↦ T j.succ ^ u j.succ)).prod) *
          (T 0 ^ m 0 * (List.ofFn (fun j : Fin d ↦ T j.succ ^ m j.succ)).prod) := by
          simp only [mul_assoc]

/-- **IP-dual multiple polynomial recurrence for commuting homeomorphisms**: for every compact
metric space `X`, commuting family `T : Fin d → (X ≃ₜ X)`, finite family
`p : Fin k → Fin d → ℚ[X]` of integer-valued rational polynomials with zero constant term,
tolerance `ε > 0`, and sequence `seq : ℕ → ℤ`, the return-time set belongs to `ipDualFamily seq`.
-/
theorem mem_ipDualFamily_multiple_poly_recurrence {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {d k : ℕ} (T : Fin d → (X ≃ₜ X)) (hcomm : ∀ i j, Commute (T i) (T j))
    (p : Fin k → Fin d → Polynomial ℚ) (hp_int : ∀ i j, IsIntegralPoly (p i j))
    (hp_zero : ∀ i j, (p i j).eval 0 = 0) {ε : ℝ} (hε : 0 < ε) (seq : ℕ → ℤ) :
    {n : ℤ | ∃ x : X, ∀ i : Fin k,
      dist ((List.ofFn (fun j : Fin d ↦ T j ^ integralPolyEval (p i j) n)).prod x) x < ε} ∈
      ipDualFamily seq := by
  classical
  rw [mem_ipDualFamily_iff]
  intro R
  obtain ⟨sSet, hs_fin, hs_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded (ε / 2) (half_pos hε)
  let s : Finset X := hs_fin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty X›
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ y₀))
    exact ⟨z, hs_fin.mem_toFinset.mpr hz⟩
  let z₀ : s := ⟨hs_ne.choose, hs_ne.choose_spec⟩
  let colX : X → s := fun y ↦
    if h : ∃ z ∈ s, dist y z < ε / 2 then ⟨h.choose, h.choose_spec.1⟩ else z₀
  have hcolX_dist : ∀ y : X, dist y (colX y).1 < ε / 2 := by
    intro y
    have hex : ∃ z ∈ s, dist y z < ε / 2 := by
      obtain ⟨z, hz, hy⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ y))
      exact ⟨z, hs_fin.mem_toFinset.mpr hz, by simpa [Metric.mem_ball] using hy⟩
    simp only [colX, hex, ↓reduceDIte]
    exact hex.choose_spec.2
  obtain ⟨D, q, hD_pos, hq_zero, hq_eval⟩ := exists_denom_clear_poly p hp_int hp_zero
  let F : Finset (Fin d → Polynomial ℤ) := Finset.univ.image (fun i : Fin k ↦ q i)
  have hF : ∀ g ∈ F, ∀ j, (g j).eval 0 = 0 := fun g hg j ↦ by
    rcases Finset.mem_image.mp hg with ⟨i, -, rfl⟩; exact hq_zero i j
  let v : ℕ → ℤ := fun r ↦ ipSeqSum seq (R.seq r)
  let x₀ : X := Classical.arbitrary X
  let act : (Fin d → ℤ) → (X ≃ₜ X) := fun w ↦ (List.ofFn (fun j : Fin d ↦ T j ^ w j)).prod
  let c : (Fin d → ℤ) → s := fun u ↦ colX (act (fun j ↦ u j / (D : ℤ)) x₀)
  obtain ⟨u, W, col, hW_ne, hcu, hcp⟩ := exists_mono_poly_subsetSum F hF v c
  let α : Finset ℕ := W.biUnion R.seq
  have hv_sum : ∑ r ∈ W, v r = ipSeqSum seq α := by
    simp only [v, ipSeqSum, α]
    exact (Finset.sum_biUnion
      (fun i _ j _ hij ↦ ipRing_pairwiseDisjoint R trivial trivial hij)).symm
  let x : X := act (fun j ↦ u j / (D : ℤ)) x₀
  refine ⟨α, ⟨W, hW_ne, rfl⟩, x, fun i ↦ ?_⟩
  let m : Fin d → ℤ := fun j ↦ integralPolyEval (p i j) (ipSeqSum seq α)
  have hmemF : q i ∈ F := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hshift : (fun j ↦ (u j + (q i j).eval (∑ r ∈ W, v r)) / (D : ℤ)) =
      (fun j ↦ u j / (D : ℤ) + m j) := by
    funext j; rw [hv_sum, hq_eval i j (ipSeqSum seq α), mul_comm]
    exact Int.add_mul_ediv_right (u j) (m j) (by omega)
  have hcol_eq : colX (act m x) = colX x := by
    have hact : act m x = act (fun j ↦ u j / (D : ℤ) + m j) x₀ := by
      have hcomm_vec : (fun j ↦ m j + u j / (D : ℤ)) = (fun j ↦ u j / (D : ℤ) + m j) := by
        funext j; ring
      calc act m x = (act m * act (fun j ↦ u j / (D : ℤ))) x₀ := rfl
        _ = act (fun j ↦ m j + u j / (D : ℤ)) x₀ := by rw [← homeomorph_list_prod_add T hcomm]
        _ = act (fun j ↦ u j / (D : ℤ) + m j) x₀ := by rw [hcomm_vec]
    have hc_step := hcp (q i) hmemF
    simp only [c, hshift] at hc_step
    rw [hact]
    exact hc_step.trans hcu.symm
  calc dist (act m x) x
      ≤ dist (act m x) (colX (act m x)).1 + dist x (colX (act m x)).1 := dist_triangle_right _ _ _
    _ = dist (act m x) (colX (act m x)).1 + dist x (colX x).1 := by rw [hcol_eq]
    _ < ε / 2 + ε / 2 := add_lt_add (hcolX_dist (act m x)) (hcolX_dist x)
    _ = ε := add_halves ε

/-- **Topological IP* multiple polynomial recurrence theorem (Bergelson--Leibman)**: for every
compact metric space `X`, commuting homeomorphisms `T : Fin d → (X ≃ₜ X)`, integer-valued rational
polynomials `p : Fin k → Fin d → ℚ[X]` with `(p i j).eval 0 = 0`, and `ε > 0`, the set of
simultaneous polynomial recurrence times `n : ℤ` is an IP* set. -/
theorem ipStar_multiple_poly_recurrence {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {d k : ℕ} (T : Fin d → (X ≃ₜ X)) (hcomm : ∀ i j, Commute (T i) (T j))
    (p : Fin k → Fin d → Polynomial ℚ) (hp_int : ∀ i j, IsIntegralPoly (p i j))
    (hp_zero : ∀ i j, (p i j).eval 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    IsIPStarSet {n : ℤ | ∃ x : X, ∀ i : Fin k,
      dist ((List.ofFn (fun j : Fin d ↦ T j ^ integralPolyEval (p i j) n)).prod x) x < ε} :=
  isIPStarSet_of_forall_mem_ipDualFamily
    (mem_ipDualFamily_multiple_poly_recurrence T hcomm p hp_int hp_zero hε)

/-- **Sharpness of the zero-constant-term hypothesis**: dropping `(p i j).eval 0 = 0` fails for
the constant polynomial `p(X) = 1` acting by negation on `Bool` (equipped with the discrete
`0`-`1` metric) at `ε = 1`. -/
theorem not_isIPStarSet_const_one_recurrence :
    ∃ (X : Type) (instM : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X)
      (T : Fin 1 → (X ≃ₜ X)) (p : Fin 1 → Fin 1 → Polynomial ℚ),
      (∀ i j, Commute (T i) (T j)) ∧ (∀ i j, IsIntegralPoly (p i j)) ∧
      ¬ IsIPStarSet {n : ℤ | ∃ x : X, ∀ i : Fin 1,
        @dist X instM.toDist
          ((List.ofFn (fun j : Fin 1 ↦ T j ^ integralPolyEval (p i j) n)).prod x) x < 1} := by
  let instM : MetricSpace Bool :=
    { dist := fun a b ↦ if a = b then 0 else 1
      dist_self := fun a ↦ by simp
      dist_comm := fun a b ↦ by cases a <;> cases b <;> rfl
      dist_triangle := fun a b c ↦ by cases a <;> cases b <;> cases c <;> simp
      eq_of_dist_eq_zero := fun {a b} h ↦ by cases a <;> cases b <;> simp at h <;> rfl
      edist_dist := fun a b ↦ by cases a <;> cases b <;> simp [ENNReal.ofReal_one] }
  let swap : Bool ≃ Bool :=
    { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  let hdisc : @DiscreteTopology Bool instM.toUniformSpace.toTopologicalSpace :=
    (@discreteTopology_iff_isOpen_singleton Bool instM.toUniformSpace.toTopologicalSpace).mpr
      fun a ↦ (@Metric.isOpen_iff Bool instM.toPseudoMetricSpace {a}).mpr fun x hx ↦
        ⟨1, zero_lt_one, fun y hy ↦ by
          simp only [Set.mem_singleton_iff] at hx; subst hx
          change (if y = x then (0 : ℝ) else 1) < 1 at hy
          cases x <;> cases y <;> simp at hy ⊢⟩
  let T : Fin 1 → @Homeomorph Bool Bool
      instM.toUniformSpace.toTopologicalSpace instM.toUniformSpace.toTopologicalSpace :=
    fun _ ↦ @Equiv.toHomeomorphOfDiscrete Bool Bool
      instM.toUniformSpace.toTopologicalSpace instM.toUniformSpace.toTopologicalSpace
      hdisc hdisc swap
  let p : Fin 1 → Fin 1 → Polynomial ℚ := fun _ _ ↦ Polynomial.C 1
  refine ⟨Bool, instM, inferInstance, inferInstance, T, p,
    fun _ _ ↦ Commute.refl _, fun _ _ _ ↦ ⟨1, by simp [p]⟩, fun hstar ↦ ?_⟩
  have hpos : IsIPSet (Set.range (fun α : {α : Finset ℕ // α.Nonempty} ↦
      ipSeqSum (fun k ↦ (2 : ℤ) ^ k) α.1)) :=
    ⟨fun k ↦ (2 : ℤ) ^ k, fun α ⟨i, hi⟩ ↦
      ne_of_gt (Finset.sum_pos (fun k _ ↦ pow_pos (by decide) k) ⟨i, hi⟩), rfl⟩
  obtain ⟨y, hn_rec, α, rfl⟩ := hstar hpos
  obtain ⟨x, hx⟩ := hn_rec
  have hx0 := hx 0
  have heval : integralPolyEval (p 0 0) (ipSeqSum (fun k ↦ (2 : ℤ) ^ k) α.1) = 1 := by
    simp [integralPolyEval, p]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    heval, zpow_one] at hx0
  have hdist : @dist Bool instM.toDist (T 0 x) x = 1 := by
    change (if Bool.not x = x then (0 : ℝ) else 1) = 1
    cases x <;> rfl
  linarith

end Combinatorics
