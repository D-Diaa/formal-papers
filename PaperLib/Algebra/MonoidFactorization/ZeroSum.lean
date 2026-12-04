module

public import PaperLib.Algebra.MonoidFactorization.Basic
public import PaperLib.Algebra.MonoidFactorization.CompleteIntegralClosure
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Algebra.MonoidFactorization.Hierarchy
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Zero-Sum Submonoids, Transfer Homomorphisms, and Divisor Theories

Zero-sum submonoids `AddSubmonoid.zeroSum`, transfer homomorphisms `AddMonoidHom.IsTransferAddHom`,
divisor theories `AddCommMonoid.IsDivisorTheory` with their class-group transfer homomorphisms,
and concrete `ZMod 2` / `ZMod 3` witnesses.

## Main declarations

- `AddSubmonoid.zeroSum`, `AddSubmonoid.zeroSumWeight`, `AddSubmonoid.fg_zeroSum`,
  `AddSubmonoid.isAffineAddMonoid_zeroSum`, `AddSubmonoid.finite_addAtomSet_zeroSum`,
  `AddSubmonoid.isFiniteFactorizationAddMonoid_zeroSum`,
  `AddSubmonoid.zeroSum_sum_le_card_of_addIrreducible`.
- `AddMonoidHom.IsTransferAddHom`, `AddMonoidHom.addIrreducible_map_iff_of_isTransferAddHom`,
  `AddMonoidHom.transferAddFactorization`,
  `AddMonoidHom.addFactorizationsOf_map_of_isTransferAddHom`,
  `AddMonoidHom.addFactorizationLengths_map_of_isTransferAddHom`,
  `AddMonoidHom.isAtomicAddMonoid_iff_of_isTransferAddHom`.
- `AddCommMonoid.IsDivisorTheory`, `AddCommMonoid.DivisorClassGroup`,
  `AddCommMonoid.toDivisorClass`, `AddCommMonoid.primeDivisorClasses`,
  `AddCommMonoid.divisorTransferHom`, `AddCommMonoid.IsDivisorTheory.isTransferAddHom`.
- `AddSubmonoid.addAtomSet_zeroSum_zmod_two`, `AddSubmonoid.addAtomSet_zeroSum_zmod_three`,
  `AddSubmonoid.not_isHalfFactorialAddMonoid_zeroSum_zmod_three`.
-/

@[expose] public section

open _root_.AddCommMonoid Function PaperLib
open _root_.PaperLib.AddCommMonoid

/-! ### Zero-Sum Submonoids -/

namespace AddSubmonoid

private lemma finsupp_sum_nsmul_add {G : Type*} [AddCommMonoid G] (s t : G →₀ ℕ) :
    (s + t).sum (fun g n ↦ n • g) = s.sum (fun g n ↦ n • g) + t.sum (fun g n ↦ n • g) :=
  Finsupp.sum_add_index' (f := s) (g := t) (h := fun g n ↦ n • g)
    (fun g ↦ zero_nsmul g) (fun g m n ↦ add_nsmul g m n)

section ZeroSumBasic

variable (G : Type*) [AddCommMonoid G] (G₀ : Set G)

/-- The zero-sum additive submonoid over `G₀ : Set G`, consisting of all `s : G →₀ ℕ`
supported in `G₀` with `s.sum (fun g n ↦ n • g) = 0`. -/
def zeroSum : AddSubmonoid (G →₀ ℕ) where
  carrier := {s : G →₀ ℕ | (↑s.support : Set G) ⊆ G₀ ∧ s.sum (fun g n ↦ n • g) = 0}
  zero_mem' := ⟨by simp, Finsupp.sum_zero_index⟩
  add_mem' := by
    classical
    rintro s t ⟨hs_supp, hs_sum⟩ ⟨ht_supp, ht_sum⟩
    exact ⟨fun g hg ↦ (Finset.mem_union.mp (Finsupp.support_add (Finset.mem_coe.mp hg))).elim
      (fun h ↦ hs_supp h) (fun h ↦ ht_supp h),
      by rw [finsupp_sum_nsmul_add, hs_sum, ht_sum, zero_add]⟩

/-- Definitional unfolding of `AddSubmonoid.zeroSum`. -/
lemma zeroSum_def : zeroSum G G₀ =
    { carrier := {s : G →₀ ℕ | (↑s.support : Set G) ⊆ G₀ ∧ s.sum (fun g n ↦ n • g) = 0}
      zero_mem' := ⟨by simp, Finsupp.sum_zero_index⟩
      add_mem' := by
        classical
        exact fun {s t} ⟨hs_supp, hs_sum⟩ ⟨ht_supp, ht_sum⟩ ↦
          ⟨fun g hg ↦ (Finset.mem_union.mp (Finsupp.support_add (Finset.mem_coe.mp hg))).elim
            (fun h ↦ hs_supp h) (fun h ↦ ht_supp h),
            by rw [finsupp_sum_nsmul_add, hs_sum, ht_sum, zero_add]⟩ } := rfl

variable {G G₀}

/-- Membership criterion for `AddSubmonoid.zeroSum G G₀`. -/
@[simp, grind =]
lemma mem_zeroSum_iff {s : G →₀ ℕ} :
    s ∈ zeroSum G G₀ ↔ (↑s.support : Set G) ⊆ G₀ ∧ s.sum (fun g n ↦ n • g) = 0 := Iff.rfl

/-- Inclusion monotonicity of `AddSubmonoid.zeroSum` in `G₀`. -/
@[gcongr]
theorem zeroSum_mono {G₁ : Set G} (h : G₀ ⊆ G₁) : zeroSum G G₀ ≤ zeroSum G G₁ :=
  fun _ ⟨hsupp, hsum⟩ ↦ ⟨hsupp.trans h, hsum⟩

/-- Over `∅`, `AddSubmonoid.zeroSum G ∅` is `⊥`. -/
@[simp]
lemma zeroSum_empty : zeroSum G ∅ = ⊥ := by
  ext s; simp only [mem_zeroSum_iff, Set.subset_empty_iff, Finset.coe_eq_empty,
    Finsupp.support_eq_empty, AddSubmonoid.mem_bot]
  exact ⟨fun ⟨hs, _⟩ ↦ hs, fun hs ↦ ⟨hs, hs ▸ Finsupp.sum_zero_index⟩⟩

/-- A singleton `Finsupp.single g n` belongs to `AddSubmonoid.zeroSum G G₀` if and only if
`(n = 0 ∨ g ∈ G₀) ∧ n • g = 0`. -/
lemma single_mem_zeroSum_iff {g : G} {n : ℕ} :
    Finsupp.single g n ∈ zeroSum G G₀ ↔ (n = 0 ∨ g ∈ G₀) ∧ n • g = 0 := by
  rw [mem_zeroSum_iff, Finsupp.sum_single_index (zero_nsmul g)]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Finsupp.support_single _ hn, Finset.coe_singleton, Set.singleton_subset_iff]; simp [hn]

variable (G G₀)

/-- `AddSubmonoid.zeroSum G G₀` is pointed (`Subsingleton (AddUnits _)`). -/
theorem subsingleton_addUnits_zeroSum : Subsingleton (AddUnits (zeroSum G G₀)) := inferInstance

/-- `AddSubmonoid.zeroSum G G₀` is cancellative. -/
theorem isCancelAdd_zeroSum : IsCancelAdd (zeroSum G G₀) := inferInstance

/-- `AddSubmonoid.zeroSum G G₀` has unique division (`HasUniqueDiv`). -/
instance instHasUniqueDivZeroSum : HasUniqueDiv (zeroSum G G₀) where
  nsmul_right_injective _ hn _ _ hab := Subtype.ext (Finsupp.ext fun g ↦
    Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) (DFunLike.congr_fun (congrArg Subtype.val hab) g))

/-- Torsion-freeness (`HasUniqueDiv`) of `AddSubmonoid.zeroSum G G₀`. -/
theorem hasUniqueDiv_zeroSum : HasUniqueDiv (zeroSum G G₀) := inferInstance

/-- Total multiplicity homomorphism `AddSubmonoid.zeroSum G G₀ →+ ℕ`. -/
noncomputable def zeroSumWeight : zeroSum G G₀ →+ ℕ where
  toFun s := s.1.sum fun _ n ↦ n
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

variable {G G₀}

/-- Evaluation formula for `AddSubmonoid.zeroSumWeight`. -/
@[simp, grind =]
lemma zeroSumWeight_apply (s : zeroSum G G₀) :
    zeroSumWeight G G₀ s = s.1.sum fun _ n ↦ n := rfl

/-- An element of `AddSubmonoid.zeroSum G G₀` has weight `0` iff it is `0`. -/
@[grind =]
lemma zeroSumWeight_eq_zero_iff (s : zeroSum G G₀) : zeroSumWeight G G₀ s = 0 ↔ s = 0 := by
  rw [zeroSumWeight_apply, Finsupp.sum, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ Subtype.ext (Finsupp.ext fun g ↦ ?_), fun h g hg ↦ by simp [h] at hg⟩
  by_cases hg : g ∈ s.1.support
  · exact h g hg
  · exact Finsupp.notMem_support_iff.mp hg

/-- Every `AddSubmonoid.zeroSum G G₀` is a bounded factorization monoid (hence ACCP & atomic). -/
instance instIsBoundedFactorizationAddMonoidZeroSum :
    IsBoundedFactorizationAddMonoid (zeroSum G G₀) := by
  refine isBoundedFactorizationAddMonoid_of_weight
    ((Nat.castAddMonoidHom ℝ).comp (zeroSumWeight G G₀)) zero_lt_one fun s hs ↦ ?_
  change (1 : ℝ) ≤ (zeroSumWeight G G₀ s : ℝ)
  exact_mod_cast Nat.pos_of_ne_zero (fun h0 ↦ hs ((zeroSumWeight_eq_zero_iff s).mp h0))

/-- Every zero-sum submonoid `AddSubmonoid.zeroSum G G₀` is a bounded factorization monoid. -/
theorem isBoundedFactorizationAddMonoid_zeroSum :
    IsBoundedFactorizationAddMonoid (zeroSum G G₀) := inferInstance

/-- Every zero-sum submonoid `AddSubmonoid.zeroSum G G₀` is completely integrally closed. -/
instance instIsCompletelyIntegrallyClosedAddMonoidZeroSum :
    IsCompletelyIntegrallyClosedAddMonoid (zeroSum G G₀) := by
  rw [isCompletelyIntegrallyClosedAddMonoid_iff_of_isCancelAdd]
  intro a b ⟨c, hc⟩
  have hle : b.1 ≤ a.1 := fun g ↦ by
    by_contra hlt; have hab : a.1 g + 1 ≤ b.1 g := Nat.lt_of_not_ge hlt
    obtain ⟨d, hd⟩ := hc (c.1 g + 1) (Nat.succ_pos (c.1 g))
    have hg : c.1 g + (c.1 g + 1) * a.1 g = (c.1 g + 1) * b.1 g + d.1 g := by
      simpa using DFunLike.congr_fun (congrArg Subtype.val hd) g
    nlinarith
  have hd_mem : a.1 - b.1 ∈ zeroSum G G₀ := by
    refine ⟨fun g hg ↦ a.2.1 (Finsupp.support_tsub (Finset.mem_coe.mp hg)), ?_⟩
    have hval := congrArg (fun s : G →₀ ℕ ↦ s.sum fun g n ↦ n • g) (add_tsub_cancel_of_le hle)
    rwa [finsupp_sum_nsmul_add, b.2.2, a.2.2, zero_add] at hval
  exact ⟨⟨a.1 - b.1, hd_mem⟩, Subtype.ext (add_tsub_cancel_of_le hle).symm⟩

/-- Every zero-sum submonoid `AddSubmonoid.zeroSum G G₀` is completely integrally closed. -/
theorem isCompletelyIntegrallyClosedAddMonoid_zeroSum :
    IsCompletelyIntegrallyClosedAddMonoid (zeroSum G G₀) := inferInstance

/-- When `G₀` is finite, `AddSubmonoid.zeroSum G G₀` is finitely generated. -/
theorem fg_zeroSum (hG₀ : G₀.Finite) : (zeroSum G G₀).FG := by
  classical
  have hfin : Finite G₀ := hG₀.to_subtype
  have hadd : ∀ s t : G₀ →₀ ℕ, (s + t).sum (fun g n ↦ n • (g : G)) =
      s.sum (fun g n ↦ n • (g : G)) + t.sum (fun g n ↦ n • (g : G)) := fun s t ↦
    Finsupp.sum_add_index' (f := s) (g := t) (h := fun g n ↦ n • (g : G))
      (fun g ↦ zero_nsmul g.1) (fun g m n ↦ add_nsmul g.1 m n)
  let P : AddSubmonoid (G₀ →₀ ℕ) :=
    { carrier := {t : G₀ →₀ ℕ | t.sum (fun g n ↦ n • (g : G)) = 0}
      zero_mem' := Finsupp.sum_zero_index
      add_mem' := fun {s t} hs ht ↦ by
        change (s + t).sum (fun g n ↦ n • (g : G)) = 0; rw [hadd, hs, ht, zero_add] }
  have hP_fg : P.FG := AddSubmonoid.fg_of_subtractive fun x hx y hxy ↦ by
    change y.sum (fun g n ↦ n • (g : G)) = 0
    have hsum : (x + y).sum (fun g n ↦ n • (g : G)) = 0 := hxy
    rw [hadd, show x.sum (fun g n ↦ n • (g : G)) = 0 from hx, zero_add] at hsum; exact hsum
  let ι : (G₀ →₀ ℕ) →+ (G →₀ ℕ) := Finsupp.mapDomain.addMonoidHom Subtype.val
  have himg : P.map ι = zeroSum G G₀ := by
    ext s; simp only [AddSubmonoid.mem_map, mem_zeroSum_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun g hg ↦ ?_, ?_⟩
      · have hsupp : g ∈ (Finsupp.mapDomain Subtype.val t).support := Finset.mem_coe.mp hg
        rw [Finsupp.support_mapDomain_of_nonneg zero_le] at hsupp
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hsupp; exact x.2
      · change (t.mapDomain Subtype.val).sum (fun g n ↦ n • g) = 0
        rw [Finsupp.sum_mapDomain_index (h := fun g n ↦ n • g)
          (fun g ↦ zero_nsmul g) (fun g m n ↦ add_nsmul g m n)]; exact ht
    · rintro ⟨hsupp, hsum⟩
      refine ⟨s.subtypeDomain (· ∈ G₀), ?_, ?_⟩
      · change (s.subtypeDomain (· ∈ G₀)).sum (fun g n ↦ n • (g : G)) = 0
        rw [Finsupp.sum_subtypeDomain_index (h := fun g n ↦ n • g) (fun g hg ↦ hsupp hg)]
        exact hsum
      · change (s.subtypeDomain (· ∈ G₀)).mapDomain Subtype.val = s
        have h1 := (Finsupp.embDomain_eq_mapDomain ⟨Subtype.val, Subtype.val_injective⟩
          (s.subtypeDomain (· ∈ G₀))).symm
        exact h1.trans ((Finsupp.extendDomain_eq_embDomain_subtype _).symm.trans
          (Finsupp.extendDomain_subtypeDomain s (fun g hg ↦ hsupp hg)))
  rw [← himg]; exact hP_fg.map ι

/-- When `G₀` is finite, `AddSubmonoid.zeroSum G G₀` is an affine additive monoid. -/
theorem isAffineAddMonoid_zeroSum (hG₀ : G₀.Finite) : IsAffineAddMonoid (zeroSum G G₀) :=
  (isAffineAddMonoid_iff _).mpr ⟨isCancelAdd_zeroSum G G₀,
    (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (fg_zeroSum hG₀), hasUniqueDiv_zeroSum G G₀⟩

/-- When `G` is finite, `AddSubmonoid.zeroSum G G₀` is an affine additive monoid. -/
instance instIsAffineAddMonoidZeroSum [Finite G] : IsAffineAddMonoid (zeroSum G G₀) :=
  isAffineAddMonoid_zeroSum (Set.toFinite G₀)

private lemma addIrreducible_mem_of_closure_subsingleton {M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] {S : Set M} (hS : AddSubmonoid.closure S = ⊤)
    {a : M} (ha : AddIrreducible a) : a ∈ S := by
  have hcl : a ∈ AddSubmonoid.closure S := hS ▸ AddSubmonoid.mem_top a
  induction hcl using AddSubmonoid.closure_induction with
  | mem s hs => exact hs
  | zero => exact absurd ha not_addIrreducible_zero
  | add u v _ _ ihu ihv =>
    rcases (addIrreducible_iff_of_subsingleton_addUnits.mp ha).2 u v rfl with hu0 | hv0
    · subst hu0; rw [zero_add] at ha ⊢; exact ihv ha
    · subst hv0; rw [add_zero] at ha ⊢; exact ihu ha

/-- When `G₀` is finite, the set of additive atoms of `AddSubmonoid.zeroSum G G₀` is finite. -/
theorem finite_addAtomSet_zeroSum (hG₀ : G₀.Finite) : (addAtomSet (zeroSum G G₀)).Finite := by
  let _ : AddMonoid.FG (zeroSum G G₀) := (AddMonoid.fg_iff_addSubmonoid_fg _).mpr (fg_zeroSum hG₀)
  obtain ⟨S, hS⟩ := AddMonoid.exists_of_isAddFG (zeroSum G G₀)
  exact S.finite_toSet.subset fun a ha ↦
    addIrreducible_mem_of_closure_subsingleton hS (mem_addAtomSet_iff.mp ha)

/-- When `G₀` is finite, `AddSubmonoid.zeroSum G G₀` is a finite factorization monoid. -/
theorem isFiniteFactorizationAddMonoid_zeroSum (hG₀ : G₀.Finite) :
    IsFiniteFactorizationAddMonoid (zeroSum G G₀) := by
  refine isFiniteFactorizationAddMonoid_of_weight
    ((Nat.castAddMonoidHom ℝ).comp (zeroSumWeight G G₀)) zero_lt_one (fun s hs ↦ ?_) fun R ↦
      (finite_addAtomSet_zeroSum hG₀).subset fun a ha ↦ mem_addAtomSet_iff.mpr ha.1
  change (1 : ℝ) ≤ (zeroSumWeight G G₀ s : ℝ)
  exact_mod_cast Nat.pos_of_ne_zero (fun h0 ↦ hs ((zeroSumWeight_eq_zero_iff s).mp h0))

end ZeroSumBasic

section Davenport

private lemma sum_fin_single_list {G : Type*} [DecidableEq G] (L : List G) :
    (∑ k : Fin L.length, Finsupp.single L[k] (1 : ℕ)) = (L : Multiset G).toFinsupp := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons]; rw [Fin.sum_univ_succ]
    change Finsupp.single x (1 : ℕ) + ∑ k : Fin xs.length, Finsupp.single xs[k] 1 =
      ({x} + (xs : Multiset G)).toFinsupp
    rw [ih, map_add, Multiset.toFinsupp_singleton, add_comm]

private lemma support_sum_single_subset {G : Type*} {G₀ : Set G} {N : ℕ} (f : Fin N → G)
    (hf : ∀ k, f k ∈ G₀) (T : Finset (Fin N)) :
    (↑(∑ k ∈ T, Finsupp.single (f k) (1 : ℕ)).support : Set G) ⊆ G₀ := by
  classical
  intro g hg
  obtain ⟨k, _, hkg⟩ := Finset.mem_biUnion.mp
    (Finset.subset_iff.mp Finsupp.support_finsetSum (Finset.mem_coe.mp hg))
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hkg)]; exact hf k

/-- **Davenport pigeonhole bound**: in a finite abelian group `G`, every additive atom `a` of
`AddSubmonoid.zeroSum G G₀` has total weight `a.1.sum (fun _ n ↦ n) ≤ Nat.card G`. -/
theorem zeroSum_sum_le_card_of_addIrreducible {G : Type*} [AddCommGroup G] [Finite G]
    {G₀ : Set G} {a : zeroSum G G₀} (ha : AddIrreducible a) :
    a.1.sum (fun _ n ↦ n) ≤ Nat.card G := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  by_contra hlt; have hgt : Nat.card G < a.1.sum (fun _ n ↦ n) := Nat.lt_of_not_ge hlt
  obtain ⟨L, hL⟩ := Quotient.exists_rep a.1.toMultiset
  have hL_len : L.length = a.1.sum (fun _ n ↦ n) := by
    have hc := congrArg Multiset.card hL
    change (L : Multiset G).card = (Finsupp.toMultiset a.1).card at hc
    rwa [Multiset.coe_card, Finsupp.card_toMultiset] at hc
  have hL_finsupp : (∑ k : Fin L.length, Finsupp.single L[k] (1 : ℕ)) = a.1 := by
    rw [sum_fin_single_list, show (L : Multiset G) = a.1.toMultiset from hL,
      Finsupp.toMultiset_toFinsupp]
  have hcard_lt : Fintype.card G < Fintype.card (Fin L.length) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, hL_len]; exact hgt
  let S : Fin L.length → G := fun i ↦ ∑ k ∈ Finset.Iio i, L[k]
  obtain ⟨i₀, j₀, hne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt S hcard_lt
  wlog hij : i₀ < j₀ generalizing i₀ j₀
  · exact this j₀ i₀ hne.symm hij_eq.symm ((lt_or_gt_of_ne hne).resolve_left hij)
  let A : Finset (Fin L.length) := Finset.Ico i₀ j₀
  let B : Finset (Fin L.length) := Finset.univ \ A
  let b : G →₀ ℕ := ∑ k ∈ A, Finsupp.single L[k] 1
  let c : G →₀ ℕ := ∑ k ∈ B, Finsupp.single L[k] 1
  have hbc : b + c = a.1 := by
    rw [← hL_finsupp, add_comm b c]; exact Finset.sum_sdiff (Finset.subset_univ A)
  have hmem_G₀ : ∀ k : Fin L.length, L[k] ∈ G₀ := fun k ↦ a.2.1 (Finset.mem_coe.mpr
    ((Finsupp.mem_toMultiset a.1 L[k]).mp ((show (L : Multiset G) = a.1.toMultiset from hL) ▸
      Multiset.mem_coe.mpr (List.getElem_mem k.2))))
  have hb_sum : b.sum (fun g n ↦ n • g) = 0 := by
    have hsum_A : b.sum (fun g n ↦ n • g) = ∑ k ∈ A, L[k] := by
      change (∑ k ∈ A, Finsupp.single L[k] (1 : ℕ)).sum (fun g n ↦ n • g) = ∑ k ∈ A, L[k]
      induction A using Finset.induction_on with
      | empty => simp
      | insert k T hk ih =>
        rw [Finset.sum_insert hk, finsupp_sum_nsmul_add, Finsupp.sum_single_index (zero_nsmul L[k]),
          one_nsmul, ih, Finset.sum_insert hk]
    have hunion : Finset.Iio j₀ = Finset.Iio i₀ ∪ A := by
      ext k; simp only [Finset.mem_union, Finset.mem_Iio, A, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Iio i₀) A := Finset.disjoint_left.mpr fun k hki hkA ↦
      not_lt_of_ge (Finset.mem_Ico.mp hkA).1 (Finset.mem_Iio.mp hki)
    have hS : S j₀ = S i₀ + ∑ k ∈ A, L[k] := by
      change ∑ k ∈ Finset.Iio j₀, L[k] = ∑ k ∈ Finset.Iio i₀, L[k] + ∑ k ∈ A, L[k]
      rw [hunion, Finset.sum_union hdisj]
    rw [hij_eq] at hS; rw [hsum_A]; exact add_left_cancel (a := S j₀) (by rw [← hS, add_zero])
  have hc_sum : c.sum (fun g n ↦ n • g) = 0 := by
    have htot := congrArg (fun s : G →₀ ℕ ↦ s.sum fun g n ↦ n • g) hbc
    rwa [finsupp_sum_nsmul_add, hb_sum, zero_add, a.2.2] at htot
  have hne_mem : ∀ (T : Finset (Fin L.length)) (k : Fin L.length), k ∈ T →
      (∑ m ∈ T, Finsupp.single L[m] (1 : ℕ)) ≠ 0 := fun T k hk h0 ↦ by
    have h1 : 1 ≤ (∑ m ∈ T, Finsupp.single L[m] (1 : ℕ)) L[k] := by
      rw [Finsupp.finsetSum_apply]
      calc 1 = (Finsupp.single L[k] (1 : ℕ)) L[k] := (Finsupp.single_eq_same).symm
        _ ≤ ∑ m ∈ T, (Finsupp.single L[m] (1 : ℕ)) L[k] :=
          Finset.single_le_sum (f := fun m ↦ (Finsupp.single L[m] (1 : ℕ)) L[k])
            (fun _ _ ↦ Nat.zero_le _) hk
    rw [h0, Finsupp.coe_zero, Pi.zero_apply] at h1; omega
  rcases (addIrreducible_iff_of_subsingleton_addUnits.mp ha).2
      ⟨b, support_sum_single_subset (fun k ↦ L[k]) hmem_G₀ A, hb_sum⟩
      ⟨c, support_sum_single_subset (fun k ↦ L[k]) hmem_G₀ B, hc_sum⟩
      (Subtype.ext hbc.symm) with h1 | h2
  · exact hne_mem A i₀ (Finset.mem_Ico.mpr ⟨le_rfl, hij⟩) (congrArg Subtype.val h1)
  · exact hne_mem B j₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
      (lt_irrefl j₀) (Finset.mem_Ico.mp h).2⟩) (congrArg Subtype.val h2)

end Davenport

end AddSubmonoid

/-! ### Transfer Homomorphisms -/

namespace AddMonoidHom

section Transfer

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- An additive monoid homomorphism `θ : M →+ N` is a *transfer homomorphism* if it is surjective
up to units of `N`, reflects additive units, and lifts binary decompositions in `N` to `M` up to
unit equivalence. -/
def IsTransferAddHom (θ : M →+ N) : Prop :=
  (∀ y : N, ∃ x : M, ∃ u : AddUnits N, y = θ x + u) ∧
    (∀ x : M, IsAddUnit (θ x) → IsAddUnit x) ∧
    (∀ (a : M) (b₁ b₂ : N), θ a = b₁ + b₂ →
      ∃ a₁ a₂ : M, a = a₁ + a₂ ∧ toReduced (θ a₁) = toReduced b₁ ∧ toReduced (θ a₂) = toReduced b₂)

/-- Definitional unfolding of `AddMonoidHom.IsTransferAddHom`. -/
lemma isTransferAddHom_def (θ : M →+ N) :
    θ.IsTransferAddHom =
      ((∀ y : N, ∃ x : M, ∃ u : AddUnits N, y = θ x + u) ∧
        (∀ x : M, IsAddUnit (θ x) → IsAddUnit x) ∧
        (∀ (a : M) (b₁ b₂ : N), θ a = b₁ + b₂ → ∃ a₁ a₂ : M, a = a₁ + a₂ ∧
          toReduced (θ a₁) = toReduced b₁ ∧ toReduced (θ a₂) = toReduced b₂)) := rfl

/-- Explicit characterization of `AddMonoidHom.IsTransferAddHom`. -/
@[grind =]
lemma isTransferAddHom_iff (θ : M →+ N) :
    θ.IsTransferAddHom ↔
      (∀ y : N, ∃ x : M, ∃ u : AddUnits N, y = θ x + u) ∧
        (∀ x : M, IsAddUnit (θ x) → IsAddUnit x) ∧
        (∀ (a : M) (b₁ b₂ : N), θ a = b₁ + b₂ → ∃ a₁ a₂ : M, a = a₁ + a₂ ∧
          toReduced (θ a₁) = toReduced b₁ ∧ toReduced (θ a₂) = toReduced b₂) := Iff.rfl

/-- The identity homomorphism `AddMonoidHom.id M` is a transfer homomorphism. -/
theorem isTransferAddHom_id : (AddMonoidHom.id M).IsTransferAddHom :=
  ⟨fun y ↦ ⟨y, 0, by simp⟩, fun _ hx ↦ hx, fun _ b₁ b₂ h ↦ ⟨b₁, b₂, h, rfl, rfl⟩⟩

/-- Composition of transfer homomorphisms is a transfer homomorphism. -/
theorem IsTransferAddHom.comp {K : Type*} [AddCommMonoid K] {θ₁ : M →+ N} {θ₂ : N →+ K}
    (h₂ : θ₂.IsTransferAddHom) (h₁ : θ₁.IsTransferAddHom) :
    (θ₂.comp θ₁).IsTransferAddHom := by
  refine ⟨fun z ↦ ?_, fun x hx ↦ h₁.2.1 x (h₂.2.1 (θ₁ x) hx), fun a c₁ c₂ hac ↦ ?_⟩
  · obtain ⟨y, v, rfl⟩ := h₂.1 z; obtain ⟨x, u, rfl⟩ := h₁.1 y
    exact ⟨x, AddUnits.map θ₂ u + v, by simp [map_add, add_assoc]⟩
  · obtain ⟨b₁, b₂, hb, hb₁, hb₂⟩ := h₂.2.2 (θ₁ a) c₁ c₂ hac
    obtain ⟨a₁, a₂, ha, ha₁, ha₂⟩ := h₁.2.2 a b₁ b₂ hb
    obtain ⟨u₁, hu₁⟩ := toReduced_eq_iff.mp ha₁; obtain ⟨u₂, hu₂⟩ := toReduced_eq_iff.mp ha₂
    exact ⟨a₁, a₂, ha,
      (toReduced_eq_iff.mpr ⟨AddUnits.map θ₂ u₁, by
        rw [AddUnits.coe_map, comp_apply, ← map_add, hu₁]⟩).trans hb₁,
      (toReduced_eq_iff.mpr ⟨AddUnits.map θ₂ u₂, by
        rw [AddUnits.coe_map, comp_apply, ← map_add, hu₂]⟩).trans hb₂⟩

/-- Under a transfer homomorphism `θ`, `θ x` is an additive unit iff `x` is. -/
theorem isAddUnit_map_iff_of_isTransferAddHom {θ : M →+ N} (hθ : θ.IsTransferAddHom) (x : M) :
    IsAddUnit (θ x) ↔ IsAddUnit x := ⟨hθ.2.1 x, fun hx ↦ hx.map θ⟩

/-- Under a transfer homomorphism `θ`, `θ a` is additively irreducible iff `a` is. -/
theorem addIrreducible_map_iff_of_isTransferAddHom {θ : M →+ N} (hθ : θ.IsTransferAddHom)
    (a : M) : AddIrreducible (θ a) ↔ AddIrreducible a := by
  rw [addIrreducible_iff, addIrreducible_iff, isAddUnit_map_iff_of_isTransferAddHom hθ a]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h b₁ b₂ hab ↦ ?_⟩
  · rcases h (by rw [← map_add, hxy] : θ a = θ x + θ y) with hx | hy
    · exact Or.inl (hθ.2.1 x hx)
    · exact Or.inr (hθ.2.1 y hy)
  · obtain ⟨a₁, a₂, ha, ha₁, ha₂⟩ := hθ.2.2 a b₁ b₂ hab
    rcases h ha with h1 | h2
    · left; rw [← toReduced_eq_zero_iff, ← ha₁, toReduced_eq_zero_iff]; exact h1.map θ
    · right; rw [← toReduced_eq_zero_iff, ← ha₂, toReduced_eq_zero_iff]; exact h2.map θ

/-- Any additive homomorphism `θ : M →+ N` descends to
`ReducedAddMonoid M →+ ReducedAddMonoid N`. -/
def reducedAddMap (θ : M →+ N) : ReducedAddMonoid M →+ ReducedAddMonoid N :=
  (unitAddCon M).lift (toReduced.comp θ) fun a b hab ↦ by
    obtain ⟨u, hu⟩ := unitAddCon_rel.mp hab; change toReduced (θ a) = toReduced (θ b)
    exact toReduced_eq_iff.mpr ⟨AddUnits.map θ u, by rw [AddUnits.coe_map, ← map_add, hu]⟩

/-- Evaluation of `AddMonoidHom.reducedAddMap θ` on `toReduced x`. -/
@[simp, grind =]
lemma reducedAddMap_toReduced (θ : M →+ N) (x : M) :
    reducedAddMap θ (toReduced x) = toReduced (θ x) := rfl

/-- Under a transfer homomorphism `θ`, `reducedAddMap θ` preserves `AddIrreducible`. -/
theorem reducedAddMap_addIrreducible {θ : M →+ N} (hθ : θ.IsTransferAddHom)
    {a : ReducedAddMonoid M} (ha : AddIrreducible a) : AddIrreducible (reducedAddMap θ a) := by
  obtain ⟨x, hx⟩ := toReduced_surjective a
  rw [← hx, reducedAddMap_toReduced, addIrreducible_toReduced_iff]
  exact (addIrreducible_map_iff_of_isTransferAddHom hθ x).mpr
    (addIrreducible_toReduced_iff.mp (hx ▸ ha))

/-- Under a transfer homomorphism `θ`, `reducedAddMap θ` induces `AddFactorization M →+
AddFactorization N`. -/
noncomputable def transferAddFactorization {θ : M →+ N} (hθ : θ.IsTransferAddHom) :
    AddFactorization M →+ AddFactorization N :=
  Finsupp.mapDomain.addMonoidHom fun a ↦ ⟨reducedAddMap θ a.1, reducedAddMap_addIrreducible hθ a.2⟩

private lemma transferAddFactorization_single {θ : M →+ N} (hθ : θ.IsTransferAddHom)
    (a : {a : ReducedAddMonoid M // AddIrreducible a}) (n : ℕ) :
    transferAddFactorization hθ (Finsupp.single a n) =
      Finsupp.single ⟨reducedAddMap θ a.1, reducedAddMap_addIrreducible hθ a.2⟩ n :=
  Finsupp.mapDomain_single

/-- `AddMonoidHom.transferAddFactorization` preserves factorization length. -/
@[simp, grind =]
theorem addFactorizationLength_transferAddFactorization {θ : M →+ N} (hθ : θ.IsTransferAddHom)
    (z : AddFactorization M) :
    addFactorizationLength N (transferAddFactorization hθ z) = addFactorizationLength M z := by
  refine z.induction (by rw [map_zero, map_zero, map_zero]) fun a n f _ _ ih ↦ ?_
  rw [map_add (transferAddFactorization hθ), map_add (addFactorizationLength N),
    transferAddFactorization_single, addFactorizationLength_single, ih,
    map_add (addFactorizationLength M), addFactorizationLength_single]

/-- `AddMonoidHom.transferAddFactorization` intertwines `addFactorizationMap` with
`AddMonoidHom.reducedAddMap`. -/
theorem addFactorizationMap_transferAddFactorization {θ : M →+ N} (hθ : θ.IsTransferAddHom)
    (z : AddFactorization M) :
    addFactorizationMap N (transferAddFactorization hθ z) =
      reducedAddMap θ (addFactorizationMap M z) := by
  refine z.induction (by rw [map_zero, map_zero, map_zero, map_zero]) fun a n f _ _ ih ↦ ?_
  rw [map_add (transferAddFactorization hθ), map_add (addFactorizationMap N),
    transferAddFactorization_single, addFactorizationMap_single, ih,
    map_add (addFactorizationMap M), addFactorizationMap_single, map_add, map_nsmul]

/-- Every factorization of `θ x` lifts along `AddMonoidHom.transferAddFactorization hθ`. -/
theorem exists_mem_addFactorizationsOf_of_transfer {θ : M →+ N} (hθ : θ.IsTransferAddHom)
    {x : M} {w : AddFactorization N} (hw : w ∈ addFactorizationsOf (θ x)) :
    ∃ z ∈ addFactorizationsOf x, transferAddFactorization hθ z = w := by
  classical
  have hlen : ∀ (n : ℕ) (x : M) (w : AddFactorization N),
      addFactorizationLength N w = n → w ∈ addFactorizationsOf (θ x) →
        ∃ z ∈ addFactorizationsOf x, transferAddFactorization hθ z = w := by
    intro n; induction n with
    | zero =>
      intro x w hn hw; have hw0 : w = 0 := addFactorizationLength_eq_zero_iff.mp hn; subst hw0
      rw [mem_addFactorizationsOf_iff, map_zero, eq_comm, toReduced_eq_zero_iff,
        isAddUnit_map_iff_of_isTransferAddHom hθ] at hw
      exact ⟨0, by rw [PaperLib.IsAddUnit.addFactorizationsOf_eq hw]; exact Set.mem_singleton 0,
        map_zero _⟩
    | succ k ih =>
      intro x w hn hw
      have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hn; exact Nat.succ_ne_zero k hn.symm
      obtain ⟨b, hb_supp⟩ := Finsupp.support_nonempty_iff.mpr hw_ne
      let w' : AddFactorization N := w - Finsupp.single b 1
      have hw_eq : Finsupp.single b 1 + w' = w := by
        rw [add_comm]; exact Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hb_supp)
      have hw'_len : addFactorizationLength N w' = k := by
        have hs := congrArg (addFactorizationLength N) hw_eq
        rw [map_add, addFactorizationLength_single, hn] at hs; omega
      obtain ⟨b₁, hb₁⟩ := toReduced_surjective b.1
      obtain ⟨b₂, hb₂⟩ := toReduced_surjective (addFactorizationMap N w')
      have hred_eq : toReduced (θ x) = toReduced (b₁ + b₂) := by
        rw [← mem_addFactorizationsOf_iff.mp hw, ← hw_eq, map_add, addFactorizationMap_single,
          one_nsmul, ← hb₁, ← hb₂, ← map_add]
      obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hred_eq.symm
      obtain ⟨a₁, a₂, ha, ha₁, ha₂⟩ := hθ.2.2 x b₁ (b₂ + (u : N)) (by rw [← hu, add_assoc])
      have ha₁_irr : AddIrreducible a₁ := by
        rw [← addIrreducible_map_iff_of_isTransferAddHom hθ, ← addIrreducible_toReduced_iff, ha₁,
          hb₁]; exact b.2
      let a₁_red : {a : ReducedAddMonoid M // AddIrreducible a} :=
        ⟨toReduced a₁, addIrreducible_toReduced_iff.mpr ha₁_irr⟩
      have ha₁_map : transferAddFactorization hθ (Finsupp.single a₁_red 1) =
          Finsupp.single b 1 := by
        rw [transferAddFactorization_single]; congr 1; apply Subtype.ext
        change reducedAddMap θ (toReduced a₁) = b.1; rw [reducedAddMap_toReduced, ha₁, hb₁]
      have hw'_mem : w' ∈ addFactorizationsOf (θ a₂) := by
        rw [mem_addFactorizationsOf_iff, ha₂, (toReduced_eq_iff.mpr ⟨u, rfl⟩).symm, hb₂]
      obtain ⟨z', hz', htz'⟩ := ih a₂ w' hw'_len hw'_mem
      exact ⟨Finsupp.single a₁_red 1 + z',
        ha ▸ add_mem_addFactorizationsOf_add (by simp [a₁_red]) hz',
        by rw [map_add, ha₁_map, htz', hw_eq]⟩
  exact hlen (addFactorizationLength N w) x w rfl hw

/-- Under `θ`, `addFactorizationsOf (θ x)` is the image of `addFactorizationsOf x`. -/
theorem addFactorizationsOf_map_of_isTransferAddHom {θ : M →+ N} (hθ : θ.IsTransferAddHom)
    (x : M) : addFactorizationsOf (θ x) = transferAddFactorization hθ '' addFactorizationsOf x := by
  ext w; refine ⟨fun hw ↦ exists_mem_addFactorizationsOf_of_transfer hθ hw, ?_⟩
  rintro ⟨z, hz, rfl⟩; rw [mem_addFactorizationsOf_iff] at hz ⊢
  rw [addFactorizationMap_transferAddFactorization, hz, reducedAddMap_toReduced]

/-- A transfer homomorphism preserves `addFactorizationLengths`. -/
theorem addFactorizationLengths_map_of_isTransferAddHom {θ : M →+ N} (hθ : θ.IsTransferAddHom)
    (x : M) : addFactorizationLengths (θ x) = addFactorizationLengths x := by
  ext n; simp only [mem_addFactorizationLengths_iff, addFactorizationsOf_map_of_isTransferAddHom hθ]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hlen⟩ ↦
      ⟨z, hz, hlen ▸ (addFactorizationLength_transferAddFactorization hθ z).symm⟩,
    fun ⟨z, hz, hlen⟩ ↦ ⟨transferAddFactorization hθ z, ⟨z, hz, rfl⟩,
      hlen ▸ addFactorizationLength_transferAddFactorization hθ z⟩⟩

/-- Atomicity transfers equivalently across a transfer homomorphism `θ : M →+ N`. -/
theorem isAtomicAddMonoid_iff_of_isTransferAddHom {θ : M →+ N} (hθ : θ.IsTransferAddHom) :
    IsAtomicAddMonoid M ↔ IsAtomicAddMonoid N := by
  simp only [isAtomicAddMonoid_iff]
  refine ⟨fun hM y hy ↦ ?_, fun hN x hx ↦ ?_⟩
  · obtain ⟨x, u, rfl⟩ := hθ.1 y
    have hfac : addFactorizationsOf (θ x + (u : N)) = addFactorizationsOf (θ x) := by
      ext w; simp only [mem_addFactorizationsOf_iff, (toReduced_eq_iff.mpr ⟨u, rfl⟩).symm]
    rw [hfac, addFactorizationsOf_map_of_isTransferAddHom hθ]
    exact (hM x fun hx ↦ hy ((hx.map θ).add u.isAddUnit)).image _
  · obtain ⟨w, hw⟩ := hN (θ x) (fun hux ↦ hx (hθ.2.1 x hux))
    obtain ⟨z, hz, _⟩ := exists_mem_addFactorizationsOf_of_transfer hθ hw; exact ⟨z, hz⟩

end Transfer

end AddMonoidHom

/-! ### Divisor Theories and the Class-Group Transfer Homomorphism -/

namespace AddCommMonoid

section DivisorTheory

variable {M P : Type*} [AddCommMonoid M]

/-- An additive homomorphism `φ : M →+ (P →₀ ℕ)` is a *divisor theory* if divisibility in
`P →₀ ℕ` pulls back to `M`, and every `d : P →₀ ℕ` is a `Finset.inf'` of values of `φ`. -/
def IsDivisorTheory (φ : M →+ (P →₀ ℕ)) : Prop :=
  (∀ a b : M, (∃ c : P →₀ ℕ, φ b = φ a + c) → (∃ c : M, b = a + c)) ∧
    (∀ d : P →₀ ℕ, ∃ (s : Finset M) (hs : s.Nonempty), d = s.inf' hs φ)

/-- Definitional unfolding of `AddCommMonoid.IsDivisorTheory`. -/
lemma isDivisorTheory_def (φ : M →+ (P →₀ ℕ)) :
    IsDivisorTheory φ =
      ((∀ a b : M, (∃ c : P →₀ ℕ, φ b = φ a + c) → (∃ c : M, b = a + c)) ∧
        (∀ d : P →₀ ℕ, ∃ (s : Finset M) (hs : s.Nonempty), d = s.inf' hs φ)) := rfl

/-- Explicit characterization of `AddCommMonoid.IsDivisorTheory`. -/
@[grind =]
lemma isDivisorTheory_iff (φ : M →+ (P →₀ ℕ)) :
    IsDivisorTheory φ ↔
      (∀ a b : M, (∃ c : P →₀ ℕ, φ b = φ a + c) → (∃ c : M, b = a + c)) ∧
        (∀ d : P →₀ ℕ, ∃ (s : Finset M) (hs : s.Nonempty), d = s.inf' hs φ) := Iff.rfl

/-- Canonical embedding `(P →₀ ℕ) →+ (P →₀ ℤ)` casting multiplicities to integers. -/
noncomputable def finsuppNatToInt (P : Type*) : (P →₀ ℕ) →+ (P →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

private lemma finsuppNatToInt_injective (P : Type*) : Injective (finsuppNatToInt P) := fun _ _ h ↦
  Finsupp.ext fun p ↦ Nat.cast_injective (DFunLike.congr_fun h p)

/-- The subgroup of principal divisors generated by `φ(M)` inside `P →₀ ℤ`. -/
noncomputable def principalDivisors (φ : M →+ (P →₀ ℕ)) : AddSubgroup (P →₀ ℤ) :=
  AddSubgroup.closure (Set.range ((finsuppNatToInt P).comp φ))

private lemma mem_principalDivisors_iff (φ : M →+ (P →₀ ℕ)) {x : P →₀ ℤ} :
    x ∈ principalDivisors φ ↔
      ∃ a b : M, x = finsuppNatToInt P (φ a) - finsuppNatToInt P (φ b) := by
  change x ∈ AddSubgroup.closure (Set.range ((finsuppNatToInt P).comp φ)) ↔ _
  refine ⟨fun hx ↦ ?_, fun ⟨a, b, h⟩ ↦ h ▸ (AddSubgroup.closure _).sub_mem
    (AddSubgroup.subset_closure ⟨a, rfl⟩) (AddSubgroup.subset_closure ⟨b, rfl⟩)⟩
  induction hx using AddSubgroup.closure_induction with
  | mem _ hy => obtain ⟨a, rfl⟩ := hy; exact ⟨a, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add _ _ _ _ ihu ihv =>
    obtain ⟨a₁, b₁, rfl⟩ := ihu; obtain ⟨a₂, b₂, rfl⟩ := ihv
    exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; abel⟩
  | neg _ _ ih => obtain ⟨a, b, rfl⟩ := ih; exact ⟨b, a, by abel⟩

/-- The divisor class group `(P →₀ ℤ) ⧸ principalDivisors φ`. -/
noncomputable def DivisorClassGroup (φ : M →+ (P →₀ ℕ)) : Type _ :=
  (P →₀ ℤ) ⧸ principalDivisors φ

/-- Abelian group structure on `AddCommMonoid.DivisorClassGroup φ`. -/
noncomputable instance instAddCommGroupDivisorClassGroup (φ : M →+ (P →₀ ℕ)) :
    AddCommGroup (DivisorClassGroup φ) :=
  inferInstanceAs (AddCommGroup ((P →₀ ℤ) ⧸ principalDivisors φ))

/-- Canonical divisor-class homomorphism `(P →₀ ℕ) →+ DivisorClassGroup φ`. -/
noncomputable def toDivisorClass (φ : M →+ (P →₀ ℕ)) : (P →₀ ℕ) →+ DivisorClassGroup φ :=
  (QuotientAddGroup.mk' (principalDivisors φ)).comp (finsuppNatToInt P)

/-- Every image `φ a` maps to `0` in `AddCommMonoid.DivisorClassGroup φ`. -/
@[simp]
lemma toDivisorClass_apply_map (φ : M →+ (P →₀ ℕ)) (a : M) : toDivisorClass φ (φ a) = 0 := by
  change QuotientAddGroup.mk' (principalDivisors φ) (finsuppNatToInt P (φ a)) = 0
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨a, rfl⟩

/-- The set of prime divisor classes in `AddCommMonoid.DivisorClassGroup φ`. -/
noncomputable def primeDivisorClasses (φ : M →+ (P →₀ ℕ)) : Set (DivisorClassGroup φ) :=
  Set.range fun p : P ↦ toDivisorClass φ (Finsupp.single p 1)

/-- Map sending `d : P →₀ ℕ` to its multiset of prime divisor classes in `DivisorClassGroup φ`. -/
noncomputable def classBlockHom (φ : M →+ (P →₀ ℕ)) :
    (P →₀ ℕ) →+ (DivisorClassGroup φ →₀ ℕ) :=
  Finsupp.mapDomain.addMonoidHom fun p ↦ toDivisorClass φ (Finsupp.single p 1)

private lemma classBlockHom_sum_eq (φ : M →+ (P →₀ ℕ)) (d : P →₀ ℕ) :
    (classBlockHom φ d).sum (fun g n ↦ n • g) = toDivisorClass φ d := by
  change (d.mapDomain fun p ↦ toDivisorClass φ (Finsupp.single p 1)).sum (fun g n ↦ n • g) =
    toDivisorClass φ d
  rw [Finsupp.sum_mapDomain_index (h := fun g n ↦ n • g)
    (fun g ↦ zero_nsmul g) (fun g m n ↦ add_nsmul g m n)]
  refine d.induction (by rw [Finsupp.sum_zero_index, map_zero]) fun p n f _ _ ih ↦ ?_
  have hadd := Finsupp.sum_add_index' (f := Finsupp.single p n) (g := f)
    (h := fun a m ↦ m • toDivisorClass φ (Finsupp.single a 1))
    (fun a ↦ zero_nsmul _) (fun a m₁ m₂ ↦ add_nsmul _ m₁ m₂)
  rw [hadd, Finsupp.sum_single_index (h := fun a m ↦ m • toDivisorClass φ (Finsupp.single a 1))
    (zero_nsmul _), ih, map_add]
  have hsn : Finsupp.single p n = n • Finsupp.single p (1 : ℕ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsn, map_nsmul]

/-- Every `φ a` maps via `classBlockHom φ` into
`AddSubmonoid.zeroSum (DivisorClassGroup φ) (primeDivisorClasses φ)`. -/
lemma classBlockHom_mem_zeroSum (φ : M →+ (P →₀ ℕ)) (a : M) :
    classBlockHom φ (φ a) ∈
      AddSubmonoid.zeroSum (DivisorClassGroup φ) (primeDivisorClasses φ) := by
  classical
  rw [AddSubmonoid.mem_zeroSum_iff]
  refine ⟨fun g hg ↦ ?_, by rw [classBlockHom_sum_eq, toDivisorClass_apply_map]⟩
  have hsupp : g ∈ (Finsupp.mapDomain (fun p ↦ toDivisorClass φ (Finsupp.single p 1))
      (φ a)).support := Finset.mem_coe.mp hg
  rw [Finsupp.support_mapDomain_of_nonneg zero_le] at hsupp
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hsupp; exact ⟨p, rfl⟩

/-- The canonical class-group transfer homomorphism
`M →+ AddSubmonoid.zeroSum (DivisorClassGroup φ) (primeDivisorClasses φ)`. -/
noncomputable def divisorTransferHom (φ : M →+ (P →₀ ℕ)) :
    M →+ AddSubmonoid.zeroSum (DivisorClassGroup φ) (primeDivisorClasses φ) where
  toFun a := ⟨classBlockHom φ (φ a), classBlockHom_mem_zeroSum φ a⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp [map_add])

private lemma toDivisorClass_eq_zero_iff (φ : M →+ (P →₀ ℕ)) (hφ : IsDivisorTheory φ)
    (d : P →₀ ℕ) : toDivisorClass φ d = 0 ↔ d ∈ AddMonoidHom.mrange φ := by
  refine ⟨fun hd ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ toDivisorClass_apply_map φ a⟩
  change QuotientAddGroup.mk' (principalDivisors φ) (finsuppNatToInt P d) = 0 at hd
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, mem_principalDivisors_iff] at hd
  obtain ⟨a, b, hab⟩ := hd
  have hnat : φ a = φ b + d := (finsuppNatToInt_injective P (by rw [map_add, hab]; abel)).symm
  obtain ⟨c, hc⟩ := hφ.1 b a ⟨d, hnat⟩
  exact ⟨c, (add_left_cancel (a := φ b) (by rw [← map_add, ← hc, hnat])).symm⟩

private lemma exists_split_mapDomain {α β : Type*} (f : α → β) :
    ∀ (n : ℕ) (u v : β →₀ ℕ) (d : α →₀ ℕ),
      (u.sum fun _ k ↦ k) = n → Finsupp.mapDomain f d = u + v →
        ∃ d₁ d₂ : α →₀ ℕ,
          d = d₁ + d₂ ∧ Finsupp.mapDomain f d₁ = u ∧ Finsupp.mapDomain f d₂ = v := by
  classical
  intro n; induction n with
  | zero =>
    intro u v d hn hd
    have hu0 : u = 0 := Finsupp.ext fun b ↦ by
      by_contra hnb; rw [Finsupp.sum, Finset.sum_eq_zero_iff] at hn
      exact hnb (hn b (Finsupp.mem_support_iff.mpr hnb))
    subst hu0; exact ⟨0, d, (zero_add d).symm, Finsupp.mapDomain_zero, by rwa [zero_add] at hd⟩
  | succ k ih =>
    intro u v d hn hd
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      rw [h0, Finsupp.sum_zero_index] at hn; exact Nat.succ_ne_zero k hn.symm
    obtain ⟨g, hg_supp⟩ := Finsupp.support_nonempty_iff.mpr hu_ne
    let u' := u - Finsupp.single g 1
    have hu_eq : Finsupp.single g 1 + u' = u := by
      rw [add_comm]; exact Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hg_supp)
    have hu'_sum : (u'.sum fun _ m ↦ m) = k := by
      have hadd := Finsupp.sum_add_index' (f := Finsupp.single g 1) (g := u') (h := fun _ m ↦ m)
        (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      have h1 : (Finsupp.single g (1 : ℕ)).sum (fun _ m ↦ m) = 1 :=
        Finsupp.sum_single_index (h := fun _ m ↦ m) rfl
      have hs : (Finsupp.single g (1 : ℕ)).sum (fun _ m ↦ m) + u'.sum (fun _ m ↦ m) = k + 1 := by
        rw [← hadd, hu_eq, hn]
      rw [h1] at hs; exact Nat.succ_injective (hs.symm.trans (add_comm 1 _)).symm
    have hg_map : g ∈ (Finsupp.mapDomain f d).support := by
      have hug : u g ≠ 0 := Finsupp.mem_support_iff.mp hg_supp
      rw [hd, Finsupp.mem_support_iff, Finsupp.add_apply]; omega
    rw [Finsupp.support_mapDomain_of_nonneg zero_le] at hg_map
    obtain ⟨p, hp_supp, hfp⟩ := Finset.mem_image.mp hg_map
    let d' := d - Finsupp.single p 1
    have hd_eq : Finsupp.single p 1 + d' = d := by
      rw [add_comm]; exact Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hp_supp)
    have hd'_map : Finsupp.mapDomain f d' = u' + v := by
      have hm := congrArg (Finsupp.mapDomain f) hd_eq
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hfp, hd, ← hu_eq, add_assoc] at hm
      exact add_left_cancel hm
    obtain ⟨d₁', d₂', hd', hd₁', hd₂'⟩ := ih u' v d' hu'_sum hd'_map
    exact ⟨Finsupp.single p 1 + d₁', d₂', by rw [← hd_eq, hd', add_assoc],
      by rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hfp, hd₁', hu_eq], hd₂'⟩

/-- For any divisor theory `φ : M →+ (P →₀ ℕ)`, `AddCommMonoid.divisorTransferHom φ` is a
transfer homomorphism. -/
theorem IsDivisorTheory.isTransferAddHom {φ : M →+ (P →₀ ℕ)} (hφ : IsDivisorTheory φ) :
    (divisorTransferHom φ).IsTransferAddHom := by
  classical
  refine ⟨fun s ↦ ?_, fun x hx ↦ ?_, fun a b₁ b₂ hab ↦ ?_⟩
  · have hs := AddSubmonoid.mem_zeroSum_iff.mp s.2
    have hpick : ∀ g ∈ s.1.support, ∃ p : P, toDivisorClass φ (Finsupp.single p 1) = g :=
      fun g hg ↦ hs.1 (Finset.mem_coe.mpr hg)
    let d : P →₀ ℕ := ∑ g ∈ s.1.support.attach,
      s.1 g.1 • Finsupp.single (Classical.choose (hpick g.1 g.2)) 1
    have hd_block : classBlockHom φ d = s.1 := by
      rw [map_sum (classBlockHom φ)]
      have hterm : ∀ g ∈ s.1.support.attach,
          classBlockHom φ (s.1 g.1 • Finsupp.single (Classical.choose (hpick g.1 g.2)) 1) =
            Finsupp.single g.1 (s.1 g.1) := fun g _ ↦ by
        rw [map_nsmul]
        change s.1 g.1 • Finsupp.mapDomain (fun p ↦ toDivisorClass φ (Finsupp.single p 1))
            (Finsupp.single (Classical.choose (hpick g.1 g.2)) 1) = Finsupp.single g.1 (s.1 g.1)
        rw [Finsupp.mapDomain_single, Classical.choose_spec (hpick g.1 g.2),
          Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hterm,
        Finset.sum_attach s.1.support (fun g ↦ Finsupp.single g (s.1 g))]
      exact Finsupp.sum_single s.1
    obtain ⟨x, hx⟩ := (toDivisorClass_eq_zero_iff φ hφ d).mp
      (by rw [← classBlockHom_sum_eq φ d, hd_block]; exact hs.2)
    refine ⟨x, 0, Subtype.ext ?_⟩
    change s.1 = classBlockHom φ (φ x) + 0
    rw [hx, hd_block, add_zero]
  · rw [isAddUnit_iff_eq_zero] at hx
    have hbx : classBlockHom φ (φ x) = 0 := congrArg Subtype.val hx
    have hsum0 : (φ x).sum (fun _ n ↦ n) = 0 := by
      have heq := congrArg (fun t : DivisorClassGroup φ →₀ ℕ ↦ t.sum fun _ n ↦ n) hbx
      change (Finsupp.mapDomain _ (φ x)).sum (fun _ n ↦ n) = _ at heq
      rwa [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_zero_index] at heq
    have hφx : φ x = 0 := Finsupp.ext fun p ↦ by
      by_contra hp; rw [Finsupp.sum, Finset.sum_eq_zero_iff] at hsum0
      exact hp (hsum0 p (Finsupp.mem_support_iff.mpr hp))
    obtain ⟨v, hv⟩ := hφ.1 x 0 ⟨0, by rw [map_zero, hφx, add_zero]⟩
    exact ⟨⟨x, v, hv.symm, (add_comm v x).trans hv.symm⟩, rfl⟩
  · have hmap : Finsupp.mapDomain (fun p ↦ toDivisorClass φ (Finsupp.single p 1)) (φ a) =
        b₁.1 + b₂.1 := congrArg Subtype.val hab
    obtain ⟨d₁, d₂, hd, hd₁, hd₂⟩ := exists_split_mapDomain
      (fun p ↦ toDivisorClass φ (Finsupp.single p 1))
      (b₁.1.sum fun _ n ↦ n) b₁.1 b₂.1 (φ a) rfl hmap
    have hd₁_cls : toDivisorClass φ d₁ = 0 := by
      rw [← classBlockHom_sum_eq φ d₁]; change (Finsupp.mapDomain _ d₁).sum _ = 0; rw [hd₁]
      exact (AddSubmonoid.mem_zeroSum_iff.mp b₁.2).2
    obtain ⟨a₁, ha₁⟩ := (toDivisorClass_eq_zero_iff φ hφ d₁).mp hd₁_cls
    obtain ⟨a₂, ha₂⟩ := hφ.1 a₁ a ⟨d₂, by rw [hd, ha₁]⟩
    have ha₂_eq : φ a₂ = d₂ := add_left_cancel (a := φ a₁) (by rw [← map_add, ← ha₂, hd, ha₁])
    refine ⟨a₁, a₂, ha₂, ?_, ?_⟩
    · congr 1; exact Subtype.ext (by change classBlockHom φ (φ a₁) = b₁.1; rw [ha₁]; exact hd₁)
    · congr 1; exact Subtype.ext (by change classBlockHom φ (φ a₂) = b₂.1; rw [ha₂_eq]; exact hd₂)

end DivisorTheory

end AddCommMonoid

/-! ### Concrete Witnesses -/

namespace AddSubmonoid

section Witnesses

private lemma zmod2_ext {a b : ZMod 2 →₀ ℕ} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b :=
  Finsupp.ext fun g ↦ by fin_cases g <;> [exact h0; exact h1]

private lemma zmod3_ext {a b : ZMod 3 →₀ ℕ} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) :
    a = b := Finsupp.ext fun g ↦ by fin_cases g <;> [exact h0; exact h1; exact h2]

private lemma zmod3_le {a b : ZMod 3 →₀ ℕ} (h0 : a 0 ≤ b 0) (h1 : a 1 ≤ b 1) (h2 : a 2 ≤ b 2) :
    a ≤ b := fun g ↦ by fin_cases g <;> [exact h0; exact h1; exact h2]

private lemma zeroSum_eq_of_le_of_addIrreducible {G : Type*} [AddCommMonoid G]
    {a : zeroSum G Set.univ} {s : G →₀ ℕ} (ha : AddIrreducible a) (hs : s ∈ zeroSum G Set.univ)
    (hs0 : s ≠ 0) (hle : s ≤ a.1) : a.1 = s := by
  have hrem_mem : a.1 - s ∈ zeroSum G Set.univ := by
    rw [mem_zeroSum_iff]; refine ⟨Set.subset_univ _, ?_⟩
    have hadd := congrArg (fun x : G →₀ ℕ ↦ x.sum fun g n ↦ n • g) (add_tsub_cancel_of_le hle)
    rwa [finsupp_sum_nsmul_add, (mem_zeroSum_iff.mp hs).2,
      (mem_zeroSum_iff.mp a.2).2, zero_add] at hadd
  let rem : zeroSum G Set.univ := ⟨a.1 - s, hrem_mem⟩
  have hdec : a = ⟨s, hs⟩ + rem := Subtype.ext (add_tsub_cancel_of_le hle).symm
  rcases (addIrreducible_iff_of_subsingleton_addUnits.mp ha).2 ⟨s, hs⟩ rem hdec with h1 | h2
  · exact absurd (congrArg Subtype.val h1) hs0
  · have hdec' : a = ⟨s, hs⟩ := by rw [h2, add_zero] at hdec; exact hdec
    exact congrArg Subtype.val hdec'

private lemma addIrreducible_zeroSum_univ_of_minimal {G : Type*} [AddCommMonoid G]
    {a : zeroSum G Set.univ} (ha0 : a ≠ 0)
    (hmin : ∀ s : zeroSum G Set.univ, s ≠ 0 → s.1 ≤ a.1 → s = a) : AddIrreducible a := by
  rw [addIrreducible_iff_of_subsingleton_addUnits]
  refine ⟨ha0, fun u v huv ↦ ?_⟩
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  · right; rw [hmin u hu0 (huv ▸ le_self_add)] at huv
    exact add_left_cancel (a := a) (huv.symm.trans (add_zero a).symm)

/-- `AddSubmonoid.zeroSum (ZMod 2) Set.univ` is an affine additive monoid. -/
theorem isAffineAddMonoid_zeroSum_zmod_two :
    IsAffineAddMonoid (zeroSum (ZMod 2) Set.univ) := inferInstance

/-- `AddSubmonoid.zeroSum (ZMod 2) Set.univ` is completely integrally closed. -/
theorem isCompletelyIntegrallyClosedAddMonoid_zeroSum_zmod_two :
    IsCompletelyIntegrallyClosedAddMonoid (zeroSum (ZMod 2) Set.univ) := inferInstance

/-- Membership characterization for `AddSubmonoid.zeroSum (ZMod 2) Set.univ`. -/
lemma mem_zeroSum_zmod_two_iff (s : ZMod 2 →₀ ℕ) :
    s ∈ zeroSum (ZMod 2) Set.univ ↔ 2 ∣ s 1 := by
  rw [mem_zeroSum_iff]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum : s.sum (fun g n ↦ n • g) = ((s 1 : ℕ) : ZMod 2) := by
    rw [Finsupp.sum_fintype _ _ (fun g ↦ zero_nsmul g), huniv, Finset.sum_pair (by decide)]; simp
  rw [hsum, ZMod.natCast_eq_zero_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.subset_univ _, h⟩⟩

/-- Membership of `Finsupp.single (0 : ZMod 2) 1` in `AddSubmonoid.zeroSum (ZMod 2) Set.univ`. -/
lemma single_zero_one_mem_zeroSum_zmod_two :
    Finsupp.single (0 : ZMod 2) 1 ∈ zeroSum (ZMod 2) Set.univ :=
  (mem_zeroSum_zmod_two_iff _).mpr (by rw [Finsupp.single_eq_of_ne (by decide)]; exact dvd_zero 2)

/-- Membership of `Finsupp.single (1 : ZMod 2) 2` in `AddSubmonoid.zeroSum (ZMod 2) Set.univ`. -/
lemma single_one_two_mem_zeroSum_zmod_two :
    Finsupp.single (1 : ZMod 2) 2 ∈ zeroSum (ZMod 2) Set.univ :=
  (mem_zeroSum_zmod_two_iff _).mpr (by rw [Finsupp.single_eq_same])

/-- The additive atoms of `AddSubmonoid.zeroSum (ZMod 2) Set.univ` are precisely
`Finsupp.single 0 1` and `Finsupp.single 1 2`. -/
theorem addAtomSet_zeroSum_zmod_two :
    addAtomSet (zeroSum (ZMod 2) Set.univ) =
      {⟨Finsupp.single 0 1, single_zero_one_mem_zeroSum_zmod_two⟩,
        ⟨Finsupp.single 1 2, single_one_two_mem_zeroSum_zmod_two⟩} := by
  ext ⟨a, ha⟩
  simp only [mem_addAtomSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hne2 : ∀ {s : zeroSum (ZMod 2) Set.univ}, s ≠ 0 → s.1 0 ≠ 0 ∨ s.1 1 ≠ 0 := fun {s} hs ↦ by
    by_contra! h; exact hs (Subtype.ext (zmod2_ext h.1 h.2))
  constructor
  · intro hirr; have ha_ne : a ≠ 0 := fun h0 ↦ hirr.ne_zero (Subtype.ext h0)
    by_cases ha0 : 0 < a 0
    · exact Or.inl (zeroSum_eq_of_le_of_addIrreducible hirr single_zero_one_mem_zeroSum_zmod_two
        (Finsupp.single_ne_zero.mpr one_ne_zero) (Finsupp.single_le_iff.mpr ha0))
    · right; have ha1_ne : a 1 ≠ 0 := fun h1 ↦ ha_ne (zmod2_ext (Nat.eq_zero_of_not_pos ha0) h1)
      exact zeroSum_eq_of_le_of_addIrreducible hirr single_one_two_mem_zeroSum_zmod_two
        (Finsupp.single_ne_zero.mpr (by decide)) (Finsupp.single_le_iff.mpr (Nat.le_of_dvd
          (Nat.pos_of_ne_zero ha1_ne) ((mem_zeroSum_zmod_two_iff a).mp ha)))
  · rintro (rfl | rfl) <;> refine addIrreducible_zeroSum_univ_of_minimal
        (Subtype.coe_ne_coe.mp (Finsupp.single_ne_zero.mpr (by decide))) fun s hs hle ↦ ?_
    · have hs0 := hle 0; have hs1 := hle 1; have hne := hne2 hs
      rw [Finsupp.single_eq_same] at hs0; rw [Finsupp.single_eq_of_ne h10] at hs1
      exact Subtype.ext (zmod2_ext (by rw [Finsupp.single_eq_same]; omega)
        (by rw [Finsupp.single_eq_of_ne h10]; omega))
    · have hs0 := hle 0; have hs1 := hle 1; have hne := hne2 hs
      have hdvd : 2 ∣ s.1 1 := (mem_zeroSum_zmod_two_iff s.1).mp s.2
      rw [Finsupp.single_eq_of_ne h10.symm] at hs0; rw [Finsupp.single_eq_same] at hs1
      exact Subtype.ext (zmod2_ext (by rw [Finsupp.single_eq_of_ne h10.symm]; omega)
        (by rw [Finsupp.single_eq_same]; omega))

/-- `AddSubmonoid.zeroSum (ZMod 3) Set.univ` is an affine additive monoid. -/
theorem isAffineAddMonoid_zeroSum_zmod_three :
    IsAffineAddMonoid (zeroSum (ZMod 3) Set.univ) := inferInstance

/-- `AddSubmonoid.zeroSum (ZMod 3) Set.univ` is completely integrally closed. -/
theorem isCompletelyIntegrallyClosedAddMonoid_zeroSum_zmod_three :
    IsCompletelyIntegrallyClosedAddMonoid (zeroSum (ZMod 3) Set.univ) := inferInstance

/-- Membership characterization for `AddSubmonoid.zeroSum (ZMod 3) Set.univ`. -/
lemma mem_zeroSum_zmod_three_iff (s : ZMod 3 →₀ ℕ) :
    s ∈ zeroSum (ZMod 3) Set.univ ↔ 3 ∣ s 1 + 2 * s 2 := by
  rw [mem_zeroSum_iff]
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hsum : s.sum (fun g n ↦ n • g) = ((s 1 + 2 * s 2 : ℕ) : ZMod 3) := by
    rw [Finsupp.sum_fintype _ _ (fun g ↦ zero_nsmul g), huniv,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; push_cast; ring
  rw [hsum, ZMod.natCast_eq_zero_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨Set.subset_univ _, h⟩⟩

/-- Membership of `Finsupp.single (0 : ZMod 3) 1` in `AddSubmonoid.zeroSum (ZMod 3) Set.univ`. -/
lemma single_zero_one_mem_zeroSum_zmod_three :
    Finsupp.single (0 : ZMod 3) 1 ∈ zeroSum (ZMod 3) Set.univ :=
  (mem_zeroSum_zmod_three_iff _).mpr (by
    rw [Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide)]; decide)

/-- Membership of `Finsupp.single (1 : ZMod 3) 3` in `AddSubmonoid.zeroSum (ZMod 3) Set.univ`. -/
lemma single_one_three_mem_zeroSum_zmod_three :
    Finsupp.single (1 : ZMod 3) 3 ∈ zeroSum (ZMod 3) Set.univ :=
  (mem_zeroSum_zmod_three_iff _).mpr (by
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]; decide)

/-- Membership of `Finsupp.single (2 : ZMod 3) 3` in `AddSubmonoid.zeroSum (ZMod 3) Set.univ`. -/
lemma single_two_three_mem_zeroSum_zmod_three :
    Finsupp.single (2 : ZMod 3) 3 ∈ zeroSum (ZMod 3) Set.univ :=
  (mem_zeroSum_zmod_three_iff _).mpr (by
    rw [Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same]; decide)

/-- Membership of `Finsupp.single (1 : ZMod 3) 1 + Finsupp.single 2 1` in
`AddSubmonoid.zeroSum (ZMod 3) Set.univ`. -/
lemma pair_one_two_mem_zeroSum_zmod_three :
    Finsupp.single (1 : ZMod 3) 1 + Finsupp.single 2 1 ∈ zeroSum (ZMod 3) Set.univ :=
  (mem_zeroSum_zmod_three_iff _).mpr (by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide)]; decide)

private lemma zmod3_atom_of_vals {a : zeroSum (ZMod 3) Set.univ}
    {n₀ n₁ n₂ : ℕ} (h0 : a.1 0 = n₀) (h1 : a.1 1 = n₁) (h2 : a.1 2 = n₂)
    (hne : n₀ ≠ 0 ∨ n₁ ≠ 0 ∨ n₂ ≠ 0)
    (hmin : ∀ x₀ x₁ x₂ : ℕ, x₀ ≤ n₀ → x₁ ≤ n₁ → x₂ ≤ n₂ → 3 ∣ x₁ + 2 * x₂ →
      x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ x₂ ≠ 0 → x₀ = n₀ ∧ x₁ = n₁ ∧ x₂ = n₂) : AddIrreducible a := by
  refine addIrreducible_zeroSum_univ_of_minimal (fun ha0 ↦ by
    have hz : ∀ g : ZMod 3, a.1 g = 0 := fun g ↦ by rw [congrArg Subtype.val ha0]; rfl
    rcases hne with h | h | h
    · exact h (h0 ▸ hz 0)
    · exact h (h1 ▸ hz 1)
    · exact h (h2 ▸ hz 2)) fun s hs hle ↦ ?_
  have hsne : s.1 0 ≠ 0 ∨ s.1 1 ≠ 0 ∨ s.1 2 ≠ 0 := by
    by_contra! h; exact hs (Subtype.ext (zmod3_ext h.1 h.2.1 h.2.2))
  obtain ⟨e0, e1, e2⟩ := hmin (s.1 0) (s.1 1) (s.1 2) (h0 ▸ hle 0) (h1 ▸ hle 1) (h2 ▸ hle 2)
    ((mem_zeroSum_zmod_three_iff s.1).mp s.2) hsne
  exact Subtype.ext (zmod3_ext (e0.trans h0.symm) (e1.trans h1.symm) (e2.trans h2.symm))

/-- The additive atoms of `AddSubmonoid.zeroSum (ZMod 3) Set.univ` are precisely
`single 0 1`, `single 1 3`, `single 2 3`, and `single 1 1 + single 2 1`. -/
theorem addAtomSet_zeroSum_zmod_three :
    addAtomSet (zeroSum (ZMod 3) Set.univ) =
      {⟨Finsupp.single 0 1, single_zero_one_mem_zeroSum_zmod_three⟩,
        ⟨Finsupp.single 1 3, single_one_three_mem_zeroSum_zmod_three⟩,
        ⟨Finsupp.single 2 3, single_two_three_mem_zeroSum_zmod_three⟩,
        ⟨Finsupp.single 1 1 + Finsupp.single 2 1, pair_one_two_mem_zeroSum_zmod_three⟩} := by
  ext ⟨a, ha⟩
  simp only [mem_addAtomSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  constructor
  · intro hirr; have ha_ne : a ≠ 0 := fun h0 ↦ hirr.ne_zero (Subtype.ext h0)
    have hdvd : 3 ∣ a 1 + 2 * a 2 := (mem_zeroSum_zmod_three_iff a).mp ha
    by_cases ha0 : 0 < a 0
    · exact Or.inl (zeroSum_eq_of_le_of_addIrreducible hirr single_zero_one_mem_zeroSum_zmod_three
        (Finsupp.single_ne_zero.mpr one_ne_zero) (Finsupp.single_le_iff.mpr ha0))
    · right; by_cases ha1 : 0 < a 1
      · by_cases ha2 : 0 < a 2
        · right; right
          exact zeroSum_eq_of_le_of_addIrreducible hirr pair_one_two_mem_zeroSum_zmod_three
            (fun h0 ↦ by
              have h := DFunLike.congr_fun h0 1
              simp [Finsupp.single_eq_of_ne h21.symm] at h)
            (zmod3_le (by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h10.symm,
              Finsupp.single_eq_of_ne h20.symm]; exact Nat.zero_le _)
              (by rw [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne h21.symm]; exact ha1)
              (by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h21,
                Finsupp.single_eq_same]; exact ha2))
        · left; rw [Nat.eq_zero_of_not_pos ha2, mul_zero, add_zero] at hdvd
          exact zeroSum_eq_of_le_of_addIrreducible hirr single_one_three_mem_zeroSum_zmod_three
            (Finsupp.single_ne_zero.mpr (by decide))
            (Finsupp.single_le_iff.mpr (Nat.le_of_dvd ha1 hdvd))
      · right; left
        have ha2_ne : a 2 ≠ 0 := fun h2 ↦
          ha_ne (zmod3_ext (Nat.eq_zero_of_not_pos ha0) (Nat.eq_zero_of_not_pos ha1) h2)
        rw [Nat.eq_zero_of_not_pos ha1, zero_add] at hdvd
        exact zeroSum_eq_of_le_of_addIrreducible hirr single_two_three_mem_zeroSum_zmod_three
          (Finsupp.single_ne_zero.mpr (by decide)) (Finsupp.single_le_iff.mpr (Nat.le_of_dvd
            (Nat.pos_of_ne_zero ha2_ne) (Nat.Coprime.dvd_of_dvd_mul_left (by decide) hdvd)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact zmod3_atom_of_vals Finsupp.single_eq_same (Finsupp.single_eq_of_ne h10)
        (Finsupp.single_eq_of_ne h20) (Or.inl one_ne_zero) fun _ _ _ _ _ _ _ _ ↦ by omega
    · exact zmod3_atom_of_vals (Finsupp.single_eq_of_ne h10.symm) Finsupp.single_eq_same
        (Finsupp.single_eq_of_ne h21) (Or.inr (Or.inl (by decide))) fun _ _ _ _ _ _ _ _ ↦ by omega
    · exact zmod3_atom_of_vals (Finsupp.single_eq_of_ne h20.symm) (Finsupp.single_eq_of_ne h21.symm)
        Finsupp.single_eq_same (Or.inr (Or.inr (by decide))) fun _ _ _ _ _ _ _ _ ↦ by omega
    · exact zmod3_atom_of_vals (by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h10.symm, Finsupp.single_eq_of_ne h20.symm])
        (by rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h21.symm]; rfl)
        (by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h21, Finsupp.single_eq_same])
        (Or.inr (Or.inl one_ne_zero)) fun _ _ _ _ _ _ _ _ ↦ by omega

/-- `AddSubmonoid.zeroSum (ZMod 3) Set.univ` is not half-factorial:
`single 1 3 + single 2 3 = 3 • (single 1 1 + single 2 1)` has factorization lengths `2` and `3`. -/
theorem not_isHalfFactorialAddMonoid_zeroSum_zmod_three :
    ¬ IsHalfFactorialAddMonoid (zeroSum (ZMod 3) Set.univ) := by
  intro hhf
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  let a₁ : zeroSum (ZMod 3) Set.univ :=
    ⟨Finsupp.single 1 3, single_one_three_mem_zeroSum_zmod_three⟩
  let a₂ : zeroSum (ZMod 3) Set.univ :=
    ⟨Finsupp.single 2 3, single_two_three_mem_zeroSum_zmod_three⟩
  let a₃ : zeroSum (ZMod 3) Set.univ :=
    ⟨Finsupp.single 1 1 + Finsupp.single 2 1, pair_one_two_mem_zeroSum_zmod_three⟩
  have ha₁ : AddIrreducible a₁ := by
    rw [← mem_addAtomSet_iff, addAtomSet_zeroSum_zmod_three]; simp [a₁]
  have ha₂ : AddIrreducible a₂ := by
    rw [← mem_addAtomSet_iff, addAtomSet_zeroSum_zmod_three]; simp [a₂]
  have ha₃ : AddIrreducible a₃ := by
    rw [← mem_addAtomSet_iff, addAtomSet_zeroSum_zmod_three]; simp [a₃]
  have heq : a₁ + a₂ = 3 • a₃ := Subtype.ext (zmod3_ext
    (by simp [a₁, a₂, a₃, Finsupp.single_eq_of_ne h10.symm, Finsupp.single_eq_of_ne h20.symm])
    (by simp [a₁, a₂, a₃, Finsupp.single_eq_of_ne h21.symm])
    (by simp [a₁, a₂, a₃, Finsupp.single_eq_of_ne h21]))
  have hlen2 : 2 ∈ addFactorizationLengths (a₁ + a₂) := add_mem_addFactorizationLengths_add
    (PaperLib.AddIrreducible.addFactorizationLengths_eq ha₁ ▸ Set.mem_singleton 1)
    (PaperLib.AddIrreducible.addFactorizationLengths_eq ha₂ ▸ Set.mem_singleton 1)
  have hlen3 : 3 ∈ addFactorizationLengths (a₁ + a₂) := by
    rw [heq, mem_addFactorizationLengths_iff]
    let r₃ : {b : ReducedAddMonoid (zeroSum (ZMod 3) Set.univ) // AddIrreducible b} :=
      ⟨toReduced a₃, addIrreducible_toReduced_iff.mpr ha₃⟩
    refine ⟨Finsupp.single r₃ 3, ?_, addFactorizationLength_single r₃ 3⟩
    rw [mem_addFactorizationsOf_iff, addFactorizationMap_single, map_nsmul]
  exact absurd (hhf.subsingleton_lengths (a₁ + a₂) hlen2 hlen3) (by decide)

end Witnesses

end AddSubmonoid
