module

public import PaperLib.SetTheory.Cardinal.AronszajnTree
public import PaperLib.SetTheory.Cardinal.WeaklyCompactPartition
public import PaperLib.SetTheory.Combinatorics.HajnalAronszajnWalk
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Order.SuccPred.Limit
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Special Aronszajn Trees, Todorčević's Minimal Walks, and Sierpiński's Coloring on $\omega_1$

Develops (under standard Lean axioms) the classical theory of special Aronszajn trees,
Todorčević's method of minimal walks along a ladder system
(`PaperLib.SetTheory.MinimalWalk.IsLadderSystem`) on $\omega_1$, the comparison hierarchy among
special Aronszajn, Suslin, and Kurepa trees, and Sierpiński's explicit non-Ramsey coloring
witnessing $\omega_1 \not\to (\omega_1)^2_2$:

1. **Special trees and Aronszajn's rational construction**: `IsSpecialTree`,
   `IsSpecialAronszajnTree`, rational embedding characterization, non-Suslinity, the concrete
   bounded rational sequence tree `aronszajnRatSubtree`, `aronszajn_existsSpecialOmega1Tree_inZFC`,
   and `not_hasTreeProperty_aleph_one`.
2. **Todorčević minimal walks on $\omega_1$**: building on
   `PaperLib.SetTheory.MinimalWalk.IsLadderSystem`, `walkStep`, and `walkRho2`, defines the
   endpoint-free walk `minimalWalk`, `stepWeight`, `rhoZero`, `rhoOne`, prefix factorization,
   finite-to-one and mod-finite coherence (`todorcevicMinimalWalk_rhoZero_coherence`), and the
   minimal-walk Aronszajn tree `minimalWalkTree`.
3. **Tree hierarchy comparisons**: `kurepaSuslin_treeHierarchy_comparisons`.
4. **Sierpiński's coloring**: `sierpinskiColoring`, countable monochromatic sets, and
   `sierpinskiColoring_omega1_nonRamsey`.
-/

public section

universe u

open Cardinal Ordinal

namespace PaperLib.SetTheory.SpecialTree

/-- The canonical well-ordered set of countable ordinals `(Cardinal.aleph.{u} 1).ord.ToType`
in universe `u`. -/
abbrev Omega1 : Type u := (Cardinal.aleph.{u} 1).ord.ToType

/-! ### 1. Special Trees and Aronszajn's Bounded-Rational Construction -/

section SpecialTrees

/-- A partial order `T` is **special** (`IsSpecialTree T`) if it is covered by countably many
tree antichains. -/
def IsSpecialTree (T : Type u) [PartialOrder T] : Prop :=
  ∃ A : ℕ → Set T, (∀ n : ℕ, Order.IsTreeAntichain (A n)) ∧ (⋃ n : ℕ, A n) = Set.univ

theorem isSpecialTree_def (T : Type u) [PartialOrder T] :
    IsSpecialTree T =
      (∃ A : ℕ → Set T, (∀ n : ℕ, Order.IsTreeAntichain (A n)) ∧ (⋃ n : ℕ, A n) = Set.univ) := by
  rfl

/-- A partial order `T` is a **special Aronszajn tree** if it is both an Aronszajn tree and a
special tree. -/
def IsSpecialAronszajnTree (T : Type u) [PartialOrder T] : Prop :=
  Order.IsAronszajnTree T ∧ IsSpecialTree T

theorem isSpecialAronszajnTree_def (T : Type u) [PartialOrder T] :
    IsSpecialAronszajnTree T = (Order.IsAronszajnTree T ∧ IsSpecialTree T) := by
  rfl

variable {T : Type u} [PartialOrder T]

@[grind =]
theorem isSpecialTree_iff :
    IsSpecialTree T ↔
      ∃ A : ℕ → Set T, (∀ n : ℕ, Order.IsTreeAntichain (A n)) ∧ (⋃ n : ℕ, A n) = Set.univ :=
  Iff.rfl

/-- A partial order `T` is special iff there is a map `f : T → ℕ` separating pairs `x < y`. -/
theorem isSpecialTree_iff_exists_nat_ne_of_lt :
    IsSpecialTree T ↔ ∃ f : T → ℕ, ∀ x y : T, x < y → f x ≠ f y := by
  classical
  constructor
  · rintro ⟨A, hA, hcov⟩
    have hex : ∀ x : T, ∃ n : ℕ, x ∈ A n := fun x ↦ Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    refine ⟨fun x ↦ (hex x).choose, fun x y hxy hEq ↦ ?_⟩
    dsimp only at hEq
    exact hA (hex x).choose (hex x).choose_spec (hEq.symm ▸ (hex y).choose_spec) hxy.ne hxy.le
  · rintro ⟨f, hf⟩
    refine ⟨fun n ↦ {x : T | f x = n}, fun _ x hx y hy hne hle ↦
      hf x y (lt_of_le_of_ne hle hne) (hx.trans hy.symm),
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨f x, rfl⟩⟩

/-- Any partial order admitting a strictly increasing map into `ℚ` is special. -/
theorem isSpecialTree_of_strictMono_rat {f : T → ℚ} (hf : StrictMono f) : IsSpecialTree T :=
  isSpecialTree_iff_exists_nat_ne_of_lt.mpr
    ⟨fun x ↦ Encodable.encode (f x), fun _ _ hxy hEq ↦ (hf hxy).ne (Encodable.encode_injective hEq)⟩

/-- Every chain in a special partial order is countable. -/
theorem IsSpecialTree.countable_of_isTreeChain (h : IsSpecialTree T) {C : Set T}
    (hC : Order.IsTreeChain C) : C.Countable := by
  obtain ⟨f, hf⟩ := isSpecialTree_iff_exists_nat_ne_of_lt.mp h
  refine Set.countable_of_injective_of_countable_image (f := f) (fun x hx y hy hEq ↦ ?_)
    (Set.countable_univ.mono (Set.subset_univ _))
  by_contra hne
  rcases Order.isTreeChain_iff.mp hC hx hy hne with hxy | hyx
  · exact hf x y (lt_of_le_of_ne hxy hne) hEq
  · exact hf y x (lt_of_le_of_ne hyx (Ne.symm hne)) hEq.symm

/-- A partial order `T` is special iff it admits a strictly increasing map into `ℚ`. -/
theorem isSpecialTree_iff_exists_strictMono_rat :
    IsSpecialTree T ↔ ∃ f : T → ℚ, StrictMono f := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hf⟩ ↦ isSpecialTree_of_strictMono_rat hf⟩
  obtain ⟨c, hc⟩ := isSpecialTree_iff_exists_nat_ne_of_lt.mp h
  let term : Set ℕ → ℕ → ℝ := fun S n ↦ if n ∈ S then ((1 : ℝ) / 2) ^ n else 0
  have hsum : ∀ S : Set ℕ, Summable (term S) := fun S ↦
    Summable.of_nonneg_of_le (fun n ↦ by dsimp [term]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [term]; split_ifs; exacts [le_rfl, by positivity]) summable_geometric_two
  have hlt_sg : ∀ x : T, ∑' n, term (c '' Set.Iio x) n < ∑' n, term (c '' Set.Iic x) n := fun x ↦
    (hsum _).tsum_lt_tsum (i := c x) (fun n ↦ by
      dsimp [term]
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (Set.image_mono Set.Iio_subset_Iic_self h1))
      · positivity
      · exact le_rfl)
      (by
        have hnot : c x ∉ c '' Set.Iio x := fun ⟨y, hy, hyEq⟩ ↦ hc y x hy hyEq
        have hmem : c x ∈ c '' Set.Iic x := ⟨x, le_rfl, rfl⟩
        simp only [term, hnot, ↓reduceIte, hmem]; positivity) (hsum _)
  have hle_gs : ∀ {y x : T}, y < x →
      ∑' n, term (c '' Set.Iic y) n ≤ ∑' n, term (c '' Set.Iio x) n := fun {y x} hyx ↦
    (hsum _).tsum_le_tsum (fun n ↦ by
      dsimp [term]
      split_ifs with h1 h2
      · exact le_rfl
      · rcases h1 with ⟨z, hz, rfl⟩; exact False.elim (h2 ⟨z, hz.trans_lt hyx, rfl⟩)
      · positivity
      · exact le_rfl) (hsum _)
  choose f hf_lt hf_gt using fun x : T ↦ exists_rat_btwn (hlt_sg x)
  exact ⟨f, fun y x hyx ↦ Rat.cast_lt.mp ((hf_gt y).trans ((hle_gs hyx).trans_lt (hf_lt x)))⟩

@[simp, grind =]
theorem isSpecialAronszajnTree_iff :
    IsSpecialAronszajnTree T ↔ Order.IsAronszajnTree T ∧ IsSpecialTree T :=
  Iff.rfl

theorem IsSpecialAronszajnTree.isAronszajnTree (h : IsSpecialAronszajnTree T) :
    Order.IsAronszajnTree T := h.1

theorem IsSpecialAronszajnTree.isSpecialTree (h : IsSpecialAronszajnTree T) :
    IsSpecialTree T := h.2

theorem IsSpecialAronszajnTree.isOmega1Tree (h : IsSpecialAronszajnTree T) :
    Order.IsOmega1Tree T := h.1.isOmega1Tree

theorem IsSpecialAronszajnTree.isSetTheoreticTree (h : IsSpecialAronszajnTree T) :
    Order.IsSetTheoreticTree T := h.1.isSetTheoreticTree

/-- A special Aronszajn tree is never a Suslin tree. -/
theorem IsSpecialAronszajnTree.not_isSuslinTree (h : IsSpecialAronszajnTree T) :
    ¬ Order.IsSuslinTree T := by
  intro hsus
  obtain ⟨A, hA, hcov⟩ := h.isSpecialTree
  have huniv : (Set.univ : Set T).Countable :=
    hcov ▸ Set.countable_iUnion fun n ↦ (Order.isSuslinTree_iff.mp hsus).2.2.2 (A n) (hA n)
  exact (not_countable_iff.mpr h.isAronszajnTree.uncountable) (Set.countable_univ_iff.mp huniv)

end SpecialTrees

section Omega1Helpers

private lemma countable_Iio_omega1 (α : Omega1.{u}) : Countable (Set.Iio α) := by
  rw [← Cardinal.mk_le_aleph0_iff, ← Ordinal.card_type (α := Set.Iio α) LT.lt, Ordinal.type_Iio_lt]
  have hlt : (Ordinal.typein (α := Omega1.{u}) LT.lt α).card < Cardinal.aleph.{u} 1 :=
    Cardinal.lt_ord.mp (Ordinal.typein_lt_self α)
  exact Order.le_of_lt_succ (by simpa [Cardinal.succ_aleph0] using hlt)

private lemma noMaxOrder_omega1 : NoMaxOrder Omega1.{u} :=
  Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)

private noncomputable def omega1Bot : Omega1.{u} :=
  Ordinal.ToType.mk ⟨0, Set.mem_Iio.mpr (by
    rw [Cardinal.lt_ord, Ordinal.card_zero]; exact Cardinal.aleph_pos 1)⟩

private lemma omega1Bot_le (α : Omega1.{u}) : omega1Bot.{u} ≤ α := by
  change Ordinal.ToType.mk ⟨0, _⟩ ≤ α
  rw [← (Ordinal.ToType.mk (o := (Cardinal.aleph.{u} 1).ord)).apply_symm_apply α,
    (Ordinal.ToType.mk (o := (Cardinal.aleph.{u} 1).ord)).le_iff_le]
  exact Subtype.mk_le_mk.mpr _root_.zero_le

private lemma isMin_omega1Bot : IsMin (omega1Bot.{u}) := fun _ _ ↦ omega1Bot_le _

private lemma isMin_iff_eq_omega1Bot {α : Omega1.{u}} : IsMin α ↔ α = omega1Bot.{u} :=
  ⟨fun h ↦ le_antisymm (h (omega1Bot_le α)) (omega1Bot_le α), fun h ↦ h ▸ isMin_omega1Bot⟩

private lemma exists_lt_of_finite_lt_isSuccLimit {α : Omega1.{u}} (hlim : Order.IsSuccLimit α)
    {S : Set Omega1.{u}} (hfin : S.Finite) (hlt : ∀ x ∈ S, x < α) :
    ∃ δ : Omega1.{u}, δ < α ∧ ∀ x ∈ S, x < δ := by
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨omega1Bot.{u}, lt_of_le_of_ne (omega1Bot_le α) fun h ↦
      hlim.not_isMin (h ▸ isMin_omega1Bot), fun _ hx ↦ False.elim hx⟩
  · have hne_fs : hfin.toFinset.Nonempty := ⟨x₀, hfin.mem_toFinset.mpr hx₀⟩
    let m := hfin.toFinset.max' hne_fs
    exact ⟨Order.succ m, hlim.succ_lt (hlt m (hfin.mem_toFinset.mp (Finset.max'_mem _ hne_fs))),
      fun x hx ↦ (Finset.le_max' _ x (hfin.mem_toFinset.mpr hx)).trans_lt (Order.lt_succ m)⟩

private lemma exists_cofinal_seq_below {lam : Omega1.{u}} (hlim : Order.IsSuccLimit lam)
    (γ : Omega1.{u}) (hγ : γ < lam) :
    ∃ β : ℕ → Omega1.{u}, β 0 = γ ∧ StrictMono β ∧ (∀ n : ℕ, β n < lam) ∧
      (∀ δ : Omega1.{u}, δ < lam → ∃ n : ℕ, δ < β n) := by
  have : Countable (Set.Iio lam) := countable_Iio_omega1 lam
  have : Nonempty (Set.Iio lam) := ⟨⟨γ, hγ⟩⟩
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio lam)
  let β : ℕ → Omega1.{u} := Nat.rec γ fun n prev ↦ max (Order.succ prev) (e n).1
  have hlt : ∀ n : ℕ, β n < lam := fun n ↦
    Nat.rec hγ (fun k ih ↦ max_lt (hlim.succ_lt ih) (e k).2) n
  have hmono : StrictMono β :=
    strictMono_nat_of_lt_succ fun n ↦ (Order.lt_succ (β n)).trans_le (le_max_left _ _)
  refine ⟨β, rfl, hmono, hlt, fun δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ := he ⟨δ, hδ⟩
  have hle : δ ≤ β (n + 1) := (congrArg Subtype.val hn).symm.le.trans (le_max_right _ _)
  exact ⟨n + 2, hle.trans_lt (hmono (Nat.lt_succ_self (n + 1)))⟩

end Omega1Helpers

section AronszajnRationalConstruction

private noncomputable def ratSingleton (q : ℚ) : Order.EndExtensionTree Omega1.{u} ℚ :=
  ⟨Order.succ omega1Bot.{u}, fun _ ↦ q⟩

private lemma ratSingleton_len (q : ℚ) :
    (ratSingleton.{u} q).len = Order.succ omega1Bot.{u} := rfl

private def IsStrictMonoSeq (s : Order.EndExtensionTree Omega1.{u} ℚ) : Prop :=
  ∀ ⦃i j : Omega1.{u}⦄ (hi : i < s.len) (hj : j < s.len), i < j →
    s.val ⟨i, hi⟩ < s.val ⟨j, hj⟩

private noncomputable def topRat (s : Order.EndExtensionTree Omega1.{u} ℚ) : ℚ := by
  classical
  exact if h : ∃ γ : Omega1.{u}, s.len = Order.succ γ then
    have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
    s.val ⟨h.choose, Set.mem_Iio.mpr (lt_of_lt_of_eq (Order.lt_succ h.choose) h.choose_spec.symm)⟩
  else 0

private lemma topRat_of_len_succ {s : Order.EndExtensionTree Omega1.{u} ℚ} {γ : Omega1.{u}}
    (hslen : s.len = Order.succ γ) :
    have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
    topRat s = s.val ⟨γ, Set.mem_Iio.mpr (lt_of_lt_of_eq (Order.lt_succ γ) hslen.symm)⟩ := by
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  classical
  have h : ∃ δ : Omega1.{u}, s.len = Order.succ δ := ⟨γ, hslen⟩
  simp only [topRat, h, ↓reduceDIte]
  exact congrArg s.val (Subtype.ext (Order.succ_eq_succ_iff.mp (h.choose_spec.symm.trans hslen)))

private lemma topRat_snoc (s : Order.EndExtensionTree Omega1.{u} ℚ) (q : ℚ) :
    topRat (s.snoc q) = q := by
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  rw [topRat_of_len_succ (Order.EndExtensionTree.snoc_len s q)]
  exact Order.EndExtensionTree.snoc_val_self s q

private lemma topRat_lt_of_lt {s t : Order.EndExtensionTree Omega1.{u} ℚ}
    (hst : s < t) {γ δ : Omega1.{u}} (hs : s.len = Order.succ γ) (ht : t.len = Order.succ δ)
    (ht_mono : IsStrictMonoSeq t) : topRat s < topRat t := by
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  rw [topRat_of_len_succ hs, topRat_of_len_succ ht]
  have hγδ : γ < δ := Order.succ_lt_succ_iff.mp (hs ▸ ht ▸ Order.EndExtensionTree.len_lt_of_lt hst)
  have hγs : γ < s.len := hs.symm ▸ Order.lt_succ γ
  have hγt : γ < t.len := hγs.trans (Order.EndExtensionTree.len_lt_of_lt hst)
  rw [Order.EndExtensionTree.val_eq_of_le hst.le hγs]
  exact ht_mono hγt (ht.symm ▸ Order.lt_succ δ) hγδ

private def RatGoodPrefix (lam : Omega1.{u})
    (prev : ∀ δ : Omega1.{u}, δ < lam → Set (Order.EndExtensionTree Omega1.{u} ℚ)) : Prop :=
  (∀ (δ : Omega1.{u}) (hδ : δ < lam), (prev δ hδ).Nonempty ∧ (prev δ hδ).Countable) ∧
  (∀ (δ : Omega1.{u}) (hδ : δ < lam) (s : Order.EndExtensionTree Omega1.{u} ℚ),
    s ∈ prev δ hδ → s.len = Order.succ δ) ∧
  (∀ (δ : Omega1.{u}) (hδ : δ < lam) (s : Order.EndExtensionTree Omega1.{u} ℚ),
    s ∈ prev δ hδ → IsStrictMonoSeq s) ∧
  (∀ (δ₁ δ₂ : Omega1.{u}) (hδ₂ : δ₂ < lam) (h₁₂ : δ₁ ≤ δ₂)
    (s : Order.EndExtensionTree Omega1.{u} ℚ) (_hs : s ∈ prev δ₂ hδ₂)
    (hlen : Order.succ δ₁ ≤ s.len),
    s.restrict (Order.succ δ₁) hlen ∈ prev δ₁ (h₁₂.trans_lt hδ₂)) ∧
  (∀ (δ₁ δ₂ : Omega1.{u}) (hδ₂ : δ₂ < lam) (h₁₂ : δ₁ < δ₂)
    (s : Order.EndExtensionTree Omega1.{u} ℚ) (_hs : s ∈ prev δ₁ (h₁₂.trans hδ₂)) (q : ℚ),
    topRat s < q → ∃ t ∈ prev δ₂ hδ₂, s ≤ t ∧ topRat t < q)

private noncomputable def ratLimitApproxSeq (lam : Omega1.{u})
    (prev : ∀ δ : Omega1.{u}, δ < lam → Set (Order.EndExtensionTree Omega1.{u} ℚ))
    (hgood : RatGoodPrefix lam prev) (γ : Omega1.{u}) (hγ : γ < lam)
    (s : Order.EndExtensionTree Omega1.{u} ℚ) (hs : s ∈ prev γ hγ) (qTarget : ℚ)
    (hq : topRat s < qTarget) (β : ℕ → Omega1.{u}) (hβ0 : β 0 = γ)
    (hβ_mono : StrictMono β) (hβ_lt : ∀ n : ℕ, β n < lam) :
    ∀ n : ℕ,
      {x : Order.EndExtensionTree Omega1.{u} ℚ // x ∈ prev (β n) (hβ_lt n) ∧ topRat x < qTarget}
  | 0 => ⟨s, hβ0 ▸ hs, hq⟩
  | n + 1 =>
    let un := ratLimitApproxSeq lam prev hgood γ hγ s hs qTarget hq β hβ0 hβ_mono hβ_lt n
    let hEx := hgood.2.2.2.2 (β n) (β (n + 1)) (hβ_lt (n + 1))
      (hβ_mono (Nat.lt_succ_self n)) un.1 un.2.1 qTarget un.2.2
    ⟨Classical.choose hEx, (Classical.choose_spec hEx).1, (Classical.choose_spec hEx).2.2⟩

private lemma ratLimitApproxSeq_mono (lam : Omega1.{u})
    (prev : ∀ δ : Omega1.{u}, δ < lam → Set (Order.EndExtensionTree Omega1.{u} ℚ))
    (hgood : RatGoodPrefix lam prev) (γ : Omega1.{u}) (hγ : γ < lam)
    (s : Order.EndExtensionTree Omega1.{u} ℚ) (hs : s ∈ prev γ hγ) (qTarget : ℚ)
    (hq : topRat s < qTarget) (β : ℕ → Omega1.{u}) (hβ0 : β 0 = γ)
    (hβ_mono : StrictMono β) (hβ_lt : ∀ n : ℕ, β n < lam) :
    Monotone (fun n ↦
      (ratLimitApproxSeq lam prev hgood γ hγ s hs qTarget hq β hβ0 hβ_mono hβ_lt n).1) :=
  monotone_nat_of_le_succ fun n ↦
    let un := ratLimitApproxSeq lam prev hgood γ hγ s hs qTarget hq β hβ0 hβ_mono hβ_lt n
    (Classical.choose_spec (hgood.2.2.2.2 (β n) (β (n + 1)) (hβ_lt (n + 1))
      (hβ_mono (Nat.lt_succ_self n)) un.1 un.2.1 qTarget un.2.2)).2.1

private noncomputable def ratLimitBranch (lam : Omega1.{u}) (hlim : Order.IsSuccLimit lam)
    (prev : ∀ δ : Omega1.{u}, δ < lam → Set (Order.EndExtensionTree Omega1.{u} ℚ))
    (hgood : RatGoodPrefix lam prev) (γ : Omega1.{u}) (hγ : γ < lam)
    (s : Order.EndExtensionTree Omega1.{u} ℚ) (hs : s ∈ prev γ hγ) (q : ℚ) (hq : topRat s < q) :
    Order.EndExtensionTree Omega1.{u} ℚ :=
  let hseq := exists_cofinal_seq_below hlim γ hγ
  let qTarget : ℚ := (topRat s + q) / 2
  let u := ratLimitApproxSeq lam prev hgood γ hγ s hs qTarget (left_lt_add_div_two.mpr hq)
    hseq.choose hseq.choose_spec.1 hseq.choose_spec.2.1 hseq.choose_spec.2.2.1
  have hlen : ∀ j : Set.Iio lam,
      j.1 < (u (Classical.choose (hseq.choose_spec.2.2.2 j.1 j.2))).1.len := fun j ↦ by
    have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
    rw [hgood.2.1 _ _ (u _).1 (u _).2.1]
    exact (Classical.choose_spec (hseq.choose_spec.2.2.2 j.1 j.2)).trans (Order.lt_succ _)
  (Order.EndExtensionTree.branchUnion lam
    (fun j ↦ (u (Classical.choose (hseq.choose_spec.2.2.2 j.1 j.2))).1) hlen).snoc qTarget

private lemma ratLimitBranch_props (lam : Omega1.{u}) (hlim : Order.IsSuccLimit lam)
    (prev : ∀ δ : Omega1.{u}, δ < lam → Set (Order.EndExtensionTree Omega1.{u} ℚ))
    (hgood : RatGoodPrefix lam prev) (γ : Omega1.{u}) (hγ : γ < lam)
    (s : Order.EndExtensionTree Omega1.{u} ℚ) (hs : s ∈ prev γ hγ) (q : ℚ) (hq : topRat s < q) :
    let b := ratLimitBranch lam hlim prev hgood γ hγ s hs q hq
    b.len = Order.succ lam ∧ s ≤ b ∧ IsStrictMonoSeq b ∧ topRat b < q ∧
    (∀ (δ : Omega1.{u}) (hδ : δ < lam) (hlen : Order.succ δ ≤ b.len),
      b.restrict (Order.succ δ) hlen ∈ prev δ hδ) := by
  classical
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  dsimp only
  let hseq := exists_cofinal_seq_below hlim γ hγ
  let β := hseq.choose
  obtain ⟨hβ0, hβ_mono, hβ_lt, hcof⟩ := hseq.choose_spec
  let qTarget : ℚ := (topRat s + q) / 2
  have hqTarget_gt : topRat s < qTarget := left_lt_add_div_two.mpr hq
  have hqTarget_lt : qTarget < q := add_div_two_lt_right.mpr hq
  let u := ratLimitApproxSeq lam prev hgood γ hγ s hs qTarget hqTarget_gt β hβ0 hβ_mono hβ_lt
  have hu_len : ∀ n : ℕ, (u n).1.len = Order.succ (β n) :=
    fun n ↦ hgood.2.1 _ _ (u n).1 (u n).2.1
  have hu_mono : Monotone (fun n ↦ (u n).1) :=
    ratLimitApproxSeq_mono lam prev hgood γ hγ s hs qTarget hqTarget_gt β hβ0 hβ_mono hβ_lt
  have hlen : ∀ j : Set.Iio lam, j.1 < (u (Classical.choose (hcof j.1 j.2))).1.len := fun j ↦ by
    rw [hu_len]; exact (Classical.choose_spec (hcof j.1 j.2)).trans (Order.lt_succ _)
  let b0 := Order.EndExtensionTree.branchUnion lam
    (fun j ↦ (u (Classical.choose (hcof j.1 j.2))).1) hlen
  let b := b0.snoc qTarget
  have hu_le : ∀ n : ℕ, (u n).1 ≤ b0 := fun n ↦ by
    have hle_n : (u n).1.len ≤ lam := (hu_len n) ▸ Order.succ_le_of_lt (hβ_lt n)
    refine ⟨hle_n, fun i hi ↦ ?_⟩
    let j : Set.Iio lam := ⟨i, hi.trans_le hle_n⟩
    change (u n).1.val ⟨i, hi⟩ = (u (Classical.choose (hcof j.1 j.2))).1.val ⟨i, hlen j⟩
    rcases le_total n (Classical.choose (hcof j.1 j.2)) with hle | hle
    · exact Order.EndExtensionTree.val_eq_of_le (hu_mono hle) hi
    · exact (Order.EndExtensionTree.val_eq_of_le (hu_mono hle) (hlen j)).symm
  have hs_le : s ≤ b :=
    (by simpa [u, ratLimitApproxSeq] using hu_le 0 : s ≤ b0).trans
      (Order.EndExtensionTree.le_snoc b0 qTarget)
  have hb_mono : IsStrictMonoSeq b := by
    intro i j hi hj hij
    rcases lt_or_eq_of_le (Order.lt_succ_iff.mp (hj : j < Order.succ lam)) with hj_lam | hj_eq
    · obtain ⟨n, hjn⟩ := hcof j hj_lam
      have hjun : j < (u n).1.len := (hu_len n).symm ▸ hjn.trans (Order.lt_succ _)
      have hiun : i < (u n).1.len := hij.trans hjun
      rw [Order.EndExtensionTree.snoc_val_lt b0 qTarget (hij.trans hj_lam),
        Order.EndExtensionTree.snoc_val_lt b0 qTarget hj_lam,
        ← Order.EndExtensionTree.val_eq_of_le (hu_le n) hiun,
        ← Order.EndExtensionTree.val_eq_of_le (hu_le n) hjun]
      exact hgood.2.2.1 (β n) (hβ_lt n) (u n).1 (u n).2.1 hiun hjun hij
    · have hi_lam : i < lam := hij.trans_eq hj_eq
      obtain ⟨n, hin⟩ := hcof i hi_lam
      have hbun : i < (u n).1.len := (hu_len n).symm ▸ hin.trans (Order.lt_succ _)
      have hβun : β n < (u n).1.len := (hu_len n).symm ▸ Order.lt_succ _
      have hblam : b.val ⟨j, hj⟩ = qTarget := by
        subst hj_eq; exact Order.EndExtensionTree.snoc_val_self b0 qTarget
      rw [Order.EndExtensionTree.snoc_val_lt b0 qTarget hi_lam, hblam,
        ← Order.EndExtensionTree.val_eq_of_le (hu_le n) hbun]
      have htop_n : (u n).1.val ⟨β n, hβun⟩ = topRat (u n).1 := (topRat_of_len_succ (hu_len n)).symm
      exact (hgood.2.2.1 (β n) (hβ_lt n) (u n).1 (u n).2.1 hbun hβun hin).trans
        (htop_n ▸ (u n).2.2)
  refine ⟨rfl, hs_le, hb_mono, by change topRat (b0.snoc qTarget) < q; rwa [topRat_snoc],
    fun δ hδ hlen' ↦ ?_⟩
  obtain ⟨n, hδn⟩ := hcof δ hδ
  have hδlen : Order.succ δ ≤ (u n).1.len := (hu_len n).symm ▸ Order.succ_le_succ hδn.le
  have hδb0 : Order.succ δ ≤ b0.len := Order.succ_le_of_lt hδ
  have hres_eq : b.restrict (Order.succ δ) hlen' = b0.restrict (Order.succ δ) hδb0 :=
    Order.EndExtensionTree.ext rfl fun i hi ↦
      Order.EndExtensionTree.snoc_val_lt b0 qTarget (hi.trans_le hδb0)
  change b.restrict (Order.succ δ) hlen' ∈ prev δ hδ
  rw [hres_eq, ← Order.EndExtensionTree.restrict_eq_restrict_of_le (hu_le n) hδlen]
  exact hgood.2.2.2.1 δ (β n) (hβ_lt n) hδn.le (u n).1 (u n).2.1 hδlen

private def RatLimitTriple (lam : Omega1.{u})
    (prev : ∀ δ : Omega1.{u}, δ < lam → Set (Order.EndExtensionTree Omega1.{u} ℚ)) : Type u :=
  Σ (γ : Set.Iio lam) (s : prev γ.1 γ.2), {q : ℚ // topRat s.1 < q}

private noncomputable def aronszajnRatLevel (α : Omega1.{u}) :
    Set (Order.EndExtensionTree Omega1.{u} ℚ) :=
  SuccOrder.limitRecOn α
    (fun _ _ ↦ Set.range (ratSingleton.{u}))
    (fun _ _ S ↦ {t | ∃ s ∈ S, ∃ q : ℚ, topRat s < q ∧ t = s.snoc q})
    (fun lam hlim prev ↦ by
      classical
      exact if h : RatGoodPrefix lam prev then
        Set.range (fun p : RatLimitTriple lam prev ↦
          ratLimitBranch lam hlim prev h p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      else ∅)

private def RatLevelProps (α : Omega1.{u}) : Prop :=
  ((aronszajnRatLevel α).Nonempty ∧ (aronszajnRatLevel α).Countable) ∧
  (∀ s ∈ aronszajnRatLevel α, s.len = Order.succ α) ∧
  (∀ s ∈ aronszajnRatLevel α, IsStrictMonoSeq s) ∧
  (∀ γ ≤ α, ∀ s ∈ aronszajnRatLevel α, ∀ hlen : Order.succ γ ≤ s.len,
    s.restrict (Order.succ γ) hlen ∈ aronszajnRatLevel γ) ∧
  (∀ γ < α, ∀ s ∈ aronszajnRatLevel γ, ∀ q : ℚ, topRat s < q →
    ∃ t ∈ aronszajnRatLevel α, s ≤ t ∧ topRat t < q)

private lemma ratLevelProps_all (α : Omega1.{u}) : RatLevelProps α := by
  classical
  refine WellFoundedLT.induction α fun α ih ↦ ?_
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit α with hmin | ⟨δ, rfl⟩ | hlim
  · have hbot : α = omega1Bot.{u} := isMin_iff_eq_omega1Bot.mp hmin
    have hL : aronszajnRatLevel α = Set.range (ratSingleton.{u}) := by
      dsimp only [aronszajnRatLevel]; rw [SuccOrder.limitRecOn_isMin _ _ _ hmin]
    dsimp only [RatLevelProps]; rw [hL]
    refine ⟨⟨⟨ratSingleton 0, 0, rfl⟩, Set.countable_range _⟩,
      fun _ ⟨q, hq⟩ ↦ hq ▸ hbot.symm ▸ ratSingleton_len q, ?_, ?_,
      fun γ hγ ↦ (not_lt_of_ge (omega1Bot_le γ) (hbot ▸ hγ)).elim⟩
    · rintro _ ⟨q, rfl⟩ i j _ hj hij
      exact False.elim ((hij.trans_le (Order.lt_succ_iff.mp hj)).not_ge (omega1Bot_le i))
    · rintro γ hγ _ ⟨q, rfl⟩ _
      have hγbot : γ = omega1Bot.{u} := le_antisymm (hbot ▸ hγ) (omega1Bot_le γ)
      subst hγbot
      rw [show aronszajnRatLevel omega1Bot.{u} = Set.range (ratSingleton.{u}) from hbot ▸ hL]
      exact ⟨q, Order.EndExtensionTree.ext rfl fun _ _ ↦ rfl⟩
  · have hL : aronszajnRatLevel (Order.succ δ) =
        {t | ∃ s ∈ aronszajnRatLevel δ, ∃ q : ℚ, topRat s < q ∧ t = s.snoc q} := by
      dsimp only [aronszajnRatLevel]; rw [SuccOrder.limitRecOn_succ]
    have ihδ := ih δ (Order.lt_succ δ)
    dsimp only [RatLevelProps]; rw [hL]
    refine ⟨⟨?_, ?_⟩, fun _ ⟨s, hs, q, _, hEq⟩ ↦ by
        rw [hEq, Order.EndExtensionTree.snoc_len, ihδ.2.1 s hs], ?_, ?_, ?_⟩
    · obtain ⟨s, hs⟩ := ihδ.1.1
      exact ⟨s.snoc (topRat s + 1), s, hs, topRat s + 1, lt_add_one (topRat s), rfl⟩
    · have : Countable (aronszajnRatLevel δ) := ihδ.1.2.to_subtype
      refine (Set.countable_range fun p : aronszajnRatLevel δ × ℚ ↦ p.1.1.snoc p.2).mono ?_
      rintro _ ⟨s, hs, q, _, rfl⟩; exact ⟨⟨⟨s, hs⟩, q⟩, rfl⟩
    · rintro _ ⟨s, hs, q, hsq, rfl⟩ i j hi hj hij
      have hslen : s.len = Order.succ δ := ihδ.2.1 s hs
      have hj' : j < Order.succ s.len := (Order.EndExtensionTree.snoc_len s q) ▸ hj
      rcases lt_or_eq_of_le (Order.lt_succ_iff.mp hj') with hjs | hjs_eq
      · have his : i < s.len := hij.trans hjs
        rw [Order.EndExtensionTree.snoc_val_lt s q his, Order.EndExtensionTree.snoc_val_lt s q hjs]
        exact ihδ.2.2.1 s hs his hjs hij
      · have his : i < s.len := hij.trans_eq hjs_eq
        have hval_j : (s.snoc q).val ⟨j, hj⟩ = q := by
          subst hjs_eq; exact Order.EndExtensionTree.snoc_val_self s q
        rw [Order.EndExtensionTree.snoc_val_lt s q his, hval_j]
        have hδs : δ < s.len := hslen.symm ▸ Order.lt_succ δ
        have htop : s.val ⟨δ, hδs⟩ = topRat s := (topRat_of_len_succ hslen).symm
        rcases eq_or_lt_of_le (Order.lt_succ_iff.mp (hslen ▸ his)) with rfl | hid
        · exact htop ▸ hsq
        · exact (ihδ.2.2.1 s hs his hδs hid).trans (htop ▸ hsq)
    · rintro γ hγ _ ⟨s, hs, q, hsq, rfl⟩ hlen
      rcases eq_or_lt_of_le hγ with rfl | hlt
      · have hres : (s.snoc q).restrict (Order.succ (Order.succ δ)) hlen = s.snoc q :=
          Order.EndExtensionTree.ext
            (by rw [Order.EndExtensionTree.restrict_len, Order.EndExtensionTree.snoc_len,
              ihδ.2.1 s hs]) fun _ _ ↦ rfl
        rw [hres, hL]; exact ⟨s, hs, q, hsq, rfl⟩
      · have hγδ := Order.lt_succ_iff.mp hlt
        have hγs : Order.succ γ ≤ s.len := (ihδ.2.1 s hs) ▸ Order.succ_le_succ hγδ
        have hres : (s.snoc q).restrict (Order.succ γ) hlen = s.restrict (Order.succ γ) hγs :=
          Order.EndExtensionTree.ext rfl fun i hi ↦
            Order.EndExtensionTree.snoc_val_lt s q (hi.trans_le hγs)
        rw [hres]; exact ihδ.2.2.2.1 γ hγδ s hs hγs
    · intro γ hγ u hu q huq
      rcases eq_or_lt_of_le (Order.lt_succ_iff.mp hγ) with rfl | hlt
      · let q' : ℚ := (topRat u + q) / 2
        exact ⟨u.snoc q', ⟨u, hu, q', left_lt_add_div_two.mpr huq, rfl⟩,
          Order.EndExtensionTree.le_snoc u q',
          by rw [topRat_snoc]; exact add_div_two_lt_right.mpr huq⟩
      · obtain ⟨s, hs, hus, hsq⟩ := ihδ.2.2.2.2 γ hlt u hu q huq
        let q' : ℚ := (topRat s + q) / 2
        exact ⟨s.snoc q', ⟨s, hs, q', left_lt_add_div_two.mpr hsq, rfl⟩,
          hus.trans (Order.EndExtensionTree.le_snoc s q'),
          by rw [topRat_snoc]; exact add_div_two_lt_right.mpr hsq⟩
  · have hgood : RatGoodPrefix α (fun δ _ ↦ aronszajnRatLevel δ) :=
      ⟨fun δ hδ ↦ (ih δ hδ).1, fun δ hδ ↦ (ih δ hδ).2.1, fun δ hδ ↦ (ih δ hδ).2.2.1,
       fun δ₁ δ₂ hδ₂ h₁₂ ↦ (ih δ₂ hδ₂).2.2.2.1 δ₁ h₁₂,
       fun δ₁ δ₂ hδ₂ h₁₂ ↦ (ih δ₂ hδ₂).2.2.2.2 δ₁ h₁₂⟩
    have hL : aronszajnRatLevel α =
        Set.range (fun p : RatLimitTriple α (fun δ _ ↦ aronszajnRatLevel δ) ↦
          ratLimitBranch α hlim (fun δ _ ↦ aronszajnRatLevel δ) hgood
            p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
      dsimp only [aronszajnRatLevel]
      rw [SuccOrder.limitRecOn_of_isSuccLimit _ _ _ hlim]
      exact dite_eq_left_of_eq_true (eq_true hgood)
    dsimp only [RatLevelProps]; rw [hL]
    refine ⟨⟨?_, ?_⟩,
      fun _ ⟨p, hp⟩ ↦ hp ▸ (ratLimitBranch_props α hlim _ hgood p.1.1 p.1.2 p.2.1.1 p.2.1.2
        p.2.2.1 p.2.2.2).1,
      fun _ ⟨p, hp⟩ ↦ hp ▸ (ratLimitBranch_props α hlim _ hgood p.1.1 p.1.2 p.2.1.1 p.2.1.2
        p.2.2.1 p.2.2.2).2.2.1, ?_, ?_⟩
    · have h0lt : omega1Bot.{u} < α :=
        lt_of_le_of_ne (omega1Bot_le α) fun h ↦ hlim.not_isMin (h ▸ isMin_omega1Bot)
      obtain ⟨s₀, hs₀⟩ := (ih omega1Bot.{u} h0lt).1.1
      exact ⟨_, ⟨⟨⟨omega1Bot.{u}, h0lt⟩, ⟨s₀, hs₀⟩, ⟨topRat s₀ + 1, lt_add_one _⟩⟩, rfl⟩⟩
    · have : Countable (Set.Iio α) := countable_Iio_omega1 α
      have : ∀ γ : Set.Iio α, Countable (aronszajnRatLevel γ.1) :=
        fun γ ↦ (ih γ.1 γ.2).1.2.to_subtype
      have : Countable (RatLimitTriple α (fun δ _ ↦ aronszajnRatLevel δ)) := instCountableSigma
      exact Set.countable_range _
    · rintro γ hγ _ ⟨p, rfl⟩ hlen
      have hp := ratLimitBranch_props α hlim _ hgood p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2
      rcases eq_or_lt_of_le hγ with rfl | hlt
      · rw [hL]
        exact ⟨p, Order.EndExtensionTree.ext
          (by rw [Order.EndExtensionTree.restrict_len, hp.1]) fun _ _ ↦ rfl⟩
      · exact hp.2.2.2.2 γ hlt hlen
    · intro γ hγ s hs q hsq
      have hp := ratLimitBranch_props α hlim (fun δ _ ↦ aronszajnRatLevel δ) hgood γ hγ s hs q hsq
      exact ⟨_, ⟨⟨⟨γ, hγ⟩, ⟨s, hs⟩, ⟨q, hsq⟩⟩, rfl⟩, hp.2.1, hp.2.2.2.1⟩

/-- Aronszajn's canonical bounded-rational-sequence subtree inside
`Order.EndExtensionTree Omega1 ℚ`, consisting of strictly increasing transfinite sequences
of rationals of successor ordinal length below `ω₁`. -/
noncomputable def aronszajnRatSubtree : Set (Order.EndExtensionTree Omega1.{u} ℚ) :=
  ⋃ α : Omega1.{u}, aronszajnRatLevel α

private lemma mem_aronszajnRatSubtree_exists {s : Order.EndExtensionTree Omega1.{u} ℚ}
    (hs : s ∈ aronszajnRatSubtree.{u}) :
    ∃ γ : Omega1.{u}, s ∈ aronszajnRatLevel γ ∧ s.len = Order.succ γ := by
  obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hs
  exact ⟨γ, hγ, (ratLevelProps_all γ).2.1 s hγ⟩

/-- `aronszajnRatSubtree` is closed under initial-segment restrictions at successor lengths. -/
theorem restrict_mem_aronszajnRatSubtree {s : Order.EndExtensionTree Omega1.{u} ℚ}
    (hs : s ∈ aronszajnRatSubtree.{u}) {γ : Omega1.{u}} (hγ : Order.succ γ ≤ s.len) :
    s.restrict (Order.succ γ) hγ ∈ aronszajnRatSubtree.{u} := by
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  obtain ⟨α, hα, hslen⟩ := mem_aronszajnRatSubtree_exists hs
  exact Set.mem_iUnion.mpr
    ⟨γ, (ratLevelProps_all α).2.2.2.1 γ (Order.succ_le_succ_iff.mp (hslen ▸ hγ)) s hα hγ⟩

/-- Bounded-extension property for `aronszajnRatSubtree`: any node `s` at level `γ < α`
with top rational `< q` extends to a node `t` at level `α` with top rational `< q`. -/
theorem exists_extend_aronszajnRatSubtree {s : Order.EndExtensionTree Omega1.{u} ℚ}
    (hs : s ∈ aronszajnRatSubtree.{u}) {γ α : Omega1.{u}} (hγs : γ < s.len)
    (hslen : s.len = Order.succ γ) (hγα : γ < α) (q : ℚ) (hq : s.val ⟨γ, hγs⟩ < q) :
    ∃ t ∈ aronszajnRatSubtree.{u}, t.len = Order.succ α ∧
      ∃ hαt : α < t.len, s ≤ t ∧ t.val ⟨α, hαt⟩ < q := by
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  obtain ⟨γ', hγ', hslen'⟩ := mem_aronszajnRatSubtree_exists hs
  have hEq : γ' = γ := Order.succ_eq_succ_iff.mp (hslen'.symm.trans hslen)
  subst hEq
  have htop : topRat s < q := by rwa [topRat_of_len_succ hslen]
  obtain ⟨t, htL, hst, htq⟩ := (ratLevelProps_all α).2.2.2.2 γ' hγα s hγ' q htop
  have htlen : t.len = Order.succ α := (ratLevelProps_all α).2.1 t htL
  have hαt : α < t.len := htlen.symm ▸ Order.lt_succ α
  refine ⟨t, Set.mem_iUnion.mpr ⟨α, htL⟩, htlen, hαt, hst, ?_⟩
  rwa [← topRat_of_len_succ htlen]

/-- The top rational coordinate of a node in `aronszajnRatSubtree`. -/
noncomputable def aronszajnRatSubtreeLast (t : aronszajnRatSubtree.{u}) : ℚ := topRat t.1

/-- `aronszajnRatSubtreeLast : aronszajnRatSubtree → ℚ` is strictly order-preserving. -/
theorem strictMono_aronszajnRatSubtreeLast : StrictMono (aronszajnRatSubtreeLast.{u}) := by
  intro s t hst
  obtain ⟨_, _, hs⟩ := mem_aronszajnRatSubtree_exists s.2
  obtain ⟨δ, hδ, ht⟩ := mem_aronszajnRatSubtree_exists t.2
  exact topRat_lt_of_lt hst hs ht ((ratLevelProps_all δ).2.2.1 t.1 hδ)

/-- `aronszajnRatSubtree` is a special tree (via `aronszajnRatSubtreeLast`). -/
theorem isSpecialTree_aronszajnRatSubtree : IsSpecialTree (aronszajnRatSubtree.{u}) :=
  isSpecialTree_of_strictMono_rat strictMono_aronszajnRatSubtreeLast

private lemma isOmega1Tree_aronszajnRatSubtree : Order.IsOmega1Tree (aronszajnRatSubtree.{u}) :=
  Order.EndExtensionTree.isKappaTree_subtype_succ (Cardinal.aleph0_le_aleph 1)
    (fun _ hs ↦ let ⟨γ, _, h⟩ := mem_aronszajnRatSubtree_exists hs; ⟨γ, h⟩)
    (fun γ ↦ let ⟨s, hs⟩ := (ratLevelProps_all γ).1.1
      ⟨s, Set.mem_iUnion.mpr ⟨γ, hs⟩, (ratLevelProps_all γ).2.1 s hs⟩)
    (fun _ hs _ hlen _ hδ ↦ restrict_mem_aronszajnRatSubtree hs (hlen ▸ Order.succ_le_succ hδ.le))

/-- `aronszajnRatSubtree` is a special Aronszajn tree under standard Lean axioms. -/
theorem isSpecialAronszajnTree_aronszajnRatSubtree :
    IsSpecialAronszajnTree (aronszajnRatSubtree.{u}) := by
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  have hOm1 : Order.IsOmega1Tree (aronszajnRatSubtree.{u}) := isOmega1Tree_aronszajnRatSubtree
  have hlev : ∀ α < ω₁, (Order.treeLevel hOm1.isSetTheoreticTree α).Countable := by
    intro α hα
    have hα' : α < Ordinal.type (α := Omega1.{u}) LT.lt := by
      rwa [Ordinal.type_toType, Cardinal.ord_aleph]
    let γ : Omega1.{u} := Ordinal.enum LT.lt ⟨α, hα'⟩
    refine Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn
      ((ratLevelProps_all γ).1.2.mono ?_)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨γ', hγ', hslen⟩ := mem_aronszajnRatSubtree_exists s.2
    rw [Order.mem_treeLevel_iff, Order.EndExtensionTree.treeHeight_subtype_succ
      (fun _ hs ↦ let ⟨δ, _, h⟩ := mem_aronszajnRatSubtree_exists hs; ⟨δ, h⟩)
      (fun _ hs _ hlen _ hδ ↦ restrict_mem_aronszajnRatSubtree hs
        (hlen ▸ Order.succ_le_succ hδ.le)) s.2 hslen] at hs
    have hEq : γ' = γ :=
      Ordinal.typein_injective LT.lt (hs.trans (Ordinal.typein_enum LT.lt hα').symm)
    exact hEq ▸ hγ'
  exact ⟨Order.isAronszajnTree_of_isOmega1Tree hOm1 hlev fun C hC ↦
      isSpecialTree_aronszajnRatSubtree.countable_of_isTreeChain hC,
    isSpecialTree_aronszajnRatSubtree⟩

/-- **Aronszajn's Theorem (under standard Lean axioms)**: there exists a special Aronszajn tree
(which is therefore not a Suslin tree). -/
theorem aronszajn_existsSpecialOmega1Tree_inZFC :
    ∃ (T : Type u) (_ : PartialOrder T), IsSpecialAronszajnTree T ∧ ¬ Order.IsSuslinTree T :=
  ⟨aronszajnRatSubtree.{u}, inferInstance, isSpecialAronszajnTree_aronszajnRatSubtree,
    isSpecialAronszajnTree_aronszajnRatSubtree.not_isSuslinTree⟩

/-- `ℵ₁` does not have the tree property
(`¬ PaperLib.Cardinal.HasTreeProperty (Cardinal.aleph 1)`). -/
theorem not_hasTreeProperty_aleph_one :
    ¬ PaperLib.Cardinal.HasTreeProperty (Cardinal.aleph.{u} 1) := by
  intro hTP
  obtain ⟨T, _, hSA, _⟩ := aronszajn_existsSpecialOmega1Tree_inZFC.{u}
  have hOm1 : Order.IsOmega1Tree T := hSA.isOmega1Tree
  have hlev : ∀ α < (Cardinal.aleph.{u} 1).ord,
      #(Order.treeLevel hOm1.isSetTheoreticTree α) < Cardinal.aleph.{u} 1 := fun α hα ↦
    (Cardinal.mk_le_aleph0_iff.mpr
      (hSA.isAronszajnTree.countable_treeLevel (by simpa [Cardinal.ord_aleph] using hα))).trans_lt
      Cardinal.aleph0_lt_aleph_one
  obtain ⟨b, hb⟩ := (PaperLib.Cardinal.hasTreeProperty_iff.mp hTP) T hOm1.isKappaTree hlev
  exact (not_lt_of_ge (Cardinal.mk_le_aleph0_iff.mpr
    (hSA.isAronszajnTree.countable_of_isTreeChain hb.isTreeChain)))
    (Cardinal.aleph0_lt_aleph_one.trans_eq (hb.mk_eq hOm1.isKappaTree).symm)

end AronszajnRationalConstruction

/-! ### 2. Todorčević's Minimal Walks Along a $C$-Sequence on $\omega_1$ -/

section TodorcevicMinimalWalks

/-- If `ξ ≤ α < β` and no element of `C β ∩ Set.Iio α` lies at or above `ξ`, then the
minimal walk from `β` toward `ξ` takes the same first step as toward `α`. -/
theorem walkStep_eq_of_lt_inter (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {ξ α β : Omega1.{u}}
    (hξα : ξ ≤ α) (hαβ : α < β) (havoid : ∀ δ ∈ C β ∩ Set.Iio α, δ < ξ) :
    PaperLib.SetTheory.MinimalWalk.walkStep C hC ξ β (hξα.trans_lt hαβ) =
      PaperLib.SetTheory.MinimalWalk.walkStep C hC α β hαβ := by
  have hξβ := hξα.trans_lt hαβ
  refine le_antisymm
    (PaperLib.SetTheory.MinimalWalk.walkStep_le_of_mem C hC hξβ
      (PaperLib.SetTheory.MinimalWalk.walkStep_mem C hC hαβ)
      (hξα.trans (PaperLib.SetTheory.MinimalWalk.le_walkStep C hC hαβ)))
    (PaperLib.SetTheory.MinimalWalk.walkStep_le_of_mem C hC hαβ
      (PaperLib.SetTheory.MinimalWalk.walkStep_mem C hC hξβ) ?_)
  by_contra hlt
  exact (havoid _ ⟨PaperLib.SetTheory.MinimalWalk.walkStep_mem C hC hξβ, not_le.mp hlt⟩).not_ge
    (PaperLib.SetTheory.MinimalWalk.le_walkStep C hC hξβ)

/-- Todorčević's endpoint-free **minimal walk** from `β` down to `α` along a ladder system `C`
(omitting the terminal endpoint `α` so every visited `γ` satisfies `α < γ`). -/
noncomputable def minimalWalk (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) (α β : Omega1.{u}) : List Omega1.{u} :=
  if h : α < β then
    β :: minimalWalk C hC α (PaperLib.SetTheory.MinimalWalk.walkStep C hC α β h)
  else []
termination_by β
decreasing_by exact PaperLib.SetTheory.MinimalWalk.walkStep_lt C hC h

theorem minimalWalk_of_le (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β : Omega1.{u}} (h : β ≤ α) :
    minimalWalk C hC α β = [] := by conv_lhs => rw [minimalWalk]; simp [not_lt_of_ge h]

theorem minimalWalk_of_lt (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β : Omega1.{u}} (h : α < β) :
    minimalWalk C hC α β =
      β :: minimalWalk C hC α (PaperLib.SetTheory.MinimalWalk.walkStep C hC α β h) := by
  conv_lhs => rw [minimalWalk]; simp [h]

theorem mem_minimalWalk_bounds (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β γ : Omega1.{u}}
    (hγ : γ ∈ minimalWalk C hC α β) : α < γ ∧ γ ≤ β := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases h : α < β
    · rw [minimalWalk_of_lt C hC h, List.mem_cons] at hγ
      rcases hγ with rfl | htail
      · exact ⟨h, le_rfl⟩
      · obtain ⟨h1, h2⟩ := ih _ (PaperLib.SetTheory.MinimalWalk.walkStep_lt C hC h) htail
        exact ⟨h1, h2.trans (PaperLib.SetTheory.MinimalWalk.walkStep_lt C hC h).le⟩
    · rw [minimalWalk_of_le C hC (not_lt.mp h)] at hγ; simp at hγ

/-- The length of `minimalWalk C hC α β` equals
`PaperLib.SetTheory.MinimalWalk.walkRho2 C hC α β`. -/
theorem length_minimalWalk_eq_walkRho2 (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) (α β : Omega1.{u}) :
    (minimalWalk C hC α β).length = PaperLib.SetTheory.MinimalWalk.walkRho2 C hC α β := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases h : α < β
    · rw [minimalWalk_of_lt C hC h, List.length_cons,
        PaperLib.SetTheory.MinimalWalk.walkRho2_of_lt C hC h,
        ih _ (PaperLib.SetTheory.MinimalWalk.walkStep_lt C hC h), add_comm]
    · rw [minimalWalk_of_le C hC (not_lt.mp h), List.length_nil,
        PaperLib.SetTheory.MinimalWalk.walkRho2_of_not_lt C hC h]

/-- Local step weight `|C β ∩ Set.Iio α|`. -/
noncomputable def stepWeight (C : Omega1.{u} → Set Omega1.{u}) (α β : Omega1.{u}) : ℕ :=
  (C β ∩ Set.Iio α).ncard

theorem stepWeight_def (C : Omega1.{u} → Set Omega1.{u}) (α β : Omega1.{u}) :
    stepWeight C α β = (C β ∩ Set.Iio α).ncard := by rfl

/-- Full walk code `ρ₀(α, β)` along the minimal walk from `β` to `α`. -/
noncomputable def rhoZero (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) (α β : Omega1.{u}) : List ℕ :=
  (minimalWalk C hC α β).map (stepWeight C α)

theorem rhoZero_def (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) (α β : Omega1.{u}) :
    rhoZero C hC α β = (minimalWalk C hC α β).map (stepWeight C α) := by rfl

theorem rhoZero_of_le (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β : Omega1.{u}} (h : β ≤ α) :
    rhoZero C hC α β = [] := by simp [rhoZero_def, minimalWalk_of_le C hC h]

theorem rhoZero_of_lt (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β : Omega1.{u}} (h : α < β) :
    rhoZero C hC α β =
      stepWeight C α β :: rhoZero C hC α (PaperLib.SetTheory.MinimalWalk.walkStep C hC α β h) := by
  simp [rhoZero_def, minimalWalk_of_lt C hC h]

/-- Maximum step weight `ρ₁(α, β)` along the minimal walk from `β` to `α`. -/
noncomputable def rhoOne (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) (α β : Omega1.{u}) : ℕ :=
  (rhoZero C hC α β).foldr max 0

theorem rhoOne_def (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) (α β : Omega1.{u}) :
    rhoOne C hC α β = (rhoZero C hC α β).foldr max 0 := by rfl

theorem rhoOne_of_le (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β : Omega1.{u}} (h : β ≤ α) :
    rhoOne C hC α β = 0 := by simp [rhoOne_def, rhoZero_of_le C hC h]

theorem rhoOne_of_lt (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β : Omega1.{u}} (h : α < β) :
    rhoOne C hC α β =
      max (stepWeight C α β) (rhoOne C hC α (PaperLib.SetTheory.MinimalWalk.walkStep C hC α β h))
        := by
  simp [rhoOne_def, rhoZero_of_lt C hC h]

theorem stepWeight_le_rhoOne (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β : Omega1.{u}} (h : α < β) :
    stepWeight C α β ≤ rhoOne C hC α β := by rw [rhoOne_of_lt C hC h]; exact le_max_left _ _

private lemma foldr_max_append (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr max 0 = max (l₁.foldr max 0) (l₂.foldr max 0) := by
  induction l₁ with
  | nil => simp
  | cons _ _ ih => simp [ih, max_assoc]

/-- **Prefix factorization of minimal walks**. -/
theorem minimalWalk_prefix_factorization (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β ξ : Omega1.{u}}
    (hαβ : α ≤ β) (hξα : ξ < α)
    (havoid : ∀ γ ∈ minimalWalk C hC α β, ∀ δ ∈ C γ ∩ Set.Iio α, δ < ξ) :
    minimalWalk C hC ξ β = minimalWalk C hC α β ++ minimalWalk C hC ξ α := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · rw [minimalWalk_of_le C hC le_rfl, List.nil_append]
    · have hβ_mem : β ∈ minimalWalk C hC α β := by
        rw [minimalWalk_of_lt C hC hlt]; exact List.mem_cons_self
      have hstep_eq := walkStep_eq_of_lt_inter C hC hξα.le hlt (havoid β hβ_mem)
      have hrec := ih _ (PaperLib.SetTheory.MinimalWalk.walkStep_lt C hC hlt)
        (PaperLib.SetTheory.MinimalWalk.le_walkStep C hC hlt) fun γ hγ ↦
          havoid γ (by rw [minimalWalk_of_lt C hC hlt]; exact List.mem_cons_of_mem β hγ)
      rw [minimalWalk_of_lt C hC (hξα.trans hlt), hstep_eq, hrec, minimalWalk_of_lt C hC hlt,
        List.cons_append]

/-- **Prefix factorization of `ρ₀`**. -/
theorem rhoZero_prefix_factorization (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β ξ : Omega1.{u}}
    (hαβ : α ≤ β) (hξα : ξ < α)
    (havoid : ∀ γ ∈ minimalWalk C hC α β, ∀ δ ∈ C γ ∩ Set.Iio α, δ < ξ) :
    rhoZero C hC ξ β = rhoZero C hC α β ++ rhoZero C hC ξ α := by
  rw [rhoZero_def, minimalWalk_prefix_factorization C hC hαβ hξα havoid, List.map_append,
    ← rhoZero_def C hC ξ α, rhoZero_def C hC α β]
  congr 1
  refine List.map_congr_left fun γ hγ ↦ ?_
  have hinter : C γ ∩ Set.Iio ξ = C γ ∩ Set.Iio α := by
    ext δ; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hξα⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, havoid γ hγ δ ⟨h1, h2⟩⟩⟩
  rw [stepWeight_def, stepWeight_def, hinter]

/-- **Prefix factorization of `ρ₂`** (`PaperLib.SetTheory.MinimalWalk.walkRho2`). -/
theorem walkRho2_prefix_factorization (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β ξ : Omega1.{u}}
    (hαβ : α ≤ β) (hξα : ξ < α)
    (havoid : ∀ γ ∈ minimalWalk C hC α β, ∀ δ ∈ C γ ∩ Set.Iio α, δ < ξ) :
    PaperLib.SetTheory.MinimalWalk.walkRho2 C hC ξ β =
      PaperLib.SetTheory.MinimalWalk.walkRho2 C hC α β +
        PaperLib.SetTheory.MinimalWalk.walkRho2 C hC ξ α := by
  simp [← length_minimalWalk_eq_walkRho2, minimalWalk_prefix_factorization C hC hαβ hξα havoid]

/-- **Prefix factorization of `ρ₁`**. -/
theorem rhoOne_prefix_factorization (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β ξ : Omega1.{u}}
    (hαβ : α ≤ β) (hξα : ξ < α)
    (havoid : ∀ γ ∈ minimalWalk C hC α β, ∀ δ ∈ C γ ∩ Set.Iio α, δ < ξ) :
    rhoOne C hC ξ β = max (rhoOne C hC α β) (rhoOne C hC ξ α) := by
  rw [rhoOne_def, rhoZero_prefix_factorization C hC hαβ hξα havoid, foldr_max_append,
    ← rhoOne_def, ← rhoOne_def]

private lemma finite_interference_set (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) (α β : Omega1.{u}) :
    (⋃ γ ∈ minimalWalk C hC α β, C γ ∩ Set.Iio α).Finite :=
  (minimalWalk C hC α β).finite_toSet.biUnion fun _ hγ ↦
    (PaperLib.SetTheory.MinimalWalk.isLadderSystem_iff.mp hC).2.2 _ _
      (mem_minimalWalk_bounds C hC hγ).1

private lemma infinite_ladder_of_isSuccLimit (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {β : Omega1.{u}}
    (hlim : Order.IsSuccLimit β) : (C β).Infinite := by
  intro hfin
  have hL := PaperLib.SetTheory.MinimalWalk.isLadderSystem_iff.mp hC
  have h0lt : omega1Bot.{u} < β :=
    lt_of_le_of_ne (omega1Bot_le β) fun h ↦ hlim.not_isMin (h ▸ isMin_omega1Bot)
  obtain ⟨γ₀, hγ₀, _⟩ := hL.2.1 β omega1Bot.{u} h0lt
  have hne_fs : hfin.toFinset.Nonempty := ⟨γ₀, hfin.mem_toFinset.mpr hγ₀⟩
  let m := hfin.toFinset.max' hne_fs
  have hm_lt : m < β := hL.1 β (hfin.mem_toFinset.mp (Finset.max'_mem _ hne_fs))
  obtain ⟨γ₁, hγ₁, hle⟩ := hL.2.1 β (Order.succ m) (hlim.succ_lt hm_lt)
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  exact ((Order.lt_succ m).trans_le hle).not_ge (Finset.le_max' _ γ₁ (hfin.mem_toFinset.mpr hγ₁))

/-- **Finite-to-one property of `ρ₁`**: for every `β : Omega1` and `n : ℕ`, only finitely many
`ξ < β` satisfy `rhoOne C hC ξ β ≤ n`. -/
theorem finite_lt_rhoOne_le (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) (β : Omega1.{u}) (n : ℕ) :
    {ξ : Omega1.{u} | ξ < β ∧ rhoOne C hC ξ β ≤ n}.Finite := by
  have hL := PaperLib.SetTheory.MinimalWalk.isLadderSystem_iff.mp hC
  induction β using WellFoundedLT.induction generalizing n with
  | ind β ih_outer =>
    have h_inner : ∀ α : Omega1.{u}, α ≤ β →
        {ξ : Omega1.{u} | ξ < α ∧ rhoOne C hC ξ β ≤ n}.Finite := by
      intro α
      induction α using WellFoundedLT.induction with
      | ind α ih_inner =>
        intro hαβ
        have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
        rcases Order.isMin_or_mem_range_succ_or_isSuccLimit α with hmin | ⟨δ, rfl⟩ | hlim
        · exact Set.finite_empty.subset fun _ ⟨h1, _⟩ ↦ (hmin h1.le).not_gt h1
        · refine ((ih_inner δ (Order.lt_succ δ)
            ((Order.lt_succ δ).le.trans hαβ)).insert δ).subset fun ξ ⟨hξlt, hξρ⟩ ↦ ?_
          rcases lt_or_eq_of_le (Order.lt_succ_iff.mp hξlt) with hlt | rfl
          · exact Set.mem_insert_of_mem _ ⟨hlt, hξρ⟩
          · exact Set.mem_insert _ _
        · rcases lt_or_eq_of_le hαβ with hlt | rfl
          · let F : Set Omega1.{u} := ⋃ γ ∈ minimalWalk C hC α β, C γ ∩ Set.Iio α
            have hF_lt : ∀ x ∈ F, x < α := fun x hx ↦ by
              rcases Set.mem_iUnion₂.mp hx with ⟨_, _, _, hxlt⟩; exact hxlt
            obtain ⟨δ, hδα, hF_bound⟩ :=
              exists_lt_of_finite_lt_isSuccLimit hlim (finite_interference_set C hC α β) hF_lt
            refine ((ih_inner δ hδα (hδα.le.trans hαβ)).union (ih_outer α hlt n)).subset
              fun ξ ⟨hξα, hξβ_le⟩ ↦ ?_
            by_cases hξδ : ξ < δ
            · exact Or.inl ⟨hξδ, hξβ_le⟩
            · refine Or.inr ⟨hξα, ?_⟩
              have havoid : ∀ γ ∈ minimalWalk C hC α β,
                  ∀ x ∈ C γ ∩ Set.Iio α, x < ξ := fun γ hγ x hx ↦
                (hF_bound x (Set.mem_iUnion₂.mpr ⟨γ, hγ, hx⟩)).trans_le (not_lt.mp hξδ)
              exact (le_max_right _ _).trans
                ((rhoOne_prefix_factorization C hC hlt.le hξα havoid) ▸ hξβ_le)
          · obtain ⟨t, ht_sub, ht_card⟩ :=
              (infinite_ladder_of_isSuccLimit C hC hlim).exists_subset_card_eq (n + 1)
            obtain ⟨δ, hδα, ht_bound⟩ := exists_lt_of_finite_lt_isSuccLimit hlim t.finite_toSet
              fun x hx ↦ hL.1 α (ht_sub hx)
            refine (ih_inner δ hδα hδα.le).subset fun ξ ⟨hξα, hξρ⟩ ↦ ?_
            by_cases hξδ : ξ < δ
            · exact ⟨hξδ, hξρ⟩
            · exfalso
              have hcard_le : n + 1 ≤ (C α ∩ Set.Iio ξ).ncard := by
                rw [← ht_card, ← Set.ncard_coe_finset t]
                exact Set.ncard_le_ncard
                  (fun x hx ↦ ⟨ht_sub hx, (ht_bound x hx).trans_le (not_lt.mp hξδ)⟩)
                  (hL.2.2 α ξ hξα)
              have hle_ρ := (stepWeight_def C ξ α) ▸ stepWeight_le_rhoOne C hC hξα
              omega
    exact h_inner β le_rfl

/-- **Modulo-finite coherence of `ρ₁`**: for all `α ≤ β`,
`{ξ < α | rhoOne C hC ξ α ≠ rhoOne C hC ξ β}` is finite. -/
theorem finite_lt_rhoOne_ne (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β : Omega1.{u}} (hαβ : α ≤ β) :
    {ξ : Omega1.{u} | ξ < α ∧ rhoOne C hC ξ α ≠ rhoOne C hC ξ β}.Finite := by
  classical
  induction β using WellFoundedLT.induction generalizing α with
  | ind β ih_outer =>
    induction α using WellFoundedLT.induction with
    | ind α ih_inner =>
      rcases eq_or_lt_of_le hαβ with rfl | hlt
      · exact Set.finite_empty.subset fun _ ⟨_, h2⟩ ↦ h2 rfl
      · let F : Set Omega1.{u} := ⋃ γ ∈ minimalWalk C hC α β, C γ ∩ Set.Iio α
        have hF_fin := finite_interference_set C hC α β
        have hF_lt : ∀ δ ∈ F, δ < α := fun δ hδ ↦ by
          rcases Set.mem_iUnion₂.mp hδ with ⟨_, _, _, hδlt⟩; exact hδlt
        rcases F.eq_empty_or_nonempty with hF_emp | ⟨δ₀, hδ₀⟩
        · refine (finite_lt_rhoOne_le C hC α (rhoOne C hC α β)).subset fun ξ ⟨hξα, hne⟩ ↦
            ⟨hξα, ?_⟩
          have havoid : ∀ γ ∈ minimalWalk C hC α β, ∀ δ ∈ C γ ∩ Set.Iio α, δ < ξ :=
            fun γ hγ δ hδ ↦ (hF_emp ▸ Set.mem_iUnion₂.mpr ⟨γ, hγ, hδ⟩ : δ ∈ (∅ : Set _)).elim
          by_contra hnot
          exact hne (by rw [rhoOne_prefix_factorization C hC hlt.le hξα havoid,
            max_eq_right (not_le.mp hnot).le])
        · have hne_fs : hF_fin.toFinset.Nonempty := ⟨δ₀, hF_fin.mem_toFinset.mpr hδ₀⟩
          let η₀ := hF_fin.toFinset.max' hne_fs
          have hη₀_lt : η₀ < α := hF_lt η₀ (hF_fin.mem_toFinset.mp (Finset.max'_mem _ hne_fs))
          refine ((finite_lt_rhoOne_le C hC α (rhoOne C hC α β)).union
            (((ih_outer α hlt hη₀_lt.le).union
              (ih_inner η₀ hη₀_lt (hη₀_lt.le.trans hlt.le))).insert η₀)).subset
            fun ξ ⟨hξα, hne⟩ ↦ ?_
          rcases lt_trichotomy ξ η₀ with hltη | rfl | hgtη
          · refine Or.inr (Set.mem_insert_of_mem _ ?_)
            by_cases hEq : rhoOne C hC ξ η₀ = rhoOne C hC ξ α
            · exact Or.inr ⟨hltη, hEq ▸ hne⟩
            · exact Or.inl ⟨hltη, hEq⟩
          · exact Or.inr (Set.mem_insert _ _)
          · refine Or.inl ⟨hξα, ?_⟩
            have havoid : ∀ γ ∈ minimalWalk C hC α β, ∀ δ ∈ C γ ∩ Set.Iio α, δ < ξ :=
              fun γ hγ δ hδ ↦
                (Finset.le_max' _ δ (hF_fin.mem_toFinset.mpr
                  (Set.mem_iUnion₂.mpr ⟨γ, hγ, hδ⟩))).trans_lt hgtη
            by_contra hnot
            exact hne (by rw [rhoOne_prefix_factorization C hC hlt.le hξα havoid,
              max_eq_right (not_le.mp hnot).le])

/-- **Todorčević's Minimal-Walk Coherence Theorem**. -/
theorem todorcevicMinimalWalk_rhoZero_coherence (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) {α β : Omega1.{u}} (hαβ : α ≤ β) :
    (∃ F : Set Omega1.{u}, F.Finite ∧
      ∀ ξ < α, (∀ δ ∈ F, δ < ξ) →
        minimalWalk C hC ξ β = minimalWalk C hC α β ++ minimalWalk C hC ξ α ∧
        rhoZero C hC ξ β = rhoZero C hC α β ++ rhoZero C hC ξ α ∧
        PaperLib.SetTheory.MinimalWalk.walkRho2 C hC ξ β =
          PaperLib.SetTheory.MinimalWalk.walkRho2 C hC α β +
            PaperLib.SetTheory.MinimalWalk.walkRho2 C hC ξ α ∧
        rhoOne C hC ξ β = max (rhoOne C hC α β) (rhoOne C hC ξ α)) ∧
    (∀ n : ℕ, {ξ : Omega1.{u} | ξ < β ∧ rhoOne C hC ξ β ≤ n}.Finite) ∧
    {ξ : Omega1.{u} | ξ < α ∧ rhoOne C hC ξ α ≠ rhoOne C hC ξ β}.Finite := by
  refine ⟨⟨⋃ γ ∈ minimalWalk C hC α β, C γ ∩ Set.Iio α,
      finite_interference_set C hC α β, fun ξ hξα havoid ↦ ?_⟩,
    fun n ↦ finite_lt_rhoOne_le C hC β n, finite_lt_rhoOne_ne C hC hαβ⟩
  have hfac : ∀ γ ∈ minimalWalk C hC α β, ∀ δ ∈ C γ ∩ Set.Iio α, δ < ξ :=
    fun γ hγ δ hδ ↦ havoid δ (Set.mem_iUnion₂.mpr ⟨γ, hγ, hδ⟩)
  exact ⟨minimalWalk_prefix_factorization C hC hαβ hξα hfac,
    rhoZero_prefix_factorization C hC hαβ hξα hfac,
    walkRho2_prefix_factorization C hC hαβ hξα hfac,
    rhoOne_prefix_factorization C hC hαβ hξα hfac⟩

/-- Todorčević's minimal-walk tree $T(\rho_1)$. -/
noncomputable def minimalWalkTree (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) :
    Set (Order.EndExtensionTree Omega1.{u} ℕ) :=
  {s | ∃ (α β : Omega1.{u}), α ≤ β ∧ s = ⟨α, fun ξ ↦ rhoOne C hC ξ.1 β⟩}

theorem minimalWalkTree_def (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) :
    minimalWalkTree C hC =
      {s | ∃ (α β : Omega1.{u}), α ≤ β ∧ s = ⟨α, fun ξ ↦ rhoOne C hC ξ.1 β⟩} := by rfl

private lemma restrict_mem_minimalWalkTree (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C)
    {s : Order.EndExtensionTree Omega1.{u} ℕ} (hs : s ∈ minimalWalkTree C hC)
    {γ : Omega1.{u}} (hγ : γ ≤ s.len) : s.restrict γ hγ ∈ minimalWalkTree C hC := by
  rcases hs with ⟨α, β, hαβ, rfl⟩; exact ⟨γ, β, hγ.trans hαβ, rfl⟩

private noncomputable def predOrderIsoIioMinimalWalk (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C)
    (s : minimalWalkTree C hC) : Set.Iio s ≃o Set.Iio s.1.len where
  toFun t := ⟨t.1.1.len, Order.EndExtensionTree.len_lt_of_lt t.2⟩
  invFun γ := ⟨⟨s.1.restrict γ.1 γ.2.le, restrict_mem_minimalWalkTree C hC s.2 γ.2.le⟩,
    Order.EndExtensionTree.restrict_lt s.1 γ.2⟩
  left_inv t := Subtype.ext (Subtype.ext (Order.EndExtensionTree.eq_restrict_of_le t.2.le))
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := fun {t₁ t₂} ↦
    ⟨fun h ↦ by
      change t₁.1.1 ≤ t₂.1.1
      rw [← Order.EndExtensionTree.eq_restrict_of_le t₁.2.le,
        ← Order.EndExtensionTree.eq_restrict_of_le t₂.2.le]
      exact (Order.EndExtensionTree.restrict_le_restrict_iff s.1 _ _).mpr h,
    fun h ↦ Order.EndExtensionTree.len_le_of_le h⟩

private lemma treeHeight_minimalWalkTree (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) (s : minimalWalkTree C hC) :
    Order.treeHeight
      ((Order.isSetTheoreticTree_endExtensionTree Omega1.{u} ℕ).subtype (minimalWalkTree C hC)) s =
      Ordinal.typein LT.lt s.1.len := by
  let hT := (Order.isSetTheoreticTree_endExtensionTree Omega1.{u} ℕ).subtype (minimalWalkTree C hC)
  rw [Order.treeHeight_eq_type]
  let e := predOrderIsoIioMinimalWalk C hC s
  let hri : @RelIso (Set.Iio s) (Set.Iio s.1.len) (fun x y ↦ x.1 < y.1) LT.lt :=
    { toEquiv := e.toEquiv, map_rel_iff' := e.lt_iff_lt }
  exact ((@Ordinal.type_eq (Set.Iio s) (Set.Iio s.1.len) _ _ (hT s) inferInstance).mpr ⟨hri⟩).trans
    (Ordinal.type_Iio_lt s.1.len)

/-- Every ladder system induces a genuine Aronszajn tree `minimalWalkTree C hC` ($T(\rho_1)$). -/
theorem isAronszajnTree_minimalWalkTree (C : Omega1.{u} → Set Omega1.{u})
    (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C) :
    Order.IsAronszajnTree (minimalWalkTree C hC) := by
  classical
  let hT : Order.IsSetTheoreticTree (minimalWalkTree C hC) :=
    (Order.isSetTheoreticTree_endExtensionTree Omega1.{u} ℕ).subtype (minimalWalkTree C hC)
  have hOm1 : Order.IsOmega1Tree (minimalWalkTree C hC) := by
    refine Order.isOmega1Tree_iff.mpr ⟨hT, fun α hα ↦ ?_,
      Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_⟩
    · have hα' : α < Ordinal.type (α := Omega1.{u}) LT.lt := by
        rwa [Ordinal.type_toType, Cardinal.ord_aleph]
      let γ : Omega1.{u} := Ordinal.enum LT.lt ⟨α, hα'⟩
      refine ⟨⟨⟨γ, fun ξ ↦ rhoOne C hC ξ.1 γ⟩, γ, γ, le_rfl, rfl⟩, ?_⟩
      rw [Order.mem_treeLevel_iff, treeHeight_minimalWalkTree]
      exact Ordinal.typein_enum LT.lt hα'
    · rw [Order.mem_treeLevel_iff, treeHeight_minimalWalkTree] at hs
      exact (Ordinal.typein_lt_self s.1.len).ne (hs.trans (Cardinal.ord_aleph 1).symm)
  have hlev : ∀ α < ω₁, (Order.treeLevel hOm1.isSetTheoreticTree α).Countable := by
    intro α hα
    have hα' : α < Ordinal.type (α := Omega1.{u}) LT.lt := by
      rwa [Ordinal.type_toType, Cardinal.ord_aleph]
    let γ : Omega1.{u} := Ordinal.enum LT.lt ⟨α, hα'⟩
    let L_γ := {s : Order.EndExtensionTree Omega1.{u} ℕ | s ∈ minimalWalkTree C hC ∧ s.len = γ}
    have hL_cnt : L_γ.Countable := by
      have : Countable (Set.Iio γ) := countable_Iio_omega1 γ
      let diffSet (s : L_γ) : Set (Set.Iio γ × ℕ) :=
        {p | s.1.val ⟨p.1.1, s.2.2.symm ▸ p.1.2⟩ ≠ rhoOne C hC p.1.1 γ ∧
          p.2 = s.1.val ⟨p.1.1, s.2.2.symm ▸ p.1.2⟩}
      have hfin_diff : ∀ s : L_γ, (diffSet s).Finite := by
        rintro ⟨s, ⟨α', β, hαβ, hs_eq⟩, hlen⟩
        have hαγ : α' = γ := by rw [← hlen, hs_eq]
        subst hαγ
        have : Finite {ξ : Omega1.{u} | ξ < γ ∧ rhoOne C hC ξ γ ≠ rhoOne C hC ξ β} :=
          (finite_lt_rhoOne_ne C hC hαβ).to_subtype
        let g : {ξ : Omega1.{u} | ξ < γ ∧ rhoOne C hC ξ γ ≠ rhoOne C hC ξ β} → Set.Iio γ × ℕ :=
          fun ξ ↦ (⟨ξ.1, ξ.2.1⟩, rhoOne C hC ξ.1 β)
        refine (Set.finite_range g).subset fun ⟨⟨ξ, hξα⟩, k⟩ ⟨hdiff, hk⟩ ↦ ?_
        have hsval : s.val ⟨ξ, hlen.symm ▸ hξα⟩ = rhoOne C hC ξ β := by cases hs_eq; rfl
        exact ⟨⟨ξ, hξα, hsval ▸ Ne.symm hdiff⟩, Prod.ext rfl (hk.trans hsval).symm⟩
      let enc : L_γ → Finset (Set.Iio γ × ℕ) := fun s ↦ (hfin_diff s).toFinset
      have henc_inj : Function.Injective enc := fun s₁ s₂ hEq ↦ by
        have hdiff_eq : diffSet s₁ = diffSet s₂ := by
          ext p; simpa [enc, Set.Finite.mem_toFinset] using Finset.ext_iff.mp hEq p
        refine Subtype.ext (Order.EndExtensionTree.ext (s₁.2.2.trans s₂.2.2.symm) fun i hi ↦ ?_)
        have hiγ : i < γ := s₁.2.2 ▸ hi
        change s₁.1.val ⟨i, s₁.2.2.symm ▸ hiγ⟩ = s₂.1.val ⟨i, s₂.2.2.symm ▸ hiγ⟩
        by_cases h1 : s₁.1.val ⟨i, s₁.2.2.symm ▸ hiγ⟩ = rhoOne C hC i γ
        · by_contra hne12
          have hp2 : (⟨i, hiγ⟩, s₂.1.val ⟨i, s₂.2.2.symm ▸ hiγ⟩) ∈ diffSet s₂ :=
            ⟨h1 ▸ Ne.symm hne12, rfl⟩
          rw [← hdiff_eq] at hp2; exact hp2.1 h1
        · have hp1 : (⟨i, hiγ⟩, s₁.1.val ⟨i, s₁.2.2.symm ▸ hiγ⟩) ∈ diffSet s₁ := ⟨h1, rfl⟩
          rw [hdiff_eq] at hp1; exact hp1.2
      have : Countable L_γ := Function.Injective.countable henc_inj
      exact Set.to_countable L_γ
    refine Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn
      (hL_cnt.mono fun _ ⟨s, hs, hEq⟩ ↦ ?_)
    subst hEq
    rw [Order.mem_treeLevel_iff, treeHeight_minimalWalkTree] at hs
    exact ⟨s.2, Ordinal.typein_injective LT.lt (hs.trans (Ordinal.typein_enum LT.lt hα').symm)⟩
  refine Order.isAronszajnTree_of_isOmega1Tree hOm1 hlev fun B hB ↦ ?_
  by_contra hunc
  have hbound_not : ¬ ∃ β < ω₁, ∀ x ∈ B, Order.treeHeight hOm1.isSetTheoreticTree x < β :=
    fun ⟨β, hβ, hxb⟩ ↦ hunc ((TauCeti.countable_iff_exists_lt_omega_one_forall_lt (s := B)
      (fun x _ ↦ hOm1.treeHeight_lt_omega_one x) hlev).mpr ⟨β, hβ, hxb⟩)
  push Not at hbound_not
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  have hex : ∀ γ : Omega1.{u}, ∃ t ∈ B, γ < t.1.len := fun γ ↦ by
    obtain ⟨t, htB, hle⟩ := hbound_not (Ordinal.typein LT.lt (Order.succ γ))
      (by simpa [Cardinal.ord_aleph] using Ordinal.typein_lt_self (Order.succ γ))
    rw [treeHeight_minimalWalkTree, (Ordinal.typein (α := Omega1.{u}) LT.lt).le_iff_le] at hle
    exact ⟨t, htB, (Order.lt_succ γ).trans_le hle⟩
  choose tB htB_mem htB_len using hex
  let g : Omega1.{u} → ℕ := fun γ ↦ (tB γ).1.val ⟨γ, htB_len γ⟩
  have hex_n : ∃ n : ℕ, ¬ (g ⁻¹' {n}).Countable := by
    by_contra! hall
    have huniv_g : (Set.univ : Set Omega1.{u}) = ⋃ n : ℕ, g ⁻¹' {n} := by ext γ; simp
    exact (not_countable_iff.mpr Order.isOmega1Tree_aleph_one_ord_toType.uncountable)
      (Set.countable_univ_iff.mp (huniv_g ▸ Set.countable_iUnion hall))
  obtain ⟨n, hn_unc⟩ := hex_n
  let emb0 : ℕ ↪ ↥(g ⁻¹' {n}) :=
    Set.Infinite.natEmbedding (g ⁻¹' {n}) fun hfin ↦ hn_unc hfin.countable
  let f : ℕ ↪ Omega1.{u} := emb0.trans (Function.Embedding.subtype _)
  obtain ⟨β_ord, hβ_ord, hβ_bound⟩ :=
    (Set.countable_range (fun k : ℕ ↦ Ordinal.typein LT.lt (f k))).exists_lt_omega_one_forall_lt
      (r := id) (by
        rintro _ ⟨k, rfl⟩; simpa [Cardinal.ord_aleph] using Ordinal.typein_lt_self (f k))
  have hβ_ord' : β_ord < Ordinal.type (α := Omega1.{u}) LT.lt := by
    rwa [Ordinal.type_toType, Cardinal.ord_aleph]
  let δ : Omega1.{u} := Ordinal.enum LT.lt ⟨β_ord, hβ_ord'⟩
  have hf_lt_δ : ∀ k : ℕ, f k < δ := fun k ↦ by
    rw [← (Ordinal.typein (α := Omega1.{u}) LT.lt).lt_iff_lt, Ordinal.typein_enum LT.lt hβ_ord']
    exact hβ_bound _ ⟨k, rfl⟩
  let u := tB δ
  have hfn_lt_u : ∀ k : ℕ, f k < u.1.len := fun k ↦ (hf_lt_δ k).trans (htB_len δ)
  obtain ⟨α, β, hαβ, hu_eq⟩ := u.2
  have hfn_lt_β : ∀ k : ℕ, f k < β := fun k ↦
    ((congrArg Order.EndExtensionTree.len hu_eq) ▸ hfn_lt_u k).trans_le hαβ
  have hval_n : ∀ k : ℕ, rhoOne C hC (f k) β = n := fun k ↦ by
    have hcomp : tB (f k) ≤ u ∨ u ≤ tB (f k) := by
      by_cases hEq : tB (f k) = u
      · exact .inl hEq.le
      · exact Order.isTreeChain_iff.mp hB (htB_mem (f k)) (htB_mem δ) hEq
    have hval_eq : u.1.val ⟨f k, hfn_lt_u k⟩ = (tB (f k)).1.val ⟨f k, htB_len (f k)⟩ :=
      hcomp.elim (fun hle ↦ (Order.EndExtensionTree.val_eq_of_le hle (htB_len (f k))).symm)
        (fun hle ↦ Order.EndExtensionTree.val_eq_of_le hle (hfn_lt_u k))
    have hgen : ∀ (s : Order.EndExtensionTree Omega1.{u} ℕ) (h : f k < s.len),
        s = ⟨α, fun ξ ↦ rhoOne C hC ξ.1 β⟩ → s.val ⟨f k, h⟩ = rhoOne C hC (f k) β :=
      fun _ _ hEq ↦ by cases hEq; rfl
    exact (hgen u.1 (hfn_lt_u k) hu_eq).symm.trans (hval_eq.trans (emb0 k).2)
  exact (finite_lt_rhoOne_le C hC β n).not_infinite
    (Set.infinite_of_injective_forall_mem f.injective fun k ↦ ⟨hfn_lt_β k, (hval_n k).le⟩)

end TodorcevicMinimalWalks

/-! ### 3. Tree Hierarchy Comparisons (Special Aronszajn, Suslin, Kurepa) -/

section TreeHierarchy

variable {T : Type u} [PartialOrder T]

/-- Every Aronszajn tree has only countable chains, hence cannot be a Kurepa tree. -/
theorem isAronszajnTree_not_isKurepaTree (hA : Order.IsAronszajnTree T) :
    ¬ Order.IsKurepaTree T := by
  intro hK
  have hpos : (0 : Cardinal.{u}) < #(Order.cofinalBranches
      hK.isOmega1Tree.isSetTheoreticTree (Cardinal.aleph 1)) :=
    (Cardinal.aleph_pos 2).trans_le hK.aleph_two_le_mk_cofinalBranches
  obtain ⟨b⟩ := Cardinal.mk_ne_zero_iff.mp hpos.ne'
  have hb := Order.mem_cofinalBranches_iff.mp b.2
  have hcard : #b.1 = Cardinal.aleph.{u} 1 := hb.mk_eq hK.isOmega1Tree.isKappaTree
  exact (not_lt_of_ge (Cardinal.mk_le_aleph0_iff.mpr (hA.countable_of_isTreeChain hb.isTreeChain)))
    (Cardinal.aleph0_lt_aleph_one.trans_eq hcard.symm)

/-- Every Suslin tree is an Aronszajn tree. -/
theorem isAronszajnTree_of_isSuslinTree (hS : Order.IsSuslinTree T) :
    Order.IsAronszajnTree T := by
  obtain ⟨hST, hcard, hchain, hanti⟩ := Order.isSuslinTree_iff.mp hS
  have hlev_cnt : ∀ α : Ordinal.{u}, (Order.treeLevel hST α).Countable :=
    fun α ↦ hanti _ (hST.isTreeAntichain_treeLevel α)
  have h_empty : Order.treeLevel hST ω₁ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
    have hmk_le : #(Set.Iio t) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr
      (hchain (Set.Iio t) fun _ hx _ hy _ ↦ hST.comparable_of_le_common hx.le hy.le)
    have hc := congrArg Ordinal.card ((Order.treeHeight_eq_type hST t).symm.trans
      (Order.mem_treeLevel_iff.mp ht))
    rw [Ordinal.card_type, Ordinal.card_omega] at hc
    exact (not_lt_of_ge hmk_le) (Cardinal.aleph0_lt_aleph_one.trans_eq hc.symm)
  have h_nonempty : ∀ α < ω₁, (Order.treeLevel hST α).Nonempty := by
    intro α hα
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcnt : (Set.univ : Set T).Countable :=
      (TauCeti.countable_preimage_Iio_of_lt_omega_one (r := Order.treeHeight hST) hα
        (fun o _ ↦ hlev_cnt o)).mono fun t _ ↦ hST.treeHeight_lt_of_treeLevel_eq_empty hemp t
    exact (not_lt_of_ge (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hcnt)))
      (Cardinal.aleph0_lt_aleph_one.trans_le hcard)
  exact Order.isAronszajnTree_of_isOmega1Tree
    (Order.isOmega1Tree_iff.mpr ⟨hST, h_nonempty, h_empty⟩) (fun α _ ↦ hlev_cnt α) hchain

/-- Every Suslin tree fails to be a special tree. -/
theorem isSuslinTree_not_isSpecialTree (hS : Order.IsSuslinTree T) : ¬ IsSpecialTree T := by
  rintro ⟨A, hA, hcov⟩
  have hanti := (Order.isSuslinTree_iff.mp hS).2.2.2
  have hcard := (Order.isSuslinTree_iff.mp hS).2.1
  exact (not_lt_of_ge (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp
    (hcov ▸ Set.countable_iUnion fun n ↦ hanti (A n) (hA n)))))
    (Cardinal.aleph0_lt_aleph_one.trans_le hcard)

/-- **Kurepa–Suslin–Aronszajn Tree Hierarchy Comparisons**. -/
theorem kurepaSuslin_treeHierarchy_comparisons :
    (∀ (T : Type u) [PartialOrder T], IsSpecialAronszajnTree T →
      Order.IsAronszajnTree T ∧ ¬ Order.IsSuslinTree T ∧ ¬ Order.IsKurepaTree T) ∧
    (∀ (T : Type u) [PartialOrder T], Order.IsSuslinTree T →
      Order.IsAronszajnTree T ∧ ¬ IsSpecialTree T ∧ ¬ Order.IsKurepaTree T) ∧
    (∀ (T : Type u) [PartialOrder T], Order.IsKurepaTree T →
      ¬ Order.IsAronszajnTree T ∧ ¬ Order.IsSuslinTree T) ∧
    ¬ PaperLib.Cardinal.HasTreeProperty (Cardinal.aleph.{u} 1) :=
  ⟨fun _ _ hSA ↦ ⟨hSA.isAronszajnTree, hSA.not_isSuslinTree,
      isAronszajnTree_not_isKurepaTree hSA.isAronszajnTree⟩,
   fun _ _ hS ↦ let hA := isAronszajnTree_of_isSuslinTree hS
      ⟨hA, isSuslinTree_not_isSpecialTree hS, isAronszajnTree_not_isKurepaTree hA⟩,
   fun _ _ hK ↦ ⟨fun hA ↦ isAronszajnTree_not_isKurepaTree hA hK,
      fun hS ↦ isAronszajnTree_not_isKurepaTree (isAronszajnTree_of_isSuslinTree hS) hK⟩,
   not_hasTreeProperty_aleph_one⟩

end TreeHierarchy

/-! ### 4. Sierpiński's Explicit 2-Coloring Witnessing $\omega_1 \not\to (\omega_1)^2_2$ -/

section SierpinskiColoring

private noncomputable def omega1RealEmbedding : Omega1.{u} ↪ ℝ :=
  have hne : Nonempty (Omega1.{u} ↪ ULift.{u} ℝ) := Cardinal.lift_mk_le'.mp (by simp)
  (Classical.choice hne).trans ⟨ULift.down, ULift.down_injective⟩

/-- Sierpiński's explicit 2-coloring on 2-element subsets of `Omega1`. -/
noncomputable def sierpinskiColoring (s : {s : Finset Omega1.{u} // s.card = 2}) : Fin 2 :=
  let hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
  if omega1RealEmbedding.{u} (s.1.min' hne) < omega1RealEmbedding.{u} (s.1.max' hne)
  then 0 else 1

private lemma sierpinskiColoring_pair {x y : Omega1.{u}} (hxy : x < y) :
    sierpinskiColoring ⟨{x, y}, Finset.card_pair hxy.ne⟩ =
      if omega1RealEmbedding.{u} x < omega1RealEmbedding.{u} y then 0 else 1 := by
  dsimp only [sierpinskiColoring]
  have hne : ({x, y} : Finset Omega1.{u}).Nonempty := ⟨x, Finset.mem_insert_self x {y}⟩
  have hmin : ({x, y} : Finset Omega1.{u}).min' hne = x :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self x {y}))
      (Finset.le_min' _ _ _ fun _ hz ↦ (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ le_rfl)
        fun hz' ↦ (Finset.mem_singleton.mp hz') ▸ hxy.le)
  have hmax : ({x, y} : Finset Omega1.{u}).max' hne = y :=
    le_antisymm (Finset.max'_le _ _ _ fun _ hz ↦ (Finset.mem_insert.mp hz).elim
        (fun h ↦ h ▸ hxy.le) fun hz' ↦ (Finset.mem_singleton.mp hz') ▸ le_rfl)
      (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
  rw [hmin, hmax]

private lemma countable_of_strictMono_real {H : Set Omega1.{u}} {f : H → ℝ}
    (hf : StrictMono f) : H.Countable := by
  let H' : Set H := {x : H | ∃ y : H, x < y}
  have hcnt_top : {x : H | ¬ ∃ y : H, x < y}.Countable := Set.Subsingleton.countable
    fun x hx y hy ↦ (lt_trichotomy x y).resolve_left (fun h ↦ hx ⟨y, h⟩) |>.resolve_right
      (fun h ↦ hy ⟨x, h⟩)
  let next : H' → H := fun x ↦ WellFounded.min wellFounded_lt {y : H | x.1 < y} x.2
  have hnext_gt : ∀ x : H', x.1 < next x :=
    fun x ↦ WellFounded.min_mem wellFounded_lt {y : H | x.1 < y} x.2
  have hnext_min : ∀ (x : H') (y : H), x.1 < y → next x ≤ y :=
    fun x y hxy ↦ not_lt.mp (WellFounded.not_lt_min wellFounded_lt {y : H | x.1 < y} hxy)
  choose q hq_lt hq_gt using fun x : H' ↦ exists_rat_btwn (hf (hnext_gt x))
  have hq_inj : Function.Injective q := fun x y hEq ↦ by
    by_contra hne
    rcases lt_trichotomy x.1 y.1 with hlt | hEq' | hgt
    · exact ((hq_gt x).trans ((hf.monotone (hnext_min x y.1 hlt)).trans_lt (hq_lt y))).ne
        (congrArg (fun r : ℚ ↦ (r : ℝ)) hEq)
    · exact hne (Subtype.ext hEq')
    · exact ((hq_gt y).trans ((hf.monotone (hnext_min y x.1 hgt)).trans_lt (hq_lt x))).ne
        (congrArg (fun r : ℚ ↦ (r : ℝ)) hEq.symm)
  have hcnt_H' : H'.Countable := Set.countable_iff_exists_injective.mpr
    ⟨fun x ↦ Encodable.encode (q x), Encodable.encode_injective.comp hq_inj⟩
  have huniv : (Set.univ : Set H) = H' ∪ {x : H | ¬ ∃ y : H, x < y} := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff, H']; exact em _
  have : Countable H := Set.countable_univ_iff.mp (huniv ▸ hcnt_H'.union hcnt_top)
  exact Set.to_countable H

/-- Every monochromatic subset for `sierpinskiColoring` is countable. -/
theorem sierpinskiColoring_countable_of_isMonochromatic {H : Set Omega1.{u}}
    (hH : Set.IsMonochromatic 2 sierpinskiColoring H) : H.Countable := by
  obtain ⟨c, hc⟩ := Set.isMonochromatic_iff.mp hH
  have hc_pair : ∀ {x y : H}, x < y →
      (if omega1RealEmbedding.{u} x.1 < omega1RealEmbedding.{u} y.1 then (0 : Fin 2) else 1) = c :=
    fun {x y} hxy ↦ by
      have hsub : ({x.1, y.1} : Set Omega1.{u}) ⊆ H := fun _ hz ↦
        hz.elim (fun h ↦ h ▸ x.2) fun h ↦ (Set.mem_singleton_iff.mp h) ▸ y.2
      have := hc ⟨{x.1, y.1}, Finset.card_pair (Subtype.coe_injective.ne hxy.ne)⟩
        (by simpa [Finset.coe_insert, Finset.coe_singleton] using hsub)
      rwa [sierpinskiColoring_pair (Subtype.coe_lt_coe.mpr hxy)] at this
  fin_cases c
  · refine countable_of_strictMono_real (f := fun x : H ↦ omega1RealEmbedding.{u} x.1)
      fun x y hxy ↦ by have h := hc_pair hxy; by_contra hnot; simp [hnot] at h
  · refine countable_of_strictMono_real (f := fun x : H ↦ - omega1RealEmbedding.{u} x.1)
      fun x y hxy ↦ ?_
    have hnot : ¬ (omega1RealEmbedding.{u} x.1 < omega1RealEmbedding.{u} y.1) := fun hlt ↦ by
      have h := hc_pair hxy; simp [hlt] at h
    exact neg_lt_neg (lt_of_le_of_ne (not_lt.mp hnot)
      fun hEq ↦ hxy.ne (Subtype.ext (omega1RealEmbedding.{u}.injective hEq.symm)))

/-- **Sierpiński's Theorem**: $\aleph_1 \not\to (\aleph_1)^2_2$. -/
theorem not_partitionArrow_aleph_one_two_two :
    ¬ Cardinal.PartitionArrow.{u} (Cardinal.aleph 1) (Cardinal.aleph 1) 2 2 := by
  intro hpart
  obtain ⟨H, hHcard, hHmono⟩ := (Cardinal.partitionArrow_iff.mp hpart)
    Omega1.{u} (Cardinal.mk_ord_toType (Cardinal.aleph.{u} 1)) sierpinskiColoring
  exact (not_lt_of_ge (Cardinal.mk_le_aleph0_iff.mpr
    (sierpinskiColoring_countable_of_isMonochromatic hHmono)))
    (Cardinal.aleph0_lt_aleph_one.trans_eq hHcard.symm)

/-- **Sierpiński's Non-Ramsey Theorem on $\omega_1$**. -/
theorem sierpinskiColoring_omega1_nonRamsey :
    (∃ c : {s : Finset Omega1.{u} // s.card = 2} → Fin 2,
      ∀ H : Set Omega1.{u}, Set.IsMonochromatic 2 c H → H.Countable) ∧
    ¬ Cardinal.PartitionArrow.{u} (Cardinal.aleph 1) (Cardinal.aleph 1) 2 2 ∧
    ¬ PaperLib.Cardinal.HasTreeProperty (Cardinal.aleph.{u} 1) :=
  ⟨⟨sierpinskiColoring, fun _ hH ↦ sierpinskiColoring_countable_of_isMonochromatic hH⟩,
    not_partitionArrow_aleph_one_two_two, not_hasTreeProperty_aleph_one⟩

end SierpinskiColoring

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive and negative `[Nontrivial]` witnesses for `IsSpecialTree` and
`IsSpecialAronszajnTree`. -/
private theorem nontrivial_isSpecialTree_and_isSpecialAronszajnTree_witnesses :
    (Nontrivial (ULift.{u} ℕ) ∧ IsSpecialTree (ULift.{u} ℕ) ∧
      ¬ IsSpecialAronszajnTree (ULift.{u} ℕ)) ∧
    (Nontrivial (aronszajnRatSubtree.{u}) ∧ IsSpecialAronszajnTree (aronszajnRatSubtree.{u})) ∧
    (Nontrivial Omega1.{u} ∧ ¬ IsSpecialTree Omega1.{u} ∧
      ¬ IsSpecialAronszajnTree Omega1.{u}) := by
  have hnat_sp : IsSpecialTree (ULift.{u} ℕ) :=
    isSpecialTree_of_strictMono_rat (f := fun x : ULift.{u} ℕ ↦ (x.down : ℚ))
      fun _ _ h ↦ Nat.cast_lt.mpr h
  have hrat_unc : Uncountable (aronszajnRatSubtree.{u}) :=
    isSpecialAronszajnTree_aronszajnRatSubtree.isAronszajnTree.uncountable
  have hom_not_sp : ¬ IsSpecialTree Omega1.{u} := fun hsp ↦
    (not_countable_iff.mpr Order.isOmega1Tree_aleph_one_ord_toType.uncountable)
      (Set.countable_univ_iff.mp (hsp.countable_of_isTreeChain fun _ _ _ _ _ ↦ le_total _ _))
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  exact ⟨⟨inferInstance, hnat_sp, fun h ↦ Order.not_isAronszajnTree_ulift_nat h.isAronszajnTree⟩,
    ⟨inferInstance, isSpecialAronszajnTree_aronszajnRatSubtree⟩,
    ⟨⟨⟨omega1Bot.{u}, Order.succ omega1Bot.{u}, (Order.lt_succ omega1Bot.{u}).ne⟩⟩,
      hom_not_sp, fun h ↦ hom_not_sp h.isSpecialTree⟩⟩

/-- Concrete witness for `PaperLib.SetTheory.MinimalWalk.IsLadderSystem`, `minimalWalk`,
`rhoZero`, `rhoOne`, and `PaperLib.SetTheory.MinimalWalk.walkRho2`. -/
private theorem minimalWalk_witnesses :
    ∃ (C : Omega1.{u} → Set Omega1.{u}) (hC : PaperLib.SetTheory.MinimalWalk.IsLadderSystem C)
      (α : Omega1.{u}), IsMin α ∧
      minimalWalk C hC α α = [] ∧ PaperLib.SetTheory.MinimalWalk.walkRho2 C hC α α = 0 ∧
      minimalWalk C hC α (Order.succ α) = [Order.succ α] ∧
      PaperLib.SetTheory.MinimalWalk.walkRho2 C hC α (Order.succ α) = 1 ∧
      stepWeight C α (Order.succ α) = 0 ∧
      rhoZero C hC α (Order.succ α) = [0] ∧ rhoOne C hC α (Order.succ α) = 0 := by
  obtain ⟨C, hC⟩ := PaperLib.SetTheory.MinimalWalk.exists_ladderSystem_omega1.{u}
  have : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  have hlt : omega1Bot.{u} < Order.succ omega1Bot.{u} := Order.lt_succ omega1Bot.{u}
  have hstep_eq :
      PaperLib.SetTheory.MinimalWalk.walkStep C hC omega1Bot.{u} (Order.succ omega1Bot.{u}) hlt =
        omega1Bot.{u} :=
    le_antisymm (Order.lt_succ_iff.mp (PaperLib.SetTheory.MinimalWalk.walkStep_lt C hC hlt))
      (omega1Bot_le _)
  have hinter_empty : C (Order.succ omega1Bot.{u}) ∩ Set.Iio omega1Bot.{u} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x ⟨_, hx⟩ ↦ (omega1Bot_le x).not_gt hx
  have hsw : stepWeight C omega1Bot.{u} (Order.succ omega1Bot.{u}) = 0 := by
    rw [stepWeight_def, hinter_empty, Set.ncard_empty]
  exact ⟨C, hC, omega1Bot.{u}, isMin_omega1Bot, minimalWalk_of_le C hC le_rfl,
    PaperLib.SetTheory.MinimalWalk.walkRho2_self C hC omega1Bot.{u},
    by rw [minimalWalk_of_lt C hC hlt, hstep_eq, minimalWalk_of_le C hC le_rfl],
    by rw [PaperLib.SetTheory.MinimalWalk.walkRho2_of_lt C hC hlt, hstep_eq,
      PaperLib.SetTheory.MinimalWalk.walkRho2_self C hC], hsw,
    by rw [rhoZero_of_lt C hC hlt, hsw, hstep_eq, rhoZero_of_le C hC le_rfl],
    by rw [rhoOne_of_lt C hC hlt, hsw, hstep_eq, rhoOne_of_le C hC le_rfl, max_self]⟩

/-- Non-triviality witnesses for `sierpinskiColoring`. -/
private theorem sierpinskiColoring_witnesses :
    Set.IsMonochromatic 2 (sierpinskiColoring.{u}) (∅ : Set Omega1.{u}) ∧
      ¬ Set.IsMonochromatic 2 (sierpinskiColoring.{u}) (Set.univ : Set Omega1.{u}) :=
  ⟨Set.isMonochromatic_iff.mpr ⟨0, fun s hs ↦
      let ⟨_, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.1.card); False.elim (hs hx)⟩,
   fun h ↦ (not_countable_iff.mpr Order.isOmega1Tree_aleph_one_ord_toType.uncountable)
     (Set.countable_univ_iff.mp (sierpinskiColoring_countable_of_isMonochromatic h))⟩

end Witnesses

end PaperLib.SetTheory.SpecialTree
