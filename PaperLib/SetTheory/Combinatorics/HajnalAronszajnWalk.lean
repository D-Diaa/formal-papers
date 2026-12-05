module

public import PaperLib.SetTheory.Cardinal.AronszajnTree
public import PaperLib.SetTheory.Cardinal.PartitionCalculus
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Countable.Small
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Denumerable
import Mathlib.Order.SuccPred.Limit
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteQuotient
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Set Mappings, Rational Aronszajn Trees, and Minimal Walks on $\omega_1$

Universe-polymorphic development under standard Lean axioms of:
1. **Lázár & Fodor–Hajnal Free-Set Theorem** (`namespace PaperLib.Set`, extending `Set.IsFreeFor`):
   `PaperLib.Set.lazar_isFreeFor_finite`, `PaperLib.Set.erdosHajnal_listColoring`,
   `PaperLib.Set.hajnal_isFreeFor` (both regular and singular cardinals), and sharpness
   `PaperLib.Set.not_exists_isFreeFor_card_two_Iio`.
2. **Rational Aronszajn Tree on $\omega_1$** (`namespace PaperLib.Order`,
   extending `Order.EndExtensionTree`):
   `PaperLib.Order.aronszajnRatSubtree`, root/successor membership
   (`PaperLib.Order.empty_mem_aronszajnRatSubtree`,
   `PaperLib.Order.snoc_mem_aronszajnRatSubtree`),
   `PaperLib.Order.isAronszajnTree_aronszajnRatSubtree`, and
   `PaperLib.Order.exists_injective_rat_aronszajnTree`.
3. **Todorčević Minimal Walks & `ρ₂` Oscillation on $\omega_1$**
   (`namespace PaperLib.SetTheory.MinimalWalk`):
   `IsLadderSystem`, `exists_ladderSystem_omega1`, `walkStep`, `walkTrace`, `walkRho2`,
   `walkRho2_add_of_mem_walkTrace`, `exists_threshold_walkRho2_add`, and
   `exists_pair_walkRho2_ge_of_uncountable`.
-/

public section
universe u v
open Cardinal Order Set

/-! ### Part 1: Lázár and Fodor–Hajnal Free-Set Theorem -/

namespace PaperLib.Set

/-- The empty set is always `IsFreeFor f`. -/
theorem isFreeFor_empty {α : Type u} (f : α → Set α) : IsFreeFor f ∅ :=
  isFreeFor_iff.mpr fun _ hx ↦ hx.elim

/-- A singleton `{x}` is `IsFreeFor f` if and only if `x ∉ f x`. -/
theorem isFreeFor_singleton_iff {α : Type u} {f : α → Set α} {x : α} :
    IsFreeFor f {x} ↔ x ∉ f x := by
  rw [isFreeFor_iff]
  exact ⟨fun h ↦ h rfl rfl, fun hx _ h1 _ h2 ↦ by rw [h1, h2]; exact hx⟩

/-- Transport of `Set.IsFreeFor` along a bijection `e : α ≃ β`. -/
theorem isFreeFor_equiv_iff {α : Type u} {β : Type v} (e : α ≃ β) (f : α → Set α) (H : Set α) :
    IsFreeFor (fun b ↦ e '' f (e.symm b)) (e '' H) ↔ IsFreeFor f H := by
  simp only [isFreeFor_iff]
  refine ⟨fun h _ hx _ hy hyf ↦
      h ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ ⟨_, by simpa using hyf, rfl⟩,
    fun h _ ⟨x, hx, h1⟩ _ ⟨y, hy, h2⟩ ⟨z, hzf, hze⟩ ↦ ?_⟩
  subst h1; subst h2; rw [e.symm_apply_apply] at hzf; exact h hx hy (e.injective hze ▸ hzf)

private lemma exists_finset_coloring {α : Type u} {n : ℕ}
    (f : α → Set α) (hanti : ∀ x, x ∉ f x) (hbound : ∀ x, #(f x) ≤ n) (F : Finset α) :
    ∃ c : α → Fin (2 * n + 1), ∀ x ∈ F, ∀ y ∈ F, y ∈ f x → c x ≠ c y := by
  classical
  have hfin : ∀ x, (f x).Finite := fun x ↦
    Cardinal.lt_aleph0_iff_set_finite.mp ((hbound x).trans_lt Cardinal.natCast_lt_aleph0)
  let g : α → Finset α := fun x ↦ (hfin x).toFinset
  have hg_mem : ∀ x y, y ∈ g x ↔ y ∈ f x := fun x _ ↦ Set.Finite.mem_toFinset (hfin x)
  have hg_card : ∀ x, (g x).card ≤ n := fun x ↦ Nat.cast_le.mp
    ((Cardinal.mk_coe_finset.symm.trans
      (Cardinal.mk_congr (Equiv.subtypeEquivRight (hg_mem x)))).trans_le (hbound x))
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases hF : F = ∅
    · subst hF; exact ⟨fun _ ↦ 0, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
    · have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
      let outD : α → ℕ := fun v ↦ (F ∩ g v).card
      let inD : α → ℕ := fun v ↦ (F.filter fun u ↦ v ∈ g u).card
      have hswap : ∑ v ∈ F, inD v = ∑ u ∈ F, outD u := calc
        ∑ v ∈ F, inD v = ∑ v ∈ F, ∑ u ∈ F, if v ∈ g u then 1 else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by simp [inD, Finset.card_filter]
        _ = ∑ u ∈ F, ∑ v ∈ F, if v ∈ g u then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ F, outD u := Finset.sum_congr rfl fun u _ ↦ by
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      have hsum_out : ∑ v ∈ F, outD v ≤ F.card * n :=
        (Finset.sum_le_sum fun v _ ↦
          (Finset.card_le_card Finset.inter_subset_right).trans (hg_card v)).trans (by simp)
      obtain ⟨v, hvF, hvdeg⟩ : ∃ v ∈ F, outD v + inD v ≤ 2 * n := by
        by_contra hall; push Not at hall
        have htot : ∑ v ∈ F, (outD v + inD v) ≤ F.card * (2 * n) := by
          rw [Finset.sum_add_distrib, hswap]; linarith
        have hge : F.card * (2 * n + 1) ≤ ∑ v ∈ F, (outD v + inD v) :=
          (by simp : F.card * (2 * n + 1) = ∑ _v ∈ F, (2 * n + 1)).trans_le
            (Finset.sum_le_sum fun v hv ↦ hall v hv)
        have hpos : 0 < F.card := hne.card_pos; nlinarith
      obtain ⟨c₀, hc₀⟩ := ih (F.erase v) (Finset.erase_ssubset hvF)
      let N : Finset α := (F ∩ g v) ∪ (F.filter fun u ↦ v ∈ g u)
      have himg : (N.image c₀).card < (Finset.univ : Finset (Fin (2 * n + 1))).card :=
        Finset.card_image_le.trans_lt (((Finset.card_union_le _ _).trans hvdeg).trans_lt (by simp))
      obtain ⟨k, hk⟩ : (Finset.univ \ N.image c₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr
        fun hemp ↦ himg.not_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      have hkN : k ∉ N.image c₀ := (Finset.mem_sdiff.mp hk).2
      refine ⟨Function.update c₀ v k, fun x hx y hy hyf ↦ ?_⟩
      have hxy : x ≠ y := fun h ↦ hanti x (h ▸ hyf)
      by_cases hxv : x = v
      · subst hxv; rw [Function.update_self, Function.update_of_ne hxy.symm]
        exact fun heq ↦ hkN (Finset.mem_image.mpr ⟨y,
          Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, (hg_mem x y).mpr hyf⟩), heq.symm⟩)
      · by_cases hyv : y = v
        · subst hyv; rw [Function.update_of_ne hxv, Function.update_self]
          exact fun heq ↦ hkN (Finset.mem_image.mpr ⟨x,
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, (hg_mem x y).mpr hyf⟩), heq⟩)
        · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc₀ x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hyf

/-- **Lázár's Free-Set Theorem**: for any infinite set `α` and any set-mapping `f : α → Set α`
with `x ∉ f x` and `#(f x) ≤ n` uniformly, there exists `H ⊆ α` with `#H = #α` and
`Set.IsFreeFor f H`. -/
theorem lazar_isFreeFor_finite {α : Type u} {n : ℕ}
    (hinf : Infinite α) (f : α → Set α) (hanti : ∀ x, x ∉ f x) (hbound : ∀ x, #(f x) ≤ n) :
    ∃ H : Set α, #H = #α ∧ IsFreeFor f H := by
  classical
  let _ : TopologicalSpace (Fin (2 * n + 1)) := ⊥
  have _ : DiscreteTopology (Fin (2 * n + 1)) := ⟨rfl⟩
  let K : Finset α → Set (α → Fin (2 * n + 1)) :=
    fun F ↦ {c | ∀ x ∈ F, ∀ y ∈ F, y ∈ f x → c x ≠ c y}
  have hK_closed : ∀ F, IsClosed (K F) := fun F ↦ by
    rw [show K F = ⋂ x ∈ F, ⋂ y ∈ F, {c : α → Fin (2 * n + 1) | y ∈ f x → c x ≠ c y} by
      ext c; simp [K]]
    refine isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦ ?_
    by_cases h : y ∈ f x
    · rw [show {c : α → Fin (2 * n + 1) | y ∈ f x → c x ≠ c y} =
        (fun c : α → Fin (2 * n + 1) ↦ (c x, c y)) ⁻¹' {p | p.1 ≠ p.2} by ext c; simp [h]]
      exact (isClosed_discrete _).preimage ((continuous_apply x).prodMk (continuous_apply y))
    · rw [show {c : α → Fin (2 * n + 1) | y ∈ f x → c x ≠ c y} = Set.univ by ext c; simp [h]]
      exact isClosed_univ
  have hK_dir : Directed (· ⊇ ·) K := fun F₁ F₂ ↦ ⟨F₁ ∪ F₂,
    fun _ hc _ hx _ hy ↦ hc _ (Finset.mem_union_left _ hx) _ (Finset.mem_union_left _ hy),
    fun _ hc _ hx _ hy ↦ hc _ (Finset.mem_union_right _ hx) _ (Finset.mem_union_right _ hy)⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hK_dir (exists_finset_coloring f hanti hbound) (fun F ↦ (hK_closed F).isCompact) hK_closed
  have haleph : ℵ₀ ≤ #α := Cardinal.aleph0_le_mk α
  obtain ⟨k, hk⟩ : ∃ k : Fin (2 * n + 1), #(c ⁻¹' {k}) = #α := by
    by_contra hlt; push Not at hlt
    have hunion : ∀ s : Finset (Fin (2 * n + 1)), #(⋃ k ∈ s, c ⁻¹' {k}) < #α := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using Cardinal.aleph0_pos.trans_le haleph
      | insert a s _ ih =>
        rw [show (⋃ k ∈ insert a s, c ⁻¹' {k}) = (c ⁻¹' {a}) ∪ (⋃ k ∈ s, c ⁻¹' {k}) by ext x; simp]
        exact (Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt haleph (lt_of_le_of_ne (Cardinal.mk_set_le _) (hlt a)) ih)
    have hbad := hunion Finset.univ
    rw [show (⋃ k ∈ (Finset.univ : Finset (Fin (2 * n + 1))), c ⁻¹' {k}) = Set.univ by ext x; simp,
      Cardinal.mk_univ] at hbad; exact lt_irrefl _ hbad
  exact ⟨c ⁻¹' {k}, hk, isFreeFor_iff.mpr fun x hx y hy hyf ↦
    (Set.mem_iInter.mp hc {x, y}) x (by simp) y (by simp) hyf (hx.trans hy.symm)⟩

private def fStep {α : Type u} (f : α → Set α) (S : Set α) : Set α := S ∪ ⋃ x ∈ S, f x

private def fClosure {α : Type u} (f : α → Set α) (S : Set α) : Set α := ⋃ n : ℕ, (fStep f)^[n] S

private lemma subset_fClosure {α : Type u} (f : α → Set α) (S : Set α) : S ⊆ fClosure f S :=
  Set.subset_iUnion_of_subset 0 (by simp)

private lemma fClosure_mono {α : Type u} (f : α → Set α) {S T : Set α} (h : S ⊆ T) :
    fClosure f S ⊆ fClosure f T :=
  Set.iUnion_mono fun n ↦ ((show Monotone (fStep f) from
    fun _ _ hAB ↦ Set.union_subset_union hAB (Set.biUnion_subset_biUnion_left hAB)).iterate n) h

private lemma fClosure_closed {α : Type u} (f : α → Set α) (S : Set α) {x y : α}
    (hx : x ∈ fClosure f S) (hy : y ∈ f x) : y ∈ fClosure f S := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr
    ⟨n + 1, by rw [Function.iterate_succ_apply']; exact Or.inr (Set.mem_biUnion hn hy)⟩

private lemma fClosure_empty {α : Type u} (f : α → Set α) : fClosure f ∅ = ∅ := by
  have hiter : ∀ n : ℕ, (fStep f)^[n] ∅ = ∅ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [fStep]
  simp [fClosure, hiter]

private lemma mk_fClosure_le {α : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (f : α → Set α) (hbound : ∀ x, #(f x) ≤ μ) (S : Set α) : #(fClosure f S) ≤ max #S μ := by
  let ν : Cardinal.{u} := max #S μ
  have hν_inf : ℵ₀ ≤ ν := hμ.trans (le_max_right _ _)
  have hiter : ∀ n : ℕ, #((fStep f)^[n] S) ≤ ν := fun n ↦ by
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hbi : #(⋃ x ∈ (fStep f)^[n] S, f x) ≤ ν := by
        rw [show (⋃ x ∈ (fStep f)^[n] S, f x) = ⋃ x : (fStep f)^[n] S, f x.1 by ext y; simp]
        refine Cardinal.mk_iUnion_le_sum_mk.trans
          ((Cardinal.sum_le_sum (fun x : (fStep f)^[n] S ↦ #(f x.1)) (fun _ ↦ μ)
            fun x ↦ hbound x.1).trans ?_)
        rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
        exact (mul_le_mul' ih (le_max_right _ _)).trans_eq (Cardinal.mul_eq_self hν_inf)
      exact (Cardinal.mk_union_le _ _).trans
        ((add_le_add ih hbi).trans (by rw [Cardinal.add_eq_self hν_inf]))
  rw [show fClosure f S = ⋃ n : ULift.{u} ℕ, (fStep f)^[n.down] S by ext x; simp [fClosure]]
  refine Cardinal.mk_iUnion_le_sum_mk.trans
    ((Cardinal.sum_le_sum (fun n : ULift.{u} ℕ ↦ #((fStep f)^[n.down] S)) (fun _ ↦ ν)
      fun n ↦ hiter n.down).trans ?_)
  rw [Cardinal.sum_const, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0,
    Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul_left hν_inf ν).trans_eq (Cardinal.mul_eq_self hν_inf)

private lemma mk_Iio_ord_toType_lt {κ : Cardinal.{u}} (i : κ.ord.ToType) : #(Set.Iio i) < κ := by
  rw [show #(Set.Iio i) = (Ordinal.typein (α := κ.ord.ToType) LT.lt i).card by
    rw [← Ordinal.type_Iio_lt i, Ordinal.card_type], ← Cardinal.lt_ord]
  exact Ordinal.typein_lt_self i

private lemma noMaxOrder_ord_toType_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    NoMaxOrder κ.ord.ToType := ⟨fun i ↦ by
  have hlt : Order.succ (Ordinal.typein (α := κ.ord.ToType) LT.lt i) <
      Ordinal.type (α := κ.ord.ToType) LT.lt := by
    rw [Ordinal.type_toType]; exact (Cardinal.isSuccLimit_ord hκ).succ_lt (Ordinal.typein_lt_self i)
  refine ⟨Ordinal.enum LT.lt ⟨Order.succ (Ordinal.typein (α := κ.ord.ToType) LT.lt i), hlt⟩, ?_⟩
  rw [← Ordinal.typein_lt_typein LT.lt, Ordinal.typein_enum]; exact Order.lt_succ _⟩

private lemma erdosHajnal_listColoring_aux {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    ∀ (κ : Cardinal.{u}) (α : Type u), #α = κ →
      ∀ (f : α → Set α), (∀ x, x ∉ f x) → (∀ x, #(f x) ≤ μ) →
      ∀ (F : α → Set (Order.succ μ).ord.ToType), (∀ x, #(F x) ≤ μ) →
      ∃ c : α → (Order.succ μ).ord.ToType, (∀ x, c x ∉ F x) ∧ ∀ x y, y ∈ f x → c x ≠ c y := by
  intro κ; induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro α hα f hanti hbound F hF; classical
    let C := (Order.succ μ).ord.ToType; let β := κ.ord.ToType
    obtain ⟨e⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans hα.symm)
    by_cases hle : κ ≤ Order.succ μ
    · let cRec : ∀ i : β, {col : C // col ∉ F (e i)} := WellFounded.fix wellFounded_lt fun i rec ↦
        let bad : Set C := F (e i) ∪ Set.range (fun j : Set.Iio i ↦ (rec j.1 j.2).1)
        have hbad : #bad < #C := by
          rw [Cardinal.mk_ord_toType]
          exact ((Cardinal.mk_union_le _ _).trans
            (add_le_add_right Cardinal.mk_range_le _)).trans_lt (((add_le_add (hF (e i))
              (Order.le_of_lt_succ ((mk_Iio_ord_toType_lt i).trans_le hle))).trans
              (by rw [Cardinal.add_eq_self hμ])).trans_lt (Order.lt_succ μ))
        have hne : badᶜ.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
          rw [hemp, Cardinal.mk_univ] at hbad; exact lt_irrefl _ hbad
        ⟨Classical.choose hne, fun h ↦ (Classical.choose_spec hne) (Or.inl h)⟩
      have hcRec_ne : ∀ {i j : β}, j < i → (cRec i).1 ≠ (cRec j).1 := fun {i j} hj heq ↦ by
        have hmem : (cRec i).1 ∈ (F (e i) ∪ Set.range (fun k : Set.Iio i ↦ (cRec k.1).1))ᶜ := by
          dsimp only [cRec]; rw [WellFounded.fix_eq]; exact Classical.choose_spec _
        exact hmem (Or.inr ⟨⟨j, hj⟩, heq.symm⟩)
      refine ⟨fun x ↦ (cRec (e.symm x)).1, fun x ↦ by simpa using (cRec (e.symm x)).2,
        fun x y hyf ↦ ?_⟩
      have hne : e.symm x ≠ e.symm y := fun h ↦ hanti x ((e.symm.injective h) ▸ hyf)
      exact (lt_or_gt_of_ne hne).elim (fun h ↦ (hcRec_ne h).symm) hcRec_ne
    · push Not at hle
      have _ : NoMaxOrder β :=
        noMaxOrder_ord_toType_of_aleph0_le (hμ.trans ((Order.le_succ μ).trans hle.le))
      let S : β → Set α := fun ξ ↦ fClosure f (e '' Set.Iio ξ)
      have hS_mono : Monotone S :=
        fun _ _ h ↦ fClosure_mono f (Set.image_mono (Set.Iio_subset_Iio h))
      have hS_card : ∀ ξ : β, #(S ξ) < κ := fun ξ ↦ (mk_fClosure_le hμ f hbound _).trans_lt
        (max_lt (by rw [Cardinal.mk_image_eq e.injective]; exact mk_Iio_ord_toType_lt ξ)
          ((Order.lt_succ μ).trans hle))
      have hS_lim : ∀ ξ : β, Order.IsSuccLimit ξ → S ξ = ⋃ ζ : Set.Iio ξ, S ζ.1 := by
        intro ξ hlim
        refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun ζ ↦ hS_mono ζ.2.le)
        intro x hx; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx; clear hx
        induction n generalizing x with
        | zero =>
          rcases hn with ⟨ζ, hζ, rfl⟩
          exact Set.mem_iUnion.mpr ⟨⟨Order.succ ζ, hlim.succ_lt hζ⟩,
            subset_fClosure f _ ⟨ζ, Order.lt_succ ζ, rfl⟩⟩
        | succ n ihn =>
          rw [Function.iterate_succ_apply'] at hn; rcases hn with hn | hn
          · exact ihn hn
          · rcases Set.mem_iUnion₂.mp hn with ⟨z, hz, hxz⟩
            obtain ⟨ζ, hζ⟩ := Set.mem_iUnion.mp (ihn hz)
            exact Set.mem_iUnion.mpr ⟨ζ, fClosure_closed f _ hζ hxz⟩
      have hex_S : ∀ x : α, ∃ ξ : β, x ∈ S ξ := fun x ↦ ⟨Order.succ (e.symm x),
        subset_fClosure f _ ⟨e.symm x, Set.mem_Iio.mpr (Order.lt_succ _), e.apply_symm_apply x⟩⟩
      let D : β → Set α := fun η ↦ S (Order.succ η) \ S η
      have hpart : ∀ x : α, ∃ η : β, x ∈ D η := fun x ↦ by
        let ξ := WellFounded.min wellFounded_lt {ξ : β | x ∈ S ξ} (hex_S x)
        have hxξ : x ∈ S ξ := WellFounded.min_mem wellFounded_lt {ξ : β | x ∈ S ξ} (hex_S x)
        have hmin : ∀ ζ < ξ, x ∉ S ζ := fun ζ hζ hmem ↦
          WellFounded.not_lt_min wellFounded_lt {ξ : β | x ∈ S ξ} hmem hζ
        obtain ⟨η, hη⟩ : ∃ η : β, Order.succ η = ξ := by
          by_contra hno; push Not at hno
          have hnotmin : ¬ IsMin ξ := fun hm ↦ by
            have hemp : Set.Iio ξ = ∅ := Set.eq_empty_of_forall_notMem fun _ hζ ↦ hm.not_lt hζ
            rw [show S ξ = ∅ by simp [S, hemp, fClosure_empty]] at hxξ; exact hxξ
          rw [hS_lim ξ (Order.IsSuccLimit.mk hnotmin fun η hcov ↦
            hno η (Order.succ_eq_of_covBy hcov))] at hxξ
          obtain ⟨ζ, hζ⟩ := Set.mem_iUnion.mp hxξ; exact hmin ζ.1 ζ.2 hζ
        exact ⟨η, hη ▸ hxξ, hmin η (hη ▸ Order.lt_succ η)⟩
      let idx : α → β := fun x ↦ Classical.choose (hpart x)
      have hidx_mem : ∀ x, x ∈ D (idx x) := fun x ↦ Classical.choose_spec (hpart x)
      have hidx_lt : ∀ {x : α} {η : β}, x ∈ S η → idx x < η := fun {x η} hxS ↦ by
        by_contra hle'; push Not at hle'; exact (hidx_mem x).2 (hS_mono hle' hxS)
      let SliceTy := fun η : β ↦
        {c : D η → C // (∀ y : D η, c y ∉ F y.1) ∧ (∀ y w : D η, w.1 ∈ f y.1 → c y ≠ c w)}
      let F' : ∀ (η : β), (∀ ζ < η, SliceTy ζ) → D η → Set C := fun η rec y ↦
        F y.1 ∪ {col | ∃ (z : α) (hz : z ∈ S η),
          z ∈ f y.1 ∧ (rec (idx z) (hidx_lt hz)).1 ⟨z, hidx_mem z⟩ = col}
      have hExSlice : ∀ (η : β) (rec : ∀ ζ < η, SliceTy ζ),
          ∃ c : D η → C, (∀ y, c y ∉ F' η rec y) ∧ ∀ y w, w.1 ∈ f y.1 → c y ≠ c w := fun η rec ↦
        ih #(D η) ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_lt (hS_card (Order.succ η)))
          (D η) rfl (fun y : D η ↦ {w | w.1 ∈ f y.1}) (fun y ↦ hanti y.1)
          (fun y ↦ (Cardinal.mk_le_of_injective
            (f := fun w : {w : D η | w.1 ∈ f y.1} ↦ (⟨w.1.1, w.2⟩ : f y.1))
            fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))).trans (hbound y.1))
          (F' η rec) fun y ↦ by
            let g : {z : α // z ∈ f y.1 ∧ z ∈ S η} → C :=
              fun z ↦ (rec (idx z.1) (hidx_lt z.2.2)).1 ⟨z.1, hidx_mem z.1⟩
            have hsub1 : {col : C | ∃ (z : α) (hz : z ∈ S η),
                z ∈ f y.1 ∧ (rec (idx z) (hidx_lt hz)).1 ⟨z, hidx_mem z⟩ = col} ⊆ Set.range g :=
              fun _ ⟨z, hz, hzf, hcol⟩ ↦ ⟨⟨z, hzf, hz⟩, hcol⟩
            have hsub2 : {z : α | z ∈ f y.1 ∧ z ∈ S η} ⊆ f y.1 := fun _ hz ↦ hz.1
            exact (Cardinal.mk_union_le _ _).trans ((add_le_add (hF y.1)
              ((Cardinal.mk_le_mk_of_subset hsub1).trans (Cardinal.mk_range_le.trans
                ((Cardinal.mk_le_mk_of_subset hsub2).trans (hbound y.1))))).trans
              (by rw [Cardinal.add_eq_self hμ]))
      let cSlice : ∀ η : β, SliceTy η := WellFounded.fix wellFounded_lt fun η rec ↦
        ⟨Classical.choose (hExSlice η rec),
          fun y h ↦ (Classical.choose_spec (hExSlice η rec)).1 y (Or.inl h),
          (Classical.choose_spec (hExSlice η rec)).2⟩
      refine ⟨fun x ↦ (cSlice (idx x)).1 ⟨x, hidx_mem x⟩,
        fun x ↦ (cSlice (idx x)).2.1 ⟨x, hidx_mem x⟩, fun x y hyf ↦ ?_⟩
      dsimp only; rcases lt_trichotomy (idx x) (idx y) with hlt | heq' | hgt
      · exact ((hidx_mem y).2
          (fClosure_closed f _ (hS_mono (Order.succ_le_of_lt hlt) (hidx_mem x).1) hyf)).elim
      · have hcast : ∀ (j : β) (hj : idx x = j) (hy : y ∈ D j),
            (cSlice j).1 ⟨y, hy⟩ = (cSlice (idx x)).1 ⟨y, hj ▸ hy⟩ := by rintro _ rfl _; rfl
        rw [hcast (idx y) heq' (hidx_mem y)]
        exact (cSlice (idx x)).2.2 ⟨x, hidx_mem x⟩ ⟨y, heq' ▸ hidx_mem y⟩ hyf
      · intro heq
        have hval : (cSlice (idx x)).1 =
          Classical.choose (hExSlice (idx x) fun ζ _ ↦ cSlice ζ) := by
          dsimp only [cSlice]; rw [WellFounded.fix_eq]
        rw [hval] at heq
        exact (Classical.choose_spec (hExSlice (idx x) fun ζ _ ↦ cSlice ζ)).1 ⟨x, hidx_mem x⟩
          (Or.inr ⟨y, hS_mono (Order.succ_le_of_lt hgt) (hidx_mem y).1, hyf, heq.symm⟩)

/-- **Erdős–Hajnal List-Coloring Theorem for Set Mappings**: for any infinite cardinal `μ`,
any set-mapping `f : α → Set α` with `x ∉ f x` and `#(f x) ≤ μ`, and forbidden lists `F` of size
`≤ μ` in `(Order.succ μ).ord.ToType`, there is a proper coloring avoiding every `F x`. -/
theorem erdosHajnal_listColoring {α : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (f : α → Set α) (hanti : ∀ x, x ∉ f x) (hbound : ∀ x, #(f x) ≤ μ)
    (F : α → Set (Order.succ μ).ord.ToType) (hF : ∀ x, #(F x) ≤ μ) :
    ∃ c : α → (Order.succ μ).ord.ToType, (∀ x, c x ∉ F x) ∧ ∀ x y, y ∈ f x → c x ≠ c y :=
  erdosHajnal_listColoring_aux hμ #α α rfl f hanti hbound F hF

private lemma sum_lt_of_lt_cof_ord {ι : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {g : ι → Cardinal.{u}} (hι : #ι < κ.ord.cof) (hg : ∀ i, g i < κ) : Cardinal.sum g < κ :=
  (Cardinal.sum_le_mk_mul_iSup g).trans_lt
    (Cardinal.mul_lt_of_lt hκ (hι.trans_le (Ordinal.cof_ord_le κ))
      (Cardinal.iSup_lt_of_lt_cof_ord hι hg))

private lemma exists_fiber_mk_eq_of_lt_cof {α ι : Type u} {κ : Cardinal.{u}}
    (hα : #α = κ) (hκ : ℵ₀ ≤ κ) (hι : #ι < κ.ord.cof) (c : α → ι) :
    ∃ i : ι, #(c ⁻¹' {i}) = κ := by
  by_contra hall; push Not at hall
  have hle : κ ≤ Cardinal.sum (fun i : ι ↦ #(c ⁻¹' {i})) := by
    rw [← hα, ← Cardinal.mk_univ, show (Set.univ : Set α) = ⋃ i, c ⁻¹' {i} by ext x; simp]
    exact Cardinal.mk_iUnion_le_sum_mk
  exact hle.not_gt (sum_lt_of_lt_cof_ord hκ hι fun i ↦
    lt_of_le_of_ne ((Cardinal.mk_set_le _).trans_eq hα) (hall i))

private lemma hajnal_isFreeFor_regular {α : Type u} {κ lam : Cardinal.{u}}
    (hα : #α = κ) (hreg : κ.IsRegular) (hlam : lam < κ)
    (f : α → Set α) (hanti : ∀ x, x ∉ f x) (hbound : ∀ x, #(f x) < lam) :
    ∃ H : Set α, #H = κ ∧ IsFreeFor f H := by
  classical
  let φ : α → lam.ord.ToType := fun x ↦ Ordinal.enum LT.lt
    ⟨(#(f x)).ord, by rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.mpr (hbound x)⟩
  obtain ⟨i₀, hi₀⟩ := exists_fiber_mk_eq_of_lt_cof hα hreg.aleph0_le
    (by rw [Cardinal.mk_ord_toType, hreg.cof_ord]; exact hlam) φ
  obtain ⟨x₀, hx₀⟩ : (φ ⁻¹' {i₀}).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    (Cardinal.aleph0_pos.trans_le hreg.aleph0_le).ne' (hi₀.symm.trans (by simp [h]))
  let S' : Set α := φ ⁻¹' {i₀}; let μ : Cardinal.{u} := #(f x₀)
  let f' : S' → Set S' := fun x ↦ Subtype.val ⁻¹' f x.1
  have hf'_bound : ∀ x : S', #(f' x) ≤ μ := fun x ↦
    (Cardinal.mk_le_of_injective (f := fun y : f' x ↦ (⟨y.1.1, y.2⟩ : f x.1))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))).trans_eq (Cardinal.ord_injective
      (by simpa [φ] using congrArg (Ordinal.typein (α :=
        lam.ord.ToType) LT.lt) (x.2.trans hx₀.symm)))
  by_cases hμ_fin : μ < ℵ₀
  · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hμ_fin
    have _ : Infinite S' := Cardinal.aleph0_le_mk_iff.mp (hreg.aleph0_le.trans_eq hi₀.symm)
    obtain ⟨H', hH'_card, hH'_free⟩ := lazar_isFreeFor_finite (n := n) inferInstance f'
      (fun x ↦ hanti x.1) (fun x ↦ (hf'_bound x).trans_eq hn)
    exact ⟨Subtype.val '' H', by rw [Cardinal.mk_image_eq Subtype.val_injective, hH'_card, hi₀],
      isFreeFor_iff.mpr fun _ ⟨_, hx, h1⟩ _ ⟨_, hy, h2⟩ hyf ↦
        isFreeFor_iff.mp hH'_free hx hy (show _ ∈ f _ by rwa [h1, h2])⟩
  · obtain ⟨c, _, hc⟩ := erdosHajnal_listColoring (not_lt.mp hμ_fin) f'
      (fun x ↦ hanti x.1) hf'_bound (fun _ ↦ ∅) (fun _ ↦ by simp)
    obtain ⟨k, hk⟩ := exists_fiber_mk_eq_of_lt_cof hi₀ hreg.aleph0_le
      (by rw [Cardinal.mk_ord_toType, hreg.cof_ord]
          exact (Order.succ_le_of_lt (hbound x₀)).trans_lt hlam) c
    exact ⟨Subtype.val '' (c ⁻¹' {k}), by rw [Cardinal.mk_image_eq Subtype.val_injective, hk],
      isFreeFor_iff.mpr fun _ ⟨_, hx, h1⟩ _ ⟨_, hy, h2⟩ hyf ↦
        hc _ _ (show _ ∈ f _ by rwa [h1, h2]) (hx.trans hy.symm)⟩

private lemma exists_disjoint_subfamilies {α ι : Type u} {ρ : Cardinal.{u}}
    (hρ_inf : ℵ₀ ≤ ρ) (hι : #ι < ρ) (G : ι → Set α) (hG : ∀ i : ι, #(G i) = ρ) :
    ∃ D : ι → Set α, (∀ i, D i ⊆ G i) ∧ (∀ i, #(D i) = ρ) ∧
      Pairwise (fun i j ↦ Disjoint (D i) (D j)) := by
  classical
  let β := ρ.ord.ToType; let γ := (#ι).ord.ToType
  obtain ⟨eι⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType #ι)
  let r : β × γ → β × γ → Prop := Prod.Lex (· < ·) (· < ·)
  have hpred_lt : ∀ p : β × γ, #{q : β × γ | r q p} < ρ := fun ⟨a, b⟩ ↦ by
    have hγ_lt : #γ < ρ := by rwa [Cardinal.mk_ord_toType]
    have hsub : {q : β × γ | r q (a, b)} ⊆ (Set.Iio a ×ˢ Set.univ) ∪ ({a} ×ˢ Set.Iio b) := by
      rintro ⟨a', b'⟩ h; cases h with
      | left _ _ hlt => exact Or.inl ⟨hlt, trivial⟩ | right _ hlt => exact Or.inr ⟨rfl, hlt⟩
    refine (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hρ_inf ?_ ?_))
    · rw [Cardinal.mk_congr (Equiv.Set.prod _ _), Cardinal.mk_prod, Cardinal.lift_id,
        Cardinal.lift_id, Cardinal.mk_univ]
      exact Cardinal.mul_lt_of_lt hρ_inf (mk_Iio_ord_toType_lt a) hγ_lt
    · rw [Cardinal.mk_congr (Equiv.Set.prod _ _), Cardinal.mk_prod, Cardinal.lift_id,
        Cardinal.lift_id, Cardinal.mk_singleton, one_mul]
      exact (Cardinal.mk_set_le _).trans_lt hγ_lt
  let pick : ∀ p : β × γ, {x : α // x ∈ G (eι p.2)} :=
    WellFounded.fix (WellFounded.prod_lex wellFounded_lt wellFounded_lt) fun p rec ↦
      have hne : (G (eι p.2) \ Set.range fun q : {q // r q p} ↦ (rec q.1 q.2).1).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact (Cardinal.mk_range_le.trans_lt (hpred_lt p)).not_ge
          ((hG (eι p.2)).symm.le.trans (Cardinal.mk_le_mk_of_subset hemp))
      ⟨Classical.choose hne, (Classical.choose_spec hne).1⟩
  have hpick_ne : ∀ {p q : β × γ}, r q p → (pick p).1 ≠ (pick q).1 := fun {p q} hq heq ↦ by
    have hmem : (pick p).1 ∈ G (eι p.2) \ Set.range (fun w : {w // r w p} ↦ (pick w.1).1) := by
      dsimp only [pick]; rw [WellFounded.fix_eq]; exact Classical.choose_spec _
    exact hmem.2 ⟨⟨q, hq⟩, heq.symm⟩
  have hpick_inj : Function.Injective (fun p ↦ (pick p).1) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ by
    by_contra hne
    rcases lt_trichotomy a₁ a₂ with h1 | rfl | h1
    · exact hpick_ne (Prod.Lex.left _ _ h1) heq.symm
    · rcases lt_trichotomy b₁ b₂ with h2 | rfl | h2
      · exact hpick_ne (Prod.Lex.right _ h2) heq.symm
      · exact hne rfl
      · exact hpick_ne (Prod.Lex.right _ h2) heq
    · exact hpick_ne (Prod.Lex.left _ _ h1) heq
  refine ⟨fun i ↦ Set.range (fun a : β ↦ (pick (a, eι.symm i)).1),
    fun i _ ⟨a, ha⟩ ↦ ha ▸ by simpa using (pick (a, eι.symm i)).2,
    fun i ↦ by rw [Cardinal.mk_range_eq _ (fun _ _ h ↦ congrArg Prod.fst (hpick_inj h)),
      Cardinal.mk_ord_toType],
    fun i j hij ↦ Set.disjoint_left.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦
      hij (eι.symm.injective (congrArg Prod.snd (hpick_inj (ha.trans hb.symm))))⟩

private lemma hajnal_isFreeFor_singular {α : Type u} {κ lam : Cardinal.{u}}
    (hα : #α = κ) (hκ : ℵ₀ ≤ κ) (hsing : ¬ κ.IsRegular) (hlam : lam < κ)
    (f : α → Set α) (hanti : ∀ x, x ∉ f x) (hbound : ∀ x, #(f x) < lam) :
    ∃ H : Set α, #H = κ ∧ IsFreeFor f H := by
  classical
  have hκ_gt : ℵ₀ < κ := lt_of_le_of_ne hκ fun heq ↦ hsing (heq ▸ Cardinal.isRegular_aleph0)
  have hlim : ∀ ρ < κ, Order.succ ρ < κ := fun ρ hρ ↦ by
    by_cases hfin : ρ < ℵ₀
    · exact (Order.succ_le_of_lt hfin).trans_lt hκ_gt
    · exact lt_of_le_of_ne (Order.succ_le_of_lt hρ) fun heq ↦
        hsing (heq ▸ Cardinal.isRegular_succ (not_lt.mp hfin))
  let μ : Cardinal.{u} := max lam ℵ₀; let θ : Cardinal.{u} := κ.ord.cof
  have hμ_inf : ℵ₀ ≤ μ := le_max_right _ _
  have hf_le_μ : ∀ x, #(f x) ≤ μ := fun x ↦ (hbound x).le.trans (le_max_left _ _)
  have hθ_lt : θ < κ := lt_of_le_of_ne (Ordinal.cof_ord_le κ) fun heq ↦ hsing ⟨hκ, heq.symm.le⟩
  have _ : Nonempty θ.ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact (Ordinal.cof_pos.mpr
      (by rw [Cardinal.ord_pos]; exact Cardinal.aleph0_pos.trans_le hκ)).ne'
  by_cases hcase : Order.succ μ < θ
  · obtain ⟨c, _, hc⟩ := erdosHajnal_listColoring hμ_inf f hanti hf_le_μ
      (fun _ ↦ ∅) (fun _ ↦ by simp)
    obtain ⟨k, hk⟩ := exists_fiber_mk_eq_of_lt_cof hα hκ (by rwa [Cardinal.mk_ord_toType]) c
    exact ⟨c ⁻¹' {k}, hk, isFreeFor_iff.mpr fun x hx y hy hyf ↦ hc x y hyf (hx.trans hy.symm)⟩
  · push Not at hcase
    let ν : Cardinal.{u} := Order.succ (max θ μ)
    have hν_lt : ν < κ := hlim _ (max_lt hθ_lt (max_lt hlam hκ_gt))
    have hμ_lt_ν : μ < ν := (le_max_right θ μ).trans_lt (Order.lt_succ _)
    have hθμ_lt_ν : θ * μ < ν :=
      ((mul_le_mul' (le_max_left θ μ) (le_max_right θ μ)).trans_eq
        (Cardinal.mul_eq_self (hμ_inf.trans (le_max_right _ _)))).trans_lt (Order.lt_succ _)
    obtain ⟨g, hg_lt, hg_cof⟩ : ∃ g : θ.ord.ToType → Ordinal.{u},
        (∀ ξ, g ξ < κ.ord) ∧ ∀ o < κ.ord, ∃ ξ, o ≤ g ξ := by
      obtain ⟨S, hS_cof, hS_type⟩ := Ordinal.exists_ord_cof_eq (α := κ.ord.ToType)
      have hS_card : #S = θ := by
        simpa [Ordinal.card_type, Ordinal.cof_toType, Cardinal.card_ord] using
          congrArg Ordinal.card hS_type
      obtain ⟨eS⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType θ).trans hS_card.symm)
      refine ⟨fun ξ ↦ Ordinal.typein LT.lt (eS ξ).1, fun _ ↦ Ordinal.typein_lt_self _,
        fun o ho ↦ ?_⟩
      have ho' : o < Ordinal.type (α := κ.ord.ToType) LT.lt := by rwa [Ordinal.type_toType]
      obtain ⟨b, hbS, hob⟩ := hS_cof (Ordinal.enum LT.lt ⟨o, ho'⟩)
      exact ⟨eS.symm ⟨b, hbS⟩, by
        simpa using (Ordinal.typein_le_typein LT.lt).mpr (not_lt.mpr hob)⟩
    let κRec : θ.ord.ToType → {c : Cardinal.{u} // c < κ} :=
      WellFounded.fix wellFounded_lt fun ξ rec ↦
        let b := max (max ν (g ξ).card) (Cardinal.sum fun ζ : Set.Iio ξ ↦ (rec ζ.1 ζ.2).1)
        ⟨Order.succ b, hlim b (max_lt (max_lt hν_lt (Cardinal.lt_ord.mp (hg_lt ξ)))
          (sum_lt_of_lt_cof_ord hκ (mk_Iio_ord_toType_lt ξ) fun ζ ↦ (rec ζ.1 ζ.2).2))⟩
    let κSeq : θ.ord.ToType → Cardinal.{u} := fun ξ ↦ (κRec ξ).1
    have hκSeq_eq : ∀ ξ, κSeq ξ = Order.succ
        (max (max ν (g ξ).card) (Cardinal.sum (fun ζ : Set.Iio ξ ↦ κSeq ζ.1))) := fun ξ ↦ by
      dsimp only [κSeq, κRec]; rw [WellFounded.fix_eq]
    have hκSeq_gt_ν : ∀ ξ, ν < κSeq ξ := fun ξ ↦
      hκSeq_eq ξ ▸ ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)
    have hκSeq_reg : ∀ ξ, (κSeq ξ).IsRegular := fun ξ ↦ hκSeq_eq ξ ▸ Cardinal.isRegular_succ
      ((hμ_inf.trans hμ_lt_ν.le).trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hκSeq_gt_sum : ∀ ξ, Cardinal.sum (fun ζ : Set.Iio ξ ↦ κSeq ζ.1) < κSeq ξ := fun ξ ↦
      hκSeq_eq ξ ▸ (le_max_right _ _).trans_lt (Order.lt_succ _)
    have hκSeq_iSup : ⨆ ξ : θ.ord.ToType, κSeq ξ = κ := by
      refine le_antisymm (ciSup_le fun ξ ↦ (κRec ξ).2.le) ?_
      by_contra hlt; push Not at hlt
      obtain ⟨ξ, hξ⟩ := hg_cof (⨆ ξ, κSeq ξ).ord (Cardinal.ord_lt_ord.mpr hlt)
      have h1 : (⨆ ξ, κSeq ξ) ≤ (g ξ).card := by
        simpa [Cardinal.card_ord] using Ordinal.card_le_card hξ
      have h2 : (g ξ).card < κSeq ξ :=
        hκSeq_eq ξ ▸ ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)
      exact (h1.trans_lt h2).not_ge (le_ciSup Cardinal.bddAbove_of_small ξ)
    have hExA : ∀ ξ : θ.ord.ToType, ∃ A : Set α, #A = κSeq ξ := fun ξ ↦
      Cardinal.le_mk_iff_exists_set.mp ((κRec ξ).2.le.trans_eq hα.symm)
    let C : θ.ord.ToType → Set α := fun ξ ↦ fClosure f (Classical.choose (hExA ξ))
    have hC_card : ∀ ξ, #(C ξ) = κSeq ξ := fun ξ ↦ le_antisymm
      ((mk_fClosure_le hμ_inf f hf_le_μ _).trans
        (max_le (Classical.choose_spec (hExA ξ)).le (hμ_lt_ν.le.trans (hκSeq_gt_ν ξ).le)))
      ((Classical.choose_spec (hExA ξ)).symm.le.trans
        (Cardinal.mk_le_mk_of_subset (subset_fClosure f _)))
    let Dslice : θ.ord.ToType → Set α := fun ξ ↦ C ξ \ ⋃ ζ : Set.Iio ξ, C ζ.1
    have hDslice_card : ∀ ξ, #(Dslice ξ) = κSeq ξ := fun ξ ↦ by
      refine le_antisymm ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq (hC_card ξ)) ?_
      by_contra hlt; push Not at hlt
      have hP_lt : #(⋃ ζ : Set.Iio ξ, C ζ.1) < κSeq ξ := Cardinal.mk_iUnion_le_sum_mk.trans_lt
        (by rw [show (fun ζ : Set.Iio ξ ↦ #(C ζ.1)) = fun ζ ↦ κSeq ζ.1 from
              funext fun ζ ↦ hC_card ζ.1]; exact hκSeq_gt_sum ξ)
      have hcov : C ξ ⊆ Dslice ξ ∪ ⋃ ζ : Set.Iio ξ, C ζ.1 := fun x hx ↦
        (em (x ∈ ⋃ ζ : Set.Iio ξ, C ζ.1)).elim Or.inr (fun h ↦ Or.inl ⟨hx, h⟩)
      exact lt_irrefl (κSeq ξ) ((hC_card ξ).symm.le.trans_lt (((Cardinal.mk_le_mk_of_subset
        hcov).trans (Cardinal.mk_union_le _ _)).trans_lt
        (Cardinal.add_lt_of_lt (hκSeq_reg ξ).aleph0_le hlt hP_lt)))
    have hex_E : ∀ ξ : θ.ord.ToType,
        ∃ E : Set α, E ⊆ Dslice ξ ∧ #E = κSeq ξ ∧ IsFreeFor f E := fun ξ ↦ by
      let f' : Dslice ξ → Set (Dslice ξ) := fun x ↦ Subtype.val ⁻¹' f x.1
      obtain ⟨E', hE'_card, hE'_free⟩ := hajnal_isFreeFor_regular (hDslice_card ξ) (hκSeq_reg ξ)
        (((le_max_left lam ℵ₀).trans_lt hμ_lt_ν).trans (hκSeq_gt_ν ξ)) f' (fun x ↦ hanti x.1)
        (fun x ↦ (Cardinal.mk_le_of_injective (f := fun y : f' x ↦ (⟨y.1.1, y.2⟩ : f x.1))
          fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))).trans_lt (hbound x.1))
      exact ⟨Subtype.val '' E', Subtype.coe_image_subset _ _,
        by rw [Cardinal.mk_image_eq Subtype.val_injective, hE'_card],
        isFreeFor_iff.mpr fun _ ⟨_, hx, h1⟩ _ ⟨_, hy, h2⟩ hyf ↦
          isFreeFor_iff.mp hE'_free hx hy (show _ ∈ f _ by rwa [h1, h2])⟩
    let E : θ.ord.ToType → Set α := fun ξ ↦ Classical.choose (hex_E ξ)
    have hE_disj : Pairwise (fun ξ η ↦ Disjoint (E ξ) (E η)) := fun ξ η hne ↦
      Set.disjoint_left.mpr fun x hxξ hxη ↦ (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ ((Classical.choose_spec (hex_E η)).1 hxη).2
          (Set.mem_iUnion.mpr ⟨⟨ξ, hlt⟩, ((Classical.choose_spec (hex_E ξ)).1 hxξ).1⟩))
        (fun hlt ↦ ((Classical.choose_spec (hex_E ξ)).1 hxξ).2
          (Set.mem_iUnion.mpr ⟨⟨η, hlt⟩, ((Classical.choose_spec (hex_E η)).1 hxη).1⟩))
    let Stage := fun η : θ.ord.ToType ↦
      {p : (ν.ord.ToType → Set α) × Set ν.ord.ToType //
        (∀ γ, p.1 γ ⊆ E η) ∧ Pairwise (fun γ₁ γ₂ ↦ Disjoint (p.1 γ₁) (p.1 γ₂)) ∧
        #(p.2ᶜ : Set ν.ord.ToType) ≤ μ ∧ (∀ γ ∈ p.2, #(p.1 γ) = κSeq η)}
    let Ufn : ∀ (η : θ.ord.ToType), (∀ ξ < η, Stage ξ) → ν.ord.ToType → Set α :=
      fun η rec γ ↦ ⋃ ξ : Set.Iio η, (rec ξ.1 ξ.2).1.1 γ
    let Gfn : ∀ (η : θ.ord.ToType), (∀ ξ < η, Stage ξ) → ν.ord.ToType → Set α :=
      fun η rec γ ↦ {y ∈ E η | Disjoint (f y) (Ufn η rec γ)}
    let Γfn : ∀ (η : θ.ord.ToType), (∀ ξ < η, Stage ξ) → Set ν.ord.ToType :=
      fun η rec ↦ {γ | #(Gfn η rec γ) = κSeq η}
    have hExD : ∀ (η : θ.ord.ToType) (rec : ∀ ξ < η, Stage ξ),
        ∃ Dsub : Γfn η rec → Set α, (∀ γ, Dsub γ ⊆ Gfn η rec γ.1) ∧ (∀ γ, #(Dsub γ) = κSeq η) ∧
          Pairwise (fun γ₁ γ₂ ↦ Disjoint (Dsub γ₁) (Dsub γ₂)) := fun η rec ↦
      exists_disjoint_subfamilies (hκSeq_reg η).aleph0_le
        (((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType ν)).trans_lt (hκSeq_gt_ν η))
        (fun γ : Γfn η rec ↦ Gfn η rec γ.1) (fun γ ↦ γ.2)
    let DStep : ∀ η : θ.ord.ToType, (∀ ξ < η, Stage ξ) → Stage η := fun η rec ↦ by
      have hU_disj : Pairwise (fun γ₁ γ₂ ↦ Disjoint (Ufn η rec γ₁) (Ufn η rec γ₂)) :=
        fun γ₁ γ₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
          obtain ⟨ξ₁, hξ₁⟩ := Set.mem_iUnion.mp hz₁; obtain ⟨ξ₂, hξ₂⟩ := Set.mem_iUnion.mp hz₂
          have hξeq : ξ₁ = ξ₂ := Subtype.ext (by
            by_contra hξne; exact Set.disjoint_left.mp (hE_disj hξne)
              ((rec ξ₁.1 ξ₁.2).2.1 γ₁ hξ₁) ((rec ξ₂.1 ξ₂.2).2.1 γ₂ hξ₂))
          subst hξeq; exact Set.disjoint_left.mp ((rec ξ₁.1 ξ₁.2).2.2.1 hne) hξ₁ hξ₂
      have hbad_le : #((Γfn η rec)ᶜ : Set ν.ord.ToType) ≤ μ := by
        by_contra hgt; push Not at hgt
        obtain ⟨B, hB_sub, hB_card⟩ := Cardinal.le_mk_iff_exists_subset.mp (Order.succ_le_of_lt hgt)
        have hsum_lt : #(⋃ γ : B, Gfn η rec γ.1) < κSeq η := Cardinal.mk_iUnion_le_sum_mk.trans_lt
          (Cardinal.sum_lt_of_isRegular (hκSeq_reg η)
            (hB_card.trans_lt ((Order.succ_le_of_lt hμ_lt_ν).trans_lt (hκSeq_gt_ν η))) fun γ ↦
            lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset
              (fun (_ : α) (hy : _ ∈ Gfn η rec γ.1) ↦ hy.1)).trans_eq
              (Classical.choose_spec (hex_E η)).2.1) (hB_sub γ.2))
        obtain ⟨y, hyE, hyNot⟩ : (E η \ ⋃ γ : B, Gfn η rec γ.1).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact hsum_lt.not_ge
            ((Classical.choose_spec (hex_E η)).2.1.symm.le.trans (Cardinal.mk_le_mk_of_subset hemp))
        have hhit : ∀ γ : B, ∃ z ∈ f y, z ∈ Ufn η rec γ.1 := fun γ ↦
          Set.not_disjoint_iff.mp fun hd ↦ hyNot (Set.mem_iUnion.mpr ⟨γ, hyE, hd⟩)
        have hψ_inj : Function.Injective (fun γ : B ↦
            (⟨Classical.choose (hhit γ), (Classical.choose_spec (hhit γ)).1⟩ : f y)) :=
          fun γ₁ γ₂ hij ↦ by
            by_contra hne
            exact Set.disjoint_left.mp (hU_disj (fun h ↦ hne (Subtype.ext h)))
              (Classical.choose_spec (hhit γ₁)).2
              ((Subtype.mk.inj hij : Classical.choose (hhit γ₁) = Classical.choose (hhit γ₂)) ▸
                (Classical.choose_spec (hhit γ₂)).2)
        exact (hB_card.symm.le.trans
          ((Cardinal.mk_le_of_injective hψ_inj).trans (hf_le_μ y))).not_gt (Order.lt_succ μ)
      let Dη : ν.ord.ToType → Set α := fun γ ↦
        if hγ : γ ∈ Γfn η rec then Classical.choose (hExD η rec) ⟨γ, hγ⟩ else ∅
      refine ⟨(Dη, Γfn η rec), fun γ ↦ ?_, fun γ₁ γ₂ hne ↦ ?_, hbad_le, fun γ hγ ↦ ?_⟩
      · dsimp only [Dη]; split_ifs with hγ
        · exact ((Classical.choose_spec (hExD η rec)).1 ⟨γ, hγ⟩).trans (fun _ hy ↦ hy.1)
        · exact Set.empty_subset _
      · dsimp only [Dη]; split_ifs with h1 h2
        · exact (Classical.choose_spec (hExD η rec)).2.2 (fun h ↦ hne (congrArg Subtype.val h))
        all_goals simp
      · simp only [Dη, dite_eq_left hγ]; exact (Classical.choose_spec (hExD η rec)).2.1 ⟨γ, hγ⟩
    let DRec : ∀ η : θ.ord.ToType, Stage η := WellFounded.fix wellFounded_lt DStep
    let D : θ.ord.ToType → ν.ord.ToType → Set α := fun η ↦ (DRec η).1.1
    let Γ : θ.ord.ToType → Set ν.ord.ToType := fun η ↦ (DRec η).1.2
    have hD_back : ∀ {ξ η : θ.ord.ToType}, ξ < η → ∀ γ : ν.ord.ToType,
        ∀ y ∈ D η γ, Disjoint (f y) (D ξ γ) := fun {ξ η} hξη γ y hy ↦ by
      have hspec : D η γ ⊆ Gfn η (fun ξ' _ ↦ DRec ξ') γ := by
        dsimp only [D, DRec]; rw [WellFounded.fix_eq]; dsimp only [DStep]
        split_ifs with hγ
        · exact (Classical.choose_spec (hExD η fun ξ' _ ↦ DRec ξ')).1 ⟨γ, hγ⟩
        · exact Set.empty_subset _
      exact (hspec hy).2.mono_right (Set.subset_iUnion (fun ξ' : Set.Iio η ↦ D ξ'.1 γ) ⟨ξ, hξη⟩)
    have hbad_union : #(⋃ η : θ.ord.ToType, (Γ η)ᶜ) < #(ν.ord.ToType) := by
      rw [Cardinal.mk_ord_toType]
      exact Cardinal.mk_iUnion_le_sum_mk.trans_lt
        ((Cardinal.sum_le_sum _ _ fun η ↦ (DRec η).2.2.2.1).trans_lt
          (by rw [Cardinal.sum_const, Cardinal.mk_ord_toType, Cardinal.lift_id, Cardinal.lift_id]
              exact hθμ_lt_ν))
    obtain ⟨γ₀, hγ₀⟩ : ∃ γ : ν.ord.ToType, ∀ η : θ.ord.ToType, γ ∈ Γ η := by
      by_contra hall; push Not at hall
      have huniv : (⋃ η : θ.ord.ToType, (Γ η)ᶜ) = Set.univ := by
        ext γ; simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_univ, iff_true]; exact hall γ
      rw [huniv, Cardinal.mk_univ] at hbad_union; exact lt_irrefl _ hbad_union
    refine ⟨⋃ η : θ.ord.ToType, D η γ₀, le_antisymm ((Cardinal.mk_set_le _).trans_eq hα) ?_, ?_⟩
    · rw [← hκSeq_iSup]
      exact ciSup_le fun η ↦ (DRec η).2.2.2.2 γ₀ (hγ₀ η) ▸
        Cardinal.mk_le_mk_of_subset (Set.subset_iUnion (fun η ↦ D η γ₀) η)
    · rw [isFreeFor_iff]; intro x hx y hy hyf
      obtain ⟨ξ, hxξ⟩ := Set.mem_iUnion.mp hx; obtain ⟨η, hyη⟩ := Set.mem_iUnion.mp hy
      rcases lt_trichotomy ξ η with hlt | rfl | hgt
      · exact ((Classical.choose_spec (hex_E η)).1 ((DRec η).2.1 γ₀ hyη)).2
          (Set.mem_iUnion.mpr ⟨⟨ξ, hlt⟩, fClosure_closed f _
            ((Classical.choose_spec (hex_E ξ)).1 ((DRec ξ).2.1 γ₀ hxξ)).1 hyf⟩)
      · exact isFreeFor_iff.mp (Classical.choose_spec (hex_E ξ)).2.2
          ((DRec ξ).2.1 γ₀ hxξ) ((DRec ξ).2.1 γ₀ hyη) hyf
      · exact Set.disjoint_left.mp (hD_back hgt γ₀ x hxξ) hyf hyη

/-- **Hajnal's Free-Set Theorem**: for any infinite cardinal `κ`, any `lam < κ`, and any
set-mapping `f : α → Set α` with `#α = κ`, `x ∉ f x`, and `#(f x) < lam`, there exists
`H ⊆ α` with `#H = κ` and `Set.IsFreeFor f H`. -/
theorem hajnal_isFreeFor {α : Type u} {κ lam : Cardinal.{u}}
    (hα : #α = κ) (hκ : ℵ₀ ≤ κ) (hlam : lam < κ)
    (f : α → Set α) (hanti : ∀ x, x ∉ f x) (hbound : ∀ x, #(f x) < lam) :
    ∃ H : Set α, #H = κ ∧ IsFreeFor f H :=
  (em κ.IsRegular).elim (fun h ↦ hajnal_isFreeFor_regular hα h hlam f hanti hbound)
    (fun h ↦ hajnal_isFreeFor_singular hα hκ h hlam f hanti hbound)

/-- Sharpness of Hajnal's theorem: on `κ.ord.ToType` (`2 ≤ κ`), `x ↦ Set.Iio x` satisfies
`#(Set.Iio x) < κ` and `x ∉ Set.Iio x`, yet admits no `IsFreeFor` set of cardinality `2`. -/
theorem not_exists_isFreeFor_card_two_Iio {κ : Cardinal.{u}} (hκ : 2 ≤ κ) :
    (2 ≤ #(κ.ord.ToType)) ∧ (∀ x : κ.ord.ToType, #(Set.Iio x) < κ) ∧
    (∀ x : κ.ord.ToType, x ∉ Set.Iio x) ∧
    ¬ ∃ H : Set κ.ord.ToType, #H = 2 ∧ IsFreeFor Set.Iio H := by
  refine ⟨by simpa [Cardinal.mk_ord_toType] using hκ,
    fun x ↦ mk_Iio_ord_toType_lt x, fun x ↦ lt_irrefl x, ?_⟩
  rintro ⟨H, hH_card, hH_free⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ : Nontrivial H :=
    Cardinal.one_lt_iff_nontrivial.mp (by rw [hH_card]; norm_num)
  exact (lt_or_gt_of_ne fun h ↦ hne (Subtype.ext h)).elim
    (fun hlt ↦ isFreeFor_iff.mp hH_free hy hx hlt)
    (fun hlt ↦ isFreeFor_iff.mp hH_free hx hy hlt)

end PaperLib.Set

/-! ### Part 2: Coherent Strictly-Increasing Rational-Valued Aronszajn Tree on $\omega_1$ -/

namespace PaperLib.Order

private abbrev Omega1 := (Cardinal.aleph.{u} 1).ord.ToType

private lemma noMaxOrder_omega1 : NoMaxOrder Omega1.{u} :=
  PaperLib.Set.noMaxOrder_ord_toType_of_aleph0_le (Cardinal.aleph0_le_aleph 1)

private lemma countable_Iio_omega1 (α : Omega1.{u}) : Countable (Set.Iio α) :=
  Cardinal.mk_le_aleph0_iff.mp
    (Cardinal.lt_aleph_one_iff.mp (PaperLib.Set.mk_Iio_ord_toType_lt α))

private noncomputable def omega1Zero : Omega1.{u} :=
  Ordinal.ToType.mk ⟨0, Set.mem_Iio.mpr (by
    rw [Cardinal.lt_ord, Ordinal.card_zero]; exact Cardinal.aleph_pos 1)⟩

private lemma omega1Zero_le (α : Omega1.{u}) : omega1Zero.{u} ≤ α := by
  change Ordinal.ToType.mk ⟨0, _⟩ ≤ α
  rw [← (Ordinal.ToType.mk (o := (Cardinal.aleph.{u} 1).ord)).apply_symm_apply α,
    (Ordinal.ToType.mk (o := (Cardinal.aleph.{u} 1).ord)).le_iff_le]
  exact Subtype.mk_le_mk.mpr zero_le

private lemma isMin_omega1Zero : IsMin omega1Zero.{u} := fun _ _ ↦ omega1Zero_le _

private lemma exists_cofinal_seq_below_omega1 {lam γ : Omega1.{u}}
    (hlim : Order.IsSuccLimit lam) (hγ : γ < lam) :
    ∃ β : ℕ → Omega1.{u}, β 0 = γ ∧ StrictMono β ∧ (∀ n, β n < lam) ∧
      (∀ δ < lam, ∃ n, δ < β n) := by
  have _ : Countable (Set.Iio lam) := countable_Iio_omega1 lam
  have _ : Nonempty (Set.Iio lam) := ⟨⟨γ, hγ⟩⟩
  have _ : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio lam)
  let β : ℕ → Omega1.{u} := Nat.rec γ fun n prev ↦ max (Order.succ prev) (e n).1
  have hlt : ∀ n, β n < lam := fun n ↦ by
    induction n with
    | zero => exact hγ
    | succ n ih => exact max_lt (hlim.succ_lt ih) (e n).2
  have hmono : StrictMono β :=
    strictMono_nat_of_lt_succ fun n ↦ (Order.lt_succ (β n)).trans_le (le_max_left _ _)
  refine ⟨β, rfl, hmono, hlt, fun δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ := he ⟨δ, hδ⟩
  exact ⟨n + 2, ((congrArg Subtype.val hn).symm.le.trans (le_max_right _ _)).trans_lt
    (hmono (Nat.lt_succ_self (n + 1)))⟩

private noncomputable def emptyRatTree : EndExtensionTree Omega1.{u} ℚ :=
  ⟨omega1Zero.{u}, fun i ↦ (not_lt_of_ge (omega1Zero_le i.1) i.2).elim⟩

private def IsRatValid (s : EndExtensionTree Omega1.{u} ℚ) : Prop :=
  StrictMono s.val ∧ ∃ b : ℚ, ∀ i : Set.Iio s.len, s.val i < b

private lemma snoc_strictMono_and_lt {s : EndExtensionTree Omega1.{u} ℚ}
    (hs : StrictMono s.val) {q c : ℚ} (hq : ∀ i : Set.Iio s.len, s.val i < q) (hqc : q < c) :
    StrictMono (s.snoc q).val ∧ ∀ i : Set.Iio (s.snoc q).len, (s.snoc q).val i < c := by
  have _ : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rcases lt_or_eq_of_le (show j.1 ≤ s.len by simpa [EndExtensionTree.snoc_len] using j.2)
        with hj_lt | hj_eq
    · have hi_lt : i.1 < s.len := lt_trans hij hj_lt
      rw [show (s.snoc q).val i = s.val ⟨i.1, hi_lt⟩ from EndExtensionTree.snoc_val_lt s q hi_lt,
        show (s.snoc q).val j = s.val ⟨j.1, hj_lt⟩ from EndExtensionTree.snoc_val_lt s q hj_lt]
      exact hs (Subtype.mk_lt_mk.mpr hij)
    · have hi_lt : i.1 < s.len := hj_eq ▸ hij
      rw [show (s.snoc q).val i = s.val ⟨i.1, hi_lt⟩ from EndExtensionTree.snoc_val_lt s q hi_lt,
        show j = ⟨s.len, Order.lt_succ s.len⟩ from Subtype.ext hj_eq,
        EndExtensionTree.snoc_val_self s q]; exact hq ⟨i.1, hi_lt⟩
  · rcases lt_or_eq_of_le (show i.1 ≤ s.len by simpa [EndExtensionTree.snoc_len] using i.2)
        with hi_lt | hi_eq
    · rw [show (s.snoc q).val i = s.val ⟨i.1, hi_lt⟩ from EndExtensionTree.snoc_val_lt s q hi_lt]
      exact (hq ⟨i.1, hi_lt⟩).trans hqc
    · rw [show i = ⟨s.len, Order.lt_succ s.len⟩ from Subtype.ext hi_eq,
        EndExtensionTree.snoc_val_self s q]; exact hqc

private def RatGoodPrefix (lam : Omega1.{u})
    (prev : ∀ δ : Omega1.{u}, δ < lam → Set (EndExtensionTree Omega1.{u} ℚ)) : Prop :=
  (∀ (δ : Omega1.{u}) (hδ : δ < lam), (prev δ hδ).Nonempty ∧ (prev δ hδ).Countable) ∧
  (∀ (δ : Omega1.{u}) (hδ : δ < lam) (s : EndExtensionTree Omega1.{u} ℚ),
    s ∈ prev δ hδ → s.len = δ ∧ IsRatValid s) ∧
  (∀ (δ₁ δ₂ : Omega1.{u}) (hδ₂ : δ₂ < lam) (h₁₂ : δ₁ ≤ δ₂)
    (s : EndExtensionTree Omega1.{u} ℚ) (_hs : s ∈ prev δ₂ hδ₂) (hlen : δ₁ ≤ s.len),
    s.restrict δ₁ hlen ∈ prev δ₁ (h₁₂.trans_lt hδ₂)) ∧
  (∀ (δ₁ δ₂ : Omega1.{u}) (hδ₂ : δ₂ < lam) (h₁₂ : δ₁ < δ₂)
    (s : EndExtensionTree Omega1.{u} ℚ) (_hs : s ∈ prev δ₁ (h₁₂.trans hδ₂)) (q : ℚ),
    (∃ b < q, ∀ i : Set.Iio s.len, s.val i < b) →
    ∃ t ∈ prev δ₂ hδ₂, s ≤ t ∧ ∃ c < q, ∀ i : Set.Iio t.len, t.val i < c)

private lemma exists_ratLimitBranch (lam : Omega1.{u}) (hlim : Order.IsSuccLimit lam)
    (prev : ∀ δ : Omega1.{u}, δ < lam → Set (EndExtensionTree Omega1.{u} ℚ))
    (hgood : RatGoodPrefix lam prev) (γ : Omega1.{u}) (hγ : γ < lam)
    (s : EndExtensionTree Omega1.{u} ℚ) (hs : s ∈ prev γ hγ)
    (q : ℚ) (hb0 : ∃ b < q, ∀ i : Set.Iio s.len, s.val i < b) :
    ∃ b : EndExtensionTree Omega1.{u} ℚ, b.len = lam ∧ s ≤ b ∧ StrictMono b.val ∧
      (∃ c < q, ∀ i : Set.Iio b.len, b.val i < c) ∧
      (∀ (δ : Omega1.{u}) (hδ : δ < lam) (hlen : δ ≤ b.len), b.restrict δ hlen ∈ prev δ hδ) := by
  classical
  obtain ⟨β, hβ0, hβ_mono, hβ_lt, hcof⟩ := exists_cofinal_seq_below_omega1 hlim hγ
  obtain ⟨b0, hb0_lt, hb0_bd⟩ := hb0
  let mid : ℚ := (b0 + q) / 2
  let r : ℕ → ℚ := Nat.rec ((b0 + mid) / 2) fun _ x ↦ (x + mid) / 2
  have hr_lt_mid : ∀ k, r k < mid := fun k ↦ by
    induction k with
    | zero => change (b0 + mid) / 2 < mid; dsimp only [mid]; linarith
    | succ k ih => change (r k + mid) / 2 < mid; linarith
  let Step := fun n : ℕ ↦
    {x : EndExtensionTree Omega1.{u} ℚ //
      x ∈ prev (β n) (hβ_lt n) ∧ ∃ c < r n, ∀ i : Set.Iio x.len, x.val i < c}
  let nextStep : ∀ (n : ℕ) (un : Step n), {v : Step (n + 1) // un.1 ≤ v.1} := fun n un ↦
    have hEx := hgood.2.2.2 (β n) (β (n + 1)) (hβ_lt (n + 1)) (hβ_mono (Nat.lt_succ_self n))
      un.1 un.2.1 (r (n + 1)) ⟨un.2.2.choose, un.2.2.choose_spec.1.trans
        (by have := hr_lt_mid n; change r n < (r n + mid) / 2; linarith), un.2.2.choose_spec.2⟩
    ⟨⟨Classical.choose hEx, (Classical.choose_spec hEx).1, (Classical.choose_spec hEx).2.2⟩,
      (Classical.choose_spec hEx).2.1⟩
  let u : ∀ n : ℕ, Step n :=
    Nat.rec ⟨s, hβ0 ▸ hs, b0, by change b0 < (b0 + mid) / 2; dsimp only [mid]; linarith, hb0_bd⟩
      (fun n un ↦ (nextStep n un).1)
  have hu_len : ∀ n, (u n).1.len = β n := fun n ↦ (hgood.2.1 _ _ (u n).1 (u n).2.1).1
  have hu_mono : Monotone (fun n ↦ (u n).1) := monotone_nat_of_le_succ fun n ↦ (nextStep n (u n)).2
  have hlen : ∀ j : Set.Iio lam, j.1 < (u (Classical.choose (hcof j.1 j.2))).1.len := fun j ↦ by
    rw [hu_len]; exact Classical.choose_spec (hcof j.1 j.2)
  let b := EndExtensionTree.branchUnion lam (fun j ↦ (u (Classical.choose (hcof j.1 j.2))).1) hlen
  have hu_le : ∀ n, (u n).1 ≤ b := fun n ↦
    ⟨by rw [hu_len]; exact (hβ_lt n).le, fun i hi ↦
      have hi_lam : i < lam := hi.trans_le (by rw [hu_len]; exact (hβ_lt n).le)
      (le_total n (Classical.choose (hcof i hi_lam))).elim
        (fun hle ↦ EndExtensionTree.val_eq_of_le (hu_mono hle) hi)
        (fun hle ↦ (EndExtensionTree.val_eq_of_le (hu_mono hle) (hlen ⟨i, hi_lam⟩)).symm)⟩
  refine ⟨b, rfl, hu_le 0, ?_, ⟨mid, by dsimp only [mid]; linarith, ?_⟩, ?_⟩
  · intro i j hij; obtain ⟨n, hn⟩ := hcof j.1 j.2
    rw [← EndExtensionTree.val_eq_of_le (hu_le n) (by rw [hu_len]; exact lt_trans hij hn),
      ← EndExtensionTree.val_eq_of_le (hu_le n) (by rw [hu_len]; exact hn)]
    exact (hgood.2.1 _ _ (u n).1 (u n).2.1).2.1 (Subtype.mk_lt_mk.mpr hij)
  · intro i; obtain ⟨n, hn⟩ := hcof i.1 i.2
    have hi_n : i.1 < (u n).1.len := by rw [hu_len]; exact hn
    rw [← EndExtensionTree.val_eq_of_le (hu_le n) hi_n]
    obtain ⟨c, hc, hcb⟩ := (u n).2.2; exact (hcb ⟨i.1, hi_n⟩).trans (hc.trans (hr_lt_mid n))
  · intro δ hδ hlen'; obtain ⟨n, hn⟩ := hcof δ hδ
    have hδu : δ ≤ (u n).1.len := by rw [hu_len]; exact hn.le
    rw [← EndExtensionTree.restrict_eq_restrict_of_le (hu_le n) hδu]
    exact hgood.2.2.1 δ (β n) (hβ_lt n) hn.le (u n).1 (u n).2.1 hδu

private noncomputable def aronszajnRatLevel (α : Omega1.{u}) :
    Set (EndExtensionTree Omega1.{u} ℚ) := by
  classical
  have _ : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  exact SuccOrder.limitRecOn α (fun _ _ ↦ {emptyRatTree.{u}})
    (fun _ _ prev ↦ {t | ∃ s ∈ prev, ∃ q : ℚ, (∀ i : Set.Iio s.len, s.val i < q) ∧ t = s.snoc q})
    (fun lam hlim prev ↦ if hgood : RatGoodPrefix lam prev then
      {t | ∃ (γ : Omega1.{u}) (hγ : γ < lam) (s : EndExtensionTree Omega1.{u} ℚ)
        (hs : s ∈ prev γ hγ) (q : ℚ) (hb0 : ∃ b < q, ∀ i : Set.Iio s.len, s.val i < b),
        t = Classical.choose (exists_ratLimitBranch lam hlim prev hgood γ hγ s hs q hb0)}
      else ∅)

private def RatLevelInv (β : Omega1.{u}) : Prop :=
  (aronszajnRatLevel β).Nonempty ∧ (aronszajnRatLevel β).Countable ∧
  (∀ s ∈ aronszajnRatLevel β, s.len = β ∧ IsRatValid s) ∧
  (∀ (δ₁ : Omega1.{u}) (_h₁ : δ₁ ≤ β) (s : EndExtensionTree Omega1.{u} ℚ),
    s ∈ aronszajnRatLevel β → ∀ hlen : δ₁ ≤ s.len, s.restrict δ₁ hlen ∈ aronszajnRatLevel δ₁) ∧
  (∀ (δ₁ : Omega1.{u}) (_h₁ : δ₁ < β) (s : EndExtensionTree Omega1.{u} ℚ),
    s ∈ aronszajnRatLevel δ₁ → ∀ q : ℚ, (∃ b < q, ∀ i : Set.Iio s.len, s.val i < b) →
      ∃ t ∈ aronszajnRatLevel β, s ≤ t ∧ ∃ c < q, ∀ i : Set.Iio t.len, t.val i < c)

private lemma restrict_eq_self_of_len_eq {s : EndExtensionTree Omega1.{u} ℚ}
    {γ : Omega1.{u}} (hlen : γ ≤ s.len) (heq : s.len = γ) : s.restrict γ hlen = s :=
  EndExtensionTree.ext (by rw [EndExtensionTree.restrict_len, heq])
    fun i hi ↦ EndExtensionTree.restrict_val s γ hlen i hi

private lemma ratLevelInv_all (α : Omega1.{u}) : RatLevelInv α := by
  classical
  have _ : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  induction α using WellFoundedLT.induction with
  | ind α ih_all =>
    by_cases hmin : IsMin α
    · have hα_eq : α = omega1Zero.{u} := le_antisymm (hmin (omega1Zero_le α)) (omega1Zero_le α)
      have hL : aronszajnRatLevel α = {emptyRatTree.{u}} := by
        conv_lhs => unfold aronszajnRatLevel
        rw [SuccOrder.limitRecOn_isMin _ _ _ hmin]
      rw [RatLevelInv, hL]
      refine ⟨Set.singleton_nonempty _, Set.countable_singleton _, ?_, ?_,
        fun _ h₁ ↦ (hmin.not_lt h₁).elim⟩
      · rintro _ rfl; exact ⟨hα_eq.symm, fun i _ _ ↦ (not_lt_of_ge (omega1Zero_le i.1) i.2).elim,
          0, fun i ↦ (not_lt_of_ge (omega1Zero_le i.1) i.2).elim⟩
      · intro δ₁ h₁ s hs hlen; obtain rfl : δ₁ = α := le_antisymm h₁ (hmin h₁); rw [hL]
        rcases Set.mem_singleton_iff.mp hs with rfl
        rw [restrict_eq_self_of_len_eq hlen hα_eq.symm]; exact Set.mem_singleton _
    · by_cases hsucc : ∃ b : Omega1.{u}, Order.succ b = α
      · obtain ⟨b, rfl⟩ := hsucc
        obtain ⟨hne_b, hct_b, hval_b, hdown_b, hdens_b⟩ := ih_all b (Order.lt_succ b)
        have hL : aronszajnRatLevel (Order.succ b) =
            {t | ∃ s ∈ aronszajnRatLevel b, ∃ q : ℚ,
              (∀ i : Set.Iio s.len, s.val i < q) ∧ t = s.snoc q} := by
          conv_lhs => unfold aronszajnRatLevel
          rw [SuccOrder.limitRecOn_succ]; rfl
        rw [RatLevelInv, hL]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · obtain ⟨s, hs⟩ := hne_b; obtain ⟨q, hq⟩ := (hval_b s hs).2.2
          exact ⟨s.snoc q, s, hs, q, hq, rfl⟩
        · refine ((hct_b.prod Set.countable_univ).image
            (fun p : EndExtensionTree Omega1.{u} ℚ × ℚ ↦ p.1.snoc p.2)).mono ?_
          rintro _ ⟨s, hs, q, _, rfl⟩; exact ⟨(s, q), ⟨hs, trivial⟩, rfl⟩
        · rintro _ ⟨s, hs, q, hq, rfl⟩
          have hsn := snoc_strictMono_and_lt (hval_b s hs).2.1 hq (by linarith : q < q + 1)
          exact ⟨by rw [EndExtensionTree.snoc_len, (hval_b s hs).1], hsn.1, q + 1, hsn.2⟩
        · intro δ₁ h₁ t ht hlen; rcases ht with ⟨s, hs, q, hq, rfl⟩
          rcases eq_or_lt_of_le h₁ with rfl | hlt
          · rw [hL, restrict_eq_self_of_len_eq hlen
              (by rw [EndExtensionTree.snoc_len, (hval_b s hs).1])]
            exact ⟨s, hs, q, hq, rfl⟩
          · have hle_s : δ₁ ≤ s.len := by rw [(hval_b s hs).1]; exact Order.le_of_lt_succ hlt
            rw [← EndExtensionTree.restrict_eq_restrict_of_le (EndExtensionTree.le_snoc s q) hle_s]
            exact hdown_b δ₁ (Order.le_of_lt_succ hlt) s hs hle_s
        · intro δ₁ h₁ s hs q hbq
          obtain ⟨s', hs', hss', c₁, hc₁q, hc₁bd⟩ : ∃ s' ∈ aronszajnRatLevel b, s ≤ s' ∧
              ∃ c₁ < q, ∀ i : Set.Iio s'.len, s'.val i < c₁ :=
            (eq_or_lt_of_le (Order.le_of_lt_succ h₁)).elim (fun h ↦ h ▸ ⟨s, hs, le_rfl, hbq⟩)
              (fun hlt_b ↦ hdens_b δ₁ hlt_b s hs q hbq)
          let r : ℚ := (c₁ + q) / 2
          have hbd_r : ∀ i : Set.Iio s'.len, s'.val i < r :=
            fun i ↦ (hc₁bd i).trans (by dsimp only [r]; linarith)
          exact ⟨s'.snoc r, ⟨s', hs', r, hbd_r, rfl⟩, hss'.trans (EndExtensionTree.le_snoc s' r),
            (r + q) / 2, by dsimp only [r]; linarith, (snoc_strictMono_and_lt (hval_b s' hs').2.1
              hbd_r (by dsimp only [r]; linarith : r < (r + q) / 2)).2⟩
      · have hlim : Order.IsSuccLimit α :=
          Order.IsSuccLimit.mk hmin fun b hcov ↦ hsucc ⟨b, Order.succ_eq_of_covBy hcov⟩
        have hgood : RatGoodPrefix α (fun δ _ ↦ aronszajnRatLevel δ) :=
          ⟨fun δ hδ ↦ ⟨(ih_all δ hδ).1, (ih_all δ hδ).2.1⟩, fun δ hδ ↦ (ih_all δ hδ).2.2.1,
            fun δ₁ δ₂ hδ₂ h₁₂ s hs hlen ↦ (ih_all δ₂ hδ₂).2.2.2.1 δ₁ h₁₂ s hs hlen,
            fun δ₁ δ₂ hδ₂ h₁₂ s hs q hbq ↦ (ih_all δ₂ hδ₂).2.2.2.2 δ₁ h₁₂ s hs q hbq⟩
        let br := fun γ hγ s hs q hb0 ↦ Classical.choose
          (exists_ratLimitBranch α hlim (fun δ _ ↦ aronszajnRatLevel δ) hgood γ hγ s hs q hb0)
        have hbr := fun γ hγ s hs q hb0 ↦ Classical.choose_spec
          (exists_ratLimitBranch α hlim (fun δ _ ↦ aronszajnRatLevel δ) hgood γ hγ s hs q hb0)
        have hL : aronszajnRatLevel α = {t | ∃ γ hγ s hs q hb0, t = br γ hγ s hs q hb0} := by
          conv_lhs => unfold aronszajnRatLevel
          rw [SuccOrder.limitRecOn_of_isSuccLimit _ _ _ hlim]
          change (if hgood' : RatGoodPrefix α (fun δ _ ↦ aronszajnRatLevel δ) then
            {t | ∃ γ hγ s hs q hb0, t = Classical.choose
              (exists_ratLimitBranch α hlim (fun δ _ ↦ aronszajnRatLevel δ) hgood' γ hγ s hs q hb0)}
            else ∅) = _
          rw [dite_eq_left hgood]
        rw [RatLevelInv, hL]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have h0lt : omega1Zero.{u} < α :=
            lt_of_le_of_ne (omega1Zero_le α) fun h ↦ hmin (h ▸ isMin_omega1Zero)
          obtain ⟨s, hs⟩ := (hgood.1 omega1Zero.{u} h0lt).1
          obtain ⟨b, hb⟩ := (hgood.2.1 omega1Zero.{u} h0lt s hs).2.2
          exact ⟨_, omega1Zero.{u}, h0lt, s, hs, b + 1, ⟨b, by linarith, hb⟩, rfl⟩
        · have _ : Countable (Set.Iio α) := countable_Iio_omega1 α
          have _ : ∀ γ : Set.Iio α, Countable (aronszajnRatLevel γ.1) := fun γ ↦
            (hgood.1 γ.1 γ.2).2.to_subtype
          let P := Σ (γ : Set.Iio α) (s : aronszajnRatLevel γ.1) (q : ℚ),
            PLift (∃ b < q, ∀ i : Set.Iio s.1.len, s.1.val i < b)
          refine (Set.countable_range
            (fun x : P ↦ br x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.down)).mono ?_
          rintro _ ⟨γ, hγ, s, hs, q, hb0, rfl⟩; exact ⟨⟨⟨γ, hγ⟩, ⟨s, hs⟩, q, ⟨hb0⟩⟩, rfl⟩
        · rintro _ ⟨γ, hγ, s, hs, q, hb0, rfl⟩
          exact ⟨(hbr γ hγ s hs q hb0).1, (hbr γ hγ s hs q hb0).2.2.1,
            (hbr γ hγ s hs q hb0).2.2.2.1.choose, (hbr γ hγ s hs q hb0).2.2.2.1.choose_spec.2⟩
        · intro δ₁ h₁ t ht hlen; rcases ht with ⟨γ, hγ, s, hs, q, hb0, rfl⟩
          rcases eq_or_lt_of_le h₁ with rfl | hlt
          · rw [hL, restrict_eq_self_of_len_eq hlen (hbr γ hγ s hs q hb0).1]
            exact ⟨γ, hγ, s, hs, q, hb0, rfl⟩
          · exact (hbr γ hγ s hs q hb0).2.2.2.2 δ₁ hlt hlen
        · intro δ₁ h₁ s hs q hbq
          exact ⟨_, ⟨δ₁, h₁, s, hs, q, hbq, rfl⟩,
            (hbr δ₁ h₁ s hs q hbq).2.1, (hbr δ₁ h₁ s hs q hbq).2.2.2.1⟩

/-- The Aronszajn–Specker subtree of `EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℚ`
of strictly increasing, bounded-above rational-valued transfinite sequences. -/
noncomputable def aronszajnRatSubtree :
    Set (EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℚ) :=
  ⋃ α : (Cardinal.aleph.{u} 1).ord.ToType, aronszajnRatLevel α

private lemma mem_aronszajnRatSubtree_iff {s : EndExtensionTree Omega1.{u} ℚ} :
    s ∈ aronszajnRatSubtree.{u} ↔ s ∈ aronszajnRatLevel s.len :=
  ⟨fun ⟨_, ⟨α, hα⟩, hs⟩ ↦ by subst hα; simpa [(ratLevelInv_all α).2.2.1 s hs |>.1] using hs,
    fun h ↦ Set.mem_iUnion.mpr ⟨s.len, h⟩⟩
section RatSubtreeAPI
variable {s : EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℚ}
  {β γ : (Cardinal.aleph.{u} 1).ord.ToType}
/-- The empty rational sequence belongs to `PaperLib.Order.aronszajnRatSubtree`. -/
theorem empty_mem_aronszajnRatSubtree
    (inst : OrderBot (Cardinal.aleph.{u} 1).ord.ToType) :
    (@EndExtensionTree.empty (Cardinal.aleph.{u} 1).ord.ToType _ ℚ inst) ∈
      aronszajnRatSubtree.{u} := by
  let _ := inst
  have hbot : (⊥ : Omega1.{u}) = emptyRatTree.{u}.len :=
    le_antisymm bot_le (omega1Zero_le ⊥)
  have hemp_eq : (EndExtensionTree.empty : EndExtensionTree Omega1.{u} ℚ) = emptyRatTree.{u} :=
    EndExtensionTree.ext hbot fun _ hi ↦ (not_lt_bot hi).elim
  have hmem : emptyRatTree.{u} ∈ aronszajnRatLevel emptyRatTree.{u}.len := by
    change emptyRatTree.{u} ∈ aronszajnRatLevel omega1Zero.{u}
    unfold aronszajnRatLevel
    rw [SuccOrder.limitRecOn_isMin _ _ _ isMin_omega1Zero]
    exact Set.mem_singleton _
  rw [hemp_eq]
  exact Set.mem_iUnion.mpr ⟨emptyRatTree.{u}.len, hmem⟩

/-- `PaperLib.Order.aronszajnRatSubtree` is closed under bounded-above one-step extensions
`s.snoc q`. -/
theorem snoc_mem_aronszajnRatSubtree (hs : s ∈ aronszajnRatSubtree.{u}) {q : ℚ}
    (hq : ∀ i : Set.Iio s.len, s.val i < q) :
    s.snoc q ∈ aronszajnRatSubtree.{u} := by
  have _ : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  have hsucc : aronszajnRatLevel (Order.succ s.len) =
      {t | ∃ s' ∈ aronszajnRatLevel s.len, ∃ q' : ℚ,
        (∀ i : Set.Iio s'.len, s'.val i < q') ∧ t = s'.snoc q'} := by
    conv_lhs => unfold aronszajnRatLevel
    rw [SuccOrder.limitRecOn_succ]; rfl
  exact Set.mem_iUnion.mpr
    ⟨Order.succ s.len, hsucc ▸ ⟨s, mem_aronszajnRatSubtree_iff.mp hs, q, hq, rfl⟩⟩

/-- Every node of `PaperLib.Order.aronszajnRatSubtree` is strictly increasing into `ℚ`. -/
theorem strictMono_aronszajnRatSubtree (hs : s ∈ aronszajnRatSubtree.{u}) : StrictMono s.val :=
  ((ratLevelInv_all s.len).2.2.1 s (mem_aronszajnRatSubtree_iff.mp hs)).2.1

/-- Every node of `PaperLib.Order.aronszajnRatSubtree` is injective into `ℚ`. -/
theorem injective_aronszajnRatSubtree (hs : s ∈ aronszajnRatSubtree.{u}) :
    Function.Injective s.val := (strictMono_aronszajnRatSubtree hs).injective

/-- Every node of `PaperLib.Order.aronszajnRatSubtree` is strictly bounded above in `ℚ`. -/
theorem bddAbove_aronszajnRatSubtree (hs : s ∈ aronszajnRatSubtree.{u}) :
    ∃ b : ℚ, ∀ i : Set.Iio s.len, s.val i < b :=
  ((ratLevelInv_all s.len).2.2.1 s (mem_aronszajnRatSubtree_iff.mp hs)).2.2

/-- `PaperLib.Order.aronszajnRatSubtree` is closed under initial-segment restrictions. -/
theorem restrict_mem_aronszajnRatSubtree (hs : s ∈ aronszajnRatSubtree.{u}) (hγ : γ ≤ s.len) :
    s.restrict γ hγ ∈ aronszajnRatSubtree.{u} :=
  Set.mem_iUnion.mpr
    ⟨γ, (ratLevelInv_all s.len).2.2.2.1 γ hγ s (mem_aronszajnRatSubtree_iff.mp hs) hγ⟩

/-- Rational-density extension property for `PaperLib.Order.aronszajnRatSubtree`. -/
theorem exists_extend_aronszajnRatSubtree (hs : s ∈ aronszajnRatSubtree.{u}) (hβ : s.len < β)
    {q : ℚ} (hq : ∃ b < q, ∀ i : Set.Iio s.len, s.val i < b) :
    ∃ t ∈ aronszajnRatSubtree.{u}, t.len = β ∧ s ≤ t ∧
      ∃ c < q, ∀ i : Set.Iio t.len, t.val i < c := by
  obtain ⟨t, htL, hst, hbd⟩ :=
    (ratLevelInv_all β).2.2.2.2 s.len hβ s (mem_aronszajnRatSubtree_iff.mp hs) q hq
  exact ⟨t, Set.mem_iUnion.mpr ⟨β, htL⟩, (ratLevelInv_all β).2.2.1 t htL |>.1, hst, hbd⟩
end RatSubtreeAPI
private noncomputable def predOrderIsoIioRat (s : aronszajnRatSubtree.{u}) :
    Set.Iio s ≃o Set.Iio s.1.len where
  toFun t := ⟨t.1.1.len, EndExtensionTree.len_lt_of_lt t.2⟩
  invFun γ := ⟨⟨s.1.restrict γ.1 γ.2.le, restrict_mem_aronszajnRatSubtree s.2 γ.2.le⟩,
    EndExtensionTree.restrict_lt s.1 γ.2⟩
  left_inv t := Subtype.ext (Subtype.ext (EndExtensionTree.eq_restrict_of_le t.2.le))
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := fun {t₁ t₂} ↦
    ⟨fun h ↦ by
      change t₁.1.1 ≤ t₂.1.1
      rw [← EndExtensionTree.eq_restrict_of_le t₁.2.le,
        ← EndExtensionTree.eq_restrict_of_le t₂.2.le]
      exact (EndExtensionTree.restrict_le_restrict_iff s.1 _ _).mpr h,
    fun h ↦ EndExtensionTree.len_le_of_le h⟩

private lemma treeHeight_aronszajnRatSubtree (s : aronszajnRatSubtree.{u}) :
    treeHeight ((isSetTheoreticTree_endExtensionTree Omega1.{u} ℚ).subtype
      aronszajnRatSubtree.{u}) s = Ordinal.typein LT.lt s.1.len := by
  let hT := (isSetTheoreticTree_endExtensionTree Omega1.{u} ℚ).subtype aronszajnRatSubtree.{u}
  rw [treeHeight_eq_type]
  have hws : IsWellOrder (Set.Iio s) (fun x y ↦ x.1 < y.1) := hT s
  have hwt : IsWellOrder (Set.Iio s.1.len) LT.lt := inferInstance
  let e := predOrderIsoIioRat s
  exact ((@Ordinal.type_eq (Set.Iio s) (Set.Iio s.1.len) _ _ hws hwt).mpr
    ⟨{ toEquiv := e.toEquiv, map_rel_iff' := e.lt_iff_lt }⟩).trans (Ordinal.type_Iio_lt s.1.len)

private lemma countable_of_injOn_image {α β : Type*} {s : Set α} {f : α → β}
    (hinj : Set.InjOn f s) (hct : (f '' s).Countable) : s.Countable := by
  have _ : Countable (f '' s) := hct.to_subtype
  exact Set.countable_coe_iff.mp (Function.Injective.countable
    (f := fun x : s ↦ (⟨f x.1, Set.mem_image_of_mem f x.2⟩ : f '' s))
    fun x y h ↦ Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)))

/-- `PaperLib.Order.aronszajnRatSubtree` is an Aronszajn tree under standard Lean axioms. -/
theorem isAronszajnTree_aronszajnRatSubtree : Order.IsAronszajnTree (aronszajnRatSubtree.{u}) := by
  classical
  have hOm1 : IsOmega1Tree (aronszajnRatSubtree.{u}) :=
    isOmega1Tree_iff.mpr ⟨(isSetTheoreticTree_endExtensionTree Omega1.{u} ℚ).subtype _,
      fun α hα ↦ by
        have hα' : α < Ordinal.type (α := Omega1.{u}) LT.lt := by
          rwa [Ordinal.type_toType, Cardinal.ord_aleph]
        obtain ⟨s, hsL⟩ := (ratLevelInv_all (Ordinal.enum LT.lt ⟨α, hα'⟩)).1
        refine ⟨⟨s, Set.mem_iUnion.mpr ⟨_, hsL⟩⟩, ?_⟩
        rw [mem_treeLevel_iff, treeHeight_aronszajnRatSubtree,
          ((ratLevelInv_all _).2.2.1 s hsL).1]
        exact Ordinal.typein_enum LT.lt hα',
      Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
        rw [mem_treeLevel_iff, treeHeight_aronszajnRatSubtree] at hs
        exact (Ordinal.typein_lt_self s.1.len).ne (hs.trans (Cardinal.ord_aleph 1).symm)⟩
  refine isAronszajnTree_of_isOmega1Tree hOm1 (fun α hα ↦ ?_) (fun C hC ↦ ?_)
  · have hα' : α < Ordinal.type (α := Omega1.{u}) LT.lt := by
      rwa [Ordinal.type_toType, Cardinal.ord_aleph]
    refine countable_of_injOn_image Subtype.val_injective.injOn
      ((ratLevelInv_all (Ordinal.enum LT.lt ⟨α, hα'⟩)).2.1.mono ?_)
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_treeLevel_iff, treeHeight_aronszajnRatSubtree] at hs
    rw [← Ordinal.typein_injective LT.lt (hs.trans (Ordinal.typein_enum LT.lt hα').symm)]
    exact mem_aronszajnRatSubtree_iff.mp s.2
  · have hC' : IsChain (· ≤ ·) C := isTreeChain_iff.mp hC
    let I : Set Omega1.{u} := {γ | ∃ s ∈ C, γ < s.1.len}
    let φ : I → ℚ := fun γ ↦ (Classical.choose γ.2).1.val ⟨γ.1, (Classical.choose_spec γ.2).2⟩
    have hφ_eq : ∀ (γ : I) (s : aronszajnRatSubtree.{u}), s ∈ C → ∀ (hγ : γ.1 < s.1.len),
        φ γ = s.1.val ⟨γ.1, hγ⟩ := fun γ s hsC hγ ↦
      (hC'.total (Classical.choose_spec γ.2).1 hsC).elim
        (fun hle ↦ EndExtensionTree.val_eq_of_le hle (Classical.choose_spec γ.2).2)
        (fun hle ↦ (EndExtensionTree.val_eq_of_le hle hγ).symm)
    have hI_ct : I.Countable := Set.countable_coe_iff.mp (Function.Injective.countable
      (show StrictMono φ from fun γ₁ γ₂ hlt ↦ by
        obtain ⟨s, hsC, hγ₂⟩ := γ₂.2
        rw [hφ_eq γ₁ s hsC (lt_trans hlt hγ₂), hφ_eq γ₂ s hsC hγ₂]
        exact strictMono_aronszajnRatSubtree s.2 (Subtype.mk_lt_mk.mpr hlt)).injective)
    have hlen_inj : Set.InjOn (fun s : aronszajnRatSubtree.{u} ↦ s.1.len) C :=
      fun s hs t ht heq ↦ (hC'.total hs ht).elim
        (fun hle ↦ Subtype.ext (EndExtensionTree.ext heq fun i hi ↦
          EndExtensionTree.val_eq_of_le hle hi))
        (fun hle ↦ (Subtype.ext (EndExtensionTree.ext heq.symm fun i hi ↦
          EndExtensionTree.val_eq_of_le hle hi)).symm)
    by_cases hmax : ∃ m ∈ C, ∀ s ∈ C, s.1.len ≤ m.1.len
    · obtain ⟨m, hmC, hm⟩ := hmax
      exact countable_of_injOn_image hlen_inj ((hI_ct.insert m.1.len).mono
        fun _ ⟨s, hs, h⟩ ↦ h ▸ (eq_or_lt_of_le (hm s hs)).elim Or.inl fun hlt ↦ Or.inr ⟨m, hmC,
          hlt⟩)
    · push Not at hmax
      exact countable_of_injOn_image hlen_inj (hI_ct.mono fun _ ⟨s, hs, h⟩ ↦ h ▸ hmax s hs)

/-- Existence of a coherent Aronszajn subtree of strictly increasing, injective, bounded-above
rational-valued transfinite sequences on `ω₁`. -/
theorem exists_injective_rat_aronszajnTree :
    ∃ S : Set (EndExtensionTree (Cardinal.aleph.{u} 1).ord.ToType ℚ),
      Order.IsAronszajnTree S ∧
      (∀ s ∈ S, StrictMono s.val ∧ Function.Injective s.val ∧
        ∃ b : ℚ, ∀ i : Set.Iio s.len, s.val i < b) ∧
      (∀ s ∈ S, ∀ γ : (Cardinal.aleph.{u} 1).ord.ToType, ∀ hγ : γ ≤ s.len,
        s.restrict γ hγ ∈ S) :=
  ⟨aronszajnRatSubtree.{u}, isAronszajnTree_aronszajnRatSubtree,
    fun _ hs ↦ ⟨strictMono_aronszajnRatSubtree hs, injective_aronszajnRatSubtree hs,
      bddAbove_aronszajnRatSubtree hs⟩,
    fun _ hs _ hγ ↦ restrict_mem_aronszajnRatSubtree hs hγ⟩

end PaperLib.Order

/-! ### Part 3: Todorčević Minimal Walks, Trace `Tr(α, β)`, and `ρ₂` Oscillation on $\omega_1$ -/

namespace PaperLib.SetTheory.MinimalWalk

private abbrev Omega1 := (Cardinal.aleph.{u} 1).ord.ToType

private lemma noMaxOrder_omega1 : NoMaxOrder Omega1.{u} :=
  PaperLib.Set.noMaxOrder_ord_toType_of_aleph0_le (Cardinal.aleph0_le_aleph 1)

private lemma countable_Iio_omega1 (α : Omega1.{u}) : Countable (Set.Iio α) :=
  Cardinal.mk_le_aleph0_iff.mp
    (Cardinal.lt_aleph_one_iff.mp (PaperLib.Set.mk_Iio_ord_toType_lt α))

private noncomputable def omega1Zero : Omega1.{u} :=
  Ordinal.ToType.mk ⟨0, Set.mem_Iio.mpr (by
    rw [Cardinal.lt_ord, Ordinal.card_zero]; exact Cardinal.aleph_pos 1)⟩

private lemma omega1Zero_le (α : Omega1.{u}) : omega1Zero.{u} ≤ α := by
  change Ordinal.ToType.mk ⟨0, _⟩ ≤ α
  rw [← (Ordinal.ToType.mk (o := (Cardinal.aleph.{u} 1).ord)).apply_symm_apply α,
    (Ordinal.ToType.mk (o := (Cardinal.aleph.{u} 1).ord)).le_iff_le]
  exact Subtype.mk_le_mk.mpr zero_le

private lemma isMin_omega1Zero : IsMin omega1Zero.{u} := fun _ _ ↦ omega1Zero_le _

private lemma exists_cofinal_seq_below_omega1 {lam γ : Omega1.{u}}
    (hlim : Order.IsSuccLimit lam) (hγ : γ < lam) :
    ∃ β : ℕ → Omega1.{u}, β 0 = γ ∧ StrictMono β ∧ (∀ n, β n < lam) ∧
      (∀ δ < lam, ∃ n, δ < β n) := by
  have _ : Countable (Set.Iio lam) := countable_Iio_omega1 lam
  have _ : Nonempty (Set.Iio lam) := ⟨⟨γ, hγ⟩⟩
  have _ : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  obtain ⟨e, he⟩ := exists_surjective_nat (Set.Iio lam)
  let β : ℕ → Omega1.{u} := Nat.rec γ fun n prev ↦ max (Order.succ prev) (e n).1
  have hlt : ∀ n, β n < lam := fun n ↦ by
    induction n with
    | zero => exact hγ
    | succ n ih => exact max_lt (hlim.succ_lt ih) (e n).2
  have hmono : StrictMono β :=
    strictMono_nat_of_lt_succ fun n ↦ (Order.lt_succ (β n)).trans_le (le_max_left _ _)
  refine ⟨β, rfl, hmono, hlt, fun δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ := he ⟨δ, hδ⟩
  exact ⟨n + 2, ((congrArg Subtype.val hn).symm.le.trans (le_max_right _ _)).trans_lt
    (hmono (Nat.lt_succ_self (n + 1)))⟩

/-- A *ladder system* ($C$-sequence of order type $\le \omega$) on $\omega_1$. -/
def IsLadderSystem
    (C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType) : Prop :=
  (∀ α, C α ⊆ Set.Iio α) ∧ (∀ α β, β < α → ∃ γ ∈ C α, β ≤ γ) ∧
  (∀ α β, β < α → (C α ∩ Set.Iio β).Finite)

/-- Definitional unfolding of `IsLadderSystem`. -/
theorem isLadderSystem_def
    (C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType) :
    IsLadderSystem C = ((∀ α, C α ⊆ Set.Iio α) ∧ (∀ α β, β < α → ∃ γ ∈ C α, β ≤ γ) ∧
      (∀ α β, β < α → (C α ∩ Set.Iio β).Finite)) := by unfold IsLadderSystem; rfl

/-- Characterization of `IsLadderSystem`. -/
theorem isLadderSystem_iff
    {C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType} :
    IsLadderSystem C ↔ (∀ α, C α ⊆ Set.Iio α) ∧ (∀ α β, β < α → ∃ γ ∈ C α, β ≤ γ) ∧
      (∀ α β, β < α → (C α ∩ Set.Iio β).Finite) := by unfold IsLadderSystem; rfl

/-- For any ladder system, the ladder at the minimal ordinal `0` is empty. -/
theorem IsLadderSystem.eq_empty_of_isMin
    {C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType}
    (hC : IsLadderSystem C) {α : (Cardinal.aleph.{u} 1).ord.ToType} (hα : IsMin α) : C α = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ hα.not_lt (hC.1 α h)

/-- Existence of a ladder system ($C$-sequence of order type $\le \omega$) on $\omega_1$. -/
theorem exists_ladderSystem_omega1 :
    ∃ C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType,
      IsLadderSystem C := by
  classical
  have _ : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  have hseq : ∀ {α : Omega1.{u}}, ¬ IsMin α → (¬ ∃ β, Order.succ β = α) →
      ∃ β : ℕ → Omega1.{u}, β 0 = omega1Zero.{u} ∧ StrictMono β ∧ (∀ n, β n < α) ∧
        (∀ δ < α, ∃ n, δ < β n) := fun hmin hsucc ↦
    exists_cofinal_seq_below_omega1
      (Order.IsSuccLimit.mk hmin fun β hcov ↦ hsucc ⟨β, Order.succ_eq_of_covBy hcov⟩)
      (lt_of_le_of_ne (omega1Zero_le _) fun h ↦ hmin (h ▸ isMin_omega1Zero))
  let C : Omega1.{u} → Set Omega1.{u} := fun α ↦
    if hmin : IsMin α then ∅
    else if hsucc : ∃ β : Omega1.{u}, Order.succ β = α then {Classical.choose hsucc}
    else Set.range (Classical.choose (hseq hmin hsucc))
  refine ⟨C, fun α ↦ ?_, fun α β hβ ↦ ?_, fun α β hβ ↦ ?_⟩
  · dsimp only [C]; split_ifs with hmin hsucc
    · exact Set.empty_subset _
    · rintro _ rfl; exact Set.mem_Iio.mpr
        ((Order.lt_succ (Classical.choose hsucc)).trans_eq (Classical.choose_spec hsucc))
    · rintro _ ⟨n, rfl⟩; exact (Classical.choose_spec (hseq hmin hsucc)).2.2.1 n
  · dsimp only [C]; split_ifs with hmin hsucc
    · exact (hmin.not_lt hβ).elim
    · exact ⟨Classical.choose hsucc, Set.mem_singleton _,
        Order.le_of_lt_succ ((Classical.choose_spec hsucc).symm ▸ hβ)⟩
    · obtain ⟨n, hn⟩ := (Classical.choose_spec (hseq hmin hsucc)).2.2.2 β hβ
      exact ⟨_, ⟨n, rfl⟩, hn.le⟩
  · dsimp only [C]; split_ifs with hmin hsucc
    · simp
    · exact (Set.finite_singleton _).subset Set.inter_subset_left
    · have hs := Classical.choose_spec (hseq hmin hsucc)
      obtain ⟨N, hN⟩ := hs.2.2.2 β hβ
      refine ((Set.finite_Iio N).image (Classical.choose (hseq hmin hsucc))).subset ?_
      rintro _ ⟨⟨n, rfl⟩, hlt⟩; refine ⟨n, ?_, rfl⟩
      by_contra hlt'; exact hlt.not_ge (hN.le.trans (hs.2.1.monotone (not_lt.mp hlt')))

section Walks
variable (C : (Cardinal.aleph.{u} 1).ord.ToType → Set (Cardinal.aleph.{u} 1).ord.ToType)
  (hC : IsLadderSystem C)
/-- One step of Todorčević's minimal walk from `β` towards `α < β`: `min (C β ∩ [α, ∞))`. -/
noncomputable def walkStep (α β : (Cardinal.aleph.{u} 1).ord.ToType) (h : α < β) :
    (Cardinal.aleph.{u} 1).ord.ToType :=
  WellFounded.min wellFounded_lt {γ | γ ∈ C β ∧ α ≤ γ} (hC.2.1 β α h)

/-- The trace `Tr(α, β)` of Todorčević's minimal walk from `β` down to `α`. -/
noncomputable def walkTrace (α β : (Cardinal.aleph.{u} 1).ord.ToType) :
    List (Cardinal.aleph.{u} 1).ord.ToType :=
  WellFounded.fix wellFounded_lt
    (fun b rec ↦ if h : α < b then b :: rec (walkStep C hC α b h)
      (hC.1 b (WellFounded.min_mem wellFounded_lt {γ | γ ∈ C b ∧ α ≤ γ} _).1) else [b]) β

/-- The step-count function `ρ₂(α, β)` of Todorčević's minimal walk from `β` down to `α`. -/
noncomputable def walkRho2 (α β : (Cardinal.aleph.{u} 1).ord.ToType) : ℕ :=
  WellFounded.fix wellFounded_lt
    (fun b rec ↦ if h : α < b then 1 + rec (walkStep C hC α b h)
      (hC.1 b (WellFounded.min_mem wellFounded_lt {γ | γ ∈ C b ∧ α ≤ γ} _).1) else 0) β
section Implicit
variable {α β γ : (Cardinal.aleph.{u} 1).ord.ToType}
/-- `walkStep C hC α β h` belongs to `C β`. -/
theorem walkStep_mem (h : α < β) : walkStep C hC α β h ∈ C β :=
  (WellFounded.min_mem wellFounded_lt {γ | γ ∈ C β ∧ α ≤ γ} _).1

/-- `α ≤ walkStep C hC α β h`. -/
theorem le_walkStep (h : α < β) : α ≤ walkStep C hC α β h :=
  (WellFounded.min_mem wellFounded_lt {γ | γ ∈ C β ∧ α ≤ γ} _).2

/-- `walkStep C hC α β h < β`. -/
theorem walkStep_lt (h : α < β) : walkStep C hC α β h < β := hC.1 β (walkStep_mem C hC h)

/-- Minimality of `walkStep`: every `γ ∈ C β` with `α ≤ γ` satisfies `walkStep C hC α β h ≤ γ`. -/
theorem walkStep_le_of_mem (h : α < β) (hγC : γ ∈ C β) (hαγ : α ≤ γ) :
    walkStep C hC α β h ≤ γ :=
  not_lt.mp (WellFounded.not_lt_min wellFounded_lt {δ | δ ∈ C β ∧ α ≤ δ} ⟨hγC, hαγ⟩)

/-- Recursive unfolding of `walkTrace` when `α < β`. -/
theorem walkTrace_of_lt (h : α < β) :
    walkTrace C hC α β = β :: walkTrace C hC α (walkStep C hC α β h) := by
  dsimp only [walkTrace]; rw [WellFounded.fix_eq, dite_eq_left h]

/-- Base unfolding of `walkTrace` when `¬ α < β`. -/
theorem walkTrace_of_not_lt (h : ¬ α < β) : walkTrace C hC α β = [β] := by
  dsimp only [walkTrace]; rw [WellFounded.fix_eq, dite_eq_right h]

/-- Recursive unfolding of `walkRho2` when `α < β`. -/
theorem walkRho2_of_lt (h : α < β) :
    walkRho2 C hC α β = 1 + walkRho2 C hC α (walkStep C hC α β h) := by
  dsimp only [walkRho2]; rw [WellFounded.fix_eq, dite_eq_left h]

/-- Base unfolding of `walkRho2` when `¬ α < β`. -/
theorem walkRho2_of_not_lt (h : ¬ α < β) : walkRho2 C hC α β = 0 := by
  dsimp only [walkRho2]; rw [WellFounded.fix_eq, dite_eq_right h]
end Implicit
/-- On the diagonal, `walkTrace C hC α α = [α]`. -/
@[simp] theorem walkTrace_self (α : (Cardinal.aleph.{u} 1).ord.ToType) :
    walkTrace C hC α α = [α] := walkTrace_of_not_lt C hC (lt_irrefl α)

/-- On the diagonal, `walkRho2 C hC α α = 0`. -/
@[simp] theorem walkRho2_self (α : (Cardinal.aleph.{u} 1).ord.ToType) :
    walkRho2 C hC α α = 0 := walkRho2_of_not_lt C hC (lt_irrefl α)

/-- The length of `walkTrace C hC α β` equals `walkRho2 C hC α β + 1`. -/
theorem walkTrace_length_eq_walkRho2_succ (α β : (Cardinal.aleph.{u} 1).ord.ToType) :
    (walkTrace C hC α β).length = walkRho2 C hC α β + 1 := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases h : α < β
    · rw [walkTrace_of_lt C hC h, walkRho2_of_lt C hC h, List.length_cons,
        ih _ (walkStep_lt C hC h)]; omega
    · rw [walkTrace_of_not_lt C hC h, walkRho2_of_not_lt C hC h]; rfl

/-- The walk trace is always nonempty. -/
theorem walkTrace_ne_nil (α β : (Cardinal.aleph.{u} 1).ord.ToType) :
    walkTrace C hC α β ≠ [] := fun h ↦ by
  have hlen := walkTrace_length_eq_walkRho2_succ C hC α β; rw [h] at hlen; simp at hlen

/-- The first element (head) of `walkTrace C hC α β` is `β`. -/
theorem walkTrace_head (α β : (Cardinal.aleph.{u} 1).ord.ToType) :
    (walkTrace C hC α β).head (walkTrace_ne_nil C hC α β) = β :=
  (em (α < β)).elim (fun h ↦ by simp [walkTrace_of_lt C hC h])
    (fun h ↦ by simp [walkTrace_of_not_lt C hC h])
section Implicit2
variable {α β γ : (Cardinal.aleph.{u} 1).ord.ToType}
/-- For `α ≤ β`, `walkRho2 C hC α β = 0` if and only if `α = β`. -/
theorem walkRho2_eq_zero_iff (h : α ≤ β) : walkRho2 C hC α β = 0 ↔ α = β :=
  ⟨fun h0 ↦ (eq_or_lt_of_le h).elim id fun hlt ↦ by rw [walkRho2_of_lt C hC hlt] at h0; omega,
    fun heq ↦ heq ▸ walkRho2_self C hC α⟩

/-- For `α ≤ β`, the last element of `walkTrace C hC α β` is `α`. -/
theorem walkTrace_getLast (h : α ≤ β) :
    (walkTrace C hC α β).getLast (walkTrace_ne_nil C hC α β) = α := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [walkTrace_self]
    · have hne := walkTrace_ne_nil C hC α (walkStep C hC α β hlt)
      rw [show (walkTrace C hC α β).getLast (walkTrace_ne_nil C hC α β) =
          (walkTrace C hC α (walkStep C hC α β hlt)).getLast hne by
        simp [walkTrace_of_lt C hC hlt, List.getLast_cons hne]]
      exact ih _ (walkStep_lt C hC hlt) (le_walkStep C hC hlt)

/-- For `α ≤ β`, every element of `walkTrace C hC α β` lies in `[α, β]`. -/
theorem walkTrace_mem_Icc (h : α ≤ β) (hγ : γ ∈ walkTrace C hC α β) : γ ∈ Set.Icc α β := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases hlt : α < β
    · rw [walkTrace_of_lt C hC hlt, List.mem_cons] at hγ
      rcases hγ with rfl | hγ'
      · exact ⟨h, le_rfl⟩
      · have hi := ih _ (walkStep_lt C hC hlt) (le_walkStep C hC hlt) hγ'
        exact ⟨hi.1, hi.2.trans (walkStep_lt C hC hlt).le⟩
    · rw [walkTrace_of_not_lt C hC hlt, List.mem_singleton] at hγ; subst hγ; exact ⟨h, le_rfl⟩

/-- **Sub-walk decomposition**: if `α ≤ β` and `γ ∈ walkTrace C hC α β`, then
`walkRho2 C hC α β = walkRho2 C hC γ β + walkRho2 C hC α γ`. -/
theorem walkRho2_add_of_mem_walkTrace (h : α ≤ β) (hγ : γ ∈ walkTrace C hC α β) :
    walkRho2 C hC α β = walkRho2 C hC γ β + walkRho2 C hC α γ := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases hγβ : γ = β
    · subst hγβ; simp
    · have hlt : α < β := (eq_or_lt_of_le h).resolve_left fun heq ↦ by
        subst heq; rw [walkTrace_self, List.mem_singleton] at hγ; exact hγβ hγ
      rw [walkTrace_of_lt C hC hlt, List.mem_cons] at hγ
      have hγ' : γ ∈ walkTrace C hC α (walkStep C hC α β hlt) := hγ.resolve_left hγβ
      have hγ_icc := walkTrace_mem_Icc C hC (le_walkStep C hC hlt) hγ'
      have hγlt : γ < β := hγ_icc.2.trans_lt (walkStep_lt C hC hlt)
      have hstep_eq : walkStep C hC γ β hγlt = walkStep C hC α β hlt := le_antisymm
        (walkStep_le_of_mem C hC hγlt (walkStep_mem C hC hlt) hγ_icc.2)
        (walkStep_le_of_mem C hC hlt (walkStep_mem C hC hγlt)
          (hγ_icc.1.trans (le_walkStep C hC hγlt)))
      rw [walkRho2_of_lt C hC hlt, walkRho2_of_lt C hC hγlt, hstep_eq,
        ih _ (walkStep_lt C hC hlt) (le_walkStep C hC hlt) hγ']; omega
end Implicit2
/-- `walkTrace C hC α β` is strictly decreasing. -/
theorem walkTrace_pairwise_gt (α β : (Cardinal.aleph.{u} 1).ord.ToType) :
    (walkTrace C hC α β).Pairwise (· > ·) := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    by_cases hlt : α < β
    · rw [walkTrace_of_lt C hC hlt, List.pairwise_cons]
      exact ⟨fun _ hγ ↦ (walkTrace_mem_Icc C hC (le_walkStep C hC hlt) hγ).2.trans_lt
        (walkStep_lt C hC hlt), ih _ (walkStep_lt C hC hlt)⟩
    · rw [walkTrace_of_not_lt C hC hlt]; exact List.pairwise_singleton _ _

private lemma mem_walkTrace_of_upper_bound {β Δ α : Omega1.{u}} (hΔα : Δ < α) (hαβ : α ≤ β) :
    ∀ γ : Omega1.{u}, β ≤ γ →
      (∀ ξ ∈ walkTrace C hC β γ, β < ξ → ∀ δ ∈ C ξ ∩ Set.Iio β, δ ≤ Δ) →
      β ∈ walkTrace C hC α γ := fun γ ↦ by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro hβγ hbd; rcases eq_or_lt_of_le hβγ with rfl | hlt
    · have hm := List.head_mem (walkTrace_ne_nil C hC α β); rwa [walkTrace_head] at hm
    · have hαγ : α < γ := hαβ.trans_lt hlt
      have hβ_le_step : β ≤ walkStep C hC α γ hαγ := by
        by_contra hlt_step; push Not at hlt_step
        exact (hΔα.trans_le (le_walkStep C hC hαγ)).not_ge
          (hbd γ (by rw [walkTrace_of_lt C hC hlt]; exact List.mem_cons_self) hlt
            (walkStep C hC α γ hαγ) ⟨walkStep_mem C hC hαγ, hlt_step⟩)
      have hstep_eq : walkStep C hC α γ hαγ = walkStep C hC β γ hlt := le_antisymm
        (walkStep_le_of_mem C hC hαγ (walkStep_mem C hC hlt) (hαβ.trans (le_walkStep C hC hlt)))
        (walkStep_le_of_mem C hC hlt (walkStep_mem C hC hαγ) hβ_le_step)
      rw [walkTrace_of_lt C hC hαγ, hstep_eq]
      exact List.mem_cons_of_mem γ (ih _ (walkStep_lt C hC hlt) (le_walkStep C hC hlt)
        fun ξ hξ hβξ δ hδ ↦ hbd ξ
          (by rw [walkTrace_of_lt C hC hlt]; exact List.mem_cons_of_mem γ hξ) hβξ δ hδ)

/-- **Todorčević Coherence Theorem**: for any ladder system `C` and any `0 < β < γ` in `ω₁`,
there exists `Δ < β` such that for all `α` with `Δ < α ≤ β`,
`walkRho2 C hC α γ = walkRho2 C hC β γ + walkRho2 C hC α β`. -/
theorem exists_threshold_walkRho2_add
    {β γ : (Cardinal.aleph.{u} 1).ord.ToType} (hβ : ¬ IsMin β) (hβγ : β < γ) :
    ∃ Δ : (Cardinal.aleph.{u} 1).ord.ToType, Δ < β ∧
      ∀ α : (Cardinal.aleph.{u} 1).ord.ToType, Δ < α → α ≤ β →
        walkRho2 C hC α γ = walkRho2 C hC β γ + walkRho2 C hC α β := by
  classical
  let L : List Omega1.{u} := (walkTrace C hC β γ).filter (fun ξ ↦ decide (β < ξ))
  let F : Set Omega1.{u} := ⋃ ξ ∈ L, C ξ ∩ Set.Iio β
  have hF_fin : F.Finite := L.finite_toSet.biUnion fun ξ hξ ↦
    hC.2.2 ξ β (of_decide_eq_true (List.mem_filter.mp hξ).2)
  obtain ⟨Δ, hΔβ, hΔbd⟩ : ∃ Δ : Omega1.{u}, Δ < β ∧ ∀ δ ∈ F, δ ≤ Δ := by
    by_cases hne : F.Nonempty
    · have hfs_ne : hF_fin.toFinset.Nonempty := (Set.Finite.toFinset_nonempty hF_fin).mpr hne
      exact ⟨hF_fin.toFinset.max' hfs_ne,
        (Set.mem_iUnion₂.mp ((Set.Finite.mem_toFinset hF_fin).mp
          (hF_fin.toFinset.max'_mem hfs_ne))).choose_spec.2.2,
        fun δ hδ ↦ hF_fin.toFinset.le_max' δ ((Set.Finite.mem_toFinset hF_fin).mpr hδ)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨omega1Zero.{u}, lt_of_le_of_ne (omega1Zero_le β) fun h ↦ hβ (h ▸ isMin_omega1Zero),
        fun _ hδ ↦ (hne ▸ hδ).elim⟩
  exact ⟨Δ, hΔβ, fun α hΔα hαβ ↦ walkRho2_add_of_mem_walkTrace C hC (hαβ.trans hβγ.le)
    (mem_walkTrace_of_upper_bound C hC hΔα hαβ γ hβγ.le fun ξ hξ hβξ δ hδ ↦
      hΔbd δ (Set.mem_iUnion₂.mpr ⟨ξ, List.mem_filter.mpr ⟨hξ, decide_eq_true hβξ⟩, hδ⟩))⟩

private lemma exists_gt_of_uncountable_omega1 {A : Set Omega1.{u}} (hA : ¬ A.Countable)
    (ξ : Omega1.{u}) : ∃ α ∈ A, ξ < α := by
  by_contra hall; push Not at hall; have _ : NoMaxOrder Omega1.{u} := noMaxOrder_omega1
  exact hA ((Set.countable_coe_iff.mp (countable_Iio_omega1 (Order.succ ξ))).mono
    fun α hα ↦ (hall α hα).trans_lt (Order.lt_succ ξ))

private lemma exists_strict_upper_bound_countable {S : Set Omega1.{u}} (hS : S.Countable) :
    ∃ ξ : Omega1.{u}, ∀ x ∈ S, x < ξ := by
  have _ : Countable S := hS.to_subtype
  have hsucc_lt : Order.succ (⨆ x : S, Ordinal.typein (α := Omega1.{u}) LT.lt x.1) <
      Ordinal.type (α := Omega1.{u}) LT.lt := by
    rw [Ordinal.type_toType]
    refine (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt
      (Ordinal.iSup_lt_of_lt_cof ?_ fun x ↦ Ordinal.typein_lt_self x.1)
    rw [Cardinal.ord_aleph, Cardinal.cof_omega_one]
    exact Cardinal.lt_aleph_one_iff.mpr (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
  refine ⟨Ordinal.enum LT.lt ⟨_, hsucc_lt⟩, fun x hx ↦ ?_⟩
  rw [← Ordinal.typein_lt_typein LT.lt, Ordinal.typein_enum]
  exact (le_ciSup Ordinal.bddAbove_of_small (⟨x, hx⟩ : S)).trans_lt (Order.lt_succ _)

private lemma uncountable_limitPoints_omega1 {S : Set Omega1.{u}} (hS : ¬ S.Countable) :
    ¬ ({δ : Omega1.{u} | ∀ η < δ, ∃ x ∈ S, η < x ∧ x < δ}).Countable := fun hL_ct ↦ by
  classical
  obtain ⟨ξ, hξ⟩ := exists_strict_upper_bound_countable hL_ct
  let a : ℕ → Omega1.{u} := Nat.rec (Classical.choose (exists_gt_of_uncountable_omega1 hS ξ))
    (fun _ prev ↦ Classical.choose (exists_gt_of_uncountable_omega1 hS prev))
  have hbdd : ({d : Omega1.{u} | ∀ k : ℕ, a k < d}).Nonempty := by
    obtain ⟨d, hd⟩ := exists_strict_upper_bound_countable (Set.countable_range a)
    exact ⟨d, fun k ↦ hd (a k) ⟨k, rfl⟩⟩
  let δ := WellFounded.min wellFounded_lt {d : Omega1.{u} | ∀ k : ℕ, a k < d} hbdd
  have hδ_gt : ∀ k, a k < δ :=
    WellFounded.min_mem wellFounded_lt {d : Omega1.{u} | ∀ k : ℕ, a k < d} hbdd
  refine ((Classical.choose_spec (exists_gt_of_uncountable_omega1 hS ξ)).2.trans (hδ_gt 0)).not_gt
    (hξ δ fun η hη ↦ ?_)
  have hnot : ¬ ∀ k : ℕ, a k < η := fun hall ↦
    WellFounded.not_lt_min wellFounded_lt {d : Omega1.{u} | ∀ k : ℕ, a k < d} hall hη
  push Not at hnot; obtain ⟨k, hk⟩ := hnot
  exact ⟨a (k + 1), (Classical.choose_spec (exists_gt_of_uncountable_omega1 hS (a k))).1,
    hk.trans_lt (Classical.choose_spec (exists_gt_of_uncountable_omega1 hS (a k))).2,
    hδ_gt (k + 1)⟩

/-- **Todorčević Unbounded `ρ₂` Oscillation Theorem**: for every ladder system `C`, every
uncountable `A ⊆ ω₁`, and every `n : ℕ`, there exist `α, β ∈ A` with `α < β` and
`n ≤ walkRho2 C hC α β`. -/
theorem exists_pair_walkRho2_ge_of_uncountable
    {A : Set (Cardinal.aleph.{u} 1).ord.ToType} (hA : ¬ A.Countable) (n : ℕ) :
    ∃ α ∈ A, ∃ β ∈ A, α < β ∧ n ≤ walkRho2 C hC α β := by
  let B : ℕ → Set Omega1.{u} := fun k ↦
    {δ | ∀ η < δ, ∃ α ∈ A, η < α ∧ α < δ ∧ k ≤ walkRho2 C hC α δ}
  have hB_unct : ∀ k : ℕ, ¬ (B k).Countable := fun k ↦ by
    induction k with
    | zero => exact fun hct ↦ uncountable_limitPoints_omega1 hA (hct.mono
        (show _ ⊆ B 0 from fun _ hδ η hη ↦ by
          obtain ⟨α, hαA, hηα, hαδ⟩ := hδ η hη; exact ⟨α, hαA, hηα, hαδ, Nat.zero_le _⟩))
    | succ k ih =>
      refine fun hct ↦ uncountable_limitPoints_omega1 ih (hct.mono (show _ ⊆ B (k + 1) from ?_))
      intro γ hγ η hη; obtain ⟨β, hβB, hηβ, hβγ⟩ := hγ η hη
      obtain ⟨Δ, hΔβ, hΔadd⟩ := exists_threshold_walkRho2_add C hC (fun hm ↦ hm.not_lt hηβ) hβγ
      obtain ⟨α, hαA, hmax_α, hαβ, hk_le⟩ := hβB (max η Δ) (max_lt hηβ hΔβ)
      refine ⟨α, hαA, (le_max_left η Δ).trans_lt hmax_α, hαβ.trans hβγ, ?_⟩
      rw [hΔadd α ((le_max_right η Δ).trans_lt hmax_α) hαβ.le, walkRho2_of_lt C hC hβγ]; omega
  obtain ⟨β, hβB, h0β⟩ := exists_gt_of_uncountable_omega1 (hB_unct n) omega1Zero.{u}
  obtain ⟨γ, hγA, hβγ⟩ := exists_gt_of_uncountable_omega1 hA β
  obtain ⟨Δ, hΔβ, hΔadd⟩ := exists_threshold_walkRho2_add C hC (fun hm ↦ hm.not_lt h0β) hβγ
  obtain ⟨α, hαA, hΔα, hαβ, hn_le⟩ := hβB Δ hΔβ
  exact ⟨α, hαA, γ, hγA, hαβ.trans hβγ, by rw [hΔadd α hΔα hαβ.le]; omega⟩
end Walks
end PaperLib.SetTheory.MinimalWalk
end
