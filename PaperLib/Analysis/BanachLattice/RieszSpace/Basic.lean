module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Algebra.Order.Module.Field
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Order-Complete Riesz Spaces, Order Ideals, and Unit Components

Foundational theory of Dedekind-complete (order-complete) Riesz spaces, weak order units, Boolean
algebras of components of a unit, order ideals, regular sublattices, and order density:

1. **Dedekind-complete Riesz space calculus**:
   - The Archimedean property for lattice-ordered groups and real vector lattices
     (`eq_zero_of_nsmul_le`, `eq_zero_of_smul_le`).
   - Infinite distributivity of `⊓`, `⊔`, `+`, and nonnegative scalar multiplication over
     nonempty bounded `sSup`, `sInf`, `iSup`, and `iInf` (`inf_csSup_eq`, `csSup_inf_eq`,
     `inf_ciSup_eq`, `sup_csInf_eq`, `sup_ciInf_eq`, `smul_ciSup_of_nonneg`, `add_ciSup`).
2. **Weak units (`IsWeakUnit`)**: nonnegative elements `e` such that `|x| ⊓ e = 0` implies
   `x = 0`, together with their characterization on the positive cone.
3. **Components of a unit (`UnitComponent`)**: elements `p` with `0 ≤ p ≤ e` and
   `p ⊓ (e - p) = 0`, component arithmetic via Riesz decomposition (`inf_add_le_add_inf`,
   `add_inf_le_add_inf`), the `BooleanAlgebra (UnitComponent e)` instance in any Riesz space with a
   weak unit `e`, and the `CompleteBooleanAlgebra (UnitComponent e)` instance when the ambient
   space is Dedekind-complete.
4. **Order ideals, regular sublattices, and order density (`OrderIdeal`, `IsRegularSublattice`,
   `IsOrderDense`)**: solid real linear subspaces with `SetLike`, `AddSubgroupClass`,
   `SMulMemClass`, and `CompleteLattice (OrderIdeal E)` structure; induced `Lattice`,
   `IsOrderedAddMonoid`, `PosSMulMono ℝ`, and `ConditionallyCompleteLattice` instances on
   `(I : OrderIdeal E)` with coercion preservation lemmas; proof that every order ideal is a
   regular sublattice (`OrderIdeal.isRegularSublattice`) and that any order ideal containing a weak
   unit is order dense (`OrderIdeal.isOrderDense_of_weakUnit_mem`).
5. **Non-degenerate witnesses**: concrete instantiations of `IsWeakUnit`, a nontrivial strict unit
   component `⊥ < c < ⊤`, and a proper nonzero `OrderIdeal` on `Fin 2 → ℝ` with unit `e = 1`.

## Main declarations

- `PaperLib.RieszSpace.eq_zero_of_nsmul_le`, `PaperLib.RieszSpace.eq_zero_of_smul_le`,
  `PaperLib.RieszSpace.isLUB_image_inf_left`, `PaperLib.RieszSpace.isLUB_image_inf_right`,
  `PaperLib.RieszSpace.isGLB_image_sup_left`, `PaperLib.RieszSpace.isGLB_image_sup_right`,
  `PaperLib.RieszSpace.inf_csSup_eq`, `PaperLib.RieszSpace.csSup_inf_eq`,
  `PaperLib.RieszSpace.inf_ciSup_eq`, `PaperLib.RieszSpace.ciSup_inf_eq`,
  `PaperLib.RieszSpace.sup_csInf_eq`, `PaperLib.RieszSpace.csInf_sup_eq`,
  `PaperLib.RieszSpace.sup_ciInf_eq`, `PaperLib.RieszSpace.ciInf_sup_eq`,
  `PaperLib.RieszSpace.add_csSup_eq`, `PaperLib.RieszSpace.csSup_add_eq`,
  `PaperLib.RieszSpace.add_csInf_eq`, `PaperLib.RieszSpace.csInf_add_eq`,
  `PaperLib.RieszSpace.add_ciSup`, `PaperLib.RieszSpace.smul_csSup_of_nonneg`,
  `PaperLib.RieszSpace.smul_ciSup_of_nonneg`, `PaperLib.RieszSpace.smul_csInf_of_nonneg`,
  `PaperLib.RieszSpace.smul_ciInf_of_nonneg`
- `PaperLib.RieszSpace.IsWeakUnit`, `PaperLib.RieszSpace.isWeakUnit_iff`,
  `PaperLib.RieszSpace.IsWeakUnit.inf_eq_zero_iff`,
  `PaperLib.RieszSpace.IsWeakUnit.eq_zero_of_inf_eq_zero`,
  `PaperLib.RieszSpace.IsWeakUnit.abs_inf_eq_zero_iff`
- `PaperLib.RieszSpace.inf_add_le_add_inf`, `PaperLib.RieszSpace.add_inf_le_add_inf`,
  `PaperLib.RieszSpace.UnitComponent`, `PaperLib.RieszSpace.UnitComponent.instBooleanAlgebra`,
  `PaperLib.RieszSpace.UnitComponent.instCompleteBooleanAlgebra`
- `PaperLib.RieszSpace.OrderIdeal`, `PaperLib.RieszSpace.OrderIdeal.instCompleteLattice`,
  `PaperLib.RieszSpace.OrderIdeal.instLattice`,
  `PaperLib.RieszSpace.OrderIdeal.instIsOrderedAddMonoid`,
  `PaperLib.RieszSpace.OrderIdeal.instPosSMulMono`,
  `PaperLib.RieszSpace.OrderIdeal.instConditionallyCompleteLattice`,
  `PaperLib.RieszSpace.IsOrderDense`, `PaperLib.RieszSpace.IsRegularSublattice`,
  `PaperLib.RieszSpace.OrderIdeal.isRegularSublattice`,
  `PaperLib.RieszSpace.OrderIdeal.isOrderDense_of_weakUnit_mem`
- `PaperLib.RieszSpace.instIsWeakUnitOneFinTwo`, `PaperLib.RieszSpace.finTwoFirstComponent`,
  `PaperLib.RieszSpace.bot_lt_finTwoFirstComponent`,
  `PaperLib.RieszSpace.finTwoFirstComponent_lt_top`,
  `PaperLib.RieszSpace.finTwoFirstIdeal`, `PaperLib.RieszSpace.bot_lt_finTwoFirstIdeal`,
  `PaperLib.RieszSpace.finTwoFirstIdeal_lt_top`
-/

public section

namespace PaperLib.RieszSpace

/-! ### Section 1: Dedekind-Complete Riesz Space Calculus -/

section DedekindCompleteCalculus

section Archimedean

variable {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]

/-- Every Dedekind-complete lattice-ordered abelian group is Archimedean: if `0 ≤ x` and
`n • x ≤ y` for all `n : ℕ`, then `x = 0`. -/
theorem eq_zero_of_nsmul_le {x y : E} (hx : 0 ≤ x) (h : ∀ n : ℕ, n • x ≤ y) : x = 0 := by
  let S : Set E := Set.range (fun n : ℕ ↦ n • x)
  have hne : S.Nonempty := ⟨0, 0, zero_nsmul x⟩
  have hbdd : BddAbove S := ⟨y, Set.forall_mem_range.mpr h⟩
  have hub : sSup S - x ∈ upperBounds S := by
    rintro _ ⟨n, rfl⟩
    refine le_sub_iff_add_le.mpr ?_
    rw [← succ_nsmul]
    exact le_csSup hbdd ⟨n + 1, rfl⟩
  have hle : sSup S ≤ sSup S - x := csSup_le hne hub
  have hadd : sSup S + x ≤ sSup S := le_sub_iff_add_le.mp hle
  have hx0 : x ≤ 0 := by simpa using add_le_add_left hadd (-sSup S)
  exact le_antisymm hx0 hx

/-- Real-scalar Archimedean property in a Dedekind-complete real vector lattice: if `0 ≤ x` and
`(n : ℝ) • x ≤ y` for all `n : ℕ`, then `x = 0`. -/
theorem eq_zero_of_smul_le [Module ℝ E] {x y : E} (hx : 0 ≤ x)
    (h : ∀ n : ℕ, (n : ℝ) • x ≤ y) : x = 0 :=
  eq_zero_of_nsmul_le hx fun n ↦ by simpa [Nat.cast_smul_eq_nsmul] using h n

end Archimedean

section Distributivity

variable {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]

private lemma sub_inf_eq_posPart_sub (a b : E) : b - (a ⊓ b) = (b - a)⁺ := by
  rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg, posPart_def]

private lemma sup_sub_eq_posPart_sub (a b : E) : (a ⊔ b) - b = (a - b)⁺ := by
  rw [sup_sub, sub_self, posPart_def]

/-- Infinite distributivity of `⊓` over arbitrary existing suprema on the left. -/
theorem isLUB_image_inf_left {S : Set E} {s : E} (hS : IsLUB S s) (a : E) :
    IsLUB ((a ⊓ ·) '' S) (a ⊓ s) := by
  refine ⟨by rintro _ ⟨b, hb, rfl⟩; exact inf_le_inf_left a (hS.1 hb), fun w hw ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · have hsa : s ≤ a := hS.2 fun _ h ↦ h.elim
    exact (inf_eq_right.mpr hsa).symm ▸ (hS.2 fun _ h ↦ h.elim)
  · have hsle : s ≤ w + (s - (a ⊓ s)) := hS.2 fun b hb ↦ by
      have hwb : a ⊓ b ≤ w := hw ⟨b, hb, rfl⟩
      have hpos : b - (a ⊓ b) ≤ s - (a ⊓ s) := by
        rw [sub_inf_eq_posPart_sub, sub_inf_eq_posPart_sub]
        exact posPart_mono (sub_le_sub_right (hS.1 hb) a)
      have hsum := add_le_add hwb hpos
      rwa [add_sub_cancel] at hsum
    have hsum : (a ⊓ s) + (s - (a ⊓ s)) ≤ w + (s - (a ⊓ s)) := by
      rwa [add_sub_cancel]
    exact le_of_add_le_add_right hsum

/-- Infinite distributivity of `⊓` over arbitrary existing suprema on the right. -/
theorem isLUB_image_inf_right {S : Set E} {s : E} (hS : IsLUB S s) (a : E) :
    IsLUB ((· ⊓ a) '' S) (s ⊓ a) := by
  simpa only [inf_comm a] using isLUB_image_inf_left hS a

/-- Infinite distributivity of `⊔` over arbitrary existing infima on the left. -/
theorem isGLB_image_sup_left {S : Set E} {s : E} (hS : IsGLB S s) (a : E) :
    IsGLB ((a ⊔ ·) '' S) (a ⊔ s) := by
  refine ⟨by rintro _ ⟨b, hb, rfl⟩; exact sup_le_sup_left (hS.1 hb) a, fun w hw ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · have has : a ≤ s := hS.2 fun _ h ↦ h.elim
    exact (sup_eq_right.mpr has).symm ▸ (hS.2 fun _ h ↦ h.elim)
  · have hsle : w - ((a ⊔ s) - s) ≤ s := hS.2 fun b hb ↦ by
      have hwb : w ≤ a ⊔ b := hw ⟨b, hb, rfl⟩
      have hpos : (a ⊔ b) - b ≤ (a ⊔ s) - s := by
        rw [sup_sub_eq_posPart_sub, sup_sub_eq_posPart_sub]
        exact posPart_mono (sub_le_sub_left (hS.1 hb) a)
      exact sub_le_iff_le_add.mpr (hwb.trans (by
        have h' := add_le_add_right hpos b
        rw [add_sub_cancel] at h'
        exact h'))
    have hsum := add_le_add_left hsle ((a ⊔ s) - s)
    rw [sub_add_cancel, add_comm s, sub_add_cancel] at hsum
    exact hsum

/-- Infinite distributivity of `⊔` over arbitrary existing infima on the right. -/
theorem isGLB_image_sup_right {S : Set E} {s : E} (hS : IsGLB S s) (a : E) :
    IsGLB ((· ⊔ a) '' S) (s ⊔ a) := by
  simpa only [sup_comm a] using isGLB_image_sup_left hS a

/-- Distributivity of `⊓` on the left over `sSup` of a nonempty bounded-above set. -/
theorem inf_csSup_eq {s : Set E} (hs : s.Nonempty) (hb : BddAbove s) (a : E) :
    a ⊓ sSup s = sSup ((a ⊓ ·) '' s) :=
  ((isLUB_image_inf_left (isLUB_csSup hs hb) a).csSup_eq (hs.image (a ⊓ ·))).symm

/-- Distributivity of `⊓` on the right over `sSup` of a nonempty bounded-above set. -/
theorem csSup_inf_eq {s : Set E} (hs : s.Nonempty) (hb : BddAbove s) (a : E) :
    sSup s ⊓ a = sSup ((· ⊓ a) '' s) :=
  ((isLUB_image_inf_right (isLUB_csSup hs hb) a).csSup_eq (hs.image (· ⊓ a))).symm

/-- Distributivity of `⊓` on the left over `iSup` of a bounded-above nonempty family. -/
theorem inf_ciSup_eq {ι : Sort*} [Nonempty ι] {f : ι → E} (hf : BddAbove (Set.range f)) (a : E) :
    a ⊓ ⨆ i, f i = ⨆ i, a ⊓ f i := by
  have h1 := inf_csSup_eq (Set.range_nonempty f) hf a
  simpa only [iSup, Set.range_comp] using h1.trans (by congr 1; ext x; simp)

/-- Distributivity of `⊓` on the right over `iSup` of a bounded-above nonempty family. -/
theorem ciSup_inf_eq {ι : Sort*} [Nonempty ι] {f : ι → E} (hf : BddAbove (Set.range f)) (a : E) :
    (⨆ i, f i) ⊓ a = ⨆ i, f i ⊓ a := by
  simpa only [inf_comm a] using inf_ciSup_eq hf a

/-- Distributivity of `⊔` on the left over `sInf` of a nonempty bounded-below set. -/
theorem sup_csInf_eq {s : Set E} (hs : s.Nonempty) (hb : BddBelow s) (a : E) :
    a ⊔ sInf s = sInf ((a ⊔ ·) '' s) :=
  ((isGLB_image_sup_left (isGLB_csInf hs hb) a).csInf_eq (hs.image (a ⊔ ·))).symm

/-- Distributivity of `⊔` on the right over `sInf` of a nonempty bounded-below set. -/
theorem csInf_sup_eq {s : Set E} (hs : s.Nonempty) (hb : BddBelow s) (a : E) :
    sInf s ⊔ a = sInf ((· ⊔ a) '' s) :=
  ((isGLB_image_sup_right (isGLB_csInf hs hb) a).csInf_eq (hs.image (· ⊔ a))).symm

/-- Distributivity of `⊔` on the left over `iInf` of a bounded-below nonempty family. -/
theorem sup_ciInf_eq {ι : Sort*} [Nonempty ι] {f : ι → E} (hf : BddBelow (Set.range f)) (a : E) :
    a ⊔ ⨅ i, f i = ⨅ i, a ⊔ f i := by
  have h1 := sup_csInf_eq (Set.range_nonempty f) hf a
  simpa only [iInf, Set.range_comp] using h1.trans (by congr 1; ext x; simp)

/-- Distributivity of `⊔` on the right over `iInf` of a bounded-below nonempty family. -/
theorem ciInf_sup_eq {ι : Sort*} [Nonempty ι] {f : ι → E} (hf : BddBelow (Set.range f)) (a : E) :
    (⨅ i, f i) ⊔ a = ⨅ i, f i ⊔ a := by
  simpa only [sup_comm a] using sup_ciInf_eq hf a

/-- Left addition distributes over `sSup` of a nonempty bounded-above set. -/
theorem add_csSup_eq {s : Set E} (hs : s.Nonempty) (hb : BddAbove s) (a : E) :
    a + sSup s = sSup ((a + ·) '' s) :=
  (OrderIso.addLeft a).map_csSup' hs hb

/-- Right addition distributes over `sSup` of a nonempty bounded-above set. -/
theorem csSup_add_eq {s : Set E} (hs : s.Nonempty) (hb : BddAbove s) (a : E) :
    sSup s + a = sSup ((· + a) '' s) :=
  (OrderIso.addRight a).map_csSup' hs hb

/-- Left addition distributes over `sInf` of a nonempty bounded-below set. -/
theorem add_csInf_eq {s : Set E} (hs : s.Nonempty) (hb : BddBelow s) (a : E) :
    a + sInf s = sInf ((a + ·) '' s) :=
  (OrderIso.addLeft a).map_csInf' hs hb

/-- Right addition distributes over `sInf` of a nonempty bounded-below set. -/
theorem csInf_add_eq {s : Set E} (hs : s.Nonempty) (hb : BddBelow s) (a : E) :
    sInf s + a = sInf ((· + a) '' s) :=
  (OrderIso.addRight a).map_csInf' hs hb

/-- Left addition distributes over `iSup` of a bounded-above nonempty family. -/
protected theorem add_ciSup {ι : Sort*} [Nonempty ι] {f : ι → E} (hf : BddAbove (Set.range f))
    (a : E) : a + ⨆ i, f i = ⨆ i, a + f i :=
  (OrderIso.addLeft a).map_ciSup hf

end Distributivity

section ScalarDistributivity

variable {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- Nonnegative real scalar multiplication distributes over `sSup` of a nonempty bounded-above
set. -/
theorem smul_csSup_of_nonneg {s : Set E} (hs : s.Nonempty) (hb : BddAbove s) {c : ℝ}
    (hc : 0 ≤ c) : c • sSup s = sSup ((c • ·) '' s) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · obtain ⟨x, hx⟩ := hs
    have himg : ((0 : ℝ) • ·) '' s = ({0} : Set E) := by
      ext y
      simp only [Set.mem_image, zero_smul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x, hx, hy.symm⟩⟩
    rw [zero_smul, himg, csSup_singleton]
  · exact (OrderIso.smulRight hcpos).map_csSup' hs hb

/-- Nonnegative real scalar multiplication distributes over `iSup` of a bounded-above nonempty
family. -/
theorem smul_ciSup_of_nonneg {ι : Sort*} [Nonempty ι] {f : ι → E} (hf : BddAbove (Set.range f))
    {c : ℝ} (hc : 0 ≤ c) : c • ⨆ i, f i = ⨆ i, c • f i := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [zero_smul, ciSup_const]
  · exact (OrderIso.smulRight hcpos).map_ciSup hf

/-- Nonnegative real scalar multiplication distributes over `sInf` of a nonempty bounded-below
set. -/
theorem smul_csInf_of_nonneg {s : Set E} (hs : s.Nonempty) (hb : BddBelow s) {c : ℝ}
    (hc : 0 ≤ c) : c • sInf s = sInf ((c • ·) '' s) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · obtain ⟨x, hx⟩ := hs
    have himg : ((0 : ℝ) • ·) '' s = ({0} : Set E) := by
      ext y
      simp only [Set.mem_image, zero_smul, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x, hx, hy.symm⟩⟩
    rw [zero_smul, himg, csInf_singleton]
  · exact (OrderIso.smulRight hcpos).map_csInf' hs hb

/-- Nonnegative real scalar multiplication distributes over `iInf` of a bounded-below nonempty
family. -/
theorem smul_ciInf_of_nonneg {ι : Sort*} [Nonempty ι] {f : ι → E} (hf : BddBelow (Set.range f))
    {c : ℝ} (hc : 0 ≤ c) : c • ⨅ i, f i = ⨅ i, c • f i := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [zero_smul, ciInf_const]
  · exact (OrderIso.smulRight hcpos).map_ciInf hf

end ScalarDistributivity

end DedekindCompleteCalculus

/-! ### Section 2: Weak Units (`IsWeakUnit`) -/

section WeakUnits

/-- An element `e : E` of a lattice-ordered abelian group is a *weak unit* (weak order unit) if
`0 ≤ e` and only `0` is disjoint from `e`, i.e. `|x| ⊓ e = 0 → x = 0`. -/
class IsWeakUnit {E : Type*} [AddCommGroup E] [Lattice E] (e : E) : Prop where
  /-- A weak unit lies in the positive cone. -/
  nonneg : 0 ≤ e
  /-- No nonzero element is disjoint from `e`. -/
  eq_zero_of_abs_inf_eq_zero : ∀ x : E, |x| ⊓ e = 0 → x = 0

/-- Unfolding characterization of `IsWeakUnit`. -/
@[grind =]
theorem isWeakUnit_iff {E : Type*} [AddCommGroup E] [Lattice E] (e : E) :
    IsWeakUnit e ↔ 0 ≤ e ∧ ∀ x : E, |x| ⊓ e = 0 → x = 0 :=
  ⟨fun h ↦ ⟨h.nonneg, h.eq_zero_of_abs_inf_eq_zero⟩, fun h ↦ ⟨h.1, h.2⟩⟩

section WeakUnitAPI

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- A nonnegative element disjoint from a weak unit `e` must be `0`. -/
theorem IsWeakUnit.eq_zero_of_inf_eq_zero {e : E} [IsWeakUnit e] {x : E} (hx : 0 ≤ x)
    (h : x ⊓ e = 0) : x = 0 :=
  IsWeakUnit.eq_zero_of_abs_inf_eq_zero x (by rwa [abs_of_nonneg hx])

/-- For `0 ≤ x` and a weak unit `e`, `x ⊓ e = 0` holds if and only if `x = 0`. -/
@[simp]
theorem IsWeakUnit.inf_eq_zero_iff {e : E} [IsWeakUnit e] {x : E} (hx : 0 ≤ x) :
    x ⊓ e = 0 ↔ x = 0 :=
  ⟨IsWeakUnit.eq_zero_of_inf_eq_zero hx, by
    rintro rfl
    exact inf_eq_left.mpr (IsWeakUnit.nonneg (e := e))⟩

/-- For a weak unit `e`, `|x| ⊓ e = 0` holds if and only if `x = 0`. -/
theorem IsWeakUnit.abs_inf_eq_zero_iff {e : E} [IsWeakUnit e] (x : E) :
    |x| ⊓ e = 0 ↔ x = 0 :=
  ⟨IsWeakUnit.eq_zero_of_abs_inf_eq_zero x,
    fun h ↦ by rw [h, abs_zero, inf_eq_left.mpr (IsWeakUnit.nonneg (e := e))]⟩

end WeakUnitAPI

end WeakUnits

/-! ### Section 3: Components of a Unit (`UnitComponent`) -/

section UnitComponents

section RieszDecomp

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Riesz decomposition inequality `a ⊓ (b + c) ≤ (a ⊓ b) + (a ⊓ c)` for `a, b, c ≥ 0`. -/
theorem inf_add_le_add_inf {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ⊓ (b + c) ≤ a ⊓ b + a ⊓ c := by
  have h1 : a ⊓ (b + c) - a ⊓ b ≤ a ⊓ c := by
    refine le_inf ((sub_le_self (a ⊓ (b + c)) (le_inf ha hb)).trans inf_le_left) ?_
    rw [sub_eq_add_neg, neg_inf, add_sup, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact sup_le ((sub_nonpos.mpr inf_le_left).trans hc)
      (sub_le_iff_le_add'.mpr (inf_le_right.trans (add_comm b c ▸ le_rfl)))
  exact le_add_of_sub_left_le h1

/-- Symmetric Riesz decomposition inequality `(a + b) ⊓ c ≤ (a ⊓ c) + (b ⊓ c)` for `a, b, c ≥ 0`.
-/
theorem add_inf_le_add_inf {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ a ⊓ c + b ⊓ c := by
  rw [inf_comm (a + b) c, inf_comm a c, inf_comm b c]
  exact inf_add_le_add_inf hc ha hb

end RieszDecomp

/-- A *component* of an element `e : E` in a lattice-ordered abelian group is an element `val : E`
satisfying `0 ≤ val ≤ e` and `val ⊓ (e - val) = 0`. -/
@[ext]
structure UnitComponent {E : Type*} [AddCommGroup E] [Lattice E] (e : E) where
  /-- The underlying element in `E`. -/
  val : E
  /-- Nonnegativity of a component. -/
  nonneg' : 0 ≤ val
  /-- Upper bound by the unit `e`. -/
  le_unit' : val ≤ e
  /-- Disjointness of `val` and `e - val`. -/
  disjoint' : val ⊓ (e - val) = 0

namespace UnitComponent

section Basic

variable {E : Type*} [AddCommGroup E] [Lattice E] {e : E}

/-- Coercion from `UnitComponent e` to `E` returning `p.val`. -/
instance : CoeOut (UnitComponent e) E where
  coe p := p.val

/-- The underlying-value map `UnitComponent.val` is injective. -/
theorem val_injective : Function.Injective (UnitComponent.val (e := e)) :=
  fun _ _ h ↦ UnitComponent.ext h

/-- Equality of `UnitComponent`s reduces to equality of their `.val` fields. -/
@[simp]
theorem val_inj {p q : UnitComponent e} : p.val = q.val ↔ p = q :=
  val_injective.eq_iff

/-- Every component of `e` is nonnegative. -/
theorem nonneg (p : UnitComponent e) : 0 ≤ p.val := p.nonneg'

/-- Every component of `e` is bounded above by `e`. -/
theorem le_unit (p : UnitComponent e) : p.val ≤ e := p.le_unit'

/-- Every component `p` of `e` is disjoint from `e - p`. -/
theorem disjoint (p : UnitComponent e) : p.val ⊓ (e - p.val) = 0 := p.disjoint'

/-- Partial order on `UnitComponent e` induced by the order on `E`. -/
instance instPartialOrder : PartialOrder (UnitComponent e) :=
  PartialOrder.lift UnitComponent.val val_injective

/-- Order comparison of `UnitComponent`s agrees with order comparison of their values in `E`. -/
@[simp]
theorem le_iff_val_le {p q : UnitComponent e} : p ≤ q ↔ p.val ≤ q.val := Iff.rfl

/-- Strict order comparison of `UnitComponent`s agrees with strict order comparison in `E`. -/
@[simp]
theorem lt_iff_val_lt {p q : UnitComponent e} : p < q ↔ p.val < q.val := Iff.rfl

/-- The zero component `0` of any nonnegative element `e ≥ 0`. -/
@[expose] def zero (he : 0 ≤ e) : UnitComponent e where
  val := 0
  nonneg' := le_rfl
  le_unit' := he
  disjoint' := by simp [inf_eq_left.mpr he]

@[simp]
theorem val_zero (he : 0 ≤ e) : (UnitComponent.zero he).val = 0 := rfl

/-- The full component `e` of any nonnegative element `e ≥ 0`. -/
@[expose] def unit (he : 0 ≤ e) : UnitComponent e where
  val := e
  nonneg' := he
  le_unit' := le_rfl
  disjoint' := by simp [inf_eq_right.mpr he]

@[simp]
theorem val_unit (he : 0 ≤ e) : (UnitComponent.unit he).val = e := rfl

end Basic

section Arithmetic

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {e : E}

/-- Complement `e - p` of a unit component `p`. -/
instance instCompl : Compl (UnitComponent e) where
  compl p :=
    { val := e - p.val
      nonneg' := sub_nonneg.mpr p.le_unit'
      le_unit' := sub_le_self e p.nonneg'
      disjoint' := by rw [sub_sub_cancel, inf_comm]; exact p.disjoint' }

@[simp]
theorem val_compl (p : UnitComponent e) : (pᶜ).val = e - p.val := rfl

/-- Binary join `p ⊔ q` of unit components. -/
instance instMax : Max (UnitComponent e) where
  max p q :=
    { val := p.val ⊔ q.val
      nonneg' := le_sup_of_le_left p.nonneg'
      le_unit' := sup_le p.le_unit' q.le_unit'
      disjoint' := by
        have h0 : 0 ≤ p.val ⊔ q.val := le_sup_of_le_left p.nonneg'
        have hle : p.val ⊔ q.val ≤ e := sup_le p.le_unit' q.le_unit'
        refine le_antisymm ?_ (le_inf h0 (sub_nonneg.mpr hle))
        have hadd : p.val ⊔ q.val ≤ p.val + q.val :=
          sup_le (le_add_of_nonneg_right q.nonneg') (le_add_of_nonneg_left p.nonneg')
        calc (p.val ⊔ q.val) ⊓ (e - (p.val ⊔ q.val))
            ≤ (p.val + q.val) ⊓ (e - (p.val ⊔ q.val)) := inf_le_inf_right _ hadd
          _ ≤ p.val ⊓ (e - (p.val ⊔ q.val)) + q.val ⊓ (e - (p.val ⊔ q.val)) :=
              add_inf_le_add_inf p.nonneg' q.nonneg' (sub_nonneg.mpr hle)
          _ ≤ p.val ⊓ (e - p.val) + q.val ⊓ (e - q.val) :=
              add_le_add (inf_le_inf_left _ (sub_le_sub_left le_sup_left e))
                (inf_le_inf_left _ (sub_le_sub_left le_sup_right e))
          _ = 0 := by rw [p.disjoint', q.disjoint', add_zero] }

@[simp]
theorem val_sup (p q : UnitComponent e) : (p ⊔ q).val = p.val ⊔ q.val := rfl

/-- Binary meet `p ⊓ q` of unit components. -/
instance instMin : Min (UnitComponent e) where
  min p q :=
    { val := p.val ⊓ q.val
      nonneg' := le_inf p.nonneg' q.nonneg'
      le_unit' := inf_le_left.trans p.le_unit'
      disjoint' := by
        have h0 : 0 ≤ p.val ⊓ q.val := le_inf p.nonneg' q.nonneg'
        have hle : p.val ⊓ q.val ≤ e := inf_le_left.trans p.le_unit'
        refine le_antisymm ?_ (le_inf h0 (sub_nonneg.mpr hle))
        have hadd : e - (p.val ⊓ q.val) ≤ (e - p.val) + (e - q.val) := by
          rw [sub_inf]
          exact sup_le (le_add_of_nonneg_right (sub_nonneg.mpr q.le_unit'))
            (le_add_of_nonneg_left (sub_nonneg.mpr p.le_unit'))
        calc (p.val ⊓ q.val) ⊓ (e - (p.val ⊓ q.val))
            ≤ (p.val ⊓ q.val) ⊓ ((e - p.val) + (e - q.val)) := inf_le_inf_left _ hadd
          _ ≤ (p.val ⊓ q.val) ⊓ (e - p.val) + (p.val ⊓ q.val) ⊓ (e - q.val) :=
              inf_add_le_add_inf h0 (sub_nonneg.mpr p.le_unit') (sub_nonneg.mpr q.le_unit')
          _ ≤ p.val ⊓ (e - p.val) + q.val ⊓ (e - q.val) :=
              add_le_add (inf_le_inf_right _ inf_le_left) (inf_le_inf_right _ inf_le_right)
          _ = 0 := by rw [p.disjoint', q.disjoint', add_zero] }

@[simp]
theorem val_inf (p q : UnitComponent e) : (p ⊓ q).val = p.val ⊓ q.val := rfl

/-- Relative complement `p \ q = p - (p ⊓ q)` of unit components. -/
instance instSDiff : SDiff (UnitComponent e) where
  sdiff p q :=
    { val := p.val - p.val ⊓ q.val
      nonneg' := sub_nonneg.mpr inf_le_left
      le_unit' := (sub_le_self p.val (le_inf p.nonneg' q.nonneg')).trans p.le_unit'
      disjoint' := by
        have h0 : 0 ≤ p.val - p.val ⊓ q.val := sub_nonneg.mpr inf_le_left
        have hle : p.val - p.val ⊓ q.val ≤ e :=
          (sub_le_self p.val (le_inf p.nonneg' q.nonneg')).trans p.le_unit'
        refine le_antisymm ?_ (le_inf h0 (sub_nonneg.mpr hle))
        have hdec : e - (p.val - p.val ⊓ q.val) = (e - p.val) + (p.val ⊓ q.val) := by
          rw [sub_sub_eq_add_sub, add_sub_right_comm]
        rw [hdec]
        calc (p.val - p.val ⊓ q.val) ⊓ ((e - p.val) + (p.val ⊓ q.val))
            ≤ (p.val - p.val ⊓ q.val) ⊓ (e - p.val) +
                (p.val - p.val ⊓ q.val) ⊓ (p.val ⊓ q.val) :=
              inf_add_le_add_inf h0 (sub_nonneg.mpr p.le_unit') (le_inf p.nonneg' q.nonneg')
          _ ≤ p.val ⊓ (e - p.val) + (e - (p.val ⊓ q.val)) ⊓ (p.val ⊓ q.val) :=
              add_le_add (inf_le_inf_right _ (sub_le_self p.val (le_inf p.nonneg' q.nonneg')))
                (inf_le_inf_right _ (sub_le_sub_right p.le_unit' _))
          _ = 0 := by
              rw [p.disjoint', inf_comm (e - (p.val ⊓ q.val)), ← val_inf p q,
                (p ⊓ q).disjoint', add_zero] }

@[simp]
theorem val_sdiff (p q : UnitComponent e) : (p \ q).val = p.val - p.val ⊓ q.val := rfl

/-- Heyting implication `p ⇨ q = q ⊔ (e - p)` on unit components. -/
instance instHImp : HImp (UnitComponent e) where
  himp p q := q ⊔ pᶜ

@[simp]
theorem val_himp (p q : UnitComponent e) : (p ⇨ q).val = q.val ⊔ (e - p.val) := rfl

/-- Distributive lattice structure on `UnitComponent e` inherited from `E`. -/
instance instDistribLattice : DistribLattice (UnitComponent e) :=
  let _ : DistribLattice E := AddCommGroup.toDistribLattice E
  val_injective.distribLattice UnitComponent.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Every component `p` satisfies `p ⊔ (e - p) = e`. -/
theorem sup_compl_val (p : UnitComponent e) : p.val ⊔ (e - p.val) = e := by
  have h := inf_add_sup p.val (e - p.val)
  rw [p.disjoint', zero_add] at h
  calc p.val ⊔ (e - p.val) = p.val + (e - p.val) := h
    _ = e := add_sub_cancel p.val e

/-- Difference of components coincides with meet with the complement:
`p - (p ⊓ q) = p ⊓ (e - q)`. -/
theorem sdiff_val_eq_inf_compl (p q : UnitComponent e) :
    p.val - p.val ⊓ q.val = p.val ⊓ (e - q.val) := by
  let _ : DistribLattice E := AddCommGroup.toDistribLattice E
  have hsup : p.val = (p.val ⊓ q.val) ⊔ (p.val ⊓ (e - q.val)) := by
    rw [← inf_sup_left, sup_compl_val q, inf_eq_left.mpr p.le_unit']
  have hinf : (p.val ⊓ q.val) ⊓ (p.val ⊓ (e - q.val)) = 0 := by
    have h0 : 0 ≤ (p.val ⊓ q.val) ⊓ (p.val ⊓ (e - q.val)) :=
      le_inf (le_inf p.nonneg' q.nonneg') (le_inf p.nonneg' (sub_nonneg.mpr q.le_unit'))
    refine le_antisymm ?_ h0
    calc (p.val ⊓ q.val) ⊓ (p.val ⊓ (e - q.val))
        ≤ q.val ⊓ (e - q.val) := inf_le_inf inf_le_right inf_le_right
      _ = 0 := q.disjoint'
  have hsum := inf_add_sup (p.val ⊓ q.val) (p.val ⊓ (e - q.val))
  rw [hinf, zero_add, ← hsup] at hsum
  exact (eq_sub_of_add_eq' hsum.symm).symm

end Arithmetic

section BooleanAlgebraInstance

section BotTop

variable {E : Type*} [AddCommGroup E] [Lattice E] {e : E} [IsWeakUnit e]

/-- The bottom component `⊥ = 0` of a weak unit `e`. -/
instance instBot : Bot (UnitComponent e) where
  bot := UnitComponent.zero (IsWeakUnit.nonneg (e := e))

/-- The top component `⊤ = e` of a weak unit `e`. -/
instance instTop : Top (UnitComponent e) where
  top := UnitComponent.unit (IsWeakUnit.nonneg (e := e))

/-- The value in `E` of the bottom component `⊥` is `0`. -/
@[simp]
theorem val_bot : (⊥ : UnitComponent e).val = 0 := rfl

/-- The value in `E` of the top component `⊤` is `e`. -/
@[simp]
theorem val_top : (⊤ : UnitComponent e).val = e := rfl

end BotTop

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {e : E} [IsWeakUnit e]

/-- The components of a weak unit `e` form a `BooleanAlgebra`. -/
instance instBooleanAlgebra : BooleanAlgebra (UnitComponent e) where
  __ := instDistribLattice
  __ := instCompl
  __ := instSDiff
  __ := instHImp
  __ := instTop
  __ := instBot
  inf_compl_le_bot p := by rw [le_iff_val_le, val_inf, val_compl, val_bot, p.disjoint']
  top_le_sup_compl p := by rw [le_iff_val_le, val_top, val_sup, val_compl, sup_compl_val p]
  le_top p := p.le_unit'
  bot_le p := p.nonneg'
  sdiff_eq p q := UnitComponent.ext (sdiff_val_eq_inf_compl p q)
  himp_eq _ _ := UnitComponent.ext rfl

end BooleanAlgebraInstance

section CompleteArithmetic

variable {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  {e : E}

/-- Arbitrary supremum of unit components when `0 ≤ e` (returning `0` on `∅` and the LUB of
`UnitComponent.val '' S` otherwise). -/
noncomputable def sSupOfNonneg (he : 0 ≤ e) (S : Set (UnitComponent e)) : UnitComponent e where
  val := sSup (insert (0 : E) (UnitComponent.val '' S))
  nonneg' := by
    refine le_csSup ⟨e, ?_⟩ (Set.mem_insert 0 _)
    rintro _ (rfl | ⟨p, _, rfl⟩)
    · exact he
    · exact p.le_unit'
  le_unit' := by
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro _ (rfl | ⟨p, _, rfl⟩)
    · exact he
    · exact p.le_unit'
  disjoint' := by
    let T : Set E := insert (0 : E) (UnitComponent.val '' S)
    have hTne : T.Nonempty := Set.insert_nonempty 0 _
    have hTbdd : BddAbove T := ⟨e, by
      rintro _ (rfl | ⟨p, _, rfl⟩)
      · exact he
      · exact p.le_unit'⟩
    have hs0 : 0 ≤ sSup T := le_csSup hTbdd (Set.mem_insert 0 _)
    have hse : sSup T ≤ e := csSup_le hTne fun x hx ↦ by
      rcases hx with rfl | ⟨p, _, rfl⟩
      · exact he
      · exact p.le_unit'
    refine le_antisymm ?_ (le_inf hs0 (sub_nonneg.mpr hse))
    rw [csSup_inf_eq hTne hTbdd]
    refine csSup_le (hTne.image _) ?_
    rintro _ ⟨x, rfl | ⟨p, hp, rfl⟩, rfl⟩
    · exact inf_le_left
    · have hle : p.val ≤ sSup T := le_csSup hTbdd (Set.mem_insert_of_mem 0 ⟨p, hp, rfl⟩)
      exact (inf_le_inf_left p.val (sub_le_sub_left hle e)).trans_eq p.disjoint'

/-- Arbitrary infimum of unit components when `0 ≤ e` (returning `e` on `∅` and the GLB of
`UnitComponent.val '' S` otherwise). -/
noncomputable def sInfOfNonneg (he : 0 ≤ e) (S : Set (UnitComponent e)) : UnitComponent e where
  val := sInf (insert e (UnitComponent.val '' S))
  nonneg' := by
    refine le_csInf (Set.insert_nonempty e _) ?_
    rintro _ (rfl | ⟨p, _, rfl⟩)
    · exact he
    · exact p.nonneg'
  le_unit' := by
    refine csInf_le ⟨0, ?_⟩ (Set.mem_insert e _)
    rintro _ (rfl | ⟨p, _, rfl⟩)
    · exact he
    · exact p.nonneg'
  disjoint' := by
    let T : Set E := insert e (UnitComponent.val '' S)
    have hTne : T.Nonempty := Set.insert_nonempty e _
    have hTbdd : BddBelow T := ⟨0, by
      rintro _ (rfl | ⟨p, _, rfl⟩)
      · exact he
      · exact p.nonneg'⟩
    have ht0 : 0 ≤ sInf T := le_csInf hTne fun x hx ↦ by
      rcases hx with rfl | ⟨p, _, rfl⟩
      · exact he
      · exact p.nonneg'
    have hte : sInf T ≤ e := csInf_le hTbdd (Set.mem_insert e _)
    have hsub : e - sInf T = sSup ((e - ·) '' T) := by
      symm
      refine IsLUB.csSup_eq ?_ (hTne.image (e - ·))
      refine ⟨?_, fun w hw ↦ ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact sub_le_sub_left (csInf_le hTbdd hx) e
      · exact sub_le_comm.mp (le_csInf hTne fun x hx ↦ sub_le_comm.mp (hw ⟨x, hx, rfl⟩))
    have hsub_bdd : BddAbove ((e - ·) '' T) := ⟨e, by
      rintro _ ⟨x, rfl | ⟨p, _, rfl⟩, rfl⟩
      · simp [he]
      · exact sub_le_self e p.nonneg'⟩
    refine le_antisymm ?_ (le_inf ht0 (sub_nonneg.mpr hte))
    rw [hsub, inf_csSup_eq (hTne.image _) hsub_bdd (sInf T)]
    refine csSup_le ((hTne.image _).image _) ?_
    rintro _ ⟨_, ⟨x, rfl | ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    · dsimp only
      rw [sub_self]
      exact inf_le_right
    · have hle : sInf T ≤ p.val := csInf_le hTbdd (Set.mem_insert_of_mem e ⟨p, hp, rfl⟩)
      exact (inf_le_inf_right (e - p.val) hle).trans_eq p.disjoint'

/-- Value of `sSupOfNonneg` on a nonempty set of components. -/
theorem val_sSupOfNonneg_of_nonempty (he : 0 ≤ e) {S : Set (UnitComponent e)} (hS : S.Nonempty) :
    (sSupOfNonneg he S).val = sSup (UnitComponent.val '' S) := by
  change sSup (insert (0 : E) (UnitComponent.val '' S)) = sSup (UnitComponent.val '' S)
  have hbdd : BddAbove (UnitComponent.val '' S) := ⟨e, by rintro _ ⟨p, _, rfl⟩; exact p.le_unit'⟩
  rw [csSup_insert hbdd (hS.image _)]
  obtain ⟨p, hp⟩ := hS
  exact sup_eq_right.mpr (p.nonneg'.trans (le_csSup hbdd ⟨p, hp, rfl⟩))

/-- Value of `sInfOfNonneg` on a nonempty set of components. -/
theorem val_sInfOfNonneg_of_nonempty (he : 0 ≤ e) {S : Set (UnitComponent e)} (hS : S.Nonempty) :
    (sInfOfNonneg he S).val = sInf (UnitComponent.val '' S) := by
  change sInf (insert e (UnitComponent.val '' S)) = sInf (UnitComponent.val '' S)
  have hbdd : BddBelow (UnitComponent.val '' S) := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact p.nonneg'⟩
  rw [csInf_insert hbdd (hS.image _)]
  obtain ⟨p, hp⟩ := hS
  exact inf_eq_right.mpr ((csInf_le hbdd ⟨p, hp, rfl⟩).trans p.le_unit')

end CompleteArithmetic

section CompleteBooleanAlgebraInstance

variable {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  {e : E} [IsWeakUnit e]

/-- Supremum operation on `UnitComponent e`. -/
noncomputable instance instSupSet : SupSet (UnitComponent e) where
  sSup := UnitComponent.sSupOfNonneg (IsWeakUnit.nonneg (e := e))

/-- Infimum operation on `UnitComponent e`. -/
noncomputable instance instInfSet : InfSet (UnitComponent e) where
  sInf := UnitComponent.sInfOfNonneg (IsWeakUnit.nonneg (e := e))

private lemma val_sSup_eq_insert (S : Set (UnitComponent e)) :
    (sSup S).val = sSup (insert (0 : E) (UnitComponent.val '' S)) := rfl

private lemma val_sInf_eq_insert (S : Set (UnitComponent e)) :
    (sInf S).val = sInf (insert e (UnitComponent.val '' S)) := rfl

omit [IsOrderedAddMonoid E] [IsWeakUnit e] in
private lemma bddAbove_val_image (S : Set (UnitComponent e)) :
    BddAbove (UnitComponent.val '' S) :=
  ⟨e, by rintro _ ⟨p, _, rfl⟩; exact p.le_unit'⟩

omit [IsOrderedAddMonoid E] [IsWeakUnit e] in
private lemma bddBelow_val_image (S : Set (UnitComponent e)) :
    BddBelow (UnitComponent.val '' S) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact p.nonneg'⟩

/-- The components of a weak unit `e` in a Dedekind-complete Riesz space form a
`CompleteBooleanAlgebra`. -/
noncomputable instance instCompleteBooleanAlgebra :
    CompleteBooleanAlgebra (UnitComponent e) where
  __ := instBooleanAlgebra
  __ := instSupSet
  __ := instInfSet
  isLUB_sSup S := by
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rw [le_iff_val_le, val_sSup_eq_insert]
      exact le_csSup ((bddAbove_val_image S).insert 0) (Set.mem_insert_of_mem 0 ⟨p, hp, rfl⟩)
    · rw [le_iff_val_le, val_sSup_eq_insert]
      refine csSup_le (Set.insert_nonempty 0 _) ?_
      rintro _ (rfl | ⟨p, hp, rfl⟩)
      · exact q.nonneg'
      · exact hq hp
  isGLB_sInf S := by
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rw [le_iff_val_le, val_sInf_eq_insert]
      exact csInf_le ((bddBelow_val_image S).insert e) (Set.mem_insert_of_mem e ⟨p, hp, rfl⟩)
    · rw [le_iff_val_le, val_sInf_eq_insert]
      refine le_csInf (Set.insert_nonempty e _) ?_
      rintro _ (rfl | ⟨p, hp, rfl⟩)
      · exact q.le_unit'
      · exact hq hp

/-- The value in `E` of the supremum of a nonempty set of unit components is the supremum of
their values in `E`. -/
@[simp]
theorem val_sSup {S : Set (UnitComponent e)} (hS : S.Nonempty) :
    (sSup S).val = sSup (UnitComponent.val '' S) := by
  rw [val_sSup_eq_insert, csSup_insert (bddAbove_val_image S) (hS.image _)]
  obtain ⟨p, hp⟩ := hS
  exact sup_eq_right.mpr
    (p.nonneg'.trans (le_csSup (bddAbove_val_image S) ⟨p, hp, rfl⟩))

/-- The value in `E` of the infimum of a nonempty set of unit components is the infimum of their
values in `E`. -/
@[simp]
theorem val_sInf {S : Set (UnitComponent e)} (hS : S.Nonempty) :
    (sInf S).val = sInf (UnitComponent.val '' S) := by
  rw [val_sInf_eq_insert, csInf_insert (bddBelow_val_image S) (hS.image _)]
  obtain ⟨p, hp⟩ := hS
  exact inf_eq_right.mpr
    ((csInf_le (bddBelow_val_image S) ⟨p, hp, rfl⟩).trans p.le_unit')

/-- The value in `E` of an indexed supremum over a nonempty index type of unit components equals
the indexed supremum of their values in `E`. -/
@[simp]
theorem val_iSup {ι : Sort*} [Nonempty ι] (f : ι → UnitComponent e) :
    (⨆ i, f i).val = ⨆ i, (f i).val := by
  rw [iSup, val_sSup (Set.range_nonempty f), iSup, ← Set.range_comp]
  rfl

/-- The value in `E` of an indexed infimum over a nonempty index type of unit components equals
the indexed infimum of their values in `E`. -/
@[simp]
theorem val_iInf {ι : Sort*} [Nonempty ι] (f : ι → UnitComponent e) :
    (⨅ i, f i).val = ⨅ i, (f i).val := by
  rw [iInf, val_sInf (Set.range_nonempty f), iInf, ← Set.range_comp]
  rfl

end CompleteBooleanAlgebraInstance

end UnitComponent

end UnitComponents

/-! ### Section 4: Order Ideals, Regular Sublattices, and Order Density -/

section OrderIdeals

/-- An *order ideal* (solid linear subspace) of a real vector lattice `E` is a `Submodule ℝ E`
that is solid: whenever `|x| ≤ |y|` and `y ∈ I`, we have `x ∈ I`. -/
structure OrderIdeal (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E] extends
    Submodule ℝ E where
  /-- Solidness: `|x| ≤ |y|` and `y ∈ carrier` imply `x ∈ carrier`. -/
  solid' : ∀ ⦃x y : E⦄, |x| ≤ |y| → y ∈ carrier → x ∈ carrier

namespace OrderIdeal

section Basic

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- `SetLike` instance for `OrderIdeal E`. -/
instance : SetLike (OrderIdeal E) E where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `OrderIdeal E`. -/
instance : PartialOrder (OrderIdeal E) := .ofSetLike (OrderIdeal E)

/-- Additive subgroup membership closure for `OrderIdeal E`. -/
instance : AddSubgroupClass (OrderIdeal E) E where
  zero_mem I := I.zero_mem'
  add_mem {I} := I.add_mem'
  neg_mem {I} _ hx := by
    have h := I.smul_mem' (-1) hx
    rwa [neg_one_smul] at h

/-- Real scalar-multiplication closure for `OrderIdeal E`. -/
instance : SMulMemClass (OrderIdeal E) ℝ E where
  smul_mem {I} r _ hx := I.smul_mem' r hx

@[ext]
theorem ext {I J : OrderIdeal E} (h : ∀ x : E, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

theorem mem_carrier {I : OrderIdeal E} {x : E} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

@[simp]
theorem mem_mk {S : Submodule ℝ E} (hsolid) {x : E} :
    x ∈ (⟨S, hsolid⟩ : OrderIdeal E) ↔ x ∈ S := Iff.rfl

@[simp]
theorem coe_mk {S : Submodule ℝ E} (hsolid) :
    ((⟨S, hsolid⟩ : OrderIdeal E) : Set E) = S := rfl

@[simp]
theorem mem_toSubmodule {I : OrderIdeal E} {x : E} : x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

@[simp]
theorem coe_toSubmodule (I : OrderIdeal E) : (I.toSubmodule : Set E) = I := rfl

/-- The underlying-submodule map `OrderIdeal.toSubmodule` is injective. -/
theorem toSubmodule_injective : Function.Injective (OrderIdeal.toSubmodule (E := E)) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (fun S : Submodule ℝ E ↦ (S : Set E)) h)

@[simp]
theorem toSubmodule_inj {I J : OrderIdeal E} : I.toSubmodule = J.toSubmodule ↔ I = J :=
  toSubmodule_injective.eq_iff

/-- Inclusion of order ideals agrees with inclusion of their underlying submodules. -/
theorem le_iff_toSubmodule_le {I J : OrderIdeal E} : I ≤ J ↔ I.toSubmodule ≤ J.toSubmodule :=
  Iff.rfl

/-- Solidness membership rule for an order ideal. -/
theorem mem_of_abs_le (I : OrderIdeal E) {x y : E} (hxy : |x| ≤ |y|) (hy : y ∈ I) : x ∈ I :=
  I.solid' hxy hy

/-- The top order ideal `⊤ = univ`. -/
instance instTop : Top (OrderIdeal E) where
  top :=
    { toSubmodule := ⊤
      solid' := fun _ _ _ _ ↦ trivial }

/-- Binary intersection `I ⊓ J` of order ideals. -/
instance instMin : Min (OrderIdeal E) where
  min I J :=
    { toSubmodule := I.toSubmodule ⊓ J.toSubmodule
      solid' := fun _ _ hxy ⟨hyI, hyJ⟩ ↦ ⟨I.mem_of_abs_le hxy hyI, J.mem_of_abs_le hxy hyJ⟩ }

/-- Arbitrary intersection `sInf S` of order ideals. -/
instance instInfSet : InfSet (OrderIdeal E) where
  sInf S :=
    { toSubmodule := sInf (OrderIdeal.toSubmodule '' S)
      solid' := fun _ _ hxy hy ↦ Submodule.mem_sInf.mpr fun _ ⟨I, hI, hIeq⟩ ↦
        hIeq ▸ I.mem_of_abs_le hxy (Submodule.mem_sInf.mp hy I.toSubmodule ⟨I, hI, rfl⟩) }

@[simp]
theorem mem_top {x : E} : x ∈ (⊤ : OrderIdeal E) := trivial

@[simp]
theorem mem_inf {I J : OrderIdeal E} {x : E} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp]
theorem mem_sInf {S : Set (OrderIdeal E)} {x : E} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  change x ∈ sInf (OrderIdeal.toSubmodule '' S) ↔ _
  simp [Submodule.mem_sInf]

@[simp, norm_cast]
theorem coe_top : ((⊤ : OrderIdeal E) : Set E) = Set.univ := rfl

@[simp, norm_cast]
theorem coe_inf' (I J : OrderIdeal E) : ((I ⊓ J : OrderIdeal E) : Set E) = (I : Set E) ∩ J :=
  rfl

@[simp, norm_cast]
theorem coe_sInf' (S : Set (OrderIdeal E)) :
    ((sInf S : OrderIdeal E) : Set E) = ⋂ I ∈ S, (I : Set E) := by
  ext x
  simp

@[simp]
theorem mem_iInf {ι : Sort*} {f : ι → OrderIdeal E} {x : E} : x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by
  simp [iInf]

@[simp, norm_cast]
theorem coe_iInf' {ι : Sort*} (f : ι → OrderIdeal E) :
    ((⨅ i, f i : OrderIdeal E) : Set E) = ⋂ i, (f i : Set E) := by
  ext x
  simp

@[simp]
theorem toSubmodule_top : (⊤ : OrderIdeal E).toSubmodule = ⊤ := rfl

@[simp]
theorem toSubmodule_inf (I J : OrderIdeal E) :
    (I ⊓ J).toSubmodule = I.toSubmodule ⊓ J.toSubmodule := rfl

@[simp]
theorem toSubmodule_sInf (S : Set (OrderIdeal E)) :
    (sInf S).toSubmodule = sInf (OrderIdeal.toSubmodule '' S) := rfl

/-- Greatest-lower-bound property for `sInf` of order ideals. -/
protected theorem isGLB_sInf {S : Set (OrderIdeal E)} : IsGLB S (sInf S) :=
  ⟨fun _ hI _ hx ↦ mem_sInf.mp hx _ hI, fun _ hLb _ hx ↦ mem_sInf.mpr fun _ hI ↦ hLb hI hx⟩

end Basic

section LatticeIdealAPI

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- An order ideal is closed under `|·|`. -/
theorem abs_mem (I : OrderIdeal E) {x : E} (hx : x ∈ I) : |x| ∈ I :=
  I.mem_of_abs_le (by rw [abs_abs]) hx

/-- An element belongs to an order ideal if and only if its modulus does. -/
@[simp]
theorem abs_mem_iff (I : OrderIdeal E) {x : E} : |x| ∈ I ↔ x ∈ I :=
  ⟨fun hx ↦ I.mem_of_abs_le (by rw [abs_abs]) hx, I.abs_mem⟩

/-- An order ideal is downward closed on nonnegative elements: `0 ≤ x ≤ y` and `y ∈ I` imply
`x ∈ I`. -/
theorem mem_of_nonneg_le (I : OrderIdeal E) {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ I) :
    x ∈ I :=
  I.mem_of_abs_le ((abs_of_nonneg hx).trans_le (hxy.trans (le_abs_self y))) hy

/-- Every order ideal is closed under positive parts. -/
theorem posPart_mem (I : OrderIdeal E) {x : E} (hx : x ∈ I) : x⁺ ∈ I :=
  I.mem_of_nonneg_le (posPart_nonneg x) (sup_le (le_abs_self x) (abs_nonneg x)) (I.abs_mem hx)

/-- Every order ideal is closed under negative parts. -/
theorem negPart_mem (I : OrderIdeal E) {x : E} (hx : x ∈ I) : x⁻ ∈ I :=
  I.mem_of_nonneg_le (negPart_nonneg x) (sup_le (neg_le_abs x) (abs_nonneg x)) (I.abs_mem hx)

/-- Every order ideal is closed under binary suprema. -/
theorem sup_mem (I : OrderIdeal E) {x y : E} (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I := by
  rw [sup_eq_add_posPart_sub]
  exact add_mem hy (I.posPart_mem (sub_mem hx hy))

/-- Every order ideal is closed under binary infima. -/
theorem inf_mem (I : OrderIdeal E) {x y : E} (hx : x ∈ I) (hy : y ∈ I) : x ⊓ y ∈ I := by
  have h : -((-x) ⊔ (-y)) ∈ I := neg_mem (I.sup_mem (neg_mem hx) (neg_mem hy))
  rwa [← neg_inf, neg_neg] at h

/-- Every order ideal is order-convex (`OrdConnected`): `a ≤ x ≤ b` with `a, b ∈ I` implies
`x ∈ I`. -/
theorem mem_of_le_of_le (I : OrderIdeal E) {a x b : E} (hax : a ≤ x) (hxb : x ≤ b)
    (ha : a ∈ I) (hb : b ∈ I) : x ∈ I := by
  have h0 : 0 ≤ x - a := sub_nonneg.mpr hax
  have hle : x - a ≤ b - a := sub_le_sub_right hxb a
  have hmem : x - a ∈ I := I.mem_of_nonneg_le h0 hle (sub_mem hb ha)
  simpa using add_mem ha hmem

/-- Every order ideal is `Set.OrdConnected`. -/
theorem ordConnected (I : OrderIdeal E) : (I : Set E).OrdConnected :=
  ⟨fun _ ha _ hb _ hx ↦ I.mem_of_le_of_le hx.1 hx.2 ha hb⟩

/-! #### Complete Lattice Structure on `OrderIdeal E` -/

/-- The bottom order ideal `⊥ = {0}`. -/
instance instBot : Bot (OrderIdeal E) where
  bot :=
    { toSubmodule := ⊥
      solid' := fun x y hxy hy ↦ by
        change y ∈ (⊥ : Submodule ℝ E) at hy
        rw [(Submodule.mem_bot ℝ).mp hy, abs_zero] at hxy
        have hx0 : x = 0 := le_antisymm ((le_abs_self x).trans hxy)
          (neg_nonpos.mp ((neg_le_abs x).trans hxy))
        change x ∈ (⊥ : Submodule ℝ E)
        rwa [Submodule.mem_bot ℝ] }

/-- Complete lattice structure on `OrderIdeal E` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (OrderIdeal E) where
  __ := instTop
  __ := instBot
  __ := instInfSet
  sup I J := instInfSet.sInf {K : OrderIdeal E | I ≤ K ∧ J ≤ K}
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ ⟨hI, _⟩ ↦ hI hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ ⟨_, hJ⟩ ↦ hJ hx
  sup_le _ _ _ hIK hJK _ hx := mem_sInf.mp hx _ ⟨hIK, hJK⟩
  inf := instMin.min
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ hI hJ _ hx := ⟨hI hx, hJ hx⟩
  le_top _ _ _ := trivial
  bot_le I x hx := by
    change x ∈ (⊥ : Submodule ℝ E) at hx
    rw [(Submodule.mem_bot ℝ).mp hx]
    exact zero_mem I
  sSup S := instInfSet.sInf {K : OrderIdeal E | ∀ I ∈ S, I ≤ K}
  isLUB_sSup _ := isGLB_upperBounds.mp OrderIdeal.isGLB_sInf
  isGLB_sInf _ := OrderIdeal.isGLB_sInf

@[simp]
theorem mem_bot {x : E} : x ∈ (⊥ : OrderIdeal E) ↔ x = 0 := Submodule.mem_bot ℝ

@[simp, norm_cast]
theorem coe_bot : ((⊥ : OrderIdeal E) : Set E) = {0} := rfl

@[simp]
theorem toSubmodule_bot : (⊥ : OrderIdeal E).toSubmodule = ⊥ := rfl

/-! #### Ordered Lattice Structure on `(I : OrderIdeal E)` -/

/-- Binary join on elements of an order ideal `I`. -/
instance instMaxElem (I : OrderIdeal E) : Max I where
  max a b := ⟨a.1 ⊔ b.1, I.sup_mem a.2 b.2⟩

/-- Binary meet on elements of an order ideal `I`. -/
instance instMinElem (I : OrderIdeal E) : Min I where
  min a b := ⟨a.1 ⊓ b.1, I.inf_mem a.2 b.2⟩

@[simp, norm_cast]
theorem coe_sup {I : OrderIdeal E} (a b : I) : ((a ⊔ b : I) : E) = (a : E) ⊔ (b : E) := rfl

@[simp, norm_cast]
theorem coe_inf {I : OrderIdeal E} (a b : I) : ((a ⊓ b : I) : E) = (a : E) ⊓ (b : E) := rfl

/-- Every order ideal `I` inherits a `Lattice` structure from `E`. -/
instance instLattice (I : OrderIdeal E) : Lattice I :=
  Subtype.coe_injective.lattice Subtype.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Every order ideal `I` inherits an `IsOrderedAddMonoid` structure from `E`. -/
instance instIsOrderedAddMonoid (I : OrderIdeal E) : IsOrderedAddMonoid I :=
  Function.Injective.isOrderedAddMonoid Subtype.val (fun _ _ ↦ rfl) .rfl

/-- Every order ideal `I` inherits `PosSMulMono ℝ` from `E`. -/
instance instPosSMulMono [PosSMulMono ℝ E] (I : OrderIdeal E) : PosSMulMono ℝ I :=
  PosSMulMono.lift Subtype.val .rfl (fun _ _ ↦ rfl)

end LatticeIdealAPI

section DedekindCompleteIdeal

variable {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E]

/-- An order ideal contains the supremum in `E` of any nonempty subset bounded above inside `I`. -/
theorem sSup_val_mem_of_bddAbove (I : OrderIdeal E) {S : Set I} (hS : S.Nonempty)
    (hb : BddAbove S) : sSup (Subtype.val '' S) ∈ I := by
  have ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hb
  have hbddE : BddAbove (Subtype.val '' S) :=
    ⟨b.1, by rintro _ ⟨x, hx, rfl⟩; exact hb hx⟩
  have hlo : (a : E) ≤ sSup (Subtype.val '' S) := le_csSup hbddE ⟨a, ha, rfl⟩
  have hhi : sSup (Subtype.val '' S) ≤ (b : E) :=
    csSup_le (Set.Nonempty.image Subtype.val hS) (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)
  exact I.mem_of_le_of_le hlo hhi a.2 b.2

/-- An order ideal contains the infimum in `E` of any nonempty subset bounded below inside `I`. -/
theorem sInf_val_mem_of_bddBelow (I : OrderIdeal E) {S : Set I} (hS : S.Nonempty)
    (hb : BddBelow S) : sInf (Subtype.val '' S) ∈ I := by
  have ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hb
  have hbddE : BddBelow (Subtype.val '' S) :=
    ⟨b.1, by rintro _ ⟨x, hx, rfl⟩; exact hb hx⟩
  have hlo : (b : E) ≤ sInf (Subtype.val '' S) :=
    le_csInf (Set.Nonempty.image Subtype.val hS) (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)
  have hhi : sInf (Subtype.val '' S) ≤ (a : E) := csInf_le hbddE ⟨a, ha, rfl⟩
  exact I.mem_of_le_of_le hlo hhi b.2 a.2

/-- Conditional supremum operation on an order ideal `I`. -/
noncomputable instance instSupSetElem (I : OrderIdeal E) : SupSet I where
  sSup S := by
    classical
    exact if h : S.Nonempty ∧ BddAbove S then
      ⟨sSup (Subtype.val '' S), sSup_val_mem_of_bddAbove I h.1 h.2⟩
    else 0

/-- Conditional infimum operation on an order ideal `I`. -/
noncomputable instance instInfSetElem (I : OrderIdeal E) : InfSet I where
  sInf S := by
    classical
    exact if h : S.Nonempty ∧ BddBelow S then
      ⟨sInf (Subtype.val '' S), sInf_val_mem_of_bddBelow I h.1 h.2⟩
    else 0

/-- Coercion of `sSup S` on an order ideal `I` of a Dedekind-complete Riesz space, for `S` nonempty
and bounded above in `I`. -/
@[simp, norm_cast]
theorem coe_sSup {I : OrderIdeal E} {S : Set I} (hS : S.Nonempty) (hb : BddAbove S) :
    ((sSup S : I) : E) = sSup (Subtype.val '' S) := by
  classical
  dsimp [sSup]
  simp [hS, hb]

/-- Coercion of `sInf S` on an order ideal `I` of a Dedekind-complete Riesz space, for `S` nonempty
and bounded below in `I`. -/
@[simp, norm_cast]
theorem coe_sInf {I : OrderIdeal E} {S : Set I} (hS : S.Nonempty) (hb : BddBelow S) :
    ((sInf S : I) : E) = sInf (Subtype.val '' S) := by
  classical
  dsimp [sInf]
  simp [hS, hb]

/-- Every order ideal `I` of a Dedekind-complete Riesz space `E` is itself a
`ConditionallyCompleteLattice`. -/
noncomputable instance instConditionallyCompleteLattice (I : OrderIdeal E) :
    ConditionallyCompleteLattice I where
  __ := instLattice I
  __ := instSupSetElem I
  __ := instInfSetElem I
  isLUB_csSup S hS hb := by
    obtain ⟨b, hb'⟩ := hb
    have hbddE : BddAbove (Subtype.val '' S) := ⟨b.1, by rintro _ ⟨x, hx, rfl⟩; exact hb' hx⟩
    have hlub := isLUB_csSup (Set.Nonempty.image Subtype.val hS) hbddE
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · change (x : E) ≤ ((sSup S : I) : E)
      rw [coe_sSup hS ⟨b, hb'⟩]
      exact hlub.1 ⟨x, hx, rfl⟩
    · change ((sSup S : I) : E) ≤ (y : E)
      rw [coe_sSup hS ⟨b, hb'⟩]
      exact hlub.2 (by rintro _ ⟨x, hx, rfl⟩; exact hy hx)
  isGLB_csInf S hS hb := by
    obtain ⟨b, hb'⟩ := hb
    have hbddE : BddBelow (Subtype.val '' S) := ⟨b.1, by rintro _ ⟨x, hx, rfl⟩; exact hb' hx⟩
    have hglb := isGLB_csInf (Set.Nonempty.image Subtype.val hS) hbddE
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · change ((sInf S : I) : E) ≤ (x : E)
      rw [coe_sInf hS ⟨b, hb'⟩]
      exact hglb.1 ⟨x, hx, rfl⟩
    · change (y : E) ≤ ((sInf S : I) : E)
      rw [coe_sInf hS ⟨b, hb'⟩]
      exact hglb.2 (by rintro _ ⟨x, hx, rfl⟩; exact hy hx)

/-- Coercion of `⨆ i, f i` on an order ideal `I` of a Dedekind-complete Riesz space, for a nonempty
bounded-above family `f : ι → I`. -/
@[simp, norm_cast]
theorem coe_iSup {I : OrderIdeal E} {ι : Sort*} [Nonempty ι] {f : ι → I}
    (hf : BddAbove (Set.range f)) : ((⨆ i, f i : I) : E) = ⨆ i, (f i : E) := by
  rw [iSup, coe_sSup (Set.range_nonempty f) hf, iSup, ← Set.range_comp]
  rfl

/-- Coercion of `⨅ i, f i` on an order ideal `I` of a Dedekind-complete Riesz space, for a nonempty
bounded-below family `f : ι → I`. -/
@[simp, norm_cast]
theorem coe_iInf {I : OrderIdeal E} {ι : Sort*} [Nonempty ι] {f : ι → I}
    (hf : BddBelow (Set.range f)) : ((⨅ i, f i : I) : E) = ⨅ i, (f i : E) := by
  rw [iInf, coe_sInf (Set.range_nonempty f) hf, iInf, ← Set.range_comp]
  rfl

end DedekindCompleteIdeal

end OrderIdeal

section OrderDenseAndRegular

/-- A subset `S : Set E` is *order dense* in `E` if every strictly positive element `0 < x`
dominates a strictly positive element `y ∈ S` (`0 < y ≤ x`). -/
@[expose] def IsOrderDense {E : Type*} [Zero E] [LT E] [LE E] (S : Set E) : Prop :=
  ∀ x : E, 0 < x → ∃ y ∈ S, 0 < y ∧ y ≤ x

/-- Definitional unfolding of `IsOrderDense`. -/
theorem isOrderDense_def {E : Type*} [Zero E] [LT E] [LE E] (S : Set E) :
    IsOrderDense S = ∀ x : E, 0 < x → ∃ y ∈ S, 0 < y ∧ y ≤ x := rfl

@[grind =]
theorem isOrderDense_iff {E : Type*} [Zero E] [LT E] [LE E] (S : Set E) :
    IsOrderDense S ↔ ∀ x : E, 0 < x → ∃ y ∈ S, 0 < y ∧ y ≤ x := Iff.rfl

/-- Order density is upward hereditary under set inclusion. -/
theorem IsOrderDense.mono {E : Type*} [Zero E] [LT E] [LE E] {S T : Set E}
    (hS : IsOrderDense S) (hST : S ⊆ T) : IsOrderDense T := fun x hx ↦
  let ⟨y, hyS, hy0, hyx⟩ := hS x hx
  ⟨y, hST hyS, hy0, hyx⟩

/-- The full ambient space `Set.univ` is order dense in itself. -/
theorem isOrderDense_univ {E : Type*} [Zero E] [Preorder E] :
    IsOrderDense (Set.univ : Set E) := fun x hx ↦ ⟨x, Set.mem_univ x, hx, le_rfl⟩

/-- A subset `S : Set E` of a lattice is a *regular sublattice* if it is closed under binary
`⊔` and `⊓`, and every nonempty subset `A ⊆ S` having a relative LUB (resp. GLB) `x ∈ S` within
`S` also has `IsLUB A x` (resp. `IsGLB A x`) in the ambient space `E`. -/
@[expose] def IsRegularSublattice {E : Type*} [Lattice E] (S : Set E) : Prop :=
  (∀ ⦃a b : E⦄, a ∈ S → b ∈ S → a ⊔ b ∈ S) ∧
  (∀ ⦃a b : E⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S) ∧
  (∀ ⦃A : Set E⦄ ⦃x : E⦄, A.Nonempty → A ⊆ S → x ∈ S →
    (∀ a ∈ A, a ≤ x) → (∀ y ∈ S, (∀ a ∈ A, a ≤ y) → x ≤ y) → IsLUB A x) ∧
  (∀ ⦃A : Set E⦄ ⦃x : E⦄, A.Nonempty → A ⊆ S → x ∈ S →
    (∀ a ∈ A, x ≤ a) → (∀ y ∈ S, (∀ a ∈ A, y ≤ a) → y ≤ x) → IsGLB A x)

/-- Definitional unfolding of `IsRegularSublattice`. -/
theorem isRegularSublattice_def {E : Type*} [Lattice E] (S : Set E) :
    IsRegularSublattice S =
      ((∀ ⦃a b : E⦄, a ∈ S → b ∈ S → a ⊔ b ∈ S) ∧
       (∀ ⦃a b : E⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S) ∧
       (∀ ⦃A : Set E⦄ ⦃x : E⦄, A.Nonempty → A ⊆ S → x ∈ S →
         (∀ a ∈ A, a ≤ x) → (∀ y ∈ S, (∀ a ∈ A, a ≤ y) → x ≤ y) → IsLUB A x) ∧
       (∀ ⦃A : Set E⦄ ⦃x : E⦄, A.Nonempty → A ⊆ S → x ∈ S →
         (∀ a ∈ A, x ≤ a) → (∀ y ∈ S, (∀ a ∈ A, y ≤ a) → y ≤ x) → IsGLB A x)) := rfl

@[grind =]
theorem isRegularSublattice_iff {E : Type*} [Lattice E] (S : Set E) :
    IsRegularSublattice S ↔
      (∀ ⦃a b : E⦄, a ∈ S → b ∈ S → a ⊔ b ∈ S) ∧
      (∀ ⦃a b : E⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S) ∧
      (∀ ⦃A : Set E⦄ ⦃x : E⦄, A.Nonempty → A ⊆ S → x ∈ S →
        (∀ a ∈ A, a ≤ x) → (∀ y ∈ S, (∀ a ∈ A, a ≤ y) → x ≤ y) → IsLUB A x) ∧
      (∀ ⦃A : Set E⦄ ⦃x : E⦄, A.Nonempty → A ⊆ S → x ∈ S →
        (∀ a ∈ A, x ≤ a) → (∀ y ∈ S, (∀ a ∈ A, y ≤ a) → y ≤ x) → IsGLB A x) := Iff.rfl

/-- Every order ideal in a real vector lattice is a regular sublattice. -/
theorem OrderIdeal.isRegularSublattice {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] (I : OrderIdeal E) :
    IsRegularSublattice (I : Set E) := by
  refine ⟨fun _ _ ha hb ↦ I.sup_mem ha hb, fun _ _ ha hb ↦ I.inf_mem ha hb,
    fun A x hAne hAS hxI hAx hleast ↦ ?_, fun A x hAne hAS hxI hAx hgreatest ↦ ?_⟩
  · refine ⟨hAx, fun z hz ↦ ?_⟩
    obtain ⟨a₀, ha₀⟩ := hAne
    have hyI : x ⊓ z ∈ I :=
      I.mem_of_le_of_le (le_inf (hAx a₀ ha₀) (hz ha₀)) inf_le_left (hAS ha₀) hxI
    have hxy : x ≤ x ⊓ z := hleast (x ⊓ z) hyI fun a ha ↦ le_inf (hAx a ha) (hz ha)
    exact hxy.trans inf_le_right
  · refine ⟨hAx, fun z hz ↦ ?_⟩
    obtain ⟨a₀, ha₀⟩ := hAne
    have hyI : x ⊔ z ∈ I :=
      I.mem_of_le_of_le le_sup_left (sup_le (hAx a₀ ha₀) (hz ha₀)) hxI (hAS ha₀)
    have hyx : x ⊔ z ≤ x := hgreatest (x ⊔ z) hyI fun a ha ↦ sup_le (hAx a ha) (hz ha)
    exact le_sup_right.trans hyx

/-- Any order ideal containing a weak unit `e` is order dense in `E`. -/
theorem OrderIdeal.isOrderDense_of_weakUnit_mem {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] (I : OrderIdeal E) {e : E} [IsWeakUnit e]
    (heI : e ∈ I) : IsOrderDense (I : Set E) := by
  intro x hx
  have hy0 : 0 ≤ x ⊓ e := le_inf hx.le (IsWeakUnit.nonneg (e := e))
  have hyI : x ⊓ e ∈ I := I.mem_of_nonneg_le hy0 inf_le_right heI
  have hy_pos : 0 < x ⊓ e := by
    refine lt_of_le_of_ne hy0 fun h0 ↦ ?_
    exact hx.ne' (IsWeakUnit.eq_zero_of_inf_eq_zero hx.le h0.symm)
  exact ⟨x ⊓ e, hyI, hy_pos, inf_le_left⟩

/-- Any order-dense additive sublattice (e.g. an order-dense vector sublattice) is a regular
sublattice. -/
theorem IsRegularSublattice.of_isOrderDense {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {S : Set E} (hsub : ∀ ⦃a b : E⦄, a ∈ S → b ∈ S → a - b ∈ S)
    (hsup : ∀ ⦃a b : E⦄, a ∈ S → b ∈ S → a ⊔ b ∈ S)
    (hinf : ∀ ⦃a b : E⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S)
    (hdense : IsOrderDense S) : IsRegularSublattice S := by
  refine ⟨hsup, hinf, fun A x hAne hAS hxS hAx hleast ↦ ⟨hAx, fun z hz ↦ ?_⟩,
    fun A x hAne hAS hxS hAx hgreatest ↦ ⟨hAx, fun z hz ↦ ?_⟩⟩
  · by_contra hxz
    have hpos : 0 < (x - z)⁺ := by
      refine lt_of_le_of_ne (posPart_nonneg _) fun h0 ↦ hxz ?_
      exact sub_nonpos.mp (posPart_eq_zero.mp h0.symm)
    obtain ⟨y, hyS, hy0, hy_le⟩ := hdense (x - z)⁺ hpos
    have hsub_ub : ∀ a ∈ A, a ≤ x - y := fun a ha ↦ by
      have h1 : a ≤ x ⊓ z := le_inf (hAx a ha) (hz ha)
      have h2 : x - (x ⊓ z) = (x - z)⁺ := by
        rw [inf_comm, sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg,
          posPart_def]
      have h3 : y ≤ x - (x ⊓ z) := hy_le.trans_eq h2.symm
      exact h1.trans (le_sub_iff_add_le.mpr (add_le_of_le_sub_left h3))
    have hxy : x ≤ x - y := hleast (x - y) (hsub hxS hyS) hsub_ub
    have hy_nonpos : y ≤ 0 := by simpa using sub_le_sub_left hxy x
    exact hy0.not_ge hy_nonpos
  · by_contra hzx
    have hpos : 0 < (z - x)⁺ := by
      refine lt_of_le_of_ne (posPart_nonneg _) fun h0 ↦ hzx ?_
      exact sub_nonpos.mp (posPart_eq_zero.mp h0.symm)
    obtain ⟨y, hyS, hy0, hy_le⟩ := hdense (z - x)⁺ hpos
    have hadd_lb : ∀ a ∈ A, x + y ≤ a := fun a ha ↦ by
      have h1 : x ⊔ z ≤ a := sup_le (hAx a ha) (hz ha)
      have h2 : (x ⊔ z) - x = (z - x)⁺ := by
        rw [sup_sub, sub_self, sup_comm, posPart_def]
      exact (add_le_of_le_sub_left (hy_le.trans_eq h2.symm)).trans h1
    have h0 : (0 : E) ∈ S := by simpa using hsub hxS hxS
    have hny : -y ∈ S := by simpa using hsub h0 hyS
    have hxyS : x + y ∈ S := by simpa [sub_neg_eq_add] using hsub hxS hny
    have hyx : x + y ≤ x := hgreatest (x + y) hxyS hadd_lb
    have hy_nonpos : y ≤ 0 := by simpa using hyx
    exact hy0.not_ge hy_nonpos

end OrderDenseAndRegular

end OrderIdeals

/-! ### Section 5: Non-Degenerate Witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- The constant-one vector `1 : Fin 2 → ℝ` is a weak unit. -/
instance instIsWeakUnitOneFinTwo : IsWeakUnit (1 : Fin 2 → ℝ) where
  nonneg _ := zero_le_one
  eq_zero_of_abs_inf_eq_zero x h := funext fun i ↦ by
    have hi : min |x i| 1 = 0 := congrFun h i
    rcases min_choice |x i| 1 with hm | hm
    · exact abs_eq_zero.mp (hm ▸ hi)
    · exact False.elim (zero_ne_one (hm ▸ hi).symm)

/-- The first-coordinate projection `![1, 0]` as a nontrivial proper component of
`(1 : Fin 2 → ℝ)`. -/
def finTwoFirstComponent : UnitComponent (1 : Fin 2 → ℝ) where
  val := ![1, 0]
  nonneg' i := by fin_cases i <;> norm_num
  le_unit' i := by fin_cases i <;> norm_num
  disjoint' := funext fun i ↦ by fin_cases i <;> simp

/-- `finTwoFirstComponent` is strictly above `⊥`. -/
theorem bot_lt_finTwoFirstComponent : (⊥ : UnitComponent (1 : Fin 2 → ℝ)) < finTwoFirstComponent :=
  lt_of_le_of_ne bot_le fun h ↦ by
    have h0 : (0 : ℝ) = 1 := congrFun (congrArg UnitComponent.val h) 0
    exact zero_ne_one h0

/-- `finTwoFirstComponent` is strictly below `⊤`. -/
theorem finTwoFirstComponent_lt_top : finTwoFirstComponent < (⊤ : UnitComponent (1 : Fin 2 → ℝ)) :=
  lt_of_le_of_ne le_top fun h ↦ by
    have h1 : (0 : ℝ) = 1 := congrFun (congrArg UnitComponent.val h) 1
    exact zero_ne_one h1

/-- Combined non-degeneracy witness: `UnitComponent (1 : Fin 2 → ℝ)` admits a strict component
`⊥ < c < ⊤`. -/
theorem exists_strict_unitComponent_fin_two :
    ∃ c : UnitComponent (1 : Fin 2 → ℝ), ⊥ < c ∧ c < ⊤ :=
  ⟨finTwoFirstComponent, bot_lt_finTwoFirstComponent, finTwoFirstComponent_lt_top⟩

/-- The first-coordinate axis `{x : Fin 2 → ℝ | x 1 = 0}` as a non-degenerate proper nonzero
order ideal of `Fin 2 → ℝ`. -/
def finTwoFirstIdeal : OrderIdeal (Fin 2 → ℝ) where
  carrier := {x : Fin 2 → ℝ | x 1 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; rw [ha, hb, add_zero]
  smul_mem' r _ hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *; rw [hx, mul_zero]
  solid' x y hxy hy := by
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have h1 : |x 1| ≤ |y 1| := hxy 1
    rw [hy, abs_zero] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg (x 1)))

/-- `finTwoFirstIdeal` is strictly above `⊥`. -/
theorem bot_lt_finTwoFirstIdeal : (⊥ : OrderIdeal (Fin 2 → ℝ)) < finTwoFirstIdeal := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : (![1, 0] : Fin 2 → ℝ) ∈ finTwoFirstIdeal := by simp [finTwoFirstIdeal]
  rw [← h, OrderIdeal.mem_bot] at hmem
  have h0 : (1 : ℝ) = 0 := congrFun hmem 0
  exact one_ne_zero h0

/-- `finTwoFirstIdeal` is strictly below `⊤`. -/
theorem finTwoFirstIdeal_lt_top : finTwoFirstIdeal < (⊤ : OrderIdeal (Fin 2 → ℝ)) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have hmem : (![0, 1] : Fin 2 → ℝ) ∈ (⊤ : OrderIdeal (Fin 2 → ℝ)) := OrderIdeal.mem_top
  rw [← h] at hmem
  have h1 : (1 : ℝ) = 0 := hmem
  exact one_ne_zero h1

/-- `finTwoFirstIdeal` is a regular sublattice of `Fin 2 → ℝ`. -/
theorem isRegularSublattice_finTwoFirstIdeal :
    IsRegularSublattice (finTwoFirstIdeal : Set (Fin 2 → ℝ)) :=
  finTwoFirstIdeal.isRegularSublattice

/-- Positive witness: `(⊤ : OrderIdeal (Fin 2 → ℝ))` contains the weak unit `1` and is therefore
order dense in `Fin 2 → ℝ`. -/
theorem isOrderDense_top_fin_two :
    IsOrderDense ((⊤ : OrderIdeal (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) :=
  (⊤ : OrderIdeal (Fin 2 → ℝ)).isOrderDense_of_weakUnit_mem (e := (1 : Fin 2 → ℝ))
    OrderIdeal.mem_top

/-- Negative witness: `finTwoFirstIdeal` does not contain the weak unit `1` and is not order
dense in `Fin 2 → ℝ`. -/
theorem not_isOrderDense_finTwoFirstIdeal :
    ¬ IsOrderDense (finTwoFirstIdeal : Set (Fin 2 → ℝ)) := by
  intro hd
  have hpos : (0 : Fin 2 → ℝ) < ![0, 1] := by
    refine lt_of_le_of_ne (fun i ↦ by fin_cases i <;> norm_num) fun h ↦ ?_
    have h1 : (0 : ℝ) = 1 := congrFun h 1
    exact zero_ne_one h1
  obtain ⟨y, hyI, hy0, hy_le⟩ := hd ![0, 1] hpos
  have hy0_eq : y 0 = 0 := le_antisymm (by simpa using hy_le 0) (hy0.le 0)
  have hy1_eq : y 1 = 0 := hyI
  exact hy0.ne' (funext fun i ↦ by fin_cases i <;> assumption)

end Witnesses

end PaperLib.RieszSpace
