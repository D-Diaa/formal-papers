module

public import PaperLib.Computability.CommunicationComplexity.BoxWiring
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier

import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Card

/-!
# Nonlocal-Box Communication Protocols, Orbit Collapsing, and van Dam's Theorem

This module formalizes adaptive non-repeating binary nonlocal-box query trees (`BoxQueryTree`),
their joint outcome distributions (`treeJointProb`) with no-signaling marginal collapse and
continuity, randomized box simulation (`Simulates`) under local correlations, convex hulls, and
depth-2 box wirings (Allcock--Brunner--Linden--Popescu--Skrzypczyk--Vértesi 2009), one-bit
box-assisted communication protocols (`BoxOneBitProtocol`), communication complexity collapse
(`CollapsesCC`), and van Dam's theorem (`collapsesCC_prBox`; van Dam 1999,
Brassard--Buhrman--Linden--Méthot--Tapp--Unger 2006).

## Main declarations

- `CommunicationComplexity.BoxQueryTree`, `BoxQueryTree.NonRepeating`, `BoxQueryTree.evalTree`,
  `BoxQueryTree.traceSlotInp`, `BoxQueryTree.mapOut`, `BoxQueryTree.mapSlot`,
  `BoxQueryTree.bindTree`, `treeJointProb`, `treeJointProb_nonneg`, `sum_treeJointProb_eq_one`,
  `continuous_treeJointProb`.
- `CommunicationComplexity.Simulates`, `simulates_refl`, `simulates_of_mem_localCorrelations`,
  `simulates_convex_comb`, `simulates_convexHull`, `simulates_detBoxProduct`,
  `simulates_boxProduct`, `simulates_of_mem_boxOrbit`,
  `simulates_of_mem_convexHull_local_union_orbits`.
- `CommunicationComplexity.BoxOneBitProtocol`, `BoxOneBitProtocol.prob`,
  `BoxOneBitProtocol.pullback`, `CollapsesCC`, `collapsesCC_of_simulates`,
  `collapsesCC_of_mem_convexHull_local_union_orbits`, `collapsesCC_of_convexCone`,
  `collapsesCC_prBox`.
-/

public section

noncomputable section

namespace CommunicationComplexity

section QueryTrees

/-- An adaptive binary nonlocal-box query tree over slot index type `ι` producing outputs in `α`.
Each internal node queries a slot `slot : ι` with input `inp : Bool` and branches on the box's
Boolean outcome via `next : Bool → BoxQueryTree ι α`. -/
inductive BoxQueryTree (ι : Type*) (α : Type*) : Type _
  | leaf (out : α) : BoxQueryTree ι α
  | query (slot : ι) (inp : Bool) (next : Bool → BoxQueryTree ι α) : BoxQueryTree ι α

namespace BoxQueryTree

/-- A query tree `t : BoxQueryTree ι α` is **non-repeating** relative to `used : Finset ι` if
no branch queries a slot in `used` or queries any slot more than once. -/
def NonRepeating {ι α : Type*} [DecidableEq ι] (used : Finset ι) : BoxQueryTree ι α → Prop
  | .leaf _ => True
  | .query slot _ next => slot ∉ used ∧ ∀ b : Bool, NonRepeating (insert slot used) (next b)

/-- A leaf query tree is always non-repeating. -/
@[simp] theorem nonRepeating_leaf {ι α : Type*} [DecidableEq ι] (used : Finset ι) (out : α) :
    (leaf out : BoxQueryTree ι α).NonRepeating used := trivial

/-- Characterization of `BoxQueryTree.NonRepeating` on a query node. -/
@[simp] theorem nonRepeating_query {ι α : Type*} [DecidableEq ι] (used : Finset ι) (slot : ι)
    (inp : Bool) (next : Bool → BoxQueryTree ι α) :
    (query slot inp next).NonRepeating used ↔
      slot ∉ used ∧ ∀ b : Bool, (next b).NonRepeating (insert slot used) := by
  rw [NonRepeating.eq_2]

/-- Antitonicity of `BoxQueryTree.NonRepeating` in the already-used slot set. -/
theorem NonRepeating.mono {ι α : Type*} [DecidableEq ι] {t : BoxQueryTree ι α}
    {s₁ s₂ : Finset ι} (ht : t.NonRepeating s₂) (hsub : s₁ ⊆ s₂) : t.NonRepeating s₁ := by
  induction t generalizing s₁ s₂ with | leaf _ => exact trivial | query slot _ _ ih =>
    rw [nonRepeating_query] at ht ⊢
    exact ⟨fun h ↦ ht.1 (hsub h), fun b ↦ ih b (ht.2 b) (Finset.insert_subset_insert slot hsub)⟩

/-- Evaluate a query tree `t : BoxQueryTree ι α` against slot outcome `ans : ι → Bool`. -/
def evalTree {ι α : Type*} : BoxQueryTree ι α → (ι → Bool) → α
  | .leaf out, _ => out
  | .query slot _ next, ans => evalTree (next (ans slot)) ans

/-- Evaluation of a leaf query tree. -/
@[simp, grind =] theorem evalTree_leaf {ι α : Type*} (out : α) (ans : ι → Bool) :
    (leaf out : BoxQueryTree ι α).evalTree ans = out := by rw [evalTree.eq_1]

/-- Evaluation of a query node. -/
@[simp, grind =] theorem evalTree_query {ι α : Type*} (slot : ι) (inp : Bool)
    (next : Bool → BoxQueryTree ι α) (ans : ι → Bool) :
    (query slot inp next).evalTree ans = (next (ans slot)).evalTree ans := by rw [evalTree.eq_2]

/-- Record the Boolean input fed into slot `k : ι` along the execution path determined by
`ans : ι → Bool`, returning `none` if slot `k` is never queried on that path. -/
def traceSlotInp {ι α : Type*} [DecidableEq ι] : BoxQueryTree ι α → (ι → Bool) → ι → Option Bool
  | .leaf _, _, _ => none
  | .query slot inp next, ans, k =>
      if k = slot then some inp else traceSlotInp (next (ans slot)) ans k

/-- A leaf query tree feeds no inputs to any slot. -/
@[simp, grind =] theorem traceSlotInp_leaf {ι α : Type*} [DecidableEq ι] (out : α)
    (ans : ι → Bool) (k : ι) :
    (leaf out : BoxQueryTree ι α).traceSlotInp ans k = none := by rw [traceSlotInp.eq_1]

/-- Input trace at a query node. -/
@[simp, grind =] theorem traceSlotInp_query {ι α : Type*} [DecidableEq ι] (slot : ι)
    (inp : Bool) (next : Bool → BoxQueryTree ι α) (ans : ι → Bool) (k : ι) :
    (query slot inp next).traceSlotInp ans k =
      if k = slot then some inp else (next (ans slot)).traceSlotInp ans k := by
  rw [traceSlotInp.eq_2]

/-- Post-compose the leaf outputs of a query tree by `f : α → β`. -/
def mapOut {ι α β : Type*} (f : α → β) : BoxQueryTree ι α → BoxQueryTree ι β
  | .leaf out => .leaf (f out)
  | .query slot inp next => .query slot inp fun b ↦ mapOut f (next b)

/-- Post-composition on a leaf query tree. -/
@[simp, grind =] theorem mapOut_leaf {ι α β : Type*} (f : α → β) (out : α) :
    (leaf out : BoxQueryTree ι α).mapOut f = .leaf (f out) := by rw [mapOut.eq_1]

/-- Post-composition on a query node. -/
@[simp, grind =] theorem mapOut_query {ι α β : Type*} (f : α → β) (slot : ι) (inp : Bool)
    (next : Bool → BoxQueryTree ι α) :
    (query slot inp next).mapOut f = .query slot inp fun b ↦ (next b).mapOut f := by
  rw [mapOut.eq_2]

/-- Post-composition preserves `NonRepeating`. -/
@[simp] theorem nonRepeating_mapOut {ι α β : Type*} [DecidableEq ι] (f : α → β)
    (used : Finset ι) (t : BoxQueryTree ι α) :
    (t.mapOut f).NonRepeating used ↔ t.NonRepeating used := by
  induction t generalizing used with | leaf _ => simp | query slot _ _ ih =>
    simp only [mapOut_query, nonRepeating_query]
    exact and_congr_right fun _ ↦ forall_congr' fun b ↦ ih b (insert slot used)

/-- Evaluation of a post-composed query tree. -/
@[simp] theorem evalTree_mapOut {ι α β : Type*} (f : α → β)
    (t : BoxQueryTree ι α) (ans : ι → Bool) : (t.mapOut f).evalTree ans = f (t.evalTree ans) := by
  induction t with | leaf _ => simp | query _ _ _ ih => simp [ih]

/-- Slot input trace is preserved by `BoxQueryTree.mapOut`. -/
@[simp] theorem traceSlotInp_mapOut {ι α β : Type*} [DecidableEq ι] (f : α → β)
    (t : BoxQueryTree ι α) (ans : ι → Bool) (k : ι) :
    (t.mapOut f).traceSlotInp ans k = t.traceSlotInp ans k := by
  induction t with | leaf _ => simp | query slot _ _ ih =>
    simp only [mapOut_query, traceSlotInp_query]; split_ifs <;> [rfl; exact ih (ans slot)]

/-- Relabel all slot indices of a query tree along `e : ι → ι'`. -/
def mapSlot {ι ι' α : Type*} (e : ι → ι') : BoxQueryTree ι α → BoxQueryTree ι' α
  | .leaf out => .leaf out
  | .query slot inp next => .query (e slot) inp fun b ↦ mapSlot e (next b)

/-- Slot relabeling on a leaf query tree. -/
@[simp, grind =] theorem mapSlot_leaf {ι ι' α : Type*} (e : ι → ι') (out : α) :
    (leaf out : BoxQueryTree ι α).mapSlot e = .leaf out := by rw [mapSlot.eq_1]

/-- Slot relabeling on a query node. -/
@[simp, grind =] theorem mapSlot_query {ι ι' α : Type*} (e : ι → ι') (slot : ι) (inp : Bool)
    (next : Bool → BoxQueryTree ι α) :
    (query slot inp next).mapSlot e = .query (e slot) inp fun b ↦ (next b).mapSlot e := by
  rw [mapSlot.eq_2]

/-- Injective slot relabeling preserves `NonRepeating`. -/
theorem NonRepeating.mapSlot {ι ι' α : Type*} [DecidableEq ι] [DecidableEq ι'] {e : ι → ι'}
    (he : Function.Injective e) {used : Finset ι} {t : BoxQueryTree ι α}
    (ht : t.NonRepeating used) : (t.mapSlot e).NonRepeating (used.image e) := by
  induction t generalizing used with | leaf _ => simp | query slot _ _ ih =>
    rw [nonRepeating_query] at ht; rw [mapSlot_query, nonRepeating_query]
    exact ⟨mt he.mem_finset_image.mp ht.1,
      fun b ↦ by simpa [Finset.image_insert] using ih b (ht.2 b)⟩

/-- Evaluation of a slot-relabeled query tree pulls back slot answers along `e`. -/
@[simp] theorem evalTree_mapSlot {ι ι' α : Type*} (e : ι → ι')
    (t : BoxQueryTree ι α) (ans : ι' → Bool) :
    (t.mapSlot e).evalTree ans = t.evalTree (ans ∘ e) := by
  induction t with | leaf _ => simp | query _ _ _ ih => simp [ih]

/-- Slot input trace of a slot-relabeled tree at `e k` when `e` is injective. -/
theorem traceSlotInp_mapSlot {ι ι' α : Type*} [DecidableEq ι] [DecidableEq ι']
    {e : ι → ι'} (he : Function.Injective e) (t : BoxQueryTree ι α) (ans : ι' → Bool) (k : ι) :
    (t.mapSlot e).traceSlotInp ans (e k) = t.traceSlotInp (ans ∘ e) k := by
  induction t with | leaf _ => simp | query slot _ _ ih =>
    simp only [mapSlot_query, traceSlotInp_query, Function.comp_apply]
    by_cases hk : k = slot
    · subst hk; simp
    · simp [hk, show e k ≠ e slot from fun h ↦ hk (he h), ih]

/-- Slot input trace of a slot-relabeled tree vanishes outside `Set.range e`. -/
theorem traceSlotInp_mapSlot_of_notMem_range {ι ι' α : Type*} [DecidableEq ι'] (e : ι → ι')
    (t : BoxQueryTree ι α) (ans : ι' → Bool) {k' : ι'} (hk' : k' ∉ Set.range e) :
    (t.mapSlot e).traceSlotInp ans k' = none := by
  induction t with | leaf _ => simp | query slot _ _ ih =>
    simp [show k' ≠ e slot from fun h ↦ hk' ⟨slot, h.symm⟩, ih]

/-- Monadic bind on query trees: replace every leaf `out` of `t` with `k out`. -/
def bindTree {ι α β : Type*} : BoxQueryTree ι α → (α → BoxQueryTree ι β) → BoxQueryTree ι β
  | .leaf out, k => k out
  | .query slot inp next, k => .query slot inp fun b ↦ bindTree (next b) k

/-- Monadic bind on a leaf query tree. -/
@[simp, grind =] theorem bindTree_leaf {ι α β : Type*} (out : α) (k : α → BoxQueryTree ι β) :
    (leaf out : BoxQueryTree ι α).bindTree k = k out := by rw [bindTree.eq_1]

/-- Monadic bind on a query node. -/
@[simp, grind =] theorem bindTree_query {ι α β : Type*} (slot : ι) (inp : Bool)
    (next : Bool → BoxQueryTree ι α) (k : α → BoxQueryTree ι β) :
    (query slot inp next).bindTree k = .query slot inp fun b ↦ (next b).bindTree k := by
  rw [bindTree.eq_2]

/-- Evaluation of a bound query tree composes the evaluations of `t` and `k`. -/
@[simp] theorem evalTree_bindTree {ι α β : Type*} (t : BoxQueryTree ι α)
    (k : α → BoxQueryTree ι β) (ans : ι → Bool) :
    (t.bindTree k).evalTree ans = (k (t.evalTree ans)).evalTree ans := by
  induction t with | leaf _ => simp | query _ _ _ ih => simp [ih]

end BoxQueryTree

/-- Joint outcome probability `treeJointProb P tA tB a b` obtained by evaluating Alice's tree `tA`
and Bob's tree `tB` against shared non-repeating slots of binary box `P`. -/
def treeJointProb {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    (P : BinaryBox) (tA : BoxQueryTree ι α) (tB : BoxQueryTree ι β) (a : α) (b : β) : ℝ :=
  ∑ ansA : ι → Bool, ∑ ansB : ι → Bool,
    if tA.evalTree ansA = a ∧ tB.evalTree ansB = b then
      ∏ k : ι, P ((tA.traceSlotInp ansA k).getD false)
        ((tB.traceSlotInp ansB k).getD false) (ansA k) (ansB k)
    else 0

/-- Definitional unfolding of `treeJointProb`. -/
theorem treeJointProb_def {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [DecidableEq β] (P : BinaryBox) (tA : BoxQueryTree ι α) (tB : BoxQueryTree ι β)
    (a : α) (b : β) :
    treeJointProb P tA tB a b = ∑ ansA : ι → Bool, ∑ ansB : ι → Bool,
      if tA.evalTree ansA = a ∧ tB.evalTree ansB = b then
        ∏ k : ι, P ((tA.traceSlotInp ansA k).getD false)
          ((tB.traceSlotInp ansB k).getD false) (ansA k) (ansB k) else 0 := by
  rw [treeJointProb.eq_1]

/-- Every entry of `treeJointProb` is nonnegative when `P` has nonnegative entries. -/
theorem treeJointProb_nonneg {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [DecidableEq β] {P : BinaryBox} (hP : ∀ x y a b, 0 ≤ P x y a b)
    (tA : BoxQueryTree ι α) (tB : BoxQueryTree ι β) (a : α) (b : β) :
    0 ≤ treeJointProb P tA tB a b := by
  rw [treeJointProb_def]
  refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
  split_ifs; exacts [Finset.prod_nonneg fun _ _ ↦ hP _ _ _ _, le_rfl]

private lemma evalTree_update_of_mem {ι α : Type*} [DecidableEq ι] {t : BoxQueryTree ι α}
    {used : Finset ι} (ht : t.NonRepeating used) (ans : ι → Bool) {slot : ι} (hs : slot ∈ used)
    (b : Bool) : t.evalTree (Function.update ans slot b) = t.evalTree ans := by
  induction t generalizing used with | leaf _ => simp | query s _ _ ih =>
    rw [BoxQueryTree.nonRepeating_query] at ht
    simp [Function.update_of_ne (show s ≠ slot from fun h ↦ ht.1 (h ▸ hs)),
      ih (ans s) (ht.2 (ans s)) (Finset.mem_insert_of_mem hs)]

private lemma traceSlotInp_update_of_mem {ι α : Type*} [DecidableEq ι] {t : BoxQueryTree ι α}
    {used : Finset ι} (ht : t.NonRepeating used) (ans : ι → Bool) {slot : ι} (hs : slot ∈ used)
    (b : Bool) (k : ι) :
    t.traceSlotInp (Function.update ans slot b) k = t.traceSlotInp ans k := by
  induction t generalizing used with | leaf _ => simp | query s _ _ ih =>
    rw [BoxQueryTree.nonRepeating_query] at ht
    simp only [BoxQueryTree.traceSlotInp_query,
      Function.update_of_ne (show s ≠ slot from fun h ↦ ht.1 (h ▸ hs))]
    split_ifs <;> [rfl; exact ih (ans s) (ht.2 (ans s)) (Finset.mem_insert_of_mem hs)]

private lemma sum_pi_bool_split {ι : Type*} [Fintype ι] [DecidableEq ι] (slot : ι)
    (G : (ι → Bool) → ℝ) : ∑ f : ι → Bool, G f = ∑ b : Bool, ∑ f : ι → Bool,
      if f slot = false then G (Function.update f slot b) else 0 := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun f ↦ Function.update f slot (!f slot), fun f ↦ Function.update f slot (!f slot),
      fun f ↦ by ext k; by_cases hk : k = slot <;> simp [hk],
      fun f ↦ by ext k; by_cases hk : k = slot <;> simp [hk]⟩
  have h0 : (∑ f : ι → Bool, if f slot = false then G (Function.update f slot false) else 0) =
      ∑ f : ι → Bool, if f slot = false then G f else 0 := Finset.sum_congr rfl fun f _ ↦ by
    split_ifs with h
    · rw [show Function.update f slot false = f from
        funext fun k ↦ by by_cases hk : k = slot <;> simp [hk, h]]
    · rfl
  have h1 : (∑ f : ι → Bool, if f slot = false then G (Function.update f slot true) else 0) =
      ∑ f : ι → Bool, if f slot = true then G f else 0 := Fintype.sum_equiv flip _ _ fun f ↦ by
    cases hf : f slot
    · rw [show Function.update f slot true = flip f from
        funext fun k ↦ by by_cases hk : k = slot <;> simp [flip, hk, hf]]
      simp [show flip f slot = true from by simp [flip, hf]]
    · simp [show flip f slot = false from by simp [flip, hf]]
  rw [Fintype.sum_bool, add_comm, h0, h1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun f _ ↦ by cases f slot <;> simp

private lemma sum_tree_margin_collapse {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Bool → Bool → ℝ) (c : ι → ℝ) (hc : ∀ k x, ∑ a : Bool, M k x a = c k)
    (t : BoxQueryTree ι α) (used : Finset ι) (ht : t.NonRepeating used) :
    (∑ f : ι → Bool, if ∀ k ∈ used, f k = false then
        ∏ k ∈ Finset.univ \ used, M k ((t.traceSlotInp f k).getD false) (f k) else 0) =
      ∏ k ∈ Finset.univ \ used, c k := by
  induction t generalizing used with
  | leaf out =>
      let g (k : ι) (b : Bool) : ℝ :=
        if k ∈ used then (if b = false then 1 else 0) else M k false b
      have hfilt : Finset.univ.filter (fun k ↦ k ∉ used) = Finset.univ \ used := by ext; simp
      have hterm (f : ι → Bool) : (if ∀ k ∈ used, f k = false then ∏ k ∈ Finset.univ \ used,
            M k (((BoxQueryTree.leaf out).traceSlotInp f k).getD false) (f k) else 0) =
          ∏ k : ι, g k (f k) := by
        by_cases hf : ∀ k ∈ used, f k = false
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hf).elim),
            ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ k ∈ used),
            Finset.prod_eq_one (s := Finset.univ.filter fun k ↦ k ∈ used) fun k hk ↦ by
              have hm := (Finset.mem_filter.mp hk).2; simp [g, hm, hf k hm], one_mul, hfilt]
          exact Finset.prod_congr rfl fun k hk ↦ by simp [g, (Finset.mem_sdiff.mp hk).2]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hf h).elim)]
          push Not at hf; rcases hf with ⟨k, hku, hkf⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [g, hku, hkf])).symm
      simp_rw [hterm]; rw [← Fintype.prod_sum g,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k ↦ k ∈ used), hfilt,
        Finset.prod_eq_one (s := Finset.univ.filter fun k ↦ k ∈ used) fun k hk ↦ by
          simp [g, (Finset.mem_filter.mp hk).2], one_mul]
      exact Finset.prod_congr rfl fun k hk ↦ by
        simp [g, (Finset.mem_sdiff.mp hk).2, ← hc k false, add_comm]
  | query slot inp next ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht
      have hsl : slot ∈ Finset.univ \ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ slot, ht.1⟩
      have herase : (Finset.univ \ used).erase slot = Finset.univ \ insert slot used := by
        ext k; simp [eq_comm]
      rw [sum_pi_bool_split slot]
      have hbranch (b : Bool) : (∑ f : ι → Bool, if f slot = false then
          (if ∀ k ∈ used, Function.update f slot b k = false then
            ∏ k ∈ Finset.univ \ used, M k (((BoxQueryTree.query slot inp next).traceSlotInp
              (Function.update f slot b) k).getD false) (Function.update f slot b k) else 0)
          else 0) = M slot inp b * ∏ k ∈ Finset.univ \ insert slot used, c k := by
        rw [← ih b (insert slot used) (ht.2 b), Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        have hkupd (k : ι) (hk : k ∈ used) : Function.update f slot b k = f k := by
          rw [Function.update_of_ne]; exact fun e ↦ ht.1 (e ▸ hk)
        have hupd : (∀ k ∈ used, Function.update f slot b k = false) ↔ ∀ k ∈ used, f k = false :=
          ⟨fun h k hk ↦ hkupd k hk ▸ h k hk, fun h k hk ↦ (hkupd k hk).symm ▸ h k hk⟩
        by_cases hfs : f slot = false
        · by_cases hfu : ∀ k ∈ used, f k = false
          · have hfu' : ∀ k ∈ insert slot used, f k = false :=
              fun k hk ↦ (Finset.mem_insert.mp hk).elim (· ▸ hfs) (hfu k)
            simp only [eq_true hfs, eq_true (hupd.mpr hfu), eq_true hfu', ↓reduceIte]
            rw [← Finset.mul_prod_erase (Finset.univ \ used) _ hsl, herase]
            refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun k hk ↦ ?_)
            have hne : k ≠ slot :=
              fun h ↦ (Finset.mem_sdiff.mp hk).2 (h ▸ Finset.mem_insert_self slot used)
            simp only [BoxQueryTree.traceSlotInp_query, hne, ↓reduceIte,
              Function.update_self, Function.update_of_ne hne]
            rw [traceSlotInp_update_of_mem (ht.2 b) f (Finset.mem_insert_self slot used) b k]
          · have hfu' : ¬ ∀ k ∈ insert slot used, f k = false :=
              fun h ↦ hfu fun k hk ↦ h k (Finset.mem_insert_of_mem hk)
            simp only [eq_true hfs, eq_false (hupd.not.mpr hfu), eq_false hfu', ↓reduceIte,
              mul_zero]
        · have hfu' : ¬ ∀ k ∈ insert slot used, f k = false :=
            fun h ↦ hfs (h slot (Finset.mem_insert_self slot used))
          simp only [eq_false hfs, eq_false hfu', ↓reduceIte, mul_zero]
      simp_rw [hbranch, ← Finset.sum_mul, hc slot inp,
        ← Finset.mul_prod_erase (Finset.univ \ used) c hsl, herase]

/-- If `P ∈ NoSignalingSet Bool Bool Bool Bool` and both trees `tA` and `tB` are non-repeating,
the entries of `treeJointProb P tA tB` sum to `1`. -/
theorem sum_treeJointProb_eq_one {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) {tA : BoxQueryTree ι α} {tB : BoxQueryTree ι β}
    (htA : tA.NonRepeating ∅) (htB : tB.NonRepeating ∅) :
    ∑ a : α, ∑ b : β, treeJointProb P tA tB a b = 1 := by
  rw [mem_noSignalingSet_iff, isNoSignaling_iff] at hP; simp_rw [treeJointProb_def]
  let w (ansA ansB : ι → Bool) : ℝ := ∏ k : ι,
    P ((tA.traceSlotInp ansA k).getD false)
      ((tB.traceSlotInp ansB k).getD false) (ansA k) (ansB k)
  have hswap : (∑ a : α, ∑ b : β, ∑ ansA : ι → Bool, ∑ ansB : ι → Bool,
        if tA.evalTree ansA = a ∧ tB.evalTree ansB = b then w ansA ansB else 0) =
      ∑ ansB : ι → Bool, ∑ ansA : ι → Bool, w ansA ansB := by
    trans ∑ p : α × β, ∑ q : (ι → Bool) × (ι → Bool),
        if tA.evalTree q.2 = p.1 ∧ tB.evalTree q.1 = p.2 then w q.2 q.1 else 0
    · simp only [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type, ite_and]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hswap]
  have hA (ansB : ι → Bool) : (∑ ansA : ι → Bool, w ansA ansB) =
      ∏ k : ι, ∑ a : Bool, P false ((tB.traceSlotInp ansB k).getD false) a (ansB k) := by
    simpa [w] using sum_tree_margin_collapse
      (fun k x a ↦ P x ((tB.traceSlotInp ansB k).getD false) a (ansB k))
      (fun k ↦ ∑ a : Bool, P false ((tB.traceSlotInp ansB k).getD false) a (ansB k))
      (fun k x ↦ hP.2.2.2 x false ((tB.traceSlotInp ansB k).getD false) (ansB k)) tA ∅ htA
  simp_rw [hA]
  simpa using sum_tree_margin_collapse (fun (_ : ι) y b ↦ ∑ a : Bool, P false y a b)
    (fun _ ↦ (1 : ℝ)) (fun _ y ↦ by rw [Finset.sum_comm]; exact hP.2.1 false y) tB ∅ htB

/-- For fixed query trees `tA` and `tB` and outcomes `a, b`, `P ↦ treeJointProb P tA tB a b` is
continuous in the product topology on `BinaryBox`. -/
theorem continuous_treeJointProb {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [DecidableEq β] (tA : BoxQueryTree ι α) (tB : BoxQueryTree ι β) (a : α) (b : β) :
    Continuous fun P : BinaryBox ↦ treeJointProb P tA tB a b := by
  simp_rw [treeJointProb_def]
  refine continuous_finsetSum _ fun ansA _ ↦ continuous_finsetSum _ fun ansB _ ↦ ?_
  by_cases h : tA.evalTree ansA = a ∧ tB.evalTree ansB = b
  · simp only [h, and_self, ↓reduceIte]
    exact continuous_finsetProd _ fun k _ ↦ (continuous_apply (ansB k)).comp
      ((continuous_apply (ansA k)).comp
        ((continuous_apply ((tB.traceSlotInp ansB k).getD false)).comp
          (continuous_apply ((tA.traceSlotInp ansA k).getD false))))
  · simp [h, continuous_const]

end QueryTrees

section Simulation

/-- A binary box `P` **simulates** `Q` (`Simulates P Q`) if `Q` can be realized by a finite convex
mixture (shared randomness over `σ`) of non-repeating adaptive query protocols on `P` over a
finite slot index type `ι`. -/
def Simulates (P Q : BinaryBox) : Prop :=
  ∃ (σ ι : Type) (_ : Fintype σ) (_ : Fintype ι) (_ : DecidableEq ι)
    (w : σ → ℝ) (tA : σ → Bool → BoxQueryTree ι Bool) (tB : σ → Bool → BoxQueryTree ι Bool),
    (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
    (∀ s x, (tA s x).NonRepeating ∅) ∧ (∀ s y, (tB s y).NonRepeating ∅) ∧
    ∀ x y a b, Q x y a b = ∑ s, w s * treeJointProb P (tA s x) (tB s y) a b

/-- Definitional unfolding of `Simulates`. -/
theorem simulates_def (P Q : BinaryBox) :
    Simulates P Q = (∃ (σ ι : Type) (_ : Fintype σ) (_ : Fintype ι) (_ : DecidableEq ι)
      (w : σ → ℝ) (tA : σ → Bool → BoxQueryTree ι Bool) (tB : σ → Bool → BoxQueryTree ι Bool),
      (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧ (∀ s x, (tA s x).NonRepeating ∅) ∧
      (∀ s y, (tB s y).NonRepeating ∅) ∧
      ∀ x y a b, Q x y a b = ∑ s, w s * treeJointProb P (tA s x) (tB s y) a b) := by
  rw [Simulates.eq_1]

/-- Characterization of `Simulates`. -/
@[simp, grind =] theorem simulates_iff {P Q : BinaryBox} :
    Simulates P Q ↔ ∃ (σ ι : Type) (_ : Fintype σ) (_ : Fintype ι) (_ : DecidableEq ι)
      (w : σ → ℝ) (tA : σ → Bool → BoxQueryTree ι Bool) (tB : σ → Bool → BoxQueryTree ι Bool),
      (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧ (∀ s x, (tA s x).NonRepeating ∅) ∧
      (∀ s y, (tB s y).NonRepeating ∅) ∧
      ∀ x y a b, Q x y a b = ∑ s, w s * treeJointProb P (tA s x) (tB s y) a b := by
  rw [simulates_def]

/-- Every binary box simulates itself via a single query slot. -/
theorem simulates_refl (P : BinaryBox) : Simulates P P := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, fun _ ↦ 1,
    fun _ x ↦ .query () x .leaf, fun _ y ↦ .query () y .leaf,
    fun _ ↦ zero_le_one, by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun x y a b ↦ ?_⟩
  rw [Fintype.sum_unique, one_mul, treeJointProb_def,
    Fintype.sum_equiv (Equiv.funUnique Unit Bool) _
      (fun a' ↦ ∑ b' : Bool, if a' = a ∧ b' = b then P x y a' b' else 0)
      (fun _ ↦ Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ fun _ ↦ by simp)]
  simp [ite_and]

/-- Every local correlation box is simulated by any binary box `P` using zero box queries. -/
theorem simulates_of_mem_localCorrelations (P : BinaryBox) {L : BinaryBox}
    (hL : L ∈ LocalCorrelations Bool Bool Bool Bool) : Simulates P L := by
  rw [mem_localCorrelations_iff, convexHull_eq] at hL
  rcases hL with ⟨_, t, w, z, hw0, hw1, hz, hcenter⟩
  choose f g hfg using fun i : ↥t ↦ hz i.1 i.2
  refine ⟨↥t, Empty, inferInstance, inferInstance, inferInstance, fun i ↦ w i.1,
    fun i x ↦ .leaf (f i x), fun i y ↦ .leaf (g i y), fun i ↦ hw0 i.1 i.2,
    by simpa [Finset.sum_attach t (fun i ↦ w i)] using hw1,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun x y a b ↦ ?_⟩
  rw [← hcenter, Finset.centerMass, hw1, inv_one, one_smul]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_attach t,
    Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hfg i, localDetBox_apply, treeJointProb_def]; simp [eq_comm]

private lemma treeJointProb_mapSlot {ι ι' α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] [DecidableEq α] [DecidableEq β] {P : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) {e : ι → ι'} (he : Function.Injective e)
    (tA : BoxQueryTree ι α) (tB : BoxQueryTree ι β) (a : α) (b : β) :
    treeJointProb P (tA.mapSlot e) (tB.mapSlot e) a b = treeJointProb P tA tB a b := by
  classical
  rw [mem_noSignalingSet_iff, isNoSignaling_iff] at hP
  let R := {k : ι' // k ∉ Set.range e}
  let eSplit : (ι ⊕ R) ≃ ι' :=
    { toFun := Sum.elim e Subtype.val
      invFun := fun k' ↦
        if hk : k' ∈ Set.range e then Sum.inl (Classical.choose hk) else Sum.inr ⟨k', hk⟩
      left_inv := fun s ↦ by
        rcases s with i | ⟨k', hk'⟩ <;> dsimp only <;> split_ifs with h
        exacts [congrArg Sum.inl (he (Classical.choose_spec h)), (h ⟨i, rfl⟩).elim,
          (hk' h).elim, rfl]
      right_inv := fun k' ↦ by
        dsimp only; split_ifs with h; exacts [Classical.choose_spec h, rfl] }
  let piEquiv : (ι' → Bool) ≃ (ι → Bool) × (R → Bool) :=
    (Equiv.piCongrLeft' (fun _ ↦ Bool) eSplit).symm.trans (Equiv.sumArrowEquivProdArrow ι R Bool)
  have hpi_inl (p : (ι → Bool) × (R → Bool)) (i : ι) : piEquiv.symm p (e i) = p.1 i := by
    rw [show e i = eSplit (Sum.inl i) from rfl]; simp [piEquiv]; rfl
  have hpi_inr (p : (ι → Bool) × (R → Bool)) (r : R) : piEquiv.symm p r.1 = p.2 r := by
    rw [show r.1 = eSplit (Sum.inr r) from rfl]; simp [piEquiv]; rfl
  rw [treeJointProb_def, treeJointProb_def]
  trans ∑ pA : (ι → Bool) × (R → Bool), ∑ pB : (ι → Bool) × (R → Bool),
      if tA.evalTree pA.1 = a ∧ tB.evalTree pB.1 = b then
        (∏ i : ι, P ((tA.traceSlotInp pA.1 i).getD false)
          ((tB.traceSlotInp pB.1 i).getD false) (pA.1 i) (pB.1 i)) *
        (∏ r : R, P false false (pA.2 r) (pB.2 r)) else 0
  · symm; refine Fintype.sum_equiv piEquiv.symm _ _ fun pA ↦
      Fintype.sum_equiv piEquiv.symm _ _ fun pB ↦ ?_
    have hcompA : piEquiv.symm pA ∘ e = pA.1 := funext (hpi_inl pA)
    have hcompB : piEquiv.symm pB ∘ e = pB.1 := funext (hpi_inl pB)
    rw [BoxQueryTree.evalTree_mapSlot, BoxQueryTree.evalTree_mapSlot, hcompA, hcompB]
    congr 1; rw [← Fintype.prod_equiv eSplit _ _ (fun _ ↦ rfl), Fintype.prod_sum_type]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ ↦ by
        rw [show eSplit (Sum.inl i) = e i from rfl, BoxQueryTree.traceSlotInp_mapSlot he,
          BoxQueryTree.traceSlotInp_mapSlot he, hcompA, hcompB, hpi_inl, hpi_inl])
      (Finset.prod_congr rfl fun r _ ↦ by
        rw [show eSplit (Sum.inr r) = r.1 from rfl,
          BoxQueryTree.traceSlotInp_mapSlot_of_notMem_range e tA _ r.2,
          BoxQueryTree.traceSlotInp_mapSlot_of_notMem_range e tB _ r.2,
          hpi_inr, hpi_inr]; rfl)
  · simp_rw [Fintype.sum_prod_type]
    have hnorm :
        (∑ rA : R → Bool, ∑ rB : R → Bool, ∏ r : R, P false false (rA r) (rB r)) = 1 := by
      simp_rw [fun rA : R → Bool ↦ (Fintype.prod_sum fun r b₀ ↦ P false false (rA r) b₀).symm]
      rw [← Fintype.prod_sum (fun _ a₀ ↦ ∑ b₀ : Bool, P false false a₀ b₀)]
      exact Finset.prod_eq_one fun _ _ ↦ hP.2.1 false false
    refine Finset.sum_congr rfl fun ansA _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ansB _ ↦ ?_
      by_cases h : tA.evalTree ansA = a ∧ tB.evalTree ansB = b
      · simp only [h, and_self, ↓reduceIte, ← Finset.mul_sum, hnorm, mul_one]
      · simp [h]

/-- Finite convex combinations of simulated binary boxes are simulated (`P ∈ \mathcal{NS}`). -/
theorem simulates_convex_comb {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    {τ : Type*} [Fintype τ] (u : τ → ℝ) (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∑ j, u j = 1)
    (Q : τ → BinaryBox) (hQ : ∀ j, Simulates P (Q j)) : Simulates P (∑ j, u j • Q j) := by
  let e : Fin (Fintype.card τ) ≃ τ := (Fintype.equivFin τ).symm
  rw [show (∑ j : τ, u j • Q j) = ∑ i : Fin (Fintype.card τ), u (e i) • Q (e i) from
    (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm]
  choose σ ι _ _ _ w tA tB hw0 hw1 htA htB heq using
    fun j : Fin (Fintype.card τ) ↦ simulates_iff.mp (hQ (e j))
  refine ⟨Σ j, σ j, Σ j, ι j, inferInstance, inferInstance, inferInstance,
    fun p ↦ u (e p.1) * w p.1 p.2, fun p x ↦ (tA p.1 p.2 x).mapSlot (Sigma.mk p.1),
    fun p y ↦ (tB p.1 p.2 y).mapSlot (Sigma.mk p.1),
    fun p ↦ mul_nonneg (hu0 (e p.1)) (hw0 p.1 p.2), ?_, fun p x ↦ ?_, fun p y ↦ ?_,
    fun x y a b ↦ ?_⟩
  · dsimp only; rw [Fintype.sum_sigma]; simp_rw [← Finset.mul_sum, fun j ↦ hw1 j, mul_one]
    exact (Fintype.sum_equiv e (u ∘ e) u fun _ ↦ rfl).trans hu1
  · simpa using (htA p.1 p.2 x).mapSlot (e := Sigma.mk (β := ι) p.1) sigma_mk_injective
  · simpa using (htB p.1 p.2 y).mapSlot (e := Sigma.mk (β := ι) p.1) sigma_mk_injective
  · dsimp only; rw [Fintype.sum_sigma]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [heq j x y a b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [treeJointProb_mapSlot hP sigma_mk_injective, mul_assoc]

/-- Every point in the convex hull of boxes simulated by `P ∈ \mathcal{NS}` is simulated by
`P`. -/
theorem simulates_convexHull {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    {S : Set BinaryBox} (hS : ∀ Q ∈ S, Simulates P Q)
    {R : BinaryBox} (hR : R ∈ convexHull ℝ S) : Simulates P R := by
  rw [convexHull_eq] at hR
  rcases hR with ⟨_, t, w, z, hw0, hw1, hz, rfl⟩
  rw [Finset.centerMass, hw1, inv_one, one_smul, ← Finset.sum_attach t (fun i ↦ w i • z i)]
  exact simulates_convex_comb hP (fun i : ↥t ↦ w i.1) (fun i ↦ hw0 i.1 i.2)
    (by simpa [Finset.sum_attach t (fun i ↦ w i)] using hw1)
    (fun i : ↥t ↦ z i.1) (fun i ↦ hS (z i.1) (hz i.1 i.2))

private def AllSlots {ι α : Type*} (P : ι → Prop) : BoxQueryTree ι α → Prop
  | .leaf _ => True | .query slot _ next => P slot ∧ ∀ b : Bool, AllSlots P (next b)

private lemma allSlots_mapSlot {ι ι' α : Type*} {P : ι' → Prop} {e : ι → ι'}
    {t : BoxQueryTree ι α} : AllSlots P (t.mapSlot e) ↔ AllSlots (P ∘ e) t := by
  induction t with
  | leaf _ => rfl | query _ _ _ ih => exact and_congr_right fun _ ↦ forall_congr' ih

private lemma allSlots_mapOut {ι α β : Type*} {P : ι → Prop} {f : α → β} {t : BoxQueryTree ι α} :
    AllSlots P (t.mapOut f) ↔ AllSlots P t := by
  induction t with
  | leaf _ => rfl | query _ _ _ ih => exact and_congr_right fun _ ↦ forall_congr' ih

private lemma allSlots_sumInl {ι₁ ι₂ α : Type*} (t : BoxQueryTree ι₁ α) :
    AllSlots (fun s : ι₁ ⊕ ι₂ ↦ s.isLeft = true) (t.mapSlot Sum.inl) := by
  rw [allSlots_mapSlot]; induction t with | leaf _ => trivial | query _ _ _ ih => exact ⟨rfl, ih⟩

private lemma allSlots_sumInr {ι₁ ι₂ α : Type*} (t : BoxQueryTree ι₂ α) :
    AllSlots (fun s : ι₁ ⊕ ι₂ ↦ s.isRight = true) (t.mapSlot Sum.inr) := by
  rw [allSlots_mapSlot]; induction t with | leaf _ => trivial | query _ _ _ ih => exact ⟨rfl, ih⟩

private lemma nonRepeating_of_allSlots {ι α : Type*} [DecidableEq ι] {P : ι → Prop}
    {t : BoxQueryTree ι α} (hP : AllSlots P t) {s₁ s₂ : Finset ι}
    (ht : t.NonRepeating s₁) (hs₂ : ∀ k ∈ s₂, ¬ P k) : t.NonRepeating (s₁ ∪ s₂) := by
  induction t generalizing s₁ with | leaf _ => simp | query slot _ _ ih =>
    rw [BoxQueryTree.nonRepeating_query] at ht ⊢
    exact ⟨fun hm ↦ (Finset.mem_union.mp hm).elim ht.1 fun h2 ↦ hs₂ slot h2 hP.1,
      fun b ↦ by rw [← Finset.insert_union]; exact ih b (hP.2 b) (ht.2 b)⟩

private lemma nonRepeating_bindTree {ι α β : Type*} [DecidableEq ι] {P Q : ι → Prop}
    {t : BoxQueryTree ι α} {f : α → BoxQueryTree ι β} (hP : AllSlots P t)
    (hQ : ∀ a, AllSlots Q (f a)) (hPQ : ∀ k, P k → ¬ Q k) {s : Finset ι} (hs : ∀ k ∈ s, ¬ Q k)
    (ht : t.NonRepeating s) (hf : ∀ a, (f a).NonRepeating ∅) : (t.bindTree f).NonRepeating s := by
  induction t generalizing s with
  | leaf a => simpa using nonRepeating_of_allSlots (hQ a) (hf a) hs
  | query slot _ _ ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht
      rw [BoxQueryTree.bindTree_query, BoxQueryTree.nonRepeating_query]
      exact ⟨ht.1, fun b ↦ ih b (hP.2 b)
        (fun k hk ↦ (Finset.mem_insert.mp hk).elim (· ▸ hPQ slot hP.1) (hs k)) (ht.2 b)⟩

private lemma traceSlotInp_eq_none_of_not_allSlots {ι α : Type*} [DecidableEq ι] {P : ι → Prop}
    {t : BoxQueryTree ι α} (ht : AllSlots P t) (ans : ι → Bool) {k : ι} (hk : ¬ P k) :
    t.traceSlotInp ans k = none := by
  induction t with | leaf _ => simp | query _ _ _ ih =>
    simp [show k ≠ _ from fun h ↦ hk (h ▸ ht.1), ih (ans _) (ht.2 (ans _))]

private lemma traceSlotInp_bindTree_of_not_allSlots {ι α β : Type*} [DecidableEq ι] {P : ι → Prop}
    {t : BoxQueryTree ι α} (ht : AllSlots P t) (f : α → BoxQueryTree ι β) (ans : ι → Bool)
    {k : ι} (hk : ¬ P k) :
    (t.bindTree f).traceSlotInp ans k = (f (t.evalTree ans)).traceSlotInp ans k := by
  induction t with | leaf _ => simp | query _ _ _ ih =>
    simp [show k ≠ _ from fun h ↦ hk (h ▸ ht.1), ih (ans _) (ht.2 (ans _))]

private lemma traceSlotInp_bindTree_of_cont_not_allSlots {ι α β : Type*} [DecidableEq ι]
    {Q : ι → Prop} (t : BoxQueryTree ι α) {f : α → BoxQueryTree ι β} (hf : ∀ a, AllSlots Q (f a))
    (ans : ι → Bool) {k : ι} (hk : ¬ Q k) :
    (t.bindTree f).traceSlotInp ans k = t.traceSlotInp ans k := by
  induction t with
  | leaf a => simp [traceSlotInp_eq_none_of_not_allSlots (hf a) ans hk]
  | query slot _ _ ih =>
      simp only [BoxQueryTree.bindTree_query, BoxQueryTree.traceSlotInp_query]
      split_ifs <;> [rfl; exact ih (ans slot)]

private def wireStepTree {ι₁ ι₂ : Type*} (r₁ r₂ : Bool → Bool) (outComb : Bool → Bool → Bool)
    (T₁ : Bool → BoxQueryTree ι₁ Bool) (T₂ : Bool → BoxQueryTree ι₂ Bool) :
    BoxQueryTree (ι₁ ⊕ ι₂) Bool :=
  if r₁ false = r₁ true then
    ((T₁ (r₁ false)).mapSlot Sum.inl).bindTree fun a₁ ↦
      ((T₂ (r₂ a₁)).mapSlot Sum.inr).mapOut fun a₂ ↦ outComb a₁ a₂
  else
    ((T₂ (r₂ false)).mapSlot Sum.inr).bindTree fun a₂ ↦
      ((T₁ (r₁ a₂)).mapSlot Sum.inl).mapOut fun a₁ ↦ outComb a₁ a₂

private lemma wireStepTree_nonRepeating {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (r₁ r₂ : Bool → Bool) (outComb : Bool → Bool → Bool) {T₁ : Bool → BoxQueryTree ι₁ Bool}
    {T₂ : Bool → BoxQueryTree ι₂ Bool} (h₁ : ∀ b, (T₁ b).NonRepeating ∅)
    (h₂ : ∀ b, (T₂ b).NonRepeating ∅) : (wireStepTree r₁ r₂ outComb T₁ T₂).NonRepeating ∅ := by
  rw [wireStepTree]; split_ifs
  · exact nonRepeating_bindTree (allSlots_sumInl _)
      (fun _ ↦ by rw [allSlots_mapOut]; exact allSlots_sumInr _)
      (fun k hk ↦ by cases k <;> simp_all) (fun _ hk ↦ (Finset.notMem_empty _ hk).elim)
      (by simpa using (h₁ _).mapSlot Sum.inl_injective)
      (fun _ ↦ by simpa using (h₂ _).mapSlot Sum.inr_injective)
  · exact nonRepeating_bindTree (allSlots_sumInr _)
      (fun _ ↦ by rw [allSlots_mapOut]; exact allSlots_sumInl _)
      (fun k hk ↦ by cases k <;> simp_all) (fun _ hk ↦ (Finset.notMem_empty _ hk).elim)
      (by simpa using (h₂ _).mapSlot Sum.inr_injective)
      (fun _ ↦ by simpa using (h₁ _).mapSlot Sum.inl_injective)

private lemma wireStepTree_unique_pair {ι₁ ι₂ : Type*} (r₁ r₂ : Bool → Bool)
    (hnc : r₁ false = r₁ true ∨ r₂ false = r₂ true) (T₁ : Bool → BoxQueryTree ι₁ Bool)
    (T₂ : Bool → BoxQueryTree ι₂ Bool) (ans₁ : ι₁ → Bool) (ans₂ : ι₂ → Bool) :
    ∃! p : Bool × Bool,
      (T₁ (r₁ p.2)).evalTree ans₁ = p.1 ∧ (T₂ (r₂ p.1)).evalTree ans₂ = p.2 := by
  by_cases h1 : r₁ false = r₁ true
  · have hr1 (z : Bool) : r₁ z = r₁ false := by cases z <;> simp [h1]
    let p₁ := (T₁ (r₁ false)).evalTree ans₁; let p₂ := (T₂ (r₂ p₁)).evalTree ans₂
    refine ⟨(p₁, p₂), ⟨by simp [p₁, hr1], rfl⟩, fun ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ↦ ?_⟩
    have e1 : a₁ = p₁ := by dsimp only at ha₁; rw [← ha₁, hr1]
    subst e1; exact Prod.ext rfl ha₂.symm
  · have hr2 (z : Bool) : r₂ z = r₂ false := by cases z <;> simp [hnc.resolve_left h1]
    let p₂ := (T₂ (r₂ false)).evalTree ans₂; let p₁ := (T₁ (r₁ p₂)).evalTree ans₁
    refine ⟨(p₁, p₂), ⟨rfl, by simp [p₂, hr2]⟩, fun ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ↦ ?_⟩
    have e2 : a₂ = p₂ := by dsimp only at ha₂; rw [← ha₂, hr2]
    subst e2; exact Prod.ext ha₁.symm rfl

private lemma wireStepTree_eval_and_trace {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (r₁ r₂ : Bool → Bool) (hnc : r₁ false = r₁ true ∨ r₂ false = r₂ true)
    (outComb : Bool → Bool → Bool) (T₁ : Bool → BoxQueryTree ι₁ Bool)
    (T₂ : Bool → BoxQueryTree ι₂ Bool) (ans : (ι₁ ⊕ ι₂) → Bool) {a₁ a₂ : Bool}
    (ha₁ : (T₁ (r₁ a₂)).evalTree (ans ∘ Sum.inl) = a₁)
    (ha₂ : (T₂ (r₂ a₁)).evalTree (ans ∘ Sum.inr) = a₂) :
    (wireStepTree r₁ r₂ outComb T₁ T₂).evalTree ans = outComb a₁ a₂ ∧
      (∀ i₁, (wireStepTree r₁ r₂ outComb T₁ T₂).traceSlotInp ans (Sum.inl i₁) =
        (T₁ (r₁ a₂)).traceSlotInp (ans ∘ Sum.inl) i₁) ∧
      (∀ i₂, (wireStepTree r₁ r₂ outComb T₁ T₂).traceSlotInp ans (Sum.inr i₂) =
        (T₂ (r₂ a₁)).traceSlotInp (ans ∘ Sum.inr) i₂) := by
  rw [wireStepTree]; by_cases h1 : r₁ false = r₁ true
  · have hr1 (z : Bool) : r₁ z = r₁ false := by cases z <;> simp [h1]
    have ha₁' : (T₁ (r₁ false)).evalTree (ans ∘ Sum.inl) = a₁ := by rwa [← hr1 a₂]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
    simp only [BoxQueryTree.evalTree_bindTree, BoxQueryTree.evalTree_mapSlot,
      BoxQueryTree.evalTree_mapOut, ha₁', ha₂, true_and]
    exact ⟨fun i₁ ↦ by rw [traceSlotInp_bindTree_of_cont_not_allSlots _ (fun b ↦ by
        rw [allSlots_mapOut]; exact allSlots_sumInr _) ans (by simp),
        BoxQueryTree.traceSlotInp_mapSlot Sum.inl_injective, hr1 a₂],
      fun i₂ ↦ by rw [traceSlotInp_bindTree_of_not_allSlots (allSlots_sumInl _) _ ans (by simp),
        BoxQueryTree.evalTree_mapSlot, ha₁', BoxQueryTree.traceSlotInp_mapOut,
        BoxQueryTree.traceSlotInp_mapSlot Sum.inr_injective]⟩
  · have hr2 (z : Bool) : r₂ z = r₂ false := by cases z <;> simp [hnc.resolve_left h1]
    have ha₂' : (T₂ (r₂ false)).evalTree (ans ∘ Sum.inr) = a₂ := by rwa [← hr2 a₁]
    rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
    simp only [BoxQueryTree.evalTree_bindTree, BoxQueryTree.evalTree_mapSlot,
      BoxQueryTree.evalTree_mapOut, ha₂', ha₁, true_and]
    exact ⟨fun i₁ ↦ by rw [traceSlotInp_bindTree_of_not_allSlots (allSlots_sumInr _) _ ans
        (by simp), BoxQueryTree.evalTree_mapSlot, ha₂', BoxQueryTree.traceSlotInp_mapOut,
        BoxQueryTree.traceSlotInp_mapSlot Sum.inl_injective],
      fun i₂ ↦ by rw [traceSlotInp_bindTree_of_cont_not_allSlots _ (fun b ↦ by
        rw [allSlots_mapOut]; exact allSlots_sumInl _) ans (by simp),
        BoxQueryTree.traceSlotInp_mapSlot Sum.inr_injective, hr2 a₁]⟩

private lemma treeJointProb_wireStepTree {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (P : BinaryBox)
    (rA₁ rA₂ : Bool → Bool) (hA : rA₁ false = rA₁ true ∨ rA₂ false = rA₂ true)
    (f₃ : Bool → Bool → Bool) (rB₁ rB₂ : Bool → Bool)
    (hB : rB₁ false = rB₁ true ∨ rB₂ false = rB₂ true) (g₃ : Bool → Bool → Bool)
    (T₁ : Bool → BoxQueryTree ι₁ Bool) (T₂ : Bool → BoxQueryTree ι₂ Bool)
    (S₁ : Bool → BoxQueryTree ι₁ Bool) (S₂ : Bool → BoxQueryTree ι₂ Bool) (a b : Bool) :
    treeJointProb P (wireStepTree rA₁ rA₂ f₃ T₁ T₂) (wireStepTree rB₁ rB₂ g₃ S₁ S₂) a b =
      ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        treeJointProb P (T₁ (rA₁ a₂)) (S₁ (rB₁ b₂)) a₁ b₁ *
          treeJointProb P (T₂ (rA₂ a₁)) (S₂ (rB₂ b₁)) a₂ b₂ *
          (if a = f₃ a₁ a₂ then 1 else 0) * (if b = g₃ b₁ b₂ then 1 else 0) := by
  let piSum := Equiv.sumArrowEquivProdArrow ι₁ ι₂ Bool
  let F (q : (Bool × Bool) × (Bool × Bool))
      (p : ((ι₁ → Bool) × (ι₂ → Bool)) × ((ι₁ → Bool) × (ι₂ → Bool))) : ℝ :=
    if ((T₁ (rA₁ q.1.2)).evalTree p.1.1 = q.1.1 ∧ (T₂ (rA₂ q.1.1)).evalTree p.1.2 = q.1.2) ∧
        ((S₁ (rB₁ q.2.2)).evalTree p.2.1 = q.2.1 ∧ (S₂ (rB₂ q.2.1)).evalTree p.2.2 = q.2.2) ∧
        a = f₃ q.1.1 q.1.2 ∧ b = g₃ q.2.1 q.2.2 then
      (∏ i₁ : ι₁, P (((T₁ (rA₁ q.1.2)).traceSlotInp p.1.1 i₁).getD false)
        (((S₁ (rB₁ q.2.2)).traceSlotInp p.2.1 i₁).getD false) (p.1.1 i₁) (p.2.1 i₁)) *
      (∏ i₂ : ι₂, P (((T₂ (rA₂ q.1.1)).traceSlotInp p.1.2 i₂).getD false)
        (((S₂ (rB₂ q.2.1)).traceSlotInp p.2.2 i₂).getD false) (p.1.2 i₂) (p.2.2 i₂)) else 0
  rw [treeJointProb_def]
  trans ∑ p : ((ι₁ → Bool) × (ι₂ → Bool)) × ((ι₁ → Bool) × (ι₂ → Bool)),
      ∑ q : (Bool × Bool) × (Bool × Bool), F q p
  · rw [Fintype.sum_prod_type]
    refine Fintype.sum_equiv piSum _ _ fun ansA ↦ Fintype.sum_equiv piSum _ _ fun ansB ↦ ?_
    rcases wireStepTree_unique_pair rA₁ rA₂ hA T₁ T₂ (piSum ansA).1 (piSum ansA).2 with
      ⟨⟨a1s, a2s⟩, ⟨ha1s, ha2s⟩, ha_u⟩
    rcases wireStepTree_unique_pair rB₁ rB₂ hB S₁ S₂ (piSum ansB).1 (piSum ansB).2 with
      ⟨⟨b1s, b2s⟩, ⟨hb1s, hb2s⟩, hb_u⟩
    have hA_info := wireStepTree_eval_and_trace rA₁ rA₂ hA f₃ T₁ T₂ ansA ha1s ha2s
    have hB_info := wireStepTree_eval_and_trace rB₁ rB₂ hB g₃ S₁ S₂ ansB hb1s hb2s
    symm; rw [Finset.sum_eq_single ((a1s, a2s), (b1s, b2s))
      (fun q _ hq ↦ ite_eq_right_iff.mpr fun ⟨ha, hb, _⟩ ↦
        (hq (Prod.ext (ha_u q.1 ha) (hb_u q.2 hb))).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    dsimp only [F]; by_cases hres : f₃ a1s a2s = a ∧ g₃ b1s b2s = b
    · rw [ite_eq_left_iff.mpr fun h ↦
          (h ⟨⟨ha1s, ha2s⟩, ⟨hb1s, hb2s⟩, hres.1.symm, hres.2.symm⟩).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨hA_info.1.trans hres.1, hB_info.1.trans hres.2⟩).elim,
        Fintype.prod_sum_type]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i₁ _ ↦ by rw [hA_info.2.1 i₁, hB_info.2.1 i₁]; rfl)
        (Finset.prod_congr rfl fun i₂ _ ↦ by rw [hA_info.2.2 i₂, hB_info.2.2 i₂]; rfl)
    · rw [ite_eq_right_iff.mpr fun h ↦ (hres ⟨h.2.2.1.symm, h.2.2.2.symm⟩).elim,
        ite_eq_right_iff.mpr fun h ↦
          (hres ⟨hA_info.1.symm.trans h.1, hB_info.1.symm.trans h.2⟩).elim]
  · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦
      Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    dsimp only [F]; by_cases hab : a = f₃ a₁ a₂ ∧ b = g₃ b₁ b₂
    · simp only [hab, and_true, ↓reduceIte, treeJointProb_def, mul_one]; symm
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun ansA₁ _ ↦ Finset.sum_congr rfl fun ansA₂ _ ↦ ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun ansB₁ _ ↦ Finset.sum_congr rfl fun ansB₂ _ ↦ ?_
      by_cases h1a : (T₁ (rA₁ a₂)).evalTree ansA₁ = a₁ <;>
        by_cases h1b : (S₁ (rB₁ b₂)).evalTree ansB₁ = b₁ <;>
        by_cases h2a : (T₂ (rA₂ a₁)).evalTree ansA₂ = a₂ <;>
        by_cases h2b : (S₂ (rB₂ b₁)).evalTree ansB₂ = b₂ <;> simp [h1a, h1b, h2a, h2b]
    · simp only [hab, and_false, ↓reduceIte, Finset.sum_const_zero]
      by_cases ha : a = f₃ a₁ a₂
      · simp [ha, show b ≠ g₃ b₁ b₂ from fun h ↦ hab ⟨ha, h⟩]
      · simp [ha]

/-- Deterministic depth-2 box wirings preserve box simulatability when `P ∈ \mathcal{NS}`. -/
theorem simulates_detBoxProduct (d : DeterministicWiring) {P Q₁ Q₂ : BinaryBox}
    (_hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (hQ₁ : Simulates P Q₁) (hQ₂ : Simulates P Q₂) : Simulates P (detBoxProduct d Q₁ Q₂) := by
  rcases hQ₁ with ⟨σ₁, ι₁, _, _, _, w₁, tA₁, tB₁, hw10, hw11, hA₁, hB₁, hQ₁eq⟩
  rcases hQ₂ with ⟨σ₂, ι₂, _, _, _, w₂, tA₂, tB₂, hw20, hw21, hA₂, hB₂, hQ₂eq⟩
  refine ⟨σ₁ × σ₂, ι₁ ⊕ ι₂, inferInstance, inferInstance, inferInstance, fun s ↦ w₁ s.1 * w₂ s.2,
    fun s x ↦ wireStepTree (d.f₁ x) (d.f₂ x) (d.f₃ x) (tA₁ s.1) (tA₂ s.2),
    fun s y ↦ wireStepTree (d.g₁ y) (d.g₂ y) (d.g₃ y) (tB₁ s.1) (tB₂ s.2),
    fun s ↦ mul_nonneg (hw10 s.1) (hw20 s.2),
    by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hw21, mul_one, hw11],
    fun s _ ↦ wireStepTree_nonRepeating _ _ _ (hA₁ s.1) (hA₂ s.2),
    fun s _ ↦ wireStepTree_nonRepeating _ _ _ (hB₁ s.1) (hB₂ s.2), fun x y a b ↦ ?_⟩
  rw [detBoxProduct_apply]; simp_rw [hQ₁eq, hQ₂eq]
  let T (s : σ₁ × σ₂) (a₁ a₂ b₁ b₂ : Bool) : ℝ :=
    treeJointProb P (tA₁ s.1 (d.f₁ x a₂)) (tB₁ s.1 (d.g₁ y b₂)) a₁ b₁ *
      treeJointProb P (tA₂ s.2 (d.f₂ x a₁)) (tB₂ s.2 (d.g₂ y b₁)) a₂ b₂ *
      (if a = d.f₃ x a₁ a₂ then 1 else 0) * (if b = d.g₃ y b₁ b₂ then 1 else 0)
  have hterm (a₁ a₂ b₁ b₂ : Bool) :
      (∑ s₁, w₁ s₁ * treeJointProb P (tA₁ s₁ (d.f₁ x a₂)) (tB₁ s₁ (d.g₁ y b₂)) a₁ b₁) *
        (∑ s₂, w₂ s₂ * treeJointProb P (tA₂ s₂ (d.f₂ x a₁)) (tB₂ s₂ (d.g₂ y b₁)) a₂ b₂) *
        (if a = d.f₃ x a₁ a₂ then 1 else 0) * (if b = d.g₃ y b₁ b₂ then 1 else 0) =
      ∑ s : σ₁ × σ₂, (w₁ s.1 * w₂ s.2) * T s a₁ a₂ b₁ b₂ := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [T]; ring
  simp_rw [hterm]
  have hswap : (∑ a₁ : Bool, ∑ a₂ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        ∑ s : σ₁ × σ₂, (w₁ s.1 * w₂ s.2) * T s a₁ a₂ b₁ b₂) =
      ∑ s : σ₁ × σ₂, ∑ q : (Bool × Bool) × (Bool × Bool),
        (w₁ s.1 * w₂ s.2) * T s q.1.1 q.1.2 q.2.1 q.2.2 := by
    trans ∑ q : (Bool × Bool) × (Bool × Bool),
        ∑ s : σ₁ × σ₂, (w₁ s.1 * w₂ s.2) * T s q.1.1 q.1.2 q.2.1 q.2.2
    exacts [by simp only [Fintype.sum_prod_type], Finset.sum_comm]
  rw [hswap]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum, treeJointProb_wireStepTree P (d.f₁ x) (d.f₂ x) (d.noncyclic_left x)
    (d.f₃ x) (d.g₁ y) (d.g₂ y) (d.noncyclic_right y) (d.g₃ y)
    (tA₁ s.1) (tA₂ s.2) (tB₁ s.1) (tB₂ s.2) a b]
  simp only [Fintype.sum_prod_type, T]

/-- Mixed depth-2 box wirings preserve box simulatability when `P ∈ \mathcal{NS}`. -/
theorem simulates_boxProduct (W : MixedWiring) {P Q₁ Q₂ : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (hQ₁ : Simulates P Q₁) (hQ₂ : Simulates P Q₂) : Simulates P (boxProduct W Q₁ Q₂) := by
  rcases exists_convexComb_detBoxProduct_eq W with ⟨_, _, w, d, hw0, hw1, hbox⟩
  rw [hbox Q₁ Q₂]
  exact simulates_convex_comb hP w hw0 hw1 (fun i ↦ detBoxProduct (d i) Q₁ Q₂)
    fun i ↦ simulates_detBoxProduct (d i) hP hQ₁ hQ₂

/-- Every box in the wiring orbit of `P ∈ \mathcal{NS}` under `W` is simulated by `P`. -/
theorem simulates_of_mem_boxOrbit {W : MixedWiring} {P Q : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) (hQ : Q ∈ boxOrbit W P) : Simulates P Q := by
  have horbit (k : ℕ) : ∀ R ∈ orbitDepth W P k, Simulates P R := by
    induction k using Nat.strong_induction_on with | ind k ih =>
      rcases k with _ | _ | m
      · simp
      · intro R hR; rw [orbitDepth_one, Set.mem_singleton_iff] at hR
        rcases hR with rfl; exact simulates_refl R
      · intro R hR; rw [orbitDepth_succ W P (by omega)] at hR
        rcases Set.mem_iUnion₂.mp hR with ⟨l, hl, A, hA, B, hB, rfl⟩; rw [Finset.mem_Icc] at hl
        exact simulates_boxProduct W hP (ih l (by omega) A hA) (ih (m + 2 - l) (by omega) B hB)
  rcases mem_boxOrbit_iff.mp hQ with ⟨k, _, hk⟩; exact horbit k Q hk

/-- Every box in the convex hull of local boxes and all wiring orbits of `P ∈ \mathcal{NS}` is
simulated by `P`. -/
theorem simulates_of_mem_convexHull_local_union_orbits {P Q : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (hQ : Q ∈ convexHull ℝ
      (LocalCorrelations Bool Bool Bool Bool ∪ ⋃ W : MixedWiring, boxOrbit W P)) :
    Simulates P Q := by
  refine simulates_convexHull hP (fun R hR ↦ ?_) hQ
  rcases hR with hL | hO
  · exact simulates_of_mem_localCorrelations P hL
  · rcases Set.mem_iUnion.mp hO with ⟨W, hW⟩; exact simulates_of_mem_boxOrbit hP hW

end Simulation

section ProtocolsAndCollapse

/-- A randomized one-bit nonlocal-box-assisted communication protocol between Alice (holding
`x : X`) and Bob (holding `y : Y`) using shared randomness `σ` and adaptive non-repeating binary
box queries over slot type `ι`. Alice outputs a decision function `Bool → Bool` and Bob sends a
single classical bit `m : Bool`. -/
structure BoxOneBitProtocol (X Y : Type*) : Type _ where
  /-- Shared randomness index type. -/
  σ : Type
  /-- Shared nonlocal-box query slot index type. -/
  ι : Type
  [finσ : Fintype σ]
  [finι : Fintype ι]
  [decι : DecidableEq ι]
  /-- Probability distribution over shared randomness outcomes. -/
  w : σ → ℝ
  hw0 : ∀ s, 0 ≤ w s
  hw1 : ∑ s : σ, w s = 1
  /-- Alice's adaptive box query tree outputting a one-bit decoder `Bool → Bool`. -/
  tA : σ → X → BoxQueryTree ι (Bool → Bool)
  /-- Bob's adaptive box query tree outputting a single classical message bit `Bool`. -/
  tB : σ → Y → BoxQueryTree ι Bool
  nonrepA : ∀ s x, (tA s x).NonRepeating ∅
  nonrepB : ∀ s y, (tB s y).NonRepeating ∅

attribute [instance] BoxOneBitProtocol.finσ BoxOneBitProtocol.finι BoxOneBitProtocol.decι

/-- Acceptance probability `Π.prob P x y z` that protocol `Π` outputs `z : Bool` on inputs
`(x, y)` when instantiated with shared binary box `P`. -/
def BoxOneBitProtocol.prob {X Y : Type*} (prot : BoxOneBitProtocol X Y)
    (P : BinaryBox) (x : X) (y : Y) (z : Bool) : ℝ :=
  ∑ s : prot.σ, prot.w s *
    ∑ dec : Bool → Bool, ∑ m : Bool,
      if dec m = z then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0

/-- Definitional unfolding of `BoxOneBitProtocol.prob`. -/
theorem BoxOneBitProtocol.prob_def {X Y : Type*} (prot : BoxOneBitProtocol X Y) (P : BinaryBox)
    (x : X) (y : Y) (z : Bool) :
    prot.prob P x y z = ∑ s : prot.σ, prot.w s * ∑ dec : Bool → Bool, ∑ m : Bool,
      if dec m = z then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0 := by
  rw [BoxOneBitProtocol.prob.eq_1]

/-- Protocol output probabilities are nonnegative whenever `P` has nonnegative entries. -/
theorem BoxOneBitProtocol.prob_nonneg {X Y : Type*} (prot : BoxOneBitProtocol X Y) {P : BinaryBox}
    (hP : ∀ x y a b, 0 ≤ P x y a b) (x : X) (y : Y) (z : Bool) : 0 ≤ prot.prob P x y z := by
  rw [BoxOneBitProtocol.prob_def]
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (prot.hw0 s)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_)
  split_ifs; exacts [treeJointProb_nonneg hP _ _ _ _, le_rfl]

/-- For any no-signaling box `P`, the binary output probabilities of a protocol sum to `1`. -/
theorem BoxOneBitProtocol.prob_add_not_eq_one {X Y : Type*} (prot : BoxOneBitProtocol X Y)
    {P : BinaryBox} (hP : P ∈ NoSignalingSet Bool Bool Bool Bool) (x : X) (y : Y) :
    prot.prob P x y false + prot.prob P x y true = 1 := by
  rw [BoxOneBitProtocol.prob_def, BoxOneBitProtocol.prob_def, ← Finset.sum_add_distrib]
  have hs (s : prot.σ) :
      (∑ dec : Bool → Bool, ∑ m : Bool,
        if dec m = false then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0) +
      (∑ dec : Bool → Bool, ∑ m : Bool,
        if dec m = true then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0) = 1 := by
    simp only [← Finset.sum_add_distrib]
    trans ∑ dec : Bool → Bool, ∑ m : Bool, treeJointProb P (prot.tA s x) (prot.tB s y) dec m
    · exact Finset.sum_congr rfl fun dec _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        cases dec m <;> simp
    · exact sum_treeJointProb_eq_one hP (prot.nonrepA s x) (prot.nonrepB s y)
  simp_rw [← mul_add, hs, mul_one, prot.hw1]

/-- For fixed protocol `Π`, inputs `(x, y)`, and output bit `z`, the map `P ↦ Π.prob P x y z`
is continuous in the product topology on `BinaryBox`. -/
theorem continuous_boxOneBitProtocol_prob {X Y : Type*} (prot : BoxOneBitProtocol X Y)
    (x : X) (y : Y) (z : Bool) : Continuous fun P : BinaryBox ↦ prot.prob P x y z := by
  simp_rw [BoxOneBitProtocol.prob_def]
  refine continuous_finsetSum _ fun s _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦ ?_)
  split_ifs; exacts [continuous_treeJointProb _ _ _ _, continuous_const]

private def padLeaf {ι α : Type*} [DecidableEq ι] (out : α) (used : Finset ι) :
    List ι → BoxQueryTree ι α
  | [] => .leaf out
  | k :: ks => if k ∈ used then padLeaf out used ks
      else .query k false fun _ ↦ padLeaf out (insert k used) ks

private lemma padLeaf_nonRepeating {ι α : Type*} [DecidableEq ι] (out : α) (used : Finset ι)
    (L : List ι) : (padLeaf out used L).NonRepeating used := by
  induction L generalizing used with | nil => simp [padLeaf] | cons k _ ih =>
    dsimp only [padLeaf]; split_ifs with hk
    · exact ih used
    · rw [BoxQueryTree.nonRepeating_query]; exact ⟨hk, fun _ ↦ ih (insert k used)⟩

private lemma evalTree_padLeaf {ι α : Type*} [DecidableEq ι] (out : α) (used : Finset ι)
    (L : List ι) (ans : ι → Bool) : (padLeaf out used L).evalTree ans = out := by
  induction L generalizing used with | nil => simp [padLeaf] | cons _ _ ih =>
    dsimp only [padLeaf]; split_ifs; exacts [ih used, by simp [ih]]

private lemma traceSlotInp_padLeaf {ι α : Type*} [DecidableEq ι] (out : α) (used : Finset ι)
    (L : List ι) (ans : ι → Bool) {k : ι} (hku : k ∉ used) (hkL : k ∈ L) :
    (padLeaf out used L).traceSlotInp ans k = some false := by
  induction L generalizing used with | nil => simp at hkL | cons j _ ih =>
    dsimp only [padLeaf]; rcases List.mem_cons.mp hkL with rfl | hmem
    · simp [hku]
    · split_ifs
      · exact ih used hku hmem
      · rw [BoxQueryTree.traceSlotInp_query]; by_cases hkj : k = j
        · simp [hkj]
        · simp [hkj, ih (insert j used) (by simp [hku, hkj]) hmem]

private def padTree {ι α : Type*} [DecidableEq ι] (L : List ι) :
    BoxQueryTree ι α → Finset ι → BoxQueryTree ι α
  | .leaf out, used => padLeaf out used L
  | .query slot inp next, used => .query slot inp fun b ↦ padTree L (next b) (insert slot used)

private lemma padTree_nonRepeating {ι α : Type*} [DecidableEq ι] (t : BoxQueryTree ι α)
    (used : Finset ι) (L : List ι) (ht : t.NonRepeating used) :
    (padTree L t used).NonRepeating used := by
  induction t generalizing used with
  | leaf out => exact padLeaf_nonRepeating out used L
  | query _ _ _ ih =>
      dsimp only [padTree]; rw [BoxQueryTree.nonRepeating_query] at ht ⊢
      exact ⟨ht.1, fun b ↦ ih b _ (ht.2 b)⟩

private lemma evalTree_padTree {ι α : Type*} [DecidableEq ι] (t : BoxQueryTree ι α)
    (used : Finset ι) (L : List ι) (ans : ι → Bool) :
    (padTree L t used).evalTree ans = t.evalTree ans := by
  induction t generalizing used with
  | leaf out => exact evalTree_padLeaf out used L ans | query _ _ _ ih => simp [padTree, ih]

private lemma traceSlotInp_padTree {ι α : Type*} [DecidableEq ι] (t : BoxQueryTree ι α)
    (used : Finset ι) (L : List ι) (ht : t.NonRepeating used) (ans : ι → Bool) {k : ι}
    (hku : k ∉ used) (hkL : k ∈ L) :
    (padTree L t used).traceSlotInp ans k = some ((t.traceSlotInp ans k).getD false) := by
  induction t generalizing used with
  | leaf out => simpa [padTree] using traceSlotInp_padLeaf out used L ans hku hkL
  | query slot _ _ ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht; dsimp only [padTree]
      rw [BoxQueryTree.traceSlotInp_query, BoxQueryTree.traceSlotInp_query]
      by_cases hks : k = slot
      · simp [hks]
      · simp [hks, ih (ans slot) (insert slot used) (ht.2 (ans slot)) (by simp [hku, hks])]

private def expandTree {ι ι' α : Type*} (simTree : ι → Bool → BoxQueryTree ι' Bool) :
    BoxQueryTree ι α → BoxQueryTree (ι × ι') α
  | .leaf out => .leaf out
  | .query slot inp next =>
      ((simTree slot inp).mapSlot (Prod.mk slot)).bindTree fun ans_slot ↦
        expandTree simTree (next ans_slot)

private lemma allSlots_mono {ι α : Type*} {P Q : ι → Prop} {t : BoxQueryTree ι α}
    (hpq : ∀ k, P k → Q k) (ht : AllSlots P t) : AllSlots Q t := by
  induction t with
  | leaf _ => trivial | query _ _ _ ih => exact ⟨hpq _ ht.1, fun b ↦ ih b (ht.2 b)⟩

private lemma allSlots_bindTree {ι α β : Type*} {P : ι → Prop} {t : BoxQueryTree ι α}
    {f : α → BoxQueryTree ι β} (ht : AllSlots P t) (hf : ∀ a, AllSlots P (f a)) :
    AllSlots P (t.bindTree f) := by
  induction t with
  | leaf a => exact hf a | query _ _ _ ih => exact ⟨ht.1, fun b ↦ ih b (ht.2 b)⟩

private lemma allSlots_prodMk {ι ι' α : Type*} (P : ι → Prop) {slot : ι} (hs : P slot)
    (t : BoxQueryTree ι' α) :
    AllSlots (fun p : ι × ι' ↦ P p.1) (t.mapSlot (Prod.mk slot)) := by
  rw [allSlots_mapSlot]; induction t with | leaf _ => trivial | query _ _ _ ih => exact ⟨hs, ih⟩

private lemma allSlots_expandTree {ι ι' α : Type*} [DecidableEq ι]
    (simTree : ι → Bool → BoxQueryTree ι' Bool) (t : BoxQueryTree ι α) (used : Finset ι)
    (ht : t.NonRepeating used) :
    AllSlots (fun p : ι × ι' ↦ p.1 ∉ used) (expandTree simTree t) := by
  induction t generalizing used with | leaf _ => exact trivial | query slot inp _ ih =>
    rw [BoxQueryTree.nonRepeating_query] at ht
    exact allSlots_bindTree (allSlots_prodMk (fun q ↦ q ∉ used) ht.1 (simTree slot inp))
      fun b ↦ allSlots_mono (fun _ hp h ↦ hp (Finset.mem_insert_of_mem h))
        (ih b (insert slot used) (ht.2 b))

private lemma nonRepeating_bindTree_subset {ι α β : Type*} [DecidableEq ι] {P : ι → Prop}
    {t : BoxQueryTree ι α} {f : α → BoxQueryTree ι β} {S T : Finset ι} (ht : t.NonRepeating S)
    (hP : AllSlots P t) (hT : ∀ k, P k → k ∈ T) (hf : ∀ a, (f a).NonRepeating (S ∪ T)) :
    (t.bindTree f).NonRepeating S := by
  induction t generalizing S with
  | leaf a => exact (hf a).mono Finset.subset_union_left
  | query slot _ _ ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht
      rw [BoxQueryTree.bindTree_query, BoxQueryTree.nonRepeating_query]
      refine ⟨ht.1, fun b ↦ ih b (ht.2 b) (hP.2 b) fun a ↦ ?_⟩
      simpa [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right S (hT _ hP.1))]
        using hf a

private lemma nonRepeating_expandTree {ι ι' α : Type*} [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] (simTree : ι → Bool → BoxQueryTree ι' Bool)
    (hsim : ∀ k inp, (simTree k inp).NonRepeating ∅) (t : BoxQueryTree ι α) (used : Finset ι)
    (ht : t.NonRepeating used) : (expandTree simTree t).NonRepeating (used ×ˢ Finset.univ) := by
  induction t generalizing used with | leaf _ => exact trivial | query slot inp _ ih =>
    rw [BoxQueryTree.nonRepeating_query] at ht
    have hslot := allSlots_prodMk (fun q ↦ q = slot) rfl (simTree slot inp)
    have hnr : ((simTree slot inp).mapSlot (Prod.mk slot)).NonRepeating
        (used ×ˢ Finset.univ) := by
      rw [← Finset.empty_union (used ×ˢ (Finset.univ : Finset ι'))]
      exact nonRepeating_of_allSlots hslot
        (by simpa only [Finset.image_empty] using
          (hsim slot inp).mapSlot (Prod.mk_right_injective slot))
        (fun p hp heq ↦ ht.1 (heq ▸ (Finset.mem_product.mp hp).1))
    refine nonRepeating_bindTree_subset hnr hslot
      (fun _ hp ↦ Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hp, Finset.mem_univ _⟩)
      fun a ↦ ?_
    rw [show used ×ˢ (Finset.univ : Finset ι') ∪ {slot} ×ˢ Finset.univ =
        (insert slot used) ×ˢ Finset.univ by ext ⟨_, _⟩; simp [or_comm, eq_comm]]
    exact ih a (insert slot used) (ht.2 a)

private def simAns {ι ι' α : Type*} [DecidableEq ι]
    (simTree : ι → Bool → BoxQueryTree ι' Bool) (g : ι → ι' → Bool) :
    BoxQueryTree ι α → ι → Bool
  | .leaf _ => fun _ ↦ false
  | .query slot inp next =>
      let b := (simTree slot inp).evalTree (g slot)
      Function.update (simAns simTree g (next b)) slot b

private lemma simAns_eq_false_of_mem {ι ι' α : Type*} [DecidableEq ι]
    (simTree : ι → Bool → BoxQueryTree ι' Bool) (g : ι → ι' → Bool) (t : BoxQueryTree ι α)
    (used : Finset ι) (ht : t.NonRepeating used) {k : ι} (hk : k ∈ used) :
    simAns simTree g t k = false := by
  induction t generalizing used with | leaf _ => rfl | query slot _ _ ih =>
    rw [BoxQueryTree.nonRepeating_query] at ht; dsimp only [simAns]
    rw [Function.update_of_ne (show k ≠ slot from fun h ↦ ht.1 (h ▸ hk))]
    exact ih _ (insert slot used) (ht.2 _) (Finset.mem_insert_of_mem hk)

private lemma evalTree_expandTree {ι ι' α : Type*} [DecidableEq ι]
    (simTree : ι → Bool → BoxQueryTree ι' Bool) (g : ι → ι' → Bool) (t : BoxQueryTree ι α)
    (used : Finset ι) (ht : t.NonRepeating used) :
    (expandTree simTree t).evalTree (Function.uncurry g) = t.evalTree (simAns simTree g t) := by
  induction t generalizing used with | leaf _ => rfl | query slot inp next ih =>
    rw [BoxQueryTree.nonRepeating_query] at ht; dsimp only [expandTree, simAns]
    rw [BoxQueryTree.evalTree_bindTree, BoxQueryTree.evalTree_mapSlot,
      BoxQueryTree.evalTree_query]
    change (expandTree simTree (next ((simTree slot inp).evalTree (g slot)))).evalTree
        (Function.uncurry g) = _
    set b := (simTree slot inp).evalTree (g slot)
    rw [Function.update_self, evalTree_update_of_mem (ht.2 b) _ (Finset.mem_insert_self _ _)]
    exact ih b (insert slot used) (ht.2 b)

private lemma traceSlotInp_expandTree {ι ι' α : Type*} [DecidableEq ι] [DecidableEq ι']
    (simTree : ι → Bool → BoxQueryTree ι' Bool) (g : ι → ι' → Bool) (t : BoxQueryTree ι α)
    (used : Finset ι) (ht : t.NonRepeating used) {k : ι} (hk : k ∉ used) (i : ι') :
    (expandTree simTree t).traceSlotInp (Function.uncurry g) (k, i) =
      match t.traceSlotInp (simAns simTree g t) k with
      | none => none
      | some inp => (simTree k inp).traceSlotInp (g k) i := by
  induction t generalizing used with | leaf _ => simp [expandTree] | query slot inp next ih =>
    rw [BoxQueryTree.nonRepeating_query] at ht; dsimp only [expandTree, simAns]
    set b := (simTree slot inp).evalTree (g slot)
    rw [BoxQueryTree.traceSlotInp_query, Function.update_self]
    by_cases hks : k = slot
    · subst hks; simp only [↓reduceIte]
      rw [traceSlotInp_bindTree_of_cont_not_allSlots _ (fun a ↦ allSlots_expandTree simTree
          (next a) (insert k used) (ht.2 a)) (Function.uncurry g)
          (fun h ↦ h (Finset.mem_insert_self k used)),
        BoxQueryTree.traceSlotInp_mapSlot (Prod.mk_right_injective k)]; rfl
    · simp only [hks, ↓reduceIte]
      rw [traceSlotInp_bindTree_of_not_allSlots (allSlots_prodMk (fun q ↦ q = slot) rfl
          (simTree slot inp)) _ (Function.uncurry g) hks, BoxQueryTree.evalTree_mapSlot]
      change (expandTree simTree (next b)).traceSlotInp (Function.uncurry g) (k, i) = _
      rw [traceSlotInp_update_of_mem (ht.2 b) _ (Finset.mem_insert_self slot used)]
      exact ih b (insert slot used) (ht.2 b) (fun h ↦ (Finset.mem_insert.mp h).elim hks hk)

private lemma simAns_eq_iff {ι ι' α : Type*} [DecidableEq ι]
    (simTree : ι → Bool → BoxQueryTree ι' Bool) (g : ι → ι' → Bool) (t : BoxQueryTree ι α)
    (used : Finset ι) (ht : t.NonRepeating used)
    (hfull : ∀ f k, k ∉ used → ∃ inp, t.traceSlotInp f k = some inp) (ans : ι → Bool)
    (hans : ∀ k ∈ used, ans k = false) :
    simAns simTree g t = ans ↔
      ∀ k ∉ used, (simTree k ((t.traceSlotInp ans k).getD false)).evalTree (g k) = ans k := by
  induction t generalizing used ans with
  | leaf _ =>
      have hall (k : ι) : k ∈ used := by
        by_contra hk; rcases hfull ans k hk with ⟨_, hinp⟩; simp at hinp
      exact ⟨fun _ k hk ↦ (hk (hall k)).elim, fun _ ↦ funext fun k ↦ (hans k (hall k)).symm⟩
  | query slot inp next ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht; let ans' := Function.update ans slot false
      have hans' : ∀ k ∈ insert slot used, ans' k = false := fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hm
        · simp [ans']
        · simp [ans', show k ≠ slot from fun h ↦ ht.1 (h ▸ hm), hans k hm]
      have hfull_next (f : ι → Bool) (k : ι) (hk : k ∉ insert slot used) :
          ∃ inp', (next (ans slot)).traceSlotInp f k = some inp' := by
        rcases hfull (Function.update f slot (ans slot)) k
          (fun h ↦ hk (Finset.mem_insert_of_mem h)) with ⟨inp', hinp'⟩
        rw [BoxQueryTree.traceSlotInp_query, ite_eq_right_iff.mpr (fun (h : k = slot) ↦
            (hk (h ▸ Finset.mem_insert_self slot used)).elim), Function.update_self,
          traceSlotInp_update_of_mem (ht.2 _) f (Finset.mem_insert_self _ _)] at hinp'
        exact ⟨inp', hinp'⟩
      have htrace {k : ι} (hk : k ∉ insert slot used) :
          (next (ans slot)).traceSlotInp ans' k =
            (BoxQueryTree.query slot inp next).traceSlotInp ans k := by
        rw [BoxQueryTree.traceSlotInp_query, ite_eq_right_iff.mpr (fun (h : k = slot) ↦
          (hk (h ▸ Finset.mem_insert_self slot used)).elim)]
        exact traceSlotInp_update_of_mem (ht.2 _) ans (Finset.mem_insert_self _ _) false k
      have ih_eq := ih (ans slot) (insert slot used) (ht.2 _) hfull_next ans' hans'
      constructor
      · intro h k hku
        have hslot : (simTree slot inp).evalTree (g slot) = ans slot := by
          simpa [simAns] using congrFun h slot
        have hsub : simAns simTree g (next (ans slot)) = ans' := by
          ext j; by_cases hj : j = slot
          · subst hj; simp [ans', simAns_eq_false_of_mem simTree g _ (insert j used)
              (ht.2 _) (Finset.mem_insert_self j used)]
          · simpa [simAns, Function.update_of_ne hj, hslot, ans', hj] using congrFun h j
        by_cases hks : k = slot
        · subst hks; simpa using hslot
        · have hk' : k ∉ insert slot used := fun hm ↦ (Finset.mem_insert.mp hm).elim hks hku
          simpa [ans', hks, htrace hk'] using (ih_eq.mp hsub) k hk'
      · intro h
        have hslot : (simTree slot inp).evalTree (g slot) = ans slot := by simpa using h slot ht.1
        have hsub : simAns simTree g (next (ans slot)) = ans' := ih_eq.mpr fun k hkins ↦ by
          have hne : k ≠ slot := fun e ↦ hkins (e ▸ Finset.mem_insert_self slot used)
          rw [htrace hkins]
          simpa [ans', hne] using h k (fun hm ↦ hkins (Finset.mem_insert_of_mem hm))
        ext k; by_cases hk : k = slot
        · subst hk; simpa [simAns] using hslot
        · simp [simAns, hslot, hsub, ans']

private lemma simAns_padTree_eq_iff {ι ι' α : Type*} [DecidableEq ι]
    (sim : ι → Bool → BoxQueryTree ι' Bool) (g : ι → ι' → Bool) (t : BoxQueryTree ι α)
    (ht : t.NonRepeating ∅) (L : List ι) (hmemL : ∀ k, k ∈ L) (ans : ι → Bool) :
    simAns sim g (padTree L t ∅) = ans ↔
      ∀ k, (sim k ((t.traceSlotInp ans k).getD false)).evalTree (g k) = ans k := by
  rw [simAns_eq_iff sim g (padTree L t ∅) ∅ (padTree_nonRepeating t ∅ L ht)
    (fun f k _ ↦ ⟨_, traceSlotInp_padTree t ∅ L ht f (Finset.notMem_empty k) (hmemL k)⟩)
    ans (by simp)]
  refine forall_congr' fun k ↦ by
    rw [traceSlotInp_padTree t ∅ L ht ans (Finset.notMem_empty k) (hmemL k)]
    simp [Finset.notMem_empty]

private lemma sum_fun_prod_eq_prod_sum {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Fintype β] (H : ι → α → β → ℝ) :
    (∑ gA : ι → α, ∑ gB : ι → β, ∏ k : ι, H k (gA k) (gB k)) =
      ∏ k : ι, ∑ rA : α, ∑ rB : β, H k rA rB := by
  let eG : (ι → α × β) ≃ (ι → α) × (ι → β) :=
    ⟨fun g ↦ (fun k ↦ (g k).1, fun k ↦ (g k).2), fun p k ↦ (p.1 k, p.2 k), fun _ ↦ rfl,
      fun _ ↦ rfl⟩
  rw [← Fintype.sum_prod_type (f := fun p : (ι → α) × (ι → β) ↦ ∏ k : ι, H k (p.1 k) (p.2 k)),
    ← Fintype.sum_equiv eG (fun g ↦ ∏ k : ι, H k (g k).1 (g k).2)
      (fun p : (ι → α) × (ι → β) ↦ ∏ k : ι, H k (p.1 k) (p.2 k)) (fun _ ↦ rfl),
    ← Fintype.prod_sum (fun (k : ι) (r : α × β) ↦ H k r.1 r.2)]
  exact Finset.prod_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private lemma treeJointProb_expandTree_padTree {ι ι_sim α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι_sim] [DecidableEq ι_sim] [DecidableEq α] [DecidableEq β] (P : BinaryBox)
    (simA simB : ι → Bool → BoxQueryTree ι_sim Bool) (tA : BoxQueryTree ι α)
    (tB : BoxQueryTree ι β) (htA : tA.NonRepeating ∅) (htB : tB.NonRepeating ∅)
    (L : List ι) (hmemL : ∀ k, k ∈ L) (a : α) (b : β) :
    treeJointProb P (expandTree simA (padTree L tA ∅))
        (expandTree simB (padTree L tB ∅)) a b =
      ∑ ansA : ι → Bool, ∑ ansB : ι → Bool,
        if tA.evalTree ansA = a ∧ tB.evalTree ansB = b then
          ∏ k : ι, treeJointProb P (simA k ((tA.traceSlotInp ansA k).getD false))
            (simB k ((tB.traceSlotInp ansB k).getD false)) (ansA k) (ansB k) else 0 := by
  classical
  let tAp := padTree L tA ∅; let tBp := padTree L tB ∅
  have htAp_nr : tAp.NonRepeating ∅ := padTree_nonRepeating tA ∅ L htA
  have htBp_nr : tBp.NonRepeating ∅ := padTree_nonRepeating tB ∅ L htB
  let eCur := Equiv.curry ι ι_sim Bool
  let body (gA gB : ι → ι_sim → Bool) (ansA ansB : ι → Bool) : ℝ :=
    if (simAns simA gA tAp = ansA ∧ simAns simB gB tBp = ansB) ∧
        ((expandTree simA tAp).evalTree (Function.uncurry gA) = a ∧
          (expandTree simB tBp).evalTree (Function.uncurry gB) = b) then
      ∏ p : ι × ι_sim, P (((expandTree simA tAp).traceSlotInp (Function.uncurry gA) p).getD false)
        (((expandTree simB tBp).traceSlotInp (Function.uncurry gB) p).getD false)
        (Function.uncurry gA p) (Function.uncurry gB p) else 0
  rw [treeJointProb_def]
  trans ∑ gA : ι → ι_sim → Bool, ∑ gB : ι → ι_sim → Bool,
      ∑ ansA : ι → Bool, ∑ ansB : ι → Bool, body gA gB ansA ansB
  · refine Fintype.sum_equiv eCur _ _ fun ansA' ↦ Fintype.sum_equiv eCur _ _ fun ansB' ↦ ?_
    symm; dsimp only [body]
    rw [Finset.sum_eq_single (simAns simA (eCur ansA') tAp) (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim), Finset.sum_eq_single
        (simAns simB (eCur ansB') tBp) (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [show Function.uncurry (eCur ansA') = ansA' from rfl,
      show Function.uncurry (eCur ansB') = ansB' from rfl, tAp, tBp]
  · have hswap : (∑ gA : ι → ι_sim → Bool, ∑ gB : ι → ι_sim → Bool,
          ∑ ansA : ι → Bool, ∑ ansB : ι → Bool, body gA gB ansA ansB) =
        ∑ ansA : ι → Bool, ∑ ansB : ι → Bool,
          ∑ gA : ι → ι_sim → Bool, ∑ gB : ι → ι_sim → Bool, body gA gB ansA ansB := by
      trans ∑ q : (ι → ι_sim → Bool) × (ι → ι_sim → Bool),
          ∑ p : (ι → Bool) × (ι → Bool), body q.1 q.2 p.1 p.2
      exacts [by simp only [Fintype.sum_prod_type],
        by rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]]
    rw [hswap]; refine Finset.sum_congr rfl fun ansA _ ↦ Finset.sum_congr rfl fun ansB _ ↦ ?_
    by_cases hev : tA.evalTree ansA = a ∧ tB.evalTree ansB = b
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hev).elim)]
      let H (k : ι) (rA rB : ι_sim → Bool) : ℝ :=
        if (simA k ((tA.traceSlotInp ansA k).getD false)).evalTree rA = ansA k ∧
            (simB k ((tB.traceSlotInp ansB k).getD false)).evalTree rB = ansB k then
          ∏ i : ι_sim,
            P (((simA k ((tA.traceSlotInp ansA k).getD false)).traceSlotInp rA i).getD false)
              (((simB k ((tB.traceSlotInp ansB k).getD false)).traceSlotInp rB i).getD false)
              (rA i) (rB i) else 0
      trans ∑ gA : ι → ι_sim → Bool, ∑ gB : ι → ι_sim → Bool, ∏ k : ι, H k (gA k) (gB k)
      · refine Finset.sum_congr rfl fun gA _ ↦ Finset.sum_congr rfl fun gB _ ↦ ?_
        have hsA' := simAns_padTree_eq_iff simA gA tA htA L hmemL ansA
        have hsB' := simAns_padTree_eq_iff simB gB tB htB L hmemL ansB
        dsimp only [body]; by_cases hcond : simAns simA gA tAp = ansA ∧ simAns simB gB tBp = ansB
        · have hevAB : (expandTree simA tAp).evalTree (Function.uncurry gA) = a ∧
              (expandTree simB tBp).evalTree (Function.uncurry gB) = b := by
            rwa [evalTree_expandTree simA gA tAp ∅ htAp_nr, hcond.1, evalTree_padTree,
              evalTree_expandTree simB gB tBp ∅ htBp_nr, hcond.2, evalTree_padTree]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hcond, hevAB⟩).elim), Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun k _ ↦ ?_; dsimp only [H]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hsA'.mp hcond.1 k, hsB'.mp hcond.2 k⟩).elim)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [traceSlotInp_expandTree simA gA tAp ∅ htAp_nr (Finset.notMem_empty k) i,
            traceSlotInp_expandTree simB gB tBp ∅ htBp_nr (Finset.notMem_empty k) i, hcond.1,
            hcond.2, traceSlotInp_padTree tA ∅ L htA ansA (Finset.notMem_empty k) (hmemL k),
            traceSlotInp_padTree tB ∅ L htB ansB (Finset.notMem_empty k) (hmemL k)]; rfl
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h.1).elim)]
          have hnot : ¬ ((∀ k, (simA k ((tA.traceSlotInp ansA k).getD false)).evalTree
                (gA k) = ansA k) ∧ (∀ k, (simB k ((tB.traceSlotInp ansB k).getD false)).evalTree
                (gB k) = ansB k)) := fun ⟨ha, hb⟩ ↦ hcond ⟨hsA'.mpr ha, hsB'.mpr hb⟩
          rw [not_and_or] at hnot
          rcases hnot with hnot | hnot <;> push Not at hnot <;> rcases hnot with ⟨k, hk⟩ <;>
            exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [H, hk])).symm
      · rw [sum_fun_prod_eq_prod_sum H]
        exact Finset.prod_congr rfl fun _ _ ↦ by rw [treeJointProb_def]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hev h).elim)]
      refine Finset.sum_eq_zero fun gA _ ↦ Finset.sum_eq_zero fun gB _ ↦
        ite_eq_right_iff.mpr fun ⟨hcond, hev'⟩ ↦ (hev ?_).elim
      rwa [evalTree_expandTree simA gA tAp ∅ htAp_nr, hcond.1, evalTree_padTree,
        evalTree_expandTree simB gB tBp ∅ htBp_nr, hcond.2, evalTree_padTree] at hev'

/-- Given a simulation `Simulates P Q`, any 1-bit communication protocol `Π` using box `Q` can
be pulled back to a 1-bit communication protocol `Π'` using box `P` with identical output
probabilities on every input pair `(x, y)` and output bit `z`. -/
theorem BoxOneBitProtocol.pullback {X Y : Type*} (prot : BoxOneBitProtocol X Y)
    {P Q : BinaryBox} (hPQ : Simulates P Q) :
    ∃ prot' : BoxOneBitProtocol X Y, ∀ x y z, prot'.prob P x y z = prot.prob Q x y z := by
  classical
  rcases hPQ with ⟨σ_sim, ι_sim, _, _, _, w_sim, tA_sim, tB_sim, hw0, hw1, hA_sim, hB_sim, hQeq⟩
  let L : List prot.ι := (Finset.univ : Finset prot.ι).toList
  have hmemL (k : prot.ι) : k ∈ L := Finset.mem_toList.mpr (Finset.mem_univ k)
  let prot' : BoxOneBitProtocol X Y :=
    { σ := prot.σ × (prot.ι → σ_sim), ι := prot.ι × ι_sim
      w := fun p ↦ prot.w p.1 * ∏ k : prot.ι, w_sim (p.2 k)
      hw0 := fun p ↦ mul_nonneg (prot.hw0 p.1) (Finset.prod_nonneg fun k _ ↦ hw0 (p.2 k))
      hw1 := by
        rw [Fintype.sum_prod_type]
        have hprod : ∑ u : prot.ι → σ_sim, ∏ k : prot.ι, w_sim (u k) = 1 := by
          rw [← Fintype.prod_sum (fun (_ : prot.ι) s ↦ w_sim s)]
          exact Finset.prod_eq_one fun _ _ ↦ hw1
        simp_rw [← Finset.mul_sum, hprod, mul_one, prot.hw1]
      tA := fun p x ↦ expandTree (fun k inp ↦ tA_sim (p.2 k) inp) (padTree L (prot.tA p.1 x) ∅)
      tB := fun p y ↦ expandTree (fun k inp ↦ tB_sim (p.2 k) inp) (padTree L (prot.tB p.1 y) ∅)
      nonrepA := fun p x ↦ by
        simpa only [Finset.empty_product] using nonRepeating_expandTree _
          (fun k inp ↦ hA_sim (p.2 k) inp) _ ∅ (padTree_nonRepeating _ ∅ L (prot.nonrepA p.1 x))
      nonrepB := fun p y ↦ by
        simpa only [Finset.empty_product] using nonRepeating_expandTree _
          (fun k inp ↦ hB_sim (p.2 k) inp) _ ∅ (padTree_nonRepeating _ ∅ L (prot.nonrepB p.1 y)) }
  refine ⟨prot', fun x y z ↦ ?_⟩
  rw [BoxOneBitProtocol.prob_def, BoxOneBitProtocol.prob_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [prot']
  simp_rw [treeJointProb_expandTree_padTree P _ _ (prot.tA s x) (prot.tB s y)
    (prot.nonrepA s x) (prot.nonrepB s y) L hmemL, mul_assoc, ← Finset.mul_sum]
  refine congrArg (prot.w s * ·) ?_; simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun dec _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs
  · rw [treeJointProb_def, Finset.sum_comm]; refine Finset.sum_congr rfl fun ansA _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ansB _ ↦ ?_; split_ifs
    · simp only [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun k u_k ↦ w_sim u_k *
        treeJointProb P (tA_sim u_k (((prot.tA s x).traceSlotInp ansA k).getD false))
          (tB_sim u_k (((prot.tB s y).traceSlotInp ansB k).getD false)) (ansA k) (ansB k))]
      exact Finset.prod_congr rfl fun k _ ↦ (hQeq _ _ _ _).symm
    · simp
  · simp

/-- A binary box `P` **collapses communication complexity** (`CollapsesCC P`) if every Boolean
function `f : Hypercube n × Hypercube m → Bool` can be computed with bounded error `p > 1 / 2`
using only `1` classical bit of communication and arbitrary non-repeating shared queries
to `P`. -/
def CollapsesCC (P : BinaryBox) : Prop :=
  ∃ p : ℝ, (1 / 2 : ℝ) < p ∧ ∀ (n m : ℕ) (f : Hypercube n × Hypercube m → Bool),
    ∃ prot : BoxOneBitProtocol (Hypercube n) (Hypercube m), ∀ x y, p ≤ prot.prob P x y (f (x, y))

/-- Definitional unfolding of `CollapsesCC`. -/
theorem collapsesCC_def (P : BinaryBox) :
    CollapsesCC P = (∃ p : ℝ, (1 / 2 : ℝ) < p ∧
      ∀ (n m : ℕ) (f : Hypercube n × Hypercube m → Bool),
        ∃ prot : BoxOneBitProtocol (Hypercube n) (Hypercube m),
          ∀ x y, p ≤ prot.prob P x y (f (x, y))) := by
  rw [CollapsesCC.eq_1]

/-- Characterization of `CollapsesCC`. -/
@[simp, grind =] theorem collapsesCC_iff {P : BinaryBox} :
    CollapsesCC P ↔ ∃ p : ℝ, (1 / 2 : ℝ) < p ∧
      ∀ (n m : ℕ) (f : Hypercube n × Hypercube m → Bool),
        ∃ prot : BoxOneBitProtocol (Hypercube n) (Hypercube m),
          ∀ x y, p ≤ prot.prob P x y (f (x, y)) := by
  rw [collapsesCC_def]

/-- If `P` simulates `Q` and `Q` collapses communication complexity, then `P` collapses
communication complexity. -/
theorem collapsesCC_of_simulates {P Q : BinaryBox} (h : Simulates P Q) (hQ : CollapsesCC Q) :
    CollapsesCC P := by
  rw [collapsesCC_iff] at hQ ⊢; rcases hQ with ⟨p, hp, hprot⟩
  refine ⟨p, hp, fun n m f ↦ ?_⟩; rcases hprot n m f with ⟨prot, hprob⟩
  rcases prot.pullback h with ⟨prot', heq⟩; exact ⟨prot', fun x y ↦ by rw [heq]; exact hprob x y⟩

/-- If a box `Q` in the convex hull of local correlations and all wiring orbits of
`P ∈ \mathcal{NS}` collapses communication complexity, then `P` collapses communication
complexity. -/
theorem collapsesCC_of_mem_convexHull_local_union_orbits {P Q : BinaryBox}
    (hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    (hQ : Q ∈ convexHull ℝ
      (LocalCorrelations Bool Bool Bool Bool ∪ ⋃ W : MixedWiring, boxOrbit W P))
    (hcQ : CollapsesCC Q) : CollapsesCC P :=
  collapsesCC_of_simulates (simulates_of_mem_convexHull_local_union_orbits hP hQ) hcQ

/-- If `P = lam • R + (1 - lam) • L` with `L ∈ \mathcal{L}`, `R ∈ \mathcal{NS}`, and
`lam ∈ [0, 1]`, and `P` collapses communication complexity, then `R` also collapses communication
complexity. -/
theorem collapsesCC_of_convexCone {P R : BinaryBox} (_hP : P ∈ NoSignalingSet Bool Bool Bool Bool)
    {L : BinaryBox} (hL : L ∈ LocalCorrelations Bool Bool Bool Bool) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hcomb : P = lam • R + (1 - lam) • L)
    (hR : R ∈ NoSignalingSet Bool Bool Bool Bool) (hcP : CollapsesCC P) : CollapsesCC R := by
  let S : Set BinaryBox := LocalCorrelations Bool Bool Bool Bool ∪ ⋃ W : MixedWiring, boxOrbit W R
  have hmemP : P ∈ convexHull ℝ S := by
    rw [hcomb]
    exact (convex_convexHull ℝ S)
      (subset_convexHull ℝ S <| Set.mem_union_right _ <| Set.mem_iUnion.mpr
        ⟨toMixedWiring bsWiring,
          mem_boxOrbit_iff.mpr ⟨1, by omega, by rw [orbitDepth_one]; exact Set.mem_singleton R⟩⟩)
      (subset_convexHull ℝ S <| Set.mem_union_left _ hL)
      hlam0 (sub_nonneg.mpr hlam1) (add_sub_cancel _ _)
  exact collapsesCC_of_mem_convexHull_local_union_orbits hR hmemP hcP

private def listXor {ι : Type*} (ans : ι → Bool) : List ι → Bool
  | [] => false | k :: ks => xor (ans k) (listXor ans ks)

private lemma listXor_xor {ι : Type*} (f g : ι → Bool) (L : List ι) :
    xor (listXor f L) (listXor g L) = listXor (fun k ↦ xor (f k) (g k)) L := by
  induction L with | nil => rfl | cons k _ ih =>
    simp only [listXor, ← ih]
    cases f k <;> cases g k <;> cases listXor f _ <;> cases listXor g _ <;> rfl

private lemma listXor_eq_false {ι : Type*} {h : ι → Bool} {L : List ι}
    (hzero : ∀ k ∈ L, h k = false) : listXor h L = false := by
  induction L with | nil => rfl | cons k _ ih =>
    simp [listXor, hzero k List.mem_cons_self, ih fun j hj ↦ hzero j (by simp [hj])]

private lemma listXor_eq_of_mem_of_nodup {ι : Type*} {h : ι → Bool} {L : List ι}
    (hnd : L.Nodup) {y : ι} (hy : y ∈ L) (hzero : ∀ k ≠ y, h k = false) :
    listXor h L = h y := by
  induction L with | nil => simp at hy | cons k _ ih =>
    rw [List.nodup_cons] at hnd; rcases List.mem_cons.mp hy with rfl | hmem
    · simp [listXor, listXor_eq_false fun j hj ↦ hzero j fun heq ↦ hnd.1 (heq ▸ hj)]
    · simp [listXor, hzero k (fun heq ↦ hnd.1 (heq ▸ hmem)), ih hnd.2 hmem]

private def xorQueryTree {ι : Type*} (inpFn : ι → Bool) (acc : Bool) :
    List ι → BoxQueryTree ι Bool
  | [] => .leaf acc
  | k :: ks => .query k (inpFn k) fun b ↦ xorQueryTree inpFn (xor acc b) ks

private lemma xorQueryTree_nonRepeating {ι : Type*} [DecidableEq ι] (inpFn : ι → Bool)
    (acc : Bool) (L : List ι) (hnd : L.Nodup) (used : Finset ι) (hdisj : ∀ k ∈ L, k ∉ used) :
    (xorQueryTree inpFn acc L).NonRepeating used := by
  induction L generalizing acc used with | nil => exact trivial | cons k _ ih =>
    rw [List.nodup_cons] at hnd; dsimp only [xorQueryTree]; rw [BoxQueryTree.nonRepeating_query]
    exact ⟨hdisj k List.mem_cons_self, fun _ ↦ ih _ hnd.2 (insert k used) fun j hj ↦ by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun heq ↦ hnd.1 (heq ▸ hj), hdisj j (List.mem_cons_of_mem _ hj)⟩⟩

private lemma evalTree_xorQueryTree {ι : Type*} (inpFn : ι → Bool) (acc : Bool)
    (L : List ι) (ans : ι → Bool) :
    (xorQueryTree inpFn acc L).evalTree ans = xor acc (listXor ans L) := by
  induction L generalizing acc with | nil => simp [xorQueryTree, listXor] | cons k _ ih =>
    simp only [xorQueryTree, BoxQueryTree.evalTree_query, listXor, ih]
    cases acc <;> cases ans k <;> cases listXor ans _ <;> rfl

private lemma traceSlotInp_xorQueryTree {ι : Type*} [DecidableEq ι] (inpFn : ι → Bool)
    (acc : Bool) (L : List ι) (hnd : L.Nodup) (ans : ι → Bool) {k : ι} (hk : k ∈ L) :
    (xorQueryTree inpFn acc L).traceSlotInp ans k = some (inpFn k) := by
  induction L generalizing acc with | nil => simp at hk | cons j _ ih =>
    rw [List.nodup_cons] at hnd; dsimp only [xorQueryTree]; rw [BoxQueryTree.traceSlotInp_query]
    rcases List.mem_cons.mp hk with rfl | hmem
    · simp
    · simp [show k ≠ j from fun heq ↦ hnd.1 (heq ▸ hmem), ih _ hnd.2 hmem]

/-- **van Dam's theorem (1999)**: The Popescu--Rohrlich box `prBox` collapses communication
complexity with exact success probability `1 > 1 / 2`. -/
theorem collapsesCC_prBox : CollapsesCC prBox := by
  rw [collapsesCC_iff]; refine ⟨1, by norm_num, fun n m f ↦ ?_⟩
  let L : List (Hypercube m) := (Finset.univ : Finset (Hypercube m)).toList
  have hnd : L.Nodup := Finset.nodup_toList _
  have hmem (y₀ : Hypercube m) : y₀ ∈ L := Finset.mem_toList.mpr (Finset.mem_univ y₀)
  let prot : BoxOneBitProtocol (Hypercube n) (Hypercube m) :=
    { σ := Unit, ι := Hypercube m, w := fun _ ↦ 1, hw0 := fun _ ↦ zero_le_one, hw1 := by simp
      tA := fun _ x ↦ (xorQueryTree (fun y₀ ↦ f (x, y₀)) false L).mapOut fun acc mB ↦ xor acc mB
      tB := fun _ y ↦ xorQueryTree (fun y₀ ↦ decide (y = y₀)) false L
      nonrepA := fun _ _ ↦ by rw [BoxQueryTree.nonRepeating_mapOut]; exact
        xorQueryTree_nonRepeating _ false L hnd ∅ fun _ _ ↦ Finset.notMem_empty _
      nonrepB := fun _ _ ↦ xorQueryTree_nonRepeating _ false L hnd ∅ fun _ _ ↦
        Finset.notMem_empty _ }
  refine ⟨prot, fun x y ↦ ?_⟩
  have hzero : prot.prob prBox x y (!(f (x, y))) = 0 := by
    rw [BoxOneBitProtocol.prob_def, Fintype.sum_unique, one_mul]
    refine Finset.sum_eq_zero fun dec _ ↦ Finset.sum_eq_zero fun msg _ ↦ ?_
    split_ifs with hdm; swap; · rfl
    rw [treeJointProb_def]; refine Finset.sum_eq_zero fun ansA _ ↦
      Finset.sum_eq_zero fun ansB _ ↦ ?_; split_ifs with hev; swap; · rfl
    by_contra hnz
    have hk_all (k : Hypercube m) : xor (ansA k) (ansB k) = (f (x, k) && decide (y = k)) := by
      have hk0 : prBox (((prot.tA () x).traceSlotInp ansA k).getD false)
          (((prot.tB () y).traceSlotInp ansB k).getD false) (ansA k) (ansB k) ≠ 0 :=
        fun hz ↦ hnz (Finset.prod_eq_zero (Finset.mem_univ k) hz)
      have htA : ((prot.tA () x).traceSlotInp ansA k).getD false = f (x, k) := by
        simp [prot, traceSlotInp_xorQueryTree _ false L hnd ansA (hmem k)]
      have htB : ((prot.tB () y).traceSlotInp ansB k).getD false = decide (y = k) := by
        simp [prot, traceSlotInp_xorQueryTree _ false L hnd ansB (hmem k)]
      rw [htA, htB, prBox_apply] at hk0
      by_contra hneq; exact hk0 (ite_eq_right_iff.mpr (fun h ↦ (hneq h).elim))
    have hdec_msg : dec msg = f (x, y) := by
      rw [← hev.1, ← hev.2]
      have htA_eval : (prot.tA () x).evalTree ansA =
          fun mB ↦ xor ((xorQueryTree (fun y₀ ↦ f (x, y₀)) false L).evalTree ansA) mB := by
        simp [prot]
      rw [htA_eval]
      change xor ((xorQueryTree (fun y₀ ↦ f (x, y₀)) false L).evalTree ansA)
          ((xorQueryTree (fun y₀ ↦ decide (y = y₀)) false L).evalTree ansB) = f (x, y)
      rw [evalTree_xorQueryTree, evalTree_xorQueryTree, Bool.false_xor, Bool.false_xor,
        listXor_xor, show listXor (fun k ↦ xor (ansA k) (ansB k)) L =
          listXor (fun k ↦ f (x, k) && decide (y = k)) L from
          congrArg (listXor · L) (funext hk_all),
        listXor_eq_of_mem_of_nodup hnd (hmem y) (fun k hne ↦ by simp [Ne.symm hne])]; simp
    rw [hdec_msg] at hdm; cases f (x, y) <;> simp at hdm
  have hsum := prot.prob_add_not_eq_one prBox_mem_noSignalingSet x y
  cases hf : f (x, y) <;> simp only [hf, Bool.not_false, Bool.not_true] at hzero <;> linarith

end ProtocolsAndCollapse

end CommunicationComplexity

end
