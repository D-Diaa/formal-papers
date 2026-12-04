module

public import PaperLib.Order.Filter.RudinKeisler
public import PaperLib.Order.Filter.OrderedUnion.Ultrafilter

import Mathlib.Topology.Algebra.Semigroup

/-!
# Min and Max Projections of Ordered-Union Ultrafilters on $\mathrm{FIN}$

This module establishes the Rudin–Keisler nonisomorphism and prescribed-projection realization
theorems for the `min` and `max` pushforwards (`PaperLib.Ultrafilter.minMap`,
`PaperLib.Ultrafilter.maxMap`) of ordered-union ultrafilters on $\mathrm{FIN}$
(`PaperLib.Order.FinNat`), following Blass (1987 `[MR891244]`, Theorems 4.1 and 5.1):

1. **Min/max compatibility of infinite block sequences
   (`PaperLib.Order.FinBlockSeq.IsMinMaxCompatible`)**:
   - `B.IsMinMaxCompatible V₀ V₁` holds when `Set.range B.minAt ∈ V₀` and `Set.range B.maxAt ∈ V₁`.
   - Closure under `FinBlockSeq.singletons` (`isMinMaxCompatible_singletons`), tails of free
     ultrafilters (`IsMinMaxCompatible.tailAfter`), and spans in any ultrafilter on `FinNat`
     (`PaperLib.Ultrafilter.isMinMaxCompatible_of_span_mem`).
   - Relative Hindman dichotomy preserving `IsMinMaxCompatible` for Rudin–Keisler nonisomorphic
     selective ultrafilters `V₀, V₁` (`exists_le_monochromatic_of_isMinMaxCompatible`).
2. **Rudin–Keisler nonisomorphism of `minMap` and `maxMap`**:
   - `PaperLib.Ultrafilter.IsOrderedUnion.not_rudinKeislerEquiv_minMap_maxMap` (Blass `[MR891244]`,
     Theorem 4.1) and `IsOrderedUnion.isSelective_and_not_rudinKeislerEquiv_minMap_maxMap`.
3. **Prescribed-projection realization under the Continuum Hypothesis (`𝔠 = ℵ₁`)**:
   - `PaperLib.Ultrafilter.exists_isStableOrderedUnion_minMap_maxMap_of_continuum_eq_aleph_one` and
     `PaperLib.Ultrafilter.exists_isStableOrderedUnion_minMap_maxMap_of_continuumHypothesis` (Blass
     `[MR891244]`, Theorem 5.1), together with non-vacuity corollaries
     `PaperLib.Ultrafilter.exists_nonisomorphic_isSelective_of_continuum_eq_aleph_one` and
     `PaperLib.Ultrafilter.exists_nonisomorphic_isSelective_of_continuumHypothesis`.

## Main declarations

- `PaperLib.Order.FinBlockSeq.IsMinMaxCompatible`,
  `PaperLib.Order.FinBlockSeq.isMinMaxCompatible_def`,
  `PaperLib.Order.FinBlockSeq.isMinMaxCompatible_iff`,
  `PaperLib.Order.FinBlockSeq.isMinMaxCompatible_singletons`,
  `PaperLib.Order.FinBlockSeq.IsMinMaxCompatible.tailAfter`,
  `PaperLib.Order.FinBlockSeq.exists_le_monochromatic_of_isMinMaxCompatible`.
- `PaperLib.Ultrafilter.isMinMaxCompatible_of_span_mem`,
  `PaperLib.Ultrafilter.IsOrderedUnion.not_rudinKeislerEquiv_minMap_maxMap`,
  `PaperLib.Ultrafilter.IsOrderedUnion.isSelective_and_not_rudinKeislerEquiv_minMap_maxMap`.
- `PaperLib.Ultrafilter.exists_isStableOrderedUnion_minMap_maxMap_of_continuum_eq_aleph_one`,
  `PaperLib.Ultrafilter.exists_isStableOrderedUnion_minMap_maxMap_of_continuumHypothesis`,
  `PaperLib.Ultrafilter.exists_nonisomorphic_isSelective_of_continuum_eq_aleph_one`,
  `PaperLib.Ultrafilter.exists_nonisomorphic_isSelective_of_continuumHypothesis`.
-/

public section

open Filter Set
open scoped Cardinal

namespace PaperLib.Order

private lemma union_mem_span_aux {B : FinBlockSeq} {a b : FinNat} (ha : a ∈ B.span)
    (hb : b ∈ B.span) : a.union b ∈ B.span := by
  rw [FinBlockSeq.mem_span_iff] at ha hb ⊢
  obtain ⟨I, hIne, haI⟩ := ha
  obtain ⟨J, _, hbJ⟩ := hb
  exact ⟨I ∪ J, hIne.mono Finset.subset_union_left, by
    rw [FinNat.coe_union, haI, hbJ, Finset.union_biUnion]⟩

private lemma minAt_first_of_mem_span_aux {B : FinBlockSeq} {s : FinNat} (hs : s ∈ B.span) :
    ∃ j : ℕ, s.min = B.minAt j := by
  obtain ⟨J, hJne, hsJ⟩ := FinBlockSeq.mem_span_iff.mp hs
  let j : ℕ := J.min' hJne
  refine ⟨j, Nat.le_antisymm
    (s.min_le (hsJ ▸ Finset.mem_biUnion.mpr ⟨j, Finset.min'_mem J hJne, B.minAt_mem j⟩))
    (s.le_min fun x hx ↦ ?_)⟩
  obtain ⟨i, hiJ, hxi⟩ := Finset.mem_biUnion.mp (hsJ ▸ hx)
  exact (B.strictMono_minAt.monotone (Finset.min'_le J i hiJ)).trans (B.minAt_le hxi)

private lemma maxAt_last_of_mem_span_aux {B : FinBlockSeq} {b : FinNat} (hb : b ∈ B.span) :
    ∃ n : ℕ, b.max = B.maxAt n := by
  obtain ⟨I, hIne, hbI⟩ := FinBlockSeq.mem_span_iff.mp hb
  let n : ℕ := I.max' hIne
  refine ⟨n, Nat.le_antisymm (b.max_le fun x hx ↦ ?_)
    (b.le_max (hbI ▸ Finset.mem_biUnion.mpr ⟨n, Finset.max'_mem I hIne, B.maxAt_mem n⟩))⟩
  obtain ⟨i, hiI, hxi⟩ := Finset.mem_biUnion.mp (hbI ▸ hx)
  exact (B.le_maxAt hxi).trans (B.strictMono_maxAt.monotone (Finset.le_max' I i hiI))

private lemma compl_mem_of_finite {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ Filter.cofinite)
    {S : Set ℕ} (hS : S.Finite) : Sᶜ ∈ V :=
  _root_.Ultrafilter.mem_coe.mp (hV hS.compl_mem_cofinite)

private lemma min_union_of_le {a b : FinNat} (h : a.min ≤ b.min) : (a.union b).min = a.min := by
  rw [FinNat.min_union]; exact Nat.min_eq_left h

private lemma max_union_of_le {a b : FinNat} (h : a.max ≤ b.max) : (a.union b).max = b.max := by
  rw [FinNat.max_union]; exact Nat.max_eq_right h

/-! ### 1. Min/Max-Compatible Block Sequences and Compatible Hindman Refinement -/

namespace FinBlockSeq

/-- An infinite block sequence `B : FinBlockSeq` is *min/max-compatible* with ultrafilters
`V₀ V₁ : Ultrafilter ℕ` if `{B.minAt k | k : ℕ} ∈ V₀` and `{B.maxAt k | k : ℕ} ∈ V₁`. -/
@[expose] def IsMinMaxCompatible (V₀ V₁ : Ultrafilter ℕ) (B : FinBlockSeq) : Prop :=
  Set.range B.minAt ∈ V₀ ∧ Set.range B.maxAt ∈ V₁

/-- Definitional unfolding of `PaperLib.Order.FinBlockSeq.IsMinMaxCompatible`. -/
lemma isMinMaxCompatible_def (V₀ V₁ : Ultrafilter ℕ) (B : FinBlockSeq) :
    B.IsMinMaxCompatible V₀ V₁ = (Set.range B.minAt ∈ V₀ ∧ Set.range B.maxAt ∈ V₁) := rfl

/-- Logical equivalence unfolding `PaperLib.Order.FinBlockSeq.IsMinMaxCompatible`. -/
@[simp, grind =]
lemma isMinMaxCompatible_iff {V₀ V₁ : Ultrafilter ℕ} {B : FinBlockSeq} :
    B.IsMinMaxCompatible V₀ V₁ ↔ Set.range B.minAt ∈ V₀ ∧ Set.range B.maxAt ∈ V₁ := Iff.rfl

/-- First projection membership of `PaperLib.Order.FinBlockSeq.IsMinMaxCompatible`. -/
lemma IsMinMaxCompatible.range_minAt_mem {V₀ V₁ : Ultrafilter ℕ} {B : FinBlockSeq}
    (h : B.IsMinMaxCompatible V₀ V₁) : Set.range B.minAt ∈ V₀ := h.1

/-- Second projection membership of `PaperLib.Order.FinBlockSeq.IsMinMaxCompatible`. -/
lemma IsMinMaxCompatible.range_maxAt_mem {V₀ V₁ : Ultrafilter ℕ} {B : FinBlockSeq}
    (h : B.IsMinMaxCompatible V₀ V₁) : Set.range B.maxAt ∈ V₁ := h.2

/-- `FinBlockSeq.singletons` is min/max-compatible with every pair of ultrafilters on `ℕ`. -/
theorem isMinMaxCompatible_singletons (V₀ V₁ : Ultrafilter ℕ) :
    singletons.IsMinMaxCompatible V₀ V₁ :=
  ⟨Filter.mem_of_superset Filter.univ_mem fun n _ ↦ ⟨n, minAt_singletons n⟩,
    Filter.mem_of_superset Filter.univ_mem fun n _ ↦ ⟨n, maxAt_singletons n⟩⟩

private lemma range_shift_mem {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ Filter.cofinite)
    {f g : ℕ → ℕ} (hr : Set.range f ∈ V) (k : ℕ) (hg : ∀ i : ℕ, g i = f (k + i)) :
    Set.range g ∈ V := by
  refine Filter.mem_of_superset
    (Filter.inter_mem hr (compl_mem_of_finite hV ((Finset.range k).finite_toSet.image f))) ?_
  rintro _ ⟨⟨m, rfl⟩, hnot⟩
  have hkm : k ≤ m := by_contra fun hlt ↦
    hnot ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (not_le.mp hlt)), rfl⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact ⟨i, hg i⟩

/-- If `V₀` and `V₁` refine `Filter.cofinite`, min/max compatibility is preserved by passing to
any tail `B.tailAfter n`. -/
theorem IsMinMaxCompatible.tailAfter {V₀ V₁ : Ultrafilter ℕ} {B : FinBlockSeq}
    (h : B.IsMinMaxCompatible V₀ V₁) (hV₀ : (V₀ : Filter ℕ) ≤ Filter.cofinite)
    (hV₁ : (V₁ : Filter ℕ) ≤ Filter.cofinite) (n : ℕ) :
    (B.tailAfter n).IsMinMaxCompatible V₀ V₁ := by
  have hblk : ∀ i : ℕ, (B.tailAfter n).blockFinNat i = B.blockFinNat (B.tailIndex n + i) :=
    fun i ↦ Subtype.ext (B.tailAfter_apply n i)
  exact ⟨range_shift_mem hV₀ h.1 (B.tailIndex n) fun i ↦ congrArg FinNat.min (hblk i),
    range_shift_mem hV₁ h.2 (B.tailIndex n) fun i ↦ congrArg FinNat.max (hblk i)⟩

private lemma ultrafilter_eq_of_forall_mem {α : Type*} {M N : Ultrafilter α}
    (h : ∀ X ∈ N, X ∈ M) : M = N :=
  Ultrafilter.ext fun X ↦
    ⟨fun hXM ↦ (N.mem_or_compl_mem X).resolve_right fun hXcN ↦
      Filter.compl_notMem hXM (h Xᶜ hXcN), fun hXN ↦ h X hXN⟩

private lemma exists_mem_and_compl_mem_of_ne {α : Type*} {M N : Ultrafilter α} (h : M ≠ N) :
    ∃ S : Set α, S ∈ M ∧ Sᶜ ∈ N := by
  by_contra! hsub
  refine h (ultrafilter_eq_of_forall_mem fun S hSN ↦ ?_)
  rcases M.mem_or_compl_mem S with hSM | hScM
  · exact hSM
  · exact False.elim (hsub Sᶜ hScM ((compl_compl S).symm ▸ hSN))

private lemma exists_cutpoint_interval {c : ℕ → ℕ} (hc : StrictMono c) {x : ℕ} (hx0 : c 0 ≤ x) :
    ∃ r : ℕ, c r ≤ x ∧ x < c (r + 1) := by
  classical
  have hex : ∃ k : ℕ, x < c k := ⟨x + 1, (Nat.lt_succ_self x).trans_le (hc.id_le (x + 1))⟩
  let k : ℕ := @Nat.find (fun m ↦ x < c m) (Classical.decPred _) hex
  have hk_spec : x < c k := @Nat.find_spec (fun m ↦ x < c m) (Classical.decPred _) hex
  rcases eq_or_ne k 0 with hk0 | hkne
  · rw [hk0] at hk_spec; exact absurd hk_spec hx0.not_gt
  · obtain ⟨r, hkr⟩ := Nat.exists_eq_succ_of_ne_zero hkne
    have hrk : r < k := by omega
    have hspec : x < c (r + 1) := by rw [← Nat.succ_eq_add_one, ← hkr]; exact hk_spec
    exact ⟨r, not_lt.mp (@Nat.find_min (fun m ↦ x < c m) (Classical.decPred _) hex r hrk), hspec⟩

private lemma isFiniteNatPartition_cutpoints {c : ℕ → ℕ} (hc : StrictMono c) :
    Filter.IsFiniteNatPartition (fun n ↦ match n with
      | 0 => Set.Iio (c 0)
      | r + 1 => Set.Ico (c r) (c (r + 1))) := by
  let I : ℕ → Set ℕ := fun n ↦ match n with
    | 0 => Set.Iio (c 0)
    | r + 1 => Set.Ico (c r) (c (r + 1))
  have hfin : ∀ n : ℕ, (I n).Finite := fun n ↦ by
    cases n with
    | zero => exact Set.finite_lt_nat (c 0)
    | succ r => exact (Set.finite_lt_nat (c (r + 1))).subset fun _ hx ↦ hx.2
  have hdisj_lt : ∀ {m n : ℕ}, m < n → Disjoint (I m) (I n) := by
    intro m n hmn; rw [Set.disjoint_left]
    cases m <;> cases n
    · exact absurd hmn (Nat.lt_irrefl 0)
    · rename_i s; exact fun _ hx0 hxs ↦ (hx0.trans_le (hc.monotone (Nat.zero_le s))).not_ge hxs.1
    · exact absurd hmn (Nat.not_lt_zero _)
    · rename_i r s
      exact fun _ hxr hxs ↦
        (hxr.2.trans_le (hc.monotone (Nat.succ_le_of_lt (Nat.lt_of_succ_lt_succ hmn)))).not_ge hxs.1
  refine Filter.isFiniteNatPartition_iff.mpr ⟨hfin,
    fun _ _ hmn ↦ (lt_or_gt_of_ne hmn).elim hdisj_lt fun hgt ↦ (hdisj_lt hgt).symm,
    Set.eq_univ_of_forall fun x ↦ ?_⟩
  by_cases hx0 : x < c 0
  · exact Set.mem_iUnion.mpr ⟨0, hx0⟩
  · obtain ⟨r, hcr, hxr⟩ := exists_cutpoint_interval hc (not_lt.mp hx0)
    exact Set.mem_iUnion.mpr ⟨r + 1, hcr, hxr⟩

private lemma fill_interval_selector {U : Ultrafilter ℕ} {P P' Z : Set ℕ} {c d c' : ℕ → ℕ}
    (hP' : P' ∈ U) (hsubP : P' ⊆ P) (hZ : Z ∈ U) (hc_mem : ∀ r, c r ∈ P)
    (hcd : ∀ r, c r < d r) (hdc' : ∀ r, d r ≤ c' r)
    (hcard : ∀ r, (Z ∩ Set.Ico (c r) (c' r)).ncard ≤ 1)
    (hloc : ∀ a ∈ P', ∃ r, c r ≤ a ∧ a < d r) :
    ∃ α : ℕ → ℕ, (∀ r, α r ∈ P ∧ c r ≤ α r ∧ α r < d r) ∧ Set.range α ∈ U := by
  classical
  let P₀ : Set ℕ := P' ∩ Z
  let α : ℕ → ℕ := fun r ↦ if h : (P₀ ∩ Set.Ico (c r) (d r)).Nonempty then h.choose else c r
  refine ⟨α, fun r ↦ ?_, Filter.mem_of_superset (Filter.inter_mem hP' hZ) fun a ha ↦ ?_⟩
  · dsimp only [α]
    by_cases h : (P₀ ∩ Set.Ico (c r) (d r)).Nonempty
    · rw [dite_eq_left h]
      exact ⟨hsubP h.choose_spec.1.1, h.choose_spec.2.1, h.choose_spec.2.2⟩
    · rw [dite_eq_right h]; exact ⟨hc_mem r, le_rfl, hcd r⟩
  · obtain ⟨r, hcr, had⟩ := hloc a ha.1
    have hmem : a ∈ P₀ ∩ Set.Ico (c r) (d r) := ⟨ha, hcr, had⟩
    have hne_r : (P₀ ∩ Set.Ico (c r) (d r)).Nonempty := ⟨a, hmem⟩
    have hsub_r : P₀ ∩ Set.Ico (c r) (d r) ⊆ Z ∩ Set.Ico (c r) (c' r) :=
      fun _ ⟨hxP₀, hx1, hx2⟩ ↦ ⟨hxP₀.2, hx1, hx2.trans_le (hdc' r)⟩
    have hfin_r : (P₀ ∩ Set.Ico (c r) (d r)).Finite :=
      (Set.finite_lt_nat (d r)).subset fun _ hx ↦ hx.2.2
    have hle1 : (P₀ ∩ Set.Ico (c r) (d r)).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub_r ((Set.finite_lt_nat (c' r)).subset fun _ hx ↦ hx.2.2)).trans
        (hcard r)
    refine ⟨r, ?_⟩
    dsimp only [α]; rw [dite_eq_left hne_r]
    exact (Set.ncard_le_one_iff hfin_r).mp hle1 hne_r.choose_spec hmem

private lemma exists_gap_alternating_of_not_rudinKeislerEquiv {W₀ W₁ : Ultrafilter ℕ}
    (hW₀ : W₀.IsSelective) (hW₁ : W₁.IsSelective) (hne : ¬ W₀.RudinKeislerEquiv W₁)
    {X₀ Y₀ : Set ℕ} (hX₀ : X₀ ∈ W₀) (hY₀ : Y₀ ∈ W₁) (F : ℕ → ℕ) :
    ∃ x y : ℕ → ℕ,
      (∀ k : ℕ, x k ∈ X₀ ∧ y k ∈ Y₀) ∧ F 0 < x 0 ∧
      (∀ k : ℕ, F (x k) < y k ∧ F (y k) < x (k + 1)) ∧
      Set.range x ∈ W₀ ∧ Set.range y ∈ W₁ := by
  classical
  let stepFn (m : ℕ) : ℕ := max (F m + 1) (m + 1)
  let G (n : ℕ) : ℕ := (Finset.Iic n).sup stepFn
  have hG_mono : Monotone G := fun _ _ hmn ↦ Finset.sup_mono (Finset.Iic_subset_Iic.mpr hmn)
  have hF_lt_G : ∀ n : ℕ, F n < G n := fun n ↦ (Nat.lt_succ_self (F n)).trans_le
    ((le_max_left _ _).trans (Finset.le_sup (f := stepFn) (Finset.mem_Iic.mpr le_rfl)))
  have hid_lt_G : ∀ n : ℕ, n < G n := fun n ↦ (Nat.lt_succ_self n).trans_le
    ((le_max_right _ _).trans (Finset.le_sup (f := stepFn) (Finset.mem_Iic.mpr le_rfl)))
  let t : ℕ → ℕ := Nat.rec (G 0) fun _ prev ↦ G prev
  have ht_strict : StrictMono t := strictMono_nat_of_lt_succ fun n ↦ hid_lt_G (t n)
  have hex_t : ∀ m : ℕ, ∃ n : ℕ, m < t n := fun m ↦
    ⟨m + 1, (Nat.lt_succ_self m).trans_le (ht_strict.id_le (m + 1))⟩
  let π (m : ℕ) : ℕ := @Nat.find (fun n ↦ m < t n) (Classical.decPred _) (hex_t m)
  have hπ_spec : ∀ m : ℕ, m < t (π m) := fun m ↦
    @Nat.find_spec (fun n ↦ m < t n) (Classical.decPred _) (hex_t m)
  have hπ_min : ∀ {m k : ℕ}, k < π m → t k ≤ m := fun {m k} hk ↦
    not_lt.mp (@Nat.find_min (fun n ↦ m < t n) (Classical.decPred _) (hex_t m) k hk)
  have hπ_gap : ∀ {a b : ℕ}, π a + 2 ≤ π b → F a < b := fun {a b} hab ↦
    ((hF_lt_G a).trans_le (hG_mono (hπ_spec a).le)).trans_le
      (hπ_min (m := b) (k := π a + 1) (by omega))
  have hπ_alm : ∀ W : Ultrafilter ℕ, (W : Filter ℕ).IsAlmostInjMod π := fun W ↦
    Filter.isAlmostInjMod_iff.mpr ⟨Set.univ, Filter.univ_mem, fun n ↦
      ((Set.finite_lt_nat (t n)).subset fun m hm ↦ by
        have hspec := hπ_spec m; change π m = n at hm
        rwa [hm] at hspec).subset Set.inter_subset_right⟩
  obtain ⟨X₁', hX₁'W, hX₁'inj⟩ :=
    Filter.isInjMod_iff.mp ((Ultrafilter.isQPoint_iff.mp hW₀.isQPoint).2 π (hπ_alm W₀))
  obtain ⟨Y₁', hY₁'W, hY₁'inj⟩ :=
    Filter.isInjMod_iff.mp ((Ultrafilter.isQPoint_iff.mp hW₁.isQPoint).2 π (hπ_alm W₁))
  let X₁ : Set ℕ := X₀ ∩ X₁' ∩ (Set.Iio (t 0))ᶜ
  let Y₁ : Set ℕ := Y₀ ∩ Y₁' ∩ (Set.Iio (t 0))ᶜ
  have hX₁ : X₁ ∈ W₀ := Filter.inter_mem (Filter.inter_mem hX₀ hX₁'W)
    (compl_mem_of_finite hW₀.le_cofinite (Set.finite_lt_nat (t 0)))
  have hY₁ : Y₁ ∈ W₁ := Filter.inter_mem (Filter.inter_mem hY₀ hY₁'W)
    (compl_mem_of_finite hW₁.le_cofinite (Set.finite_lt_nat (t 0)))
  let U₀ : Ultrafilter ℕ := W₀.map π
  let U₁ : Ultrafilter ℕ := W₁.map π
  have hRK₀ := hW₀.isQPoint.rudinKeislerEquiv_map_of_isAlmostInjMod (hπ_alm W₀)
  have hRK₁ := hW₁.isQPoint.rudinKeislerEquiv_map_of_isAlmostInjMod (hπ_alm W₁)
  have hU₀ : U₀.IsSelective := hRK₀.isSelective_iff.mpr hW₀
  have hU₁ : U₁.IsSelective := hRK₁.isSelective_iff.mpr hW₁
  have hneU : ¬ U₀.RudinKeislerEquiv U₁ := fun h ↦ hne (hRK₀.symm.trans (h.trans hRK₁))
  have hsucc_rk : ∀ M : Ultrafilter ℕ, (M.map (· + 1)).RudinKeislerEquiv M := fun M ↦
    (Ultrafilter.rudinKeislerEquiv_map_iff_isInjMod (· + 1) M).mpr
      (Filter.isInjMod_of_injective _ (add_left_injective 1))
  obtain ⟨S₀, hS₀, hS₀c⟩ := exists_mem_and_compl_mem_of_ne
    (fun h : U₀ = U₁ ↦ hneU (h ▸ Ultrafilter.rudinKeislerEquiv_refl U₀))
  obtain ⟨S₁, hS₁, hS₁c⟩ := exists_mem_and_compl_mem_of_ne
    (fun h : U₀.map (· + 1) = U₁ ↦ hneU (h ▸ (hsucc_rk U₀).symm))
  obtain ⟨S₂, hS₂, hS₂c⟩ := exists_mem_and_compl_mem_of_ne
    (fun h : U₁.map (· + 1) = U₀ ↦ hneU (h ▸ hsucc_rk U₁))
  let P : Set ℕ := π '' X₁ ∩ S₀ ∩ ((· + 1) ⁻¹' S₁) ∩ S₂ᶜ
  let Q : Set ℕ := π '' Y₁ ∩ S₀ᶜ ∩ S₁ᶜ ∩ ((· + 1) ⁻¹' S₂)
  have hP : P ∈ U₀ := Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
    (Ultrafilter.mem_map.mpr (Filter.mem_of_superset hX₁ (Set.subset_preimage_image π X₁)))
    hS₀) (Ultrafilter.mem_map.mp hS₁)) hS₂c
  have hQ : Q ∈ U₁ := Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
    (Ultrafilter.mem_map.mpr (Filter.mem_of_superset hY₁ (Set.subset_preimage_image π Y₁)))
    hS₀c) hS₁c) (Ultrafilter.mem_map.mp hS₂)
  have hPQ_ne : ∀ a ∈ P, ∀ b ∈ Q, a ≠ b := fun a ha b hb hEq ↦ hb.1.1.2 (hEq ▸ ha.1.1.2)
  have hPQ_gap : ∀ a ∈ P, ∀ b ∈ Q, (a < b → a + 2 ≤ b) ∧ (b < a → b + 2 ≤ a) := fun a ha b hb ↦ by
    have : a ≠ b := hPQ_ne a ha b hb
    have : a + 1 ≠ b := fun hEq ↦ hb.1.2 (hEq ▸ ha.1.2)
    have : b + 1 ≠ a := fun hEq ↦ ha.2 (hEq ▸ hb.2)
    omega
  have hP_gt : ∀ n : ℕ, ∃ a : ℕ, a ∈ P ∧ n < a := fun n ↦
    let ⟨a, haP, han⟩ := U₀.nonempty_of_mem
      (Filter.inter_mem hP (compl_mem_of_finite hU₀.le_cofinite (Set.finite_le_nat n)))
    ⟨a, haP, not_le.mp han⟩
  have hQ_gt : ∀ n : ℕ, ∃ b : ℕ, b ∈ Q ∧ n < b := fun n ↦
    let ⟨b, hbQ, hbn⟩ := U₁.nonempty_of_mem
      (Filter.inter_mem hQ (compl_mem_of_finite hU₁.le_cofinite (Set.finite_le_nat n)))
    ⟨b, hbQ, not_le.mp hbn⟩
  have hP_ne : ∃ a : ℕ, a ∈ P := U₀.nonempty_of_mem hP
  let c₀ : ℕ := @Nat.find (· ∈ P) (Classical.decPred _) hP_ne
  let cd : ℕ → ℕ × ℕ := Nat.rec
    (c₀, @Nat.find (fun b ↦ b ∈ Q ∧ c₀ < b) (Classical.decPred _) (hQ_gt c₀)) fun _ prev ↦
      let cNext : ℕ := @Nat.find (fun a ↦ a ∈ P ∧ prev.2 < a) (Classical.decPred _) (hP_gt prev.2)
      (cNext, @Nat.find (fun b ↦ b ∈ Q ∧ cNext < b) (Classical.decPred _) (hQ_gt cNext))
  let c (r : ℕ) : ℕ := (cd r).1
  let d (r : ℕ) : ℕ := (cd r).2
  have hc_mem : ∀ r : ℕ, c r ∈ P := fun r ↦ by
    cases r with
    | zero =>
      exact @Nat.find_spec (· ∈ P) (Classical.decPred _) hP_ne
    | succ r =>
      exact (@Nat.find_spec (fun a ↦ a ∈ P ∧ (cd r).2 < a)
        (Classical.decPred _) (hP_gt (cd r).2)).1
  have hd_spec : ∀ r : ℕ, d r ∈ Q ∧ c r < d r := fun r ↦ by
    cases r with
    | zero =>
      exact @Nat.find_spec (fun b ↦ b ∈ Q ∧ c₀ < b) (Classical.decPred _) (hQ_gt c₀)
    | succ r =>
      exact @Nat.find_spec (fun b ↦ b ∈ Q ∧ c (r + 1) < b)
        (Classical.decPred _) (hQ_gt (c (r + 1)))
  have hdc_lt : ∀ r : ℕ, d r < c (r + 1) := fun r ↦
    (@Nat.find_spec (fun a ↦ a ∈ P ∧ (cd r).2 < a) (Classical.decPred _) (hP_gt (cd r).2)).2
  have hc_strict : StrictMono c :=
    strictMono_nat_of_lt_succ fun r ↦ (hd_spec r).2.trans (hdc_lt r)
  have hd_strict : StrictMono d :=
    strictMono_nat_of_lt_succ fun r ↦ (hdc_lt r).trans (hd_spec (r + 1)).2
  have hQ_min : ∀ r b : ℕ, b ∈ Q → c r < b → d r ≤ b := fun r b hbQ hcb ↦ by
    cases r with
    | zero =>
      exact @Nat.find_min' (fun y ↦ y ∈ Q ∧ c₀ < y)
        (Classical.decPred _) (hQ_gt c₀) b ⟨hbQ, hcb⟩
    | succ r =>
      exact @Nat.find_min' (fun y ↦ y ∈ Q ∧ c (r + 1) < y)
        (Classical.decPred _) (hQ_gt (c (r + 1))) b ⟨hbQ, hcb⟩
  have hP_min : ∀ r a : ℕ, a ∈ P → d r < a → c (r + 1) ≤ a := fun r a haP hda ↦
    @Nat.find_min' (fun x ↦ x ∈ P ∧ (cd r).2 < x) (Classical.decPred _)
      (hP_gt (cd r).2) a ⟨haP, hda⟩
  obtain ⟨Z₀, hZ₀U, hZ₀card⟩ :=
    (Ultrafilter.isQPoint_iff_forall_finite_partition_selector.mp hU₀.isQPoint).2 _
      (isFiniteNatPartition_cutpoints hc_strict)
  obtain ⟨Z₁, hZ₁U, hZ₁card⟩ :=
    (Ultrafilter.isQPoint_iff_forall_finite_partition_selector.mp hU₁.isQPoint).2 _
      (isFiniteNatPartition_cutpoints hd_strict)
  obtain ⟨α, hα_spec, hα_range⟩ := fill_interval_selector hP Set.Subset.rfl hZ₀U hc_mem
    (fun r ↦ (hd_spec r).2) (fun r ↦ (hdc_lt r).le) (fun r ↦ hZ₀card (r + 1)) fun a haP ↦ by
      obtain ⟨r, hcr, hac⟩ := exists_cutpoint_interval hc_strict
        (@Nat.find_min' (· ∈ P) (Classical.decPred _) hP_ne a haP)
      refine ⟨r, hcr, by_contra fun hdr ↦ ?_⟩
      have hdlt : d r < a := lt_of_le_of_ne (not_lt.mp hdr)
        (fun hEq ↦ hPQ_ne a haP (d r) (hd_spec r).1 hEq.symm)
      exact hac.not_ge (hP_min r a haP hdlt)
  obtain ⟨β, hβ_spec, hβ_range⟩ := fill_interval_selector
    (Filter.inter_mem hQ (compl_mem_of_finite hU₁.le_cofinite (Set.finite_lt_nat (d 0))))
    Set.inter_subset_left hZ₁U (fun r ↦ (hd_spec r).1) hdc_lt (fun r ↦ (hd_spec (r + 1)).2.le)
    (fun r ↦ hZ₁card (r + 1)) fun b ⟨hbQ, hbd0⟩ ↦ by
      obtain ⟨r, hdr, hbd⟩ := exists_cutpoint_interval hd_strict (not_lt.mp hbd0)
      refine ⟨r, hdr, by_contra fun hcr ↦ ?_⟩
      have hclt : c (r + 1) < b := lt_of_le_of_ne (not_lt.mp hcr)
        (fun hEq ↦ hPQ_ne (c (r + 1)) (hc_mem (r + 1)) b hbQ hEq)
      exact hbd.not_ge (hQ_min (r + 1) b hbQ hclt)
  choose x hxX₁ hxπ using fun r : ℕ ↦ (hα_spec r).1.1.1.1
  choose y hyY₁ hyπ using fun r : ℕ ↦ (hβ_spec r).1.1.1.1
  have hx0_pos : 1 ≤ π (x 0) := by
    by_contra h0
    have hπ0 : π (x 0) = 0 := by omega
    have hspec := hπ_spec (x 0)
    rw [hπ0] at hspec
    exact (hxX₁ 0).2 hspec
  refine ⟨x, y, fun k ↦ ⟨(hxX₁ k).1.1, (hyY₁ k).1.1⟩,
    (hF_lt_G 0).trans_le (hπ_min (by omega : 0 < π (x 0))), fun k ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · apply hπ_gap; rw [hxπ k, hyπ k]
    exact (hPQ_gap _ (hα_spec k).1 _ (hβ_spec k).1).1 ((hα_spec k).2.2.trans_le (hβ_spec k).2.1)
  · apply hπ_gap; rw [hyπ k, hxπ (k + 1)]
    exact (hPQ_gap _ (hα_spec (k + 1)).1 _ (hβ_spec k).1).2
      ((hβ_spec k).2.2.trans_le (hα_spec (k + 1)).2.1)
  · refine Filter.mem_of_superset (Filter.inter_mem hX₁ (Ultrafilter.mem_map.mp hα_range)) ?_
    rintro u ⟨huX₁, r, hr⟩
    exact ⟨r, hX₁'inj (hxX₁ r).1.2 huX₁.1.2 ((hxπ r).trans hr)⟩
  · refine Filter.mem_of_superset (Filter.inter_mem hY₁ (Ultrafilter.mem_map.mp hβ_range)) ?_
    rintro v ⟨hvY₁, r, hr⟩
    exact ⟨r, hY₁'inj (hyY₁ r).1.2 hvY₁.1.2 ((hyπ r).trans hr)⟩

private def minMaxTailUltrafilters (W₀ W₁ : Ultrafilter ℕ) : Set (Ultrafilter FinNat) :=
  tailCofinalUltrafilters ∩ {p | PaperLib.Ultrafilter.minMap p = W₀} ∩
    {p | PaperLib.Ultrafilter.maxMap p = W₁}

private lemma minMap_unionMul_of_tailCofinal (p : Ultrafilter FinNat) {q : Ultrafilter FinNat}
    (hq : q ∈ tailCofinalUltrafilters) :
    PaperLib.Ultrafilter.minMap (unionMul p q) = PaperLib.Ultrafilter.minMap p := by
  refine ultrafilter_eq_of_forall_mem fun X hX ↦ ?_
  rw [PaperLib.Ultrafilter.mem_minMap_iff, mem_unionMul_iff]
  refine Filter.mem_of_superset (PaperLib.Ultrafilter.mem_minMap_iff.mp hX) fun a ha ↦
    Filter.mem_of_superset (hq a.max) fun b hb ↦ ?_
  change (a.union b).min ∈ X
  rwa [min_union_of_le (a.min_le_max.trans hb.le)]

private lemma maxMap_unionMul_of_tailCofinal (p : Ultrafilter FinNat) {q : Ultrafilter FinNat}
    (hq : q ∈ tailCofinalUltrafilters) :
    PaperLib.Ultrafilter.maxMap (unionMul p q) = PaperLib.Ultrafilter.maxMap q := by
  refine ultrafilter_eq_of_forall_mem fun Y hY ↦ ?_
  rw [PaperLib.Ultrafilter.mem_maxMap_iff, mem_unionMul_iff]
  refine Filter.mem_of_superset Filter.univ_mem fun a _ ↦ Filter.mem_of_superset
    (Filter.inter_mem (hq a.max) (PaperLib.Ultrafilter.mem_maxMap_iff.mp hY)) fun b ⟨hb, hbY⟩ ↦ ?_
  change (a.union b).max ∈ Y
  rwa [max_union_of_le (hb.le.trans b.min_le_max)]

private lemma exists_idempotent_mem_minMaxTailUltrafilters {W₀ W₁ : Ultrafilter ℕ}
    (hW₀ : (W₀ : Filter ℕ) ≤ Filter.cofinite) (hW₁ : (W₁ : Filter ℕ) ≤ Filter.cofinite) :
    ∃ e ∈ minMaxTailUltrafilters W₀ W₁, unionMul e e = e := by
  have hclosed_proj : ∀ (π : FinNat → ℕ) (W : Ultrafilter ℕ),
      IsClosed {p : Ultrafilter FinNat | p.map π = W} := fun π W ↦ by
    have hEq : {p : Ultrafilter FinNat | p.map π = W} =
        ⋂ X ∈ (W : Filter ℕ).sets, {p : Ultrafilter FinNat | π ⁻¹' X ∈ p} :=
      Set.ext fun p ↦ ⟨fun h ↦ Set.mem_iInter₂.mpr fun X hX ↦
          _root_.Ultrafilter.mem_map.mp (h ▸ _root_.Ultrafilter.mem_coe.mp hX),
        fun h ↦ ultrafilter_eq_of_forall_mem fun X hX ↦
          _root_.Ultrafilter.mem_map.mpr
            (Set.mem_iInter₂.mp h X (_root_.Ultrafilter.mem_coe.mpr hX))⟩
    exact hEq ▸ isClosed_biInter fun X _ ↦ ultrafilter_isClosed_basic (π ⁻¹' X)
  have hcompact : IsCompact (minMaxTailUltrafilters W₀ W₁) :=
    ((isClosed_tailCofinalUltrafilters.inter
      (hclosed_proj FinNat.min W₀)).inter (hclosed_proj FinNat.max W₁)).isCompact
  have hsing_tail : ∀ {W : Ultrafilter ℕ}, (W : Filter ℕ) ≤ Filter.cofinite →
      W.map FinNat.singleton ∈ tailCofinalUltrafilters := fun hW n ↦ by
    rw [_root_.Ultrafilter.mem_map]
    refine Filter.mem_of_superset (compl_mem_of_finite hW (Set.finite_le_nat n)) fun k hk ↦ ?_
    change n < (FinNat.singleton k).min
    rw [FinNat.min_singleton]; exact not_le.mp hk
  let p₀ : Ultrafilter FinNat := W₀.map FinNat.singleton
  let p₁ : Ultrafilter FinNat := W₁.map FinNat.singleton
  have hp₀_min : PaperLib.Ultrafilter.minMap p₀ = W₀ := ultrafilter_eq_of_forall_mem fun X hX ↦ by
    rw [PaperLib.Ultrafilter.mem_minMap_iff, _root_.Ultrafilter.mem_map]
    exact Filter.mem_of_superset hX fun k hk ↦ by simpa [FinNat.min_singleton] using hk
  have hp₁_max : PaperLib.Ultrafilter.maxMap p₁ = W₁ := ultrafilter_eq_of_forall_mem fun Y hY ↦ by
    rw [PaperLib.Ultrafilter.mem_maxMap_iff, _root_.Ultrafilter.mem_map]
    exact Filter.mem_of_superset hY fun k hk ↦ by simpa [FinNat.max_singleton] using hk
  have hne : (minMaxTailUltrafilters W₀ W₁).Nonempty :=
    ⟨unionMul p₀ p₁,
      ⟨unionMul_mem_tailCofinalUltrafilters (hsing_tail hW₀) (hsing_tail hW₁),
        (minMap_unionMul_of_tailCofinal p₀ (hsing_tail hW₁)).trans hp₀_min⟩,
      (maxMap_unionMul_of_tailCofinal p₀ (hsing_tail hW₁)).trans hp₁_max⟩
  let : Semigroup (Ultrafilter FinNat) := unionMulSemigroup
  exact exists_idempotent_in_compact_subsemigroup continuous_unionMul_const
    (minMaxTailUltrafilters W₀ W₁) hne hcompact fun p hp q hq ↦
    ⟨⟨unionMul_mem_tailCofinalUltrafilters hp.1.1 hq.1.1,
        (minMap_unionMul_of_tailCofinal p hq.1.1).trans hp.1.2⟩,
      (maxMap_unionMul_of_tailCofinal p hq.1.1).trans hq.2⟩

private lemma finite_finNat_max_le (n : ℕ) : {a : FinNat | a.max ≤ n}.Finite := by
  classical
  let φ : {a : FinNat // a.max ≤ n} → {s : Finset ℕ // s ∈ (Finset.Iic n).powerset} :=
    fun a ↦ ⟨a.1.1, Finset.mem_powerset.mpr fun x hx ↦
      Finset.mem_Iic.mpr ((a.1.le_max hx).trans a.2)⟩
  have hinj : Function.Injective φ := fun a b hEq ↦ by
    have hval : (φ a).1 = (φ b).1 := congrArg Subtype.val hEq
    exact Subtype.ext (Subtype.ext hval)
  exact Set.finite_coe_iff.mp (Finite.of_injective φ hinj)

private lemma exists_compatible_span_subset_of_idempotent {W₀ W₁ : Ultrafilter ℕ}
    (hW₀ : W₀.IsSelective) (hW₁ : W₁.IsSelective) (hne : ¬ W₀.RudinKeislerEquiv W₁)
    {e : Ultrafilter FinNat} (he_mem : e ∈ minMaxTailUltrafilters W₀ W₁)
    (he_idem : unionMul e e = e) {S : Set FinNat} (hS : S ∈ e) :
    ∃ C : FinBlockSeq, C.IsMinMaxCompatible W₀ W₁ ∧ C.span ⊆ S := by
  classical
  let starSet (X : Set FinNat) : Set FinNat := X ∩ {a : FinNat | {b : FinNat | a.union b ∈ X} ∈ e}
  have hstar_mem : ∀ {X : Set FinNat}, X ∈ e → starSet X ∈ e := fun {X} hX ↦ by
    have hmul : X ∈ unionMul e e := he_idem.symm ▸ hX
    exact Filter.inter_mem hX (mem_unionMul_iff.mp hmul)
  let Sstar : Set FinNat := starSet S
  have hSstar_step : ∀ a ∈ Sstar, {b : FinNat | a.union b ∈ Sstar} ∈ e := fun a ha ↦ by
    have hmul : {d : FinNat | a.union d ∈ S} ∈ unionMul e e := he_idem.symm ▸ ha.2
    have hMa : {b : FinNat | {c : FinNat | (a.union b).union c ∈ S} ∈ e} ∈ e :=
      Filter.mem_of_superset (mem_unionMul_iff.mp hmul) fun b hb ↦
        Filter.mem_of_superset hb fun c hc ↦ by
          change (a.union b).union c ∈ S
          rw [FinNat.union_assoc]; exact hc
    exact Filter.inter_mem ha.2 hMa
  let starCell (a : FinNat) : Set FinNat :=
    if ha : a ∈ Sstar then {b : FinNat | a.union b ∈ Sstar} else Set.univ
  have hstarCell : ∀ a : FinNat, starCell a ∈ e := fun a ↦ by
    dsimp only [starCell]
    by_cases ha : a ∈ Sstar
    · rw [dite_eq_left ha]; exact hSstar_step a ha
    · rw [dite_eq_right ha]; exact Filter.univ_mem
  let T (n : ℕ) : Set FinNat :=
    Sstar ∩ {b : FinNat | n < b.min} ∩ ⋂ a ∈ (finite_finNat_max_le n).toFinset, starCell a
  have hT_mem : ∀ n : ℕ, T n ∈ e := fun n ↦
    Filter.inter_mem (Filter.inter_mem (hstar_mem hS) (he_mem.1.1 n))
      ((Filter.biInter_mem (finite_finNat_max_le n).toFinset.finite_toSet).mpr
        fun a _ ↦ hstarCell a)
  let Tstar (n : ℕ) : Set FinNat := starSet (T n)
  let A_set (n : ℕ) : Set ℕ := FinNat.min '' Tstar n
  have hA_mem : ∀ n : ℕ, A_set n ∈ W₀ := fun n ↦ by
    rw [← he_mem.1.2, PaperLib.Ultrafilter.mem_minMap_iff]
    exact Filter.mem_of_superset (hstar_mem (hT_mem n))
      (Set.subset_preimage_image FinNat.min (Tstar n))
  let R (n : ℕ) (a : FinNat) : Set FinNat := {b : FinNat | a.max < b.min ∧ a.union b ∈ T n}
  have hR_mem : ∀ (n : ℕ) {a : FinNat}, a ∈ Tstar n → R n a ∈ e := fun n {a} ha ↦
    Filter.inter_mem (he_mem.1.1 a.max) ha.2
  let B_cell (n x : ℕ) : Set ℕ :=
    if hx : x ∈ A_set n then FinNat.max '' R n hx.choose else Set.univ
  have hB_cell : ∀ n x : ℕ, B_cell n x ∈ W₁ := fun n x ↦ by
    dsimp only [B_cell]
    by_cases hx : x ∈ A_set n
    · rw [dite_eq_left hx, ← he_mem.2, PaperLib.Ultrafilter.mem_maxMap_iff]
      exact Filter.mem_of_superset (hR_mem n hx.choose_spec.1)
        (Set.subset_preimage_image FinNat.max _)
    · rw [dite_eq_right hx]; exact Filter.univ_mem
  let B_set (m : ℕ) : Set ℕ :=
    ⋂ p ∈ (Finset.Iic m ×ˢ Finset.Iic m : Finset (ℕ × ℕ)), B_cell p.1 p.2
  have hB_mem : ∀ m : ℕ, B_set m ∈ W₁ := fun m ↦
    (Filter.biInter_mem (Finset.Iic m ×ˢ Finset.Iic m).finite_toSet).mpr fun p _ ↦ hB_cell p.1 p.2
  obtain ⟨X₀, hX₀, hX₀fin⟩ :=
    (Ultrafilter.isPPoint_iff_pseudointersection.mp hW₀.isPPoint).2 A_set hA_mem
  obtain ⟨Y₀, hY₀, hY₀fin⟩ :=
    (Ultrafilter.isPPoint_iff_pseudointersection.mp hW₁.isPPoint).2 B_set hB_mem
  let fA (n : ℕ) : ℕ := (hX₀fin n).toFinset.sup id + 1
  let fB (m : ℕ) : ℕ := (hY₀fin m).toFinset.sup id + 1
  let F (m : ℕ) : ℕ := max m (max ((Finset.Iic m).sup fA) ((Finset.Iic m).sup fB))
  obtain ⟨x, y, hxy_mem, hx0_gt, hxy_gap, hx_range, hy_range⟩ :=
    exists_gap_alternating_of_not_rudinKeislerEquiv hW₀ hW₁ hne hX₀ hY₀ F
  let prev (k : ℕ) : ℕ := match k with | 0 => 0 | k + 1 => y k
  have hprev_gap : ∀ k : ℕ, F (prev k) < x k := fun k ↦ by
    cases k with | zero => exact hx0_gt | succ k => exact (hxy_gap k).2
  have hx_in_A : ∀ k : ℕ, x k ∈ A_set (prev k) := fun k ↦ by
    by_contra hnot
    have hle : x k ≤ (hX₀fin (prev k)).toFinset.sup id :=
      Finset.le_sup (f := id) ((hX₀fin (prev k)).mem_toFinset.mpr ⟨(hxy_mem k).1, hnot⟩)
    have hfA_le : fA (prev k) ≤ F (prev k) :=
      (Finset.le_sup (f := fA) (Finset.mem_Iic.mpr le_rfl)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    exact lt_asymm ((Nat.lt_succ_of_le hle).trans_le hfA_le) (hprev_gap k)
  have hy_in_B : ∀ k : ℕ, y k ∈ FinNat.max '' R (prev k) (hx_in_A k).choose := fun k ↦ by
    have hyB : y k ∈ B_set (x k) := by
      by_contra hnot
      have hle : y k ≤ (hY₀fin (x k)).toFinset.sup id :=
        Finset.le_sup (f := id) ((hY₀fin (x k)).mem_toFinset.mpr ⟨(hxy_mem k).2, hnot⟩)
      have hfB_le : fB (x k) ≤ F (x k) :=
        (Finset.le_sup (f := fB) (Finset.mem_Iic.mpr le_rfl)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      exact lt_asymm ((Nat.lt_succ_of_le hle).trans_le hfB_le) (hxy_gap k).1
    have hcell : y k ∈ B_cell (prev k) (x k) := Set.mem_iInter₂.mp hyB (prev k, x k)
      (Finset.mem_product.mpr
        ⟨Finset.mem_Iic.mpr ((le_max_left (prev k) _).trans (hprev_gap k).le),
          Finset.mem_Iic.mpr le_rfl⟩)
    dsimp only [B_cell] at hcell; rwa [dite_eq_left (hx_in_A k)] at hcell
  let c (k : ℕ) : FinNat := (hx_in_A k).choose.union (hy_in_B k).choose
  have hc_min : ∀ k : ℕ, (c k).min = x k := fun k ↦
    (min_union_of_le ((hx_in_A k).choose.min_le_max.trans
      (hy_in_B k).choose_spec.1.1.le)).trans (hx_in_A k).choose_spec.2
  have hc_max : ∀ k : ℕ, (c k).max = y k := fun k ↦
    (max_union_of_le ((hy_in_B k).choose_spec.1.1.le.trans
      (hy_in_B k).choose.min_le_max)).trans (hy_in_B k).choose_spec.2
  have hc_step : ∀ k : ℕ, (c k).max < (c (k + 1)).min := fun k ↦ by
    rw [hc_max k, hc_min (k + 1)]; exact (le_max_left (y k) _).trans_lt (hxy_gap k).2
  let C : FinBlockSeq :=
    { toFun := fun k ↦ (c k).1
      isFinBlockSeq' := ⟨fun k ↦ (c k).2, fun k u hu v hv ↦
        FinNat.lt_iff_forall.mp (FinNat.lt_iff.mpr (hc_step k)) u hu v hv⟩ }
  have hspan_Sstar : ∀ (m : ℕ) (I : Finset ℕ) (hIne : I.Nonempty), I.max' hIne = m →
      (⟨I.biUnion C, hIne.biUnion fun i _ ↦ C.nonempty i⟩ : FinNat) ∈ Sstar := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro I hIne hmaxI
      let J : Finset ℕ := I.erase m
      rcases J.eq_empty_or_nonempty with hJempty | hJne
      · have hIm : I = {m} := Finset.ext fun z ↦ by
          simp only [Finset.mem_singleton]
          exact ⟨fun hz ↦ by_contra fun hne_z ↦
              Finset.notMem_empty z (hJempty ▸ Finset.mem_erase.mpr ⟨hne_z, hz⟩),
            fun hz ↦ hz ▸ hmaxI ▸ Finset.max'_mem I hIne⟩
        have heq : (⟨I.biUnion C, hIne.biUnion fun i _ ↦ C.nonempty i⟩ : FinNat) = c m := by
          apply Subtype.ext; change I.biUnion C = (c m).1; rw [hIm, Finset.singleton_biUnion]; rfl
        exact heq ▸ (hy_in_B m).choose_spec.1.2.1.1
      · let r : ℕ := J.max' hJne
        have hrJ : r ∈ J := Finset.max'_mem J hJne
        have hrm_lt : r < m := lt_of_le_of_ne
          (hmaxI ▸ Finset.le_max' I r (Finset.mem_of_mem_erase hrJ)) (Finset.ne_of_mem_erase hrJ)
        cases m with
        | zero => exact absurd hrm_lt (Nat.not_lt_zero r)
        | succ d =>
          let uJ : FinNat := ⟨J.biUnion C, hJne.biUnion fun i _ ↦ C.nonempty i⟩
          have huJ_Sstar : uJ ∈ Sstar := ih r hrm_lt J hJne rfl
          have huJ_max : uJ.max ≤ y d := by
            have huJ_le : uJ.max ≤ C.maxAt r := uJ.max_le fun z hz ↦ by
              obtain ⟨j, hjJ, hzj⟩ := Finset.mem_biUnion.mp hz
              exact (C.le_maxAt hzj).trans (C.strictMono_maxAt.monotone (Finset.le_max' J j hjJ))
            exact huJ_le.trans
              ((C.strictMono_maxAt.monotone (Nat.le_of_lt_succ hrm_lt)).trans_eq (hc_max d))
          have hcm_cell : c (d + 1) ∈ starCell uJ := Set.mem_iInter₂.mp
            (hy_in_B (d + 1)).choose_spec.1.2.2 uJ
            ((finite_finNat_max_le (y d)).mem_toFinset.mpr huJ_max)
          dsimp only [starCell] at hcm_cell; rw [dite_eq_left huJ_Sstar] at hcm_cell
          have hIins : insert (d + 1) J = I :=
            Finset.insert_erase (hmaxI ▸ Finset.max'_mem I hIne)
          have heq : uJ.union (c (d + 1)) =
              (⟨I.biUnion C, hIne.biUnion fun i _ ↦ C.nonempty i⟩ : FinNat) := by
            apply Subtype.ext
            calc (uJ.union (c (d + 1))).1
              _ = C (d + 1) ∪ J.biUnion C := Finset.union_comm _ _
              _ = (insert (d + 1) J).biUnion C := Finset.biUnion_insert.symm
              _ = I.biUnion C := by rw [hIins]
          exact heq ▸ hcm_cell
  refine ⟨C, ⟨(funext hc_min : C.minAt = x) ▸ hx_range,
    (funext hc_max : C.maxAt = y) ▸ hy_range⟩, fun s hs ↦ ?_⟩
  obtain ⟨I, hIne, hsI⟩ := FinBlockSeq.mem_span_iff.mp hs
  let uI : FinNat := ⟨I.biUnion C, hIne.biUnion fun i _ ↦ C.nonempty i⟩
  have hsEq : s = uI := Subtype.ext hsI
  have huI_mem : uI ∈ Sstar := hspan_Sstar (I.max' hIne) I hIne rfl
  exact (hsEq ▸ huI_mem).1

/-- **Compatible Relative Hindman Theorem** (Blass, 1987 `[MR891244]`, §5): if `V₀, V₁` are
Rudin–Keisler nonisomorphic selective ultrafilters on `ℕ` and `A : FinBlockSeq` satisfies
`A.IsMinMaxCompatible V₀ V₁`, then every `S : Set FinNat` admits a refinement `B ≤ A` with
`B.IsMinMaxCompatible V₀ V₁` monochromatic for `S`. -/
theorem exists_le_monochromatic_of_isMinMaxCompatible {V₀ V₁ : Ultrafilter ℕ}
    (hV₀ : V₀.IsSelective) (hV₁ : V₁.IsSelective) (hne : ¬ V₀.RudinKeislerEquiv V₁)
    {A : FinBlockSeq} (hA : A.IsMinMaxCompatible V₀ V₁) (S : Set FinNat) :
    ∃ B : FinBlockSeq, B ≤ A ∧ B.IsMinMaxCompatible V₀ V₁ ∧
      (B.span ⊆ S ∨ Disjoint B.span S) := by
  classical
  let invOf (f : ℕ → ℕ) (x : ℕ) : ℕ := if h : ∃ k : ℕ, f k = x then h.choose else 0
  have hinv_apply : ∀ {f : ℕ → ℕ}, Function.Injective f → ∀ k : ℕ, invOf f (f k) = k :=
    fun {f} hf k ↦ by
      have hex : ∃ j : ℕ, f j = f k := ⟨k, rfl⟩
      dsimp only [invOf]; rw [dite_eq_left hex]; exact hf hex.choose_spec
  have hpull : ∀ {V : Ultrafilter ℕ} {f : ℕ → ℕ}, V.IsSelective → StrictMono f →
      Set.range f ∈ V → (V.map (invOf f)).RudinKeislerEquiv V ∧ (V.map (invOf f)).map f = V := by
    intro V f hV hf hrf
    have hinj : (V : Filter ℕ).IsInjMod (invOf f) := Filter.isInjMod_iff.mpr ⟨Set.range f, hrf, by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hEq
      rw [hinv_apply hf.injective i, hinv_apply hf.injective j] at hEq; exact congrArg f hEq⟩
    refine ⟨(Ultrafilter.rudinKeislerEquiv_map_iff_isInjMod (invOf f) V).mpr hinj,
      ultrafilter_eq_of_forall_mem fun X hX ↦ ?_⟩
    rw [Ultrafilter.mem_map, Ultrafilter.mem_map]
    refine Filter.mem_of_superset (Filter.inter_mem hrf hX) ?_
    rintro _ ⟨⟨k, rfl⟩, hkX⟩
    change f (invOf f (f k)) ∈ X; rwa [hinv_apply hf.injective k]
  obtain ⟨hRK₀, hmap₀⟩ := hpull hV₀ A.strictMono_minAt hA.1
  obtain ⟨hRK₁, hmap₁⟩ := hpull hV₁ A.strictMono_maxAt hA.2
  let W₀ : Ultrafilter ℕ := V₀.map (invOf A.minAt)
  let W₁ : Ultrafilter ℕ := V₁.map (invOf A.maxAt)
  have hW₀ : W₀.IsSelective := hRK₀.isSelective_iff.mpr hV₀
  have hW₁ : W₁.IsSelective := hRK₁.isSelective_iff.mpr hV₁
  have hneW : ¬ W₀.RudinKeislerEquiv W₁ := fun h ↦ hne (hRK₀.symm.trans (h.trans hRK₁))
  let Φ (F : FinNat) : FinNat := ⟨F.1.biUnion A, F.2.biUnion fun i _ ↦ A.nonempty i⟩
  have hΦ_min : ∀ F : FinNat, (Φ F).min = A.minAt F.min := fun F ↦
    Nat.le_antisymm ((Φ F).min_le (Finset.mem_biUnion.mpr ⟨F.min, F.min_mem, A.minAt_mem F.min⟩))
      ((Φ F).le_min fun x hx ↦ by
        obtain ⟨i, hiF, hxi⟩ := Finset.mem_biUnion.mp hx
        exact (A.strictMono_minAt.monotone (F.min_le hiF)).trans (A.minAt_le hxi))
  have hΦ_max : ∀ F : FinNat, (Φ F).max = A.maxAt F.max := fun F ↦
    Nat.le_antisymm ((Φ F).max_le fun x hx ↦ by
        obtain ⟨i, hiF, hxi⟩ := Finset.mem_biUnion.mp hx
        exact (A.le_maxAt hxi).trans (A.strictMono_maxAt.monotone (F.le_max hiF)))
      ((Φ F).le_max (Finset.mem_biUnion.mpr ⟨F.max, F.max_mem, A.maxAt_mem F.max⟩))
  obtain ⟨e, he_mem, he_idem⟩ :=
    exists_idempotent_mem_minMaxTailUltrafilters hW₀.le_cofinite hW₁.le_cofinite
  let liftSeq (C : FinBlockSeq) : FinBlockSeq :=
    { toFun := fun k ↦ (Φ (C.blockFinNat k)).1
      isFinBlockSeq' := ⟨fun k ↦ (Φ (C.blockFinNat k)).2, fun k x hx y hy ↦ by
        have hlt : (Φ (C.blockFinNat k)).max < (Φ (C.blockFinNat (k + 1))).min := by
          rw [hΦ_max, hΦ_min]; exact A.maxAt_lt_minAt (C.maxAt_lt_minAt (Nat.lt_succ_self k))
        exact FinNat.lt_iff_forall.mp (FinNat.lt_iff.mpr hlt) x hx y hy⟩ }
  have hlift_props : ∀ {C : FinBlockSeq}, C.IsMinMaxCompatible W₀ W₁ →
      (liftSeq C ≤ A) ∧ (liftSeq C).IsMinMaxCompatible V₀ V₁ ∧
        ∀ s ∈ (liftSeq C).span, ∃ F ∈ C.span, s = Φ F := fun {C} hC ↦ by
    refine ⟨FinBlockSeq.le_iff_forall_mem_span.mpr fun k ↦
      FinBlockSeq.mem_span_iff.mpr ⟨C k, C.nonempty k, rfl⟩, ⟨?_, ?_⟩, fun s hs ↦ ?_⟩
    · rw [← hmap₀, Ultrafilter.mem_map]
      exact Filter.mem_of_superset hC.1 fun _ ⟨k, hk⟩ ↦ hk ▸ ⟨k, hΦ_min (C.blockFinNat k)⟩
    · rw [← hmap₁, Ultrafilter.mem_map]
      exact Filter.mem_of_superset hC.2 fun _ ⟨k, hk⟩ ↦ hk ▸ ⟨k, hΦ_max (C.blockFinNat k)⟩
    · obtain ⟨I, hIne, hsI⟩ := FinBlockSeq.mem_span_iff.mp hs
      refine ⟨⟨I.biUnion C, hIne.biUnion fun i _ ↦ C.nonempty i⟩,
        FinBlockSeq.mem_span_iff.mpr ⟨I, hIne, rfl⟩, Subtype.ext ?_⟩
      rw [hsI]; change I.biUnion (fun k ↦ (C k).biUnion A) = (I.biUnion C).biUnion A
      rw [Finset.biUnion_biUnion]
  rcases e.mem_or_compl_mem (Φ ⁻¹' S) with hpre | hprec
  · obtain ⟨C, hCcomp, hCsub⟩ :=
      exists_compatible_span_subset_of_idempotent hW₀ hW₁ hneW he_mem he_idem hpre
    obtain ⟨hle, hcomp, hspan⟩ := hlift_props hCcomp
    exact ⟨liftSeq C, hle, hcomp, Or.inl fun s hs ↦
      let ⟨F, hFC, hsEq⟩ := hspan s hs; hsEq.symm ▸ (show Φ F ∈ S from hCsub hFC)⟩
  · obtain ⟨C, hCcomp, hCsub⟩ :=
      exists_compatible_span_subset_of_idempotent hW₀ hW₁ hneW he_mem he_idem hprec
    obtain ⟨hle, hcomp, hspan⟩ := hlift_props hCcomp
    exact ⟨liftSeq C, hle, hcomp, Or.inr (Set.disjoint_left.mpr fun s hs hsS ↦
      let ⟨F, hFC, hsEq⟩ := hspan s hs; hCsub hFC (show Φ F ∈ S from hsEq ▸ hsS))⟩

end FinBlockSeq

end PaperLib.Order

namespace PaperLib.Ultrafilter

open PaperLib.Order _root_.Ultrafilter

/-! ### 2. Rudin–Keisler Nonisomorphism of `minMap` and `maxMap` -/

/-- Any block sequence `B : FinBlockSeq` with `B.span ∈ U` is min/max-compatible with
`minMap U` and `maxMap U`. -/
theorem isMinMaxCompatible_of_span_mem {U : Ultrafilter FinNat} {B : FinBlockSeq}
    (hB : B.span ∈ U) : B.IsMinMaxCompatible (minMap U) (maxMap U) :=
  ⟨mem_minMap_iff.mpr (Filter.mem_of_superset hB fun _ hs ↦
      let ⟨j, hj⟩ := minAt_first_of_mem_span_aux hs; ⟨j, hj.symm⟩),
    mem_maxMap_iff.mpr (Filter.mem_of_superset hB fun _ hs ↦
      let ⟨j, hj⟩ := maxAt_last_of_mem_span_aux hs; ⟨j, hj.symm⟩)⟩

/-- **Blass's Theorem (Nonisomorphism of `min` and `max` Projections)**: for every ordered-union
ultrafilter `U` on `PaperLib.Order.FinNat`, the pushforwards `minMap U` and `maxMap U` on `ℕ` are
not Rudin–Keisler equivalent (Blass, 1987 `[MR891244]`, Theorem 4.1). -/
theorem IsOrderedUnion.not_rudinKeislerEquiv_minMap_maxMap {U : Ultrafilter FinNat}
    (hU : IsOrderedUnion U) : ¬ (minMap U).RudinKeislerEquiv (maxMap U) := by
  classical
  intro hRK
  obtain ⟨e, he⟩ := rudinKeislerEquiv_nat_iff_exists_equiv.mp hRK
  let f : ℕ → ℕ := fun n ↦ max (e n) (e.symm n)
  let g : ℕ → ℕ := fun n ↦ (Finset.Iic n).sup f
  have hg_mono : Monotone g := fun _ _ hmn ↦ Finset.sup_mono (Finset.Iic_subset_Iic.mpr hmn)
  have hf_le_g : ∀ n : ℕ, f n ≤ g n := fun n ↦
    Finset.le_sup (f := f) (Finset.mem_Iic.mpr le_rfl)
  obtain ⟨B, _, hBU, hBgap⟩ := hU.exists_span_mem_lt_gap
    (FinBlockSeq.span_singletons ▸ Filter.univ_mem) g
  have hnsing : {a : FinNat | a.min < a.max} ∈ U :=
    (U.mem_or_compl_mem {a : FinNat | a.min < a.max}).resolve_right fun hcompl ↦ by
      obtain ⟨A, _, hAsub⟩ := hU _ hcompl
      let s : FinNat := (A.blockFinNat 0).union (A.blockFinNat 1)
      have hs_lt : s.min < s.max := by
        have hs_min : s.min = A.minAt 0 := by
          rw [FinNat.min_union, ← FinBlockSeq.minAt_def, ← FinBlockSeq.minAt_def]
          exact min_eq_left (A.strictMono_minAt Nat.zero_lt_one).le
        have hs_max : s.max = A.maxAt 1 := by
          rw [FinNat.max_union, ← FinBlockSeq.maxAt_def, ← FinBlockSeq.maxAt_def]
          exact max_eq_right (A.strictMono_maxAt Nat.zero_lt_one).le
        rw [hs_min, hs_max]
        exact (A.minAt_le_maxAt 0).trans_lt
          ((A.maxAt_lt_minAt Nat.zero_lt_one).trans_le (A.minAt_le_maxAt 1))
      exact hAsub (union_mem_span_aux (A.blockFinNat_mem_span 0) (A.blockFinNat_mem_span 1)) hs_lt
  have hmax_img : FinNat.min ⁻¹' (e '' Set.range B.maxAt) ∈ U := by
    rw [← mem_minMap_iff, ← he, _root_.Ultrafilter.mem_map, mem_maxMap_iff]
    exact Filter.mem_of_superset hBU fun s hs ↦
      let ⟨j, hj⟩ := maxAt_last_of_mem_span_aux hs; ⟨B.maxAt j, ⟨j, rfl⟩, congrArg e hj.symm⟩
  obtain ⟨C, _, hCU, hCsub⟩ := hU.exists_span_mem_le hBU
    (Filter.inter_mem (Filter.inter_mem hBU hmax_img) hnsing)
  have hblock_in_B : ∀ k : ℕ,
      ∃ n m : ℕ, n ≤ m ∧ C.minAt k = B.minAt n ∧ C.maxAt k = B.maxAt m ∧
        e (B.maxAt n) = B.minAt n := fun k ↦ by
    have hCk := hCsub (C.blockFinNat_mem_span k)
    obtain ⟨n, hn⟩ := minAt_first_of_mem_span_aux hCk.1.1
    obtain ⟨m, hm⟩ := maxAt_last_of_mem_span_aux hCk.1.1
    have hnm : n ≤ m := by_contra fun hgt ↦
      (hn ▸ hm ▸ hCk.2 : B.minAt n < B.maxAt m).not_ge (B.maxAt_lt_minAt (not_le.mp hgt)).le
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hCk.1.2
    have hjn : j = n := by
      rcases lt_trichotomy j n with hlt | rfl | hgt
      · exfalso
        have h1 : e (B.maxAt j) ≤ g (B.maxAt j) := (le_max_left _ _).trans (hf_le_g _)
        have h2 : g (B.maxAt j) < B.minAt (j + 1) := hBgap j
        have h3 : B.minAt (j + 1) ≤ B.minAt n :=
          B.strictMono_minAt.monotone (Nat.succ_le_of_lt hlt)
        have h4 : e (B.maxAt j) = B.minAt n := hj.trans hn
        omega
      · rfl
      · exfalso
        have hsymm : e.symm (B.minAt n) = B.maxAt j := by rw [← hn, ← hj, e.symm_apply_apply]
        have h1 : e.symm (B.minAt n) ≤ g (B.minAt n) := (le_max_right _ _).trans (hf_le_g _)
        have h2 : g (B.minAt n) ≤ g (B.maxAt n) := hg_mono (B.minAt_le_maxAt n)
        have h3 : g (B.maxAt n) < B.minAt (n + 1) := hBgap n
        have h4 : B.minAt (n + 1) ≤ B.maxAt j :=
          (B.strictMono_minAt.monotone (Nat.succ_le_of_lt hgt)).trans (B.minAt_le_maxAt j)
        omega
    exact ⟨n, m, hnm, hn, hm, (hjn ▸ hj : e (B.maxAt n) = (C.blockFinNat k).min).trans hn⟩
  choose idxMin idxMax hidx_le hCmin hCmax he_fix using hblock_in_B
  have hidx_step : ∀ k : ℕ, idxMax k < idxMin (k + 1) := fun k ↦ by
    have h1 : B.maxAt (idxMax k) < B.minAt (idxMin (k + 1)) := by
      rw [← hCmax k, ← hCmin (k + 1)]; exact C.maxAt_lt_minAt (Nat.lt_succ_self k)
    exact by_contra fun hle ↦
      h1.not_ge ((B.strictMono_minAt.monotone (not_lt.mp hle)).trans (B.minAt_le_maxAt _))
  let S₀ : Set ℕ := Set.range fun k : ℕ ↦ B.minAt (idxMin k)
  have hS₀_max : FinNat.max ⁻¹' (e ⁻¹' S₀) ∈ U := by
    rw [← mem_maxMap_iff, ← _root_.Ultrafilter.mem_map, he, mem_minMap_iff]
    exact Filter.mem_of_superset hCU fun s hs ↦
      let ⟨k, hk⟩ := minAt_first_of_mem_span_aux hs; ⟨k, (hk.trans (hCmin k)).symm⟩
  obtain ⟨D₀, _, hD₀U, hD₀sub⟩ := hU.exists_span_mem_le hCU (Filter.inter_mem hCU hS₀_max)
  have hidxMin_mono : Monotone idxMin :=
    monotone_nat_of_le_succ fun k ↦ (hidx_le k).trans (hidx_step k).le
  have hidxMax_mono : Monotone idxMax :=
    monotone_nat_of_le_succ fun k ↦ (hidx_step k).le.trans (hidx_le (k + 1))
  have hD₀_block : ∀ r : ℕ,
      ∃ m : ℕ, D₀.maxAt r = C.maxAt m ∧ e (D₀.maxAt r) = C.minAt m := fun r ↦ by
    have hDr := hD₀sub (D₀.blockFinNat_mem_span r)
    obtain ⟨m, hm⟩ := maxAt_last_of_mem_span_aux hDr.1
    obtain ⟨q, hq⟩ := hDr.2
    dsimp only at hq
    have hidx_eq : idxMax m = idxMin q := B.strictMono_maxAt.injective (e.injective
      (by rw [he_fix q]; exact (congrArg e (hm.trans (hCmax m))).symm.trans hq.symm))
    have hmq : m = q := by
      rcases lt_trichotomy m q with hlt | rfl | hgt
      · have := hidx_step m; have := hidxMin_mono (Nat.add_one_le_iff.mpr hlt); omega
      · rfl
      · have := hidx_le q; have := hidx_step q
        have h2 := (hidx_le (q + 1)).trans (hidxMax_mono (Nat.add_one_le_iff.mpr hgt))
        rw [hidx_eq] at h2; omega
    refine ⟨m, hm, ?_⟩
    change e (D₀.blockFinNat r).max = C.minAt m
    rw [hm, hCmax m, hidx_eq, ← hmq, he_fix m, ← hCmin m]
  choose mSeq hD₀max he_D₀max using hD₀_block
  have hmSeq_strictMono : StrictMono mSeq := fun r₁ r₂ hr ↦ by
    have hlt : C.maxAt (mSeq r₁) < C.maxAt (mSeq r₂) := by
      rw [← hD₀max r₁, ← hD₀max r₂]; exact D₀.strictMono_maxAt hr
    exact by_contra fun hle ↦ hlt.not_ge (C.strictMono_maxAt.monotone (not_lt.mp hle))
  have hMSet_min : (Set.range fun r : ℕ ↦ C.minAt (mSeq r)) ∈ minMap U := by
    rw [← he, _root_.Ultrafilter.mem_map, mem_maxMap_iff]
    exact Filter.mem_of_superset hD₀U fun s hs ↦
      let ⟨r, hr⟩ := maxAt_last_of_mem_span_aux hs; ⟨r, by dsimp only; rw [hr, he_D₀max r]⟩
  obtain ⟨D₂, _, hD₂U, hD₂sub⟩ :=
    hU.exists_span_mem_le hD₀U (Filter.inter_mem hD₀U (mem_minMap_iff.mp hMSet_min))
  have hD₂_idx : ∀ k : ℕ, ∃ u v : ℕ, u ≤ v ∧
      D₂.minAt k = C.minAt (mSeq u) ∧ e (D₂.maxAt k) = C.minAt (mSeq v) := fun k ↦ by
    have hDk := hD₂sub (D₂.blockFinNat_mem_span k)
    obtain ⟨u, hu⟩ := hDk.2; dsimp only at hu
    obtain ⟨r, hr_min⟩ := minAt_first_of_mem_span_aux hDk.1
    obtain ⟨v, hv_max⟩ := maxAt_last_of_mem_span_aux hDk.1
    have hrv : r ≤ v := by_contra fun hgt ↦
      (hr_min ▸ hv_max ▸ (D₂.blockFinNat k).min_le_max : D₀.minAt r ≤ D₀.maxAt v).not_gt
        (D₀.maxAt_lt_minAt (not_le.mp hgt))
    obtain ⟨a, ha⟩ := minAt_first_of_mem_span_aux (hD₀sub (D₀.blockFinNat_mem_span r)).1
    have ham : a ≤ mSeq r := by_contra fun hgt ↦
      (ha ▸ hD₀max r ▸ (D₀.blockFinNat r).min_le_max : C.minAt a ≤ C.maxAt (mSeq r)).not_gt
        (C.maxAt_lt_minAt (not_le.mp hgt))
    have hua : mSeq u = a := C.strictMono_minAt.injective (hu.trans (hr_min.trans ha))
    have hmr_mv : mSeq r ≤ mSeq v := hmSeq_strictMono.monotone hrv
    have huv : u ≤ v := by_contra fun hgt ↦ by have := hmSeq_strictMono (not_le.mp hgt); omega
    refine ⟨u, v, huv, hu.symm, ?_⟩
    change e (D₂.blockFinNat k).max = C.minAt (mSeq v); rw [hv_max, he_D₀max v]
  choose uSeq vSeq huv_le hD₂min he_D₂max using hD₂_idx
  have hv_lt_u : ∀ k : ℕ, vSeq k < uSeq (k + 1) := fun k ↦ by
    obtain ⟨w, hw⟩ := maxAt_last_of_mem_span_aux (hD₂sub (D₂.blockFinNat_mem_span k)).1
    have hw_eq : w = vSeq k := hmSeq_strictMono.injective (C.strictMono_minAt.injective
      (by rw [← he_D₀max w, ← hw]; exact he_D₂max k))
    have hlt : C.minAt (mSeq (vSeq k)) < C.minAt (mSeq (uSeq (k + 1))) :=
      (C.minAt_le_maxAt _).trans_lt ((by
        change C.maxAt (mSeq (vSeq k)) = (D₂.blockFinNat k).max
        rw [hw, hw_eq, hD₀max] : C.maxAt (mSeq (vSeq k)) = D₂.maxAt k).trans_lt
        ((D₂.maxAt_lt_minAt (Nat.lt_succ_self k)).trans_eq (hD₂min (k + 1))))
    exact by_contra fun hle ↦
      hlt.not_ge (C.strictMono_minAt.monotone (hmSeq_strictMono.monotone (not_lt.mp hle)))
  have hnot_range_D₂ : {s : FinNat | s ∉ Set.range D₂.blockFinNat} ∈ U := by
    by_contra hmem
    obtain ⟨D', _, _, hD'sub⟩ := hU.exists_span_mem_le hD₂U (Filter.inter_mem hD₂U
      ((U.mem_or_compl_mem (Set.range D₂.blockFinNat)).resolve_right hmem))
    let s01 : FinNat := (D'.blockFinNat 0).union (D'.blockFinNat 1)
    obtain ⟨k, hk⟩ := (hD'sub (union_mem_span_aux
      (D'.blockFinNat_mem_span 0) (D'.blockFinNat_mem_span 1))).2
    obtain ⟨k₀, hk₀⟩ := maxAt_last_of_mem_span_aux (hD'sub (D'.blockFinNat_mem_span 0)).1
    have hs01_min : s01.min = D'.minAt 0 := by
      rw [FinNat.min_union, ← FinBlockSeq.minAt_def, ← FinBlockSeq.minAt_def]
      exact min_eq_left (D'.strictMono_minAt Nat.zero_lt_one).le
    have hs01_max : s01.max = D'.maxAt 1 := by
      rw [FinNat.max_union, ← FinBlockSeq.maxAt_def, ← FinBlockSeq.maxAt_def]
      exact max_eq_right (D'.strictMono_maxAt Nat.zero_lt_one).le
    have hk_le_k₀ : k ≤ k₀ := by
      have hle : D₂.minAt k ≤ D₂.maxAt k₀ := by
        change (D₂.blockFinNat k).min ≤ D₂.maxAt k₀
        rw [hk]
        change s01.min ≤ D₂.maxAt k₀
        rw [hs01_min, ← hk₀]
        exact (D'.blockFinNat 0).min_le_max
      exact by_contra fun hgt ↦ hle.not_gt (D₂.maxAt_lt_minAt (not_le.mp hgt))
    have hk₀_lt_k : k₀ < k := by
      have hlt : D₂.maxAt k₀ < D₂.maxAt k := by
        change D₂.maxAt k₀ < (D₂.blockFinNat k).max
        rw [← hk₀, hk]
        change (D'.blockFinNat 0).max < s01.max
        rw [hs01_max]
        exact (D'.maxAt_lt_minAt Nat.zero_lt_one).trans_le (D'.minAt_le_maxAt 1)
      exact by_contra fun hle ↦ hlt.not_ge (D₂.strictMono_maxAt.monotone (not_lt.mp hle))
    omega
  obtain ⟨D₃, _, hD₃U, hD₃sub⟩ :=
    hU.exists_span_mem_le hD₂U (Filter.inter_mem hD₂U hnot_range_D₂)
  have hD₃_block : ∀ m : ℕ, ∃ p l : ℕ, p < l ∧
      D₃.minAt m = D₂.minAt p ∧ D₃.maxAt m = D₂.maxAt l := fun m ↦ by
    have hDm := hD₃sub (D₃.blockFinNat_mem_span m)
    obtain ⟨p, hp⟩ := minAt_first_of_mem_span_aux hDm.1
    obtain ⟨l, hl⟩ := maxAt_last_of_mem_span_aux hDm.1
    refine ⟨p, l, by_contra fun hle ↦ ?_, hp, hl⟩
    rcases lt_or_eq_of_le (not_lt.mp hle) with hgt | hpl_eq
    · exact (D₃.blockFinNat m).min_le_max.not_gt (hp ▸ hl ▸ D₂.maxAt_lt_minAt hgt)
    · subst hpl_eq
      obtain ⟨I, hIne, hIeq⟩ := hDm.1
      have hIsub : I ⊆ {l} := fun i hi ↦ Finset.mem_singleton.mpr <| by_contra fun hil ↦ by
        rcases lt_or_gt_of_ne hil with hlt | hgt
        · exact (D₂.strictMono_minAt hlt).not_ge (hp ▸ (D₃.blockFinNat m).min_le
            (hIeq ▸ Finset.mem_biUnion.mpr ⟨i, hi, D₂.minAt_mem i⟩))
        · exact (D₂.strictMono_maxAt hgt).not_ge (hl ▸ (D₃.blockFinNat m).le_max
            (hIeq ▸ Finset.mem_biUnion.mpr ⟨i, hi, D₂.maxAt_mem i⟩))
      have hI_eq : I = {l} := Finset.Subset.antisymm hIsub (Finset.singleton_subset_iff.mpr
        (by obtain ⟨x, hx⟩ := hIne; exact Finset.mem_singleton.mp (hIsub hx) ▸ hx))
      exact hDm.2 ⟨l, (Subtype.ext (hIeq.trans (by simp [hI_eq]))).symm⟩
  choose pSeq lSeq hpl_lt hD₃min hD₃max using hD₃_block
  have hl_lt_p : ∀ m : ℕ, lSeq m < pSeq (m + 1) := fun m ↦ by
    have hlt : D₂.maxAt (lSeq m) < D₂.minAt (pSeq (m + 1)) := by
      rw [← hD₃max m, ← hD₃min (m + 1)]; exact D₃.maxAt_lt_minAt (Nat.lt_succ_self m)
    exact by_contra fun hle ↦
      hlt.not_ge ((D₂.strictMono_minAt.monotone (not_lt.mp hle)).trans (D₂.minAt_le_maxAt _))
  have hS_first_max : FinNat.max ⁻¹' (e ⁻¹' Set.range fun m : ℕ ↦ D₃.minAt m) ∈ U := by
    rw [← mem_maxMap_iff, ← _root_.Ultrafilter.mem_map, he, mem_minMap_iff]
    exact Filter.mem_of_superset hD₃U fun s hs ↦
      let ⟨m, hm⟩ := minAt_first_of_mem_span_aux hs; ⟨m, hm.symm⟩
  obtain ⟨D₄, _, _, hD₄sub⟩ := hU.exists_span_mem_le hD₃U (Filter.inter_mem hD₃U hS_first_max)
  have hs0 := hD₄sub (D₄.blockFinNat_mem_span 0)
  obtain ⟨m, hm_max⟩ := maxAt_last_of_mem_span_aux hs0.1
  obtain ⟨m', hm'⟩ := hs0.2; dsimp only at hm'
  have hvu_eq : vSeq (lSeq m) = uSeq (pSeq m') := hmSeq_strictMono.injective
    (C.strictMono_minAt.injective
      (by rw [← he_D₂max (lSeq m), ← hD₃max m, ← hm_max, ← hm', hD₃min m', hD₂min (pSeq m')]))
  have hu_mono : Monotone uSeq := monotone_nat_of_le_succ fun k ↦ (huv_le k).trans (hv_lt_u k).le
  have hv_mono : Monotone vSeq :=
    monotone_nat_of_le_succ fun k ↦ (hv_lt_u k).le.trans (huv_le (k + 1))
  have hp_mono : Monotone pSeq :=
    monotone_nat_of_le_succ fun k ↦ (hpl_lt k).le.trans (hl_lt_p k).le
  rcases lt_trichotomy m m' with hmm' | rfl | hm'm
  · have := hv_lt_u (lSeq m)
    have := hu_mono ((Nat.add_one_le_iff.mpr (hl_lt_p m)).trans
      (hp_mono (Nat.add_one_le_iff.mpr hmm')))
    omega
  · have := huv_le (pSeq m); have := hv_lt_u (pSeq m)
    have := (hu_mono (Nat.add_one_le_iff.mpr (hpl_lt m))).trans (huv_le (lSeq m)); omega
  · have := hv_lt_u (lSeq m'); have := huv_le (pSeq m'); have := hv_mono (hpl_lt m').le
    have := (hu_mono ((Nat.add_one_le_iff.mpr (hl_lt_p m')).trans
      ((hp_mono (Nat.add_one_le_iff.mpr hm'm)).trans (hpl_lt m).le))).trans (huv_le (lSeq m))
    omega

/-- Every ordered-union ultrafilter `U` on `FinNat` projects via `minMap` and `maxMap` to
Rudin–Keisler nonisomorphic selective ultrafilters on `ℕ` (Blass, 1987 `[MR891244]`,
Theorems 3.3 and 4.1). -/
theorem IsOrderedUnion.isSelective_and_not_rudinKeislerEquiv_minMap_maxMap
    {U : Ultrafilter FinNat} (hU : IsOrderedUnion U) :
    (minMap U).IsSelective ∧ (maxMap U).IsSelective ∧ ¬ (minMap U).RudinKeislerEquiv (maxMap U) :=
  ⟨hU.isSelective_minMap, hU.isSelective_maxMap, hU.not_rudinKeislerEquiv_minMap_maxMap⟩

/-! ### 3. Prescribed-Projection Realization Under the Continuum Hypothesis (`𝔠 = ℵ₁`) -/

private lemma exists_leStar_isMinMaxCompatible_of_chain {ι : Type*} [Countable ι] [LinearOrder ι]
    {V₀ V₁ : Ultrafilter ℕ} (hV₀ : V₀.IsSelective) (hV₁ : V₁.IsSelective)
    (hne : ¬ V₀.RudinKeislerEquiv V₁) (fam : ι → FinBlockSeq)
    (hcomp : ∀ i : ι, (fam i).IsMinMaxCompatible V₀ V₁)
    (hchain : ∀ a b : ι, a ≤ b → (fam b).leStar (fam a)) :
    ∃ C : FinBlockSeq, C.IsMinMaxCompatible V₀ V₁ ∧ ∀ i : ι, C.leStar (fam i) := by
  classical
  by_cases hne_ι : Nonempty ι
  · obtain ⟨seq, hsurj⟩ := exists_surjective_nat ι
    let M : ℕ → ι := Nat.rec (seq 0) fun k prev ↦ max prev (seq (k + 1))
    have hM_mono : Monotone M := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
    have hseq_le_M : ∀ k : ℕ, seq k ≤ M k := fun k ↦ by
      cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _
    let D : ℕ → FinBlockSeq := fun k ↦ fam (M k)
    choose tailN htailN using fun (k j : ℕ) (hjk : j ≤ k) ↦
      FinBlockSeq.leStar_iff.mp (hchain (M j) (M k) (hM_mono hjk))
    let bound (k : ℕ) : ℕ :=
      (Finset.Iic k).sup fun j ↦ if h : j ≤ k then tailN k j h else (0 : ℕ)
    let E (k : ℕ) : FinBlockSeq := (D k).tailAfter (bound k)
    have hE_comp : ∀ k : ℕ, (E k).IsMinMaxCompatible V₀ V₁ := fun k ↦
      (hcomp (M k)).tailAfter hV₀.le_cofinite hV₁.le_cofinite (bound k)
    have hE_le : ∀ {j k : ℕ}, j ≤ k → E k ≤ D j := fun {j k} hjk ↦ by
      have hle : tailN k j hjk ≤ bound k := by
        have hEq : tailN k j hjk = if h : j ≤ k then tailN k j h else (0 : ℕ) :=
          (dite_eq_left hjk).symm
        rw [hEq]; exact Finset.le_sup
          (f := fun i ↦ if h : i ≤ k then tailN k i h else (0 : ℕ)) (Finset.mem_Iic.mpr hjk)
      exact (FinBlockSeq.le_iff_span_subset.mpr ((D k).tailAfter_antitone hle)).trans
        (htailN k j hjk)
    let A_set (k : ℕ) : Set ℕ := Set.range (E k).minAt
    let B_set (k : ℕ) : Set ℕ := Set.range (E k).maxAt
    obtain ⟨X₀, hX₀, hX₀fin⟩ :=
      (isPPoint_iff_pseudointersection.mp hV₀.isPPoint).2 A_set fun k ↦ (hE_comp k).1
    obtain ⟨Y₀, hY₀, hY₀fin⟩ :=
      (isPPoint_iff_pseudointersection.mp hV₁.isPPoint).2 B_set fun k ↦ (hE_comp k).2
    let mBound (k u : ℕ) : ℕ := if hu : u ∈ A_set k then (E k).maxAt hu.choose else 0
    let fA (k : ℕ) : ℕ := (hX₀fin k).toFinset.sup id + 1
    let fB (k : ℕ) : ℕ := (hY₀fin k).toFinset.sup id + 1
    let F (n : ℕ) : ℕ := max n (max ((Finset.Iic n).sup fA)
      (max ((Finset.Iic n).sup fB)
        ((Finset.Iic n ×ˢ Finset.Iic n).sup fun p ↦ mBound p.1 p.2)))
    obtain ⟨x, y, hxy_mem, hx0_gt, hxy_gap, hx_range, hy_range⟩ :=
      FinBlockSeq.exists_gap_alternating_of_not_rudinKeislerEquiv hV₀ hV₁ hne hX₀ hY₀ F
    let prev (k : ℕ) : ℕ := match k with | 0 => 0 | k + 1 => y k
    have hprev_gap : ∀ k : ℕ, F (prev k) < x k := fun k ↦ by
      cases k with | zero => exact hx0_gt | succ k => exact (hxy_gap k).2
    have hy_ge_succ : ∀ k : ℕ, k + 1 ≤ y k := fun k ↦ by
      induction k with
      | zero =>
        have := (le_max_left 0 _).trans_lt hx0_gt
        have := (le_max_left (x 0) _).trans_lt (hxy_gap 0).1; omega
      | succ k ih =>
        have := (le_max_left (y k) _).trans_lt (hxy_gap k).2
        have := (le_max_left (x (k + 1)) _).trans_lt (hxy_gap (k + 1)).1; omega
    have hk_le_prev : ∀ k : ℕ, k ≤ prev k := fun k ↦ by
      cases k with | zero => exact le_rfl | succ k => exact hy_ge_succ k
    have hx_in_A : ∀ k : ℕ, x k ∈ A_set k := fun k ↦ by
      by_contra hnot
      have hle : x k ≤ (hX₀fin k).toFinset.sup id :=
        Finset.le_sup (f := id) ((hX₀fin k).mem_toFinset.mpr ⟨(hxy_mem k).1, hnot⟩)
      have hfA_le : fA k ≤ F (prev k) :=
        (Finset.le_sup (f := fA) (Finset.mem_Iic.mpr (hk_le_prev k))).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      have hlt := hprev_gap k; dsimp only [fA] at hfA_le; omega
    have hk_le_x : ∀ k : ℕ, k ≤ x k := fun k ↦
      (hk_le_prev k).trans ((le_max_left (prev k) _).trans (hprev_gap k).le)
    have hy_in_B : ∀ k : ℕ, y k ∈ B_set k := fun k ↦ by
      by_contra hnot
      have hle : y k ≤ (hY₀fin k).toFinset.sup id :=
        Finset.le_sup (f := id) ((hY₀fin k).mem_toFinset.mpr ⟨(hxy_mem k).2, hnot⟩)
      have hfB_le : fB k ≤ F (x k) :=
        (Finset.le_sup (f := fB) (Finset.mem_Iic.mpr (hk_le_x k))).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hlt := (hxy_gap k).1; dsimp only [fB] at hfB_le; omega
    let iIdx (k : ℕ) : ℕ := (hx_in_A k).choose
    let jIdx (k : ℕ) : ℕ := (hy_in_B k).choose
    have hij_lt : ∀ k : ℕ, iIdx k < jIdx k := fun k ↦ by
      have hm_le : (E k).maxAt (iIdx k) ≤ F (x k) := by
        have hm_eq : (E k).maxAt (iIdx k) = mBound k (x k) := by
          dsimp only [mBound]; rw [dite_eq_left (hx_in_A k)]
        have hmem : (k, x k) ∈ (Finset.Iic (x k) ×ˢ Finset.Iic (x k) : Finset (ℕ × ℕ)) :=
          Finset.mem_product.mpr
            ⟨Finset.mem_Iic.mpr (hk_le_x k), Finset.mem_Iic.mpr (le_refl (x k))⟩
        have hsup : mBound k (x k) ≤
            (Finset.Iic (x k) ×ˢ Finset.Iic (x k)).sup fun p : ℕ × ℕ ↦ mBound p.1 p.2 :=
          Finset.le_sup (f := fun p : ℕ × ℕ ↦ mBound p.1 p.2) hmem
        have hF : (Finset.Iic (x k) ×ˢ Finset.Iic (x k)).sup (fun p : ℕ × ℕ ↦ mBound p.1 p.2) ≤
            F (x k) :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        exact hm_eq.symm ▸ hsup.trans hF
      have hmax_lt : (E k).maxAt (iIdx k) < (E k).maxAt (jIdx k) :=
        (hy_in_B k).choose_spec.symm ▸ hm_le.trans_lt (hxy_gap k).1
      exact by_contra fun hge ↦ hmax_lt.not_ge ((E k).strictMono_maxAt.monotone (not_lt.mp hge))
    let c (k : ℕ) : FinNat := ((E k).blockFinNat (iIdx k)).union ((E k).blockFinNat (jIdx k))
    have hc_min : ∀ k : ℕ, (c k).min = x k := fun k ↦ by
      have hc_eq : (c k).min = (E k).minAt (iIdx k) := by
        rw [FinNat.min_union, ← FinBlockSeq.minAt_def, ← FinBlockSeq.minAt_def]
        exact min_eq_left ((E k).strictMono_minAt (hij_lt k)).le
      exact hc_eq.trans (hx_in_A k).choose_spec
    have hc_max : ∀ k : ℕ, (c k).max = y k := fun k ↦ by
      have hc_eq : (c k).max = (E k).maxAt (jIdx k) := by
        rw [FinNat.max_union, ← FinBlockSeq.maxAt_def, ← FinBlockSeq.maxAt_def]
        exact max_eq_right ((E k).strictMono_maxAt (hij_lt k)).le
      exact hc_eq.trans (hy_in_B k).choose_spec
    have hc_step : ∀ k : ℕ, (c k).max < (c (k + 1)).min := fun k ↦ by
      rw [hc_max k, hc_min (k + 1)]; exact (le_max_left (y k) _).trans_lt (hxy_gap k).2
    let C : FinBlockSeq :=
      { toFun := fun k ↦ (c k).1
        isFinBlockSeq' := ⟨fun k ↦ (c k).2, fun k u hu v hv ↦
          FinNat.lt_iff_forall.mp (FinNat.lt_iff.mpr (hc_step k)) u hu v hv⟩ }
    refine ⟨C, ⟨(funext hc_min : C.minAt = x) ▸ hx_range,
      (funext hc_max : C.maxAt = y) ▸ hy_range⟩, fun i ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hsurj i
    refine (FinBlockSeq.leStar_iff_eventually_mem_span.mpr ⟨m, fun k hmk ↦ ?_⟩).trans
      (hchain (seq m) (M m) (hseq_le_M m))
    have hcE : c k ∈ (E k).span := union_mem_span_aux
      ((E k).blockFinNat_mem_span (iIdx k)) ((E k).blockFinNat_mem_span (jIdx k))
    exact (Subtype.ext rfl : C.blockFinNat k = c k) ▸
      FinBlockSeq.le_iff_span_subset.mp (hE_le hmk) hcE
  · exact ⟨FinBlockSeq.singletons, FinBlockSeq.isMinMaxCompatible_singletons V₀ V₁,
      fun i ↦ (hne_ι ⟨i⟩).elim⟩

/-- **Blass's Prescribed-Projection Realization Theorem** (Blass, 1987 `[MR891244]`, Theorem 5.1):
under `𝔠 = ℵ₁`, for any Rudin–Keisler nonisomorphic selective ultrafilters `V₀ V₁ : Ultrafilter ℕ`,
there exists a stable ordered-union ultrafilter `U` on `PaperLib.Order.FinNat` with `minMap U = V₀`
and `maxMap U = V₁`. -/
theorem exists_isStableOrderedUnion_minMap_maxMap_of_continuum_eq_aleph_one
    (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) {V₀ V₁ : Ultrafilter ℕ}
    (hV₀ : V₀.IsSelective) (hV₁ : V₁.IsSelective) (hne : ¬ V₀.RudinKeislerEquiv V₁) :
    ∃ U : Ultrafilter FinNat, IsStableOrderedUnion U ∧ minMap U = V₀ ∧ maxMap U = V₁ := by
  classical
  let T : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hmk_finNat : #FinNat = ℵ₀ := le_antisymm Cardinal.mk_le_aleph0
    (Cardinal.mk_nat ▸ Cardinal.mk_le_of_injective
      (fun _ _ h ↦ by simpa using congrArg FinNat.min h : Function.Injective FinNat.singleton))
  have hcard : #(Set FinNat) = (𝔠 : Cardinal.{0}) := by
    rw [Cardinal.mk_set, hmk_finNat, Cardinal.two_power_aleph0]
  have hout : #T = (ℵ₁ : Cardinal.{0}) := by simp [T]
  obtain ⟨e⟩ := Cardinal.eq.mp ((hcard.trans hCH).trans hout.symm)
  have hcnt : ∀ b : T, (Set.Iio b).Countable := fun b ↦ by
    have hcnt_ord : (Set.Iio (Ordinal.ToType.mk.symm b : Ordinal.{0})).Countable :=
      Cardinal.countable_Iio_of_lt_omega_one (by simpa using (Ordinal.ToType.mk.symm b).2)
    have : Countable (Set.Iio (Ordinal.ToType.mk.symm b : Ordinal.{0})) := hcnt_ord.to_subtype
    let emb : Set.Iio b → Set.Iio (Ordinal.ToType.mk.symm b : Ordinal.{0}) :=
      fun x ↦ ⟨(Ordinal.ToType.mk.symm x.1 : Ordinal.{0}),
        (Ordinal.ToType.mk.symm.lt_iff_lt).mpr x.2⟩
    have hinj : Function.Injective emb := fun x₁ x₂ hEq ↦ by
      have hval : (emb x₁).1 = (emb x₂).1 := congrArg Subtype.val hEq
      exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext hval))
    exact Set.countable_coe_iff.mp hinj.countable
  let GoodChain (b : T) (fam : ∀ _ : Set.Iio b, FinBlockSeq) : Prop :=
    (∀ a : Set.Iio b, (fam a).IsMinMaxCompatible V₀ V₁) ∧
      (∀ a₁ a₂ : Set.Iio b, a₁ ≤ a₂ → (fam a₂).leStar (fam a₁))
  let step : ∀ (b : T), (∀ a < b, FinBlockSeq) → FinBlockSeq := fun b rec ↦
    let fam : ∀ a : Set.Iio b, FinBlockSeq := fun a ↦ rec a.1 a.2
    if hgood : GoodChain b fam then
      let hdiag := @exists_leStar_isMinMaxCompatible_of_chain
        (Set.Iio b) (hcnt b).to_subtype _ V₀ V₁ hV₀ hV₁ hne fam hgood.1 hgood.2
      (hdiag.choose.exists_le_monochromatic_of_isMinMaxCompatible
        hV₀ hV₁ hne hdiag.choose_spec.1 (e.symm b)).choose
    else FinBlockSeq.singletons
  let wfT : WellFounded (· < · : T → T → Prop) := IsWellOrder.wf
  let A : T → FinBlockSeq := WellFounded.fix wfT step
  have hchain : ∀ b : T, (A b).IsMinMaxCompatible V₀ V₁ ∧
      (∀ a < b, (A b).leStar (A a)) ∧
      ((A b).span ⊆ e.symm b ∨ Disjoint (A b).span (e.symm b)) := fun b ↦
    wfT.induction (C := fun b ↦ (A b).IsMinMaxCompatible V₀ V₁ ∧
      (∀ a < b, (A b).leStar (A a)) ∧
      ((A b).span ⊆ e.symm b ∨ Disjoint (A b).span (e.symm b))) b fun b ih ↦ by
      let fam : ∀ a : Set.Iio b, FinBlockSeq := fun a ↦ A a.1
      have hgood : GoodChain b fam := ⟨fun a ↦ (ih a.1 a.2).1, fun a₁ a₂ hle ↦ by
        rcases lt_or_eq_of_le (Subtype.coe_le_coe.mpr hle) with hlt | hEq
        · exact (ih a₂.1 a₂.2).2.1 a₁.1 hlt
        · have hfam : fam a₁ = fam a₂ := congrArg A hEq
          rw [hfam]; exact FinBlockSeq.leStar_refl _⟩
      have hstep_b : A b = step b (fun a _ ↦ A a) := WellFounded.fix_eq wfT step b
      dsimp only [step] at hstep_b; rw [dite_eq_left hgood] at hstep_b
      let hdiag := @exists_leStar_isMinMaxCompatible_of_chain
        (Set.Iio b) (hcnt b).to_subtype _ V₀ V₁ hV₀ hV₁ hne fam hgood.1 hgood.2
      let hmono := hdiag.choose.exists_le_monochromatic_of_isMinMaxCompatible
        hV₀ hV₁ hne hdiag.choose_spec.1 (e.symm b)
      rw [hstep_b]
      exact ⟨hmono.choose_spec.2.1, fun a hab ↦
        (FinBlockSeq.leStar_of_le hmono.choose_spec.1).trans (hdiag.choose_spec.2 ⟨a, hab⟩),
        hmono.choose_spec.2.2⟩
  have hle_star : ∀ {a b : T}, a ≤ b → (A b).leStar (A a) := fun hab ↦
    (lt_or_eq_of_le hab).elim (fun hlt ↦ (hchain _).2.1 _ hlt) fun hEq ↦
      hEq ▸ FinBlockSeq.leStar_refl _
  let Idx : Type := T × ℕ × {X : Set ℕ // X ∈ V₀} × {Y : Set ℕ // Y ∈ V₁}
  let baseSet (p : Idx) : Set FinNat :=
    ((A p.1).tailAfter p.2.1).span ∩ FinNat.min ⁻¹' p.2.2.1.1 ∩ FinNat.max ⁻¹' p.2.2.2.1
  let F : Filter FinNat := ⨅ p : Idx, Filter.principal (baseSet p)
  have hF_neBot : F.NeBot := by
    have : Nonempty FinNat := ⟨FinNat.singleton 0⟩
    have : Nonempty Idx :=
      ⟨(e Set.univ, 0, ⟨Set.univ, Filter.univ_mem⟩, ⟨Set.univ, Filter.univ_mem⟩)⟩
    have hdir : Directed (· ≥ ·) (fun p : Idx ↦ Filter.principal (baseSet p)) := fun p₁ p₂ ↦ by
      let b : T := max p₁.1 p₂.1
      obtain ⟨k₁, hk₁⟩ := FinBlockSeq.leStar_iff.mp (hle_star (le_max_left p₁.1 p₂.1))
      obtain ⟨k₂, hk₂⟩ := FinBlockSeq.leStar_iff.mp (hle_star (le_max_right p₁.1 p₂.1))
      let N : ℕ := max (max k₁ k₂) (max p₁.2.1 p₂.2.1)
      have hNk₁ : k₁ ≤ N := (le_max_left k₁ k₂).trans (le_max_left _ _)
      have hNk₂ : k₂ ≤ N := (le_max_right k₁ k₂).trans (le_max_left _ _)
      have hNp₁ : p₁.2.1 ≤ N := (le_max_left p₁.2.1 p₂.2.1).trans (le_max_right _ _)
      have hNp₂ : p₂.2.1 ≤ N := (le_max_right p₁.2.1 p₂.2.1).trans (le_max_right _ _)
      refine ⟨(b, N, ⟨p₁.2.2.1.1 ∩ p₂.2.2.1.1, Filter.inter_mem p₁.2.2.1.2 p₂.2.2.1.2⟩,
        ⟨p₁.2.2.2.1 ∩ p₂.2.2.2.1, Filter.inter_mem p₁.2.2.2.2 p₂.2.2.2.2⟩), ?_, ?_⟩
      · refine Filter.principal_mono.mpr fun s hs ↦ ⟨⟨?_, hs.1.2.1⟩, hs.2.1⟩
        obtain ⟨hsb, hsN⟩ := FinBlockSeq.mem_span_tailAfter_iff_lt_min.mp hs.1.1
        change N < s.min at hsN
        exact (A p₁.1).mem_span_tailAfter_iff_lt_min.mpr
          ⟨hk₁ ((A b).mem_span_tailAfter_iff_lt_min.mpr ⟨hsb, hNk₁.trans_lt hsN⟩),
            hNp₁.trans_lt hsN⟩
      · refine Filter.principal_mono.mpr fun s hs ↦ ⟨⟨?_, hs.1.2.2⟩, hs.2.2⟩
        obtain ⟨hsb, hsN⟩ := FinBlockSeq.mem_span_tailAfter_iff_lt_min.mp hs.1.1
        change N < s.min at hsN
        exact (A p₂.1).mem_span_tailAfter_iff_lt_min.mpr
          ⟨hk₂ ((A b).mem_span_tailAfter_iff_lt_min.mpr ⟨hsb, hNk₂.trans_lt hsN⟩),
            hNp₂.trans_lt hsN⟩
    refine Filter.iInf_neBot_of_directed hdir fun p ↦ Filter.principal_neBot_iff.mpr ?_
    let E : FinBlockSeq := (A p.1).tailAfter p.2.1
    have hEc : E.IsMinMaxCompatible V₀ V₁ :=
      (hchain p.1).1.tailAfter hV₀.le_cofinite hV₁.le_cofinite p.2.1
    obtain ⟨_, ⟨i, rfl⟩, hiX⟩ := V₀.nonempty_of_mem (Filter.inter_mem hEc.1 p.2.2.1.2)
    obtain ⟨_, ⟨j, rfl⟩, hjY, hj_gt⟩ := V₁.nonempty_of_mem
      (Filter.inter_mem hEc.2 (Filter.inter_mem p.2.2.2.2
        (compl_mem_of_finite hV₁.le_cofinite (Set.finite_le_nat (E.maxAt i)))))
    have hij : i < j := by_contra fun hge ↦ hj_gt (E.strictMono_maxAt.monotone (not_lt.mp hge))
    let s : FinNat := (E.blockFinNat i).union (E.blockFinNat j)
    refine ⟨s, ⟨⟨union_mem_span_aux (E.blockFinNat_mem_span i) (E.blockFinNat_mem_span j), ?_⟩, ?_⟩⟩
    · change s.min ∈ p.2.2.1.1
      have hs_min : s.min = E.minAt i := by
        rw [FinNat.min_union, ← FinBlockSeq.minAt_def, ← FinBlockSeq.minAt_def]
        exact min_eq_left (E.strictMono_minAt hij).le
      exact hs_min ▸ hiX
    · change s.max ∈ p.2.2.2.1
      have hs_max : s.max = E.maxAt j := by
        rw [FinNat.max_union, ← FinBlockSeq.maxAt_def, ← FinBlockSeq.maxAt_def]
        exact max_eq_right (E.strictMono_maxAt hij).le
      exact hs_max ▸ hjY
  obtain ⟨U, hUF⟩ := _root_.Ultrafilter.exists_le F
  have hbase_mem : ∀ p : Idx, baseSet p ∈ U := fun p ↦
    hUF (iInf_le (fun q : Idx ↦ Filter.principal (baseSet q)) p (Filter.mem_principal_self _))
  have hAb_mem : ∀ b : T, (A b).span ∈ U := fun b ↦ Filter.mem_of_superset
    (hbase_mem (b, 0, ⟨Set.univ, Filter.univ_mem⟩, ⟨Set.univ, Filter.univ_mem⟩))
    fun _ hs ↦ (A b).tailAfter_le 0 hs.1.1
  have hmin_eq : minMap U = V₀ :=
    FinBlockSeq.ultrafilter_eq_of_forall_mem fun X hX ↦ mem_minMap_iff.mpr
      (Filter.mem_of_superset (hbase_mem (e Set.univ, 0, ⟨X, hX⟩, ⟨Set.univ, Filter.univ_mem⟩))
        fun _ hs ↦ hs.1.2)
  have hmax_eq : maxMap U = V₁ :=
    FinBlockSeq.ultrafilter_eq_of_forall_mem fun Y hY ↦ mem_maxMap_iff.mpr
      (Filter.mem_of_superset (hbase_mem (e Set.univ, 0, ⟨Set.univ, Filter.univ_mem⟩, ⟨Y, hY⟩))
        fun _ hs ↦ hs.2)
  have hOU : IsOrderedUnion U := fun S hSU ↦ by
    let b : T := e S
    rcases (hchain b).2.2 with hsub | hdisj
    · exact ⟨A b, hAb_mem b, by simpa [b] using hsub⟩
    · exact False.elim <| U.empty_notMem (Set.inter_compl_self S ▸ Filter.inter_mem hSU
        (Filter.mem_of_superset (hAb_mem b)
          (Set.subset_compl_iff_disjoint_right.mpr (by simpa [b] using hdisj))))
  have hbdd_T : ∀ f : ℕ → T, ∃ b : T, ∀ n : ℕ, f n ≤ b := fun f ↦ by
    by_contra! hnot
    have hcov : (Set.univ : Set T) ⊆ ⋃ n : ℕ, Set.Iio (f n) := fun x _ ↦
      let ⟨n, hn⟩ := hnot x; Set.mem_iUnion.mpr ⟨n, hn⟩
    have : Countable T :=
      Set.countable_univ_iff.mp (Set.Countable.mono hcov (Set.countable_iUnion fun n ↦ hcnt (f n)))
    exact Cardinal.aleph0_lt_aleph_one.not_ge (hout ▸ Cardinal.mk_le_aleph0)
  refine ⟨U, ⟨hOU, fun X hX ↦ ?_⟩, hmin_eq, hmax_eq⟩
  let b : ℕ → T := fun n ↦ e (X n).span
  have hAb_le_X : ∀ n : ℕ, A (b n) ≤ X n := fun n ↦ by
    rcases (hchain (b n)).2.2 with hsub | hdisj
    · exact FinBlockSeq.le_iff_span_subset.mpr (by simpa [b] using hsub)
    · exact False.elim <| U.empty_notMem (Set.inter_compl_self (X n).span ▸
        Filter.inter_mem (hX n) (Filter.mem_of_superset (hAb_mem (b n))
          (Set.subset_compl_iff_disjoint_right.mpr (by simpa [b] using hdisj))))
  obtain ⟨b_star, hb_star⟩ := hbdd_T b
  exact ⟨A b_star, hAb_mem b_star, fun n ↦
    (hle_star (hb_star n)).trans (FinBlockSeq.leStar_of_le (hAb_le_X n))⟩

/-- **Blass's Prescribed-Projection Realization Theorem (`ContinuumHypothesis` form)**:
under `Cardinal.ContinuumHypothesis`, every pair of Rudin–Keisler nonisomorphic selective
ultrafilters `V₀ V₁ : Ultrafilter ℕ` is realized as `(minMap U, maxMap U)` for some stable
ordered-union ultrafilter `U` on `PaperLib.Order.FinNat`. -/
theorem exists_isStableOrderedUnion_minMap_maxMap_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) {V₀ V₁ : Ultrafilter ℕ}
    (hV₀ : V₀.IsSelective) (hV₁ : V₁.IsSelective) (hne : ¬ V₀.RudinKeislerEquiv V₁) :
    ∃ U : Ultrafilter FinNat, IsStableOrderedUnion U ∧ minMap U = V₀ ∧ maxMap U = V₁ :=
  exists_isStableOrderedUnion_minMap_maxMap_of_continuum_eq_aleph_one
    (Cardinal.continuumHypothesis_iff.mp hCH) hV₀ hV₁ hne

/-- Under `𝔠 = ℵ₁`, there exist Rudin–Keisler nonisomorphic selective ultrafilters on `ℕ`. -/
theorem exists_nonisomorphic_isSelective_of_continuum_eq_aleph_one
    (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ V₀ V₁ : Ultrafilter ℕ, V₀.IsSelective ∧ V₁.IsSelective ∧ ¬ V₀.RudinKeislerEquiv V₁ := by
  obtain ⟨U, hU⟩ := exists_isStableOrderedUnion_of_continuum_eq_aleph_one hCH
  exact ⟨minMap U, maxMap U, hU.isSelective_minMap, hU.isSelective_maxMap,
    hU.isOrderedUnion.not_rudinKeislerEquiv_minMap_maxMap⟩

/-- Under `Cardinal.ContinuumHypothesis`, there exist Rudin–Keisler nonisomorphic selective
ultrafilters on `ℕ`. -/
theorem exists_nonisomorphic_isSelective_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ V₀ V₁ : Ultrafilter ℕ, V₀.IsSelective ∧ V₁.IsSelective ∧ ¬ V₀.RudinKeislerEquiv V₁ :=
  exists_nonisomorphic_isSelective_of_continuum_eq_aleph_one
    (Cardinal.continuumHypothesis_iff.mp hCH)

end PaperLib.Ultrafilter
