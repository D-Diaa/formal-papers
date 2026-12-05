module

public import PaperLib.Topology.LawvereMetric.Completeness
public import PaperLib.Topology.LawvereMetric.Ideal
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.ScottContinuity

import Mathlib.Data.Fintype.EquivFin

/-!
# `[0, ∞]`-Scott Continuity, Open `[0, ∞]`-Filters, and Smyth Completeness

This module develops zero-sets of `[0, ∞]`-ideals, the tensor/join characterization of
`[0, ∞]`-ideals and cotensor/meet characterization of `[0, ∞]`-filters on cocomplete/complete
Lawvere metric spaces, Yoneda limits, `[0, ∞]`-Scott continuity and its order-theoretic
equivalence on cocomplete spaces, open `[0, ∞]`-filters, precompactness, and Smyth completeness,
following Vickers (2005), Antoniuk–Waszkiewicz (2011), Goubault-Larrecq (2013), and
Lai–Zhang (2020).

## Main declarations

* **Zero-sets of `[0, ∞]`-ideals and colimits as joins**: `LawvereMetric.weightZeroSet`,
  `LawvereMetric.isLowerSet_weightZeroSet`,
  `LawvereMetric.weightZeroSet_nonempty_of_isWeightIdeal`,
  `LawvereMetric.directedOn_weightZeroSet`, `LawvereMetric.idealWeight_weightZeroSet_eq`,
  `LawvereMetric.isColimit_iff_isLUB_weightZeroSet`.
* **Tensor/join and cotensor/meet characterizations**: `LawvereMetric.IsWeightIdeal.tensor_eq_sub`,
  `LawvereMetric.IsWeightIdeal.sup_eq_max`, `LawvereMetric.isWeightIdeal_iff_tensor_and_sup`,
  `LawvereMetric.isWeightIdeal_iff_tensor_and_sup_of`,
  `LawvereMetric.IsWeightFilter.cotensor_eq_sub`, `LawvereMetric.IsWeightFilter.inf_eq_max`,
  `LawvereMetric.isWeightFilter_iff_cotensor_and_inf`,
  `LawvereMetric.isWeightFilter_iff_cotensor_and_inf_of`.
* **Yoneda limits and `[0, ∞]`-Scott continuity**: `LawvereMetric.IsYonedaLimit`,
  `LawvereMetric.isYonedaLimit_iff_isColimit`, `LawvereMetric.IsLawvereScottContinuous`,
  `LawvereMetric.isLawvereScottContinuous_id`, `LawvereMetric.IsLawvereScottContinuous.comp`,
  `LawvereMetric.IsLawvereScottContinuous.isYonedaLimit_comp`,
  `LawvereMetric.isLawvereScottContinuous_iff_isYonedaLimit`,
  `LawvereMetric.isLawvereScottContinuous_iff_scottContinuous`,
  `LawvereMetric.IsLawvereLimitPreserving`, `LawvereMetric.isLawvereLimitPreserving_iff_lawvereOp`,
  `LawvereMetric.isLawvereLimitPreserving_iff_scottContinuous_op`,
  `LawvereMetric.isLawvereLimitPreserving_lawvereLeft_iff`.
* **Open `[0, ∞]`-filters, precompactness, and Smyth completeness**:
  `LawvereMetric.IsOpenWeightFilter`, `LawvereMetric.isOpenWeightFilter_iff_scottContinuous`,
  `LawvereMetric.isOpenWeightFilter_iff_forall_directed_isLUB`, `LawvereMetric.IsPrecompact`,
  `LawvereMetric.isPrecompact_of_finite`, `LawvereMetric.IsPrecompactSubset`,
  `LawvereMetric.isPrecompactSubset_iff`, `LawvereMetric.IsSmythComplete`,
  `LawvereMetric.isSmythComplete_iff_forall_isWeightIdeal_yonedaMap`,
  `LawvereMetric.IsSmythComplete.symmetrized_limit_of_isForwardCauchy`.
* **Non-vacuity and separation witnesses**:
  `LawvereMetric.isOpenWeightFilter_const_zero_lawvereLeft`,
  `LawvereMetric.exists_isWeightFilter_not_isOpenWeightFilter_rhoDist_nat`,
  `LawvereMetric.isSmythComplete_discrete_bool`,
  `LawvereMetric.not_isSmythComplete_unitIntervalRat`.
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace LawvereMetric

private lemma ennreal_le_of_forall_pos_le_add' {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0, 0 < ε → a ≤ b + (ε : ℝ≥0∞)) : a ≤ b :=
  ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by simpa only [add_comm] using h ε hε

private lemma iInf_sub_eq_of_nonempty {I : Type*} [Nonempty I] (F : I → ℝ≥0∞) (r : ℝ≥0∞) :
    (⨅ i : I, (F i - r)) = (⨅ i : I, F i) - r := by
  refine le_antisymm ?_ (le_iInf fun i ↦ tsub_le_tsub_right (iInf_le F i) r)
  by_cases hr : r = ⊤
  · subst hr; simp
  · rcases eq_or_lt_of_le (le_top : (⨅ i : I, F i) ≤ ⊤) with hm | hm
    · rw [hm, ENNReal.top_sub hr]; exact le_top
    · refine ennreal_le_of_forall_pos_le_add' fun ε hε ↦ ?_
      obtain ⟨i, hi⟩ := iInf_lt_iff.mp
        (ENNReal.lt_add_right hm.ne (ENNReal.coe_pos.mpr hε).ne')
      refine (iInf_le (fun j : I ↦ F j - r) i).trans ((tsub_le_tsub_right hi.le r).trans ?_)
      rw [tsub_le_iff_right]
      exact (add_le_add (le_tsub_add : (⨅ i : I, F i) ≤ (⨅ i : I, F i) - r + r) le_rfl).trans_eq
        (by ac_rfl)

private lemma iSup_max_eq' {ι : Sort*} (f g : ι → ℝ≥0∞) :
    ⨆ i : ι, max (f i) (g i) = max (⨆ i : ι, f i) (⨆ i : ι, g i) :=
  le_antisymm
    (iSup_le fun i ↦ max_le ((le_iSup f i).trans (le_max_left _ _))
      ((le_iSup g i).trans (le_max_right _ _)))
    (max_le (iSup_le fun i ↦ (le_max_left _ _).trans (le_iSup (fun j ↦ max (f j) (g j)) i))
      (iSup_le fun i ↦ (le_max_right _ _).trans (le_iSup (fun j ↦ max (f j) (g j)) i)))

private lemma iInf_max_eq_of_antitone' {I : Type*} [Preorder I] [IsDirectedOrder I]
    {F G : I → ℝ≥0∞} (hF : Antitone F) (hG : Antitone G) :
    ⨅ i : I, max (F i) (G i) = max (⨅ i : I, F i) (⨅ i : I, G i) :=
  le_antisymm (le_of_forall_gt fun _ ha ↦ by
      obtain ⟨i₁, hi₁⟩ := iInf_lt_iff.mp ((le_max_left _ _).trans_lt ha)
      obtain ⟨i₂, hi₂⟩ := iInf_lt_iff.mp ((le_max_right _ _).trans_lt ha)
      obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge i₁ i₂
      exact (iInf_le (fun i ↦ max (F i) (G i)) k).trans_lt
        (max_lt ((hF hk₁).trans_lt hi₁) ((hG hk₂).trans_lt hi₂)))
    (max_le (le_iInf fun i ↦ (iInf_le F i).trans (le_max_left _ _))
      (le_iInf fun i ↦ (iInf_le G i).trans (le_max_right _ _)))

private lemma iInf_biSup_max_eq {I : Type*} [Preorder I] [IsDirectedOrder I] (f g : I → ℝ≥0∞) :
    (⨅ i : I, ⨆ (j : I) (_ : i ≤ j), max (f j) (g j)) =
      max (⨅ i : I, ⨆ (j : I) (_ : i ≤ j), f j) (⨅ i : I, ⨆ (j : I) (_ : i ≤ j), g j) := by
  have hmax : (⨅ i : I, ⨆ (j : I) (_ : i ≤ j), max (f j) (g j)) =
      ⨅ i : I, max (⨆ (j : I) (_ : i ≤ j), f j) (⨆ (j : I) (_ : i ≤ j), g j) :=
    iInf_congr fun i ↦ (iSup_congr fun j ↦ by by_cases hij : i ≤ j <;> simp [hij]).trans
      (iSup_max_eq' _ _)
  rw [hmax]
  exact iInf_max_eq_of_antitone'
    (fun _ _ h ↦ iSup₂_le fun j hij ↦ le_iSup₂_of_le j (h.trans hij) le_rfl)
    (fun _ _ h ↦ iSup₂_le fun j hij ↦ le_iSup₂_of_le j (h.trans hij) le_rfl)

private lemma iInf_biSup_sub_eq {I : Type*} [LE I] [Nonempty I] (f : I → ℝ≥0∞) (r : ℝ≥0∞) :
    (⨅ i : I, ⨆ (j : I) (_ : i ≤ j), (f j - r)) = (⨅ i : I, ⨆ (j : I) (_ : i ≤ j), f j) - r := by
  have hsup : ∀ i : I, (⨆ (j : I) (_ : i ≤ j), (f j - r)) = (⨆ (j : I) (_ : i ≤ j), f j) - r :=
    fun _ ↦ by simp only [ENNReal.iSup_sub]
  simp only [hsup]; exact iInf_sub_eq_of_nonempty (fun i : I ↦ ⨆ (j : I) (_ : i ≤ j), f j) r

/-! ### 1. Zero-Sets of `[0, ∞]`-Ideals and Tensor/Join Characterizations -/
section ZeroSets

/-- The zero-set `{ x : X | φ x = 0 }` of a `[0, ∞]`-valued function `φ` on `X`. -/
def weightZeroSet {X : Type*} (φ : X → ℝ≥0∞) : Set X := { x : X | φ x = 0 }

lemma weightZeroSet_def {X : Type*} (φ : X → ℝ≥0∞) : weightZeroSet φ = { x : X | φ x = 0 } := rfl

@[simp, grind =] lemma mem_weightZeroSet_iff {X : Type*} {φ : X → ℝ≥0∞} {x : X} :
    x ∈ weightZeroSet φ ↔ φ x = 0 := Iff.rfl

/-- The zero-set of any weight on a Lawvere metric space `(X, d)` is downward closed in the
specialization preorder. -/
theorem isLowerSet_weightZeroSet {X : Type*} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {φ : X → ℝ≥0∞} (hφ : IsWeight d φ) :
    @IsLowerSet X (specializationPreorder d hd).toLE (weightZeroSet φ) := fun a b hba ha ↦ by
  rw [mem_weightZeroSet_iff, ← nonpos_iff_eq_zero]
  have hdba : d b a = 0 := (specializationPreorder_le d hd b a).mp hba
  exact (hφ.le_add b a).trans_eq (by rw [mem_weightZeroSet_iff.mp ha, hdba, add_zero])

private lemma rhoDist_idealWeight_dist_right {X : Type*} {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) (D : Set X) (y : X) :
    rhoDist X (idealWeight d D) (fun z ↦ d z y) = ⨆ a : D, d a.1 y := by
  calc rhoDist X (idealWeight d D) (fun z ↦ d z y)
      = ⨆ z : X, ⨆ a : D, (d z y - d z a.1) := by
          simp only [rhoDist_def, idealWeight_def, ENNReal.sub_iInf]
    _ = ⨆ a : D, rhoDist X (yonedaMap d a.1) (yonedaMap d y) :=
          iSup_comm.trans (by simp only [rhoDist_def, yonedaMap_apply])
    _ = ⨆ a : D, d a.1 y := by simp only [(isIsometry_yonedaMap hd).apply_eq]

private lemma isLUB_lawvereOp_iff_isGLB {X : Type*} {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    {A : Set X} {u : X} :
    @IsLUB X (specializationPreorder (lawvereOp d) hd.lawvereOp).toLE A u ↔
      @IsGLB X (specializationPreorder d hd).toLE A u := by
  let pOp := (specializationPreorder (lawvereOp d) hd.lawvereOp).toLE
  let p := (specializationPreorder d hd).toLE
  change (u ∈ @upperBounds X pOp A ∧ ∀ b ∈ @upperBounds X pOp A, pOp.le u b) ↔
    (u ∈ @lowerBounds X p A ∧ ∀ b ∈ @lowerBounds X p A, p.le b u)
  simp only [pOp, p, upperBounds, lowerBounds, mem_ofPred_eq, specializationPreorder_le,
    lawvereOp_apply]

end ZeroSets

section ZeroSetsAndIdeals

universe u
variable {X : Type u} {d : X → X → ℝ≥0∞}

/-- Every `[0, ∞]`-ideal shifts by truncated subtraction along tensors: if `t` is a tensor of `r`
with `x`, then `φ t = φ x - r`. -/
theorem IsWeightIdeal.tensor_eq_sub {φ : X → ℝ≥0∞} (hφ : IsWeightIdeal d φ) {x t : X} {r : ℝ≥0∞}
    (ht : IsTensor d r x t) : φ t = φ x - r := by
  obtain ⟨_, I, _, _, _, z, _, rfl⟩ := hφ
  simp only [netWeightLimit_def, ht.eq_sub]
  exact iInf_biSup_sub_eq (fun j : I ↦ d x (z j)) r

/-- On a cocomplete Lawvere metric space, every `[0, ∞]`-ideal turns binary specialization joins
into binary maxima. -/
theorem IsWeightIdeal.sup_eq_max (hd : IsLawvereMetric d) (hc : IsCocomplete d) {φ : X → ℝ≥0∞}
    (hφ : IsWeightIdeal d φ) {x y u : X}
    (hu : @IsLUB X (specializationPreorder d hd).toLE {x, y} u) :
    φ u = max (φ x) (φ y) := by
  obtain ⟨_, hjoin⟩ := (isCocomplete_iff_isTensored_and_join hd).mp hc
  obtain ⟨u', hu'_lub, hu'_dist⟩ := hjoin ({x, y} : Set X)
  have huu' : d u u' = 0 := (specializationPreorder_le d hd u u').mp (hu.2 hu'_lub.1)
  have hu'u : d u' u = 0 := (specializationPreorder_le d hd u' u).mp (hu'_lub.2 hu.1)
  have hdu : ∀ w : X, d u w = max (d x w) (d y w) := fun w ↦ by
    have heq : d u w = d u' w := le_antisymm
      ((hd.triangle u u' w).trans_eq (by rw [huu', zero_add]))
      ((hd.triangle u' u w).trans_eq (by rw [hu'u, zero_add]))
    rw [heq, hu'_dist w]
    refine le_antisymm (iSup_le fun a ↦ ?_) (max_le
      (le_iSup (fun a : ({x, y} : Set X) ↦ d a.1 w) ⟨x, mem_insert x {y}⟩)
      (le_iSup (fun a : ({x, y} : Set X) ↦ d a.1 w) ⟨y, mem_insert_of_mem x (mem_singleton y)⟩))
    rcases a.2 with hax | hmem
    · rw [hax]; exact le_max_left _ _
    · rw [mem_singleton_iff.mp hmem]; exact le_max_right _ _
  obtain ⟨_, I, _, _, _, z, _, rfl⟩ := hφ
  simp only [netWeightLimit_def, hdu]
  exact iInf_biSup_max_eq (fun j ↦ d x (z j)) (fun j ↦ d y (z j))

/-- On a cocomplete Lawvere metric space, the zero-set of every `[0, ∞]`-ideal is nonempty
(witnessed by any tensor `(φ x) ⊗ x`). -/
theorem weightZeroSet_nonempty_of_isWeightIdeal (hd : IsLawvereMetric d) (hc : IsCocomplete d)
    {φ : X → ℝ≥0∞} (hφ : IsWeightIdeal d φ) : (weightZeroSet φ).Nonempty :=
  let ⟨x₀⟩ := hc.nonempty
  let ⟨t, ht⟩ := (hc.isTensored hd) (φ x₀) x₀
  ⟨t, by rw [mem_weightZeroSet_iff, hφ.tensor_eq_sub ht, tsub_self]⟩

/-- On a cocomplete Lawvere metric space, the zero-set of every `[0, ∞]`-ideal is upward directed
in the specialization preorder. -/
theorem directedOn_weightZeroSet (hd : IsLawvereMetric d) (hc : IsCocomplete d) {φ : X → ℝ≥0∞}
    (hφ : IsWeightIdeal d φ) : DirectedOn (specializationLE d) (weightZeroSet φ) := by
  obtain ⟨_, hjoin⟩ := (isCocomplete_iff_isTensored_and_join hd).mp hc
  intro x hx y hy
  obtain ⟨u, hu_lub, _⟩ := hjoin ({x, y} : Set X)
  refine ⟨u, ?_, hu_lub.1 (mem_insert x {y}), hu_lub.1 (mem_insert_of_mem x (mem_singleton y))⟩
  rw [mem_weightZeroSet_iff, hφ.sup_eq_max hd hc hu_lub, mem_weightZeroSet_iff.mp hx,
    mem_weightZeroSet_iff.mp hy, max_self]

/-- On a cocomplete Lawvere metric space, every `[0, ∞]`-ideal `φ` is recovered as the order-ideal
weight `idealWeight d (weightZeroSet φ)` of its zero-set. -/
theorem idealWeight_weightZeroSet_eq (hd : IsLawvereMetric d) (hc : IsCocomplete d)
    {φ : X → ℝ≥0∞} (hφ : IsWeightIdeal d φ) : idealWeight d (weightZeroSet φ) = φ := by
  funext y; rw [idealWeight_def]
  obtain ⟨t, ht⟩ := (hc.isTensored hd) (φ y) y
  exact le_antisymm ((iInf_le (fun z : weightZeroSet φ ↦ d y z.1)
      ⟨t, by rw [mem_weightZeroSet_iff, hφ.tensor_eq_sub ht, tsub_self]⟩).trans (ht.dist_le hd))
    (le_iInf fun z ↦ (hφ.isWeight.le_add y z.1).trans_eq
      (by rw [mem_weightZeroSet_iff.mp z.2, zero_add]))

/-- On a cocomplete Lawvere metric space, colimits of any `[0, ∞]`-ideal `φ` coincide with least
upper bounds of its zero-set `weightZeroSet φ` in the specialization preorder. -/
theorem isColimit_iff_isLUB_weightZeroSet (hd : IsLawvereMetric d) (hc : IsCocomplete d)
    {φ : X → ℝ≥0∞} (hφ : IsWeightIdeal d φ) {a : X} :
    IsColimit d φ a ↔ @IsLUB X (specializationPreorder d hd).toLE (weightZeroSet φ) a := by
  have heq := idealWeight_weightZeroSet_eq hd hc hφ
  refine ⟨fun ha ↦ isLUB_specializationPreorder_of_dist_eq_iSup hd fun y ↦ ?_, fun ha ↦ ?_⟩
  · rw [← rhoDist_idealWeight_dist_right hd (weightZeroSet φ) y, heq]; exact ha y
  · obtain ⟨_, hjoin⟩ := (isCocomplete_iff_isTensored_and_join hd).mp hc
    obtain ⟨u, hu_lub, hu_dist⟩ := hjoin (weightZeroSet φ)
    have hcol_u : IsColimit d φ u := fun y ↦ by
      rw [← heq, rhoDist_idealWeight_dist_right hd (weightZeroSet φ) y]; exact hu_dist y
    exact hcol_u.of_specializationLE hd
      ((specializationPreorder_le d hd u a).mp (hu_lub.2 ha.1))
      ((specializationPreorder_le d hd a u).mp (ha.2 hu_lub.1))

/-- **Tensor/join characterization of `[0, ∞]`-ideals**: on a cocomplete Lawvere metric space
`(X, d)`, a function `φ : X → ℝ≥0∞` is a `[0, ∞]`-ideal if and only if `φ t = φ x - r` for every
tensor `t` of `r` with `x` and `φ u = max (φ x) (φ y)` for every binary specialization join `u`
of `{x, y}`. -/
theorem isWeightIdeal_iff_tensor_and_sup (hd : IsLawvereMetric d) (hc : IsCocomplete d)
    {φ : X → ℝ≥0∞} :
    IsWeightIdeal d φ ↔
      (∀ (x t : X) (r : ℝ≥0∞), IsTensor d r x t → φ t = φ x - r) ∧
        (∀ (x y u : X), @IsLUB X (specializationPreorder d hd).toLE {x, y} u →
          φ u = max (φ x) (φ y)) := by
  refine ⟨fun hφ ↦ ⟨fun _ _ _ ht ↦ hφ.tensor_eq_sub ht, fun _ _ _ hu ↦ hφ.sup_eq_max hd hc hu⟩,
    fun ⟨htens, hsup⟩ ↦ ?_⟩
  have hw : IsWeight d φ := fun x y ↦ by
    obtain ⟨t, ht⟩ := (hc.isTensored hd) (d x y) x
    have hlub : @IsLUB X (specializationPreorder d hd).toLE {t, y} y :=
      ⟨fun z hz ↦ (specializationPreorder_le d hd z y).mpr <| by
        rcases hz with rfl | hz
        · rw [ht y, tsub_self]
        · rw [mem_singleton_iff.mp hz]; exact hd.self y,
        fun _ hb ↦ hb (mem_insert_of_mem t (mem_singleton y))⟩
    have hle : φ t ≤ φ y := (le_max_left (φ t) (φ y)).trans_eq (hsup t y y hlub).symm
    rw [htens x t (d x y) ht] at hle; exact tsub_le_iff_right.mp hle
  obtain ⟨_, hjoin⟩ := (isCocomplete_iff_isTensored_and_join hd).mp hc
  have hZne : (weightZeroSet φ).Nonempty :=
    let ⟨x₀⟩ := hc.nonempty; let ⟨t₀, ht₀⟩ := (hc.isTensored hd) (φ x₀) x₀
    ⟨t₀, by rw [mem_weightZeroSet_iff, htens x₀ t₀ (φ x₀) ht₀, tsub_self]⟩
  have hZdir : DirectedOn (specializationLE d) (weightZeroSet φ) := fun x hx y hy ↦ by
    obtain ⟨u, hu_lub, _⟩ := hjoin ({x, y} : Set X)
    refine ⟨u, ?_, hu_lub.1 (mem_insert x {y}), hu_lub.1 (mem_insert_of_mem x (mem_singleton y))⟩
    rw [mem_weightZeroSet_iff, hsup x y u hu_lub, mem_weightZeroSet_iff.mp hx,
      mem_weightZeroSet_iff.mp hy, max_self]
  have heq : idealWeight d (weightZeroSet φ) = φ := funext fun y ↦ by
    rw [idealWeight_def]; obtain ⟨t, ht⟩ := (hc.isTensored hd) (φ y) y
    exact le_antisymm ((iInf_le (fun z : weightZeroSet φ ↦ d y z.1)
        ⟨t, by rw [mem_weightZeroSet_iff, htens y t (φ y) ht, tsub_self]⟩).trans (ht.dist_le hd))
      (le_iInf fun z ↦ (hw y z.1).trans_eq (by rw [mem_weightZeroSet_iff.mp z.2, zero_add]))
  rw [← heq]; exact isWeightIdeal_idealWeight hd hZne hZdir

/-- Specialization of `isWeightIdeal_iff_tensor_and_sup` to explicit tensor and binary-join
operations on a separated cocomplete Lawvere metric space. -/
theorem isWeightIdeal_iff_tensor_and_sup_of (hd : IsLawvereMetric d) (hsep : IsSeparated d)
    (hc : IsCocomplete d) {tens : ℝ≥0∞ → X → X} {supOp : X → X → X}
    (htens : ∀ r x, IsTensor d r x (tens r x))
    (hsup : ∀ x y, @IsLUB X (specializationPreorder d hd).toLE {x, y} (supOp x y))
    {φ : X → ℝ≥0∞} :
    IsWeightIdeal d φ ↔
      (∀ (r : ℝ≥0∞) (x : X), φ (tens r x) = φ x - r) ∧
        (∀ x y : X, φ (supOp x y) = max (φ x) (φ y)) := by
  rw [isWeightIdeal_iff_tensor_and_sup hd hc]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun r x ↦ h₁ x (tens r x) r (htens r x),
    fun x y ↦ h₂ x y (supOp x y) (hsup x y)⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩⟩
  · intro x t r ht; rw [ht.eq_of_isTensor hd hsep (htens r x)]; exact h₁ r x
  · intro x y u hu
    rw [hsep.eq_of_eq_zero
      ((specializationPreorder_le d hd u (supOp x y)).mp (hu.2 (hsup x y).1))
      ((specializationPreorder_le d hd (supOp x y) u).mp ((hsup x y).2 hu.1))]
    exact h₂ x y

/-- Every `[0, ∞]`-filter shifts by truncated subtraction along cotensors: if `t` is a cotensor of
`r` with `x`, then `lam t = lam x - r`. -/
theorem IsWeightFilter.cotensor_eq_sub {lam : X → ℝ≥0∞} (hlam : IsWeightFilter d lam) {x t : X}
    {r : ℝ≥0∞} (ht : IsCotensor d r x t) : lam t = lam x - r :=
  IsWeightIdeal.tensor_eq_sub hlam (isCotensor_iff_isTensor_lawvereOp.mp ht)

/-- On a complete Lawvere metric space, every `[0, ∞]`-filter turns binary specialization meets
into binary maxima. -/
theorem IsWeightFilter.inf_eq_max (hd : IsLawvereMetric d) (hc : IsComplete d) {lam : X → ℝ≥0∞}
    (hlam : IsWeightFilter d lam) {x y u : X}
    (hu : @IsGLB X (specializationPreorder d hd).toLE {x, y} u) :
    lam u = max (lam x) (lam y) :=
  IsWeightIdeal.sup_eq_max hd.lawvereOp (isComplete_iff_isCocomplete_lawvereOp.mp hc) hlam
    ((isLUB_lawvereOp_iff_isGLB hd).mpr hu)

/-- **Cotensor/meet characterization of `[0, ∞]`-filters**: on a complete Lawvere metric space
`(X, d)`, a function `lam : X → ℝ≥0∞` is a `[0, ∞]`-filter if and only if `lam t = lam x - r` for
every cotensor `t` of `r` with `x` and `lam u = max (lam x) (lam y)` for every binary
specialization meet `u` of `{x, y}`. -/
theorem isWeightFilter_iff_cotensor_and_inf (hd : IsLawvereMetric d) (hc : IsComplete d)
    {lam : X → ℝ≥0∞} : IsWeightFilter d lam ↔
      (∀ (x t : X) (r : ℝ≥0∞), IsCotensor d r x t → lam t = lam x - r) ∧
        (∀ (x y u : X), @IsGLB X (specializationPreorder d hd).toLE {x, y} u →
          lam u = max (lam x) (lam y)) := by
  rw [isWeightFilter_iff,
    isWeightIdeal_iff_tensor_and_sup hd.lawvereOp (isComplete_iff_isCocomplete_lawvereOp.mp hc)]
  simp only [isCotensor_iff_isTensor_lawvereOp, isLUB_lawvereOp_iff_isGLB hd]

/-- Specialization of `isWeightFilter_iff_cotensor_and_inf` to explicit cotensor and binary-meet
operations on a separated complete Lawvere metric space. -/
theorem isWeightFilter_iff_cotensor_and_inf_of (hd : IsLawvereMetric d) (hsep : IsSeparated d)
    (hc : IsComplete d) {cot : ℝ≥0∞ → X → X} {infOp : X → X → X}
    (hcot : ∀ r x, IsCotensor d r x (cot r x))
    (hinf : ∀ x y, @IsGLB X (specializationPreorder d hd).toLE {x, y} (infOp x y))
    {lam : X → ℝ≥0∞} : IsWeightFilter d lam ↔
      (∀ (r : ℝ≥0∞) (x : X), lam (cot r x) = lam x - r) ∧
        (∀ x y : X, lam (infOp x y) = max (lam x) (lam y)) := by
  rw [isWeightFilter_iff, isWeightIdeal_iff_tensor_and_sup_of hd.lawvereOp
    (isSeparated_lawvereOp_iff.mpr hsep) (isComplete_iff_isCocomplete_lawvereOp.mp hc)
    (fun r x ↦ isCotensor_iff_isTensor_lawvereOp.mp (hcot r x))
    (fun x y ↦ (isLUB_lawvereOp_iff_isGLB hd).mpr (hinf x y))]
end ZeroSetsAndIdeals

/-! ### 2. Yoneda Limits, `[0, ∞]`-Scott Continuity, and Dual Limit Preservation -/
section YonedaLimits

/-- A point `a : X` is a *Yoneda limit* of a net `x : I → X` in `(X, d)` if
`d a y = ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d (x j) y` for all `y : X`. -/
def IsYonedaLimit {X I : Type*} [LE I] (d : X → X → ℝ≥0∞) (x : I → X) (a : X) : Prop :=
  ∀ y : X, d a y = ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d (x j) y

lemma isYonedaLimit_def {X I : Type*} [LE I] (d : X → X → ℝ≥0∞) (x : I → X) (a : X) :
    IsYonedaLimit d x a = (∀ y : X, d a y = ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d (x j) y) := rfl

@[simp, grind =] lemma isYonedaLimit_iff {X I : Type*} [LE I] {d : X → X → ℝ≥0∞} {x : I → X}
    {a : X} : IsYonedaLimit d x a ↔ ∀ y : X, d a y = ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d (x j) y :=
  Iff.rfl

private lemma rhoDist_netWeightLimit_dist_right {X I : Type*} [Preorder I] {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) {x : I → X} (hx : IsForwardCauchy d x) (y : X) :
    rhoDist X (netWeightLimit d x) (fun z ↦ d z y) =
      ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d (x j) y := by
  refine le_antisymm (rhoDist_le_iff_le_add.mpr fun z ↦ ?_) ?_
  · rw [ENNReal.iInf_add]; refine le_iInf fun i ↦ ?_
    rcases eq_or_lt_of_le (le_top : netWeightLimit d x z ≤ ⊤) with htop | hlt
    · rw [htop, add_top]; exact le_top
    · refine ennreal_le_of_forall_pos_le_add' fun ε hε ↦ ?_
      have hlt' : netWeightLimit d x z < netWeightLimit d x z + (ε : ℝ≥0∞) :=
        ENNReal.lt_add_right hlt.ne (ENNReal.coe_pos.mpr hε).ne'
      obtain ⟨k, hk⟩ := iInf_lt_iff.mp (by simpa only [netWeightLimit_def] using hlt')
      have : IsDirectedOrder I := hx.isDirectedOrder
      obtain ⟨m, him, hkm⟩ := exists_ge_ge i k
      have hzm : d z (x m) ≤ netWeightLimit d x z + (ε : ℝ≥0∞) :=
        (le_iSup₂_of_le m hkm le_rfl).trans hk.le
      have hmy : d (x m) y ≤ ⨆ (j : I) (_ : i ≤ j), d (x j) y := le_iSup₂_of_le m him le_rfl
      exact ((hd.triangle z (x m) y).trans (add_le_add hzm hmy)).trans_eq (by ac_rfl)
  · refine ennreal_le_of_forall_pos_le_add' fun ε hε ↦ ?_
    obtain ⟨i₀, hi₀⟩ := hx.exists_le hε
    refine (iInf_le (fun i : I ↦ ⨆ (j : I) (_ : i ≤ j), d (x j) y) i₀).trans
      (iSup₂_le fun j hij ↦ ?_)
    have hxj : netWeightLimit d x (x j) ≤ (ε : ℝ≥0∞) :=
      (iInf_le (fun k : I ↦ ⨆ (m : I) (_ : k ≤ m), d (x j) (x m)) j).trans
        (iSup₂_le fun m hjm ↦ hi₀ j m hij hjm)
    exact (le_rhoDist_add (netWeightLimit d x) (fun z ↦ d z y) (x j)).trans
      (add_le_add le_rfl hxj)

/-- For any forward Cauchy net `x` in a Lawvere metric space `(X, d)`, Yoneda limits of `x`
coincide with colimits of its net weight limit `netWeightLimit d x`. -/
theorem isYonedaLimit_iff_isColimit {X I : Type*} [Preorder I] {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) {x : I → X} (hx : IsForwardCauchy d x) {a : X} :
    IsYonedaLimit d x a ↔ IsColimit d (netWeightLimit d x) a := by
  simp only [isYonedaLimit_iff, isColimit_iff, rhoDist_netWeightLimit_dist_right hd hx]

private lemma pushWeight_idealWeight_eq {X Y : Type*} {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY) {f : X → Y}
    (hf : IsNonExpansive dX dY f) (D : Set X) :
    pushWeight dY f (idealWeight dX D) = idealWeight dY (f '' D) := by
  funext y; simp only [pushWeight_def, idealWeight_def, ENNReal.iInf_add]; rw [iInf_comm]
  have hleft : (⨅ a : D, ⨅ w : X, (dX w a.1 + dY y (f w))) = ⨅ a : D, dY y (f a.1) :=
    iInf_congr fun a ↦ le_antisymm
      ((iInf_le (fun w : X ↦ dX w a.1 + dY y (f w)) a.1).trans_eq (by rw [hdX.self a.1, zero_add]))
      (le_iInf fun w ↦ ((hdY.triangle y (f w) (f a.1)).trans
        (add_le_add le_rfl (hf w a.1))).trans_eq (add_comm _ _))
  rw [hleft]
  exact le_antisymm
    (le_iInf fun b ↦ let ⟨x, hx, hfx⟩ := b.2;
      (iInf_le (fun a : D ↦ dY y (f a.1)) ⟨x, hx⟩).trans_eq (congrArg (dY y) hfx))
    (le_iInf fun a ↦ iInf_le (fun b : (f '' D : Set Y) ↦ dY y b.1) ⟨f a.1, a.1, a.2, rfl⟩)

private lemma isLUB_lawvereLeft_image_iff {X : Type*} (f : X → ℝ≥0∞) (D : Set X) (m : ℝ≥0∞) :
    @IsLUB ℝ≥0∞ (specializationPreorder lawvereLeft isLawvereMetric_lawvereLeft).toLE
      (f '' D) m ↔ m = ⨅ x : D, f x.1 := by
  let p := (specializationPreorder lawvereLeft isLawvereMetric_lawvereLeft).toLE
  change (m ∈ @upperBounds ℝ≥0∞ p (f '' D) ∧ ∀ b ∈ @upperBounds ℝ≥0∞ p (f '' D), p.le m b) ↔ _
  simp only [p, upperBounds, mem_ofPred_eq, specializationPreorder_le, lawvereLeft_apply,
    tsub_eq_zero_iff_le, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun ⟨hlow, hgreat⟩ ↦ le_antisymm (le_iInf fun x ↦ hlow x.1 x.2)
      (hgreat (⨅ x : D, f x.1) fun a ha ↦ iInf_le (fun x : D ↦ f x.1) ⟨a, ha⟩),
    by rintro rfl; exact ⟨fun a ha ↦ iInf_le (fun x : D ↦ f x.1) ⟨a, ha⟩,
      fun b hb ↦ le_iInf fun x ↦ hb x.1 x.2⟩⟩

private lemma isGLB_lawvereLeft_image_iff {X : Type*} (f : X → ℝ≥0∞) (D : Set X) (m : ℝ≥0∞) :
    @IsGLB ℝ≥0∞ (specializationPreorder lawvereLeft isLawvereMetric_lawvereLeft).toLE
      (f '' D) m ↔ m = ⨆ x : D, f x.1 := by
  let p := (specializationPreorder lawvereLeft isLawvereMetric_lawvereLeft).toLE
  change (m ∈ @lowerBounds ℝ≥0∞ p (f '' D) ∧ ∀ b ∈ @lowerBounds ℝ≥0∞ p (f '' D), p.le b m) ↔ _
  simp only [p, lowerBounds, mem_ofPred_eq, specializationPreorder_le, lawvereLeft_apply,
    tsub_eq_zero_iff_le, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun ⟨hup, hleast⟩ ↦ le_antisymm
      (hleast (⨆ x : D, f x.1) fun a ha ↦ le_iSup (fun x : D ↦ f x.1) ⟨a, ha⟩)
      (iSup_le fun x ↦ hup x.1 x.2),
    by rintro rfl; exact ⟨fun a ha ↦ le_iSup (fun x : D ↦ f x.1) ⟨a, ha⟩,
      fun b hb ↦ iSup_le fun x ↦ hb x.1 x.2⟩⟩

end YonedaLimits

section ScottContinuity
universe u v w
variable {X : Type u} {Y : Type v}

/-- A map `f : X → Y` is *`[0, ∞]`-Scott continuous* from `(X, dX)` to `(Y, dY)` if it is
non-expansive and preserves colimits of `[0, ∞]`-ideals along `pushWeight dY f`. -/
def IsLawvereScottContinuous {X : Type u} {Y : Type v}
    (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  IsNonExpansive dX dY f ∧ ∀ φ : X → ℝ≥0∞, IsWeightIdeal dX φ →
    ∀ a : X, IsColimit dX φ a → IsColimit dY (pushWeight dY f φ) (f a)

lemma isLawvereScottContinuous_def (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsLawvereScottContinuous dX dY f =
      (IsNonExpansive dX dY f ∧ ∀ φ : X → ℝ≥0∞, IsWeightIdeal dX φ →
        ∀ a : X, IsColimit dX φ a → IsColimit dY (pushWeight dY f φ) (f a)) := rfl

@[simp, grind =] lemma isLawvereScottContinuous_iff {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} : IsLawvereScottContinuous dX dY f ↔
      IsNonExpansive dX dY f ∧ ∀ φ : X → ℝ≥0∞, IsWeightIdeal dX φ →
        ∀ a : X, IsColimit dX φ a → IsColimit dY (pushWeight dY f φ) (f a) := Iff.rfl

lemma IsLawvereScottContinuous.isNonExpansive {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} (hf : IsLawvereScottContinuous dX dY f) : IsNonExpansive dX dY f := hf.1

lemma IsLawvereScottContinuous.isColimit_pushWeight {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} (hf : IsLawvereScottContinuous dX dY f) {φ : X → ℝ≥0∞} (hφ : IsWeightIdeal dX φ)
    {a : X} (ha : IsColimit dX φ a) : IsColimit dY (pushWeight dY f φ) (f a) := hf.2 φ hφ a ha

/-- The identity map on any Lawvere metric space is `[0, ∞]`-Scott continuous. -/
theorem isLawvereScottContinuous_id {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) :
    IsLawvereScottContinuous d d id :=
  ⟨isNonExpansive_id d, fun _ hφ _ ha ↦ by rwa [pushWeight_id hd hφ.isWeight]⟩

/-- Composition of `[0, ∞]`-Scott continuous maps between Lawvere metric spaces is `[0, ∞]`-Scott
continuous. -/
theorem IsLawvereScottContinuous.comp {Z : Type w} {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {dZ : Z → Z → ℝ≥0∞} (hdY : IsLawvereMetric dY) (hdZ : IsLawvereMetric dZ)
    {g : Y → Z} {f : X → Y} (hg : IsLawvereScottContinuous dY dZ g)
    (hf : IsLawvereScottContinuous dX dY f) : IsLawvereScottContinuous dX dZ (g ∘ f) := by
  refine ⟨hg.isNonExpansive.comp hf.isNonExpansive, fun φ hφ a ha ↦ ?_⟩
  rw [← pushWeight_comp hdY hdZ hg.isNonExpansive f φ]
  exact hg.isColimit_pushWeight (hφ.pushWeight hdY hf.isNonExpansive)
    (hf.isColimit_pushWeight hφ ha)

private lemma pushWeight_netWeightLimit_eq {I : Type w} [Preorder I]
    {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} (hdY : IsLawvereMetric dY)
    {f : X → Y} (hf : IsNonExpansive dX dY f) {x : I → X} (hx : IsForwardCauchy dX x) :
    pushWeight dY f (netWeightLimit dX x) = netWeightLimit dY (f ∘ x) :=
  funext fun y ↦ by
    have hlam : IsCoweight dX (fun a ↦ dY y (f a)) := fun a₁ a₂ ↦
      (hdY.triangle y (f a₁) (f a₂)).trans (add_le_add le_rfl (hf a₁ a₂))
    simpa only [pushWeight_def, fork_def, netWeightLimit_def, Function.comp_apply] using
      fork_netWeightLimit_coweight hx hlam

/-- Any `[0, ∞]`-Scott continuous map between Lawvere metric spaces preserves Yoneda limits of
forward Cauchy nets over an index preorder in any universe. -/
theorem IsLawvereScottContinuous.isYonedaLimit_comp {I : Type w} [Preorder I]
    {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞} (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY)
    {f : X → Y} (hf : IsLawvereScottContinuous dX dY f)
    {x : I → X} (hx : IsForwardCauchy dX x) {a : X} (ha : IsYonedaLimit dX x a) :
    IsYonedaLimit dY (f ∘ x) (f a) := by
  rw [isYonedaLimit_iff_isColimit hdY (hf.isNonExpansive.isForwardCauchy hx),
    ← pushWeight_netWeightLimit_eq hdY hf.isNonExpansive hx]
  exact hf.isColimit_pushWeight (isWeightIdeal_of_isForwardCauchy hdX hx)
    ((isYonedaLimit_iff_isColimit hdX hx).mp ha)

/-- `[0, ∞]`-Scott continuity between Lawvere metric spaces is equivalent to non-expansiveness
together with preservation of Yoneda limits of forward Cauchy nets. -/
theorem isLawvereScottContinuous_iff_isYonedaLimit {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY) {f : X → Y} :
    IsLawvereScottContinuous dX dY f ↔
      IsNonExpansive dX dY f ∧
        ∀ {I : Type u} [Preorder I] (x : I → X) (a : X),
          IsForwardCauchy dX x → IsYonedaLimit dX x a → IsYonedaLimit dY (f ∘ x) (f a) := by
  refine ⟨fun hf ↦ ⟨hf.isNonExpansive, fun x a hx ha ↦ hf.isYonedaLimit_comp hdX hdY hx ha⟩,
    fun ⟨hf, hyon⟩ ↦ ⟨hf, fun φ hφ a ha ↦ ?_⟩⟩
  obtain ⟨_, I, _, _, _, x, hx, rfl⟩ := hφ
  rw [pushWeight_netWeightLimit_eq hdY hf hx,
    ← isYonedaLimit_iff_isColimit hdY (hf.isForwardCauchy hx)]
  exact hyon x a hx ((isYonedaLimit_iff_isColimit hdX hx).mpr ha)

/-- **Order-theoretic characterization of `[0, ∞]`-Scott continuity**: for any non-expansive map
`f : X → Y` between cocomplete Lawvere metric spaces, `f` is `[0, ∞]`-Scott continuous if and only
if it is Scott continuous between their specialization preorders. -/
theorem isLawvereScottContinuous_iff_scottContinuous {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY)
    (hcX : IsCocomplete dX) (hcY : IsCocomplete dY) {f : X → Y} (hf : IsNonExpansive dX dY f) :
    IsLawvereScottContinuous dX dY f ↔
      @ScottContinuous X Y (specializationPreorder dX hdX) (specializationPreorder dY hdY) f := by
  constructor
  · intro hsc D hDne hDdir a ha
    have hφ : IsWeightIdeal dX (idealWeight dX D) := isWeightIdeal_idealWeight hdX hDne hDdir
    obtain ⟨_, hjoinX⟩ := (isCocomplete_iff_isTensored_and_join hdX).mp hcX
    obtain ⟨u, hu_lub, hu_dist⟩ := hjoinX D
    have hcol_u : IsColimit dX (idealWeight dX D) u := fun z ↦ by
      rw [rhoDist_idealWeight_dist_right hdX D z]; exact hu_dist z
    have hcol_a : IsColimit dX (idealWeight dX D) a := hcol_u.of_specializationLE hdX
      ((specializationPreorder_le dX hdX u a).mp (hu_lub.2 ha.1))
      ((specializationPreorder_le dX hdX a u).mp (ha.2 hu_lub.1))
    have hcol_fa : IsColimit dY (idealWeight dY (f '' D)) (f a) := by
      rw [← pushWeight_idealWeight_eq hdX hdY hf D]; exact hsc.isColimit_pushWeight hφ hcol_a
    refine isLUB_specializationPreorder_of_dist_eq_iSup hdY fun z ↦ ?_
    rw [← rhoDist_idealWeight_dist_right hdY (f '' D) z]; exact hcol_fa z
  · intro hscott
    refine ⟨hf, fun φ hφ a ha ↦ ?_⟩
    have hfa_lub : @IsLUB Y (specializationPreorder dY hdY).toLE (f '' weightZeroSet φ) (f a) :=
      hscott (weightZeroSet_nonempty_of_isWeightIdeal hdX hcX hφ)
        (directedOn_weightZeroSet hdX hcX hφ)
        ((isColimit_iff_isLUB_weightZeroSet hdX hcX hφ).mp ha)
    have hpush : pushWeight dY f φ = idealWeight dY (f '' weightZeroSet φ) := by
      nth_rw 1 [← idealWeight_weightZeroSet_eq hdX hcX hφ]
      exact pushWeight_idealWeight_eq hdX hdY hf (weightZeroSet φ)
    rw [hpush]
    obtain ⟨_, hjoinY⟩ := (isCocomplete_iff_isTensored_and_join hdY).mp hcY
    obtain ⟨v, hv_lub, hv_dist⟩ := hjoinY (f '' weightZeroSet φ)
    have hcol_v : IsColimit dY (idealWeight dY (f '' weightZeroSet φ)) v := fun z ↦ by
      rw [rhoDist_idealWeight_dist_right hdY (f '' weightZeroSet φ) z]; exact hv_dist z
    exact hcol_v.of_specializationLE hdY
      ((specializationPreorder_le dY hdY v (f a)).mp (hv_lub.2 hfa_lub.1))
      ((specializationPreorder_le dY hdY (f a) v).mp (hfa_lub.2 hv_lub.1))

/-- A map `f : X → Y` is *limit-preserving for `[0, ∞]`-filters* from `(X, dX)` to `(Y, dY)` if it
is non-expansive and preserves limits of `[0, ∞]`-filters along `pushWeight (lawvereOp dY) f`. -/
def IsLawvereLimitPreserving {X : Type u} {Y : Type v}
    (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) : Prop :=
  IsNonExpansive dX dY f ∧ ∀ lam : X → ℝ≥0∞, IsWeightFilter dX lam →
    ∀ a : X, IsLimit dX lam a → IsLimit dY (pushWeight (lawvereOp dY) f lam) (f a)

lemma isLawvereLimitPreserving_def (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) :
    IsLawvereLimitPreserving dX dY f =
      (IsNonExpansive dX dY f ∧ ∀ lam : X → ℝ≥0∞, IsWeightFilter dX lam →
        ∀ a : X, IsLimit dX lam a → IsLimit dY (pushWeight (lawvereOp dY) f lam) (f a)) := rfl

@[simp, grind =] lemma isLawvereLimitPreserving_iff {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} : IsLawvereLimitPreserving dX dY f ↔
      IsNonExpansive dX dY f ∧ ∀ lam : X → ℝ≥0∞, IsWeightFilter dX lam →
        ∀ a : X, IsLimit dX lam a → IsLimit dY (pushWeight (lawvereOp dY) f lam) (f a) := Iff.rfl

lemma IsLawvereLimitPreserving.isNonExpansive {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} (hf : IsLawvereLimitPreserving dX dY f) : IsNonExpansive dX dY f := hf.1

lemma IsLawvereLimitPreserving.isLimit_pushWeight {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} (hf : IsLawvereLimitPreserving dX dY f) {lam : X → ℝ≥0∞}
    (hlam : IsWeightFilter dX lam) {a : X} (ha : IsLimit dX lam a) :
    IsLimit dY (pushWeight (lawvereOp dY) f lam) (f a) := hf.2 lam hlam a ha

/-- `IsLawvereLimitPreserving dX dY f` is equivalent to `[0, ∞]`-Scott continuity between the
opposite spaces `(X, lawvereOp dX)` and `(Y, lawvereOp dY)`. -/
theorem isLawvereLimitPreserving_iff_lawvereOp {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    {f : X → Y} :
    IsLawvereLimitPreserving dX dY f ↔ IsLawvereScottContinuous (lawvereOp dX) (lawvereOp dY) f :=
  by simp only [isLawvereLimitPreserving_iff, isLawvereScottContinuous_iff,
      isNonExpansive_lawvereOp_iff, isWeightFilter_iff, isLimit_iff_isColimit_lawvereOp]

/-- **Dual order-theoretic characterization of `[0, ∞]`-filter limit preservation**: for any
non-expansive map `f : X → Y` between complete Lawvere metric spaces, `f` preserves limits of
`[0, ∞]`-filters if and only if it preserves greatest lower bounds of nonempty downward-directed
subsets in the specialization preorder. -/
theorem isLawvereLimitPreserving_iff_scottContinuous_op {dX : X → X → ℝ≥0∞} {dY : Y → Y → ℝ≥0∞}
    (hdX : IsLawvereMetric dX) (hdY : IsLawvereMetric dY)
    (hcX : IsComplete dX) (hcY : IsComplete dY) {f : X → Y} (hf : IsNonExpansive dX dY f) :
    IsLawvereLimitPreserving dX dY f ↔
      ∀ (D : Set X) (a : X), D.Nonempty → DirectedOn (fun x y ↦ specializationLE dX y x) D →
        @IsGLB X (specializationPreorder dX hdX).toLE D a →
        @IsGLB Y (specializationPreorder dY hdY).toLE (f '' D) (f a) := by
  rw [isLawvereLimitPreserving_iff_lawvereOp,
    isLawvereScottContinuous_iff_scottContinuous hdX.lawvereOp hdY.lawvereOp
      (isComplete_iff_isCocomplete_lawvereOp.mp hcX)
      (isComplete_iff_isCocomplete_lawvereOp.mp hcY) (isNonExpansive_lawvereOp_iff.mpr hf)]
  change (∀ ⦃D : Set X⦄, D.Nonempty → DirectedOn (specializationLE (lawvereOp dX)) D →
      ∀ ⦃a : X⦄, @IsLUB X (specializationPreorder (lawvereOp dX) hdX.lawvereOp).toLE D a →
        @IsLUB Y (specializationPreorder (lawvereOp dY) hdY.lawvereOp).toLE (f '' D) (f a)) ↔ _
  exact ⟨fun h D a hne hdir ha ↦ (isLUB_lawvereOp_iff_isGLB hdY).mp
      (h hne hdir ((isLUB_lawvereOp_iff_isGLB hdX).mpr ha)),
    fun h D hne hdir a ha ↦ (isLUB_lawvereOp_iff_isGLB hdY).mpr
      (h D a hne hdir ((isLUB_lawvereOp_iff_isGLB hdX).mp ha))⟩

/-- Specialization of `isLawvereLimitPreserving_iff_scottContinuous_op` to coweights
`lam : X → ℝ≥0∞` into `(ℝ≥0∞, lawvereLeft)` on a complete Lawvere metric space: `lam` preserves
limits of `[0, ∞]`-filters if and only if `lam a = ⨆ x : D, lam x.1` for every nonempty
downward-directed subset `D` with greatest lower bound `a`. -/
theorem isLawvereLimitPreserving_lawvereLeft_iff {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (hc : IsComplete d) {lam : X → ℝ≥0∞} (hlam : IsCoweight d lam) :
    IsLawvereLimitPreserving d lawvereLeft lam ↔
      ∀ (D : Set X) (a : X), D.Nonempty → DirectedOn (fun x y ↦ specializationLE d y x) D →
        @IsGLB X (specializationPreorder d hd).toLE D a → lam a = ⨆ x : D, lam x.1 := by
  rw [isLawvereLimitPreserving_iff_scottContinuous_op hd isLawvereMetric_lawvereLeft hc
    isComplete_lawvereLeft (isCoweight_iff_isNonExpansive.mp hlam)]
  simp only [isGLB_lawvereLeft_image_iff]
end ScottContinuity

/-! ### 3. Open `[0, ∞]`-Filters -/
section OpenWeightFilters
universe u
variable {X : Type u}

/-- An *open `[0, ∞]`-filter* on `(X, d)` is a `[0, ∞]`-filter `lam : X → ℝ≥0∞` that is
`[0, ∞]`-Scott continuous into `(ℝ≥0∞, lawvereLeft)`. -/
def IsOpenWeightFilter {X : Type u} (d : X → X → ℝ≥0∞) (lam : X → ℝ≥0∞) : Prop :=
  IsWeightFilter d lam ∧ IsLawvereScottContinuous d lawvereLeft lam

lemma isOpenWeightFilter_def (d : X → X → ℝ≥0∞) (lam : X → ℝ≥0∞) :
    IsOpenWeightFilter d lam =
      (IsWeightFilter d lam ∧ IsLawvereScottContinuous d lawvereLeft lam) := rfl

@[simp, grind =] lemma isOpenWeightFilter_iff {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞} :
    IsOpenWeightFilter d lam ↔
      IsWeightFilter d lam ∧ IsLawvereScottContinuous d lawvereLeft lam := Iff.rfl

lemma IsOpenWeightFilter.isWeightFilter {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞}
    (h : IsOpenWeightFilter d lam) : IsWeightFilter d lam := h.1

lemma IsOpenWeightFilter.isLawvereScottContinuous {d : X → X → ℝ≥0∞} {lam : X → ℝ≥0∞}
    (h : IsOpenWeightFilter d lam) : IsLawvereScottContinuous d lawvereLeft lam := h.2

/-- On a cocomplete Lawvere metric space `(X, d)`, a function `lam : X → ℝ≥0∞` is an open
`[0, ∞]`-filter if and only if it is a `[0, ∞]`-filter and is Scott continuous from
`specializationPreorder d hd` to `specializationPreorder lawvereLeft isLawvereMetric_lawvereLeft`.
-/
theorem isOpenWeightFilter_iff_scottContinuous {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (hc : IsCocomplete d) {lam : X → ℝ≥0∞} :
    IsOpenWeightFilter d lam ↔
      IsWeightFilter d lam ∧
        @ScottContinuous X ℝ≥0∞ (specializationPreorder d hd)
          (specializationPreorder lawvereLeft isLawvereMetric_lawvereLeft) lam :=
  and_congr_right fun hlam ↦ isLawvereScottContinuous_iff_scottContinuous hd
    isLawvereMetric_lawvereLeft hc isCocomplete_lawvereLeft
    (isCoweight_iff_isNonExpansive.mp hlam.isCoweight)

/-- On a cocomplete Lawvere metric space `(X, d)`, a function `lam : X → ℝ≥0∞` is an open
`[0, ∞]`-filter if and only if it is a `[0, ∞]`-filter and turns directed specialization joins into
infima (`lam u = ⨅ a : D, lam a.1`). -/
theorem isOpenWeightFilter_iff_forall_directed_isLUB {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (hc : IsCocomplete d) {lam : X → ℝ≥0∞} :
    IsOpenWeightFilter d lam ↔
      IsWeightFilter d lam ∧
        ∀ (D : Set X) (u : X), D.Nonempty → DirectedOn (specializationLE d) D →
          @IsLUB X (specializationPreorder d hd).toLE D u → lam u = ⨅ a : D, lam a.1 := by
  rw [isOpenWeightFilter_iff_scottContinuous hd hc]
  refine and_congr_right fun _ ↦ ?_
  change (∀ ⦃D : Set X⦄, D.Nonempty → DirectedOn (specializationLE d) D →
      ∀ ⦃u : X⦄, @IsLUB X (specializationPreorder d hd).toLE D u →
        @IsLUB ℝ≥0∞ (specializationPreorder lawvereLeft isLawvereMetric_lawvereLeft).toLE
          (lam '' D) (lam u)) ↔ _
  simp only [isLUB_lawvereLeft_image_iff]
  exact ⟨fun h D u hne hdir hu ↦ h hne hdir hu, fun h D hne hdir u hu ↦ h D u hne hdir hu⟩

end OpenWeightFilters

/-! ### 4. Precompactness and Smyth Completeness -/
section Precompact

/-- A Lawvere metric space `(X, d)` is *precompact* if for every `r : ℝ≥0` with `0 < r`, there
exists a finite subset `F : Finset X` such that every `y : X` admits `x ∈ F` with `d x y < r`. -/
def IsPrecompact {X : Type*} (d : X → X → ℝ≥0∞) : Prop :=
  ∀ r : ℝ≥0, 0 < r → ∃ F : Finset X, ∀ y : X, ∃ x ∈ F, d x y < (r : ℝ≥0∞)

lemma isPrecompact_def {X : Type*} (d : X → X → ℝ≥0∞) :
    IsPrecompact d = (∀ r : ℝ≥0, 0 < r → ∃ F : Finset X, ∀ y : X, ∃ x ∈ F, d x y < (r : ℝ≥0∞)) :=
  rfl

@[simp, grind =] lemma isPrecompact_iff {X : Type*} {d : X → X → ℝ≥0∞} :
    IsPrecompact d ↔ ∀ r : ℝ≥0, 0 < r → ∃ F : Finset X, ∀ y : X, ∃ x ∈ F, d x y < (r : ℝ≥0∞) :=
  Iff.rfl

/-- Every finite Lawvere metric space is precompact. -/
theorem isPrecompact_of_finite {X : Type*} [Finite X] {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) : IsPrecompact d := fun r hr ↦ by
  have : Fintype X := Fintype.ofFinite X
  exact ⟨Finset.univ, fun y ↦
    ⟨y, Finset.mem_univ y, by rw [hd.self y]; exact ENNReal.coe_pos.mpr hr⟩⟩

/-- A subset `K : Set X` is *precompact* in `(X, d)` if the restricted Lawvere space `(K, d)` is
precompact. -/
def IsPrecompactSubset {X : Type*} (d : X → X → ℝ≥0∞) (K : Set X) : Prop :=
  IsPrecompact (fun a b : K ↦ d a.1 b.1)

lemma isPrecompactSubset_def {X : Type*} (d : X → X → ℝ≥0∞) (K : Set X) :
    IsPrecompactSubset d K = IsPrecompact (fun a b : K ↦ d a.1 b.1) := rfl

/-- Characterization of `IsPrecompactSubset d K` via finite subsets `F : Finset X` contained in
`K`. -/
theorem isPrecompactSubset_iff {X : Type*} {d : X → X → ℝ≥0∞} {K : Set X} :
    IsPrecompactSubset d K ↔ ∀ r : ℝ≥0, 0 < r →
      ∃ F : Finset X, (↑F : Set X) ⊆ K ∧ ∀ y ∈ K, ∃ x ∈ F, d x y < (r : ℝ≥0∞) := by
  classical
  rw [isPrecompactSubset_def, isPrecompact_iff]
  refine forall₂_congr fun r _ ↦ ⟨fun ⟨F₀, hF₀⟩ ↦ ?_, fun ⟨F, hFK, hF⟩ ↦ ?_⟩
  · refine ⟨F₀.image Subtype.val, fun z hz ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); exact a.2
    · obtain ⟨a, haF₀, had⟩ := hF₀ ⟨y, hy⟩
      exact ⟨a.1, Finset.mem_image_of_mem Subtype.val haF₀, had⟩
  · refine ⟨F.attach.image fun z ↦ ⟨z.1, hFK z.2⟩, fun y ↦ ?_⟩
    obtain ⟨x, hxF, hxd⟩ := hF y.1 y.2
    exact ⟨⟨x, hFK hxF⟩, Finset.mem_image_of_mem _ (Finset.mem_attach F ⟨x, hxF⟩), hxd⟩
end Precompact

section SmythComplete
universe u v
variable {X : Type u}

/-- A Lawvere metric space `(X, d)` is *Smyth complete* if `d` is separated and every forward
Cauchy net `x : I → X` indexed in the same universe converges to some `a : X` in the symmetrized
topology (`d (x j) a < ε` and `d a (x j) < ε` eventually). -/
def IsSmythComplete {X : Type u} (d : X → X → ℝ≥0∞) : Prop :=
  IsSeparated d ∧ ∀ {I : Type u} [Preorder I] (x : I → X), IsForwardCauchy d x →
    ∃ a : X, ∀ ε : ℝ≥0, 0 < ε →
      ∃ i₀ : I, ∀ j : I, i₀ ≤ j → d (x j) a < (ε : ℝ≥0∞) ∧ d a (x j) < (ε : ℝ≥0∞)

lemma isSmythComplete_def (d : X → X → ℝ≥0∞) :
    IsSmythComplete d =
      (IsSeparated d ∧ ∀ {I : Type u} [Preorder I] (x : I → X), IsForwardCauchy d x →
        ∃ a : X, ∀ ε : ℝ≥0, 0 < ε →
          ∃ i₀ : I, ∀ j : I, i₀ ≤ j → d (x j) a < (ε : ℝ≥0∞) ∧ d a (x j) < (ε : ℝ≥0∞)) := rfl

@[simp, grind =] lemma isSmythComplete_iff {d : X → X → ℝ≥0∞} :
    IsSmythComplete d ↔
      IsSeparated d ∧ ∀ {I : Type u} [Preorder I] (x : I → X), IsForwardCauchy d x →
        ∃ a : X, ∀ ε : ℝ≥0, 0 < ε →
          ∃ i₀ : I, ∀ j : I, i₀ ≤ j → d (x j) a < (ε : ℝ≥0∞) ∧ d a (x j) < (ε : ℝ≥0∞) := Iff.rfl

lemma IsSmythComplete.isSeparated {d : X → X → ℝ≥0∞} (hs : IsSmythComplete d) : IsSeparated d :=
  hs.1

private lemma exists_symmetrized_limit_of_forall_ideal_yonedaMap {I : Type v} [Preorder I]
    {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d)
    (hrep : ∀ φ : X → ℝ≥0∞, IsWeightIdeal d φ → ∃ a : X, φ = yonedaMap d a)
    {x : I → X} (hx : IsForwardCauchy d x) :
    ∃ a : X, ∀ ε : ℝ≥0, 0 < ε →
      ∃ i₀ : I, ∀ j : I, i₀ ≤ j → d (x j) a < (ε : ℝ≥0∞) ∧ d a (x j) < (ε : ℝ≥0∞) := by
  obtain ⟨a, ha⟩ := hrep (netWeightLimit d x) (isWeightIdeal_of_isForwardCauchy hd hx)
  refine ⟨a, fun ε hε ↦ ?_⟩
  have ha_self : ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d a (x j) = 0 := by
    simpa only [netWeightLimit_def, yonedaMap_apply, hd.self a] using congrFun ha a
  obtain ⟨i₁, hi₁⟩ := iInf_lt_iff.mp
    (by rw [ha_self]; exact ENNReal.coe_pos.mpr hε :
      ⨅ i : I, ⨆ (j : I) (_ : i ≤ j), d a (x j) < (ε : ℝ≥0∞))
  obtain ⟨i₂, hi₂⟩ := hx.exists_le (half_pos hε)
  have : IsDirectedOrder I := hx.isDirectedOrder
  obtain ⟨i₀, hi₁₀, hi₂₀⟩ := exists_ge_ge i₁ i₂
  refine ⟨i₀, fun j hij ↦ ⟨?_, (le_iSup₂_of_le j (hi₁₀.trans hij) le_rfl).trans_lt hi₁⟩⟩
  have hxj : d (x j) a ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
    have hval := (congrFun ha (x j)).symm
    rw [yonedaMap_apply, netWeightLimit_def] at hval; rw [hval]
    exact (iInf_le (fun i : I ↦ ⨆ (k : I) (_ : i ≤ k), d (x j) (x k)) j).trans
      (iSup₂_le fun k hjk ↦ hi₂ j k (hi₂₀.trans hij) hjk)
  exact hxj.trans_lt (ENNReal.coe_lt_coe.mpr (half_lt_self hε))

/-- **Representable-ideal characterization of Smyth completeness**: a Lawvere metric space `(X, d)`
is Smyth complete if and only if `d` is separated and every `[0, ∞]`-ideal of `(X, d)` is
representable as `yonedaMap d a` for some `a : X`. -/
theorem isSmythComplete_iff_forall_isWeightIdeal_yonedaMap {d : X → X → ℝ≥0∞}
    (hd : IsLawvereMetric d) :
    (IsSeparated d ∧ ∀ φ : X → ℝ≥0∞, IsWeightIdeal d φ → ∃ a : X, φ = yonedaMap d a) ↔
      IsSmythComplete d := by
  refine ⟨fun ⟨hsep, hrep⟩ ↦ ⟨hsep, fun x hx ↦
      exists_symmetrized_limit_of_forall_ideal_yonedaMap hd hrep hx⟩,
    fun ⟨hsep, hsc⟩ ↦ ⟨hsep, fun φ hφ ↦ ?_⟩⟩
  obtain ⟨_, I, _, _, _, x, hx, rfl⟩ := hφ
  obtain ⟨a, ha⟩ := hsc x hx
  refine ⟨a, funext fun y ↦ le_antisymm
    (ennreal_le_of_forall_pos_le_add' fun ε hε ↦ ?_)
    (ennreal_le_of_forall_pos_le_add' fun ε hε ↦ ?_)⟩
  · obtain ⟨i₀, hi₀⟩ := ha ε hε
    rw [netWeightLimit_def, yonedaMap_apply]
    exact (iInf_le (fun i : I ↦ ⨆ (j : I) (_ : i ≤ j), d y (x j)) i₀).trans
      (iSup₂_le fun j hij ↦ (hd.triangle y a (x j)).trans (add_le_add le_rfl (hi₀ j hij).2.le))
  · obtain ⟨i₀, hi₀⟩ := ha ε hε
    rw [netWeightLimit_def, ENNReal.iInf_add, yonedaMap_apply]
    refine le_iInf fun i ↦ ?_
    obtain ⟨m, him, hi₀m⟩ := exists_ge_ge i i₀
    exact (hd.triangle y (x m) a).trans
      (add_le_add (le_iSup₂_of_le m him le_rfl) (hi₀ m hi₀m).1.le)

/-- In a Smyth complete Lawvere metric space, every forward Cauchy net indexed by a preorder in an
arbitrary universe `Type v` converges in the symmetrized topology. -/
theorem IsSmythComplete.symmetrized_limit_of_isForwardCauchy {I : Type v} [Preorder I]
    {d : X → X → ℝ≥0∞} (hd : IsLawvereMetric d) (hs : IsSmythComplete d)
    {x : I → X} (hx : IsForwardCauchy d x) :
    ∃ a : X, ∀ ε : ℝ≥0, 0 < ε →
      ∃ i₀ : I, ∀ j : I, i₀ ≤ j → d (x j) a < (ε : ℝ≥0∞) ∧ d a (x j) < (ε : ℝ≥0∞) :=
  exists_symmetrized_limit_of_forall_ideal_yonedaMap hd
    ((isSmythComplete_iff_forall_isWeightIdeal_yonedaMap hd).mpr hs).2 hx
end SmythComplete

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- On `(ℝ≥0∞, lawvereLeft)`, the constant zero function is an open `[0, ∞]`-filter. -/
theorem isOpenWeightFilter_const_zero_lawvereLeft :
    Nontrivial ℝ≥0∞ ∧ IsLawvereMetric lawvereLeft ∧ IsCocomplete lawvereLeft ∧
      IsOpenWeightFilter lawvereLeft (fun _ : ℝ≥0∞ ↦ (0 : ℝ≥0∞)) := by
  have hfilt : IsWeightFilter lawvereLeft (fun _ : ℝ≥0∞ ↦ (0 : ℝ≥0∞)) := by
    simpa only [lawvereLeft_apply, ENNReal.sub_top] using
      isWeightFilter_dist_left isLawvereMetric_lawvereLeft (⊤ : ℝ≥0∞)
  refine ⟨inferInstance, isLawvereMetric_lawvereLeft, isCocomplete_lawvereLeft,
    (isOpenWeightFilter_iff_forall_directed_isLUB isLawvereMetric_lawvereLeft
      isCocomplete_lawvereLeft).mpr ⟨hfilt, fun D _ hDne _ _ ↦ ?_⟩⟩
  have : Nonempty D := hDne.to_subtype; simp

/-- On `(ℕ → ℝ≥0∞, rhoDist ℕ)`, the asymptotic upper limit
`lam f = ⨅ n : ℕ, ⨆ (k : ℕ) (_ : n ≤ k), f k` is a `[0, ∞]`-filter that is not open. -/
theorem exists_isWeightFilter_not_isOpenWeightFilter_rhoDist_nat :
    Nontrivial (ℕ → ℝ≥0∞) ∧ IsLawvereMetric (rhoDist ℕ) ∧ IsCocomplete (rhoDist ℕ) ∧
      IsWeightFilter (rhoDist ℕ) (fun f ↦ ⨅ n : ℕ, ⨆ (k : ℕ) (_ : n ≤ k), f k) ∧
      ¬ IsOpenWeightFilter (rhoDist ℕ) (fun f ↦ ⨅ n : ℕ, ⨆ (k : ℕ) (_ : n ≤ k), f k) := by
  let d := rhoDist ℕ
  have hd : IsLawvereMetric d := isLawvereMetric_rhoDist ℕ
  have hc : IsCocomplete d := isCocomplete_rhoDist ℕ
  let lam : (ℕ → ℝ≥0∞) → ℝ≥0∞ := fun f ↦ ⨅ n : ℕ, ⨆ (k : ℕ) (_ : n ≤ k), f k
  have hinfOp : ∀ f g : ℕ → ℝ≥0∞,
      @IsGLB (ℕ → ℝ≥0∞) (specializationPreorder d hd).toLE {f, g} (fun k ↦ max (f k) (g k)) :=
    fun f g ↦ isGLB_specializationPreorder_of_dist_eq_iSup hd fun h ↦ by
      simp only [d, rhoDist_def]
      refine le_antisymm (iSup_le fun k ↦ ?_) (iSup_le fun a ↦ iSup_le fun k ↦ ?_)
      · have hmax : max (f k) (g k) - h k = max (f k - h k) (g k - h k) := by
          rcases le_total (f k) (g k) with hfg | hfg
          · rw [max_eq_right hfg, max_eq_right (tsub_le_tsub_right hfg _)]
          · rw [max_eq_left hfg, max_eq_left (tsub_le_tsub_right hfg _)]
        rw [hmax]
        exact max_le
          ((le_iSup (fun m ↦ f m - h m) k).trans
            (le_iSup (fun a : ({f, g} : Set (ℕ → ℝ≥0∞)) ↦ ⨆ m, a.1 m - h m) ⟨f, mem_insert f {g}⟩))
          ((le_iSup (fun m ↦ g m - h m) k).trans
            (le_iSup (fun a : ({f, g} : Set (ℕ → ℝ≥0∞)) ↦ ⨆ m, a.1 m - h m)
              ⟨g, mem_insert_of_mem f (mem_singleton g)⟩))
      · refine (tsub_le_tsub_right ?_ (h k)).trans (le_iSup (fun m ↦ max (f m) (g m) - h m) k)
        rcases a.2 with hfa | hga
        · rw [hfa]; exact le_max_left _ _
        · rw [mem_singleton_iff.mp hga]; exact le_max_right _ _
  have hfilt : IsWeightFilter d lam :=
    (isWeightFilter_iff_cotensor_and_inf_of hd (isSeparated_rhoDist ℕ) (isComplete_rhoDist ℕ)
      (isCotensor_rhoDist ℕ) hinfOp).mpr
      ⟨fun r f ↦ iInf_biSup_sub_eq f r, fun f g ↦ iInf_biSup_max_eq f g⟩
  have hnot_open : ¬ IsOpenWeightFilter d lam := fun hopen ↦ by
    have hscott := ((isOpenWeightFilter_iff_forall_directed_isLUB hd hc).mp hopen).2
    let seq : ℕ → ℕ → ℝ≥0∞ := fun n m ↦ if n ≤ m then 1 else 0
    let D : Set (ℕ → ℝ≥0∞) := Set.range seq
    have hDne : D.Nonempty := ⟨seq 0, 0, rfl⟩
    have hDdir : DirectedOn (specializationLE d) D := by
      rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
      refine ⟨seq (max n₁ n₂), ⟨max n₁ n₂, rfl⟩, ?_, ?_⟩ <;>
        · rw [specializationLE_rhoDist_iff]; intro m
          by_cases hm : max n₁ n₂ ≤ m
          · simp [seq, hm, (le_max_left n₁ n₂).trans hm, (le_max_right n₁ n₂).trans hm]
          · simp [seq, hm]
    have hDlub : @IsLUB (ℕ → ℝ≥0∞) (specializationPreorder d hd).toLE D (fun _ ↦ 0) :=
      isLUB_specializationPreorder_of_dist_eq_iSup hd fun g ↦ by
        have h0 : (fun _ : ℕ ↦ (0 : ℝ≥0∞)) = fun m ↦ ⨅ a : D, a.1 m := funext fun m ↦
          (nonpos_iff_eq_zero.mp <| (iInf_le (fun a : D ↦ a.1 m) ⟨seq (m + 1), m + 1, rfl⟩).trans
            (by simp [seq, Nat.not_succ_le_self m])).symm
        rw [h0]; simp only [d, rhoDist_def, ENNReal.sub_iInf]; exact iSup_comm
    have hval := hscott D (fun _ ↦ 0) hDne hDdir hDlub
    have hlam_seq : ∀ n : ℕ, lam (seq n) = 1 := fun n ↦ le_antisymm
      ((iInf_le (fun m : ℕ ↦ ⨆ (k : ℕ) (_ : m ≤ k), seq n k) 0).trans
        (iSup₂_le fun k _ ↦ by by_cases hnk : n ≤ k <;> simp [seq, hnk]))
      (le_iInf fun m ↦ le_iSup₂_of_le (max n m) (le_max_right n m)
        (by simp [seq, le_max_left n m]))
    have hiInf1 : (⨅ a : D, lam a.1) = 1 := by
      have : Nonempty D := hDne.to_subtype
      have hconst : ∀ a : D, lam a.1 = 1 := fun a ↦ by obtain ⟨n, hn⟩ := a.2; rw [← hn, hlam_seq n]
      simp [hconst]
    rw [show lam (fun _ ↦ 0) = 0 by simp [lam], hiInf1] at hval
    exact zero_ne_one hval
  exact ⟨inferInstance, hd, hc, hfilt, hnot_open⟩

/-- The discrete `0`/`⊤` Lawvere metric on `Bool` is nontrivial, precompact, and Smyth complete. -/
theorem isSmythComplete_discrete_bool :
    Nontrivial Bool ∧
      IsPrecompact (fun a b : Bool ↦ if a = b then (0 : ℝ≥0∞) else ⊤) ∧
      IsSmythComplete (fun a b : Bool ↦ if a = b then (0 : ℝ≥0∞) else ⊤) := by
  obtain ⟨hnt, hd, _, hsep⟩ := isLawvereMetric_discrete_bool
  refine ⟨hnt, isPrecompact_of_finite hd, hsep, fun x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hx.exists_lt (ε := 1) zero_lt_one
  refine ⟨x i₀, fun ε hε ↦ ⟨i₀, fun j hij ↦ ?_⟩⟩
  have hlt := hi₀ i₀ j le_rfl hij
  have heq : x i₀ = x j := by by_contra hne; simp [hne] at hlt
  rw [← heq]; simp [hε]

/-- On `{ q : ℚ // 0 ≤ q ∧ q < 1 }` equipped with `ENNReal.ofReal |(a : ℝ) - b|`, the space is a
nontrivial, symmetric, separated, finitary Lawvere metric space that is not Smyth complete
(witnessed by `x n = (n + 1) / (n + 2) → 1`). -/
theorem not_isSmythComplete_unitIntervalRat :
    Nontrivial { q : ℚ // 0 ≤ q ∧ q < 1 } ∧
      IsLawvereMetric (fun a b : { q : ℚ // 0 ≤ q ∧ q < 1 } ↦ ENNReal.ofReal |(a.1 : ℝ) - b.1|) ∧
      IsSymmetric (fun a b : { q : ℚ // 0 ≤ q ∧ q < 1 } ↦ ENNReal.ofReal |(a.1 : ℝ) - b.1|) ∧
      IsSeparated (fun a b : { q : ℚ // 0 ≤ q ∧ q < 1 } ↦ ENNReal.ofReal |(a.1 : ℝ) - b.1|) ∧
      IsFinitary (fun a b : { q : ℚ // 0 ≤ q ∧ q < 1 } ↦ ENNReal.ofReal |(a.1 : ℝ) - b.1|) ∧
      ¬ IsSmythComplete (fun a b : { q : ℚ // 0 ≤ q ∧ q < 1 } ↦
        ENNReal.ofReal |(a.1 : ℝ) - b.1|) := by
  let X := { q : ℚ // 0 ≤ q ∧ q < 1 }
  let d : X → X → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal |(a.1 : ℝ) - b.1|
  have hnt : Nontrivial X := ⟨⟨0, le_rfl, zero_lt_one⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
    fun h ↦ by have h1 := congrArg Subtype.val h; norm_num at h1⟩
  have hd : IsLawvereMetric d :=
    { self := fun a ↦ by simp [d]
      triangle := fun a b c ↦ (ENNReal.ofReal_le_ofReal (abs_sub_le (a.1 : ℝ) b.1 c.1)).trans_eq
        (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)) }
  have hsym : IsSymmetric d := fun a b ↦ by simp only [d, abs_sub_comm]
  have hsep : IsSeparated d := fun a b hab _ ↦ Subtype.ext <| Rat.cast_injective <|
    sub_eq_zero.mp <| abs_eq_zero.mp <| le_antisymm (ENNReal.ofReal_eq_zero.mp hab) (abs_nonneg _)
  have hnsc : ¬ IsSmythComplete d := fun hsc ↦ by
    let x : ℕ → X := fun n ↦ ⟨(n + 1 : ℚ) / (n + 2 : ℚ), div_nonneg (by positivity) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hx_real : ∀ n : ℕ, ((x n).1 : ℝ) = 1 - 1 / (n + 2 : ℝ) := fun n ↦ by
      simp only [x, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]; field_simp; ring
    have hfc : IsForwardCauchy d x := by
      rw [isForwardCauchy_iff_forall_pos]; refine ⟨inferInstance, inferInstance, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε : ℝ))
      refine ⟨N, fun j k hNj hjk ↦ ?_⟩
      have hj_pos : (0 : ℝ) < j + 2 := by positivity
      have hk_pos : (0 : ℝ) < k + 2 := by positivity
      have hjk_le : 1 / (k + 2 : ℝ) ≤ 1 / (j + 2 : ℝ) :=
        one_div_le_one_div_of_le hj_pos (by exact_mod_cast Nat.add_le_add_right hjk 2)
      have hj_le_ε : 1 / (j + 2 : ℝ) ≤ (ε : ℝ) := by
        rw [div_le_iff₀ hj_pos]
        have hNj_real : (N : ℝ) ≤ j + 2 := (Nat.cast_le.mpr hNj).trans (by linarith)
        have hmul := (div_lt_iff₀ (ε.coe_pos.mpr hε)).mp (lt_of_lt_of_le hN hNj_real)
        linarith
      have habs : |((x j).1 : ℝ) - (x k).1| ≤ (ε : ℝ) := by
        rw [hx_real j, hx_real k,
          show (1 - 1 / (j + 2 : ℝ)) - (1 - 1 / (k + 2 : ℝ)) =
            1 / (k + 2 : ℝ) - 1 / (j + 2 : ℝ) by ring,
          abs_of_nonpos (sub_nonpos.mpr hjk_le)]
        linarith [one_div_nonneg.mpr hk_pos.le]
      exact (ENNReal.ofReal_le_ofReal habs).trans_eq ENNReal.ofReal_coe_nnreal
    obtain ⟨a, ha⟩ := hsc.2 x hfc
    have ha_lt : (a.1 : ℝ) < 1 := by exact_mod_cast a.2.2
    let δ : ℝ≥0 := ⟨(1 - (a.1 : ℝ)) / 2, by linarith⟩
    have hδ_pos : 0 < δ := Subtype.mk_lt_mk.mpr (by linarith)
    obtain ⟨i₀, hi₀⟩ := ha δ hδ_pos
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (δ : ℝ))
    let j := max i₀ M
    have hj_pos : (0 : ℝ) < j + 2 := by positivity
    have hj_lt_δ : 1 / (j + 2 : ℝ) < (δ : ℝ) := by
      rw [div_lt_iff₀ hj_pos]
      have hMj_real : (M : ℝ) < j + 2 :=
        (Nat.cast_le.mpr (le_max_right i₀ M)).trans_lt (by linarith)
      have hmul := (div_lt_iff₀ (δ.coe_pos.mpr hδ_pos)).mp (lt_trans hM hMj_real)
      linarith
    have hdiff_gt : (δ : ℝ) < |((x j).1 : ℝ) - a.1| := by
      have hδ_val : (δ : ℝ) = (1 - (a.1 : ℝ)) / 2 := rfl
      exact (by rw [hx_real j]; linarith : (δ : ℝ) < ((x j).1 : ℝ) - a.1).trans_le (le_abs_self _)
    have hge_a : (δ : ℝ≥0∞) ≤ d (x j) a := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hdiff_gt.le
    exact ((hi₀ j (le_max_left i₀ M)).1).not_ge hge_a
  exact ⟨hnt, hd, hsym, hsep, fun _ _ ↦ ENNReal.ofReal_lt_top, hnsc⟩

end Witnesses

end LawvereMetric
