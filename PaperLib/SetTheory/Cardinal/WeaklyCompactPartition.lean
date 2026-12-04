module

public import PaperLib.SetTheory.Cardinal.ErdosCardinal
public import PaperLib.SetTheory.Cardinal.ErdosRado

import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Weakly Compact Cardinals: Tree Property and Partition Equivalences

Establishes the canonical predicates and classical tree-and-partition equivalences for weakly
compact cardinals (Kanamori 2003, Thm. 7.8) under standard Lean axioms:
1. `PaperLib.Cardinal.IsStronglyInaccessible` (matching `Cardinal.IsInaccessible`) and
   `PaperLib.Cardinal.HasTreeProperty`, with König's lemma witness
   `PaperLib.Cardinal.hasTreeProperty_aleph0` and the equivalence
   `PaperLib.Cardinal.isWeaklyCompact_iff_isStronglyInaccessible_and_hasTreeProperty`.
2. Equivalence between weak compactness (`Cardinal.IsWeaklyCompact`), the binary partition
   arrow $\kappa \to (\kappa)^2_2$ (`Cardinal.PartitionArrow κ κ 2 2`), and the full
   finite-exponent cardinal-colored partition arrow $\kappa \to (\kappa)^n_\mu$ for all
   $1 \le n < \omega$ and $0 < \mu < \kappa$ (`Cardinal.CardPartitionArrow κ κ n μ`).

## Main definitions
* `PaperLib.Cardinal.IsStronglyInaccessible`: strongly inaccessible cardinals (matching
  `Cardinal.IsInaccessible`).
* `PaperLib.Cardinal.HasTreeProperty`: the $\kappa$-tree property (every $\kappa$-tree with
  levels of size $< \kappa$ admits a $\kappa$-cofinal branch).

## Main results
* `PaperLib.Cardinal.IsStronglyInaccessible.isWeaklyInaccessible`,
  `PaperLib.Cardinal.IsStronglyInaccessible.two_powerlt_eq`,
  `PaperLib.Cardinal.isStronglyInaccessible_univ`.
* `PaperLib.Cardinal.hasTreeProperty_aleph0` (König's lemma).
* `PaperLib.Cardinal.isWeaklyCompact_iff_isStronglyInaccessible_and_hasTreeProperty`,
  `PaperLib.Cardinal.partitionArrow_two_iff_isStronglyInaccessible_and_hasTreeProperty`.
* `PaperLib.Cardinal.IsWeaklyCompact.cardPartitionArrow`,
  `PaperLib.Cardinal.IsWeaklyCompact.partitionArrow`,
  `PaperLib.Cardinal.isWeaklyCompact_of_partitionArrow_two`,
  `PaperLib.Cardinal.isWeaklyCompact_iff_partitionArrow_two`,
  `PaperLib.Cardinal.isWeaklyCompact_iff_forall_cardPartitionArrow`.

## References
* A. Kanamori, *The Higher Infinite*, Perspectives in Mathematical Logic, Springer-Verlag,
  Berlin, 1997/2003, Theorem 7.8.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003, Chapter 9.
* P. Erdős and A. Tarski, *On some problems involving inaccessible cardinals*, Essays on the
  Foundations of Mathematics, Magnes Press, Jerusalem, 1961, pp. 50–82.
* D. Monk and D. Scott, *Additions to some results of Erdös and Tarski*, Fund. Math. **53**
  (1964), 335–343, DOI `10.4064/fm-53-3-335-343`.
-/

public section

open _root_.Cardinal
open scoped Cardinal Ordinal

universe u v

namespace PaperLib.Cardinal

/-! ### 1. Strongly Inaccessible Cardinals and the Tree Property -/

/-- A cardinal $\kappa$ is *strongly inaccessible* if $\aleph_0 < \kappa$, $\kappa$ is regular,
and $\kappa$ is a strong limit (canonically matching `Cardinal.IsInaccessible`). -/
def IsStronglyInaccessible (κ : Cardinal.{u}) : Prop :=
  κ.IsInaccessible

theorem isStronglyInaccessible_def (κ : Cardinal.{u}) :
    IsStronglyInaccessible κ = κ.IsInaccessible := by rfl

@[simp, grind =]
theorem isStronglyInaccessible_iff {κ : Cardinal.{u}} :
    IsStronglyInaccessible κ ↔ κ.IsInaccessible := by rfl

theorem IsStronglyInaccessible.isInaccessible {κ : Cardinal.{u}}
    (h : IsStronglyInaccessible κ) : κ.IsInaccessible := isStronglyInaccessible_iff.mp h

theorem IsStronglyInaccessible.aleph0_lt {κ : Cardinal.{u}}
    (h : IsStronglyInaccessible κ) : ℵ₀ < κ := h.isInaccessible.aleph0_lt

theorem IsStronglyInaccessible.isRegular {κ : Cardinal.{u}}
    (h : IsStronglyInaccessible κ) : κ.IsRegular := h.isInaccessible.isRegular

theorem IsStronglyInaccessible.isStrongLimit {κ : Cardinal.{u}}
    (h : IsStronglyInaccessible κ) : κ.IsStrongLimit := h.isInaccessible.isStrongLimit

/-- Every strongly inaccessible cardinal is weakly inaccessible. -/
theorem IsStronglyInaccessible.isWeaklyInaccessible {κ : Cardinal.{u}}
    (h : IsStronglyInaccessible κ) : κ.IsWeaklyInaccessible :=
  _root_.Cardinal.IsInaccessible.isWeaklyInaccessible h

/-- Every strongly inaccessible cardinal $\kappa$ satisfies $2^{<\kappa} = \kappa$. -/
theorem IsStronglyInaccessible.two_powerlt_eq {κ : Cardinal.{u}}
    (h : IsStronglyInaccessible κ) : (2 : Cardinal.{u}) ^< κ = κ :=
  _root_.Cardinal.IsInaccessible.two_powerlt_eq h

/-- Positive witness: the universe cardinal `Cardinal.univ.{u, v}` is strongly inaccessible. -/
theorem isStronglyInaccessible_univ :
    IsStronglyInaccessible _root_.Cardinal.univ.{u, v} :=
  _root_.Cardinal.IsInaccessible.univ

/-- Negative witness: `0` is not strongly inaccessible. -/
theorem not_isStronglyInaccessible_zero : ¬ IsStronglyInaccessible (0 : Cardinal.{u}) :=
  fun h ↦ (aleph0_pos.trans h.aleph0_lt).false

/-- Negative witness: no finite cardinal `(n : Cardinal.{u})` is strongly inaccessible. -/
theorem not_isStronglyInaccessible_natCast (n : ℕ) :
    ¬ IsStronglyInaccessible (n : Cardinal.{u}) :=
  fun h ↦ (_root_.Cardinal.natCast_lt_aleph0.trans h.aleph0_lt).false

/-- Negative witness: `ℵ₀` is not strongly inaccessible. -/
theorem not_isStronglyInaccessible_aleph0 : ¬ IsStronglyInaccessible (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ h.aleph0_lt.false

/-- Negative witness: no successor cardinal `Order.succ μ` is strongly inaccessible. -/
theorem not_isStronglyInaccessible_succ (μ : Cardinal.{u}) :
    ¬ IsStronglyInaccessible (Order.succ μ) :=
  fun h ↦ Order.not_isSuccLimit_succ μ h.isStrongLimit.isSuccLimit

/-- Negative witness: `ℵ₁` is not strongly inaccessible. -/
theorem not_isStronglyInaccessible_aleph_one : ¬ IsStronglyInaccessible (ℵ₁ : Cardinal.{u}) :=
  succ_aleph0 ▸ not_isStronglyInaccessible_succ ℵ₀

/-- A cardinal $\kappa$ has the *tree property* if every $\kappa$-tree whose levels each have
cardinality strictly less than $\kappa$ possesses a $\kappa$-cofinal branch. -/
def HasTreeProperty (κ : Cardinal.{u}) : Prop :=
  ∀ (T : Type u) [PartialOrder T] (h : Order.IsKappaTree κ T),
    (∀ α < κ.ord, #(Order.treeLevel h.isSetTheoreticTree α) < κ) →
    ∃ b : Set T, Order.IsCofinalBranch h.isSetTheoreticTree κ b

theorem hasTreeProperty_def (κ : Cardinal.{u}) :
    HasTreeProperty κ =
      (∀ (T : Type u) [PartialOrder T] (h : Order.IsKappaTree κ T),
        (∀ α < κ.ord, #(Order.treeLevel h.isSetTheoreticTree α) < κ) →
        ∃ b : Set T, Order.IsCofinalBranch h.isSetTheoreticTree κ b) := by rfl

@[grind =]
theorem hasTreeProperty_iff {κ : Cardinal.{u}} :
    HasTreeProperty κ ↔
      ∀ (T : Type u) [PartialOrder T] (h : Order.IsKappaTree κ T),
        (∀ α < κ.ord, #(Order.treeLevel h.isSetTheoreticTree α) < κ) →
        ∃ b : Set T, Order.IsCofinalBranch h.isSetTheoreticTree κ b := by rfl

/-- **König's Lemma**: $\aleph_0$ has the tree property (every $\omega$-tree with finite levels
admits a cofinal $\omega$-branch). -/
theorem hasTreeProperty_aleph0 : HasTreeProperty (ℵ₀ : Cardinal.{u}) := by
  classical
  rw [hasTreeProperty_iff]
  intro T _ hT hlev
  have hfin (n : ℕ) : (Order.treeLevel hT.isSetTheoreticTree (n : Ordinal.{u})).Finite :=
    Cardinal.lt_aleph0_iff_set_finite.mp
      (hlev (n : Ordinal.{u}) (by rw [Cardinal.ord_aleph0]; exact Ordinal.natCast_lt_omega0 n))
  have hhasInf : ∀ n : ℕ, ∃ x ∈ Order.treeLevel hT.isSetTheoreticTree (n : Ordinal.{u}),
      {t : T | x ≤ t}.Infinite := by
    intro n
    have hlow : (⋃ m : Fin n, Order.treeLevel hT.isSetTheoreticTree (m.1 : Ordinal.{u})).Finite :=
      Set.finite_iUnion fun m ↦ hfin m.1
    have hrem : (Set.univ \ ⋃ m : Fin n,
        Order.treeLevel hT.isSetTheoreticTree (m.1 : Ordinal.{u})).Infinite :=
      (Set.infinite_univ_iff.mpr (Cardinal.infinite_iff.mpr hT.mk_ge)).sdiff hlow
    have hsub : Set.univ \ ⋃ m : Fin n,
        Order.treeLevel hT.isSetTheoreticTree (m.1 : Ordinal.{u}) ⊆
        ⋃ x ∈ Order.treeLevel hT.isSetTheoreticTree (n : Ordinal.{u}), {t : T | x ≤ t} := by
      intro t ht
      have hlt : Order.treeHeight hT.isSetTheoreticTree t < Ordinal.omega0 := by
        simpa [Cardinal.ord_aleph0] using hT.treeHeight_lt t
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hlt
      have hnm : n ≤ m := by
        by_contra hltm
        exact ht.2 (Set.mem_iUnion.mpr ⟨⟨m, Nat.lt_of_not_le hltm⟩, hm⟩)
      rcases eq_or_lt_of_le hnm with rfl | hltm
      · exact Set.mem_biUnion hm le_rfl
      · have hord : (n : Ordinal.{u}) < Order.treeHeight hT.isSetTheoreticTree t := by
          rw [hm]; exact_mod_cast hltm
        obtain ⟨x, hxt, hx⟩ := hT.isSetTheoreticTree.exists_lt_treeHeight_eq hord
        exact Set.mem_biUnion hx hxt.le
    by_contra! hnot
    exact (hrem.mono hsub) ((hfin n).biUnion fun x hx ↦ hnot x hx)
  have hstep : ∀ (n : ℕ) (x : T), x ∈ Order.treeLevel hT.isSetTheoreticTree (n : Ordinal.{u}) →
      {t : T | x ≤ t}.Infinite →
      ∃ y ∈ Order.treeLevel hT.isSetTheoreticTree ((n + 1 : ℕ) : Ordinal.{u}),
        x < y ∧ {t : T | y ≤ t}.Infinite := by
    intro n x hx hinf
    have hsub : {t : T | x ≤ t} \ {x} ⊆
        ⋃ y ∈ {y ∈ Order.treeLevel hT.isSetTheoreticTree ((n + 1 : ℕ) : Ordinal.{u}) | x < y},
          {t : T | y ≤ t} := by
      intro t ⟨hxt, hne⟩
      have hlt : x < t := lt_of_le_of_ne hxt (Ne.symm hne)
      have hht : (n : Ordinal.{u}) < Order.treeHeight hT.isSetTheoreticTree t := by
        rw [← hx]; exact hT.isSetTheoreticTree.treeHeight_lt_of_lt hlt
      have hht_lt : Order.treeHeight hT.isSetTheoreticTree t < Ordinal.omega0 := by
        simpa [Cardinal.ord_aleph0] using hT.treeHeight_lt t
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hht_lt
      have hnm : n + 1 ≤ m := by
        rw [hm] at hht
        have : n < m := by exact_mod_cast hht
        omega
      rcases eq_or_lt_of_le hnm with rfl | hltm
      · exact Set.mem_biUnion ⟨hm, hlt⟩ le_rfl
      · have hord : ((n + 1 : ℕ) : Ordinal.{u}) < Order.treeHeight hT.isSetTheoreticTree t := by
          rw [hm]; exact_mod_cast hltm
        obtain ⟨y, hyt, hy⟩ := hT.isSetTheoreticTree.exists_lt_treeHeight_eq hord
        have hxy : x < y := by
          rcases hT.isSetTheoreticTree.comparable_of_le_common hxt hyt.le with hle | hle
          · refine lt_of_le_of_ne hle fun hEq ↦ ?_
            have : (n : Ordinal.{u}) = ((n + 1 : ℕ) : Ordinal.{u}) := by
              rw [← hx, ← hy, hEq]
            exact Nat.ne_of_lt (Nat.lt_succ_self n) (by exact_mod_cast this)
          · exfalso
            have hle_ord := hT.isSetTheoreticTree.treeHeight_le_of_le hle
            rw [hx, hy] at hle_ord
            have : n + 1 ≤ n := by exact_mod_cast hle_ord
            omega
        exact Set.mem_biUnion ⟨hy, hxy⟩ hyt.le
    have hinf' : ({t : T | x ≤ t} \ {x}).Infinite := hinf.sdiff (Set.finite_singleton x)
    have hfin' : ({y ∈ Order.treeLevel hT.isSetTheoreticTree ((n + 1 : ℕ) : Ordinal.{u}) |
        x < y}).Finite := (hfin (n + 1)).subset fun _ h ↦ h.1
    by_contra! hnot
    exact (hinf'.mono hsub) (hfin'.biUnion fun y hy ↦ hnot y hy.1 hy.2)
  let x0_spec := hhasInf 0
  let seq : ℕ → T := Nat.rec x0_spec.choose fun n prev ↦
    if h : prev ∈ Order.treeLevel hT.isSetTheoreticTree (n : Ordinal.{u}) ∧
        {t : T | prev ≤ t}.Infinite then
      (hstep n prev h.1 h.2).choose
    else prev
  have hseq_prop : ∀ n : ℕ, seq n ∈ Order.treeLevel hT.isSetTheoreticTree (n : Ordinal.{u}) ∧
      {t : T | seq n ≤ t}.Infinite := by
    intro n; induction n with
    | zero => exact x0_spec.choose_spec
    | succ n ih =>
      simp only [seq, ih, and_self, ↓reduceDIte]
      exact ⟨(hstep n (seq n) ih.1 ih.2).choose_spec.1,
        (hstep n (seq n) ih.1 ih.2).choose_spec.2.2⟩
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦ by
    have ih := hseq_prop n
    simp only [seq, ih, and_self, ↓reduceDIte]
    exact (hstep n (seq n) ih.1 ih.2).choose_spec.2.1
  refine ⟨Set.range seq, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · exact Or.inl (hseq_mono.monotone hmn)
    · exact Or.inr (hseq_mono.monotone hnm)
  · intro α hα
    rw [Cardinal.ord_aleph0] at hα
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    exact ⟨seq n, ⟨n, rfl⟩, (hseq_prop n).1⟩

/-- A cardinal $\kappa$ is weakly compact iff it is strongly inaccessible and has the tree
property. -/
theorem isWeaklyCompact_iff_isStronglyInaccessible_and_hasTreeProperty {κ : Cardinal.{u}} :
    κ.IsWeaklyCompact ↔ IsStronglyInaccessible κ ∧ HasTreeProperty κ := by
  rw [isWeaklyCompact_iff, isStronglyInaccessible_iff, hasTreeProperty_iff]

/-- Every weakly compact cardinal is strongly inaccessible. -/
theorem IsWeaklyCompact.isStronglyInaccessible {κ : Cardinal.{u}} (h : κ.IsWeaklyCompact) :
    IsStronglyInaccessible κ := isStronglyInaccessible_iff.mpr h.isInaccessible

/-- Every weakly compact cardinal has the tree property. -/
theorem IsWeaklyCompact.hasTreeProperty {κ : Cardinal.{u}} (h : κ.IsWeaklyCompact) :
    HasTreeProperty κ :=
  (isWeaklyCompact_iff_isStronglyInaccessible_and_hasTreeProperty.mp h).2

/-- Negative witness: `0` is not weakly compact. -/
theorem not_isWeaklyCompact_zero : ¬ IsWeaklyCompact (0 : Cardinal.{u}) :=
  fun h ↦ not_isStronglyInaccessible_zero (IsWeaklyCompact.isStronglyInaccessible h)

/-- Negative witness: no finite cardinal `(n : Cardinal.{u})` is weakly compact. -/
theorem not_isWeaklyCompact_natCast (n : ℕ) : ¬ IsWeaklyCompact (n : Cardinal.{u}) :=
  fun h ↦ not_isStronglyInaccessible_natCast n (IsWeaklyCompact.isStronglyInaccessible h)

/-- Negative witness: $\aleph_0$ is not weakly compact. -/
theorem not_isWeaklyCompact_aleph0 : ¬ IsWeaklyCompact (ℵ₀ : Cardinal.{u}) :=
  _root_.Cardinal.not_isWeaklyCompact_aleph0

/-- Negative witness: no successor cardinal `Order.succ μ` is weakly compact. -/
theorem not_isWeaklyCompact_succ (μ : Cardinal.{u}) : ¬ IsWeaklyCompact (Order.succ μ) :=
  fun h ↦ not_isStronglyInaccessible_succ μ (IsWeaklyCompact.isStronglyInaccessible h)

/-- Negative witness: $\aleph_1$ is not weakly compact. -/
theorem not_isWeaklyCompact_aleph_one : ¬ IsWeaklyCompact (ℵ₁ : Cardinal.{u}) :=
  _root_.Cardinal.succ_aleph0 ▸ not_isWeaklyCompact_succ ℵ₀

/-! ### 2. Ramification Tree and Partition Arrows from Weak Compactness -/

private noncomputable def toOrd {o : Ordinal.{u}} (x : o.ToType) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := o)).symm x).1

private noncomputable abbrev mkOrd {o : Ordinal.{u}} (a : Ordinal.{u}) (ha : a < o) : o.ToType :=
  Ordinal.ToType.mk ⟨a, ha⟩

private lemma toOrd_lt {o : Ordinal.{u}} (x : o.ToType) : toOrd x < o :=
  ((Ordinal.ToType.mk (o := o)).symm x).2

@[simp] private lemma toOrd_mk {o a : Ordinal.{u}} (ha : a < o) : toOrd (mkOrd a ha) = a := by
  simp [toOrd]

private lemma toOrd_injective {o : Ordinal.{u}} : Function.Injective (toOrd (o := o)) :=
  fun _ _ h ↦ (Ordinal.ToType.mk (o := o)).symm.injective (Subtype.ext h)

private lemma toOrd_le_iff {o : Ordinal.{u}} {x y : o.ToType} : toOrd x ≤ toOrd y ↔ x ≤ y :=
  (Ordinal.ToType.mk (o := o)).symm.le_iff_le

private lemma mk_Iio_ord_toType_lt {κ : Cardinal.{u}} (a : κ.ord.ToType) :
    #(Set.Iio a) < κ := by
  have h1 := Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at h1

private lemma mk_Iic_ord_toType_lt {κ : Cardinal.{u}} (hω : ℵ₀ ≤ κ) (a : κ.ord.ToType) :
    #(Set.Iic a) < κ := by
  have hEq : Set.Iic a = insert a (Set.Iio a) := by ext x; simp [le_iff_eq_or_lt]
  rw [hEq]
  exact Cardinal.mk_insert_le.trans_lt
    (Cardinal.add_lt_of_lt hω (mk_Iio_ord_toType_lt a) (Cardinal.one_lt_aleph0.trans_le hω))

private lemma iSup_lt_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {ι : Type u} (hι : #ι < κ) {f : ι → Cardinal.{u}} (hf : ∀ i, f i < κ) :
    (⨆ i, f i) < κ :=
  Cardinal.lift_iSup_lt_of_lt_cof_ord (by
    rw [Cardinal.lift_id, Cardinal.lift_id, hκ.cof_ord]; exact hι) hf

private lemma ord_iSup_lt_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {ι : Type u} (hι : #ι < κ) {f : ι → Ordinal.{u}} (hf : ∀ i, f i < κ.ord) :
    (⨆ i, f i) < κ.ord :=
  Ordinal.lift_iSup_lt_of_lt_cof (by
    rw [Cardinal.lift_id, Ordinal.lift_id, hκ.cof_ord]; exact hι) hf

private lemma cardSum_lt_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {ι : Type u} (hι : #ι < κ) {f : ι → Cardinal.{u}} (hf : ∀ i, f i < κ) :
    Cardinal.sum f < κ := by
  have hle : Cardinal.sum f ≤ Cardinal.sum fun _ : ι ↦ ⨆ i, f i :=
    Cardinal.sum_le_sum f _ fun i ↦ le_ciSup Cardinal.bddAbove_of_small i
  rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id] at hle
  exact hle.trans_lt (Cardinal.mul_lt_of_lt hκ.aleph0_le hι (iSup_lt_of_isRegular hκ hι hf))

private lemma set_nonempty_of_mk_eq {α : Type u} {κ : Cardinal.{u}} {s : Set α}
    (hω : ℵ₀ < κ) (hs : #s = κ) : s.Nonempty :=
  Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp (hs ▸ (Cardinal.aleph0_pos.trans hω).ne'))

private lemma cardPartitionArrow_one_of_isRegular {κ μ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hμκ : μ < κ) : CardPartitionArrow κ κ 1 μ := by
  classical
  rw [cardPartitionArrow_iff]
  intro X hX Θ hΘ c
  let f : X → Θ := fun x ↦ c ⟨{x}, Finset.card_singleton x⟩
  have hcov : (⋃ θ : Θ, {x : X | f x = θ}) = Set.univ := by ext x; simp
  by_contra! hnot
  have hlt : ∀ θ : Θ, #{x : X | f x = θ} < κ := by
    intro θ
    refine lt_of_le_of_ne ((Cardinal.mk_subtype_le _).trans_eq hX) fun hEq ↦
      hnot {x : X | f x = θ} hEq (Set.isMonochromatic_iff.mpr ⟨θ, fun s hs ↦ ?_⟩)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp s.2
    have hx_mem : x ∈ {x : X | f x = θ} := hs (by rw [hx]; exact Finset.mem_singleton_self x)
    have hsEq : s = ⟨{x}, Finset.card_singleton x⟩ := Subtype.ext hx
    rw [hsEq]; exact hx_mem
  have hsum : #(⋃ θ : Θ, {x : X | f x = θ}) ≤ Cardinal.sum fun θ : Θ ↦ #{x : X | f x = θ} :=
    Cardinal.mk_iUnion_le_sum_mk
  rw [hcov, Cardinal.mk_univ, hX] at hsum
  exact not_lt_of_ge hsum (cardSum_lt_of_isRegular hκ (hΘ.symm ▸ hμκ) hlt)

private lemma pow_lt_of_isStrongLimit {κ a b : Cardinal.{u}}
    (hκ : κ.IsStrongLimit) (hω : ℵ₀ ≤ κ) (ha : a < κ) (hb : b < κ) : a ^ b < κ := by
  have hm : max a b < κ := max_lt ha hb
  have h1 : a ^ b ≤ (2 : Cardinal.{u}) ^ (max a b * max a b) := by
    calc a ^ b ≤ ((2 : Cardinal.{u}) ^ max a b) ^ max a b := by
          refine (Cardinal.power_le_power_right (le_max_left a b)).trans ?_
          have h2 : max a b ≤ (2 : Cardinal.{u}) ^ max a b := (Cardinal.cantor _).le
          exact (Cardinal.power_le_power_right h2).trans
            (Cardinal.power_le_power_left (Cardinal.power_ne_zero _ (by norm_num))
              (le_max_right a b))
      _ = (2 : Cardinal.{u}) ^ (max a b * max a b) := by rw [← Cardinal.power_mul]
  exact h1.trans_lt (hκ.isStrongPrelimit (Cardinal.mul_lt_of_lt hω hm hm))

/-- Wrapper structure carrying the Kanamori–Erdős–Rado ramification tree order on `κ.ord.ToType`. -/
private structure RamNode (κ : Cardinal.{u}) : Type u where
  val : κ.ord.ToType

private noncomputable def ramRel {κ : Cardinal.{u}} {Y : Type u} {n : ℕ}
    (c : {s : Finset κ.ord.ToType // s.card = n + 1} → Y) :
    κ.ord.ToType → κ.ord.ToType → Prop :=
  WellFoundedLT.fix fun α ih β ↦
    ∃ hαβ : α < β,
      (∀ (γ : κ.ord.ToType) (hγ : γ < α), ih γ hγ α ↔ ih γ hγ β) ∧
      (∀ (s : Finset κ.ord.ToType) (hs : s.card = n)
        (hmem : ∀ x ∈ s, ∃ hx : x < α, ih x hx α),
        c ⟨insert α s, by
          rw [Finset.card_insert_of_notMem (fun h ↦ (hmem α h).1.false), hs]⟩ =
        c ⟨insert β s, by
          rw [Finset.card_insert_of_notMem (fun h ↦ ((hmem β h).1.trans hαβ).false), hs]⟩)

private lemma ramRel_iff {κ : Cardinal.{u}} {Y : Type u} {n : ℕ}
    (c : {s : Finset κ.ord.ToType // s.card = n + 1} → Y)
    {α β : κ.ord.ToType} :
    ramRel c α β ↔
      ∃ hαβ : α < β,
        (∀ γ < α, ramRel c γ α ↔ ramRel c γ β) ∧
        (∀ (s : Finset κ.ord.ToType) (hs : s.card = n) (hmem : ∀ x ∈ s, ramRel c x α),
          c ⟨insert α s, by
            rw [Finset.card_insert_of_notMem fun h ↦ by
              have h' := hmem α h
              rw [ramRel, WellFoundedLT.fix_eq] at h'
              exact h'.1.false, hs]⟩ =
          c ⟨insert β s, by
            rw [Finset.card_insert_of_notMem fun h ↦ by
              have h' := hmem β h
              rw [ramRel, WellFoundedLT.fix_eq] at h'
              exact (h'.1.trans hαβ).false, hs]⟩) := by
  conv_lhs => rw [ramRel, WellFoundedLT.fix_eq]
  refine exists_congr fun hαβ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h s hs hmem
    refine h s hs fun x hx ↦ ?_
    have hrx := hmem x hx
    rw [ramRel, WellFoundedLT.fix_eq] at hrx
    exact ⟨hrx.1, hmem x hx⟩
  · intro h s hs hmem
    exact h s hs fun x hx ↦ (hmem x hx).2

private lemma ramRel_lt {κ : Cardinal.{u}} {Y : Type u} {n : ℕ}
    {c : {s : Finset κ.ord.ToType // s.card = n + 1} → Y}
    {α β : κ.ord.ToType} (h : ramRel c α β) : α < β :=
  ((ramRel_iff c).mp h).1

private lemma ramRel_trans {κ : Cardinal.{u}} {Y : Type u} {n : ℕ}
    {c : {s : Finset κ.ord.ToType // s.card = n + 1} → Y}
    {α β δ : κ.ord.ToType} (h₁ : ramRel c α β) (h₂ : ramRel c β δ) :
    ramRel c α δ := by
  obtain ⟨hαβ, hpred₁, hcol₁⟩ := (ramRel_iff c).mp h₁
  obtain ⟨hβδ, hpred₂, hcol₂⟩ := (ramRel_iff c).mp h₂
  rw [ramRel_iff]
  refine ⟨hαβ.trans hβδ, fun γ hγ ↦ (hpred₁ γ hγ).trans (hpred₂ γ (hγ.trans hαβ)), ?_⟩
  intro s hs hmem
  have hmemβ : ∀ x ∈ s, ramRel c x β := fun x hx ↦
    (hpred₁ x (ramRel_lt (hmem x hx))).mp (hmem x hx)
  exact (hcol₁ s hs hmem).trans (hcol₂ s hs hmemβ)

private lemma ramRel_total_pred {κ : Cardinal.{u}} {Y : Type u} {n : ℕ}
    {c : {s : Finset κ.ord.ToType // s.card = n + 1} → Y}
    {α₁ α₂ β : κ.ord.ToType} (h₁ : ramRel c α₁ β) (h₂ : ramRel c α₂ β) (hlt : α₁ < α₂) :
    ramRel c α₁ α₂ :=
  (((ramRel_iff c).mp h₂).2.1 α₁ hlt).mpr h₁

@[reducible] private def ramPartialOrder {κ : Cardinal.{u}} {Y : Type u} {n : ℕ}
    (c : {s : Finset κ.ord.ToType // s.card = n + 1} → Y) : PartialOrder (RamNode κ) where
  le a b := a = b ∨ ramRel c a.val b.val
  lt a b := ramRel c a.val b.val
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (ramRel_trans h1 h2)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · exact (ramRel_lt h).false
      · exact (ramRel_lt h).asymm (ramRel_lt hba)
    · rintro ⟨rfl | hab, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact hab
  le_antisymm a b h1 h2 := by
    rcases h1 with rfl | h1
    · rfl
    · rcases h2 with rfl | h2
      · rfl
      · exact ((ramRel_lt h1).asymm (ramRel_lt h2)).elim

private lemma exists_endHomogeneous_of_isWeaklyCompact {κ : Cardinal.{u}} {Y : Type u} {n : ℕ}
    (hκ : κ.IsWeaklyCompact) (hY : #Y < κ)
    (c : {s : Finset κ.ord.ToType // s.card = n + 1} → Y) :
    ∃ B : Set κ.ord.ToType, #B = κ ∧
      ∀ (s : Finset κ.ord.ToType) (hs : s.card = n), (s : Set κ.ord.ToType) ⊆ B →
        ∀ y₁ ∈ B, ∀ y₂ ∈ B, (h1 : ∀ x ∈ s, x < y₁) → (h2 : ∀ x ∈ s, x < y₂) →
          c ⟨insert y₁ s, by
            rw [Finset.card_insert_of_notMem fun h ↦ (h1 y₁ h).false, hs]⟩ =
          c ⟨insert y₂ s, by
            rw [Finset.card_insert_of_notMem fun h ↦ (h2 y₂ h).false, hs]⟩ := by
  classical
  let _instPO : PartialOrder (RamNode κ) := ramPartialOrder c
  have hram_ext : ∀ {a b : RamNode κ}, a.val = b.val → a = b := fun {a b} h ↦ by
    cases a; cases b; exact congrArg RamNode.mk h
  have hT : Order.IsSetTheoreticTree (RamNode κ) := by
    intro b
    have hlt_iff : ∀ x y : Set.Iio b, x.1 < y.1 ↔ x.1.val < y.1.val := fun x y ↦
      ⟨fun h ↦ ramRel_lt h, fun h ↦ ramRel_total_pred x.2 y.2 h⟩
    refine
      { trichotomous := fun x y hxy hyx ↦ by
          have hx' : ¬ x.1.val < y.1.val := fun h ↦ hxy ((hlt_iff x y).mpr h)
          have hy' : ¬ y.1.val < x.1.val := fun h ↦ hyx ((hlt_iff y x).mpr h)
          exact Subtype.ext (hram_ext (le_antisymm (not_lt.mp hy') (not_lt.mp hx')))
        wf := Subrelation.wf (fun {x y} h ↦ (hlt_iff x y).mp h)
          (InvImage.wf (fun x : Set.Iio b ↦ x.1.val) wellFounded_lt) }
  have hht_le : ∀ a : RamNode κ, Order.treeHeight hT a ≤ toOrd a.val := by
    intro a
    rw [Order.treeHeight_eq_type]
    let f : Set.Iio a ↪ Set.Iio a.val :=
      ⟨fun x ↦ ⟨x.1.val, ramRel_lt x.2⟩, fun _ _ h ↦ Subtype.ext (hram_ext (Subtype.mk.inj h))⟩
    have hf : ∀ {x y : Set.Iio a}, (f x < f y) ↔ x.1 < y.1 := fun {x y} ↦
      ⟨fun h ↦ ramRel_total_pred x.2 y.2 h, fun h ↦ ramRel_lt h⟩
    have : IsWellOrder (Set.Iio a) (fun x y ↦ x.1 < y.1) := hT a
    have hle := RelEmbedding.ordinal_type_le
      (⟨f, hf⟩ : (fun x y : Set.Iio a ↦ x.1 < y.1) ↪r (LT.lt : Set.Iio a.val → _ → Prop))
    have htype : Ordinal.type (LT.lt : Set.Iio a.val → _ → Prop) = toOrd a.val := by
      have hlt_ord : ∀ {x y : κ.ord.ToType}, toOrd x < toOrd y ↔ x < y := by
        intro x y
        change ((Ordinal.ToType.mk (o := κ.ord)).symm x).1 <
          ((Ordinal.ToType.mk (o := κ.ord)).symm y).1 ↔ x < y
        exact Subtype.coe_lt_coe.trans (Ordinal.ToType.mk (o := κ.ord)).symm.lt_iff_lt
      have heqv : RelIso (LT.lt : Set.Iio a.val → _ → Prop)
          (LT.lt : (toOrd a.val).ToType → _ → Prop) :=
        { toFun := fun x ↦ mkOrd (toOrd x.1) (hlt_ord.mpr (Set.mem_Iio.mp x.2))
          invFun := fun y ↦ ⟨mkOrd (toOrd y) ((toOrd_lt y).trans (toOrd_lt a.val)),
            Set.mem_Iio.mpr <| hlt_ord.mp (by
              have h1 : toOrd (mkOrd (toOrd y) ((toOrd_lt y).trans (toOrd_lt a.val))) = toOrd y :=
                toOrd_mk _
              exact h1.trans_lt (toOrd_lt y))⟩
          left_inv := fun x ↦ Subtype.ext (toOrd_injective (by dsimp only; rw [toOrd_mk, toOrd_mk]))
          right_inv := fun y ↦ toOrd_injective (by dsimp only; rw [toOrd_mk, toOrd_mk])
          map_rel_iff' := by
            intro x y
            change mkOrd (toOrd x.1) _ < mkOrd (toOrd y.1) _ ↔ x.1 < y.1
            rw [← (Ordinal.ToType.mk (o := toOrd a.val)).symm.lt_iff_lt]
            change toOrd (mkOrd (toOrd x.1) _) < toOrd (mkOrd (toOrd y.1) _) ↔ x.1 < y.1
            rw [toOrd_mk, toOrd_mk]
            exact hlt_ord }
      rw [Ordinal.type_eq.mpr ⟨heqv⟩]
      exact Ordinal.type_toType (toOrd a.val)
    exact hle.trans_eq htype
  have hlev_empty : Order.treeLevel hT κ.ord = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      ((hht_le a).trans_lt (toOrd_lt a.val)).ne ha
  have hlev_lt : ∀ γ < κ.ord, #(Order.treeLevel hT γ) < κ := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro hγ
      let U : Set (RamNode κ) := ⋃ ξ : γ.ToType, Order.treeLevel hT (toOrd ξ)
      have hγ_lt : #(γ.ToType) < κ := by rw [Cardinal.mk_toType]; exact Cardinal.lt_ord.mp hγ
      have hU_lt : #U < κ :=
        (Cardinal.mk_iUnion_le_sum_mk).trans_lt
          (cardSum_lt_of_isRegular hκ.isInaccessible.isRegular hγ_lt
            fun ξ ↦ ih (toOrd ξ) (toOrd_lt ξ) ((toOrd_lt ξ).trans hγ))
      let predAt (a : Order.treeLevel hT γ) (ξ : γ.ToType) : U :=
        let ex := hT.exists_lt_treeHeight_eq ((toOrd_lt ξ).trans_eq a.2.symm)
        ⟨ex.choose, Set.mem_iUnion.mpr ⟨ξ, ex.choose_spec.2⟩⟩
      have hpredAt_spec (a : Order.treeLevel hT γ) (ξ : γ.ToType) :
          (predAt a ξ).1 < a.1 ∧ Order.treeHeight hT (predAt a ξ).1 = toOrd ξ :=
        (hT.exists_lt_treeHeight_eq ((toOrd_lt ξ).trans_eq a.2.symm)).choose_spec
      have hpredAt_inj (a : Order.treeLevel hT γ) : Function.Injective (predAt a) := by
        intro ξ₁ ξ₂ hEq
        have h1 := (hpredAt_spec a ξ₁).2
        have h2 := (hpredAt_spec a ξ₂).2
        rw [hEq] at h1
        exact toOrd_injective (h1.symm.trans h2)
      let colAt (a : Order.treeLevel hT γ) (t : {t : Finset γ.ToType // t.card = n}) : Y :=
        c ⟨insert a.1.val (t.1.image fun ξ ↦ (predAt a ξ).1.val), by
          have hnot : a.1.val ∉ t.1.image fun ξ ↦ (predAt a ξ).1.val := by
            simp only [Finset.mem_image, not_exists, not_and]
            intro ξ _ hEq
            exact (ramRel_lt (hpredAt_spec a ξ).1).ne hEq
          rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _
              (fun _ _ hEq ↦ hpredAt_inj a (Subtype.ext (hram_ext hEq))),
            t.2]⟩
      let Φ : Order.treeLevel hT γ → (γ.ToType → U) × ({t : Finset γ.ToType // t.card = n} → Y) :=
        fun a ↦ (predAt a, colAt a)
      have hΦ_inj : Function.Injective Φ := by
        intro a b hEq
        have hpred : predAt a = predAt b := congrArg Prod.fst hEq
        have hcol : colAt a = colAt b := congrArg Prod.snd hEq
        have hpred_mem : ∀ (u : Order.treeLevel hT γ) (x : RamNode κ),
            x < u.1 → ∃ ξ : γ.ToType, (predAt u ξ).1 = x := by
          intro u x hx
          have hht : Order.treeHeight hT x < γ := u.2 ▸ hT.treeHeight_lt_of_lt hx
          let ξ : γ.ToType := mkOrd (Order.treeHeight hT x) hht
          refine ⟨ξ, ?_⟩
          have h1 := hpredAt_spec u ξ
          rcases hT.comparable_of_le_common hx.le h1.1.le with hle | hle
          · rcases eq_or_lt_of_le hle with hEq' | hlt'
            · exact hEq'.symm
            · exact ((hT.treeHeight_lt_of_lt hlt').ne (by simp [h1.2, ξ])).elim
          · rcases eq_or_lt_of_le hle with hEq' | hlt'
            · exact hEq'
            · exact ((hT.treeHeight_lt_of_lt hlt').ne (by simp [h1.2, ξ])).elim
        have hsame_pred : ∀ x : κ.ord.ToType, ramRel c x a.1.val ↔ ramRel c x b.1.val := fun x ↦ by
          constructor
          · intro hx
            obtain ⟨ξ, hξ⟩ := hpred_mem a ⟨x⟩ hx
            have h1 : (predAt b ξ).1 < b.1 := (hpredAt_spec b ξ).1
            rw [← hpred, hξ] at h1
            exact h1
          · intro hx
            obtain ⟨ξ, hξ⟩ := hpred_mem b ⟨x⟩ hx
            have h1 : (predAt a ξ).1 < a.1 := (hpredAt_spec a ξ).1
            rw [hpred, hξ] at h1
            exact h1
        have hnot_lt : ∀ (u v : Order.treeLevel hT γ),
            predAt u = predAt v → colAt u = colAt v →
            (∀ x : κ.ord.ToType, ramRel c x u.1.val ↔ ramRel c x v.1.val) →
            ¬ (u.1.val < v.1.val) := by
          intro u v hp hc hs hlt
          have hrel : ramRel c u.1.val v.1.val := by
            rw [ramRel_iff]
            refine ⟨hlt, fun δ _ ↦ hs δ, fun s hsc hmem ↦ ?_⟩
            let t : Finset γ.ToType :=
              s.attach.image fun x ↦ (hpred_mem u ⟨x.1⟩ (hmem x.1 x.2)).choose
            have ht_im : t.image (fun ξ ↦ (predAt u ξ).1.val) = s := by
              ext x
              simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              constructor
              · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
                have hspec := (hpred_mem u ⟨y⟩ (hmem y hy)).choose_spec
                simpa [congrArg RamNode.val hspec] using hy
              · intro hx
                have hspec := (hpred_mem u ⟨x⟩ (hmem x hx)).choose_spec
                exact ⟨(hpred_mem u ⟨x⟩ (hmem x hx)).choose, ⟨x, hx, rfl⟩,
                  congrArg RamNode.val hspec⟩
            have ht_card : t.card = n := by
              have hcard := Finset.card_image_of_injective t (fun _ _ hEq' ↦
                hpredAt_inj u (Subtype.ext (hram_ext hEq')))
              rw [ht_im, hsc] at hcard; exact hcard.symm
            have hcol_t := congrFun hc ⟨t, ht_card⟩
            have harg1 : (⟨insert u.1.val (t.image fun ξ ↦ (predAt u ξ).1.val), by
                have hnot : u.1.val ∉ t.image fun ξ ↦ (predAt u ξ).1.val := by
                  simp only [Finset.mem_image, not_exists, not_and]
                  intro ξ _ hEq'; exact (ramRel_lt (hpredAt_spec u ξ).1).ne hEq'
                rw [Finset.card_insert_of_notMem hnot,
                  Finset.card_image_of_injective _
                    (fun _ _ hEq' ↦ hpredAt_inj u (Subtype.ext (hram_ext hEq'))),
                  ht_card]⟩ : {s : Finset κ.ord.ToType // s.card = n + 1}) =
                ⟨insert u.1.val s, by
                  rw [Finset.card_insert_of_notMem fun h ↦ (ramRel_lt (hmem u.1.val h)).false,
                    hsc]⟩ :=
              Subtype.ext (congrArg (insert u.1.val) ht_im)
            have harg2 : (⟨insert v.1.val (t.image fun ξ ↦ (predAt v ξ).1.val), by
                have hnot : v.1.val ∉ t.image fun ξ ↦ (predAt v ξ).1.val := by
                  simp only [Finset.mem_image, not_exists, not_and]
                  intro ξ _ hEq'; exact (ramRel_lt (hpredAt_spec v ξ).1).ne hEq'
                rw [Finset.card_insert_of_notMem hnot,
                  Finset.card_image_of_injective _
                    (fun _ _ hEq' ↦ hpredAt_inj v (Subtype.ext (hram_ext hEq'))),
                  ht_card]⟩ : {s : Finset κ.ord.ToType // s.card = n + 1}) =
                ⟨insert v.1.val s, by
                  rw [Finset.card_insert_of_notMem fun h ↦
                    ((ramRel_lt (hmem v.1.val h)).trans hlt).false, hsc]⟩ :=
              Subtype.ext (congrArg (insert v.1.val) (hp ▸ ht_im))
            simpa only [colAt, harg1, harg2] using hcol_t
          exact (hT.treeHeight_lt_of_lt hrel).ne (u.2.trans v.2.symm)
        rcases lt_trichotomy a.1.val b.1.val with hlt | hEq' | hgt
        · exact (hnot_lt a b hpred hcol hsame_pred hlt).elim
        · exact Subtype.ext (hram_ext hEq')
        · exact (hnot_lt b a hpred.symm hcol.symm (fun x ↦ (hsame_pred x).symm) hgt).elim
      have hcard_le := Cardinal.mk_le_of_injective hΦ_inj
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mk_arrow, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.lift_id, Cardinal.lift_id] at hcard_le
      have hfin_lt : #{t : Finset γ.ToType // t.card = n} < κ := by
        refine (Cardinal.mk_subtype_le _).trans_lt ?_
        have hfin_le : #(Finset γ.ToType) ≤ max #(γ.ToType) ℵ₀ := by
          rcases lt_or_ge #(γ.ToType) ℵ₀ with hfin | hinf
          · have : Finite γ.ToType := Cardinal.lt_aleph0_iff_finite.mp hfin
            let _ft : Fintype γ.ToType := Fintype.ofFinite γ.ToType
            exact (Cardinal.lt_aleph0_of_finite _).le.trans (le_max_right _ _)
          · have : Infinite γ.ToType := Cardinal.infinite_iff.mpr hinf
            rw [Cardinal.mk_finset_of_infinite γ.ToType]
            exact le_max_left _ _
        exact hfin_le.trans_lt (max_lt hγ_lt hκ.isInaccessible.aleph0_lt)
      have h1 := pow_lt_of_isStrongLimit hκ.isInaccessible.isStrongLimit
        hκ.isInaccessible.aleph0_lt.le hU_lt hγ_lt
      have h2 := pow_lt_of_isStrongLimit hκ.isInaccessible.isStrongLimit
        hκ.isInaccessible.aleph0_lt.le hY hfin_lt
      exact hcard_le.trans_lt (Cardinal.mul_lt_of_lt hκ.isInaccessible.aleph0_lt.le h1 h2)
  have hlev_ne : ∀ γ < κ.ord, (Order.treeLevel hT γ).Nonempty := by
    intro γ hγ
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcov : (⋃ ξ : γ.ToType, Order.treeLevel hT (toOrd ξ)) = Set.univ := by
      ext a
      simp only [Set.mem_iUnion, Order.mem_treeLevel_iff, Set.mem_univ, iff_true]
      exact ⟨mkOrd (Order.treeHeight hT a) (hT.treeHeight_lt_of_treeLevel_eq_empty hemp a), by simp⟩
    have hsum : #(RamNode κ) ≤ Cardinal.sum fun ξ : γ.ToType ↦ #(Order.treeLevel hT (toOrd ξ)) := by
      simpa [hcov] using (Cardinal.mk_iUnion_le_sum_mk
        (f := fun ξ : γ.ToType ↦ Order.treeLevel hT (toOrd ξ)))
    have hγ_lt : #(γ.ToType) < κ := by rw [Cardinal.mk_toType]; exact Cardinal.lt_ord.mp hγ
    have hlt := hsum.trans_lt
      (cardSum_lt_of_isRegular hκ.isInaccessible.isRegular hγ_lt
        fun ξ ↦ hlev_lt (toOrd ξ) ((toOrd_lt ξ).trans hγ))
    have hmkRam : #(RamNode κ) = κ := by
      have heq : #(RamNode κ) = #κ.ord.ToType :=
        Cardinal.mk_congr ⟨RamNode.val, RamNode.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [heq, Cardinal.mk_ord_toType]
    exact hlt.ne hmkRam
  have hKappa : Order.IsKappaTree κ (RamNode κ) := ⟨hT, hlev_ne, hlev_empty⟩
  obtain ⟨b, hb⟩ := hκ.exists_isCofinalBranch hKappa hlev_lt
  have hval_inj : Function.Injective (RamNode.val (κ := κ)) := fun a b h ↦ by
    cases a; cases b; exact congrArg RamNode.mk h
  refine ⟨RamNode.val '' b, by rw [Cardinal.mk_image_eq hval_inj, hb.mk_eq hKappa],
    fun s hs hsb y₁ hy₁ y₂ hy₂ hlt₁ hlt₂ ↦ ?_⟩
  have haux : ∀ {u v : κ.ord.ToType}, u ∈ RamNode.val '' b → v ∈ RamNode.val '' b →
      u < v → ramRel c u v := by
    rintro u v ⟨⟨u'⟩, hu, rfl⟩ ⟨⟨v'⟩, hv, rfl⟩ huv
    have hne : (⟨u'⟩ : RamNode κ) ≠ ⟨v'⟩ := fun h ↦ huv.ne (congrArg RamNode.val h)
    rcases hb.isTreeChain hu hv hne with (hEq | hrel) | (hEq | hrel)
    · exact (hne hEq).elim
    · exact hrel
    · exact (hne hEq.symm).elim
    · exact (huv.asymm (ramRel_lt hrel)).elim
  rcases lt_trichotomy y₁ y₂ with h12 | rfl | h21
  · exact ((ramRel_iff c).mp (haux hy₁ hy₂ h12)).2.2 s hs
      fun x hx ↦ haux (hsb hx) hy₁ (hlt₁ x hx)
  · rfl
  · exact (((ramRel_iff c).mp (haux hy₂ hy₁ h21)).2.2 s hs
      fun x hx ↦ haux (hsb hx) hy₂ (hlt₂ x hx)).symm

/-- **Kanamori Theorem 7.8 ((iii) $\implies$ (ii))**: Every weakly compact cardinal $\kappa$
satisfies the finite-exponent cardinal-colored partition arrow $\kappa \to (\kappa)^n_\mu$
for all $1 \le n < \omega$ and $\mu < \kappa$. -/
theorem IsWeaklyCompact.cardPartitionArrow {κ : Cardinal.{u}} (hκ : κ.IsWeaklyCompact)
    {n : ℕ} (hn : 1 ≤ n) {μ : Cardinal.{u}} (hμκ : μ < κ) :
    CardPartitionArrow κ κ n μ := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    exact cardPartitionArrow_one_of_isRegular hκ.isInaccessible.isRegular hμκ
  | succ m ih =>
    rw [cardPartitionArrow_iff]
    intro X hX Y hY c
    obtain ⟨e⟩ : Nonempty (κ.ord.ToType ≃ X) :=
      Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType, hX])
    let c₀ : {s : Finset κ.ord.ToType // s.card = m + 1 + 1} → Y :=
      fun s ↦ c ⟨s.1.map e.toEmbedding, by rw [Finset.card_map, s.2]⟩
    obtain ⟨B, hBcard, hBend⟩ :=
      exists_endHomogeneous_of_isWeaklyCompact hκ (hY.symm ▸ hμκ) c₀
    have hB_unb : ∀ s : Finset B, ∃ y : B, ∀ x ∈ s, x.1 < y.1 := by
      intro s
      have hfin_lt : #(s : Set B) < κ :=
        (Cardinal.lt_aleph0_of_finite _).trans hκ.isInaccessible.aleph0_lt
      have hcard_lt : #(⋃ x ∈ (s : Set B), Set.Iic x.1) < κ := by
        refine (Cardinal.mk_biUnion_le _ _).trans_lt ?_
        have hsup := iSup_lt_of_isRegular hκ.isInaccessible.isRegular hfin_lt
          fun x : (s : Set B) ↦ mk_Iic_ord_toType_lt hκ.isInaccessible.aleph0_lt.le x.1.1
        exact Cardinal.mul_lt_of_lt hκ.isInaccessible.aleph0_lt.le hfin_lt hsup
      have hne : (B \ ⋃ x ∈ (s : Set B), Set.Iic x.1).Nonempty := by
        by_contra! hemp
        have hsub : B ⊆ ⋃ x ∈ (s : Set B), Set.Iic x.1 := Set.sdiff_eq_empty.mp hemp
        have hle : κ ≤ #(⋃ x ∈ (s : Set B), Set.Iic x.1) :=
          hBcard.symm.trans_le (Cardinal.mk_le_mk_of_subset hsub)
        exact not_lt_of_ge hle hcard_lt
      obtain ⟨y, hyB, hyNot⟩ := hne
      refine ⟨⟨y, hyB⟩, fun x hx ↦ lt_of_not_ge fun hle ↦ hyNot ?_⟩
      exact Set.mem_biUnion (Finset.mem_coe.mpr hx) hle
    let c' : {s : Finset B // s.card = m + 1} → Y := fun s ↦
      let y := (hB_unb s.1).choose
      let s' : Finset κ.ord.ToType := s.1.map ⟨Subtype.val, Subtype.val_injective⟩
      c₀ ⟨insert y.1 s', by
        have hnot : y.1 ∉ s' := by
          simp only [s', Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro x hx hEq
          exact ((hB_unb s.1).choose_spec x hx).ne hEq
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, s.2]⟩
    obtain ⟨H₀, hH₀_card, hH₀_mono⟩ := (cardPartitionArrow_iff.mp ih) B hBcard Y hY c'
    let emb : B ↪ X := ⟨fun b ↦ e b.1, e.injective.comp Subtype.val_injective⟩
    let H : Set X := emb '' H₀
    refine ⟨H, by rw [Cardinal.mk_image_eq emb.injective, hH₀_card], ?_⟩
    obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hH₀_mono
    refine Set.isMonochromatic_iff.mpr ⟨col, fun s hs ↦ ?_⟩
    let t : Finset B := s.1.attach.image fun x ↦ (hs x.2).choose
    have ht_mem : ∀ z ∈ t, z ∈ H₀ := fun z hz ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact (hs x.2).choose_spec.1
    have ht_map : t.map emb = s.1 := by
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
        simp [(hs y.2).choose_spec.2]
      · intro hx
        refine Finset.mem_map.mpr ⟨(hs hx).choose, ?_, (hs hx).choose_spec.2⟩
        exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    have ht_card : t.card = m + 1 + 1 := by
      have h1 := Finset.card_map emb (s := t); rw [ht_map, s.2] at h1; exact h1.symm
    have ht_ne : t.Nonempty := Finset.card_pos.mp (by omega)
    let tmax : B := t.max' ht_ne
    let t' : Finset B := t.erase tmax
    have ht'_card : t'.card = m + 1 := by
      rw [Finset.card_erase_of_mem (Finset.max'_mem t ht_ne), ht_card]; omega
    have hc'eq := hcol ⟨t', ht'_card⟩ fun z hz ↦ ht_mem z (Finset.mem_of_mem_erase hz)
    let y₀ : B := (hB_unb t').choose
    let s₀ : Finset κ.ord.ToType := t'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hs₀_sub : (s₀ : Set κ.ord.ToType) ⊆ B := fun a ha ↦ by
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha); exact z.2
    have hlt_max : ∀ a ∈ s₀, a < tmax.1 := fun a ha ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp ha
      exact lt_of_le_of_ne (Finset.le_max' t z (Finset.mem_of_mem_erase hz))
        fun hEq ↦ (Finset.ne_of_mem_erase hz) (Subtype.ext hEq)
    have hlt_y₀ : ∀ a ∈ s₀, a < y₀.1 := fun a ha ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp ha
      exact (hB_unb t').choose_spec z hz
    have hend := hBend s₀ (by rw [Finset.card_map, ht'_card]) hs₀_sub
      tmax.1 tmax.2 y₀.1 y₀.2 hlt_max hlt_y₀
    have hinsert : insert tmax.1 s₀ = t.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext a
      simp only [s₀, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨z, hz, rfl⟩)
        · exact ⟨tmax, Finset.max'_mem t ht_ne, rfl⟩
        · exact ⟨z, Finset.mem_of_mem_erase hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        by_cases hzm : z = tmax
        · exact Or.inl (congrArg Subtype.val hzm)
        · exact Or.inr ⟨z, Finset.mem_erase.mpr ⟨hzm, hz⟩, rfl⟩
    have hs_eq : (insert tmax.1 s₀).map e.toEmbedding = s.1 := by
      rw [hinsert, Finset.map_map]; exact ht_map
    have hEq_sub : s = ⟨(insert tmax.1 s₀).map e.toEmbedding, by rw [hs_eq, s.2]⟩ :=
      Subtype.ext hs_eq.symm
    calc c s = c ⟨(insert tmax.1 s₀).map e.toEmbedding, by rw [hs_eq, s.2]⟩ :=
          congrArg c hEq_sub
      _ = c₀ ⟨insert tmax.1 s₀, by
            rw [Finset.card_insert_of_notMem fun h ↦ (hlt_max tmax.1 h).false,
              Finset.card_map, ht'_card]⟩ := rfl
      _ = c' ⟨t', ht'_card⟩ := hend
      _ = col := hc'eq

/-- Every weakly compact cardinal $\kappa$ satisfies $\kappa \to (\kappa)^n_k$ for $n \ge 1$. -/
theorem IsWeaklyCompact.partitionArrow {κ : Cardinal.{u}} (hκ : κ.IsWeaklyCompact)
    {n k : ℕ} (hn : 1 ≤ n) : PartitionArrow κ κ n k := by
  rw [← cardPartitionArrow_natCast_iff]
  exact IsWeaklyCompact.cardPartitionArrow hκ hn
    ((Cardinal.natCast_lt_aleph0).trans hκ.isInaccessible.aleph0_lt)

/-! ### 3. Converse: $\kappa \to (\kappa)^2_2$ Implies Strong Inaccessibility and Tree Property -/

private lemma isRegular_of_partitionArrow_two {κ : Cardinal.{u}}
    (hω : ℵ₀ < κ) (hpart : PartitionArrow κ κ 2 2) : κ.IsRegular := by
  classical
  refine ⟨hω.le, le_of_not_gt fun hcof ↦ ?_⟩
  obtain ⟨C, hC_cof, hC_card⟩ := Order.exists_cof_eq κ.ord.ToType
  have hC_lt : #C < κ := by rwa [hC_card, ← Ordinal.cof_type, Ordinal.type_toType]
  let idx : κ.ord.ToType → C := fun x ↦ ⟨(hC_cof x).choose, (hC_cof x).choose_spec.1⟩
  have hidx_le : ∀ x : κ.ord.ToType, x ≤ (idx x).1 := fun x ↦ (hC_cof x).choose_spec.2
  let c : {s : Finset κ.ord.ToType // s.card = 2} → Fin 2 := fun s ↦
    if (s.1.image idx).card = 1 then 0 else 1
  obtain ⟨H, hHcard, hHmono⟩ := (partitionArrow_iff.mp hpart) κ.ord.ToType
    (Cardinal.mk_ord_toType κ) c
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hHmono
  fin_cases col
  · obtain ⟨x₀, hx₀⟩ := set_nonempty_of_mk_eq hω hHcard
    have hsub : H ⊆ Set.Iic (idx x₀).1 := by
      intro y hy
      by_cases hxy : y = x₀
      · exact hxy ▸ hidx_le x₀
      · have hc0 := hcol ⟨{x₀, y}, Finset.card_pair (Ne.symm hxy)⟩ fun z hz ↦ by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hcard1 : ({idx x₀, idx y} : Finset C).card = 1 := by
          simpa [c] using hc0
        have hEq : idx y = idx x₀ := by
          by_contra hneq
          rw [Finset.card_pair (Ne.symm hneq)] at hcard1
          exact (by decide : (2 : ℕ) ≠ 1) hcard1
        exact hEq ▸ hidx_le y
    have hle : κ ≤ #(Set.Iic (idx x₀).1) :=
      hHcard.symm.trans_le (Cardinal.mk_le_mk_of_subset hsub)
    exact not_lt_of_ge hle (mk_Iic_ord_toType_lt hω.le (idx x₀).1)
  · have hinj : Set.InjOn idx H := fun x hx y hy hEq ↦ by
      by_contra hne
      have hc1 := hcol ⟨{x, y}, Finset.card_pair hne⟩ fun z hz ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hne1 : ({idx x, idx y} : Finset C).card ≠ 1 := by
        simpa [c] using hc1
      exact hne1 (by rw [hEq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
        Finset.card_singleton])
    have hle : κ ≤ #C :=
      hHcard.symm.trans_le (Cardinal.mk_le_of_injective (f := fun x : H ↦ idx x.1)
        fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab))
    exact not_lt_of_ge hle hC_lt

private def lexBoolLT {α : Type u} [LinearOrder α]
    (f g : α → Bool) : Prop :=
  ∃ i : α, (∀ j < i, f j = g j) ∧ f i = false ∧ g i = true

private lemma lexBoolLT_trichotomous {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (f g : α → Bool) : lexBoolLT f g ∨ f = g ∨ lexBoolLT g f := by
  classical
  by_cases hEq : f = g
  · exact Or.inr (Or.inl hEq)
  · have hne : {i : α | f i ≠ g i}.Nonempty := by
      by_contra! hemp
      apply hEq; funext i
      by_contra hdiff
      exact Set.notMem_empty i (hemp ▸ hdiff)
    let i := WellFounded.min wellFounded_lt {i : α | f i ≠ g i} hne
    have hi_diff : f i ≠ g i := WellFounded.min_mem wellFounded_lt _ hne
    have hi_min : ∀ j < i, f j = g j := fun j hj ↦ by
      by_contra hdiff
      exact WellFounded.not_lt_min wellFounded_lt _ hdiff hj
    cases hfi : f i <;> cases hgi : g i
    · exact (hi_diff (hfi.trans hgi.symm)).elim
    · exact Or.inl ⟨i, hi_min, hfi, hgi⟩
    · exact Or.inr (Or.inr ⟨i, fun j hj ↦ (hi_min j hj).symm, hgi, hfi⟩)
    · exact (hi_diff (hfi.trans hgi.symm)).elim

private lemma not_exists_strictMono_lexBool {κ μ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hμκ : μ < κ) (H : Set κ.ord.ToType) (hH : #H = κ)
    (e : κ.ord.ToType → (μ.ord.ToType → Bool)) (he : Function.Injective e)
    (hmono : ∀ x ∈ H, ∀ y ∈ H, x < y → lexBoolLT (e x) (e y)) : False := by
  classical
  have hbound : ∀ (I : Type u), #I < κ → ∀ f : I → κ.ord.ToType,
      ∃ B : κ.ord.ToType, ∀ i : I, f i ≤ B := by
    intro I hI f
    let a : Ordinal.{u} := ⨆ i : I, toOrd (f i)
    have ha : a < κ.ord := ord_iSup_lt_of_isRegular hκ hI fun i ↦ toOrd_lt (f i)
    exact ⟨mkOrd a ha, fun i ↦ toOrd_le_iff.mp
      (by simpa [a] using Ordinal.le_iSup (fun j ↦ toOrd (f j)) i)⟩
  have hevent : ∀ ξ : μ.ord.ToType, ∃ (a : κ.ord.ToType) (v : Bool),
      ∀ x ∈ H, a ≤ x → e x ξ = v := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      have hI : #(Set.Iio ξ) < κ := (mk_Iio_ord_toType_lt ξ).trans hμκ
      obtain ⟨A, hA⟩ := hbound (Set.Iio ξ) hI fun ζ ↦ (ih ζ.1 ζ.2).choose
      have hfix : ∀ ζ : Set.Iio ξ, ∀ x ∈ H, A ≤ x → e x ζ.1 = (ih ζ.1 ζ.2).choose_spec.choose :=
        fun ζ x hx hAx ↦ (ih ζ.1 ζ.2).choose_spec.choose_spec x hx ((hA ζ).trans hAx)
      by_cases hex : ∃ x ∈ H, A ≤ x ∧ e x ξ = true
      · obtain ⟨x₀, hx₀H, hAx₀, hx₀t⟩ := hex
        refine ⟨x₀, true, fun y hyH hx₀y ↦ ?_⟩
        rcases eq_or_lt_of_le hx₀y with rfl | hlt
        · exact hx₀t
        · obtain ⟨i, hagree, hfi, hgi⟩ := hmono x₀ hx₀H y hyH hlt
          by_cases hi : i < ξ
          · have h1 := hfix ⟨i, hi⟩ x₀ hx₀H hAx₀
            have h2 := hfix ⟨i, hi⟩ y hyH (hAx₀.trans hlt.le)
            exact (Bool.false_ne_true (hfi.symm.trans (h1.trans h2.symm |>.trans hgi))).elim
          · rcases eq_or_lt_of_le (not_lt.mp hi) with rfl | hξi
            · exact hgi
            · rw [← hagree ξ hξi, hx₀t]
      · push Not at hex
        refine ⟨A, false, fun y hyH hAy ↦ ?_⟩
        cases h : e y ξ
        · rfl
        · exact (hex y hyH hAy h).elim
  obtain ⟨B, hB⟩ := hbound μ.ord.ToType (by rwa [Cardinal.mk_ord_toType])
    fun ξ ↦ (hevent ξ).choose
  have htail_eq : ∀ x ∈ H, B ≤ x → e x = fun ξ ↦ (hevent ξ).choose_spec.choose := fun x hx hBx ↦
    funext fun ξ ↦ (hevent ξ).choose_spec.choose_spec x hx ((hB ξ).trans hBx)
  have htail_card : #(H \ Set.Iio B : Set κ.ord.ToType) = κ := by
    have hlt : #(Set.Iio B) < κ := mk_Iio_ord_toType_lt B
    have hge : κ ≤ #(H \ Set.Iio B : Set κ.ord.ToType) + #(Set.Iio B) := by
      have hsub : H ⊆ (H \ Set.Iio B) ∪ Set.Iio B := fun x hx ↦
        (em (x ∈ Set.Iio B)).elim Or.inr fun hn ↦ Or.inl ⟨hx, hn⟩
      exact (hH.symm.trans_le (Cardinal.mk_le_mk_of_subset hsub)).trans (Cardinal.mk_union_le _ _)
    refine le_antisymm ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq hH) ?_
    by_contra! hlt'
    exact not_lt_of_ge hge (Cardinal.add_lt_of_lt hκ.aleph0_le hlt' hlt)
  have h1lt : (1 : Cardinal.{u}) < #(H \ Set.Iio B : Set κ.ord.ToType) := by
    rw [htail_card]; exact Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le
  have hnt : Nontrivial (H \ Set.Iio B : Set κ.ord.ToType) :=
    Cardinal.one_lt_iff_nontrivial.mp h1lt
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hnt
  exact hxy (Subtype.ext (he ((htail_eq x hx.1 (not_lt.mp hx.2)).trans
    (htail_eq y hy.1 (not_lt.mp hy.2)).symm)))

private lemma pair_min_max {α : Type*} [LinearOrder α] {x y : α} (hxy : x < y) :
    ({x, y} : Finset α).min' (Finset.insert_nonempty x {y}) = x ∧
    ({x, y} : Finset α).max' (Finset.insert_nonempty x {y}) = y := by
  constructor
  · refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
      (Finset.le_min' _ _ _ fun z hz ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> [exact le_rfl; exact hxy.le]
  · refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_)
      (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> [exact hxy.le; exact le_rfl]

private lemma isStrongLimit_of_partitionArrow_two {κ : Cardinal.{u}}
    (hω : ℵ₀ < κ) (hreg : κ.IsRegular) (hpart : PartitionArrow κ κ 2 2) :
    κ.IsStrongLimit := by
  classical
  refine ⟨(Cardinal.aleph0_pos.trans hω).ne', fun μ hμ ↦ lt_of_not_ge fun hle ↦ ?_⟩
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (show #κ.ord.ToType ≤ #(μ.ord.ToType → Bool) by
    simpa [Cardinal.mk_ord_toType, Cardinal.mk_arrow, Cardinal.lift_id] using hle)
  let c : {s : Finset κ.ord.ToType // s.card = 2} → Fin 2 := fun s ↦
    have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    if lexBoolLT (e (s.1.min' hne)) (e (s.1.max' hne)) then 0 else 1
  obtain ⟨H, hHcard, hHmono⟩ := (partitionArrow_iff.mp hpart) κ.ord.ToType
    (Cardinal.mk_ord_toType κ) c
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hHmono
  fin_cases col
  · refine not_exists_strictMono_lexBool hreg hμ H hHcard e e.injective fun x hx y hy hxy ↦ ?_
    have hc0 := hcol ⟨{x, y}, Finset.card_pair hxy.ne⟩ fun z hz ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    obtain ⟨hmin, hmax⟩ := pair_min_max hxy
    by_contra hnot; simp [c, hmin, hmax, hnot] at hc0
  · let e' : κ.ord.ToType → (μ.ord.ToType → Bool) := fun x ξ ↦ !(e x ξ)
    have he'_inj : Function.Injective e' := fun x y hEq ↦ e.injective <| funext fun ξ ↦ by
      have h := congrFun hEq ξ
      cases hx : e x ξ <;> cases hy : e y ξ <;> simp_all [e']
    refine not_exists_strictMono_lexBool hreg hμ H hHcard e' he'_inj fun x hx y hy hxy ↦ ?_
    have hc1 := hcol ⟨{x, y}, Finset.card_pair hxy.ne⟩ fun z hz ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    obtain ⟨hmin, hmax⟩ := pair_min_max hxy
    have hnot : ¬ lexBoolLT (e x) (e y) := fun h ↦ by simp [c, hmin, hmax, h] at hc1
    rcases lexBoolLT_trichotomous (e x) (e y) with hlt | hEq | hgt
    · exact (hnot hlt).elim
    · exact (hxy.ne (e.injective hEq)).elim
    · obtain ⟨i, hagree, hgy, hfx⟩ := hgt
      exact ⟨i, fun j hj ↦ by simp [e', hagree j hj], by simp [e', hfx], by simp [e', hgy]⟩

private lemma hasTreeProperty_of_partitionArrow_two {κ : Cardinal.{u}}
    (hinc : κ.IsInaccessible) (hpart : PartitionArrow κ κ 2 2) :
    HasTreeProperty κ := by
  classical
  rw [hasTreeProperty_iff]
  intro T _ hT hlev
  have hTree := hT.isSetTheoreticTree
  have _wfT : WellFoundedLT T := hTree.wellFoundedLT
  have hTcard : #T = κ := by
    refine le_antisymm ?_ hT.mk_ge
    have hcov : (⋃ α : κ.ord.ToType, Order.treeLevel hTree (toOrd α)) = Set.univ := by
      ext t
      simp only [Set.mem_iUnion, Order.mem_treeLevel_iff, Set.mem_univ, iff_true]
      exact ⟨mkOrd (Order.treeHeight hTree t) (hT.treeHeight_lt t), by simp⟩
    have hsum : #T ≤ Cardinal.sum fun α : κ.ord.ToType ↦ #(Order.treeLevel hTree (toOrd α)) := by
      simpa [hcov] using (Cardinal.mk_iUnion_le_sum_mk
        (f := fun α : κ.ord.ToType ↦ Order.treeLevel hTree (toOrd α)))
    have hle : (Cardinal.sum fun α : κ.ord.ToType ↦ #(Order.treeLevel hTree (toOrd α))) ≤
        Cardinal.sum fun _ : κ.ord.ToType ↦ κ :=
      Cardinal.sum_le_sum _ _ fun α ↦ (hlev (toOrd α) (toOrd_lt α)).le
    rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType,
      Cardinal.mul_eq_self hinc.aleph0_lt.le] at hle
    exact hsum.trans hle
  obtain ⟨e⟩ : Nonempty (κ.ord.ToType ≃ T) :=
    Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType, hTcard])
  let linOrd (x y : T) : Prop := e.symm x < e.symm y
  let splitNode (x y : T) (h : ¬ x ≤ y) : T :=
    WellFounded.min wellFounded_lt {z : T | z ≤ x ∧ ¬ z ≤ y} ⟨x, le_rfl, h⟩
  have hsplit_mem : ∀ {x y : T} (h : ¬ x ≤ y),
      splitNode x y h ≤ x ∧ ¬ splitNode x y h ≤ y := fun {x y} h ↦
    WellFounded.min_mem wellFounded_lt {z : T | z ≤ x ∧ ¬ z ≤ y} ⟨x, le_rfl, h⟩
  have hsplit_pred : ∀ {x y z : T} (h : ¬ x ≤ y), z < splitNode x y h → z ≤ y := by
    intro x y z h hz; by_contra hnot
    exact WellFounded.not_lt_min wellFounded_lt {w : T | w ≤ x ∧ ¬ w ≤ y}
      ⟨hz.le.trans (hsplit_mem h).1, hnot⟩ hz
  have hsplit_eq_of_le : ∀ {x y x' : T} (h : ¬ x ≤ y) (h' : ¬ x' ≤ y),
      x ≤ x' → splitNode x y h = splitNode x' y h' := fun h h' hxx' ↦ by
    have h1 := hsplit_mem h; have h2 := hsplit_mem h'
    rcases hTree.comparable_of_le_common (h1.1.trans hxx') h2.1 with hle | hle
    · rcases eq_or_lt_of_le hle with hEq | hlt
      · exact hEq
      · exact (h1.2 (hsplit_pred h' hlt)).elim
    · rcases eq_or_lt_of_le hle with hEq | hlt
      · exact hEq.symm
      · exact (h2.2 (hsplit_pred h hlt)).elim
  have hsplit_eq_of_le_right : ∀ {x y y' : T} (h : ¬ x ≤ y) (h' : ¬ x ≤ y'),
      y ≤ y' → ¬ y ≤ x → splitNode x y h = splitNode x y' h' :=
    fun h h' hyy' hnyx ↦ by
      have h1 := hsplit_mem h; have h2 := hsplit_mem h'
      rcases hTree.comparable_of_le_common h1.1 h2.1 with hle | hle
      · rcases eq_or_lt_of_le hle with hEq | hlt
        · exact hEq
        · rcases hTree.comparable_of_le_common (hsplit_pred h' hlt) hyy' with hly | hyl
          · exact (h1.2 hly).elim
          · exact (hnyx (hyl.trans h1.1)).elim
      · rcases eq_or_lt_of_le hle with hEq | hlt
        · exact hEq.symm
        · exact (h2.2 ((hsplit_pred h hlt).trans hyy')).elim
  let kbLT (x y : T) : Prop :=
    x < y ∨ ∃ (hx : ¬ x ≤ y) (hy : ¬ y ≤ x), linOrd (splitNode x y hx) (splitNode y x hy)
  have hkb_convex : ∀ {a y₁ y₂ z : T}, a ≤ y₁ → a ≤ y₂ → kbLT y₁ z → kbLT z y₂ → a ≤ z := by
    intro a y₁ y₂ z hay₁ hay₂ h1 h2
    by_contra hnaz
    have hn1z : ¬ y₁ ≤ z := fun h ↦ hnaz (hay₁.trans h)
    by_cases hza : z ≤ a
    · rcases h1 with h1lt | ⟨_, hnz1, _⟩
      · exact (h1lt.trans_le (hza.trans hay₁)).false
      · exact hnz1 (hza.trans hay₁)
    · have hnz2 : ¬ z ≤ y₂ := fun h ↦ (hTree.comparable_of_le_common hay₂ h).elim hnaz hza
      rcases h1 with h1lt | ⟨hx1, hy1, hlin1⟩
      · exact hn1z h1lt.le
      · rcases h2 with h2lt | ⟨hx2, hy2, hlin2⟩
        · exact hnz2 h2lt.le
        · rw [← hsplit_eq_of_le hnaz hx1 hay₁,
            ← hsplit_eq_of_le_right hza hy1 hay₁ hnaz] at hlin1
          rw [← hsplit_eq_of_le hnaz hy2 hay₂,
            ← hsplit_eq_of_le_right hza hx2 hay₂ hnaz] at hlin2
          exact lt_irrefl _ (hlin1.trans hlin2)
  have hkb_total : ∀ x y : T, x ≠ y → kbLT x y ∨ kbLT y x := fun x y hne ↦ by
    by_cases hxy : x ≤ y
    · exact Or.inl (Or.inl (lt_of_le_of_ne hxy hne))
    · by_cases hyx : y ≤ x
      · exact Or.inr (Or.inl (lt_of_le_of_ne hyx hne.symm))
      · have hsn_ne : splitNode x y hxy ≠ splitNode y x hyx := fun hEq ↦
          (hsplit_mem hxy).2 (hEq ▸ (hsplit_mem hyx).1)
        rcases lt_or_gt_of_ne (fun h ↦ hsn_ne (e.symm.injective h)) with h1 | h2
        · exact Or.inl (Or.inr ⟨hxy, hyx, h1⟩)
        · exact Or.inr (Or.inr ⟨hyx, hxy, h2⟩)
  let c : {s : Finset κ.ord.ToType // s.card = 2} → Fin 2 := fun s ↦
    have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    if kbLT (e (s.1.min' hne)) (e (s.1.max' hne)) then 0 else 1
  obtain ⟨H, hHcard, hHmono⟩ := (partitionArrow_iff.mp hpart) κ.ord.ToType
    (Cardinal.mk_ord_toType κ) c
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hHmono
  have hbetween : ∀ {i₁ i₂ i₃ : κ.ord.ToType}, i₁ ∈ H → i₂ ∈ H → i₃ ∈ H →
      i₁ < i₂ → i₂ < i₃ →
      (kbLT (e i₁) (e i₂) ∧ kbLT (e i₂) (e i₃)) ∨
      (kbLT (e i₃) (e i₂) ∧ kbLT (e i₂) (e i₁)) := by
    intro i₁ i₂ i₃ h1 h2 h3 h12 h23
    have heval : ∀ {u v : κ.ord.ToType}, u ∈ H → v ∈ H → u < v →
        (if kbLT (e u) (e v) then (0 : Fin 2) else 1) = col := fun {u v} hu hv huv ↦ by
      obtain ⟨hmin, hmax⟩ := pair_min_max huv
      have hc := hcol ⟨{u, v}, Finset.card_pair huv.ne⟩ fun z hz ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      simpa [c, hmin, hmax] using hc
    have he1 := heval h1 h2 h12; have he2 := heval h2 h3 h23
    fin_cases col
    · exact Or.inl ⟨by by_contra h; simp [h] at he1, by by_contra h; simp [h] at he2⟩
    · refine Or.inr ⟨(hkb_total (e i₂) (e i₃) (e.injective.ne h23.ne)).resolve_left
        fun h ↦ by simp [h] at he2,
        (hkb_total (e i₁) (e i₂) (e.injective.ne h12.ne)).resolve_left
        fun h ↦ by simp [h] at he1⟩
  let extSet (x : T) : Set κ.ord.ToType := {i ∈ H | x ≤ e i}
  have hex_large : ∀ α < κ.ord, ∃ x ∈ Order.treeLevel hTree α, #(extSet x) = κ := by
    intro α hα
    let low : Set κ.ord.ToType := {i ∈ H | Order.treeHeight hTree (e i) < α}
    have hlow_lt : #low < κ := by
      have hsub : e '' low ⊆ ⋃ β : α.ToType, Order.treeLevel hTree (toOrd β) := by
        rintro _ ⟨i, hi, rfl⟩
        exact Set.mem_iUnion.mpr ⟨mkOrd (Order.treeHeight hTree (e i)) hi.2, by simp⟩
      have hα_lt : #(α.ToType) < κ := by rw [Cardinal.mk_toType]; exact Cardinal.lt_ord.mp hα
      have hlt := (Cardinal.mk_iUnion_le_sum_mk).trans_lt
        (cardSum_lt_of_isRegular hinc.isRegular hα_lt fun β ↦ hlev (toOrd β)
          ((toOrd_lt β).trans hα))
      rw [← Cardinal.mk_image_eq e.injective]
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt hlt
    have hhigh_cov : H \ low ⊆ ⋃ x ∈ Order.treeLevel hTree α, extSet x := fun i ⟨hiH, hnotLow⟩ ↦ by
      have hge : α ≤ Order.treeHeight hTree (e i) := by
        by_contra hlt; exact hnotLow ⟨hiH, not_le.mp hlt⟩
      rcases eq_or_lt_of_le hge with hEq | hlt
      · exact Set.mem_biUnion hEq.symm ⟨hiH, le_rfl⟩
      · obtain ⟨x, hxi, hx⟩ := hTree.exists_lt_treeHeight_eq hlt
        exact Set.mem_biUnion hx ⟨hiH, hxi.le⟩
    by_contra! hnot
    have hlt_all : ∀ x : Order.treeLevel hTree α, #(extSet x.1) < κ := fun x ↦
      lt_of_le_of_ne ((Cardinal.mk_le_mk_of_subset (s := extSet x.1) (t := H)
        fun _ hi ↦ hi.1).trans_eq hHcard) (hnot x.1 x.2)
    have hsum : #(⋃ x ∈ Order.treeLevel hTree α, extSet x) < κ := by
      refine (Cardinal.mk_biUnion_le _ _).trans_lt ?_
      exact Cardinal.mul_lt_of_lt hinc.aleph0_lt.le (hlev α hα)
        (iSup_lt_of_isRegular hinc.isRegular (hlev α hα) hlt_all)
    have hH_le : κ ≤ #(H \ low : Set κ.ord.ToType) + #low := by
      have hsub : H ⊆ (H \ low) ∪ low := fun i hi ↦
        (em (i ∈ low)).elim Or.inr fun hn ↦ Or.inl ⟨hi, hn⟩
      exact (hHcard.symm.trans_le
        (Cardinal.mk_le_mk_of_subset hsub)).trans (Cardinal.mk_union_le _ _)
    exact not_lt_of_ge hH_le (Cardinal.add_lt_of_lt hinc.aleph0_lt.le
      ((Cardinal.mk_le_mk_of_subset hhigh_cov).trans_lt hsum) hlow_lt)
  have huniq : ∀ {α : Ordinal.{u}} {x₁ x₂ : T},
      x₁ ∈ Order.treeLevel hTree α → x₂ ∈ Order.treeLevel hTree α →
      #(extSet x₁) = κ → #(extSet x₂) = κ → x₁ = x₂ := by
    intro α x₁ x₂ hx₁ hx₂ h1 h2
    by_contra hne
    obtain ⟨i₁, hi₁⟩ := set_nonempty_of_mk_eq hinc.aleph0_lt h1
    have hgt : ∀ {x : T} (j : κ.ord.ToType), #(extSet x) = κ → ∃ k ∈ extSet x, j < k := by
      intro x j hx
      have hne' : (extSet x \ Set.Iic j).Nonempty := by
        by_contra! hemp
        have hle : κ ≤ #(Set.Iic j) :=
          hx.symm.trans_le (Cardinal.mk_le_mk_of_subset (Set.sdiff_eq_empty.mp hemp))
        exact not_lt_of_ge hle (mk_Iic_ord_toType_lt hinc.aleph0_lt.le j)
      obtain ⟨k, hk1, hk2⟩ := hne'
      exact ⟨k, hk1, lt_of_not_ge hk2⟩
    obtain ⟨i₂, hi₂, h12⟩ := hgt i₁ h2
    obtain ⟨i₃, hi₃, h23⟩ := hgt i₂ h1
    have hx₁_le_e2 : x₁ ≤ e i₂ := by
      rcases hbetween hi₁.1 hi₂.1 hi₃.1 h12 h23 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hkb_convex hi₁.2 hi₃.2 ha hb
      · exact hkb_convex hi₃.2 hi₁.2 ha hb
    rcases hTree.comparable_of_le_common hx₁_le_e2 hi₂.2 with hle | hle
    · rcases eq_or_lt_of_le hle with hEq | hlt
      · exact hne hEq
      · exact (hTree.treeHeight_lt_of_lt hlt).ne (hx₁.trans hx₂.symm)
    · rcases eq_or_lt_of_le hle with hEq | hlt
      · exact hne hEq.symm
      · exact (hTree.treeHeight_lt_of_lt hlt).ne (hx₂.trans hx₁.symm)
  let b : Set T := {x : T | #(extSet x) = κ}
  refine ⟨b, ?_, fun α hα ↦ let ⟨x, hxlev, hxcard⟩ := hex_large α hα; ⟨x, hxcard, hxlev⟩⟩
  intro x hx y hy _
  rcases le_total (Order.treeHeight hTree x) (Order.treeHeight hTree y) with hxy | hyx
  · rcases eq_or_lt_of_le hxy with hEq | hlt
    · exact Or.inl (huniq rfl hEq.symm hx hy).le
    · obtain ⟨a, hay, ha⟩ := hTree.exists_lt_treeHeight_eq hlt
      have ha_large : #(extSet a) = κ :=
        le_antisymm ((Cardinal.mk_le_mk_of_subset (s := extSet a) (t := H)
          fun _ hi ↦ hi.1).trans_eq hHcard)
          (hy.symm.trans_le (Cardinal.mk_le_mk_of_subset (s := extSet y) (t := extSet a)
            fun _ hi ↦ ⟨hi.1, hay.le.trans hi.2⟩))
      exact Or.inl ((huniq rfl ha hx ha_large).symm ▸ hay.le)
  · rcases eq_or_lt_of_le hyx with hEq | hlt
    · exact Or.inr (huniq hEq.symm rfl hx hy).symm.le
    · obtain ⟨a, hax, ha⟩ := hTree.exists_lt_treeHeight_eq hlt
      have ha_large : #(extSet a) = κ :=
        le_antisymm ((Cardinal.mk_le_mk_of_subset (s := extSet a) (t := H)
          fun _ hi ↦ hi.1).trans_eq hHcard)
          (hx.symm.trans_le (Cardinal.mk_le_mk_of_subset (s := extSet x) (t := extSet a)
            fun _ hi ↦ ⟨hi.1, hax.le.trans hi.2⟩))
      exact Or.inr ((huniq rfl ha hy ha_large).symm ▸ hax.le)

/-- **Kanamori Theorem 7.8 ((i) $\implies$ (iii))**: Every uncountable cardinal $\kappa$
satisfying $\kappa \to (\kappa)^2_2$ is weakly compact (strongly inaccessible with the tree
property). -/
theorem isWeaklyCompact_of_partitionArrow_two {κ : Cardinal.{u}}
    (hω : ℵ₀ < κ) (hpart : PartitionArrow κ κ 2 2) : κ.IsWeaklyCompact := by
  have hreg := isRegular_of_partitionArrow_two hω hpart
  have hlim := isStrongLimit_of_partitionArrow_two hω hreg hpart
  have hinc : κ.IsInaccessible := ⟨hω, hreg.le_cof_ord, hlim.isStrongPrelimit⟩
  exact isWeaklyCompact_iff_isStronglyInaccessible_and_hasTreeProperty.mpr
    ⟨isStronglyInaccessible_iff.mpr hinc, hasTreeProperty_of_partitionArrow_two hinc hpart⟩

/-- **Kanamori Theorem 7.8**: A cardinal $\kappa$ is weakly compact iff $\aleph_0 < \kappa$ and
$\kappa \to (\kappa)^2_2$. -/
theorem isWeaklyCompact_iff_partitionArrow_two {κ : Cardinal.{u}} :
    κ.IsWeaklyCompact ↔ ℵ₀ < κ ∧ PartitionArrow κ κ 2 2 :=
  ⟨fun h ↦ ⟨h.isInaccessible.aleph0_lt, IsWeaklyCompact.partitionArrow h (by omega)⟩,
   fun ⟨hω, hpart⟩ ↦ isWeaklyCompact_of_partitionArrow_two hω hpart⟩

/-- **Kanamori Theorem 7.8 (Full Equivalence)**: A cardinal $\kappa$ is weakly compact iff
$\aleph_0 < \kappa$ and $\kappa \to (\kappa)^n_\mu$ for all $1 \le n < \omega$ and
$0 < \mu < \kappa$. -/
theorem isWeaklyCompact_iff_forall_cardPartitionArrow {κ : Cardinal.{u}} :
    κ.IsWeaklyCompact ↔
      ℵ₀ < κ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (μ : Cardinal.{u}), 0 < μ → μ < κ →
        CardPartitionArrow κ κ n μ := by
  refine ⟨fun h ↦ ⟨h.isInaccessible.aleph0_lt, fun n hn μ _ hμκ ↦
    IsWeaklyCompact.cardPartitionArrow h hn hμκ⟩, fun ⟨hω, hall⟩ ↦ ?_⟩
  refine isWeaklyCompact_of_partitionArrow_two hω ?_
  rw [← cardPartitionArrow_natCast_iff]
  exact hall 2 (by omega) 2 (by norm_num)
    ((Cardinal.natCast_lt_aleph0 (n := 2)).trans hω)

/-- A cardinal $\kappa$ is uncountable and satisfies $\kappa \to (\kappa)^2_2$ if and only if it is
strongly inaccessible and has the tree property. -/
theorem partitionArrow_two_iff_isStronglyInaccessible_and_hasTreeProperty {κ : Cardinal.{u}} :
    (ℵ₀ < κ ∧ PartitionArrow κ κ 2 2) ↔ IsStronglyInaccessible κ ∧ HasTreeProperty κ :=
  isWeaklyCompact_iff_partitionArrow_two.symm.trans
    isWeaklyCompact_iff_isStronglyInaccessible_and_hasTreeProperty

end PaperLib.Cardinal
