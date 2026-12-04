module

public import PaperLib.Topology.BooleanSpace.OrbitHomeomorphism

import Mathlib.Order.OrderIsoNat

/-!
# Bounded P-Homeomorphism Uniqueness and Finite Classification

Global `P`-homeomorphism uniqueness theorems for bounded trim `PosetPartition`s on
second-countable Boolean spaces, proved under standard Lean axioms: global uniqueness for
bounded trim partitions with matching compact-closure lower sets and discrete minimal
cardinalities, and automatic boundedness when the compact-closure locus `L` or PO system `P` is
finite.

## Main declarations

Inside `TopologicalSpace.PosetPartition`:
- `IsTrim.exists_posetHomeomorph_of_bounded`: two bounded trim `P`-partitions on second-countable
  Boolean spaces with the same compact-closure lower set `L` and matching discrete minimal
  cardinalities admit a global `P`-homeomorphism.
- `IsTrim.exists_posetHomeomorph_of_finite_lower`, `IsTrim.exists_posetHomeomorph_of_finite`:
  automatic boundedness and global `P`-homeomorphism uniqueness when `L` or `P` is finite.
-/

public section

universe u v w

namespace TopologicalSpace.PosetPartition

open PaperLib (IsBooleanSpace)
open scoped PaperLib

section BoundedHomeomorphism

variable {W : Type u} {P : Type v} {Z : Type w}
  [TopologicalSpace W] [Order.PosetOrder P] [TopologicalSpace Z]

private lemma minElems_upperClosure_eq (L : Set P) :
    Order.PosetOrder.minElems (Order.PosetOrder.upperClosure L) = Order.PosetOrder.minElems L := by
  ext q
  simp only [Order.PosetOrder.mem_minElems, Order.PosetOrder.mem_upperClosure]
  refine ⟨fun ⟨⟨p, hpL, hpq⟩, hmin⟩ ↦ ?_, fun ⟨hqL, hmin⟩ ↦ ?_⟩
  · have hqp : p = q := hmin p (Order.PosetOrder.subset_upperClosure L hpL) hpq
    exact ⟨hqp ▸ hpL, fun r hrL hrq ↦ hmin r (Order.PosetOrder.subset_upperClosure L hrL) hrq⟩
  · refine ⟨⟨q, hqL, Order.PosetOrder.le_refl q⟩, fun r ⟨p, hpL, hpr⟩ hrq ↦ ?_⟩
    have hpq := Order.PosetOrder.le_trans hpr hrq
    have hp_eq := hmin p hpL hpq
    exact Order.PosetOrder.le_antisymm hrq (hp_eq ▸ hpr)

private lemma exists_compactOpen_core_of_isCompact_closure_partUnion
    [IsBooleanSpace W] {X : PosetPartition W P} (hX : X.IsTrim)
    {L : Set P} (hL : Order.PosetOrder.IsLowerSet L)
    (hbnd : IsCompact (closure (X.partUnion L))) :
    ∃ A : CompactOpens W,
      X.partUnion L ⊆ (A : Set W) ∧
      X.type (A : Set W) = Order.PosetOrder.upperClosure L := by
  classical
  have hcov : ∀ w ∈ closure (X.partUnion L), ∃ K : CompactOpens W, w ∈ K := fun w _ ↦
    let ⟨K, hwK, _⟩ := IsBooleanSpace.exists_compactOpens_subset isOpen_univ (Set.mem_univ w)
    ⟨K, hwK⟩
  choose U hwU using hcov
  obtain ⟨t, ht⟩ := hbnd.elim_finite_subcover
    (fun x : closure (X.partUnion L) ↦ (U x.1 x.2 : Set W))
    (fun x ↦ (U x.1 x.2).isOpen)
    (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hwU w hw⟩)
  let A₀ : CompactOpens W := t.sup fun x ↦ U x.1 x.2
  have hsubA₀ : X.partUnion L ⊆ (A₀ : Set W) := fun w hw ↦ by
    rw [CompactOpens.coe_finsetSup]; exact ht (subset_closure hw)
  obtain ⟨s₀, _, hs₀_sup, hs₀_trim, _, _⟩ := hX.isSemiTrim.exists_finset_trim_partition A₀
  let s := s₀.filter fun C ↦ ∃ p ∈ L, X.IsTrimSet p C
  let A : CompactOpens W := s.sup id
  have hsubA : X.partUnion L ⊆ (A : Set W) := fun w hw ↦ by
    obtain ⟨p, hpL, hwp⟩ := mem_partUnion.mp hw
    have hwA₀ : w ∈ (A₀ : Set W) := hsubA₀ hw
    rw [← hs₀_sup, CompactOpens.coe_finsetSup] at hwA₀
    obtain ⟨C, hCs₀, hwC⟩ := Set.mem_iUnion₂.mp hwA₀
    obtain ⟨q, _, hCq⟩ := hs₀_trim C hCs₀
    have hpC : p ∈ X.type (C : Set W) := mem_type.mpr ⟨w, hwC, hwp⟩
    rw [(isTrimSet_iff.mp hCq).1, Order.PosetOrder.mem_upperClosure] at hpC
    obtain ⟨q', hq', hqp⟩ := hpC
    rw [Set.mem_singleton_iff] at hq'
    rw [hq'] at hqp
    have hqL : q ∈ L := hL hqp hpL
    change w ∈ (A : Set W)
    rw [CompactOpens.coe_finsetSup]
    exact Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCs₀, q, hqL, hCq⟩, hwC⟩
  refine ⟨A, hsubA, Set.Subset.antisymm ?_ ?_⟩
  · intro r hrA
    obtain ⟨w, hwA, hwr⟩ := mem_type.mp hrA
    change w ∈ (A : Set W) at hwA
    rw [CompactOpens.coe_finsetSup] at hwA
    obtain ⟨C, hCs, hwC⟩ := Set.mem_iUnion₂.mp hwA
    obtain ⟨p, hpL, hCp⟩ := (Finset.mem_filter.mp hCs).2
    have hrC : r ∈ X.type (C : Set W) := mem_type.mpr ⟨w, hwC, hwr⟩
    rw [(isTrimSet_iff.mp hCp).1, Order.PosetOrder.mem_upperClosure] at hrC
    obtain ⟨p', hp', hpr⟩ := hrC
    rw [Set.mem_singleton_iff] at hp'
    rw [hp'] at hpr
    exact ⟨p, hpL, hpr⟩
  · rintro r ⟨p, hpL, hpr⟩
    obtain ⟨w, hwp⟩ := X.nonempty' p
    have hpA : p ∈ X.type (A : Set W) :=
      mem_type.mpr ⟨w, hsubA (mem_partUnion.mpr ⟨p, hpL, hwp⟩), hwp⟩
    exact Order.PosetOrder.isUpperSet_iff.mp (X.isUpperSet_type A.isOpen) hpr hpA

private lemma trimSet_split_finset_list [IsBooleanSpace W]
    {X : PosetPartition W P} (hX : X.IsTrim) (p : P) (A : CompactOpens W) (hA : X.IsTrimSet p A)
    (L : List P) (hL : ∀ q ∈ L, p < q) :
    ∃ pieces : List (P × CompactOpens W),
      (∀ x ∈ pieces, X.IsTrimSet x.1 x.2) ∧
      (pieces.map Prod.snd).Pairwise Disjoint ∧
      (⋃ x ∈ pieces, (x.2 : Set W)) = (A : Set W) ∧
      p ∈ pieces.map Prod.fst ∧
      ∀ q ∈ L, q ∈ pieces.map Prod.fst := by
  induction L generalizing A with
  | nil =>
    refine ⟨[(p, A)], fun _ h ↦ (List.mem_singleton.mp h) ▸ hA,
      List.pairwise_singleton _ _, by simp, List.mem_singleton.mpr rfl, fun _ h ↦ by simp at h⟩
  | cons q L' ih =>
    have hpq : p < q := hL q List.mem_cons_self
    obtain ⟨B, hBA, hBq, hRem⟩ := hX.exists_trimSet_le_and_sdiff hA hpq
    obtain ⟨pieces', htr', hdisj', hcov', hp', hmem'⟩ :=
      ih (A \ B) hRem fun r hr ↦ hL r (List.mem_cons_of_mem q hr)
    refine ⟨(q, B) :: pieces', fun x hx ↦ ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hBq
      · exact htr' x hx'
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun C hC ↦ ?_, hdisj'⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hC
      have hy_sub : (y.2 : Set W) ⊆ ((A \ B : CompactOpens W) : Set W) := by
        intro w hw; rw [← hcov']; exact Set.mem_iUnion₂.mpr ⟨y, hy, hw⟩
      rw [disjoint_iff]; ext w
      simp only [CompactOpens.coe_inf, CompactOpens.coe_bot, Set.mem_inter_iff,
        Set.mem_empty_iff_false, iff_false]
      exact fun ⟨hwB, hwY⟩ ↦ (hy_sub hwY).2 hwB
    · simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, hcov']
      ext w; simp only [Set.mem_union, CompactOpens.coe_sdiff, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hwB ↦ hBA hwB) And.left,
        fun hwA ↦ (em (w ∈ (B : Set W))).elim Or.inl fun hn ↦ Or.inr ⟨hwA, hn⟩⟩
    · exact List.mem_cons_of_mem _ hp'
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem' r hr')

private lemma isLowerSet_compact_closure_part {X : PosetPartition W P} {L : Set P}
    (hLX : ∀ p : P, IsCompact (closure (X.part p)) ↔ p ∈ L) :
    Order.PosetOrder.IsLowerSet L := by
  intro q p hqp hpL
  have hsub : closure (X.part q) ⊆ closure (X.part p) :=
    closure_minimal (X.part_subset_closure_part_iff.mpr hqp) isClosed_closure
  exact (hLX q).mp (((hLX p).mpr hpL).of_isClosed_subset isClosed_closure hsub)

private lemma exists_infinite_trim_cover_compl
    [IsBooleanSpace W] [SecondCountableTopology W]
    {X : PosetPartition W P} (hX : X.IsTrim)
    {A : CompactOpens W} {L : Set P} (hsub : X.partUnion L ⊆ (A : Set W))
    (hLX : ∀ p : P, IsCompact (closure (X.part p)) ↔ p ∈ L)
    (hLne : Lᶜ.Nonempty) :
    ∃ (G : ℕ → CompactOpens W) (t : ℕ → P),
      (∀ i : ℕ, X.IsTrimSet (t i) (G i)) ∧
      (∀ i : ℕ, t i ∈ Lᶜ) ∧
      Pairwise (fun i j ↦ Disjoint (G i) (G j)) ∧
      (⋃ i : ℕ, (G i : Set W)) = (A : Set W)ᶜ ∧
      (∀ r ∈ Lᶜ, {i : ℕ | t i = r}.Infinite) := by
  classical
  have hPcnt : Countable P := hX.countable
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat P
  have _ : Countable (CompactOpens W) := _root_.IsBooleanSpace.instCountableCompactOpens W
  obtain ⟨K_enum, hK_surj⟩ := exists_surjective_nat (CompactOpens W)
  let D₀ : ℕ → CompactOpens W := fun n ↦
    (K_enum n \ A) \ ((Finset.range n).sup fun j ↦ K_enum j \ A)
  have hD₀_disj : Pairwise fun m n ↦ Disjoint (D₀ m) (D₀ n) := by
    intro m n hne
    have aux : ∀ a b : ℕ, a < b → Disjoint (D₀ a) (D₀ b) := fun a b hab ↦ by
      rw [disjoint_iff]; ext w
      simp only [CompactOpens.coe_inf, CompactOpens.coe_bot, Set.mem_inter_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hwa, hwb⟩
      have hwj : w ∈ (((Finset.range b).sup fun j ↦ K_enum j \ A : CompactOpens W) : Set W) := by
        rw [CompactOpens.coe_finsetSup]
        exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr hab, hwa.1⟩
      exact hwb.2 hwj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact aux m n hlt
    · exact (aux n m hlt).symm
  have hD₀_cov : (⋃ n : ℕ, (D₀ n : Set W)) = (A : Set W)ᶜ := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun n w hw ↦ hw.1.2) fun w hwA ↦ ?_
    obtain ⟨B, hwB, _⟩ :=
      IsBooleanSpace.exists_compactOpens_subset A.isCompact.isClosed.isOpen_compl hwA
    have hex : ∃ n : ℕ, w ∈ (K_enum n \ A : CompactOpens W) := by
      obtain ⟨n, rfl⟩ := hK_surj B; exact ⟨n, hwB, hwA⟩
    let n := Nat.find hex
    refine Set.mem_iUnion.mpr ⟨n, Nat.find_spec hex, ?_⟩
    rw [CompactOpens.coe_finsetSup]
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
    exact fun j hjn hjw ↦ Nat.find_min hex hjn hjw
  have hD₀_ref : ∀ n : ℕ, ∃ s : Finset (CompactOpens W),
      (s : Set (CompactOpens W)).Pairwise Disjoint ∧
      s.sup id = D₀ n ∧
      ∀ C ∈ s, ∃ p : P, X.IsTrimSet p C := fun n ↦ by
    obtain ⟨s, hs_disj, hs_sup, hs_tr, _, _⟩ := hX.isSemiTrim.exists_finset_trim_partition (D₀ n)
    exact ⟨s, hs_disj, hs_sup, fun C hC ↦ let ⟨p, _, hCp⟩ := hs_tr C hC; ⟨p, hCp⟩⟩
  choose s_ref hs_disj hs_sup hs_tr using hD₀_ref
  let I₀ := Σ n : ℕ, ↥(s_ref n)
  let C₀ : I₀ → CompactOpens W := fun i ↦ i.2.1
  let p₀ : I₀ → P := fun i ↦ Classical.choose (hs_tr i.1 i.2.1 i.2.2)
  have hC₀_trim : ∀ i : I₀, X.IsTrimSet (p₀ i) (C₀ i) :=
    fun i ↦ Classical.choose_spec (hs_tr i.1 i.2.1 i.2.2)
  have hC₀_sub : ∀ i : I₀, C₀ i ≤ D₀ i.1 := fun i ↦
    (hs_sup i.1) ▸ Finset.le_sup (f := id) i.2.2
  have hp₀_not_L : ∀ i : I₀, p₀ i ∉ L := fun i hpL ↦ by
    obtain ⟨w, hwC, hwp⟩ := (hC₀_trim i).nonempty_inter_part
    have hwA : w ∈ (A : Set W) := hsub (mem_partUnion.mpr ⟨p₀ i, hpL, hwp⟩)
    exact (hC₀_sub i hwC).1.2 hwA
  have hC₀_disj : Pairwise fun i j : I₀ ↦ Disjoint (C₀ i) (C₀ j) := fun i j hne ↦ by
    by_cases hn : i.1 = j.1
    · rcases i with ⟨n₁, x₁⟩; rcases j with ⟨n₂, x₂⟩
      dsimp only at hn; subst hn
      have hxne : x₁.1 ≠ x₂.1 := fun h ↦ hne (Sigma.ext rfl (heq_of_eq (Subtype.ext h)))
      exact hs_disj n₁ x₁.2 x₂.2 hxne
    · exact (hD₀_disj hn).mono (hC₀_sub i) (hC₀_sub j)
  have hC₀_cov : (⋃ i : I₀, (C₀ i : Set W)) = (A : Set W)ᶜ := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun i w hw ↦ (hC₀_sub i hw).1.2) fun w hwA ↦ ?_
    obtain ⟨n, hwn⟩ := Set.mem_iUnion.mp (hD₀_cov ▸ hwA)
    rw [← hs_sup n, CompactOpens.coe_finsetSup] at hwn
    obtain ⟨C, hCs, hwC⟩ := Set.mem_iUnion₂.mp hwn
    exact Set.mem_iUnion.mpr ⟨⟨n, ⟨C, hCs⟩⟩, hwC⟩
  have hI₀_inf : Infinite I₀ := by
    refine not_finite_iff_infinite.mp fun _ ↦ ?_
    have hAc_comp : IsCompact ((A : Set W)ᶜ) := by
      rw [← hC₀_cov]; exact isCompact_iUnion fun i ↦ (C₀ i).isCompact
    have hW_comp : IsCompact (Set.univ : Set W) := by
      have huniv : (Set.univ : Set W) = (A : Set W) ∪ (A : Set W)ᶜ := (Set.union_compl_self _).symm
      rw [huniv]; exact A.isCompact.union hAc_comp
    obtain ⟨r, hr⟩ := hLne
    exact hr ((hLX r).mp (hW_comp.of_isClosed_subset isClosed_closure (Set.subset_univ _)))
  obtain ⟨eI₀_emb, heI₀_emb⟩ := Countable.exists_injective_nat I₀
  have himg_inf : (Set.range eI₀_emb).Infinite := Set.infinite_range_of_injective heI₀_emb
  have _ : Infinite (Set.range eI₀_emb) := himg_inf.to_subtype
  let e_nat_img : ℕ ≃ ↥(Set.range eI₀_emb) :=
    (Nat.Subtype.orderIsoOfNat (Set.range eI₀_emb)).toEquiv
  let eI₀ : ℕ ≃ I₀ := e_nat_img.trans (Equiv.ofInjective eI₀_emb heI₀_emb).symm
  let C₁ : ℕ → CompactOpens W := C₀ ∘ eI₀
  let p₁ : ℕ → P := p₀ ∘ eI₀
  have hC₁_trim : ∀ m, X.IsTrimSet (p₁ m) (C₁ m) := fun m ↦ hC₀_trim (eI₀ m)
  have hp₁_not_L : ∀ m, p₁ m ∉ L := fun m ↦ hp₀_not_L (eI₀ m)
  have hC₁_disj : Pairwise fun m₁ m₂ ↦ Disjoint (C₁ m₁) (C₁ m₂) :=
    fun _ _ h ↦ hC₀_disj (eI₀.injective.ne h)
  have hC₁_cov : (⋃ m : ℕ, (C₁ m : Set W)) = (A : Set W)ᶜ := by
    rw [← hC₀_cov]; ext w; simp [C₁, eI₀.exists_congr_left]
  have hp₁_inf : ∀ r ∈ Lᶜ, {m : ℕ | Order.PosetOrder.le (p₁ m) r}.Infinite := by
    intro r hr hfin
    have hsub_r : X.part r ⊆ (A : Set W) ∪ ⋃ m ∈ hfin.toFinset, (C₁ m : Set W) := by
      intro w hwr
      by_cases hwA : w ∈ (A : Set W)
      · exact Or.inl hwA
      · have hwAc : w ∈ (A : Set W)ᶜ := hwA
        rw [← hC₁_cov] at hwAc
        obtain ⟨m, hwm⟩ := Set.mem_iUnion.mp hwAc
        have hr_type : r ∈ X.type (C₁ m : Set W) := mem_type.mpr ⟨w, hwm, hwr⟩
        rw [(isTrimSet_iff.mp (hC₁_trim m)).1, Order.PosetOrder.mem_upperClosure] at hr_type
        obtain ⟨_, rfl, hpmr⟩ := hr_type
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨m, hfin.mem_toFinset.mpr hpmr, hwm⟩)
    have hU_comp : IsCompact ((A : Set W) ∪ ⋃ m ∈ hfin.toFinset, (C₁ m : Set W)) :=
      A.isCompact.union (hfin.toFinset.isCompact_biUnion fun m _ ↦ (C₁ m).isCompact)
    have hcl_comp : IsCompact (closure (X.part r)) :=
      hU_comp.of_isClosed_subset isClosed_closure (closure_minimal hsub_r hU_comp.isClosed)
    exact hr ((hLX r).mp hcl_comp)
  have hfin_u : ∀ m : ℕ,
      {q : P | Order.PosetOrder.le (p₁ m) q ∧ q ≠ p₁ m ∧ k q ≤ k (p₁ m) + m}.Finite := fun m ↦
    ((Finset.range (k (p₁ m) + m + 1)).finite_toSet.preimage hk.injOn).subset
      fun q ⟨_, _, hkb⟩ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hkb))
  let upper_list : ℕ → List P := fun m ↦ (hfin_u m).toFinset.toList
  have hupper_spec : ∀ (m : ℕ) (q : P),
      q ∈ upper_list m ↔ Order.PosetOrder.le (p₁ m) q ∧ q ≠ p₁ m ∧ k q ≤ k (p₁ m) + m := by
    intro m q
    simp [upper_list]
  have hsplit_m : ∀ m : ℕ, ∃ pieces : List (P × CompactOpens W),
      (∀ x ∈ pieces, X.IsTrimSet x.1 x.2) ∧
      (pieces.map Prod.snd).Pairwise Disjoint ∧
      (⋃ x ∈ pieces, (x.2 : Set W)) = (C₁ m : Set W) ∧
      p₁ m ∈ pieces.map Prod.fst ∧
      ∀ q ∈ upper_list m, q ∈ pieces.map Prod.fst := fun m ↦
    trimSet_split_finset_list hX (p₁ m) (C₁ m) (hC₁_trim m) (upper_list m) fun q hq ↦ by
      obtain ⟨hle, hne, _⟩ := (hupper_spec m q).mp hq
      exact hle.elim id fun h ↦ (hne h.symm).elim
  choose pieces hp_tr hp_disj hp_cov hp_base hp_upper using hsplit_m
  let I := Σ m : ℕ, Fin (pieces m).length
  have hI_cnt : Countable I := inferInstance
  have hI_inf : Infinite I := by
    have hinj : Function.Injective fun m : ℕ ↦
        (⟨m, ⟨0, by rcases List.mem_map.mp (hp_base m) with ⟨_, hx, _⟩
                    exact List.length_pos_of_mem hx⟩⟩ : I) :=
      fun _ _ h ↦ congrArg Sigma.fst h
    exact Infinite.of_injective _ hinj
  obtain ⟨eI_emb, heI_emb⟩ := Countable.exists_injective_nat I
  have hI_img_inf : (Set.range eI_emb).Infinite := Set.infinite_range_of_injective heI_emb
  let _ : Infinite (Set.range eI_emb) := hI_img_inf.to_subtype
  let e_nat_I : ℕ ≃ ↥(Set.range eI_emb) :=
    (Nat.Subtype.orderIsoOfNat (Set.range eI_emb)).toEquiv
  let eI : ℕ ≃ I := e_nat_I.trans (Equiv.ofInjective eI_emb heI_emb).symm
  let G : ℕ → CompactOpens W := fun i ↦ ((pieces (eI i).1)[(eI i).2]).2
  let t : ℕ → P := fun i ↦ ((pieces (eI i).1)[(eI i).2]).1
  have hG_le : ∀ i : ℕ, G i ≤ C₁ (eI i).1 := fun i w hw ↦ by
    change w ∈ (C₁ (eI i).1 : Set W)
    rw [← hp_cov (eI i).1]
    exact Set.mem_iUnion₂.mpr ⟨_, List.getElem_mem (eI i).2.2, hw⟩
  refine ⟨G, t, fun i ↦ hp_tr (eI i).1 _ (List.getElem_mem (eI i).2.2), ?_, ?_, ?_, ?_⟩
  · intro i htL
    have hgt : t i ∈ X.type (C₁ (eI i).1 : Set W) :=
      X.type_mono (hG_le i)
        (mem_type.mpr (hp_tr (eI i).1 _ (List.getElem_mem (eI i).2.2)).nonempty_inter_part)
    rw [(isTrimSet_iff.mp (hC₁_trim (eI i).1)).1, Order.PosetOrder.mem_upperClosure] at hgt
    obtain ⟨_, rfl, hle⟩ := hgt
    exact hp₁_not_L (eI i).1 (isLowerSet_compact_closure_part hLX hle htL)
  · intro i j hij
    by_cases hm : (eI i).1 = (eI j).1
    · have hne_idx : (eI i).2.1 ≠ (eI j).2.1 := fun heq ↦ hij <| eI.injective <| by
        have hsig : ∀ {x y : I}, x.1 = y.1 → x.2.1 = y.2.1 → x = y := by
          rintro ⟨mi, ai⟩ ⟨mj, aj⟩ (rfl : mi = mj) (hval : ai.1 = aj.1)
          exact congrArg (Sigma.mk mi) (Fin.ext hval)
        exact hsig hm heq
      have hpw := List.pairwise_iff_getElem.mp (hp_disj (eI i).1)
      have hlt_or : (eI i).2.1 < (eI j).2.1 ∨ (eI j).2.1 < (eI i).2.1 := lt_or_gt_of_ne hne_idx
      rcases hlt_or with hlt | hlt
      · have h1 := hpw (eI i).2.1 (eI j).2.1 (by simp) (by simp [hm]) hlt
        simpa [G, hm] using h1
      · have h1 := hpw (eI j).2.1 (eI i).2.1 (by simp [hm]) (by simp) hlt
        simpa [G, hm] using h1.symm
    · exact (hC₁_disj hm).mono (hG_le i) (hG_le j)
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i w hw ↦ ?_) fun w hwA ↦ ?_
    · rw [← hC₁_cov]
      exact Set.mem_iUnion.mpr ⟨(eI i).1, hG_le i hw⟩
    · obtain ⟨m, hwm⟩ := Set.mem_iUnion.mp (hC₁_cov ▸ hwA)
      rw [← hp_cov m] at hwm
      obtain ⟨x, hxmem, hwx⟩ := Set.mem_iUnion₂.mp hwm
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hxmem
      refine Set.mem_iUnion.mpr ⟨eI.symm ⟨m, ⟨a, ha⟩⟩, ?_⟩
      change w ∈ (((pieces (eI (eI.symm ⟨m, ⟨a, ha⟩⟩)).1)[
        (eI (eI.symm ⟨m, ⟨a, ha⟩⟩)).2]).2 : Set W)
      have hfn : ∀ z : I, z = ⟨m, ⟨a, ha⟩⟩ → ((pieces z.1)[z.2]).2 = (pieces m)[a].2 := by
        rintro _ rfl; rfl
      rw [hfn _ (eI.apply_symm_apply _)]
      exact hwx
  · intro r hr
    let S : Set ℕ := {m : ℕ | Order.PosetOrder.le (p₁ m) r} \ (Finset.range (k r) : Set ℕ)
    have hS_inf : S.Infinite := (hp₁_inf r hr).sdiff (Finset.range (k r)).finite_toSet
    have hr_mem : ∀ m : ↥S, ∃ a : Fin (pieces m.1).length, ((pieces m.1)[a]).1 = r := by
      rintro ⟨m, hle, hnot⟩
      have hkr : k r ≤ m := not_lt.mp (by simpa using hnot)
      have hrm : r ∈ (pieces m).map Prod.fst := by
        by_cases heq : r = p₁ m
        · exact heq ▸ hp_base m
        · exact hp_upper m r ((hupper_spec m r).mpr
            ⟨hle, heq, hkr.trans (Nat.le_add_left m (k (p₁ m)))⟩)
      obtain ⟨x, hxmem, hxr⟩ := List.mem_map.mp hrm
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hxmem
      exact ⟨⟨a, ha⟩, hxr⟩
    choose a ha using hr_mem
    let φ : ↥S → ℕ := fun m ↦ eI.symm ⟨m.1, a m⟩
    have hφ_inj : Function.Injective φ := fun m₁ m₂ heq ↦ by
      have hsig : (⟨m₁.1, a m₁⟩ : I) = ⟨m₂.1, a m₂⟩ := eI.symm.injective heq
      exact Subtype.ext (congrArg Sigma.fst hsig)
    let _ : Infinite ↥S := hS_inf.to_subtype
    refine (Set.infinite_range_of_injective hφ_inj).mono ?_
    rintro _ ⟨m, rfl⟩
    change ((pieces (eI (φ m)).1)[(eI (φ m)).2]).1 = r
    have hfn : ∀ z : I, z = ⟨m.1, a m⟩ → ((pieces z.1)[z.2]).1 = r := by
      rintro _ rfl; exact ha m
    exact hfn _ (eI.apply_symm_apply _)

private lemma equiv_of_infinite_fibers {P : Type*} (S : Set P) (f g : ℕ → P)
    (hfS : ∀ i, f i ∈ S) (hgS : ∀ j, g j ∈ S)
    (hf_inf : ∀ r ∈ S, {i : ℕ | f i = r}.Infinite)
    (hg_inf : ∀ r ∈ S, {j : ℕ | g j = r}.Infinite) :
    ∃ σ : ℕ ≃ ℕ, ∀ i : ℕ, g (σ i) = f i := by
  classical
  let e₁ : ℕ ≃ Σ r : ↥S, ↥{i : ℕ | f i = r.1} :=
    { toFun := fun i ↦ ⟨⟨f i, hfS i⟩, ⟨i, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨rv, hrv⟩, i, hi⟩ ↦ by
        change f i = rv at hi
        subst rv
        rfl }
  let e₂ : ℕ ≃ Σ r : ↥S, ↥{j : ℕ | g j = r.1} :=
    { toFun := fun j ↦ ⟨⟨g j, hgS j⟩, ⟨j, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨rv, hrv⟩, j, hj⟩ ↦ by
        change g j = rv at hj
        subst rv
        rfl }
  let fibEq : ∀ r : ↥S, ↥{i : ℕ | f i = r.1} ≃ ↥{j : ℕ | g j = r.1} := fun r ↦
    let _ : Infinite {i : ℕ | f i = r.1} := (hf_inf r.1 r.2).to_subtype
    let _ : Infinite {j : ℕ | g j = r.1} := (hg_inf r.1 r.2).to_subtype
    (Nat.Subtype.orderIsoOfNat {i : ℕ | f i = r.1}).toEquiv.symm.trans
      (Nat.Subtype.orderIsoOfNat {j : ℕ | g j = r.1}).toEquiv
  let σ : ℕ ≃ ℕ := e₁.trans ((Equiv.sigmaCongrRight fibEq).trans e₂.symm)
  refine ⟨σ, fun i ↦ ?_⟩
  change g (e₂.symm ⟨⟨f i, hfS i⟩, fibEq ⟨f i, hfS i⟩ ⟨i, rfl⟩⟩) = f i
  exact (fibEq ⟨f i, hfS i⟩ ⟨i, rfl⟩).2

private def sigmaCongrRightHomeomorph {ι : Type*} {X : ι → Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (φ : ∀ i, X i ≃ₜ Y i) : (Σ i, X i) ≃ₜ (Σ i, Y i) where
  toEquiv := Equiv.sigmaCongrRight fun i ↦ (φ i).toEquiv
  continuous_toFun := continuous_sigma fun i ↦ continuous_sigmaMk.comp (φ i).continuous
  continuous_invFun := continuous_sigma fun i ↦ continuous_sigmaMk.comp (φ i).symm.continuous

private lemma compactOpens_disjoint_coe_of_disjoint {S : Type*} [TopologicalSpace S] [T2Space S]
    {A B : CompactOpens S} (h : Disjoint A B) : Disjoint (A : Set S) (B : Set S) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  have hbot : A ⊓ B = ⊥ := disjoint_iff.mp h
  simpa using congrArg (fun K : CompactOpens S ↦ (K : Set S)) hbot

private lemma closure_support_eq_univ_of_hasTrimBasis {S : Type*} {Q : Type*}
    [TopologicalSpace S] [Order.PosetOrder Q] (R : PosetPartition S Q) (hR : R.HasTrimBasis) :
    closure R.support = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun O hOo hxO ↦
    let ⟨q, _, _, hCO, hC⟩ := hasTrimBasis_iff.mp hR x O hOo hxO
    let ⟨y, hyC, hyq⟩ := hC.nonempty_inter_part
    ⟨y, hCO hyC, R.part_subset_support q hyq⟩

private lemma isCompact_closure_partUnion_of_finite {S : Type*} {Q : Type*}
    [TopologicalSpace S] [Order.PosetOrder Q] (R : PosetPartition S Q) {L : Set Q}
    (hLfin : L.Finite) (hRL : ∀ p ∈ L, IsCompact (closure (R.part p))) :
    IsCompact (closure (R.partUnion L)) := by
  have hcl : closure (R.partUnion L) = ⋃ p ∈ L, closure (R.part p) := by
    simpa [partUnion_def] using hLfin.closure_biUnion (fun p ↦ R.part p)
  rw [hcl]
  exact hLfin.isCompact_biUnion hRL

/-- Global `P`-homeomorphism uniqueness for bounded trim partitions: any two bounded trim
`P`-partitions `X` and `Y` on second-countable Boolean spaces `W` and `Z` sharing the same
compact-closure lower set `L` and matching discrete minimal part cardinalities admit a global
`P`-homeomorphism `e : W ≃ₜ Z`. -/
theorem IsTrim.exists_posetHomeomorph_of_bounded
    [IsBooleanSpace W] [SecondCountableTopology W]
    [IsBooleanSpace Z] [SecondCountableTopology Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsTrim) (hY : Y.IsTrim) (L : Set P)
    (hLX : ∀ p : P, IsCompact (closure (X.part p)) ↔ p ∈ L)
    (hLY : ∀ p : P, IsCompact (closure (Y.part p)) ↔ p ∈ L)
    (hbndX : IsCompact (closure (X.partUnion L)))
    (hbndY : IsCompact (closure (Y.partUnion L)))
    (hcard : ∀ p ∈ Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P,
      (X.part p).ncard = (Y.part p).ncard) :
    ∃ e : W ≃ₜ Z, X.IsPosetHomeomorph Y e := by
  classical
  have hL : Order.PosetOrder.IsLowerSet L := isLowerSet_compact_closure_part hLX
  obtain ⟨A, hAX, hAtype⟩ := exists_compactOpen_core_of_isCompact_closure_partUnion hX hL hbndX
  obtain ⟨B, hBY, hBtype⟩ := exists_compactOpen_core_of_isCompact_closure_partUnion hY hL hbndY
  have htype : X.type (A : Set W) = Y.type (B : Set Z) := hAtype.trans hBtype.symm
  have hcard_AB : ∀ p ∈ Order.PosetOrder.minElems (X.type (A : Set W)) ∩
      Order.PosetOrder.irreflexiveSet P,
      ((A : Set W) ∩ X.part p).ncard = ((B : Set Z) ∩ Y.part p).ncard := by
    intro p ⟨hpmin, hpirr⟩
    rw [hAtype, minElems_upperClosure_eq] at hpmin
    have hAp : (A : Set W) ∩ X.part p = X.part p := Set.inter_eq_right.mpr
      fun w hwp ↦ hAX (mem_partUnion.mpr ⟨p, hpmin.1, hwp⟩)
    have hBp : (B : Set Z) ∩ Y.part p = Y.part p := Set.inter_eq_right.mpr
      fun z hzp ↦ hBY (mem_partUnion.mpr ⟨p, hpmin.1, hzp⟩)
    rw [hAp, hBp]
    exact hcard p ⟨hpmin, hpirr⟩
  obtain ⟨φ_core, _, hpart_core, _⟩ :=
    IsTrim.exists_compactOpen_posetHomeomorph hX hY A B htype hcard_AB
  by_cases hLne : Lᶜ.Nonempty
  · obtain ⟨G, tX, hGtr, htXL, hGdisj, hGcov, htXinf⟩ :=
      exists_infinite_trim_cover_compl hX hAX hLX hLne
    obtain ⟨H, tY, hHtr, htYL, hHdisj, hHcov, htYinf⟩ :=
      exists_infinite_trim_cover_compl hY hBY hLY hLne
    obtain ⟨σ, hσ⟩ := equiv_of_infinite_fibers Lᶜ tX tY htXL htYL htXinf htYinf
    have hhom : ∀ i : ℕ, ∃ ψ : (G i : Set W) ≃ₜ (H (σ i) : Set Z),
        ∀ (w : (G i : Set W)) (p : P), (ψ w : Z) ∈ Y.part p ↔ (w : W) ∈ X.part p := fun i ↦ by
      obtain ⟨ψ, _, hpart⟩ := hX.exists_homeomorph_of_isTrimSet hY (hGtr i) (hσ i ▸ hHtr (σ i))
      exact ⟨ψ, hpart⟩
    choose ψ hψ_part using hhom
    let U : Option ℕ → Set W
      | none => (A : Set W)
      | some i => (G i : Set W)
    let V : Option ℕ → Set Z
      | none => (B : Set Z)
      | some i => (H (σ i) : Set Z)
    have hUo : ∀ o, IsOpen (U o)
      | none => A.isOpen
      | some i => (G i).isOpen
    have hVo : ∀ o, IsOpen (V o)
      | none => B.isOpen
      | some i => (H (σ i)).isOpen
    have hUdisj : Pairwise fun o₁ o₂ ↦ Disjoint (U o₁) (U o₂) := by
      rintro (⟨⟩ | i) (⟨⟩ | j) hne
      · exact (hne rfl).elim
      · exact Set.disjoint_right.mpr fun w hw hwA ↦ (hGcov ▸ Set.mem_iUnion.mpr ⟨j, hw⟩) hwA
      · exact Set.disjoint_left.mpr fun w hwG hwA ↦ (hGcov ▸ Set.mem_iUnion.mpr ⟨i, hwG⟩) hwA
      · exact compactOpens_disjoint_coe_of_disjoint (hGdisj (fun h ↦ hne (congrArg some h)))
    have hVdisj : Pairwise fun o₁ o₂ ↦ Disjoint (V o₁) (V o₂) := by
      rintro (⟨⟩ | i) (⟨⟩ | j) hne
      · exact (hne rfl).elim
      · exact Set.disjoint_right.mpr fun z hz hzB ↦ (hHcov ▸ Set.mem_iUnion.mpr ⟨σ j, hz⟩) hzB
      · exact Set.disjoint_left.mpr fun z hzH hzB ↦ (hHcov ▸ Set.mem_iUnion.mpr ⟨σ i, hzH⟩) hzB
      · exact compactOpens_disjoint_coe_of_disjoint
          (hHdisj (σ.injective.ne (fun h ↦ hne (congrArg some h))))
    have hUcov : (⋃ o, U o) = Set.univ := by
      ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hwA : w ∈ (A : Set W)
      · exact ⟨none, hwA⟩
      · have hwc : w ∈ (A : Set W)ᶜ := hwA
        rw [← hGcov] at hwc
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hwc
        exact ⟨some i, hi⟩
    have hVcov : (⋃ o, V o) = Set.univ := by
      ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hzB : z ∈ (B : Set Z)
      · exact ⟨none, hzB⟩
      · have hzc : z ∈ (B : Set Z)ᶜ := hzB
        rw [← hHcov] at hzc
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hzc
        exact ⟨some (σ.symm j), by dsimp [V]; simpa using hj⟩
    let φ_opt : ∀ o, U o ≃ₜ V o
      | none => φ_core
      | some i => ψ i
    let eU := openCoverHomeomorph U hUo hUdisj hUcov
    let eV := openCoverHomeomorph V hVo hVdisj hVcov
    let e : W ≃ₜ Z := eU.symm.trans ((sigmaCongrRightHomeomorph φ_opt).trans eV)
    have he_part : ∀ (w : W) (p : P), e w ∈ Y.part p ↔ w ∈ X.part p := by
      intro w p
      obtain ⟨o, hwo⟩ := Set.mem_iUnion.mp (hUcov.symm ▸ Set.mem_univ w)
      have hsymm : eU.symm w = ⟨o, ⟨w, hwo⟩⟩ :=
        eU.injective (by rw [eU.apply_symm_apply, openCoverHomeomorph_apply])
      have he_eq : e w = (φ_opt o ⟨w, hwo⟩).1 := by
        change eV (sigmaCongrRightHomeomorph φ_opt (eU.symm w)) = (φ_opt o ⟨w, hwo⟩).1
        rw [hsymm, openCoverHomeomorph_apply]
        rfl
      rw [he_eq]
      cases o with
      | none => exact hpart_core ⟨w, hwo⟩ p
      | some i => exact hψ_part i ⟨w, hwo⟩ p
    refine ⟨e, isPosetHomeomorph_iff.mpr fun p ↦ Set.ext fun z ↦ ?_⟩
    exact ⟨fun ⟨w, hwp, hwz⟩ ↦ hwz ▸ (he_part w p).mpr hwp,
      fun hzp ↦ ⟨e.symm z, (he_part (e.symm z) p).mp (by simpa using hzp), e.apply_symm_apply z⟩⟩
  · have hLuniv : L = Set.univ := Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hLne)
    have hA_univ : (A : Set W) = Set.univ := Set.eq_univ_of_univ_subset <| by
      calc (Set.univ : Set W)
          = closure X.support :=
            (closure_support_eq_univ_of_hasTrimBasis X (isTrim_iff.mp hX).1).symm
        _ ⊆ (A : Set W) := closure_minimal (by simpa [hLuniv] using hAX) A.isCompact.isClosed
    have hB_univ : (B : Set Z) = Set.univ := Set.eq_univ_of_univ_subset <| by
      calc (Set.univ : Set Z)
          = closure Y.support :=
            (closure_support_eq_univ_of_hasTrimBasis Y (isTrim_iff.mp hY).1).symm
        _ ⊆ (B : Set Z) := closure_minimal (by simpa [hLuniv] using hBY) B.isCompact.isClosed
    let eA : W ≃ₜ (A : Set W) :=
      { toFun := fun w ↦ ⟨w, hA_univ.symm ▸ trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_id.subtype_mk _
        continuous_invFun := continuous_subtype_val }
    let eB : (B : Set Z) ≃ₜ Z :=
      { toFun := Subtype.val
        invFun := fun z ↦ ⟨z, hB_univ.symm ▸ trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    let e : W ≃ₜ Z := eA.trans (φ_core.trans eB)
    have he_part : ∀ (w : W) (p : P), e w ∈ Y.part p ↔ w ∈ X.part p :=
      fun w p ↦ hpart_core (eA w) p
    refine ⟨e, isPosetHomeomorph_iff.mpr fun p ↦ Set.ext fun z ↦ ?_⟩
    exact ⟨fun ⟨w, hwp, hwz⟩ ↦ hwz ▸ (he_part w p).mpr hwp,
      fun hzp ↦ ⟨e.symm z, (he_part (e.symm z) p).mp (by simpa using hzp), e.apply_symm_apply z⟩⟩

/-- Finite compact-closure locus uniqueness: when the compact-closure lower set `L` is finite,
any two trim `P`-partitions with matching compact-closure sets and discrete minimal cardinalities
are automatically bounded and hence `P`-homeomorphic. -/
theorem IsTrim.exists_posetHomeomorph_of_finite_lower
    [IsBooleanSpace W] [SecondCountableTopology W]
    [IsBooleanSpace Z] [SecondCountableTopology Z]
    {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsTrim) (hY : Y.IsTrim) (L : Set P) (hLfin : L.Finite)
    (hLX : ∀ p : P, IsCompact (closure (X.part p)) ↔ p ∈ L)
    (hLY : ∀ p : P, IsCompact (closure (Y.part p)) ↔ p ∈ L)
    (hcard : ∀ p ∈ Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P,
      (X.part p).ncard = (Y.part p).ncard) :
    ∃ e : W ≃ₜ Z, X.IsPosetHomeomorph Y e :=
  hX.exists_posetHomeomorph_of_bounded hY L hLX hLY
    (isCompact_closure_partUnion_of_finite X hLfin fun p hp ↦ (hLX p).mpr hp)
    (isCompact_closure_partUnion_of_finite Y hLfin fun p hp ↦ (hLY p).mpr hp) hcard

/-- Finite PO-system uniqueness: when `P` is finite, any two trim `P`-partitions with the same
compact-closure locus `L` and matching discrete minimal cardinalities are `P`-homeomorphic. -/
theorem IsTrim.exists_posetHomeomorph_of_finite
    [IsBooleanSpace W] [SecondCountableTopology W]
    [IsBooleanSpace Z] [SecondCountableTopology Z]
    [Finite P] {X : PosetPartition W P} {Y : PosetPartition Z P}
    (hX : X.IsTrim) (hY : Y.IsTrim) (L : Set P)
    (hLX : ∀ p : P, IsCompact (closure (X.part p)) ↔ p ∈ L)
    (hLY : ∀ p : P, IsCompact (closure (Y.part p)) ↔ p ∈ L)
    (hcard : ∀ p ∈ Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P,
      (X.part p).ncard = (Y.part p).ncard) :
    ∃ e : W ≃ₜ Z, X.IsPosetHomeomorph Y e :=
  hX.exists_posetHomeomorph_of_finite_lower hY L (Set.toFinite L) hLX hLY hcard

end BoundedHomeomorphism

end TopologicalSpace.PosetPartition
