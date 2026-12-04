module

public import PaperLib.Topology.Connected.Continuum

import Mathlib.Topology.Separation.SeparatedNhds

/-!
# The Boundary Bumping Lemma and Sierpiński's Continuum Partition Theorem

This module proves the Boundary Bumping Lemma (Kuratowski–Janiszewski) for continua in Hausdorff
spaces, derives the existence of proper subcontinua avoiding a closed subset while meeting a
disjoint closed subset and its complement, and establishes Sierpiński's 1918 continuum partition
theorem: no continuum in a Hausdorff space can be covered by a countable pairwise disjoint family
of closed sets unless it is already contained in a single member of the family. All results are
proved under standard Lean axioms.

## Main results

- `PaperLib.TopologicalSpace.IsContinuum.connectedComponentIn_inter_closure_meets_frontier`,
  `PaperLib.TopologicalSpace.connectedComponentIn_closure_meets_frontier`: the Boundary Bumping
  Lemma for continua and compact connected Hausdorff spaces.
- `PaperLib.TopologicalSpace.IsContinuum.exists_isSubcontinuum_disjoint_of_isClosed`: existence of
  a subcontinuum avoiding a closed set `F₁` while meeting both `F₂` and `F₂ᶜ`.
- `PaperLib.TopologicalSpace.IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint`,
  `PaperLib.TopologicalSpace.exists_eq_univ_of_iUnion_isClosed_pairwise_disjoint`,
  `PaperLib.TopologicalSpace.exists_subset_Icc_of_iUnion_isClosed_pairwise_disjoint`,
  `PaperLib.TopologicalSpace.exists_eq_univ_unitInterval_of_iUnion_isClosed_pairwise_disjoint`:
  Sierpiński's 1918 theorem on countable closed partitions of continua, compact connected
  Hausdorff spaces, closed real intervals `[a, b]`, and `unitInterval`.
- `PaperLib.TopologicalSpace.IsContinuum.exists_eqOn_const_of_isClosed_preimage_singleton`,
  `PaperLib.TopologicalSpace.IsContinuum.exists_eqOn_const_of_continuousOn`,
  `PaperLib.TopologicalSpace.exists_eq_const_of_continuous`,
  `PaperLib.TopologicalSpace.exists_eqOn_Icc_const_of_continuousOn`: constancy of maps with closed
  fibers and continuous maps from continua to countable `T₁` spaces.
- `PaperLib.TopologicalSpace.connectedComponentIn_Icc_zero_one_meets_frontier`,
  `PaperLib.TopologicalSpace.exists_countable_partition_Icc_zero_one_not_subset`,
  `PaperLib.TopologicalSpace.exists_isClosed_partition_bool_not_univ`,
  `PaperLib.TopologicalSpace.exists_isClosed_partition_cofiniteTopology_nat_not_univ`: non-vacuity
  and sharpness theorems for closedness, connectedness, and the Hausdorff hypothesis.

## References

* Wacław Sierpiński, *Un théorème sur les continus*, Tôhoku Mathematical Journal **13** (1918),
  300–303.
* Kazimierz Kuratowski, *Topology*, Vol. II, Academic Press / PWN, 1968.
* Sam B. Nadler, *Continuum Theory: An Introduction*, Marcel Dekker, 1992.
* Ryszard Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics **6**, Heldermann
  Verlag, Berlin, 1989, ISBN 3-88538-006-4, MR1039321.

## Tags

continuum, boundary bumping, Sierpinski, closed partition
-/

public section

namespace PaperLib.TopologicalSpace

open Set
open _root_.TopologicalSpace (IsContinuum IsSubcontinuum isContinuum_univ isContinuum_Icc_real
  exists_isClopen_bipartition_of_saturated_isClosed)

section BoundaryBumping

variable {X : Type*} [TopologicalSpace X]

/-- **Boundary Bumping Lemma for continua**: if `K` is a continuum in a Hausdorff space `X`,
`U` is an open subset of `X` not containing `K`, and `x ∈ K ∩ U`, then the connected component
`connectedComponentIn (K ∩ closure U) x` is a subcontinuum of `K` that meets `frontier U`. -/
theorem IsContinuum.connectedComponentIn_inter_closure_meets_frontier [T2Space X]
    {K U : Set X} (hK : IsContinuum K) (hU : IsOpen U) (hnot : ¬ K ⊆ U)
    {x : X} (hx : x ∈ K ∩ U) :
    IsSubcontinuum (connectedComponentIn (K ∩ closure U) x) K ∧
      (connectedComponentIn (K ∩ closure U) x ∩ frontier U).Nonempty := by
  -- Step 1: Show that `connectedComponentIn (K ∩ closure U) x` is a subcontinuum of `K`.
  let S : Set X := K ∩ closure U
  have hS_compact : IsCompact S := hK.isCompact.inter_right isClosed_closure
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
  have hxS : x ∈ S := ⟨hx.1, subset_closure hx.2⟩
  let xS : S := ⟨x, hxS⟩
  let C₀ : Set S := connectedComponent xS
  have hC_eq : connectedComponentIn S x = Subtype.val '' C₀ := connectedComponentIn_eq_image hxS
  have hC_sub : connectedComponentIn S x ⊆ K :=
    (connectedComponentIn_subset S x).trans inter_subset_left
  have hC_compact : IsCompact (connectedComponentIn S x) := by
    rw [hC_eq]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hC_cont : IsContinuum (connectedComponentIn S x) :=
    ⟨⟨x, mem_connectedComponentIn hxS⟩, hC_compact,
      ⟨⟨x, mem_connectedComponentIn hxS⟩, isPreconnected_connectedComponentIn⟩⟩
  refine ⟨⟨hC_sub, hC_cont, hK⟩, ?_⟩
  -- Step 2: By contradiction, separate `C₀` and `S \ U` by a clopen bipartition in `S`.
  by_contra hfr
  let B₀ : Set S := ((Subtype.val : S → X) ⁻¹' U)ᶜ
  have hB₀_closed : IsClosed B₀ := (hU.preimage continuous_subtype_val).isClosed_compl
  have hC₀_disj : Disjoint C₀ B₀ := by
    rw [disjoint_left]
    intro y hyC hyB
    apply hfr
    refine ⟨y.1, hC_eq ▸ mem_image_of_mem Subtype.val hyC, ?_⟩
    rw [frontier, hU.interior_eq]
    exact ⟨y.2.2, hyB⟩
  obtain ⟨A, B, hA_clopen, _, hAB_disj, _, hC₀A, hB₀B⟩ :=
    exists_isClopen_bipartition_of_saturated_isClosed isClosed_connectedComponent hB₀_closed
      hC₀_disj fun _ hy ↦ by rw [connectedComponent_eq hy]
  have hA_disj_B₀ : Disjoint A B₀ := hAB_disj.mono_right hB₀B
  -- Step 3: Lift `A` to a disconnection of `K` in `X`, contradicting connectedness of `K`.
  let V : Set X := Subtype.val '' A
  have hV_closed : IsClosed V :=
    (hA_clopen.isClosed.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨O, hO_open, hOA⟩ := isOpen_induced_iff.mp hA_clopen.isOpen
  let W₁ : Set X := O ∩ U
  have hW₁_open : IsOpen W₁ := hO_open.inter hU
  have hV_sub_W₁ : V ⊆ W₁ := by
    rintro _ ⟨y, hyA, rfl⟩
    have hyO : y.1 ∈ O := (hOA.symm ▸ hyA : y ∈ (Subtype.val : S → X) ⁻¹' O)
    have hyU : y.1 ∈ U := by
      by_contra hyU'
      exact hA_disj_B₀.le_bot ⟨hyA, hyU'⟩
    exact ⟨hyO, hyU⟩
  have hKW₁_sub_V : K ∩ W₁ ⊆ V := by
    rintro z ⟨hzK, hzO, hzU⟩
    let zS : S := ⟨z, hzK, subset_closure hzU⟩
    have hzA : zS ∈ A := hOA ▸ hzO
    exact ⟨zS, hzA, rfl⟩
  have hK_cov : K ⊆ W₁ ∪ Vᶜ := fun z _ ↦ by
    by_cases hzV : z ∈ V
    · exact Or.inl (hV_sub_W₁ hzV)
    · exact Or.inr hzV
  have hKW₁_ne : (K ∩ W₁).Nonempty := by
    have hxV : x ∈ V := ⟨xS, hC₀A mem_connectedComponent, rfl⟩
    exact ⟨x, hx.1, hV_sub_W₁ hxV⟩
  have hKVc_ne : (K ∩ Vᶜ).Nonempty := by
    obtain ⟨z, hzK, hzU⟩ := not_subset.mp hnot
    exact ⟨z, hzK, fun hzV ↦ hzU (hV_sub_W₁ hzV).2⟩
  obtain ⟨z, hzK, hzW₁, hzVc⟩ :=
    hK.isPreconnected W₁ Vᶜ hW₁_open hV_closed.isOpen_compl hK_cov hKW₁_ne hKVc_ne
  exact hzVc (hKW₁_sub_V ⟨hzK, hzW₁⟩)

/-- **Boundary Bumping Lemma** in a compact connected Hausdorff space `X`: for any proper open
subset `U ≠ univ` and any `x ∈ U`, the connected component of `x` in `closure U` is a continuum
meeting `frontier U`. -/
theorem connectedComponentIn_closure_meets_frontier [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {U : Set X} (hU : IsOpen U) (hne : U ≠ univ) {x : X} (hx : x ∈ U) :
    IsContinuum (connectedComponentIn (closure U) x) ∧
      (connectedComponentIn (closure U) x ∩ frontier U).Nonempty := by
  have hnot : ¬ (univ : Set X) ⊆ U := fun h ↦ hne (univ_subset_iff.mp h)
  have h := IsContinuum.connectedComponentIn_inter_closure_meets_frontier isContinuum_univ
    hU hnot ⟨trivial, hx⟩
  rw [univ_inter] at h
  exact ⟨h.1.left, h.2⟩

/-- In a Hausdorff space `X`, if a continuum `K` meets two disjoint closed subsets `F₁` and `F₂`,
then `K` contains a subcontinuum `L` disjoint from `F₁` that meets both `F₂` and `F₂ᶜ`. -/
theorem IsContinuum.exists_isSubcontinuum_disjoint_of_isClosed [T2Space X]
    {K F₁ F₂ : Set X} (hK : IsContinuum K) (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂)
    (hdisj : Disjoint F₁ F₂) (hKF₁ : (K ∩ F₁).Nonempty) (hKF₂ : (K ∩ F₂).Nonempty) :
    ∃ L : Set X, IsSubcontinuum L K ∧ Disjoint L F₁ ∧ (L ∩ F₂).Nonempty ∧ (L ∩ F₂ᶜ).Nonempty := by
  have hK₁_compact : IsCompact (K ∩ F₁) := hK.isCompact.inter_right hF₁
  have hK₂_compact : IsCompact (K ∩ F₂) := hK.isCompact.inter_right hF₂
  have hsep : SeparatedNhds (K ∩ F₂) (K ∩ F₁) :=
    separatedNhds_iff_disjoint.mpr <| hK₂_compact.disjoint_nhdsSet_left.mpr fun x hx ↦
      (hK₁_compact.disjoint_nhdsSet_nhds fun hx' ↦ hdisj.le_bot ⟨hx'.2, hx.2⟩).symm
  obtain ⟨U, V, hU, hV, hK₂U, hK₁V, hUV⟩ := hsep
  have hUV_cl : Disjoint (closure U) V := hUV.closure_left hV
  have hnot : ¬ K ⊆ U := by
    obtain ⟨y, hyK, hyF₁⟩ := hKF₁
    exact fun hKU ↦ hUV.le_bot ⟨hKU hyK, hK₁V ⟨hyK, hyF₁⟩⟩
  obtain ⟨x, hxK, hxF₂⟩ := hKF₂
  have hxKU : x ∈ K ∩ U := ⟨hxK, hK₂U ⟨hxK, hxF₂⟩⟩
  obtain ⟨hL_sub, hL_fr⟩ :=
    IsContinuum.connectedComponentIn_inter_closure_meets_frontier hK hU hnot hxKU
  let L : Set X := connectedComponentIn (K ∩ closure U) x
  refine ⟨L, hL_sub, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    intro z hzL hzF₁
    have hzS : z ∈ K ∩ closure U := connectedComponentIn_subset (K ∩ closure U) x hzL
    exact hUV_cl.le_bot ⟨hzS.2, hK₁V ⟨hzS.1, hzF₁⟩⟩
  · exact ⟨x, mem_connectedComponentIn ⟨hxK, subset_closure hxKU.2⟩, hxF₂⟩
  · obtain ⟨z, hzL, hzFr⟩ := hL_fr
    rw [frontier, hU.interior_eq] at hzFr
    exact ⟨z, hzL, fun hzF₂ ↦ hzFr.2 (hK₂U ⟨hL_sub.subset hzL, hzF₂⟩)⟩

end BoundaryBumping

section Sierpinski

variable {X : Type*} [TopologicalSpace X]

/-- Helper proving Sierpiński's continuum partition theorem for a `ℕ`-indexed closed family. -/
private theorem isContinuum_exists_subset_of_iUnion_isClosed_pairwise_disjoint_nat [T2Space X]
    {K : Set X} (hK : IsContinuum K) {F : ℕ → Set X}
    (hclosed : ∀ n, IsClosed (F n)) (hdisj : Pairwise (Function.onFun Disjoint F))
    (hcov : K ⊆ ⋃ n, F n) : ∃ n, K ⊆ F n := by
  by_contra hnot
  push Not at hnot
  -- Step 1: Build an avoiding step preserving admissibility and disjointness from `F n`.
  let P : Set X → Prop := fun S ↦ IsSubcontinuum S K ∧ ∀ i, ¬ S ⊆ F i
  have hstep : ∀ (n : ℕ) (S : Set X), P S →
      ∃ S' : Set X, S' ⊆ S ∧ P S' ∧ Disjoint S' (F n) := by
    intro n S hPS
    by_cases hSFn : Disjoint S (F n)
    · exact ⟨S, Subset.rfl, hPS, hSFn⟩
    · have hSFn_ne : (S ∩ F n).Nonempty := not_disjoint_iff_nonempty_inter.mp hSFn
      obtain ⟨y, hyS, hyFn⟩ := not_subset.mp (hPS.2 n)
      obtain ⟨m, hyFm⟩ := mem_iUnion.mp (hcov (hPS.1.subset hyS))
      have hmn : n ≠ m := fun h ↦ hyFn (h ▸ hyFm)
      obtain ⟨L, hLS, hLFn, hLFm, hLFmc⟩ :=
        IsContinuum.exists_isSubcontinuum_disjoint_of_isClosed hPS.1.left
          (hclosed n) (hclosed m) (hdisj hmn) hSFn_ne ⟨y, hyS, hyFm⟩
      refine ⟨L, hLS.subset, ⟨hLS.trans hPS.1, fun i hLFi ↦ ?_⟩, hLFn⟩
      by_cases him : i = m
      · obtain ⟨z, hzL, hzFm⟩ := hLFmc
        exact hzFm (him ▸ hLFi hzL)
      · obtain ⟨z, hzL, hzFm⟩ := hLFm
        exact (hdisj him).le_bot ⟨hLFi hzL, hzFm⟩
  -- Step 2: Intersect the resulting nested sequence of subcontinua via Cantor's intersection.
  let seq : ℕ → {S : Set X // P S} :=
    Nat.rec ⟨K, hK.isSubcontinuum_self, hnot⟩ fun n cur ↦
      let h := hstep n cur.1 cur.2
      ⟨h.choose, h.choose_spec.2.1⟩
  have hanti : ∀ n, (seq (n + 1)).1 ⊆ (seq n).1 := fun n ↦
    (hstep n (seq n).1 (seq n).2).choose_spec.1
  have hdisj_seq : ∀ n, Disjoint (seq (n + 1)).1 (F n) := fun n ↦
    (hstep n (seq n).1 (seq n).2).choose_spec.2.2
  have hne : ∀ n, ((seq n).1).Nonempty := fun n ↦ (seq n).2.1.left.nonempty
  have hcl : ∀ n, IsClosed (seq n).1 := fun n ↦ (seq n).2.1.left.isClosed
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ (seq n).1) hanti hne hK.isCompact hcl
  have hx0 : x ∈ K := mem_iInter.mp hx 0
  obtain ⟨n, hxFn⟩ := mem_iUnion.mp (hcov hx0)
  exact (hdisj_seq n).le_bot ⟨mem_iInter.mp hx (n + 1), hxFn⟩

/-- **Sierpiński's continuum partition theorem** (1918): if a continuum `K` in a Hausdorff space
`X` is covered by a countable pairwise disjoint family `(F i)` of closed sets, then `K ⊆ F i`
for some index `i`. -/
theorem IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint [T2Space X]
    {ι : Type*} [Countable ι] {K : Set X} (hK : IsContinuum K) {F : ι → Set X}
    (hclosed : ∀ i, IsClosed (F i)) (hdisj : Pairwise (Function.onFun Disjoint F))
    (hcov : K ⊆ ⋃ i, F i) : ∃ i, K ⊆ F i := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let G : ℕ → Set X := fun n ↦ if h : ∃ i, e i = n then F h.choose else ∅
  have hG_eq : ∀ i : ι, G (e i) = F i := fun i ↦ by
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [G, dite_eq_left h]
    rw [he h.choose_spec]
  have hG_closed : ∀ n, IsClosed (G n) := fun n ↦ by
    by_cases h : ∃ i, e i = n
    · simp only [G, dite_eq_left h]
      exact hclosed h.choose
    · simp only [G, dite_eq_right h]
      exact isClosed_empty
  have hG_disj : Pairwise (Function.onFun Disjoint G) := fun m n hmn ↦ by
    by_cases hm : ∃ i, e i = m
    · by_cases hn : ∃ j, e j = n
      · simp only [Function.onFun, G, dite_eq_left hm, dite_eq_left hn]
        exact hdisj fun hij ↦
          hmn (hm.choose_spec.symm.trans ((congr_arg e hij).trans hn.choose_spec))
      · simp only [Function.onFun, G, dite_eq_right hn]
        exact disjoint_empty _
    · simp only [Function.onFun, G, dite_eq_right hm]
      exact empty_disjoint _
  have hG_cov : K ⊆ ⋃ n, G n := fun x hxK ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov hxK)
    exact mem_iUnion.mpr ⟨e i, hG_eq i ▸ hxi⟩
  obtain ⟨n, hKGn⟩ :=
    isContinuum_exists_subset_of_iUnion_isClosed_pairwise_disjoint_nat hK hG_closed hG_disj hG_cov
  by_cases hn : ∃ i, e i = n
  · refine ⟨hn.choose, ?_⟩
    simpa only [G, dite_eq_left hn] using hKGn
  · exfalso
    obtain ⟨x, hxK⟩ := hK.nonempty
    have : x ∈ (∅ : Set X) := by
      simpa only [G, dite_eq_right hn] using hKGn hxK
    exact this

/-- **Sierpiński's continuum partition theorem** on a compact connected Hausdorff space `X`:
any countable pairwise disjoint closed cover `(F i)` of `X` has some member equal to `univ`. -/
theorem exists_eq_univ_of_iUnion_isClosed_pairwise_disjoint
    [CompactSpace X] [ConnectedSpace X] [T2Space X] {ι : Type*} [Countable ι]
    {F : ι → Set X} (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise (Function.onFun Disjoint F)) (hcov : ⋃ i, F i = univ) :
    ∃ i, F i = univ := by
  obtain ⟨i, hi⟩ :=
    IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint isContinuum_univ
      hclosed hdisj hcov.symm.subset
  exact ⟨i, univ_subset_iff.mp hi⟩

/-- Specialization of Sierpiński's continuum partition theorem to a closed real interval
`Set.Icc a b` (`a ≤ b`). -/
theorem exists_subset_Icc_of_iUnion_isClosed_pairwise_disjoint {ι : Type*} [Countable ι]
    {a b : ℝ} (hab : a ≤ b) {F : ι → Set ℝ} (hclosed : ∀ i, IsClosed (F i))
    (hdisj : Pairwise (Function.onFun Disjoint F)) (hcov : Icc a b ⊆ ⋃ i, F i) :
    ∃ i, Icc a b ⊆ F i :=
  IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint (isContinuum_Icc_real hab)
    hclosed hdisj hcov

/-- Specialization of Sierpiński's continuum partition theorem to `unitInterval`. -/
theorem exists_eq_univ_unitInterval_of_iUnion_isClosed_pairwise_disjoint
    {ι : Type*} [Countable ι] {F : ι → Set unitInterval}
    (hclosed : ∀ i, IsClosed (F i)) (hdisj : Pairwise (Function.onFun Disjoint F))
    (hcov : ⋃ i, F i = univ) : ∃ i, F i = univ :=
  exists_eq_univ_of_iUnion_isClosed_pairwise_disjoint hclosed hdisj hcov

/-- Any function from a continuum `K` in a Hausdorff space to a countable type `Y` whose point
preimages are closed is constant on `K`. -/
theorem IsContinuum.exists_eqOn_const_of_isClosed_preimage_singleton [T2Space X]
    {Y : Type*} [Countable Y] {K : Set X} (hK : IsContinuum K) {f : X → Y}
    (hclosed : ∀ y, IsClosed (f ⁻¹' {y})) : ∃ c : Y, ∀ x ∈ K, f x = c := by
  have hdisj : Pairwise (Function.onFun Disjoint fun y : Y ↦ f ⁻¹' {y}) := fun y₁ y₂ hne ↦
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  have hcov : K ⊆ ⋃ y : Y, f ⁻¹' {y} := fun x _ ↦ mem_iUnion.mpr ⟨f x, rfl⟩
  obtain ⟨c, hc⟩ :=
    IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint hK hclosed hdisj hcov
  exact ⟨c, fun x hxK ↦ hc hxK⟩

/-- Every map continuous on a continuum `K` in a Hausdorff space into a countable `T₁` space is
constant on `K`. -/
theorem IsContinuum.exists_eqOn_const_of_continuousOn [T2Space X]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [Countable Y]
    {K : Set X} (hK : IsContinuum K) {f : X → Y} (hf : ContinuousOn f K) :
    ∃ c : Y, ∀ x ∈ K, f x = c := by
  have hclosed : ∀ y : Y, IsClosed (K ∩ f ⁻¹' {y}) := fun y ↦
    hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have hdisj : Pairwise (Function.onFun Disjoint fun y : Y ↦ K ∩ f ⁻¹' {y}) := fun y₁ y₂ hne ↦
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.2.symm.trans hx₂.2)
  have hcov : K ⊆ ⋃ y : Y, K ∩ f ⁻¹' {y} := fun x hxK ↦ mem_iUnion.mpr ⟨f x, hxK, rfl⟩
  obtain ⟨c, hc⟩ :=
    IsContinuum.exists_subset_of_iUnion_isClosed_pairwise_disjoint hK hclosed hdisj hcov
  exact ⟨c, fun x hxK ↦ (hc hxK).2⟩

/-- Every continuous map from a compact connected Hausdorff space to a countable `T₁` space is
constant. -/
theorem exists_eq_const_of_continuous [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [Countable Y]
    {f : X → Y} (hf : Continuous f) : ∃ c : Y, ∀ x : X, f x = c := by
  obtain ⟨c, hc⟩ :=
    IsContinuum.exists_eqOn_const_of_continuousOn isContinuum_univ hf.continuousOn
  exact ⟨c, fun x ↦ hc x trivial⟩

/-- Every map continuous on a closed real interval `[a, b]` (`a ≤ b`) into a countable `T₁` space
is constant on `[a, b]`. -/
theorem exists_eqOn_Icc_const_of_continuousOn
    {Y : Type*} [TopologicalSpace Y] [T1Space Y] [Countable Y]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → Y} (hf : ContinuousOn f (Icc a b)) :
    ∃ c : Y, ∀ x ∈ Icc a b, f x = c :=
  IsContinuum.exists_eqOn_const_of_continuousOn (isContinuum_Icc_real hab) hf

end Sierpinski

section Sharpness

/-- Positive witness for the Boundary Bumping Lemma on `[0, 1] ⊆ ℝ` with `U = (-∞, 1/2)` and
basepoint `0`: the connected component of `0` in `[0, 1] ∩ closure (-∞, 1/2)` is a subcontinuum
of `[0, 1]` meeting `frontier (-∞, 1/2)`. -/
theorem connectedComponentIn_Icc_zero_one_meets_frontier :
    IsSubcontinuum (connectedComponentIn (Icc (0 : ℝ) 1 ∩ closure (Iio (1 / 2 : ℝ))) 0)
      (Icc (0 : ℝ) 1) ∧
    (connectedComponentIn (Icc (0 : ℝ) 1 ∩ closure (Iio (1 / 2 : ℝ))) 0 ∩
      frontier (Iio (1 / 2 : ℝ))).Nonempty := by
  refine IsContinuum.connectedComponentIn_inter_closure_meets_frontier
    (isContinuum_Icc_real zero_le_one) isOpen_Iio (fun h ↦ ?_)
    ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩
  have h1 : (1 : ℝ) < 1 / 2 := h ⟨zero_le_one, le_rfl⟩
  linarith

/-- Sharpness of closedness in Sierpiński's theorem: `[0, 1] ⊆ ℝ` admits a countably infinite
pairwise disjoint partition (`{0}` together with `(1 / (n + 2), 1 / (n + 1)]`) into nonempty
subsets, none of which contains `[0, 1]`. -/
theorem exists_countable_partition_Icc_zero_one_not_subset :
    ∃ F : ℕ → Set ℝ,
      Pairwise (Function.onFun Disjoint F) ∧
      Icc (0 : ℝ) 1 ⊆ ⋃ n, F n ∧
      (∀ n, (Icc (0 : ℝ) 1 ∩ F n).Nonempty) ∧
      (∀ n, ¬ Icc (0 : ℝ) 1 ⊆ F n) := by
  let F : ℕ → Set ℝ := fun n ↦
    match n with
    | 0 => {0}
    | k + 1 => Ioc (1 / (k + 2 : ℝ)) (1 / (k + 1 : ℝ))
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    rcases m with _ | m <;> rcases n with _ | n
    · exact absurd rfl hmn
    · exact disjoint_singleton_left.mpr fun h ↦ by
        have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
        linarith [h.1]
    · exact disjoint_singleton_right.mpr fun h ↦ by
        have hpos : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
        linarith [h.1]
    · rcases lt_or_gt_of_ne (Nat.succ_ne_succ_iff.mp hmn) with hlt | hgt
      · refine disjoint_left.mpr fun x hxm hxn ↦ ?_
        have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 2 : ℝ) := by
          have hm : (m + 2 : ℝ) ≤ n + 1 := by
            exact_mod_cast (show m + 2 ≤ n + 1 by omega)
          exact one_div_le_one_div_of_le (by positivity) hm
        linarith [hxm.1, hxn.2]
      · refine disjoint_left.mpr fun x hxm hxn ↦ ?_
        have hle : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 / (n + 2 : ℝ) := by
          have hn : (n + 2 : ℝ) ≤ m + 1 := by
            exact_mod_cast (show n + 2 ≤ m + 1 by omega)
          exact one_div_le_one_div_of_le (by positivity) hn
        linarith [hxn.1, hxm.2]
  · intro x ⟨hx0, hx1⟩
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · exact mem_iUnion.mpr ⟨0, rfl⟩
    · let k : ℕ := ⌊1 / x⌋₊
      have h1x : ((1 : ℕ) : ℝ) ≤ 1 / x := by
        simpa using (one_le_div hxpos).mpr hx1
      have hk_pos : 1 ≤ k := Nat.le_floor h1x
      have hk_le : (k : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
      have hk_lt : 1 / x < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk_pos)
      refine mem_iUnion.mpr ⟨m + 1, ?_⟩
      rw [hm] at hk_le hk_lt
      refine ⟨?_, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        have h' : 1 / x < (m + 2 : ℝ) := by push_cast at hk_lt ⊢; linarith
        have := (div_lt_iff₀ hxpos).mp h'
        linarith
      · rw [le_div_iff₀ (by positivity)]
        have h' : (m + 1 : ℝ) ≤ 1 / x := by push_cast at hk_le ⊢; linarith
        have := (le_div_iff₀ hxpos).mp h'
        linarith
  · intro n
    rcases n with _ | k
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · refine ⟨1 / (k + 1 : ℝ), ⟨by positivity, ?_⟩, ?_, le_rfl⟩
      · exact div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ k + 1) (by positivity)
      · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · intro n hsub
    rcases n with _ | k
    · have h1 : (1 : ℝ) = 0 := hsub ⟨zero_le_one, le_rfl⟩
      norm_num at h1
    · have h0 : (0 : ℝ) ∈ Ioc (1 / (k + 2 : ℝ)) (1 / (k + 1 : ℝ)) :=
        hsub ⟨le_rfl, zero_le_one⟩
      have hpos : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
      linarith [h0.1]

/-- Sharpness of connectedness in Sierpiński's theorem: `Bool` is compact and Hausdorff, yet
admits a finite pairwise disjoint partition into proper nonempty closed singletons. -/
theorem exists_isClosed_partition_bool_not_univ :
    ∃ F : Bool → Set Bool,
      (∀ b, IsClosed (F b)) ∧
      Pairwise (Function.onFun Disjoint F) ∧
      (⋃ b, F b) = univ ∧
      (∀ b, F b ≠ univ) := by
  refine ⟨fun b ↦ {b}, fun _ ↦ isClosed_singleton, fun a b hab ↦ disjoint_singleton.mpr hab,
    ?_, fun b hb ↦ ?_⟩
  · ext b; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨b, rfl⟩⟩
  · dsimp only at hb
    have hmem : (!b) ∈ ({b} : Set Bool) := by rw [hb]; trivial
    cases b <;> simp at hmem

/-- Sharpness of the Hausdorff (`T2Space`) hypothesis in Sierpiński's theorem:
`CofiniteTopology ℕ` is compact, connected, and `T₁`, yet admits a countable pairwise disjoint
partition into proper nonempty closed singletons. -/
theorem exists_isClosed_partition_cofiniteTopology_nat_not_univ :
    CompactSpace (CofiniteTopology ℕ) ∧
    ConnectedSpace (CofiniteTopology ℕ) ∧
    T1Space (CofiniteTopology ℕ) ∧
    ∃ F : ℕ → Set (CofiniteTopology ℕ),
      (∀ n, IsClosed (F n)) ∧
      Pairwise (Function.onFun Disjoint F) ∧
      (⋃ n, F n) = univ ∧
      (∀ n, F n ≠ univ) := by
  -- Step 1: Show `CofiniteTopology ℕ` is compact.
  have hcomp : CompactSpace (CofiniteTopology ℕ) := by
    refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hUcov (mem_univ (CofiniteTopology.of 0)))
    have hfin : (U i₀)ᶜ.Finite := (CofiniteTopology.isOpen_iff.mp (hUo i₀)) ⟨_, hi₀⟩
    have hcov_compl : ∀ x ∈ (U i₀)ᶜ, ∃ i, x ∈ U i := fun x _ ↦
      mem_iUnion.mp (hUcov (mem_univ x))
    choose g hg using hcov_compl
    classical
    let s : Finset ι :=
      insert i₀ (hfin.toFinset.attach.image fun x ↦ g x.1 (hfin.mem_toFinset.mp x.2))
    refine ⟨s, fun x _ ↦ ?_⟩
    by_cases hx : x ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hx⟩
    · have hx' : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx
      refine mem_iUnion₂.mpr ⟨g x hx, Finset.mem_insert_of_mem ?_, hg x hx⟩
      exact Finset.mem_image.mpr ⟨⟨x, hx'⟩, Finset.mem_attach _ _, rfl⟩
  -- Step 2: Show `CofiniteTopology ℕ` is connected and `T₁`.
  have hconn : ConnectedSpace (CofiniteTopology ℕ) := by
    refine connectedSpace_iff_univ.mpr ⟨⟨CofiniteTopology.of 0, trivial⟩, ?_⟩
    intro U V hUo hVo _ hU hV
    obtain ⟨u, _, hu⟩ := hU
    obtain ⟨v, _, hv⟩ := hV
    have hfin : (U ∩ V)ᶜ.Finite := by
      rw [compl_inter]
      exact ((CofiniteTopology.isOpen_iff.mp hUo) ⟨u, hu⟩).union
        ((CofiniteTopology.isOpen_iff.mp hVo) ⟨v, hv⟩)
    have hinf : (univ : Set (CofiniteTopology ℕ)).Infinite :=
      Set.infinite_univ_iff.mpr ((Equiv.infinite_iff CofiniteTopology.of).mp inferInstance)
    obtain ⟨w, _, hw⟩ := (hinf.sdiff hfin).nonempty
    have hwUV : w ∈ U ∩ V := by
      by_contra h
      exact hw h
    exact ⟨w, trivial, hwUV⟩
  have ht1 : T1Space (CofiniteTopology ℕ) :=
    ⟨fun x ↦ CofiniteTopology.isClosed_iff.mpr (Or.inr (finite_singleton x))⟩
  -- Step 3: Partition `CofiniteTopology ℕ` into countable pairwise disjoint closed singletons.
  refine ⟨hcomp, hconn, ht1, fun n ↦ {CofiniteTopology.of n},
    fun n ↦ CofiniteTopology.isClosed_iff.mpr (Or.inr (finite_singleton _)),
    fun m n hmn ↦ disjoint_singleton.mpr (fun h ↦ hmn (CofiniteTopology.of.injective h)),
    ?_, fun n hn ↦ ?_⟩
  · ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨CofiniteTopology.of.symm x, by simp⟩⟩
  · dsimp only at hn
    have hmem :
        CofiniteTopology.of (n + 1) ∈ ({CofiniteTopology.of n} : Set (CofiniteTopology ℕ)) := by
      rw [hn]
      trivial
    have hne : n + 1 = n := CofiniteTopology.of.injective (mem_singleton_iff.mp hmem)
    omega

end Sharpness

end PaperLib.TopologicalSpace
