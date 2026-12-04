module

public import PaperLib.Order.Filter.GoodUltrafilter.Basic
public import PaperLib.Order.Filter.GoodUltrafilter.Partitions

import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Kunen's Construction of Good Ultrafilters

This module completes the unconditional construction (without GCH) of countably incomplete
$\kappa^+$-good ultrafilters (in the sense of Keisler and Kunen) on any infinite type $\alpha$,
building on the order-theoretic goodness and partition-polyconsistency machinery of
`PaperLib.Order.Filter.GoodUltrafilter.Basic` and
`PaperLib.Order.Filter.GoodUltrafilter.Partitions`:

1. **Making-good and deciding extension steps**:
   - `PaperLib.Filter.exists_infHom_le_isPolyconsistent` (and its same-universe variant
     `PaperLib.Filter.exists_infHom_le_isPolyconsistent_of_le`): given a filter $F$ polyconsistent
     with a family $\Pi$ of large partitions of $\alpha$, a distinguished partition $P \in \Pi$, and
     a monotone map $f : \mathcal{X} \to \mathrm{toSublattice}\ F$ from a meet-semilattice
     embedding into $\alpha$, constructs a meet-preserving minorant $g$ of $f$ via
     `PaperLib.Order.hatMap` such that $F \sqcap \mathrm{generate}(\mathrm{range}\ g)$ remains
     polyconsistent with $\Pi \setminus \{P\}$.
   - `PaperLib.Filter.isPolyconsistent_inf_principal_or_compl`: for any $J \subseteq \alpha$, either
     $F \sqcap \mathcal{P}(J)$ stays polyconsistent with $\Pi$, or there exists a finite
     subcollection $D \subseteq \Pi$ such that $F \sqcap \mathcal{P}(J^c)$ is polyconsistent with
     $\Pi \setminus D$.
2. **Kunen's existence theorem**:
   - `PaperLib.Ultrafilter.exists_isSeqCountablyIncomplete_isGood_of_le` and
     `PaperLib.Ultrafilter.exists_isSeqCountablyIncomplete_isGood_of_embedding`: transfinite
     construction of length $2^{|\alpha|}$ via `WellFounded.fix`, starting from a countably
     incomplete base filter and a polyconsistent family of $2^{|\alpha|}$ large partitions and using
     regularity of $\mathrm{cf}(2^{|\alpha|}) > |\alpha|$ (`Cardinal.lt_cof_ord_power`), yielding a
     countably incomplete ultrafilter on $\alpha$ that is good for every meet-semilattice embedding
     into $\alpha$.
   - `PaperLib.Ultrafilter.exists_isSeqCountablyIncomplete_isKappaGood_succ_of_infinite` and
     `PaperLib.Ultrafilter.exists_isSeqCountablyIncomplete_isKappaGood_succ`: existence of countably
     incomplete $|\alpha|^+$-good ultrafilters on every infinite type $\alpha$, and countably
     incomplete $\kappa^+$-good ultrafilters on $\kappa.\mathrm{ord.ToType}$ for every infinite
     cardinal $\kappa \ge \aleph_0$.
   - Non-vacuity and sharpness witnesses on $\mathbb{N}$ and $\mathrm{Fin}\ 2$.

## Main declarations

- `PaperLib.Filter.exists_infHom_le_isPolyconsistent`,
  `PaperLib.Filter.exists_infHom_le_isPolyconsistent_of_le`: making-good extension step preserving
  polyconsistency off one large partition.
- `PaperLib.Filter.isPolyconsistent_inf_principal_or_compl`: deciding extension step for $J$ vs.
  $J^c$ off a finite subcollection of partitions.
- `PaperLib.Ultrafilter.exists_isSeqCountablyIncomplete_isGood_of_le`,
  `PaperLib.Ultrafilter.exists_isSeqCountablyIncomplete_isGood_of_embedding`: Kunen's existence
  theorem for countably incomplete ultrafilters good for any meet-semilattice embedding into
  $\alpha$.
- `PaperLib.Ultrafilter.exists_isSeqCountablyIncomplete_isKappaGood_succ_of_infinite`,
  `PaperLib.Ultrafilter.exists_isSeqCountablyIncomplete_isKappaGood_succ`: countably incomplete
  $|\alpha|^+$-good and $\kappa^+$-good ultrafilter existence.
- `PaperLib.Ultrafilter.exists_nontrivial_isSeqCountablyIncomplete_and_isKappaGood_aleph_one`,
  `PaperLib.Ultrafilter.not_exists_isSeqCountablyIncomplete_fin_two`: concrete witnesses on
  $\mathbb{N}$ and $\mathrm{Fin}\ 2$.

## References

- K. Kunen, *Ultrafilters and Independent Sets*, Trans. Amer. Math. Soc. 172 (1972), 299–306.
  DOI: 10.1090/s0002-9947-1972-0314619-7.
- W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Grundlehren der mathematischen
  Wissenschaften 211, Springer-Verlag, Berlin, 1974. DOI: 10.1007/978-3-642-65780-1.
-/

public section

open Cardinal Function Ordinal Set
open scoped Filter

universe u v

/-! ### Making-Good and Deciding Extension Steps -/

namespace PaperLib.Filter

section ExtensionSteps

private lemma exists_inf_eq_biInter_of_map_inf {𝒳 : Type v} {α : Type u} [SemilatticeInf 𝒳]
    {g : 𝒳 → Set α} (hg : ∀ x y, g (x ⊓ y) = g x ∩ g y) {s : Finset 𝒳} (hs : s.Nonempty) :
    ∃ x₀ : 𝒳, g x₀ = ⋂ x ∈ s, g x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x =>
    exact ⟨x, by simp⟩
  | cons x s hx hne ih =>
    obtain ⟨x₀, hx₀⟩ := ih
    refine ⟨x ⊓ x₀, ?_⟩
    ext a
    simp [hg x x₀, hx₀]

/-- **Making-good extension step**: given an infinite type $\alpha$, a filter $F$ polyconsistent
with a family $\Pi$ of large partitions of $\alpha$, a partition $P \in \Pi$, a meet-semilattice
$\mathcal{X}$ embedding into $\alpha$, and a monotone map
$f : \mathcal{X} \to \mathrm{toSublattice}\ F$, there exists
$g : \mathcal{X} \to \mathrm{Set}\ \alpha$ such that
$F' := F \sqcap \mathrm{generate}(\mathrm{range}\ g)$ satisfies $F' \le F$, $g(x) \in F'$ for all
$x$, $g(x \sqcap y) = g(x) \cap g(y)$, $g(x) \subseteq f(x)$ for all $x$, and $F'$ is
polyconsistent with $\Pi \setminus \{P\}$. -/
theorem exists_infHom_le_isPolyconsistent {α : Type u}
    {F : Filter α} {parts : Set (Set (Set α))}
    (hparts : ∀ Q ∈ parts, PaperLib.Setoid.IsLargePartition Q)
    (hpoly : IsPolyconsistent F parts) {P : Set (Set α)} (hP : P ∈ parts)
    {𝒳 : Type v} [SemilatticeInf 𝒳] (h𝒳 : Nonempty (𝒳 ↪ α))
    (f : 𝒳 →o toSublattice F) :
    ∃ g : 𝒳 → Set α,
      let F' := F ⊓ Filter.generate (Set.range g)
      F' ≤ F ∧ (∀ x, g x ∈ F') ∧ (∀ x y, g (x ⊓ y) = g x ∩ g y) ∧
        (∀ x, g x ⊆ (f x : Set α)) ∧ IsPolyconsistent F' (parts \ {P}) := by
  classical
  obtain ⟨e𝒳⟩ := h𝒳
  obtain ⟨hP_part, hP_card⟩ := PaperLib.Setoid.isLargePartition_iff.mp (hparts P hP)
  obtain ⟨eP⟩ : Nonempty (α ≃ P) := Cardinal.eq.mp hP_card.symm
  let D : 𝒳 → Set α := fun x ↦ (eP (e𝒳 x) : Set α)
  have hD_mem : ∀ x, D x ∈ P := fun x ↦ (eP (e𝒳 x)).2
  have hD_inj : Function.Injective D := fun x y hxy ↦
    e𝒳.injective (eP.injective (Subtype.ext hxy))
  have hD_disj : Pairwise (Disjoint on D) := fun x y hxy ↦
    hP_part.pairwiseDisjoint (hD_mem x) (hD_mem y) fun hEq ↦ hxy (hD_inj hEq)
  let h : 𝒳 → Set α := fun x ↦ (f x : Set α) ∩ D x
  have hh_disj : Pairwise (Disjoint on h) := fun x y hxy ↦
    (hD_disj hxy).mono Set.inter_subset_right Set.inter_subset_right
  let g : 𝒳 → Set α := PaperLib.Order.hatMap h
  have hg_inf : ∀ x y, g (x ⊓ y) = g x ∩ g y :=
    PaperLib.Order.hatMap_inf_of_pairwise_disjoint hh_disj
  have hg_sub : ∀ x, g x ⊆ (f x : Set α) :=
    PaperLib.Order.hatMap_le_of_monotone (fun _ _ hab ↦ toSublattice_le_iff.mp (f.monotone hab))
      fun _ ↦ Set.inter_subset_left
  refine ⟨g, inf_le_left, fun x ↦ Filter.mem_inf_of_right (Filter.mem_generate_of_mem ⟨x, rfl⟩),
    hg_inf, hg_sub, ?_⟩
  rw [isPolyconsistent_iff]
  intro C hC
  rw [mem_consistentSets_iff]
  intro W hW
  rw [Filter.mem_inf_iff] at hW
  rcases hW with ⟨A, hAF, T, hT, rfl⟩
  rcases Filter.mem_generate_iff.mp hT with ⟨u, hu_sub, hu_fin, huT⟩
  let uF : Finset (Set α) := hu_fin.toFinset
  choose idx hidx using fun Z : uF ↦ hu_sub (hu_fin.mem_toFinset.mp Z.2)
  let s : Finset 𝒳 := Finset.univ.image idx
  rcases s.eq_empty_or_nonempty with hs_emp | hs_ne
  · have hu_emp : u = ∅ := by
      ext Z
      refine ⟨fun hZu ↦ ?_, fun hEmp ↦ False.elim hEmp⟩
      have hmem : idx ⟨Z, hu_fin.mem_toFinset.mpr hZu⟩ ∈ s :=
        Finset.mem_image_of_mem idx (Finset.mem_univ _)
      rw [hs_emp] at hmem
      exact (Finset.notMem_empty _ hmem).elim
    have hT_univ : T = Set.univ := Set.eq_univ_of_subset huT (by simp [hu_emp])
    rw [hT_univ, Set.inter_univ]
    exact mem_consistentSets_iff.mp
      (isPolyconsistent_iff.mp hpoly (PaperLib.Setoid.polycells_mono Set.sdiff_subset hC)) A hAF
  · obtain ⟨x₀, hx₀⟩ := exists_inf_eq_biInter_of_map_inf hg_inf hs_ne
    have hg_sub_T : g x₀ ⊆ T := fun a ha ↦ huT (Set.mem_sInter.mpr fun Z hZu ↦ by
      let Zsub : uF := ⟨Z, hu_fin.mem_toFinset.mpr hZu⟩
      have ha_mem : a ∈ ⋂ x ∈ s, g x := hx₀ ▸ ha
      have ha_idx : a ∈ g (idx Zsub) :=
        Set.mem_iInter₂.mp ha_mem (idx Zsub) (Finset.mem_image_of_mem idx (Finset.mem_univ Zsub))
      change a ∈ (Zsub : Set α)
      rw [← hidx Zsub]
      exact ha_idx)
    have hCD : C ∩ D x₀ ∈ PaperLib.Setoid.polycells parts :=
      PaperLib.Setoid.inter_mem_polycells_of_mem_sdiff hC hP (hD_mem x₀)
    have hAf : A ∩ (f x₀ : Set α) ∈ F := Filter.inter_mem hAF (mem_toSublattice.mp (f x₀).2)
    obtain ⟨a, ⟨haA, haf⟩, haC, haD⟩ :=
      mem_consistentSets_iff.mp (isPolyconsistent_iff.mp hpoly hCD) (A ∩ (f x₀ : Set α)) hAf
    have hag : a ∈ g x₀ := PaperLib.Order.le_hatMap h x₀ ⟨haf, haD⟩
    exact ⟨a, ⟨haA, hg_sub_T hag⟩, haC⟩

/-- Same-universe $|\mathcal{X}| \le |\alpha|$ variant of
`PaperLib.Filter.exists_infHom_le_isPolyconsistent`. -/
theorem exists_infHom_le_isPolyconsistent_of_le {α : Type u}
    {F : Filter α} {parts : Set (Set (Set α))}
    (hparts : ∀ Q ∈ parts, PaperLib.Setoid.IsLargePartition Q)
    (hpoly : IsPolyconsistent F parts) {P : Set (Set α)} (hP : P ∈ parts)
    {𝒳 : Type u} [SemilatticeInf 𝒳] (h𝒳 : #𝒳 ≤ #α)
    (f : 𝒳 →o toSublattice F) :
    ∃ g : 𝒳 → Set α,
      let F' := F ⊓ Filter.generate (Set.range g)
      F' ≤ F ∧ (∀ x, g x ∈ F') ∧ (∀ x y, g (x ⊓ y) = g x ∩ g y) ∧
        (∀ x, g x ⊆ (f x : Set α)) ∧ IsPolyconsistent F' (parts \ {P}) :=
  exists_infHom_le_isPolyconsistent hparts hpoly hP ((Cardinal.le_def 𝒳 α).mp h𝒳) f

private lemma mem_consistentSets_inf_principal_iff {α : Type u} {F : Filter α} {S J : Set α} :
    S ∈ consistentSets (F ⊓ 𝓟 J) ↔ S ∩ J ∈ consistentSets F := by
  rw [mem_consistentSets_iff, mem_consistentSets_iff]
  refine ⟨fun hS A hA ↦ ?_, fun hSJ W hW ↦ ?_⟩
  · obtain ⟨x, ⟨hxA, hxJ⟩, hxS⟩ :=
      hS (A ∩ J) (Filter.inter_mem_inf hA (Filter.mem_principal_self J))
    exact ⟨x, hxA, hxS, hxJ⟩
  · obtain ⟨x, hxF, hxS, hxJ⟩ := hSJ { x | x ∈ J → x ∈ W } (Filter.mem_inf_principal.mp hW)
    exact ⟨x, hxF hxJ, hxS⟩

/-- **Deciding extension step**: if a filter $F$ is polyconsistent with a partition family $\Pi$
and $J \subseteq \alpha$, then either $F \sqcap \mathcal{P}(J)$ remains polyconsistent with $\Pi$,
or there exists a finite subcollection $D \subseteq \Pi$ such that $F \sqcap \mathcal{P}(J^c)$ is
polyconsistent with $\Pi \setminus D$. -/
theorem isPolyconsistent_inf_principal_or_compl {α : Type u}
    {F : Filter α} {parts : Set (Set (Set α))}
    (hpoly : IsPolyconsistent F parts) (J : Set α) :
    IsPolyconsistent (F ⊓ 𝓟 J) parts ∨
      ∃ D : Finset (Set (Set α)),
        (↑D : Set (Set (Set α))) ⊆ parts ∧ IsPolyconsistent (F ⊓ 𝓟 Jᶜ) (parts \ ↑D) := by
  by_cases hJ : IsPolyconsistent (F ⊓ 𝓟 J) parts
  · exact Or.inl hJ
  · right
    rw [isPolyconsistent_iff, Set.not_subset] at hJ
    obtain ⟨C, hC_poly, hC_not⟩ := hJ
    obtain ⟨D, Cfun, hD_sub, hCfun, rfl⟩ := PaperLib.Setoid.mem_polycells_iff.mp hC_poly
    have hCJ_not : (⋂ P ∈ D, Cfun P) ∩ J ∉ consistentSets F := fun hmem ↦
      hC_not (mem_consistentSets_inf_principal_iff.mpr hmem)
    refine ⟨D, hD_sub, ?_⟩
    rw [isPolyconsistent_iff]
    intro C' hC'
    by_contra hC'_not
    have hC'J_not : C' ∩ Jᶜ ∉ consistentSets F := fun hmem ↦
      hC'_not (mem_consistentSets_inf_principal_iff.mpr hmem)
    have hUnion_not : ((⋂ P ∈ D, Cfun P) ∩ J) ∪ (C' ∩ Jᶜ) ∉ consistentSets F :=
      union_notMem_consistentSets hCJ_not hC'J_not
    have hC_in_D : (⋂ P ∈ D, Cfun P) ∈ PaperLib.Setoid.polycells (↑D : Set (Set (Set α))) :=
      PaperLib.Setoid.mem_polycells_iff.mpr ⟨D, Cfun, Subset.rfl, hCfun, rfl⟩
    have hInter_poly : (⋂ P ∈ D, Cfun P) ∩ C' ∈ PaperLib.Setoid.polycells parts :=
      PaperLib.Setoid.inter_mem_polycells_of_subset_sdiff hD_sub hC_in_D hC'
    have hInter_cons : (⋂ P ∈ D, Cfun P) ∩ C' ∈ consistentSets F :=
      isPolyconsistent_iff.mp hpoly hInter_poly
    have hSub : (⋂ P ∈ D, Cfun P) ∩ C' ⊆ ((⋂ P ∈ D, Cfun P) ∩ J) ∪ (C' ∩ Jᶜ) := by
      rintro x ⟨hxC, hxC'⟩
      by_cases hxJ : x ∈ J
      · exact Or.inl ⟨hxC, hxJ⟩
      · exact Or.inr ⟨hxC', hxJ⟩
    exact hUnion_not (consistentSets_mono_superset hInter_cons hSub)

end ExtensionSteps

end PaperLib.Filter

/-! ### Kunen's Existence Theorem for Good Ultrafilters -/

namespace PaperLib.Ultrafilter

section KunenExistence

private lemma exists_baseFilter_isPolyconsistent (α : Type u) [Infinite α] :
    ∃ (F₀ : Filter α) (parts₀ : Set (Set (Set α))),
      PaperLib.Filter.IsSeqCountablyIncomplete F₀ ∧
        (∀ P ∈ parts₀, PaperLib.Setoid.IsLargePartition P) ∧
        #parts₀ = (2 : Cardinal.{u}) ^ #α ∧ PaperLib.Filter.IsPolyconsistent F₀ parts₀ := by
  classical
  have hprod_card : #(ℕ × α) = #α := by
    simp
  obtain ⟨eProd⟩ : Nonempty (ℕ × α ≃ α) := Cardinal.eq.mp hprod_card
  let K : ℕ → Set α := fun n ↦ eProd '' { p : ℕ × α | n ≤ p.1 }
  have hK_anti : Antitone K := fun m n hmn ↦
    Set.image_mono fun p hp ↦ hmn.trans hp
  have hK_inter : ⋂ n, K n = ∅ := by
    ext a
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨(eProd.symm a).1 + 1, ?_⟩
    rintro ⟨p, hp, hpa⟩
    have hEq : p = eProd.symm a := eProd.injective (hpa.trans (eProd.apply_symm_apply a).symm)
    rw [hEq] at hp
    exact Nat.not_le_of_gt (Nat.lt_succ_self (eProd.symm a).1) hp
  have hK_card : ∀ n : ℕ, #(K n) = #α := fun n ↦ by
    refine le_antisymm (Cardinal.mk_set_le _) ?_
    let f : α → K n := fun a ↦ ⟨eProd (n, a), Set.mem_image_of_mem eProd (le_rfl : n ≤ n)⟩
    have hf_inj : Function.Injective f := fun a₁ a₂ hEq ↦
      (Prod.mk.inj (eProd.injective (congrArg Subtype.val hEq))).2
    exact Cardinal.mk_le_of_injective hf_inj
  let E : Set (Set α) := Set.range K
  have hE_card : #E ≤ #α := by
    have h1 : Cardinal.lift.{0, u} #E ≤ Cardinal.lift.{u, 0} #ℕ := Cardinal.mk_range_le_lift
    simp only [Cardinal.lift_id', Cardinal.mk_nat, Cardinal.lift_aleph0] at h1
    exact h1.trans (Cardinal.aleph0_le_mk α)
  have hE_inter :
      ∀ F : Finset (Set α), (↑F : Set (Set α)) ⊆ E → #(⋂ s ∈ F, s : Set α) = #α := by
    intro F hFE
    choose idx hidx using fun s : F ↦ hFE s.2
    let N : ℕ := Finset.univ.sup idx
    have hsub : K N ⊆ ⋂ s ∈ F, s := fun a ha ↦ Set.mem_iInter₂.mpr fun s hs ↦ by
      have hle : idx ⟨s, hs⟩ ≤ N := Finset.le_sup (f := idx) (Finset.mem_univ (⟨s, hs⟩ : F))
      change a ∈ (⟨s, hs⟩ : F).1
      rw [← hidx ⟨s, hs⟩]
      exact hK_anti hle ha
    exact le_antisymm (Cardinal.mk_set_le _)
      ((hK_card N).symm.trans_le (Cardinal.mk_le_mk_of_subset hsub))
  obtain ⟨parts₀, hparts₀_large, hparts₀_card, hparts₀_poly⟩ :=
    PaperLib.Filter.exists_isLargePartition_isPolyconsistent_generate_of_le E hE_card hE_inter
  refine ⟨Filter.generate E, parts₀, ?_, hparts₀_large, hparts₀_card, hparts₀_poly⟩
  exact PaperLib.Filter.isSeqCountablyIncomplete_iff.mpr
    ⟨K, fun n ↦ Filter.mem_generate_of_mem (Set.mem_range_self n), hK_inter⟩

private abbrev StageIdx (α : Type u) : Type u :=
  ((2 : Cardinal.{u}) ^ #α).ord.ToType

private abbrev StageTask (α 𝒳 : Type u) [Preorder 𝒳] : Type u :=
  Set α ⊕ ((𝒳 →o Set α) × StageIdx α)

private lemma mk_stageIdx (α : Type u) : #(StageIdx α) = (2 : Cardinal.{u}) ^ #α :=
  Cardinal.mk_ord_toType _

private lemma aleph0_lt_two_power (α : Type u) [Infinite α] :
    (ℵ₀ : Cardinal.{u}) < (2 : Cardinal.{u}) ^ #α :=
  (Cardinal.aleph0_le_mk α).trans_lt (Cardinal.cantor #α)

private lemma mk_stageTask (α 𝒳 : Type u) [Infinite α] [SemilatticeInf 𝒳] (h𝒳 : #𝒳 ≤ #α) :
    #(StageTask α 𝒳) = (2 : Cardinal.{u}) ^ #α := by
  have h2_inf : (ℵ₀ : Cardinal.{u}) ≤ (2 : Cardinal.{u}) ^ #α := (aleph0_lt_two_power α).le
  have hhom : #(𝒳 →o Set α) ≤ (2 : Cardinal.{u}) ^ #α := by
    have h1 : #(𝒳 →o Set α) ≤ #(𝒳 → Set α) := Cardinal.mk_le_of_injective DFunLike.coe_injective
    have h2 : #(𝒳 → Set α) = ((2 : Cardinal.{u}) ^ #α) ^ #𝒳 := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_set]
    have h3 : ((2 : Cardinal.{u}) ^ #α) ^ #𝒳 ≤ (2 : Cardinal.{u}) ^ #α := by
      rw [← Cardinal.power_mul]
      refine Cardinal.power_le_power_left two_ne_zero ?_
      exact (mul_le_mul' le_rfl h𝒳).trans_eq (Cardinal.mul_eq_self (Cardinal.aleph0_le_mk α))
    exact h1.trans (h2.trans_le h3)
  refine le_antisymm ?_ ?_
  · rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_set,
      Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_stageIdx]
    have hprod : #(𝒳 →o Set α) * (2 : Cardinal.{u}) ^ #α ≤ (2 : Cardinal.{u}) ^ #α :=
      (mul_le_mul' hhom le_rfl).trans_eq (Cardinal.mul_eq_self h2_inf)
    exact (add_le_add_right hprod _).trans_eq (Cardinal.add_eq_self h2_inf)
  · rw [← Cardinal.mk_set (α := α)]
    exact Cardinal.mk_le_of_injective Sum.inl_injective

private lemma card_Iio_stageIdx_lt (α : Type u) (t : StageIdx α) :
    #{ s : StageIdx α // s < t } < (2 : Cardinal.{u}) ^ #α := by
  have hlt : #(Set.Iio t) < #(StageIdx α) :=
    Cardinal.mk_Iio_lt t (by rw [mk_stageIdx, Ordinal.type_toType])
  rwa [mk_stageIdx] at hlt

private lemma card_Iic_stageIdx_lt (α : Type u) [Infinite α] (b : StageIdx α) :
    #{ s : StageIdx α // s ≤ b } < (2 : Cardinal.{u}) ^ #α := by
  have hsub : (Set.Iic b : Set (StageIdx α)) ⊆ insert b (Set.Iio b) := fun s hs ↦ by
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hs) with hlt | rfl
    · exact Set.mem_insert_of_mem b hlt
    · exact Set.mem_insert s _
  have hle : #{ s : StageIdx α // s ≤ b } ≤ #{ s : StageIdx α // s < b } + 1 :=
    (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_insert_le
  have h1 : (1 : Cardinal.{u}) < (2 : Cardinal.{u}) ^ #α :=
    Cardinal.one_lt_aleph0.trans (aleph0_lt_two_power α)
  exact hle.trans_lt (Cardinal.add_lt_of_lt (aleph0_lt_two_power α).le
    (card_Iio_stageIdx_lt α b) h1)

private lemma exists_gt_stageIdx_of_card_le {α ι : Type u} [Infinite α]
    (hι : #ι ≤ #α) (β : ι → StageIdx α) :
    ∃ b : StageIdx α, ∀ i, β i < b := by
  have hcof : #ι < ((2 : Cardinal.{u}) ^ #α).ord.cof :=
    hι.trans_lt (Cardinal.lt_cof_ord_power (Cardinal.aleph0_le_mk α) one_lt_two)
  let f : ι → Ordinal.{u} := fun i ↦ (Ordinal.ToType.mk.symm (β i)).1
  have hsup : ⨆ i : ι, f i + 1 < ((2 : Cardinal.{u}) ^ #α).ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof hcof fun i ↦ (Ordinal.ToType.mk.symm (β i)).2
  refine ⟨Ordinal.ToType.mk ⟨_, hsup⟩, fun i ↦ ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  exact Subtype.coe_lt_coe.mp
    ((Order.lt_add_one_iff.mpr le_rfl).trans_le (le_ciSup Ordinal.bddAbove_of_small i))

private lemma nonempty_sdiff_iUnion_finset_stageIdx {α : Type u} [Infinite α]
    {parts₀ : Set (Set (Set α))} (hparts₀ : #parts₀ = (2 : Cardinal.{u}) ^ #α)
    (t : StageIdx α) (D : { s : StageIdx α // s < t } → Finset (Set (Set α))) :
    (parts₀ \ ⋃ s : { s : StageIdx α // s < t }, (D s : Set (Set (Set α)))).Nonempty := by
  classical
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  let I := { s : StageIdx α // s < t }
  have hsurj : Function.Surjective (fun p : Σ s : I, D s ↦
      (⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩ : ⋃ s : I, (D s : Set (Set (Set α))))) := by
    rintro ⟨P, hP⟩
    rcases Set.mem_iUnion.mp hP with ⟨s, hs⟩
    exact ⟨⟨s, ⟨P, hs⟩⟩, rfl⟩
  have hle1 : #parts₀ ≤ #(Σ s : I, D s) :=
    (Cardinal.mk_le_mk_of_subset hemp).trans (Cardinal.mk_le_of_surjective hsurj)
  have hle2 : #(Σ s : I, D s) ≤ max #I (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.mk_sigma]
    calc
      Cardinal.sum (fun s : I ↦ #(D s))
          ≤ Cardinal.sum (fun _ : I ↦ (ℵ₀ : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ fun s ↦ (Cardinal.lt_aleph0_iff_fintype.mpr ⟨inferInstance⟩).le
      _ = #I * ℵ₀ := Cardinal.sum_const' I ℵ₀
      _ ≤ max #I ℵ₀ * max #I ℵ₀ := mul_le_mul' (le_max_left _ _) (le_max_right _ _)
      _ = max #I ℵ₀ := Cardinal.mul_eq_self (le_max_right _ _)
  have hlt : max #I (ℵ₀ : Cardinal.{u}) < (2 : Cardinal.{u}) ^ #α :=
    max_lt (card_Iio_stageIdx_lt α t) (aleph0_lt_two_power α)
  exact (hlt.trans_eq hparts₀.symm).not_ge (hle1.trans hle2)

private def mkSublatticeOrderHom {α 𝒳 : Type u} [Preorder 𝒳] {F : Filter α}
    (f : 𝒳 →o Set α) (hf : ∀ x : 𝒳, f x ∈ F) : 𝒳 →o PaperLib.Filter.toSublattice F where
  toFun x := ⟨f x, PaperLib.Filter.mem_toSublattice.mpr (hf x)⟩
  monotone' _ _ hxy := PaperLib.Filter.toSublattice_le_iff.mpr (f.monotone hxy)

private noncomputable def stageStep {α 𝒳 : Type u} [Infinite α] [SemilatticeInf 𝒳]
    (h𝒳 : #𝒳 ≤ #α) (F₀ : Filter α) (parts₀ : Set (Set (Set α)))
    (hparts₀ : ∀ P ∈ parts₀, PaperLib.Setoid.IsLargePartition P)
    (hparts₀_card : #parts₀ = (2 : Cardinal.{u}) ^ #α)
    (taskEquiv : StageIdx α ≃ StageTask α 𝒳) (t : StageIdx α)
    (rec : ∀ s < t, Set (Set α) × Finset (Set (Set α))) :
    Set (Set α) × Finset (Set (Set α)) := by
  classical
  let Gprev : Set (Set α) := ⋃ s : { s : StageIdx α // s < t }, (rec s.1 s.2).1
  let Fprev : Filter α := F₀ ⊓ Filter.generate Gprev
  let partsPrev : Set (Set (Set α)) :=
    parts₀ \ ⋃ s : { s : StageIdx α // s < t }, ((rec s.1 s.2).2 : Set (Set (Set α)))
  exact
    if hpoly : PaperLib.Filter.IsPolyconsistent Fprev partsPrev then
      match taskEquiv t with
      | Sum.inl J =>
        if hJ : PaperLib.Filter.IsPolyconsistent (Fprev ⊓ 𝓟 J) partsPrev then
          ({J}, ∅)
        else
          ({Jᶜ}, ((PaperLib.Filter.isPolyconsistent_inf_principal_or_compl
            hpoly J).resolve_left hJ).choose)
      | Sum.inr (f, _) =>
        if hf : ∀ x : 𝒳, f x ∈ Fprev then
          let hne : partsPrev.Nonempty := nonempty_sdiff_iUnion_finset_stageIdx hparts₀_card t
            (fun s ↦ (rec s.1 s.2).2)
          let P : Set (Set α) := hne.some
          have hP : P ∈ partsPrev := hne.some_mem
          have hpartsPrev : ∀ Q ∈ partsPrev, PaperLib.Setoid.IsLargePartition Q :=
            fun Q hQ ↦ hparts₀ Q hQ.1
          let g := (PaperLib.Filter.exists_infHom_le_isPolyconsistent_of_le
            hpartsPrev hpoly hP h𝒳 (mkSublatticeOrderHom f hf)).choose
          (Set.range g, {P})
        else (∅, ∅)
    else (∅, ∅)

private lemma stageStep_isPolyconsistent {α 𝒳 : Type u} [Infinite α] [SemilatticeInf 𝒳]
    (h𝒳 : #𝒳 ≤ #α) (F₀ : Filter α) (parts₀ : Set (Set (Set α)))
    (hparts₀ : ∀ P ∈ parts₀, PaperLib.Setoid.IsLargePartition P)
    (hparts₀_card : #parts₀ = (2 : Cardinal.{u}) ^ #α)
    (taskEquiv : StageIdx α ≃ StageTask α 𝒳) (t : StageIdx α)
    (rec : ∀ s < t, Set (Set α) × Finset (Set (Set α)))
    (hpoly : PaperLib.Filter.IsPolyconsistent
      (F₀ ⊓ Filter.generate (⋃ s : { s : StageIdx α // s < t }, (rec s.1 s.2).1))
      (parts₀ \ ⋃ s : { s : StageIdx α // s < t }, ((rec s.1 s.2).2 : Set (Set (Set α))))) :
    let res := stageStep h𝒳 F₀ parts₀ hparts₀ hparts₀_card taskEquiv t rec
    let Fprev := F₀ ⊓ Filter.generate (⋃ s : { s : StageIdx α // s < t }, (rec s.1 s.2).1)
    let partsPrev :=
      parts₀ \ ⋃ s : { s : StageIdx α // s < t }, ((rec s.1 s.2).2 : Set (Set (Set α)))
    PaperLib.Filter.IsPolyconsistent
      (Fprev ⊓ Filter.generate res.1) (partsPrev \ (res.2 : Set (Set (Set α)))) := by
  classical
  dsimp only [stageStep]
  rw [dite_eq_left hpoly]
  cases htask : taskEquiv t with
  | inl J =>
    dsimp only
    split_ifs with hJ
    · simpa [Filter.generate_singleton] using hJ
    · simp only [Filter.generate_singleton]
      exact ((PaperLib.Filter.isPolyconsistent_inf_principal_or_compl hpoly J).resolve_left
        hJ).choose_spec.2
  | inr p =>
    rcases p with ⟨f, _⟩
    dsimp only
    split_ifs with hf
    · simp only [Finset.coe_singleton]
      let partsPrev : Set (Set (Set α)) :=
        parts₀ \ ⋃ s : { s : StageIdx α // s < t }, ((rec s.1 s.2).2 : Set (Set (Set α)))
      let hne := nonempty_sdiff_iUnion_finset_stageIdx hparts₀_card t (fun s ↦ (rec s.1 s.2).2)
      exact (PaperLib.Filter.exists_infHom_le_isPolyconsistent_of_le
        (parts := partsPrev) (fun Q hQ ↦ hparts₀ Q hQ.1) hpoly hne.some_mem h𝒳
        (mkSublatticeOrderHom f hf)).choose_spec.2.2.2.2
    · simpa [Filter.generate_empty] using hpoly

private lemma stageStep_inl_mem {α 𝒳 : Type u} [Infinite α] [SemilatticeInf 𝒳]
    (h𝒳 : #𝒳 ≤ #α) (F₀ : Filter α) (parts₀ : Set (Set (Set α)))
    (hparts₀ : ∀ P ∈ parts₀, PaperLib.Setoid.IsLargePartition P)
    (hparts₀_card : #parts₀ = (2 : Cardinal.{u}) ^ #α)
    (taskEquiv : StageIdx α ≃ StageTask α 𝒳) (t : StageIdx α)
    (rec : ∀ s < t, Set (Set α) × Finset (Set (Set α)))
    (hpoly : PaperLib.Filter.IsPolyconsistent
      (F₀ ⊓ Filter.generate (⋃ s : { s : StageIdx α // s < t }, (rec s.1 s.2).1))
      (parts₀ \ ⋃ s : { s : StageIdx α // s < t }, ((rec s.1 s.2).2 : Set (Set (Set α)))))
    {J : Set α} (htask : taskEquiv t = Sum.inl J) :
    let res := stageStep h𝒳 F₀ parts₀ hparts₀ hparts₀_card taskEquiv t rec
    J ∈ res.1 ∨ Jᶜ ∈ res.1 := by
  classical
  dsimp only [stageStep]
  rw [dite_eq_left hpoly, htask]
  dsimp only
  split_ifs
  · exact Or.inl (Set.mem_singleton J)
  · exact Or.inr (Set.mem_singleton Jᶜ)

private lemma stageStep_inr_spec {α 𝒳 : Type u} [Infinite α] [SemilatticeInf 𝒳]
    (h𝒳 : #𝒳 ≤ #α) (F₀ : Filter α) (parts₀ : Set (Set (Set α)))
    (hparts₀ : ∀ P ∈ parts₀, PaperLib.Setoid.IsLargePartition P)
    (hparts₀_card : #parts₀ = (2 : Cardinal.{u}) ^ #α)
    (taskEquiv : StageIdx α ≃ StageTask α 𝒳) (t : StageIdx α)
    (rec : ∀ s < t, Set (Set α) × Finset (Set (Set α)))
    (hpoly : PaperLib.Filter.IsPolyconsistent
      (F₀ ⊓ Filter.generate (⋃ s : { s : StageIdx α // s < t }, (rec s.1 s.2).1))
      (parts₀ \ ⋃ s : { s : StageIdx α // s < t }, ((rec s.1 s.2).2 : Set (Set (Set α)))))
    {f : 𝒳 →o Set α} {η : StageIdx α} (htask : taskEquiv t = Sum.inr (f, η))
    (hf : ∀ x : 𝒳,
      f x ∈ F₀ ⊓ Filter.generate (⋃ s : { s : StageIdx α // s < t }, (rec s.1 s.2).1)) :
    let res := stageStep h𝒳 F₀ parts₀ hparts₀ hparts₀_card taskEquiv t rec
    ∃ g : 𝒳 → Set α,
      res.1 = Set.range g ∧ (∀ x y, g (x ⊓ y) = g x ∩ g y) ∧ (∀ x, g x ⊆ f x) := by
  classical
  dsimp only [stageStep]
  rw [dite_eq_left hpoly, htask]
  dsimp only
  rw [dite_eq_left hf]
  let partsPrev : Set (Set (Set α)) :=
    parts₀ \ ⋃ s : { s : StageIdx α // s < t }, ((rec s.1 s.2).2 : Set (Set (Set α)))
  let hne := nonempty_sdiff_iUnion_finset_stageIdx hparts₀_card t (fun s ↦ (rec s.1 s.2).2)
  have hspec := (PaperLib.Filter.exists_infHom_le_isPolyconsistent_of_le
    (parts := partsPrev) (fun Q hQ ↦ hparts₀ Q hQ.1) hpoly hne.some_mem h𝒳
    (mkSublatticeOrderHom f hf)).choose_spec
  exact ⟨_, rfl, hspec.2.2.1, hspec.2.2.2.1⟩

private noncomputable def stageRec {α 𝒳 : Type u} [Infinite α] [SemilatticeInf 𝒳]
    (h𝒳 : #𝒳 ≤ #α) (F₀ : Filter α) (parts₀ : Set (Set (Set α)))
    (hparts₀ : ∀ P ∈ parts₀, PaperLib.Setoid.IsLargePartition P)
    (hparts₀_card : #parts₀ = (2 : Cardinal.{u}) ^ #α)
    (taskEquiv : StageIdx α ≃ StageTask α 𝒳) :
    StageIdx α → Set (Set α) × Finset (Set (Set α)) :=
  WellFounded.fix
    (IsWellOrder.wf : WellFounded (· < · : StageIdx α → StageIdx α → Prop))
    (stageStep h𝒳 F₀ parts₀ hparts₀ hparts₀_card taskEquiv)

private def stageFilterLt {α : Type u} (F₀ : Filter α)
    (stage : StageIdx α → Set (Set α) × Finset (Set (Set α))) (t : StageIdx α) : Filter α :=
  F₀ ⊓ Filter.generate (⋃ s : { s : StageIdx α // s < t }, (stage s.1).1)

private def stagePartsLt {α : Type u} (parts₀ : Set (Set (Set α)))
    (stage : StageIdx α → Set (Set α) × Finset (Set (Set α))) (t : StageIdx α) :
    Set (Set (Set α)) :=
  parts₀ \ ⋃ s : { s : StageIdx α // s < t }, ((stage s.1).2 : Set (Set (Set α)))

private lemma stagePartsLt_subset_sdiff_of_lt {α : Type u} (parts₀ : Set (Set (Set α)))
    (stage : StageIdx α → Set (Set α) × Finset (Set (Set α))) {r t : StageIdx α} (hrt : r < t) :
    stagePartsLt parts₀ stage t ⊆
      stagePartsLt parts₀ stage r \ ((stage r).2 : Set (Set (Set α))) := by
  intro P ⟨hP₀, hPnot⟩
  refine ⟨⟨hP₀, fun hmem ↦ hPnot ?_⟩, fun hmem ↦ hPnot ?_⟩
  · rcases Set.mem_iUnion.mp hmem with ⟨q, hq⟩
    exact Set.mem_iUnion.mpr ⟨⟨q.1, q.2.trans hrt⟩, hq⟩
  · exact Set.mem_iUnion.mpr ⟨⟨r, hrt⟩, hmem⟩

private lemma isPolyconsistent_stageRec {α 𝒳 : Type u} [Infinite α] [SemilatticeInf 𝒳]
    (h𝒳 : #𝒳 ≤ #α) (F₀ : Filter α) (parts₀ : Set (Set (Set α)))
    (hparts₀ : ∀ P ∈ parts₀, PaperLib.Setoid.IsLargePartition P)
    (hparts₀_card : #parts₀ = (2 : Cardinal.{u}) ^ #α)
    (hF₀_poly : PaperLib.Filter.IsPolyconsistent F₀ parts₀)
    (taskEquiv : StageIdx α ≃ StageTask α 𝒳) (t : StageIdx α) :
    let stage := stageRec h𝒳 F₀ parts₀ hparts₀ hparts₀_card taskEquiv
    PaperLib.Filter.IsPolyconsistent (stageFilterLt F₀ stage t) (stagePartsLt parts₀ stage t) ∧
      PaperLib.Filter.IsPolyconsistent (stageFilterLt F₀ stage t ⊓ Filter.generate (stage t).1)
        (stagePartsLt parts₀ stage t \ ((stage t).2 : Set (Set (Set α)))) := by
  classical
  let stage := stageRec h𝒳 F₀ parts₀ hparts₀ hparts₀_card taskEquiv
  have hstage_eq : ∀ r : StageIdx α,
      stage r = stageStep h𝒳 F₀ parts₀ hparts₀ hparts₀_card taskEquiv r (fun s _ ↦ stage s) :=
    WellFounded.fix_eq
      (IsWellOrder.wf : WellFounded (· < · : StageIdx α → StageIdx α → Prop))
      (stageStep h𝒳 F₀ parts₀ hparts₀ hparts₀_card taskEquiv)
  refine (IsWellOrder.wf : WellFounded (· < · : StageIdx α → StageIdx α → Prop)).induction
    (C := fun t ↦
      PaperLib.Filter.IsPolyconsistent (stageFilterLt F₀ stage t) (stagePartsLt parts₀ stage t) ∧
        PaperLib.Filter.IsPolyconsistent (stageFilterLt F₀ stage t ⊓ Filter.generate (stage t).1)
          (stagePartsLt parts₀ stage t \ ((stage t).2 : Set (Set (Set α))))) t fun t ih ↦ ?_
  have hlt_poly : PaperLib.Filter.IsPolyconsistent
      (stageFilterLt F₀ stage t) (stagePartsLt parts₀ stage t) := by
    rw [PaperLib.Filter.isPolyconsistent_iff]
    intro C hC
    rw [PaperLib.Filter.mem_consistentSets_iff]
    intro W hW
    rw [stageFilterLt, Filter.mem_inf_iff] at hW
    rcases hW with ⟨X₀, hX₀, T₀, hT₀, rfl⟩
    rcases Filter.mem_generate_iff.mp hT₀ with ⟨u, hu_sub, hu_fin, huT⟩
    let uF : Finset (Set α) := hu_fin.toFinset
    rcases uF.eq_empty_or_nonempty with hu_emp | ⟨Z₀, hZ₀⟩
    · have hu_empty : u = ∅ := by
        ext Z
        simpa [uF, hu_emp] using (hu_fin.mem_toFinset (a := Z)).symm
      have hT₀_univ : T₀ = Set.univ := Set.eq_univ_of_subset huT (by simp [hu_empty])
      rw [hT₀_univ, Set.inter_univ]
      exact PaperLib.Filter.mem_consistentSets_iff.mp
        (PaperLib.Filter.isPolyconsistent_iff.mp hF₀_poly
          (PaperLib.Setoid.polycells_mono Set.sdiff_subset hC)) X₀ hX₀
    · choose s_of hs_of using fun Z : uF ↦ Set.mem_iUnion.mp (hu_sub (hu_fin.mem_toFinset.mp Z.2))
      let img : Finset { s : StageIdx α // s < t } := Finset.univ.image s_of
      have himg_ne : img.Nonempty :=
        ⟨s_of ⟨Z₀, hZ₀⟩, Finset.mem_image_of_mem s_of (Finset.mem_univ _)⟩
      let r : { s : StageIdx α // s < t } := img.max' himg_ne
      have hu_le_r : u ⊆ (⋃ s : { s : StageIdx α // s < r.1 }, (stage s.1).1) ∪ (stage r.1).1 := by
        intro Z hZu
        let Zsub : uF := ⟨Z, hu_fin.mem_toFinset.mpr hZu⟩
        have hs_le : s_of Zsub ≤ r :=
          img.le_max' (s_of Zsub) (Finset.mem_image_of_mem s_of (Finset.mem_univ Zsub))
        rcases lt_or_eq_of_le (Subtype.coe_le_coe.mpr hs_le) with hlt | hEq
        · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨(s_of Zsub).1, hlt⟩, hs_of Zsub⟩)
        · exact Or.inr (hEq ▸ hs_of Zsub)
      have hT₀_mem : T₀ ∈ Filter.generate (⋃ s : { s : StageIdx α // s < r.1 }, (stage s.1).1) ⊓
          Filter.generate (stage r.1).1 := by
        rw [← Filter.generate_union]
        exact Filter.mem_generate_iff.mpr ⟨u, hu_le_r, hu_fin, huT⟩
      have hW_r : X₀ ∩ T₀ ∈ stageFilterLt F₀ stage r.1 ⊓ Filter.generate (stage r.1).1 := by
        rw [stageFilterLt, inf_assoc]
        exact Filter.inter_mem_inf hX₀ hT₀_mem
      have hC_r : C ∈ PaperLib.Setoid.polycells
          (stagePartsLt parts₀ stage r.1 \ ((stage r.1).2 : Set _)) :=
        PaperLib.Setoid.polycells_mono (stagePartsLt_subset_sdiff_of_lt parts₀ stage r.2) hC
      exact PaperLib.Filter.mem_consistentSets_iff.mp
        (PaperLib.Filter.isPolyconsistent_iff.mp (ih r.1 r.2).2 hC_r) (X₀ ∩ T₀) hW_r
  refine ⟨hlt_poly, ?_⟩
  rw [hstage_eq t]
  exact stageStep_isPolyconsistent h𝒳 F₀ parts₀ hparts₀ hparts₀_card taskEquiv t
    (fun s _ ↦ stage s) hlt_poly

/-- Same-universe $|\mathcal{X}| \le |\alpha|$ version of Kunen's existence theorem: on every
infinite type $\alpha$, for every meet-semilattice $\mathcal{X}$ of cardinality at most $|\alpha|$,
there exists a countably incomplete ultrafilter $U$ on $\alpha$ that is good for $\mathcal{X}$. -/
theorem exists_isSeqCountablyIncomplete_isGood_of_le {α : Type u} [Infinite α]
    {𝒳 : Type u} [SemilatticeInf 𝒳] (h𝒳 : #𝒳 ≤ #α) :
    ∃ U : Ultrafilter α,
      PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α) ∧
        PaperLib.Filter.IsGood (U : Filter α) 𝒳 := by
  classical
  obtain ⟨F₀, parts₀, hF₀_inc, hparts₀_large, hparts₀_card, hF₀_poly⟩ :=
    exists_baseFilter_isPolyconsistent α
  have hcard_task : #(StageIdx α) = #(StageTask α 𝒳) := by
    rw [mk_stageIdx, mk_stageTask α 𝒳 h𝒳]
  obtain ⟨taskEquiv⟩ : Nonempty (StageIdx α ≃ StageTask α 𝒳) := Cardinal.eq.mp hcard_task
  let stage := stageRec h𝒳 F₀ parts₀ hparts₀_large hparts₀_card taskEquiv
  have hstage_eq : ∀ t : StageIdx α,
      stage t = stageStep h𝒳 F₀ parts₀ hparts₀_large hparts₀_card taskEquiv t (fun s _ ↦ stage s) :=
    WellFounded.fix_eq
      (IsWellOrder.wf : WellFounded (· < · : StageIdx α → StageIdx α → Prop))
      (stageStep h𝒳 F₀ parts₀ hparts₀_large hparts₀_card taskEquiv)
  let Fall : Filter α := F₀ ⊓ Filter.generate (⋃ t : StageIdx α, (stage t).1)
  have hFall_sub_lt : ∀ W ∈ Fall, ∃ b : StageIdx α, W ∈ stageFilterLt F₀ stage b := by
    intro W hW
    rw [Filter.mem_inf_iff] at hW
    rcases hW with ⟨X₀, hX₀, T₀, hT₀, rfl⟩
    rcases Filter.mem_generate_iff.mp hT₀ with ⟨u, hu_sub, hu_fin, huT⟩
    let uF : Finset (Set α) := hu_fin.toFinset
    choose t_of ht_of using fun Z : uF ↦ Set.mem_iUnion.mp (hu_sub (hu_fin.mem_toFinset.mp Z.2))
    have huF_le : #(uF : Type u) ≤ #α :=
      (Cardinal.lt_aleph0_iff_fintype.mpr ⟨inferInstance⟩).le.trans (Cardinal.aleph0_le_mk α)
    obtain ⟨b, hb_gt⟩ := exists_gt_stageIdx_of_card_le huF_le t_of
    have hu_lt_b : u ⊆ ⋃ s : { s : StageIdx α // s < b }, (stage s.1).1 := fun Z hZu ↦ by
      let Zsub : uF := ⟨Z, hu_fin.mem_toFinset.mpr hZu⟩
      exact Set.mem_iUnion.mpr ⟨⟨t_of Zsub, hb_gt Zsub⟩, ht_of Zsub⟩
    exact ⟨b, Filter.inter_mem_inf hX₀ (Filter.mem_generate_iff.mpr ⟨u, hu_lt_b, hu_fin, huT⟩)⟩
  have hFall_empty_notMem : (∅ : Set α) ∉ Fall := fun hemp ↦ by
    obtain ⟨b, hb⟩ := hFall_sub_lt ∅ hemp
    have hneBot : (stageFilterLt F₀ stage b).NeBot :=
      (isPolyconsistent_stageRec h𝒳 F₀ parts₀ hparts₀_large hparts₀_card hF₀_poly
        taskEquiv b).1.neBot
    exact (hneBot.nonempty_of_mem hb).ne_empty rfl
  have hFall_le_stage : ∀ t : StageIdx α,
      Fall ≤ stageFilterLt F₀ stage t ⊓ Filter.generate (stage t).1 := fun t ↦ by
    rw [stageFilterLt, inf_assoc, ← Filter.generate_union]
    refine inf_le_inf_left F₀ (Filter.le_generate_iff.mpr ?_)
    rintro X (hXlt | hXeq)
    · rcases Set.mem_iUnion.mp hXlt with ⟨s, hs⟩
      exact Filter.mem_generate_of_mem (Set.mem_iUnion.mpr ⟨s.1, hs⟩)
    · exact Filter.mem_generate_of_mem (Set.mem_iUnion.mpr ⟨t, hXeq⟩)
  have hFall_ultra : ∀ J : Set α, J ∈ Fall ∨ Jᶜ ∈ Fall := fun J ↦ by
    let t : StageIdx α := taskEquiv.symm (Sum.inl J)
    have hlt_c := (isPolyconsistent_stageRec h𝒳 F₀ parts₀ hparts₀_large hparts₀_card hF₀_poly
      taskEquiv t).1
    have hor := stageStep_inl_mem h𝒳 F₀ parts₀ hparts₀_large hparts₀_card taskEquiv t
      (fun s _ ↦ stage s) hlt_c (taskEquiv.apply_symm_apply (Sum.inl J))
    rw [← hstage_eq t] at hor
    exact hor.imp
      (fun h ↦ hFall_le_stage t (Filter.mem_inf_of_right (Filter.mem_generate_of_mem h)))
      (fun h ↦ hFall_le_stage t (Filter.mem_inf_of_right (Filter.mem_generate_of_mem h)))
  let U : Ultrafilter α := Ultrafilter.ofComplNotMemIff Fall fun J ↦
    ⟨fun hJc ↦ (hFall_ultra J).resolve_right hJc,
      fun hJ hJc ↦ hFall_empty_notMem (Set.inter_compl_self J ▸ Filter.inter_mem hJ hJc)⟩
  have hU_inc : PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α) := hF₀_inc.mono inf_le_left
  have hU_good : PaperLib.Filter.IsGood (U : Filter α) 𝒳 := by
    rw [PaperLib.Filter.isGood_iff, PaperLib.Order.isSemilatticeGood_iff]
    intro f
    let fSet : 𝒳 →o Set α :=
      ⟨fun x ↦ (f x : Set α),
        fun _ _ hxy ↦ PaperLib.Filter.toSublattice_le_iff.mp (f.monotone hxy)⟩
    choose β hβ using
      fun x ↦ hFall_sub_lt (f x : Set α) (PaperLib.Filter.mem_toSublattice.mp (f x).2)
    obtain ⟨b, hb⟩ := exists_gt_stageIdx_of_card_le h𝒳 β
    have hex_η : ∃ η : StageIdx α, b < taskEquiv.symm (Sum.inr (fSet, η)) := by
      by_contra! hall_le
      let emb : StageIdx α → { s : StageIdx α // s ≤ b } :=
        fun η ↦ ⟨taskEquiv.symm (Sum.inr (fSet, η)), hall_le η⟩
      have hinj : Function.Injective emb := fun η₁ η₂ hEq ↦
        (Prod.mk.inj (Sum.inr.inj (taskEquiv.symm.injective (congrArg Subtype.val hEq)))).2
      have hle : #(StageIdx α) ≤ #{ s : StageIdx α // s ≤ b } := Cardinal.mk_le_of_injective hinj
      rw [mk_stageIdx] at hle
      exact (card_Iic_stageIdx_lt α b).not_ge hle
    obtain ⟨η, hη⟩ := hex_η
    let t : StageIdx α := taskEquiv.symm (Sum.inr (fSet, η))
    have hf_lt_t : ∀ x : 𝒳, fSet x ∈ stageFilterLt F₀ stage t := fun x ↦ by
      have hβt : β x < t := (hb x).trans hη
      have hle_filt : stageFilterLt F₀ stage t ≤ stageFilterLt F₀ stage (β x) :=
        inf_le_inf_left F₀ (Filter.le_generate_iff.mpr fun Z hZ ↦ by
          rcases Set.mem_iUnion.mp hZ with ⟨s, hs⟩
          exact Filter.mem_generate_of_mem (Set.mem_iUnion.mpr ⟨⟨s.1, s.2.trans hβt⟩, hs⟩))
      exact hle_filt (hβ x)
    have hlt_c := (isPolyconsistent_stageRec h𝒳 F₀ parts₀ hparts₀_large hparts₀_card hF₀_poly
      taskEquiv t).1
    obtain ⟨g, hg_range, hg_inf, hg_sub⟩ := stageStep_inr_spec h𝒳 F₀ parts₀ hparts₀_large
      hparts₀_card taskEquiv t (fun s _ ↦ stage s) hlt_c
      (taskEquiv.apply_symm_apply (Sum.inr (fSet, η))) hf_lt_t
    rw [← hstage_eq t] at hg_range
    have hg_mem_U : ∀ x : 𝒳, g x ∈ (U : Filter α) := fun x ↦ by
      refine hFall_le_stage t (Filter.mem_inf_of_right (Filter.mem_generate_of_mem ?_))
      rw [hg_range]
      exact Set.mem_range_self x
    let gHom : InfHom 𝒳 (PaperLib.Filter.toSublattice (U : Filter α)) :=
      { toFun := fun x ↦ ⟨g x, PaperLib.Filter.mem_toSublattice.mpr (hg_mem_U x)⟩
        map_inf' := fun x y ↦ Subtype.ext (hg_inf x y) }
    exact ⟨gHom, fun x ↦ PaperLib.Filter.toSublattice_le_iff.mpr (hg_sub x)⟩
  exact ⟨U, hU_inc, hU_good⟩

/-- **Kunen's existence theorem for good ultrafilters**: on every infinite type $\alpha$, for any
meet-semilattice $\mathcal{X}$ admitting an injection $\mathcal{X} \hookrightarrow \alpha$,
there exists a countably incomplete ultrafilter $U$ on $\alpha$ that is good for $\mathcal{X}$. -/
theorem exists_isSeqCountablyIncomplete_isGood_of_embedding {α : Type u} [Infinite α]
    {𝒳 : Type v} [SemilatticeInf 𝒳] (h𝒳 : Nonempty (𝒳 ↪ α)) :
    ∃ U : Ultrafilter α,
      PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α) ∧
        PaperLib.Filter.IsGood (U : Filter α) 𝒳 := by
  obtain ⟨e⟩ := h𝒳
  let 𝒳₀ : Type u := Set.range e
  let eRange : 𝒳 ≃ 𝒳₀ := Equiv.ofInjective e e.injective
  let instSemi : SemilatticeInf 𝒳₀ := eRange.symm.semilatticeInf
  let eIso : 𝒳 ≃o 𝒳₀ :=
    { toEquiv := eRange
      map_rel_iff' := fun {a b} ↦ by
        change eRange.symm (eRange a) ≤ eRange.symm (eRange b) ↔ a ≤ b
        rw [eRange.symm_apply_apply, eRange.symm_apply_apply] }
  have h𝒳₀ : #𝒳₀ ≤ #α := Cardinal.mk_set_le (Set.range e)
  obtain ⟨U, hinc, hgood⟩ := exists_isSeqCountablyIncomplete_isGood_of_le (α := α) h𝒳₀
  exact ⟨U, hinc, hgood.of_orderIso_left eIso⟩

/-- On every infinite type $\alpha$, there exists a countably incomplete ultrafilter $U$ on $\alpha$
that is $|\alpha|^+$-good (`Order.succ #α`). -/
theorem exists_isSeqCountablyIncomplete_isKappaGood_succ_of_infinite (α : Type u) [Infinite α] :
    ∃ U : Ultrafilter α,
      PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter α) ∧
        PaperLib.Filter.IsKappaGood (U : Filter α) (Order.succ #α) := by
  have hcard : #(PaperLib.Filter.toSublattice (Filter.cofinite : Filter α)) ≤ #α :=
    PaperLib.Filter.mk_powcof_eq_of_infinite.le
  obtain ⟨U, hinc, hgood⟩ :=
    exists_isSeqCountablyIncomplete_isGood_of_le (α := α)
      (𝒳 := PaperLib.Filter.toSublattice (Filter.cofinite : Filter α)) hcard
  exact ⟨U, hinc, (PaperLib.Filter.isKappaGood_succ_iff_of_card_eq rfl).mpr hgood⟩

/-- For every infinite cardinal $\kappa \ge \aleph_0$, there exists a countably incomplete
ultrafilter on $\kappa.\mathrm{ord.ToType}$ that is $\kappa^+$-good (`Order.succ κ`). -/
theorem exists_isSeqCountablyIncomplete_isKappaGood_succ (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ U : Ultrafilter κ.ord.ToType,
      PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter κ.ord.ToType) ∧
        PaperLib.Filter.IsKappaGood (U : Filter κ.ord.ToType) (Order.succ κ) := by
  have hinf : Infinite κ.ord.ToType :=
    Cardinal.infinite_iff.mpr (hκ.trans_eq (Cardinal.mk_ord_toType κ).symm)
  obtain ⟨U, hinc, hgood⟩ :=
    exists_isSeqCountablyIncomplete_isKappaGood_succ_of_infinite κ.ord.ToType
  rw [Cardinal.mk_ord_toType] at hgood
  exact ⟨U, hinc, hgood⟩

/-- Positive non-vacuity witness on $\mathbb{N}$: there exists a non-principal, countably
incomplete, $\aleph_1$-good ultrafilter on $\mathbb{N}$. -/
theorem exists_nontrivial_isSeqCountablyIncomplete_and_isKappaGood_aleph_one :
    ∃ U : Ultrafilter ℕ,
      (∀ a : ℕ, U ≠ pure a) ∧
        PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter ℕ) ∧
        PaperLib.Filter.IsKappaGood (U : Filter ℕ) (Order.succ (ℵ₀ : Cardinal.{0})) := by
  obtain ⟨U, hinc, hgood⟩ := exists_isSeqCountablyIncomplete_isKappaGood_succ_of_infinite ℕ
  rw [Cardinal.mk_nat] at hgood
  refine ⟨U, fun a hEq ↦ ?_, hinc, hgood⟩
  rw [hEq] at hinc
  exact not_isSeqCountablyIncomplete_pure a hinc

/-- Hypothesis-sharpness witness on the nontrivial finite type $\mathrm{Fin}\ 2$: no ultrafilter
on $\mathrm{Fin}\ 2$ is countably incomplete. -/
theorem not_exists_isSeqCountablyIncomplete_fin_two :
    ¬ ∃ U : Ultrafilter (Fin 2), PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter (Fin 2)) := by
  rintro ⟨U, hinc⟩
  obtain ⟨a, rfl⟩ := Ultrafilter.eq_pure_of_finite U
  exact not_isSeqCountablyIncomplete_pure a hinc

end KunenExistence

end PaperLib.Ultrafilter
