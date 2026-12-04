/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation

import PaperLib.ModelTheory.MultiSorted.Compactness

/-!
# Neumann Avoidance and Multi-Sorted Disjoint Elementary Amalgamation

This module proves Neumann's hitting-set finiteness lemma and non-algebraic coordinate avoidance
lemma over algebraically closed parameter sets, and establishes the multi-sorted strong (disjoint)
elementary amalgamation theorem over algebraically closed sort-indexed subsets and substructures
(allowing empty sort carriers unconditionally). All results are proved under standard Lean axioms.

## Main results

* `PaperLib.FirstOrder.MSLanguage.exists_disjoint_elementary_amalgamation_of_acl_eq`: strong /
  disjoint elementary amalgamation over an algebraically closed sort-indexed subset `A` of `M`.
* `PaperLib.FirstOrder.MSLanguage.Substructure.exists_disjoint_elementary_amalgamation_of_acl_eq`:
  strong / disjoint elementary amalgamation over an algebraically closed `L`-substructure `A`
  of `M`.

## References

* [B. H. Neumann, *Groups Covered By Permutable Subsets*][Neumann-1954] (1954), Journal of the
  London Mathematical Society s1-29(2), 236-248, Lemma 4.1 (hitting-set / covering separation),
  doi:10.1112/jlms/s1-29.2.236.
* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, Ch. 6
  (Elementary amalgamation and algebraic closure), ISBN 0521587131.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Cambridge University
  Press, Ch. 6 (Algebraic closure and disjoint amalgamation), doi:10.1017/cbo9781139015417.

## Tags

model theory, multi-sorted logic, algebraic closure, Neumann lemma, disjoint amalgamation
-/

public section

section DisjointAmalgamation

/- Explicit universe variables parameterize symbol, sort, and structure carrier universes. -/
universe u v w w₁ w₂

namespace PaperLib.FirstOrder.MSLanguage

open _root_.FirstOrder _root_.FirstOrder.MSLanguage Set
open scoped _root_.FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

private def coordAtBVar {Γ : List S} :
    ∀ (coords : List (Σ r, BVar Γ r)) (i : Fin coords.length),
      BVar (coords.map Sigma.fst) (coords.get i).1
  | _ :: _, ⟨0, _⟩ => .zero
  | _ :: tail, ⟨i + 1, hi⟩ => .succ (coordAtBVar tail ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

private def coordListVal {M₀ : S → Type*} {Γ : List S} :
    ∀ (coords : List (Σ r, BVar Γ r)),
      (∀ i : Fin coords.length, M₀ (coords.get i).1) →
      ∀ r, BVar (coords.map Sigma.fst) r → M₀ r
  | [], _, _, u => nomatch u
  | _ :: _, f, _, .zero => f 0
  | _ :: tail, f, r, .succ u => coordListVal tail (fun i ↦ f i.succ) r u

private lemma coordListVal_coordAtBVar {M₀ : S → Type*} {Γ : List S} :
    ∀ (coords : List (Σ r, BVar Γ r))
      (f : ∀ i : Fin coords.length, M₀ (coords.get i).1) (i : Fin coords.length),
      coordListVal coords f (coords.get i).1 (coordAtBVar coords i) = f i
  | _ :: _, _, ⟨0, _⟩ => rfl
  | _ :: tail, f, ⟨i + 1, hi⟩ =>
    coordListVal_coordAtBVar tail (fun j ↦ f j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Hitting-set finiteness lemma for Neumann separation: if every `B : Finset α` of size `≤ k` is
disjoint from `S_set y` for some `y ∈ Ω`, and `S_set y` is finite for all `y`, then any family
`z : Z` of insertions `insert (ι z) (R z)` (`ι` injective, `(R z).card ≤ k`) meeting `S_set y` for
all `y ∈ Ω` is finite. -/
private lemma finite_of_hitting_insert {α β : Type*} {k : ℕ}
    (Ω : Set β) (S_set : β → Set α)
    (havoid : ∀ B : Finset α, B.card ≤ k → ∃ y ∈ Ω, ∀ a ∈ B, a ∉ S_set y) :
    ∀ (n : ℕ) {Z : Type*} (ι : Z → α) (_ : Function.Injective ι)
      (R : Z → Finset α) (_ : ∀ z, (R z).card ≤ n) (_ : n ≤ k)
      (B₀ : Finset α) (_ : B₀.card + n ≤ k)
      (_ : ∀ y ∈ Ω, (∀ a ∈ B₀, a ∉ S_set y) → ∀ z : Z, ι z ∈ S_set y ∨ ∃ a ∈ R z, a ∈ S_set y)
      (_ : ∀ y : β, (S_set y).Finite),
      Finite Z
  | 0, Z, ι, hinj, R, hR0, _, B₀, hB₀, hhit, hSfin => by
    obtain ⟨y₀, hy₀, hav₀⟩ := havoid B₀ hB₀
    have hsub : Set.range ι ⊆ S_set y₀ := by
      rintro _ ⟨z, rfl⟩
      rcases hhit y₀ hy₀ hav₀ z with hι | ⟨a, haR, _⟩
      · exact hι
      · exact absurd haR (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hR0 z)) ▸
          Finset.notMem_empty a)
    have : Finite ↥(S_set y₀) := (hSfin y₀).to_subtype
    exact Finite.of_injective (fun z : Z ↦ (⟨ι z, hsub ⟨z, rfl⟩⟩ : ↥(S_set y₀)))
      fun z₁ z₂ h ↦ hinj (Subtype.ext_iff.mp h)
  | n + 1, Z, ι, hinj, R, hRn, hnk, B₀, hB₀, hhit, hSfin => by
    classical
    obtain ⟨y₀, hy₀, hav₀⟩ := havoid B₀ (Nat.le_trans (Nat.le_add_right _ _) hB₀)
    let Z_head := { z : Z // ι z ∈ S_set y₀ }
    have h1 : Finite Z_head := by
      have : Finite ↥(S_set y₀) := (hSfin y₀).to_subtype
      exact Finite.of_injective (fun z : Z_head ↦ (⟨ι z.1, z.2⟩ : ↥(S_set y₀)))
        fun z₁ z₂ h ↦ Subtype.ext (hinj (Subtype.ext_iff.mp h))
    let F₀ : Finset α := (hSfin y₀).toFinset
    let Z_fiber (a : ↥F₀) := { z : Z // ι z ∉ S_set y₀ ∧ a.1 ∈ R z }
    have h2 : ∀ a : ↥F₀, Finite (Z_fiber a) := fun a ↦ by
      have hB_card : (insert a.1 B₀).card + n ≤ k := by
        have hins := Finset.card_insert_le a.1 B₀
        omega
      refine finite_of_hitting_insert Ω S_set havoid n
        (fun z : Z_fiber a ↦ ι z.1) (fun z₁ z₂ h ↦ Subtype.ext (hinj h))
        (fun z : Z_fiber a ↦ (R z.1).erase a.1)
        (fun z ↦ Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_erase_lt_of_mem z.2.2) (hRn z.1)))
        (Nat.le_of_succ_le hnk) (insert a.1 B₀) hB_card (fun y hy hav z ↦ ?_) hSfin
      have hav_B₀ : ∀ b ∈ B₀, b ∉ S_set y := fun b hb ↦ hav b (Finset.mem_insert_of_mem hb)
      have ha_not : a.1 ∉ S_set y := hav a.1 (Finset.mem_insert_self a.1 B₀)
      rcases hhit y hy hav_B₀ z.1 with hι | ⟨b, hbR, hbS⟩
      · exact Or.inl hι
      · have hba : b ≠ a.1 := fun heq ↦ ha_not (heq ▸ hbS)
        exact Or.inr ⟨b, Finset.mem_erase.mpr ⟨hba, hbR⟩, hbS⟩
    rw [← Set.finite_univ_iff]
    have hcov : (Set.univ : Set Z) ⊆
        Subtype.val '' (Set.univ : Set Z_head) ∪
          ⋃ a : ↥F₀, Subtype.val '' (Set.univ : Set (Z_fiber a)) := by
      intro z _
      by_cases hz : ι z ∈ S_set y₀
      · exact Or.inl ⟨⟨z, hz⟩, trivial, rfl⟩
      · rcases hhit y₀ hy₀ hav₀ z with hι | ⟨a, haR, haS⟩
        · exact absurd hι hz
        · exact Or.inr (Set.mem_iUnion.mpr
            ⟨⟨a, (hSfin y₀).mem_toFinset.mpr haS⟩, ⟨z, hz, haR⟩, trivial, rfl⟩)
    refine Set.Finite.subset (Set.Finite.union ?_ ?_) hcov
    · exact (@Set.finite_univ Z_head h1).image _
    · exact Set.finite_iUnion fun a ↦ (@Set.finite_univ (Z_fiber a) (h2 a)).image _

private def uniqueAvoidValFormula {Δ₂ Γ : List S}
    (coords : List (Σ r, BVar Γ r)) {r₀ : S} (u₀ : BVar Γ r₀)
    (Φ : L.MSBoundedFormula (BVar Δ₂) Γ) :
    L.MSBoundedFormula (BVar Δ₂) (coords.map Sigma.fst ++ [r₀]) :=
  let Λ := coords.map Sigma.fst
  let Ctx := Λ ++ [r₀]
  let Φ_s : L.MSBoundedFormula (BVar Δ₂) (Γ ++ Ctx) :=
    Φ.mapVars fun ⦃_⦄ x ↦ x.elim Sum.inl (fun u ↦ Sum.inr (BVar.inlAppend u))
  let avoidL : List (L.MSBoundedFormula (BVar Δ₂) (Γ ++ Ctx)) :=
    (List.finRange coords.length).map fun i ↦
      ∼(.equal (.var (Sum.inr (BVar.inlAppend (coords.get i).2)))
        (.var (Sum.inr (BVar.inrAppend Γ (BVar.inlAppend (coordAtBVar coords i))))))
  let eq_z : L.MSBoundedFormula (BVar Δ₂) (Γ ++ Ctx) :=
    .equal (.var (Sum.inr (BVar.inlAppend u₀)))
      (.var (Sum.inr (BVar.inrAppend Γ (BVar.inrAppend Λ .zero))))
  ((Φ_s ⊓ MSBoundedFormula.listInf avoidL).imp eq_z).alls Γ

private lemma realize_uniqueAvoidValFormula_iff {M₀ : S → Type*} [L.MSStructure M₀]
    {Δ₂ Γ : List S} (coords : List (Σ r, BVar Γ r)) {r₀ : S} (u₀ : BVar Γ r₀)
    (Φ : L.MSBoundedFormula (BVar Δ₂) Γ)
    (v₂ : ∀ r, BVar Δ₂ r → M₀ r)
    (cs : ∀ r, BVar (coords.map Sigma.fst) r → M₀ r) (z : M₀ r₀) :
    (uniqueAvoidValFormula coords u₀ Φ).Realize v₂
        (fun ⦃r⦄ w ↦ BVar.appendVals cs (fun _ q ↦ BVar.cons z BVar.elimNil q) r w) ↔
      ∀ ys : (∀ r, BVar Γ r → M₀ r),
        Φ.Realize v₂ (fun ⦃r⦄ u ↦ ys r u) →
        (∀ i : Fin coords.length,
          ys (coords.get i).1 (coords.get i).2 ≠
            cs (coords.get i).1 (coordAtBVar coords i)) →
        ys r₀ u₀ = z := by
  dsimp only [uniqueAvoidValFormula]
  rw [MSBoundedFormula.realize_alls]
  refine forall_congr' fun ys ↦ ?_
  rw [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf, MSBoundedFormula.realize_mapVars,
    MSBoundedFormula.realize_listInf, and_imp]
  refine imp_congr ?_ (imp_congr ?_ ?_)
  · refine Eq.to_iff (congrArg₂ Φ.Realize (funext fun _ ↦ funext fun _ ↦ rfl) ?_)
    funext r u; simp
  · simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    exact forall_congr' fun _ ↦ by simp
  · simp

private lemma mem_uniqueAvoidValFormula_of_avoid_list
    {M₀ : S → Type*} [L.MSStructure M₀] {Δ₂ Γ : List S}
    (v₂ : ∀ r, BVar Δ₂ r → M₀ r)
    (P' : List (Σ r, BVar Γ r × M₀ r)) {r₀ : S} (u₀ : BVar Γ r₀) (b₀ : M₀ r₀)
    (Φ : L.MSBoundedFormula (BVar Δ₂) Γ)
    (huniq_b₀ : ∀ ys : (∀ r, BVar Γ r → M₀ r),
      Φ.Realize v₂ (fun ⦃r⦄ u ↦ ys r u) →
      (∀ q ∈ P', ys q.1 q.2.1 ≠ q.2.2) → ys r₀ u₀ = b₀) :
    let coords : List (Σ r, BVar Γ r) := P'.map fun q ↦ ⟨q.1, q.2.1⟩
    ((uniqueAvoidValFormula coords u₀ Φ).exs (coords.map Sigma.fst)).Realize v₂
      (BVar.cons b₀ BVar.elimNil) := by
  let coords : List (Σ r, BVar Γ r) := P'.map fun q ↦ ⟨q.1, q.2.1⟩
  let fP' : ∀ i : Fin coords.length, M₀ (coords.get i).1 := fun i ↦
    let i' : Fin P'.length := ⟨i.1, by simpa [coords] using i.2⟩
    have hfst : (P'.get i').1 = (coords.get i).1 := by simp [coords, i']
    hfst ▸ (P'.get i').2.2
  rw [MSBoundedFormula.realize_exs]
  refine ⟨coordListVal coords fP',
    (realize_uniqueAvoidValFormula_iff coords u₀ Φ v₂ _ b₀).mpr fun ys hys hav ↦
      huniq_b₀ ys hys fun q hq ↦ ?_⟩
  obtain ⟨iP, rfl⟩ := List.mem_iff_get.mp hq
  let ic : Fin coords.length := iP.cast (by simp [coords])
  have hav_i := hav ic
  rw [coordListVal_coordAtBVar coords fP' ic] at hav_i
  have hc_eq : coords.get ic = ⟨(P'.get iP).1, (P'.get iP).2.1⟩ := by simp [coords, ic]
  have hi_eq : (⟨ic.1, _⟩ : Fin P'.length) = iP := Fin.ext rfl
  intro heq
  apply hav_i
  have hfP_eq : HEq (fP' ic) (P'.get iP).2.2 := by
    dsimp only [fP']
    generalize_proofs _ hfst
    exact (eqRec_heq hfst _).trans (by rw [hi_eq])
  have hys_heq : HEq (ys (coords.get ic).1 (coords.get ic).2)
      (ys (P'.get iP).1 (P'.get iP).2.1) :=
    congr_arg_heq (fun p : Σ r, BVar Γ r ↦ ys p.1 p.2) hc_eq
  exact eq_of_heq (hys_heq.trans ((heq_of_eq heq).trans hfP_eq.symm))

/-- **Non-Algebraic Coordinate Avoidance Lemma**: if `Φ(a₂, y)` has a realization `xm` in
`M` with every coordinate `xm r u ∉ L.acl M A r`, then for every finite list `P` of forbidden
`(r, u, c)` triples, `Φ(a₂, y)` has a realization `ys` in `M` avoiding every triple in `P`. -/
private lemma exists_realize_avoiding_list_of_not_mem_acl
    {M : S → Type w₁} [L.MSStructure M] {A : ∀ s, Set (M s)} {Δ₂ Γ : List S}
    (a₂ : ∀ r, BVar Δ₂ r → ↥(A r))
    (xm : ∀ r, BVar Γ r → M r)
    (hxm : ∀ r (u : BVar Γ r), xm r u ∉ L.acl M A r) :
    ∀ (k : ℕ) (P : List (Σ r, BVar Γ r × M r)) (_ : P.length ≤ k)
      (Φ : L.MSBoundedFormula (BVar Δ₂) Γ)
      (_ : Φ.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) (fun ⦃r⦄ u ↦ xm r u)),
      ∃ ys : ∀ r, BVar Γ r → M r,
        Φ.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) (fun ⦃r⦄ u ↦ ys r u) ∧
        ∀ q ∈ P, ys q.1 q.2.1 ≠ q.2.2
  | 0, P, hlen, Φ, hΦ => by
    cases List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact ⟨xm, hΦ, fun _ hq ↦ nomatch hq⟩
  | _ + 1, [], _, Φ, hΦ => ⟨xm, hΦ, fun _ hq ↦ nomatch hq⟩
  | k + 1, ⟨r₀, u₀, b₀⟩ :: P', hlen, Φ, hΦ => by
    classical
    have hlen' : P'.length ≤ k := Nat.le_of_succ_le_succ hlen
    by_contra hno
    -- Step 1: every realization of `Φ(a₂, ·)` avoiding `P'` is forced to take value `b₀` at `u₀`.
    have huniq_b₀ : ∀ ys : (∀ r, BVar Γ r → M r),
        Φ.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) (fun ⦃r⦄ u ↦ ys r u) →
        (∀ q ∈ P', ys q.1 q.2.1 ≠ q.2.2) → ys r₀ u₀ = b₀ := by
      intro ys hys hP'
      by_contra hne
      refine hno ⟨ys, hys, fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hne
      · exact hP' q hq'
    -- Step 2: define the `A`-definable locus `Z_def` of values forced by `|P'|` avoidances.
    let coords : List (Σ r, BVar Γ r) := P'.map fun q ↦ ⟨q.1, q.2.1⟩
    let Λ := coords.map Sigma.fst
    let θ_u : L.MSBoundedFormula (BVar Δ₂) [r₀] :=
      (uniqueAvoidValFormula coords u₀ Φ).exs Λ
    have hθ_u_iff : ∀ z : M r₀,
        θ_u.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) (BVar.cons z BVar.elimNil) ↔
          ∃ cs : ∀ r, BVar Λ r → M r,
            ∀ ys : (∀ r, BVar Γ r → M r),
              Φ.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) (fun ⦃r⦄ u ↦ ys r u) →
              (∀ i : Fin coords.length,
                ys (coords.get i).1 (coords.get i).2 ≠
                  cs (coords.get i).1 (coordAtBVar coords i)) →
              ys r₀ u₀ = z := fun z ↦ by
      dsimp only [θ_u]
      rw [MSBoundedFormula.realize_exs]
      exact exists_congr fun cs ↦ realize_uniqueAvoidValFormula_iff coords u₀ Φ _ cs z
    let Z_def : Set (M r₀) :=
      { z : M r₀ | θ_u.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) (BVar.cons z BVar.elimNil) }
    have hZ_definable : L.MSDefinable₁ A r₀ Z_def := by
      rw [msDefinable₁_iff_exists_bvar_tuple]
      exact ⟨Δ₂, fun ⦃r⦄ u₂ ↦ (a₂ r u₂).1, fun ⦃r⦄ u₂ ↦ (a₂ r u₂).2, θ_u, rfl⟩
    have hb₀_Z : b₀ ∈ Z_def :=
      mem_uniqueAvoidValFormula_of_avoid_list (fun r u₂ ↦ (a₂ r u₂).1) P' u₀ b₀ Φ huniq_b₀
    -- Step 3: apply Neumann's hitting-set finiteness lemma via the IH at `k` to bound `Z_def`.
    let α_pair := Σ r, BVar Γ r × M r
    let Ω : Set (∀ r, BVar Γ r → M r) :=
      { ys | Φ.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) (fun ⦃r⦄ u ↦ ys r u) }
    let S_set : (∀ r, BVar Γ r → M r) → Set α_pair := fun ys ↦
      { q | ys q.1 q.2.1 = q.2.2 }
    have hS_fin : ∀ ys : (∀ r, BVar Γ r → M r), (S_set ys).Finite := fun ys ↦ by
      refine ((BVar.sigmaList Γ).map fun su ↦
        (⟨su.1, su.2, ys su.1 su.2⟩ : α_pair)).toFinset.finite_toSet.subset ?_
      intro ⟨r, u, m⟩ hm
      have hm' : ys r u = m := hm
      rw [← hm', Finset.mem_coe, List.mem_toFinset, List.mem_map]
      exact ⟨⟨r, u⟩, BVar.mem_sigmaList ⟨r, u⟩, rfl⟩
    have havoid_k : ∀ B : Finset α_pair, B.card ≤ k → ∃ ys ∈ Ω, ∀ q ∈ B, q ∉ S_set ys := by
      intro B hB
      have hlenB : B.toList.length ≤ k := by rw [Finset.length_toList]; exact hB
      obtain ⟨ys, hys, hav⟩ :=
        exists_realize_avoiding_list_of_not_mem_acl a₂ xm hxm k B.toList hlenB Φ hΦ
      exact ⟨ys, hys, fun q hq ↦ hav q (Finset.mem_toList.mpr hq)⟩
    choose cs_wit hcs_wit using fun z : ↥Z_def ↦ (hθ_u_iff z.1).mp z.2
    let R_z : ↥Z_def → Finset α_pair := fun z ↦
      ((List.finRange coords.length).map fun i ↦
        (⟨(coords.get i).1, (coords.get i).2,
          cs_wit z (coords.get i).1 (coordAtBVar coords i)⟩ : α_pair)).toFinset
    have hR_card : ∀ z : ↥Z_def, (R_z z).card ≤ k := fun z ↦ by
      calc (R_z z).card ≤ ((List.finRange coords.length).map _).length := List.toFinset_card_le _
        _ = P'.length := by simp [coords]
        _ ≤ k := hlen'
    have hinj_ι : Function.Injective (fun z : ↥Z_def ↦ (⟨r₀, u₀, z.1⟩ : α_pair)) := by
      intro z₁ z₂ h
      rcases Sigma.mk.inj_iff.mp h with ⟨_, h₂⟩
      exact Subtype.ext (Prod.mk.inj (eq_of_heq h₂)).2
    have hZ_fin_sub : Finite ↥Z_def :=
      finite_of_hitting_insert Ω S_set havoid_k k
        (fun z : ↥Z_def ↦ (⟨r₀, u₀, z.1⟩ : α_pair)) hinj_ι
        R_z hR_card le_rfl ∅ (by simp)
        (fun ys hys _ z ↦ by
          by_cases hhitR : ∃ a ∈ R_z z, a ∈ S_set ys
          · exact Or.inr hhitR
          · push Not at hhitR
            refine Or.inl (hcs_wit z ys hys fun i ↦ ?_)
            have hmemR : (⟨(coords.get i).1, (coords.get i).2,
                cs_wit z (coords.get i).1 (coordAtBVar coords i)⟩ : α_pair) ∈ R_z z := by
              rw [List.mem_toFinset, List.mem_map]
              exact ⟨i, List.mem_finRange i, rfl⟩
            exact hhitR _ hmemR)
        hS_fin
    have hZ_finite : Z_def.Finite := Set.finite_coe_iff.mp hZ_fin_sub
    -- Step 4: since `xm r₀ u₀ ∉ acl(A)`, exclude `Z_def` from `Φ` and apply the IH to `P'`.
    have hxm_not_Z : xm r₀ u₀ ∉ Z_def := fun hxmZ ↦
      hxm r₀ u₀ ⟨Z_def, hZ_finite, hZ_definable, hxmZ⟩
    let θ_u_at_u₀ : L.MSBoundedFormula (BVar Δ₂) Γ :=
      θ_u.mapVars fun ⦃_⦄ x ↦ match x with
        | Sum.inl u₂ => Sum.inl u₂
        | Sum.inr .zero => Sum.inr u₀
    have hθ_at_iff : ∀ ys : (∀ r, BVar Γ r → M r),
        θ_u_at_u₀.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) (fun ⦃r⦄ u ↦ ys r u) ↔
          ys r₀ u₀ ∈ Z_def := by
      intro ys
      dsimp only [θ_u_at_u₀, Z_def]
      rw [MSBoundedFormula.realize_mapVars]
      refine Eq.to_iff (congrArg₂ θ_u.Realize (funext fun _ ↦ funext fun _ ↦ rfl) ?_)
      funext r w; cases w with | zero => rfl | succ z => exact nomatch z
    have hΦ'_xm : (Φ ⊓ ∼θ_u_at_u₀).Realize (M := M)
        (fun r u₂ ↦ (a₂ r u₂).1) (fun ⦃r⦄ u ↦ xm r u) := by
      rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_not]
      exact ⟨hΦ, fun h ↦ hxm_not_Z ((hθ_at_iff xm).mp h)⟩
    obtain ⟨ys, hys, havP'⟩ :=
      exists_realize_avoiding_list_of_not_mem_acl a₂ xm hxm k P' hlen' (Φ ⊓ ∼θ_u_at_u₀) hΦ'_xm
    rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_not, hθ_at_iff] at hys
    have hys_ne_b₀ : ys r₀ u₀ ≠ b₀ := fun heq ↦ hys.2 (heq ▸ hb₀_Z)
    refine hno ⟨ys, hys.1, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hys_ne_b₀
    · exact havP' q hq'

private def blockCtx : ℕ → List S → List S
  | 0, _ => []
  | m + 1, Γ => Γ ++ blockCtx m Γ

private def inBlock : ∀ {m : ℕ} {Γ : List S} (_ : Fin m) {r : S},
    BVar Γ r → BVar (blockCtx m Γ) r
  | _ + 1, _, ⟨0, _⟩, _, u => BVar.inlAppend u
  | _ + 1, Γ, ⟨j + 1, hj⟩, _, u =>
    BVar.inrAppend Γ (inBlock ⟨j, Nat.lt_of_succ_lt_succ hj⟩ u)

private def blockVal {M₀ : S → Type*} :
    ∀ {m : ℕ} {Γ : List S}, (Fin m → ∀ r, BVar Γ r → M₀ r) →
      ∀ r, BVar (blockCtx m Γ) r → M₀ r
  | 0, _, _, _, w => nomatch w
  | _ + 1, _, vs, r, w =>
    BVar.appendVals (vs 0) (blockVal (fun j ↦ vs j.succ)) r w

private lemma blockVal_inBlock {M₀ : S → Type*} :
    ∀ {m : ℕ} {Γ : List S} (vs : Fin m → ∀ r, BVar Γ r → M₀ r) (j : Fin m)
      {r : S} (u : BVar Γ r),
      blockVal vs r (inBlock j u) = vs j r u
  | _ + 1, _, vs, ⟨0, _⟩, _, u => BVar.appendVals_inlAppend _ _ u
  | _ + 1, _, vs, ⟨j + 1, hj⟩, _, u => by
    dsimp only [blockVal, inBlock]
    rw [BVar.appendVals_inrAppend]
    exact blockVal_inBlock (fun i ↦ vs i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ u

private def coordDisjointFormula {α₀ : S → Type*} (m : ℕ) (Γ : List S) :
    L.MSBoundedFormula α₀ (blockCtx m Γ ++ []) :=
  let pairs := ((List.finRange m).product (List.finRange m)).filter (fun p ↦ decide (p.1 ≠ p.2))
  MSBoundedFormula.listInf (pairs.flatMap fun pq ↦
    (BVar.sigmaList Γ).map fun su ↦
      ∼(MSBoundedFormula.equal (.var (Sum.inr (BVar.inlAppend (inBlock pq.1 su.2))))
        (.var (Sum.inr (BVar.inlAppend (inBlock pq.2 su.2))))))

private lemma realize_coordDisjointFormula_iff {M₀ : S → Type*} [L.MSStructure M₀]
    {α₀ : S → Type*} (m : ℕ) (Γ : List S) (v₀ : ∀ r, α₀ r → M₀ r)
    (ws : ∀ r, BVar (blockCtx m Γ) r → M₀ r) :
    (coordDisjointFormula (L := L) m Γ).Realize v₀
        (fun ⦃r⦄ w ↦ BVar.appendVals ws (fun _ z ↦ BVar.elimNil z) r w) ↔
      ∀ {r : S} (u : BVar Γ r), Function.Injective (fun j : Fin m ↦ ws r (inBlock j u)) := by
  dsimp only [coordDisjointFormula]
  rw [MSBoundedFormula.realize_listInf]
  refine ⟨fun h r u i j hij ↦ ?_, fun hinj ξ hξ ↦ ?_⟩
  · by_contra hne
    have hpq : (i, j) ∈ ((List.finRange m).product (List.finRange m)).filter
        (fun p ↦ decide (p.1 ≠ p.2)) :=
      List.mem_filter.mpr ⟨List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩,
        decide_eq_true hne⟩
    have hf := h (∼(MSBoundedFormula.equal
        (.var (Sum.inr (BVar.inlAppend (inBlock i u))))
        (.var (Sum.inr (BVar.inlAppend (inBlock j u))))))
      (List.mem_flatMap.mpr ⟨(i, j), hpq,
        List.mem_map.mpr ⟨(⟨r, u⟩ : Σ s, BVar Γ s), BVar.mem_sigmaList ⟨r, u⟩, rfl⟩⟩)
    simp only [MSBoundedFormula.realize_not, MSBoundedFormula.realize_equal, MSTerm.realize_var,
      Sum.elim_inr, BVar.appendVals_inlAppend] at hf
    exact hf hij
  · rcases List.mem_flatMap.mp hξ with ⟨⟨i, j⟩, hpq, hmap⟩
    rw [List.mem_filter, decide_eq_true_eq] at hpq
    rcases List.mem_map.mp hmap with ⟨⟨r, u⟩, _, rfl⟩
    simp only [MSBoundedFormula.realize_not, MSBoundedFormula.realize_equal, MSTerm.realize_var,
      Sum.elim_inr, BVar.appendVals_inlAppend]
    exact fun heq ↦ hpq.2 (hinj u heq)

private lemma exists_coord_disjoint_tuples_of_not_mem_acl
    {M : S → Type w₁} [L.MSStructure M] {A : ∀ s, Set (M s)} {Δ₂ Γ : List S}
    (a₂ : ∀ r, BVar Δ₂ r → ↥(A r))
    (xm : ∀ r, BVar Γ r → M r)
    (hxm : ∀ r (u : BVar Γ r), xm r u ∉ L.acl M A r)
    (Φ : L.MSBoundedFormula (BVar Δ₂) Γ)
    (hΦ : Φ.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) (fun ⦃r⦄ u ↦ xm r u)) :
    ∀ m : ℕ, ∃ vs : Fin m → ∀ r, BVar Γ r → M r,
      (∀ j : Fin m, Φ.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) (fun ⦃r⦄ u ↦ vs j r u)) ∧
      (∀ {r : S} (u : BVar Γ r), Function.Injective (fun j : Fin m ↦ vs j r u))
  | 0 => ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun _ j ↦ j.elim0⟩
  | m + 1 => by
    obtain ⟨vs', hvs'_real, hvs'_inj⟩ :=
      exists_coord_disjoint_tuples_of_not_mem_acl a₂ xm hxm Φ hΦ m
    let P : List (Σ r, BVar Γ r × M r) :=
      (List.finRange m).flatMap fun j ↦
        (BVar.sigmaList Γ).map fun su ↦ ⟨su.1, su.2, vs' j su.1 su.2⟩
    obtain ⟨ys, hys, hav⟩ :=
      exists_realize_avoiding_list_of_not_mem_acl a₂ xm hxm P.length P le_rfl Φ hΦ
    refine ⟨Fin.cases ys vs', Fin.cases hys hvs'_real, fun {r} u i₁ i₂ ↦ ?_⟩
    refine i₁.cases ?_ (fun j₁ ↦ ?_) <;> refine i₂.cases ?_ (fun j₂ ↦ ?_)
    · exact fun _ ↦ rfl
    · intro heq; exfalso
      simp only [Fin.cases_zero, Fin.cases_succ] at heq
      refine hav ⟨r, u, vs' j₂ r u⟩ ?_ heq
      exact List.mem_flatMap.mpr ⟨j₂, List.mem_finRange j₂,
        List.mem_map.mpr ⟨⟨r, u⟩, BVar.mem_sigmaList ⟨r, u⟩, rfl⟩⟩
    · intro heq; exfalso
      simp only [Fin.cases_zero, Fin.cases_succ] at heq
      refine hav ⟨r, u, vs' j₁ r u⟩ ?_ heq.symm
      exact List.mem_flatMap.mpr ⟨j₁, List.mem_finRange j₁,
        List.mem_map.mpr ⟨⟨r, u⟩, BVar.mem_sigmaList ⟨r, u⟩, rfl⟩⟩
    · intro heq
      simp only [Fin.cases_succ] at heq
      exact congrArg Fin.succ (hvs'_inj u heq)

/-- **Strong / Disjoint Elementary Amalgamation over Algebraically Closed Sets**: if
`A : ∀ s, Set (M s)` is algebraically closed in `M` in every sort
(`∀ s, L.acl M A s = A s`) and `f : ∀ s, ↥(A s) → N s` is partial elementary into `N`, then there
exist an `L`-structure `N'` in `Type (max u v w w₁ w₂)`, an elementary extension
`j : N ↪ₑ[L] N'`, and an elementary embedding `f' : M ↪ₑ[L] N'` extending `f` such that for every
sort `s`, `Set.range (f' s) ∩ Set.range (j s) = f' s '' A s` (disjointness outside `A`). -/
theorem exists_disjoint_elementary_amalgamation_of_acl_eq
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {A : ∀ s, Set (M s)} (hacl : ∀ s, L.acl M A s = A s)
    {f : ∀ s, ↥(A s) → N s} (hf : IsPartialElementary L f) :
    ∃ (N' : S → Type (max u v w w₁ w₂)) (inst' : L.MSStructure N')
      (j : @ElementaryEmbedding S L N N' _ inst')
      (f' : @ElementaryEmbedding S L M N' _ inst'),
      (∀ s (a : ↥(A s)), f' s a.1 = j s (f s a)) ∧
      (∀ s, Set.range (f' s) ∩ Set.range (j s) = f' s '' A s) := by
  classical
  -- Step 1: form the amalgamation base theory plus disjointness sentences outside `A`.
  let β : S → Type (max w₁ w₂) := fun s ↦ N s ⊕ M s
  let neqLinks : Set L[[β]].MSSentence :=
    { χ | ∃ (s : S) (x : M s) (_ : x ∉ A s) (y : N s),
        χ = ∼(MSBoundedFormula.equal
          (conTerm (L := L) (α := β) (Sum.inr x))
          (conTerm (L := L) (α := β) (Sum.inl y))) }
  -- Step 2: prove satisfiability via multi-sorted compactness and coordinate-disjoint realizations.
  have hsat : (amalgBaseTheory (L := L) f ∪ neqLinks).IsSatisfiable := by
    rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    let F_neq : Finset L[[β]].MSSentence := F.filter (· ∈ neqLinks)
    have hcne : ∀ χ : ↥F_neq, ∃ q : Σ s : S, { x : M s // x ∉ A s } × N s,
        χ.1 = ∼(MSBoundedFormula.equal
          (conTerm (L := L) (α := β) (Sum.inr q.2.1.1))
          (conTerm (L := L) (α := β) (Sum.inl q.2.2))) :=
      fun χ ↦ let ⟨s, x, hx, y, hy⟩ := (Finset.mem_filter.mp χ.2).2; ⟨⟨s, ⟨x, hx⟩, y⟩, hy⟩
    choose qf hqf_eq using hcne
    let extraOut : List (Σ r, { x : M r // x ∉ A r }) :=
      F_neq.attach.toList.map fun χ ↦ ⟨(qf χ).1, (qf χ).2.1⟩
    obtain ⟨Δ₁, Δ₂, m₁_sub, a₂, θ₀, hθ₀_M, hextra, hbuild⟩ :=
      exists_amalg_step_formula f hf F extraOut
    have hm₁_not_acl : ∀ r (u : BVar Δ₁ r), (m₁_sub r u).1 ∉ L.acl M A r := by
      intro r u; rw [hacl r]; exact (m₁_sub r u).2
    let m_req := F_neq.card + 1
    obtain ⟨vsM, hvsM_real, hvsM_inj⟩ :=
      exists_coord_disjoint_tuples_of_not_mem_acl a₂ (fun r u ↦ (m₁_sub r u).1)
        hm₁_not_acl θ₀ hθ₀_M m_req
    let multiBody : L.MSBoundedFormula (BVar Δ₂) (blockCtx m_req Δ₁ ++ []) :=
      coordDisjointFormula m_req Δ₁ ⊓
        MSBoundedFormula.listInf ((List.finRange m_req).map fun j ↦
          θ₀.mapVars fun ⦃_⦄ x ↦ x.elim Sum.inl (fun u ↦ Sum.inr (BVar.inlAppend (inBlock j u))))
    let multiEx : L.MSFormula (BVar Δ₂) := multiBody.exs (blockCtx m_req Δ₁)
    have hmulti_M : multiEx.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).1) := by
      rw [MSFormula.realize_iff, MSBoundedFormula.realize_exs]
      refine ⟨blockVal vsM, ?_⟩
      rw [MSBoundedFormula.realize_inf]
      refine ⟨(realize_coordDisjointFormula_iff m_req Δ₁ _ (blockVal vsM)).mpr fun u ↦ ?_, ?_⟩
      · simpa [blockVal_inBlock] using hvsM_inj u
      · rw [MSBoundedFormula.realize_listInf]
        intro ξ hξ
        rcases List.mem_map.mp hξ with ⟨j, _, rfl⟩
        rw [MSBoundedFormula.realize_mapVars]
        refine Eq.mp (congrArg₂ θ₀.Realize (funext fun _ ↦ funext fun _ ↦ rfl) ?_) (hvsM_real j)
        funext r u; simp [blockVal_inBlock]
    -- Step 3: transfer the `(|F_neq| + 1)`-tuple formula to `N` and pick a block avoiding `F_neq`.
    have hmulti_N : multiEx.Realize (M := N) (fun r u₂ ↦ f r (a₂ r u₂)) :=
      (hf multiEx a₂).mp hmulti_M
    rw [MSFormula.realize_iff, MSBoundedFormula.realize_exs] at hmulti_N
    obtain ⟨wsN, hwsN⟩ := hmulti_N
    rw [MSBoundedFormula.realize_inf] at hwsN
    rcases hwsN with ⟨hwsN_disj, hwsN_all⟩
    have hinj_N : ∀ {r : S} (u : BVar Δ₁ r),
        Function.Injective (fun j : Fin m_req ↦ wsN r (inBlock j u)) :=
      (realize_coordDisjointFormula_iff m_req Δ₁ _ wsN).mp hwsN_disj
    have hu_neq : ∀ χ : ↥F_neq,
        ∃ u₁ : BVar Δ₁ (qf χ).1, (m₁_sub (qf χ).1 u₁).1 = (qf χ).2.1.1 := fun χ ↦
      hextra ⟨(qf χ).1, (qf χ).2.1⟩
        (List.mem_map.mpr ⟨χ, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
    choose u_neq hu_neq_eq using hu_neq
    have hex_good : ∃ j₀ : Fin m_req, ∀ χ : ↥F_neq,
        wsN (qf χ).1 (inBlock j₀ (u_neq χ)) ≠ (qf χ).2.2 := by
      by_contra hall_bad
      push Not at hall_bad
      choose bad_χ hbad_χ using hall_bad
      have hinj_bad : Function.Injective bad_χ := fun j₁ j₂ hj ↦ by
        have h₁ := hbad_χ j₁
        have h₂ := hbad_χ j₂
        rw [hj] at h₁
        exact hinj_N (u_neq (bad_χ j₂)) (h₁.trans h₂.symm)
      have hcard_le := Fintype.card_le_of_injective bad_χ hinj_bad
      rw [Fintype.card_fin, Fintype.card_coe] at hcard_le
      exact Nat.not_succ_le_self F_neq.card hcard_le
    obtain ⟨j₀, hj₀_good⟩ := hex_good
    let n₁ : ∀ r, BVar Δ₁ r → N r := fun r u ↦ wsN r (inBlock j₀ u)
    rw [MSBoundedFormula.realize_listInf] at hwsN_all
    have hj₀_θ : θ₀.Realize (M := N) (fun r u₂ ↦ f r (a₂ r u₂)) (fun ⦃r⦄ u ↦ n₁ r u) := by
      have hj₀ := hwsN_all _ (List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, rfl⟩)
      rw [MSBoundedFormula.realize_mapVars] at hj₀
      refine Eq.mp (congrArg₂ θ₀.Realize (funext fun _ ↦ funext fun _ ↦ rfl) ?_) hj₀
      funext r u; simp [n₁]
    obtain ⟨valM, hvalM_u₁, hmod_base⟩ := hbuild n₁ hj₀_θ
    let instNβ : L[[β]].MSStructure N :=
      MSStructure.withConstants (L := L) (fun r ↦ Sum.elim id (valM r))
    refine MSTheory.isSatisfiable_of_models (L := L[[β]]) N fun χ hχ ↦ ?_
    rcases hF hχ with hbase | hFneq
    · exact hmod_base χ hχ hbase
    · have hχneq : χ ∈ F_neq := Finset.mem_filter.mpr ⟨hχ, hFneq⟩
      let χ_s : ↥F_neq := ⟨χ, hχneq⟩
      have heq_χ : χ = _ := hqf_eq χ_s
      rw [heq_χ, MSSentence.realize_not, MSSentence.realize_iff, MSBoundedFormula.realize_equal,
        realize_conTerm, realize_conTerm]
      have hne : valM (qf χ_s).1 (qf χ_s).2.1.1 ≠ (qf χ_s).2.2 := by
        rw [← hu_neq_eq χ_s, hvalM_u₁]
        exact hj₀_good χ_s
      simpa using hne
  -- Step 4: extract the amalgamating embeddings and verify disjointness outside `A`.
  obtain ⟨N', inst'β, hN'⟩ := hsat
  obtain ⟨j, f', hj_eq, hf'_eq, hcomm⟩ :=
    extract_amalg_embeddings_of_models f inst'β (fun χ hχ ↦ hN' χ (Or.inl hχ))
  refine ⟨N', (L.lhomWithConstants β).reduct N', j, f', hcomm, fun s ↦ Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    by_cases hx : x ∈ A s
    · exact ⟨x, hx, rfl⟩
    · exfalso
      let instN'β := inst'β
      have hneq' := hN' _ (Or.inr ⟨s, x, hx, y, rfl⟩)
      rw [MSSentence.realize_not, MSSentence.realize_iff, MSBoundedFormula.realize_equal,
        realize_conTerm, realize_conTerm, ← hf'_eq, ← hj_eq] at hneq'
      exact hneq' hy.symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, ⟨f s ⟨x, hx⟩, (hcomm s ⟨x, hx⟩).symm⟩⟩

/-- Substructure convenience form of `exists_disjoint_elementary_amalgamation_of_acl_eq` over an
`acl`-closed substructure `A : L.Substructure M`. -/
theorem Substructure.exists_disjoint_elementary_amalgamation_of_acl_eq
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (A : L.Substructure M) (hacl : ∀ s, L.acl M A.carrier s = A.carrier s)
    {f : A.Carrier ↪[L] N} (hf : IsPartialElementary L f) :
    ∃ (N' : S → Type (max u v w w₁ w₂)) (inst' : L.MSStructure N')
      (j : @ElementaryEmbedding S L N N' _ inst')
      (f' : @ElementaryEmbedding S L M N' _ inst'),
      (∀ s (a : A.Carrier s), f' s a.1 = j s (f s a)) ∧
      (∀ s, Set.range (f' s) ∩ Set.range (j s) = f' s '' A.carrier s) :=
  PaperLib.FirstOrder.MSLanguage.exists_disjoint_elementary_amalgamation_of_acl_eq hacl hf

end PaperLib.FirstOrder.MSLanguage

end DisjointAmalgamation
