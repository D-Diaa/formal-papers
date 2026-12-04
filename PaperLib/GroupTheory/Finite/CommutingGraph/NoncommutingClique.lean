module

public import PaperLib.GroupTheory.Finite.CommutingGraph.TotalCommuting
public import Mathlib.GroupTheory.Index

import PaperLib.GroupTheory.Geometric.WreathProduct.ICC
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Zorn

/-!
# B. H. Neumann's Coset Covering Lemma and Non-Commuting Clique Theorem

This module proves B. H. Neumann's 1954 coset covering lemma and B. H. Neumann's 1976 answer to
Paul Erdős's problem characterizing groups whose total non-commuting graphs have bounded finite
clique size or no infinite cliques, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Neumann's coset covering lemma (`PaperLib.Group.neumann_coset_cover`,
   `PaperLib.Group.not_cover_by_infinite_index_cosets`)**: no group can be covered by finitely many
   left cosets of infinite-index subgroups; in any finite left-coset cover
   `G = ⋃ i ∈ s, g i • H i`, the subcollection of cosets whose subgroups have finite index
   (`(H i).index ≠ 0`) already covers `G`.
2. **Neumann's non-commuting clique theorem
   (`PaperLib.Group.exists_cliqueFree_totalNoncommutingGraph_iff`,
   `PaperLib.Group.forall_infinite_exists_commute_iff`)**: for any group `G`,
   `PaperLib.Group.totalNoncommutingGraph G` has bounded clique size (`∃ n, CliqueFree (n + 1)`),
   equivalently contains no infinite clique (every infinite subset of `G` contains two distinct
   commuting elements), if and only if `(Subgroup.center G).index ≠ 0` (via the canonical FC-center
   `_root_.Group.fcCenter G` from `PaperLib.GroupTheory.Geometric.WreathProduct.ICC`). Moreover,
   when `(Subgroup.center G).index ≠ 0`, `PaperLib.Group.totalNoncommutingGraph G` is
   `((Subgroup.center G).index + 1)`-clique-free.

## Main definitions

None (results are proved directly on `PaperLib.Group.totalNoncommutingGraph`, `Subgroup.index`,
and `_root_.Group.fcCenter`).

## Main results

* `PaperLib.Group.not_cover_by_infinite_index_cosets`, `PaperLib.Group.neumann_coset_cover`.
* `PaperLib.Group.cliqueFree_totalNoncommutingGraph_of_center_index_ne_zero`,
  `PaperLib.Group.center_index_ne_zero_of_cliqueFree_totalNoncommutingGraph`,
  `PaperLib.Group.exists_cliqueFree_totalNoncommutingGraph_iff`,
  `PaperLib.Group.center_index_ne_zero_of_forall_infinite_exists_commute`,
  `PaperLib.Group.forall_infinite_exists_commute_iff`.

## References

* B. H. Neumann, *Groups covered by permutable subsets*, J. London Math. Soc. **s1-29** (1954),
  no. 2, 236–248, `doi:10.1112/jlms/s1-29.2.236`.
* B. H. Neumann, *A problem of Paul Erdős on groups*, J. Aust. Math. Soc. **21** (1976), no. 4,
  467–472, `doi:10.1017/s1446788700019303`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer, New York, 1996,
  `doi:10.1007/978-1-4419-8594-1`.

## Tags

coset covering, FC-center, non-commuting graph, clique-free, Neumann's theorem
-/

public section

namespace PaperLib

open scoped Pointwise

/-! ### 1. B. H. Neumann's Coset Covering Lemma (1954) -/

namespace Group

section CosetCover

variable {G : Type*} [Group G]

private lemma not_cover_infinite_index_aux :
    ∀ (n : ℕ) {ι : Type*} (s : Finset ι) (g : ι → G) (H : ι → _root_.Subgroup G),
      (∀ i ∈ s, (H i).index = 0) →
      (by classical exact (s.image H).card ≤ n) →
      ¬ (∀ x : G, ∃ i ∈ s, x ∈ g i • (H i : Set G))
  | 0, _, s, _, H, _, hcard, hcov => by
    classical
    obtain ⟨i, hi, _⟩ := hcov 1
    have hpos : 0 < (s.image H).card := Finset.card_pos.mpr ⟨H i, Finset.mem_image_of_mem H hi⟩
    omega
  | n + 1, ι, s, g, H, hinf, hcard, hcov => by
    classical
    obtain ⟨i₀, hi₀, _⟩ := hcov 1
    let K : _root_.Subgroup G := H i₀
    have hK_mem : K ∈ s.image H := Finset.mem_image_of_mem H hi₀
    have hnot_fin : ¬ Finite (G ⧸ K) :=
      fun hfin ↦ _root_.Subgroup.index_ne_zero_iff_finite.mpr hfin (hinf i₀ hi₀)
    have : Infinite (G ⧸ K) := not_finite_iff_infinite.mp hnot_fin
    let A : Finset ι := s.filter fun i ↦ H i = K
    let B : Finset ι := s.filter fun i ↦ H i ≠ K
    obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset
      (A.image fun i ↦ (QuotientGroup.mk (g i) : G ⧸ K))
    induction q using Quotient.inductionOn' with | _ y =>
    have hy_cover : ∀ k : K, ∃ j ∈ B, y * (k : G) ∈ g j • (H j : Set G) := by
      intro k
      obtain ⟨j, hj, hmem⟩ := hcov (y * k.1)
      by_cases hjK : H j = K
      · exfalso
        rw [hjK] at hmem
        rcases hmem with ⟨k', hk', heq⟩
        change g j * k' = y * k.1 at heq
        have hmk : (QuotientGroup.mk y : G ⧸ K) = QuotientGroup.mk (g j) := by
          apply QuotientGroup.eq.mpr
          have hy_eq : y⁻¹ * g j = k.1 * (k')⁻¹ := by
            calc y⁻¹ * g j = y⁻¹ * (y * k.1 * (k')⁻¹) := by rw [← heq, mul_inv_cancel_right]
              _ = k.1 * (k')⁻¹ := by group
          rw [hy_eq]
          exact K.mul_mem k.2 (K.inv_mem hk')
        exact hq (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hjK⟩, hmk.symm⟩)
      · exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjK⟩, hmem⟩
    let ι' := {j : ι // j ∈ B} ⊕ ({i : ι // i ∈ A} × {j : ι // j ∈ B})
    let s' : Finset ι' := Finset.univ
    let g' : ι' → G := Sum.elim (fun j ↦ g j.1) (fun p ↦ g p.1.1 * y⁻¹ * g p.2.1)
    let H' : ι' → _root_.Subgroup G := Sum.elim (fun j ↦ H j.1) (fun p ↦ H p.2.1)
    have hinf' : ∀ u ∈ s', (H' u).index = 0 := by
      rintro (⟨j, hj⟩ | ⟨_, ⟨j, hj⟩⟩) _ <;> exact hinf j (Finset.mem_filter.mp hj).1
    have hsub : s'.image H' ⊆ (s.image H).erase K := by
      intro L hL
      rcases Finset.mem_image.mp hL with ⟨⟨j, hj⟩ | ⟨_, ⟨j, hj⟩⟩, _, rfl⟩ <;>
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp hj).2, Finset.mem_image_of_mem H (Finset.mem_filter.mp hj).1⟩
    have hcard' : (s'.image H').card ≤ n := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_of_mem hK_mem
      have hpos : 0 < (s.image H).card := Finset.card_pos.mpr ⟨K, hK_mem⟩
      omega
    have hcov' : ∀ x : G, ∃ u ∈ s', x ∈ g' u • (H' u : Set G) := by
      intro x
      obtain ⟨i, hi, hx⟩ := hcov x
      by_cases hiK : H i = K
      · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨hi, hiK⟩
        rw [hiK] at hx
        rcases hx with ⟨k, hk, rfl⟩
        obtain ⟨j, hjB, hyk⟩ := hy_cover ⟨k, hk⟩
        rcases hyk with ⟨h, hh, hyk_eq⟩
        change g j * h = y * k at hyk_eq
        refine ⟨Sum.inr (⟨i, hiA⟩, ⟨j, hjB⟩), Finset.mem_univ _, h, hh, ?_⟩
        dsimp [g']
        calc g i * y⁻¹ * g j * h = g i * y⁻¹ * (g j * h) := by group
          _ = g i * y⁻¹ * (y * k) := by rw [← hyk_eq]
          _ = g i * k := by group
      · exact ⟨Sum.inl ⟨i, Finset.mem_filter.mpr ⟨hi, hiK⟩⟩, Finset.mem_univ _, hx⟩
    exact not_cover_infinite_index_aux n s' g' H' hinf' hcard' hcov'

/-- No group `G` can be covered by finitely many left cosets of infinite-index subgroups. -/
theorem not_cover_by_infinite_index_cosets {ι : Type*} (s : Finset ι) (g : ι → G)
    (H : ι → _root_.Subgroup G) (hinf : ∀ i ∈ s, (H i).index = 0) :
    ¬ (∀ x : G, ∃ i ∈ s, x ∈ g i • (H i : Set G)) := by
  classical
  exact not_cover_infinite_index_aux (s.image H).card s g H hinf le_rfl

private lemma index_biInf_ne_zero {ι : Type*} (s : Finset ι) (H : ι → _root_.Subgroup G)
    (hfin : ∀ i ∈ s, (H i).index ≠ 0) : (⨅ i ∈ s, H i).index ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.iInf_insert]
    exact _root_.Subgroup.index_inf_ne_zero (hfin a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))

/-- **B. H. Neumann's Coset Covering Lemma (1954)**: if a group `G` is covered by a finite family
of left cosets `⋃ i ∈ s, g i • H i`, then `G` is already covered by the subcollection of cosets
whose subgroups have finite index (`(H i).index ≠ 0`). -/
theorem neumann_coset_cover {ι : Type*} (s : Finset ι) (g : ι → G) (H : ι → _root_.Subgroup G)
    (hcov : ∀ x : G, ∃ i ∈ s, x ∈ g i • (H i : Set G)) (x : G) :
    ∃ i ∈ s, (H i).index ≠ 0 ∧ x ∈ g i • (H i : Set G) := by
  classical
  by_contra hnot
  push Not at hnot
  let sFin : Finset ι := s.filter fun i ↦ (H i).index ≠ 0
  let sInf : Finset ι := s.filter fun i ↦ (H i).index = 0
  let N : _root_.Subgroup G := ⨅ i ∈ sFin, H i
  have hN_idx : N.index ≠ 0 :=
    index_biInf_ne_zero sFin H fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hN_fin : Finite (G ⧸ N) := _root_.Subgroup.index_ne_zero_iff_finite.mp hN_idx
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  have hxN_inf : ∀ n : N, ∃ j ∈ sInf, x * n.1 ∈ g j • (H j : Set G) := by
    intro n
    obtain ⟨j, hj, hmem⟩ := hcov (x * n.1)
    by_cases hj0 : (H j).index = 0
    · exact ⟨j, Finset.mem_filter.mpr ⟨hj, hj0⟩, hmem⟩
    · exfalso
      have hjFin : j ∈ sFin := Finset.mem_filter.mpr ⟨hj, hj0⟩
      have hN_le : N ≤ H j := iInf₂_le j hjFin
      rcases hmem with ⟨h, hh, heq⟩
      change g j * h = x * n.1 at heq
      have hx_mem : x ∈ g j • (H j : Set G) := by
        refine ⟨h * n.1⁻¹, (H j).mul_mem hh ((H j).inv_mem (hN_le n.2)), ?_⟩
        calc g j * (h * n.1⁻¹) = (g j * h) * n.1⁻¹ := by group
          _ = (x * n.1) * n.1⁻¹ := by rw [← heq]
          _ = x := by group
      exact hnot j hj hj0 hx_mem
  let rep : G ⧸ N → G := fun q ↦ Quotient.out q
  let ι' := (G ⧸ N) × {j : ι // j ∈ sInf}
  let g' : ι' → G := fun p ↦ rep p.1 * x⁻¹ * g p.2.1
  let H' : ι' → _root_.Subgroup G := fun p ↦ H p.2.1
  have hinf' : ∀ p ∈ (Finset.univ : Finset ι'), (H' p).index = 0 :=
    fun p _ ↦ (Finset.mem_filter.mp p.2.2).2
  refine not_cover_by_infinite_index_cosets Finset.univ g' H' hinf' fun z ↦ ?_
  let q : G ⧸ N := QuotientGroup.mk z
  have hrel : (rep q)⁻¹ * z ∈ N := QuotientGroup.eq.mp (Quotient.out_eq' q)
  obtain ⟨j, hjInf, hmem⟩ := hxN_inf ⟨(rep q)⁻¹ * z, hrel⟩
  rcases hmem with ⟨h, hh, heq⟩
  change g j * h = x * ((rep q)⁻¹ * z) at heq
  refine ⟨(q, ⟨j, hjInf⟩), Finset.mem_univ _, h, hh, ?_⟩
  dsimp [g']
  calc rep q * x⁻¹ * g j * h = rep q * x⁻¹ * (g j * h) := by group
    _ = rep q * x⁻¹ * (x * ((rep q)⁻¹ * z)) := by rw [← heq]
    _ = z := by group

end CosetCover

end Group

/-! ### 2. B. H. Neumann's Non-Commuting Clique Theorem (1976) -/

namespace Group

section NeumannNoncommuting

variable {G : Type*} [Group G]

/-- If `(Subgroup.center G).index ≠ 0`, then `PaperLib.Group.totalNoncommutingGraph G` contains no
clique of size `(Subgroup.center G).index + 1` (by pigeonhole on cosets of `Subgroup.center G`). -/
theorem cliqueFree_totalNoncommutingGraph_of_center_index_ne_zero
    (hZ : (_root_.Subgroup.center G).index ≠ 0) :
    (totalNoncommutingGraph G).CliqueFree ((_root_.Subgroup.center G).index + 1) := by
  classical
  have hfin : Finite (G ⧸ _root_.Subgroup.center G) :=
    _root_.Subgroup.index_ne_zero_iff_finite.mp hZ
  let _ : Fintype (G ⧸ _root_.Subgroup.center G) := Fintype.ofFinite (G ⧸ _root_.Subgroup.center G)
  intro s ⟨hclique, hcard⟩
  have hlt : Fintype.card (G ⧸ _root_.Subgroup.center G) < s.card := by
    have hidx : (_root_.Subgroup.center G).index =
        Fintype.card (G ⧸ _root_.Subgroup.center G) := by
      rw [_root_.Subgroup.index, Nat.card_eq_fintype_card]
    omega
  obtain ⟨x, y, hxy, hmk⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun u : s ↦ (QuotientGroup.mk u.1 : G ⧸ _root_.Subgroup.center G))
      (by simpa using hlt)
  have hmem : x.1⁻¹ * y.1 ∈ _root_.Subgroup.center G := QuotientGroup.eq.mp hmk
  have hcomm : Commute x.1 y.1 := by
    have hy_eq : y.1 = x.1 * (x.1⁻¹ * y.1) := by group
    rw [hy_eq]
    exact (Commute.refl x.1).mul_right (_root_.Subgroup.mem_center_iff.mp hmem x.1)
  exact hclique x.2 y.2 (Subtype.coe_ne_coe.mpr hxy) hcomm

private lemma centralizer_index_ne_zero_of_mem_fcCenter {x : G} (hx : x ∈ _root_.Group.fcCenter G) :
    (_root_.Subgroup.centralizer ({x} : Set G)).index ≠ 0 :=
  _root_.Subgroup.finiteIndex_iff.mp (_root_.Group.mem_fcCenter_iff_centralizer_finiteIndex.mp hx)

private lemma exists_infinite_noncommuting_of_fcCenter_ne_top
    (hnot : _root_.Group.fcCenter G ≠ ⊤) :
    ∃ S : Set G, S.Infinite ∧ (totalNoncommutingGraph G).IsClique S := by
  classical
  let P : Set (Set G) :=
    {S : Set G | S ⊆ (_root_.Group.fcCenter G : Set G)ᶜ ∧ (totalNoncommutingGraph G).IsClique S}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · exact Set.sUnion_subset fun s hs ↦ (hcP hs).1
    · intro x ⟨s₁, hs₁, hx⟩ y ⟨s₂, hs₂, hy⟩ hxy
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hcP hs₂).2 (h12 hx) hy hxy
      · exact (hcP hs₁).2 hx (h21 hy) hxy
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : G, x₀ ∉ _root_.Group.fcCenter G := by
    by_contra hall; push Not at hall; exact hnot ((_root_.Subgroup.eq_top_iff' _).mpr hall)
  obtain ⟨M, hM_max⟩ := zorn_subset P hchain
  rcases hM_max.prop with ⟨hM_sub, hM_cl⟩
  refine ⟨M, fun hM_fin ↦ ?_, hM_cl⟩
  let Y : Finset G := hM_fin.toFinset
  let fam : Option G → _root_.Subgroup G :=
    fun u ↦ Option.elim u (_root_.Group.fcCenter G)
      fun y ↦ _root_.Subgroup.centralizer ({y} : Set G)
  have hcov : ∀ x : G, ∃ u ∈ (insert (none : Option G) (Y.image some)),
      x ∈ (1 : G) • (fam u : Set G) := by
    intro x
    by_cases hxFC : x ∈ _root_.Group.fcCenter G
    · exact ⟨none, Finset.mem_insert_self _ _, by simpa [fam] using hxFC⟩
    · by_cases hcomm_some : ∃ y ∈ M, Commute y x
      · obtain ⟨y, hyM, hcomm⟩ := hcomm_some
        refine ⟨some y, Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (hM_fin.mem_toFinset.mpr hyM)), ?_⟩
        simp only [fam, Option.elim_some, one_smul, SetLike.mem_coe,
          _root_.Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
        exact hcomm.eq
      · push Not at hcomm_some
        have hxM : x ∈ M := by
          have hmemP : insert x M ∈ P := by
            refine ⟨Set.insert_subset hxFC hM_sub, ?_⟩
            rw [SimpleGraph.isClique_insert]
            exact ⟨hM_cl, fun y hyM _ hc ↦ hcomm_some y hyM hc.symm⟩
          have heq := hM_max.eq_of_subset hmemP (Set.subset_insert x M)
          rw [heq]; exact Set.mem_insert x M
        exact False.elim (hcomm_some x hxM (Commute.refl x))
  obtain ⟨u, hu_mem, hu_idx, hx₀_in⟩ :=
    neumann_coset_cover (insert (none : Option G) (Y.image some)) (fun _ ↦ 1) fam hcov x₀
  rcases Finset.mem_insert.mp hu_mem with rfl | huY
  · exact hx₀ (by simpa [fam] using hx₀_in)
  · obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp huY
    exact (hM_sub (hM_fin.mem_toFinset.mp hyY))
      (_root_.Group.mem_fcCenter_iff_centralizer_finiteIndex.mpr
        (_root_.Subgroup.finiteIndex_iff.mpr hu_idx))

private lemma not_isMulCommutative_of_index_ne_zero_of_center_index_eq_zero
    (hFC : _root_.Group.fcCenter G = ⊤) (hZ0 : (_root_.Subgroup.center G).index = 0)
    {H : _root_.Subgroup G} (hH : H.index ≠ 0) : ¬ IsMulCommutative H := by
  classical
  intro hcomm
  have hfin : Finite (G ⧸ H) := _root_.Subgroup.index_ne_zero_iff_finite.mp hH
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let rep : G ⧸ H → G := fun q ↦ Quotient.out q
  let A : _root_.Subgroup G := H ⊓ ⨅ q ∈ (Finset.univ : Finset (G ⧸ H)),
    _root_.Subgroup.centralizer ({rep q} : Set G)
  have hA_idx : A.index ≠ 0 := by
    refine _root_.Subgroup.index_inf_ne_zero hH (index_biInf_ne_zero Finset.univ _ fun q _ ↦ ?_)
    exact centralizer_index_ne_zero_of_mem_fcCenter (hFC ▸ _root_.Subgroup.mem_top (rep q))
  have hA_le_Z : A ≤ _root_.Subgroup.center G := by
    intro a ⟨haH, haC⟩
    rw [_root_.Subgroup.mem_center_iff]
    intro g
    let q : G ⧸ H := QuotientGroup.mk g
    have hrel : (rep q)⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq' q)
    have hg_eq : g = rep q * ((rep q)⁻¹ * g) := by group
    have hcomm_rep : Commute (rep q) a := by
      have ha_q : a ∈ _root_.Subgroup.centralizer ({rep q} : Set G) := by
        simpa using _root_.Subgroup.mem_iInf.mp haC q
      exact _root_.Subgroup.mem_centralizer_iff.mp ha_q (rep q) rfl
    have hcomm_H : Commute ((rep q)⁻¹ * g) a := by
      have h1 : (⟨(rep q)⁻¹ * g, hrel⟩ : H) * ⟨a, haH⟩ = ⟨a, haH⟩ * ⟨(rep q)⁻¹ * g, hrel⟩ :=
        @mul_comm' H _ hcomm _ _
      exact congrArg Subtype.val h1
    rw [hg_eq]
    exact hcomm_rep.mul_left hcomm_H
  have hmul := _root_.Subgroup.relIndex_mul_index hA_le_Z
  rw [hZ0, mul_zero] at hmul
  exact hA_idx hmul.symm

private noncomputable def fcNoncommStep (hFC : _root_.Group.fcCenter G = ⊤)
    (hZ0 : (_root_.Subgroup.center G).index = 0) :
    ℕ → {p : G × G // ¬ Commute p.1 p.2} ×
      {H : _root_.Subgroup G // H.index ≠ 0}
  | 0 =>
    let hex : ∃ p : G × G, ¬ Commute p.1 p.2 := by
      by_contra hall; push Not at hall
      have : IsMulCommutative (⊤ : _root_.Subgroup G) :=
        ⟨⟨fun a b ↦ Subtype.ext (hall (a.1, b.1))⟩⟩
      exact not_isMulCommutative_of_index_ne_zero_of_center_index_eq_zero hFC hZ0
        (H := ⊤) (by simp) this
    (⟨Classical.choose hex, Classical.choose_spec hex⟩, ⟨⊤, by simp⟩)
  | k + 1 =>
    let prev := fcNoncommStep hFC hZ0 k
    let a := prev.1.1.1
    let b := prev.1.1.2
    let H₀ := prev.2.1
    let H₁ : _root_.Subgroup G :=
      H₀ ⊓ (_root_.Subgroup.centralizer ({a} : Set G) ⊓
        _root_.Subgroup.centralizer ({b} : Set G))
    have hH₁ : H₁.index ≠ 0 :=
      _root_.Subgroup.index_inf_ne_zero prev.2.2
        (_root_.Subgroup.index_inf_ne_zero
          (centralizer_index_ne_zero_of_mem_fcCenter (hFC ▸ _root_.Subgroup.mem_top a))
          (centralizer_index_ne_zero_of_mem_fcCenter (hFC ▸ _root_.Subgroup.mem_top b)))
    let hex : ∃ p : G × G, p.1 ∈ H₁ ∧ p.2 ∈ H₁ ∧ ¬ Commute p.1 p.2 := by
      by_contra hall; push Not at hall
      have : IsMulCommutative H₁ := ⟨⟨fun u v ↦ Subtype.ext (hall (u.1, v.1) u.2 v.2)⟩⟩
      exact not_isMulCommutative_of_index_ne_zero_of_center_index_eq_zero hFC hZ0 hH₁ this
    (⟨Classical.choose hex, (Classical.choose_spec hex).2.2⟩, ⟨H₁, hH₁⟩)

private lemma fcNoncommStep_mem_self (hFC : _root_.Group.fcCenter G = ⊤)
    (hZ0 : (_root_.Subgroup.center G).index = 0) (k : ℕ) :
    (fcNoncommStep hFC hZ0 k).1.1.1 ∈ (fcNoncommStep hFC hZ0 k).2.1 ∧
      (fcNoncommStep hFC hZ0 k).1.1.2 ∈ (fcNoncommStep hFC hZ0 k).2.1 := by
  cases k with
  | zero => exact ⟨_root_.Subgroup.mem_top _, _root_.Subgroup.mem_top _⟩
  | succ m =>
    let prev := fcNoncommStep hFC hZ0 m
    let H₁ : _root_.Subgroup G := prev.2.1 ⊓
      (_root_.Subgroup.centralizer ({prev.1.1.1} : Set G) ⊓
        _root_.Subgroup.centralizer ({prev.1.1.2} : Set G))
    have hH₁ : H₁.index ≠ 0 :=
      _root_.Subgroup.index_inf_ne_zero prev.2.2
        (_root_.Subgroup.index_inf_ne_zero
          (centralizer_index_ne_zero_of_mem_fcCenter (hFC ▸ _root_.Subgroup.mem_top prev.1.1.1))
          (centralizer_index_ne_zero_of_mem_fcCenter (hFC ▸ _root_.Subgroup.mem_top prev.1.1.2)))
    have hex : ∃ p : G × G, p.1 ∈ H₁ ∧ p.2 ∈ H₁ ∧ ¬ Commute p.1 p.2 := by
      by_contra hall; push Not at hall
      have : IsMulCommutative H₁ := ⟨⟨fun u v ↦ Subtype.ext (hall (u.1, v.1) u.2 v.2)⟩⟩
      exact not_isMulCommutative_of_index_ne_zero_of_center_index_eq_zero hFC hZ0 hH₁ this
    exact ⟨(Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩

private lemma fcNoncommStep_mem_later (hFC : _root_.Group.fcCenter G = ⊤)
    (hZ0 : (_root_.Subgroup.center G).index = 0) {i j : ℕ} (hij : i < j) :
    let pi := (fcNoncommStep hFC hZ0 i).1.1
    let pj := (fcNoncommStep hFC hZ0 j).1.1
    Commute pi.1 pj.1 ∧ Commute pi.1 pj.2 ∧ Commute pi.2 pj.1 ∧ Commute pi.2 pj.2 := by
  have hH_mono : ∀ m n : ℕ, m ≤ n →
      (fcNoncommStep hFC hZ0 n).2.1 ≤ (fcNoncommStep hFC hZ0 m).2.1 := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact le_trans inf_le_left ih
  have hpj_mem := fcNoncommStep_mem_self hFC hZ0 j
  have hle : (fcNoncommStep hFC hZ0 j).2.1 ≤ (fcNoncommStep hFC hZ0 (i + 1)).2.1 :=
    hH_mono (i + 1) j hij
  have hmem1 := hle hpj_mem.1
  have hmem2 := hle hpj_mem.2
  exact ⟨_root_.Subgroup.mem_centralizer_iff.mp hmem1.2.1 _ rfl,
    _root_.Subgroup.mem_centralizer_iff.mp hmem2.2.1 _ rfl,
    _root_.Subgroup.mem_centralizer_iff.mp hmem1.2.2 _ rfl,
    _root_.Subgroup.mem_centralizer_iff.mp hmem2.2.2 _ rfl⟩

private lemma exists_infinite_noncommuting_of_fcCenter_eq_top
    (hFC : _root_.Group.fcCenter G = ⊤) (hZ0 : (_root_.Subgroup.center G).index = 0) :
    ∃ S : Set G, S.Infinite ∧ (totalNoncommutingGraph G).IsClique S := by
  let a : ℕ → G := fun k ↦ (fcNoncommStep hFC hZ0 k).1.1.1
  let b : ℕ → G := fun k ↦ (fcNoncommStep hFC hZ0 k).1.1.2
  let pref : ℕ → G := fun k ↦ ((List.range k).map b).prod
  let c : ℕ → G := fun k ↦ pref k * a k
  have hb_comm : ∀ i j : ℕ, Commute (b i) (b j) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (fcNoncommStep_mem_later hFC hZ0 hij).2.2.2
    · exact Commute.refl _
    · exact (fcNoncommStep_mem_later hFC hZ0 hji).2.2.2.symm
  have hpref_comm_b : ∀ k m : ℕ, Commute (pref k) (b m) := by
    intro k m
    dsimp [pref]
    induction k with
    | zero => simp [Commute.one_left]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      exact ih.mul_left (hb_comm k m)
  have hpref_comm_a_gt : ∀ k j : ℕ, k ≤ j → Commute (pref k) (a j) := by
    intro k j hkj
    dsimp [pref]
    induction k with
    | zero => simp [Commute.one_left]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      exact (ih (Nat.le_of_succ_le hkj)).mul_left
        (fcNoncommStep_mem_later hFC hZ0 (Nat.lt_of_succ_le hkj)).2.2.1
  have hpref_split : ∀ i d : ℕ, pref (i + 1 + d) = pref i * b i *
      ((List.range d).map fun t ↦ b (i + 1 + t)).prod := by
    intro i d
    dsimp [pref]
    induction d with
    | zero =>
      simp [List.range_succ]
    | succ d ih =>
      rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by omega, List.range_succ, List.map_append,
        List.prod_append, ih, List.range_succ, List.map_append, List.prod_append]
      simp [mul_assoc]
  have hai_prod : ∀ i m : ℕ,
      Commute (a i) ((List.range m).map fun t ↦ b (i + 1 + t)).prod := by
    intro i m
    induction m with
    | zero => simp [Commute.one_right]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      exact ih.mul_right (fcNoncommStep_mem_later hFC hZ0 (by omega : i < i + 1 + m)).2.1
  have hpref_prod : ∀ i m : ℕ,
      Commute (pref i) ((List.range m).map fun t ↦ b (i + 1 + t)).prod := by
    intro i m
    induction m with
    | zero => simp [Commute.one_right]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      exact ih.mul_right (hpref_comm_b i (i + 1 + m))
  have hnc_lt : ∀ {i j : ℕ}, i < j → ¬ Commute (c i) (c j) := by
    intro i j hij hcomm
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
    let tail : G := ((List.range d).map fun t ↦ b (i + 1 + t)).prod * a (i + 1 + d)
    have hcj_eq : c (i + 1 + d) = pref i * (b i * tail) := by
      dsimp [c, tail]
      rw [hpref_split i d]
      group
    have hai_tail : Commute (a i) tail :=
      (hai_prod i d).mul_right (fcNoncommStep_mem_later hFC hZ0 (by omega : i < i + 1 + d)).1
    have hpref_tail : Commute (pref i) tail :=
      (hpref_prod i d).mul_right (hpref_comm_a_gt i (i + 1 + d) (by omega))
    have hpref_ai : Commute (pref i) (a i) := hpref_comm_a_gt i i le_rfl
    have hpref_bi : Commute (pref i) (b i) := hpref_comm_b i i
    have hlhs : c i * c (i + 1 + d) = pref i * pref i * (a i * b i) * tail := by
      rw [hcj_eq]
      dsimp only [c]
      calc (pref i * a i) * (pref i * (b i * tail))
          = pref i * (a i * pref i) * (b i * tail) := by group
        _ = pref i * (pref i * a i) * (b i * tail) := by rw [hpref_ai.symm]
        _ = pref i * pref i * (a i * b i) * tail := by group
    have hrhs : c (i + 1 + d) * c i = pref i * pref i * (b i * a i) * tail := by
      rw [hcj_eq]
      dsimp only [c]
      calc (pref i * (b i * tail)) * (pref i * a i)
          = pref i * b i * (tail * pref i) * a i := by group
        _ = pref i * b i * (pref i * tail) * a i := by rw [hpref_tail.symm]
        _ = pref i * (b i * pref i) * (tail * a i) := by group
        _ = pref i * (pref i * b i) * (a i * tail) := by rw [hpref_bi.symm, hai_tail.symm]
        _ = pref i * pref i * (b i * a i) * tail := by group
    have heq : pref i * pref i * (a i * b i) * tail = pref i * pref i * (b i * a i) * tail :=
      hlhs.symm.trans (hcomm.eq.trans hrhs)
    have hab : a i * b i = b i * a i := mul_left_cancel (mul_right_cancel heq)
    exact (fcNoncommStep hFC hZ0 i).1.2 hab
  have hc_nc : ∀ {i j : ℕ}, i ≠ j → ¬ Commute (c i) (c j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hnc_lt h
    · exact fun hc ↦ hnc_lt h hc.symm
  have hc_inj : Function.Injective c := fun i j h ↦ by
    by_contra hij
    exact hc_nc hij (h ▸ Commute.refl (c i))
  refine ⟨Set.range c, Set.infinite_range_of_injective hc_inj, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact hc_nc fun h ↦ hne (congrArg c h)

/-- **B. H. Neumann's Infinite Commuting Subset Theorem (1976)**: if every infinite subset of `G`
contains two distinct commuting elements, then `Subgroup.center G` has finite index in `G`. -/
theorem center_index_ne_zero_of_forall_infinite_exists_commute
    (h : ∀ S : Set G, S.Infinite → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Commute x y) :
    (_root_.Subgroup.center G).index ≠ 0 := by
  by_contra hZ0
  have hex : ∃ S : Set G, S.Infinite ∧ (totalNoncommutingGraph G).IsClique S := by
    by_cases hFC : _root_.Group.fcCenter G = ⊤
    · exact exists_infinite_noncommuting_of_fcCenter_eq_top hFC hZ0
    · exact exists_infinite_noncommuting_of_fcCenter_ne_top hFC
  obtain ⟨S, hS_inf, hS_cl⟩ := hex
  obtain ⟨x, hx, y, hy, hxy, hcomm⟩ := h S hS_inf
  exact hS_cl hx hy hxy hcomm

/-- **B. H. Neumann's Non-Commuting Clique Theorem (1976)**: if
`PaperLib.Group.totalNoncommutingGraph G` is `(n + 1)`-clique-free for some `n : ℕ`, then
`Subgroup.center G` has finite index in `G`. -/
theorem center_index_ne_zero_of_cliqueFree_totalNoncommutingGraph {n : ℕ}
    (hcf : (totalNoncommutingGraph G).CliqueFree (n + 1)) :
    (_root_.Subgroup.center G).index ≠ 0 := by
  refine center_index_ne_zero_of_forall_infinite_exists_commute fun S hS ↦ ?_
  obtain ⟨F, hFS, hFcard⟩ := hS.exists_subset_card_eq (n + 1)
  by_contra hnone
  push Not at hnone
  refine hcf F (⟨fun x hx y hy hxy ↦ ?_, hFcard⟩)
  exact hnone x (hFS hx) y (hFS hy) hxy

variable (G) in
/-- **B. H. Neumann's Theorem (1976)**: the total non-commuting graph
`PaperLib.Group.totalNoncommutingGraph G` has bounded clique size (`∃ n : ℕ, CliqueFree (n + 1)`)
if and only if `(Subgroup.center G).index ≠ 0`. -/
theorem exists_cliqueFree_totalNoncommutingGraph_iff :
    (∃ n : ℕ, (totalNoncommutingGraph G).CliqueFree (n + 1)) ↔
      (_root_.Subgroup.center G).index ≠ 0 :=
  ⟨fun ⟨_, hcf⟩ ↦ center_index_ne_zero_of_cliqueFree_totalNoncommutingGraph hcf,
   fun hZ ↦ ⟨(_root_.Subgroup.center G).index,
     cliqueFree_totalNoncommutingGraph_of_center_index_ne_zero hZ⟩⟩

variable (G) in
/-- **Paul Erdős–B. H. Neumann Infinite Commuting Subset Characterization (1976)**: every infinite
subset `S ⊆ G` contains two distinct commuting elements if and only if `Subgroup.center G` has
finite index in `G`. -/
theorem forall_infinite_exists_commute_iff :
    (∀ S : Set G, S.Infinite → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Commute x y) ↔
      (_root_.Subgroup.center G).index ≠ 0 := by
  refine ⟨center_index_ne_zero_of_forall_infinite_exists_commute, fun hZ S hS ↦ ?_⟩
  obtain ⟨F, hFS, hFcard⟩ := hS.exists_subset_card_eq ((_root_.Subgroup.center G).index + 1)
  by_contra hnone
  push Not at hnone
  refine cliqueFree_totalNoncommutingGraph_of_center_index_ne_zero hZ F
    (⟨fun x hx y hy hxy ↦ ?_, hFcard⟩)
  exact hnone x (hFS hx) y (hFS hy) hxy

end NeumannNoncommuting

end Group

end PaperLib
