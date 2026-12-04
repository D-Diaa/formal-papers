module

public import PaperLib.Combinatorics.Matroid.Rank

/-!
# Unions of Flats and Coflats in Finite Matroids

Establishes the missing-hyperplane obstruction for flat--coflat unions in finite matroids: for
any flat `F` of a nonempty finite matroid `M` and any flat `G` of the dual matroid `M✶`
(a coflat of `M`), the cardinality of `F ∪ G` can never equal `M.E.ncard - 1`. Deduces lower
bounds on the excess set `M.E \ (F ∪ G)` and on `(M.E \ F) ∩ (G \ G')` for nested coflats
`G' ⊆ G`, together with a concrete witness on `unifOn Set.univ 2 : Matroid (Fin 4)`.

## Main declarations
- `Matroid.IsFlat.union_coflat_ncard_ne`: for a nonempty finite matroid `M`, `M.IsFlat F`, and
  `M✶.IsFlat G`, one has `(F ∪ G).ncard ≠ M.E.ncard - 1`.
- `Matroid.IsFlat.two_le_ncard_sdiff_union_of_ne`: if `M.IsFlat F`, `M✶.IsFlat G`, and
  `F ∪ G ≠ M.E`, then `2 ≤ (M.E \ (F ∪ G)).ncard`.
- `Matroid.IsFlat.two_le_ncard_sdiff_inter_sdiff_of_union_coflat`: if `M.IsFlat F`,
  `M✶.IsFlat G'`, `M✶.IsFlat G`, `G' ⊆ G`, `F ∪ G' ≠ M.E`, and `F ∪ G = M.E`, then
  `2 ≤ ((M.E \ F) ∩ (G \ G')).ncard`.
- `Matroid.unifOn_fin4_two_union_coflat_witness`: concrete non-vacuity witness on
  `unifOn (Set.univ : Set (Fin 4)) 2` realizing `(F ∪ G').ncard = M.E.ncard - 2` and
  `(F ∪ G).ncard = M.E.ncard`.
-/

@[expose] public section

open Set

namespace Matroid

section UnionFlatCoflat

variable {α : Type*} {M : Matroid α} {F G G' : Set α}

/-- In a nonempty finite matroid `M`, the union `F ∪ G` of a flat `F` of `M` and a flat `G` of
`M✶` cannot have cardinality `M.E.ncard - 1`. -/
theorem IsFlat.union_coflat_ncard_ne [M.Finite] [M.Nonempty] (hF : M.IsFlat F)
    (hG : M✶.IsFlat G) : (F ∪ G).ncard ≠ M.E.ncard - 1 := by
  intro hcard
  have hsub : F ∪ G ⊆ M.E := union_subset hF.subset_ground hG.subset_ground
  have hsum : (F ∪ G).ncard + (M.E \ (F ∪ G)).ncard = M.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite _ hsub) M.ground_finite.sdiff,
      union_sdiff_cancel hsub]
  have h1 : 1 ≤ M.E.ncard := (ncard_pos M.ground_finite).mpr M.ground_nonempty
  obtain ⟨e, he⟩ := ncard_eq_one.mp (show (M.E \ (F ∪ G)).ncard = 1 by omega)
  have he_mem : e ∈ M.E \ (F ∪ G) := he ▸ mem_singleton e
  have heE : e ∈ M.E := he_mem.1
  have heF : e ∉ F := fun h ↦ he_mem.2 (Or.inl h)
  have heG : e ∉ G := fun h ↦ he_mem.2 (Or.inr h)
  have he_ncl : e ∉ M✶.closure G := by rwa [hG.closure]
  have hrk_dual : M✶.rk (insert e G) = M✶.rk G + 1 := by
    have hle := M✶.rk_insert_le (M✶.isRkFinite_set G) e
    have hne_rk : M✶.rk (insert e G) ≠ M✶.rk G := fun heq ↦
      he_ncl ((M✶.mem_closure_iff_rk_insert_eq (M✶.isRkFinite_set G) heE).mpr heq)
    have hmono := M✶.rk_mono (subset_insert e G)
    omega
  have hdual1 := M.dual_rk_add_rank hG.subset_ground
  have hdual2 := M.dual_rk_add_rank (insert_subset heE hG.subset_ground)
  rw [hrk_dual, ncard_insert_of_notMem heG (M.set_finite G hG.subset_ground)] at hdual2
  have hcompl_eq : M.E \ insert e G = (M.E \ G) \ {e} := by
    ext x
    simp only [mem_sdiff, mem_insert_iff, not_or]
    tauto
  have hcompl_ins : insert e (M.E \ insert e G) = M.E \ G := by
    rw [hcompl_eq, insert_sdiff_singleton, insert_eq_of_mem (show e ∈ M.E \ G from ⟨heE, heG⟩)]
  have hrk_compl : M.rk (M.E \ insert e G) = M.rk (M.E \ G) := by omega
  have he_cl_compl : e ∈ M.closure (M.E \ insert e G) := by
    rw [M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) heE, hcompl_ins, hrk_compl]
  have hcompl_sub_F : M.E \ insert e G ⊆ F := by
    intro x ⟨hxE, hx_nins⟩
    have hx_ne : x ≠ e := fun h ↦ hx_nins (h ▸ mem_insert e G)
    have hxG : x ∉ G := fun h ↦ hx_nins (mem_insert_of_mem e h)
    have hx_n_sdiff : x ∉ M.E \ (F ∪ G) := by
      rw [he]
      exact hx_ne
    by_contra hxF
    exact hx_n_sdiff ⟨hxE, fun h ↦ h.elim hxF hxG⟩
  exact heF (hF.closure ▸ M.closure_subset_closure hcompl_sub_F he_cl_compl)

/-- If `F` is a flat of a finite matroid `M`, `G` is a flat of `M✶`, and `F ∪ G ≠ M.E`, then at
least two ground elements lie outside `F ∪ G`. -/
theorem IsFlat.two_le_ncard_sdiff_union_of_ne [M.Finite] (hF : M.IsFlat F) (hG : M✶.IsFlat G)
    (hne : F ∪ G ≠ M.E) : 2 ≤ (M.E \ (F ∪ G)).ncard := by
  have hsub : F ∪ G ⊆ M.E := union_subset hF.subset_ground hG.subset_ground
  have hne_sdiff : (M.E \ (F ∪ G)).Nonempty :=
    sdiff_nonempty.mpr fun hEsub ↦ hne (Subset.antisymm hsub hEsub)
  have hne_ground : M.Nonempty := ⟨hne_sdiff.mono sdiff_subset⟩
  have hsum : (F ∪ G).ncard + (M.E \ (F ∪ G)).ncard = M.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (M.set_finite _ hsub) M.ground_finite.sdiff,
      union_sdiff_cancel hsub]
  have hpos : 1 ≤ (M.E \ (F ∪ G)).ncard := (ncard_pos M.ground_finite.sdiff).mpr hne_sdiff
  have hne_one : (M.E \ (F ∪ G)).ncard ≠ 1 := fun h1 ↦
    hF.union_coflat_ncard_ne hG (by omega)
  omega

/-- If `F` is a flat of a finite matroid `M`, `G' ⊆ G` are flats of `M✶` with `F ∪ G' ≠ M.E` and
`F ∪ G = M.E`, then `(M.E \ F) ∩ (G \ G')` has cardinality at least `2`. -/
theorem IsFlat.two_le_ncard_sdiff_inter_sdiff_of_union_coflat [M.Finite] (hF : M.IsFlat F)
    (hG' : M✶.IsFlat G') (hG : M✶.IsFlat G) (hG'G : G' ⊆ G)
    (hne : F ∪ G' ≠ M.E) (heq : F ∪ G = M.E) :
    2 ≤ ((M.E \ F) ∩ (G \ G')).ncard := by
  have hssub : G' ⊂ G := hG'G.ssubset_of_ne fun h ↦ hne (h ▸ heq)
  have hset : (M.E \ F) ∩ (G \ G') = M.E \ (F ∪ G') := by
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_union, not_or]
    refine ⟨fun ⟨⟨_, hxF⟩, ⟨hxG, hxG'⟩⟩ ↦ ⟨hG.subset_ground hxG, hxF, hxG'⟩,
      fun ⟨hxE, hxF, hxG'⟩ ↦ ?_⟩
    have hxFG : x ∈ F ∪ G := heq.symm ▸ hxE
    exact ⟨⟨hxE, hxF⟩, ⟨hxFG.resolve_left hxF, hxG'⟩⟩
  rw [hset]
  exact hF.two_le_ncard_sdiff_union_of_ne hG' hne

/-- Concrete non-vacuity witness for flat--coflat unions on `U_{2, 4}`
(`unifOn (Set.univ : Set (Fin 4)) 2`): `{0}` is a flat, `{1}` and `Set.univ` are nested coflats,
`({0} ∪ {1}).ncard = M.E.ncard - 2`, `({0} ∪ Set.univ).ncard = M.E.ncard`, and
`((M.E \ {0}) ∩ (Set.univ \ {1})).ncard = 2`. -/
theorem unifOn_fin4_two_union_coflat_witness :
    let M : Matroid (Fin 4) := unifOn (Set.univ : Set (Fin 4)) 2
    ∃ (F G' G : Set (Fin 4)),
      M.IsFlat F ∧ M✶.IsFlat G' ∧ M✶.IsFlat G ∧ G' ⊆ G ∧
        F ∪ G' ≠ M.E ∧ F ∪ G = M.E ∧
        (F ∪ G').ncard = M.E.ncard - 2 ∧
        (F ∪ G).ncard = M.E.ncard ∧
        2 ≤ ((M.E \ F) ∩ (G \ G')).ncard := by
  intro M
  have hMfin : M.Finite := ⟨Set.finite_univ⟩
  have hEcard : M.E.ncard = 4 := by
    change (Set.univ : Set (Fin 4)).ncard = 4
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hF : M.IsFlat ({0} : Set (Fin 4)) := by
    rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_) (M.subset_closure {0} (subset_univ _))
    by_contra hx0
    have hind : M.Indep ({x, 0} : Set (Fin 4)) := by
      rw [unifOn_indep_iff]
      refine ⟨subset_univ _, ?_⟩
      rw [encard_pair hx0]
      exact le_rfl
    have hnot_cl : x ∉ M.closure ({0} : Set (Fin 4)) := by
      have h := hind.notMem_closure_sdiff_of_mem (mem_insert x {0})
      simp only [pair_sdiff_left hx0] at h
      exact h
    exact hnot_cl hx
  have hdual_eq : M✶ = unifOn (Set.univ : Set (Fin 4)) 2 := by
    have hd := unifOn_dual_eq (E := (Set.univ : Set (Fin 4))) (k := 2) finite_univ (by simp)
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hd
    exact hd
  have hG' : M✶.IsFlat ({1} : Set (Fin 4)) := by
    rw [hdual_eq, isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_)
      ((unifOn (Set.univ : Set (Fin 4)) 2).subset_closure {1} (subset_univ _))
    by_contra hx1
    have hind : (unifOn (Set.univ : Set (Fin 4)) 2).Indep ({x, 1} : Set (Fin 4)) := by
      rw [unifOn_indep_iff]
      refine ⟨subset_univ _, ?_⟩
      rw [encard_pair hx1]
      exact le_rfl
    have hnot_cl : x ∉ (unifOn (Set.univ : Set (Fin 4)) 2).closure ({1} : Set (Fin 4)) := by
      have h := hind.notMem_closure_sdiff_of_mem (mem_insert x {1})
      simp only [pair_sdiff_left hx1] at h
      exact h
    exact hnot_cl hx
  have hG : M✶.IsFlat (Set.univ : Set (Fin 4)) := M✶.ground_isFlat
  have hne : ({0} : Set (Fin 4)) ∪ {1} ≠ M.E := by
    intro heq
    have h2 : (2 : Fin 4) ∈ ({0} : Set (Fin 4)) ∪ {1} := by
      rw [heq]
      exact mem_univ 2
    simp at h2
  have heq : ({0} : Set (Fin 4)) ∪ Set.univ = M.E := by
    rw [union_univ, unifOn_ground]
  have hcard1 : (({0} : Set (Fin 4)) ∪ {1}).ncard = M.E.ncard - 2 := by
    rw [hEcard, ← insert_eq, ncard_pair (by decide : (0 : Fin 4) ≠ 1)]
  have hcard2 : (({0} : Set (Fin 4)) ∪ Set.univ).ncard = M.E.ncard := by
    rw [heq]
  exact ⟨{0}, {1}, Set.univ, hF, hG', hG, subset_univ _, hne, heq, hcard1, hcard2,
    hF.two_le_ncard_sdiff_inter_sdiff_of_union_coflat hG' hG (subset_univ _) hne heq⟩

end UnionFlatCoflat

end Matroid
