module

public import PaperLib.Combinatorics.Grid.SnakeGraph.Append

/-!
# Edge Weights, Diagonal Orientations, and Lamination Products Under Tile Appending

Exact transformation formulas for `edgeWeightProd`, `diagOrientation`, `laminationProd`, and
initial boundary predicates `usesA`/`usesB` under the four inductive tile-extension operations
`extendNorthFree`, `extendNorthShared`, `extendEastFree`, and `extendEastShared`.

## Main declarations

- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.edgeWeightProd_extendNorthFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.edgeWeightProd_extendNorthShared`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.edgeWeightProd_extendEastFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.edgeWeightProd_extendEastShared`
- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_extendNorthFree_le`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_extendNorthFree_last`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_extendNorthShared_le`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_extendNorthShared_last`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_extendEastFree_le`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_extendEastFree_last`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_extendEastShared_le`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.diagOrientation_extendEastShared_last`
- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.laminationProd_extendNorthFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.laminationProd_extendNorthShared`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.laminationProd_extendEastFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.laminationProd_extendEastShared`
- `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.usesA_extendNorthFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.usesB_extendNorthFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.usesA_extendNorthShared`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.usesB_extendNorthShared`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.usesA_extendEastFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.usesB_extendEastFree`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.usesA_extendEastShared`,
  `PaperLib.Combinatorics.SnakeGraph.SnakePerfectMatching.usesB_extendEastShared`
-/

public section

open Finset

namespace PaperLib.Combinatorics.SnakeGraph

namespace SnakePerfectMatching

/-! ### 1. Edge-Weight Products Under Appending -/

section AppendEdgeWeight

private lemma edge_notin_of_fst_notin {dirs : List SnakeDir} {P : SnakePerfectMatching dirs}
    {u v : ℤ × ℤ} (hu : u ∉ snakeVertices dirs) : s(u, v) ∉ P.edgeSet := by
  intro h; rcases mem_edgeSet_iff.mp h with ⟨hu', _⟩; exact hu hu'

private lemma prod_insert_erase_eq {R : Type*} [CommMonoid R] (w : Sym2 (ℤ × ℤ) → R)
    {s : Finset (Sym2 (ℤ × ℤ))} {e₀ e₁ e₂ : Sym2 (ℤ × ℤ)}
    (he₀ : e₀ ∈ s) (he₁ : e₁ ∉ s) (he₂ : e₂ ∉ s) (hne : e₁ ≠ e₂) :
    w e₀ * ∏ e ∈ insert e₁ (insert e₂ (s.erase e₀)), w e =
      w e₁ * w e₂ * ∏ e ∈ s, w e := by
  have h1 : e₁ ∉ insert e₂ (s.erase e₀) := by
    simp only [Finset.mem_insert, Finset.mem_erase]
    rintro (rfl | ⟨_, hs⟩)
    · exact hne rfl
    · exact he₁ hs
  have h2 : e₂ ∉ s.erase e₀ := fun h ↦ he₂ (Finset.mem_of_mem_erase h)
  rw [Finset.prod_insert h1, Finset.prod_insert h2, ← Finset.mul_prod_erase s w he₀]
  ac_rfl

theorem edgeWeightProd_extendNorthFree {R : Type*} [CommMonoid R] (w : Sym2 (ℤ × ℤ) → R)
    (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (extendNorthFree dirs P).edgeWeightProd w =
      w s(tileNW (dirs ++ [.north]) (dirs.length + 1),
          tileNE (dirs ++ [.north]) (dirs.length + 1)) * P.edgeWeightProd w := by
  have hn := snakeVertices_append_north_notin dirs
  rw [edgeWeightProd_def, edgeWeightProd_def, edgeSet_extendNorthFree]
  exact Finset.prod_insert (edge_notin_of_fst_notin hn.1)

theorem edgeWeightProd_extendNorthShared {R : Type*} [CommMonoid R] (w : Sym2 (ℤ × ℤ) → R)
    (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    w s(tileNW dirs dirs.length, tileNE dirs dirs.length) *
        (extendNorthShared dirs P hP).edgeWeightProd w =
      w s(tileNW (dirs ++ [.north]) (dirs.length + 1), tileNW dirs dirs.length) *
        w s(tileNE (dirs ++ [.north]) (dirs.length + 1), tileNE dirs dirs.length) *
        P.edgeWeightProd w := by
  have hn := snakeVertices_append_north_notin dirs
  have hne : s(tileNW (dirs ++ [.north]) (dirs.length + 1), tileNW dirs dirs.length) ≠
      s(tileNE (dirs ++ [.north]) (dirs.length + 1), tileNE dirs dirs.length) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hn.2.2 h
    · exact hn.1 (h ▸ tileNE_mem_snakeVertices le_rfl)
  rw [edgeWeightProd_def, edgeWeightProd_def, edgeSet_extendNorthShared]
  exact prod_insert_erase_eq w hP (edge_notin_of_fst_notin hn.1)
    (edge_notin_of_fst_notin hn.2.1) hne

theorem edgeWeightProd_extendEastFree {R : Type*} [CommMonoid R] (w : Sym2 (ℤ × ℤ) → R)
    (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (extendEastFree dirs P).edgeWeightProd w =
      w s(tileSE (dirs ++ [.east]) (dirs.length + 1),
          tileNE (dirs ++ [.east]) (dirs.length + 1)) * P.edgeWeightProd w := by
  have he := snakeVertices_append_east_notin dirs
  rw [edgeWeightProd_def, edgeWeightProd_def, edgeSet_extendEastFree]
  exact Finset.prod_insert (edge_notin_of_fst_notin he.1)

theorem edgeWeightProd_extendEastShared {R : Type*} [CommMonoid R] (w : Sym2 (ℤ × ℤ) → R)
    (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    w s(tileSE dirs dirs.length, tileNE dirs dirs.length) *
        (extendEastShared dirs P hP).edgeWeightProd w =
      w s(tileSE (dirs ++ [.east]) (dirs.length + 1), tileSE dirs dirs.length) *
        w s(tileNE (dirs ++ [.east]) (dirs.length + 1), tileNE dirs dirs.length) *
        P.edgeWeightProd w := by
  have he := snakeVertices_append_east_notin dirs
  have hne : s(tileSE (dirs ++ [.east]) (dirs.length + 1), tileSE dirs dirs.length) ≠
      s(tileNE (dirs ++ [.east]) (dirs.length + 1), tileNE dirs dirs.length) := by
    rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact he.2.2 h
    · exact he.1 (h ▸ tileNE_mem_snakeVertices le_rfl)
  rw [edgeWeightProd_def, edgeWeightProd_def, edgeSet_extendEastShared]
  exact prod_insert_erase_eq w hP (edge_notin_of_fst_notin he.1)
    (edge_notin_of_fst_notin he.2.1) hne

end AppendEdgeWeight

/-! ### 2. Diagonal Orientations Under Appending -/

section AppendDiagOrientation

private lemma diagOrientation_congr_partner {dirs : List SnakeDir} (dr : SnakeDir)
    (P : SnakePerfectMatching dirs) (Q : SnakePerfectMatching (dirs ++ [dr])) {k : ℕ}
    (hk : k ≤ dirs.length)
    (hp : Q.partner (tileSE (dirs ++ [dr]) k)
        (tileSE_mem_snakeVertices (by simp; omega)) =
      P.partner (tileSE dirs k) (tileSE_mem_snakeVertices hk)) :
    Q.diagOrientation k = P.diagOrientation k := by
  have hk' : k ≤ (dirs ++ [dr]).length := by simp; omega
  cases h : P.diagOrientation k with
  | up => rw [diagOrientation_eq_up_iff _ hk', hp]; exact (P.diagOrientation_eq_up_iff hk).mp h
  | down =>
    have hne := (P.diagOrientation_eq_up_iff hk).not.mp (by rw [h]; decide)
    rw [diagOrientation_def]; split_ifs
    · exfalso; exact hne (by rwa [← hp])
    · rfl

theorem diagOrientation_extendNorthFree_le {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {k : ℕ} (hk : k ≤ dirs.length) :
    (extendNorthFree dirs P).diagOrientation k = P.diagOrientation k := by
  refine diagOrientation_congr_partner .north P (extendNorthFree dirs P) hk ?_
  have hs := (tileCorner_append_left dirs .north hk).2.1
  have hv : tileSE dirs k ∈ snakeVertices dirs := tileSE_mem_snakeVertices hk
  convert partner_extendNorthFree_of_mem P hv using 2

theorem diagOrientation_extendNorthFree_last (dirs : List SnakeDir)
    (P : SnakePerfectMatching dirs) :
    (extendNorthFree dirs P).diagOrientation (dirs.length + 1) = .up := by
  have hk' : dirs.length + 1 ≤ (dirs ++ [SnakeDir.north]).length := by simp
  rw [diagOrientation_eq_up_iff_nw_up _ hk']
  have hmem : s(tileNW (dirs ++ [.north]) (dirs.length + 1),
      tileNE (dirs ++ [.north]) (dirs.length + 1)) ∈ (extendNorthFree dirs P).edgeSet := by
    rw [edgeSet_extendNorthFree]; exact Finset.mem_insert_self _ _
  rw [(extendNorthFree dirs P).partner_eq_of_mem_edgeSet (tileNW_mem_snakeVertices hk') hmem]
  have hs := (tileCorners_sums (dirs := dirs ++ [.north]) hk').2.2.2; omega

theorem diagOrientation_extendNorthShared_le {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    (hP : s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet)
    {k : ℕ} (hk : k ≤ dirs.length) :
    (extendNorthShared dirs P hP).diagOrientation k = P.diagOrientation k := by
  refine diagOrientation_congr_partner .north P (extendNorthShared dirs P hP) hk ?_
  have hs := (tileCorner_append_left dirs .north hk).2.1
  have hSE_ne_NW : tileSE dirs k ≠ tileNW dirs dirs.length := fun h ↦ by
    have h1 := (tileCorners_sums hk).2.1
    have h2 := (tileCorners_sums (dirs := dirs) le_rfl).2.2.1
    have hkeq : k = dirs.length := by rw [h] at h1; omega
    subst hkeq; exact tileSE_ne_tileNW dirs dirs.length h
  have hSE_ne_NE : tileSE dirs k ≠ tileNE dirs dirs.length := fun h ↦ by
    have h1 := (tileCorners_sums hk).2.1
    have h2 := (tileCorners_sums (dirs := dirs) le_rfl).2.2.2
    rw [h] at h1; omega
  have hv : tileSE dirs k ∈ snakeVertices dirs := tileSE_mem_snakeVertices hk
  convert partner_extendNorthShared_of_mem P hP hv hSE_ne_NW hSE_ne_NE using 2

theorem diagOrientation_extendNorthShared_last (dirs : List SnakeDir)
    (P : SnakePerfectMatching dirs)
    (hP : s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    (extendNorthShared dirs P hP).diagOrientation (dirs.length + 1) = .down := by
  have hk' : dirs.length + 1 ≤ (dirs ++ [SnakeDir.north]).length := by simp
  rw [diagOrientation_eq_down_iff _ hk']
  have hmem : s(tileNW (dirs ++ [.north]) (dirs.length + 1), tileNW dirs dirs.length) ∈
      (extendNorthShared dirs P hP).edgeSet := by
    rw [edgeSet_extendNorthShared]; exact Finset.mem_insert_self _ _
  rw [(extendNorthShared dirs P hP).partner_eq_of_mem_edgeSet (tileNW_mem_snakeVertices hk') hmem]
  exact (tileCorners_sums (dirs := dirs) le_rfl).2.2.1

theorem diagOrientation_extendEastFree_le {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    {k : ℕ} (hk : k ≤ dirs.length) :
    (extendEastFree dirs P).diagOrientation k = P.diagOrientation k := by
  refine diagOrientation_congr_partner .east P (extendEastFree dirs P) hk ?_
  have hs := (tileCorner_append_left dirs .east hk).2.1
  have hv : tileSE dirs k ∈ snakeVertices dirs := tileSE_mem_snakeVertices hk
  convert partner_extendEastFree_of_mem P hv using 2

theorem diagOrientation_extendEastFree_last (dirs : List SnakeDir)
    (P : SnakePerfectMatching dirs) :
    (extendEastFree dirs P).diagOrientation (dirs.length + 1) = .down := by
  have hk' : dirs.length + 1 ≤ (dirs ++ [SnakeDir.east]).length := by simp
  rw [diagOrientation_eq_down_iff_se_up _ hk']
  have hmem : s(tileSE (dirs ++ [.east]) (dirs.length + 1),
      tileNE (dirs ++ [.east]) (dirs.length + 1)) ∈ (extendEastFree dirs P).edgeSet := by
    rw [edgeSet_extendEastFree]; exact Finset.mem_insert_self _ _
  rw [(extendEastFree dirs P).partner_eq_of_mem_edgeSet (tileSE_mem_snakeVertices hk') hmem]
  have hs := (tileCorners_sums (dirs := dirs ++ [.east]) hk').2.2.2; omega

theorem diagOrientation_extendEastShared_le {dirs : List SnakeDir} (P : SnakePerfectMatching dirs)
    (hP : s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet)
    {k : ℕ} (hk : k ≤ dirs.length) :
    (extendEastShared dirs P hP).diagOrientation k = P.diagOrientation k := by
  have hk' : k ≤ (dirs ++ [SnakeDir.east]).length := by simp; omega
  have hs := (tileCorner_append_left dirs .east hk).2.1
  by_cases hkd : k = dirs.length
  · subst hkd
    have hmem : s(tileSE (dirs ++ [.east]) (dirs.length + 1), tileSE dirs dirs.length) ∈
        (extendEastShared dirs P hP).edgeSet := by
      rw [edgeSet_extendEastShared]; exact Finset.mem_insert_self _ _
    have hup' : (extendEastShared dirs P hP).diagOrientation dirs.length = .down := by
      rw [diagOrientation_eq_down_iff_se_up _ hk']
      have hsw : s(tileSE (dirs ++ [.east]) dirs.length,
          tileSE (dirs ++ [.east]) (dirs.length + 1)) ∈
          (extendEastShared dirs P hP).edgeSet := by
        rw [hs, Sym2.eq_swap]; exact hmem
      have hp := (extendEastShared dirs P hP).partner_eq_of_mem_edgeSet
        (tileSE_mem_snakeVertices hk') hsw
      rw [hp]
      have hlast : dirs.length + 1 ≤ (dirs ++ [SnakeDir.east]).length := by simp
      have hsum := (tileCorners_sums (dirs := dirs ++ [.east]) hlast).2.1
      omega
    have hup : P.diagOrientation dirs.length = .down := by
      rw [diagOrientation_eq_down_iff_se_up P le_rfl,
        P.partner_eq_of_mem_edgeSet (tileSE_mem_snakeVertices le_rfl) hP]
      exact (tileCorners_sums (dirs := dirs) le_rfl).2.2.2
    rw [hup', hup]
  · refine diagOrientation_congr_partner .east P (extendEastShared dirs P hP) hk ?_
    have hSE_ne_SE' : tileSE dirs k ≠ tileSE dirs dirs.length := fun h ↦ by
      have h1 := (tileCorners_sums hk).2.1
      have h2 := (tileCorners_sums (dirs := dirs) le_rfl).2.1
      rw [h] at h1; omega
    have hSE_ne_NE : tileSE dirs k ≠ tileNE dirs dirs.length := fun h ↦ by
      have h1 := (tileCorners_sums hk).2.1
      have h2 := (tileCorners_sums (dirs := dirs) le_rfl).2.2.2
      rw [h] at h1; omega
    have hv : tileSE dirs k ∈ snakeVertices dirs := tileSE_mem_snakeVertices hk
    convert partner_extendEastShared_of_mem P hP hv hSE_ne_SE' hSE_ne_NE using 2

theorem diagOrientation_extendEastShared_last (dirs : List SnakeDir)
    (P : SnakePerfectMatching dirs)
    (hP : s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    (extendEastShared dirs P hP).diagOrientation (dirs.length + 1) = .up := by
  have hk' : dirs.length + 1 ≤ (dirs ++ [SnakeDir.east]).length := by simp
  rw [diagOrientation_eq_up_iff _ hk']
  have hmem : s(tileSE (dirs ++ [.east]) (dirs.length + 1), tileSE dirs dirs.length) ∈
      (extendEastShared dirs P hP).edgeSet := by
    rw [edgeSet_extendEastShared]; exact Finset.mem_insert_self _ _
  rw [(extendEastShared dirs P hP).partner_eq_of_mem_edgeSet (tileSE_mem_snakeVertices hk') hmem]
  exact (tileCorners_sums (dirs := dirs) le_rfl).2.1

end AppendDiagOrientation

/-! ### 3. Lamination Products and Initial Boundary Predicates Under Appending -/

section AppendLamination

private lemma laminationProd_append_aux {R : Type*} [CommMonoid R] (y : ℕ → R)
    (shear : ℕ → ShearSign) (dirs : List SnakeDir) (dr : SnakeDir)
    (P : SnakePerfectMatching dirs) (Q : SnakePerfectMatching (dirs ++ [dr]))
    (hagree : ∀ k ≤ dirs.length, Q.diagOrientation k = P.diagOrientation k) :
    Q.laminationProd y shear =
      (if Q.isLTOriented shear (dirs.length + 1) then y (dirs.length + 1) else 1) *
        P.laminationProd y shear := by
  have hlen : (dirs ++ [dr]).length + 1 = (dirs.length + 1) + 1 := by simp
  rw [laminationProd_def, laminationProd_def]
  let e : Fin ((dirs.length + 1) + 1) ≃ Fin ((dirs ++ [dr]).length + 1) := finCongr hlen.symm
  rw [← Fintype.prod_equiv e (fun k ↦ if Q.isLTOriented shear (e k) then y (e k) else 1)
    (fun k ↦ if Q.isLTOriented shear k then y k else 1) (fun _ ↦ rfl), Fin.prod_univ_castSucc]
  have hprod :
      (∏ k : Fin (dirs.length + 1),
          if Q.isLTOriented shear (e k.castSucc) then y (e k.castSucc) else 1) =
        ∏ k : Fin (dirs.length + 1), if P.isLTOriented shear k then y k else 1 := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hval : (e k.castSucc : ℕ) = (k : ℕ) := rfl
    rw [hval, isLTOriented_def, isLTOriented_def, hagree k (Nat.lt_succ_iff.mp k.isLt)]
  have hlast : (e (Fin.last (dirs.length + 1)) : ℕ) = dirs.length + 1 := rfl
  rw [hprod, hlast, mul_comm]

theorem laminationProd_extendNorthFree {R : Type*} [CommMonoid R] (y : ℕ → R)
    (shear : ℕ → ShearSign) (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (extendNorthFree dirs P).laminationProd y shear =
      (if (extendNorthFree dirs P).isLTOriented shear (dirs.length + 1) then
          y (dirs.length + 1) else 1) *
        P.laminationProd y shear :=
  laminationProd_append_aux y shear dirs .north P (extendNorthFree dirs P)
    fun _ hk ↦ diagOrientation_extendNorthFree_le P hk

theorem laminationProd_extendNorthShared {R : Type*} [CommMonoid R] (y : ℕ → R)
    (shear : ℕ → ShearSign) (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    (extendNorthShared dirs P hP).laminationProd y shear =
      (if (extendNorthShared dirs P hP).isLTOriented shear (dirs.length + 1) then
          y (dirs.length + 1) else 1) *
        P.laminationProd y shear :=
  laminationProd_append_aux y shear dirs .north P (extendNorthShared dirs P hP)
    fun _ hk ↦ diagOrientation_extendNorthShared_le P hP hk

theorem laminationProd_extendEastFree {R : Type*} [CommMonoid R] (y : ℕ → R)
    (shear : ℕ → ShearSign) (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (extendEastFree dirs P).laminationProd y shear =
      (if (extendEastFree dirs P).isLTOriented shear (dirs.length + 1) then
          y (dirs.length + 1) else 1) *
        P.laminationProd y shear :=
  laminationProd_append_aux y shear dirs .east P (extendEastFree dirs P)
    fun _ hk ↦ diagOrientation_extendEastFree_le P hk

theorem laminationProd_extendEastShared {R : Type*} [CommMonoid R] (y : ℕ → R)
    (shear : ℕ → ShearSign) (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    (extendEastShared dirs P hP).laminationProd y shear =
      (if (extendEastShared dirs P hP).isLTOriented shear (dirs.length + 1) then
          y (dirs.length + 1) else 1) *
        P.laminationProd y shear :=
  laminationProd_append_aux y shear dirs .east P (extendEastShared dirs P hP)
    fun _ hk ↦ diagOrientation_extendEastShared_le P hP hk

theorem usesA_extendNorthFree (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (extendNorthFree dirs P).usesA ↔ P.usesA := by
  rw [← diagOrientation_zero_eq_up_iff, ← diagOrientation_zero_eq_up_iff,
    diagOrientation_extendNorthFree_le P (Nat.zero_le _)]

theorem usesB_extendNorthFree (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (extendNorthFree dirs P).usesB ↔ P.usesB := by
  rw [← diagOrientation_zero_eq_down_iff, ← diagOrientation_zero_eq_down_iff,
    diagOrientation_extendNorthFree_le P (Nat.zero_le _)]

theorem usesA_extendNorthShared (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    (extendNorthShared dirs P hP).usesA ↔ P.usesA := by
  rw [← diagOrientation_zero_eq_up_iff, ← diagOrientation_zero_eq_up_iff,
    diagOrientation_extendNorthShared_le P hP (Nat.zero_le _)]

theorem usesB_extendNorthShared (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileNW dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    (extendNorthShared dirs P hP).usesB ↔ P.usesB := by
  rw [← diagOrientation_zero_eq_down_iff, ← diagOrientation_zero_eq_down_iff,
    diagOrientation_extendNorthShared_le P hP (Nat.zero_le _)]

theorem usesA_extendEastFree (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (extendEastFree dirs P).usesA ↔ P.usesA := by
  rw [← diagOrientation_zero_eq_up_iff, ← diagOrientation_zero_eq_up_iff,
    diagOrientation_extendEastFree_le P (Nat.zero_le _)]

theorem usesB_extendEastFree (dirs : List SnakeDir) (P : SnakePerfectMatching dirs) :
    (extendEastFree dirs P).usesB ↔ P.usesB := by
  rw [← diagOrientation_zero_eq_down_iff, ← diagOrientation_zero_eq_down_iff,
    diagOrientation_extendEastFree_le P (Nat.zero_le _)]

theorem usesA_extendEastShared (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    (extendEastShared dirs P hP).usesA ↔ P.usesA := by
  rw [← diagOrientation_zero_eq_up_iff, ← diagOrientation_zero_eq_up_iff,
    diagOrientation_extendEastShared_le P hP (Nat.zero_le _)]

theorem usesB_extendEastShared (dirs : List SnakeDir) (P : SnakePerfectMatching dirs)
    (hP : s(tileSE dirs dirs.length, tileNE dirs dirs.length) ∈ P.edgeSet) :
    (extendEastShared dirs P hP).usesB ↔ P.usesB := by
  rw [← diagOrientation_zero_eq_down_iff, ← diagOrientation_zero_eq_down_iff,
    diagOrientation_extendEastShared_le P hP (Nat.zero_le _)]

end AppendLamination

end SnakePerfectMatching

end PaperLib.Combinatorics.SnakeGraph
