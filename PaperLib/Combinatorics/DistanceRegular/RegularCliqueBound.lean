module

public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular

/-!
# Regular Clique Order Lower Bound in Non-Strongly-Regular Edge-Regular Graphs

Lower bound `4 ≤ c` on the order `c` of any regular clique in an edge-regular graph that is not
strongly regular, proved by eliminating `(c, e) ∈ {(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3)}`
via edge-counting and strong-regularity characterization theorems, together with sharpness witnesses
for `(c, e) = (2, 1)` and `(c, e) = (3, 2)`.

## Main declarations

- `SimpleGraph.IsRegularCliqueWith.lt_card_of_ne_top`: `e < c` whenever `G ≠ ⊤`.
- `SimpleGraph.IsRegularCliqueWith.isSRGWith_of_card_eq_two`: a `(2, 1)`-regular clique in a
  non-complete edge-regular graph forces `G.IsSRGWith v k l k` (`K_{k, k}`).
- `SimpleGraph.IsRegularCliqueWith.isSRGWith_of_card_eq_three_of_nexus_eq_two`: a `(3, 2)`-regular
  clique in a non-complete edge-regular graph forces `G.IsSRGWith v k l k` (`K_{l, l, l}`).
- `SimpleGraph.IsRegularCliqueWith.even_deg_of_card_eq_three_of_nexus_eq_one`: a `(3, 1)`-regular
  clique in a non-complete edge-regular graph forces the degree `k` to be even.
- `SimpleGraph.IsRegularCliqueWith.isSRGWith_of_card_eq_three_of_nexus_eq_one`: a `(3, 1)`-regular
  clique in a non-complete edge-regular graph forces `G.IsSRGWith v k l (k / 2)`.
- `SimpleGraph.IsRegularCliqueWith.four_le_of_not_isStronglyRegular`: `4 ≤ c` for any regular
  clique of order `c` in a non-strongly-regular edge-regular graph.
- `SimpleGraph.IsRegularClique.four_le_card_of_not_isStronglyRegular`: parameter-free `4 ≤ C.card`.
- `SimpleGraph.exists_isRegularCliqueWith_two_one_and_isSRGWith`,
  `SimpleGraph.exists_isRegularCliqueWith_three_two_and_isSRGWith`: sharpness witnesses on
  `cycleGraph 4` and `K_{2, 2, 2}`.
-/

@[expose] public section

namespace SimpleGraph

section Bounded

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v k l : ℕ}

private lemma eq_top_of_degree_eq_card_sub_one (hG : G.IsEdgeRegularWith v k l)
    (hk : k = v - 1) : G = ⊤ := by
  ext a b
  exact ⟨fun hadj ↦ (top_adj a b).mpr hadj.ne, fun hne ↦
    (G.degree_eq_card_sub_one a).mp (by rw [hG.degree_eq a, hk, hG.card_eq])
      ((top_adj a b).mp hne)⟩

/-- In a non-complete `(v, k, l)`-edge-regular graph, any `(c, e)`-regular clique satisfies
`e < c`. -/
theorem IsRegularCliqueWith.lt_card_of_ne_top [DecidableEq V] {C : Finset V} {c e : ℕ}
    (hC : G.IsRegularCliqueWith C c e) (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤) :
    e < c := by
  have hle : e ≤ c := hC.le_card_of_ne_top htop
  by_contra hlt
  have hec : e = c := by omega
  have hdeg : c ≤ k := hC.le_deg_of_ne_top hG htop
  have hcv : c < v := hC.card_lt_verts_of_ne_top hG htop
  have hcnt := hC.card_edgesBetween_compl_eq hG
  rw [hec, mul_comm (v - c) c] at hcnt
  have hsub := Nat.eq_of_mul_eq_mul_left hC.card_pos hcnt
  exact htop (eq_top_of_degree_eq_card_sub_one hG (by omega))

end Bounded

section SmallCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Finset V} {v k l : ℕ}

/-- A `(2, 1)`-regular clique in a non-complete `(v, k, l)`-edge-regular graph forces `G` to be
strongly regular with parameters `(v, k, l, k)` (isomorphic to `K_{k, k}`). -/
theorem IsRegularCliqueWith.isSRGWith_of_card_eq_two (hC : G.IsRegularCliqueWith C 2 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤) : G.IsSRGWith v k l k := by
  have hl : l = 0 := by simpa using hC.edge_common_eq_of_eq_one_of_ne_top hG rfl htop
  have hk2 : 2 ≤ k := hC.le_deg_of_ne_top hG htop
  obtain ⟨p, q, hpq, hCeq⟩ := Finset.card_eq_two.mp hC.card_eq
  have hp : p ∈ C := hCeq ▸ Finset.mem_insert_self p {q}
  have hq : q ∈ C := hCeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  let S (x : V) : Finset V := G.neighborFinset x \ C
  have hcov : ∀ z : V, z = p ∨ z = q ∨ z ∈ S p ∨ z ∈ S q := fun z ↦ by
    by_cases hzC : z ∈ C
    · rw [hCeq, Finset.mem_insert, Finset.mem_singleton] at hzC; tauto
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hC.card_neighborFinset_inter_eq hzC]; omega)
      rw [Finset.mem_inter, mem_neighborFinset, hCeq, Finset.mem_insert,
        Finset.mem_singleton] at hw
      rcases hw with ⟨hzw, hwp | hwq⟩
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset G p z).mpr (hwp ▸ hzw).symm, hzC⟩)))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr
          ⟨(mem_neighborFinset G q z).mpr (hwq ▸ hzw).symm, hzC⟩)))
  have hpart_card : ∀ {a b : V}, a ∈ C → b ∈ C → a ≠ b → (insert a (S b)).card = k := by
    intro a b ha hb _
    have hSb : (S b).card = k - 1 := by simpa using hC.card_neighborFinset_sdiff_eq hG hb
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_sdiff.mp h).2 ha), hSb]; omega
  have hnbr_C : ∀ {x y : V}, x ∈ C → y ∈ C → x ≠ y → G.neighborFinset x = insert y (S x) := by
    intro x y hx hy hxy; ext z
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_sdiff, S]
    refine ⟨fun hxz ↦ ?_, ?_⟩
    · by_cases hzC : z ∈ C
      · left; rw [hCeq, Finset.mem_insert, Finset.mem_singleton] at hx hy hzC
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hzC with rfl | rfl
        all_goals first | rfl | exact False.elim (hxy rfl) | exact False.elim (hxz.ne rfl)
      · exact Or.inr ⟨hxz, hzC⟩
    · rintro (rfl | ⟨hxz, _⟩)
      · exact hC.isClique hx hy hxy
      · exact hxz
  have hNp : G.neighborFinset p = insert q (S p) := hnbr_C hp hq hpq
  have hNq : G.neighborFinset q = insert p (S q) := hnbr_C hq hp hpq.symm
  have hNSp : ∀ u ∈ S p, G.neighborFinset u = insert p (S q) := by
    intro u hu
    have hpu : G.Adj p u := (mem_neighborFinset G p u).mp (Finset.mem_sdiff.mp hu).1
    have hdis := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by
      rw [hG.card_neighborFinset_inter_eq hpu, hl]))
    rw [hNp] at hdis
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
      (by rw [hpart_card hp hq hpq, hG.card_neighborFinset_eq])
    rcases hcov z with hzp | hzq | hzSp | hzSq
    · exact hzp ▸ Finset.mem_insert_self p (S q)
    · exact False.elim (Finset.disjoint_left.mp hdis (Finset.mem_insert_self q (S p)) (hzq ▸ hz))
    · exact False.elim (Finset.disjoint_left.mp hdis (Finset.mem_insert_of_mem hzSp) hz)
    · exact Finset.mem_insert_of_mem hzSq
  have hNSq : ∀ u ∈ S q, G.neighborFinset u = insert q (S p) := by
    intro u hu
    have hqu : G.Adj q u := (mem_neighborFinset G q u).mp (Finset.mem_sdiff.mp hu).1
    have hdis := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by
      rw [hG.card_neighborFinset_inter_eq hqu, hl]))
    rw [hNq] at hdis
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
      (by rw [hpart_card hq hp hpq.symm, hG.card_neighborFinset_eq])
    rcases hcov z with hzp | hzq | hzSp | hzSq
    · exact False.elim (Finset.disjoint_left.mp hdis (Finset.mem_insert_self p (S q)) (hzp ▸ hz))
    · exact hzq ▸ Finset.mem_insert_self q (S p)
    · exact Finset.mem_insert_of_mem hzSp
    · exact False.elim (Finset.disjoint_left.mp hdis (Finset.mem_insert_of_mem hzSq) hz)
  have hAB : ∀ x : V, (x ∈ insert p (S q) ∧ G.neighborFinset x = insert q (S p)) ∨
      (x ∈ insert q (S p) ∧ G.neighborFinset x = insert p (S q)) := fun x ↦ by
    rcases hcov x with hxp | hxq | hxSp | hxSq
    · rw [hxp]; exact Or.inl ⟨Finset.mem_insert_self p (S q), hNp⟩
    · rw [hxq]; exact Or.inr ⟨Finset.mem_insert_self q (S p), hNq⟩
    · exact Or.inr ⟨Finset.mem_insert_of_mem hxSp, hNSp x hxSp⟩
    · exact Or.inl ⟨Finset.mem_insert_of_mem hxSq, hNSq x hxSq⟩
  refine hG.isSRGWith_iff.mpr fun x y _ hna ↦ ?_
  rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors]
  rcases hAB x with ⟨_, hNx⟩ | ⟨_, hNx⟩ <;> rcases hAB y with ⟨_, hNy⟩ | ⟨_, hNy⟩
  · rw [hNx, hNy, Finset.inter_self, hpart_card hq hp hpq.symm]
  · exact False.elim (hna ((mem_neighborFinset G x y).mp (hNx ▸ ‹y ∈ insert q (S p)›)))
  · exact False.elim (hna ((mem_neighborFinset G x y).mp (hNx ▸ ‹y ∈ insert p (S q)›)))
  · rw [hNx, hNy, Finset.inter_self, hpart_card hp hq hpq]

/-- A `(3, 2)`-regular clique in a non-complete `(v, k, l)`-edge-regular graph forces `G` to be
strongly regular with parameters `(v, k, l, k)` (isomorphic to `K_{l, l, l}`). -/
theorem IsRegularCliqueWith.isSRGWith_of_card_eq_three_of_nexus_eq_two
    (hC : G.IsRegularCliqueWith C 3 2) (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤) :
    G.IsSRGWith v k l k := by
  have hl1 : 1 ≤ l := by have := hC.sub_two_le_edge_common hG; omega
  have hk3 : 3 ≤ k := hC.le_deg_of_ne_top hG htop
  have hv3 : 3 < v := hC.card_lt_verts_of_ne_top hG htop
  have hk_eq : k = 2 * l := by have := hC.sub_one_mul_edge_common_eq hG; omega
  have hv_eq : v = 3 * l := by have := hC.card_edgesBetween_compl_eq hG; omega
  have hl2 : 2 ≤ l := by omega
  let T (p : V) : Finset V := (Finset.univ \ C).filter fun u ↦ ¬ G.Adj u p
  let F (p : V) : Finset V := insert p (T p)
  have hT_mem : ∀ {p u : V}, u ∈ T p ↔ u ∉ C ∧ ¬ G.Adj u p := fun {p u} ↦ by simp [T]
  have hnot_adj_C : ∀ {p q u : V}, p ∈ C → q ∈ C → q ≠ p → u ∈ T p → G.Adj u q := by
    intro p q u hp hq hqp hu; obtain ⟨huC, hup⟩ := hT_mem.mp hu; by_contra huq
    have hle := Finset.card_le_card (show G.neighborFinset u ∩ C ⊆ (C.erase p).erase q by
      intro w hw; rw [Finset.mem_inter, mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨fun h ↦ huq (h ▸ hw.1),
        Finset.mem_erase.mpr ⟨fun h ↦ hup (h ▸ hw.1), hw.2⟩⟩)
    rw [hC.card_neighborFinset_inter_eq huC,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqp, hq⟩),
      Finset.card_erase_of_mem hp, hC.card_eq] at hle; omega
  have hF_card : ∀ {p : V}, p ∈ C → (F p).card = l := by
    intro p hp
    have hpart : (G.neighborFinset p \ C) ∪ T p = Finset.univ \ C := by
      ext u; simp only [Finset.mem_union, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_univ,
        true_and, hT_mem]; rw [adj_comm]; tauto
    have hdis : Disjoint (G.neighborFinset p \ C) (T p) := Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      (hT_mem.mp hu2).2 ((mem_neighborFinset G p u).mp (Finset.mem_sdiff.mp hu1).1).symm
    have hsum := Finset.card_union_of_disjoint hdis
    rw [hpart, hC.card_neighborFinset_sdiff_eq hG hp, hC.card_univ_sdiff_eq hG] at hsum
    dsimp only [F]; rw [Finset.card_insert_of_notMem (fun h ↦ (hT_mem.mp h).1 hp)]; omega
  have hF_cov : ∀ z : V, ∃ p ∈ C, z ∈ F p := fun z ↦ by
    by_cases hzC : z ∈ C
    · exact ⟨z, hzC, Finset.mem_insert_self z (T z)⟩
    · have hpos : 0 < (C \ G.neighborFinset z).card := by
        have hsub := Finset.card_sdiff_add_card_inter C (G.neighborFinset z)
        rw [Finset.inter_comm, hC.card_neighborFinset_inter_eq hzC, hC.card_eq] at hsub; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, mem_neighborFinset] at hp
      exact ⟨p, hp.1, Finset.mem_insert_of_mem (hT_mem.mpr ⟨hzC, hp.2⟩)⟩
  have hNF : ∀ {p x : V}, p ∈ C → x ∈ F p → G.neighborFinset x = Finset.univ \ F p := by
    intro p x hp hx
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        hG.card_eq, hF_card hp, hG.card_neighborFinset_eq x, hv_eq, hk_eq]; omega)
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ w, ?_⟩; rw [mem_neighborFinset] at hw
    intro hwF
    rcases Finset.mem_insert.mp (show w ∈ insert p (T p) from hwF) with hwp | hwT
    · rcases Finset.mem_insert.mp (show x ∈ insert p (T p) from hx) with hxp | hxT
      · exact hw.ne (hxp.trans hwp.symm)
      · exact (hT_mem.mp hxT).2 (hwp ▸ hw)
    · rcases Finset.mem_insert.mp (show x ∈ insert p (T p) from hx) with hxp | hxT
      · exact (hT_mem.mp hwT).2 (hxp ▸ hw).symm
      · obtain ⟨q, r, hqr, hCep⟩ := Finset.card_eq_two.mp
          (by rw [Finset.card_erase_of_mem hp, hC.card_eq])
        have hqm := hCep ▸ Finset.mem_insert_self q {r}
        have hrm := hCep ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r)
        have hqp : q ≠ p := (Finset.mem_erase.mp hqm).1
        have hrp : r ≠ p := (Finset.mem_erase.mp hrm).1
        have hq : q ∈ C := (Finset.mem_erase.mp hqm).2
        have hr : r ∈ C := (Finset.mem_erase.mp hrm).2
        have hC_eq : C = insert p {q, r} := by rw [← hCep, Finset.insert_erase hp]
        have huniv : G.neighborFinset q ∪ G.neighborFinset r = Finset.univ := by
          ext z; simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_univ, iff_true]
          by_cases hzC : z ∈ C
          · rw [hC_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzC
            rcases hzC with hzp | hzq | hzr
            · exact Or.inl (hzp ▸ hC.isClique hq hp hqp)
            · exact Or.inr (hzq ▸ hC.isClique hr hq hqr.symm)
            · exact Or.inl (hzr ▸ hC.isClique hq hr hqr)
          · by_contra hno; push Not at hno
            have hle := Finset.card_le_card (show G.neighborFinset z ∩ C ⊆ {p} by
              intro a ha; rw [Finset.mem_inter, mem_neighborFinset, hC_eq, Finset.mem_insert,
                Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with ⟨hza, hap | haq | har⟩
              · exact hap ▸ Finset.mem_singleton_self p
              · exact False.elim (hno.1 (haq ▸ hza.symm))
              · exact False.elim (hno.2 (har ▸ hza.symm)))
            rw [hC.card_neighborFinset_inter_eq hzC, Finset.card_singleton] at hle; omega
        have hc12 := Finset.card_union_add_card_inter
          (G.neighborFinset x ∩ G.neighborFinset q) (G.neighborFinset x ∩ G.neighborFinset r)
        rw [← Finset.inter_union_distrib_left, huniv, Finset.inter_univ,
          hG.card_neighborFinset_eq x,
          hG.card_neighborFinset_inter_eq (hnot_adj_C hp hq hqp hxT),
          hG.card_neighborFinset_inter_eq (hnot_adj_C hp hr hrp hxT), hk_eq] at hc12
        have hinter0 : (G.neighborFinset x ∩ G.neighborFinset q) ∩
            (G.neighborFinset x ∩ G.neighborFinset r) = ∅ := Finset.card_eq_zero.mp (by omega)
        have hmem : w ∈ (G.neighborFinset x ∩ G.neighborFinset q) ∩
            (G.neighborFinset x ∩ G.neighborFinset r) := by
          simp only [Finset.mem_inter, mem_neighborFinset]
          exact ⟨⟨hw, (hnot_adj_C hp hq hqp hwT).symm⟩, ⟨hw, (hnot_adj_C hp hr hrp hwT).symm⟩⟩
        exact Finset.notMem_empty w (hinter0 ▸ hmem)
  refine hG.isSRGWith_iff.mpr fun x y _ hna ↦ ?_
  obtain ⟨p, hp, hxF⟩ := hF_cov x
  have hNx := hNF hp hxF
  have hyF : y ∈ F p := by
    by_contra hy; apply hna
    rw [← mem_neighborFinset, hNx, Finset.mem_sdiff]; exact ⟨Finset.mem_univ y, hy⟩
  rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors, hNx, hNF hp hyF, Finset.inter_self,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    hG.card_eq, hF_card hp, hv_eq, hk_eq]
  omega

end SmallCliques

section ThreeOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Finset V} {v k l : ℕ}

private lemma adj_of_mem_fibre {p x : V} (hx : x ∈ G.neighborFinset p \ C) : G.Adj p x :=
  (mem_neighborFinset G p x).mp (Finset.mem_sdiff.mp hx).1

private lemma notMem_of_mem_fibre {p x : V} (hx : x ∈ G.neighborFinset p \ C) : x ∉ C :=
  (Finset.mem_sdiff.mp hx).2

private lemma adj_iff_eq_of_notMem (hC : G.IsRegularCliqueWith C 3 1)
    {x p : V} (hxC : x ∉ C) (hp : p ∈ C) (hpx : G.Adj p x) :
    ∀ q ∈ C, G.Adj q x ↔ q = p := fun q hq ↦
  ⟨fun hqx ↦ by
    by_contra hqp
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨(mem_neighborFinset G x q).mpr hqx.symm, hq⟩,
        Finset.singleton_subset_iff.mpr
          (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x p).mpr hpx.symm, hp⟩)⟩)
    rw [Finset.card_pair hqp, hC.card_neighborFinset_inter_eq hxC] at hle; omega, fun h ↦ h ▸ hpx⟩

private lemma eq_of_mem_fibre_adj (hC : G.IsRegularCliqueWith C 3 1)
    {p q x : V} (hp : p ∈ C) (hq : q ∈ C) (hx : x ∈ G.neighborFinset p \ C)
    (hqx : G.Adj q x) : q = p :=
  (adj_iff_eq_of_notMem hC (notMem_of_mem_fibre hx) hp (adj_of_mem_fibre hx) q hq).mp hqx

private lemma notMem_fibre_of_ne (hC : G.IsRegularCliqueWith C 3 1)
    {p q x : V} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    (hx : x ∈ G.neighborFinset p \ C) : x ∉ G.neighborFinset q \ C := fun h ↦
  hpq (eq_of_mem_fibre_adj hC hp hq hx (adj_of_mem_fibre h)).symm

private lemma exists_fibre_of_notMem (hC : G.IsRegularCliqueWith C 3 1)
    {x : V} (hxC : x ∉ C) : ∃ p ∈ C, x ∈ G.neighborFinset p \ C := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hC.card_neighborFinset_inter_eq hxC]; decide)
  rw [Finset.mem_inter, mem_neighborFinset] at hp
  exact ⟨p, hp.2, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G p x).mpr hp.1.symm, hxC⟩⟩

private lemma three_clique_third (hC : G.IsRegularCliqueWith C 3 1)
    {p q : V} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) :
    ∃ r ∈ C, p ≠ r ∧ q ≠ r ∧ {p, q, r} = C := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
      Finset.card_erase_of_mem hp, hC.card_eq])
  have hr_er := Finset.mem_erase.mp (hr ▸ Finset.mem_singleton_self r)
  have hqr : q ≠ r := hr_er.1.symm
  have hrp : p ≠ r := (Finset.mem_erase.mp hr_er.2).1.symm
  have hrC : r ∈ C := (Finset.mem_erase.mp hr_er.2).2
  refine ⟨r, hrC, hrp, hqr, Finset.eq_of_subset_of_card_le ?_ (by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hrp]), Finset.card_pair hqr, hC.card_eq])⟩
  simp [Finset.insert_subset_iff, hp, hq, hrC]

private lemma mate_unique (hC : G.IsRegularCliqueWith C 3 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤)
    {p u u' w : V} (hu : u ∈ G.neighborFinset p \ C)
    (hu' : u' ∈ G.neighborFinset p \ C) (huu' : G.Adj u u')
    (hw : w ∈ G.neighborFinset p \ C) (huw : G.Adj u w) : w = u' := by
  have hl : l = 1 := hC.edge_common_eq_of_eq_one_of_ne_top hG rfl htop
  by_contra hne
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w).mpr huw,
        (mem_neighborFinset G p w).mpr (adj_of_mem_fibre hw)⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G u u').mpr huu',
          (mem_neighborFinset G p u').mpr (adj_of_mem_fibre hu')⟩)⟩)
  rw [Finset.card_pair hne, Finset.inter_comm,
    hG.card_neighborFinset_inter_eq (adj_of_mem_fibre hu), hl] at hle; omega

private lemma exists_mate (hC : G.IsRegularCliqueWith C 3 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤)
    {p u : V} (hp : p ∈ C) (hu : u ∈ G.neighborFinset p \ C) :
    ∃ u' ∈ G.neighborFinset p \ C, G.Adj u u' := by
  have hl : l = 1 := hC.edge_common_eq_of_eq_one_of_ne_top hG rfl htop
  have heq : G.neighborFinset u ∩ (G.neighborFinset p \ C) =
      G.neighborFinset p ∩ G.neighborFinset u := by
    ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_neighborFinset]
    refine ⟨fun ⟨huz, hpz, _⟩ ↦ ⟨hpz, huz⟩, fun ⟨hpz, huz⟩ ↦ ⟨huz, hpz, fun hzC ↦ ?_⟩⟩
    exact G.ne_of_adj hpz ((eq_of_mem_fibre_adj hC hp hzC hu huz.symm).symm)
  have hcard : (G.neighborFinset u ∩ (G.neighborFinset p \ C)).card = 1 := by
    rw [heq, hG.card_neighborFinset_inter_eq (adj_of_mem_fibre hu), hl]
  obtain ⟨u', hu's⟩ := Finset.card_eq_one.mp hcard
  have hu'mem := hu's ▸ Finset.mem_singleton_self u'
  rw [Finset.mem_inter, mem_neighborFinset] at hu'mem
  exact ⟨u', hu'mem.2, hu'mem.1⟩

private lemma card_sdiff_union_fibre_eq (hC : G.IsRegularCliqueWith C 3 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤)
    {p x y : V} (hp : p ∈ C) (hx : x ∈ G.neighborFinset p \ C)
    (hy : y ∈ G.neighborFinset p \ C) (hxy : G.Adj x y) :
    (G.neighborFinset x \ (C ∪ (G.neighborFinset p \ C))).card = k - 2 := by
  have hinter : G.neighborFinset x ∩ (C ∪ (G.neighborFinset p \ C)) = {p, y} := by
    ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxz, hz⟩ ↦ ?_, ?_⟩
    · rcases hz with hzC | ⟨hpz, hzC⟩
      · exact Or.inl (eq_of_mem_fibre_adj hC hp hzC hx hxz.symm)
      · exact Or.inr (mate_unique hC hG htop hx hy hxy
          (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G p z).mpr hpz, hzC⟩) hxz)
    · rintro (rfl | rfl)
      · exact ⟨(adj_of_mem_fibre hx).symm, Or.inl hp⟩
      · exact ⟨hxy, Or.inr ⟨adj_of_mem_fibre hy, notMem_of_mem_fibre hy⟩⟩
  have hpy : p ≠ y := fun h ↦ notMem_of_mem_fibre hy (h ▸ hp)
  have hadd := Finset.card_inter_add_card_sdiff (G.neighborFinset x)
    (C ∪ (G.neighborFinset p \ C))
  rw [hinter, Finset.card_pair hpy, hG.card_neighborFinset_eq x] at hadd; omega

private lemma mate_partition (hC : G.IsRegularCliqueWith C 3 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤)
    {p u u' : V} (hp : p ∈ C) (hu : u ∈ G.neighborFinset p \ C)
    (hu' : u' ∈ G.neighborFinset p \ C) (huu' : G.Adj u u') :
    ∀ {w : V}, w ∉ C → w ∉ G.neighborFinset p \ C → (G.Adj u w ↔ ¬ G.Adj u' w) := by
  have hl : l = 1 := hC.edge_common_eq_of_eq_one_of_ne_top hG rfl htop
  have hk3 : 3 ≤ k := hC.le_deg_of_ne_top hG htop
  have hv_eq : v = 3 * (k - 1) := by
    have hv := hC.verts_eq_of_eq_one hG rfl; rw [show k + 2 - 3 = k - 1 by omega] at hv; exact hv
  let Sp := G.neighborFinset p \ C
  have hSp_card : Sp.card = k - 2 := by simpa using hC.card_neighborFinset_sdiff_eq hG hp
  let A := G.neighborFinset u \ (C ∪ Sp)
  let B := G.neighborFinset u' \ (C ∪ Sp)
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB ↦ by
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_union] at hwA hwB
    have hpw : p ≠ w := fun h ↦ hwA.2 (Or.inl (h ▸ hp))
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨(mem_neighborFinset G u p).mpr (adj_of_mem_fibre hu).symm,
          (mem_neighborFinset G u' p).mpr (adj_of_mem_fibre hu').symm⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G u w).mpr hwA.1, (mem_neighborFinset G u' w).mpr hwB.1⟩)⟩)
    rw [Finset.card_pair hpw, hG.card_neighborFinset_inter_eq huu', hl] at hle; omega
  have hunion : A ∪ B = Finset.univ \ (C ∪ Sp) := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
        (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)) ?_
    rw [Finset.card_union_of_disjoint hdis,
      card_sdiff_union_fibre_eq hC hG htop hp hu hu' huu',
      card_sdiff_union_fibre_eq hC hG htop hp hu' hu huu'.symm,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hG.card_eq,
      Finset.card_union_of_disjoint Finset.disjoint_sdiff, hC.card_eq, hSp_card, hv_eq]; omega
  intro w hwC hwSp
  have hnw : w ∉ C ∪ Sp := fun h ↦ (Finset.mem_union.mp h).elim hwC hwSp
  rcases Finset.mem_union.mp (hunion ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnw⟩) with
    hwA | hwB
  · have hnwB := Finset.disjoint_left.mp hdis hwA
    rw [Finset.mem_sdiff, mem_neighborFinset] at hwA
    exact ⟨fun _ h ↦ hnwB (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G u' w).mpr h, hnw⟩),
      fun _ ↦ hwA.1⟩
  · have hnwA := Finset.disjoint_right.mp hdis hwB
    rw [Finset.mem_sdiff, mem_neighborFinset] at hwB
    exact ⟨fun h ↦ False.elim (hnwA (Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G u w).mpr h, hnw⟩)), fun hna ↦ False.elim (hna hwB.1)⟩

private lemma exists_common_other_fibre (hC : G.IsRegularCliqueWith C 3 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤)
    {p q r u w : V} (hp : p ∈ C) (hq : q ∈ C) (hr : r ∈ C)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hu : u ∈ G.neighborFinset p \ C) (hw : w ∈ G.neighborFinset u ∩ (G.neighborFinset q \ C)) :
    ∃ z ∈ G.neighborFinset u ∩ (G.neighborFinset r \ C), G.Adj w z := by
  have hl : l = 1 := hC.edge_common_eq_of_eq_one_of_ne_top hG rfl htop
  rw [Finset.mem_inter, mem_neighborFinset, Finset.mem_sdiff, mem_neighborFinset] at hw
  obtain ⟨huw, hqw, hwC⟩ := hw
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by rw [hG.card_neighborFinset_inter_eq huw, hl])
  have hz_mem := hz_eq ▸ Finset.mem_singleton_self z
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz_mem
  obtain ⟨huz, hwz⟩ := hz_mem
  have hzC : z ∉ C := fun hzc ↦ hpq
    ((eq_of_mem_fibre_adj hC hp hzc hu huz.symm).symm.trans
      (eq_of_mem_fibre_adj hC hq hzc (Finset.mem_sdiff.mpr
        ⟨(mem_neighborFinset G q w).mpr hqw, hwC⟩) hwz.symm))
  obtain ⟨s, hs, hzs⟩ := exists_fibre_of_notMem hC hzC
  have hsp : s ≠ p := by
    intro hsep; subst hsep
    obtain ⟨u', hu', huu'⟩ := exists_mate hC hG htop hp hu
    have hzu' := mate_unique hC hG htop hu hu' huu' hzs huz
    have hw_not_Sp := notMem_fibre_of_ne hC hq hp hpq.symm
      (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G q w).mpr hqw, hwC⟩)
    exact (mate_partition hC hG htop hp hu hu' huu' hwC hw_not_Sp).mp huw (hzu' ▸ hwz.symm)
  have hsq : s ≠ q := by
    intro hseq; subst hseq
    have hqu : s ≠ u := fun h ↦ notMem_of_mem_fibre hu (h ▸ hq)
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨(mem_neighborFinset G w s).mpr hqw.symm,
          (mem_neighborFinset G z s).mpr (adj_of_mem_fibre hzs).symm⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
          ⟨(mem_neighborFinset G w u).mpr huw.symm, (mem_neighborFinset G z u).mpr huz.symm⟩)⟩)
    rw [Finset.card_pair hqu, hG.card_neighborFinset_inter_eq hwz, hl] at hle; omega
  have hC_eq : {p, q, r} = C := by
    refine Finset.eq_of_subset_of_card_le ?_ (by
      rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr, hC.card_eq])
    simp [Finset.insert_subset_iff, hp, hq, hr]
  rw [← hC_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs
  have hsr : s = r := by rcases hs with rfl | rfl | rfl <;> tauto
  exact ⟨z, hsr ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset G u z).mpr huz, hzs⟩, hwz⟩

private lemma card_le_of_common_nbr (hC : G.IsRegularCliqueWith C 3 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤)
    {x : V} {A B : Finset V} (hA : ∀ w ∈ A, G.Adj x w)
    (hmap : ∀ w ∈ A, ∃ z ∈ B, G.Adj x z ∧ G.Adj w z) : A.card ≤ B.card := by
  have hl : l = 1 := hC.edge_common_eq_of_eq_one_of_ne_top hG rfl htop
  choose f hfB hfx hfw using fun w (hw : w ∈ A) ↦ hmap w hw
  refine Finset.card_le_card_of_injOn (fun w ↦ if hw : w ∈ A then f w hw else w)
    (fun w hw ↦ by
      have hw' : w ∈ A := hw
      simpa [dite_eq_left, hw'] using hfB w hw') ?_
  intro w₁ hw₁ w₂ hw₂ heq
  have hw₁' : w₁ ∈ A := hw₁; have hw₂' : w₂ ∈ A := hw₂
  have heq' : f w₁ hw₁' = f w₂ hw₂' := by simpa [dite_eq_left, hw₁', hw₂'] using heq
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [hG.card_neighborFinset_inter_eq (hfx w₁ hw₁'), hl])
  have h1 : w₁ ∈ G.neighborFinset x ∩ G.neighborFinset (f w₁ hw₁') :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset G x w₁).mpr (hA w₁ hw₁'),
      (mem_neighborFinset G _ _).mpr (hfw w₁ hw₁').symm⟩
  have h2 : w₂ ∈ G.neighborFinset x ∩ G.neighborFinset (f w₁ hw₁') :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset G x w₂).mpr (hA w₂ hw₂'),
      (mem_neighborFinset G _ _).mpr (heq' ▸ (hfw w₂ hw₂').symm)⟩
  rw [hc, Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm

private lemma card_inter_other_fibre_eq (hC : G.IsRegularCliqueWith C 3 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤)
    {p q : V} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    {u : V} (hu : u ∈ G.neighborFinset p \ C) :
    (G.neighborFinset u ∩ (G.neighborFinset q \ C)).card = k / 2 - 1 ∧ Even k ∧ 4 ≤ k := by
  have hk3 : 3 ≤ k := hC.le_deg_of_ne_top hG htop
  obtain ⟨r, hr, hrp, hqr, hC_eq⟩ := three_clique_third hC hp hq hpq
  have hle_qr : ∀ {a b : V}, a ∈ C → b ∈ C → p ≠ a → p ≠ b → a ≠ b →
      (G.neighborFinset u ∩ (G.neighborFinset a \ C)).card ≤
        (G.neighborFinset u ∩ (G.neighborFinset b \ C)).card := fun ha hb hpa hpb hab ↦
    card_le_of_common_nbr hC hG htop
      (fun w hw ↦ (mem_neighborFinset G u w).mp (Finset.mem_inter.mp hw).1)
      (fun w hw ↦ by
        obtain ⟨z, hzm, hwz⟩ := exists_common_other_fibre hC hG htop hp ha hb hpa hpb hab hu hw
        exact ⟨z, hzm, (mem_neighborFinset G u z).mp (Finset.mem_inter.mp hzm).1, hwz⟩)
  have heq_qr : (G.neighborFinset u ∩ (G.neighborFinset q \ C)).card =
      (G.neighborFinset u ∩ (G.neighborFinset r \ C)).card :=
    le_antisymm (hle_qr hq hr hpq hrp hqr) (hle_qr hr hq hrp hpq hqr.symm)
  obtain ⟨u', hu', huu'⟩ := exists_mate hC hG htop hp hu
  have hpart : G.neighborFinset u \ (C ∪ (G.neighborFinset p \ C)) =
      (G.neighborFinset u ∩ (G.neighborFinset q \ C)) ∪
        (G.neighborFinset u ∩ (G.neighborFinset r \ C)) := by
    ext w; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun ⟨huw, hnw⟩ ↦ ?_, ?_⟩
    · have hwC : w ∉ C := fun h ↦ hnw (Or.inl h)
      obtain ⟨s, hs, hsw⟩ := exists_fibre_of_notMem hC hwC
      rw [← hC_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs
      rw [Finset.mem_sdiff, mem_neighborFinset] at hsw
      rcases hs with rfl | rfl | rfl
      · exact False.elim (hnw (Or.inr ⟨hsw.1, hwC⟩))
      · exact Or.inl ⟨huw, hsw.1, hwC⟩
      · exact Or.inr ⟨huw, hsw.1, hwC⟩
    · rintro (⟨huw, hqw, hwC⟩ | ⟨huw, hrw, hwC⟩)
      · exact ⟨huw, not_or.mpr ⟨hwC, fun h ↦ notMem_fibre_of_ne hC hq hp hpq.symm
          (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G q w).mpr hqw, hwC⟩)
          (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G p w).mpr h.1, h.2⟩)⟩⟩
      · exact ⟨huw, not_or.mpr ⟨hwC, fun h ↦ notMem_fibre_of_ne hC hr hp hrp.symm
          (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G r w).mpr hrw, hwC⟩)
          (Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G p w).mpr h.1, h.2⟩)⟩⟩
  have hdis : Disjoint (G.neighborFinset u ∩ (G.neighborFinset q \ C))
      (G.neighborFinset u ∩ (G.neighborFinset r \ C)) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ notMem_fibre_of_ne hC hq hr hqr
      (Finset.mem_inter.mp hw1).2 (Finset.mem_inter.mp hw2).2
  have hsum := Finset.card_union_of_disjoint hdis
  rw [← hpart, card_sdiff_union_fibre_eq hC hG htop hp hu hu' huu', ← heq_qr] at hsum
  exact ⟨by omega, ⟨(G.neighborFinset u ∩ (G.neighborFinset q \ C)).card + 1, by omega⟩, by omega⟩

private lemma common_same_fibre (hC : G.IsRegularCliqueWith C 3 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤)
    {p x y : V} (hp : p ∈ C) (hxp : x ∈ G.neighborFinset p \ C)
    (hyq : y ∈ G.neighborFinset p \ C) (hxy : x ≠ y) (hna : ¬ G.Adj x y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card = k / 2 := by
  obtain ⟨q₀, hq₀_er⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hp, hC.card_eq]; omega)
  have hq₀ := Finset.mem_erase.mp hq₀_er
  have hk4 : 4 ≤ k := (card_inter_other_fibre_eq hC hG htop hp hq₀.2 hq₀.1.symm hxp).2.2
  let S (z : V) : Finset V := G.neighborFinset z \ C
  obtain ⟨x', hx', hxx'⟩ := exists_mate hC hG htop hp hxp
  obtain ⟨y', hy', hyy'⟩ := exists_mate hC hG htop hp hyq
  have hyx : y' ≠ x := fun h ↦ hna (h ▸ hyy'.symm)
  let S1 := (G.neighborFinset x ∩ G.neighborFinset y) \ (C ∪ S p)
  let S2 := (G.neighborFinset x ∩ G.neighborFinset y') \ (C ∪ S p)
  have hS_dis : Disjoint S1 S2 := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
    rw [Finset.mem_sdiff, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset,
      Finset.mem_union] at hw1 hw2
    exact (mate_partition hC hG htop hp hyq hy' hyy'
      (fun h ↦ hw1.2 (Or.inl h)) (fun h ↦ hw1.2 (Or.inr h))).mp hw1.1.2 hw2.1.2
  have hS_union : S1 ∪ S2 = G.neighborFinset x \ (C ∪ S p) := by
    ext w; simp only [S1, S2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
      mem_neighborFinset]
    refine ⟨?_, fun ⟨hxw, hnw⟩ ↦ ?_⟩
    · rintro (⟨⟨hxw, _⟩, hnw⟩ | ⟨⟨hxw, _⟩, hnw⟩) <;> exact ⟨hxw, hnw⟩
    · by_cases hyw : G.Adj y w
      · exact Or.inl ⟨⟨hxw, hyw⟩, hnw⟩
      · exact Or.inr ⟨⟨hxw, (mate_partition hC hG htop hp hy' hyq hyy'.symm
          (fun h ↦ hnw (Or.inl h)) (fun h ↦ hnw (Or.inr h))).mpr hyw⟩, hnw⟩
  obtain ⟨q₁, hq₁_er⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hp, hC.card_eq]; omega)
  have hq₁ := Finset.mem_erase.mp hq₁_er
  obtain ⟨r₁, hr₁_C, hr₁_p, hqr₁, hC_eq⟩ := three_clique_third hC hp hq₁.2 hq₁.1.symm
  have hstep : ∀ {u u' : V}, u ∈ S p → u' ∈ S p → G.Adj u u' → u ≠ x →
      ((G.neighborFinset x ∩ G.neighborFinset u) \ (C ∪ S p)).card ≤
        ((G.neighborFinset x ∩ G.neighborFinset u') \ (C ∪ S p)).card := by
    intro u u' hu hu' huu' hux
    refine card_le_of_common_nbr hC hG htop
      (fun w hw ↦ (mem_neighborFinset G x w).mp
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw).1).1) fun w hw ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset,
      Finset.mem_union] at hw
    obtain ⟨⟨hxw, huw⟩, hnw⟩ := hw
    have hwC : w ∉ C := fun h ↦ hnw (Or.inl h)
    obtain ⟨s, hs, hsw⟩ := exists_fibre_of_notMem hC hwC
    rw [← hC_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs
    have hex_sub : ∀ {a b : V}, a ∈ C → b ∈ C → p ≠ a → p ≠ b → a ≠ b → w ∈ S a →
        ∃ z ∈ (G.neighborFinset x ∩ G.neighborFinset u') \ (C ∪ S p), G.Adj x z ∧ G.Adj w z := by
      intro a b ha hb hpa hpb hab hwa
      obtain ⟨z, hzm, hwz⟩ := exists_common_other_fibre hC hG htop hp ha hb hpa hpb hab
        hxp (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x w).mpr hxw, hwa⟩)
      rw [Finset.mem_inter, mem_neighborFinset] at hzm
      have hzC : z ∉ C := notMem_of_mem_fibre hzm.2
      have hznp : z ∉ S p := notMem_fibre_of_ne hC hb hp hpb.symm hzm.2
      have hnuz : ¬ G.Adj u z := fun huz ↦ by
        have hl : l = 1 := hC.edge_common_eq_of_eq_one_of_ne_top hG rfl htop
        have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_inter.mpr ⟨(mem_neighborFinset G w x).mpr hxw.symm,
              (mem_neighborFinset G z x).mpr hzm.1.symm⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
              ⟨(mem_neighborFinset G w u).mpr huw.symm,
                (mem_neighborFinset G z u).mpr huz.symm⟩)⟩)
        rw [Finset.card_pair hux.symm, hG.card_neighborFinset_inter_eq hwz, hl] at hle; omega
      exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G x z).mpr hzm.1, (mem_neighborFinset G u' z).mpr
          ((mate_partition hC hG htop hp hu' hu huu'.symm hzC hznp).mpr hnuz)⟩,
        fun h ↦ (Finset.mem_union.mp h).elim hzC hznp⟩, hzm.1, hwz⟩
    rcases hs with rfl | rfl | rfl
    · exact False.elim (hnw (Or.inr hsw))
    · exact hex_sub hq₁.2 hr₁_C hq₁.1.symm hr₁_p hqr₁ hsw
    · exact hex_sub hr₁_C hq₁.2 hr₁_p hq₁.1.symm hqr₁.symm hsw
  have hS1_eq_S2 : S1.card = S2.card :=
    le_antisymm (hstep hyq hy' hyy' hxy.symm) (hstep hy' hyq hyy'.symm hyx)
  have hS1_card : S1.card = k / 2 - 1 := by
    have hsum := Finset.card_union_of_disjoint hS_dis
    rw [hS_union, card_sdiff_union_fibre_eq hC hG htop hp hxp hx' hxx', ← hS1_eq_S2] at hsum
    omega
  have hpart : G.neighborFinset x ∩ G.neighborFinset y = {p} ∪ S1 := by
    ext z; simp only [S1, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun ⟨hxz, hyz⟩ ↦ ?_, ?_⟩
    · by_cases hzCS : z ∈ C ∪ S p
      · left
        rcases Finset.mem_union.mp hzCS with hzC | hzSp
        · exact eq_of_mem_fibre_adj hC hp hzC hxp hxz.symm
        · exfalso
          obtain ⟨z', hz', hzz'⟩ := exists_mate hC hG htop hp hzSp
          exact hxy ((mate_unique hC hG htop hzSp hz' hzz' hxp hxz.symm).trans
            (mate_unique hC hG htop hzSp hz' hzz' hyq hyz.symm).symm)
      · exact Or.inr ⟨⟨hxz, hyz⟩, fun h ↦ hzCS (Finset.mem_union.mpr h)⟩
    · rintro (hzp | ⟨⟨hxz, hyz⟩, _⟩)
      · exact ⟨(hzp ▸ (adj_of_mem_fibre hxp).symm), (hzp ▸ (adj_of_mem_fibre hyq).symm)⟩
      · exact ⟨hxz, hyz⟩
  have hp_not : p ∉ S1 := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hp)
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hp_not),
    Finset.card_singleton, hS1_card]; omega

private lemma common_diff_fibre (hC : G.IsRegularCliqueWith C 3 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤)
    {p q x y : V} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    (hxp : x ∈ G.neighborFinset p \ C) (hyq : y ∈ G.neighborFinset q \ C) (hna : ¬ G.Adj x y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card = k / 2 := by
  have hk4 : 4 ≤ k := (card_inter_other_fibre_eq hC hG htop hp hq hpq hxp).2.2
  let S (z : V) : Finset V := G.neighborFinset z \ C
  obtain ⟨r, hr, hrp, hqr, hC_eq⟩ := three_clique_third hC hp hq hpq
  obtain ⟨x', hx', hxx'⟩ := exists_mate hC hG htop hp hxp
  obtain ⟨y', hy', hyy'⟩ := exists_mate hC hG htop hq hyq
  have hx'y : G.Adj x' y := (mate_partition hC hG htop hp hx' hxp hxx'.symm
    (notMem_of_mem_fibre hyq) (notMem_fibre_of_ne hC hq hp hpq.symm hyq)).mpr hna
  have hxy' : G.Adj x y' := ((mate_partition hC hG htop hq hy' hyq hyy'.symm
    (notMem_of_mem_fibre hxp) (notMem_fibre_of_ne hC hp hq hpq hxp)).mpr
    (fun h ↦ hna h.symm)).symm
  have hxy'_sub : G.neighborFinset x ∩ G.neighborFinset y' ⊆ S r := by
    intro z hz; rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
    by_cases hzC : z ∈ C
    · exact (hpq ((eq_of_mem_fibre_adj hC hp hzC hxp hz.1.symm).symm.trans
        (eq_of_mem_fibre_adj hC hq hzC hy' hz.2.symm))).elim
    · obtain ⟨s, hs, hzs⟩ := exists_fibre_of_notMem hC hzC
      rw [← hC_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · have hzx' := mate_unique hC hG htop hxp hx' hxx' hzs hz.1
        have hl : l = 1 := hC.edge_common_eq_of_eq_one_of_ne_top hG rfl htop
        have hqx' : q ≠ x' := fun h ↦ notMem_of_mem_fibre hx' (h ▸ hq)
        have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_inter.mpr ⟨(mem_neighborFinset G y q).mpr (adj_of_mem_fibre hyq).symm,
              (mem_neighborFinset G y' q).mpr (adj_of_mem_fibre hy').symm⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
              ⟨(mem_neighborFinset G y x').mpr hx'y.symm,
                (mem_neighborFinset G y' x').mpr (hzx' ▸ hz.2)⟩)⟩)
        rw [Finset.card_pair hqx', hG.card_neighborFinset_inter_eq hyy', hl] at hle; omega
      · have hzy := mate_unique hC hG htop hy' hyq hyy'.symm hzs hz.2
        exact False.elim (hna (hzy ▸ hz.1))
      · exact hzs
  have hznq : ∀ {z : V}, z ∈ S r → z ∉ S q := fun {z} hzr ↦
    notMem_fibre_of_ne hC hr hq hqr.symm hzr
  have hSr_split : G.neighborFinset x ∩ S r =
      (G.neighborFinset x ∩ G.neighborFinset y ∩ S r) ∪
        (G.neighborFinset x ∩ G.neighborFinset y' ∩ S r) := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun ⟨hxz, hzr⟩ ↦ ?_, ?_⟩
    · by_cases hyz : G.Adj y z
      · exact Or.inl ⟨⟨hxz, hyz⟩, hzr⟩
      · exact Or.inr ⟨⟨hxz, (mate_partition hC hG htop hq hy' hyq hyy'.symm
          (notMem_of_mem_fibre hzr) (hznq hzr)).mpr hyz⟩, hzr⟩
    · rintro (⟨⟨hxz, _⟩, hzr⟩ | ⟨⟨hxz, _⟩, hzr⟩) <;> exact ⟨hxz, hzr⟩
  have hSr_dis : Disjoint (G.neighborFinset x ∩ G.neighborFinset y ∩ S r)
      (G.neighborFinset x ∩ G.neighborFinset y' ∩ S r) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      rw [Finset.mem_inter, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz1 hz2
      exact (mate_partition hC hG htop hq hyq hy' hyy'
        (notMem_of_mem_fibre hz1.2) (hznq hz1.2)).mp hz1.1.2 hz2.1.2
  have hSr_y'_card : (G.neighborFinset x ∩ G.neighborFinset y' ∩ S r).card = 1 := by
    have hl : l = 1 := hC.edge_common_eq_of_eq_one_of_ne_top hG rfl htop
    rw [Finset.inter_eq_left.mpr hxy'_sub, hG.card_neighborFinset_inter_eq hxy', hl]
  have hSr_y_card : (G.neighborFinset x ∩ G.neighborFinset y ∩ S r).card = k / 2 - 2 := by
    have hsum := Finset.card_union_of_disjoint hSr_dis
    rw [← hSr_split, hSr_y'_card, (card_inter_other_fibre_eq hC hG htop hp hr hrp hxp).1] at hsum
    omega
  have hpart : G.neighborFinset x ∩ G.neighborFinset y =
      {x', y'} ∪ (G.neighborFinset x ∩ G.neighborFinset y ∩ S r) := by
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun ⟨hxz, hyz⟩ ↦ ?_, ?_⟩
    · by_cases hzC : z ∈ C
      · exact False.elim (hpq ((eq_of_mem_fibre_adj hC hp hzC hxp hxz.symm).symm.trans
          (eq_of_mem_fibre_adj hC hq hzC hyq hyz.symm)))
      · obtain ⟨s, hs, hzs⟩ := exists_fibre_of_notMem hC hzC
        rw [← hC_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact Or.inl (Or.inl (mate_unique hC hG htop hxp hx' hxx' hzs hxz))
        · exact Or.inl (Or.inr (mate_unique hC hG htop hyq hy' hyy' hzs hyz))
        · exact Or.inr ⟨⟨hxz, hyz⟩, hzs⟩
    · rintro ((rfl | rfl) | ⟨⟨hxz, hyz⟩, _⟩)
      · exact ⟨hxx', hx'y.symm⟩
      · exact ⟨hxy', hyy'⟩
      · exact ⟨hxz, hyz⟩
  have hx'y' : x' ≠ y' := fun h ↦ hpq (eq_of_mem_fibre_adj hC hp hq hx'
    (adj_of_mem_fibre (h ▸ hy'))).symm
  have hdis_xy : Disjoint {x', y'} (G.neighborFinset x ∩ G.neighborFinset y ∩ S r) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hzSr := (Finset.mem_inter.mp hz2).2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · exact notMem_fibre_of_ne hC hr hp hrp.symm hzSr hx'
      · rw [Finset.mem_singleton] at hz1'
        exact notMem_fibre_of_ne hC hr hq hqr.symm hzSr (hz1' ▸ hy')
  rw [hpart, Finset.card_union_of_disjoint hdis_xy, Finset.card_pair hx'y', hSr_y_card]; omega

/-- A `(3, 1)`-regular clique in a non-complete `(v, k, l)`-edge-regular graph forces the degree
`k` to be even. -/
theorem IsRegularCliqueWith.even_deg_of_card_eq_three_of_nexus_eq_one
    (hC : G.IsRegularCliqueWith C 3 1) (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤) :
    Even k := by
  have hk3 : 3 ≤ k := hC.le_deg_of_ne_top hG htop
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hC.card_eq]; omega)
  obtain ⟨q, hq_er⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hp, hC.card_eq]; omega)
  have hq := Finset.mem_erase.mp hq_er
  obtain ⟨u, hu⟩ := Finset.card_pos.mp
    (by rw [hC.card_neighborFinset_sdiff_eq hG hp]; omega)
  exact (card_inter_other_fibre_eq hC hG htop hp hq.2 hq.1.symm hu).2.1

private lemma common_clique_other_fibre (hC : G.IsRegularCliqueWith C 3 1)
    (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤)
    {p q y : V} (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    (hy : y ∈ G.neighborFinset q \ C) :
    (G.neighborFinset p ∩ G.neighborFinset y).card = k / 2 := by
  have hpart : G.neighborFinset p ∩ G.neighborFinset y =
      {q} ∪ (G.neighborFinset y ∩ (G.neighborFinset p \ C)) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      mem_neighborFinset]
    constructor
    · rintro ⟨hpz, hyz⟩
      by_cases hzC : z ∈ C
      · exact Or.inl (eq_of_mem_fibre_adj hC hq hzC hy hyz.symm)
      · exact Or.inr ⟨hyz, hpz, hzC⟩
    · rintro (hzq | ⟨hyz, hpz, _⟩)
      · subst z
        exact ⟨hC.isClique hp hq hpq, (adj_of_mem_fibre hy).symm⟩
      · exact ⟨hpz, hyz⟩
  have hq_not : q ∉ G.neighborFinset y ∩ (G.neighborFinset p \ C) := fun h ↦
    notMem_of_mem_fibre (Finset.mem_inter.mp h).2 hq
  obtain ⟨hcard, ⟨m, hm⟩, hk4⟩ := card_inter_other_fibre_eq hC hG htop hq hp hpq.symm hy
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hq_not),
    Finset.card_singleton, hcard]
  omega

/-- A `(3, 1)`-regular clique in a non-complete `(v, k, l)`-edge-regular graph forces `G` to be
strongly regular with parameters `(v, k, l, k / 2)`. -/
theorem IsRegularCliqueWith.isSRGWith_of_card_eq_three_of_nexus_eq_one
    (hC : G.IsRegularCliqueWith C 3 1) (hG : G.IsEdgeRegularWith v k l) (htop : G ≠ ⊤) :
    G.IsSRGWith v k l (k / 2) := by
  refine hG.isSRGWith_iff.mpr fun x y hxy hna ↦ ?_
  rw [← G.card_neighborFinset_inter_eq_card_commonNeighbors]
  by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
  · exact False.elim (hna (hC.isClique hxC hyC hxy))
  · obtain ⟨q, hq, hyq⟩ := exists_fibre_of_notMem hC hyC
    have hxq : x ≠ q := by rintro rfl; exact hna (adj_of_mem_fibre hyq)
    exact common_clique_other_fibre hC hG htop hxC hq hxq hyq
  · obtain ⟨p, hp, hxp⟩ := exists_fibre_of_notMem hC hxC
    have hyp : y ≠ p := by rintro rfl; exact hna (adj_of_mem_fibre hxp).symm
    rw [Finset.inter_comm]
    exact common_clique_other_fibre hC hG htop hyC hp hyp hxp
  · obtain ⟨p, hp, hxp⟩ := exists_fibre_of_notMem hC hxC
    obtain ⟨q, hq, hyq⟩ := exists_fibre_of_notMem hC hyC
    by_cases hpq : p = q
    · exact common_same_fibre hC hG htop hp hxp (hpq ▸ hyq) hxy hna
    · exact common_diff_fibre hC hG htop hp hq hpq hxp hyq hna

end ThreeOne

section BoundAndWitnesses

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : Finset V} {v k l c e : ℕ}

/-- Any regular clique in a non-strongly-regular edge-regular graph has order at least `4`. -/
theorem IsRegularCliqueWith.four_le_of_not_isStronglyRegular
    (hC : G.IsRegularCliqueWith C c e) (hG : G.IsEdgeRegularWith v k l)
    (hns : ¬ G.IsStronglyRegular) : 4 ≤ c := by
  have htop : G ≠ ⊤ := hG.ne_top_of_not_isStronglyRegular hns
  have hec : e < c := hC.lt_card_of_ne_top hG htop
  have hepos : 0 < e := hC.pos
  by_contra hc
  have hcases : (c = 2 ∧ e = 1) ∨ (c = 3 ∧ e = 1) ∨ (c = 3 ∧ e = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hns (hC.isSRGWith_of_card_eq_two hG htop).isStronglyRegular
  · exact hns (hC.isSRGWith_of_card_eq_three_of_nexus_eq_one hG htop).isStronglyRegular
  · exact hns (hC.isSRGWith_of_card_eq_three_of_nexus_eq_two hG htop).isStronglyRegular

/-- Parameter-free lower bound: any regular clique in a non-strongly-regular edge-regular graph
has cardinality at least `4`. -/
theorem IsRegularClique.four_le_card_of_not_isStronglyRegular
    (hC : G.IsRegularClique C) (hG : G.IsEdgeRegular)
    (hns : ¬ G.IsStronglyRegular) : 4 ≤ C.card := by
  obtain ⟨v, k, l, hGvkl⟩ := hG
  obtain ⟨e, he⟩ := hC
  exact he.isRegularCliqueWith.four_le_of_not_isStronglyRegular hGvkl hns

private def octahedronGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.val + v.val ≠ 5
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel octahedronGraph.Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

private lemma isEdgeRegularWith_octahedron : octahedronGraph.IsEdgeRegularWith 6 4 2 :=
  ⟨rfl, by decide, fun x ↦ by rw [← card_neighborFinset_eq_degree]; revert x; decide,
    fun x y hxy ↦ by
      rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert x y hxy; decide⟩

private lemma isRegularCliqueWith_octahedron :
    octahedronGraph.IsRegularCliqueWith {0, 1, 2} 3 2 :=
  ⟨⟨fun x hx y hy hne ↦ by revert x hx y hy hne; decide, by decide, by decide,
    fun x hx ↦ by revert x hx; decide⟩, by decide⟩

/-- Sharpness witness for `(c, e) = (2, 1)`: `cycleGraph 4` is a non-complete `(4, 2, 0)`-
edge-regular graph with a `(2, 1)`-regular clique that is strongly regular `(4, 2, 0, 2)`. -/
theorem exists_isRegularCliqueWith_two_one_and_isSRGWith :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (C : Finset V) (v k l : ℕ),
      G.IsEdgeRegularWith v k l ∧ G ≠ ⊤ ∧ G.IsRegularCliqueWith C 2 1 ∧ G.IsSRGWith v k l k := by
  have htop : cycleGraph 4 ≠ ⊤ := fun h ↦ by
    have h02 : (cycleGraph 4).Adj 0 2 := h ▸ (top_adj 0 2).mpr (by decide)
    revert h02; decide
  exact ⟨Fin 4, inferInstance, inferInstance, inferInstance, cycleGraph 4, inferInstance, {0, 1},
    4, 2, 0, isEdgeRegularWith_cycleGraph_four, htop, isRegularCliqueWith_cycleGraph_four,
    isSRGWith_cycleGraph_four⟩

/-- Sharpness witness for `(c, e) = (3, 2)`: the octahedron `K_{2, 2, 2}` on `Fin 6` is a
non-complete `(6, 4, 2)`-edge-regular graph with a `(3, 2)`-regular clique that is strongly
regular `(6, 4, 2, 4)`. -/
theorem exists_isRegularCliqueWith_three_two_and_isSRGWith :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (C : Finset V) (v k l : ℕ),
      G.IsEdgeRegularWith v k l ∧ G ≠ ⊤ ∧ G.IsRegularCliqueWith C 3 2 ∧ G.IsSRGWith v k l k := by
  have htop : octahedronGraph ≠ ⊤ := fun h ↦ by
    have h05 : octahedronGraph.Adj 0 5 := h ▸ (top_adj 0 5).mpr (by decide)
    revert h05; decide
  exact ⟨Fin 6, inferInstance, inferInstance, inferInstance, octahedronGraph, inferInstance,
    {0, 1, 2}, 6, 4, 2, isEdgeRegularWith_octahedron, htop, isRegularCliqueWith_octahedron,
    isRegularCliqueWith_octahedron.isSRGWith_of_card_eq_three_of_nexus_eq_two
      isEdgeRegularWith_octahedron htop⟩

end BoundAndWitnesses

end SimpleGraph
