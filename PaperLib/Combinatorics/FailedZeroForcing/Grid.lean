module

public import PaperLib.Combinatorics.FailedZeroForcing.Basic

/-!
# Failed Zero Forcing Numbers of Grid Graphs and Rook's Graphs

Exact failed zero forcing formulas and sharp upper bounds for Cartesian products of path graphs
$P_n \mathbin{\square} P_m$ and complete graphs $K_n \mathbin{\square} K_m$ (rook's graphs),
building directly on `PaperLib.Combinatorics.FailedZeroForcing.Basic`.

## Main declarations

- **Rectangular and square grid graphs**:
  `SimpleGraph.isStalledZeroForcingSet_pathGraph_boxProd_offDiagonal`,
  `SimpleGraph.failedZeroForcingNumber_pathGraph_boxProd_le`,
  `SimpleGraph.failedZeroForcingNumber_pathGraph_boxProd_self`.
- **Rook's graphs**:
  `SimpleGraph.isStalledZeroForcingSet_top_boxProd_top_compl_pair_prod`,
  `SimpleGraph.failedZeroForcingNumber_top_boxProd_top`,
  `SimpleGraph.failedZeroForcingNumber_completeGraph_boxProd`,
  `SimpleGraph.failedZeroForcingNumber_completeGraph_boxProd_comm`.
-/

namespace SimpleGraph

/-! ### 1. Pigeonhole Helpers for Product Grids -/

section ProductPigeonhole

variable {V W : Type*}

private lemma exists_all_mem_row_of_ncard_compl_lt [Fintype V] [Finite W]
    {S : Set (V × W)} (hcard : Sᶜ.ncard < Fintype.card V) :
    ∃ r : V, ∀ c : W, (r, c) ∈ S := by
  by_contra h
  push Not at h
  choose f hf using h
  let g : V → V × W := fun r ↦ (r, f r)
  have hle := Set.ncard_le_ncard (show Set.range g ⊆ Sᶜ by rintro _ ⟨r, rfl⟩; exact hf r)
    (Set.toFinite _)
  rw [Set.ncard_range_of_injective (fun _ _ heq ↦ (Prod.mk.inj heq).1),
    Nat.card_eq_fintype_card] at hle
  omega

private lemma exists_all_mem_col_of_ncard_compl_lt [Finite V] [Fintype W]
    {S : Set (V × W)} (hcard : Sᶜ.ncard < Fintype.card W) :
    ∃ c : W, ∀ r : V, (r, c) ∈ S := by
  let S' : Set (W × V) := Prod.swap '' S
  have hcompl : S'ᶜ = Prod.swap '' Sᶜ := by ext ⟨c, r⟩; simp [S', Set.mem_image]
  have hcard' : S'ᶜ.ncard < Fintype.card W := by
    rwa [hcompl, Set.ncard_image_of_injective _ Prod.swap_injective]
  obtain ⟨c, hc⟩ := exists_all_mem_row_of_ncard_compl_lt hcard'
  exact ⟨c, fun r ↦ by simpa [S'] using hc r⟩

end ProductPigeonhole

/-! ### 2. Rectangular and Square Grid Graphs `pathGraph n □ pathGraph m` -/

section GridGraphs

private def finRevEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private def pathGraphBoxProdRevRowIso (n m : ℕ) :
    (pathGraph n □ pathGraph m) ≃g (pathGraph n □ pathGraph m) where
  toEquiv := Equiv.prodCongr (finRevEquiv n) (Equiv.refl (Fin m))
  map_rel_iff' := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Equiv.prodCongr_apply, finRevEquiv, Equiv.coe_fn_mk, Equiv.refl_apply,
      Prod.map_apply, boxProd_adj, pathGraph_adj, Fin.val_rev, Fin.rev_inj]
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
    constructor <;> rintro (⟨h | h, rfl⟩ | ⟨hadj, heq⟩)
    · exact Or.inl ⟨Or.inr (by omega), rfl⟩
    · exact Or.inl ⟨Or.inl (by omega), rfl⟩
    · exact Or.inr ⟨hadj, heq⟩
    · exact Or.inl ⟨Or.inr (by omega), rfl⟩
    · exact Or.inl ⟨Or.inl (by omega), rfl⟩
    · exact Or.inr ⟨hadj, heq⟩

private lemma isProperStalled_image_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V} (hS : G.IsProperStalledZeroForcingSet S) :
    H.IsProperStalledZeroForcingSet (e '' S) := by
  rw [isProperStalledZeroForcingSet_iff] at hS ⊢
  exact ⟨fun huniv ↦ hS.1 (Set.eq_univ_iff_forall.mpr fun v ↦
    e.injective.mem_set_image.mp (huniv ▸ Set.mem_univ (e v))),
    (e.isStalledZeroForcingSet_image_iff S).mpr hS.2⟩

private lemma exists_not_mem_row_zero {n m : ℕ} (hn : 0 < n) {S : Set (Fin n × Fin m)}
    (hS : (pathGraph n □ pathGraph m).IsProperStalledZeroForcingSet S) :
    ∃ j : Fin m, (⟨0, hn⟩, j) ∉ S := by
  by_contra h0
  push Not at h0
  have hall : ∀ k : ℕ, ∀ (hk : k < n) (j : Fin m), (⟨k, hk⟩, j) ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk j
      cases k with
      | zero => exact h0 j
      | succ k' =>
        by_contra hnot
        have hzf : (pathGraph n □ pathGraph m).ZeroForces S
            (⟨k', by omega⟩, j) (⟨k' + 1, hk⟩, j) := by
          refine (zeroForces_iff _ _ _ _).mpr ⟨ih k' (by omega) (by omega) j, hnot,
            boxProd_adj_left.mpr (by simp [pathGraph_adj]), ?_⟩
          rintro ⟨i', j'⟩ hadj hw
          simp only [boxProd_adj] at hadj
          rcases hadj with ⟨hpi, rfl⟩ | ⟨_, hi⟩
          · rw [pathGraph_adj] at hpi
            dsimp only at hpi
            rcases hpi with h | h
            · exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
            · exact (hw (ih i'.val (by omega) i'.isLt j)).elim
          · exact (hw (hi ▸ ih k' (by omega) (by omega) j')).elim
        exact ((pathGraph n □ pathGraph m).isStalledZeroForcingSet_iff_forall_not_zeroForces S).mp
          hS.2 _ _ hzf
  exact hS.1 (Set.eq_univ_iff_forall.mpr fun ⟨i, j⟩ ↦ hall i.val i.isLt j)

private lemma exists_not_mem_row_last {n m : ℕ} (hn : 0 < n) {S : Set (Fin n × Fin m)}
    (hS : (pathGraph n □ pathGraph m).IsProperStalledZeroForcingSet S) :
    ∃ j : Fin m, (⟨n - 1, by omega⟩, j) ∉ S := by
  let e := pathGraphBoxProdRevRowIso n m
  obtain ⟨j, hj⟩ := exists_not_mem_row_zero hn (isProperStalled_image_of_iso e hS)
  refine ⟨j, fun hmem ↦ hj ⟨(⟨n - 1, by omega⟩, j), hmem, Prod.ext (Fin.ext ?_) rfl⟩⟩
  change (⟨n - 1, by omega⟩ : Fin n).rev.val = 0
  rw [Fin.val_rev]; dsimp; omega

private lemma exists_not_mem_col_zero {n m : ℕ} (hm : 0 < m) {S : Set (Fin n × Fin m)}
    (hS : (pathGraph n □ pathGraph m).IsProperStalledZeroForcingSet S) :
    ∃ i : Fin n, (i, ⟨0, hm⟩) ∉ S := by
  let e := (pathGraph n).boxProdComm (pathGraph m)
  obtain ⟨i, hi⟩ := exists_not_mem_row_zero hm (isProperStalled_image_of_iso e hS)
  exact ⟨i, fun hmem ↦ hi ⟨(i, ⟨0, hm⟩), hmem, rfl⟩⟩

private lemma exists_not_mem_col_last {n m : ℕ} (hm : 0 < m) {S : Set (Fin n × Fin m)}
    (hS : (pathGraph n □ pathGraph m).IsProperStalledZeroForcingSet S) :
    ∃ i : Fin n, (i, ⟨m - 1, by omega⟩) ∉ S := by
  let e := (pathGraph n).boxProdComm (pathGraph m)
  obtain ⟨i, hi⟩ := exists_not_mem_row_last hm (isProperStalled_image_of_iso e hS)
  exact ⟨i, fun hmem ↦ hi ⟨(i, ⟨m - 1, by omega⟩), hmem, rfl⟩⟩

private lemma mem_prev_row_iff_mem_next_row_of_all_mem {n m : ℕ} {S : Set (Fin n × Fin m)}
    (hS : (pathGraph n □ pathGraph m).IsStalledZeroForcingSet S) {r : Fin n}
    (hr : ∀ j : Fin m, (r, j) ∈ S) (hr0 : 0 < r.val) (hr1 : r.val + 1 < n) (j : Fin m) :
    (⟨r.val - 1, by omega⟩, j) ∈ S ↔ (⟨r.val + 1, hr1⟩, j) ∈ S := by
  have hnof := ((pathGraph n □ pathGraph m).isStalledZeroForcingSet_iff_forall_not_zeroForces S).mp
    hS
  constructor
  · intro hprev; by_contra hnext
    refine hnof (r, j) (⟨r.val + 1, hr1⟩, j) ((zeroForces_iff _ _ _ _).mpr
      ⟨hr j, hnext, boxProd_adj_left.mpr (by simp [pathGraph_adj]), ?_⟩)
    rintro ⟨i', j'⟩ hadj hw
    simp only [boxProd_adj] at hadj
    rcases hadj with ⟨hpi, rfl⟩ | ⟨_, hi⟩
    · rw [pathGraph_adj] at hpi
      rcases hpi with h | h
      · exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · exact (hw ((show i' = ⟨r.val - 1, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ hprev)).elim
    · exact (hw (hi ▸ hr j')).elim
  · intro hnext; by_contra hprev
    refine hnof (r, j) (⟨r.val - 1, by omega⟩, j) ((zeroForces_iff _ _ _ _).mpr
      ⟨hr j, hprev, boxProd_adj_left.mpr (by rw [pathGraph_adj]; right; dsimp; omega), ?_⟩)
    rintro ⟨i', j'⟩ hadj hw
    simp only [boxProd_adj] at hadj
    rcases hadj with ⟨hpi, rfl⟩ | ⟨_, hi⟩
    · rw [pathGraph_adj] at hpi
      rcases hpi with h | h
      · exact (hw ((show i' = ⟨r.val + 1, hr1⟩ from Fin.ext (by dsimp; omega)) ▸ hnext)).elim
      · exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · exact (hw (hi ▸ hr j')).elim

private lemma mem_prev_col_iff_mem_next_col_of_all_mem {n m : ℕ} {S : Set (Fin n × Fin m)}
    (hS : (pathGraph n □ pathGraph m).IsStalledZeroForcingSet S) {c : Fin m}
    (hc : ∀ i : Fin n, (i, c) ∈ S) (hc0 : 0 < c.val) (hc1 : c.val + 1 < m) (i : Fin n) :
    (i, ⟨c.val - 1, by omega⟩) ∈ S ↔ (i, ⟨c.val + 1, hc1⟩) ∈ S := by
  let e := (pathGraph n).boxProdComm (pathGraph m)
  have hiff := mem_prev_row_iff_mem_next_row_of_all_mem
    ((e.isStalledZeroForcingSet_image_iff S).mpr hS) (fun k ↦ ⟨(k, c), hc k, rfl⟩) hc0 hc1 i
  have hmem : ∀ c' : Fin m, (c', i) ∈ e '' S ↔ (i, c') ∈ S := fun c' ↦
    ⟨by rintro ⟨⟨a, b⟩, hab, heq⟩; rcases Prod.mk.inj (show (b, a) = (c', i) from heq) with
        ⟨rfl, rfl⟩; exact hab,
     fun h ↦ ⟨(i, c'), h, rfl⟩⟩
  rwa [hmem, hmem] at hiff

private def subgridEmbed {n m a p b q : ℕ} (ha : a + p ≤ n) (hb : b + q ≤ m) :
    Fin p × Fin q → Fin n × Fin m :=
  fun x ↦ (⟨a + x.1.val, by omega⟩, ⟨b + x.2.val, by omega⟩)

private lemma subgridEmbed_injective {n m a p b q : ℕ} (ha : a + p ≤ n) (hb : b + q ≤ m) :
    Function.Injective (subgridEmbed ha hb) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h1 := congrArg (fun x : Fin n × Fin m ↦ x.1.val) h
  have h2 := congrArg (fun x : Fin n × Fin m ↦ x.2.val) h
  dsimp only [subgridEmbed] at h1 h2
  exact Prod.ext (Fin.ext (Nat.add_left_cancel h1)) (Fin.ext (Nat.add_left_cancel h2))

private lemma pathGraph_adj_shift {n a p : ℕ} (ha : a + p ≤ n) (k : Fin p) (i' : Fin n)
    (hadj : (pathGraph n).Adj ⟨a + k.val, by omega⟩ i') :
    (∃ h : 0 < a, i' = ⟨a - 1, by omega⟩) ∨
    (∃ h : a + p < n, i' = ⟨a + p, h⟩) ∨
    (∃ k' : Fin p, i' = ⟨a + k'.val, by omega⟩ ∧ (pathGraph p).Adj k k') := by
  rw [pathGraph_adj] at hadj
  dsimp only at hadj
  rcases hadj with h | h
  · by_cases htop : k.val + 1 < p
    · exact Or.inr (Or.inr ⟨⟨k.val + 1, htop⟩, Fin.ext (by dsimp; omega),
        by simp [pathGraph_adj]⟩)
    · exact Or.inr (Or.inl ⟨by omega, Fin.ext (by dsimp; omega)⟩)
  · by_cases hbot : 0 < k.val
    · exact Or.inr (Or.inr ⟨⟨k.val - 1, by omega⟩, Fin.ext (by dsimp; omega),
        by rw [pathGraph_adj]; right; dsimp; omega⟩)
    · exact Or.inl ⟨by omega, Fin.ext (by dsimp; omega)⟩

private lemma isStalledZeroForcingSet_preimage_subgrid {n m a p b q : ℕ}
    (ha : a + p ≤ n) (hb : b + q ≤ m) {S : Set (Fin n × Fin m)}
    (hS : (pathGraph n □ pathGraph m).IsStalledZeroForcingSet S)
    (hrow_lo : ∀ (h : 0 < a) (j : Fin m), (⟨a - 1, by omega⟩, j) ∈ S)
    (hrow_hi : ∀ (h : a + p < n) (j : Fin m), (⟨a + p, h⟩, j) ∈ S)
    (hcol_lo : ∀ (h : 0 < b) (i : Fin n), (i, ⟨b - 1, by omega⟩) ∈ S)
    (hcol_hi : ∀ (h : b + q < m) (i : Fin n), (i, ⟨b + q, h⟩) ∈ S) :
    (pathGraph p □ pathGraph q).IsStalledZeroForcingSet (subgridEmbed ha hb ⁻¹' S) := by
  rw [isStalledZeroForcingSet_iff_forall_not_zeroForces]
  intro u v hf
  have hadj_uv : (pathGraph n □ pathGraph m).Adj (subgridEmbed ha hb u) (subgridEmbed ha hb v) := by
    rcases boxProd_adj.mp hf.2.2.1 with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · refine boxProd_adj.mpr (Or.inl ⟨?_, by simp [subgridEmbed, h2]⟩)
      rw [pathGraph_adj] at h1 ⊢; dsimp only [subgridEmbed]; omega
    · refine boxProd_adj.mpr (Or.inr ⟨?_, by simp [subgridEmbed, h1]⟩)
      rw [pathGraph_adj] at h2 ⊢; dsimp only [subgridEmbed]; omega
  have hzf : (pathGraph n □ pathGraph m).ZeroForces S
      (subgridEmbed ha hb u) (subgridEmbed ha hb v) := by
    refine (zeroForces_iff _ _ _ _).mpr ⟨hf.1, hf.2.1, hadj_uv, ?_⟩
    rintro ⟨i', j'⟩ hadj hw
    rcases boxProd_adj.mp hadj with ⟨hpi, hj'⟩ | ⟨hpj, hi'⟩
    · rcases pathGraph_adj_shift ha u.1 i' hpi with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨k', rfl, hadj'⟩
      · exact (hw (hrow_lo h j')).elim
      · exact (hw (hrow_hi h j')).elim
      · have heq : subgridEmbed ha hb (k', u.2) = (⟨a + k'.val, by omega⟩, j') :=
          Prod.ext rfl hj'
        exact heq ▸ congrArg (subgridEmbed ha hb)
          (hf.2.2.2 (k', u.2) (boxProd_adj_left.mpr hadj') (by rwa [Set.mem_preimage, heq]))
    · rcases pathGraph_adj_shift hb u.2 j' hpj with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨k', rfl, hadj'⟩
      · exact (hw (hcol_lo h i')).elim
      · exact (hw (hcol_hi h i')).elim
      · have heq : subgridEmbed ha hb (u.1, k') = (i', ⟨b + k'.val, by omega⟩) :=
          Prod.ext hi' rfl
        exact heq ▸ congrArg (subgridEmbed ha hb)
          (hf.2.2.2 (u.1, k') (boxProd_adj_right.mpr hadj') (by rwa [Set.mem_preimage, heq]))
  exact ((pathGraph n □ pathGraph m).isStalledZeroForcingSet_iff_forall_not_zeroForces S).mp
    hS _ _ hzf

private lemma subgrid_row_reflect_iff {n m b q : ℕ} (hb : b + q ≤ m) {S : Set (Fin n × Fin m)}
    (hS : (pathGraph n □ pathGraph m).IsStalledZeroForcingSet S)
    {r : Fin n} (hr : ∀ j : Fin m, (r, j) ∈ S) (hr0 : 0 < r.val) (hr1 : r.val + 1 < n)
    (hlo : (pathGraph r.val □ pathGraph q).IsStalledZeroForcingSet
      (subgridEmbed (n := n) (m := m) (a := 0) (p := r.val) (b := b) (q := q)
        (by omega) hb ⁻¹' S))
    (hhi : (pathGraph (n - 1 - r.val) □ pathGraph q).IsStalledZeroForcingSet
      (subgridEmbed (n := n) (m := m) (a := r.val + 1) (p := n - 1 - r.val) (b := b) (q := q)
        (by omega) hb ⁻¹' S)) :
    (subgridEmbed (n := n) (m := m) (a := 0) (p := r.val) (b := b) (q := q)
      (by omega) hb ⁻¹' S ≠ Set.univ) ↔
    (subgridEmbed (n := n) (m := m) (a := r.val + 1) (p := n - 1 - r.val) (b := b) (q := q)
      (by omega) hb ⁻¹' S ≠ Set.univ) := by
  constructor
  · intro hne
    obtain ⟨j, hj⟩ := exists_not_mem_row_last hr0 ⟨hne, hlo⟩
    have hnot : (⟨r.val + 1, hr1⟩, ⟨b + j.val, by omega⟩) ∉ S :=
      mt (mem_prev_row_iff_mem_next_row_of_all_mem hS hr hr0 hr1 ⟨b + j.val, by omega⟩).mpr
        (by simpa [subgridEmbed] using hj)
    intro huniv
    have hmem := huniv ▸ Set.mem_univ ((⟨0, by omega⟩ : Fin (n - 1 - r.val)), j)
    exact hnot (by simpa [subgridEmbed] using hmem)
  · intro hne
    obtain ⟨j, hj⟩ := exists_not_mem_row_zero (by omega : 0 < n - 1 - r.val) ⟨hne, hhi⟩
    have hnot : (⟨r.val - 1, by omega⟩, ⟨b + j.val, by omega⟩) ∉ S :=
      mt (mem_prev_row_iff_mem_next_row_of_all_mem hS hr hr0 hr1 ⟨b + j.val, by omega⟩).mp
        (by simpa [subgridEmbed] using hj)
    intro huniv
    have hmem := huniv ▸ Set.mem_univ ((⟨r.val - 1, by omega⟩ : Fin r.val), j)
    exact hnot (by simpa [subgridEmbed] using hmem)

private lemma subgrid_col_reflect_iff {n m a p : ℕ} (ha : a + p ≤ n) {S : Set (Fin n × Fin m)}
    (hS : (pathGraph n □ pathGraph m).IsStalledZeroForcingSet S)
    {c : Fin m} (hc : ∀ i : Fin n, (i, c) ∈ S) (hc0 : 0 < c.val) (hc1 : c.val + 1 < m)
    (hlo : (pathGraph p □ pathGraph c.val).IsStalledZeroForcingSet
      (subgridEmbed (n := n) (m := m) (a := a) (p := p) (b := 0) (q := c.val)
        ha (by omega) ⁻¹' S))
    (hhi : (pathGraph p □ pathGraph (m - 1 - c.val)).IsStalledZeroForcingSet
      (subgridEmbed (n := n) (m := m) (a := a) (p := p) (b := c.val + 1) (q := m - 1 - c.val)
        ha (by omega) ⁻¹' S)) :
    (subgridEmbed (n := n) (m := m) (a := a) (p := p) (b := 0) (q := c.val)
      ha (by omega) ⁻¹' S ≠ Set.univ) ↔
    (subgridEmbed (n := n) (m := m) (a := a) (p := p) (b := c.val + 1) (q := m - 1 - c.val)
      ha (by omega) ⁻¹' S ≠ Set.univ) := by
  constructor
  · intro hne
    obtain ⟨i, hi⟩ := exists_not_mem_col_last hc0 ⟨hne, hlo⟩
    have hnot : (⟨a + i.val, by omega⟩, ⟨c.val + 1, hc1⟩) ∉ S :=
      mt (mem_prev_col_iff_mem_next_col_of_all_mem hS hc hc0 hc1 ⟨a + i.val, by omega⟩).mpr
        (by simpa [subgridEmbed] using hi)
    intro huniv
    have hmem := huniv ▸ Set.mem_univ (i, (⟨0, by omega⟩ : Fin (m - 1 - c.val)))
    exact hnot (by simpa [subgridEmbed] using hmem)
  · intro hne
    obtain ⟨i, hi⟩ := exists_not_mem_col_zero (by omega : 0 < m - 1 - c.val) ⟨hne, hhi⟩
    have hnot : (⟨a + i.val, by omega⟩, ⟨c.val - 1, by omega⟩) ∉ S :=
      mt (mem_prev_col_iff_mem_next_col_of_all_mem hS hc hc0 hc1 ⟨a + i.val, by omega⟩).mp
        (by simpa [subgridEmbed] using hi)
    intro huniv
    have hmem := huniv ▸ Set.mem_univ (i, (⟨c.val - 1, by omega⟩ : Fin c.val))
    exact hnot (by simpa [subgridEmbed] using hmem)

private lemma subgridEmbed_image_disjoint_fst {n m a₁ p₁ b₁ q₁ a₂ p₂ b₂ q₂ : ℕ}
    (ha₁ : a₁ + p₁ ≤ n) (hb₁ : b₁ + q₁ ≤ m) (ha₂ : a₂ + p₂ ≤ n) (hb₂ : b₂ + q₂ ≤ m)
    (hsep : a₁ + p₁ ≤ a₂) (A : Set (Fin p₁ × Fin q₁)) (B : Set (Fin p₂ × Fin q₂)) :
    Disjoint (subgridEmbed ha₁ hb₁ '' A) (subgridEmbed ha₂ hb₂ '' B) :=
  Set.disjoint_left.mpr fun _ ⟨_, _, heq₁⟩ ⟨_, _, heq₂⟩ ↦ by
    have h1 := congrArg (fun p : Fin n × Fin m ↦ p.1.val) (heq₂.trans heq₁.symm)
    dsimp only [subgridEmbed] at h1; omega

private lemma subgridEmbed_image_disjoint_snd {n m a₁ p₁ b₁ q₁ a₂ p₂ b₂ q₂ : ℕ}
    (ha₁ : a₁ + p₁ ≤ n) (hb₁ : b₁ + q₁ ≤ m) (ha₂ : a₂ + p₂ ≤ n) (hb₂ : b₂ + q₂ ≤ m)
    (hsep : b₁ + q₁ ≤ b₂) (A : Set (Fin p₁ × Fin q₁)) (B : Set (Fin p₂ × Fin q₂)) :
    Disjoint (subgridEmbed ha₁ hb₁ '' A) (subgridEmbed ha₂ hb₂ '' B) :=
  Set.disjoint_left.mpr fun _ ⟨_, _, heq₁⟩ ⟨_, _, heq₂⟩ ↦ by
    have h2 := congrArg (fun p : Fin n × Fin m ↦ p.2.val) (heq₂.trans heq₁.symm)
    dsimp only [subgridEmbed] at h2; omega

private lemma ncard_four_disjoint_subset {α : Type*} [Finite α] {A B C D T : Set α}
    (hA : A ⊆ T) (hB : B ⊆ T) (hC : C ⊆ T) (hD : D ⊆ T)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    A.ncard + B.ncard + C.ncard + D.ncard ≤ T.ncard := by
  have h1 := Set.ncard_union_eq hAB (Set.toFinite A) (Set.toFinite B)
  have h2 := Set.ncard_union_eq (Disjoint.union_left hAC hBC) (Set.toFinite _) (Set.toFinite C)
  have h3 := Set.ncard_union_eq (Disjoint.union_left (Disjoint.union_left hAD hBD) hCD)
    (Set.toFinite _) (Set.toFinite D)
  have hle := Set.ncard_le_ncard
    (Set.union_subset (Set.union_subset (Set.union_subset hA hB) hC) hD) (Set.toFinite T)
  omega

private lemma subgrid_preimage_ne_univ_of_not_mem {n m a p b q : ℕ}
    (ha : a + p ≤ n) (hb : b + q ≤ m) {S : Set (Fin n × Fin m)} {i : Fin n} {j : Fin m}
    (hx : (i, j) ∉ S) (hi₁ : a ≤ i.val) (hi₂ : i.val < a + p)
    (hj₁ : b ≤ j.val) (hj₂ : j.val < b + q) :
    subgridEmbed ha hb ⁻¹' S ≠ Set.univ := by
  intro huniv
  let u : Fin p × Fin q := (⟨i.val - a, by omega⟩, ⟨j.val - b, by omega⟩)
  have heq : subgridEmbed ha hb u = (i, j) :=
    Prod.ext (Fin.ext (by dsimp [subgridEmbed, u]; omega))
      (Fin.ext (by dsimp [subgridEmbed, u]; omega))
  exact hx (heq ▸ (huniv ▸ Set.mem_univ u : u ∈ subgridEmbed ha hb ⁻¹' S))

private lemma min_le_ncard_compl_of_isProperStalled_pathGraph_boxProd :
    ∀ s n m : ℕ, n + m = s → ∀ {S : Set (Fin n × Fin m)},
      (pathGraph n □ pathGraph m).IsProperStalledZeroForcingSet S → min n m ≤ Sᶜ.ncard := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro n m hnm S hS
    by_cases hlt : Sᶜ.ncard < min n m
    · exfalso
      have hne_compl : Sᶜ.Nonempty := Set.nonempty_compl.mpr hS.1
      have hpos_compl : 1 ≤ Sᶜ.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne_compl
      obtain ⟨r, hr⟩ := exists_all_mem_row_of_ncard_compl_lt
        (show Sᶜ.ncard < Fintype.card (Fin n) by simp; omega)
      obtain ⟨c, hc⟩ := exists_all_mem_col_of_ncard_compl_lt
        (show Sᶜ.ncard < Fintype.card (Fin m) by simp; omega)
      have hr0 : 0 < r.val := by
        by_contra h0; obtain ⟨j, hj⟩ := exists_not_mem_row_zero (by omega : 0 < n) hS
        exact hj ((show r = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ hr j)
      have hr1 : r.val + 1 < n := by
        by_contra h1; obtain ⟨j, hj⟩ := exists_not_mem_row_last (by omega : 0 < n) hS
        exact hj ((show r = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ hr j)
      have hc0 : 0 < c.val := by
        by_contra h0; obtain ⟨i, hi⟩ := exists_not_mem_col_zero (by omega : 0 < m) hS
        exact hi ((show c = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ hc i)
      have hc1 : c.val + 1 < m := by
        by_contra h1; obtain ⟨i, hi⟩ := exists_not_mem_col_last (by omega : 0 < m) hS
        exact hi ((show c = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ hc i)
      let f₁ := subgridEmbed (n := n) (m := m) (a := 0) (p := r.val) (b := 0) (q := c.val)
        (by omega) (by omega)
      let f₂ := subgridEmbed (n := n) (m := m) (a := 0) (p := r.val) (b := c.val + 1)
        (q := m - 1 - c.val) (by omega) (by omega)
      let f₃ := subgridEmbed (n := n) (m := m) (a := r.val + 1) (p := n - 1 - r.val) (b := 0)
        (q := c.val) (by omega) (by omega)
      let f₄ := subgridEmbed (n := n) (m := m) (a := r.val + 1) (p := n - 1 - r.val)
        (b := c.val + 1) (q := m - 1 - c.val) (by omega) (by omega)
      have hr_zero : ∀ (h : 0 + r.val < n) (j : Fin m), (⟨0 + r.val, h⟩, j) ∈ S := fun _ j ↦
        (show r = ⟨0 + r.val, _⟩ from Fin.ext (by simp)) ▸ hr j
      have hc_zero : ∀ (h : 0 + c.val < m) (i : Fin n), (i, ⟨0 + c.val, h⟩) ∈ S := fun _ i ↦
        (show c = ⟨0 + c.val, _⟩ from Fin.ext (by simp)) ▸ hc i
      have hst₁ : (pathGraph r.val □ pathGraph c.val).IsStalledZeroForcingSet (f₁ ⁻¹' S) :=
        isStalledZeroForcingSet_preimage_subgrid (by omega) (by omega) hS.2
          (fun h ↦ by omega) hr_zero (fun h ↦ by omega) hc_zero
      have hst₂ : (pathGraph r.val □ pathGraph (m - 1 - c.val)).IsStalledZeroForcingSet
          (f₂ ⁻¹' S) :=
        isStalledZeroForcingSet_preimage_subgrid (by omega) (by omega) hS.2
          (fun h ↦ by omega) hr_zero (fun _ i ↦ hc i) (fun h ↦ by omega)
      have hst₃ : (pathGraph (n - 1 - r.val) □ pathGraph c.val).IsStalledZeroForcingSet
          (f₃ ⁻¹' S) :=
        isStalledZeroForcingSet_preimage_subgrid (by omega) (by omega) hS.2
          (fun _ j ↦ hr j) (fun h ↦ by omega) (fun h ↦ by omega) hc_zero
      have hst₄ : (pathGraph (n - 1 - r.val) □ pathGraph (m - 1 - c.val)).IsStalledZeroForcingSet
          (f₄ ⁻¹' S) :=
        isStalledZeroForcingSet_preimage_subgrid (by omega) (by omega) hS.2
          (fun _ j ↦ hr j) (fun h ↦ by omega) (fun _ i ↦ hc i) (fun h ↦ by omega)
      have h13 := subgrid_row_reflect_iff (b := 0) (q := c.val) (by omega) hS.2 hr hr0 hr1
        hst₁ hst₃
      have h12 := subgrid_col_reflect_iff (a := 0) (p := r.val) (by omega) hS.2 hc hc0 hc1
        hst₁ hst₂
      have h24 := subgrid_row_reflect_iff (b := c.val + 1) (q := m - 1 - c.val) (by omega)
        hS.2 hr hr0 hr1 hst₂ hst₄
      have hne₁ : f₁ ⁻¹' S ≠ Set.univ := by
        obtain ⟨⟨i, j⟩, hij⟩ := hne_compl
        have hir : i.val ≠ r.val := fun heq ↦ hij (Fin.ext heq ▸ hr j)
        have hjc : j.val ≠ c.val := fun heq ↦ hij (Fin.ext heq ▸ hc i)
        rcases lt_or_gt_of_ne hir with hlt_r | hgt_r <;>
          rcases lt_or_gt_of_ne hjc with hlt_c | hgt_c
        · exact subgrid_preimage_ne_univ_of_not_mem _ _ hij (by omega) (by omega)
            (by omega) (by omega)
        · exact h12.mpr (subgrid_preimage_ne_univ_of_not_mem _ _ hij (by omega) (by omega)
            (by omega) (by omega))
        · exact h13.mpr (subgrid_preimage_ne_univ_of_not_mem _ _ hij (by omega) (by omega)
            (by omega) (by omega))
        · exact h12.mpr (h24.mpr (subgrid_preimage_ne_univ_of_not_mem _ _ hij (by omega)
            (by omega) (by omega) (by omega)))
      have hb₁ : min r.val c.val ≤ (f₁ ⁻¹' S)ᶜ.ncard :=
        ih (r.val + c.val) (by omega) r.val c.val rfl ⟨hne₁, hst₁⟩
      have hb₂ : min r.val (m - 1 - c.val) ≤ (f₂ ⁻¹' S)ᶜ.ncard :=
        ih (r.val + (m - 1 - c.val)) (by omega) r.val (m - 1 - c.val) rfl ⟨h12.mp hne₁, hst₂⟩
      have hb₃ : min (n - 1 - r.val) c.val ≤ (f₃ ⁻¹' S)ᶜ.ncard :=
        ih ((n - 1 - r.val) + c.val) (by omega) (n - 1 - r.val) c.val rfl ⟨h13.mp hne₁, hst₃⟩
      have hb₄ : min (n - 1 - r.val) (m - 1 - c.val) ≤ (f₄ ⁻¹' S)ᶜ.ncard :=
        ih ((n - 1 - r.val) + (m - 1 - c.val)) (by omega) (n - 1 - r.val) (m - 1 - c.val) rfl
          ⟨h24.mp (h12.mp hne₁), hst₄⟩
      have hsum := ncard_four_disjoint_subset
        (A := f₁ '' (f₁ ⁻¹' S)ᶜ) (B := f₂ '' (f₂ ⁻¹' S)ᶜ)
        (C := f₃ '' (f₃ ⁻¹' S)ᶜ) (D := f₄ '' (f₄ ⁻¹' S)ᶜ) (T := Sᶜ)
        (by rintro _ ⟨u, hu, rfl⟩; exact hu) (by rintro _ ⟨u, hu, rfl⟩; exact hu)
        (by rintro _ ⟨u, hu, rfl⟩; exact hu) (by rintro _ ⟨u, hu, rfl⟩; exact hu)
        (subgridEmbed_image_disjoint_snd _ _ _ _ (by omega) _ _)
        (subgridEmbed_image_disjoint_fst _ _ _ _ (by omega) _ _)
        (subgridEmbed_image_disjoint_fst _ _ _ _ (by omega) _ _)
        (subgridEmbed_image_disjoint_fst _ _ _ _ (by omega) _ _)
        (subgridEmbed_image_disjoint_fst _ _ _ _ (by omega) _ _)
        (subgridEmbed_image_disjoint_snd _ _ _ _ (by omega) _ _)
      rw [Set.ncard_image_of_injective _ (subgridEmbed_injective _ _),
        Set.ncard_image_of_injective _ (subgridEmbed_injective _ _),
        Set.ncard_image_of_injective _ (subgridEmbed_injective _ _),
        Set.ncard_image_of_injective _ (subgridEmbed_injective _ _)] at hsum
      omega
    · omega

/-- The off-diagonal set `{(i, j) | i ≠ j}` is a stalled zero forcing set of the square grid graph
`pathGraph n □ pathGraph n`. -/
public theorem isStalledZeroForcingSet_pathGraph_boxProd_offDiagonal (n : ℕ) :
    (pathGraph n □ pathGraph n).IsStalledZeroForcingSet {p : Fin n × Fin n | p.1 ≠ p.2} := by
  rw [isStalledZeroForcingSet_iff_two_uncolored_neighbors]
  rintro ⟨i, j⟩ hij
  by_cases hadj : (pathGraph n).Adj i j
  · refine Or.inr ⟨(i, i), (j, j), fun h ↦ hij (Prod.mk.inj h).1, by simp, by simp,
      boxProd_adj_right.mpr hadj.symm, boxProd_adj_left.mpr hadj⟩
  · refine Or.inl ?_
    rintro ⟨i', j'⟩ hnb heq
    have hij' : i' = j' := by simpa only [Set.mem_ofPred_eq, not_not] using heq
    subst hij'
    rcases boxProd_adj.mp hnb with ⟨hpi, rfl⟩ | ⟨hpj, rfl⟩
    · exact hadj hpi
    · exact hadj hpj.symm

/-- Upper bound for the failed zero forcing number of a rectangular grid graph:
$F(P_n \mathbin{\square} P_m) \le nm - \min(n, m)$. -/
public theorem failedZeroForcingNumber_pathGraph_boxProd_le (n m : ℕ) :
    (pathGraph n □ pathGraph m).failedZeroForcingNumber ≤ n * m - min n m := by
  by_cases hne : Nonempty (Fin n × Fin m)
  · obtain ⟨S, hS⟩ := (pathGraph n □ pathGraph m).exists_isMaximumFailedZeroForcingSet
    have hcard : S.ncard = (pathGraph n □ pathGraph m).failedZeroForcingNumber :=
      (isMaximumFailedZeroForcingSet_iff_ncard_eq.mp hS).2
    have hmin : min n m ≤ Sᶜ.ncard :=
      min_le_ncard_compl_of_isProperStalled_pathGraph_boxProd (n + m) n m rfl
        hS.isProperStalledZeroForcingSet
    have hsum := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
    omega
  · have : IsEmpty (Fin n × Fin m) := not_nonempty_iff.mp hne
    rw [(pathGraph n □ pathGraph m).failedZeroForcingNumber_eq_zero_of_isEmpty]
    exact Nat.zero_le _

/-- Exact failed zero forcing number of the $n \times n$ square grid graph:
$F(P_n \mathbin{\square} P_n) = n^2 - n$. -/
public theorem failedZeroForcingNumber_pathGraph_boxProd_self (n : ℕ) :
    (pathGraph n □ pathGraph n).failedZeroForcingNumber = n ^ 2 - n := by
  refine le_antisymm ?_ ?_
  · have hle := failedZeroForcingNumber_pathGraph_boxProd_le n n
    rwa [← sq, min_self] at hle
  · cases n with
    | zero => simp
    | succ n' =>
      let S : Set (Fin (n' + 1) × Fin (n' + 1)) := {p | p.1 ≠ p.2}
      have hst : (pathGraph (n' + 1) □ pathGraph (n' + 1)).IsStalledZeroForcingSet S :=
        isStalledZeroForcingSet_pathGraph_boxProd_offDiagonal (n' + 1)
      have hne : S ≠ Set.univ := fun huniv ↦
        (huniv ▸ Set.mem_univ ((0 : Fin (n' + 1)), (0 : Fin (n' + 1))) :
          ((0 : Fin (n' + 1)), (0 : Fin (n' + 1))) ∈ S) rfl
      have hfail := hst.isFailedZeroForcingSet_of_ne_univ hne
      have hcompl : Sᶜ = Set.range (fun i : Fin (n' + 1) ↦ (i, i)) := by
        ext ⟨i, j⟩
        simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_range, Prod.mk.injEq]
        exact ⟨fun h ↦ ⟨i, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2⟩
      have hcompl_card : Sᶜ.ncard = n' + 1 := by
        rw [hcompl, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1),
          Nat.card_eq_fintype_card, Fintype.card_fin]
      have hsum := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ← sq, hcompl_card] at hsum
      have hle := hfail.ncard_le_failedZeroForcingNumber
      omega

end GridGraphs

/-! ### 3. Rook's Graphs `completeGraph (Fin n) □ completeGraph (Fin m)` -/

section RookGraphs

variable {V W : Type*}

/-- Complementing a `2 × 2` subgrid `({r₀, r₁} ×ˢ {c₀, c₁})ᶜ` yields a stalled zero forcing set of
the rook's graph `(⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)`. -/
public theorem isStalledZeroForcingSet_top_boxProd_top_compl_pair_prod {r₀ r₁ : V} {c₀ c₁ : W}
    (hr : r₀ ≠ r₁) (hc : c₀ ≠ c₁) :
    ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)).IsStalledZeroForcingSet
      ((({r₀, r₁} : Set V) ×ˢ ({c₀, c₁} : Set W))ᶜ) := by
  rw [isStalledZeroForcingSet_iff_two_uncolored_neighbors]
  rintro ⟨i, j⟩ hij
  simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hij
  by_cases hi : i ∈ ({r₀, r₁} : Set V)
  · have hj : j ∉ ({c₀, c₁} : Set W) := hij.resolve_left (not_not.mpr hi)
    have hj0 : j ≠ c₀ := fun h ↦ hj (h ▸ Set.mem_insert c₀ {c₁})
    have hj1 : j ≠ c₁ := fun h ↦ hj (by simp [h])
    refine Or.inr ⟨(i, c₀), (i, c₁), fun h ↦ hc (Prod.mk.inj h).2,
      by simp [hi], by simp [hi], boxProd_adj_right.mpr hj0, boxProd_adj_right.mpr hj1⟩
  · by_cases hj : j ∈ ({c₀, c₁} : Set W)
    · have hi0 : i ≠ r₀ := fun h ↦ hi (h ▸ Set.mem_insert r₀ {r₁})
      have hi1 : i ≠ r₁ := fun h ↦ hi (by simp [h])
      refine Or.inr ⟨(r₀, j), (r₁, j), fun h ↦ hr (Prod.mk.inj h).1,
        by simp [hj], by simp [hj], boxProd_adj_left.mpr hi0, boxProd_adj_left.mpr hi1⟩
    · refine Or.inl ?_
      rintro ⟨i', j'⟩ hadj hmem
      rcases boxProd_adj.mp hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hj hmem.2
      · exact hi hmem.1

/-- Exact failed zero forcing number of the rook's graph `(⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)`
when `4 ≤ Fintype.card V` and `2 ≤ Fintype.card W`:
$F(K_V \mathbin{\square} K_W) = |V| \cdot |W| - 4$. -/
public theorem failedZeroForcingNumber_top_boxProd_top [Fintype V] [Fintype W]
    (hV : 4 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) :
    ((⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)).failedZeroForcingNumber =
      Fintype.card V * Fintype.card W - 4 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let G : SimpleGraph (V × W) := (⊤ : SimpleGraph V) □ (⊤ : SimpleGraph W)
  change G.failedZeroForcingNumber = Fintype.card V * Fintype.card W - 4
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := G.exists_isMaximumFailedZeroForcingSet
    have hcard : S.ncard = G.failedZeroForcingNumber :=
      (isMaximumFailedZeroForcingSet_iff_ncard_eq.mp hS).2
    have hst := hS.isProperStalledZeroForcingSet
    have h4 : 4 ≤ Sᶜ.ncard := by
      by_contra hlt
      push Not at hlt
      obtain ⟨r₀, hr₀⟩ := exists_all_mem_row_of_ncard_compl_lt
        (by omega : Sᶜ.ncard < Fintype.card V)
      have hcol_two : ∀ {r : V} {c : W}, (r, c) ∉ S → ∃ r' : V, r' ≠ r ∧ (r', c) ∉ S := by
        intro r c hrc
        have hr0ne : r₀ ≠ r := fun heq ↦ hrc (heq ▸ hr₀ c)
        rcases (G.isStalledZeroForcingSet_iff_two_uncolored_neighbors S).mp
            hst.2 (r₀, c) (hr₀ c) with hall | ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hwne, hw₁, hw₂, ha₁, ha₂⟩
        · exact (hrc (hall (r, c) (boxProd_adj_left.mpr hr0ne))).elim
        · simp only [G, boxProd_adj] at ha₁ ha₂
          have hb₁ : b₁ = c := by
            rcases ha₁ with ⟨_, h⟩ | ⟨_, h⟩
            · exact h.symm
            · exact (hw₁ (h ▸ hr₀ b₁)).elim
          have hb₂ : b₂ = c := by
            rcases ha₂ with ⟨_, h⟩ | ⟨_, h⟩
            · exact h.symm
            · exact (hw₂ (h ▸ hr₀ b₂)).elim
          subst hb₁ hb₂
          by_cases h1 : a₁ = r
          · exact ⟨a₂, fun h2 ↦ hwne (Prod.ext (h1.trans h2.symm) rfl), hw₂⟩
          · exact ⟨a₁, h1, hw₁⟩
      obtain ⟨⟨r₁, c₁⟩, hrc₁⟩ := Set.nonempty_compl.mpr hst.1
      obtain ⟨r₂, hr₂ne, hrc₂⟩ := hcol_two hrc₁
      have hall_col : ∀ p : V × W, p ∉ S → p.2 = c₁ := by
        rintro ⟨r₃, c₃⟩ hrc₃
        by_contra hc₃ne
        obtain ⟨r₄, hr₄ne, hrc₄⟩ := hcol_two hrc₃
        let T : Set (V × W) := {(r₁, c₁), (r₂, c₁), (r₃, c₃), (r₄, c₃)}
        have hTsub : T ⊆ Sᶜ := by rintro x (rfl | rfl | rfl | rfl) <;> assumption
        have hTcard : T.ncard = 4 := by
          have h12 : (r₁, c₁) ≠ (r₂, c₁) := fun h ↦ hr₂ne (Prod.mk.inj h).1.symm
          have h13 : (r₁, c₁) ≠ (r₃, c₃) := fun h ↦ hc₃ne (Prod.mk.inj h).2.symm
          have h14 : (r₁, c₁) ≠ (r₄, c₃) := fun h ↦ hc₃ne (Prod.mk.inj h).2.symm
          have h23 : (r₂, c₁) ≠ (r₃, c₃) := fun h ↦ hc₃ne (Prod.mk.inj h).2.symm
          have h24 : (r₂, c₁) ≠ (r₄, c₃) := fun h ↦ hc₃ne (Prod.mk.inj h).2.symm
          have h34 : (r₃, c₃) ≠ (r₄, c₃) := fun h ↦ hr₄ne (Prod.mk.inj h).1.symm
          dsimp only [T]
          rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
            Set.ncard_insert_of_notMem (by simp [h23, h24]), Set.ncard_pair h34]
        have hle := Set.ncard_le_ncard hTsub (Set.toFinite _)
        omega
      obtain ⟨c₂, hc₂ne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card W) c₁
      have hrc₂_mem : (r₁, c₂) ∈ S := by
        by_contra hnot; exact hc₂ne (hall_col (r₁, c₂) hnot)
      have hzf : G.ZeroForces S (r₁, c₂) (r₁, c₁) := by
        refine (zeroForces_iff _ _ _ _).mpr ⟨hrc₂_mem, hrc₁, boxProd_adj_right.mpr hc₂ne, ?_⟩
        rintro ⟨r', c'⟩ hadj hw
        have hc' : c' = c₁ := hall_col (r', c') hw
        rcases boxProd_adj.mp hadj with ⟨_, hce⟩ | ⟨_, hr'⟩
        · exact (hc₂ne (hce.trans hc')).elim
        · exact Prod.ext hr'.symm hc'
      exact (G.isStalledZeroForcingSet_iff_forall_not_zeroForces S).mp hst.2 _ _ hzf
    have hsum := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card, Fintype.card_prod] at hsum
    omega
  · obtain ⟨r₀, r₁, hr⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    obtain ⟨c₀, c₁, hc⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card W)
    let U : Set (V × W) := ({r₀, r₁} : Set V) ×ˢ ({c₀, c₁} : Set W)
    have hst : G.IsStalledZeroForcingSet Uᶜ :=
      isStalledZeroForcingSet_top_boxProd_top_compl_pair_prod hr hc
    have hne : Uᶜ ≠ Set.univ := fun huniv ↦
      (huniv ▸ Set.mem_univ (r₀, c₀) : (r₀, c₀) ∈ Uᶜ) ⟨by simp, by simp⟩
    have hfail := hst.isFailedZeroForcingSet_of_ne_univ hne
    have hUcard : U.ncard = 4 := by
      dsimp only [U]
      rw [Set.ncard_prod, Set.ncard_pair hr, Set.ncard_pair hc]
    have hsum := Set.ncard_add_ncard_compl U
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, hUcard] at hsum
    have hle := hfail.ncard_le_failedZeroForcingNumber
    omega

/-- Exact failed zero forcing number of the rook's graph
`completeGraph (Fin n) □ completeGraph (Fin m)` for `4 ≤ n` and `2 ≤ m`:
$F(K_n \mathbin{\square} K_m) = nm - 4$. -/
public theorem failedZeroForcingNumber_completeGraph_boxProd {n m : ℕ} (hn : 4 ≤ n) (hm : 2 ≤ m) :
    (completeGraph (Fin n) □ completeGraph (Fin m)).failedZeroForcingNumber = n * m - 4 := by
  simpa only [Fintype.card_fin] using
    failedZeroForcingNumber_top_boxProd_top (V := Fin n) (W := Fin m)
      (by simpa using hn) (by simpa using hm)

/-- Exact failed zero forcing number of the rook's graph
`completeGraph (Fin n) □ completeGraph (Fin m)` for `2 ≤ n` and `4 ≤ m`:
$F(K_n \mathbin{\square} K_m) = nm - 4$. -/
public theorem failedZeroForcingNumber_completeGraph_boxProd_comm {n m : ℕ}
    (hn : 2 ≤ n) (hm : 4 ≤ m) :
    (completeGraph (Fin n) □ completeGraph (Fin m)).failedZeroForcingNumber = n * m - 4 := by
  rw [((completeGraph (Fin n)).boxProdComm (completeGraph (Fin m))).failedZeroForcingNumber_eq,
    failedZeroForcingNumber_completeGraph_boxProd hm hn, Nat.mul_comm]

end RookGraphs

end SimpleGraph
