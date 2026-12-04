module

public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

/-!
# Lower Bounds for the Three-Chromatic Linear Removal Threshold

This module proves unconditionally under standard Lean axioms all three lower bounds of the
Gishboliner–Jin–Sudakov three-case classification of the linear removal threshold for finite
`3`-chromatic graphs `H`:

1. If `H` has no critical edge, then `1 / 2 ≤ H.linRemovalThreshold`.
2. If `H` contains a triangle (`(⊤ : SimpleGraph (Fin 3)) ⊑ H`), then
   `1 / 3 ≤ H.linRemovalThreshold`.
3. For every finite `3`-chromatic graph `H`, `1 / 4 ≤ H.linRemovalThreshold`.

## Proof outline

For a fixed `3`-chromatic finite graph `H` on `h ≥ 3` vertices, each construction embeds a single
copy `S` of `H` (`#S = h`) into a large host graph `G` on `N` vertices of minimum degree `≥ γ N`
such that every copy of `H` in `G` meets `S` in at least `3` vertices:

* **No critical edge (`γ < 1 / 2`)**: embed `H` inside one part of `K_{K, K}`. Any copy of `H`
  using at most one edge of `S` would contradict either `χ(H) = 3` or the absence of critical edges.
* **Triangle-containing (`γ < 1 / 3`)**: attach `H` to a balanced blow-up of `C_6`, joining each
  vertex of color `c ∈ Fin 3` to layers `c` and `c + 3`. Every booster vertex has an independent
  neighborhood, confining every triangle (hence every `H`-copy) to meet `S` in at least `3`
  vertices.
* **General `3`-chromatic (`γ < 1 / 4`)**: attach `H` to `K_{K, K} ⊔ K_{K, K}` (`A₁, B₁, A₂, B₂`),
  joining color `0` to `B₁`, color `1` to `B₂`, and color `2` to `A₁`. Any subgraph using at most
  one edge of `S` is `2`-colorable, so every `H`-copy uses at least two edges (hence `≥ 3` vertices)
  of `S`.

Whenever every `H`-copy meets `S` in at least `3` vertices, `G.copyCount H ≤ h^6 N^{h - 3}`.
Setting `ε = 1 / N^2 ∈ (0, 1]` gives `1 = ε N^2` edge-disjoint copy of `H` while
`G.copyCount H ≤ h^6 N^{h - 3} < μ N^{h - 2} = μ ε N^h` for large `N`, refuting
`H.IsLinRemovalAdmissible γ`.

## Main declarations

* `PaperLib.SimpleGraph.le_linRemovalThreshold_half_of_not_exists_isCriticalEdge`
* `PaperLib.SimpleGraph.le_linRemovalThreshold_third_of_isContained_top_fin_three`
* `PaperLib.SimpleGraph.le_linRemovalThreshold_quarter_of_chromaticNumber_eq_three`

## References

* L. Gishboliner, Z. Jin, B. Sudakov, *The minimum degree removal lemma thresholds*,
  J. Combin. Theory Ser. B **166** (2024), 203–221, Theorem 1.1.
* J. Fox, Y. Wigderson, *Minimum degree and the graph removal lemma*,
  J. Graph Theory **102** (2023), no. 4, 648–665.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib
namespace SimpleGraph

/-! ### 1. Shared Copy-Count Bound and Asymptotic Refutation -/

section SharedFramework

private lemma three_le_card_of_chromaticNumber_eq_three {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hchi : H.chromaticNumber = 3) : 3 ≤ Fintype.card W := by
  have hle : H.chromaticNumber ≤ Fintype.card W := H.chromaticNumber_le_card
  rw [hchi] at hle
  exact_mod_cast hle

private lemma not_colorable_two_of_chromaticNumber_eq_three {W : Type*}
    {H : SimpleGraph W} (hchi : H.chromaticNumber = 3) : ¬ H.Colorable 2 := by
  intro hc
  have hle : H.chromaticNumber ≤ 2 := hc.chromaticNumber_le
  rw [hchi] at hle
  norm_num at hle

private lemma colorable_three_of_chromaticNumber_eq_three {W : Type*}
    {H : SimpleGraph W} (hchi : H.chromaticNumber = 3) : H.Colorable 3 :=
  chromaticNumber_le_iff_colorable.mp hchi.le

/-- Predicate asserting that `φ : H.Copy G` maps at least `3` distinct vertices into `S`. -/
private def HitsThree {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (S : Finset V) (φ : H.Copy G) : Prop :=
  ∃ w₁ w₂ w₃ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧ φ w₁ ∈ S ∧ φ w₂ ∈ S ∧ φ w₃ ∈ S

/-- If two distinct edges of `H` both map all their endpoints into `S`, then `φ` hits `S` in at
least `3` vertices. -/
private lemma hitsThree_of_two_edges {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {S : Finset V} (φ : H.Copy G) {u₁ v₁ u₂ v₂ : W}
    (h1 : H.Adj u₁ v₁) (h2 : H.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hu₁ : φ u₁ ∈ S) (hv₁ : φ v₁ ∈ S) (hu₂ : φ u₂ ∈ S) (hv₂ : φ v₂ ∈ S) :
    HitsThree S φ := by
  classical
  have hne1 : u₁ ≠ v₁ := H.ne_of_adj h1
  have hne2 : u₂ ≠ v₂ := H.ne_of_adj h2
  by_cases hu2 : u₂ = u₁ ∨ u₂ = v₁
  · have hv2 : v₂ ≠ u₁ ∧ v₂ ≠ v₁ := by
      constructor <;> intro heq <;> apply hne <;> rcases hu2 with rfl | rfl
      · exact (hne2 heq.symm).elim
      · rw [heq]; exact Sym2.eq_swap
      · rw [heq]
      · exact (hne2 heq.symm).elim
    exact ⟨u₁, v₁, v₂, hne1, hv2.1.symm, hv2.2.symm, hu₁, hv₁, hv₂⟩
  · push Not at hu2
    exact ⟨u₁, v₁, u₂, hne1, hu2.1.symm, hu2.2.symm, hu₁, hv₁, hu₂⟩

/-- If every copy `φ : H.Copy G` hits `S` in at least `3` vertices, then
`G.copyCount H ≤ (Fintype.card W) ^ 3 * (#S) ^ 3 * N ^ (Fintype.card W - 3)`. -/
private lemma copyCount_le_of_hitsThree {W : Type*} [Fintype W]
    {H : SimpleGraph W} (h3 : 3 ≤ Fintype.card W) {N : ℕ} (G : SimpleGraph (Fin N))
    (S : Finset (Fin N)) (hS : ∀ φ : H.Copy G, HitsThree S φ) :
    G.copyCount H ≤ (Fintype.card W) ^ 3 * (#S) ^ 3 * N ^ (Fintype.card W - 3) := by
  classical
  let Triples : Finset (W × W × W) :=
    Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  let Box : W × W × W → Finset (W → Fin N) := fun t ↦
    Fintype.piFinset fun w ↦ if w ∈ ({t.1, t.2.1, t.2.2} : Finset W) then S else Finset.univ
  have hcopy_le : G.copyCount H ≤ #(Triples.biUnion Box) := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hemp : G.copyCount H = 0 := by
        rw [copyCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro T hT
        obtain ⟨e⟩ := (Finset.mem_filter.mp hT).2
        have hW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        exact Fin.elim0 (e (Classical.arbitrary W)).1
      omega
    · rw [copyCount]
      let f : G.Subgraph → (W → Fin N) := fun T ↦
        if h : Nonempty (H ≃g T.coe) then fun w ↦ (h.some w).1 else fun _ ↦ ⟨0, hNpos⟩
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro T hT
        have hne : Nonempty (H ≃g T.coe) := (Finset.mem_filter.mp hT).2
        have hf : f T = fun w ↦ (hne.some w).1 := by simp [f, hne]
        rw [Finset.mem_coe, hf]
        let φ : H.Copy G :=
          ⟨⟨fun w ↦ (hne.some w).1, fun {u v} huv ↦ T.adj_sub ((hne.some.map_adj_iff).mpr huv)⟩,
            fun u v h ↦ hne.some.injective (Subtype.ext h)⟩
        obtain ⟨w₁, w₂, w₃, h12, h13, h23, hm1, hm2, hm3⟩ := hS φ
        refine Finset.mem_biUnion.mpr ⟨(w₁, w₂, w₃), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, h13, h23⟩
        · refine Fintype.mem_piFinset.mpr fun w ↦ ?_
          split_ifs with hw
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          · exact Finset.mem_univ _
      · intro T₁ hT₁ T₂ hT₂ heq
        have hne₁ : Nonempty (H ≃g T₁.coe) := (Finset.mem_filter.mp hT₁).2
        have hne₂ : Nonempty (H ≃g T₂.coe) := (Finset.mem_filter.mp hT₂).2
        simp only [f, hne₁, hne₂, dite_true] at heq
        have hfun : ∀ w : W, (hne₁.some w).1 = (hne₂.some w).1 := congrFun heq
        apply Subgraph.ext
        · ext x
          constructor <;> intro hx
          · obtain ⟨w, hw⟩ := hne₁.some.surjective ⟨x, hx⟩
            have hx' : x = (hne₂.some w).1 := (congrArg Subtype.val hw).symm.trans (hfun w)
            exact hx' ▸ (hne₂.some w).2
          · obtain ⟨w, hw⟩ := hne₂.some.surjective ⟨x, hx⟩
            have hx' : x = (hne₁.some w).1 := (congrArg Subtype.val hw).symm.trans (hfun w).symm
            exact hx' ▸ (hne₁.some w).2
        · ext x y
          constructor <;> intro hxy
          · obtain ⟨u, hu⟩ := hne₁.some.surjective ⟨x, T₁.edge_vert hxy⟩
            obtain ⟨v, hv⟩ := hne₁.some.surjective ⟨y, T₁.edge_vert hxy.symm⟩
            have h1 : T₁.coe.Adj (hne₁.some u) (hne₁.some v) := by
              change T₁.Adj (hne₁.some u).1 (hne₁.some v).1
              rw [hu, hv]; exact hxy
            have hH : H.Adj u v := (hne₁.some.map_adj_iff).mp h1
            have h2 : T₂.Adj (hne₂.some u).1 (hne₂.some v).1 := (hne₂.some.map_adj_iff).mpr hH
            rw [← hfun u, ← hfun v, hu, hv] at h2
            exact h2
          · obtain ⟨u, hu⟩ := hne₂.some.surjective ⟨x, T₂.edge_vert hxy⟩
            obtain ⟨v, hv⟩ := hne₂.some.surjective ⟨y, T₂.edge_vert hxy.symm⟩
            have h2 : T₂.coe.Adj (hne₂.some u) (hne₂.some v) := by
              change T₂.Adj (hne₂.some u).1 (hne₂.some v).1
              rw [hu, hv]; exact hxy
            have hH : H.Adj u v := (hne₂.some.map_adj_iff).mp h2
            have h1 : T₁.Adj (hne₁.some u).1 (hne₁.some v).1 := (hne₁.some.map_adj_iff).mpr hH
            rw [hfun u, hfun v, hu, hv] at h1
            exact h1
  have hBox_card : ∀ t ∈ Triples, #(Box t) = (#S) ^ 3 * N ^ (Fintype.card W - 3) := by
    intro t ht
    obtain ⟨h12, h13, h23⟩ := (Finset.mem_filter.mp ht).2
    let Tset : Finset W := {t.1, t.2.1, t.2.2}
    have hTcard : #Tset = 3 := by
      dsimp [Tset]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have hcompl : #(Finset.univ \ Tset) = Fintype.card W - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hTcard]
    dsimp [Box]
    rw [Fintype.card_piFinset, ← Finset.prod_mul_prod_compl Tset]
    have hprod1 : ∏ w ∈ Tset, #(if w ∈ Tset then S else (Finset.univ : Finset (Fin N))) =
        (#S) ^ 3 := by
      have hcongr : ∏ w ∈ Tset, #(if w ∈ Tset then S else (Finset.univ : Finset (Fin N))) =
          ∏ _w ∈ Tset, #S := Finset.prod_congr rfl fun w hw ↦ by simp [hw]
      rw [hcongr, Finset.prod_const, hTcard]
    have hprod2 : ∏ w ∈ Tsetᶜ, #(if w ∈ Tset then S else (Finset.univ : Finset (Fin N))) =
        N ^ (Fintype.card W - 3) := by
      have hcongr : ∏ w ∈ Tsetᶜ, #(if w ∈ Tset then S else (Finset.univ : Finset (Fin N))) =
          ∏ _w ∈ Tsetᶜ, N := Finset.prod_congr rfl fun w hw ↦ by
        have hnot : w ∉ Tset := Finset.mem_compl.mp hw
        simp [hnot]
      rw [hcongr, Finset.prod_const, Finset.compl_eq_univ_sdiff, hcompl]
    rw [hprod1, hprod2]
  have hTriples_le : #Triples ≤ (Fintype.card W) ^ 3 := by
    calc
      #Triples ≤ #(Finset.univ : Finset (W × W × W)) := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card W * (Fintype.card W * Fintype.card W) := by simp [Fintype.card_prod]
      _ = (Fintype.card W) ^ 3 := by ring
  calc
    G.copyCount H ≤ #(Triples.biUnion Box) := hcopy_le
    _ ≤ ∑ t ∈ Triples, #(Box t) := Finset.card_biUnion_le
    _ = ∑ _t ∈ Triples, (#S) ^ 3 * N ^ (Fintype.card W - 3) :=
      Finset.sum_congr rfl hBox_card
    _ = #Triples * ((#S) ^ 3 * N ^ (Fintype.card W - 3)) := by simp
    _ ≤ (Fintype.card W) ^ 3 * ((#S) ^ 3 * N ^ (Fintype.card W - 3)) :=
      Nat.mul_le_mul_right _ hTriples_le
    _ = (Fintype.card W) ^ 3 * (#S) ^ 3 * N ^ (Fintype.card W - 3) := by ring

/-- Transfer a witness graph on any nonempty finite type `V` to `Fin (Fintype.card V)`. -/
private lemma exists_fin_witness_of_type {W V : Type*} [Fintype V] [Nonempty V]
    {H : SimpleGraph W} (G : SimpleGraph V) (S : Finset V) (d : ℕ)
    (hdeg : ∀ v : V, ∃ Nv : Finset V, d ≤ #Nv ∧ ∀ u ∈ Nv, G.Adj v u)
    (hcopy : Nonempty (H.Copy G))
    (hS : ∀ φ : H.Copy G, HitsThree S φ) :
    ∃ (G' : SimpleGraph (Fin (Fintype.card V))) (S' : Finset (Fin (Fintype.card V))),
      #S' = #S ∧
      (∀ [DecidableRel G'.Adj], d ≤ G'.minDegree) ∧
      H.HasEdgeDisjointCopies G' 1 ∧
      (∀ φ : H.Copy G', HitsThree S' φ) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun i j ↦ G.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun i h ↦ G.loopless.irrefl (e.symm i) h⟩ }
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [G'] }
  let S' : Finset (Fin (Fintype.card V)) := S.image e
  refine ⟨G', S', Finset.card_image_of_injective S e.injective, ?_, ?_, ?_⟩
  · intro _
    have hne : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.arbitrary V)⟩
    obtain ⟨i, hi⟩ := G'.exists_minimal_degree_vertex
    rw [hi]
    obtain ⟨Nv, hNv_card, hNv_adj⟩ := hdeg (e.symm i)
    have hsub : Nv.image e ⊆ G'.neighborFinset i := by
      intro j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      refine (G'.mem_neighborFinset i (e u)).mpr ?_
      change G.Adj (e.symm i) (e.symm (e u))
      simpa using hNv_adj u hu
    calc
      d ≤ #Nv := hNv_card
      _ = #(Nv.image e) := (Finset.card_image_of_injective Nv e.injective).symm
      _ ≤ #(G'.neighborFinset i) := Finset.card_le_card hsub
      _ = G'.degree i := G'.card_neighborFinset_eq_degree i
  · obtain ⟨φ₀⟩ := hcopy
    refine ⟨fun _ ↦ iso.toCopy.comp φ₀, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  · intro φ
    obtain ⟨w₁, w₂, w₃, h12, h13, h23, hm1, hm2, hm3⟩ := hS (iso.symm.toCopy.comp φ)
    have hmem : ∀ w : W, (iso.symm.toCopy.comp φ) w ∈ S → φ w ∈ S' := fun w hw ↦ by
      have heq : e ((iso.symm.toCopy.comp φ) w) = φ w := e.apply_symm_apply (φ w)
      exact heq ▸ Finset.mem_image_of_mem e hw
    exact ⟨w₁, w₂, w₃, h12, h13, h23, hmem w₁ hm1, hmem w₂ hm2, hmem w₃ hm3⟩

/-- Master refutation lemma: if arbitrarily large graphs `G` on `Fin N` have `minDegree ≥ γ N`,
a copy of `H`, and a set `S` of size `≤ |W|` hit in `≥ 3` vertices by every `H`-copy, then `γ` is
not linear-removal admissible for `H`. -/
private lemma not_isLinRemovalAdmissible_of_family {W : Type*} [Fintype W]
    {H : SimpleGraph W} (h3 : 3 ≤ Fintype.card W) {γ : ℝ}
    (hfam : ∀ M : ℕ, ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (S : Finset (Fin N)),
      M ≤ N ∧ #S ≤ Fintype.card W ∧
      (∀ [DecidableRel G.Adj], γ * (N : ℝ) ≤ (G.minDegree : ℝ)) ∧
      H.HasEdgeDisjointCopies G 1 ∧
      ∀ φ : H.Copy G, HitsThree S φ) :
    ¬ H.IsLinRemovalAdmissible γ := by
  classical
  rintro ⟨_, μ, hμ, hbound⟩
  let h : ℕ := Fintype.card W
  let M : ℕ := max 1 (Nat.floor (((h : ℝ) ^ 6) / μ) + 1)
  obtain ⟨N, G, S, hMN, hScard, hdeg, hpack, hS⟩ := hfam M
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hMN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_large : ((h : ℝ) ^ 6) < μ * (N : ℝ) := by
    have hlt : ((h : ℝ) ^ 6) / μ < (M : ℝ) := by
      have hf : ((h : ℝ) ^ 6) / μ < (Nat.floor (((h : ℝ) ^ 6) / μ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hM : (Nat.floor (((h : ℝ) ^ 6) / μ) + 1 : ℕ) ≤ M := le_max_right _ _
      exact hf.trans_le (by exact_mod_cast hM)
    have hltN : ((h : ℝ) ^ 6) / μ < (N : ℝ) := hlt.trans_le (Nat.cast_le.mpr hMN)
    exact ((div_lt_iff₀ hμ).mp hltN).trans_eq (mul_comm _ _)
  let ε : ℝ := 1 / (N : ℝ) ^ 2
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    rw [div_le_one (sq_pos_of_pos hN_pos)]
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    nlinarith
  have hrem := hbound ε hε0 hε1
  have hpack_eps : ε * (N : ℝ) ^ 2 ≤ ((1 : ℕ) : ℝ) := by
    dsimp [ε]
    rw [Nat.cast_one, div_mul_cancel₀ _ (sq_pos_of_pos hN_pos).ne']
  have hdelta := (H.isRemovalDelta_removalDelta ε γ).2.2 N G hdeg ⟨1, hpack_eps, hpack⟩
  have hcopy_nat : G.copyCount H ≤ h ^ 6 * N ^ (h - 3) := by
    have h1 := copyCount_le_of_hitsThree h3 G S hS
    have h2 : (#S) ^ 3 ≤ h ^ 3 := Nat.pow_le_pow_left hScard 3
    calc
      G.copyCount H ≤ h ^ 3 * (#S) ^ 3 * N ^ (h - 3) := h1
      _ ≤ h ^ 3 * h ^ 3 * N ^ (h - 3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
      _ = h ^ 6 * N ^ (h - 3) := by ring
  have hcopy_real : (G.copyCount H : ℝ) ≤ (h : ℝ) ^ 6 * (N : ℝ) ^ (h - 3) := by
    exact_mod_cast hcopy_nat
  have hpow : (N : ℝ) ^ h = (N : ℝ) ^ 2 * (N : ℝ) * (N : ℝ) ^ (h - 3) := by
    have hsplit : h = 2 + 1 + (h - 3) := by omega
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_add, pow_one]
  have hlow : μ * (N : ℝ) * (N : ℝ) ^ (h - 3) ≤ (G.copyCount H : ℝ) := by
    calc
      μ * (N : ℝ) * (N : ℝ) ^ (h - 3) = μ * ε * (N : ℝ) ^ h := by
        dsimp [ε]
        rw [hpow]
        field_simp [hN_pos.ne']
      _ ≤ H.removalDelta ε γ * (N : ℝ) ^ h :=
        mul_le_mul_of_nonneg_right hrem (by positivity)
      _ ≤ (G.copyCount H : ℝ) := hdelta
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (h - 3) := pow_pos hN_pos _
  have hstrict : (h : ℝ) ^ 6 * (N : ℝ) ^ (h - 3) < μ * (N : ℝ) * (N : ℝ) ^ (h - 3) :=
    mul_lt_mul_of_pos_right hN_large hpow_pos
  linarith

private lemma le_linRemovalThreshold_of_not_admissible {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hchi : H.chromaticNumber = 3) {α : ℝ}
    (hnot : ∀ γ : ℝ, 0 ≤ γ → γ < α → ¬ H.IsLinRemovalAdmissible γ) :
    α ≤ H.linRemovalThreshold := by
  have h3 := three_le_card_of_chromaticNumber_eq_three hchi
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  rw [linRemovalThreshold_def]
  refine le_csInf ⟨1, H.isLinRemovalAdmissible_one⟩ fun γ hγ ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hnot γ hγ.1 hlt hγ

end SharedFramework

/-! ### 2. Case 1: No Critical Edge (`1 / 2 ≤ H.linRemovalThreshold`) -/

section CaseOne

/-- If `H` is a finite `3`-chromatic graph with no critical edge, then
`1 / 2 ≤ H.linRemovalThreshold`. -/
theorem le_linRemovalThreshold_half_of_not_exists_isCriticalEdge {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hchi : H.chromaticNumber = 3)
    (hncrit : ¬ ∃ e, H.IsCriticalEdge e) :
    (1 : ℝ) / 2 ≤ H.linRemovalThreshold := by
  classical
  have h3 := three_le_card_of_chromaticNumber_eq_three hchi
  have hn2 := not_colorable_two_of_chromaticNumber_eq_three hchi
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  refine le_linRemovalThreshold_of_not_admissible hchi fun γ _ hγ ↦ ?_
  refine not_isLinRemovalAdmissible_of_family h3 fun M ↦ ?_
  let K : ℕ := max (Fintype.card W) M
  have hWK : Fintype.card W ≤ K := le_max_left _ _
  have hMK : M ≤ K := le_max_right _ _
  have hKpos : 0 < K := by omega
  let V := Fin 2 × Fin K
  have : Nonempty V := ⟨(0, ⟨0, hKpos⟩)⟩
  let emb : W → V := fun w ↦ (0, ⟨(eW w).val, lt_of_lt_of_le (eW w).isLt hWK⟩)
  have hemb_inj : Function.Injective emb := fun u v huv ↦ by
    have hval : (eW u).val = (eW v).val := congrArg (fun p : V ↦ p.2.val) huv
    exact eW.injective (Fin.ext hval)
  let G : SimpleGraph V :=
    { Adj := fun x y ↦ x.1 ≠ y.1 ∨ ∃ u v : W, H.Adj u v ∧ x = emb u ∧ y = emb v
      symm := ⟨by
        rintro x y (hne | ⟨u, v, huv, rfl, rfl⟩)
        · exact Or.inl hne.symm
        · exact Or.inr ⟨v, u, huv.symm, rfl, rfl⟩⟩
      loopless := ⟨by
        rintro x (hne | ⟨u, v, huv, hx1, hx2⟩)
        · exact hne rfl
        · exact H.ne_of_adj huv (hemb_inj (hx1.symm.trans hx2))⟩ }
  let S : Finset V := Finset.univ.image emb
  have hScard : #S = Fintype.card W := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
  have hdeg : ∀ v : V, ∃ Nv : Finset V, K ≤ #Nv ∧ ∀ u ∈ Nv, G.Adj v u := by
    intro ⟨c, i⟩
    let c' : Fin 2 := if c = 0 then 1 else 0
    have hcc' : c ≠ c' := by fin_cases c <;> decide
    let Nv : Finset V := Finset.univ.image fun j : Fin K ↦ (c', j)
    refine ⟨Nv, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Finset.card_univ,
        Fintype.card_fin]
    · intro u hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
      exact Or.inl hcc'
  have hcopy : Nonempty (H.Copy G) :=
    ⟨⟨⟨emb, fun {u v} huv ↦ Or.inr ⟨u, v, huv, rfl, rfl⟩⟩, hemb_inj⟩⟩
  have hS : ∀ φ : H.Copy G, HitsThree S φ := by
    intro φ
    have hex1 : ∃ u₁ v₁ : W, H.Adj u₁ v₁ ∧ (φ u₁).1 = (φ v₁).1 := by
      by_contra hno
      push Not at hno
      exact hn2 ⟨Coloring.mk (fun w ↦ (φ w).1) fun {u v} huv ↦ hno u v huv⟩
    obtain ⟨u₁, v₁, h1, heq1⟩ := hex1
    have h1_in : φ u₁ ∈ S ∧ φ v₁ ∈ S := by
      rcases φ.toHom.map_adj h1 with hne | ⟨a, b, _, ha, hb⟩
      · exact (hne heq1).elim
      · exact ⟨ha ▸ Finset.mem_image_of_mem emb (Finset.mem_univ a),
          hb ▸ Finset.mem_image_of_mem emb (Finset.mem_univ b)⟩
    have hex2 : ∃ u₂ v₂ : W, H.Adj u₂ v₂ ∧ (φ u₂).1 = (φ v₂).1 ∧ s(u₁, v₁) ≠ s(u₂, v₂) := by
      by_contra hno
      push Not at hno
      have hcol2 : (H.deleteEdges {s(u₁, v₁)}).Colorable 2 := by
        refine ⟨Coloring.mk (fun w ↦ (φ w).1) fun {u v} huv ↦ ?_⟩
        rw [deleteEdges_adj, Set.mem_singleton_iff] at huv
        intro hsame
        exact huv.2 (hno u v huv.1 hsame).symm
      have hcrit : H.IsCriticalEdge s(u₁, v₁) := by
        refine isCriticalEdge_iff.mpr ⟨h1, ?_⟩
        rw [hchi]
        exact lt_of_le_of_lt hcol2.chromaticNumber_le (by norm_num)
      exact hncrit ⟨s(u₁, v₁), hcrit⟩
    obtain ⟨u₂, v₂, h2, heq2, hne12⟩ := hex2
    have h2_in : φ u₂ ∈ S ∧ φ v₂ ∈ S := by
      rcases φ.toHom.map_adj h2 with hne | ⟨a, b, _, ha, hb⟩
      · exact (hne heq2).elim
      · exact ⟨ha ▸ Finset.mem_image_of_mem emb (Finset.mem_univ a),
          hb ▸ Finset.mem_image_of_mem emb (Finset.mem_univ b)⟩
    exact hitsThree_of_two_edges φ h1 h2 hne12 h1_in.1 h1_in.2 h2_in.1 h2_in.2
  obtain ⟨G', S', hS'card, hG'deg, hG'pack, hG'S⟩ :=
    exists_fin_witness_of_type G S K hdeg hcopy hS
  have hcardV : Fintype.card V = 2 * K := by simp [V]
  have hcardR : (Fintype.card V : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hcardV
  refine ⟨Fintype.card V, G', S', by omega, by omega, ?_, hG'pack, hG'S⟩
  intro _
  have hK_le : (K : ℝ) ≤ (G'.minDegree : ℝ) := Nat.cast_le.mpr hG'deg
  rw [hcardR]
  nlinarith

end CaseOne

/-! ### 3. Case 2: Triangle-Containing (`1 / 3 ≤ H.linRemovalThreshold`) -/

section CaseTwo

/-- If `H` is a finite `3`-chromatic graph containing a triangle, then
`1 / 3 ≤ H.linRemovalThreshold`. -/
theorem le_linRemovalThreshold_third_of_isContained_top_fin_three {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hchi : H.chromaticNumber = 3)
    (htri : (⊤ : SimpleGraph (Fin 3)) ⊑ H) :
    (1 : ℝ) / 3 ≤ H.linRemovalThreshold := by
  classical
  have h3 := three_le_card_of_chromaticNumber_eq_three hchi
  obtain ⟨col⟩ := colorable_three_of_chromaticNumber_eq_three hchi
  refine le_linRemovalThreshold_of_not_admissible hchi fun γ hγ0 hγ ↦ ?_
  have hgap : 0 < 2 - 6 * γ := by linarith
  refine not_isLinRemovalAdmissible_of_family h3 fun M ↦ ?_
  let K : ℕ := max (max 1 M) (Nat.floor ((γ * (Fintype.card W : ℝ)) / (2 - 6 * γ)) + 1)
  have hK1 : 1 ≤ K := (le_max_left 1 M).trans (le_max_left _ _)
  have hKM : M ≤ K := (le_max_right 1 M).trans (le_max_left _ _)
  have hK_deg : γ * (6 * (K : ℝ) + (Fintype.card W : ℝ)) ≤ 2 * (K : ℝ) := by
    have hf : (γ * (Fintype.card W : ℝ)) / (2 - 6 * γ) ≤ (K : ℝ) := by
      have h1 := (Nat.lt_floor_add_one ((γ * (Fintype.card W : ℝ)) / (2 - 6 * γ))).le
      have h2 : (Nat.floor ((γ * (Fintype.card W : ℝ)) / (2 - 6 * γ)) + 1 : ℕ) ≤ K :=
        le_max_right _ _
      exact h1.trans (by exact_mod_cast h2)
    have hmul : γ * (Fintype.card W : ℝ) ≤ (2 - 6 * γ) * (K : ℝ) :=
      ((div_le_iff₀ hgap).mp hf).trans_eq (mul_comm _ _)
    linarith
  let V := (Fin 6 × Fin K) ⊕ W
  have : Nonempty V := ⟨Sum.inl (0, ⟨0, by omega⟩)⟩
  let G : SimpleGraph V :=
    { Adj := fun x y ↦
        match x, y with
        | Sum.inl (i, _), Sum.inl (j, _) => j = i + 1 ∨ i = j + 1
        | Sum.inr u, Sum.inr v => H.Adj u v
        | Sum.inl (i, _), Sum.inr w => i.val % 3 = (col w).val
        | Sum.inr w, Sum.inl (i, _) => i.val % 3 = (col w).val
      symm := ⟨by
        rintro (⟨i, _⟩ | u) (⟨j, _⟩ | v) h
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨by
        rintro (⟨i, _⟩ | u) h
        · dsimp only at h; revert h; fin_cases i <;> decide
        · exact H.loopless.irrefl u h⟩ }
  let S : Finset V := Finset.univ.image Sum.inr
  have hScard : #S = Fintype.card W := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
  have hdeg : ∀ v : V, ∃ Nv : Finset V, 2 * K ≤ #Nv ∧ ∀ u ∈ Nv, G.Adj v u := by
    rintro (⟨i, x⟩ | w)
    · let f : Fin 2 × Fin K → V := fun p ↦
        Sum.inl (if p.1 = 0 then i + 1 else i - 1, p.2)
      have hf_inj : Function.Injective f := fun ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ h ↦ by
        have h1 := Sum.inl.inj h
        have hy : y₁ = y₂ := (Prod.mk.inj h1).2
        have ha : a₁ = a₂ := by
          have hi := (Prod.mk.inj h1).1
          by_contra hne
          have hstep : i + 1 ≠ i - 1 := by fin_cases i <;> decide
          fin_cases a₁ <;> fin_cases a₂
          · exact hne rfl
          · exact hstep (by simpa using hi)
          · exact hstep (by simpa using hi.symm)
          · exact hne rfl
        exact Prod.ext ha hy
      refine ⟨Finset.univ.image f, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
      · intro u hu
        obtain ⟨⟨a, y⟩, _, rfl⟩ := Finset.mem_image.mp hu
        fin_cases a
        · exact Or.inl rfl
        · refine Or.inr ?_
          change i = i - 1 + 1
          fin_cases i <;> decide
    · let c0 : Fin 6 := ⟨(col w).val, by omega⟩
      let c3 : Fin 6 := ⟨(col w).val + 3, by omega⟩
      have hcne : c0 ≠ c3 := by
        intro h; have := congrArg Fin.val h; dsimp [c0, c3] at this; omega
      let f : Fin 2 × Fin K → V := fun p ↦ Sum.inl (if p.1 = 0 then c0 else c3, p.2)
      have hf_inj : Function.Injective f := fun ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ h ↦ by
        have h1 := Sum.inl.inj h
        have hy : y₁ = y₂ := (Prod.mk.inj h1).2
        have ha : a₁ = a₂ := by
          have hi := (Prod.mk.inj h1).1
          by_contra hne
          fin_cases a₁ <;> fin_cases a₂
          · exact hne rfl
          · exact hcne (by simpa using hi)
          · exact hcne (by simpa using hi.symm)
          · exact hne rfl
        exact Prod.ext ha hy
      refine ⟨Finset.univ.image f, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
      · intro u hu
        obtain ⟨⟨a, y⟩, _, rfl⟩ := Finset.mem_image.mp hu
        fin_cases a
        · change c0.val % 3 = (col w).val
          dsimp [c0]; exact Nat.mod_eq_of_lt (col w).isLt
        · change c3.val % 3 = (col w).val
          dsimp [c3]; omega
  have hcopy : Nonempty (H.Copy G) :=
    ⟨⟨⟨Sum.inr, fun {u v} huv ↦ huv⟩, Sum.inr_injective⟩⟩
  have hno_tri_inl : ∀ (i : Fin 6) (x : Fin K) (y z : V),
      G.Adj (Sum.inl (i, x)) y → G.Adj (Sum.inl (i, x)) z → ¬ G.Adj y z := by
    intro i x y z hxy hxz hyz
    cases y with
    | inl py =>
      rcases py with ⟨j, y'⟩
      cases z with
      | inl pz =>
        rcases pz with ⟨k, z'⟩
        change j = i + 1 ∨ i = j + 1 at hxy
        change k = i + 1 ∨ i = k + 1 at hxz
        change k = j + 1 ∨ j = k + 1 at hyz
        have hsum : (j - i) + (k - j) + (i - k) = 0 := by
          rw [add_comm (j - i), sub_add_sub_cancel, add_comm, sub_add_sub_cancel, sub_self]
        have hstep : ∀ {a b : Fin 6}, (b = a + 1 ∨ a = b + 1) → b - a = 1 ∨ b - a = 5 := by
          intro a b h; revert h; fin_cases a <;> fin_cases b <;> decide
        rcases hstep hxy with h | h <;> rw [h] at hsum <;>
          rcases hstep hyz with h | h <;> rw [h] at hsum <;>
          rcases hstep hxz.symm with h | h <;> rw [h] at hsum <;>
          exact absurd hsum (by decide)
      | inr w =>
        have hw : i.val % 3 = (col w).val := hxz
        have hj : j.val % 3 = (col w).val := hyz
        have hbad : i.val % 3 ≠ j.val % 3 := by
          change j = i + 1 ∨ i = j + 1 at hxy
          revert hxy; fin_cases i <;> fin_cases j <;> decide
        exact hbad (hw.trans hj.symm)
    | inr u =>
      cases z with
      | inl pz =>
        rcases pz with ⟨k, z'⟩
        have hu : i.val % 3 = (col u).val := hxy
        have hk : k.val % 3 = (col u).val := hyz
        have hbad : i.val % 3 ≠ k.val % 3 := by
          change k = i + 1 ∨ i = k + 1 at hxz
          revert hxz; fin_cases i <;> fin_cases k <;> decide
        exact hbad (hu.trans hk.symm)
      | inr w =>
        have hxy' : i.val % 3 = (col u).val := hxy
        have hxz' : i.val % 3 = (col w).val := hxz
        have hcol_eq : col u = col w := Fin.ext (hxy'.symm.trans hxz')
        exact col.valid hyz hcol_eq
  have hS : ∀ φ : H.Copy G, HitsThree S φ := by
    intro φ
    obtain ⟨τ⟩ := htri
    let w0 := τ 0
    let w1 := τ 1
    let w2 := τ 2
    have h01 : H.Adj w0 w1 := τ.toHom.map_adj (by decide)
    have h12 : H.Adj w1 w2 := τ.toHom.map_adj (by decide)
    have h02 : H.Adj w0 w2 := τ.toHom.map_adj (by decide)
    have g01 : G.Adj (φ w0) (φ w1) := φ.toHom.map_adj h01
    have g12 : G.Adj (φ w1) (φ w2) := φ.toHom.map_adj h12
    have g02 : G.Adj (φ w0) (φ w2) := φ.toHom.map_adj h02
    have hmem : ∀ a b c : W,
        G.Adj (φ a) (φ b) → G.Adj (φ a) (φ c) → G.Adj (φ b) (φ c) → φ a ∈ S := by
      intro a b c hab hac hbc
      cases hfa : φ a with
      | inl p =>
        rcases p with ⟨i, x⟩
        rw [hfa] at hab hac
        exact (hno_tri_inl i x (φ b) (φ c) hab hac hbc).elim
      | inr u => exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ u)
    exact ⟨w0, w1, w2, H.ne_of_adj h01, H.ne_of_adj h02, H.ne_of_adj h12,
      hmem w0 w1 w2 g01 g02 g12, hmem w1 w0 w2 g01.symm g12 g02,
      hmem w2 w0 w1 g02.symm g12.symm g01⟩
  obtain ⟨G', S', hS'card, hG'deg, hG'pack, hG'S⟩ :=
    exists_fin_witness_of_type G S (2 * K) hdeg hcopy hS
  have hcardV : Fintype.card V = 6 * K + Fintype.card W := by simp [V]
  have hcardR : (Fintype.card V : ℝ) = 6 * (K : ℝ) + (Fintype.card W : ℝ) := by
    exact_mod_cast hcardV
  refine ⟨Fintype.card V, G', S', by omega, by omega, ?_, hG'pack, hG'S⟩
  intro _
  have hdegR : (2 * (K : ℝ)) ≤ (G'.minDegree : ℝ) := by exact_mod_cast hG'deg
  rw [hcardR]
  exact hK_deg.trans hdegR

end CaseTwo

/-! ### 4. Case 3: General Three-Chromatic (`1 / 4 ≤ H.linRemovalThreshold`) -/

section CaseThree

/-- For every finite `3`-chromatic graph `H`, `1 / 4 ≤ H.linRemovalThreshold`. -/
theorem le_linRemovalThreshold_quarter_of_chromaticNumber_eq_three {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hchi : H.chromaticNumber = 3) :
    (1 : ℝ) / 4 ≤ H.linRemovalThreshold := by
  classical
  have h3 := three_le_card_of_chromaticNumber_eq_three hchi
  have hn2 := not_colorable_two_of_chromaticNumber_eq_three hchi
  obtain ⟨col⟩ := colorable_three_of_chromaticNumber_eq_three hchi
  refine le_linRemovalThreshold_of_not_admissible hchi fun γ hγ0 hγ ↦ ?_
  have hgap : 0 < 1 - 4 * γ := by linarith
  refine not_isLinRemovalAdmissible_of_family h3 fun M ↦ ?_
  let K : ℕ := max (max 1 M) (Nat.floor ((γ * (Fintype.card W : ℝ)) / (1 - 4 * γ)) + 1)
  have hK1 : 1 ≤ K := (le_max_left 1 M).trans (le_max_left _ _)
  have hKM : M ≤ K := (le_max_right 1 M).trans (le_max_left _ _)
  have hK_deg : γ * (4 * (K : ℝ) + (Fintype.card W : ℝ)) ≤ (K : ℝ) := by
    have hf : (γ * (Fintype.card W : ℝ)) / (1 - 4 * γ) ≤ (K : ℝ) := by
      have h1 := (Nat.lt_floor_add_one ((γ * (Fintype.card W : ℝ)) / (1 - 4 * γ))).le
      have h2 : (Nat.floor ((γ * (Fintype.card W : ℝ)) / (1 - 4 * γ)) + 1 : ℕ) ≤ K :=
        le_max_right _ _
      exact h1.trans (by exact_mod_cast h2)
    have hmul : γ * (Fintype.card W : ℝ) ≤ (1 - 4 * γ) * (K : ℝ) :=
      ((div_le_iff₀ hgap).mp hf).trans_eq (mul_comm _ _)
    linarith
  let V := (Fin 4 × Fin K) ⊕ W
  have : Nonempty V := ⟨Sum.inl (0, ⟨0, by omega⟩)⟩
  let target : Fin 3 → Fin 4
    | 0 => 1
    | 1 => 3
    | 2 => 0
  let partner : Fin 4 → Fin 4
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
  let G : SimpleGraph V :=
    { Adj := fun x y ↦
        match x, y with
        | Sum.inl (i, _), Sum.inl (j, _) => j = partner i
        | Sum.inr u, Sum.inr v => H.Adj u v
        | Sum.inl (i, _), Sum.inr w => i = target (col w)
        | Sum.inr w, Sum.inl (i, _) => i = target (col w)
      symm := ⟨by
        rintro (⟨i, _⟩ | u) (⟨j, _⟩ | v) h
        · dsimp only at h ⊢; revert h; fin_cases i <;> fin_cases j <;> decide
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨by
        rintro (⟨i, _⟩ | u) h
        · dsimp only at h; revert h; fin_cases i <;> decide
        · exact H.loopless.irrefl u h⟩ }
  let S : Finset V := Finset.univ.image Sum.inr
  have hScard : #S = Fintype.card W := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
  have hdeg : ∀ v : V, ∃ Nv : Finset V, K ≤ #Nv ∧ ∀ u ∈ Nv, G.Adj v u := by
    rintro (⟨i, _⟩ | w)
    · refine ⟨Finset.univ.image fun y : Fin K ↦ Sum.inl (partner i, y), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2,
          Finset.card_univ, Fintype.card_fin]
      · intro u hu
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
        rfl
    · refine ⟨Finset.univ.image fun y : Fin K ↦ Sum.inl (target (col w), y), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2,
          Finset.card_univ, Fintype.card_fin]
      · intro u hu
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
        rfl
  have hcopy : Nonempty (H.Copy G) :=
    ⟨⟨⟨Sum.inr, fun {u v} huv ↦ huv⟩, Sum.inr_injective⟩⟩
  let c1L : Fin 4 → Fin 2
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | 3 => 0
  let c2L : Fin 4 → Fin 2
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 1
  let c1R : Fin 3 → Fin 2 := fun c ↦ if c = 0 then 0 else 1
  let c2R : Fin 3 → Fin 2 := fun c ↦ if c = 2 then 1 else 0
  let c1 : V → Fin 2
    | Sum.inl (i, _) => c1L i
    | Sum.inr w => c1R (col w)
  let c2 : V → Fin 2
    | Sum.inl (i, _) => c2L i
    | Sum.inr w => c2R (col w)
  have hc1_outer : ∀ x y : V, G.Adj x y → ¬ (x ∈ S ∧ y ∈ S) → c1 x ≠ c1 y := by
    rintro (⟨i, _⟩ | u) (⟨j, _⟩ | v) hxy hnot
    · change j = partner i at hxy
      change c1L i ≠ c1L j
      revert hxy; fin_cases i <;> fin_cases j <;> decide
    · change i = target (col v) at hxy
      subst hxy
      change c1L (target (col v)) ≠ c1R (col v)
      generalize col v = cv; fin_cases cv <;> decide
    · change j = target (col u) at hxy
      subst hxy
      change c1R (col u) ≠ c1L (target (col u))
      generalize col u = cu; fin_cases cu <;> decide
    · exact (hnot ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u),
        Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩).elim
  have hc2_outer : ∀ x y : V, G.Adj x y → ¬ (x ∈ S ∧ y ∈ S) → c2 x ≠ c2 y := by
    rintro (⟨i, _⟩ | u) (⟨j, _⟩ | v) hxy hnot
    · change j = partner i at hxy
      change c2L i ≠ c2L j
      revert hxy; fin_cases i <;> fin_cases j <;> decide
    · change i = target (col v) at hxy
      subst hxy
      change c2L (target (col v)) ≠ c2R (col v)
      generalize col v = cv; fin_cases cv <;> decide
    · change j = target (col u) at hxy
      subst hxy
      change c2R (col u) ≠ c2L (target (col u))
      generalize col u = cu; fin_cases cu <;> decide
    · exact (hnot ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u),
        Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩).elim
  have hS : ∀ φ : H.Copy G, HitsThree S φ := by
    intro φ
    have hex1 : ∃ u₁ v₁ : W, H.Adj u₁ v₁ ∧ φ u₁ ∈ S ∧ φ v₁ ∈ S := by
      by_contra hno
      push Not at hno
      refine hn2 ⟨Coloring.mk (fun w ↦ c1 (φ w)) fun {u v} huv ↦ ?_⟩
      exact hc1_outer (φ u) (φ v) (φ.toHom.map_adj huv) fun ⟨hu, hv⟩ ↦ hno u v huv hu hv
    obtain ⟨u₁, v₁, h1, hu₁, hv₁⟩ := hex1
    have hex2 : ∃ u₂ v₂ : W, H.Adj u₂ v₂ ∧ φ u₂ ∈ S ∧ φ v₂ ∈ S ∧ s(u₁, v₁) ≠ s(u₂, v₂) := by
      by_contra hno
      push Not at hno
      obtain ⟨a₁, _, ha₁⟩ := Finset.mem_image.mp hu₁
      obtain ⟨b₁, _, hb₁⟩ := Finset.mem_image.mp hv₁
      have hab₁ : H.Adj a₁ b₁ := by
        have h : G.Adj (φ u₁) (φ v₁) := φ.toHom.map_adj h1
        rw [← ha₁, ← hb₁] at h
        exact h
      have hcol_ne : col a₁ ≠ col b₁ := col.valid hab₁
      have hsep : c1 (φ u₁) ≠ c1 (φ v₁) ∨ c2 (φ u₁) ≠ c2 (φ v₁) := by
        rw [← ha₁, ← hb₁]
        change c1R (col a₁) ≠ c1R (col b₁) ∨ c2R (col a₁) ≠ c2R (col b₁)
        revert hcol_ne
        generalize col a₁ = ca, col b₁ = cb
        fin_cases ca <;> fin_cases cb <;> decide
      rcases hsep with hsep1 | hsep2
      · refine hn2 ⟨Coloring.mk (fun w ↦ c1 (φ w)) fun {u v} huv ↦ ?_⟩
        by_cases hboth : φ u ∈ S ∧ φ v ∈ S
        · have heq : s(u₁, v₁) = s(u, v) := hno u v huv hboth.1 hboth.2
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hsep1
          · exact hsep1.symm
        · exact hc1_outer (φ u) (φ v) (φ.toHom.map_adj huv) hboth
      · refine hn2 ⟨Coloring.mk (fun w ↦ c2 (φ w)) fun {u v} huv ↦ ?_⟩
        by_cases hboth : φ u ∈ S ∧ φ v ∈ S
        · have heq : s(u₁, v₁) = s(u, v) := hno u v huv hboth.1 hboth.2
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hsep2
          · exact hsep2.symm
        · exact hc2_outer (φ u) (φ v) (φ.toHom.map_adj huv) hboth
    obtain ⟨u₂, v₂, h2, hu₂, hv₂, hne12⟩ := hex2
    exact hitsThree_of_two_edges φ h1 h2 hne12 hu₁ hv₁ hu₂ hv₂
  obtain ⟨G', S', hS'card, hG'deg, hG'pack, hG'S⟩ :=
    exists_fin_witness_of_type G S K hdeg hcopy hS
  have hcardV : Fintype.card V = 4 * K + Fintype.card W := by simp [V]
  have hcardR : (Fintype.card V : ℝ) = 4 * (K : ℝ) + (Fintype.card W : ℝ) := by
    exact_mod_cast hcardV
  refine ⟨Fintype.card V, G', S', by omega, by omega, ?_, hG'pack, hG'S⟩
  intro _
  have hdegR : (K : ℝ) ≤ (G'.minDegree : ℝ) := by exact_mod_cast hG'deg
  rw [hcardR]
  exact hK_deg.trans hdegR

end CaseThree

end SimpleGraph
end PaperLib
