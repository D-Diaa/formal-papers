module

public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import PaperLib.Combinatorics.SimpleGraph.KneserMetric
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph

/-!
# Finite Vertex Expansion, Vertex-Transitive Expansion, and Kneser Graph Expansion

This module develops the quantitative vertex-expansion ratio of finite simple graphs, the
Babai–Szegedy diameter bound for vertex-transitive graphs, and its application to Kneser graphs
(combining vertex-transitivity proved here with the connectedness and diameter results imported
from `PaperLib.Combinatorics.SimpleGraph.KneserMetric`):

1. **Finite vertex expansion (`SimpleGraph.vertexExpansion`)**: the isoperimetric ratio
   $$\min_{\substack{\varnothing \neq S \subseteq V \\ 2 |S| \le |V|}} \frac{|N_G(S)|}{|S|}$$
   defined on any finite simple graph via `SimpleGraph.externalNeighborFinset`, together with
   nonnegativity, lower-bound characterization when `2 ≤ Fintype.card V`, attainment, subgraph
   monotonicity, connection to `SimpleGraph.HasVertexExpansion`, graph-isomorphism invariance,
   and exact evaluations on edgeless and complete graphs (including `completeGraph (Fin 4)` and
   `⊥ : SimpleGraph (Fin 2)`).
2. **Babai–Szegedy vertex-transitive expansion theorem**: for every connected vertex-transitive
   graph `G` on `|V| ≥ 2` vertices, double counting shortest-path boundary crossings across the
   automorphism group yields `S.card ≤ 2 * G.diam * (G.externalNeighborFinset S).card` whenever
   `2 * S.card ≤ Fintype.card V`, and hence `1 / (2 * (G.diam : ℝ)) ≤ G.vertexExpansion`.
3. **Kneser graph vertex-transitivity and expansion bound**: every Kneser graph
   `kneserGraph V k` is vertex-transitive (`SimpleGraph.isVertexTransitive_kneserGraph`).
   Combining this with the connectedness and Valencia-Pabon–Vera natural-ceiling diameter formula
   imported from `PaperLib.Combinatorics.SimpleGraph.KneserMetric` yields the integer-ceiling
   diameter corollary `SimpleGraph.intCast_diam_kneserGraph` and the vertex-expansion lower bound
   `SimpleGraph.one_div_two_mul_diam_le_vertexExpansion_kneserGraph` for `1 ≤ k` and
   `2 * k + 1 ≤ Fintype.card V`.

## Main declarations

- **Finite vertex expansion**: `SimpleGraph.vertexExpansion`, `SimpleGraph.vertexExpansion_def`,
  `SimpleGraph.vertexExpansion_of_card_lt_two`, `SimpleGraph.vertexExpansion_nonneg`,
  `SimpleGraph.vertexExpansion_le_div`, `SimpleGraph.vertexExpansion_mul_card_le`,
  `SimpleGraph.le_vertexExpansion_iff`, `SimpleGraph.exists_mem_vertexExpansion_eq`,
  `SimpleGraph.hasVertexExpansion_of_one_div_lt_vertexExpansion`,
  `SimpleGraph.vertexExpansion_mono`, `SimpleGraph.Iso.vertexExpansion_eq`,
  `SimpleGraph.vertexExpansion_bot`, `SimpleGraph.vertexExpansion_top`,
  `SimpleGraph.vertexExpansion_bot_fin_two`,
  `SimpleGraph.vertexExpansion_completeGraph_fin_four`.
- **Vertex-transitive expansion**:
  `SimpleGraph.IsVertexTransitive.card_le_two_mul_diam_mul_card_externalNeighborFinset`,
  `SimpleGraph.IsVertexTransitive.one_div_two_mul_diam_le_vertexExpansion`.
- **Kneser symmetry and expansion**: `SimpleGraph.isVertexTransitive_kneserGraph`,
  `SimpleGraph.intCast_diam_kneserGraph`,
  `SimpleGraph.one_div_two_mul_diam_le_vertexExpansion_kneserGraph`.
-/

public section

open Finset Function
open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Finite Vertex Expansion -/

section VertexExpansion

variable {V W : Type*}

/-- The **vertex expansion** of a finite simple graph `G`: the infimum of the external-boundary
ratio `|N_G(S)| / |S|` over all nonempty vertex subsets `S ⊆ V` with `2 * |S| ≤ |V|`. When
`|V| < 2`, the admissible family is empty and `sInf ∅ = 0`. -/
noncomputable def vertexExpansion [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf ((fun S : Finset V ↦ ((G.externalNeighborFinset S).card : ℝ) / (S.card : ℝ)) ''
    {S : Finset V | S.Nonempty ∧ 2 * S.card ≤ Fintype.card V})

/-- Definitional equation for `SimpleGraph.vertexExpansion`. -/
theorem vertexExpansion_def [Fintype V] (G : SimpleGraph V) :
    G.vertexExpansion =
      sInf ((fun S : Finset V ↦ ((G.externalNeighborFinset S).card : ℝ) / (S.card : ℝ)) ''
        {S : Finset V | S.Nonempty ∧ 2 * S.card ≤ Fintype.card V}) := by
  rfl

private lemma vertexExpansionSet_bddBelow [Fintype V] (G : SimpleGraph V) :
    BddBelow ((fun S : Finset V ↦ ((G.externalNeighborFinset S).card : ℝ) / (S.card : ℝ)) ''
      {S : Finset V | S.Nonempty ∧ 2 * S.card ≤ Fintype.card V}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨S, -, rfl⟩
  positivity

private lemma admissibleFinsets_nonempty [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    ({S : Finset V | S.Nonempty ∧ 2 * S.card ≤ Fintype.card V} : Set (Finset V)).Nonempty := by
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨{v}, Finset.singleton_nonempty v, by simpa using hcard⟩

/-- When `Fintype.card V < 2`, no nonempty vertex subset satisfies `2 * S.card ≤ Fintype.card V`,
so `G.vertexExpansion = 0`. -/
theorem vertexExpansion_of_card_lt_two [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V < 2) : G.vertexExpansion = 0 := by
  have hempty : ({S : Finset V | S.Nonempty ∧ 2 * S.card ≤ Fintype.card V} : Set (Finset V)) =
      ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hne
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr hne
    omega
  rw [vertexExpansion_def, hempty, Set.image_empty, Real.sInf_empty]

/-- Vertex expansion is nonnegative on every finite simple graph. -/
theorem vertexExpansion_nonneg [Fintype V] (G : SimpleGraph V) :
    0 ≤ G.vertexExpansion := by
  rw [vertexExpansion_def]
  apply Real.sInf_nonneg
  rintro _ ⟨S, -, rfl⟩
  positivity

/-- For every nonempty `S : Finset V` with `2 * S.card ≤ Fintype.card V`, the vertex expansion of
`G` is at most `|N_G(S)| / |S|`. -/
theorem vertexExpansion_le_div [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) (hcard : 2 * S.card ≤ Fintype.card V) :
    G.vertexExpansion ≤ ((G.externalNeighborFinset S).card : ℝ) / (S.card : ℝ) := by
  rw [vertexExpansion_def]
  exact csInf_le (vertexExpansionSet_bddBelow G) ⟨S, ⟨hS, hcard⟩, rfl⟩

/-- Multiplicative form of vertex expansion: `G.vertexExpansion * |S| ≤ |N_G(S)|` for every
nonempty subset `S` with `2 * |S| ≤ |V|`. -/
theorem vertexExpansion_mul_card_le [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) (hcard : 2 * S.card ≤ Fintype.card V) :
    G.vertexExpansion * (S.card : ℝ) ≤ ((G.externalNeighborFinset S).card : ℝ) := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  exact (le_div_iff₀ hpos).mp (G.vertexExpansion_le_div hS hcard)

/-- Universal lower-bound characterization of `SimpleGraph.vertexExpansion` on graphs with at
least two vertices. -/
theorem le_vertexExpansion_iff [Fintype V] {G : SimpleGraph V}
    (hcard : 2 ≤ Fintype.card V) {c : ℝ} :
    c ≤ G.vertexExpansion ↔
      ∀ S : Finset V, S.Nonempty → 2 * S.card ≤ Fintype.card V →
        c ≤ ((G.externalNeighborFinset S).card : ℝ) / (S.card : ℝ) := by
  constructor
  · intro hc S hS hScard
    exact hc.trans (G.vertexExpansion_le_div hS hScard)
  · intro h
    rw [vertexExpansion_def]
    apply le_csInf ((admissibleFinsets_nonempty hcard).image _)
    rintro _ ⟨S, ⟨hS, hScard⟩, rfl⟩
    exact h S hS hScard

/-- On any finite graph with `2 ≤ Fintype.card V`, the infimum defining `G.vertexExpansion` is
attained by an admissible nonempty subset `S` with `2 * S.card ≤ Fintype.card V`. -/
theorem exists_mem_vertexExpansion_eq [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ S : Finset V, S.Nonempty ∧ 2 * S.card ≤ Fintype.card V ∧
      G.vertexExpansion = ((G.externalNeighborFinset S).card : ℝ) / (S.card : ℝ) := by
  classical
  let adm : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter (fun S ↦ S.Nonempty ∧ 2 * S.card ≤ Fintype.card V)
  obtain ⟨S₀, hS₀, hS₀card⟩ := admissibleFinsets_nonempty hcard
  have hadm : adm.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀, hS₀card⟩⟩
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image adm
    (fun T : Finset V ↦ ((G.externalNeighborFinset T).card : ℝ) / (T.card : ℝ)) hadm
  obtain ⟨-, hS, hScard⟩ := Finset.mem_filter.mp hSmem
  refine ⟨S, hS, hScard, le_antisymm (G.vertexExpansion_le_div hS hScard) ?_⟩
  rw [le_vertexExpansion_iff hcard]
  intro T hT hTcard
  exact hSmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hTcard⟩)

/-- Any strict lower bound `1 / ℓ < G.vertexExpansion` implies the strict expansion predicate
`G.HasVertexExpansion ℓ`. -/
theorem hasVertexExpansion_of_one_div_lt_vertexExpansion [Fintype V] {G : SimpleGraph V}
    {ℓ : ℝ} (h : 1 / ℓ < G.vertexExpansion) : G.HasVertexExpansion ℓ := by
  rw [hasVertexExpansion_iff]
  intro W hW hWcard
  have h2W : 2 * W.card ≤ Fintype.card V := by
    have hreal : 2 * (W.card : ℝ) ≤ Fintype.card V := by linarith
    exact_mod_cast hreal
  have hWpos : (0 : ℝ) < W.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hW)
  have hdiv : 1 / ℓ < ((G.externalNeighborFinset W).card : ℝ) / (W.card : ℝ) :=
    h.trans_le (G.vertexExpansion_le_div hW h2W)
  have hmul : (1 / ℓ) * (W.card : ℝ) < ((G.externalNeighborFinset W).card : ℝ) :=
    (lt_div_iff₀ hWpos).mp hdiv
  simpa [div_eq_mul_inv, mul_comm] using hmul

/-- Adding edges cannot decrease vertex expansion. -/
theorem vertexExpansion_mono [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H) :
    G.vertexExpansion ≤ H.vertexExpansion := by
  by_cases hcard : 2 ≤ Fintype.card V
  · rw [le_vertexExpansion_iff hcard]
    intro S hS hScard
    refine (G.vertexExpansion_le_div hS hScard).trans ?_
    gcongr
    intro v hv
    rw [mem_externalNeighborFinset_iff] at hv ⊢
    rcases hv with ⟨hvS, u, hu, huv⟩
    exact ⟨hvS, u, hu, hle huv⟩
  · rw [G.vertexExpansion_of_card_lt_two (by omega), H.vertexExpansion_of_card_lt_two (by omega)]

private lemma card_externalNeighborFinset_map_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    (H.externalNeighborFinset (S.map e.toEquiv.toEmbedding)).card =
      (G.externalNeighborFinset S).card := by
  have hEq : H.externalNeighborFinset (S.map e.toEquiv.toEmbedding) =
      (G.externalNeighborFinset S).map e.toEquiv.toEmbedding := by
    ext w
    simp only [mem_externalNeighborFinset_iff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hw, _, ⟨u, hu, rfl⟩, huw⟩
      refine ⟨e.symm w, ⟨fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩, u, hu, ?_⟩,
        e.apply_symm_apply w⟩
      have hadj : H.Adj (e u) (e (e.symm w)) := by simpa using huw
      exact e.map_adj_iff.mp hadj
    · rintro ⟨v, ⟨hvS, u, hu, huv⟩, rfl⟩
      refine ⟨?_, e u, ⟨u, hu, rfl⟩, e.map_adj_iff.mpr huv⟩
      rintro ⟨x, hx, hxe⟩
      exact hvS (e.injective hxe ▸ hx)
  rw [hEq, Finset.card_map]

/-- Graph isomorphisms preserve vertex expansion. -/
theorem Iso.vertexExpansion_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.vertexExpansion = H.vertexExpansion := by
  rw [vertexExpansion_def, vertexExpansion_def]
  congr 1
  ext r
  constructor
  · rintro ⟨S, ⟨hS, hScard⟩, rfl⟩
    refine ⟨S.map e.toEquiv.toEmbedding, ⟨hS.map, ?_⟩, ?_⟩
    · simpa [Fintype.card_congr e.toEquiv] using hScard
    · simp [card_externalNeighborFinset_map_iso e S]
  · rintro ⟨T, ⟨hT, hTcard⟩, rfl⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ⟨hT.map, ?_⟩, ?_⟩
    · simpa [Fintype.card_congr e.symm.toEquiv] using hTcard
    · simp [card_externalNeighborFinset_map_iso e.symm T]

/-- The edgeless graph on any finite vertex type has vertex expansion `0`. -/
@[simp]
theorem vertexExpansion_bot [Fintype V] : (⊥ : SimpleGraph V).vertexExpansion = 0 := by
  by_cases hcard : 2 ≤ Fintype.card V
  · apply le_antisymm _ (vertexExpansion_nonneg _)
    obtain ⟨S, hS, hScard⟩ := admissibleFinsets_nonempty hcard
    have hempty : (⊥ : SimpleGraph V).externalNeighborFinset S = ∅ := by
      ext v
      simp
    have hle := (⊥ : SimpleGraph V).vertexExpansion_le_div hS hScard
    simpa [hempty] using hle
  · exact vertexExpansion_of_card_lt_two _ (by omega)

/-- Exact vertex expansion of the complete graph `⊤` on `n ≥ 2` vertices: attained by a subset of
size `⌊n / 2⌋`, giving `(n - n / 2) / (n / 2)`. -/
theorem vertexExpansion_top [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).vertexExpansion =
      ((Fintype.card V - Fintype.card V / 2 : ℕ) : ℝ) /
        ((Fintype.card V / 2 : ℕ) : ℝ) := by
  classical
  have hext : ∀ {S : Finset V}, S.Nonempty →
      ((⊤ : SimpleGraph V).externalNeighborFinset S).card = Fintype.card V - S.card := by
    intro S ⟨u, hu⟩
    have hEq : (⊤ : SimpleGraph V).externalNeighborFinset S = Sᶜ := by
      ext v
      simp only [mem_externalNeighborFinset_iff, top_adj, Finset.mem_compl, ne_eq,
        and_iff_left_iff_imp]
      intro hvS
      exact ⟨u, hu, fun huv ↦ hvS (huv ▸ hu)⟩
    rw [hEq, Finset.card_compl]
  set n := Fintype.card V
  set m := n / 2
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ n := Nat.div_le_self n 2
  apply le_antisymm
  · obtain ⟨S, -, hSm⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by simpa [n] using hm_le)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS2 : 2 * S.card ≤ Fintype.card V := by
      rw [hSm]
      exact Nat.mul_div_le n 2
    have hle := (⊤ : SimpleGraph V).vertexExpansion_le_div hSne hS2
    rwa [hext hSne, hSm] at hle
  · rw [le_vertexExpansion_iff hcard]
    intro S hSne hS2
    rw [hext hSne]
    have hSm : S.card ≤ m := by omega
    have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hmpos hSpos]
    have hScard_le : S.card ≤ n := S.card_le_univ
    rw [Nat.cast_sub hm_le, Nat.cast_sub hScard_le]
    have hSm_real : (S.card : ℝ) ≤ m := by exact_mod_cast hSm
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- The edgeless graph on `Fin 2` has vertex expansion `0`. -/
theorem vertexExpansion_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).vertexExpansion = 0 := by
  exact vertexExpansion_bot

/-- The complete graph on `Fin 4` has vertex expansion `1`. -/
theorem vertexExpansion_completeGraph_fin_four :
    (completeGraph (Fin 4)).vertexExpansion = 1 := by
  rw [completeGraph_eq_top, vertexExpansion_top (by decide)]
  norm_num

end VertexExpansion

/-! ### 2. Babai–Szegedy Vertex-Transitive Expansion Theorem -/

section BabaiSzegedy

variable {V : Type*}

private noncomputable def autFinset [Fintype V] (G : SimpleGraph V) : Finset (G ≃g G) := by
  classical
  let valid : Finset (V ≃ V) :=
    (Finset.univ : Finset (V ≃ V)).filter (fun e ↦ ∀ x y : V, G.Adj (e x) (e y) ↔ G.Adj x y)
  exact valid.attach.map
    ⟨fun (e : {x // x ∈ valid}) ↦ ⟨e.1, fun {x y} ↦ (Finset.mem_filter.mp e.2).2 x y⟩,
      fun a b h ↦ Subtype.ext (Equiv.ext fun x ↦ DFunLike.congr_fun h x)⟩

private lemma mem_autFinset [Fintype V] (G : SimpleGraph V) (φ : G ≃g G) :
    φ ∈ autFinset G := by
  classical
  rw [autFinset, Finset.mem_map]
  have hmem : φ.toEquiv ∈ (Finset.univ : Finset (V ≃ V)).filter
      (fun e ↦ ∀ x y : V, G.Adj (e x) (e y) ↔ G.Adj x y) := by
    simp [φ.map_adj_iff]
  refine ⟨⟨φ.toEquiv, hmem⟩, Finset.mem_attach _ _, ?_⟩
  ext x
  rfl

private lemma autFinset_card_pos [Fintype V] (G : SimpleGraph V) :
    0 < (autFinset G).card :=
  Finset.card_pos.mpr ⟨Iso.refl, mem_autFinset G Iso.refl⟩

private lemma card_aut_mem_eq_of_isVertexTransitive [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) (S : Finset V) (z₁ z₂ : V) :
    ((autFinset G).filter (fun φ ↦ φ z₁ ∈ S)).card =
      ((autFinset G).filter (fun φ ↦ φ z₂ ∈ S)).card := by
  classical
  obtain ⟨ψ, hψ⟩ := isVertexTransitive_iff.mp hvt z₁ z₂
  symm
  refine Finset.card_bij (fun φ _ ↦ ψ.trans φ) ?_ ?_ ?_
  · intro φ hφ
    rw [Finset.mem_filter] at hφ ⊢
    exact ⟨mem_autFinset G _, by simpa [hψ] using hφ.2⟩
  · intro φ₁ _ φ₂ _ hEq
    ext x
    have hx := congrArg (fun τ : G ≃g G ↦ τ (ψ.symm x)) hEq
    simpa using hx
  · intro φ hφ
    rw [Finset.mem_filter] at hφ
    refine ⟨ψ.symm.trans φ, Finset.mem_filter.mpr ⟨mem_autFinset G _, ?_⟩, ?_⟩
    · simpa [← hψ] using hφ.2
    · ext x
      simp

private lemma card_aut_mem_finset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (S : Finset V) (z : V) :
    Fintype.card V * ((autFinset G).filter (fun φ ↦ φ z ∈ S)).card =
      (autFinset G).card * S.card := by
  classical
  have hconst : ∑ u : V, ((autFinset G).filter (fun φ ↦ φ u ∈ S)).card =
      Fintype.card V * ((autFinset G).filter (fun φ ↦ φ z ∈ S)).card := by
    have hEq : ∀ u : V, ((autFinset G).filter (fun φ ↦ φ u ∈ S)).card =
        ((autFinset G).filter (fun φ ↦ φ z ∈ S)).card :=
      fun u ↦ card_aut_mem_eq_of_isVertexTransitive hvt S u z
    simp [hEq]
  rw [← hconst]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ φ : G ≃g G, (∑ u : V, if φ u ∈ S then (1 : ℕ) else 0) = S.card := by
    intro φ
    have hbij := Equiv.sum_comp φ.toEquiv (fun w : V ↦ if w ∈ S then (1 : ℕ) else 0)
    simpa [Finset.sum_boole] using hbij
  simp [hinner]

private lemma exists_mem_support_tail_externalNeighbor [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {u v : V} (p : G.Walk u v) {φ : G ≃g G}
    (hu : φ u ∈ S) (hv : φ v ∉ S) :
    ∃ w ∈ p.support.tail, φ w ∈ G.externalNeighborFinset S := by
  induction p with
  | nil => exact absurd hu hv
  | @cons u x v hadj q ih =>
    simp only [Walk.support_cons, List.tail_cons]
    by_cases hx : φ x ∈ S
    · obtain ⟨w, hw, hwExt⟩ := ih hx hv
      exact ⟨w, List.tail_subset _ hw, hwExt⟩
    · refine ⟨x, q.start_mem_support, ?_⟩
      rw [mem_externalNeighborFinset_iff]
      exact ⟨hx, φ u, hu, φ.map_adj_iff.mpr hadj⟩

private lemma card_aut_cross_walk_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (S : Finset V) {u v : V} (p : G.Walk u v) :
    Fintype.card V * ((autFinset G).filter (fun φ ↦ φ u ∈ S ∧ φ v ∉ S)).card ≤
      p.length * ((autFinset G).card * (G.externalNeighborFinset S).card) := by
  classical
  have hsub : (autFinset G).filter (fun φ ↦ φ u ∈ S ∧ φ v ∉ S) ⊆
      p.support.tail.toFinset.biUnion
        (fun w ↦ (autFinset G).filter (fun φ ↦ φ w ∈ G.externalNeighborFinset S)) := by
    intro φ hφ
    rw [Finset.mem_filter] at hφ
    obtain ⟨w, hw, hwExt⟩ := exists_mem_support_tail_externalNeighbor p hφ.2.1 hφ.2.2
    exact Finset.mem_biUnion.mpr
      ⟨w, List.mem_toFinset.mpr hw, Finset.mem_filter.mpr ⟨hφ.1, hwExt⟩⟩
  have hcard_le : ((autFinset G).filter (fun φ ↦ φ u ∈ S ∧ φ v ∉ S)).card ≤
      ∑ w ∈ p.support.tail.toFinset,
        ((autFinset G).filter (fun φ ↦ φ w ∈ G.externalNeighborFinset S)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    Fintype.card V * ((autFinset G).filter (fun φ ↦ φ u ∈ S ∧ φ v ∉ S)).card
      ≤ Fintype.card V * ∑ w ∈ p.support.tail.toFinset,
          ((autFinset G).filter (fun φ ↦ φ w ∈ G.externalNeighborFinset S)).card :=
        Nat.mul_le_mul_left _ hcard_le
    _ = ∑ w ∈ p.support.tail.toFinset,
          Fintype.card V *
            ((autFinset G).filter (fun φ ↦ φ w ∈ G.externalNeighborFinset S)).card := by
        rw [Finset.mul_sum]
    _ = ∑ _w ∈ p.support.tail.toFinset,
          (autFinset G).card * (G.externalNeighborFinset S).card := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        exact card_aut_mem_finset hvt (G.externalNeighborFinset S) w
    _ = p.support.tail.toFinset.card *
          ((autFinset G).card * (G.externalNeighborFinset S).card) := by
        simp
    _ ≤ p.length * ((autFinset G).card * (G.externalNeighborFinset S).card) := by
        refine Nat.mul_le_mul_right _ ?_
        have hlen : p.support.tail.length = p.length := by
          simp [Walk.length_support]
        exact hlen ▸ List.toFinset_card_le p.support.tail

private lemma sum_card_aut_cross_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    (∑ u : V, ∑ v : V, ((autFinset G).filter (fun φ ↦ φ u ∈ S ∧ φ v ∉ S)).card) =
      (autFinset G).card * (S.card * (Fintype.card V - S.card)) := by
  classical
  have hswap :
      (∑ u : V, ∑ v : V, ((autFinset G).filter (fun φ ↦ φ u ∈ S ∧ φ v ∉ S)).card) =
        ∑ φ ∈ autFinset G, ∑ u : V, ∑ v : V, (if φ u ∈ S ∧ φ v ∉ S then (1 : ℕ) else 0) := by
    simp only [Finset.card_filter]
    trans ∑ u : V, ∑ φ ∈ autFinset G, ∑ v : V, (if φ u ∈ S ∧ φ v ∉ S then (1 : ℕ) else 0)
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ φ : G ≃g G,
      (∑ u : V, ∑ v : V, if φ u ∈ S ∧ φ v ∉ S then (1 : ℕ) else 0) =
        S.card * (Fintype.card V - S.card) := by
    intro φ
    have hprod : (∑ u : V, ∑ v : V, if φ u ∈ S ∧ φ v ∉ S then (1 : ℕ) else 0) =
        (∑ u : V, if φ u ∈ S then (1 : ℕ) else 0) *
          (∑ v : V, if φ v ∉ S then (1 : ℕ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hu : φ u ∈ S <;> by_cases hv : φ v ∈ S <;> simp [hu, hv]
    have h₁ : (∑ u : V, if φ u ∈ S then (1 : ℕ) else 0) = S.card := by
      have hbij := Equiv.sum_comp φ.toEquiv (fun w : V ↦ if w ∈ S then (1 : ℕ) else 0)
      simpa [Finset.sum_boole] using hbij
    have h₂ : (∑ v : V, if φ v ∉ S then (1 : ℕ) else 0) = Fintype.card V - S.card := by
      have hbij := Equiv.sum_comp φ.toEquiv (fun w : V ↦ if w ∉ S then (1 : ℕ) else 0)
      have hcompl : (Finset.univ.filter fun w : V ↦ w ∉ S) = Sᶜ := by
        ext w
        simp
      change (∑ i : V, if φ.toEquiv i ∉ S then (1 : ℕ) else 0) = Fintype.card V - S.card
      rw [hbij, Finset.sum_boole, Nat.cast_id, hcompl, Finset.card_compl]
    rw [hprod, h₁, h₂]
  rw [Finset.sum_congr rfl fun φ _ ↦ hinner φ]
  simp

/-- **Babai–Szegedy Integer Vertex-Boundary Inequality**: in a finite connected vertex-transitive
graph `G`, every vertex subset `S` with `2 * |S| ≤ |V|` satisfies
`|S| ≤ 2 * G.diam * |N_G(S)|`. -/
theorem IsVertexTransitive.card_le_two_mul_diam_mul_card_externalNeighborFinset [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hvt : G.IsVertexTransitive) {S : Finset V}
    (hcard : 2 * S.card ≤ Fintype.card V) :
    S.card ≤ 2 * G.diam * (G.externalNeighborFinset S).card := by
  classical
  by_cases hSne : S.Nonempty
  · have hSne_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hn_pos : 0 < Fintype.card V := by omega
    have _ : Nonempty V := hconn.nonempty
    have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
    have hpair : ∀ u v : V,
        Fintype.card V * ((autFinset G).filter (fun φ ↦ φ u ∈ S ∧ φ v ∉ S)).card ≤
          G.diam * ((autFinset G).card * (G.externalNeighborFinset S).card) := by
      intro u v
      obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
      have hp_le : p.length ≤ G.diam := hp ▸ G.dist_le_diam hediam
      exact (card_aut_cross_walk_le hvt S p).trans (Nat.mul_le_mul_right _ hp_le)
    have hsum_le :
        Fintype.card V * ((autFinset G).card * (S.card * (Fintype.card V - S.card))) ≤
          Fintype.card V * (Fintype.card V *
            (G.diam * ((autFinset G).card * (G.externalNeighborFinset S).card))) := by
      calc
        Fintype.card V * ((autFinset G).card * (S.card * (Fintype.card V - S.card)))
          = Fintype.card V *
              ∑ u : V, ∑ v : V, ((autFinset G).filter (fun φ ↦ φ u ∈ S ∧ φ v ∉ S)).card := by
            rw [sum_card_aut_cross_eq]
        _ = ∑ u : V, ∑ v : V,
              Fintype.card V * ((autFinset G).filter (fun φ ↦ φ u ∈ S ∧ φ v ∉ S)).card := by
            simp [Finset.mul_sum]
        _ ≤ ∑ _u : V, ∑ _v : V,
              G.diam * ((autFinset G).card * (G.externalNeighborFinset S).card) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair u v
        _ = Fintype.card V * (Fintype.card V *
              (G.diam * ((autFinset G).card * (G.externalNeighborFinset S).card))) := by
            simp
    have haut_pos : 0 < (autFinset G).card := autFinset_card_pos G
    have hcancel₁ : S.card * (Fintype.card V - S.card) ≤
        Fintype.card V * (G.diam * (G.externalNeighborFinset S).card) := by
      have hmul_pos : 0 < Fintype.card V * (autFinset G).card := Nat.mul_pos hn_pos haut_pos
      refine Nat.le_of_mul_le_mul_left ?_ hmul_pos
      calc
        Fintype.card V * (autFinset G).card * (S.card * (Fintype.card V - S.card))
          = Fintype.card V * ((autFinset G).card * (S.card * (Fintype.card V - S.card))) := by
            ring
        _ ≤ Fintype.card V * (Fintype.card V *
              (G.diam * ((autFinset G).card * (G.externalNeighborFinset S).card))) := hsum_le
        _ = Fintype.card V * (autFinset G).card *
              (Fintype.card V * (G.diam * (G.externalNeighborFinset S).card)) := by
            ring
    have hhalf : Fintype.card V ≤ 2 * (Fintype.card V - S.card) := by omega
    refine Nat.le_of_mul_le_mul_left ?_ hn_pos
    calc
      Fintype.card V * S.card
        = S.card * Fintype.card V := Nat.mul_comm _ _
      _ ≤ S.card * (2 * (Fintype.card V - S.card)) := Nat.mul_le_mul_left _ hhalf
      _ = 2 * (S.card * (Fintype.card V - S.card)) := by ring
      _ ≤ 2 * (Fintype.card V * (G.diam * (G.externalNeighborFinset S).card)) :=
          Nat.mul_le_mul_left 2 hcancel₁
      _ = Fintype.card V * (2 * G.diam * (G.externalNeighborFinset S).card) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
    simp

/-- **Babai–Szegedy Vertex-Transitive Expansion Theorem**: every finite connected
vertex-transitive simple graph `G` on `|V| ≥ 2` vertices satisfies
`1 / (2 * G.diam) ≤ G.vertexExpansion`. -/
theorem IsVertexTransitive.one_div_two_mul_diam_le_vertexExpansion [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    (hcard : 2 ≤ Fintype.card V) :
    1 / (2 * (G.diam : ℝ)) ≤ G.vertexExpansion := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiam_ne : G.diam ≠ 0 := G.connected_iff_diam_ne_zero.mp hconn
  have hdiam_pos : (0 : ℝ) < 2 * (G.diam : ℝ) := by positivity
  rw [le_vertexExpansion_iff hcard]
  intro S hSne hS2
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  have hbound : (S.card : ℝ) ≤ 2 * (G.diam : ℝ) * ((G.externalNeighborFinset S).card : ℝ) := by
    exact_mod_cast hvt.card_le_two_mul_diam_mul_card_externalNeighborFinset hconn hS2
  rw [div_le_div_iff₀ hdiam_pos hSpos]
  linarith

end BabaiSzegedy

/-! ### 3. Kneser Graph Vertex-Transitivity and Expansion Bound -/

section KneserDiameter

variable {V : Type*}

/-- Every Kneser graph `kneserGraph V k` is vertex-transitive. -/
theorem isVertexTransitive_kneserGraph (k : ℕ) :
    (kneserGraph V k).IsVertexTransitive := by
  classical
  rw [isVertexTransitive_iff]
  intro s t
  let A : Finset V := s.1 \ t.1
  let B : Finset V := t.1 \ s.1
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun x hxA hxB ↦
      (Finset.mem_sdiff.mp hxA).2 (Finset.mem_sdiff.mp hxB).1
  have hcard_AB : A.card = B.card := by
    have hA : A.card = k - (t.1 ∩ s.1).card := by
      rw [Finset.card_sdiff, s.2]
    have hB : B.card = k - (s.1 ∩ t.1).card := by
      rw [Finset.card_sdiff, t.2]
    rw [hA, hB, Finset.inter_comm]
  have e₀ : A ≃ B := Fintype.equivOfCardEq (by simp [hcard_AB])
  let f : V → V := fun x ↦
    if hxA : x ∈ A then (e₀ ⟨x, hxA⟩).1
    else if hxB : x ∈ B then (e₀.symm ⟨x, hxB⟩).1
    else x
  let g : V → V := fun x ↦
    if hxB : x ∈ B then (e₀.symm ⟨x, hxB⟩).1
    else if hxA : x ∈ A then (e₀ ⟨x, hxA⟩).1
    else x
  have hfg : LeftInverse g f := by
    intro x
    by_cases hxA : x ∈ A
    · have hfB : (e₀ ⟨x, hxA⟩).1 ∈ B := (e₀ ⟨x, hxA⟩).2
      simp [f, g, hxA, hfB]
    · by_cases hxB : x ∈ B
      · have hfA : (e₀.symm ⟨x, hxB⟩).1 ∈ A := (e₀.symm ⟨x, hxB⟩).2
        have hfNotB : (e₀.symm ⟨x, hxB⟩).1 ∉ B := Finset.disjoint_left.mp hdisj hfA
        simp [f, g, hxA, hxB, hfA, hfNotB]
      · simp [f, g, hxA, hxB]
  have hgf : RightInverse g f := by
    intro x
    by_cases hxB : x ∈ B
    · have hgA : (e₀.symm ⟨x, hxB⟩).1 ∈ A := (e₀.symm ⟨x, hxB⟩).2
      simp [f, g, hxB, hgA]
    · by_cases hxA : x ∈ A
      · have hgB : (e₀ ⟨x, hxA⟩).1 ∈ B := (e₀ ⟨x, hxA⟩).2
        have hgNotA : (e₀ ⟨x, hxA⟩).1 ∉ A := Finset.disjoint_right.mp hdisj hgB
        simp [f, g, hxB, hxA, hgB, hgNotA]
      · simp [f, g, hxB, hxA]
  let e : V ≃ V := ⟨f, g, hfg, hgf⟩
  refine ⟨kneserGraphIso e k, Subtype.ext ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [kneserGraphIso_apply_val, Finset.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    change f x ∈ t.1
    by_cases hxt : x ∈ t.1
    · have hxNotA : x ∉ A := fun hxA ↦ (Finset.mem_sdiff.mp hxA).2 hxt
      have hxNotB : x ∉ B := fun hxB ↦ (Finset.mem_sdiff.mp hxB).2 hx
      simpa [f, hxNotA, hxNotB] using hxt
    · have hxA : x ∈ A := Finset.mem_sdiff.mpr ⟨hx, hxt⟩
      have hfB : (e₀ ⟨x, hxA⟩).1 ∈ B := (e₀ ⟨x, hxA⟩).2
      simpa [f, hxA] using (Finset.mem_sdiff.mp hfB).1
  · rw [kneserGraphIso_apply_val, Finset.card_map, s.2, t.2]

/-- Integer-ceiling formulation of the Kneser graph diameter formula:
`((kneserGraph V k).diam : ℤ) = ⌈(k - 1) / (|V| - 2k)⌉ + 1`. -/
theorem intCast_diam_kneserGraph [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 1 ≤ Fintype.card V) :
    ((kneserGraph V k).diam : ℤ) =
      ⌈((k : ℝ) - 1) / ((Fintype.card V : ℝ) - 2 * (k : ℝ))⌉ + 1 := by
  rw [diam_kneserGraph_eq_natCeil hk hn]
  set x : ℝ := ((k : ℝ) - 1) / ((Fintype.card V : ℝ) - 2 * (k : ℝ))
  have hx_nonneg : 0 ≤ x := by
    have hk_nonneg : 0 ≤ (k : ℝ) - 1 := by
      have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hs_pos : 0 < (Fintype.card V : ℝ) - 2 * (k : ℝ) := by
      have hn_real : 2 * (k : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast hn
      linarith
    exact div_nonneg hk_nonneg hs_pos.le
  have hceil : ⌈x⌉ = (⌈x⌉₊ : ℤ) := by
    rw [Int.ceil_eq_iff]
    by_cases h0 : ⌈x⌉₊ = 0
    · have hx0 : x = 0 := le_antisymm (Nat.ceil_eq_zero.mp h0) hx_nonneg
      simp [hx0]
    · obtain ⟨hlt, hle⟩ := (Nat.ceil_eq_iff h0).mp rfl
      have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr h0
      rw [Nat.cast_sub h1, Nat.cast_one] at hlt
      exact ⟨by simpa using hlt, by simpa using hle⟩
  push_cast
  rw [hceil]

/-- Lower bound on the vertex expansion of `kneserGraph V k` for `1 ≤ k` and
`2 * k + 1 ≤ Fintype.card V`, obtained by combining vertex-transitivity, connectedness, and
the Babai–Szegedy bound. -/
theorem one_div_two_mul_diam_le_vertexExpansion_kneserGraph [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ Fintype.card V) :
    1 / (2 * ((kneserGraph V k).diam : ℝ)) ≤ (kneserGraph V k).vertexExpansion := by
  have hcard : 2 ≤ Fintype.card {S : Finset V // S.card = k} := by
    classical
    obtain ⟨A, -, hA⟩ := (Finset.univ : Finset V).exists_subset_card_eq (n := k)
      (by simp; omega)
    obtain ⟨B, hBsub, hB⟩ := (Finset.univ \ A).exists_subset_card_eq (n := k)
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hA]; omega)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hAB : (⟨A, hA⟩ : {S : Finset V // S.card = k}) ≠ ⟨B, hB⟩ := by
      intro hEq
      have hval : A = B := congrArg Subtype.val hEq
      exact (Finset.mem_sdiff.mp (hBsub (hval ▸ ha))).2 ha
    have _ : Nontrivial {S : Finset V // S.card = k} := ⟨⟨⟨A, hA⟩, ⟨B, hB⟩, hAB⟩⟩
    exact Fintype.one_lt_card
  exact (isVertexTransitive_kneserGraph k).one_div_two_mul_diam_le_vertexExpansion
    (connected_kneserGraph hk hn) hcard

end KneserDiameter

end SimpleGraph
