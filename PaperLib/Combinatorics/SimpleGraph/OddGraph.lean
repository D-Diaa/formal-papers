module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Finset.SymmDiff

/-!
# Odd Graphs and Bipartite Odd Graphs

Reusable graph theory on canonical Mathlib and `PaperLib` `SimpleGraph` carriers for the odd
graphs $O_k = KG(2k + 1, k)$ and the bipartite odd graphs (revolving-door / middle-levels graphs)
$B_k$ on $k$- and $(k + 1)$-subsets of a $(2k + 1)$-element set:

1. **Odd graphs (`oddGraph`)**: `SimpleGraph.oddGraph k` defined as
   `kneserGraph (Fin (2 * k + 1)) k`, definitional and `@[simp, grind =]` adjacency APIs,
   disjointness characterization for `1 ≤ k`, canonical isomorphism `oddGraphIsoKneserGraph`
   with `kneserGraph V k` for any `V` of cardinality `2 * k + 1`, boundary identifications
   (`oddGraph_zero`, `oddGraphOneIsoTop`, `oddGraph_one_iso_top`), vertex count,
   `(k + 1)`-regularity for `1 ≤ k`, independence number, and clique number.
2. **Bipartite odd graphs (`bipartiteOddGraphOn`, `bipartiteOddGraph`)**:
   `SimpleGraph.bipartiteOddGraphOn V k` on `{s : Finset V // s.card = k ∨ s.card = k + 1}` with
   containment adjacency `s.1 ⊂ t.1 ∨ t.1 ⊂ s.1`, symmetric-difference characterization
   `(symmDiff s.1 t.1).card = 1`, functorial isomorphism `bipartiteOddGraphOnIso`, and the
   canonical specialization `SimpleGraph.bipartiteOddGraph k`.
3. **Bipartite double cover isomorphism, bipartiteness, and regularity**: explicit graph
   isomorphism `bipartiteOddGraphOnIsoDoubleCover` (and `bipartiteOddGraphIsoDoubleCover`) with
   `(kneserGraph V k).bipartiteDoubleCover` (resp. `(oddGraph k).bipartiteDoubleCover`) for
   `1 ≤ k`, bipartiteness `isBipartite_bipartiteOddGraphOn` for all `V` and `k`, vertex count
   `2 * (2 * k + 1).choose k`, and `(k + 1)`-regularity `isRegularOfDegree_bipartiteOddGraphOn`
   for all `k : ℕ` (including `k = 0`).
4. **Concrete witnesses and `k = 0` boundary checks**: `oddGraphOneIsoTop`,
   `oddGraph_one_iso_top`, `oddGraph_two_eq_petersen`, `oddGraph_two_card` (`10` vertices,
   `3`-regular), `bipartiteOddGraph_zero_card` (`2` vertices, `1`-regular),
   `bipartiteOddGraph_two_card` (`20` vertices, `3`-regular), `not_isRegularOfDegree_oddGraph_zero`,
   and `not_nonempty_bipartiteOddGraph_zero_iso_doubleCover`.

## Main declarations

- **Odd graphs**: `SimpleGraph.oddGraph`, `SimpleGraph.oddGraph_def`,
  `SimpleGraph.oddGraph_eq_kneserGraph`, `SimpleGraph.oddGraph_adj`,
  `SimpleGraph.oddGraph_adj_iff_disjoint`, `SimpleGraph.instDecidableRelOddGraphAdj`,
  `SimpleGraph.oddGraphIsoKneserGraph`, `SimpleGraph.oddGraph_zero`,
  `SimpleGraph.oddGraphOneIsoTop`, `SimpleGraph.oddGraph_one_iso_top`,
  `SimpleGraph.card_oddGraph_verts`, `SimpleGraph.isRegularOfDegree_oddGraph`,
  `SimpleGraph.indepNum_oddGraph`, `SimpleGraph.cliqueNum_oddGraph`.
- **Bipartite odd graphs**: `SimpleGraph.bipartiteOddGraphOn`,
  `SimpleGraph.bipartiteOddGraphOn_def`, `SimpleGraph.bipartiteOddGraphOn_adj`,
  `SimpleGraph.instDecidableRelBipartiteOddGraphOnAdj`,
  `SimpleGraph.bipartiteOddGraphOn_adj_of_card_eq`,
  `SimpleGraph.bipartiteOddGraphOn_adj_iff_card_symmDiff`, `SimpleGraph.bipartiteOddGraphOnIso`,
  `SimpleGraph.bipartiteOddGraph`, `SimpleGraph.bipartiteOddGraph_def`,
  `SimpleGraph.bipartiteOddGraph_eq_bipartiteOddGraphOn`, `SimpleGraph.bipartiteOddGraph_adj`,
  `SimpleGraph.instDecidableRelBipartiteOddGraphAdj`,
  `SimpleGraph.bipartiteOddGraphIsoBipartiteOddGraphOn`.
- **Double cover & invariants**: `SimpleGraph.bipartiteOddGraphOnIsoDoubleCover`,
  `SimpleGraph.bipartiteOddGraphIsoDoubleCover`, `SimpleGraph.isBipartiteWith_bipartiteOddGraphOn`,
  `SimpleGraph.isBipartite_bipartiteOddGraphOn`, `SimpleGraph.isBipartite_bipartiteOddGraph`,
  `SimpleGraph.isRegularOfDegree_bipartiteOddGraphOn`,
  `SimpleGraph.isRegularOfDegree_bipartiteOddGraph`,
  `SimpleGraph.card_bipartiteOddGraphOn_verts_eq_add`,
  `SimpleGraph.card_bipartiteOddGraphOn_verts`, `SimpleGraph.card_bipartiteOddGraph_verts`.
- **Witnesses**: `SimpleGraph.oddGraph_two_eq_petersen`, `SimpleGraph.oddGraph_two_card`,
  `SimpleGraph.bipartiteOddGraph_zero_card`, `SimpleGraph.bipartiteOddGraph_two_card`,
  `SimpleGraph.not_isRegularOfDegree_oddGraph_zero`,
  `SimpleGraph.not_nonempty_bipartiteOddGraph_zero_iso_doubleCover`.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Odd Graphs -/

section OddGraph

/-- The **odd graph** `O_k = KG(2k + 1, k)` on `k`-element subsets of `Fin (2 * k + 1)`: two
distinct `k`-subsets are adjacent iff they are disjoint. -/
def oddGraph (k : ℕ) : SimpleGraph {s : Finset (Fin (2 * k + 1)) // s.card = k} :=
  kneserGraph (Fin (2 * k + 1)) k

/-- Definitional unfolding of `SimpleGraph.oddGraph` adjacency. -/
theorem oddGraph_def (k : ℕ) :
    (oddGraph k).Adj = fun s t ↦ s ≠ t ∧ Disjoint s.1 t.1 := rfl

/-- `oddGraph k` equals `kneserGraph (Fin (2 * k + 1)) k`. -/
theorem oddGraph_eq_kneserGraph (k : ℕ) :
    oddGraph k = kneserGraph (Fin (2 * k + 1)) k := rfl

@[simp, grind =] theorem oddGraph_adj (k : ℕ)
    (s t : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (oddGraph k).Adj s t ↔ s ≠ t ∧ Disjoint s.1 t.1 := Iff.rfl

/-- For `1 ≤ k`, adjacency in `oddGraph k` is equivalent to disjointness of subsets. -/
theorem oddGraph_adj_iff_disjoint {k : ℕ} (hk : 1 ≤ k)
    (s t : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (oddGraph k).Adj s t ↔ Disjoint s.1 t.1 :=
  kneserGraph_adj_iff_disjoint hk s t

/-- Decidable adjacency for `SimpleGraph.oddGraph`. -/
instance instDecidableRelOddGraphAdj (k : ℕ) : DecidableRel (oddGraph k).Adj :=
  instDecidableRelKneserGraphAdj k

/-- Canonical isomorphism `oddGraph k ≃g kneserGraph V k` whenever `Fintype.card V = 2 * k + 1`. -/
noncomputable def oddGraphIsoKneserGraph {V : Type*} [Fintype V] {k : ℕ}
    (hcard : Fintype.card V = 2 * k + 1) : oddGraph k ≃g kneserGraph V k :=
  kneserGraphIso (Fintype.equivFinOfCardEq hcard).symm k

@[simp] theorem oddGraphIsoKneserGraph_apply_val {V : Type*} [Fintype V] {k : ℕ}
    (hcard : Fintype.card V = 2 * k + 1)
    (s : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (oddGraphIsoKneserGraph hcard s).1 =
      s.1.map (Fintype.equivFinOfCardEq hcard).symm.toEmbedding := rfl

@[simp] theorem oddGraphIsoKneserGraph_symm_apply_val {V : Type*} [Fintype V] {k : ℕ}
    (hcard : Fintype.card V = 2 * k + 1) (t : {t : Finset V // t.card = k}) :
    ((oddGraphIsoKneserGraph hcard).symm t).1 =
      t.1.map (Fintype.equivFinOfCardEq hcard).toEmbedding := rfl

/-- The odd graph `O_0 = KG(1, 0)` is edgeless (`{∅}` is a subsingleton). -/
@[simp, grind =] theorem oddGraph_zero : oddGraph 0 = ⊥ :=
  kneserGraph_zero (Fin 1)

/-- Canonical isomorphism `O_1 ≃g K_3` between `oddGraph 1` and `⊤ : SimpleGraph (Fin 3)`. -/
noncomputable def oddGraphOneIsoTop : oddGraph 1 ≃g (⊤ : SimpleGraph (Fin 3)) :=
  kneserGraphOneIsoTop (Fin 3)

@[simp] theorem oddGraphOneIsoTop_symm_apply (v : Fin 3) :
    oddGraphOneIsoTop.symm v = ⟨{v}, Finset.card_singleton v⟩ := rfl

@[simp] theorem oddGraphOneIsoTop_apply_singleton (v : Fin 3) :
    oddGraphOneIsoTop ⟨{v}, Finset.card_singleton v⟩ = v :=
  oddGraphOneIsoTop.apply_symm_apply v

/-- The odd graph `O_1` is isomorphic to the complete graph `K_3`. -/
theorem oddGraph_one_iso_top : Nonempty (oddGraph 1 ≃g (⊤ : SimpleGraph (Fin 3))) :=
  ⟨oddGraphOneIsoTop⟩

/-- The number of vertices of `oddGraph k` is `(2 * k + 1).choose k`. -/
theorem card_oddGraph_verts (k : ℕ) :
    Fintype.card {s : Finset (Fin (2 * k + 1)) // s.card = k} = (2 * k + 1).choose k := by
  rw [card_finset_card_eq, Fintype.card_fin]

/-- For `1 ≤ k`, `oddGraph k` has independence number `(2 * k).choose (k - 1)`. -/
theorem indepNum_oddGraph {k : ℕ} (hk : 1 ≤ k) :
    (oddGraph k).indepNum = (2 * k).choose (k - 1) := by
  rw [oddGraph_eq_kneserGraph, indepNum_kneserGraph hk (by rw [Fintype.card_fin]; omega),
    Fintype.card_fin]
  simp

/-- For `2 ≤ k`, `oddGraph k` has clique number `2` (for `k = 1`, `O_1 ≃g K_3` has clique number
`3`). -/
theorem cliqueNum_oddGraph {k : ℕ} (hk : 2 ≤ k) : (oddGraph k).cliqueNum = 2 := by
  rw [oddGraph_eq_kneserGraph, cliqueNum_kneserGraph (by omega), Fintype.card_fin]
  have h1 : 2 * k + 1 = 1 + 2 * k := by omega
  rw [h1, Nat.add_mul_div_right 1 2 (by omega : 0 < k), Nat.div_eq_of_lt (by omega), zero_add]

end OddGraph

/-! ### 2. Bipartite Odd Graphs -/

section BipartiteOddGraph

variable {V W U : Type*}

/-- The **bipartite odd graph** (middle-levels / revolving-door graph) on a vertex type `V` with
parameter `k`: vertices are `k`- and `(k + 1)`-element subsets of `V`, and two subsets are adjacent
iff one is strictly contained in the other. Requires no `[DecidableEq V]`. -/
def bipartiteOddGraphOn (V : Type*) (k : ℕ) :
    SimpleGraph {s : Finset V // s.card = k ∨ s.card = k + 1} where
  Adj s t := s.1 ⊂ t.1 ∨ t.1 ⊂ s.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun s h ↦ by rcases h with h | h <;> exact lt_irrefl s.1 h⟩

/-- Definitional unfolding of `SimpleGraph.bipartiteOddGraphOn` adjacency. -/
theorem bipartiteOddGraphOn_def (V : Type*) (k : ℕ) :
    (bipartiteOddGraphOn V k).Adj = fun s t ↦ s.1 ⊂ t.1 ∨ t.1 ⊂ s.1 := rfl

@[simp, grind =] theorem bipartiteOddGraphOn_adj (k : ℕ)
    (s t : {s : Finset V // s.card = k ∨ s.card = k + 1}) :
    (bipartiteOddGraphOn V k).Adj s t ↔ s.1 ⊂ t.1 ∨ t.1 ⊂ s.1 := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.bipartiteOddGraphOn` when `[DecidableEq V]`. -/
instance instDecidableRelBipartiteOddGraphOnAdj [DecidableEq V] (k : ℕ) :
    DecidableRel (bipartiteOddGraphOn V k).Adj :=
  fun s t ↦ inferInstanceAs (Decidable (s.1 ⊂ t.1 ∨ t.1 ⊂ s.1))

/-- Between a `k`-subset `s` and a `(k + 1)`-subset `t`, adjacency in `bipartiteOddGraphOn V k` is
equivalent to `s.1 ⊆ t.1`. -/
theorem bipartiteOddGraphOn_adj_of_card_eq {k : ℕ}
    {s t : {s : Finset V // s.card = k ∨ s.card = k + 1}}
    (hs : s.1.card = k) (ht : t.1.card = k + 1) :
    (bipartiteOddGraphOn V k).Adj s t ↔ s.1 ⊆ t.1 := by
  rw [bipartiteOddGraphOn_adj]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (Finset.ssubset_iff_subset_ne.mpr
    ⟨h, fun heq ↦ by rw [heq, ht] at hs; omega⟩)⟩
  rcases h with h | h
  · exact h.subset
  · exfalso; have hlt := Finset.card_lt_card h; omega

/-- Two vertices of `bipartiteOddGraphOn V k` are adjacent iff their symmetric difference has
cardinality `1`. -/
theorem bipartiteOddGraphOn_adj_iff_card_symmDiff [DecidableEq V] (k : ℕ)
    (s t : {s : Finset V // s.card = k ∨ s.card = k + 1}) :
    (bipartiteOddGraphOn V k).Adj s t ↔ (symmDiff s.1 t.1).card = 1 := by
  have hdisj : Disjoint (s.1 \ t.1) (t.1 \ s.1) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have hsd : (symmDiff s.1 t.1).card = (s.1 \ t.1).card + (t.1 \ s.1).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  have hs_id : (s.1 \ t.1).card + (s.1 ∩ t.1).card = s.1.card :=
    Finset.card_sdiff_add_card_inter s.1 t.1
  have ht_id : (t.1 \ s.1).card + (s.1 ∩ t.1).card = t.1.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter t.1 s.1
  have hs_card : s.1.card = k ∨ s.1.card = k + 1 := s.2
  have ht_card : t.1.card = k ∨ t.1.card = k + 1 := t.2
  rw [bipartiteOddGraphOn_adj, hsd]
  constructor
  · rintro (h | h)
    · have hempty : s.1 \ t.1 = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr h.subset
      have hinter : s.1 ∩ t.1 = s.1 := Finset.inter_eq_left.mpr h.subset
      have hlt := Finset.card_lt_card h
      rw [hempty, Finset.card_empty] at hs_id ⊢
      rw [hinter] at ht_id
      omega
    · have hempty : t.1 \ s.1 = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr h.subset
      have hinter : s.1 ∩ t.1 = t.1 := Finset.inter_eq_right.mpr h.subset
      have hlt := Finset.card_lt_card h
      rw [hempty, Finset.card_empty] at ht_id ⊢
      rw [hinter] at hs_id
      omega
  · intro h1
    have hcases : ((s.1 \ t.1).card = 0 ∧ (t.1 \ s.1).card = 1) ∨
        ((s.1 \ t.1).card = 1 ∧ (t.1 \ s.1).card = 0) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      have hsub : s.1 ⊆ t.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp ha)
      have hne : s.1 ≠ t.1 := fun heq ↦ by
        have hc : s.1.card = t.1.card := congrArg Finset.card heq
        omega
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    · right
      have hsub : t.1 ⊆ s.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hb)
      have hne : t.1 ≠ s.1 := fun heq ↦ by
        have hc : t.1.card = s.1.card := congrArg Finset.card heq
        omega
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩

/-- Functorial graph isomorphism `bipartiteOddGraphOn V k ≃g bipartiteOddGraphOn W k` induced by
`e : V ≃ W`. -/
def bipartiteOddGraphOnIso (e : V ≃ W) (k : ℕ) :
    bipartiteOddGraphOn V k ≃g bipartiteOddGraphOn W k where
  toFun s := ⟨s.1.map e.toEmbedding, by simp [s.2]⟩
  invFun t := ⟨t.1.map e.symm.toEmbedding, by simp [t.2]⟩
  left_inv _ := by ext x; simp
  right_inv _ := by ext y; simp
  map_rel_iff' {s t} := by
    change s.1.map e.toEmbedding ⊂ t.1.map e.toEmbedding ∨
        t.1.map e.toEmbedding ⊂ s.1.map e.toEmbedding ↔ s.1 ⊂ t.1 ∨ t.1 ⊂ s.1
    simp [lt_iff_le_and_ne, Finset.map_inj]

@[simp, grind =] theorem bipartiteOddGraphOnIso_apply_val (e : V ≃ W) (k : ℕ)
    (s : {s : Finset V // s.card = k ∨ s.card = k + 1}) :
    (bipartiteOddGraphOnIso e k s).1 = s.1.map e.toEmbedding := rfl

@[simp, grind =] theorem bipartiteOddGraphOnIso_symm_apply_val (e : V ≃ W) (k : ℕ)
    (t : {t : Finset W // t.card = k ∨ t.card = k + 1}) :
    ((bipartiteOddGraphOnIso e k).symm t).1 = t.1.map e.symm.toEmbedding := rfl

theorem bipartiteOddGraphOnIso_refl (V : Type*) (k : ℕ) :
    bipartiteOddGraphOnIso (Equiv.refl V) k = Iso.refl := by ext s; simp

theorem bipartiteOddGraphOnIso_trans (e₁ : V ≃ W) (e₂ : W ≃ U) (k : ℕ) :
    bipartiteOddGraphOnIso (e₁.trans e₂) k =
      (bipartiteOddGraphOnIso e₁ k).trans (bipartiteOddGraphOnIso e₂ k) := by
  ext s x
  simp only [bipartiteOddGraphOnIso_apply_val, RelIso.trans_apply, Finset.mem_map,
    Equiv.coe_toEmbedding, Equiv.trans_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨e₁ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- The canonical **bipartite odd graph** `B_k` on `k`- and `(k + 1)`-subsets of
`Fin (2 * k + 1)`. -/
def bipartiteOddGraph (k : ℕ) :
    SimpleGraph {s : Finset (Fin (2 * k + 1)) // s.card = k ∨ s.card = k + 1} :=
  bipartiteOddGraphOn (Fin (2 * k + 1)) k

/-- Definitional unfolding of `SimpleGraph.bipartiteOddGraph` adjacency. -/
theorem bipartiteOddGraph_def (k : ℕ) :
    (bipartiteOddGraph k).Adj = fun s t ↦ s.1 ⊂ t.1 ∨ t.1 ⊂ s.1 := rfl

/-- `bipartiteOddGraph k` equals `bipartiteOddGraphOn (Fin (2 * k + 1)) k`. -/
theorem bipartiteOddGraph_eq_bipartiteOddGraphOn (k : ℕ) :
    bipartiteOddGraph k = bipartiteOddGraphOn (Fin (2 * k + 1)) k := rfl

@[simp, grind =] theorem bipartiteOddGraph_adj (k : ℕ)
    (s t : {s : Finset (Fin (2 * k + 1)) // s.card = k ∨ s.card = k + 1}) :
    (bipartiteOddGraph k).Adj s t ↔ s.1 ⊂ t.1 ∨ t.1 ⊂ s.1 := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.bipartiteOddGraph`. -/
instance instDecidableRelBipartiteOddGraphAdj (k : ℕ) :
    DecidableRel (bipartiteOddGraph k).Adj :=
  instDecidableRelBipartiteOddGraphOnAdj k

/-- Canonical isomorphism `bipartiteOddGraph k ≃g bipartiteOddGraphOn V k` whenever
`Fintype.card V = 2 * k + 1`. -/
noncomputable def bipartiteOddGraphIsoBipartiteOddGraphOn [Fintype V] {k : ℕ}
    (hcard : Fintype.card V = 2 * k + 1) :
    bipartiteOddGraph k ≃g bipartiteOddGraphOn V k :=
  bipartiteOddGraphOnIso (Fintype.equivFinOfCardEq hcard).symm k

end BipartiteOddGraph

/-! ### 3. Double Cover Isomorphism, Bipartiteness, Regularity, and Cardinality -/

section DoubleCoverAndRegularity

variable {V : Type*}

/-- For `1 ≤ k` and `Fintype.card V = 2 * k + 1`, the bipartite odd graph `bipartiteOddGraphOn V k`
is canonically isomorphic to `(kneserGraph V k).bipartiteDoubleCover`, sending `k`-subsets `s`
to `.inl s` and `(k + 1)`-subsets `s` to `.inr sᶜ`. -/
def bipartiteOddGraphOnIsoDoubleCover [Fintype V] [DecidableEq V] {k : ℕ}
    (hcard : Fintype.card V = 2 * k + 1) (hk : 1 ≤ k) :
    bipartiteOddGraphOn V k ≃g (kneserGraph V k).bipartiteDoubleCover where
  toFun s :=
    if hs : s.1.card = k then Sum.inl ⟨s.1, hs⟩
    else Sum.inr ⟨s.1ᶜ, by
      have hc := Finset.card_add_card_compl s.1
      have hs' := s.2.resolve_left hs
      omega⟩
  invFun
    | .inl u => ⟨u.1, Or.inl u.2⟩
    | .inr v => ⟨v.1ᶜ, Or.inr (by
        have hc := Finset.card_add_card_compl v.1
        have hv := v.2
        omega)⟩
  left_inv s := by
    dsimp only
    split_ifs with hs
    · rfl
    · exact Subtype.ext (compl_compl s.1)
  right_inv
    | .inl u => by simp [u.2]
    | .inr v => by
      have hc := Finset.card_add_card_compl v.1
      have hv := v.2
      have hne : (v.1ᶜ).card ≠ k := by omega
      simp [hne]
  map_rel_iff' {s t} := by
    dsimp only [Equiv.coe_fn_mk]
    split_ifs with hs ht ht
    · simp only [bipartiteDoubleCover, false_iff, bipartiteOddGraphOn_adj]
      rintro (h | h) <;> have hlt := Finset.card_lt_card h <;> omega
    · have ht' : t.1.card = k + 1 := t.2.resolve_left ht
      rw [bipartiteOddGraphOn_adj_of_card_eq hs ht']
      simp only [bipartiteDoubleCover]
      rw [kneserGraph_adj_iff_disjoint hk]
      exact ⟨fun h x hx ↦ by_contra fun hnt ↦
          Finset.disjoint_left.mp h hx (Finset.mem_compl.mpr hnt),
        fun h ↦ Finset.disjoint_left.mpr fun x hx hxc ↦
          Finset.mem_compl.mp hxc (h hx)⟩
    · have hs' : s.1.card = k + 1 := s.2.resolve_left hs
      rw [(bipartiteOddGraphOn V k).adj_comm, bipartiteOddGraphOn_adj_of_card_eq ht hs']
      simp only [bipartiteDoubleCover]
      rw [kneserGraph_adj_iff_disjoint hk, disjoint_comm]
      exact ⟨fun h x hx ↦ by_contra fun hns ↦
          Finset.disjoint_left.mp h hx (Finset.mem_compl.mpr hns),
        fun h ↦ Finset.disjoint_left.mpr fun x hx hxc ↦
          Finset.mem_compl.mp hxc (h hx)⟩
    · have hs' : s.1.card = k + 1 := s.2.resolve_left hs
      have ht' : t.1.card = k + 1 := t.2.resolve_left ht
      simp only [bipartiteDoubleCover, false_iff, bipartiteOddGraphOn_adj]
      rintro (h | h) <;> have hlt := Finset.card_lt_card h <;> omega

@[simp] theorem bipartiteOddGraphOnIsoDoubleCover_apply_of_card_eq [Fintype V] [DecidableEq V]
    {k : ℕ} (hcard : Fintype.card V = 2 * k + 1) (hk : 1 ≤ k)
    (s : {s : Finset V // s.card = k ∨ s.card = k + 1}) (hs : s.1.card = k) :
    bipartiteOddGraphOnIsoDoubleCover hcard hk s = Sum.inl ⟨s.1, hs⟩ := by
  simp only [bipartiteOddGraphOnIsoDoubleCover, RelIso.coe_fn_mk, Equiv.coe_fn_mk, hs, ↓reduceDIte]

@[simp] theorem bipartiteOddGraphOnIsoDoubleCover_apply_of_card_eq_succ [Fintype V]
    [DecidableEq V] {k : ℕ} (hcard : Fintype.card V = 2 * k + 1) (hk : 1 ≤ k)
    (s : {s : Finset V // s.card = k ∨ s.card = k + 1}) (hs : s.1.card = k + 1) :
    bipartiteOddGraphOnIsoDoubleCover hcard hk s =
      Sum.inr ⟨s.1ᶜ, by have hc := Finset.card_add_card_compl s.1; omega⟩ := by
  have hne : s.1.card ≠ k := by omega
  simp only [bipartiteOddGraphOnIsoDoubleCover, RelIso.coe_fn_mk, Equiv.coe_fn_mk, hne, ↓reduceDIte]

@[simp] theorem bipartiteOddGraphOnIsoDoubleCover_symm_apply_inl [Fintype V] [DecidableEq V]
    {k : ℕ} (hcard : Fintype.card V = 2 * k + 1) (hk : 1 ≤ k)
    (u : {s : Finset V // s.card = k}) :
    (bipartiteOddGraphOnIsoDoubleCover hcard hk).symm (Sum.inl u) = ⟨u.1, Or.inl u.2⟩ := by
  apply (bipartiteOddGraphOnIsoDoubleCover hcard hk).injective
  rw [RelIso.apply_symm_apply, bipartiteOddGraphOnIsoDoubleCover_apply_of_card_eq]

@[simp] theorem bipartiteOddGraphOnIsoDoubleCover_symm_apply_inr [Fintype V] [DecidableEq V]
    {k : ℕ} (hcard : Fintype.card V = 2 * k + 1) (hk : 1 ≤ k)
    (v : {s : Finset V // s.card = k}) :
    (bipartiteOddGraphOnIsoDoubleCover hcard hk).symm (Sum.inr v) =
      ⟨v.1ᶜ, Or.inr (by have hc := Finset.card_add_card_compl v.1; omega)⟩ := by
  have hc : (v.1ᶜ).card = k + 1 := by
    have h := Finset.card_add_card_compl v.1
    omega
  apply (bipartiteOddGraphOnIsoDoubleCover hcard hk).injective
  rw [RelIso.apply_symm_apply,
    bipartiteOddGraphOnIsoDoubleCover_apply_of_card_eq_succ hcard hk _ hc]
  simp

/-- For `1 ≤ k`, the bipartite odd graph `bipartiteOddGraph k` is canonically isomorphic to the
bipartite double cover `(oddGraph k).bipartiteDoubleCover`. -/
def bipartiteOddGraphIsoDoubleCover {k : ℕ} (hk : 1 ≤ k) :
    bipartiteOddGraph k ≃g (oddGraph k).bipartiteDoubleCover :=
  bipartiteOddGraphOnIsoDoubleCover (Fintype.card_fin (2 * k + 1)) hk

@[simp] theorem bipartiteOddGraphIsoDoubleCover_apply_of_card_eq {k : ℕ} (hk : 1 ≤ k)
    (s : {s : Finset (Fin (2 * k + 1)) // s.card = k ∨ s.card = k + 1}) (hs : s.1.card = k) :
    bipartiteOddGraphIsoDoubleCover hk s = Sum.inl ⟨s.1, hs⟩ :=
  bipartiteOddGraphOnIsoDoubleCover_apply_of_card_eq (Fintype.card_fin (2 * k + 1)) hk s hs

@[simp] theorem bipartiteOddGraphIsoDoubleCover_apply_of_card_eq_succ {k : ℕ} (hk : 1 ≤ k)
    (s : {s : Finset (Fin (2 * k + 1)) // s.card = k ∨ s.card = k + 1})
    (hs : s.1.card = k + 1) :
    bipartiteOddGraphIsoDoubleCover hk s =
      Sum.inr ⟨s.1ᶜ, by
        have hc : s.1.card + (s.1ᶜ).card = 2 * k + 1 := by simp
        omega⟩ :=
  bipartiteOddGraphOnIsoDoubleCover_apply_of_card_eq_succ (Fintype.card_fin (2 * k + 1)) hk s hs

@[simp] theorem bipartiteOddGraphIsoDoubleCover_symm_apply_inl {k : ℕ} (hk : 1 ≤ k)
    (u : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (bipartiteOddGraphIsoDoubleCover hk).symm (Sum.inl u) = ⟨u.1, Or.inl u.2⟩ :=
  bipartiteOddGraphOnIsoDoubleCover_symm_apply_inl (Fintype.card_fin (2 * k + 1)) hk u

@[simp] theorem bipartiteOddGraphIsoDoubleCover_symm_apply_inr {k : ℕ} (hk : 1 ≤ k)
    (v : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (bipartiteOddGraphIsoDoubleCover hk).symm (Sum.inr v) =
      ⟨v.1ᶜ, Or.inr (by
        have hc : v.1.card + (v.1ᶜ).card = 2 * k + 1 := by simp
        omega)⟩ :=
  bipartiteOddGraphOnIsoDoubleCover_symm_apply_inr (Fintype.card_fin (2 * k + 1)) hk v

/-- The canonical bipartition of `bipartiteOddGraphOn V k` into `k`-subsets and `(k + 1)`-subsets.
-/
theorem isBipartiteWith_bipartiteOddGraphOn (V : Type*) (k : ℕ) :
    (bipartiteOddGraphOn V k).IsBipartiteWith {s | s.1.card = k} {s | s.1.card = k + 1} where
  disjoint := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    change _ = k at h₁; change _ = k + 1 at h₂; omega
  mem_of_adj {s t} hadj := by
    rcases hadj with h | h <;> have hlt := Finset.card_lt_card h
    · left; refine ⟨?_, ?_⟩ <;> [rcases s.2 with h' | h'; rcases t.2 with h' | h'] <;> omega
    · right; refine ⟨?_, ?_⟩ <;> [rcases s.2 with h' | h'; rcases t.2 with h' | h'] <;> omega

/-- Every bipartite odd graph `bipartiteOddGraphOn V k` is bipartite. -/
theorem isBipartite_bipartiteOddGraphOn (V : Type*) (k : ℕ) :
    (bipartiteOddGraphOn V k).IsBipartite :=
  (isBipartiteWith_bipartiteOddGraphOn V k).isBipartite

/-- Every canonical bipartite odd graph `bipartiteOddGraph k` is bipartite. -/
theorem isBipartite_bipartiteOddGraph (k : ℕ) :
    (bipartiteOddGraph k).IsBipartite :=
  isBipartite_bipartiteOddGraphOn (Fin (2 * k + 1)) k

/-- For `1 ≤ k`, the odd graph `oddGraph k` is `(k + 1)`-regular. -/
theorem isRegularOfDegree_oddGraph {k : ℕ} (hk : 1 ≤ k) :
    (oddGraph k).IsRegularOfDegree (k + 1) := by
  intro s
  rw [← card_neighborSet_eq_degree]
  have heq : (oddGraph k).neighborSet s ≃ (s.1ᶜ).powersetCard k :=
    { toFun := fun t ↦ ⟨t.1.1, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_compl_iff_disjoint_left.mpr ((oddGraph_adj_iff_disjoint hk s t.1).mp t.2),
          t.1.2⟩⟩
      invFun := fun u ↦
        let hu := Finset.mem_powersetCard.mp u.2
        ⟨⟨u.1, hu.2⟩, (oddGraph_adj_iff_disjoint hk s ⟨u.1, hu.2⟩).mpr
          (Finset.subset_compl_iff_disjoint_left.mp hu.1)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hc0 : s.1.card + (s.1ᶜ).card = 2 * k + 1 := by simp
  have hs2 : s.1.card = k := s.2
  have hc : (s.1ᶜ).card = k + 1 := by omega
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, hc,
    Nat.choose_succ_self_right]

private noncomputable def neighborEquivComplOfCardEq [Fintype V] [DecidableEq V] {k : ℕ}
    {s : {s : Finset V // s.card = k ∨ s.card = k + 1}} (hs : s.1.card = k) :
    (bipartiteOddGraphOn V k).neighborSet s ≃ ↥(s.1ᶜ) where
  toFun t :=
    have hss : s.1 ⊂ t.1.1 := by
      rcases t.2 with h | h
      · exact h
      · exfalso; have hlt := Finset.card_lt_card h; rcases t.1.2 with ht | ht <;> omega
    let hex := Finset.exists_of_ssubset hss
    ⟨hex.choose, Finset.mem_compl.mpr hex.choose_spec.2⟩
  invFun x :=
    have hnot : x.1 ∉ s.1 := Finset.mem_compl.mp x.2
    have hcard_ins : (insert x.1 s.1).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hs]
    ⟨⟨insert x.1 s.1, Or.inr hcard_ins⟩,
      (bipartiteOddGraphOn_adj_of_card_eq hs hcard_ins).mpr (Finset.subset_insert _ _)⟩
  left_inv t := by
    have hss : s.1 ⊂ t.1.1 := by
      rcases t.2 with h | h
      · exact h
      · exfalso; have hlt := Finset.card_lt_card h; rcases t.1.2 with ht | ht <;> omega
    have hspec := (Finset.exists_of_ssubset hss).choose_spec
    have hsub : insert (Finset.exists_of_ssubset hss).choose s.1 ⊆ t.1.1 :=
      Finset.insert_subset_iff.mpr ⟨hspec.1, hss.subset⟩
    have hle : t.1.1.card ≤ (insert (Finset.exists_of_ssubset hss).choose s.1).card := by
      rw [Finset.card_insert_of_notMem hspec.2, hs]
      rcases t.1.2 with ht | ht
      · exfalso; have hlt := Finset.card_lt_card hss; omega
      · omega
    exact Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hle))
  right_inv x := by
    have hnot : x.1 ∉ s.1 := Finset.mem_compl.mp x.2
    have hcard_ins : (insert x.1 s.1).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hs]
    have hss : s.1 ⊂ insert x.1 s.1 :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_insert _ _, fun heq ↦ by rw [← heq] at hcard_ins; omega⟩
    have hspec := (Finset.exists_of_ssubset hss).choose_spec
    rcases Finset.mem_insert.mp hspec.1 with heq | hmem
    · exact Subtype.ext heq
    · exact absurd hmem hspec.2

private noncomputable def neighborEquivSelfOfCardEqSucc [DecidableEq V] {k : ℕ}
    {s : {s : Finset V // s.card = k ∨ s.card = k + 1}} (hs : s.1.card = k + 1) :
    (bipartiteOddGraphOn V k).neighborSet s ≃ ↥(s.1) where
  toFun t :=
    have hss : t.1.1 ⊂ s.1 := by
      rcases t.2 with h | h
      · exfalso; have hlt := Finset.card_lt_card h; rcases t.1.2 with ht | ht <;> omega
      · exact h
    let hex := Finset.exists_of_ssubset hss
    ⟨hex.choose, hex.choose_spec.1⟩
  invFun x :=
    have hcard_er : (s.1.erase x.1).card = k := by
      rw [Finset.card_erase_of_mem x.2, hs]; omega
    ⟨⟨s.1.erase x.1, Or.inl hcard_er⟩,
      Or.inr (Finset.erase_ssubset x.2)⟩
  left_inv t := by
    have hss : t.1.1 ⊂ s.1 := by
      rcases t.2 with h | h
      · exfalso; have hlt := Finset.card_lt_card h; rcases t.1.2 with ht | ht <;> omega
      · exact h
    have hspec := (Finset.exists_of_ssubset hss).choose_spec
    have hsub : t.1.1 ⊆ s.1.erase (Finset.exists_of_ssubset hss).choose :=
      Finset.subset_erase.mpr ⟨hss.subset, hspec.2⟩
    have hle : (s.1.erase (Finset.exists_of_ssubset hss).choose).card ≤ t.1.1.card := by
      rw [Finset.card_erase_of_mem hspec.1, hs]
      rcases t.1.2 with ht | ht
      · omega
      · exfalso; have hlt := Finset.card_lt_card hss; omega
    exact Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hle).symm)
  right_inv x := by
    have hcard_er : (s.1.erase x.1).card = k := by
      rw [Finset.card_erase_of_mem x.2, hs]; omega
    have hss : s.1.erase x.1 ⊂ s.1 :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.erase_subset _ _, fun heq ↦ by rw [heq] at hcard_er; omega⟩
    have hspec := (Finset.exists_of_ssubset hss).choose_spec
    by_contra hne
    have hne' : (Finset.exists_of_ssubset hss).choose ≠ x.1 := fun h ↦ hne (Subtype.ext h)
    exact hspec.2 (Finset.mem_erase.mpr ⟨hne', hspec.1⟩)

/-- Whenever `Fintype.card V = 2 * k + 1`, the bipartite odd graph `bipartiteOddGraphOn V k` is
`(k + 1)`-regular for every `k : ℕ` (including `k = 0`). -/
theorem isRegularOfDegree_bipartiteOddGraphOn [Fintype V] [DecidableEq V] {k : ℕ}
    (hcard : Fintype.card V = 2 * k + 1) :
    (bipartiteOddGraphOn V k).IsRegularOfDegree (k + 1) := by
  intro s
  rw [← card_neighborSet_eq_degree]
  rcases s.2 with hs | hs
  · rw [Fintype.card_congr (neighborEquivComplOfCardEq hs), Fintype.card_coe]
    have hc := Finset.card_add_card_compl s.1
    omega
  · rw [Fintype.card_congr (neighborEquivSelfOfCardEqSucc hs), Fintype.card_coe, hs]

/-- For every `k : ℕ`, `bipartiteOddGraph k` is `(k + 1)`-regular. -/
theorem isRegularOfDegree_bipartiteOddGraph (k : ℕ) :
    (bipartiteOddGraph k).IsRegularOfDegree (k + 1) :=
  isRegularOfDegree_bipartiteOddGraphOn (Fintype.card_fin (2 * k + 1))

/-- The number of vertices of `bipartiteOddGraphOn V k` is
`(Fintype.card V).choose k + (Fintype.card V).choose (k + 1)`. -/
theorem card_bipartiteOddGraphOn_verts_eq_add [Fintype V] (k : ℕ) :
    Fintype.card {s : Finset V // s.card = k ∨ s.card = k + 1} =
      (Fintype.card V).choose k + (Fintype.card V).choose (k + 1) := by
  classical
  have heq : {s : Finset V // s.card = k ∨ s.card = k + 1} ≃
      {s : Finset V // s.card = k} ⊕ {s : Finset V // s.card = k + 1} :=
    { toFun := fun s ↦ if h : s.1.card = k then .inl ⟨s.1, h⟩ else .inr ⟨s.1, s.2.resolve_left h⟩
      invFun := fun
        | .inl s => ⟨s.1, Or.inl s.2⟩
        | .inr s => ⟨s.1, Or.inr s.2⟩
      left_inv := fun s ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (s | s)
        · simp [s.2]
        · have hne : s.1.card ≠ k := by omega
          simp [hne] }
  rw [Fintype.card_congr heq, Fintype.card_sum, card_finset_card_eq, card_finset_card_eq]

/-- Whenever `Fintype.card V = 2 * k + 1`, `bipartiteOddGraphOn V k` has
`2 * (2 * k + 1).choose k` vertices. -/
theorem card_bipartiteOddGraphOn_verts [Fintype V] {k : ℕ}
    (hcard : Fintype.card V = 2 * k + 1) :
    Fintype.card {s : Finset V // s.card = k ∨ s.card = k + 1} = 2 * (2 * k + 1).choose k := by
  rw [card_bipartiteOddGraphOn_verts_eq_add, hcard]
  have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have h := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rwa [hsub] at h
  rw [hsymm]
  omega

/-- The bipartite odd graph `bipartiteOddGraph k` has `2 * (2 * k + 1).choose k` vertices. -/
theorem card_bipartiteOddGraph_verts (k : ℕ) :
    Fintype.card {s : Finset (Fin (2 * k + 1)) // s.card = k ∨ s.card = k + 1} =
      2 * (2 * k + 1).choose k :=
  card_bipartiteOddGraphOn_verts (Fintype.card_fin (2 * k + 1))

end DoubleCoverAndRegularity

/-! ### 4. Concrete Witnesses and Boundary Sharpness -/

section Witnesses

/-- The odd graph `O_2` is the Petersen graph `KG(5, 2)`. -/
theorem oddGraph_two_eq_petersen : oddGraph 2 = kneserGraph (Fin 5) 2 := rfl

/-- The Petersen graph `O_2` has `10` vertices and is `3`-regular. -/
theorem oddGraph_two_card :
    Fintype.card {s : Finset (Fin (2 * 2 + 1)) // s.card = 2} = 10 ∧
      (oddGraph 2).IsRegularOfDegree 3 :=
  ⟨by rw [card_oddGraph_verts]; decide, isRegularOfDegree_oddGraph (by omega)⟩

/-- At `k = 0`, `bipartiteOddGraph 0` has `2` vertices and is `1`-regular (`K_2`). -/
theorem bipartiteOddGraph_zero_card :
    Fintype.card {s : Finset (Fin (2 * 0 + 1)) // s.card = 0 ∨ s.card = 0 + 1} = 2 ∧
      (bipartiteOddGraph 0).IsRegularOfDegree 1 :=
  ⟨by rw [card_bipartiteOddGraph_verts]; decide, isRegularOfDegree_bipartiteOddGraph 0⟩

/-- The Desargues graph `B_2 = bipartiteOddGraph 2` has `20` vertices and is `3`-regular. -/
theorem bipartiteOddGraph_two_card :
    Fintype.card {s : Finset (Fin (2 * 2 + 1)) // s.card = 2 ∨ s.card = 2 + 1} = 20 ∧
      (bipartiteOddGraph 2).IsRegularOfDegree 3 :=
  ⟨by rw [card_bipartiteOddGraph_verts]; decide, isRegularOfDegree_bipartiteOddGraph 2⟩

/-- Sharpness of `1 ≤ k` in `isRegularOfDegree_oddGraph`: `oddGraph 0` is `0`-regular on its
unique vertex `∅`, hence not `1`-regular. -/
theorem not_isRegularOfDegree_oddGraph_zero : ¬ (oddGraph 0).IsRegularOfDegree 1 := by
  intro hreg
  have hdeg := hreg ⟨∅, Finset.card_empty⟩
  rw [← card_neighborSet_eq_degree] at hdeg
  have hempty : IsEmpty ((oddGraph 0).neighborSet ⟨∅, Finset.card_empty⟩) :=
    ⟨fun ⟨t, hadj⟩ ↦ by rw [oddGraph_zero] at hadj; exact hadj⟩
  rw [Fintype.card_eq_zero] at hdeg
  omega

/-- Sharpness of `1 ≤ k` in `bipartiteOddGraphIsoDoubleCover`: at `k = 0`, `bipartiteOddGraph 0`
has an edge between `∅` and `{0}`, whereas `(oddGraph 0).bipartiteDoubleCover` is edgeless. -/
theorem not_nonempty_bipartiteOddGraph_zero_iso_doubleCover :
    IsEmpty (bipartiteOddGraph 0 ≃g (oddGraph 0).bipartiteDoubleCover) := by
  refine ⟨fun e ↦ ?_⟩
  let s₀ : {s : Finset (Fin (2 * 0 + 1)) // s.card = 0 ∨ s.card = 0 + 1} :=
    ⟨∅, Or.inl Finset.card_empty⟩
  let s₁ : {s : Finset (Fin (2 * 0 + 1)) // s.card = 0 ∨ s.card = 0 + 1} :=
    ⟨{0}, Or.inr (Finset.card_singleton 0)⟩
  have hadj : (bipartiteOddGraph 0).Adj s₀ s₁ :=
    Or.inl (Finset.empty_ssubset.mpr (Finset.singleton_nonempty 0))
  have hadj' := (e.map_rel_iff).mpr hadj
  cases h₀ : e s₀ <;> cases h₁ : e s₁ <;> simp_all [oddGraph_zero]

end Witnesses

end SimpleGraph
