module

public import PaperLib.Combinatorics.SimpleGraph.Mycielski.Basic
public import PaperLib.Combinatorics.TopologicalIndex.Degree

/-!
# Generalized Mycielskians: Construction, Degrees, Connectedness, and Regularity

This module defines the `t`-layered generalized Mycielskian
`PaperLib.SimpleGraph.generalizedMycielski G t` (`M_t(G)`, Stiebitz 1985; Tardif 2001) of an
arbitrary simple graph `G : SimpleGraph V` on the vertex carrier
`PaperLib.SimpleGraph.GenMycielskiVert V t`, consisting of `t` copies `.layer v i` (`v : V`,
`i : Fin t`) and a universal apex `.apex`, and develops its structural, enumerative, connectivity,
and regularity theory.

## Main declarations

* `PaperLib.SimpleGraph.GenMycielskiVert`: vertex type of `M_t(G)`, with constructors `.layer`
  and `.apex`.
* `PaperLib.SimpleGraph.GenMycielskiVert.equivOptionProd`,
  `PaperLib.SimpleGraph.card_genMycielskiVert`, `PaperLib.SimpleGraph.natCard_genMycielskiVert`:
  canonical equivalence `GenMycielskiVert V t ≃ Option (V × Fin t)` and vertex cardinality
  `t * |V| + 1`.
* `PaperLib.SimpleGraph.GenMycielskiVert.layer_injective`,
  `PaperLib.SimpleGraph.GenMycielskiVert.layer_inj_left`,
  `PaperLib.SimpleGraph.GenMycielskiVert.layerEmbedding`: layer injectivity and canonical
  embeddings `V ↪ GenMycielskiVert V t`.
* `PaperLib.SimpleGraph.generalizedMycielski`: the generalized Mycielskian `M_t(G)` on
  `GenMycielskiVert V t`.
* `PaperLib.SimpleGraph.generalizedMycielskiBaseEmbedding`,
  `PaperLib.SimpleGraph.isIndepSet_range_layer_of_pos`,
  `PaperLib.SimpleGraph.generalizedMycielski_mono`,
  `PaperLib.SimpleGraph.Iso.generalizedMycielski`,
  `PaperLib.SimpleGraph.generalizedMycielskiTwoIsoMycielski`: induced copy `G ↪g M_t(G)`,
  independence of nonzero layers, subgraph monotonicity, isomorphism functoriality, and
  `M_2(G) ≃g μ(G)`.
* `PaperLib.SimpleGraph.degree_generalizedMycielski_one_layer`,
  `PaperLib.SimpleGraph.degree_generalizedMycielski_layer_zero`,
  `PaperLib.SimpleGraph.degree_generalizedMycielski_layer_mid`,
  `PaperLib.SimpleGraph.degree_generalizedMycielski_layer_last`,
  `PaperLib.SimpleGraph.degree_generalizedMycielski_apex`,
  `PaperLib.SimpleGraph.card_edgeFinset_generalizedMycielski`: exact finite neighborhood finsets,
  degree formulas, and handshaking edge count `(2 * t - 1) * |E(G)| + |V|` for `1 ≤ t`.
* `PaperLib.SimpleGraph.generalizedMycielski_one_connected`,
  `PaperLib.SimpleGraph.generalizedMycielski_connected_of_forall_exists_adj`,
  `PaperLib.SimpleGraph.generalizedMycielski_connected_iff`,
  `PaperLib.SimpleGraph.Connected.generalizedMycielski_of_two_le_card`,
  `PaperLib.SimpleGraph.connected_bot_fin_one_and_not_generalizedMycielski_connected`: exact
  connectedness characterization and depth/`|V| = 1` sharpness.
* `PaperLib.SimpleGraph.generalizedMycielskiTopFinTwoIsoCycle`,
  `PaperLib.SimpleGraph.isRegular_generalizedMycielski_iff`: explicit isomorphism
  `M_t(K₂) ≃g C_{2t+1}` (`1 ≤ t`) and regularity characterization `M_t(G).IsRegular ↔ G ≃g K₂`
  (`2 ≤ t`, `[Nonempty V]`) reusing `SimpleGraph.IsRegular`, with `[IsEmpty V]` and `t = 1`
  sharpness and concrete `Fin 2` witnesses.

## References

* W. Lin, J. Wu, P. Che Bor Lam, and G. Gu, *Several parameters of generalized Mycielskians*,
  Discrete Appl. Math. **154** (2005), no. 8, 1173–1182, `doi:10.1016/j.dam.2005.11.001`.
* P. C. B. Lam, W. Lin, G. Gu, and Z. Song, *Circular chromatic number and a generalization of the
  construction of Mycielski*, J. Combin. Theory Ser. B **89** (2003), 195–205,
  `doi:10.1016/s0095-8956(03)00070-4`.
* H. Hajiabolhassan and X. Zhu, *Circular chromatic number and Mycielski construction*,
  J. Graph Theory **44** (2003), 106–115, `doi:10.1002/jgt.10128`.
* J. Mycielski, *Sur le coloriage des graphes*, Colloq. Math. **3** (1955), no. 2, 161–162,
  `doi:10.4064/cm-3-2-161-162`.
* G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  `doi:10.1201/9780429438868`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007,
  `doi:10.1007/978-1-84628-970-5`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open Finset

/-! ### 1. Vertex Carrier `GenMycielskiVert` and Cardinalities -/

/-- Vertex carrier of the `t`-layered generalized Mycielskian `generalizedMycielski G t`,
consisting of `t` copies `.layer v i` (`v : V`, `i : Fin t`) and a single `.apex` vertex adjacent
to the top layer `t - 1` when `1 ≤ t`. -/
inductive GenMycielskiVert (V : Type*) (t : ℕ) : Type _
  | /-- Copy of a vertex `v : V` at layer `i : Fin t` inside `GenMycielskiVert V t`. -/
    layer (v : V) (i : Fin t)
  | /-- Universal apex vertex adjacent to the top layer in `GenMycielskiVert V t`. -/
    apex
  deriving DecidableEq

/-- `GenMycielskiVert V t` is canonically inhabited by `.apex`. -/
instance instInhabitedGenMycielskiVert (V : Type*) (t : ℕ) : Inhabited (GenMycielskiVert V t) :=
  ⟨.apex⟩

/-- When `V` is empty, `.apex` is the unique vertex of `GenMycielskiVert V t`. -/
instance instUniqueGenMycielskiVert (V : Type*) (t : ℕ) [IsEmpty V] :
    Unique (GenMycielskiVert V t) where
  default := .apex
  uniq
    | .layer v _ => isEmptyElim v
    | .apex => rfl

/-- When `t = 0`, `.apex` is the unique vertex of `GenMycielskiVert V 0`. -/
instance instUniqueGenMycielskiVertZero (V : Type*) : Unique (GenMycielskiVert V 0) where
  default := .apex
  uniq
    | .layer _ i => i.elim0
    | .apex => rfl

/-- Canonical equivalence `GenMycielskiVert V t ≃ Option (V × Fin t)` sending `.layer v i` to
`some (v, i)` and `.apex` to `none`. -/
@[expose]
def GenMycielskiVert.equivOptionProd (V : Type*) (t : ℕ) :
    GenMycielskiVert V t ≃ Option (V × Fin t) where
  toFun
    | .layer v i => some (v, i)
    | .apex => none
  invFun
    | some p => .layer p.1 p.2
    | none => .apex
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | ⟨_, _⟩ <;> rfl

theorem GenMycielskiVert.equivOptionProd_def (V : Type*) (t : ℕ) :
    GenMycielskiVert.equivOptionProd V t =
      { toFun := fun
          | .layer v i => some (v, i)
          | .apex => none
        invFun := fun
          | some p => .layer p.1 p.2
          | none => .apex
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun y ↦ by rcases y with _ | ⟨_, _⟩ <;> rfl } :=
  rfl

@[simp, grind =]
theorem GenMycielskiVert.equivOptionProd_apply_layer {V : Type*} {t : ℕ} (v : V) (i : Fin t) :
    GenMycielskiVert.equivOptionProd V t (.layer v i) = some (v, i) :=
  rfl

@[simp, grind =]
theorem GenMycielskiVert.equivOptionProd_apply_apex {V : Type*} {t : ℕ} :
    GenMycielskiVert.equivOptionProd V t .apex = none :=
  rfl

@[simp, grind =]
theorem GenMycielskiVert.equivOptionProd_symm_apply_some {V : Type*} {t : ℕ} (p : V × Fin t) :
    (GenMycielskiVert.equivOptionProd V t).symm (some p) = .layer p.1 p.2 :=
  rfl

@[simp, grind =]
theorem GenMycielskiVert.equivOptionProd_symm_apply_none {V : Type*} {t : ℕ} :
    (GenMycielskiVert.equivOptionProd V t).symm none = .apex :=
  rfl

/-- `Fintype` structure on `GenMycielskiVert V t` transported from `Option (V × Fin t)`. -/
instance instFintypeGenMycielskiVert (V : Type*) [Fintype V] (t : ℕ) :
    Fintype (GenMycielskiVert V t) :=
  Fintype.ofEquiv (Option (V × Fin t)) (GenMycielskiVert.equivOptionProd V t).symm

/-- `Finite` structure on `GenMycielskiVert V t` transported from `Option (V × Fin t)`. -/
instance instFiniteGenMycielskiVert (V : Type*) [Finite V] (t : ℕ) :
    Finite (GenMycielskiVert V t) := by
  cases nonempty_fintype V
  infer_instance

/-- The generalized Mycielskian vertex carrier over a finite type `V` has `t * |V| + 1`
vertices. -/
@[simp]
theorem card_genMycielskiVert {V : Type*} [Fintype V] (t : ℕ) :
    Fintype.card (GenMycielskiVert V t) = t * Fintype.card V + 1 := by
  rw [Fintype.card_congr (GenMycielskiVert.equivOptionProd V t), Fintype.card_option,
    Fintype.card_prod, Fintype.card_fin]
  ring

/-- `Nat.card` of `GenMycielskiVert V t` over a finite type `V` equals `t * Nat.card V + 1`. -/
@[simp]
theorem natCard_genMycielskiVert {V : Type*} [Finite V] (t : ℕ) :
    Nat.card (GenMycielskiVert V t) = t * Nat.card V + 1 := by
  cases nonempty_fintype V
  simp only [Nat.card_eq_fintype_card, card_genMycielskiVert]

/-- For each fixed layer `i : Fin t`, the map `v ↦ .layer v i` is injective. -/
theorem GenMycielskiVert.layer_injective (V : Type*) {t : ℕ} (i : Fin t) :
    Function.Injective (fun v : V ↦ GenMycielskiVert.layer v i) :=
  fun _ _ h ↦ by injection h

/-- Equality cancellation in the vertex coordinate of `GenMycielskiVert.layer` at fixed layer. -/
theorem GenMycielskiVert.layer_inj_left {V : Type*} {t : ℕ} {u v : V} {i : Fin t} :
    GenMycielskiVert.layer u i = GenMycielskiVert.layer v i ↔ u = v :=
  (GenMycielskiVert.layer_injective V i).eq_iff

/-- Canonical embedding `v ↦ .layer v i` of `V` into layer `i` of `GenMycielskiVert V t`. -/
@[expose]
def GenMycielskiVert.layerEmbedding (V : Type*) {t : ℕ} (i : Fin t) : V ↪ GenMycielskiVert V t :=
  ⟨fun v ↦ .layer v i, GenMycielskiVert.layer_injective V i⟩

@[simp, grind =]
theorem GenMycielskiVert.layerEmbedding_apply {V : Type*} {t : ℕ} (i : Fin t) (v : V) :
    GenMycielskiVert.layerEmbedding V i v = .layer v i :=
  rfl

/-! ### 2. `PaperLib.SimpleGraph.generalizedMycielski` and Adjacency API -/

/-- The `t`-layered generalized Mycielskian `M_t(G)` on `GenMycielskiVert V t`: `.layer u i` is
adjacent to `.layer v j` iff `G.Adj u v` and either `i = j = 0` or `|i - j| = 1`, while `.apex`
is adjacent to `.layer v i` iff `i.val + 1 = t`. -/
@[expose]
def generalizedMycielski {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    SimpleGraph (GenMycielskiVert V t) where
  Adj
    | .layer u i, .layer v j =>
      G.Adj u v ∧ ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | .apex, .layer _ i => i.val + 1 = t
    | .layer _ i, .apex => i.val + 1 = t
    | .apex, .apex => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact ⟨h.1.symm, by tauto⟩ | exact h⟩
  loopless :=
    ⟨fun x h ↦ by cases x with | layer u _ => exact G.loopless.irrefl u h.1 | apex => exact h⟩

theorem generalizedMycielski_def {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    generalizedMycielski G t =
      { Adj := fun
          | .layer u i, .layer v j =>
            G.Adj u v ∧ ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)
          | .apex, .layer _ i => i.val + 1 = t
          | .layer _ i, .apex => i.val + 1 = t
          | .apex, .apex => False
        symm := ⟨fun x y h ↦ by
          cases x <;> cases y <;> first | exact ⟨h.1.symm, by tauto⟩ | exact h⟩
        loopless := ⟨fun x h ↦ by
          cases x with | layer u _ => exact G.loopless.irrefl u h.1 | apex => exact h⟩ } :=
  rfl

/-- Decidable adjacency on `generalizedMycielski G t` inherited from decidable adjacency on
`G`. -/
instance instDecidableRelGeneralizedMycielskiAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    DecidableRel (generalizedMycielski G t).Adj
  | .layer u i, .layer v j =>
    inferInstanceAs (Decidable
      (G.Adj u v ∧ ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)))
  | .apex, .layer _ i => inferInstanceAs (Decidable (i.val + 1 = t))
  | .layer _ i, .apex => inferInstanceAs (Decidable (i.val + 1 = t))
  | .apex, .apex => isFalse not_false

section AdjAPI

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

@[simp, grind =]
theorem generalizedMycielski_adj_layer_layer {u v : V} {i j : Fin t} :
    (generalizedMycielski G t).Adj (.layer u i) (.layer v j) ↔
      G.Adj u v ∧ ((i.val = 0 ∧ j.val = 0) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) :=
  Iff.rfl

@[simp, grind =]
theorem generalizedMycielski_adj_apex_layer {v : V} {i : Fin t} :
    (generalizedMycielski G t).Adj .apex (.layer v i) ↔ i.val + 1 = t :=
  Iff.rfl

@[simp, grind =]
theorem generalizedMycielski_adj_layer_apex {v : V} {i : Fin t} :
    (generalizedMycielski G t).Adj (.layer v i) .apex ↔ i.val + 1 = t :=
  Iff.rfl

/-- The apex vertex is not adjacent to itself in `generalizedMycielski G t`. -/
@[grind .]
theorem not_generalizedMycielski_adj_apex_apex :
    ¬ (generalizedMycielski G t).Adj .apex .apex :=
  not_false

/-- At depth `0`, `generalizedMycielski G 0` is the edgeless graph on the single vertex `.apex`. -/
@[simp]
theorem generalizedMycielski_zero_eq_bot (G : SimpleGraph V) :
    generalizedMycielski G 0 = ⊥ :=
  Subsingleton.elim _ _

/-- `generalizedMycielski G t` is edgeless if and only if `t = 0` or `V` is empty. -/
@[simp]
theorem generalizedMycielski_eq_bot_iff :
    generalizedMycielski G t = ⊥ ↔ t = 0 ∨ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases ht : t = 0
    · exact Or.inl ht
    · refine Or.inr ⟨fun v ↦ ?_⟩
      let i : Fin t := ⟨t - 1, by omega⟩
      have hadj : (generalizedMycielski G t).Adj .apex (.layer v i) := by
        simp [i]
        omega
      rw [h] at hadj
      exact hadj
  · rcases h with rfl | _
    · exact generalizedMycielski_zero_eq_bot G
    · exact Subsingleton.elim _ _

end AdjAPI

/-! ### 3. Induced Base Embedding, Independence, Monotonicity, Functoriality, and `M₂` -/

/-- The base layer `v ↦ .layer v ⟨0, ht⟩` forms an induced copy `G ↪g generalizedMycielski G t`
whenever `1 ≤ t`. -/
@[expose]
def generalizedMycielskiBaseEmbedding {V : Type*} (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    G ↪g generalizedMycielski G t where
  toEmbedding := GenMycielskiVert.layerEmbedding V ⟨0, ht⟩
  map_rel_iff' := by simp

@[simp, grind =]
theorem generalizedMycielskiBaseEmbedding_apply {V : Type*} (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) (v : V) :
    generalizedMycielskiBaseEmbedding G ht v = .layer v ⟨0, ht⟩ :=
  rfl

/-- Every positive layer `i` (`0 < i.val`) forms an independent set in
`generalizedMycielski G t`. -/
theorem isIndepSet_range_layer_of_pos {V : Type*} (G : SimpleGraph V) {t : ℕ} {i : Fin t}
    (hi : 0 < i.val) :
    (generalizedMycielski G t).IsIndepSet
      (Set.range fun v : V ↦ GenMycielskiVert.layer v i) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ h
  simp only [generalizedMycielski_adj_layer_layer] at h
  omega

/-- The generalized Mycielskian construction is monotone with respect to the subgraph relation
on `V`. -/
@[gcongr, mono]
theorem generalizedMycielski_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (t : ℕ) :
    generalizedMycielski G₁ t ≤ generalizedMycielski G₂ t := by
  intro x y hadj
  cases x <;> cases y <;> first | exact ⟨h hadj.1, hadj.2⟩ | exact hadj

/-- Graph isomorphisms `G₁ ≃g G₂` lift functorially to
`generalizedMycielski G₁ t ≃g generalizedMycielski G₂ t`. -/
@[expose]
def Iso.generalizedMycielski {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (t : ℕ) : generalizedMycielski G₁ t ≃g generalizedMycielski G₂ t where
  toFun
    | .layer v i => .layer (e v) i
    | .apex => .apex
  invFun
    | .layer w i => .layer (e.symm w) i
    | .apex => .apex
  left_inv x := by cases x <;> simp
  right_inv y := by cases y <;> simp
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [e.map_rel_iff]

@[simp, grind =]
theorem Iso.generalizedMycielski_apply_layer {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (t : ℕ) (v : V₁) (i : Fin t) :
    Iso.generalizedMycielski e t (.layer v i) = .layer (e v) i :=
  rfl

@[simp, grind =]
theorem Iso.generalizedMycielski_apply_apex {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (t : ℕ) :
    Iso.generalizedMycielski e t .apex = .apex :=
  rfl

@[simp, grind =]
theorem Iso.generalizedMycielski_symm_apply_layer {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (t : ℕ) (w : V₂) (i : Fin t) :
    (Iso.generalizedMycielski e t).symm (.layer w i) = .layer (e.symm w) i :=
  rfl

@[simp, grind =]
theorem Iso.generalizedMycielski_symm_apply_apex {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (t : ℕ) :
    (Iso.generalizedMycielski e t).symm .apex = .apex :=
  rfl

theorem Iso.generalizedMycielski_symm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (t : ℕ) :
    (Iso.generalizedMycielski e t).symm = Iso.generalizedMycielski e.symm t := by
  ext x
  cases x <;> rfl

/-- Explicit graph isomorphism `generalizedMycielski G 2 ≃g mycielski G` identifying layer `0`
with `.orig`, layer `1` with `.shadow`, and `.apex` with `.apex`. -/
@[expose]
def generalizedMycielskiTwoIsoMycielski {V : Type*} (G : SimpleGraph V) :
    generalizedMycielski G 2 ≃g mycielski G where
  toFun
    | .layer v i => if i = 0 then .orig v else .shadow v
    | .apex => .apex
  invFun
    | .orig v => .layer v 0
    | .shadow v => .layer v 1
    | .apex => .apex
  left_inv x := by
    cases x with
    | layer v i => fin_cases i <;> rfl
    | apex => rfl
  right_inv y := by cases y <;> rfl
  map_rel_iff' {x y} := by
    cases x with
    | layer u i =>
      cases y with
      | layer v j => fin_cases i <;> fin_cases j <;> simp
      | apex => fin_cases i <;> simp
    | apex =>
      cases y with
      | layer v j => fin_cases j <;> simp
      | apex => simp

@[simp, grind =]
theorem generalizedMycielskiTwoIsoMycielski_apply_layer_zero {V : Type*} (G : SimpleGraph V)
    (v : V) :
    generalizedMycielskiTwoIsoMycielski G (.layer v 0) = .orig v :=
  rfl

@[simp, grind =]
theorem generalizedMycielskiTwoIsoMycielski_apply_layer_one {V : Type*} (G : SimpleGraph V)
    (v : V) :
    generalizedMycielskiTwoIsoMycielski G (.layer v 1) = .shadow v :=
  rfl

@[simp, grind =]
theorem generalizedMycielskiTwoIsoMycielski_apply_apex {V : Type*} (G : SimpleGraph V) :
    generalizedMycielskiTwoIsoMycielski G .apex = .apex :=
  rfl

@[simp, grind =]
theorem generalizedMycielskiTwoIsoMycielski_symm_apply_orig {V : Type*} (G : SimpleGraph V)
    (v : V) :
    (generalizedMycielskiTwoIsoMycielski G).symm (.orig v) = .layer v 0 :=
  rfl

@[simp, grind =]
theorem generalizedMycielskiTwoIsoMycielski_symm_apply_shadow {V : Type*} (G : SimpleGraph V)
    (v : V) :
    (generalizedMycielskiTwoIsoMycielski G).symm (.shadow v) = .layer v 1 :=
  rfl

@[simp, grind =]
theorem generalizedMycielskiTwoIsoMycielski_symm_apply_apex {V : Type*} (G : SimpleGraph V) :
    (generalizedMycielskiTwoIsoMycielski G).symm .apex = .apex :=
  rfl

/-! ### 4. Finite Neighborhoods, Vertex Degrees, and Handshaking Edge Formula -/

section DegreesAndEdges

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In `generalizedMycielski G 1`, the neighbor finset of `.layer v i` consists of `.apex`
together with the layer-`0` copy of `G.neighborFinset v`. -/
theorem neighborFinset_generalizedMycielski_one_layer (v : V) (i : Fin 1) :
    (generalizedMycielski G 1).neighborFinset (.layer v i) =
      Finset.cons .apex ((G.neighborFinset v).map (GenMycielskiVert.layerEmbedding V 0))
        (by simp) := by
  ext x
  fin_cases i
  cases x with
  | layer u j =>
    fin_cases j
    simp
  | apex => simp

/-- Every layer vertex `.layer v i` in `generalizedMycielski G 1` has degree `G.degree v + 1`. -/
@[simp]
theorem degree_generalizedMycielski_one_layer (v : V) (i : Fin 1) :
    (generalizedMycielski G 1).degree (.layer v i) = G.degree v + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_generalizedMycielski_one_layer,
    Finset.card_cons, Finset.card_map, card_neighborFinset_eq_degree]

/-- For `2 ≤ t`, the neighbor finset of a base-layer vertex `.layer v ⟨0, _⟩` is the disjoint
union of the layer-`0` and layer-`1` copies of `G.neighborFinset v`. -/
theorem neighborFinset_generalizedMycielski_layer_zero {t : ℕ} (ht : 2 ≤ t) (v : V) :
    (generalizedMycielski G t).neighborFinset
        (.layer v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two ht⟩) =
      ((G.neighborFinset v).map
          (GenMycielskiVert.layerEmbedding V ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two ht⟩)).disjUnion
        ((G.neighborFinset v).map (GenMycielskiVert.layerEmbedding V ⟨1, ht⟩))
        (by
          rw [Finset.disjoint_left]
          rintro _ h₁ h₂
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          cases h) := by
  ext x
  cases x with
  | layer u j =>
    simp only [mem_neighborFinset, generalizedMycielski_adj_layer_layer, Finset.mem_disjUnion,
      Finset.mem_map, GenMycielskiVert.layerEmbedding_apply, GenMycielskiVert.layer.injEq]
    constructor
    · rintro ⟨hvu, (⟨_, hj⟩ | hj | hj)⟩
      · exact Or.inl ⟨u, hvu, rfl, Fin.ext hj.symm⟩
      · exact Or.inr ⟨u, hvu, rfl, Fin.ext (by simp only; omega)⟩
      · omega
    · rintro (⟨w, hvw, rfl, hj⟩ | ⟨w, hvw, rfl, hj⟩)
      · have hj0 : j.val = 0 := by simpa using (congrArg Fin.val hj).symm
        exact ⟨hvw, Or.inl ⟨trivial, hj0⟩⟩
      · have hj1 : j.val = 1 := by simpa using (congrArg Fin.val hj).symm
        exact ⟨hvw, Or.inr (Or.inl (by omega))⟩
  | apex =>
    simp only [mem_neighborFinset, generalizedMycielski_adj_layer_apex, Finset.mem_disjUnion,
      Finset.mem_map, GenMycielskiVert.layerEmbedding_apply]
    constructor
    · intro h
      omega
    · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h

/-- For `2 ≤ t`, every base-layer vertex `.layer v ⟨0, _⟩` has degree `2 * G.degree v`. -/
theorem degree_generalizedMycielski_layer_zero {t : ℕ} (ht : 2 ≤ t) (v : V) :
    (generalizedMycielski G t).degree (.layer v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two ht⟩) =
      2 * G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_generalizedMycielski_layer_zero G ht v,
    Finset.card_disjUnion, Finset.card_map, Finset.card_map, card_neighborFinset_eq_degree]
  omega

/-- For an intermediate layer `1 ≤ i.val` and `i.val + 1 < t`, the neighbor finset of `.layer v i`
is the disjoint union of the layer-`(i - 1)` and layer-`(i + 1)` copies of
`G.neighborFinset v`. -/
theorem neighborFinset_generalizedMycielski_layer_mid {t : ℕ} {i : Fin t} (hi0 : 1 ≤ i.val)
    (hit : i.val + 1 < t) (v : V) :
    (generalizedMycielski G t).neighborFinset (.layer v i) =
      ((G.neighborFinset v).map
          (GenMycielskiVert.layerEmbedding V ⟨i.val - 1, by omega⟩)).disjUnion
        ((G.neighborFinset v).map (GenMycielskiVert.layerEmbedding V ⟨i.val + 1, hit⟩))
        (by
          rw [Finset.disjoint_left]
          rintro _ h₁ h₂
          rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
          injection h with _ hfin
          have hval := congrArg Fin.val hfin
          dsimp only at hval
          omega) := by
  ext x
  cases x with
  | layer u j =>
    simp only [mem_neighborFinset, generalizedMycielski_adj_layer_layer, Finset.mem_disjUnion,
      Finset.mem_map, GenMycielskiVert.layerEmbedding_apply, GenMycielskiVert.layer.injEq]
    constructor
    · rintro ⟨hvu, (⟨hi', _⟩ | hj | hj)⟩
      · omega
      · exact Or.inr ⟨u, hvu, rfl, Fin.ext (by simp only; omega)⟩
      · exact Or.inl ⟨u, hvu, rfl, Fin.ext (by simp only; omega)⟩
    · rintro (⟨w, hvw, rfl, hj⟩ | ⟨w, hvw, rfl, hj⟩)
      · have hj' : j.val + 1 = i.val := by have := congrArg Fin.val hj; simp only at this; omega
        exact ⟨hvw, Or.inr (Or.inr hj')⟩
      · have hj' : i.val + 1 = j.val := by have := congrArg Fin.val hj; simp only at this; omega
        exact ⟨hvw, Or.inr (Or.inl hj')⟩
  | apex =>
    simp only [mem_neighborFinset, generalizedMycielski_adj_layer_apex, Finset.mem_disjUnion,
      Finset.mem_map, GenMycielskiVert.layerEmbedding_apply]
    exact ⟨fun h ↦ by omega, by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h⟩

/-- Every intermediate-layer vertex `.layer v i` (`1 ≤ i.val`, `i.val + 1 < t`) has degree
`2 * G.degree v`. -/
theorem degree_generalizedMycielski_layer_mid {t : ℕ} {i : Fin t} (hi0 : 1 ≤ i.val)
    (hit : i.val + 1 < t) (v : V) :
    (generalizedMycielski G t).degree (.layer v i) = 2 * G.degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_generalizedMycielski_layer_mid G hi0 hit v,
    Finset.card_disjUnion, Finset.card_map, Finset.card_map, card_neighborFinset_eq_degree]
  omega

/-- For `2 ≤ t` and top layer `i.val + 1 = t`, the neighbor finset of `.layer v i` consists of
`.apex` together with the layer-`(i - 1)` copy of `G.neighborFinset v`. -/
theorem neighborFinset_generalizedMycielski_layer_last {t : ℕ} (ht : 2 ≤ t) {i : Fin t}
    (hit : i.val + 1 = t) (v : V) :
    (generalizedMycielski G t).neighborFinset (.layer v i) =
      Finset.cons .apex
        ((G.neighborFinset v).map (GenMycielskiVert.layerEmbedding V ⟨i.val - 1, by omega⟩))
        (by simp) := by
  ext x
  cases x with
  | layer u j =>
    simp only [mem_neighborFinset, generalizedMycielski_adj_layer_layer, Finset.mem_cons,
      Finset.mem_map, GenMycielskiVert.layerEmbedding_apply, GenMycielskiVert.layer.injEq]
    constructor
    · rintro ⟨hvu, (⟨hi', _⟩ | hj | hj)⟩
      · omega
      · omega
      · exact Or.inr ⟨u, hvu, rfl, Fin.ext (by simp only; omega)⟩
    · rintro (h | ⟨w, hvw, rfl, hj⟩)
      · cases h
      · have hj' : j.val + 1 = i.val := by have := congrArg Fin.val hj; simp only at this; omega
        exact ⟨hvw, Or.inr (Or.inr hj')⟩
  | apex =>
    simp only [mem_neighborFinset, generalizedMycielski_adj_layer_apex, Finset.mem_cons,
      Finset.mem_map, GenMycielskiVert.layerEmbedding_apply, true_or, iff_true]
    exact hit

/-- For `2 ≤ t` and top layer `i.val + 1 = t`, `.layer v i` has degree `G.degree v + 1`. -/
theorem degree_generalizedMycielski_layer_last {t : ℕ} (ht : 2 ≤ t) {i : Fin t}
    (hit : i.val + 1 = t) (v : V) :
    (generalizedMycielski G t).degree (.layer v i) = G.degree v + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_generalizedMycielski_layer_last G ht hit v,
    Finset.card_cons, Finset.card_map, card_neighborFinset_eq_degree]

/-- For `1 ≤ t`, the neighbor finset of `.apex` in `generalizedMycielski G t` is the entire
top layer `t - 1`. -/
theorem neighborFinset_generalizedMycielski_apex {t : ℕ} (ht : 1 ≤ t) :
    (generalizedMycielski G t).neighborFinset .apex =
      (Finset.univ : Finset V).map
        (GenMycielskiVert.layerEmbedding V ⟨t - 1, by omega⟩) := by
  ext x
  cases x with
  | layer v i =>
    simp only [mem_neighborFinset, generalizedMycielski_adj_apex_layer, Finset.mem_map,
      Finset.mem_univ, GenMycielskiVert.layerEmbedding_apply, GenMycielskiVert.layer.injEq,
      true_and]
    constructor
    · intro hi
      exact ⟨v, rfl, Fin.ext (by simp only; omega)⟩
    · rintro ⟨_, rfl, hi⟩
      have := congrArg Fin.val hi
      simp only at this
      omega
  | apex => simp

/-- For `1 ≤ t`, `.apex` has degree `Fintype.card V` in `generalizedMycielski G t`. -/
@[simp]
theorem degree_generalizedMycielski_apex {t : ℕ} (ht : 1 ≤ t) :
    (generalizedMycielski G t).degree .apex = Fintype.card V := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_generalizedMycielski_apex G ht,
    Finset.card_map, Finset.card_univ]

/-- Handshaking edge-count formula: for `1 ≤ t`,
`|E(M_t(G))| = (2 * t - 1) * |E(G)| + |V|`. -/
theorem card_edgeFinset_generalizedMycielski {t : ℕ} (ht : 1 ≤ t) :
    (generalizedMycielski G t).edgeFinset.card =
      (2 * t - 1) * G.edgeFinset.card + Fintype.card V := by
  have hsum := (generalizedMycielski G t).sum_degrees_eq_twice_card_edges
  have heq : ∑ x : GenMycielskiVert V t, (generalizedMycielski G t).degree x =
      (generalizedMycielski G t).degree .apex +
        ∑ i : Fin t, ∑ v : V, (generalizedMycielski G t).degree (.layer v i) := by
    rw [Fintype.sum_equiv (GenMycielskiVert.equivOptionProd V t) _
      (Option.elim' ((generalizedMycielski G t).degree .apex)
        fun p : V × Fin t ↦ (generalizedMycielski G t).degree (.layer p.1 p.2))
      (fun x ↦ by cases x <;> rfl), Fintype.sum_option, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [heq, degree_generalizedMycielski_apex G ht] at hsum
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · rw [Fin.sum_univ_one] at hsum
    simp only [degree_generalizedMycielski_one_layer, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, G.sum_degrees_eq_twice_card_edges] at hsum
    omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 2 := ⟨t - 2, by omega⟩
    rw [Fin.sum_univ_castSucc] at hsum
    have hcast : ∀ j : Fin (m + 1),
        (∑ v : V, (generalizedMycielski G (m + 2)).degree (.layer v j.castSucc)) =
          4 * G.edgeFinset.card := by
      intro j
      have hj_lt : j.castSucc.val + 1 < m + 2 := by
        simp only [Fin.val_castSucc]
        omega
      have hdeg : ∀ v : V,
          (generalizedMycielski G (m + 2)).degree (.layer v j.castSucc) = 2 * G.degree v := by
        intro v
        rcases Nat.eq_zero_or_pos j.castSucc.val with hj0 | hjpos
        · have hj_eq : j.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
          rw [hj_eq]
          exact degree_generalizedMycielski_layer_zero G (by omega) v
        · exact degree_generalizedMycielski_layer_mid G hjpos hj_lt v
      simp_rw [hdeg, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges]
      ring
    have hlast :
        (∑ v : V, (generalizedMycielski G (m + 2)).degree (.layer v (Fin.last (m + 1)))) =
          2 * G.edgeFinset.card + Fintype.card V := by
      have hlast_eq : (Fin.last (m + 1) : Fin (m + 2)).val + 1 = m + 2 := by simp
      simp_rw [degree_generalizedMycielski_layer_last G (by omega) hlast_eq,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        G.sum_degrees_eq_twice_card_edges]
    simp_rw [hcast, hlast, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
    have hm_eq : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
    have h2 : 2 * (generalizedMycielski G (m + 2)).edgeFinset.card =
        2 * ((2 * (m + 2) - 1) * G.edgeFinset.card + Fintype.card V) := by
      rw [← hsum, hm_eq]
      ring
    exact Nat.eq_of_mul_eq_mul_left zero_lt_two h2

end DegreesAndEdges

/-! ### 5. Connectedness and Sharpness -/

section Connectedness

variable {V : Type*} {G : SimpleGraph V}

/-- At depth `t = 1`, `generalizedMycielski G 1` is unconditionally connected because `.apex` is
adjacent to every vertex `.layer v i`. -/
theorem generalizedMycielski_one_connected (G : SimpleGraph V) :
    (generalizedMycielski G 1).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.apex, fun x ↦ ?_⟩
  cases x with
  | apex => exact Reachable.rfl
  | layer v i =>
    fin_cases i
    exact (generalizedMycielski_adj_apex_layer.mpr rfl).reachable

private lemma reachable_apex_layer_of_forall_exists_adj {t : ℕ} (ht : 1 ≤ t)
    (h : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∀ (k : ℕ) (v : V) (i : Fin t), t - 1 - i.val ≤ k →
      (generalizedMycielski G t).Reachable .apex (.layer v i)
  | 0, v, i, hk => by
    have hit : i.val + 1 = t := by omega
    exact (generalizedMycielski_adj_apex_layer.mpr hit).reachable
  | k + 1, v, i, hk => by
    by_cases hit : i.val + 1 = t
    · exact (generalizedMycielski_adj_apex_layer.mpr hit).reachable
    · have hi_lt : i.val + 1 < t := by omega
      obtain ⟨w, hvw⟩ := h v
      have hreach := reachable_apex_layer_of_forall_exists_adj ht h k w ⟨i.val + 1, hi_lt⟩
        (by simp only; omega)
      have hadj : (generalizedMycielski G t).Adj (.layer w ⟨i.val + 1, hi_lt⟩) (.layer v i) :=
        generalizedMycielski_adj_layer_layer.mpr ⟨hvw.symm, Or.inr (Or.inr rfl)⟩
      exact hreach.trans hadj.reachable

/-- For any `1 ≤ t`, if `G` has no isolated vertices (`∀ v, ∃ w, G.Adj v w`), then
`generalizedMycielski G t` is connected. -/
theorem generalizedMycielski_connected_of_forall_exists_adj {t : ℕ} (ht : 1 ≤ t)
    (h : ∀ v : V, ∃ w : V, G.Adj v w) :
    (generalizedMycielski G t).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.apex, fun x ↦ ?_⟩
  cases x with
  | apex => exact Reachable.rfl
  | layer v i =>
    exact reachable_apex_layer_of_forall_exists_adj ht h (t - 1 - i.val) v i le_rfl

/-- Exact connectedness characterization for `2 ≤ t`: `generalizedMycielski G t` is connected if
and only if `G` has no isolated vertices (`∀ v, ∃ w, G.Adj v w`). -/
theorem generalizedMycielski_connected_iff {t : ℕ} (ht : 2 ≤ t) :
    (generalizedMycielski G t).Connected ↔ ∀ v : V, ∃ w : V, G.Adj v w := by
  refine ⟨fun hconn v ↦ ?_, generalizedMycielski_connected_of_forall_exists_adj (by omega)⟩
  let i₀ : Fin t := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two ht⟩
  have hne : (GenMycielskiVert.layer v i₀ : GenMycielskiVert V t) ≠ .apex := fun h ↦ by cases h
  obtain ⟨y, hy⟩ := Reachable.nonempty_neighborSet_left hne (hconn.preconnected (.layer v i₀) .apex)
  cases y with
  | layer w _ => exact ⟨w, hy.1⟩
  | apex =>
    rw [mem_neighborSet, generalizedMycielski_adj_layer_apex] at hy
    simp only [i₀] at hy
    omega

/-- If `G` is connected on a nontrivial vertex type `V`, then `generalizedMycielski G t` is
connected for every `1 ≤ t`. -/
theorem Connected.generalizedMycielski_of_nontrivial [Nontrivial V] {t : ℕ} (ht : 1 ≤ t)
    (hG : G.Connected) : (generalizedMycielski G t).Connected :=
  generalizedMycielski_connected_of_forall_exists_adj ht fun v ↦ by
    simpa only [IsIsolated, Set.eq_empty_iff_forall_notMem, mem_neighborSet, not_forall,
      not_not] using hG.preconnected.not_isIsolated v

/-- If `G` is a connected finite graph on at least `2` vertices, then `generalizedMycielski G t`
is connected for every `1 ≤ t`. -/
theorem Connected.generalizedMycielski_of_two_le_card [Fintype V] {t : ℕ} (ht : 1 ≤ t)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (generalizedMycielski G t).Connected := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact Connected.generalizedMycielski_of_nontrivial ht hG

/-- Sharpness of `|V| ≥ 2` and `t ≥ 2`: `⊥ : SimpleGraph (Fin 1)` (`K₁`) is connected, whereas
its generalized Mycielskian `M_t(K₁)` is disconnected for every `t ≥ 2` (and connected at `t = 1`
by `generalizedMycielski_one_connected`). -/
theorem connected_bot_fin_one_and_not_generalizedMycielski_connected {t : ℕ} (ht : 2 ≤ t) :
    (⊥ : SimpleGraph (Fin 1)).Connected ∧
      ¬ (generalizedMycielski (⊥ : SimpleGraph (Fin 1)) t).Connected := by
  refine ⟨⟨Preconnected.of_subsingleton⟩, ?_⟩
  rw [generalizedMycielski_connected_iff ht]
  push Not
  exact ⟨0, fun _ h ↦ h⟩

end Connectedness

/-! ### 6. Isomorphism `M_t(K₂) ≃g C_{2t+1}` and Regularity Characterization -/

section CycleAndRegularity

/-- Explicit graph isomorphism
`generalizedMycielski (⊤ : SimpleGraph (Fin 2)) t ≃g cycleGraph (2 * t + 1)`
for every `1 ≤ t`, sending `.apex ↦ 0` and inverting via
`k ↦ .layer ⟨(k - 1) % 2, _⟩ ⟨t - k, _⟩` for `1 ≤ k ≤ t` and
`k ↦ .layer ⟨(k - 1) % 2, _⟩ ⟨k - (t + 1), _⟩` for `t + 1 ≤ k ≤ 2 * t`. -/
@[expose]
def generalizedMycielskiTopFinTwoIsoCycle {t : ℕ} (ht : 1 ≤ t) :
    generalizedMycielski (⊤ : SimpleGraph (Fin 2)) t ≃g cycleGraph (2 * t + 1) where
  toFun
    | .apex => 0
    | .layer u i =>
      if _ : (t - 1 - i.val) % 2 = u.val then
        ⟨t - i.val, by have := i.isLt; omega⟩
      else
        ⟨t + 1 + i.val, by have := i.isLt; omega⟩
  invFun k :=
    if hk0 : k.val = 0 then
      .apex
    else if hkt : k.val ≤ t then
      .layer ⟨(k.val - 1) % 2, Nat.mod_lt _ (by decide)⟩ ⟨t - k.val, by omega⟩
    else
      .layer ⟨(k.val - 1) % 2, Nat.mod_lt _ (by decide)⟩ ⟨k.val - (t + 1), by have := k.isLt; omega⟩
  left_inv x := by
    cases x with
    | apex => simp
    | layer u i =>
      have hi := i.isLt
      have hu := u.isLt
      dsimp only
      by_cases hpar : (t - 1 - i.val) % 2 = u.val
      · simp only [hpar, ↓reduceDIte,
          show (⟨t - i.val, by omega⟩ : Fin (2 * t + 1)).val ≠ 0 by dsimp only; omega,
          show (⟨t - i.val, by omega⟩ : Fin (2 * t + 1)).val ≤ t by dsimp only; omega]
        congr 1 <;> exact Fin.ext (by dsimp only; omega)
      · simp only [hpar, ↓reduceDIte,
          show (⟨t + 1 + i.val, by omega⟩ : Fin (2 * t + 1)).val ≠ 0 by dsimp only; omega,
          show ¬ (⟨t + 1 + i.val, by omega⟩ : Fin (2 * t + 1)).val ≤ t by dsimp only; omega]
        congr 1 <;> exact Fin.ext (by dsimp only; omega)
  right_inv k := by
    have hk := k.isLt
    dsimp only
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte]
      exact Fin.ext hk0.symm
    · by_cases hkt : k.val ≤ t
      · simp only [hk0, hkt, ↓reduceDIte, show (t - 1 - (⟨t - k.val, by omega⟩ : Fin t).val) % 2 =
          (⟨(k.val - 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2).val by dsimp only; omega]
        exact Fin.ext (by dsimp only; omega)
      · simp only [hk0, hkt, ↓reduceDIte,
          show ¬ (t - 1 - (⟨k.val - (t + 1), by omega⟩ : Fin t).val) % 2 =
            (⟨(k.val - 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2).val by dsimp only; omega]
        exact Fin.ext (by dsimp only; omega)
  map_rel_iff' {x y} := by
    have hsub_val : ∀ a b : Fin (2 * t + 1), (a - b).val =
        if b.val ≤ a.val then a.val - b.val else 2 * t + 1 - b.val + a.val := by
      intro a b
      have _ha := a.isLt
      have hb := b.isLt
      split_ifs with h
      · exact Fin.sub_val_of_le (Fin.le_def.mpr h)
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]
        omega
    have hadj_zero : ∀ k : Fin (2 * t + 1),
        (cycleGraph (2 * t + 1)).Adj 0 k ↔ k.val = 1 ∨ k.val = 2 * t := by
      intro k
      have hk := k.isLt
      by_cases hk0 : k.val = 0
      · have hk' : k = 0 := Fin.ext hk0
        subst hk'
        simp only [_root_.SimpleGraph.irrefl, Fin.val_zero, false_iff]
        omega
      · rw [cycleGraph_adj', sub_zero,
          Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by simpa using Nat.pos_of_ne_zero hk0))]
        simp only [Fin.val_zero]
        omega
    cases x with
    | apex =>
      cases y with
      | apex =>
        change (cycleGraph (2 * t + 1)).Adj 0 0 ↔ _
        simp only [_root_.SimpleGraph.irrefl]
      | layer v j =>
        have hj := j.isLt
        dsimp only [Equiv.coe_fn_mk]
        split_ifs with hpar <;> rw [hadj_zero] <;>
          simp only [generalizedMycielski_adj_apex_layer] <;> omega
    | layer u i =>
      cases y with
      | apex =>
        have hi := i.isLt
        dsimp only [Equiv.coe_fn_mk]
        rw [adj_comm]
        split_ifs with hpar <;> rw [hadj_zero] <;>
          simp only [generalizedMycielski_adj_layer_apex] <;> omega
      | layer v j =>
        have hi := i.isLt
        have hj := j.isLt
        have hu := u.isLt
        have hv := v.isLt
        dsimp only [Equiv.coe_fn_mk]
        rw [cycleGraph_adj']
        split_ifs with h1 h2 <;>
          rw [hsub_val, hsub_val] <;>
          simp only [generalizedMycielski_adj_layer_layer, top_adj, ne_eq, Fin.ext_iff] <;>
          split_ifs <;>
          omega

@[simp, grind =]
theorem generalizedMycielskiTopFinTwoIsoCycle_apply_apex {t : ℕ} (ht : 1 ≤ t) :
    generalizedMycielskiTopFinTwoIsoCycle ht .apex = 0 :=
  rfl

@[simp, grind =]
theorem generalizedMycielskiTopFinTwoIsoCycle_symm_apply_zero {t : ℕ} (ht : 1 ≤ t) :
    (generalizedMycielskiTopFinTwoIsoCycle ht).symm 0 = .apex := by
  rw [← generalizedMycielskiTopFinTwoIsoCycle_apply_apex ht, RelIso.symm_apply_apply]

theorem generalizedMycielskiTopFinTwoIsoCycle_symm_apply_le {t : ℕ} (ht : 1 ≤ t)
    {k : Fin (2 * t + 1)} (hk1 : 1 ≤ k.val) (hkt : k.val ≤ t) :
    (generalizedMycielskiTopFinTwoIsoCycle ht).symm k =
      .layer ⟨(k.val - 1) % 2, Nat.mod_lt _ (by decide)⟩ ⟨t - k.val, by omega⟩ := by
  change (if hk0 : k.val = 0 then _ else if hkt' : k.val ≤ t then _ else _) =
    GenMycielskiVert.layer _ _
  simp [show k.val ≠ 0 by omega, hkt]

theorem generalizedMycielskiTopFinTwoIsoCycle_symm_apply_gt {t : ℕ} (ht : 1 ≤ t)
    {k : Fin (2 * t + 1)} (hkt : t + 1 ≤ k.val) :
    (generalizedMycielskiTopFinTwoIsoCycle ht).symm k =
      .layer ⟨(k.val - 1) % 2, Nat.mod_lt _ (by decide)⟩
        ⟨k.val - (t + 1), by have := k.isLt; omega⟩ := by
  change (if hk0 : k.val = 0 then _ else if hkt' : k.val ≤ t then _ else _) =
    GenMycielskiVert.layer _ _
  simp [show k.val ≠ 0 by omega, show ¬ k.val ≤ t by omega]

private lemma isRegular_cycleGraph_of_three_le : ∀ {n : ℕ}, 3 ≤ n → (cycleGraph n).IsRegular := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  exact (isRegular_iff _).mpr ⟨2, fun _ ↦ cycleGraph_degree_three_le⟩

/-- Regularity characterization for generalized Mycielskians: for `2 ≤ t` and any finite nonempty
graph `G`, `generalizedMycielski G t` is regular if and only if `G` is isomorphic to `K₂`
(`⊤ : SimpleGraph (Fin 2)`). -/
theorem isRegular_generalizedMycielski_iff {V : Type*} {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t)
    [Fintype V] [Nonempty V] [DecidableRel G.Adj] :
    (generalizedMycielski G t).IsRegular ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) := by
  constructor
  · intro hreg
    obtain ⟨d, hd⟩ := (isRegular_iff _).mp hreg
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hapex : d = Fintype.card V := by
      have h := (hd .apex).symm
      rwa [degree_generalizedMycielski_apex G (by omega)] at h
    have hzero : d = 2 * G.degree v₀ := by
      have h := (hd (.layer v₀ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two ht⟩)).symm
      rwa [degree_generalizedMycielski_layer_zero G ht v₀] at h
    have hlast : d = G.degree v₀ + 1 := by
      have h := (hd (.layer v₀ ⟨t - 1, by omega⟩)).symm
      rwa [degree_generalizedMycielski_layer_last G ht (by simp only; omega) v₀] at h
    have _hd2 : d = 2 := by omega
    have hcard : Fintype.card V = 2 := by omega
    have hdeg1 : ∀ v : V, G.degree v = 1 := by
      intro v
      have hv := (hd (.layer v ⟨t - 1, by omega⟩)).symm
      rw [degree_generalizedMycielski_layer_last G ht (by simp only; omega) v] at hv
      omega
    classical
    obtain ⟨e₀⟩ := Fintype.truncEquivFinOfCardEq hcard
    refine ⟨⟨e₀, fun {u v} ↦ ?_⟩⟩
    simp only [top_adj, ne_eq, e₀.apply_eq_iff_eq]
    constructor
    · intro huv
      have hpos : 0 < (G.neighborFinset u).card := by
        rw [card_neighborFinset_eq_degree, hdeg1 u]
        decide
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [mem_neighborFinset] at hw
      have huw : u ≠ w := G.ne_of_adj hw
      have hvw : v = w := by
        have h1v : (e₀ u).val ≠ (e₀ v).val := fun h ↦ huv (e₀.injective (Fin.ext h))
        have h2v : (e₀ u).val ≠ (e₀ w).val := fun h ↦ huw (e₀.injective (Fin.ext h))
        have := (e₀ u).isLt; have := (e₀ v).isLt; have := (e₀ w).isLt
        exact e₀.injective (Fin.ext (by omega))
      exact hvw ▸ hw
    · exact fun huv ↦ G.ne_of_adj huv
  · rintro ⟨e⟩
    have iso₁ : generalizedMycielski G t ≃g generalizedMycielski (⊤ : SimpleGraph (Fin 2)) t :=
      Iso.generalizedMycielski e t
    have iso₂ : generalizedMycielski (⊤ : SimpleGraph (Fin 2)) t ≃g cycleGraph (2 * t + 1) :=
      generalizedMycielskiTopFinTwoIsoCycle (by omega)
    exact (_root_.SimpleGraph.Iso.isRegular_iff (iso₁.trans iso₂)).mpr
      (isRegular_cycleGraph_of_three_le (by omega))

/-- Sharpness of `[Nonempty V]` in `isRegular_generalizedMycielski_iff`: when `V` is empty,
`generalizedMycielski G t` has the single vertex `.apex` and is `0`-regular for every `t`. -/
theorem isRegular_generalizedMycielski_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    (generalizedMycielski G t).IsRegular := by
  refine (isRegular_iff _).mpr ⟨0, fun x ↦ ?_⟩
  cases x with
  | layer v _ => exact isEmptyElim v
  | apex =>
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_neighborFinset, generalizedMycielski_eq_bot_iff.mpr (Or.inr ‹_›)] at hy
    exact hy

/-- Sharpness of `2 ≤ t` in `isRegular_generalizedMycielski_iff`: at depth `t = 1`,
`generalizedMycielski (⊤ : SimpleGraph V) 1` is `|V|`-regular for every finite type `V`. -/
theorem isRegular_generalizedMycielski_one_top {V : Type*} [Fintype V] [DecidableEq V] :
    (generalizedMycielski (⊤ : SimpleGraph V) 1).IsRegular := by
  refine (isRegular_iff _).mpr ⟨Fintype.card V, fun x ↦ ?_⟩
  cases x with
  | apex => exact degree_generalizedMycielski_apex _ le_rfl
  | layer v i =>
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    rw [degree_generalizedMycielski_one_layer, complete_graph_degree]
    omega

/-- Positive and negative adjacency witnesses on `K₂` (`⊤ : SimpleGraph (Fin 2)`) at `t = 3`. -/
private theorem generalizedMycielski_fin_two_adj_witnesses :
    (generalizedMycielski (⊤ : SimpleGraph (Fin 2)) 3).Adj (.layer 0 0) (.layer 1 0) ∧
      (generalizedMycielski (⊤ : SimpleGraph (Fin 2)) 3).Adj (.layer 0 1) (.layer 1 2) ∧
      (generalizedMycielski (⊤ : SimpleGraph (Fin 2)) 3).Adj .apex (.layer 0 2) ∧
      ¬ (generalizedMycielski (⊤ : SimpleGraph (Fin 2)) 3).Adj (.layer 0 1) (.layer 1 1) ∧
      ¬ (generalizedMycielski (⊤ : SimpleGraph (Fin 2)) 3).Adj (.layer 0 0) (.layer 1 2) ∧
      ¬ (generalizedMycielski (⊤ : SimpleGraph (Fin 2)) 3).Adj .apex (.layer 0 0) := by
  simp

/-- Regularity witnesses: `M₃(K₂)` is regular, whereas `M₂(K₂ᶜ)` and `M₂(K₃)` are not regular. -/
private theorem generalizedMycielski_regularity_witnesses :
    (generalizedMycielski (⊤ : SimpleGraph (Fin 2)) 3).IsRegular ∧
      ¬ (generalizedMycielski (⊥ : SimpleGraph (Fin 2)) 2).IsRegular ∧
      ¬ (generalizedMycielski (⊤ : SimpleGraph (Fin 3)) 2).IsRegular := by
  refine ⟨(isRegular_generalizedMycielski_iff (by omega)).mpr ⟨_root_.SimpleGraph.Iso.refl⟩,
    ?_, ?_⟩
  · intro h
    obtain ⟨e⟩ := (isRegular_generalizedMycielski_iff (by omega)).mp h
    have hadj : (⊥ : SimpleGraph (Fin 2)).Adj (e.symm 0) (e.symm 1) :=
      e.symm.map_adj_iff.mpr (by decide)
    exact hadj
  · intro h
    obtain ⟨e⟩ := (isRegular_generalizedMycielski_iff (by omega)).mp h
    have hcard := Fintype.card_congr e.toEquiv
    simp at hcard

end CycleAndRegularity

end PaperLib.SimpleGraph
