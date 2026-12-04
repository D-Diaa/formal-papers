module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Set-Sequential Graph Labelings and Sequentially Ternary Sequences

Foundational theory of set-sequential (strongly set-colorable) finite simple graphs via binary
vector labelings over `ZMod 2`:

1. **Binary vector helpers (`namespace PaperLib.ZMod`)**: two-element case analysis
   (`PaperLib.ZMod.two_cases`, `PaperLib.ZMod.two_add_self`,
   `PaperLib.ZMod.two_eq_iff_add_eq_zero`) and concatenation `PaperLib.ZMod.vecAppend` of binary
   vectors.
2. **Set-sequential labelings (`namespace PaperLib.SimpleGraph`)**: induced edge sum label
   `PaperLib.SimpleGraph.edgeSumLabel`, combined vertex-and-edge labeling
   `PaperLib.SimpleGraph.combinedLabel`, the structure
   `PaperLib.SimpleGraph.SetSequentialLabeling` with `ofInjective`, and the graph predicates
   `PaperLib.SimpleGraph.IsSetSequentialDim` and `PaperLib.SimpleGraph.IsSetSequential`.
3. **Cardinality, transport, and linear invariance**: exact vertex-edge count identity
   `PaperLib.SimpleGraph.IsSetSequentialDim.card_eq`, tree dimension
   `PaperLib.SimpleGraph.IsSetSequentialDim.tree_dim_eq`, graph-isomorphism transport
   `PaperLib.SimpleGraph.SetSequentialLabeling.compGraphIso` /
   `PaperLib.SimpleGraph.Iso.isSetSequentialDim_iff` /
   `PaperLib.SimpleGraph.Iso.isSetSequential_iff`, and linear invariance
   `PaperLib.SimpleGraph.SetSequentialLabeling.compLinearEquiv`.
4. **Stars, sequentially ternary sequences, and concrete witnesses**: star graphs on `2 ^ n`
   vertices (`PaperLib.SimpleGraph.isSetSequentialDim_starGraph_pow_two`,
   `PaperLib.SimpleGraph.isSetSequential_starGraph_of_card_pow_two`), sequentially ternary
   sequences `PaperLib.ZMod.IsSequentiallyTernary` and their equivalence with set-sequential path
   graphs `PaperLib.SimpleGraph.isSequentiallyTernary_iff_isSetSequentialDim_pathGraph`, and
   concrete witnesses on `pathGraph 1`, `pathGraph 2`, `starGraph (0 : Fin 4)`, and `pathGraph 3`.

## Main declarations

- `PaperLib.ZMod.two_cases`, `PaperLib.ZMod.two_add_self`, `PaperLib.ZMod.two_eq_iff_add_eq_zero`,
  `PaperLib.ZMod.vecAppend`, `PaperLib.ZMod.vecAppend_def`, `PaperLib.ZMod.vecAppend_left`,
  `PaperLib.ZMod.vecAppend_right`, `PaperLib.ZMod.vecAppend_add`,
  `PaperLib.ZMod.vecAppend_eq_zero_iff`, `PaperLib.ZMod.vecAppend_inj`,
  `PaperLib.ZMod.vecAppend_zero_left`, `PaperLib.ZMod.vecAppend_zero_right`.
- `PaperLib.SimpleGraph.edgeSumLabel`, `PaperLib.SimpleGraph.edgeSumLabel_def`,
  `PaperLib.SimpleGraph.edgeSumLabel_mk`, `PaperLib.SimpleGraph.combinedLabel`,
  `PaperLib.SimpleGraph.combinedLabel_def`, `PaperLib.SimpleGraph.combinedLabel_inl`,
  `PaperLib.SimpleGraph.combinedLabel_inr`.
- `PaperLib.SimpleGraph.SetSequentialLabeling`,
  `PaperLib.SimpleGraph.SetSequentialLabeling.coe_toFun`,
  `PaperLib.SimpleGraph.SetSequentialLabeling.vertex_ne_zero`,
  `PaperLib.SimpleGraph.SetSequentialLabeling.edgeSumLabel_ne_zero`,
  `PaperLib.SimpleGraph.SetSequentialLabeling.adj_ne`,
  `PaperLib.SimpleGraph.SetSequentialLabeling.combinedLabel_inj`,
  `PaperLib.SimpleGraph.SetSequentialLabeling.ofInjective`.
- `PaperLib.SimpleGraph.IsSetSequentialDim`, `PaperLib.SimpleGraph.isSetSequentialDim_def`,
  `PaperLib.SimpleGraph.isSetSequentialDim_iff`, `PaperLib.SimpleGraph.IsSetSequential`,
  `PaperLib.SimpleGraph.isSetSequential_def`, `PaperLib.SimpleGraph.isSetSequential_iff`,
  `PaperLib.SimpleGraph.isSetSequentialDim_iff_exists_vertex_edge_labels`.
- `PaperLib.SimpleGraph.IsSetSequentialDim.card_eq`,
  `PaperLib.SimpleGraph.IsSetSequentialDim.tree_dim_eq`,
  `PaperLib.SimpleGraph.SetSequentialLabeling.compGraphIso`,
  `PaperLib.SimpleGraph.Iso.isSetSequentialDim_iff`,
  `PaperLib.SimpleGraph.Iso.isSetSequential_iff`,
  `PaperLib.SimpleGraph.SetSequentialLabeling.compLinearEquiv`.
- `PaperLib.SimpleGraph.isSetSequentialDim_starGraph_pow_two`,
  `PaperLib.SimpleGraph.isSetSequential_starGraph_of_card_pow_two`,
  `PaperLib.ZMod.IsSequentiallyTernary`, `PaperLib.ZMod.isSequentiallyTernary_def`,
  `PaperLib.ZMod.isSequentiallyTernary_iff`,
  `PaperLib.SimpleGraph.isSequentiallyTernary_iff_isSetSequentialDim_pathGraph`.
- `PaperLib.SimpleGraph.isSetSequential_pathGraph_one`,
  `PaperLib.SimpleGraph.isSetSequential_pathGraph_two`,
  `PaperLib.SimpleGraph.isSetSequential_starGraph_four`,
  `PaperLib.SimpleGraph.not_isSetSequential_pathGraph_three`.

## References

- B. D. Acharya and S. M. Hegde, *Set sequential graphs*, Natl. Acad. Sci. Lett. **8** (1985),
  no. 12, 387–390.
- A. R. Mehta and G. R. Vijayakumar, *A note on ternary sequences of strings of 0 and 1*, AKCE
  Int. J. Graphs Comb. **5** (2008), no. 2, 175–179.
- P. N. Balister, E. Győri, and R. H. Schelp, *Coloring vertices and edges of a graph by nonempty
  subsets of a set*, European J. Combin. **32** (2011), no. 4, 533–537.
-/

public section

open _root_.Finset

/-! ### 1. Binary Vector Helpers -/

namespace PaperLib.ZMod

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem two_cases (x : _root_.ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Addition in `ZMod 2` is self-canceling: `x + x = 0`. -/
theorem two_add_self (x : _root_.ZMod 2) : x + x = 0 := by
  rcases two_cases x with rfl | rfl <;> decide

attribute [local simp] two_add_self

/-- Two elements of `ZMod 2` are equal if and only if their sum is `0`. -/
theorem two_eq_iff_add_eq_zero (x y : _root_.ZMod 2) : x = y ↔ x + y = 0 := by
  rcases two_cases x with rfl | rfl <;> rcases two_cases y with rfl | rfl <;> decide

/-- Concatenation of two binary vectors `u : Fin m → ZMod 2` and `v : Fin k → ZMod 2`. -/
def vecAppend {m k : ℕ} (u : Fin m → _root_.ZMod 2) (v : Fin k → _root_.ZMod 2) :
    Fin (m + k) → _root_.ZMod 2 :=
  Fin.append u v

/-- Definitional expansion of `PaperLib.ZMod.vecAppend`. -/
theorem vecAppend_def {m k : ℕ} (u : Fin m → _root_.ZMod 2) (v : Fin k → _root_.ZMod 2) :
    vecAppend u v = Fin.append u v := by
  rw [vecAppend]

/-- Evaluating `PaperLib.ZMod.vecAppend u v` at a left index `Fin.castAdd k i` returns `u i`. -/
@[simp, grind =]
theorem vecAppend_left {m k : ℕ} (u : Fin m → _root_.ZMod 2) (v : Fin k → _root_.ZMod 2)
    (i : Fin m) :
    vecAppend u v (Fin.castAdd k i) = u i :=
  Fin.append_left u v i

/-- Evaluating `PaperLib.ZMod.vecAppend u v` at a right index `Fin.natAdd m i` returns `v i`. -/
@[simp, grind =]
theorem vecAppend_right {m k : ℕ} (u : Fin m → _root_.ZMod 2) (v : Fin k → _root_.ZMod 2)
    (i : Fin k) :
    vecAppend u v (Fin.natAdd m i) = v i :=
  Fin.append_right u v i

/-- Coordinatewise addition distributes over `PaperLib.ZMod.vecAppend`. -/
@[simp, grind =]
theorem vecAppend_add {m k : ℕ} (u₁ u₂ : Fin m → _root_.ZMod 2) (v₁ v₂ : Fin k → _root_.ZMod 2) :
    vecAppend u₁ v₁ + vecAppend u₂ v₂ = vecAppend (u₁ + u₂) (v₁ + v₂) := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- `PaperLib.ZMod.vecAppend u v` equals `0` if and only if both `u = 0` and `v = 0`. -/
@[simp, grind =]
theorem vecAppend_eq_zero_iff {m k : ℕ} (u : Fin m → _root_.ZMod 2) (v : Fin k → _root_.ZMod 2) :
    vecAppend u v = 0 ↔ u = 0 ∧ v = 0 := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  · simpa using congrFun h (Fin.castAdd k i)
  · simpa using congrFun h (Fin.natAdd m j)
  · subst hu; subst hv
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

/-- `PaperLib.ZMod.vecAppend` is injective in the pair `(u, v)`. -/
@[simp, grind =]
theorem vecAppend_inj {m k : ℕ} {u₁ u₂ : Fin m → _root_.ZMod 2} {v₁ v₂ : Fin k → _root_.ZMod 2} :
    vecAppend u₁ v₁ = vecAppend u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨hu, hv⟩ ↦ by rw [hu, hv]⟩
  · simpa using congrFun h (Fin.castAdd k i)
  · simpa using congrFun h (Fin.natAdd m j)

/-- Padding `v` with `0` on the left yields `0` if and only if `v = 0`. -/
theorem vecAppend_zero_left {m k : ℕ} (v : Fin k → _root_.ZMod 2) :
    vecAppend (0 : Fin m → _root_.ZMod 2) v = 0 ↔ v = 0 := by
  simp

/-- Padding `u` with `0` on the right yields `0` if and only if `u = 0`. -/
theorem vecAppend_zero_right {m k : ℕ} (u : Fin m → _root_.ZMod 2) :
    vecAppend u (0 : Fin k → _root_.ZMod 2) = 0 ↔ u = 0 := by
  simp

end PaperLib.ZMod

/-! ### 2. Set-Sequential Labelings -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section LabelingDefs

variable {V : Type*} (G : _root_.SimpleGraph V)

/-- Induced edge label on `G.edgeSet` from adding endpoint binary vectors in `Fin m → ZMod 2`. -/
def edgeSumLabel {m : ℕ} (f : V → Fin m → _root_.ZMod 2) (e : G.edgeSet) : Fin m → _root_.ZMod 2 :=
  Sym2.lift ⟨fun u v ↦ f u + f v, fun _ _ ↦ add_comm _ _⟩ e.1

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeSumLabel`. -/
theorem edgeSumLabel_def {m : ℕ} (f : V → Fin m → _root_.ZMod 2) (e : G.edgeSet) :
    edgeSumLabel G f e = Sym2.lift ⟨fun u v ↦ f u + f v, fun _ _ ↦ add_comm _ _⟩ e.1 := by
  rw [edgeSumLabel]

/-- Evaluation of `PaperLib.SimpleGraph.edgeSumLabel` on an explicit edge `⟨s(u, v), h⟩`. -/
@[simp, grind =]
theorem edgeSumLabel_mk {V : Type*} {G : _root_.SimpleGraph V} {m : ℕ}
    (f : V → Fin m → _root_.ZMod 2) {u v : V} (h : G.Adj u v) :
    edgeSumLabel G f ⟨s(u, v), h⟩ = f u + f v := by
  rw [edgeSumLabel_def]
  rfl

/-- Combined labeling on `V ⊕ G.edgeSet` pairing vertex labels `f` with induced edge sum labels. -/
def combinedLabel {m : ℕ} (f : V → Fin m → _root_.ZMod 2) :
    V ⊕ G.edgeSet → Fin m → _root_.ZMod 2 :=
  Sum.elim f (edgeSumLabel G f)

/-- Definitional expansion of `PaperLib.SimpleGraph.combinedLabel`. -/
theorem combinedLabel_def {m : ℕ} (f : V → Fin m → _root_.ZMod 2) :
    combinedLabel G f = Sum.elim f (edgeSumLabel G f) := by
  rw [combinedLabel]

/-- Evaluation of `PaperLib.SimpleGraph.combinedLabel` on a vertex `Sum.inl v`. -/
@[simp, grind =]
theorem combinedLabel_inl {m : ℕ} (f : V → Fin m → _root_.ZMod 2) (v : V) :
    combinedLabel G f (Sum.inl v) = f v := by
  rw [combinedLabel_def]
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.combinedLabel` on an edge `Sum.inr e`. -/
@[simp, grind =]
theorem combinedLabel_inr {m : ℕ} (f : V → Fin m → _root_.ZMod 2) (e : G.edgeSet) :
    combinedLabel G f (Sum.inr e) = edgeSumLabel G f e := by
  rw [combinedLabel_def]
  rfl

end LabelingDefs

/-- An `m`-dimensional set-sequential labeling of a simple graph `G`: a vertex assignment
`V → Fin m → ZMod 2` whose combined vertex and edge-sum labels injectively biject onto the nonzero
vectors of `Fin m → ZMod 2`. -/
@[ext]
structure SetSequentialLabeling {V : Type*} (G : _root_.SimpleGraph V) (m : ℕ) where
  /-- The binary vector assigned to each vertex of `G`. -/
  toFun : V → Fin m → _root_.ZMod 2
  /-- Every vertex and edge label is nonzero. -/
  ne_zero : ∀ x, combinedLabel G toFun x ≠ 0
  /-- Distinct vertices and edges receive distinct labels. -/
  injective : Function.Injective (combinedLabel G toFun)
  /-- Every nonzero vector in `Fin m → ZMod 2` appears as a vertex or edge label. -/
  surjective : ∀ y : Fin m → _root_.ZMod 2, y ≠ 0 → ∃ x, combinedLabel G toFun x = y

namespace SetSequentialLabeling

section BasicAPI

variable {V : Type*} {G : _root_.SimpleGraph V} {m : ℕ}

/-- `FunLike` instance coercing a set-sequential labeling to its vertex labeling function. -/
instance : FunLike (SetSequentialLabeling G m) V (Fin m → _root_.ZMod 2) where
  coe := SetSequentialLabeling.toFun
  coe_injective := fun L₁ L₂ h ↦ by cases L₁; cases L₂; congr

/-- Coercing a `SetSequentialLabeling` identifies `L.toFun` with `(L : V → Fin m → ZMod 2)`. -/
@[simp]
theorem coe_toFun (L : SetSequentialLabeling G m) : L.toFun = ⇑L := rfl

/-- Every vertex label of a set-sequential labeling is nonzero. -/
theorem vertex_ne_zero (L : SetSequentialLabeling G m) (v : V) : L v ≠ 0 :=
  L.ne_zero (Sum.inl v)

/-- Every edge label of a set-sequential labeling is nonzero. -/
theorem edgeSumLabel_ne_zero (L : SetSequentialLabeling G m) (e : G.edgeSet) :
    edgeSumLabel G L e ≠ 0 :=
  L.ne_zero (Sum.inr e)

/-- Adjacent vertices in `G` receive distinct labels under a set-sequential labeling. -/
theorem adj_ne (L : SetSequentialLabeling G m) {u v : V} (h : G.Adj u v) : L u ≠ L v := by
  intro heq
  apply L.edgeSumLabel_ne_zero ⟨s(u, v), h⟩
  rw [edgeSumLabel_mk]
  funext i
  simp [heq, PaperLib.ZMod.two_add_self]

/-- The combined vertex-and-edge labeling map `combinedLabel G L` is injective. -/
theorem combinedLabel_inj (L : SetSequentialLabeling G m) :
    Function.Injective (combinedLabel G L) :=
  L.injective

private lemma card_nonzero_fin_fun (m : ℕ) :
    Fintype.card {y : Fin m → _root_.ZMod 2 // y ≠ 0} = 2 ^ m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, _root_.ZMod.card,
    Fintype.card_fin]

/-- Constructs a `SetSequentialLabeling` on a finite graph from nonvanishing, injectivity, and
the cardinality identity `Fintype.card V + #G.edgeFinset = 2 ^ m - 1`. -/
def ofInjective [Fintype V] [DecidableRel G.Adj] (f : V → Fin m → _root_.ZMod 2)
    (hne : ∀ x, combinedLabel G f x ≠ 0)
    (hinj : Function.Injective (combinedLabel G f))
    (hcard : Fintype.card V + #G.edgeFinset = 2 ^ m - 1) :
    SetSequentialLabeling G m where
  toFun := f
  ne_zero := hne
  injective := hinj
  surjective y hy := by
    classical
    have hcard_dom :
        Fintype.card (V ⊕ G.edgeSet) = Fintype.card {z : Fin m → _root_.ZMod 2 // z ≠ 0} := by
      rw [Fintype.card_sum, _root_.SimpleGraph.card_edgeSet, hcard, card_nonzero_fin_fun]
    let e := (Fintype.equivOfCardEq hcard_dom).symm
    let g : {z : Fin m → _root_.ZMod 2 // z ≠ 0} → {z : Fin m → _root_.ZMod 2 // z ≠ 0} :=
      fun z ↦ ⟨combinedLabel G f (e z), hne (e z)⟩
    have hg : Function.Injective g := fun z₁ z₂ hz ↦
      e.injective (hinj (congrArg Subtype.val hz))
    obtain ⟨z, hz⟩ := Finite.surjective_of_injective hg ⟨y, hy⟩
    exact ⟨e z, congrArg Subtype.val hz⟩

end BasicAPI

end SetSequentialLabeling

section Predicates

variable {V : Type*} (G : _root_.SimpleGraph V)

/-- A simple graph `G` is *`m`-dimensionally set-sequential* if it admits an `m`-dimensional
set-sequential labeling. -/
def IsSetSequentialDim (m : ℕ) : Prop :=
  Nonempty (SetSequentialLabeling G m)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsSetSequentialDim`. -/
theorem isSetSequentialDim_def (m : ℕ) :
    IsSetSequentialDim G m ↔ Nonempty (SetSequentialLabeling G m) := Iff.rfl

/-- Unpacked characterization of `PaperLib.SimpleGraph.IsSetSequentialDim` in terms of
`combinedLabel`. -/
@[grind =]
theorem isSetSequentialDim_iff (m : ℕ) :
    IsSetSequentialDim G m ↔
      ∃ f : V → Fin m → _root_.ZMod 2,
        (∀ x, combinedLabel G f x ≠ 0) ∧
        Function.Injective (combinedLabel G f) ∧
        ∀ y : Fin m → _root_.ZMod 2, y ≠ 0 → ∃ x, combinedLabel G f x = y := by
  refine ⟨fun ⟨L⟩ ↦ ⟨L.toFun, L.ne_zero, L.injective, L.surjective⟩, ?_⟩
  rintro ⟨f, hne, hinj, hsurj⟩
  exact ⟨⟨f, hne, hinj, hsurj⟩⟩

/-- A simple graph `G` is *set-sequential* if it is `m`-dimensionally set-sequential for some
`m : ℕ`. -/
def IsSetSequential : Prop :=
  ∃ m : ℕ, IsSetSequentialDim G m

/-- Definitional expansion of `PaperLib.SimpleGraph.IsSetSequential`. -/
theorem isSetSequential_def : IsSetSequential G ↔ ∃ m : ℕ, IsSetSequentialDim G m := Iff.rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsSetSequential`. -/
@[grind =]
theorem isSetSequential_iff : IsSetSequential G ↔ ∃ m : ℕ, IsSetSequentialDim G m := Iff.rfl

/-- Equivalence between `IsSetSequentialDim G m` and the existence of distinct nonzero vertex and
edge labelings `(ℓV, ℓE)` hitting every nonzero vector in `Fin m → ZMod 2` with
`ℓE ⟨s(u, v), h⟩ = ℓV u + ℓV v`. -/
theorem isSetSequentialDim_iff_exists_vertex_edge_labels (m : ℕ) :
    IsSetSequentialDim G m ↔
      ∃ (ℓV : V → Fin m → _root_.ZMod 2) (ℓE : G.edgeSet → Fin m → _root_.ZMod 2),
        (∀ v, ℓV v ≠ 0) ∧
        (∀ e, ℓE e ≠ 0) ∧
        Function.Injective ℓV ∧
        Function.Injective ℓE ∧
        (∀ v e, ℓV v ≠ ℓE e) ∧
        (∀ y : Fin m → _root_.ZMod 2, y ≠ 0 → (∃ v, ℓV v = y) ∨ ∃ e, ℓE e = y) ∧
        (∀ u v (h : G.Adj u v), ℓE ⟨s(u, v), h⟩ = ℓV u + ℓV v) := by
  rw [isSetSequentialDim_iff]
  constructor
  · rintro ⟨f, hne, hinj, hsurj⟩
    refine ⟨f, edgeSumLabel G f, fun v ↦ hne (Sum.inl v), fun e ↦ hne (Sum.inr e), ?_, ?_, ?_,
      ?_, fun _ _ _ ↦ rfl⟩
    · exact fun _ _ h ↦ Sum.inl.inj (hinj h)
    · exact fun _ _ h ↦ Sum.inr.inj (hinj h)
    · intro v e h
      have h' : combinedLabel G f (Sum.inl v) = combinedLabel G f (Sum.inr e) := h
      exact absurd (hinj h') Sum.inl_ne_inr
    · intro y hy
      obtain ⟨v | e, hx⟩ := hsurj y hy
      · exact Or.inl ⟨v, hx⟩
      · exact Or.inr ⟨e, hx⟩
  · rintro ⟨ℓV, ℓE, hVne, hEne, hinjV, hinjE, hdisj, hsurj, hadj⟩
    have hEeq : edgeSumLabel G ℓV = ℓE := by
      funext ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v => exact (hadj u v he).symm
    refine ⟨ℓV, ?_, ?_, ?_⟩
    · rintro (v | e)
      · exact hVne v
      · simpa [combinedLabel_inr, hEeq] using hEne e
    · rw [combinedLabel_def, hEeq]
      exact Sum.elim_injective.mpr ⟨hinjV, hinjE, hdisj⟩
    · intro y hy
      rcases hsurj y hy with ⟨v, hv⟩ | ⟨e, he⟩
      · exact ⟨Sum.inl v, hv⟩
      · exact ⟨Sum.inr e, by simpa [combinedLabel_inr, hEeq] using he⟩

end Predicates

/-! ### 3. Cardinality, Transport, and Linear Invariance -/

section Cardinality

/-- Any finite `m`-dimensionally set-sequential graph satisfies `|V| + |E| = 2 ^ m - 1`. -/
theorem IsSetSequentialDim.card_eq {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (h : IsSetSequentialDim G m) :
    Fintype.card V + #G.edgeFinset = 2 ^ m - 1 := by
  classical
  obtain ⟨L⟩ := h
  let f : V ⊕ G.edgeSet → {y : Fin m → _root_.ZMod 2 // y ≠ 0} :=
    fun x ↦ ⟨combinedLabel G L x, L.ne_zero x⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun _ _ hxy ↦ L.injective (congrArg Subtype.val hxy), fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨x, hx⟩ := L.surjective y hy
    exact ⟨x, Subtype.ext hx⟩
  have hcard := Fintype.card_of_bijective hf_bij
  rw [Fintype.card_sum, _root_.SimpleGraph.card_edgeSet,
    SetSequentialLabeling.card_nonzero_fin_fun] at hcard
  exact hcard

/-- Any set-sequential tree on `2 ^ n` vertices requires dimension `m = n + 1`. -/
theorem IsSetSequentialDim.tree_dim_eq {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    {n m : ℕ} (hT : G.IsTree) (hn : Fintype.card V = 2 ^ n)
    (h : IsSetSequentialDim G m) : m = n + 1 := by
  classical
  have hcard := h.card_eq
  have hedge := hT.card_edgeFinset
  have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpow : 2 ^ m = 2 ^ (n + 1) := by
    rw [pow_succ]
    omega
  exact Nat.pow_right_injective (by decide : 1 < 2) hpow

end Cardinality

section TransportAndLinear

variable {V V' : Type*} {G : _root_.SimpleGraph V} {G' : _root_.SimpleGraph V'} {m : ℕ}

private lemma combinedLabel_compGraphIso (L : SetSequentialLabeling G m) (e : G' ≃g G) :
    combinedLabel G' (fun v ↦ L (e v)) =
      combinedLabel G L ∘ (e.toEquiv.sumCongr e.mapEdgeSet) := by
  funext x
  rcases x with v | ⟨ed, hed⟩
  · rfl
  · induction ed using Sym2.inductionOn with
    | _ u v =>
      have hed' : G'.Adj u v := hed
      have he' : G.Adj (e u) (e v) := e.map_adj_iff.mpr hed'
      simp only [combinedLabel_inr, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr,
        _root_.SimpleGraph.Iso.mapEdgeSet_apply, Hom.mapEdgeSet, RelEmbedding.coe_toRelHom,
        RelIso.coe_toRelEmbedding, Sym2.map_mk]
      rw [edgeSumLabel_mk (h := hed'), edgeSumLabel_mk (h := he')]

/-- Pullback of a set-sequential labeling along a graph isomorphism `e : G' ≃g G`. -/
def SetSequentialLabeling.compGraphIso (L : SetSequentialLabeling G m) (e : G' ≃g G) :
    SetSequentialLabeling G' m where
  toFun v := L (e v)
  ne_zero x := by
    rw [combinedLabel_compGraphIso]
    simpa using L.ne_zero _
  injective := by
    rw [combinedLabel_compGraphIso]
    intro x₁ x₂ hx
    exact (e.toEquiv.sumCongr e.mapEdgeSet).injective (L.injective (by simpa using hx))
  surjective y hy := by
    obtain ⟨x, hx⟩ := L.surjective y hy
    refine ⟨(e.toEquiv.sumCongr e.mapEdgeSet).symm x, ?_⟩
    rw [combinedLabel_compGraphIso, Function.comp_apply, Equiv.apply_symm_apply]
    simpa using hx

/-- Evaluating `L.compGraphIso e` at a vertex `v` returns `L (e v)`. -/
@[simp]
theorem SetSequentialLabeling.compGraphIso_apply (L : SetSequentialLabeling G m) (e : G' ≃g G)
    (v : V') :
    L.compGraphIso e v = L (e v) := by
  rw [← coe_toFun, SetSequentialLabeling.compGraphIso]

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsSetSequentialDim`. -/
theorem Iso.isSetSequentialDim_iff (e : G ≃g G') (m : ℕ) :
    IsSetSequentialDim G m ↔ IsSetSequentialDim G' m :=
  ⟨fun ⟨L⟩ ↦ ⟨L.compGraphIso e.symm⟩, fun ⟨L⟩ ↦ ⟨L.compGraphIso e⟩⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsSetSequential`. -/
theorem Iso.isSetSequential_iff (e : G ≃g G') :
    IsSetSequential G ↔ IsSetSequential G' :=
  exists_congr fun m ↦ Iso.isSetSequentialDim_iff e m

private lemma combinedLabel_compLinearEquiv (φ : SetSequentialLabeling G m)
    (L : (Fin m → _root_.ZMod 2) ≃ₗ[_root_.ZMod 2] (Fin m → _root_.ZMod 2)) :
    combinedLabel G (fun v ↦ L (φ v)) = L ∘ combinedLabel G φ := by
  funext x
  rcases x with v | ⟨ed, hed⟩
  · rfl
  · induction ed using Sym2.inductionOn with
    | _ u v =>
      have hed' : G.Adj u v := hed
      simp only [combinedLabel_inr, Function.comp_apply]
      rw [edgeSumLabel_mk (h := hed'), edgeSumLabel_mk (h := hed'), map_add]

/-- Postcomposing a set-sequential labeling with an invertible `ZMod 2`-linear map
`L : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)` yields a set-sequential labeling. -/
def SetSequentialLabeling.compLinearEquiv (φ : SetSequentialLabeling G m)
    (L : (Fin m → _root_.ZMod 2) ≃ₗ[_root_.ZMod 2] (Fin m → _root_.ZMod 2)) :
    SetSequentialLabeling G m where
  toFun v := L (φ v)
  ne_zero x := by
    rw [combinedLabel_compLinearEquiv]
    intro hx
    exact φ.ne_zero x (by simpa using L.injective (hx.trans L.map_zero.symm))
  injective := by
    rw [combinedLabel_compLinearEquiv]
    intro x₁ x₂ hx
    exact φ.injective (by simpa using L.injective hx)
  surjective y hy := by
    have hsy : L.symm y ≠ 0 := by
      intro h0
      apply hy
      have hL := congrArg L h0
      simpa using hL
    obtain ⟨x, hx⟩ := φ.surjective (L.symm y) hsy
    refine ⟨x, ?_⟩
    rw [combinedLabel_compLinearEquiv, Function.comp_apply]
    have hx' : combinedLabel G (⇑φ) x = L.symm y := by simpa using hx
    rw [hx', L.apply_symm_apply]

/-- Evaluating `φ.compLinearEquiv L` at a vertex `v` returns `L (φ v)`. -/
@[simp]
theorem SetSequentialLabeling.compLinearEquiv_apply (φ : SetSequentialLabeling G m)
    (L : (Fin m → _root_.ZMod 2) ≃ₗ[_root_.ZMod 2] (Fin m → _root_.ZMod 2)) (v : V) :
    φ.compLinearEquiv L v = L (φ v) := by
  rw [← coe_toFun, SetSequentialLabeling.compLinearEquiv]

end TransportAndLinear

/-! ### 4. Stars, Sequentially Ternary Sequences, and Concrete Witnesses -/

section Stars

/-- The star graph on `Option (Fin (2 ^ n - 1))` centered at `none` is `(n + 1)`-dimensionally
set-sequential for `1 ≤ n`. -/
theorem isSetSequentialDim_starGraph_pow_two (n : ℕ) (hn : 1 ≤ n) :
    IsSetSequentialDim (starGraph (none : Option (Fin (2 ^ n - 1)))) (n + 1) := by
  classical
  have hpow : 2 ≤ 2 ^ n := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hcardS : Fintype.card {x : Fin n → _root_.ZMod 2 // x ≠ 0} = 2 ^ n - 1 :=
    SetSequentialLabeling.card_nonzero_fin_fun n
  let e : Fin (2 ^ n - 1) ≃ {x : Fin n → _root_.ZMod 2 // x ≠ 0} :=
    (Fintype.equivFinOfCardEq hcardS).symm
  let oneVec : Fin 1 → _root_.ZMod 2 := fun _ ↦ 1
  let f : Option (Fin (2 ^ n - 1)) → Fin (n + 1) → _root_.ZMod 2
    | none => PaperLib.ZMod.vecAppend (0 : Fin n → _root_.ZMod 2) oneVec
    | some i => PaperLib.ZMod.vecAppend (e i).1 oneVec
  have hlast : ∀ v, f v (Fin.natAdd n 0) = 1 := by
    rintro (_ | i) <;> simp [f, oneVec]
  have hone : oneVec + oneVec = 0 := by
    funext j
    simp [oneVec, PaperLib.ZMod.two_add_self]
  have hedge_form :
      ∀ ed : (starGraph (none : Option (Fin (2 ^ n - 1)))).edgeSet,
        ∃ i : Fin (2 ^ n - 1),
          ed.1 = s(none, some i) ∧
          edgeSumLabel (starGraph (none : Option (Fin (2 ^ n - 1)))) f ed =
            PaperLib.ZMod.vecAppend (e i).1 0 := by
    rintro ⟨ed, hed⟩
    induction ed using Sym2.inductionOn with
    | _ u v =>
      have hed' : (starGraph (none : Option (Fin (2 ^ n - 1)))).Adj u v := hed
      have huv := hed'
      rw [starGraph_adj] at huv
      rcases huv with ⟨hne_uv, rfl | rfl⟩
      · rcases v with _ | i
        · exact absurd rfl hne_uv
        · refine ⟨i, rfl, ?_⟩
          rw [edgeSumLabel_mk (h := hed')]
          dsimp [f]
          rw [PaperLib.ZMod.vecAppend_add, zero_add, hone]
      · rcases u with _ | i
        · exact absurd rfl hne_uv
        · refine ⟨i, Sym2.eq_swap, ?_⟩
          rw [edgeSumLabel_mk (h := hed')]
          dsimp [f]
          rw [PaperLib.ZMod.vecAppend_add, add_zero, hone]
  have hne : ∀ x, combinedLabel (starGraph (none : Option (Fin (2 ^ n - 1)))) f x ≠ 0 := by
    rintro (v | ed)
    · intro hv0
      have h1 : f v (Fin.natAdd n 0) = 0 := congrFun hv0 (Fin.natAdd n 0)
      rw [hlast v] at h1
      exact absurd h1 (by decide)
    · obtain ⟨i, _, hsum⟩ := hedge_form ed
      rw [combinedLabel_inr, hsum, ne_eq, PaperLib.ZMod.vecAppend_zero_right]
      exact (e i).2
  have hinj :
      Function.Injective (combinedLabel (starGraph (none : Option (Fin (2 ^ n - 1)))) f) := by
    rintro (v₁ | ed₁) (v₂ | ed₂) heq
    · rcases v₁ with _ | i₁ <;> rcases v₂ with _ | i₂
      · rfl
      · simp only [combinedLabel_inl, f, PaperLib.ZMod.vecAppend_inj, and_true] at heq
        exact absurd heq.symm (e i₂).2
      · simp only [combinedLabel_inl, f, PaperLib.ZMod.vecAppend_inj, and_true] at heq
        exact absurd heq (e i₁).2
      · simp only [combinedLabel_inl, f, PaperLib.ZMod.vecAppend_inj, and_true] at heq
        have hi : e i₁ = e i₂ := Subtype.ext heq
        rw [e.injective hi]
    · obtain ⟨i, _, hsum⟩ := hedge_form ed₂
      have h0 := congrFun heq (Fin.natAdd n 0)
      simp only [combinedLabel_inl, combinedLabel_inr] at h0
      rw [hlast v₁, hsum, PaperLib.ZMod.vecAppend_right] at h0
      exact absurd h0 (by decide)
    · obtain ⟨i, _, hsum⟩ := hedge_form ed₁
      have h0 := congrFun heq (Fin.natAdd n 0)
      simp only [combinedLabel_inl, combinedLabel_inr] at h0
      rw [hlast v₂, hsum, PaperLib.ZMod.vecAppend_right] at h0
      exact absurd h0.symm (by decide)
    · obtain ⟨i₁, hed₁, hsum₁⟩ := hedge_form ed₁
      obtain ⟨i₂, hed₂, hsum₂⟩ := hedge_form ed₂
      simp only [combinedLabel_inr] at heq
      rw [hsum₁, hsum₂, PaperLib.ZMod.vecAppend_inj] at heq
      have hi : i₁ = i₂ := e.injective (Subtype.ext heq.1)
      subst hi
      exact congrArg Sum.inr (Subtype.ext (hed₁.trans hed₂.symm))
  have hcard :
      Fintype.card (Option (Fin (2 ^ n - 1))) +
        #(starGraph (none : Option (Fin (2 ^ n - 1)))).edgeFinset = 2 ^ (n + 1) - 1 := by
    have hV : Fintype.card (Option (Fin (2 ^ n - 1))) = 2 ^ n := by
      simp only [Fintype.card_option, Fintype.card_fin]
      omega
    have hE := (isTree_starGraph (none : Option (Fin (2 ^ n - 1)))).card_edgeFinset
    rw [hV] at hE
    rw [hV, pow_succ]
    omega
  exact ⟨SetSequentialLabeling.ofInjective f hne hinj hcard⟩

/-- Every star graph on `2 ^ n` vertices (`1 ≤ n`) is set-sequential. -/
theorem isSetSequential_starGraph_of_card_pow_two {V : Type*} [Fintype V] (r : V) (n : ℕ)
    (hn : 1 ≤ n) (hcard : Fintype.card V = 2 ^ n) : IsSetSequential (starGraph r) := by
  classical
  have hcard_compl : Fintype.card {v : V // v ≠ r} = 2 ^ n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
  let φ : {v : V // v ≠ r} ≃ Fin (2 ^ n - 1) := Fintype.equivFinOfCardEq hcard_compl
  let equiv : V ≃ Option (Fin (2 ^ n - 1)) :=
    { toFun := fun v ↦ if h : v = r then none else some (φ ⟨v, h⟩)
      invFun := fun
        | none => r
        | some i => (φ.symm i).1
      left_inv := fun v ↦ by
        by_cases h : v = r
        · simp [h]
        · simp [h]
      right_inv := fun
        | none => by simp
        | some i => by
          have hne : (φ.symm i).1 ≠ r := (φ.symm i).2
          simp [hne] }
  have heq_none : ∀ v : V, equiv v = none ↔ v = r := by
    intro v
    by_cases h : v = r <;> simp [equiv, h]
  let iso : starGraph r ≃g starGraph (none : Option (Fin (2 ^ n - 1))) :=
    { toEquiv := equiv
      map_rel_iff' := by
        intro u v
        simp only [starGraph_adj, ne_eq, equiv.injective.eq_iff, heq_none] }
  exact ⟨n + 1, (Iso.isSetSequentialDim_iff iso (n + 1)).mpr
    (isSetSequentialDim_starGraph_pow_two n hn)⟩

end Stars

end PaperLib.SimpleGraph

namespace PaperLib.ZMod

/-- A dimension `n` is *sequentially ternary* if `Fin n → ZMod 2` admits a sequence
`f : Fin (2 ^ (n - 1)) → Fin n → ZMod 2` whose terms `f i` and consecutive sums
`f j + f (j + 1)` (`j : Fin (2 ^ (n - 1) - 1)`) are all nonzero, pairwise distinct, and cover
every nonzero vector in `Fin n → ZMod 2`. -/
def IsSequentiallyTernary (n : ℕ) : Prop :=
  ∃ f : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
    (∀ i, f i ≠ 0) ∧
    (∀ j : Fin (2 ^ (n - 1) - 1),
      f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ≠ 0) ∧
    Function.Injective f ∧
    Function.Injective (fun j : Fin (2 ^ (n - 1) - 1) ↦
      f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) ∧
    (∀ i (j : Fin (2 ^ (n - 1) - 1)),
      f i ≠ f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) ∧
    (∀ y : Fin n → _root_.ZMod 2, y ≠ 0 →
      (∃ i, f i = y) ∨
      ∃ j : Fin (2 ^ (n - 1) - 1),
        f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ = y)

/-- Definitional expansion of `PaperLib.ZMod.IsSequentiallyTernary`. -/
theorem isSequentiallyTernary_def (n : ℕ) :
    IsSequentiallyTernary n ↔
      ∃ f : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
        (∀ i, f i ≠ 0) ∧
        (∀ j : Fin (2 ^ (n - 1) - 1),
          f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ≠ 0) ∧
        Function.Injective f ∧
        Function.Injective (fun j : Fin (2 ^ (n - 1) - 1) ↦
          f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) ∧
        (∀ i (j : Fin (2 ^ (n - 1) - 1)),
          f i ≠ f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) ∧
        (∀ y : Fin n → _root_.ZMod 2, y ≠ 0 →
          (∃ i, f i = y) ∨
          ∃ j : Fin (2 ^ (n - 1) - 1),
            f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ = y) :=
  Iff.rfl

/-- Logical characterization of `PaperLib.ZMod.IsSequentiallyTernary`. -/
@[grind =]
theorem isSequentiallyTernary_iff (n : ℕ) :
    IsSequentiallyTernary n ↔
      ∃ f : Fin (2 ^ (n - 1)) → Fin n → _root_.ZMod 2,
        (∀ i, f i ≠ 0) ∧
        (∀ j : Fin (2 ^ (n - 1) - 1),
          f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ≠ 0) ∧
        Function.Injective f ∧
        Function.Injective (fun j : Fin (2 ^ (n - 1) - 1) ↦
          f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) ∧
        (∀ i (j : Fin (2 ^ (n - 1) - 1)),
          f i ≠ f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩) ∧
        (∀ y : Fin n → _root_.ZMod 2, y ≠ 0 →
          (∃ i, f i = y) ∨
          ∃ j : Fin (2 ^ (n - 1) - 1),
            f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ = y) :=
  Iff.rfl

end PaperLib.ZMod

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

private def pathGraphEdgeEquiv (N : ℕ) : (pathGraph N).edgeSet ≃ Fin (N - 1) where
  toFun e :=
    ⟨Sym2.lift ⟨fun u v : Fin N ↦ min u.1 v.1, fun _ _ ↦ min_comm _ _⟩ e.1, by
      rcases e with ⟨ed, hed⟩
      induction ed using Sym2.inductionOn with
      | _ u v =>
        have hu := u.isLt
        have hv := v.isLt
        rw [mem_edgeSet, pathGraph_adj] at hed
        dsimp
        omega⟩
  invFun j :=
    ⟨s(⟨j.1, Nat.lt_of_lt_pred j.2⟩, ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩), by
      rw [mem_edgeSet, pathGraph_adj]
      exact Or.inl rfl⟩
  left_inv e := by
    rcases e with ⟨ed, hed⟩
    induction ed using Sym2.inductionOn with
    | _ u v =>
      have huLt := u.isLt
      have hvLt := v.isLt
      rw [mem_edgeSet, pathGraph_adj] at hed
      ext1
      dsimp only
      simp only [Sym2.lift_mk]
      rcases hed with huv | hvu
      · have hmin : min u.1 v.1 = u.1 := Nat.min_eq_left (by omega)
        have hu : (⟨min u.1 v.1, by simp [hmin]⟩ : Fin N) = u :=
          Fin.ext (by simp [hmin])
        have hv : (⟨min u.1 v.1 + 1, by simp [hmin, huv]⟩ : Fin N) = v :=
          Fin.ext (by simp [hmin, huv])
        rw [hu, hv]
      · have hmin : min u.1 v.1 = v.1 := Nat.min_eq_right (by omega)
        have hv : (⟨min u.1 v.1, by simp [hmin]⟩ : Fin N) = v :=
          Fin.ext (by simp [hmin])
        have hu : (⟨min u.1 v.1 + 1, by simp [hmin, hvu]⟩ : Fin N) = u :=
          Fin.ext (by simp [hmin, hvu])
        rw [hv, hu, Sym2.eq_swap]
  right_inv j := by
    ext
    simp

private lemma edgeSumLabel_pathGraphEdgeEquiv_symm {N m : ℕ} (f : Fin N → Fin m → _root_.ZMod 2)
    (j : Fin (N - 1)) :
    edgeSumLabel (pathGraph N) f ((pathGraphEdgeEquiv N).symm j) =
      f ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + f ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := rfl

/-- For `1 ≤ n`, `PaperLib.ZMod.IsSequentiallyTernary n` holds if and only if the path graph
`pathGraph (2 ^ (n - 1))` is `n`-dimensionally set-sequential. -/
theorem isSequentiallyTernary_iff_isSetSequentialDim_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    PaperLib.ZMod.IsSequentiallyTernary n ↔
      IsSetSequentialDim (pathGraph (2 ^ (n - 1))) n := by
  let N := 2 ^ (n - 1)
  let eqE := pathGraphEdgeEquiv N
  constructor
  · rw [PaperLib.ZMod.isSequentiallyTernary_iff]
    rintro ⟨f, hf_ne, he_ne, hf_inj, he_inj, hdisj, -⟩
    have hpow : 2 ^ n = 2 * N := by
      dsimp [N]
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hE : #(pathGraph N).edgeFinset + 1 = N := by
      have ht : (pathGraph N).IsTree := isTree_pathGraph.mpr (pow_ne_zero (n - 1) (by decide))
      simpa [Fintype.card_fin] using ht.card_edgeFinset
    have hcard : Fintype.card (Fin N) + #(pathGraph N).edgeFinset = 2 ^ n - 1 := by
      rw [Fintype.card_fin]
      omega
    refine ⟨SetSequentialLabeling.ofInjective f ?_ ?_ hcard⟩
    · rintro (i | e)
      · exact hf_ne i
      · rw [combinedLabel_inr, ← eqE.symm_apply_apply e, edgeSumLabel_pathGraphEdgeEquiv_symm]
        exact he_ne (eqE e)
    · rw [combinedLabel_def, Sum.elim_injective]
      refine ⟨hf_inj, fun e₁ e₂ heq ↦ ?_, fun i e heq ↦ ?_⟩
      · rw [← eqE.symm_apply_apply e₁, ← eqE.symm_apply_apply e₂,
          edgeSumLabel_pathGraphEdgeEquiv_symm, edgeSumLabel_pathGraphEdgeEquiv_symm] at heq
        exact eqE.injective (he_inj heq)
      · rw [← eqE.symm_apply_apply e, edgeSumLabel_pathGraphEdgeEquiv_symm] at heq
        exact hdisj i (eqE e) heq
  · rw [PaperLib.ZMod.isSequentiallyTernary_iff, isSetSequentialDim_iff_exists_vertex_edge_labels]
    rintro ⟨ℓV, ℓE, hVne, hEne, hinjV, hinjE, hdisj, hsurj, hadj⟩
    have hEeq : ∀ j : Fin (N - 1),
        ℓE (eqE.symm j) =
          ℓV ⟨j.1, Nat.lt_of_lt_pred j.2⟩ + ℓV ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ := by
      intro j
      exact hadj _ _ (eqE.symm j).2
    refine ⟨ℓV, hVne, fun j ↦ ?_, hinjV, fun j₁ j₂ hj ↦ ?_, fun i j ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← hEeq j]
      exact hEne (eqE.symm j)
    · dsimp only at hj
      rw [← hEeq j₁, ← hEeq j₂] at hj
      exact eqE.symm.injective (hinjE hj)
    · rw [← hEeq j]
      exact hdisj i (eqE.symm j)
    · rcases hsurj y hy with ⟨i, hi⟩ | ⟨e, he⟩
      · exact Or.inl ⟨i, hi⟩
      · refine Or.inr ⟨eqE e, ?_⟩
        rw [← hEeq (eqE e), eqE.symm_apply_apply]
        exact he

section Witnesses

/-- Concrete positive witness: `pathGraph 1` is set-sequential (in dimension `1`). -/
theorem isSetSequential_pathGraph_one : IsSetSequential (pathGraph 1) := by
  refine ⟨1, ⟨SetSequentialLabeling.ofInjective (fun _ _ ↦ 1) ?_ ?_ ?_⟩⟩
  · rintro (v | ⟨ed, hed⟩)
    · intro h
      have h1 : (1 : _root_.ZMod 2) = 0 := congrFun h 0
      exact absurd h1 (by decide)
    · induction ed using Sym2.inductionOn with
      | _ u v =>
        rw [mem_edgeSet, pathGraph_adj] at hed
        omega
  · rintro (v₁ | ⟨ed₁, hed₁⟩) (v₂ | ⟨ed₂, hed₂⟩) _
    · exact congrArg Sum.inl (Subsingleton.elim v₁ v₂)
    · induction ed₂ using Sym2.inductionOn with
      | _ u v =>
        rw [mem_edgeSet, pathGraph_adj] at hed₂
        omega
    · induction ed₁ using Sym2.inductionOn with
      | _ u v =>
        rw [mem_edgeSet, pathGraph_adj] at hed₁
        omega
    · induction ed₁ using Sym2.inductionOn with
      | _ u v =>
        rw [mem_edgeSet, pathGraph_adj] at hed₁
        omega
  · have hE : #(pathGraph 1).edgeFinset + 1 = 1 := by
      simpa using (isTree_pathGraph_add_one 0).card_edgeFinset
    have hpow : 2 ^ 1 - 1 = 1 := rfl
    rw [Fintype.card_fin, hpow]
    omega

/-- Concrete positive witness: `pathGraph 2` is set-sequential (in dimension `2`). -/
theorem isSetSequential_pathGraph_two : IsSetSequential (pathGraph 2) := by
  let f : Fin 2 → Fin 2 → _root_.ZMod 2 := fun i j ↦ if i = j then 1 else 0
  have hedge : ∀ ed : (pathGraph 2).edgeSet,
      ed.1 = s((0 : Fin 2), 1) ∧ edgeSumLabel (pathGraph 2) f ed = fun _ ↦ 1 := by
    rintro ⟨ed, hed⟩
    induction ed using Sym2.inductionOn with
    | _ u v =>
      have hed' : (pathGraph 2).Adj u v := hed
      have huv := hed'
      rw [pathGraph_adj] at huv
      have heq1 : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
        fin_cases u <;> fin_cases v <;> simp at huv ⊢
      rcases heq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨rfl, ?_⟩
        rw [edgeSumLabel_mk (h := hed')]
        funext j; fin_cases j <;> decide
      · refine ⟨Sym2.eq_swap, ?_⟩
        rw [edgeSumLabel_mk (h := hed')]
        funext j; fin_cases j <;> decide
  refine ⟨2, ⟨SetSequentialLabeling.ofInjective f ?_ ?_ ?_⟩⟩
  · rintro (v | ed)
    · fin_cases v
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 1) (by decide)
    · obtain ⟨_, hsum⟩ := hedge ed
      rw [combinedLabel_inr, hsum]
      intro h
      exact absurd (congrFun h 0) (by decide)
  · rintro (v₁ | ed₁) (v₂ | ed₂) heq
    · fin_cases v₁ <;> fin_cases v₂
      · rfl
      · exact absurd (congrFun heq 0) (by decide)
      · exact absurd (congrFun heq 0) (by decide)
      · rfl
    · obtain ⟨_, hsum⟩ := hedge ed₂
      simp only [combinedLabel_inl, combinedLabel_inr, hsum] at heq
      fin_cases v₁
      · exact absurd (congrFun heq 1) (by decide)
      · exact absurd (congrFun heq 0) (by decide)
    · obtain ⟨_, hsum⟩ := hedge ed₁
      simp only [combinedLabel_inl, combinedLabel_inr, hsum] at heq
      fin_cases v₂
      · exact absurd (congrFun heq 1) (by decide)
      · exact absurd (congrFun heq 0) (by decide)
    · obtain ⟨h1, _⟩ := hedge ed₁
      obtain ⟨h2, _⟩ := hedge ed₂
      exact congrArg Sum.inr (Subtype.ext (h1.trans h2.symm))
  · have hE : #(pathGraph 2).edgeFinset + 1 = 2 := by
      simpa using (isTree_pathGraph_add_one 1).card_edgeFinset
    have hpow : 2 ^ 2 - 1 = 3 := rfl
    rw [Fintype.card_fin, hpow]
    omega

/-- Concrete positive witness: the claw `K_{1,3}` (`starGraph (0 : Fin 4)`) is set-sequential. -/
theorem isSetSequential_starGraph_four : IsSetSequential (starGraph (0 : Fin 4)) :=
  isSetSequential_starGraph_of_card_pow_two (0 : Fin 4) 2 (by decide) (by simp)

/-- Concrete negative witness: `pathGraph 3` is not set-sequential (`3 + 2 = 5 ≠ 2 ^ m - 1`). -/
theorem not_isSetSequential_pathGraph_three : ¬ IsSetSequential (pathGraph 3) := by
  rintro ⟨m, hm⟩
  have hcard := hm.card_eq
  have hE : #(pathGraph 3).edgeFinset + 1 = 3 := by
    simpa using (isTree_pathGraph_add_one 2).card_edgeFinset
  rw [Fintype.card_fin] at hcard
  have hpow : 2 ^ m = 6 := by omega
  by_cases hle : m ≤ 2
  · have hle4 : 2 ^ m ≤ (2 : ℕ) ^ 2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
    omega
  · have hge8 : (2 : ℕ) ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega

end Witnesses

end PaperLib.SimpleGraph
