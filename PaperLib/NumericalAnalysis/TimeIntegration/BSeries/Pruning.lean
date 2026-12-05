module

public import PaperLib.NumericalAnalysis.TimeIntegration.BSeries.RootedTree

import Mathlib.Data.Fintype.Perm

/-!
# Subtree Poset, Connes--Kreimer Pruning, and Automorphism Orbits

Root-preserving arborescence embeddings, ancestor-closed rooted sub-arborescences, complement
forests, the subtree partial order on unlabelled Butcher trees, Connes--Kreimer / Butcher pruning,
free automorphism-group orbits on embeddings, and the symmetric cherry-tree benchmark.

## Main declarations

- `PaperLib.NumericalAnalysis.BSeries.RootEmbedding`,
  `PaperLib.NumericalAnalysis.BSeries.FiniteArborescence.IsRootedSubarborescence`,
  `PaperLib.NumericalAnalysis.BSeries.FiniteArborescence.inducedArborescence`,
  `PaperLib.NumericalAnalysis.BSeries.rootedSubarborescencesOf`,
  `PaperLib.NumericalAnalysis.BSeries.FiniteArborescence.descendantArborescence`,
  `PaperLib.NumericalAnalysis.BSeries.FiniteArborescence.orphanedRoots`,
  `PaperLib.NumericalAnalysis.BSeries.complementForest`,
  `PaperLib.NumericalAnalysis.BSeries.forestOrder_complementForest_add_card`:
  root-preserving embeddings, rooted sub-arborescences, orphaned roots, and induced complement
  forests.
- `PaperLib.NumericalAnalysis.BSeries.instPartialOrderRootedTree`,
  `PaperLib.NumericalAnalysis.BSeries.subtreesOf`, `PaperLib.NumericalAnalysis.BSeries.pruning`,
  `PaperLib.NumericalAnalysis.BSeries.pruningOpt`,
  `PaperLib.NumericalAnalysis.BSeries.embeddingPruningSum`,
  `PaperLib.NumericalAnalysis.BSeries.card_rootEmbedding_eq`,
  `PaperLib.NumericalAnalysis.BSeries.pruning_toRootedTree_eq_sum`,
  `PaperLib.NumericalAnalysis.BSeries.embeddingPruningSum_eq_symmetry_smul_pruning`,
  `PaperLib.NumericalAnalysis.BSeries.pruning_eq_inv_symmetry_smul_embeddingPruningSum`,
  `PaperLib.NumericalAnalysis.BSeries.pruning_self`,
  `PaperLib.NumericalAnalysis.BSeries.pruning_tau`,
  `PaperLib.NumericalAnalysis.BSeries.pruning_tau_eq_children`,
  `PaperLib.NumericalAnalysis.BSeries.forestEval_pruning_tau`: subtree partial order,
  Connes--Kreimer pruning, free automorphism orbit formulas, and base identities.
- `PaperLib.NumericalAnalysis.BSeries.cherryTree`,
  `PaperLib.NumericalAnalysis.BSeries.order_cherryTree`,
  `PaperLib.NumericalAnalysis.BSeries.symmetryNat_cherryTree`,
  `PaperLib.NumericalAnalysis.BSeries.pruning_cherryTree_self`,
  `PaperLib.NumericalAnalysis.BSeries.embeddingPruningSum_cherryTree_self`,
  `PaperLib.NumericalAnalysis.BSeries.embeddingPruningSum_cherryTree_ne_pruning`: symmetric
  cherry-tree benchmark showing the automorphism-orbit divisor `σ([τ²]) = 2`.
-/

public section
noncomputable section
open scoped Finset

namespace PaperLib.NumericalAnalysis.BSeries

/-! ### Root-Preserving Embeddings Between Finite Out-Arborescences -/

/-- An injective root- and edge-preserving vertex map from `T'` into `T`. -/
structure RootEmbedding {V' V : Type*} [Fintype V'] [Fintype V]
    (T' : FiniteArborescence V') (T : FiniteArborescence V) where
  /-- Underlying vertex map `V' → V`. -/
  toFun : V' → V
  /-- Injectivity of the vertex map. -/
  injective' : Function.Injective toFun
  /-- Preservation of the distinguished root vertex. -/
  map_root' : toFun T'.root = T.root
  /-- Preservation of directed edges. -/
  map_edge' : ∀ ⦃u' v' : V'⦄, T'.edge u' v' → T.edge (toFun u') (toFun v')

namespace RootEmbedding
section Basic
variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
  {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂} {T₃ : FiniteArborescence V₃}

/-- Coercion of a `RootEmbedding` to its underlying vertex function. -/
instance instCoeFun : CoeFun (RootEmbedding T₁ T₂) (fun _ ↦ V₁ → V₂) := ⟨RootEmbedding.toFun⟩

/-- Every `RootEmbedding` is injective on vertices. -/
theorem injective (π : RootEmbedding T₁ T₂) : Function.Injective π := π.injective'

@[grind =] theorem apply_eq_iff_eq (π : RootEmbedding T₁ T₂) {u v : V₁} :
    π u = π v ↔ u = v := π.injective.eq_iff

@[simp, grind =] theorem map_root (π : RootEmbedding T₁ T₂) : π T₁.root = T₂.root := π.map_root'

/-- Every `RootEmbedding` preserves directed edges. -/
theorem map_edge (π : RootEmbedding T₁ T₂) {u v : V₁} (h : T₁.edge u v) : T₂.edge (π u) (π v) :=
  π.map_edge' h

@[simp, grind =] theorem map_edge_iff (π : RootEmbedding T₁ T₂) {u v : V₁} :
    T₂.edge (π u) (π v) ↔ T₁.edge u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ π.map_edge h⟩
  have hv : v ≠ T₁.root := fun hvr ↦ T₂.ne_root_of_edge h (by rw [hvr, π.map_root])
  obtain ⟨u₀, hu₀, -⟩ := T₁.unique_parent v hv
  exact π.injective (T₂.edge_left_unique h (π.map_edge hu₀)) ▸ hu₀

/-- Every `RootEmbedding` preserves directed path reachability. -/
theorem map_reflTransGen (π : RootEmbedding T₁ T₂) {u v : V₁}
    (h : Relation.ReflTransGen T₁.edge u v) : Relation.ReflTransGen T₂.edge (π u) (π v) := by
  induction h with | refl => exact .refl | tail _ he ih => exact ih.tail (π.map_edge he)

@[ext] theorem ext {π₁ π₂ : RootEmbedding T₁ T₂} (h : ∀ v, π₁ v = π₂ v) : π₁ = π₂ := by
  cases π₁; cases π₂; congr; funext v; exact h v

/-- Finite-type instance on `RootEmbedding T₁ T₂`. -/
instance instFintype : Fintype (RootEmbedding T₁ T₂) :=
  have : Finite (RootEmbedding T₁ T₂) :=
    Finite.of_injective (fun π : RootEmbedding T₁ T₂ ↦ (π : V₁ → V₂)) fun _ _ h ↦ ext (congrFun h)
  Fintype.ofFinite _

/-- Identity root-preserving embedding on a finite out-arborescence. -/
def refl (T : FiniteArborescence V₁) : RootEmbedding T T :=
  ⟨id, Function.injective_id, rfl, fun _ _ h ↦ h⟩

@[simp, grind =] theorem refl_apply (T : FiniteArborescence V₁) (v : V₁) : refl T v = v := by rfl

/-- Composition `(π₂.comp π₁) v = π₂ (π₁ v)` of root-preserving embeddings. -/
def comp (π₂ : RootEmbedding T₂ T₃) (π₁ : RootEmbedding T₁ T₂) : RootEmbedding T₁ T₃ :=
  ⟨fun v ↦ π₂ (π₁ v), π₂.injective.comp π₁.injective, by rw [π₁.map_root, π₂.map_root],
    fun _ _ h ↦ π₂.map_edge (π₁.map_edge h)⟩

@[simp, grind =] theorem comp_apply (π₂ : RootEmbedding T₂ T₃) (π₁ : RootEmbedding T₁ T₂)
    (v : V₁) : π₂.comp π₁ v = π₂ (π₁ v) := by rfl

@[simp] theorem comp_refl (π : RootEmbedding T₁ T₂) : π.comp (refl T₁) = π := by ext; rfl

@[simp] theorem refl_comp (π : RootEmbedding T₁ T₂) : (refl T₂).comp π = π := by ext; rfl

/-- Associativity of `RootEmbedding.comp`. -/
theorem comp_assoc {V₄ : Type*} [Fintype V₄] {T₄ : FiniteArborescence V₄}
    (π₃ : RootEmbedding T₃ T₄) (π₂ : RootEmbedding T₂ T₃) (π₁ : RootEmbedding T₁ T₂) :
    (π₃.comp π₂).comp π₁ = π₃.comp (π₂.comp π₁) := by ext; rfl

/-- The image of `π` as a `Finset V₂`, constructed without `DecidableEq V₂`. -/
def rangeFinset (π : RootEmbedding T₁ T₂) : Finset V₂ := Finset.univ.map ⟨π, π.injective⟩

@[simp, grind =] theorem mem_rangeFinset (π : RootEmbedding T₁ T₂) {v : V₂} :
    v ∈ π.rangeFinset ↔ ∃ u : V₁, π u = v := by simp [rangeFinset]

@[simp, grind =] theorem card_rangeFinset (π : RootEmbedding T₁ T₂) :
    #π.rangeFinset = Fintype.card V₁ := by simp [rangeFinset]

@[simp, grind =] theorem image_univ_eq_rangeFinset [DecidableEq V₂] (π : RootEmbedding T₁ T₂) :
    Finset.univ.image π = π.rangeFinset := by ext v; simp

end Basic
end RootEmbedding

/-- View an `ArborescenceEquiv` as a `RootEmbedding`. -/
def ArborescenceEquiv.toRootEmbedding {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂}
    (e : ArborescenceEquiv T₁ T₂) : RootEmbedding T₁ T₂ :=
  ⟨e, e.injective, e.map_root, fun _ _ h ↦ e.map_edge_iff.mpr h⟩

/-- Coercion from `ArborescenceEquiv` to `RootEmbedding`. -/
instance ArborescenceEquiv.instCoeRootEmbedding {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂} :
    Coe (ArborescenceEquiv T₁ T₂) (RootEmbedding T₁ T₂) := ⟨ArborescenceEquiv.toRootEmbedding⟩

@[simp, grind =] theorem ArborescenceEquiv.toRootEmbedding_apply {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂}
    (e : ArborescenceEquiv T₁ T₂) (v : V₁) : e.toRootEmbedding v = e v := by rfl

namespace RootEmbedding
section Congr
variable {V₁' V₂' V₁ V₂ : Type*} [Fintype V₁'] [Fintype V₂'] [Fintype V₁] [Fintype V₂]
  {T₁' : FiniteArborescence V₁'} {T₂' : FiniteArborescence V₂'}
  {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂}

/-- Equivalence of root-preserving embedding spaces induced by `ArborescenceEquiv`s. -/
def congr (e' : ArborescenceEquiv T₁' T₂') (e : ArborescenceEquiv T₁ T₂) :
    RootEmbedding T₁' T₁ ≃ RootEmbedding T₂' T₂ where
  toFun π := e.toRootEmbedding.comp (π.comp e'.symm.toRootEmbedding)
  invFun π := e.symm.toRootEmbedding.comp (π.comp e'.toRootEmbedding)
  left_inv π := by ext v; simp
  right_inv π := by ext v; simp

@[simp, grind =] theorem congr_apply (e' : ArborescenceEquiv T₁' T₂')
    (e : ArborescenceEquiv T₁ T₂) (π : RootEmbedding T₁' T₁) (v : V₂') :
    congr e' e π v = e (π (e'.symm v)) := by rfl

@[simp] theorem congr_symm (e' : ArborescenceEquiv T₁' T₂') (e : ArborescenceEquiv T₁ T₂) :
    (congr e' e).symm = congr e'.symm e.symm := by ext π v; simp [congr]

end Congr
end RootEmbedding

/-! ### Rooted Sub-Arborescences, Descendant Arborescences, and Complement Forests -/

namespace FiniteArborescence
section Subarborescence
variable {V : Type*} [Fintype V]

/-- A finite vertex subset `W` of `T` is a rooted sub-arborescence if `T.root ∈ W` and `W` is
ancestor-closed under directed edges of `T`. -/
def IsRootedSubarborescence (T : FiniteArborescence V) (W : Finset V) : Prop :=
  T.root ∈ W ∧ ∀ ⦃u v : V⦄, T.edge u v → v ∈ W → u ∈ W

@[grind =] theorem isRootedSubarborescence_iff {T : FiniteArborescence V} {W : Finset V} :
    T.IsRootedSubarborescence W ↔ T.root ∈ W ∧ ∀ ⦃u v : V⦄, T.edge u v → v ∈ W → u ∈ W :=
  Iff.rfl

/-- Every rooted sub-arborescence contains `T.root`. -/
theorem IsRootedSubarborescence.root_mem {T : FiniteArborescence V} {W : Finset V}
    (hW : T.IsRootedSubarborescence W) : T.root ∈ W := hW.1

/-- Ancestor-closure along a single directed edge. -/
theorem IsRootedSubarborescence.mem_of_edge {T : FiniteArborescence V} {W : Finset V}
    (hW : T.IsRootedSubarborescence W) {u v : V} (he : T.edge u v) (hv : v ∈ W) : u ∈ W :=
  hW.2 he hv

/-- Ancestor-closure along any finite directed path. -/
theorem IsRootedSubarborescence.mem_of_reflTransGen {T : FiniteArborescence V} {W : Finset V}
    (hW : T.IsRootedSubarborescence W) {u v : V}
    (huv : Relation.ReflTransGen T.edge u v) (hv : v ∈ W) : u ∈ W := by
  induction huv with | refl => exact hv | tail _ he ih => exact ih (hW.2 he hv)

/-- Any descendant of a vertex outside `W` also lies outside `W`. -/
theorem IsRootedSubarborescence.notMem_of_reflTransGen {T : FiniteArborescence V} {W : Finset V}
    (hW : T.IsRootedSubarborescence W) {u v : V} (hu : u ∉ W)
    (huv : Relation.ReflTransGen T.edge u v) : v ∉ W :=
  fun hv ↦ hu (hW.mem_of_reflTransGen huv hv)

/-- The full vertex set `Finset.univ` is always a rooted sub-arborescence of `T`. -/
theorem isRootedSubarborescence_univ (T : FiniteArborescence V) :
    T.IsRootedSubarborescence Finset.univ := ⟨Finset.mem_univ _, fun _ _ _ _ ↦ Finset.mem_univ _⟩

/-- The singleton `{T.root}` is always a rooted sub-arborescence of `T`. -/
theorem isRootedSubarborescence_singleton_root (T : FiniteArborescence V) :
    T.IsRootedSubarborescence {T.root} :=
  ⟨Finset.mem_singleton_self _, fun _ _ he hv ↦
    (T.ne_root_of_edge he (Finset.mem_singleton.mp hv)).elim⟩

/-- The induced finite out-arborescence `G(W)` on a rooted sub-arborescence `W` of `T`. -/
def inducedArborescence (T : FiniteArborescence V) (W : Finset V)
    (hW : T.IsRootedSubarborescence W) : FiniteArborescence ↥W where
  root := ⟨T.root, hW.1⟩
  parent v :=
    match h : T.parent v.1 with
    | none => none
    | some u => some ⟨u, hW.2 (T.edge_iff_parent_eq_some.mpr h) v.2⟩
  parent_eq_none_iff v := by
    split
    · rename_i h; simpa [Subtype.ext_iff] using (T.parent_eq_none_iff v.1).mp h
    · rename_i u h
      simp only [reduceCtorEq, false_iff]
      intro hv; rw [congrArg Subtype.val hv, T.parent_root] at h; exact absurd h (by simp)
  reachable' v := by
    have hstep : ∀ (a b : ↥W), T.edge a.1 b.1 →
        (match h : T.parent b.1 with
          | none => none
          | some u => some ⟨u, hW.2 (T.edge_iff_parent_eq_some.mpr h) b.2⟩) = some a := by
      intro a b hab
      have hp : T.parent b.1 = some a.1 := T.edge_iff_parent_eq_some.mp hab
      split
      · rename_i hnone; rw [hnone] at hp; exact absurd hp (by simp)
      · rename_i u hsome
        congr 1; exact Subtype.ext (Option.some.inj (hsome.symm.trans hp))
    have hlift : ∀ x, Relation.ReflTransGen T.edge T.root x → ∀ hx : x ∈ W,
        Relation.ReflTransGen (fun a b : ↥W ↦
          (match h : T.parent b.1 with
            | none => none
            | some u => some ⟨u, hW.2 (T.edge_iff_parent_eq_some.mpr h) b.2⟩) = some a)
          ⟨T.root, hW.1⟩ ⟨x, hx⟩ := fun x hr ↦ by
      induction hr with
      | refl => intro _; exact .refl
      | tail _ he ih => intro hx; exact (ih (hW.2 he hx)).tail (hstep _ _ he)
    exact hlift v.1 (T.reachable v.1) v.2

@[simp, grind =] theorem inducedArborescence_root (T : FiniteArborescence V) (W : Finset V)
    (hW : T.IsRootedSubarborescence W) :
    (T.inducedArborescence W hW).root = ⟨T.root, hW.root_mem⟩ := by rfl

@[simp, grind =] theorem inducedArborescence_edge (T : FiniteArborescence V) (W : Finset V)
    (hW : T.IsRootedSubarborescence W) (u v : ↥W) :
    (T.inducedArborescence W hW).edge u v ↔ T.edge u.1 v.1 := by
  rw [edge_iff_parent_eq_some, edge_iff_parent_eq_some]
  change (match h : T.parent v.1 with
    | none => none
    | some w => some ⟨w, hW.2 (T.edge_iff_parent_eq_some.mpr h) v.2⟩) = some u ↔ _
  split
  · rename_i hnone; simp [hnone]
  · rename_i w hsome; simp [hsome, Subtype.ext_iff]

/-- Canonical inclusion of `T.inducedArborescence W hW` into `T` as a `RootEmbedding`. -/
def inducedEmbedding (T : FiniteArborescence V) (W : Finset V)
    (hW : T.IsRootedSubarborescence W) : RootEmbedding (T.inducedArborescence W hW) T :=
  ⟨Subtype.val, Subtype.val_injective, rfl,
    fun _ _ h ↦ (T.inducedArborescence_edge W hW _ _).mp h⟩

@[simp, grind =] theorem inducedEmbedding_apply (T : FiniteArborescence V) (W : Finset V)
    (hW : T.IsRootedSubarborescence W) (w : ↥W) : T.inducedEmbedding W hW w = w.1 := by rfl

@[simp] theorem rangeFinset_inducedEmbedding (T : FiniteArborescence V) (W : Finset V)
    (hW : T.IsRootedSubarborescence W) : (T.inducedEmbedding W hW).rangeFinset = W := by
  ext v; simp

/-- Finite-type instance on `{v : V // Relation.ReflTransGen T.edge c v}`. -/
instance instFintypeDescendant (T : FiniteArborescence V) (c : V) :
    Fintype {v : V // Relation.ReflTransGen T.edge c v} :=
  @Subtype.fintype V (Relation.ReflTransGen T.edge c) (fun _ ↦ Classical.propDecidable _) _

private def descendantSubParent (T : FiniteArborescence V) (c : V)
    (v : {w : V // Relation.ReflTransGen T.edge c w}) :
    Option {w : V // Relation.ReflTransGen T.edge c w} := by
  classical
  exact if hv : v.1 = c then none
    else match h : T.parent v.1 with
      | none => none
      | some u => some ⟨u, T.reflTransGen_of_edge_of_ne v.2 (T.edge_iff_parent_eq_some.mpr h) hv⟩

private lemma descendantSubParent_eq_some_iff (T : FiniteArborescence V) (c : V)
    (u v : {w : V // Relation.ReflTransGen T.edge c w}) :
    descendantSubParent T c v = some u ↔ T.edge u.1 v.1 := by
  classical
  rw [edge_iff_parent_eq_some]
  unfold descendantSubParent
  by_cases hv : v.1 = c
  · rw [dite_eq_left hv]
    exact ⟨by simp, fun h ↦ by
      have he : T.edge u.1 v.1 := T.edge_iff_parent_eq_some.mpr h
      rw [hv] at he; exact (T.not_reflTransGen_of_edge he u.2).elim⟩
  · rw [dite_eq_right hv]
    split
    · rename_i hnone; simp [hnone]
    · rename_i w hsome; simp [hsome, Subtype.ext_iff]

/-- The descendant sub-arborescence `T_c` of `T` rooted at `c : V`. -/
def descendantArborescence (T : FiniteArborescence V) (c : V) :
    FiniteArborescence {v : V // Relation.ReflTransGen T.edge c v} where
  root := ⟨c, .refl⟩
  parent := descendantSubParent T c
  parent_eq_none_iff v := by
    classical
    unfold descendantSubParent
    by_cases hv : v.1 = c
    · rw [dite_eq_left hv]; exact ⟨fun _ ↦ Subtype.ext hv, fun _ ↦ rfl⟩
    · rw [dite_eq_right hv]
      split
      · rename_i hnone
        exfalso; have hvr := (T.parent_eq_none_iff v.1).mp hnone
        cases hvr ▸ v.2 with
        | refl => exact hv hvr
        | tail _ he => exact T.root_inDegree_zero _ he
      · exact ⟨by simp, fun hEq ↦ (hv (congrArg Subtype.val hEq)).elim⟩
  reachable' v := by
    have hlift : ∀ (x : V) (hx : Relation.ReflTransGen T.edge c x),
        Relation.ReflTransGen
          (fun a b : {w : V // Relation.ReflTransGen T.edge c w} ↦
            descendantSubParent T c b = some a)
          ⟨c, .refl⟩ ⟨x, hx⟩ := fun x hx ↦ by
      induction hx with
      | refl => exact .refl
      | tail _ he ih => exact ih.tail ((descendantSubParent_eq_some_iff T c _ _).mpr he)
    exact hlift v.1 v.2

@[simp, grind =] theorem descendantArborescence_root (T : FiniteArborescence V) (c : V) :
    (T.descendantArborescence c).root = ⟨c, .refl⟩ := by rfl

@[simp, grind =] theorem descendantArborescence_edge (T : FiniteArborescence V) (c : V)
    (u v : {w : V // Relation.ReflTransGen T.edge c w}) :
    (T.descendantArborescence c).edge u v ↔ T.edge u.1 v.1 := by
  rw [edge_iff_parent_eq_some]; exact descendantSubParent_eq_some_iff T c u v

/-- The finite set `R(V \ W)` of orphaned roots outside `W` whose parent in `T` lies in `W`. -/
def orphanedRoots (T : FiniteArborescence V) (W : Finset V) : Finset V := by
  classical exact Finset.univ.filter fun c : V ↦ c ∉ W ∧ ∃ u ∈ W, T.edge u c

@[simp, grind =] theorem mem_orphanedRoots {T : FiniteArborescence V} {W : Finset V} {c : V} :
    c ∈ T.orphanedRoots W ↔ c ∉ W ∧ ∃ u ∈ W, T.edge u c := by
  classical simp [orphanedRoots]

@[simp, grind =] theorem orphanedRoots_univ (T : FiniteArborescence V) :
    T.orphanedRoots Finset.univ = ∅ := by ext c; simp

/-- The orphaned roots of `{T.root}` are precisely the immediate children of `T.root`. -/
theorem mem_orphanedRoots_singleton_root {T : FiniteArborescence V} {c : V} :
    c ∈ T.orphanedRoots {T.root} ↔ T.edge T.root c := by
  rw [mem_orphanedRoots]
  exact ⟨fun ⟨_, u, hu, he⟩ ↦ Finset.mem_singleton.mp hu ▸ he,
    fun he ↦ ⟨fun hc ↦ T.ne_root_of_edge he (Finset.mem_singleton.mp hc),
      T.root, Finset.mem_singleton_self _, he⟩⟩

private lemma reflTransGen_total_of_common_descendant (T : FiniteArborescence V)
    {c₁ c₂ v : V} (h₁ : Relation.ReflTransGen T.edge c₁ v)
    (h₂ : Relation.ReflTransGen T.edge c₂ v) :
    Relation.ReflTransGen T.edge c₁ c₂ ∨ Relation.ReflTransGen T.edge c₂ c₁ := by
  induction h₁ with
  | refl => exact Or.inr h₂
  | @tail w y _ hwy ih =>
    cases h₂ with
    | refl => exact Or.inl (.tail ‹_› hwy)
    | tail hc₂w' hw'y => exact ih (T.edge_left_unique hwy hw'y ▸ hc₂w')

/-- When `W` is a rooted sub-arborescence of `T`, every vertex `v ∉ W` has a unique orphaned-root
ancestor `c ∈ T.orphanedRoots W`. -/
theorem existsUnique_orphanedRoot_of_notMem {T : FiniteArborescence V} {W : Finset V}
    (hW : T.IsRootedSubarborescence W) {v : V} (hv : v ∉ W) :
    ∃! c : V, c ∈ T.orphanedRoots W ∧ Relation.ReflTransGen T.edge c v := by
  have hex : ∀ (d : ℕ) (x : V), T.depth x = d → x ∉ W →
      ∃ c : V, c ∈ T.orphanedRoots W ∧ Relation.ReflTransGen T.edge c x := fun d ↦ by
    induction d with
    | zero => intro x hd hx; exact (hx (T.depth_eq_zero_iff.mp hd ▸ hW.1)).elim
    | succ d ih =>
      intro x hd hx
      obtain ⟨u, hux, -⟩ := T.unique_parent x fun hr ↦ hx (hr ▸ hW.1)
      have hdu : T.depth u = d := by have := T.depth_succ_of_edge hux; omega
      by_cases hu : u ∈ W
      · exact ⟨x, mem_orphanedRoots.mpr ⟨hx, u, hu, hux⟩, .refl⟩
      · obtain ⟨c, hc, hcu⟩ := ih u hdu hu; exact ⟨c, hc, hcu.tail hux⟩
  obtain ⟨c, hc, hcv⟩ := hex (T.depth v) v rfl hv
  refine ⟨c, ⟨hc, hcv⟩, fun c' ⟨hc', hc'v⟩ ↦ ?_⟩
  rcases T.reflTransGen_total_of_common_descendant hc'v hcv with hcc | hcc
  · by_contra hne
    obtain ⟨_, u, huW, huc⟩ := mem_orphanedRoots.mp hc
    exact (mem_orphanedRoots.mp hc').1
      (hW.mem_of_reflTransGen (T.reflTransGen_of_edge_of_ne hcc huc (Ne.symm hne)) huW)
  · by_contra hne
    obtain ⟨_, u', hu'W, hu'c'⟩ := mem_orphanedRoots.mp hc'
    exact (mem_orphanedRoots.mp hc).1
      (hW.mem_of_reflTransGen (T.reflTransGen_of_edge_of_ne hcc hu'c' hne) hu'W)

end Subarborescence
end FiniteArborescence

/-- The finite set `\mathcal{S}(t', T)` of rooted sub-arborescences `W ⊆ V` of `T` whose induced
arborescence `G(W)` has isomorphism class `t'`. -/
def rootedSubarborescencesOf {V : Type*} [Fintype V] (t' : RootedTree)
    (T : FiniteArborescence V) : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter fun W ↦
    ∃ hW : T.IsRootedSubarborescence W, (T.inducedArborescence W hW).toRootedTree = t'

@[simp, grind =] theorem mem_rootedSubarborescencesOf {V : Type*} [Fintype V] {t' : RootedTree}
    {T : FiniteArborescence V} {W : Finset V} :
    W ∈ rootedSubarborescencesOf t' T ↔
      ∃ hW : T.IsRootedSubarborescence W, (T.inducedArborescence W hW).toRootedTree = t' := by
  classical simp [rootedSubarborescencesOf]

/-- The induced complement forest `G(V \ W)` of `W` in `T`. -/
def complementForest {V : Type*} [Fintype V] (T : FiniteArborescence V) (W : Finset V) : Forest :=
  (T.orphanedRoots W).val.map fun c ↦ (T.descendantArborescence c).toRootedTree

/-- Definitional unfolding of `complementForest`. -/
theorem complementForest_def {V : Type*} [Fintype V] (T : FiniteArborescence V) (W : Finset V) :
    complementForest T W =
      (T.orphanedRoots W).val.map fun c ↦ (T.descendantArborescence c).toRootedTree := by rfl

@[simp, grind =] theorem complementForest_univ {V : Type*} [Fintype V]
    (T : FiniteArborescence V) : complementForest T Finset.univ = 0 := by
  simp [complementForest_def]

/-- Map over `Finset.univ : Finset ↥s` equals map over `s.val` (public helper for downstream
assignment proofs). -/
theorem multiset_map_finset_attach_coe {α β : Type*} (s : Finset α) (f : α → β) :
    ((Finset.univ : Finset ↥s).val.map fun x : ↥s ↦ f x.1) = s.val.map f := by
  have h1 : (Finset.univ : Finset ↥s).val = s.attach.val := rfl
  have hval : Multiset.map Subtype.val s.attach.val = s.val := by
    rw [Finset.attach_val]; exact Multiset.attach_map_val s.val
  have h2 := congrArg (Multiset.map f) hval
  rw [Multiset.map_map] at h2
  exact h1 ▸ h2

/-- Removing the singleton `{T.root}` from `T` leaves `T.toRootedTree.children`. -/
@[simp, grind =] theorem complementForest_singleton_root {V : Type*} [Fintype V]
    (T : FiniteArborescence V) : complementForest T {T.root} = T.toRootedTree.children := by
  let R := T.orphanedRoots {T.root}
  let G := FiniteArborescence.graftFamily fun c : ↥R ↦ T.descendantArborescence c.1
  have hf_bij : Function.Bijective
      (fun x : Unit ⊕ Σ c : ↥R, {v : V // Relation.ReflTransGen T.edge c.1 v} ↦
        match x with | Sum.inl _ => T.root | Sum.inr ⟨_, d⟩ => d.1) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro (⟨⟩ | ⟨c₁, d₁⟩) (⟨⟩ | ⟨c₂, d₂⟩) h
      · rfl
      · exact (T.not_reflTransGen_of_edge
          (FiniteArborescence.mem_orphanedRoots_singleton_root.mp c₂.2)
          (by simpa [← h] using d₂.2)).elim
      · exact (T.not_reflTransGen_of_edge
          (FiniteArborescence.mem_orphanedRoots_singleton_root.mp c₁.2)
          (by simpa [h] using d₁.2)).elim
      · change d₁.1 = d₂.1 at h
        have hv : d₁.1 ≠ T.root := fun hr ↦ T.not_reflTransGen_of_edge
          (FiniteArborescence.mem_orphanedRoots_singleton_root.mp c₁.2) (hr ▸ d₁.2)
        obtain ⟨_, _, huniq⟩ := T.existsUnique_root_child_of_ne_root hv
        have hc : c₁ = c₂ := Subtype.ext ((huniq c₁.1
          ⟨FiniteArborescence.mem_orphanedRoots_singleton_root.mp c₁.2, d₁.2⟩).trans
          (huniq c₂.1 ⟨FiniteArborescence.mem_orphanedRoots_singleton_root.mp c₂.2, h ▸ d₂.2⟩).symm)
        subst hc; have hd_eq : d₁ = d₂ := Subtype.ext h; rw [hd_eq]
    · classical
      by_cases hv : v = T.root
      · exact ⟨Sum.inl (), hv.symm⟩
      · obtain ⟨c, ⟨hc, hcv⟩, -⟩ := T.existsUnique_root_child_of_ne_root hv
        exact ⟨Sum.inr ⟨⟨c, FiniteArborescence.mem_orphanedRoots_singleton_root.mpr hc⟩,
          ⟨v, hcv⟩⟩, rfl⟩
  have hequiv : Nonempty (ArborescenceEquiv G T) := by
    refine ⟨{ toEquiv := Equiv.ofBijective _ hf_bij, map_edge_iff' := ?_ }⟩
    rintro (⟨⟩ | ⟨c₁, d₁⟩) (⟨⟩ | ⟨c₂, d₂⟩)
    · simp [G, T.irrefl]
    · simp only [G, FiniteArborescence.graftFamily_edge_inl_inr,
        FiniteArborescence.descendantArborescence_root, Equiv.ofBijective_apply]
      refine ⟨fun hd ↦ ?_, fun he ↦ Subtype.ext ?_⟩
      · have hval : d₂.1 = c₂.1 := congrArg Subtype.val hd
        rw [hval]; exact FiniteArborescence.mem_orphanedRoots_singleton_root.mp c₂.2
      · obtain ⟨_, _, huniq⟩ := T.existsUnique_root_child_of_ne_root (T.ne_root_of_edge he)
        exact (huniq d₂.1 ⟨he, .refl⟩).trans
          (huniq c₂.1 ⟨FiniteArborescence.mem_orphanedRoots_singleton_root.mp c₂.2, d₂.2⟩).symm
    · simp [G, T.root_inDegree_zero]
    · simp only [G, FiniteArborescence.graftFamily_edge_inr_inr,
        FiniteArborescence.descendantArborescence_edge, Equiv.ofBijective_apply]
      refine ⟨fun ⟨hc, he⟩ ↦ by subst hc; exact he, fun he ↦ ?_⟩
      obtain ⟨_, _, huniq⟩ := T.existsUnique_root_child_of_ne_root (T.ne_root_of_edge he)
      have hc : c₁ = c₂ := Subtype.ext ((huniq c₁.1
        ⟨FiniteArborescence.mem_orphanedRoots_singleton_root.mp c₁.2, d₁.2.tail he⟩).trans
        (huniq c₂.1 ⟨FiniteArborescence.mem_orphanedRoots_singleton_root.mp c₂.2, d₂.2⟩).symm)
      subst hc; exact ⟨rfl, he⟩
  have htree : G.toRootedTree = T.toRootedTree := (nonempty_arborescenceEquiv_iff G T).mp hequiv
  rw [← htree, toRootedTree_graftFamily, children_graft, complementForest_def]
  exact (multiset_map_finset_attach_coe R fun c ↦ (T.descendantArborescence c).toRootedTree).symm

/-- When `W` is a rooted sub-arborescence of `T`,
`forestOrder (complementForest T W) + #W = Fintype.card V`. -/
theorem forestOrder_complementForest_add_card {V : Type*} [Fintype V]
    (T : FiniteArborescence V) {W : Finset V} (hW : T.IsRootedSubarborescence W) :
    forestOrder (complementForest T W) + #W = Fintype.card V := by
  let R := T.orphanedRoots W
  have hbij : Function.Bijective
      (fun x : ↥W ⊕ Σ c : ↥R, {v : V // Relation.ReflTransGen T.edge c.1 v} ↦
        match x with | Sum.inl w => w.1 | Sum.inr ⟨_, d⟩ => d.1) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro (w₁ | ⟨c₁, d₁⟩) (w₂ | ⟨c₂, d₂⟩) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (hW.notMem_of_reflTransGen (FiniteArborescence.mem_orphanedRoots.mp c₂.2).1 d₂.2
          (by simp [← h])).elim
      · exact (hW.notMem_of_reflTransGen (FiniteArborescence.mem_orphanedRoots.mp c₁.2).1 d₁.2
          (by simp [h])).elim
      · change d₁.1 = d₂.1 at h
        have hv : d₁.1 ∉ W :=
          hW.notMem_of_reflTransGen (FiniteArborescence.mem_orphanedRoots.mp c₁.2).1 d₁.2
        obtain ⟨_, _, huniq⟩ := T.existsUnique_orphanedRoot_of_notMem hW hv
        have hc : c₁ = c₂ := Subtype.ext
          ((huniq c₁.1 ⟨c₁.2, d₁.2⟩).trans (huniq c₂.1 ⟨c₂.2, h ▸ d₂.2⟩).symm)
        subst hc; have hd_eq : d₁ = d₂ := Subtype.ext h; rw [hd_eq]
    · classical
      by_cases hv : v ∈ W
      · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
      · obtain ⟨c, ⟨hc, hcv⟩, -⟩ := T.existsUnique_orphanedRoot_of_notMem hW hv
        exact ⟨Sum.inr ⟨⟨c, hc⟩, ⟨v, hcv⟩⟩, rfl⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective _ hbij)
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma] at hcard
  have hsum : forestOrder (complementForest T W) =
      ∑ c : ↥R, Fintype.card {v : V // Relation.ReflTransGen T.edge c.1 v} := by
    rw [forestOrder_def, complementForest_def, Multiset.map_map]
    simp_rw [Function.comp_apply, order_toRootedTree]
    exact congrArg Multiset.sum
      (multiset_map_finset_attach_coe R
        fun c ↦ Fintype.card {v : V // Relation.ReflTransGen T.edge c v}).symm
  omega

/-! ### Orbit Bijection, Subtree Poset, and Connes--Kreimer Pruning -/

namespace RootEmbedding
section InducedAndOrbits
variable {V' V : Type*} [Fintype V'] [Fintype V]
  {T' : FiniteArborescence V'} {T : FiniteArborescence V}

/-- Every `RootEmbedding` has ancestor-closed range `π.rangeFinset` in `T`. -/
theorem isRootedSubarborescence_rangeFinset (π : RootEmbedding T' T) :
    T.IsRootedSubarborescence π.rangeFinset := by
  refine ⟨π.mem_rangeFinset.mpr ⟨T'.root, π.map_root⟩, fun u w he hw ↦ ?_⟩
  obtain ⟨v', rfl⟩ := π.mem_rangeFinset.mp hw
  have hv' : v' ≠ T'.root := fun h ↦ T.ne_root_of_edge he (by rw [h, π.map_root])
  obtain ⟨u', hu', -⟩ := T'.unique_parent v' hv'
  exact π.mem_rangeFinset.mpr ⟨u', (T.edge_left_unique he (π.map_edge hu')).symm⟩

/-- Every `RootEmbedding` has ancestor-closed image `Finset.univ.image π` in `T`. -/
theorem isRootedSubarborescence_image_univ [DecidableEq V] (π : RootEmbedding T' T) :
    T.IsRootedSubarborescence (Finset.univ.image π) := by
  rw [π.image_univ_eq_rangeFinset]; exact π.isRootedSubarborescence_rangeFinset

/-- Every `RootEmbedding` restricts to an `ArborescenceEquiv` onto `T.inducedArborescence`. -/
def equivInduced (π : RootEmbedding T' T) :
    ArborescenceEquiv T'
      (T.inducedArborescence π.rangeFinset π.isRootedSubarborescence_rangeFinset) where
  toEquiv := Equiv.ofBijective (fun v' ↦ ⟨π v', π.mem_rangeFinset.mpr ⟨v', rfl⟩⟩)
    ⟨fun _ _ h ↦ π.injective (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ by
      obtain ⟨v', rfl⟩ := π.mem_rangeFinset.mp hw; exact ⟨v', rfl⟩⟩
  map_edge_iff' := by
    intro u v; rw [FiniteArborescence.inducedArborescence_edge]; exact π.map_edge_iff.symm

@[simp, grind =] theorem equivInduced_apply_coe (π : RootEmbedding T' T) (v' : V') :
    (π.equivInduced v' : V) = π v' := by rfl

/-- The range `π.rangeFinset` belongs to `rootedSubarborescencesOf T'.toRootedTree T`. -/
theorem rangeFinset_mem_rootedSubarborescencesOf (π : RootEmbedding T' T) :
    π.rangeFinset ∈ rootedSubarborescencesOf T'.toRootedTree T :=
  mem_rootedSubarborescencesOf.mpr ⟨π.isRootedSubarborescence_rangeFinset,
    ((nonempty_arborescenceEquiv_iff _ _).mp ⟨π.equivInduced⟩).symm⟩

/-- The image `Finset.univ.image π` belongs to `rootedSubarborescencesOf T'.toRootedTree T`. -/
theorem image_univ_mem_rootedSubarborescencesOf [DecidableEq V] (π : RootEmbedding T' T) :
    Finset.univ.image π ∈ rootedSubarborescencesOf T'.toRootedTree T := by
  rw [π.image_univ_eq_rangeFinset]; exact π.rangeFinset_mem_rootedSubarborescencesOf

/-- Freeness of the right action `(π, φ) ↦ π.comp φ` of `ArborescenceAut T'`. -/
theorem comp_aut_inj (π : RootEmbedding T' T) {φ₁ φ₂ : ArborescenceAut T'}
    (h : π.comp (φ₁ : RootEmbedding T' T') = π.comp (φ₂ : RootEmbedding T' T')) : φ₁ = φ₂ := by
  ext v'; exact π.injective (congrArg (fun ψ : RootEmbedding T' T ↦ ψ v') h)

@[simp] theorem rangeFinset_comp_aut (π : RootEmbedding T' T) (φ : ArborescenceAut T') :
    (π.comp (φ : RootEmbedding T' T')).rangeFinset = π.rangeFinset := by
  ext v; simp only [mem_rangeFinset, comp_apply, ArborescenceEquiv.toRootEmbedding_apply]
  exact ⟨fun ⟨u', hu'⟩ ↦ ⟨φ u', hu'⟩, fun ⟨u', hu'⟩ ↦ ⟨φ.symm u', by simpa using hu'⟩⟩

/-- Two `RootEmbedding`s have the same image iff they differ by an `ArborescenceAut T'`. -/
theorem rangeFinset_eq_iff {π₁ π₂ : RootEmbedding T' T} :
    π₁.rangeFinset = π₂.rangeFinset ↔
      ∃ φ : ArborescenceAut T', π₂ = π₁.comp (φ : RootEmbedding T' T') := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ ↦ by rw [hφ, rangeFinset_comp_aut]⟩
  let e₁ := π₁.equivInduced
  let e₂ : ArborescenceEquiv T'
      (T.inducedArborescence π₁.rangeFinset π₁.isRootedSubarborescence_rangeFinset) :=
    ⟨π₂.equivInduced.toEquiv.trans (Equiv.subtypeEquivRight fun v ↦ by rw [h]),
      by intro u v; rw [FiniteArborescence.inducedArborescence_edge]; exact π₂.map_edge_iff.symm⟩
  refine ⟨e₂.trans e₁.symm, ?_⟩; ext v'
  simp only [comp_apply, ArborescenceEquiv.toRootEmbedding_apply, ArborescenceEquiv.trans_apply]
  change π₂ v' = (e₁ (e₁.symm (e₂ v')) : V); rw [ArborescenceEquiv.apply_symm_apply]; rfl

end InducedAndOrbits
end RootEmbedding

/-- Right-action orbit setoid of `ArborescenceAut T'` on `RootEmbedding T' T`. -/
def rootEmbeddingOrbitSetoid {V' V : Type*} [Fintype V'] [Fintype V]
    (T' : FiniteArborescence V') (T : FiniteArborescence V) : Setoid (RootEmbedding T' T) where
  r π₁ π₂ := ∃ φ : ArborescenceAut T', π₂ = π₁.comp (φ : RootEmbedding T' T')
  iseqv :=
    { refl := fun π ↦ ⟨ArborescenceEquiv.refl T', by ext v; simp⟩
      symm := fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, by ext v'; simp [hφ]⟩
      trans := fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ ↦ ⟨φ₂.trans φ₁, by ext v'; simp [h₁, h₂]⟩ }

/-- Bijection between `ArborescenceAut T'`-orbits of `RootEmbedding T' T` and
`rootedSubarborescencesOf T'.toRootedTree T`. -/
def rootEmbeddingQuotientEquiv {V' V : Type*} [Fintype V'] [Fintype V]
    (T' : FiniteArborescence V') (T : FiniteArborescence V) :
    Quotient (rootEmbeddingOrbitSetoid T' T) ≃ ↥(rootedSubarborescencesOf T'.toRootedTree T) := by
  refine Equiv.ofBijective
    (Quotient.lift (fun π : RootEmbedding T' T ↦
      ⟨π.rangeFinset, π.rangeFinset_mem_rootedSubarborescencesOf⟩)
      fun _ _ h ↦ Subtype.ext (RootEmbedding.rangeFinset_eq_iff.mpr h)) ⟨?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | h π₁ =>
    induction q₂ using Quotient.inductionOn with | h π₂ =>
    exact Quotient.sound (RootEmbedding.rangeFinset_eq_iff.mp (congrArg Subtype.val h))
  · rintro ⟨W, hWmem⟩
    obtain ⟨hW, htree⟩ := mem_rootedSubarborescencesOf.mp hWmem
    obtain ⟨e⟩ := (nonempty_arborescenceEquiv_iff T' (T.inducedArborescence W hW)).mpr htree.symm
    let π : RootEmbedding T' T := (T.inducedEmbedding W hW).comp e.toRootEmbedding
    refine ⟨Quotient.mk _ π, Subtype.ext ?_⟩
    rw [Finset.ext_iff]; intro v; change v ∈ π.rangeFinset ↔ v ∈ W; rw [π.mem_rangeFinset]
    exact ⟨fun ⟨u', hu'⟩ ↦ hu' ▸ (e u').2,
      fun hv ↦ ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩⟩

private lemma exists_rootEmbedding_of_mem_rootedSubarborescencesOf {V' V : Type*}
    [Fintype V'] [Fintype V] (T' : FiniteArborescence V') (T : FiniteArborescence V)
    {W : Finset V} (hWmem : W ∈ rootedSubarborescencesOf T'.toRootedTree T) :
    ∃ π : RootEmbedding T' T, π.rangeFinset = W := by
  obtain ⟨q, hq⟩ := (rootEmbeddingQuotientEquiv T' T).surjective ⟨W, hWmem⟩
  induction q using Quotient.inductionOn with | h π => exact ⟨π, congrArg Subtype.val hq⟩

private lemma card_fiber_rangeFinset {V' V : Type*} [Fintype V'] [Fintype V]
    [DecidableEq (Finset V)] (T' : FiniteArborescence V') (T : FiniteArborescence V)
    {W : Finset V} (hW : W ∈ rootedSubarborescencesOf T'.toRootedTree T) :
    #(Finset.univ.filter fun π : RootEmbedding T' T ↦ π.rangeFinset = W) =
      T'.toRootedTree.symmetryNat := by
  obtain ⟨π₀, rfl⟩ := exists_rootEmbedding_of_mem_rootedSubarborescencesOf T' T hW
  rw [← card_arborescenceAut_eq_symmetryNat T', ← Finset.card_univ]; symm
  refine Finset.card_bij (fun (φ : ArborescenceAut T') _ ↦ π₀.comp (φ : RootEmbedding T' T'))
    (fun φ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, π₀.rangeFinset_comp_aut φ⟩)
    (fun _ _ _ _ h ↦ π₀.comp_aut_inj h) fun π hπ ↦ ?_
  obtain ⟨φ, hφ⟩ := RootEmbedding.rangeFinset_eq_iff.mp (Finset.mem_filter.mp hπ).2.symm
  exact ⟨φ, Finset.mem_univ _, hφ.symm⟩

/-- `Fintype.card (RootEmbedding T' T)` equals
`#(rootedSubarborescencesOf T'.toRootedTree T) * T'.toRootedTree.symmetryNat`. -/
theorem card_rootEmbedding_eq {V' V : Type*} [Fintype V'] [Fintype V]
    (T' : FiniteArborescence V') (T : FiniteArborescence V) :
    Fintype.card (RootEmbedding T' T) =
      #(rootedSubarborescencesOf T'.toRootedTree T) * T'.toRootedTree.symmetryNat := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := RootEmbedding.rangeFinset) (t := rootedSubarborescencesOf T'.toRootedTree T)
    (fun π _ ↦ π.rangeFinset_mem_rootedSubarborescencesOf)]
  rw [Finset.sum_congr rfl fun W hW ↦ card_fiber_rangeFinset T' T hW,
    Finset.sum_const, smul_eq_mul]

/-- Partial order on `RootedTree` given by root-preserving embeddability `t' ≤ t`. -/
instance instPartialOrderRootedTree : PartialOrder RootedTree where
  le t' t := Nonempty (RootEmbedding t'.toArborescence t.toArborescence)
  le_refl t := ⟨RootEmbedding.refl _⟩
  le_trans _ _ _ := fun ⟨π₁⟩ ⟨π₂⟩ ↦ ⟨π₂.comp π₁⟩
  le_antisymm t₁ t₂ := fun ⟨π₁⟩ ⟨π₂⟩ ↦ by
    have hcard : Fintype.card t₁.Vertex = Fintype.card t₂.Vertex :=
      le_antisymm (Fintype.card_le_of_injective π₁ π₁.injective)
        (Fintype.card_le_of_injective π₂ π₂.injective)
    have hbij : Function.Bijective π₁ :=
      (Fintype.bijective_iff_injective_and_card π₁).mpr ⟨π₁.injective, hcard⟩
    simpa using (nonempty_arborescenceEquiv_iff _ _).mp
      ⟨{ toEquiv := Equiv.ofBijective π₁ hbij, map_edge_iff' := π₁.map_edge_iff.symm }⟩

/-- Definitional characterization of `t' ≤ t` via `RootEmbedding`. -/
theorem le_def {t' t : RootedTree} :
    t' ≤ t ↔ Nonempty (RootEmbedding t'.toArborescence t.toArborescence) := Iff.rfl

/-- For any `T'`, `T`, `T'.toRootedTree ≤ T.toRootedTree ↔ Nonempty (RootEmbedding T' T)`. -/
theorem le_iff_nonempty_rootEmbedding {V' V : Type*} [Fintype V'] [Fintype V]
    (T' : FiniteArborescence V') (T : FiniteArborescence V) :
    T'.toRootedTree ≤ T.toRootedTree ↔ Nonempty (RootEmbedding T' T) := by
  obtain ⟨e'⟩ := nonempty_arborescenceEquiv_toArborescence T'
  obtain ⟨e⟩ := nonempty_arborescenceEquiv_toArborescence T
  exact Equiv.nonempty_congr (RootEmbedding.congr e'.symm e.symm)

/-- `t'` is a subtree of `T.toRootedTree` iff `rootedSubarborescencesOf t' T` is nonempty. -/
theorem le_iff_nonempty_rootedSubarborescencesOf {V : Type*} [Fintype V]
    (t' : RootedTree) (T : FiniteArborescence V) :
    t' ≤ T.toRootedTree ↔ (rootedSubarborescencesOf t' T).Nonempty := by
  have hle : t' ≤ T.toRootedTree ↔ Nonempty (RootEmbedding t'.toArborescence T) := by
    have h := le_iff_nonempty_rootEmbedding t'.toArborescence T
    rwa [toRootedTree_toArborescence] at h
  rw [hle]
  refine ⟨fun ⟨π⟩ ↦ ⟨π.rangeFinset, ?_⟩, fun ⟨_, hW⟩ ↦ ?_⟩
  · have h := π.rangeFinset_mem_rootedSubarborescencesOf; rwa [toRootedTree_toArborescence] at h
  · obtain ⟨π, _⟩ := exists_rootEmbedding_of_mem_rootedSubarborescencesOf
      t'.toArborescence T (by rwa [toRootedTree_toArborescence])
    exact ⟨π⟩

/-- The single-vertex tree `tau` is the minimum element of `RootedTree`. -/
@[simp] theorem tau_le (t : RootedTree) : tau ≤ t := by
  have hsub : Subsingleton tau.Vertex :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [card_vertex, order_tau])
  exact ⟨⟨fun _ ↦ t.toArborescence.root, fun _ _ _ ↦ Subsingleton.elim _ _, rfl,
    fun u' v' he ↦ (tau.toArborescence.irrefl u' (Subsingleton.elim v' u' ▸ he)).elim⟩⟩

/-- Subtree embeddability `t' ≤ t` is monotone with respect to vertex order. -/
theorem order_le_of_le {t' t : RootedTree} (h : t' ≤ t) : t'.order ≤ t.order := by
  obtain ⟨π⟩ := h; simpa [card_vertex] using Fintype.card_le_of_injective π π.injective

/-- Every proper subtree `t' < t` has strictly smaller vertex order than `t`. -/
theorem order_lt_of_lt {t' t : RootedTree} (h : t' < t) : t'.order < t.order := by
  refine lt_of_le_of_ne (order_le_of_le h.le) fun heq ↦ h.ne ?_
  obtain ⟨π⟩ := h.le
  have hbij : Function.Bijective π :=
    (Fintype.bijective_iff_injective_and_card π).mpr ⟨π.injective, by simpa [card_vertex] using heq⟩
  simpa using (nonempty_arborescenceEquiv_iff _ _).mp
    ⟨{ toEquiv := Equiv.ofBijective π hbij, map_edge_iff' := π.map_edge_iff.symm }⟩

/-- The finite lower interval `{t' : RootedTree | t' ≤ t}` of all subtrees of `t`. -/
def subtreesOf (t : RootedTree) : Finset RootedTree := by
  classical exact (treesLeOrder t.order).filter (· ≤ t)

@[simp, grind =] theorem mem_subtreesOf {t' t : RootedTree} : t' ∈ subtreesOf t ↔ t' ≤ t := by
  classical simp only [subtreesOf, Finset.mem_filter, mem_treesLeOrder]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨order_le_of_le h, h⟩⟩

/-- Connes--Kreimer / Butcher pruning `t \ t' ∈ ForestSpace`. -/
def pruning (t t' : RootedTree) : ForestSpace :=
  ∑ W ∈ rootedSubarborescencesOf t' t.toArborescence, ofForest (complementForest t.toArborescence W)

/-- Definitional unfolding of `pruning`. -/
theorem pruning_def (t t' : RootedTree) :
    pruning t t' =
      ∑ W ∈ rootedSubarborescencesOf t' t.toArborescence,
        ofForest (complementForest t.toArborescence W) := by rfl

/-- Extended pruning `pruningOpt t` on `Option RootedTree`. -/
def pruningOpt (t : RootedTree) : Option RootedTree → ForestSpace
  | none => ofTree t
  | some t' => pruning t t'

/-- Definitional unfolding of `pruningOpt`. -/
theorem pruningOpt_def (t : RootedTree) :
    pruningOpt t = fun | none => ofTree t | some t' => pruning t t' := by rfl

@[simp, grind =] theorem pruningOpt_none (t : RootedTree) : pruningOpt t none = ofTree t := by rfl

@[simp, grind =] theorem pruningOpt_some (t t' : RootedTree) :
    pruningOpt t (some t') = pruning t t' := by rfl

/-- Unquotiented sum of complement forests over all `π : RootEmbedding T' T`. -/
def embeddingPruningSum {V' V : Type*} [Fintype V'] [Fintype V]
    (T' : FiniteArborescence V') (T : FiniteArborescence V) : ForestSpace :=
  ∑ π : RootEmbedding T' T, ofForest (complementForest T π.rangeFinset)

/-- Definitional unfolding of `embeddingPruningSum`. -/
theorem embeddingPruningSum_def {V' V : Type*} [Fintype V'] [Fintype V]
    (T' : FiniteArborescence V') (T : FiniteArborescence V) :
    embeddingPruningSum T' T =
      ∑ π : RootEmbedding T' T, ofForest (complementForest T π.rangeFinset) := by rfl

/-- Over `[DecidableEq V]`, `embeddingPruningSum T' T` uses `Finset.univ.image π`. -/
theorem embeddingPruningSum_eq_sum_image {V' V : Type*} [Fintype V'] [Fintype V] [DecidableEq V]
    (T' : FiniteArborescence V') (T : FiniteArborescence V) :
    embeddingPruningSum T' T =
      ∑ π : RootEmbedding T' T, ofForest (complementForest T (Finset.univ.image π)) := by
  simp [embeddingPruningSum_def]

private lemma complementForest_map_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂}
    (e : ArborescenceEquiv T₁ T₂) (W : Finset V₁) :
    complementForest T₂ (W.map e.toEquiv.toEmbedding) = complementForest T₁ W := by
  have horph : T₂.orphanedRoots (W.map e.toEquiv.toEmbedding) =
      (T₁.orphanedRoots W).map e.toEquiv.toEmbedding := by
    ext v₂; obtain ⟨v₁, rfl⟩ := e.surjective v₂
    simp only [FiniteArborescence.mem_orphanedRoots, Finset.mem_map_equiv]
    refine ⟨fun ⟨hv, u₂, hu₂, he⟩ ↦ ⟨hv, e.symm u₂, by simpa using hu₂, ?_⟩,
      fun ⟨hv, u₁, hu₁, he⟩ ↦ ⟨hv, e u₁, by simpa using hu₁, ?_⟩⟩
    · have he' := e.symm.map_edge_iff.mpr he
      change T₁.edge (e.symm u₂) (e.symm (e v₁)) at he'; simpa using he'
    · have he' := e.map_edge_iff.mpr he; simpa using he'
  rw [complementForest_def, complementForest_def, horph, Finset.map_val, Multiset.map_map]
  congr 1; funext c; apply (nonempty_arborescenceEquiv_iff _ _).mp
  exact ⟨{ toEquiv :=
             { toFun := fun d ↦ ⟨e.symm d.1, by
                 have h := e.symm.map_reflTransGen_iff.mpr d.2
                 change Relation.ReflTransGen T₁.edge (e.symm (e c)) (e.symm d.1) at h
                 rwa [e.symm_apply_apply] at h⟩
               invFun := fun d ↦ ⟨e d.1, e.map_reflTransGen_iff.mpr d.2⟩
               left_inv := fun d ↦ Subtype.ext (e.apply_symm_apply d.1)
               right_inv := fun d ↦ Subtype.ext (e.symm_apply_apply d.1) }
           map_edge_iff' := by
             intro u v; simp only [FiniteArborescence.descendantArborescence_edge]
             exact e.symm.map_edge_iff' }⟩

private lemma isRootedSubarborescence_map_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂}
    (e : ArborescenceEquiv T₁ T₂) {W : Finset V₁} (hW : T₁.IsRootedSubarborescence W) :
    T₂.IsRootedSubarborescence (W.map e.toEquiv.toEmbedding) := by
  refine ⟨Finset.mem_map.mpr ⟨T₁.root, hW.1, e.map_root⟩, fun u₂ v₂ he hv₂ ↦ ?_⟩
  obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_map.mp hv₂
  refine Finset.mem_map.mpr ⟨e.symm u₂, hW.2 ?_ hv₁, e.apply_symm_apply u₂⟩
  have he' := e.symm.map_edge_iff.mpr he
  change T₁.edge (e.symm u₂) (e.symm (e v₁)) at he'; rwa [e.symm_apply_apply] at he'

private lemma inducedArborescence_map_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : FiniteArborescence V₁} {T₂ : FiniteArborescence V₂}
    (e : ArborescenceEquiv T₁ T₂) {W : Finset V₁} (hW : T₁.IsRootedSubarborescence W) :
    (T₂.inducedArborescence (W.map e.toEquiv.toEmbedding)
      (isRootedSubarborescence_map_equiv e hW)).toRootedTree =
      (T₁.inducedArborescence W hW).toRootedTree := by
  symm; apply (nonempty_arborescenceEquiv_iff _ _).mp
  exact ⟨{ toEquiv :=
             { toFun := fun w ↦ ⟨e w.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩
               invFun := fun w ↦ ⟨e.symm w.1, by simpa using w.2⟩
               left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
               right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
           map_edge_iff' := by
             intro u v; simp only [FiniteArborescence.inducedArborescence_edge]
             exact e.map_edge_iff' }⟩

/-- Isomorphism invariance of Connes--Kreimer pruning. -/
theorem pruning_toRootedTree_eq_sum {V : Type*} [Fintype V] (T : FiniteArborescence V)
    (t' : RootedTree) :
    pruning T.toRootedTree t' =
      ∑ W ∈ rootedSubarborescencesOf t' T, ofForest (complementForest T W) := by
  obtain ⟨e⟩ := nonempty_arborescenceEquiv_toArborescence T
  refine Finset.sum_bij (fun W _ ↦ W.map e.symm.toEquiv.toEmbedding) ?_ ?_ ?_ fun W _ ↦
    (congrArg ofForest (complementForest_map_equiv e.symm W)).symm
  · intro W hW; obtain ⟨hW₁, htree⟩ := mem_rootedSubarborescencesOf.mp hW
    exact mem_rootedSubarborescencesOf.mpr
      ⟨isRootedSubarborescence_map_equiv e.symm hW₁,
        (inducedArborescence_map_equiv e.symm hW₁).trans htree⟩
  · intro _ _ _ _ h; ext v; simpa using Finset.ext_iff.mp h (e.symm v)
  · intro W₂ hW₂; obtain ⟨hW₂', htree⟩ := mem_rootedSubarborescencesOf.mp hW₂
    refine ⟨W₂.map e.toEquiv.toEmbedding, mem_rootedSubarborescencesOf.mpr
      ⟨isRootedSubarborescence_map_equiv e hW₂',
        (inducedArborescence_map_equiv e hW₂').trans htree⟩, by ext v; simp⟩

/-- Free automorphism orbit formula: `embeddingPruningSum T' T = σ(T') • pruning T T'`. -/
theorem embeddingPruningSum_eq_symmetry_smul_pruning {V' V : Type*} [Fintype V'] [Fintype V]
    (T' : FiniteArborescence V') (T : FiniteArborescence V) :
    embeddingPruningSum T' T =
      T'.toRootedTree.symmetry • pruning T.toRootedTree T'.toRootedTree := by
  classical
  rw [embeddingPruningSum_def, ← Finset.sum_fiberwise_of_maps_to
    (g := RootEmbedding.rangeFinset) (t := rootedSubarborescencesOf T'.toRootedTree T)
    (fun π _ ↦ π.rangeFinset_mem_rootedSubarborescencesOf)]
  have hfib : ∀ W ∈ rootedSubarborescencesOf T'.toRootedTree T,
      (∑ π ∈ Finset.univ.filter (fun π : RootEmbedding T' T ↦ π.rangeFinset = W),
        ofForest (complementForest T π.rangeFinset)) =
        T'.toRootedTree.symmetry • ofForest (complementForest T W) := fun W hW ↦ by
    rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2],
      Finset.sum_const, card_fiber_rangeFinset T' T hW, symmetry_def, Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_congr rfl hfib, ← Finset.smul_sum, ← pruning_toRootedTree_eq_sum]

/-- Normalized embedding formula for Connes--Kreimer pruning. -/
theorem pruning_eq_inv_symmetry_smul_embeddingPruningSum {V' V : Type*} [Fintype V'] [Fintype V]
    (T' : FiniteArborescence V') (T : FiniteArborescence V) :
    pruning T.toRootedTree T'.toRootedTree =
      T'.toRootedTree.symmetry⁻¹ • embeddingPruningSum T' T := by
  rw [embeddingPruningSum_eq_symmetry_smul_pruning,
    inv_smul_smul₀ (symmetry_ne_zero T'.toRootedTree)]

/-- Pruning `pruning t t'` vanishes whenever `t'` is not a subtree of `t`. -/
theorem pruning_eq_zero_of_not_le {t t' : RootedTree} (h : ¬ t' ≤ t) : pruning t t' = 0 := by
  rw [pruning_def, Finset.sum_eq_zero]; intro W hW
  exact (h ((le_iff_nonempty_rootedSubarborescencesOf t' t.toArborescence).mpr ⟨W, hW⟩ |>
    fun h' ↦ by simpa using h')).elim

/-- Every forest `f` in the support of `pruning t t'` satisfies
`forestOrder f + t'.order = t.order`. -/
theorem forestOrder_add_order_of_mem_support_pruning {t t' : RootedTree} {f : Forest}
    (hf : f ∈ (pruning t t').coeff.support) : forestOrder f + t'.order = t.order := by
  rw [pruning_def, AddMonoidAlgebra.coeff_sum, Finsupp.mem_support_iff] at hf
  have hsum : (∑ i ∈ rootedSubarborescencesOf t' t.toArborescence,
      (ofForest (complementForest t.toArborescence i)).coeff) f =
      ∑ i ∈ rootedSubarborescencesOf t' t.toArborescence,
        (ofForest (complementForest t.toArborescence i)).coeff f := by simp
  rw [hsum] at hf; obtain ⟨W, hWmem, hfW⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  rw [ofForest_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hfW
  split_ifs at hfW with hfeq
  · subst hfeq; obtain ⟨hW, rfl⟩ := mem_rootedSubarborescencesOf.mp hWmem
    rw [order_toRootedTree, Fintype.card_coe,
      forestOrder_complementForest_add_card t.toArborescence hW, card_vertex]
  · exact (hfW rfl).elim

@[simp, grind =] theorem pruning_self (t : RootedTree) : pruning t t = 1 := by
  have huniv : rootedSubarborescencesOf t t.toArborescence = {Finset.univ} := by
    ext W; simp only [mem_rootedSubarborescencesOf, Finset.mem_singleton]
    refine ⟨fun ⟨_, htree⟩ ↦ Finset.eq_univ_of_card W (by
        have hc := congrArg RootedTree.order htree; simpa [card_vertex] using hc), fun h ↦ ?_⟩
    subst h; refine ⟨t.toArborescence.isRootedSubarborescence_univ, ?_⟩
    trans t.toArborescence.toRootedTree
    · apply (nonempty_arborescenceEquiv_iff _ _).mp
      exact ⟨{ toEquiv := ⟨fun v ↦ v.1, fun v ↦ ⟨v, Finset.mem_univ v⟩,
                 fun _ ↦ rfl, fun _ ↦ rfl⟩
               map_edge_iff' := by
                 intro u v; exact t.toArborescence.inducedArborescence_edge Finset.univ _ u v }⟩
    · exact toRootedTree_toArborescence t
  rw [pruning_def, huniv, Finset.sum_singleton, complementForest_univ, ofForest_zero]

/-- Pruning `tau` from any rooted tree `t` yields `ofForest t.children`. -/
theorem pruning_tau_eq_children (t : RootedTree) : pruning t tau = ofForest t.children := by
  have hroot : rootedSubarborescencesOf tau t.toArborescence = {{t.toArborescence.root}} := by
    ext W; simp only [mem_rootedSubarborescencesOf, Finset.mem_singleton]
    refine ⟨fun ⟨hW, htree⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by simpa using congrArg RootedTree.order htree)
      rw [Finset.singleton_inj]; exact (Finset.mem_singleton.mp hW.1).symm
    · subst h; refine ⟨t.toArborescence.isRootedSubarborescence_singleton_root, ?_⟩
      rw [← order_eq_one_iff, order_toRootedTree, Fintype.card_coe, Finset.card_singleton]
  rw [pruning_def, hroot, Finset.sum_singleton, complementForest_singleton_root,
    toRootedTree_toArborescence]

@[simp, grind =] theorem pruning_tau (f : Forest) : pruning (graft f) tau = ofForest f := by
  rw [pruning_tau_eq_children, children_graft]

/-- Evaluating any `a : BSeriesMap` on `pruning t tau` recovers `derivMap a (some t)`. -/
theorem forestEval_pruning_tau (a : BSeriesMap) (t : RootedTree) :
    forestEval a (pruning t tau) = derivMap a (some t) := by
  rw [pruning_tau_eq_children, ← graft_children t, forestEval_ofForest_eq_derivMap, graft_children]

/-! ### Symmetric Cherry-Tree Benchmark -/

/-- The cherry tree `[τ²] = graft (2 • {tau})` of vertex order `3` and symmetry factor `2`. -/
def cherryTree : RootedTree := graft (2 • ({tau} : Multiset RootedTree))

/-- Definitional unfolding of `cherryTree`. -/
theorem cherryTree_def : cherryTree = graft (2 • ({tau} : Multiset RootedTree)) := by rfl

/-- The cherry tree `[τ²]` has vertex order `3`. -/
@[simp, grind =] theorem order_cherryTree : cherryTree.order = 3 := by
  rw [cherryTree_def, order_graft_eq_forestOrder, forestOrder_nsmul, forestOrder_singleton,
    order_tau]

/-- The cherry tree `[τ²]` has natural-number symmetry factor `2`. -/
@[simp, grind =] theorem symmetryNat_cherryTree : cherryTree.symmetryNat = 2 := by
  simpa [cherryTree_def, Nat.factorial] using
    symmetryNat_graft_sum_smul (fun _ : Fin 1 ↦ tau) (Function.injective_of_subsingleton _)
      (fun _ : Fin 1 ↦ 2)

/-- Connes--Kreimer self-pruning of `cherryTree` equals `1 ∈ ForestSpace`. -/
theorem pruning_cherryTree_self : pruning cherryTree cherryTree = 1 := pruning_self cherryTree

/-- Unquotiented self-embedding sum of `cherryTree` equals `2 • 1`. -/
theorem embeddingPruningSum_cherryTree_self :
    embeddingPruningSum cherryTree.toArborescence cherryTree.toArborescence =
      (2 : ℝ) • (1 : ForestSpace) := by
  rw [embeddingPruningSum_eq_symmetry_smul_pruning, toRootedTree_toArborescence, pruning_self,
    symmetry_def, symmetryNat_cherryTree]
  norm_num

/-- Without dividing by `cherryTree.symmetry = 2`, the embedding sum differs from `pruning`. -/
theorem embeddingPruningSum_cherryTree_ne_pruning :
    embeddingPruningSum cherryTree.toArborescence cherryTree.toArborescence ≠
      pruning cherryTree cherryTree := by
  rw [embeddingPruningSum_cherryTree_self, pruning_cherryTree_self]
  intro h; have hc := congrArg (fun x : ForestSpace ↦ x.coeff 0) h
  norm_num [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_smul] at hc

end PaperLib.NumericalAnalysis.BSeries
