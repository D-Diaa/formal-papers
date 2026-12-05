module

public import PaperLib.Optimization.Combinatorial.ShortestPath

import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel

/-!
# Contraction Hierarchies on Weighted Quivers

Theory of vertex contraction, witness-pruned shortcut insertion, exact shortest-path distance
preservation, edge-difference priority metrics, and lazy-update priority-queue optimality
(Geisberger–Sanders–Schultes–Delling 2008) on weighted directed multigraphs (`Quiver V`), built
directly on `PaperLib.Optimization.Combinatorial.ShortestPath`.

## Main declarations
- `PaperLib.Quiver.PrunedContracted`, `PaperLib.Quiver.Contracted`,
  `PaperLib.Quiver.ContractedHom`, `PaperLib.Quiver.instQuiverPrunedContracted`,
  `PaperLib.Quiver.PrunedContracted.equivSubtype`, `PaperLib.Quiver.card_prunedContracted`,
  `PaperLib.Quiver.contractedWeight`, `PaperLib.Quiver.IsFeasiblePotential.contracted`.
- `PaperLib.Quiver.expandHom`, `PaperLib.Quiver.expandPath`,
  `PaperLib.Quiver.addWeight_expandPath`, `PaperLib.Quiver.IsConservativeWeight.contracted`.
- `PaperLib.Quiver.AvoidsVertex`, `PaperLib.Quiver.liftPathOfAvoids`,
  `PaperLib.Quiver.addWeight_liftPathOfAvoids`, `PaperLib.Quiver.NeedsShortcut`,
  `PaperLib.Quiver.HasWitnessCondition`, `PaperLib.Quiver.hasWitnessCondition_iff_needsShortcut`,
  `PaperLib.Quiver.hasWitnessCondition_reducedCost_iff`.
- `PaperLib.Quiver.Path.exists_nodup_split_at_internal`,
  `PaperLib.Quiver.exists_prunedContracted_path_addWeight_le`,
  `PaperLib.Quiver.exists_contracted_path_addWeight_le`,
  `PaperLib.Quiver.nonempty_path_prunedContracted_iff`,
  `PaperLib.Quiver.nonempty_path_contracted_iff`,
  `PaperLib.Quiver.shortestPathDist_prunedContracted`,
  `PaperLib.Quiver.shortestPathDist_contracted`,
  `PaperLib.Quiver.shortestPathDist_prunedContracted_of_nonneg`,
  `PaperLib.Quiver.shortestPathDist_contracted_of_nonneg`,
  `PaperLib.Quiver.IsConservativeWeight.exists_prunedContracted_min_path_eq`.
- `PaperLib.Quiver.edgeDifference`, `PaperLib.Quiver.edgeDifference_series_chain`,
  `PaperLib.Quiver.cast_sub_add_eq_add_edgeDifference`,
  `PaperLib.Quiver.isMin_of_lazyUpdate_eq`, `PaperLib.Quiver.isMin_of_lazyUpdate_le_ne`,
  `PaperLib.Quiver.lazyUpdate_le_trueKey`, `PaperLib.Quiver.staleKey_le_lazyUpdate`,
  `PaperLib.Quiver.isMin_of_lazyUpdate_update_min`.
- `PaperLib.Quiver.shortestPathDist_finThreeChain_full`,
  `PaperLib.Quiver.finThreeChain_unpruned_sharpness`,
  `PaperLib.Quiver.shortestPathDist_finThreeTriangle_pruned`,
  `PaperLib.Quiver.finThreeNegLoop_conservativity_sharpness`.
-/

public section

open Quiver

namespace PaperLib.Quiver

universe u v'

/-! ### Contracted quivers, shortcut arrows, and induced weights -/

section ContractedQuiver
variable {V : Type u} [Quiver.{v'} V]

/-- Vertices surviving the contraction of `v : V` under a shortcut-retention predicate `keep`.
Carrying `keep` as a type parameter equips `PrunedContracted V v keep` with a canonical `Quiver`
instance without colliding with `Subtype`. -/
@[ext]
structure PrunedContracted (V : Type u) [Quiver.{v'} V] (v : V)
    (keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop) : Type u where
  /-- Underlying vertex of `V`. -/
  val : V
  /-- Proof that the vertex is distinct from the contracted vertex `v`. -/
  ne : val ≠ v

/-- Full contraction of `v : V`, retaining every 2-hop shortcut `(e₁, e₂)` through `v`. -/
abbrev Contracted (V : Type u) [Quiver.{v'} V] (v : V) :=
  PrunedContracted V v (fun {_ _} _ _ _ _ ↦ True)

variable {v : V} {keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop}

/-- Equivalence between `PrunedContracted V v keep` and the complement `{x : V // x ≠ v}`. -/
@[expose] def PrunedContracted.equivSubtype : PrunedContracted V v keep ≃ {x : V // x ≠ v} where
  toFun x := ⟨x.val, x.ne⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma PrunedContracted.equivSubtype_apply (x : PrunedContracted V v keep) :
    (PrunedContracted.equivSubtype x : {a : V // a ≠ v}) = ⟨x.val, x.ne⟩ := rfl

@[simp, grind =] lemma PrunedContracted.equivSubtype_symm_apply (x : {a : V // a ≠ v}) :
    (PrunedContracted.equivSubtype.symm x : PrunedContracted V v keep) = ⟨x.1, x.2⟩ := rfl

/-- `PrunedContracted V v keep` is finite whenever `V` is finite. -/
instance instFinitePrunedContracted [Finite V] : Finite (PrunedContracted V v keep) :=
  Finite.of_injective PrunedContracted.val (fun _ _ h ↦ PrunedContracted.ext h)

/-- `PrunedContracted V v keep` has decidable equality whenever `V` does. -/
instance instDecidableEqPrunedContracted [DecidableEq V] :
    DecidableEq (PrunedContracted V v keep) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) PrunedContracted.ext_iff.symm

/-- `Fintype` instance on `PrunedContracted V v keep` inherited from `V`. -/
instance instFintypePrunedContracted [Fintype V] [DecidableEq V] :
    Fintype (PrunedContracted V v keep) :=
  Fintype.ofEquiv {x : V // x ≠ v} PrunedContracted.equivSubtype.symm

/-- Contracting a single vertex from a finite vertex set reduces its cardinality by `1`. -/
theorem card_prunedContracted [Fintype V] [DecidableEq V] :
    Fintype.card (PrunedContracted V v keep) = Fintype.card V - 1 := by
  rw [Fintype.card_congr (PrunedContracted.equivSubtype (v := v) (keep := keep)),
    Fintype.card_subtype_compl]
  simp

/-- Arrows of `PrunedContracted V v keep`: either an original arrow `x.val ⟶ y.val` or a retained
2-hop shortcut `(e₁ : x.val ⟶ v, e₂ : v ⟶ y.val)` bypassing `v`. -/
inductive ContractedHom {V : Type u} [Quiver.{v'} V] {v : V}
    {keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop}
    (x y : PrunedContracted V v keep) : Type v' where
  /-- An original arrow between surviving vertices. -/
  | orig (e : x.val ⟶ y.val) : ContractedHom x y
  /-- A retained 2-hop shortcut through the contracted vertex `v`. -/
  | shortcut (e₁ : x.val ⟶ v) (e₂ : v ⟶ y.val)
      (hkeep : keep x.ne y.ne e₁ e₂) : ContractedHom x y

/-- Canonical `Quiver` instance on `PrunedContracted V v keep`. -/
instance instQuiverPrunedContracted : Quiver (PrunedContracted V v keep) where
  Hom := ContractedHom

/-- Arc weights on `PrunedContracted V v keep` induced by `c`: original arrows retain weight `c e`,
while each retained shortcut `(e₁, e₂)` receives the 2-hop weight `c e₁ + c e₂`. -/
@[expose] def contractedWeight {K : Type*} [Add K] (c : ∀ {a b : V}, (a ⟶ b) → K)
    {x y : PrunedContracted V v keep} : (x ⟶ y) → K
  | .orig e => c e
  | .shortcut e₁ e₂ _ => c e₁ + c e₂

/-- Definitional formula for `PaperLib.Quiver.contractedWeight`. -/
lemma contractedWeight_def {K : Type*} [Add K] (c : ∀ {a b : V}, (a ⟶ b) → K)
    {x y : PrunedContracted V v keep} (e : x ⟶ y) :
    contractedWeight c e = match e with
      | .orig e₀ => c e₀
      | .shortcut e₁ e₂ _ => c e₁ + c e₂ := rfl

@[simp, grind =] lemma contractedWeight_orig {K : Type*} [Add K] (c : ∀ {a b : V}, (a ⟶ b) → K)
    {x y : PrunedContracted V v keep} (e : x.val ⟶ y.val) :
    contractedWeight c (ContractedHom.orig (x := x) (y := y) e) = c e := rfl

@[simp, grind =] lemma contractedWeight_shortcut {K : Type*} [Add K] (c : ∀ {a b : V}, (a ⟶ b) → K)
    {x y : PrunedContracted V v keep} (e₁ : x.val ⟶ v) (e₂ : v ⟶ y.val)
    (hkeep : keep x.ne y.ne e₁ e₂) :
    contractedWeight c (ContractedHom.shortcut (x := x) (y := y) e₁ e₂ hkeep) = c e₁ + c e₂ := rfl

/-- Nonnegative arc weights remain nonnegative after contraction. -/
theorem contractedWeight_nonneg {K : Type*} [AddCommMonoid K] [PartialOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {a b : V}, (a ⟶ b) → K}
    (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    {x y : PrunedContracted V v keep} (e : x ⟶ y) : 0 ≤ contractedWeight c e := by
  cases e with
  | orig e₀ => exact hc e₀
  | shortcut e₁ e₂ _ => exact add_nonneg (hc e₁) (hc e₂)

/-- Restricting a feasible node potential `π` on `V` to `PrunedContracted V v keep` yields a
feasible node potential for `contractedWeight c`. -/
theorem IsFeasiblePotential.contracted {K : Type*} [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {a b : V}, (a ⟶ b) → K} {π : V → K}
    (hπ : IsFeasiblePotential c π) :
    IsFeasiblePotential (contractedWeight (v := v) (keep := keep) c) (fun x ↦ π x.val) := by
  intro x y e
  cases e with
  | orig e₀ => exact hπ e₀
  | shortcut e₁ e₂ _ =>
    have hsum : (π v - π x.val) + (π y.val - π v) ≤ c e₁ + c e₂ := add_le_add (hπ e₁) (hπ e₂)
    simpa [show (π v - π x.val) + (π y.val - π v) = π y.val - π x.val by abel] using hsum
end ContractedQuiver

/-! ### Path expansion and conservativity preservation -/

section Expansion
variable {V : Type u} [Quiver.{v'} V] {v : V}
variable {keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop}

/-- Expand a single contracted arrow `x ⟶ y` into a directed walk in `V` of length `1` (original)
or length `2` (shortcut through `v`). -/
@[expose] def expandHom {x y : PrunedContracted V v keep} : (x ⟶ y) → Path x.val y.val
  | .orig e => e.toPath
  | .shortcut e₁ e₂ _ => e₁.toPath.cons e₂

@[simp, grind =] lemma expandHom_orig {x y : PrunedContracted V v keep} (e : x.val ⟶ y.val) :
    expandHom (ContractedHom.orig (x := x) (y := y) e) = e.toPath := rfl

@[simp, grind =] lemma expandHom_shortcut {x y : PrunedContracted V v keep} (e₁ : x.val ⟶ v)
    (e₂ : v ⟶ y.val) (hkeep : keep x.ne y.ne e₁ e₂) :
    expandHom (ContractedHom.shortcut (x := x) (y := y) e₁ e₂ hkeep) = e₁.toPath.cons e₂ := rfl

/-- Expanding a contracted arrow preserves its additive weight identically. -/
@[simp] theorem addWeight_expandHom {K : Type*} [AddMonoid K] (c : ∀ {a b : V}, (a ⟶ b) → K)
    {x y : PrunedContracted V v keep} (e : x ⟶ y) :
    (expandHom e).addWeight c = contractedWeight c e := by cases e <;> simp [Hom.toPath]

/-- Expand a walk `p : Path x y` in `PrunedContracted V v keep` into `Path x.val y.val` by
replacing each shortcut with its underlying 2-hop walk. -/
@[expose] def expandPath {x : PrunedContracted V v keep} :
    ∀ {y : PrunedContracted V v keep}, Path x y → Path x.val y.val
  | _, .nil => .nil
  | _, .cons p e => (expandPath p).comp (expandHom e)

@[simp, grind =] lemma expandPath_nil (x : PrunedContracted V v keep) :
    expandPath (Path.nil : Path x x) = Path.nil := rfl

@[simp, grind =] lemma expandPath_cons {x y z : PrunedContracted V v keep} (p : Path x y)
    (e : y ⟶ z) : expandPath (p.cons e) = (expandPath p).comp (expandHom e) := rfl

@[simp] lemma expandPath_toPath {x y : PrunedContracted V v keep} (e : x ⟶ y) :
    expandPath e.toPath = expandHom e := by simp [Hom.toPath]

/-- Path expansion is functorial with respect to walk concatenation. -/
@[simp] theorem expandPath_comp {x y z : PrunedContracted V v keep} (p : Path x y) (q : Path y z) :
    expandPath (p.comp q) = (expandPath p).comp (expandPath q) := by
  induction q with | nil => rfl | cons _ _ ih => simp [ih]

/-- **Exact expansion weight identity**: expanding any walk in `PrunedContracted V v keep` back to
`V` preserves its additive weight identically. -/
@[simp] theorem addWeight_expandPath {K : Type*} [AddMonoid K] (c : ∀ {a b : V}, (a ⟶ b) → K)
    {x y : PrunedContracted V v keep} (p : Path x y) :
    (expandPath p).addWeight c = p.addWeight (contractedWeight c) := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

/-- **Conservativity preservation**: contracting a vertex preserves conservative arc weights under
any shortcut-retention predicate `keep`. -/
theorem IsConservativeWeight.contracted {K : Type*} [AddMonoid K] [LE K]
    {c : ∀ {a b : V}, (a ⟶ b) → K} (hc : IsConservativeWeight c) :
    IsConservativeWeight (contractedWeight (v := v) (keep := keep) c) := fun x q ↦ by
  rw [← addWeight_expandPath c q]; exact hc x.val (expandPath q)
end Expansion

/-! ### Vertex avoidance, path lifting, and witness-pruning criteria -/

section WitnessPruning
variable {V : Type u} [Quiver.{v'} V]

/-- A walk `p : Path x y` avoids vertex `v : V` when `v` does not occur in `p.vertices`. -/
@[expose] def AvoidsVertex (v : V) {x y : V} (p : Path x y) : Prop := v ∉ p.vertices

/-- Definitional equality for `PaperLib.Quiver.AvoidsVertex`. -/
lemma avoidsVertex_def (v : V) {x y : V} (p : Path x y) :
    AvoidsVertex v p = (v ∉ p.vertices) := rfl

@[simp, grind =] lemma avoidsVertex_iff {v x y : V} {p : Path x y} :
    AvoidsVertex v p ↔ v ∉ p.vertices := Iff.rfl

/-- If `p : Path x y` avoids `v`, then its start vertex satisfies `x ≠ v`. -/
theorem AvoidsVertex.start_ne {v x y : V} {p : Path x y} (hp : AvoidsVertex v p) : x ≠ v :=
  fun h ↦ hp (h ▸ p.start_mem_vertices)

/-- If `p : Path x y` avoids `v`, then its end vertex satisfies `y ≠ v`. -/
theorem AvoidsVertex.end_ne {v x y : V} {p : Path x y} (hp : AvoidsVertex v p) : y ≠ v :=
  fun h ↦ hp (h ▸ p.end_mem_vertices)

lemma avoidsVertex_nil {v x : V} : AvoidsVertex v (Path.nil : Path x x) ↔ x ≠ v := by
  simp [avoidsVertex_iff, ne_comm]

lemma avoidsVertex_cons {v x y z : V} {p : Path x y} {e : y ⟶ z} :
    AvoidsVertex v (p.cons e) ↔ AvoidsVertex v p ∧ z ≠ v := by simp [avoidsVertex_iff, ne_comm]

lemma avoidsVertex_toPath {v x y : V} {e : x ⟶ y} :
    AvoidsVertex v e.toPath ↔ x ≠ v ∧ y ≠ v := by simp [Hom.toPath, ne_comm]

/-- A concatenation `p.comp q` avoids `v` if and only if both `p` and `q` avoid `v`. -/
theorem avoidsVertex_comp {v x y z : V} {p : Path x y} {q : Path y z} :
    AvoidsVertex v (p.comp q) ↔ AvoidsVertex v p ∧ AvoidsVertex v q := by
  simp only [avoidsVertex_iff, Path.vertices_comp, List.mem_append, not_or]
  refine ⟨fun ⟨hp, hq⟩ ↦ ⟨fun hmem ↦ ?_, hq⟩, fun ⟨hp, hq⟩ ↦ ⟨fun hmem ↦ ?_, hq⟩⟩
  · have hmem' : v ∈ p.vertices.dropLast ++ [y] := by rwa [Path.dropLast_append_end_eq]
    rcases List.mem_append.mp hmem' with hdl | hy
    · exact hp hdl
    · exact hq ((List.mem_singleton.mp hy) ▸ q.start_mem_vertices)
  · exact hp (p.dropLast_append_end_eq ▸ List.mem_append_left [y] hmem)

section Lift
variable {v : V} {keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop}

/-- Lift any `v`-avoiding walk `p : Path a b` into `PrunedContracted V v keep` using only original
arrows `ContractedHom.orig`. -/
@[expose] def liftPathOfAvoids {a : V} : ∀ {b : V} (p : Path a b) (hp : AvoidsVertex v p),
    Path (⟨a, hp.start_ne⟩ : PrunedContracted V v keep) ⟨b, hp.end_ne⟩
  | _, .nil, _ => .nil
  | _, .cons p e, hp => (liftPathOfAvoids p (avoidsVertex_cons.mp hp).1).cons (.orig e)

@[simp] lemma liftPathOfAvoids_nil {a : V} (hp : AvoidsVertex v (Path.nil : Path a a)) :
    liftPathOfAvoids (keep := keep) (Path.nil : Path a a) hp = Path.nil := rfl

@[simp] lemma liftPathOfAvoids_cons {a b c : V} (p : Path a b) (e : b ⟶ c)
    (hp : AvoidsVertex v (p.cons e)) :
    liftPathOfAvoids (keep := keep) (p.cons e) hp =
      (liftPathOfAvoids (keep := keep) p (avoidsVertex_cons.mp hp).1).cons (.orig e) := rfl

/-- Expanding a lifted `v`-avoiding walk recovers the original walk in `V` identically. -/
@[simp] theorem expandPath_liftPathOfAvoids {a b : V} (p : Path a b) (hp : AvoidsVertex v p) :
    expandPath (liftPathOfAvoids (keep := keep) p hp) = p := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih (avoidsVertex_cons.mp hp).1]

/-- Lifting a `v`-avoiding walk into `PrunedContracted V v keep` preserves its additive weight. -/
@[simp] theorem addWeight_liftPathOfAvoids {K : Type*} [AddMonoid K] (c : ∀ {a b : V}, (a ⟶ b) → K)
    {a b : V} (p : Path a b) (hp : AvoidsVertex v p) :
    (liftPathOfAvoids (keep := keep) p hp).addWeight (contractedWeight c) = p.addWeight c := by
  rw [← addWeight_expandPath c, expandPath_liftPathOfAvoids]
end Lift

section WitnessPredicates
variable {K : Type*} [AddMonoid K] [LE K]

/-- A 2-hop pair `(e₁ : x ⟶ v, e₂ : v ⟶ y)` *needs a shortcut* with respect to `c` when no
`v`-avoiding witness walk `w : Path x y` achieves `w.addWeight c ≤ c e₁ + c e₂`. -/
@[expose] def NeedsShortcut (c : ∀ {a b : V}, (a ⟶ b) → K) (v : V) {x y : V} (e₁ : x ⟶ v)
    (e₂ : v ⟶ y) : Prop :=
  ¬ ∃ w : Path x y, AvoidsVertex v w ∧ w.addWeight c ≤ c e₁ + c e₂

/-- Definitional equality for `PaperLib.Quiver.NeedsShortcut`. -/
lemma needsShortcut_def (c : ∀ {a b : V}, (a ⟶ b) → K) (v : V) {x y : V} (e₁ : x ⟶ v)
    (e₂ : v ⟶ y) :
    NeedsShortcut c v e₁ e₂ =
      (¬ ∃ w : Path x y, AvoidsVertex v w ∧ w.addWeight c ≤ c e₁ + c e₂) := rfl

@[grind =] lemma needsShortcut_iff {c : ∀ {a b : V}, (a ⟶ b) → K} {v x y : V} {e₁ : x ⟶ v}
    {e₂ : v ⟶ y} :
    NeedsShortcut c v e₁ e₂ ↔ ¬ ∃ w : Path x y, AvoidsVertex v w ∧ w.addWeight c ≤ c e₁ + c e₂ :=
  Iff.rfl

/-- A shortcut-retention predicate `keep` for contracting `v : V` satisfies the *witness condition*
with respect to `c` if every omitted 2-hop pair `(e₁ : x ⟶ v, e₂ : v ⟶ y)` between `x ≠ v` and
`y ≠ v` is dominated by a `v`-avoiding witness walk `w : Path x y` with
`w.addWeight c ≤ c e₁ + c e₂`. -/
@[expose] def HasWitnessCondition (c : ∀ {a b : V}, (a ⟶ b) → K) (v : V)
    (keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop) : Prop :=
  ∀ ⦃x y : V⦄ (hx : x ≠ v) (hy : y ≠ v) (e₁ : x ⟶ v) (e₂ : v ⟶ y),
    ¬ keep hx hy e₁ e₂ → ∃ w : Path x y, AvoidsVertex v w ∧ w.addWeight c ≤ c e₁ + c e₂

/-- Definitional equality for `PaperLib.Quiver.HasWitnessCondition`. -/
lemma hasWitnessCondition_def (c : ∀ {a b : V}, (a ⟶ b) → K) (v : V)
    (keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop) :
    HasWitnessCondition c v keep =
      ∀ ⦃x y : V⦄ (hx : x ≠ v) (hy : y ≠ v) (e₁ : x ⟶ v) (e₂ : v ⟶ y),
        ¬ keep hx hy e₁ e₂ → ∃ w : Path x y, AvoidsVertex v w ∧ w.addWeight c ≤ c e₁ + c e₂ := rfl

@[grind =] lemma hasWitnessCondition_iff {c : ∀ {a b : V}, (a ⟶ b) → K} {v : V}
    {keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop} :
    HasWitnessCondition c v keep ↔
      ∀ ⦃x y : V⦄ (hx : x ≠ v) (hy : y ≠ v) (e₁ : x ⟶ v) (e₂ : v ⟶ y),
        ¬ keep hx hy e₁ e₂ → ∃ w : Path x y, AvoidsVertex v w ∧ w.addWeight c ≤ c e₁ + c e₂ :=
  Iff.rfl

/-- Full contraction (`keep := fun _ _ _ _ ↦ True`) vacuously satisfies the witness condition. -/
theorem hasWitnessCondition_true (c : ∀ {a b : V}, (a ⟶ b) → K) (v : V) :
    HasWitnessCondition c v (fun {_ _} _ _ _ _ ↦ True) := fun _ _ _ _ _ _ h ↦ absurd trivial h

/-- Retaining additional shortcuts preserves the witness condition (validating hop-bounded or
conservative witness searches that may keep superfluous shortcuts). -/
theorem HasWitnessCondition.mono {c : ∀ {a b : V}, (a ⟶ b) → K} {v : V}
    {keep₁ keep₂ : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop}
    (h₁ : HasWitnessCondition c v keep₁)
    (hle : ∀ ⦃x y : V⦄ (hx : x ≠ v) (hy : y ≠ v) (e₁ : x ⟶ v) (e₂ : v ⟶ y),
      keep₁ hx hy e₁ e₂ → keep₂ hx hy e₁ e₂) : HasWitnessCondition c v keep₂ :=
  fun _ _ hx hy e₁ e₂ hnot ↦ h₁ hx hy e₁ e₂ fun hkeep₁ ↦ hnot (hle hx hy e₁ e₂ hkeep₁)

/-- **Minimal shortcut characterization**: `keep` satisfies the witness condition if and only if it
retains every 2-hop pair `(e₁, e₂)` that satisfies `NeedsShortcut c v e₁ e₂`. -/
theorem hasWitnessCondition_iff_needsShortcut {c : ∀ {a b : V}, (a ⟶ b) → K} {v : V}
    {keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop} :
    HasWitnessCondition c v keep ↔
      ∀ ⦃x y : V⦄ (hx : x ≠ v) (hy : y ≠ v) (e₁ : x ⟶ v) (e₂ : v ⟶ y),
        NeedsShortcut c v e₁ e₂ → keep hx hy e₁ e₂ := by
  refine ⟨fun hwit _ _ hx hy e₁ e₂ hneed ↦ ?_, fun hmin _ _ hx hy e₁ e₂ hnot ↦ ?_⟩
  · by_contra hnot; exact hneed (hwit hx hy e₁ e₂ hnot)
  · by_contra hnowit; exact hnot (hmin hx hy e₁ e₂ hnowit)

/-- The exact minimal shortcut-retention predicate `NeedsShortcut c v` satisfies the witness
condition. -/
theorem hasWitnessCondition_needsShortcut (c : ∀ {a b : V}, (a ⟶ b) → K) (v : V) :
    HasWitnessCondition c v (fun {_ _} _ _ e₁ e₂ ↦ NeedsShortcut c v e₁ e₂) :=
  hasWitnessCondition_iff_needsShortcut.mpr fun _ _ _ _ _ _ h ↦ h
end WitnessPredicates

/-- **Potential-reweighting invariance of witness pruning**: reweighting arc costs by any vertex
potential `π : V → K` leaves the witness condition invariant. -/
theorem hasWitnessCondition_reducedCost_iff {K : Type*} [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {a b : V}, (a ⟶ b) → K} (π : V → K) (v : V)
    (keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop) :
    HasWitnessCondition (reducedCost c π) v keep ↔ HasWitnessCondition c v keep := by
  have hwt : ∀ {x y : V} (w : Path x y) (e₁ : x ⟶ v) (e₂ : v ⟶ y),
      w.addWeight (reducedCost c π) ≤ reducedCost c π e₁ + reducedCost c π e₂ ↔
        w.addWeight c ≤ c e₁ + c e₂ := by
    intro x y w e₁ e₂
    rw [w.addWeight_reducedCost, reducedCost_apply, reducedCost_apply]
    have hshift : c e₁ + π x - π v + (c e₂ + π v - π y) = c e₁ + c e₂ + π x - π y := by abel
    rw [hshift, sub_le_sub_iff_right, add_le_add_iff_right]
  simp only [hasWitnessCondition_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      exists_congr fun w ↦ and_congr_right fun _ ↦ hwt w _ _
end WitnessPruning

/-! ### Path compression and exact shortest-path distance preservation -/

section DistancePreservation
variable {V : Type u} [Quiver.{v'} V]

/-- **Vertex-simple internal split**: if a vertex-simple walk `p : Path a b` between endpoints
`a ≠ v` and `b ≠ v` visits `v`, then `p` decomposes as `(q₁.cons e₁).comp (e₂.toPath.comp q₂)`
where both `q₁` and `q₂` avoid `v`. -/
theorem Path.exists_nodup_split_at_internal {v a b : V} {p : Path a b}
    (hp_nd : p.vertices.Nodup) (ha : a ≠ v) (hb : b ≠ v) (hv : v ∈ p.vertices) :
    ∃ (u w : V) (q₁ : Path a u) (e₁ : u ⟶ v) (e₂ : v ⟶ w) (q₂ : Path w b),
      p = (q₁.cons e₁).comp (e₂.toPath.comp q₂) ∧ AvoidsVertex v q₁ ∧ AvoidsVertex v q₂ := by
  obtain ⟨p₁, p₂, hp_eq⟩ := p.exists_eq_comp_of_mem_vertices hv
  obtain ⟨u, q₁, e₁, hp₁_eq⟩ :=
    p₁.length_ne_zero_iff_eq_cons.mp fun h0 ↦ ha (p₁.eq_of_length_zero h0)
  obtain ⟨w, e₂, q₂, hp₂_eq, -⟩ :=
    p₂.length_ne_zero_iff_eq_comp.mp fun h0 ↦ hb (p₂.eq_of_length_zero h0).symm
  have hsplit : p = (q₁.cons e₁).comp (e₂.toPath.comp q₂) := by rw [hp_eq, hp₁_eq, hp₂_eq]
  have hverts : p.vertices = q₁.vertices ++ v :: q₂.vertices := by
    simp [hsplit, List.concat_eq_append]
  rw [hverts, List.nodup_append, List.nodup_cons] at hp_nd
  exact ⟨u, w, q₁, e₁, e₂, q₂, hsplit,
    fun hvq₁ ↦ hp_nd.2.2 v hvq₁ v (List.mem_cons_self ..) rfl, hp_nd.2.1.1⟩

section OrderedMonoid
variable {K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
variable {c : ∀ {a b : V}, (a ⟶ b) → K} {v : V}
variable {keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop}

/-- **Witness-pruned path compression**: under conservative arc weights `c` and a shortcut
predicate `keep` satisfying `HasWitnessCondition c v keep`, every walk `p : Path x.val y.val` in
`V` compresses to a walk `q : Path x y` in `PrunedContracted V v keep` with
`q.addWeight (contractedWeight c) ≤ p.addWeight c`. -/
theorem exists_prunedContracted_path_addWeight_le (hc : IsConservativeWeight c)
    (hwit : HasWitnessCondition c v keep) {x y : PrunedContracted V v keep}
    (p : Path x.val y.val) :
    ∃ q : Path x y, q.addWeight (contractedWeight c) ≤ p.addWeight c := by
  obtain ⟨p', hp'_nd, -, hp'_le⟩ := hc.exists_nodup_vertices_addWeight_le p
  by_cases hv : AvoidsVertex v p'
  · exact ⟨liftPathOfAvoids p' hv, by rwa [addWeight_liftPathOfAvoids]⟩
  · have hmem : v ∈ p'.vertices := by rwa [avoidsVertex_iff, not_not] at hv
    obtain ⟨u, w, q₁, e₁, e₂, q₂, hp'_eq, hq₁, hq₂⟩ :=
      Path.exists_nodup_split_at_internal hp'_nd x.ne y.ne hmem
    have hu : u ≠ v := hq₁.end_ne; have hw : w ≠ v := hq₂.start_ne
    let u' : PrunedContracted V v keep := ⟨u, hu⟩
    let w' : PrunedContracted V v keep := ⟨w, hw⟩
    have hmid : ∃ m : Path u' w', m.addWeight (contractedWeight c) ≤ c e₁ + c e₂ := by
      by_cases hkeep : keep hu hw e₁ e₂
      · exact ⟨Path.nil.cons (.shortcut e₁ e₂ hkeep), by simp⟩
      · obtain ⟨wit, hwit_avoids, hwit_le⟩ := hwit hu hw e₁ e₂ hkeep
        exact ⟨liftPathOfAvoids wit hwit_avoids, by rwa [addWeight_liftPathOfAvoids]⟩
    obtain ⟨m, hm_le⟩ := hmid
    refine ⟨((liftPathOfAvoids q₁ hq₁).comp m).comp (liftPathOfAvoids q₂ hq₂), ?_⟩
    have hr_wt : (((liftPathOfAvoids (keep := keep) q₁ hq₁).comp m).comp
        (liftPathOfAvoids (keep := keep) q₂ hq₂)).addWeight (contractedWeight c) ≤
        q₁.addWeight c + (c e₁ + c e₂) + q₂.addWeight c := by
      simp only [Path.addWeight_comp, addWeight_liftPathOfAvoids]
      exact add_le_add_left (add_le_add_right hm_le _) _
    have hp'_wt : p'.addWeight c = q₁.addWeight c + (c e₁ + c e₂) + q₂.addWeight c := by
      rw [hp'_eq, Path.addWeight_comp, Path.addWeight_cons, Path.addWeight_comp]
      simp [Hom.toPath, add_assoc]
    exact (hr_wt.trans_eq hp'_wt.symm).trans hp'_le

/-- **Full-contraction path compression**: under conservative `c`, every walk `p : Path x.val y.val`
compresses to a walk `q : Path x y` in `Contracted V v` of no greater weight. -/
theorem exists_contracted_path_addWeight_le (hc : IsConservativeWeight c) {x y : Contracted V v}
    (p : Path x.val y.val) :
    ∃ q : Path x y, q.addWeight (contractedWeight c) ≤ p.addWeight c :=
  exists_prunedContracted_path_addWeight_le hc (hasWitnessCondition_true c v) p

/-- Under conservative weights and the witness condition, reachability between surviving vertices
is preserved by witness-pruned contraction. -/
theorem nonempty_path_prunedContracted_iff (hc : IsConservativeWeight c)
    (hwit : HasWitnessCondition c v keep) {x y : PrunedContracted V v keep} :
    Nonempty (Path x y) ↔ Nonempty (Path x.val y.val) :=
  ⟨fun ⟨q⟩ ↦ ⟨expandPath q⟩,
   fun ⟨p⟩ ↦ let ⟨q, _⟩ := exists_prunedContracted_path_addWeight_le hc hwit p; ⟨q⟩⟩

/-- **Equal lower-bound sets under contraction**: the walk-weight images of `Path x y` in
`PrunedContracted V v keep` and `Path x.val y.val` in `V` share the exact same lower bounds in
`WithTop K`. -/
theorem lowerBounds_addWeight_prunedContracted_eq (hc : IsConservativeWeight c)
    (hwit : HasWitnessCondition c v keep) (x y : PrunedContracted V v keep) :
    lowerBounds (Set.range fun q : Path x y ↦ ((q.addWeight (contractedWeight c) : K) : WithTop K))
      = lowerBounds (Set.range fun p : Path x.val y.val ↦ ((p.addWeight c : K) : WithTop K)) := by
  ext d
  simp only [mem_lowerBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun hd p ↦ ?_, fun hd q ↦ by simpa [addWeight_expandPath] using hd (expandPath q)⟩
  obtain ⟨q, hq_le⟩ := exists_prunedContracted_path_addWeight_le hc hwit p
  exact (hd q).trans (WithTop.coe_le_coe.mpr hq_le)

/-- GLB equivalence for walk weights before and after witness-pruned contraction. -/
theorem isGLB_addWeight_prunedContracted_iff (hc : IsConservativeWeight c)
    (hwit : HasWitnessCondition c v keep) (x y : PrunedContracted V v keep) (d : WithTop K) :
    IsGLB (Set.range fun q : Path x y ↦ ((q.addWeight (contractedWeight c) : K) : WithTop K)) d ↔
      IsGLB (Set.range fun p : Path x.val y.val ↦ ((p.addWeight c : K) : WithTop K)) d := by
  simp only [IsGLB, lowerBounds_addWeight_prunedContracted_eq hc hwit x y]

/-- **Exact shortest-path distance preservation under witness-pruned contraction**
(Geisberger–Sanders–Schultes–Delling 2008): on an arbitrary quiver `V` with conservative arc
weights `c` in a partially ordered commutative additive monoid `K`, contracting `v : V` under any
shortcut-retention rule `keep` satisfying `HasWitnessCondition c v keep` preserves
`shortestPathDist` identically between all surviving vertices. -/
theorem shortestPathDist_prunedContracted (hc : IsConservativeWeight c)
    (hwit : HasWitnessCondition c v keep) (x y : PrunedContracted V v keep) :
    shortestPathDist (contractedWeight c) x y = shortestPathDist c x.val y.val := by
  have hiff := isGLB_addWeight_prunedContracted_iff hc hwit x y
  by_cases h : ∃ d : WithTop K,
      IsGLB (Set.range fun p : Path x.val y.val ↦ ((p.addWeight c : K) : WithTop K)) d
  · exact shortestPathDist_eq_of_isGLB ((hiff _).mpr (isGLB_shortestPathDist_of_exists h))
  · have h' : ¬ ∃ d : WithTop K,
        IsGLB (Set.range fun q : Path x y ↦
          ((q.addWeight (contractedWeight c) : K) : WithTop K)) d :=
      fun ⟨d, hd⟩ ↦ h ⟨d, (hiff d).mp hd⟩
    rw [shortestPathDist_def, shortestPathDist_def]; simp [h', h]

/-- **Exact shortest-path distance preservation under full contraction**: under conservative `c`,
full contraction of `v : V` preserves `shortestPathDist` identically between surviving vertices. -/
theorem shortestPathDist_contracted (hc : IsConservativeWeight c) (v : V) (x y : Contracted V v) :
    shortestPathDist (contractedWeight c) x y = shortestPathDist c x.val y.val :=
  shortestPathDist_prunedContracted hc (hasWitnessCondition_true c v) x y

/-- Exact shortest-path preservation under witness-pruned contraction for nonnegative `c`. -/
theorem shortestPathDist_prunedContracted_of_nonneg (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e)
    (hwit : HasWitnessCondition c v keep) (x y : PrunedContracted V v keep) :
    shortestPathDist (contractedWeight c) x y = shortestPathDist c x.val y.val :=
  shortestPathDist_prunedContracted (isConservativeWeight_of_nonneg hc) hwit x y

/-- Exact shortest-path distance preservation under full contraction for nonnegative `c`. -/
theorem shortestPathDist_contracted_of_nonneg (hc : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ c e) (v : V)
    (x y : Contracted V v) :
    shortestPathDist (contractedWeight c) x y = shortestPathDist c x.val y.val :=
  shortestPathDist_contracted (isConservativeWeight_of_nonneg hc) v x y
end OrderedMonoid

/-- Full vertex contraction unconditionally preserves directed reachability between surviving
vertices (requiring no arc weights). -/
theorem nonempty_path_contracted_iff {v : V} {x y : Contracted V v} :
    Nonempty (Path x y) ↔ Nonempty (Path x.val y.val) :=
  nonempty_path_prunedContracted_iff
    (isConservativeWeight_of_nonneg (c := fun {_ _ : V} _ ↦ (0 : ℕ)) fun _ _ _ ↦ le_rfl)
    (hasWitnessCondition_true _ v)

/-- On a finite quiver over a linearly ordered commutative additive monoid with conservative `c`,
whenever `y.val` is reachable from `x.val`, there exists a simple walk `q : Path x y` in
`PrunedContracted V v keep` whose weight equals `shortestPathDist c x.val y.val`. -/
theorem IsConservativeWeight.exists_prunedContracted_min_path_eq [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {K : Type*} [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] {c : ∀ {a b : V}, (a ⟶ b) → K} (hc : IsConservativeWeight c) {v : V}
    {keep : ∀ {x y : V}, x ≠ v → y ≠ v → (x ⟶ v) → (v ⟶ y) → Prop}
    (hwit : HasWitnessCondition c v keep) {x y : PrunedContracted V v keep}
    (hreach : Nonempty (Path x.val y.val)) :
    ∃ q : Path x y, q.vertices.Nodup ∧
      ((q.addWeight (contractedWeight c) : K) : WithTop K) = shortestPathDist c x.val y.val := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨p, -, -, hp_eq⟩ := hc.exists_lt_card_addWeight_eq_shortestPathDist hreach
  obtain ⟨q₀, hq₀_le⟩ := exists_prunedContracted_path_addWeight_le hc hwit p
  obtain ⟨q, hq_nd, -, hq_le⟩ :=
    (IsConservativeWeight.contracted hc).exists_nodup_vertices_addWeight_le q₀
  exact ⟨q, hq_nd, le_antisymm ((WithTop.coe_le_coe.mpr (hq_le.trans hq₀_le)).trans hp_eq.le)
    (by rw [← addWeight_expandPath c q]; exact hc.shortestPathDist_le_addWeight (expandPath q))⟩
end DistancePreservation

/-! ### Edge-difference priority metric and lazy-update priority-queue invariant -/

section PriorityQueue

/-- The *edge difference* of contracting a vertex that inserts `shortcutsAdded` shortcut arrows and
removes `incidentRemoved` incident arrows is `(shortcutsAdded : ℤ) - (incidentRemoved : ℤ)`. -/
@[expose] def edgeDifference (shortcutsAdded incidentRemoved : ℕ) : ℤ :=
  (shortcutsAdded : ℤ) - (incidentRemoved : ℤ)

/-- Definitional formula for `PaperLib.Quiver.edgeDifference`. -/
lemma edgeDifference_def (shortcutsAdded incidentRemoved : ℕ) :
    edgeDifference shortcutsAdded incidentRemoved =
      (shortcutsAdded : ℤ) - (incidentRemoved : ℤ) := rfl

@[simp] lemma edgeDifference_zero_left (incidentRemoved : ℕ) :
    edgeDifference 0 incidentRemoved = -(incidentRemoved : ℤ) := by simp [edgeDifference_def]

@[simp] lemma edgeDifference_zero_right (shortcutsAdded : ℕ) :
    edgeDifference shortcutsAdded 0 = (shortcutsAdded : ℤ) := by simp [edgeDifference_def]

@[simp] lemma edgeDifference_self (n : ℕ) : edgeDifference n n = 0 := by simp [edgeDifference_def]

/-- Order comparison for `PaperLib.Quiver.edgeDifference`. -/
theorem edgeDifference_le_iff {s₁ r₁ s₂ r₂ : ℕ} :
    edgeDifference s₁ r₁ ≤ edgeDifference s₂ r₂ ↔ (s₁ : ℤ) + r₂ ≤ (s₂ : ℤ) + r₁ := by
  simp only [edgeDifference_def]; omega

/-- `edgeDifference` is monotone in the number of added shortcuts. -/
theorem edgeDifference_mono_left {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (r : ℕ) :
    edgeDifference s₁ r ≤ edgeDifference s₂ r := by rw [edgeDifference_le_iff]; omega

/-- `edgeDifference` is antitone in the number of removed incident arcs. -/
theorem edgeDifference_anti_right (s : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    edgeDifference s r₂ ≤ edgeDifference s r₁ := by rw [edgeDifference_le_iff]; omega

/-- Edge difference is nonpositive iff contracting adds no more shortcuts than arcs removed. -/
theorem edgeDifference_nonpos_iff {s r : ℕ} : edgeDifference s r ≤ 0 ↔ s ≤ r := by
  simp only [edgeDifference_def]; omega

/-- Edge difference is strictly negative iff contracting strictly reduces the arc count. -/
theorem edgeDifference_neg_iff {s r : ℕ} : edgeDifference s r < 0 ↔ s < r := by
  simp only [edgeDifference_def]; omega

/-- Contracting an internal degree-2 series-chain vertex (`1` shortcut, `2` incident arcs) yields
edge difference `-1`. -/
theorem edgeDifference_series_chain : edgeDifference 1 2 = -1 := by simp [edgeDifference_def]

/-- Contracting a leaf vertex (`0` shortcuts, `1` incident arc) yields edge difference `-1`. -/
theorem edgeDifference_leaf : edgeDifference 0 1 = -1 := by simp [edgeDifference_def]

/-- Exact net arc-count update identity: removing `incidentRemoved ≤ m` arcs and inserting
`shortcutsAdded` shortcuts shifts the total arc count `m` by `edgeDifference`. -/
theorem cast_sub_add_eq_add_edgeDifference {m shortcutsAdded incidentRemoved : ℕ}
    (hle : incidentRemoved ≤ m) :
    ((m - incidentRemoved + shortcutsAdded : ℕ) : ℤ) =
      (m : ℤ) + edgeDifference shortcutsAdded incidentRemoved := by rw [edgeDifference_def]; omega

section LazyUpdate
variable {ι α : Type*} [Preorder α]

/-- **Lazy-update optimality theorem (exact refresh)**: if `staleKey` pointwise lower-bounds
`trueKey`, `u₀` minimizes `staleKey`, and refreshing `u₀` confirms `staleKey u₀ = trueKey u₀`, then
`u₀` is a global minimizer of `trueKey`. -/
theorem isMin_of_lazyUpdate_eq {staleKey trueKey : ι → α} {u₀ : ι}
    (hle : ∀ u, staleKey u ≤ trueKey u) (hmin : ∀ u, staleKey u₀ ≤ staleKey u)
    (hrefresh : staleKey u₀ = trueKey u₀) : ∀ u, trueKey u₀ ≤ trueKey u :=
  fun u ↦ hrefresh ▸ (hmin u).trans (hle u)

/-- **Lazy-update optimality theorem (second-key comparison)**: if `staleKey` pointwise lower-bounds
`trueKey` and the refreshed key `trueKey u₀` is at most every other stale key `staleKey u`
(`u ≠ u₀`), then `u₀` is a global minimizer of `trueKey`. -/
theorem isMin_of_lazyUpdate_le_ne {staleKey trueKey : ι → α} {u₀ : ι}
    (hle : ∀ u, staleKey u ≤ trueKey u) (hcmp : ∀ u, u ≠ u₀ → trueKey u₀ ≤ staleKey u) :
    ∀ u, trueKey u₀ ≤ trueKey u := fun u ↦
  (eq_or_ne u u₀).elim (fun h ↦ h ▸ le_rfl) (fun hne ↦ (hcmp u hne).trans (hle u))

/-- Refreshing the stale key of `u₀` to `trueKey u₀` preserves `updatedKey ≤ trueKey`. -/
theorem lazyUpdate_le_trueKey [DecidableEq ι] {staleKey trueKey : ι → α}
    (hle : ∀ u, staleKey u ≤ trueKey u) (u₀ u : ι) :
    Function.update staleKey u₀ (trueKey u₀) u ≤ trueKey u := by
  by_cases h : u = u₀ <;> simp [h, hle u]

/-- Refreshing the stale key of `u₀` to `trueKey u₀` never decreases any priority-queue key. -/
theorem staleKey_le_lazyUpdate [DecidableEq ι] {staleKey trueKey : ι → α}
    (hle : ∀ u, staleKey u ≤ trueKey u) (u₀ u : ι) :
    staleKey u ≤ Function.update staleKey u₀ (trueKey u₀) u := by
  by_cases h : u = u₀
  · subst h; simp [hle u]
  · simp [h]

/-- **Lazy-update extract criterion**: if `staleKey ≤ trueKey` pointwise and `u₀` still minimizes
the priority table after refreshing `u₀` via `Function.update staleKey u₀ (trueKey u₀)`, then `u₀`
globally minimizes `trueKey`. -/
theorem isMin_of_lazyUpdate_update_min [DecidableEq ι] {staleKey trueKey : ι → α} {u₀ : ι}
    (hle : ∀ u, staleKey u ≤ trueKey u)
    (hmin : ∀ u, Function.update staleKey u₀ (trueKey u₀) u₀ ≤
      Function.update staleKey u₀ (trueKey u₀) u) :
    ∀ u, trueKey u₀ ≤ trueKey u :=
  isMin_of_lazyUpdate_eq (lazyUpdate_le_trueKey hle u₀) hmin (by simp)
end LazyUpdate
end PriorityQueue

/-! ### Non-vacuity and hypothesis-sharpness witnesses on `Fin 3` -/

section Witnesses

/-- Concrete 3-vertex directed chain `0 ⟶ 1 ⟶ 2` on `Fin 3`. -/
@[expose, instance_reducible] def finThreeChainQuiver : Quiver (Fin 3) where
  Hom u v := PLift (u.1 + 1 = v.1)

/-- Definitional formula for `PaperLib.Quiver.finThreeChainQuiver`. -/
lemma finThreeChainQuiver_def :
    finThreeChainQuiver = ⟨fun u v : Fin 3 ↦ PLift (u.1 + 1 = v.1)⟩ := rfl

/-- Concrete 3-vertex transitive triangle `0 ⟶ 1`, `1 ⟶ 2`, `0 ⟶ 2` on `Fin 3`. -/
@[expose, instance_reducible] def finThreeTriangleQuiver : Quiver (Fin 3) where
  Hom u v := PLift (u < v)

/-- Definitional formula for `PaperLib.Quiver.finThreeTriangleQuiver`. -/
lemma finThreeTriangleQuiver_def :
    finThreeTriangleQuiver = ⟨fun u v : Fin 3 ↦ PLift (u < v)⟩ := rfl

/-- Concrete 3-vertex quiver `0 ⟶ 1`, `1 ⟶ 1`, `1 ⟶ 2` on `Fin 3` (with a loop at vertex `1`). -/
@[expose, instance_reducible] def finThreeNegLoopQuiver : Quiver (Fin 3) where
  Hom u v := PLift ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 2))

/-- Definitional formula for `PaperLib.Quiver.finThreeNegLoopQuiver`. -/
lemma finThreeNegLoopQuiver_def :
    finThreeNegLoopQuiver =
      ⟨fun u v : Fin 3 ↦
        PLift ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 2))⟩ := rfl

section ChainWitness
attribute [local instance] finThreeChainQuiver

/-- Weights `2` on `0 ⟶ 1` and `3` on `1 ⟶ 2` in `finThreeChainQuiver`. -/
@[expose] def finThreeChainCost {u v : Fin 3} (_ : u ⟶ v) : ℤ := if u.1 = 0 then 2 else 3

@[simp, grind =] lemma finThreeChainCost_apply {u v : Fin 3} (e : u ⟶ v) :
    finThreeChainCost e = if u.1 = 0 then 2 else 3 := rfl

/-- Exact shortest-path distance from `0` to `2` in `finThreeChainQuiver` is `5`, and full
contraction of vertex `1` preserves it via the shortcut `(0 ⟶ 1, 1 ⟶ 2)` of weight `5`. -/
theorem shortestPathDist_finThreeChain_full :
    shortestPathDist finThreeChainCost 0 2 = ((5 : ℤ) : WithTop ℤ) ∧
      shortestPathDist (contractedWeight finThreeChainCost)
        (⟨0, by decide⟩ : Contracted (Fin 3) 1) ⟨2, by decide⟩ = ((5 : ℤ) : WithTop ℤ) := by
  have hπ : IsFeasiblePotential finThreeChainCost
      (fun v : Fin 3 ↦ if v.1 = 0 then 0 else if v.1 = 1 then 2 else 5) := fun u v e ↦ by
    have hstep : u.1 + 1 = v.1 := e.down; have hu := u.2; have hv := v.2
    dsimp [finThreeChainCost]; split_ifs <;> omega
  let e01 : (0 : Fin 3) ⟶ 1 := ⟨by decide⟩
  let e12 : (1 : Fin 3) ⟶ 2 := ⟨by decide⟩
  have hdist : shortestPathDist finThreeChainCost 0 2 = ((5 : ℤ) : WithTop ℤ) :=
    shortestPathDist_eq_of_isGLB (IsLeast.isGLB ⟨⟨e01.toPath.cons e12, by simp [Hom.toPath]⟩, by
      rintro _ ⟨p, rfl⟩; exact WithTop.coe_le_coe.mpr (by simpa using hπ.sub_le_addWeight p)⟩)
  exact ⟨hdist, (shortestPathDist_contracted_of_nonneg (fun u _ _ ↦ by
    dsimp [finThreeChainCost]; split_ifs <;> omega) 1 ⟨0, by decide⟩ ⟨2, by decide⟩).trans hdist⟩

/-- **Witness-condition sharpness**: in `finThreeChainQuiver`, pruning all shortcuts
(`keep := False`) violates `HasWitnessCondition` and changes `shortestPathDist 0 2` from `5`
to `⊤`. -/
theorem finThreeChain_unpruned_sharpness :
    ¬ HasWitnessCondition finThreeChainCost 1 (fun {_ _} _ _ _ _ ↦ False) ∧
      shortestPathDist (contractedWeight finThreeChainCost)
        (⟨0, by decide⟩ : PrunedContracted (Fin 3) 1 (fun {_ _} _ _ _ _ ↦ False))
        ⟨2, by decide⟩ = ⊤ := by
  have hno : IsEmpty (Path (⟨0, by decide⟩ : PrunedContracted (Fin 3) 1 (fun {_ _} _ _ _ _ ↦ False))
      ⟨2, by decide⟩) := ⟨fun q ↦ by
    cases q with
    | cons q' e =>
      cases e with
      | orig e₀ =>
        have hstep : (q'.end).val.1 + 1 = 2 := e₀.down
        exact (q'.end).ne (Fin.ext (by omega))
      | shortcut _ _ hf => exact hf⟩
  refine ⟨fun hwit ↦ ?_, shortestPathDist_eq_top_of_isEmpty _ hno⟩
  obtain ⟨w, hw_avoids, -⟩ :=
    hwit (x := 0) (y := 2) (by decide) (by decide) ⟨by decide⟩ ⟨by decide⟩ id
  exact hno.elim (liftPathOfAvoids w hw_avoids)
end ChainWitness

section TriangleWitness
attribute [local instance] finThreeTriangleQuiver

/-- Weights `2` on `0 ⟶ 1`, `3` on `1 ⟶ 2`, and witness weight `4` on `0 ⟶ 2`. -/
@[expose] def finThreeTriangleCost {u v : Fin 3} (_ : u ⟶ v) : ℤ :=
  if u.1 = 0 ∧ v.1 = 2 then 4 else if u.1 = 0 then 2 else 3

@[simp, grind =] lemma finThreeTriangleCost_apply {u v : Fin 3} (e : u ⟶ v) :
    finThreeTriangleCost e = if u.1 = 0 ∧ v.1 = 2 then 4 else if u.1 = 0 then 2 else 3 := rfl

/-- In `finThreeTriangleQuiver`, the witness arc `0 ⟶ 2` of weight `4 ≤ 2 + 3` validates pruning
all shortcuts through vertex `1` (`keep := False`), inserting zero shortcuts. -/
theorem hasWitnessCondition_finThreeTriangle_false :
    HasWitnessCondition finThreeTriangleCost 1 (fun {_ _} _ _ _ _ ↦ False) := by
  intro x y _ _ e₁ e₂ _
  have hx1 : x.1 < 1 := e₁.down; have h1y : 1 < y.1 := e₂.down; have hy3 : y.1 < 3 := y.2
  obtain rfl : x = 0 := Fin.ext (by omega)
  obtain rfl : y = 2 := Fin.ext (by omega)
  let e02 : (0 : Fin 3) ⟶ 2 := ⟨by decide⟩
  exact ⟨e02.toPath, by simp, by simp [Hom.toPath]⟩

/-- Exact witness-pruned contraction on `finThreeTriangleQuiver`: with zero shortcuts inserted
(`keep := False`), contracting vertex `1` preserves `shortestPathDist 0 2 = 4`. -/
theorem shortestPathDist_finThreeTriangle_pruned :
    shortestPathDist finThreeTriangleCost 0 2 = ((4 : ℤ) : WithTop ℤ) ∧
      shortestPathDist (contractedWeight finThreeTriangleCost)
        (⟨0, by decide⟩ : PrunedContracted (Fin 3) 1 (fun {_ _} _ _ _ _ ↦ False))
        ⟨2, by decide⟩ = ((4 : ℤ) : WithTop ℤ) := by
  have hπ : IsFeasiblePotential finThreeTriangleCost
      (fun v : Fin 3 ↦ if v.1 = 0 then 0 else if v.1 = 1 then 2 else 4) := fun u v e ↦ by
    have hlt : u.1 < v.1 := e.down; have hu := u.2; have hv := v.2
    dsimp [finThreeTriangleCost]; split_ifs <;> omega
  let e02 : (0 : Fin 3) ⟶ 2 := ⟨by decide⟩
  have hdist : shortestPathDist finThreeTriangleCost 0 2 = ((4 : ℤ) : WithTop ℤ) :=
    shortestPathDist_eq_of_isGLB (IsLeast.isGLB ⟨⟨e02.toPath, by simp [Hom.toPath]⟩, by
      rintro _ ⟨p, rfl⟩; exact WithTop.coe_le_coe.mpr (by simpa using hπ.sub_le_addWeight p)⟩)
  exact ⟨hdist, (shortestPathDist_prunedContracted_of_nonneg (fun _ _ _ ↦ by
    dsimp [finThreeTriangleCost]; split_ifs <;> omega)
    hasWitnessCondition_finThreeTriangle_false ⟨0, by decide⟩ ⟨2, by decide⟩).trans hdist⟩
end TriangleWitness

section NegLoopWitness
attribute [local instance] finThreeNegLoopQuiver

/-- Non-conservative arc weights assigning `-1` to `1 ⟶ 1` and `0` to `0 ⟶ 1` and `1 ⟶ 2`. -/
@[expose] def finThreeNegLoopCost {u v : Fin 3} (_ : u ⟶ v) : ℤ :=
  if u.1 = 1 ∧ v.1 = 1 then -1 else 0

@[simp, grind =] lemma finThreeNegLoopCost_apply {u v : Fin 3} (e : u ⟶ v) :
    finThreeNegLoopCost e = if u.1 = 1 ∧ v.1 = 1 then -1 else 0 := rfl

private def finThreeNegLoopWalk : ℕ → Path (0 : Fin 3) 1
  | 0 => Path.nil.cons (⟨Or.inl ⟨rfl, rfl⟩⟩ : (0 : Fin 3) ⟶ 1)
  | n + 1 => (finThreeNegLoopWalk n).cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

private lemma addWeight_finThreeNegLoopWalk (n : ℕ) :
    (finThreeNegLoopWalk n).addWeight finThreeNegLoopCost = -(n : ℤ) := by
  induction n with
  | zero => simp [finThreeNegLoopWalk]
  | succ n ih =>
    simp only [finThreeNegLoopWalk, Path.addWeight_cons, ih, finThreeNegLoopCost_apply]; omega

/-- **Conservativity sharpness**: when vertex `1` carries a negative self-loop (`-1`), full
contraction of `1` breaks `shortestPathDist 0 2` from `⊤` (unbounded below) to `0`. -/
theorem finThreeNegLoop_conservativity_sharpness :
    ¬ IsConservativeWeight finThreeNegLoopCost ∧
      shortestPathDist finThreeNegLoopCost 0 2 = ⊤ ∧
      shortestPathDist (contractedWeight finThreeNegLoopCost)
        (⟨0, by decide⟩ : Contracted (Fin 3) 1) ⟨2, by decide⟩ = ((0 : ℤ) : WithTop ℤ) := by
  have hnotcons : ¬ IsConservativeWeight finThreeNegLoopCost := fun hc ↦ by
    have hloop := hc 1 (Path.nil.cons (⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ : (1 : Fin 3) ⟶ 1))
    simp at hloop
  have hno_glb : ¬ ∃ d : WithTop ℤ, IsGLB (Set.range fun p : Path (0 : Fin 3) 2 ↦
      ((p.addWeight finThreeNegLoopCost : ℤ) : WithTop ℤ)) d := by
    rintro ⟨d, hd⟩
    cases d with
    | top =>
      exact absurd (top_le_iff.mp (hd.1 ⟨(finThreeNegLoopWalk 0).cons
        ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl⟩)) WithTop.coe_ne_top
    | coe k =>
      let n : ℕ := (-k).toNat + 1
      have hn := hd.1 ⟨(finThreeNegLoopWalk n).cons ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl⟩
      dsimp only at hn; rw [Path.addWeight_cons, addWeight_finThreeNegLoopWalk] at hn
      have hle : k ≤ -(n : ℤ) + 0 := WithTop.coe_le_coe.mp hn; omega
  have hwt_zero : ∀ {x y : Contracted (Fin 3) 1} (e : x ⟶ y),
      contractedWeight finThreeNegLoopCost e = 0 := fun {x y} e ↦ by
    have hx : x.val.1 ≠ 1 := fun h ↦ x.ne (Fin.ext h)
    have hy : y.val.1 ≠ 1 := fun h ↦ y.ne (Fin.ext h)
    cases e <;> simp [hx, hy]
  have hpath_zero : ∀ {x y : Contracted (Fin 3) 1} (q : Path x y),
      q.addWeight (contractedWeight finThreeNegLoopCost) = 0 := fun q ↦ by
    induction q with | nil => simp | cons _ e ih => simp [ih, hwt_zero e]
  let sc : (⟨0, by decide⟩ : Contracted (Fin 3) 1) ⟶ ⟨2, by decide⟩ :=
    .shortcut ⟨Or.inl ⟨rfl, rfl⟩⟩ ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩ trivial
  refine ⟨hnotcons, by rw [shortestPathDist_def]; simp [hno_glb],
    shortestPathDist_eq_of_isGLB (IsLeast.isGLB ⟨⟨sc.toPath, by dsimp only; rw [hpath_zero]⟩,
      by rintro _ ⟨q, rfl⟩; dsimp only; rw [hpath_zero]⟩)⟩
end NegLoopWitness

/-- Nontrivial witness on `Fin 3` for `edgeDifference_series_chain` and lazy-update optimality
(`isMin_of_lazyUpdate_eq`). -/
private theorem exists_finThree_lazyUpdate_witness :
    Nontrivial (Fin 3) ∧ edgeDifference 1 2 = -1 ∧
      ∃ (staleKey trueKey : Fin 3 → ℤ) (u₀ : Fin 3),
        (∀ u, staleKey u ≤ trueKey u) ∧ (∃ u, staleKey u < trueKey u) ∧
        (∀ u, staleKey u₀ ≤ staleKey u) ∧ staleKey u₀ = trueKey u₀ ∧
        ∀ u, trueKey u₀ ≤ trueKey u := by
  let staleKey : Fin 3 → ℤ :=
    fun i ↦ if i.1 = 0 then edgeDifference 1 2 else if i.1 = 1 then 0 else 2
  let trueKey : Fin 3 → ℤ :=
    fun i ↦ if i.1 = 0 then edgeDifference 1 2 else if i.1 = 1 then 3 else 2
  have hle : ∀ u : Fin 3, staleKey u ≤ trueKey u := fun u ↦ by
    dsimp [staleKey, trueKey]; split_ifs <;> omega
  have hmin : ∀ u : Fin 3, staleKey 0 ≤ staleKey u := fun u ↦ by
    dsimp [staleKey]; rw [edgeDifference_series_chain]; split_ifs <;> omega
  refine ⟨inferInstance, edgeDifference_series_chain, staleKey, trueKey, 0, hle,
    ⟨1, by simp [staleKey, trueKey]⟩, hmin, rfl, isMin_of_lazyUpdate_eq hle hmin rfl⟩
end Witnesses
end PaperLib.Quiver
