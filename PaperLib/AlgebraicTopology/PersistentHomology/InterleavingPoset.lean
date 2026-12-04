module

public import PaperLib.AlgebraicTopology.PersistentHomology.FiberedBarcode
public import PaperLib.AlgebraicTopology.PersistentHomology.ShiftAdjunction
public import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# The Interleaving Poset, Galois Slice Projections, and Step Diagrams

This module develops the Bubenik-de Silva-Scott `δ`-interleaving poset `InterleavingPoset δ` with
its Galois-connected slice projections and functorial interleaving characterization, together with
1-parameter step persistence diagrams and ambient vs categorical sublevel-set stability bridges.

## Main declarations

- `CategoryTheory.InterleavingPoset`, `CategoryTheory.InterleavingPoset.embed₀`,
  `CategoryTheory.InterleavingPoset.embed₁`, `CategoryTheory.InterleavingPoset.sliceProj₀`,
  `CategoryTheory.InterleavingPoset.sliceProj₁`, `CategoryTheory.Interleaving.toPosetFunctor`,
  `CategoryTheory.Interleaving.ofPosetFunctor`,
  `CategoryTheory.nonempty_interleaving_iff_exists_posetFunctor`: the `δ`-interleaving poset
  `ℝ × Fin 2`, its directed and filtered order, Galois connections between slice projections and
  slice embeddings, and the extension-retraction equivalence between `δ`-interleavings and functors
  out of `InterleavingPoset δ`.
- `CategoryTheory.stepDiagram`, `CategoryTheory.nonempty_interleaving_stepDiagram_iff`,
  `CategoryTheory.realInterleavingDist_stepDiagram`, `CategoryTheory.stepDiagram_injective`,
  `CategoryTheory.realInterleavingDist_sublevelSetFunctor_le`: 1-parameter step diagrams in
  `Preorder.Diagram ℝ (Fin 2)` with exact interleaving distance `ENNReal.ofReal |a - b|`, ambient
  vs categorical sublevel-set interleaving bridges, supremum-distance stability, and the `Fin 2`
  coordinate-swap separation witness.
-/

@[expose] public section

open scoped NNReal ENNReal

universe u

namespace CategoryTheory

open PaperLib.CategoryTheory

section InterleavingPoset

/-- The Bubenik-de Silva-Scott `δ`-interleaving poset (`δ : ℝ≥0`) with carrier `ℝ × Fin 2`, whose
elements represent real filtration levels `level : ℝ` on two branches `branch : Fin 2`. -/
@[ext]
structure InterleavingPoset (δ : ℝ≥0) where
  /-- Real filtration level `r : ℝ`. -/
  level : ℝ
  /-- Diagram branch index in `Fin 2`. -/
  branch : Fin 2

namespace InterleavingPoset

/-- `InterleavingPoset δ` is nonempty, inhabited by `⟨0, 0⟩`. -/
instance instNonempty (δ : ℝ≥0) : Nonempty (InterleavingPoset δ) := ⟨⟨0, 0⟩⟩

/-- `InterleavingPoset δ` is nontrivial, witnessed by the distinct branches `⟨0, 0⟩ ≠ ⟨0, 1⟩`. -/
instance instNontrivial (δ : ℝ≥0) : Nontrivial (InterleavingPoset δ) :=
  ⟨⟨0, 0⟩, ⟨0, 1⟩, fun h ↦ Fin.zero_ne_one (congrArg InterleavingPoset.branch h)⟩

/-- Preorder on `InterleavingPoset δ`: `p ≤ q` iff either `p.level + (δ : ℝ) ≤ q.level` or
`p.branch = q.branch ∧ p.level ≤ q.level`. -/
instance instPreorder (δ : ℝ≥0) : Preorder (InterleavingPoset δ) where
  le p q := p.level + (δ : ℝ) ≤ q.level ∨ (p.branch = q.branch ∧ p.level ≤ q.level)
  le_refl _ := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hpq hqs := by
    have hδ : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
    rcases hpq with hpq | ⟨hb₁, hl₁⟩ <;> rcases hqs with hqs | ⟨hb₂, hl₂⟩
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨hb₁.trans hb₂, hl₁.trans hl₂⟩

/-- Order characterization in `InterleavingPoset δ`: `p ≤ q` iff `p.level + (δ : ℝ) ≤ q.level` or
`p.branch = q.branch ∧ p.level ≤ q.level`. -/
@[simp, grind =]
lemma le_iff {δ : ℝ≥0} {p q : InterleavingPoset δ} :
    p ≤ q ↔ p.level + (δ : ℝ) ≤ q.level ∨ (p.branch = q.branch ∧ p.level ≤ q.level) := Iff.rfl

/-- Any order relation `p ≤ q` in `InterleavingPoset δ` implies `p.level ≤ q.level`. -/
theorem level_le_of_le {δ : ℝ≥0} {p q : InterleavingPoset δ} (h : p ≤ q) :
    p.level ≤ q.level := by
  have hδ : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
  rcases h with h | ⟨_, h⟩ <;> linarith

/-- Cross-branch order relations `p ≤ q` (`p.branch ≠ q.branch`) in `InterleavingPoset δ` satisfy
`p.level + (δ : ℝ) ≤ q.level`. -/
theorem level_add_le_of_le_of_branch_ne {δ : ℝ≥0} {p q : InterleavingPoset δ}
    (h : p ≤ q) (hne : p.branch ≠ q.branch) :
    p.level + (δ : ℝ) ≤ q.level :=
  h.elim id fun ⟨heq, _⟩ ↦ (hne heq).elim

/-- `InterleavingPoset δ` is upward-directed under `(· ≤ ·)`. -/
instance instIsDirected (δ : ℝ≥0) : IsDirected (InterleavingPoset δ) (· ≤ ·) where
  directed p q :=
    ⟨⟨max p.level q.level + (δ : ℝ), 0⟩,
      Or.inl (add_le_add_left (le_max_left p.level q.level) (δ : ℝ)),
      Or.inl (add_le_add_left (le_max_right p.level q.level) (δ : ℝ))⟩

/-- `IsDirectedOrder` instance on `InterleavingPoset δ`. -/
instance instIsDirectedOrder (δ : ℝ≥0) : IsDirectedOrder (InterleavingPoset δ) where
  directed := (instIsDirected δ).directed

/-- As a thin category, `InterleavingPoset δ` is filtered (`CategoryTheory.IsFiltered`). -/
instance instIsFiltered (δ : ℝ≥0) : IsFiltered (InterleavingPoset δ) :=
  isFiltered_of_directed_le_nonempty (InterleavingPoset δ)

/-- Monotone `0`-branch slice embedding `r ↦ ⟨r, 0⟩` of `ℝ` into `InterleavingPoset δ`. -/
def embed₀ (δ : ℝ≥0) : Preorder.Diagram ℝ (InterleavingPoset δ) where
  obj r := ⟨r, 0⟩
  map f := homOfLE (Or.inr ⟨rfl, f.le⟩)

/-- Definitional unfolding of `InterleavingPoset.embed₀`. -/
lemma embed₀_def (δ : ℝ≥0) :
    embed₀ δ = { obj := fun r ↦ ⟨r, 0⟩, map := fun f ↦ homOfLE (Or.inr ⟨rfl, f.le⟩) } := rfl

/-- Object action of `InterleavingPoset.embed₀`. -/
@[simp, grind =]
lemma embed₀_obj (δ : ℝ≥0) (r : ℝ) : (embed₀ δ).obj r = ⟨r, 0⟩ := rfl

/-- Morphism action of `InterleavingPoset.embed₀`. -/
@[simp]
lemma embed₀_map (δ : ℝ≥0) {r s : ℝ} (f : r ⟶ s) :
    (embed₀ δ).map f = homOfLE (Or.inr ⟨rfl, f.le⟩) := rfl

/-- Monotone `1`-branch slice embedding `r ↦ ⟨r, 1⟩` of `ℝ` into `InterleavingPoset δ`. -/
def embed₁ (δ : ℝ≥0) : Preorder.Diagram ℝ (InterleavingPoset δ) where
  obj r := ⟨r, 1⟩
  map f := homOfLE (Or.inr ⟨rfl, f.le⟩)

/-- Definitional unfolding of `InterleavingPoset.embed₁`. -/
lemma embed₁_def (δ : ℝ≥0) :
    embed₁ δ = { obj := fun r ↦ ⟨r, 1⟩, map := fun f ↦ homOfLE (Or.inr ⟨rfl, f.le⟩) } := rfl

/-- Object action of `InterleavingPoset.embed₁`. -/
@[simp, grind =]
lemma embed₁_obj (δ : ℝ≥0) (r : ℝ) : (embed₁ δ).obj r = ⟨r, 1⟩ := rfl

/-- Morphism action of `InterleavingPoset.embed₁`. -/
@[simp]
lemma embed₁_map (δ : ℝ≥0) {r s : ℝ} (f : r ⟶ s) :
    (embed₁ δ).map f = homOfLE (Or.inr ⟨rfl, f.le⟩) := rfl

/-- Cofinality of `embed₀ δ`: every `p : InterleavingPoset δ` satisfies
`p ≤ (embed₀ δ).obj (p.level + (δ : ℝ))`. -/
theorem le_embed₀_add (δ : ℝ≥0) (p : InterleavingPoset δ) :
    p ≤ (embed₀ δ).obj (p.level + (δ : ℝ)) := Or.inl le_rfl

/-- Cofinality of `embed₁ δ`: every `p : InterleavingPoset δ` satisfies
`p ≤ (embed₁ δ).obj (p.level + (δ : ℝ))`. -/
theorem le_embed₁_add (δ : ℝ≥0) (p : InterleavingPoset δ) :
    p ≤ (embed₁ δ).obj (p.level + (δ : ℝ)) := Or.inl le_rfl

/-- Lower Galois slice projection `InterleavingPoset δ → ℝ` onto the `0`-branch (`p.level` when
`p.branch = 0`, and `p.level + (δ : ℝ)` when `p.branch = 1`). -/
def sliceProj₀ (δ : ℝ≥0) (p : InterleavingPoset δ) : ℝ :=
  if p.branch = 0 then p.level else p.level + (δ : ℝ)

/-- Definitional unfolding of `InterleavingPoset.sliceProj₀`. -/
lemma sliceProj₀_def (δ : ℝ≥0) (p : InterleavingPoset δ) :
    sliceProj₀ δ p = if p.branch = 0 then p.level else p.level + (δ : ℝ) := rfl

/-- Evaluation of `InterleavingPoset.sliceProj₀` on branch `0`. -/
@[simp, grind =]
lemma sliceProj₀_mk_zero (δ : ℝ≥0) (r : ℝ) : sliceProj₀ δ ⟨r, 0⟩ = r := rfl

/-- Evaluation of `InterleavingPoset.sliceProj₀` on branch `1`. -/
@[simp, grind =]
lemma sliceProj₀_mk_one (δ : ℝ≥0) (r : ℝ) : sliceProj₀ δ ⟨r, 1⟩ = r + (δ : ℝ) := rfl

/-- Lower Galois slice projection `InterleavingPoset δ → ℝ` onto the `1`-branch
(`p.level + (δ : ℝ)` when `p.branch = 0`, and `p.level` when `p.branch = 1`). -/
def sliceProj₁ (δ : ℝ≥0) (p : InterleavingPoset δ) : ℝ :=
  if p.branch = 0 then p.level + (δ : ℝ) else p.level

/-- Definitional unfolding of `InterleavingPoset.sliceProj₁`. -/
lemma sliceProj₁_def (δ : ℝ≥0) (p : InterleavingPoset δ) :
    sliceProj₁ δ p = if p.branch = 0 then p.level + (δ : ℝ) else p.level := rfl

/-- Evaluation of `InterleavingPoset.sliceProj₁` on branch `0`. -/
@[simp, grind =]
lemma sliceProj₁_mk_zero (δ : ℝ≥0) (r : ℝ) : sliceProj₁ δ ⟨r, 0⟩ = r + (δ : ℝ) := rfl

/-- Evaluation of `InterleavingPoset.sliceProj₁` on branch `1`. -/
@[simp, grind =]
lemma sliceProj₁_mk_one (δ : ℝ≥0) (r : ℝ) : sliceProj₁ δ ⟨r, 1⟩ = r := rfl

/-- Order characterization of `embed₀ δ`: `p ≤ (embed₀ δ).obj r ↔ sliceProj₀ δ p ≤ r`. -/
@[grind =]
theorem le_embed₀_iff {δ : ℝ≥0} {p : InterleavingPoset δ} {r : ℝ} :
    p ≤ (embed₀ δ).obj r ↔ sliceProj₀ δ p ≤ r := by
  have hδ : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
  rcases p with ⟨rp, ⟨_ | _ | k, hk⟩⟩
  · change _ ↔ sliceProj₀ δ ⟨rp, 0⟩ ≤ r
    rw [sliceProj₀_mk_zero, embed₀_obj, le_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) And.right, fun h ↦ Or.inr ⟨rfl, h⟩⟩
  · change _ ↔ sliceProj₀ δ ⟨rp, 1⟩ ≤ r
    rw [sliceProj₀_mk_one, embed₀_obj, le_iff]
    exact ⟨fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ absurd heq Fin.zero_ne_one.symm, Or.inl⟩
  · omega

/-- `sliceProj₀ δ` is left Galois adjoint to `(embed₀ δ).obj`. -/
theorem galoisConnection_sliceProj₀ (δ : ℝ≥0) :
    GaloisConnection (sliceProj₀ δ) (embed₀ δ).obj := fun _ _ ↦ le_embed₀_iff.symm

/-- Order characterization of `embed₁ δ`: `p ≤ (embed₁ δ).obj r ↔ sliceProj₁ δ p ≤ r`. -/
@[grind =]
theorem le_embed₁_iff {δ : ℝ≥0} {p : InterleavingPoset δ} {r : ℝ} :
    p ≤ (embed₁ δ).obj r ↔ sliceProj₁ δ p ≤ r := by
  have hδ : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
  rcases p with ⟨rp, ⟨_ | _ | k, hk⟩⟩
  · change _ ↔ sliceProj₁ δ ⟨rp, 0⟩ ≤ r
    rw [sliceProj₁_mk_zero, embed₁_obj, le_iff]
    exact ⟨fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ absurd heq Fin.zero_ne_one, Or.inl⟩
  · change _ ↔ sliceProj₁ δ ⟨rp, 1⟩ ≤ r
    rw [sliceProj₁_mk_one, embed₁_obj, le_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) And.right, fun h ↦ Or.inr ⟨rfl, h⟩⟩
  · omega

/-- `sliceProj₁ δ` is left Galois adjoint to `(embed₁ δ).obj`. -/
theorem galoisConnection_sliceProj₁ (δ : ℝ≥0) :
    GaloisConnection (sliceProj₁ δ) (embed₁ δ).obj := fun _ _ ↦ le_embed₁_iff.symm

/-- Exact separation identity `|sliceProj₀ δ p - sliceProj₁ δ p| = (δ : ℝ)` at every element
`p : InterleavingPoset δ`. -/
@[simp]
theorem abs_sliceProj₀_sub_sliceProj₁ (δ : ℝ≥0) (p : InterleavingPoset δ) :
    |sliceProj₀ δ p - sliceProj₁ δ p| = (δ : ℝ) := by
  rcases p with ⟨r, ⟨_ | _ | k, hk⟩⟩
  · change |sliceProj₀ δ ⟨r, 0⟩ - sliceProj₁ δ ⟨r, 0⟩| = (δ : ℝ)
    rw [sliceProj₀_mk_zero, sliceProj₁_mk_zero, sub_add_cancel_left, abs_neg,
      abs_of_nonneg δ.coe_nonneg]
  · change |sliceProj₀ δ ⟨r, 1⟩ - sliceProj₁ δ ⟨r, 1⟩| = (δ : ℝ)
    rw [sliceProj₀_mk_one, sliceProj₁_mk_one, add_sub_cancel_left, abs_of_nonneg δ.coe_nonneg]
  · omega

end InterleavingPoset

end InterleavingPoset

section InterleavingPosetEquivalence

variable {C : Type*} [Category* C]

private lemma interleaving_cross_triangle {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) {r₁ r₂ r₃ : ℝ}
    (h1 : r₁ + (δ : ℝ) ≤ r₂) (h2 : r₂ + (δ : ℝ) ≤ r₃) (h13 : r₁ ≤ r₃) :
    (d.φ r₁ ≫ Y.map (homOfLE h1)) ≫ (d.ψ r₂ ≫ X.map (homOfLE h2)) = X.map (homOfLE h13) := by
  simp_rw [Category.assoc]
  rw [d.naturality_ψ_assoc h1, d.φ_ψ_assoc, ← X.map_comp, ← X.map_comp]
  exact congrArg X.map (Subsingleton.elim _ _)

/-- Extends a `(δ : ℝ)`-interleaving `d : Interleaving X Y δ.coe_nonneg` between 1-parameter
diagrams `X, Y : Preorder.Diagram ℝ C` to a diagram `Preorder.Diagram (InterleavingPoset δ) C`
sending `⟨r, 0⟩ ↦ X.obj r` and `⟨r, 1⟩ ↦ Y.obj r`. -/
def Interleaving.toPosetFunctor {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) :
    Preorder.Diagram (InterleavingPoset δ) C where
  obj p :=
    match p.branch with
    | ⟨0, _⟩ => X.obj p.level
    | ⟨1, _⟩ => Y.obj p.level
  map {p q} f :=
    match hp : p.branch, hq : q.branch with
    | ⟨0, _⟩, ⟨0, _⟩ => X.map (homOfLE (InterleavingPoset.level_le_of_le f.le))
    | ⟨1, _⟩, ⟨1, _⟩ => Y.map (homOfLE (InterleavingPoset.level_le_of_le f.le))
    | ⟨0, _⟩, ⟨1, _⟩ =>
      d.φ p.level ≫ Y.map (homOfLE (InterleavingPoset.level_add_le_of_le_of_branch_ne f.le
        fun h ↦ by rw [hp, hq] at h; cases congrArg Fin.val h))
    | ⟨1, _⟩, ⟨0, _⟩ =>
      d.ψ p.level ≫ X.map (homOfLE (InterleavingPoset.level_add_le_of_le_of_branch_ne f.le
        fun h ↦ by rw [hp, hq] at h; cases congrArg Fin.val h))
  map_id p := by
    rcases p with ⟨r, ⟨_ | _ | _, _⟩⟩
    · exact X.map_id r
    · exact Y.map_id r
    · omega
  map_comp {p q s} f g := by
    rcases p with ⟨rp, ⟨_ | _ | _, hp⟩⟩
    on_goal 3 => omega
    all_goals rcases q with ⟨rq, ⟨_ | _ | _, hq⟩⟩
    on_goal 6 => omega
    on_goal 3 => omega
    all_goals rcases s with ⟨rs, ⟨_ | _ | _, hs⟩⟩
    on_goal 12 => omega
    on_goal 9 => omega
    on_goal 6 => omega
    on_goal 3 => omega
    · simp only [← X.map_comp, homOfLE_comp]
    · rw [d.naturality_φ_assoc (InterleavingPoset.level_le_of_le f.le), ← Y.map_comp, homOfLE_comp]
    · exact (interleaving_cross_triangle d _ _ _).symm
    · simp only [Category.assoc, ← Y.map_comp, homOfLE_comp]
    · simp only [Category.assoc, ← X.map_comp, homOfLE_comp]
    · exact (interleaving_cross_triangle d.symm _ _ _).symm
    · rw [d.naturality_ψ_assoc (InterleavingPoset.level_le_of_le f.le), ← X.map_comp, homOfLE_comp]
    · simp only [← Y.map_comp, homOfLE_comp]

/-- Object action of `Interleaving.toPosetFunctor` on branch `0`. -/
@[simp, grind =]
lemma Interleaving.toPosetFunctor_obj_zero {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) (r : ℝ) :
    (Interleaving.toPosetFunctor d).obj ⟨r, 0⟩ = X.obj r := rfl

/-- Object action of `Interleaving.toPosetFunctor` on branch `1`. -/
@[simp, grind =]
lemma Interleaving.toPosetFunctor_obj_one {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) (r : ℝ) :
    (Interleaving.toPosetFunctor d).obj ⟨r, 1⟩ = Y.obj r := rfl

/-- Morphism action of `Interleaving.toPosetFunctor` from branch `0` to branch `0`. -/
@[simp, grind =]
lemma Interleaving.toPosetFunctor_map_zero_zero {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) {r s : ℝ}
    (f : (⟨r, 0⟩ : InterleavingPoset δ) ⟶ ⟨s, 0⟩) :
    (Interleaving.toPosetFunctor d).map f =
      X.map (homOfLE (InterleavingPoset.level_le_of_le f.le)) := rfl

/-- Morphism action of `Interleaving.toPosetFunctor` from branch `1` to branch `1`. -/
@[simp, grind =]
lemma Interleaving.toPosetFunctor_map_one_one {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) {r s : ℝ}
    (f : (⟨r, 1⟩ : InterleavingPoset δ) ⟶ ⟨s, 1⟩) :
    (Interleaving.toPosetFunctor d).map f =
      Y.map (homOfLE (InterleavingPoset.level_le_of_le f.le)) := rfl

/-- Morphism action of `Interleaving.toPosetFunctor` from branch `0` to branch `1`. -/
@[simp, grind =]
lemma Interleaving.toPosetFunctor_map_zero_one {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) {r s : ℝ}
    (f : (⟨r, 0⟩ : InterleavingPoset δ) ⟶ ⟨s, 1⟩) :
    (Interleaving.toPosetFunctor d).map f = d.φ r ≫
      Y.map (homOfLE (InterleavingPoset.level_add_le_of_le_of_branch_ne f.le Fin.zero_ne_one)) :=
  rfl

/-- Morphism action of `Interleaving.toPosetFunctor` from branch `1` to branch `0`. -/
@[simp, grind =]
lemma Interleaving.toPosetFunctor_map_one_zero {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) {r s : ℝ}
    (f : (⟨r, 1⟩ : InterleavingPoset δ) ⟶ ⟨s, 0⟩) :
    (Interleaving.toPosetFunctor d).map f = d.ψ r ≫ X.map
      (homOfLE (InterleavingPoset.level_add_le_of_le_of_branch_ne f.le Fin.zero_ne_one.symm)) :=
  rfl

/-- Canonical natural isomorphism `InterleavingPoset.embed₀ δ ⋙ d.toPosetFunctor ≅ X`. -/
def Interleaving.toPosetFunctorEmbed₀Iso {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) :
    InterleavingPoset.embed₀ δ ⋙ Interleaving.toPosetFunctor d ≅ X :=
  NatIso.ofComponents (fun r ↦ Iso.refl (X.obj r)) fun {_ _} f ↦ by
    dsimp only [Functor.comp_obj, Functor.comp_map, InterleavingPoset.embed₀_obj,
      InterleavingPoset.embed₀_map, toPosetFunctor_obj_zero, toPosetFunctor_map_zero_zero,
      Iso.refl_hom]
    rw [Category.comp_id, Category.id_comp]
    exact congrArg X.map (Subsingleton.elim _ _)

/-- Forward component of `Interleaving.toPosetFunctorEmbed₀Iso`. -/
@[simp]
lemma Interleaving.toPosetFunctorEmbed₀Iso_hom_app {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) (r : ℝ) :
    (Interleaving.toPosetFunctorEmbed₀Iso d).hom.app r = 𝟙 (X.obj r) := rfl

/-- Inverse component of `Interleaving.toPosetFunctorEmbed₀Iso`. -/
@[simp]
lemma Interleaving.toPosetFunctorEmbed₀Iso_inv_app {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) (r : ℝ) :
    (Interleaving.toPosetFunctorEmbed₀Iso d).inv.app r = 𝟙 (X.obj r) := rfl

/-- Canonical natural isomorphism `InterleavingPoset.embed₁ δ ⋙ d.toPosetFunctor ≅ Y`. -/
def Interleaving.toPosetFunctorEmbed₁Iso {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) :
    InterleavingPoset.embed₁ δ ⋙ Interleaving.toPosetFunctor d ≅ Y :=
  NatIso.ofComponents (fun r ↦ Iso.refl (Y.obj r)) fun {_ _} f ↦ by
    dsimp only [Functor.comp_obj, Functor.comp_map, InterleavingPoset.embed₁_obj,
      InterleavingPoset.embed₁_map, toPosetFunctor_obj_one, toPosetFunctor_map_one_one,
      Iso.refl_hom]
    rw [Category.comp_id, Category.id_comp]
    exact congrArg Y.map (Subsingleton.elim _ _)

/-- Forward component of `Interleaving.toPosetFunctorEmbed₁Iso`. -/
@[simp]
lemma Interleaving.toPosetFunctorEmbed₁Iso_hom_app {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) (r : ℝ) :
    (Interleaving.toPosetFunctorEmbed₁Iso d).hom.app r = 𝟙 (Y.obj r) := rfl

/-- Inverse component of `Interleaving.toPosetFunctorEmbed₁Iso`. -/
@[simp]
lemma Interleaving.toPosetFunctorEmbed₁Iso_inv_app {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) (r : ℝ) :
    (Interleaving.toPosetFunctorEmbed₁Iso d).inv.app r = 𝟙 (Y.obj r) := rfl

private lemma ofPosetFunctor_nat {δ : ℝ≥0} {A B : Preorder.Diagram ℝ C}
    {E₁ E₂ : Preorder.Diagram ℝ (InterleavingPoset δ)}
    (Z : Preorder.Diagram (InterleavingPoset δ) C) (eA : E₁ ⋙ Z ≅ A) (eB : E₂ ⋙ Z ≅ B)
    (hcross : ∀ t : ℝ, E₁.obj t ≤ E₂.obj (t + (δ : ℝ))) {r s : ℝ} (h : r ≤ s) :
    A.map (homOfLE h) ≫ (eA.inv.app s ≫ Z.map (homOfLE (hcross s)) ≫ eB.hom.app (s + (δ : ℝ))) =
      (eA.inv.app r ≫ Z.map (homOfLE (hcross r)) ≫ eB.hom.app (r + (δ : ℝ))) ≫
        B.map (homOfLE (add_le_add_left h (δ : ℝ))) := by
  have hZ : (E₁ ⋙ Z).map (homOfLE h) ≫ Z.map (homOfLE (hcross s)) =
      Z.map (homOfLE (hcross r)) ≫ (E₂ ⋙ Z).map (homOfLE (add_le_add_left h (δ : ℝ))) := by
    simp only [Functor.comp_map, ← Z.map_comp]
    exact congrArg Z.map (Subsingleton.elim _ _)
  rw [← Category.assoc, eA.inv.naturality (homOfLE h), Category.assoc,
    ← Category.assoc ((E₁ ⋙ Z).map _), hZ, Category.assoc,
    eB.hom.naturality (homOfLE (add_le_add_left h (δ : ℝ))), Category.assoc, Category.assoc]

private lemma ofPosetFunctor_tri {δ : ℝ≥0} {A B : Preorder.Diagram ℝ C}
    {E₁ E₂ : Preorder.Diagram ℝ (InterleavingPoset δ)}
    (Z : Preorder.Diagram (InterleavingPoset δ) C) (eA : E₁ ⋙ Z ≅ A) (eB : E₂ ⋙ Z ≅ B)
    (hc₁ : ∀ t : ℝ, E₁.obj t ≤ E₂.obj (t + (δ : ℝ)))
    (hc₂ : ∀ t : ℝ, E₂.obj t ≤ E₁.obj (t + (δ : ℝ))) (r : ℝ) :
    (eA.inv.app r ≫ Z.map (homOfLE (hc₁ r)) ≫ eB.hom.app (r + (δ : ℝ))) ≫
      (eB.inv.app (r + (δ : ℝ)) ≫ Z.map (homOfLE (hc₂ (r + (δ : ℝ)))) ≫
        eA.hom.app (r + (δ : ℝ) + (δ : ℝ))) =
      A.map (homOfLE
        ((le_add_of_nonneg_right δ.coe_nonneg).trans (le_add_of_nonneg_right δ.coe_nonneg))) := by
  have hle : r ≤ r + (δ : ℝ) + (δ : ℝ) :=
    (le_add_of_nonneg_right δ.coe_nonneg).trans (le_add_of_nonneg_right δ.coe_nonneg)
  have hZ : Z.map (homOfLE (hc₁ r)) ≫ Z.map (homOfLE (hc₂ (r + (δ : ℝ)))) =
      (E₁ ⋙ Z).map (homOfLE hle) := by
    rw [Functor.comp_map, ← Z.map_comp]
    exact congrArg Z.map (Subsingleton.elim _ _)
  simp only [Category.assoc]
  rw [← Category.assoc (eB.hom.app _), eB.hom_inv_id_app, Category.id_comp,
    ← Category.assoc (Z.map _), hZ, eA.hom.naturality (homOfLE hle), ← Category.assoc,
    eA.inv_hom_id_app, Category.id_comp]

/-- Reconstructs a `(δ : ℝ)`-interleaving between `X` and `Y` from a diagram
`Z : Preorder.Diagram (InterleavingPoset δ) C` equipped with slice isomorphisms
`e₀ : InterleavingPoset.embed₀ δ ⋙ Z ≅ X` and `e₁ : InterleavingPoset.embed₁ δ ⋙ Z ≅ Y`. -/
def Interleaving.ofPosetFunctor {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (Z : Preorder.Diagram (InterleavingPoset δ) C)
    (e₀ : InterleavingPoset.embed₀ δ ⋙ Z ≅ X) (e₁ : InterleavingPoset.embed₁ δ ⋙ Z ≅ Y) :
    Interleaving X Y δ.coe_nonneg where
  φ r := e₀.inv.app r ≫ Z.map (homOfLE (Or.inl le_rfl :
    (InterleavingPoset.embed₀ δ).obj r ≤ (InterleavingPoset.embed₁ δ).obj (r + (δ : ℝ)))) ≫
    e₁.hom.app (r + (δ : ℝ))
  ψ r := e₁.inv.app r ≫ Z.map (homOfLE (Or.inl le_rfl :
    (InterleavingPoset.embed₁ δ).obj r ≤ (InterleavingPoset.embed₀ δ).obj (r + (δ : ℝ)))) ≫
    e₀.hom.app (r + (δ : ℝ))
  naturality_φ h := by exact ofPosetFunctor_nat Z e₀ e₁ (fun _ ↦ Or.inl le_rfl) h
  naturality_ψ h := by exact ofPosetFunctor_nat Z e₁ e₀ (fun _ ↦ Or.inl le_rfl) h
  φ_ψ r := by exact ofPosetFunctor_tri Z e₀ e₁ (fun _ ↦ Or.inl le_rfl) (fun _ ↦ Or.inl le_rfl) r
  ψ_φ r := by exact ofPosetFunctor_tri Z e₁ e₀ (fun _ ↦ Or.inl le_rfl) (fun _ ↦ Or.inl le_rfl) r

/-- Forward component formula for `Interleaving.ofPosetFunctor`. -/
@[simp, grind =]
lemma Interleaving.ofPosetFunctor_φ {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (Z : Preorder.Diagram (InterleavingPoset δ) C)
    (e₀ : InterleavingPoset.embed₀ δ ⋙ Z ≅ X) (e₁ : InterleavingPoset.embed₁ δ ⋙ Z ≅ Y) (r : ℝ) :
    (Interleaving.ofPosetFunctor Z e₀ e₁).φ r =
      e₀.inv.app r ≫ Z.map (homOfLE (Or.inl le_rfl :
        (InterleavingPoset.embed₀ δ).obj r ≤ (InterleavingPoset.embed₁ δ).obj (r + (δ : ℝ)))) ≫
        e₁.hom.app (r + (δ : ℝ)) := rfl

/-- Backward component formula for `Interleaving.ofPosetFunctor`. -/
@[simp, grind =]
lemma Interleaving.ofPosetFunctor_ψ {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (Z : Preorder.Diagram (InterleavingPoset δ) C)
    (e₀ : InterleavingPoset.embed₀ δ ⋙ Z ≅ X) (e₁ : InterleavingPoset.embed₁ δ ⋙ Z ≅ Y) (r : ℝ) :
    (Interleaving.ofPosetFunctor Z e₀ e₁).ψ r =
      e₁.inv.app r ≫ Z.map (homOfLE (Or.inl le_rfl :
        (InterleavingPoset.embed₁ δ).obj r ≤ (InterleavingPoset.embed₀ δ).obj (r + (δ : ℝ)))) ≫
        e₀.hom.app (r + (δ : ℝ)) := rfl

/-- Left-inverse recovery: reconstructing an interleaving via `Interleaving.ofPosetFunctor` from
`d.toPosetFunctor` and its canonical slice isomorphisms recovers `d`. -/
@[simp]
theorem Interleaving.ofPosetFunctor_toPosetFunctor {δ : ℝ≥0} {X Y : Preorder.Diagram ℝ C}
    (d : Interleaving X Y δ.coe_nonneg) :
    Interleaving.ofPosetFunctor (Interleaving.toPosetFunctor d)
      (Interleaving.toPosetFunctorEmbed₀Iso d) (Interleaving.toPosetFunctorEmbed₁Iso d) = d := by
  ext r
  · rw [ofPosetFunctor_φ]
    exact (Category.id_comp _).trans ((Category.comp_id _).trans ((congrArg (d.φ r ≫ ·)
      ((congrArg Y.map (Subsingleton.elim _ (𝟙 (r + (δ : ℝ))))).trans (Y.map_id _))).trans
      (Category.comp_id _)))
  · rw [ofPosetFunctor_ψ]
    exact (Category.id_comp _).trans ((Category.comp_id _).trans ((congrArg (d.ψ r ≫ ·)
      ((congrArg X.map (Subsingleton.elim _ (𝟙 (r + (δ : ℝ))))).trans (X.map_id _))).trans
      (Category.comp_id _)))

/-- Bubenik-de Silva-Scott functorial characterization: 1-parameter diagrams `X, Y : ℝ ⥤ C` admit a
`(δ : ℝ)`-interleaving (`δ : ℝ≥0`) if and only if there exists a diagram
`Z : Preorder.Diagram (InterleavingPoset δ) C` whose slice restrictions along `embed₀ δ` and
`embed₁ δ` are naturally isomorphic to `X` and `Y`. -/
theorem nonempty_interleaving_iff_exists_posetFunctor (δ : ℝ≥0) (X Y : Preorder.Diagram ℝ C) :
    Nonempty (Interleaving X Y δ.coe_nonneg) ↔
      ∃ Z : Preorder.Diagram (InterleavingPoset δ) C,
        Nonempty (InterleavingPoset.embed₀ δ ⋙ Z ≅ X) ∧
          Nonempty (InterleavingPoset.embed₁ δ ⋙ Z ≅ Y) :=
  ⟨fun ⟨d⟩ ↦ ⟨Interleaving.toPosetFunctor d,
    ⟨Interleaving.toPosetFunctorEmbed₀Iso d⟩, ⟨Interleaving.toPosetFunctorEmbed₁Iso d⟩⟩,
    fun ⟨Z, ⟨e₀⟩, ⟨e₁⟩⟩ ↦ ⟨Interleaving.ofPosetFunctor Z e₀ e₁⟩⟩

end InterleavingPosetEquivalence

section StepDiagramAndSublevelBridge

/-- Step persistence diagram `r ↦ if a ≤ r then 1 else 0` in `Preorder.Diagram ℝ (Fin 2)` jumping
from `0` to `1` at threshold `a : ℝ`. -/
noncomputable def stepDiagram (a : ℝ) : Preorder.Diagram ℝ (Fin 2) where
  obj r :=
    have := Classical.propDecidable (a ≤ r)
    if a ≤ r then 1 else 0
  map {r _} f :=
    homOfLE <| by
      classical
      by_cases hr : a ≤ r
      · rw [ite_eq_left hr, ite_eq_left (hr.trans f.le)]
      · rw [ite_eq_right hr]; exact Fin.zero_le _

/-- Definitional object unfolding of `stepDiagram`. -/
lemma stepDiagram_def (a r : ℝ) :
    (stepDiagram a).obj r =
      (have := Classical.propDecidable (a ≤ r); if a ≤ r then (1 : Fin 2) else 0) := rfl

/-- Value of `stepDiagram a` at parameters `a ≤ r`. -/
lemma stepDiagram_obj_of_le {a r : ℝ} (h : a ≤ r) : (stepDiagram a).obj r = 1 :=
  ite_eq_left h

/-- Value of `stepDiagram a` at parameters `r < a`. -/
lemma stepDiagram_obj_of_lt {a r : ℝ} (h : r < a) : (stepDiagram a).obj r = 0 :=
  ite_eq_right h.not_ge

/-- Value of `stepDiagram a` at the threshold `r = a`. -/
@[simp, grind =]
lemma stepDiagram_obj_self (a : ℝ) : (stepDiagram a).obj a = 1 := stepDiagram_obj_of_le le_rfl

/-- Characterization `(stepDiagram a).obj r = 1 ↔ a ≤ r`. -/
@[simp, grind =]
lemma stepDiagram_obj_eq_one_iff {a r : ℝ} : (stepDiagram a).obj r = 1 ↔ a ≤ r := by
  by_cases h : a ≤ r
  · exact iff_of_true (stepDiagram_obj_of_le h) h
  · exact iff_of_false (by rw [stepDiagram_obj_of_lt (lt_of_not_ge h)]; exact Fin.zero_ne_one) h

/-- Characterization `(stepDiagram a).obj r = 0 ↔ r < a`. -/
@[simp, grind =]
lemma stepDiagram_obj_eq_zero_iff {a r : ℝ} : (stepDiagram a).obj r = 0 ↔ r < a := by
  by_cases h : a ≤ r
  · exact iff_of_false
      (by rw [stepDiagram_obj_of_le h]; exact Fin.zero_ne_one.symm) (not_lt_of_ge h)
  · exact iff_of_true (stepDiagram_obj_of_lt (lt_of_not_ge h)) (lt_of_not_ge h)

/-- Explicit `δ`-interleaving between `stepDiagram a` and `stepDiagram b` when `|a - b| ≤ δ`. -/
noncomputable def interleavingStepDiagram {a b δ : ℝ} (h : |a - b| ≤ δ) :
    Interleaving (stepDiagram a) (stepDiagram b) ((abs_nonneg (a - b)).trans h) where
  φ r := homOfLE <| by
    by_cases hr : a ≤ r
    · rw [stepDiagram_obj_of_le hr, stepDiagram_obj_of_le (by linarith [(abs_sub_le_iff.mp h).2])]
    · rw [stepDiagram_obj_of_lt (lt_of_not_ge hr)]; exact Fin.zero_le _
  ψ r := homOfLE <| by
    by_cases hr : b ≤ r
    · rw [stepDiagram_obj_of_le hr, stepDiagram_obj_of_le (by linarith [(abs_sub_le_iff.mp h).1])]
    · rw [stepDiagram_obj_of_lt (lt_of_not_ge hr)]; exact Fin.zero_le _
  naturality_φ _ := Subsingleton.elim _ _
  naturality_ψ _ := Subsingleton.elim _ _
  φ_ψ _ := Subsingleton.elim _ _
  ψ_φ _ := Subsingleton.elim _ _

/-- Forward component expression for `interleavingStepDiagram`. -/
lemma interleavingStepDiagram_φ_eq_homOfLE {a b δ : ℝ} (h : |a - b| ≤ δ) (r : ℝ)
    (hle : (stepDiagram a).obj r ≤ (stepDiagram b).obj (r + δ)) :
    (interleavingStepDiagram h).φ r = homOfLE hle := Subsingleton.elim _ _

/-- Backward component expression for `interleavingStepDiagram`. -/
lemma interleavingStepDiagram_ψ_eq_homOfLE {a b δ : ℝ} (h : |a - b| ≤ δ) (r : ℝ)
    (hle : (stepDiagram b).obj r ≤ (stepDiagram a).obj (r + δ)) :
    (interleavingStepDiagram h).ψ r = homOfLE hle := Subsingleton.elim _ _

/-- Two step diagrams `stepDiagram a` and `stepDiagram b` admit a `δ`-interleaving (`0 ≤ δ`) if and
only if `|a - b| ≤ δ`. -/
theorem nonempty_interleaving_stepDiagram_iff {a b δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (Interleaving (stepDiagram a) (stepDiagram b) hδ) ↔ |a - b| ≤ δ := by
  refine ⟨fun ⟨d⟩ ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩, fun h ↦ ⟨interleavingStepDiagram h⟩⟩
  · have hψ : (stepDiagram b).obj b ≤ (stepDiagram a).obj (b + δ) := (d.ψ b).le
    rw [stepDiagram_obj_self] at hψ
    by_contra hnot
    rw [stepDiagram_obj_of_lt (by linarith)] at hψ
    exact absurd hψ (by decide)
  · have hφ : (stepDiagram a).obj a ≤ (stepDiagram b).obj (a + δ) := (d.φ a).le
    rw [stepDiagram_obj_self] at hφ
    by_contra hnot
    rw [stepDiagram_obj_of_lt (by linarith)] at hφ
    exact absurd hφ (by decide)

/-- Exact 1-parameter interleaving distance between step diagrams:
`realInterleavingDist (stepDiagram a) (stepDiagram b) = ENNReal.ofReal |a - b|`. -/
@[simp]
theorem realInterleavingDist_stepDiagram (a b : ℝ) :
    realInterleavingDist (stepDiagram a) (stepDiagram b) = ENNReal.ofReal |a - b| := by
  refine le_antisymm ?_ ?_
  · let δ₀ : ℝ≥0 := ⟨|a - b|, abs_nonneg (a - b)⟩
    rw [realInterleavingDist_def, ENNReal.ofReal_eq_coe_nnreal (abs_nonneg (a - b))]
    exact interleavingDist_le_of_interleaving (δ := δ₀) (interleavingStepDiagram le_rfl)
  · rw [realInterleavingDist_def, interleavingDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨d⟩, rfl⟩
    dsimp only
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal
      ((nonempty_interleaving_stepDiagram_iff
        (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)).mp ⟨d⟩)

/-- Injectivity of `stepDiagram : ℝ → Preorder.Diagram ℝ (Fin 2)`. -/
theorem stepDiagram_injective : Function.Injective stepDiagram := by
  intro a b hab
  have hd : realInterleavingDist (stepDiagram a) (stepDiagram b) = 0 := by
    rw [hab, realInterleavingDist_self]
  rw [realInterleavingDist_stepDiagram, ENNReal.ofReal_eq_zero] at hd
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hd)

/-- Ambient-subset sublevel diagram `p ↦ {x : S | τ x ≤ p}` in `Preorder.Diagram P (Set S)`
associated with a filtration function `τ : S → P`. -/
def sublevelPosetDiagram {P : Type*} [Preorder P] {S : Type*} (τ : S → P) :
    Preorder.Diagram P (Set S) where
  obj p := {x : S | τ x ≤ p}
  map f := homOfLE fun _ hx ↦ hx.trans f.le

/-- Definitional unfolding of `sublevelPosetDiagram`. -/
lemma sublevelPosetDiagram_def {P : Type*} [Preorder P] {S : Type*} (τ : S → P) :
    sublevelPosetDiagram τ =
      { obj := fun p ↦ {x : S | τ x ≤ p}
        map := fun f ↦ homOfLE fun _ hx ↦ hx.trans f.le } := rfl

/-- Object evaluation of `sublevelPosetDiagram` at `p`. -/
@[simp, grind =]
lemma sublevelPosetDiagram_obj {P : Type*} [Preorder P] {S : Type*} (τ : S → P) (p : P) :
    (sublevelPosetDiagram τ).obj p = {x : S | τ x ≤ p} := rfl

/-- Ambient sublevel-set interleaving characterization: `sublevelPosetDiagram f` and
`sublevelPosetDiagram g` admit a `δ`-interleaving (`0 ≤ δ`) iff `∀ x : S, |f x - g x| ≤ δ`. -/
theorem nonempty_interleaving_sublevelPosetDiagram_iff {S : Type*} (f g : S → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    Nonempty (Interleaving (sublevelPosetDiagram f) (sublevelPosetDiagram g) hδ) ↔
      ∀ x : S, |f x - g x| ≤ δ := by
  refine ⟨fun ⟨d⟩ x ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩, fun hfg ↦ ?_⟩
  · have hx : f x ≤ g x + δ := (d.ψ (g x)).le (le_rfl : g x ≤ g x); linarith
  · have hx : g x ≤ f x + δ := (d.φ (f x)).le (le_rfl : f x ≤ f x); linarith
  · exact ⟨{ φ := fun r ↦ homOfLE fun x (hx : f x ≤ r) ↦
               show g x ≤ r + δ by linarith [(abs_sub_le_iff.mp (hfg x)).2]
             ψ := fun r ↦ homOfLE fun x (hx : g x ≤ r) ↦
               show f x ≤ r + δ by linarith [(abs_sub_le_iff.mp (hfg x)).1]
             naturality_φ := fun _ ↦ Subsingleton.elim _ _
             naturality_ψ := fun _ ↦ Subsingleton.elim _ _
             φ_ψ := fun _ ↦ Subsingleton.elim _ _
             ψ_φ := fun _ ↦ Subsingleton.elim _ _ }⟩

/-- Canonical ambient-point-preserving `δ`-interleaving between `Preorder.sublevelSetFunctor f`
and `Preorder.sublevelSetFunctor g` in `Type u` induced by `∀ x : S, |f x - g x| ≤ δ` (`0 ≤ δ`). -/
def interleavingSublevelSetFunctorOfAbsSubLe {S : Type u} {f g : S → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hfg : ∀ x : S, |f x - g x| ≤ δ) :
    Interleaving (Preorder.sublevelSetFunctor f) (Preorder.sublevelSetFunctor g) hδ :=
  Interleaving.ofNatTransPair hδ
    (Preorder.sublevelShiftNatTrans δ id fun x ↦ by
      dsimp only [id_eq]; linarith [(abs_sub_le_iff.mp (hfg x)).2])
    (Preorder.sublevelShiftNatTrans δ id fun x ↦ by
      dsimp only [id_eq]; linarith [(abs_sub_le_iff.mp (hfg x)).1])
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Forward underlying-element action of `interleavingSublevelSetFunctorOfAbsSubLe`. -/
@[grind =]
lemma interleavingSublevelSetFunctorOfAbsSubLe_φ_coe {S : Type u} {f g : S → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hfg : ∀ x : S, |f x - g x| ≤ δ) (r : ℝ)
    (x : (Preorder.sublevelSetFunctor f).obj r) :
    (((interleavingSublevelSetFunctorOfAbsSubLe hδ hfg).φ r x) : {y : S // g y ≤ r + δ}).1 =
      x.1 := rfl

/-- Backward underlying-element action of `interleavingSublevelSetFunctorOfAbsSubLe`. -/
@[grind =]
lemma interleavingSublevelSetFunctorOfAbsSubLe_ψ_coe {S : Type u} {f g : S → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hfg : ∀ x : S, |f x - g x| ≤ δ) (r : ℝ)
    (y : (Preorder.sublevelSetFunctor g).obj r) :
    (((interleavingSublevelSetFunctorOfAbsSubLe hδ hfg).ψ r y) : {x : S // f x ≤ r + δ}).1 =
      y.1 := rfl

/-- Equivalence between pointwise proximity `∀ x : S, |f x - g x| ≤ δ` (ambient sublevel-set
`δ`-interleaving) and existence of an ambient-point-preserving categorical `δ`-interleaving between
`Preorder.sublevelSetFunctor f` and `Preorder.sublevelSetFunctor g`. -/
theorem exists_ambient_interleaving_sublevelSetFunctor_iff {S : Type u} (f g : S → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (∃ d : Interleaving (Preorder.sublevelSetFunctor f) (Preorder.sublevelSetFunctor g) hδ,
      (∀ (r : ℝ) (x : (Preorder.sublevelSetFunctor f).obj r), (d.φ r x).1 = x.1) ∧
      (∀ (r : ℝ) (y : (Preorder.sublevelSetFunctor g).obj r), (d.ψ r y).1 = y.1)) ↔
      ∀ x : S, |f x - g x| ≤ δ := by
  refine ⟨?_, fun hfg ↦ ⟨interleavingSublevelSetFunctorOfAbsSubLe hδ hfg,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  rintro ⟨d, hφ, hψ⟩ x
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have hy := (d.ψ (g x) ⟨x, le_rfl⟩).2; rw [hψ (g x) ⟨x, le_rfl⟩] at hy; linarith
  · have hx := (d.φ (f x) ⟨x, le_rfl⟩).2; rw [hφ (f x) ⟨x, le_rfl⟩] at hx; linarith

/-- Pointwise proximity `∀ x : S, |f x - g x| ≤ δ` (`0 ≤ δ`) bounds
`realInterleavingDist (Preorder.sublevelSetFunctor f) (Preorder.sublevelSetFunctor g)` above by
`ENNReal.ofReal δ`. -/
theorem realInterleavingDist_sublevelSetFunctor_le_of_forall_abs_sub_le {S : Type u}
    {f g : S → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ x : S, |f x - g x| ≤ δ) :
    realInterleavingDist (Preorder.sublevelSetFunctor f) (Preorder.sublevelSetFunctor g) ≤
      ENNReal.ofReal δ := by
  let δ₀ : ℝ≥0 := ⟨δ, hδ⟩
  rw [realInterleavingDist_def, ENNReal.ofReal_eq_coe_nnreal hδ]
  exact interleavingDist_le_of_interleaving (δ := δ₀)
    (interleavingSublevelSetFunctorOfAbsSubLe hδ hfg)

/-- Supremum-norm stability of `Preorder.sublevelSetFunctor` on a finite domain `S`:
`realInterleavingDist (Preorder.sublevelSetFunctor f) (Preorder.sublevelSetFunctor g) ≤
  ENNReal.ofReal (dist f g)`. -/
theorem realInterleavingDist_sublevelSetFunctor_le {S : Type u} [Fintype S] (f g : S → ℝ) :
    realInterleavingDist (Preorder.sublevelSetFunctor f) (Preorder.sublevelSetFunctor g) ≤
      ENNReal.ofReal (dist f g) :=
  realInterleavingDist_sublevelSetFunctor_le_of_forall_abs_sub_le dist_nonneg fun x ↦
    (Real.dist_eq (f x) (g x)).symm.le.trans (dist_le_pi_dist f g x)

/-- `Fin 2` coordinate-swap witness: `Preorder.sublevelSetFunctor ![0, 1]` and
`Preorder.sublevelSetFunctor ![1, 0]` are `0`-interleaved in `Type` via `Equiv.swap 0 1`. -/
theorem nonempty_interleaving_zero_sublevelSetFunctor_swap :
    Nonempty (Interleaving
      (Preorder.sublevelSetFunctor ![(0 : ℝ), 1])
      (Preorder.sublevelSetFunctor ![(1 : ℝ), 0])
      (le_refl (0 : ℝ))) := by
  have hswap : ∀ i : Fin 2, ![(1 : ℝ), 0] (Equiv.swap 0 1 i) ≤ ![(0 : ℝ), 1] i + 0 := by
    intro i; fin_cases i <;> simp
  have hswap' : ∀ i : Fin 2, ![(0 : ℝ), 1] (Equiv.swap 0 1 i) ≤ ![(1 : ℝ), 0] i + 0 := by
    intro i; fin_cases i <;> simp
  refine ⟨Interleaving.ofNatTransPair (le_refl (0 : ℝ))
    (Preorder.sublevelShiftNatTrans 0 (Equiv.swap 0 1) hswap)
    (Preorder.sublevelShiftNatTrans 0 (Equiv.swap 0 1) hswap')
    (fun _ ↦ ?_) (fun _ ↦ ?_)⟩ <;>
    { ext x; exact Subtype.ext (Equiv.swap_apply_self 0 1 x.1) }

/-- `Fin 2` ambient-inclusion failure witness: although `Preorder.sublevelSetFunctor ![0, 1]` and
`Preorder.sublevelSetFunctor ![1, 0]` are `0`-interleaved in `Type`, their ambient sublevel
filtrations `sublevelPosetDiagram ![0, 1]` and `sublevelPosetDiagram ![1, 0]` fail
`0`-interleaving. -/
theorem not_nonempty_interleaving_zero_sublevelPosetDiagram_swap :
    ¬ Nonempty (Interleaving
        (sublevelPosetDiagram ![(0 : ℝ), 1])
        (sublevelPosetDiagram ![(1 : ℝ), 0])
        (le_refl (0 : ℝ))) := by
  rw [nonempty_interleaving_sublevelPosetDiagram_iff _ _ (le_refl (0 : ℝ))]
  intro h; have h0 := h 0; norm_num at h0

end StepDiagramAndSublevelBridge

end CategoryTheory
