module

public import PaperLib.Combinatorics.Digraph.Boundary

/-!
# Cayley Digraphs on Groups

This module develops the theory of (right-action) Cayley digraphs `Digraph.cayley G S` on an
arbitrary group `G` with connection set `S : Set G`, where `(x, y)` is a directed arc if and only
if `x⁻¹ * y ∈ S`:

1. **Definition and basic algebra**:
   `Digraph.cayley`, adjacency characterization, extreme cases (`∅`, `Set.univ`), monotonicity,
   converse (`(cayley G S).reverse = cayley G S⁻¹`), reflexivity and looplessness
   characterizations via `1 ∈ S`, reflexive closure, and loopless truncation.
2. **Left-multiplication automorphisms and vertex-transitivity**:
   the explicit automorphism `Digraph.cayleyLeftMulIso G S g` acting by left translation
   `x ↦ g * x`, its group-action laws, and vertex-transitivity of every Cayley digraph
   (`Digraph.isVertexTransitive_cayley`).
3. **Neighborhoods, cardinalities, local finiteness, and pointwise set images**:
   explicit out- and in-neighborhood formulas, uniform `Set.encard` and `Set.ncard` regularities,
   equivalence of out-local finiteness and local finiteness with `S.Finite`, and identification of
   `outImage`, `inImage`, and `extBoundary` with the pointwise products `F * S`, `F * S⁻¹`, and
   `(F * S) \ F`.
4. **Nontrivial witnesses**:
   positive and negative witnesses for reflexivity, looplessness, and vertex-transitivity on the
   nontrivial finite group `Multiplicative (ZMod 3)`.

## Main declarations

- `Digraph.cayley`, `Digraph.reverse_cayley`, `Digraph.isReflexive_cayley_iff`,
  `Digraph.isLoopless_cayley_iff`, `Digraph.reflClosure_cayley`, `Digraph.loopless_cayley`
- `Digraph.cayleyLeftMulIso`, `Digraph.isVertexTransitive_cayley`
- `Digraph.outNeighborSet_cayley`, `Digraph.inNeighborSet_cayley`,
  `Digraph.encard_outNeighborSet_cayley`, `Digraph.encard_inNeighborSet_cayley`,
  `Digraph.ncard_outNeighborSet_cayley`, `Digraph.ncard_inNeighborSet_cayley`,
  `Digraph.isOutLocallyFinite_cayley_iff`, `Digraph.isLocallyFinite_cayley_iff`,
  `Digraph.outImage_cayley`, `Digraph.inImage_cayley`, `Digraph.extBoundary_cayley`
-/

@[expose] public section

namespace Digraph

section Basic
open scoped Pointwise

/-- The Cayley digraph of a group `G` with connection set `S`, having a directed arc from `x` to
`y` whenever `x⁻¹ * y ∈ S`. -/
def cayley (G : Type*) [Group G] (S : Set G) : Digraph G where
  Adj x y := x⁻¹ * y ∈ S

/-- Definitional unfolding of `Digraph.cayley`. -/
lemma cayley_def (G : Type*) [Group G] (S : Set G) :
    cayley G S = ⟨fun x y ↦ x⁻¹ * y ∈ S⟩ := rfl

variable {G : Type*} [Group G]

/-- Adjacency characterization for `Digraph.cayley`. -/
@[simp, grind =] theorem cayley_adj (S : Set G) (x y : G) :
    (cayley G S).Adj x y ↔ x⁻¹ * y ∈ S := .rfl

/-- The Cayley digraph with empty connection set is the empty digraph `⊥`. -/
@[simp] theorem cayley_empty : cayley G ∅ = ⊥ := by
  ext x y; simp

/-- The Cayley digraph with universal connection set is the complete digraph `⊤`. -/
@[simp] theorem cayley_univ : cayley G Set.univ = ⊤ := by
  ext x y; simp

/-- `Digraph.cayley G` is monotone with respect to subset inclusion of connection sets. -/
@[gcongr, mono] theorem cayley_mono : Monotone (cayley G) :=
  fun _ _ hST _ _ h ↦ hST h

/-- Reversing all arcs of a Cayley digraph inverts its connection set. -/
@[simp] theorem reverse_cayley (S : Set G) : (cayley G S).reverse = cayley G S⁻¹ := by
  ext x y
  simp [Set.mem_inv]

/-- A Cayley digraph is reflexive if and only if its connection set contains `1`. -/
theorem isReflexive_cayley_iff (S : Set G) : (cayley G S).IsReflexive ↔ (1 : G) ∈ S := by
  simp [isReflexive_iff]

/-- A Cayley digraph is loopless if and only if its connection set does not contain `1`. -/
theorem isLoopless_cayley_iff (S : Set G) : (cayley G S).IsLoopless ↔ (1 : G) ∉ S := by
  simp [isLoopless_iff]

/-- The reflexive closure of a Cayley digraph adjoins `1` to its connection set. -/
theorem reflClosure_cayley (S : Set G) : (cayley G S).reflClosure = cayley G (insert 1 S) := by
  ext x y
  simp only [reflClosure_adj, cayley_adj, Set.mem_insert_iff, inv_mul_eq_one, or_comm]

/-- The loopless truncation of a Cayley digraph removes `1` from its connection set. -/
theorem loopless_cayley (S : Set G) : (cayley G S).loopless = cayley G (S \ {1}) := by
  ext x y
  simp only [loopless_adj, cayley_adj, Set.mem_sdiff, Set.mem_singleton_iff, ne_eq, inv_mul_eq_one]

end Basic

section Automorphisms

/-- Left multiplication by `g : G` as an automorphism of the Cayley digraph `cayley G S`. -/
def cayleyLeftMulIso (G : Type*) [Group G] (S : Set G) (g : G) :
    (cayley G S).Iso (cayley G S) where
  toFun x := g * x
  invFun x := g⁻¹ * x
  left_inv x := inv_mul_cancel_left g x
  right_inv x := mul_inv_cancel_left g x
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, cayley_adj, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The underlying vertex equivalence of `Digraph.cayleyLeftMulIso` is left multiplication. -/
lemma cayleyLeftMulIso_def (G : Type*) [Group G] (S : Set G) (g : G) :
    (cayleyLeftMulIso G S g).toEquiv = Equiv.mulLeft g := rfl

section
variable {G : Type*} [Group G]

/-- Evaluation of `Digraph.cayleyLeftMulIso` acts by left multiplication. -/
@[simp] theorem cayleyLeftMulIso_apply (S : Set G) (g x : G) :
    cayleyLeftMulIso G S g x = g * x := rfl

/-- Evaluation of `(cayleyLeftMulIso G S g).symm` acts by left multiplication by `g⁻¹`. -/
@[simp] theorem cayleyLeftMulIso_symm_apply (S : Set G) (g x : G) :
    (cayleyLeftMulIso G S g).symm x = g⁻¹ * x := rfl

/-- Left multiplication by `1` induces the identity automorphism of `cayley G S`. -/
@[simp] theorem cayleyLeftMulIso_one (S : Set G) :
    cayleyLeftMulIso G S 1 = RelIso.refl _ := by
  ext x; simp

/-- Left multiplication automorphisms compose contravariantly with group multiplication. -/
theorem cayleyLeftMulIso_mul (S : Set G) (g h : G) :
    cayleyLeftMulIso G S (g * h) = (cayleyLeftMulIso G S h).trans (cayleyLeftMulIso G S g) := by
  ext x; simp [mul_assoc]

end

/-- Every Cayley digraph on a group is vertex-transitive. -/
theorem isVertexTransitive_cayley (G : Type*) [Group G] (S : Set G) :
    (cayley G S).IsVertexTransitive := fun u v ↦
  ⟨cayleyLeftMulIso G S (v * u⁻¹), by simp⟩

end Automorphisms

section NeighborhoodsAndImages
open scoped Pointwise
variable {G : Type*} [Group G]

/-- The out-neighborhood of `x` in `cayley G S` is the left translate `(x * ·) '' S`. -/
theorem outNeighborSet_cayley (S : Set G) (x : G) :
    (cayley G S).outNeighborSet x = (x * ·) '' S := by
  ext y
  refine ⟨fun hy ↦ ⟨x⁻¹ * y, hy, mul_inv_cancel_left x y⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩
  simpa using hs

/-- The out-neighborhood of the identity `1` in `cayley G S` is `S`. -/
@[simp] theorem outNeighborSet_cayley_one (S : Set G) :
    (cayley G S).outNeighborSet 1 = S := by
  simp [outNeighborSet_cayley]

/-- The in-neighborhood of `x` in `cayley G S` is the left translate `(x * ·) '' S⁻¹`. -/
theorem inNeighborSet_cayley (S : Set G) (x : G) :
    (cayley G S).inNeighborSet x = (x * ·) '' S⁻¹ := by
  rw [← outNeighborSet_reverse, reverse_cayley, outNeighborSet_cayley]

/-- The in-neighborhood of the identity `1` in `cayley G S` is `S⁻¹`. -/
@[simp] theorem inNeighborSet_cayley_one (S : Set G) :
    (cayley G S).inNeighborSet 1 = S⁻¹ := by
  simp [inNeighborSet_cayley]

/-- Every vertex in `cayley G S` has out-neighborhood of `encard` equal to `S.encard`. -/
theorem encard_outNeighborSet_cayley (S : Set G) (x : G) :
    ((cayley G S).outNeighborSet x).encard = S.encard := by
  rw [outNeighborSet_cayley, (mul_right_injective x).encard_image]

/-- Every vertex in `cayley G S` has in-neighborhood of `encard` equal to `S.encard`. -/
theorem encard_inNeighborSet_cayley (S : Set G) (x : G) :
    ((cayley G S).inNeighborSet x).encard = S.encard := by
  rw [inNeighborSet_cayley, (mul_right_injective x).encard_image, ← Set.image_inv_eq_inv,
    inv_injective.encard_image]

/-- Every vertex in `cayley G S` has out-neighborhood of `ncard` equal to `S.ncard`. -/
theorem ncard_outNeighborSet_cayley (S : Set G) (x : G) :
    ((cayley G S).outNeighborSet x).ncard = S.ncard := by
  rw [outNeighborSet_cayley, Set.ncard_image_of_injective S (mul_right_injective x)]

/-- Every vertex in `cayley G S` has in-neighborhood of `ncard` equal to `S.ncard`. -/
theorem ncard_inNeighborSet_cayley (S : Set G) (x : G) :
    ((cayley G S).inNeighborSet x).ncard = S.ncard := by
  rw [inNeighborSet_cayley, Set.ncard_image_of_injective S⁻¹ (mul_right_injective x),
    ← Set.image_inv_eq_inv, Set.ncard_image_of_injective S inv_injective]

/-- A Cayley digraph is out-locally finite if and only if its connection set is finite. -/
theorem isOutLocallyFinite_cayley_iff (S : Set G) :
    (cayley G S).IsOutLocallyFinite ↔ S.Finite :=
  ⟨fun h ↦ outNeighborSet_cayley_one S ▸ h 1, fun hS x ↦ by
    rw [outNeighborSet_cayley]; exact hS.image _⟩

/-- A Cayley digraph is locally finite if and only if its connection set is finite. -/
theorem isLocallyFinite_cayley_iff (S : Set G) :
    (cayley G S).IsLocallyFinite ↔ S.Finite :=
  ⟨fun h ↦ (isOutLocallyFinite_cayley_iff S).mp h.isOutLocallyFinite, fun hS x ↦
    ⟨(isOutLocallyFinite_cayley_iff S).mpr hS x, by
      rw [inNeighborSet_cayley, ← Set.image_inv_eq_inv]
      exact (hS.image _).image _⟩⟩

/-- The set-level out-image of `F` in `cayley G S` is the pointwise product `F * S`. -/
theorem outImage_cayley (S F : Set G) : (cayley G S).outImage F = F * S := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, ?_⟩
  · exact Set.mem_mul.mpr ⟨x, hx, x⁻¹ * y, hxy, mul_inv_cancel_left x y⟩
  · rintro ⟨x, hx, s, hs, rfl⟩
    exact ⟨x, hx, by simpa using hs⟩

/-- The set-level in-image of `F` in `cayley G S` is the pointwise product `F * S⁻¹`. -/
theorem inImage_cayley (S F : Set G) : (cayley G S).inImage F = F * S⁻¹ := by
  rw [inImage_def, reverse_cayley, outImage_cayley]

/-- The exterior boundary of `F` in `cayley G S` is `(F * S) \ F`. -/
theorem extBoundary_cayley (S F : Set G) : (cayley G S).extBoundary F = (F * S) \ F := by
  rw [extBoundary_def, outImage_cayley]

end NeighborhoodsAndImages

section Witnesses

/-- Nontrivial positive and negative witnesses for reflexivity, looplessness, and
vertex-transitivity on `Multiplicative (ZMod 3)`: `{1}` gives a reflexive non-loopless
vertex-transitive Cayley digraph, `{ofAdd 1}` gives a loopless non-reflexive vertex-transitive
Cayley digraph, and the single-loop digraph at `1` is not vertex-transitive. -/
theorem exists_zmod_three_cayley_witnesses :
    (∃ S : Set (Multiplicative (ZMod 3)),
        (cayley _ S).IsReflexive ∧ ¬ (cayley _ S).IsLoopless ∧
          (cayley _ S).IsVertexTransitive) ∧
      (∃ S : Set (Multiplicative (ZMod 3)),
        ¬ (cayley _ S).IsReflexive ∧ (cayley _ S).IsLoopless ∧
          (cayley _ S).IsVertexTransitive) ∧
      (∃ D : Digraph (Multiplicative (ZMod 3)), ¬ D.IsVertexTransitive) := by
  have hne : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd (1 : ZMod 3) := by
    intro h
    have h01 : (0 : ZMod 3) = 1 := by simpa using congrArg Multiplicative.toAdd h
    exact zero_ne_one h01
  let E : Digraph (Multiplicative (ZMod 3)) := ⟨fun x y ↦ x = 1 ∧ y = 1⟩
  refine ⟨⟨{1}, ?_, ?_, isVertexTransitive_cayley _ _⟩,
    ⟨{Multiplicative.ofAdd (1 : ZMod 3)}, ?_, ?_, isVertexTransitive_cayley _ _⟩,
    ⟨E, ?_⟩⟩
  · exact (isReflexive_cayley_iff _).mpr rfl
  · rw [isLoopless_cayley_iff]; exact not_not.mpr rfl
  · rw [isReflexive_cayley_iff]; exact hne
  · exact (isLoopless_cayley_iff _).mpr hne
  · intro hvt
    obtain ⟨φ, hφ⟩ := hvt 1 (Multiplicative.ofAdd (1 : ZMod 3))
    have hadj : E.Adj (φ 1) (φ 1) := φ.map_rel_iff.mpr ⟨rfl, rfl⟩
    rw [hφ] at hadj
    exact hne hadj.1.symm

end Witnesses

end Digraph
