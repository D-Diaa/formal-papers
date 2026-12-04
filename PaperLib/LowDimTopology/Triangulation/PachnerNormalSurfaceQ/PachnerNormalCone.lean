/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Triangulation.PachnerNormalSurfaceQ.Pachner14Subdivision
public import Mathlib.Algebra.Group.Submonoid.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Antichain
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kneser--Haken Normal Surface Matching Cone

Kneser--Haken normal surface theory on `LowDimTopology.GeneralisedTriangulation` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Seven-coordinate normal disk system (`PaperLib.LowDimTopology.Triangulation.NormalDiskType`,
  `PaperLib.LowDimTopology.Triangulation.NormalCoord`), normal matching cone
  (`PaperLib.LowDimTopology.Triangulation.normalMatchingCone`), and finite Hilbert basis generation
  via Dickson's lemma
  (`PaperLib.LowDimTopology.Triangulation.normalSurface_matchingCone_hilbertBasis`,
  `PaperLib.LowDimTopology.Triangulation.normalMatchingCone_fg`).
- Combinatorial normal Euler characteristic
  (`PaperLib.LowDimTopology.Triangulation.normalEulerChar`), evenness of double arc counts
  (`PaperLib.LowDimTopology.Triangulation.two_dvd_normalArcDoubleCount`), additivity of the
  normal Euler characteristic (`PaperLib.LowDimTopology.Triangulation.normalEulerChar_add`),
  quadrilateral compatibility (`PaperLib.LowDimTopology.Triangulation.QuadCompatible`,
  `PaperLib.LowDimTopology.Triangulation.QuadPairCompatible`), and Haken sum additivity
  (`PaperLib.LowDimTopology.Triangulation.quadrilateralCompatibility_disjointAdd`).
- Vertex-linking normal surfaces
  (`PaperLib.LowDimTopology.Triangulation.vertexLinkNormalCoord_spec`) and quadrilateral-bearing
  normal `2`-spheres on `twoTetSphereThree`
  (`PaperLib.LowDimTopology.Triangulation.twoTetQuadSphere_spec`).

## Main definitions

* `PaperLib.LowDimTopology.Triangulation.NormalDiskType`,
  `PaperLib.LowDimTopology.Triangulation.NormalCoord`,
  `PaperLib.LowDimTopology.Triangulation.quadOfPair`,
  `PaperLib.LowDimTopology.Triangulation.normalArcWeight`: seven normal disk coordinates and arc
  weights.
* `PaperLib.LowDimTopology.Triangulation.normalMatchingCone`,
  `PaperLib.LowDimTopology.Triangulation.normalHilbertBasis`: normal matching cone and its
  additively indecomposable Hilbert basis.
* `PaperLib.LowDimTopology.Triangulation.normalEdgeWeight`,
  `PaperLib.LowDimTopology.Triangulation.normalFaceCount`,
  `PaperLib.LowDimTopology.Triangulation.normalEdgeCount`,
  `PaperLib.LowDimTopology.Triangulation.normalVertexCount`,
  `PaperLib.LowDimTopology.Triangulation.normalEulerChar`: combinatorial normal surface Euler
  characteristic.
* `PaperLib.LowDimTopology.Triangulation.QuadCompatible`,
  `PaperLib.LowDimTopology.Triangulation.QuadPairCompatible`,
  `PaperLib.LowDimTopology.Triangulation.vertexLinkNormalCoord`,
  `PaperLib.LowDimTopology.Triangulation.twoTetQuadSphere`: quadrilateral compatibility and vertex-
  linking / quadrilateral normal spheres.

## Main results

* `PaperLib.LowDimTopology.Triangulation.normalSurface_matchingCone_hilbertBasis`,
  `PaperLib.LowDimTopology.Triangulation.normalMatchingCone_fg`: Gordan's lemma (finiteness and
  additive generation of `normalMatchingCone T` by `normalHilbertBasis T`, yielding
  `AddSubmonoid.FG`).
* `PaperLib.LowDimTopology.Triangulation.subsimplexNormalEdgeWeight_eq_of_faceRel`: gluing
  invariance of normal edge weights for vectors in the matching cone.
* `PaperLib.LowDimTopology.Triangulation.two_dvd_normalArcDoubleCount`,
  `PaperLib.LowDimTopology.Triangulation.normalEulerChar_add`: evenness of normal arc double
  counts and additivity of `normalEulerChar` on `normalMatchingCone T`.
* `PaperLib.LowDimTopology.Triangulation.quadrilateralCompatibility_disjointAdd`: compatibility and
  Euler characteristic additivity under disjoint Haken summation.
* `PaperLib.LowDimTopology.Triangulation.vertexLinkNormalCoord_spec`: vertex-linking normal
  surfaces lie in the matching cone and realize `χ(lk_T(v))`.
* `PaperLib.LowDimTopology.Triangulation.twoTetQuadSphere_spec`: concrete quadrilateral normal
  `2`-sphere and Haken summation on `twoTetSphereThree`.

## References

* [G. Higman, *Ordering by Divisibility in Abstract Algebras*][Higman52] (1952), Proceedings of
  the London Mathematical Society s3-2, no. 1, 326-336, doi:10.1112/plms/s3-2.1.326.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 2–3, ISBN 0-521-79540-0, Zbl 1044.55001.
* W. Haken, *Theorie der Normalflächen*, Acta Math. **105** (1961), 245–375.
* S. Matveev, *Algorithmic Topology and Classification of 3-Manifolds*, Algorithms and Computation
  in Mathematics **9**, Springer, Berlin, 2003.
* W. H. Jaco and J. H. Rubinstein, *0-efficient triangulations of 3-manifolds*, J. Differential
  Geom. **65** (2003), no. 1, 61–168.

## Tags

three-manifold, normal surface, matching equations, Hilbert basis, Haken sum, Euler characteristic
-/

public section

open Finset LowDimTopology LowDimTopology.GeneralisedTriangulation

namespace PaperLib.LowDimTopology.Triangulation

private theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {f : α → β}
    (hf : ∀ a b, r a b → f a = f b) {a b} (h : Relation.EqvGen r a b) : f a = f b :=
  h.rec (fun _ _ ↦ hf _ _) (fun _ ↦ rfl) (fun _ _ _ ih ↦ ih.symm)
    (fun _ _ _ _ _ ↦ Eq.trans)

private theorem mk0_eq_of_gluing {n : ℕ} (T : GeneralisedTriangulation n 3) {s : Fin n}
    {f i : Fin 4} {g : FacetGluing n 3} (hg : T.gluing s f = some g) (hfi : f ≠ i) :
    (Quotient.mk (T.faceSetoid 0) ⟨s, {i}, Finset.card_singleton i⟩ : T.Face 0) =
      Quotient.mk (T.faceSetoid 0) ⟨g.simplex, {g.perm i}, Finset.card_singleton _⟩ :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨f, g, hg, by simp [hfi], by ext <;> simp⟩)

private noncomputable def faceEquivOfSection {m d k : ℕ} (T : GeneralisedTriangulation m d)
    {β : Type*} (f : Subsimplex m d k → β) (g : β → Subsimplex m d k)
    (hf : ∀ a b, T.FaceStep k a b → f a = f b) (hfg : ∀ y, f (g y) = y)
    (hreach : ∀ a, T.FaceRel k a (g (f a))) : T.Face k ≃ β where
  toFun := Quotient.lift f fun _ _ ↦ eqvGen_map hf
  invFun y := Quotient.mk _ (g y)
  left_inv x := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (hreach a).symm
  right_inv := hfg

private noncomputable def otherOfCardTwo {σ : Finset (Fin 4)} (hcard : σ.card = 2)
    {i : Fin 4} (hi : i ∈ σ) : Fin 4 :=
  Classical.choose (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi, hcard]; omega) :
    (σ.erase i).Nonempty)

private theorem otherOfCardTwo_spec {σ : Finset (Fin 4)} (hcard : σ.card = 2) {i : Fin 4}
    (hi : i ∈ σ) :
    otherOfCardTwo hcard hi ≠ i ∧
      otherOfCardTwo hcard hi ∈ σ ∧ σ = {i, otherOfCardTwo hcard hi} := by
  have hmem : otherOfCardTwo hcard hi ∈ σ.erase i := Classical.choose_spec
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi, hcard]; omega) :
      (σ.erase i).Nonempty)
  obtain ⟨hne, hσ⟩ := Finset.mem_erase.mp hmem
  refine ⟨hne, hσ, ?_⟩
  exact (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption)
    (by rw [Finset.card_pair hne.symm, hcard])).symm

private def powersetCardEquiv {m k : ℕ} :
    { σ : Finset (Fin m) // σ.card = k } ≃
      (Finset.powersetCard k (Finset.univ : Finset (Fin m))) :=
  ⟨fun σ ↦ ⟨σ.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, σ.2⟩⟩,
   fun σ ↦ ⟨σ.1, (Finset.mem_powersetCard.mp σ.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def twoTetFaceEquiv {k : ℕ} (hk : k < 3) :
    twoTetSphereThree.Face k ≃ { σ : Finset (Fin 4) // σ.card = k + 1 } :=
  faceEquivOfSection twoTetSphereThree (fun a ↦ ⟨a.vertices, a.card_eq⟩) (fun σ ↦ ⟨0, σ.1, σ.2⟩)
    (by
      rintro a b ⟨_, _, hg, _, rfl⟩
      rw [twoTetSphereThree_gluing] at hg
      rcases Option.some.inj hg with rfl
      ext
      simp)
    (fun _ ↦ rfl) fun ⟨s, vs, hc⟩ ↦ by
      fin_cases s
      · exact .refl _
      · obtain ⟨f₁, hf₁⟩ : ∃ f₁ : Fin 4, f₁ ∉ vs := by
          by_contra h
          push Not at h
          rw [Finset.eq_univ_iff_forall.mpr h, Finset.card_univ, Fintype.card_fin] at hc
          omega
        exact .rel _ _
          ⟨f₁, ⟨0, Equiv.refl _⟩, twoTetSphereThree_gluing 1 f₁, hf₁, by ext <;> simp⟩

/-! ### Kneser--Haken Normal Surface Theory -/

section NormalSurfaceTheory

/-- The seven normal disk types inside `Δ³`: four triangle types (`tri i`) and three quadrilateral
types (`quad q`, separating `{0, q.succ}` from its complementary vertex pair). -/
inductive NormalDiskType : Type
  | tri (i : Fin 4) | quad (q : Fin 3)
  deriving DecidableEq, Repr

instance instInhabitedNormalDiskType : Inhabited NormalDiskType := ⟨.tri 0⟩

/-- Explicit equivalence between `NormalDiskType` and `Fin 4 ⊕ Fin 3`. -/
def normalDiskTypeEquiv : NormalDiskType ≃ Fin 4 ⊕ Fin 3 :=
  ⟨fun | .tri i => .inl i | .quad q => .inr q,
   fun | .inl i => .tri i | .inr q => .quad q,
   fun | .tri _ => rfl | .quad _ => rfl,
   fun | .inl _ => rfl | .inr _ => rfl⟩

/-- Image of a triangle disk type under `normalDiskTypeEquiv`. -/
@[simp] theorem normalDiskTypeEquiv_tri (i : Fin 4) :
    normalDiskTypeEquiv (.tri i) = .inl i := by rfl

/-- Image of a quadrilateral disk type under `normalDiskTypeEquiv`. -/
@[simp] theorem normalDiskTypeEquiv_quad (q : Fin 3) :
    normalDiskTypeEquiv (.quad q) = .inr q := by rfl

/-- Inverse image of a left summand under `normalDiskTypeEquiv.symm`. -/
@[simp] theorem normalDiskTypeEquiv_symm_inl (i : Fin 4) :
    normalDiskTypeEquiv.symm (.inl i) = .tri i := by rfl

/-- Inverse image of a right summand under `normalDiskTypeEquiv.symm`. -/
@[simp] theorem normalDiskTypeEquiv_symm_inr (q : Fin 3) :
    normalDiskTypeEquiv.symm (.inr q) = .quad q := by rfl

instance instFintypeNormalDiskType : Fintype NormalDiskType :=
  Fintype.ofEquiv (Fin 4 ⊕ Fin 3) normalDiskTypeEquiv.symm

/-- There are exactly seven normal disk types in a tetrahedron. -/
@[simp] theorem card_normalDiskType : Fintype.card NormalDiskType = 7 := by
  rw [Fintype.card_congr normalDiskTypeEquiv, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Normal coordinate vectors on an `n`-tetrahedron triangulation (`7n` coordinates). -/
abbrev NormalCoord (n : ℕ) : Type := Fin n × NormalDiskType → ℕ

/-- Quadrilateral type separating `{f, c}` (for `f ≠ c`) from the complementary vertex pair. -/
def quadOfPair (f c : Fin 4) : Fin 3 :=
  if f = 0 then removeIndex 0 c else if c = 0 then removeIndex 0 f
  else ⟨(5 - f.1 - c.1) % 3, Nat.mod_lt _ (by omega)⟩

/-- Symmetry of the quadrilateral type separating `{f, c}`. -/
theorem quadOfPair_symm (f c : Fin 4) : quadOfPair f c = quadOfPair c f := by
  fin_cases f <;> fin_cases c <;> decide

/-- Quadrilateral type separating `{0, q.succ}` is `q`. -/
@[simp] theorem quadOfPair_zero_succ (q : Fin 3) : quadOfPair 0 q.succ = q := by
  fin_cases q <;> decide

/-- Quadrilateral type separating `{q.succ, 0}` is `q`. -/
@[simp] theorem quadOfPair_succ_zero (q : Fin 3) : quadOfPair q.succ 0 = q := by
  rw [quadOfPair_symm, quadOfPair_zero_succ]

/-- Quadrilateral type separating `{1, 2}` from `{0, 3}` is `2`. -/
theorem quadOfPair_one_two : quadOfPair 1 2 = 2 := by decide

/-- Quadrilateral type separating `{1, 3}` from `{0, 2}` is `1`. -/
theorem quadOfPair_one_three : quadOfPair 1 3 = 1 := by decide

/-- Quadrilateral type separating `{2, 3}` from `{0, 1}` is `0`. -/
theorem quadOfPair_two_three : quadOfPair 2 3 = 0 := by decide

/-- Two adjacent edges sharing a vertex `f` in a tetrahedron cross distinct quadrilateral types
at their opposite corners. -/
theorem quadOfPair_ne_of_distinct {f u v : Fin 4}
    (hfu : f ≠ u) (hfv : f ≠ v) (huv : u ≠ v) :
    quadOfPair f u ≠ quadOfPair f v := by
  revert hfu hfv huv
  fin_cases f <;> fin_cases u <;> fin_cases v <;> decide

/-- The two quadrilateral types distinct from `quadOfPair u v` are precisely `quadOfPair f u` and
`quadOfPair f v` for any vertex `f ∉ {u, v}`. -/
theorem univ_erase_quadOfPair {f u v : Fin 4}
    (hfu : f ≠ u) (hfv : f ≠ v) (huv : u ≠ v) :
    Finset.univ.erase (quadOfPair u v) = {quadOfPair f u, quadOfPair f v} := by
  revert hfu hfv huv
  fin_cases f <;> fin_cases u <;> fin_cases v <;> decide

/-- Number of normal arcs contributed by `x` on facet `f` of tetrahedron `s` at corner `c ≠ f`. -/
def normalArcWeight {n : ℕ} (x : NormalCoord n) (s : Fin n) (f c : Fin 4) : ℕ :=
  x (s, .tri c) + x (s, .quad (quadOfPair f c))

/-- Formula for the normal arc weight on facet `f` of tetrahedron `s` at corner `c`. -/
theorem normalArcWeight_eq {n : ℕ} (x : NormalCoord n) (s : Fin n) (f c : Fin 4) :
    normalArcWeight x s f c = x (s, .tri c) + x (s, .quad (quadOfPair f c)) := by rfl

/-- Normal arc weight of the zero normal coordinate vector vanishes. -/
@[simp] theorem normalArcWeight_zero {n : ℕ} (s : Fin n) (f c : Fin 4) :
    normalArcWeight (0 : NormalCoord n) s f c = 0 := by
  simp [normalArcWeight]

/-- Additivity of normal arc weights under coordinatewise addition. -/
@[simp] theorem normalArcWeight_add {n : ℕ} (x y : NormalCoord n) (s : Fin n) (f c : Fin 4) :
    normalArcWeight (x + y) s f c = normalArcWeight x s f c + normalArcWeight y s f c := by
  simp only [normalArcWeight, Pi.add_apply]
  omega

/-- Scalar homogeneity of normal arc weights. -/
theorem normalArcWeight_smul {n : ℕ} (k : ℕ) (x : NormalCoord n)
    (s : Fin n) (f c : Fin 4) :
    normalArcWeight (k • x) s f c = k * normalArcWeight x s f c := by
  simp only [normalArcWeight, Pi.smul_apply, smul_eq_mul, mul_add]

/-- Monotonicity of normal arc weights with respect to coordinatewise order. -/
@[gcongr] theorem normalArcWeight_mono {n : ℕ} {x y : NormalCoord n} (hle : x ≤ y)
    (s : Fin n) (f c : Fin 4) :
    normalArcWeight x s f c ≤ normalArcWeight y s f c :=
  Nat.add_le_add (hle (s, .tri c)) (hle (s, .quad (quadOfPair f c)))

/-- Normal arc weights commute with coordinatewise difference when `x ≤ y`. -/
theorem normalArcWeight_sub_of_le {n : ℕ} {x y : NormalCoord n} (hle : x ≤ y)
    (s : Fin n) (f c : Fin 4) :
    normalArcWeight (y - x) s f c = normalArcWeight y s f c - normalArcWeight x s f c := by
  have htri : x (s, .tri c) ≤ y (s, .tri c) := hle (s, .tri c)
  have hquad : x (s, .quad (quadOfPair f c)) ≤ y (s, .quad (quadOfPair f c)) :=
    hle (s, .quad (quadOfPair f c))
  simp only [normalArcWeight, Pi.sub_apply]
  omega

/-- The Kneser--Haken normal matching cone of `T`: normal coordinate vectors whose normal arc
weights match across every glued facet and corner vertex. -/
def normalMatchingCone {n : ℕ} (T : GeneralisedTriangulation n 3) :
    AddSubmonoid (NormalCoord n) where
  carrier := { x | ∀ (s : Fin n) (f : Fin 4) (g : FacetGluing n 3), T.gluing s f = some g →
    ∀ c : Fin 4, c ≠ f →
      normalArcWeight x s f c = normalArcWeight x g.simplex (g.perm f) (g.perm c) }
  zero_mem' _ _ _ _ _ _ := rfl
  add_mem' hx hy s f g hg c hcf := by
    have hxEq := hx s f g hg c hcf
    have hyEq := hy s f g hg c hcf
    simp only [normalArcWeight_add, hxEq, hyEq]

/-- Membership characterization for `normalMatchingCone T`. -/
theorem mem_normalMatchingCone_iff {n : ℕ} (T : GeneralisedTriangulation n 3)
    (x : NormalCoord n) : x ∈ normalMatchingCone T ↔
      ∀ (s : Fin n) (f : Fin 4) (g : FacetGluing n 3), T.gluing s f = some g →
        ∀ c : Fin 4, c ≠ f →
          normalArcWeight x s f c = normalArcWeight x g.simplex (g.perm f) (g.perm c) :=
  Iff.rfl

/-- Coordinatewise difference of comparable normal vectors remains in `normalMatchingCone T`. -/
theorem sub_mem_normalMatchingCone {n : ℕ} {T : GeneralisedTriangulation n 3}
    {x y : NormalCoord n} (hx : x ∈ normalMatchingCone T) (hy : y ∈ normalMatchingCone T)
    (hle : x ≤ y) : y - x ∈ normalMatchingCone T := fun s f g hg c hcf ↦ by
  rw [normalArcWeight_sub_of_le hle, normalArcWeight_sub_of_le hle,
    hx s f g hg c hcf, hy s f g hg c hcf]

/-- Fundamental (Hilbert-basis) normal surfaces in `normalMatchingCone T`. -/
def normalHilbertBasis {n : ℕ} (T : GeneralisedTriangulation n 3) : Set (NormalCoord n) :=
  { x | x ∈ normalMatchingCone T ∧ x ≠ 0 ∧
    ∀ a b, a ∈ normalMatchingCone T → b ∈ normalMatchingCone T → x = a + b → a = 0 ∨ b = 0 }

/-- Membership characterization for `normalHilbertBasis T`. -/
theorem mem_normalHilbertBasis_iff {n : ℕ} {T : GeneralisedTriangulation n 3}
    {x : NormalCoord n} :
    x ∈ normalHilbertBasis T ↔
      x ∈ normalMatchingCone T ∧ x ≠ 0 ∧
        ∀ a b, a ∈ normalMatchingCone T → b ∈ normalMatchingCone T →
          x = a + b → a = 0 ∨ b = 0 :=
  Iff.rfl

/-- Every fundamental normal surface belongs to `normalMatchingCone T`. -/
theorem normalHilbertBasis_subset_normalMatchingCone {n : ℕ}
    (T : GeneralisedTriangulation n 3) :
    normalHilbertBasis T ⊆ normalMatchingCone T :=
  fun _ hx ↦ hx.1

/-- The zero normal vector does not belong to `normalHilbertBasis T`. -/
theorem zero_notMem_normalHilbertBasis {n : ℕ} (T : GeneralisedTriangulation n 3) :
    (0 : NormalCoord n) ∉ normalHilbertBasis T :=
  fun h0 ↦ h0.2.1 rfl

/-- Finiteness of `normalHilbertBasis T` via Dickson's well-quasi-ordering theorem. -/
theorem finite_normalHilbertBasis {n : ℕ} (T : GeneralisedTriangulation n 3) :
    (normalHilbertBasis T).Finite := by
  have hanti : IsAntichain (· ≤ ·) (normalHilbertBasis T) := fun x hx y hy hne hle ↦ by
    rcases hy.2.2 x (y - x) hx.1 (sub_mem_normalMatchingCone hx.1 hy.1 hle)
      (funext fun p ↦ (Nat.add_sub_cancel' (hle p)).symm) with rfl | h0
    · exact hx.2.1 rfl
    · exact hne (le_antisymm hle fun p ↦ Nat.sub_eq_zero_iff_le.mp (congrFun h0 p))
  exact WellQuasiOrderedLE.finite_of_isAntichain hanti

/-- Additive generation of `normalMatchingCone T` by `normalHilbertBasis T`. -/
theorem closure_normalHilbertBasis {n : ℕ} (T : GeneralisedTriangulation n 3) :
    AddSubmonoid.closure (normalHilbertBasis T) = normalMatchingCone T := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr (normalHilbertBasis_subset_normalMatchingCone T))
    fun x hx ↦ ?_
  suffices hgen : ∀ w x, (∑ p, x p) = w → x ∈ normalMatchingCone T →
      x ∈ AddSubmonoid.closure (normalHilbertBasis T) from hgen _ x rfl hx
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro x hw hx
    by_cases hx0 : x = 0
    · exact hx0 ▸ zero_mem _
    by_cases hH : x ∈ normalHilbertBasis T
    · exact AddSubmonoid.subset_closure hH
    obtain ⟨a, b, ha, hb, hab, ha0, hb0⟩ : ∃ a b, a ∈ normalMatchingCone T ∧
        b ∈ normalMatchingCone T ∧ x = a + b ∧ a ≠ 0 ∧ b ≠ 0 := by
      by_contra h
      push Not at h
      exact hH ⟨hx, hx0, fun a b ha hb hab ↦
        if ha0 : a = 0 then .inl ha0 else .inr (h a b ha hb hab ha0)⟩
    have hpos (z : NormalCoord n) (hz : z ≠ 0) : 0 < ∑ p, z p := Nat.pos_of_ne_zero fun h ↦
      hz (funext fun p ↦ Finset.sum_eq_zero_iff.mp h p (Finset.mem_univ p))
    have hsum : ∑ p, x p = (∑ p, a p) + ∑ p, b p := by simp [hab, Finset.sum_add_distrib]
    have hwa : ∑ p, a p < w := by
      have hpb := hpos b hb0
      omega
    have hwb : ∑ p, b p < w := by
      have hpa := hpos a ha0
      omega
    exact hab ▸ add_mem (ih _ hwa a rfl ha) (ih _ hwb b rfl hb)

/-- Gordan's lemma for the Kneser--Haken normal matching cone: `normalHilbertBasis T` is finite
(by Dickson's well-quasi-ordering theorem) and generates `normalMatchingCone T`. -/
theorem normalSurface_matchingCone_hilbertBasis {n : ℕ} (T : GeneralisedTriangulation n 3) :
    (normalHilbertBasis T).Finite ∧
      AddSubmonoid.closure (normalHilbertBasis T) = normalMatchingCone T :=
  ⟨finite_normalHilbertBasis T, closure_normalHilbertBasis T⟩

/-- The normal matching cone `normalMatchingCone T` is a finitely generated additive submonoid. -/
theorem normalMatchingCone_fg {n : ℕ} (T : GeneralisedTriangulation n 3) :
    (normalMatchingCone T).FG :=
  (AddSubmonoid.fg_iff _).mpr ⟨normalHilbertBasis T,
    closure_normalHilbertBasis T, finite_normalHilbertBasis T⟩

/-- Number of normal disks in tetrahedron `s` crossing the edge `{u, v}` (`u ≠ v`). -/
def normalEdgeWeight {n : ℕ} (x : NormalCoord n) (s : Fin n) (u v : Fin 4) : ℕ :=
  x (s, .tri u) + x (s, .tri v) +
    ∑ q : Fin 3, if q ≠ quadOfPair u v then x (s, .quad q) else 0

/-- Symmetry of the normal edge weight in its endpoint vertices. -/
theorem normalEdgeWeight_symm {n : ℕ} (x : NormalCoord n) (s : Fin n) (u v : Fin 4) :
    normalEdgeWeight x s u v = normalEdgeWeight x s v u := by
  simp only [normalEdgeWeight, quadOfPair_symm u v]
  omega

/-- Normal edge weight of the zero normal coordinate vector vanishes. -/
@[simp] theorem normalEdgeWeight_zero {n : ℕ} (s : Fin n) (u v : Fin 4) :
    normalEdgeWeight (0 : NormalCoord n) s u v = 0 := by
  simp [normalEdgeWeight]

/-- Additivity of normal edge weights under coordinatewise addition. -/
@[simp] theorem normalEdgeWeight_add {n : ℕ} (x y : NormalCoord n) (s : Fin n) (u v : Fin 4) :
    normalEdgeWeight (x + y) s u v = normalEdgeWeight x s u v + normalEdgeWeight y s u v := by
  simp only [normalEdgeWeight, Pi.add_apply, ← Finset.sum_filter, Finset.sum_add_distrib]
  omega

/-- Scalar homogeneity of normal edge weights. -/
theorem normalEdgeWeight_smul {n : ℕ} (k : ℕ) (x : NormalCoord n)
    (s : Fin n) (u v : Fin 4) :
    normalEdgeWeight (k • x) s u v = k * normalEdgeWeight x s u v := by
  simp only [normalEdgeWeight, Pi.smul_apply, smul_eq_mul, ← Finset.sum_filter,
    ← Finset.mul_sum, mul_add]

/-- Monotonicity of normal edge weights with respect to coordinatewise order. -/
@[gcongr] theorem normalEdgeWeight_mono {n : ℕ} {x y : NormalCoord n} (hle : x ≤ y)
    (s : Fin n) (u v : Fin 4) :
    normalEdgeWeight x s u v ≤ normalEdgeWeight y s u v := by
  refine Nat.add_le_add (Nat.add_le_add (hle _) (hle _)) ?_
  refine Finset.sum_le_sum fun q _ ↦ ?_
  split_ifs
  · exact hle _
  · exact le_rfl

/-- Normal edge weights commute with coordinatewise difference when `x ≤ y`. -/
theorem normalEdgeWeight_sub_of_le {n : ℕ} {x y : NormalCoord n} (hle : x ≤ y)
    (s : Fin n) (u v : Fin 4) :
    normalEdgeWeight (y - x) s u v = normalEdgeWeight y s u v - normalEdgeWeight x s u v := by
  have hadd : y - x + x = y := funext fun p ↦ Nat.sub_add_cancel (hle p)
  have heq : normalEdgeWeight (y - x) s u v + normalEdgeWeight x s u v =
      normalEdgeWeight y s u v := by
    rw [← normalEdgeWeight_add, hadd]
  omega

/-- Decomposition of the normal edge weight along any facet `f` containing the edge `{u, v}` into
two normal arc weights. -/
theorem normalEdgeWeight_eq_add_normalArcWeight {n : ℕ} (x : NormalCoord n) (s : Fin n)
    {f u v : Fin 4} (hfu : f ≠ u) (hfv : f ≠ v) (huv : u ≠ v) :
    normalEdgeWeight x s u v = normalArcWeight x s f u + normalArcWeight x s f v := by
  have herase := univ_erase_quadOfPair hfu hfv huv
  have hne := quadOfPair_ne_of_distinct hfu hfv huv
  simp only [normalEdgeWeight, normalArcWeight, ← Finset.sum_filter, Finset.filter_ne',
    herase, Finset.sum_pair hne]
  omega

/-- Normal edge intersection multiplicity evaluated on a `1`-subsimplex representative `a`. -/
noncomputable def subsimplexNormalEdgeWeight {n : ℕ} (x : NormalCoord n)
    (a : Subsimplex n 3 1) : ℕ :=
  normalEdgeWeight x a.simplex (Classical.choose a.vertices_nonempty)
    (otherOfCardTwo a.card_eq (Classical.choose_spec a.vertices_nonempty))

/-- Evaluation of `subsimplexNormalEdgeWeight` on a `1`-subsimplex with explicit vertex pair
`{u, v}`. -/
theorem subsimplexNormalEdgeWeight_eq {n : ℕ} (x : NormalCoord n)
    (a : Subsimplex n 3 1) {u v : Fin 4} (hpair : a.vertices = {u, v}) :
    subsimplexNormalEdgeWeight x a = normalEdgeWeight x a.simplex u v := by
  set i := Classical.choose a.vertices_nonempty
  obtain ⟨hji, _, hsp⟩ := otherOfCardTwo_spec a.card_eq (Classical.choose_spec a.vertices_nonempty)
  set j := otherOfCardTwo a.card_eq (Classical.choose_spec a.vertices_nonempty)
  have heq : ({i, j} : Finset (Fin 4)) = {u, v} := hsp.symm.trans hpair
  have hiu : i = u ∨ i = v :=
    (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self i _)).imp_right Finset.mem_singleton.mp
  have hju : j = u ∨ j = v := (Finset.mem_insert.mp
    (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))).imp_right
      Finset.mem_singleton.mp
  change normalEdgeWeight x a.simplex i j = normalEdgeWeight x a.simplex u v
  rcases hiu with hiu | hiu <;> rcases hju with hju | hju
  · exact absurd (hju.trans hiu.symm) hji
  · rw [hiu, hju]
  · rw [hiu, hju]
    exact normalEdgeWeight_symm x a.simplex _ _
  · exact absurd (hju.trans hiu.symm) hji

/-- Subsimplex normal edge weight of the zero normal coordinate vector vanishes. -/
@[simp] theorem subsimplexNormalEdgeWeight_zero {n : ℕ} (a : Subsimplex n 3 1) :
    subsimplexNormalEdgeWeight (0 : NormalCoord n) a = 0 := by
  simp [subsimplexNormalEdgeWeight]

/-- Additivity of `subsimplexNormalEdgeWeight` under coordinatewise addition. -/
@[simp] theorem subsimplexNormalEdgeWeight_add {n : ℕ} (x y : NormalCoord n)
    (a : Subsimplex n 3 1) :
    subsimplexNormalEdgeWeight (x + y) a =
      subsimplexNormalEdgeWeight x a + subsimplexNormalEdgeWeight y a := by
  simp [subsimplexNormalEdgeWeight]

/-- Scalar homogeneity of `subsimplexNormalEdgeWeight`. -/
theorem subsimplexNormalEdgeWeight_smul {n : ℕ} (k : ℕ) (x : NormalCoord n)
    (a : Subsimplex n 3 1) :
    subsimplexNormalEdgeWeight (k • x) a = k * subsimplexNormalEdgeWeight x a := by
  simp only [subsimplexNormalEdgeWeight, normalEdgeWeight_smul]

/-- Monotonicity of `subsimplexNormalEdgeWeight` with respect to coordinatewise order. -/
@[gcongr] theorem subsimplexNormalEdgeWeight_mono {n : ℕ} {x y : NormalCoord n} (hle : x ≤ y)
    (a : Subsimplex n 3 1) :
    subsimplexNormalEdgeWeight x a ≤ subsimplexNormalEdgeWeight y a :=
  normalEdgeWeight_mono hle _ _ _

/-- Subsimplex normal edge weights commute with coordinatewise difference when `x ≤ y`. -/
theorem subsimplexNormalEdgeWeight_sub_of_le {n : ℕ} {x y : NormalCoord n} (hle : x ≤ y)
    (a : Subsimplex n 3 1) :
    subsimplexNormalEdgeWeight (y - x) a =
      subsimplexNormalEdgeWeight y a - subsimplexNormalEdgeWeight x a := by
  have hadd : y - x + x = y := funext fun p ↦ Nat.sub_add_cancel (hle p)
  have heq : subsimplexNormalEdgeWeight (y - x) a + subsimplexNormalEdgeWeight x a =
      subsimplexNormalEdgeWeight y a := by
    rw [← subsimplexNormalEdgeWeight_add, hadd]
  omega

/-- For `x ∈ normalMatchingCone T`, `subsimplexNormalEdgeWeight x` is `FaceRel 1`-invariant. -/
theorem subsimplexNormalEdgeWeight_eq_of_faceRel {n : ℕ} {T : GeneralisedTriangulation n 3}
    {x : NormalCoord n} (hx : x ∈ normalMatchingCone T)
    {a b : Subsimplex n 3 1} (h : T.FaceRel 1 a b) :
    subsimplexNormalEdgeWeight x a = subsimplexNormalEdgeWeight x b :=
  eqvGen_map (fun y _ ⟨f₁, g, hg, hf₁, h'⟩ ↦ by
    subst h'
    set u := Classical.choose y.vertices_nonempty
    have hu : u ∈ y.vertices := Classical.choose_spec y.vertices_nonempty
    obtain ⟨hvu, hv, hpair⟩ := otherOfCardTwo_spec y.card_eq hu
    set v := otherOfCardTwo y.card_eq hu
    have hfu : f₁ ≠ u := fun h ↦ hf₁ (h ▸ hu)
    have hfv : f₁ ≠ v := fun h ↦ hf₁ (h ▸ hv)
    have hmap : y.vertices.map g.perm.toEmbedding = {g.perm u, g.perm v} := by
      rw [hpair]
      ext
      simp
    let b' : Subsimplex n 3 1 := ⟨g.simplex, y.vertices.map g.perm.toEmbedding, by simp [y.card_eq]⟩
    rw [subsimplexNormalEdgeWeight_eq x y hpair, subsimplexNormalEdgeWeight_eq x b' hmap,
      normalEdgeWeight_eq_add_normalArcWeight x y.simplex hfu hfv hvu.symm,
      normalEdgeWeight_eq_add_normalArcWeight x g.simplex (g.perm.injective.ne hfu)
        (g.perm.injective.ne hfv) (g.perm.injective.ne hvu.symm),
      hx y.simplex f₁ g hg u hfu.symm, hx y.simplex f₁ g hg v hfv.symm]) h

/-- For `x ∈ normalMatchingCone T`, evaluating `subsimplexNormalEdgeWeight` on the canonical
representative `Quotient.out` of `[a]` agrees with `subsimplexNormalEdgeWeight x a`. -/
theorem subsimplexNormalEdgeWeight_out_mk {n : ℕ} {T : GeneralisedTriangulation n 3}
    {x : NormalCoord n} (hx : x ∈ normalMatchingCone T) (a : Subsimplex n 3 1) :
    subsimplexNormalEdgeWeight x (Quotient.out (Quotient.mk (T.faceSetoid 1) a)) =
      subsimplexNormalEdgeWeight x a :=
  subsimplexNormalEdgeWeight_eq_of_faceRel hx
    (Quotient.exact (Quotient.out_eq (Quotient.mk (T.faceSetoid 1) a)))

/-- Total normal disk count `F(x)` of a normal coordinate vector `x`. -/
def normalFaceCount {n : ℕ} (x : NormalCoord n) : ℕ :=
  ∑ s : Fin n, (∑ i : Fin 4, x (s, .tri i) + ∑ q : Fin 3, x (s, .quad q))

/-- Formula for the total normal disk count `F(x)`. -/
theorem normalFaceCount_eq {n : ℕ} (x : NormalCoord n) :
    normalFaceCount x =
      ∑ s : Fin n, (∑ i : Fin 4, x (s, .tri i) + ∑ q : Fin 3, x (s, .quad q)) := by rfl

/-- Normal disk count of the zero normal coordinate vector vanishes. -/
@[simp] theorem normalFaceCount_zero {n : ℕ} : normalFaceCount (0 : NormalCoord n) = 0 := by
  simp [normalFaceCount]

/-- Additivity of the total normal disk count `F(x)` under coordinatewise addition. -/
@[simp] theorem normalFaceCount_add {n : ℕ} (x y : NormalCoord n) :
    normalFaceCount (x + y) = normalFaceCount x + normalFaceCount y := by
  simp only [normalFaceCount, Pi.add_apply, Finset.sum_add_distrib]
  omega

/-- Scalar homogeneity of the total normal disk count `F(x)`. -/
theorem normalFaceCount_smul {n : ℕ} (k : ℕ) (x : NormalCoord n) :
    normalFaceCount (k • x) = k * normalFaceCount x := by
  simp only [normalFaceCount, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Monotonicity of the total normal disk count `F(x)`. -/
@[gcongr] theorem normalFaceCount_mono {n : ℕ} {x y : NormalCoord n} (hle : x ≤ y) :
    normalFaceCount x ≤ normalFaceCount y := by
  refine Finset.sum_le_sum fun s _ ↦ ?_
  exact Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ hle _) (Finset.sum_le_sum fun q _ ↦ hle _)

/-- Twice the normal arc count `2 E(x)` of a normal coordinate vector `x`. -/
def normalArcDoubleCount {n : ℕ} (x : NormalCoord n) : ℕ :=
  ∑ s : Fin n, (3 * ∑ i : Fin 4, x (s, .tri i) + 4 * ∑ q : Fin 3, x (s, .quad q))

/-- Formula for the double normal arc count `2 E(x)`. -/
theorem normalArcDoubleCount_eq {n : ℕ} (x : NormalCoord n) :
    normalArcDoubleCount x =
      ∑ s : Fin n, (3 * ∑ i : Fin 4, x (s, .tri i) + 4 * ∑ q : Fin 3, x (s, .quad q)) := by rfl

/-- Double normal arc count of the zero normal coordinate vector vanishes. -/
@[simp] theorem normalArcDoubleCount_zero {n : ℕ} :
    normalArcDoubleCount (0 : NormalCoord n) = 0 := by
  simp [normalArcDoubleCount]

/-- Additivity of the double normal arc count `2 E(x)` under coordinatewise addition. -/
@[simp] theorem normalArcDoubleCount_add {n : ℕ} (x y : NormalCoord n) :
    normalArcDoubleCount (x + y) = normalArcDoubleCount x + normalArcDoubleCount y := by
  simp only [normalArcDoubleCount, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  ring

/-- Scalar homogeneity of the double normal arc count `2 E(x)`. -/
theorem normalArcDoubleCount_smul {n : ℕ} (k : ℕ) (x : NormalCoord n) :
    normalArcDoubleCount (k • x) = k * normalArcDoubleCount x := by
  simp only [normalArcDoubleCount, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Monotonicity of the double normal arc count `2 E(x)`. -/
@[gcongr] theorem normalArcDoubleCount_mono {n : ℕ} {x y : NormalCoord n} (hle : x ≤ y) :
    normalArcDoubleCount x ≤ normalArcDoubleCount y := by
  refine Finset.sum_le_sum fun s _ ↦ ?_
  exact Nat.add_le_add
    (Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun i _ ↦ hle _))
    (Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun q _ ↦ hle _))

/-- Normal arc count `E(x) = (2 E(x)) / 2`. -/
def normalEdgeCount {n : ℕ} (x : NormalCoord n) : ℕ := normalArcDoubleCount x / 2

/-- Formula for the normal arc count `E(x) = (2 E(x)) / 2`. -/
theorem normalEdgeCount_eq {n : ℕ} (x : NormalCoord n) :
    normalEdgeCount x = normalArcDoubleCount x / 2 := by rfl

/-- Normal arc count of the zero normal coordinate vector vanishes. -/
@[simp] theorem normalEdgeCount_zero {n : ℕ} : normalEdgeCount (0 : NormalCoord n) = 0 := by
  simp [normalEdgeCount]

/-- Monotonicity of the normal arc count `E(x)`. -/
@[gcongr] theorem normalEdgeCount_mono {n : ℕ} {x y : NormalCoord n} (hle : x ≤ y) :
    normalEdgeCount x ≤ normalEdgeCount y :=
  Nat.div_le_div_right (normalArcDoubleCount_mono hle)

/-- Normal vertex count `V(x)`: total number of intersections with the `1`-skeleton of `T`. -/
noncomputable def normalVertexCount {n : ℕ} (T : GeneralisedTriangulation n 3) (x : NormalCoord n) :
    ℕ := ∑ e : T.Face 1, subsimplexNormalEdgeWeight x (Quotient.out e)

/-- Formula for the normal vertex count `V(x)`. -/
theorem normalVertexCount_eq {n : ℕ} (T : GeneralisedTriangulation n 3) (x : NormalCoord n) :
    normalVertexCount T x = ∑ e : T.Face 1, subsimplexNormalEdgeWeight x (Quotient.out e) := by
  rfl

/-- Normal vertex count of the zero normal coordinate vector vanishes. -/
@[simp] theorem normalVertexCount_zero {n : ℕ} (T : GeneralisedTriangulation n 3) :
    normalVertexCount T (0 : NormalCoord n) = 0 := by
  simp [normalVertexCount]

/-- Additivity of the normal vertex count `V(x)` under coordinatewise addition. -/
@[simp] theorem normalVertexCount_add {n : ℕ} (T : GeneralisedTriangulation n 3)
    (x y : NormalCoord n) :
    normalVertexCount T (x + y) = normalVertexCount T x + normalVertexCount T y := by
  simp only [normalVertexCount, subsimplexNormalEdgeWeight_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of the normal vertex count `V(x)`. -/
theorem normalVertexCount_smul {n : ℕ} (T : GeneralisedTriangulation n 3)
    (k : ℕ) (x : NormalCoord n) :
    normalVertexCount T (k • x) = k * normalVertexCount T x := by
  simp only [normalVertexCount, subsimplexNormalEdgeWeight_smul, ← Finset.mul_sum]

/-- Monotonicity of the normal vertex count `V(x)`. -/
@[gcongr] theorem normalVertexCount_mono {n : ℕ} (T : GeneralisedTriangulation n 3)
    {x y : NormalCoord n} (hle : x ≤ y) :
    normalVertexCount T x ≤ normalVertexCount T y :=
  Finset.sum_le_sum fun e _ ↦ subsimplexNormalEdgeWeight_mono hle (Quotient.out e)

/-- Combinatorial Euler characteristic `χ(x) = V(x) - E(x) + F(x)` of a normal surface vector. -/
noncomputable def normalEulerChar {n : ℕ} (T : GeneralisedTriangulation n 3)
    (x : NormalCoord n) : ℤ :=
  (normalVertexCount T x : ℤ) - (normalEdgeCount x : ℤ) + (normalFaceCount x : ℤ)

/-- Formula for the combinatorial normal Euler characteristic `χ(x) = V(x) - E(x) + F(x)`. -/
theorem normalEulerChar_eq {n : ℕ} (T : GeneralisedTriangulation n 3) (x : NormalCoord n) :
    normalEulerChar T x =
      (normalVertexCount T x : ℤ) - (normalEdgeCount x : ℤ) + (normalFaceCount x : ℤ) := by rfl

/-- Normal Euler characteristic of the zero normal coordinate vector vanishes. -/
@[simp] theorem normalEulerChar_zero {n : ℕ} (T : GeneralisedTriangulation n 3) :
    normalEulerChar T (0 : NormalCoord n) = 0 := by
  simp [normalEulerChar]

/-- In a facet-closed triangulation `T`, every vector `x ∈ normalMatchingCone T` has even double
normal arc count `2 ∣ normalArcDoubleCount x`. -/
theorem two_dvd_normalArcDoubleCount {n : ℕ} (T : GeneralisedTriangulation n 3)
    [hcl : T.IsFacetClosed] {x : NormalCoord n} (hx : x ∈ normalMatchingCone T) :
    2 ∣ normalArcDoubleCount x := by
  -- Step 1: Express `2 E(x)` as the sum of normal arc weights over all corners `(s, f, c)`.
  have hcl' := (isFacetClosed_iff T).mp hcl
  let w (p : (Fin n × Fin 4) × Fin 4) : ℕ :=
    if p.2 ≠ p.1.2 then normalArcWeight x p.1.1 p.1.2 p.2 else 0
  have hlocal (s : Fin n) :
      3 * ∑ i : Fin 4, x (s, .tri i) + 4 * ∑ q : Fin 3, x (s, .quad q) =
      ∑ f : Fin 4, ∑ c : Fin 4, if c ≠ f then normalArcWeight x s f c else 0 := by
    have h0 : quadOfPair 0 1 = 0 ∧ quadOfPair 0 2 = 1 ∧ quadOfPair 0 3 = 2 ∧
        quadOfPair 1 0 = 0 ∧ quadOfPair 1 2 = 2 ∧ quadOfPair 1 3 = 1 ∧
        quadOfPair 2 0 = 1 ∧ quadOfPair 2 1 = 2 ∧ quadOfPair 2 3 = 0 ∧
        quadOfPair 3 0 = 2 ∧ quadOfPair 3 1 = 1 ∧ quadOfPair 3 2 = 0 := by decide
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, normalArcWeight]
    norm_num [h0]
    ring
  have htot : normalArcDoubleCount x = ∑ p : (Fin n × Fin 4) × Fin 4, w p := by
    rw [show normalArcDoubleCount x = ∑ s : Fin n, ∑ f : Fin 4, ∑ c : Fin 4,
        if c ≠ f then normalArcWeight x s f c else 0 from Finset.sum_congr rfl fun s _ ↦ hlocal s,
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  -- Step 2: Pair each corner `(s, f, c)` with its glued partner via a fixed-point-free involution.
  let gOf s f := Option.get _ (hcl' s f)
  have hgOf (s f) : T.gluing s f = some (gOf s f) := (Option.some_get (hcl' s f)).symm
  let ι : (Fin n × Fin 4) × Fin 4 → (Fin n × Fin 4) × Fin 4 := fun p ↦
    let g := gOf p.1.1 p.1.2
    ((g.simplex, g.perm p.1.2), g.perm p.2)
  have hinv (p) : ι (ι p) = p := by
    have hg2 : gOf (gOf p.1.1 p.1.2).simplex ((gOf p.1.1 p.1.2).perm p.1.2) =
        ⟨p.1.1, (gOf p.1.1 p.1.2).perm.symm⟩ :=
      Option.some.inj ((hgOf _ _).symm.trans (T.symm' p.1.1 p.1.2 _ (hgOf p.1.1 p.1.2)))
    simp only [ι, hg2, Equiv.symm_apply_apply]
  have hw (p) : w (ι p) = w p := by
    dsimp only [w, ι]
    by_cases hcf : p.2 = p.1.2
    · simp [hcf]
    · simp only [ne_eq, hcf, not_false_eq_true, (gOf p.1.1 p.1.2).perm.injective.ne hcf,
        ↓reduceIte]
      exact (hx p.1.1 p.1.2 _ (hgOf p.1.1 p.1.2) p.2 hcf).symm
  -- Step 3: Split the corner sum across `<` and `>` halves under a linear equivalence index.
  let f := Fintype.equivFin ((Fin n × Fin 4) × Fin 4)
  let A := Finset.univ.filter fun a ↦ f a < f (ι a)
  let B := Finset.univ.filter fun a ↦ f (ι a) < f a
  have hsumB : ∑ a ∈ B, w a = ∑ a ∈ A, w a := Finset.sum_nbij' ι ι
    (fun a ha ↦ by simp only [A, B, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha ⊢; rwa [hinv])
    (fun a ha ↦ by simp only [A, B, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha ⊢; rwa [hinv])
    (fun a _ ↦ hinv a) (fun a _ ↦ hinv a) (fun a _ ↦ (hw a).symm)
  have hunion : A ∪ B = Finset.univ := Finset.ext fun a ↦ by
    have hne : ι a ≠ a :=
      fun h ↦ T.ne_self' a.1.1 a.1.2 _ (hgOf a.1.1 a.1.2) (congrArg Prod.fst h)
    simp [A, B, lt_or_gt_of_ne (f.injective.ne hne.symm)]
  exact ⟨∑ a ∈ A, w a, by rw [htot, ← hunion, Finset.sum_union
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), hsumB, two_mul]⟩

/-- For `x ∈ normalMatchingCone T` on a facet-closed triangulation `T`,
`2 E(x) = normalArcDoubleCount x`. -/
theorem two_mul_normalEdgeCount {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFacetClosed] {x : NormalCoord n} (hx : x ∈ normalMatchingCone T) :
    2 * normalEdgeCount x = normalArcDoubleCount x :=
  Nat.mul_div_cancel' (two_dvd_normalArcDoubleCount T hx)

/-- Additivity of `normalEdgeCount` on `normalMatchingCone T` for facet-closed triangulations. -/
theorem normalEdgeCount_add {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFacetClosed] {x y : NormalCoord n}
    (hx : x ∈ normalMatchingCone T) (hy : y ∈ normalMatchingCone T) :
    normalEdgeCount (x + y) = normalEdgeCount x + normalEdgeCount y := by
  obtain ⟨kx, hkx⟩ := two_dvd_normalArcDoubleCount T hx
  obtain ⟨ky, hky⟩ := two_dvd_normalArcDoubleCount T hy
  simp only [normalEdgeCount, normalArcDoubleCount_add, hkx, hky]
  omega

/-- Scalar homogeneity of `normalEdgeCount` on `normalMatchingCone T` for facet-closed
triangulations. -/
theorem normalEdgeCount_smul {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFacetClosed] (k : ℕ) {x : NormalCoord n} (hx : x ∈ normalMatchingCone T) :
    normalEdgeCount (k • x) = k * normalEdgeCount x := by
  obtain ⟨kx, hkx⟩ := two_dvd_normalArcDoubleCount T hx
  simp only [normalEdgeCount, normalArcDoubleCount_smul, hkx,
    show k * (2 * kx) = 2 * (k * kx) by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Additivity of `normalEulerChar` on `normalMatchingCone T` for facet-closed triangulations. -/
theorem normalEulerChar_add {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFacetClosed] {x y : NormalCoord n}
    (hx : x ∈ normalMatchingCone T) (hy : y ∈ normalMatchingCone T) :
    normalEulerChar T (x + y) = normalEulerChar T x + normalEulerChar T y := by
  simp only [normalEulerChar, normalVertexCount_add, normalEdgeCount_add T hx hy,
    normalFaceCount_add]
  push_cast
  ring

/-- Scalar homogeneity of `normalEulerChar` on `normalMatchingCone T` for facet-closed
triangulations. -/
theorem normalEulerChar_smul {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFacetClosed] (k : ℕ) {x : NormalCoord n} (hx : x ∈ normalMatchingCone T) :
    normalEulerChar T (k • x) = (k : ℤ) * normalEulerChar T x := by
  simp only [normalEulerChar, normalVertexCount_smul, normalEdgeCount_smul T k hx,
    normalFaceCount_smul]
  push_cast
  ring

/-- Quadrilateral compatibility: at most one quadrilateral type is nonzero in each tetrahedron. -/
def QuadCompatible {n : ℕ} (x : NormalCoord n) : Prop :=
  ∀ (s : Fin n) (q₁ q₂ : Fin 3), x (s, .quad q₁) ≠ 0 → x (s, .quad q₂) ≠ 0 → q₁ = q₂

/-- Characterization of `QuadCompatible`. -/
theorem quadCompatible_iff {n : ℕ} (x : NormalCoord n) :
    QuadCompatible x ↔
      ∀ (s : Fin n) (q₁ q₂ : Fin 3), x (s, .quad q₁) ≠ 0 → x (s, .quad q₂) ≠ 0 → q₁ = q₂ :=
  Iff.rfl

/-- Uniqueness of nonzero quadrilateral type in each tetrahedron of a `QuadCompatible` vector. -/
theorem QuadCompatible.eq_of_ne_zero {n : ℕ} {x : NormalCoord n} (hx : QuadCompatible x)
    {s : Fin n} {q₁ q₂ : Fin 3} (h1 : x (s, .quad q₁) ≠ 0) (h2 : x (s, .quad q₂) ≠ 0) :
    q₁ = q₂ :=
  hx s q₁ q₂ h1 h2

/-- The zero normal vector is vacuously quadrilateral-compatible. -/
@[simp] theorem quadCompatible_zero {n : ℕ} : QuadCompatible (0 : NormalCoord n) :=
  fun _ _ _ h1 _ ↦ absurd rfl h1

/-- Downward closure of `QuadCompatible` under coordinatewise order. -/
theorem QuadCompatible.mono {n : ℕ} {x y : NormalCoord n}
    (hy : QuadCompatible y) (hle : x ≤ y) : QuadCompatible x :=
  fun s q₁ q₂ h1 h2 ↦ hy s q₁ q₂
    (fun hy1 ↦ h1 (Nat.eq_zero_of_le_zero (hy1 ▸ hle (s, .quad q₁))))
    (fun hy2 ↦ h2 (Nat.eq_zero_of_le_zero (hy2 ▸ hle (s, .quad q₂))))

/-- Scalar multiples preserve `QuadCompatible`. -/
theorem quadCompatible_smul {n : ℕ} (k : ℕ) {x : NormalCoord n} (hx : QuadCompatible x) :
    QuadCompatible (k • x) := fun s q₁ q₂ h1 h2 ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at h1 h2
  exact hx s q₁ q₂ h1.2 h2.2

/-- Mutual quadrilateral compatibility of two normal coordinate vectors. -/
def QuadPairCompatible {n : ℕ} (x y : NormalCoord n) : Prop :=
  QuadCompatible x ∧ QuadCompatible y ∧
    ∀ (s : Fin n) (q₁ q₂ : Fin 3), x (s, .quad q₁) ≠ 0 → y (s, .quad q₂) ≠ 0 → q₁ = q₂

/-- Characterization of `QuadPairCompatible`. -/
theorem quadPairCompatible_iff {n : ℕ} (x y : NormalCoord n) :
    QuadPairCompatible x y ↔
      QuadCompatible x ∧ QuadCompatible y ∧
        ∀ (s : Fin n) (q₁ q₂ : Fin 3),
          x (s, .quad q₁) ≠ 0 → y (s, .quad q₂) ≠ 0 → q₁ = q₂ :=
  Iff.rfl

/-- Left component of a mutually quadrilateral-compatible pair is `QuadCompatible`. -/
theorem QuadPairCompatible.quadCompatible_left {n : ℕ} {x y : NormalCoord n}
    (h : QuadPairCompatible x y) : QuadCompatible x :=
  h.1

/-- Right component of a mutually quadrilateral-compatible pair is `QuadCompatible`. -/
theorem QuadPairCompatible.quadCompatible_right {n : ℕ} {x y : NormalCoord n}
    (h : QuadPairCompatible x y) : QuadCompatible y :=
  h.2.1

/-- Cross-vector uniqueness of nonzero quadrilateral types for a `QuadPairCompatible` pair. -/
theorem QuadPairCompatible.eq_of_ne_zero {n : ℕ} {x y : NormalCoord n}
    (h : QuadPairCompatible x y) {s : Fin n} {q₁ q₂ : Fin 3}
    (h1 : x (s, .quad q₁) ≠ 0) (h2 : y (s, .quad q₂) ≠ 0) : q₁ = q₂ :=
  h.2.2 s q₁ q₂ h1 h2

/-- Downward closure of `QuadPairCompatible` under coordinatewise order. -/
theorem QuadPairCompatible.mono {n : ℕ} {x y x' y' : NormalCoord n}
    (h : QuadPairCompatible x' y') (hx : x ≤ x') (hy : y ≤ y') :
    QuadPairCompatible x y :=
  ⟨h.1.mono hx, h.2.1.mono hy, fun s q₁ q₂ h1 h2 ↦ h.2.2 s q₁ q₂
    (fun h' ↦ h1 (Nat.eq_zero_of_le_zero (h' ▸ hx (s, .quad q₁))))
    (fun h' ↦ h2 (Nat.eq_zero_of_le_zero (h' ▸ hy (s, .quad q₂))))⟩

/-- Symmetry of mutual quadrilateral compatibility. -/
theorem quadPairCompatible_symm {n : ℕ} {x y : NormalCoord n}
    (h : QuadPairCompatible x y) : QuadPairCompatible y x :=
  ⟨h.2.1, h.1, fun s q₁ q₂ h1 h2 ↦ (h.2.2 s q₂ q₁ h2 h1).symm⟩

/-- Commutativity of mutual quadrilateral compatibility. -/
theorem quadPairCompatible_comm {n : ℕ} (x y : NormalCoord n) :
    QuadPairCompatible x y ↔ QuadPairCompatible y x :=
  ⟨quadPairCompatible_symm, quadPairCompatible_symm⟩

/-- Self-compatibility coincides with `QuadCompatible`. -/
theorem quadPairCompatible_self_iff {n : ℕ} (x : NormalCoord n) :
    QuadPairCompatible x x ↔ QuadCompatible x :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, h, fun s q₁ q₂ h1 h2 ↦ h s q₁ q₂ h1 h2⟩⟩

/-- Every `QuadCompatible` vector is mutually compatible with `0` on the left. -/
@[simp] theorem quadPairCompatible_zero_left {n : ℕ} (y : NormalCoord n) :
    QuadPairCompatible 0 y ↔ QuadCompatible y :=
  ⟨fun h ↦ h.2.1, fun hy ↦ ⟨quadCompatible_zero, hy, fun _ _ _ h1 _ ↦ absurd rfl h1⟩⟩

/-- Every `QuadCompatible` vector is mutually compatible with `0` on the right. -/
@[simp] theorem quadPairCompatible_zero_right {n : ℕ} (x : NormalCoord n) :
    QuadPairCompatible x 0 ↔ QuadCompatible x :=
  (quadPairCompatible_comm x 0).trans (quadPairCompatible_zero_left x)

/-- Mutual quadrilateral compatibility preserves `QuadCompatible` under coordinatewise addition. -/
theorem QuadPairCompatible.quadCompatible_add {n : ℕ} {x y : NormalCoord n}
    (hcompat : QuadPairCompatible x y) : QuadCompatible (x + y) := fun s q₁ q₂ h1 h2 ↦ by
  simp only [Pi.add_apply, ne_eq, Nat.add_eq_zero_iff, not_and_or] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hcompat.1 s q₁ q₂ h1 h2
  · exact hcompat.2.2 s q₁ q₂ h1 h2
  · exact (hcompat.2.2 s q₂ q₁ h2 h1).symm
  · exact hcompat.2.1 s q₁ q₂ h1 h2

/-- Quadrilateral compatibility and Euler characteristic additivity under Haken summation: if
`x, y ∈ normalMatchingCone T` are mutually quadrilateral-compatible, then `x + y` lies in
`normalMatchingCone T`, is `QuadCompatible`, and satisfies `χ(x + y) = χ(x) + χ(y)`. -/
theorem quadrilateralCompatibility_disjointAdd {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFacetClosed] {x y : NormalCoord n}
    (hx : x ∈ normalMatchingCone T) (hy : y ∈ normalMatchingCone T)
    (hcompat : QuadPairCompatible x y) :
    x + y ∈ normalMatchingCone T ∧ QuadCompatible (x + y) ∧
    normalEulerChar T (x + y) = normalEulerChar T x + normalEulerChar T y :=
  ⟨add_mem hx hy, hcompat.quadCompatible_add, normalEulerChar_add T hx hy⟩

/-- The vertex-linking normal surface around vertex `v : T.Face 0`, placing one triangle disk
at every corner of `T` incident to `v` and zero quadrilateral disks. -/
noncomputable def vertexLinkNormalCoord {n : ℕ} (T : GeneralisedTriangulation n 3)
    (v : T.Face 0) : NormalCoord n
  | (s, .tri i) => cornerDelta T s i v
  | (_, .quad _) => 0

/-- Triangle coordinate of `vertexLinkNormalCoord`. -/
@[simp] theorem vertexLinkNormalCoord_tri {n : ℕ} (T : GeneralisedTriangulation n 3)
    (v : T.Face 0) (s : Fin n) (i : Fin 4) :
    vertexLinkNormalCoord T v (s, .tri i) = cornerDelta T s i v := by rfl

/-- Quadrilateral coordinate of `vertexLinkNormalCoord` vanishes. -/
@[simp] theorem vertexLinkNormalCoord_quad {n : ℕ} (T : GeneralisedTriangulation n 3)
    (v : T.Face 0) (s : Fin n) (q : Fin 3) :
    vertexLinkNormalCoord T v (s, .quad q) = 0 := by rfl

/-- Every vertex-linking normal surface lies in `normalMatchingCone T`, is `QuadCompatible`, and
has combinatorial normal Euler characteristic equal to `(T.vertexLink v).eulerChar`. -/
theorem vertexLinkNormalCoord_spec {n : ℕ} (T : GeneralisedTriangulation n 3)
    [T.IsFacetClosed] [T.IsFaceInjective] (v : T.Face 0) :
    vertexLinkNormalCoord T v ∈ normalMatchingCone T ∧
    QuadCompatible (vertexLinkNormalCoord T v) ∧
    normalEulerChar T (vertexLinkNormalCoord T v) = (T.vertexLink v).eulerChar := by
  classical
  -- Step 1: Identify face, arc, and vertex counts of `vertexLinkNormalCoord T v` with `lk_T(v)`.
  have hF : normalFaceCount (vertexLinkNormalCoord T v) = (T.vertexLink v).faceNumber 2 := by
    rw [(T.vertexLink v).faceNumber_top]
    simp only [normalFaceCount, vertexLinkNormalCoord_tri, vertexLinkNormalCoord_quad,
      cornerDelta_eq_ite, Finset.sum_const_zero, add_zero]
    rw [← Fintype.sum_prod_type', Finset.sum_boole (R := ℕ), Nat.cast_id]
    exact (Fintype.card_subtype _).symm
  have hE : normalEdgeCount (vertexLinkNormalCoord T v) = (T.vertexLink v).faceNumber 1 := by
    have hd : normalArcDoubleCount (vertexLinkNormalCoord T v) =
        3 * (T.vertexLink v).faceNumber 2 := by
      rw [← hF]
      simp only [normalArcDoubleCount, normalFaceCount, vertexLinkNormalCoord_tri,
        vertexLinkNormalCoord_quad, Finset.sum_const_zero, mul_zero, add_zero, ← Finset.mul_sum]
    have hdim2 := dim2_two_mul_faceNumber_one (T.vertexLink v)
    simp only [normalEdgeCount, hd]
    omega
  have hV : normalVertexCount T (vertexLinkNormalCoord T v) = (T.vertexLink v).faceNumber 0 := by
    rw [vertexLink_faceNumber_zero_eq_sum_edgeEndpointCount T v]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    conv_rhs => rw [← Quotient.out_eq e, edgeEndpointCount_mk]
    set a := Quotient.out e
    obtain ⟨hvu, _, hpair⟩ :=
      otherOfCardTwo_spec a.card_eq (Classical.choose_spec a.vertices_nonempty)
    rw [subsimplexNormalEdgeWeight_eq _ a hpair]
    conv_rhs => rw [subsimplexEndpointCount_apply, hpair, Finset.sum_pair hvu.symm]
    simp [normalEdgeWeight]
  -- Step 2: Verify matching equations, quadrilateral compatibility, and Euler characteristic.
  have hmem : vertexLinkNormalCoord T v ∈ normalMatchingCone T := fun s f g hg c hcf ↦ by
    simp only [normalArcWeight, vertexLinkNormalCoord_tri, vertexLinkNormalCoord_quad,
      cornerDelta_eq_ite, mk0_eq_of_gluing T hg hcf.symm, add_zero]
  have hqc : QuadCompatible (vertexLinkNormalCoord T v) :=
    fun _ _ _ h1 _ ↦ absurd rfl h1
  exact ⟨hmem, hqc, by rw [normalEulerChar, eulerChar_dim2, hV, hE, hF]⟩

/-- Concrete non-vacuity witness for the Kneser--Haken normal cone on `twoTetSphereThree`:
every vertex-linking normal surface is nonzero, in `normalMatchingCone`, `QuadCompatible`, with
`χ(x) = 2` and `χ(x + x) = 4`. -/
private theorem twoTetSphereThree_vertexLinkNormal_witness (v : twoTetSphereThree.Face 0) :
    let x := vertexLinkNormalCoord twoTetSphereThree v
    x ≠ 0 ∧ x ∈ normalMatchingCone twoTetSphereThree ∧ QuadCompatible x ∧
    normalEulerChar twoTetSphereThree x = 2 ∧
    normalEulerChar twoTetSphereThree (x + x) = 4 := by
  have hcl := twoTetSphereThree_isFacetClosed
  have hinj := twoTetSphereThree_isFaceInjective
  obtain ⟨hmem, hqc, hchi⟩ := vertexLinkNormalCoord_spec twoTetSphereThree v
  rw [twoTetSphereThree_vertexLink_eulerChar v] at hchi
  have hne : vertexLinkNormalCoord twoTetSphereThree v ≠ 0 := fun h0 ↦ by
    rw [h0, normalEulerChar_zero] at hchi
    omega
  have hadd := (quadrilateralCompatibility_disjointAdd twoTetSphereThree hmem hmem
    ⟨hqc, hqc, fun _ _ _ h1 _ ↦ absurd rfl h1⟩).2.2
  exact ⟨hne, hmem, hqc, hchi, by rw [hadd, hchi]; norm_num⟩

/-- Quadrilateral-bearing normal `2`-sphere on `twoTetSphereThree`: one quadrilateral of type `q`
in each of the two tetrahedra and zero triangles. -/
def twoTetQuadSphere (q : Fin 3) : NormalCoord 2
  | (_, .tri _) => 0
  | (_, .quad q') => if q' = q then 1 else 0

/-- Triangle coordinate of `twoTetQuadSphere` vanishes. -/
@[simp] theorem twoTetQuadSphere_tri (q : Fin 3) (s : Fin 2) (i : Fin 4) :
    twoTetQuadSphere q (s, .tri i) = 0 := by rfl

/-- Quadrilateral coordinate of `twoTetQuadSphere`. -/
@[simp] theorem twoTetQuadSphere_quad (q : Fin 3) (s : Fin 2) (q' : Fin 3) :
    twoTetQuadSphere q (s, .quad q') = if q' = q then 1 else 0 := by rfl

private theorem normalVertexCount_twoTetQuadSphere (q : Fin 3)
    (hmem : twoTetQuadSphere q ∈ normalMatchingCone twoTetSphereThree) :
    normalVertexCount twoTetSphereThree (twoTetQuadSphere q) = 4 := by
  let x := twoTetQuadSphere q
  rw [normalVertexCount, ← Equiv.sum_comp (twoTetFaceEquiv (k := 1) (by omega)).symm]
  have hstep (σ : { σ : Finset (Fin 4) // σ.card = 2 }) :
      subsimplexNormalEdgeWeight x
          (Quotient.out ((twoTetFaceEquiv (k := 1) (by omega)).symm σ)) =
        if ∀ u ∈ σ.1, ∀ v ∈ σ.1, u ≠ v → q ≠ quadOfPair u v then 1 else 0 := by
    have hrel : twoTetSphereThree.FaceRel 1
        (Quotient.out ((twoTetFaceEquiv (k := 1) (by omega)).symm σ)) ⟨0, σ.1, σ.2⟩ :=
      Quotient.exact (Quotient.out_eq ((twoTetFaceEquiv (k := 1) (by omega)).symm σ))
    rw [subsimplexNormalEdgeWeight_eq_of_faceRel hmem hrel]
    set a : Subsimplex 2 3 1 := ⟨0, σ.1, σ.2⟩
    set i := Classical.choose a.vertices_nonempty
    obtain ⟨hji, _, hsp⟩ :=
      otherOfCardTwo_spec a.card_eq (Classical.choose_spec a.vertices_nonempty)
    set j := otherOfCardTwo a.card_eq (Classical.choose_spec a.vertices_nonempty)
    have hσ : σ.1 = {i, j} := hsp
    have hcond : (∀ u ∈ σ.1, ∀ v ∈ σ.1, u ≠ v → q ≠ quadOfPair u v) ↔ q ≠ quadOfPair i j :=
      ⟨fun h ↦ h i (hσ ▸ by simp) j (hσ ▸ by simp) hji.symm, fun h u hu v hv huv ↦ by
        simp only [hσ, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact h
        · exact quadOfPair_symm i j ▸ h
        · exact absurd rfl huv⟩
    change normalEdgeWeight x 0 i j = _
    simp only [hcond, normalEdgeWeight, x, twoTetQuadSphere_tri, twoTetQuadSphere_quad, zero_add]
    generalize quadOfPair i j = r
    fin_cases q <;> fin_cases r <;> decide
  rw [Finset.sum_congr rfl fun σ _ ↦ hstep σ,
    ← Equiv.sum_comp (powersetCardEquiv (m := 4) (k := 2)).symm]
  change (∑ s : Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)),
    if ∀ u ∈ s.1, ∀ v ∈ s.1, u ≠ v → q ≠ quadOfPair u v then 1 else 0) = 4
  rw [Finset.sum_coe_sort (Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)))
    (fun s ↦ if ∀ u ∈ s, ∀ v ∈ s, u ≠ v → q ≠ quadOfPair u v then 1 else 0)]
  fin_cases q <;> decide

/-- Concrete non-vacuity witness for nonzero quadrilateral-bearing normal surfaces and
`QuadPairCompatible` Haken summation on `twoTetSphereThree`: for every quadrilateral type `q` and
vertex `v`, `twoTetQuadSphere q` is a nonzero quadrilateral normal `2`-sphere (`χ = 2`), mutually
quadrilateral-compatible with `vertexLinkNormalCoord twoTetSphereThree v`, and their Haken sum has
Euler characteristic `4`. -/
theorem twoTetQuadSphere_spec (q : Fin 3) (v : twoTetSphereThree.Face 0) :
    let x := twoTetQuadSphere q
    let y := vertexLinkNormalCoord twoTetSphereThree v
    x ≠ 0 ∧ x ∈ normalMatchingCone twoTetSphereThree ∧ QuadCompatible x ∧
    normalEulerChar twoTetSphereThree x = 2 ∧ QuadPairCompatible x y ∧
    normalEulerChar twoTetSphereThree (x + y) = 4 := by
  have hcl := twoTetSphereThree_isFacetClosed
  have hinj := twoTetSphereThree_isFaceInjective
  let x := twoTetQuadSphere q
  let y := vertexLinkNormalCoord twoTetSphereThree v
  -- Step 1: Verify `twoTetQuadSphere q` is nonzero, in the matching cone, and `QuadCompatible`.
  have hne : x ≠ 0 := fun h0 ↦ by
    have hq0 := congrFun h0 (0, .quad q)
    simp [x] at hq0
  have hmem : x ∈ normalMatchingCone twoTetSphereThree := fun s f _ hg _ _ ↦ by
    rw [twoTetSphereThree_gluing] at hg
    rcases Option.some.inj hg with rfl
    rfl
  have hqc : QuadCompatible x := fun _ q₁ q₂ h1 h2 ↦ by
    simp only [x, twoTetQuadSphere_quad, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h1 h2
    exact h1.trans h2.symm
  -- Step 2: Compute `V(x) = 4`, `E(x) = 4`, `F(x) = 2`, hence `χ(x) = 2`.
  have hV : normalVertexCount twoTetSphereThree x = 4 :=
    normalVertexCount_twoTetQuadSphere q hmem
  have hF : normalFaceCount x = 2 := by
    simp [normalFaceCount, x]
  have hE : normalEdgeCount x = 4 := by
    simp [normalEdgeCount, normalArcDoubleCount, x]
  have hchi : normalEulerChar twoTetSphereThree x = 2 := by
    rw [normalEulerChar, hV, hE, hF]
    norm_num
  -- Step 3: Combine with `vertexLinkNormalCoord` via Haken summation.
  obtain ⟨hymem, hyqc, hychi⟩ := vertexLinkNormalCoord_spec twoTetSphereThree v
  rw [twoTetSphereThree_vertexLink_eulerChar v] at hychi
  have hpc : QuadPairCompatible x y :=
    ⟨hqc, hyqc, fun _ _ _ _ h2 ↦ absurd rfl h2⟩
  have hadd := (quadrilateralCompatibility_disjointAdd twoTetSphereThree hmem hymem hpc).2.2
  exact ⟨hne, hmem, hqc, hchi, hpc, by rw [hadd, hchi, hychi]; norm_num⟩

end NormalSurfaceTheory

end PaperLib.LowDimTopology.Triangulation
