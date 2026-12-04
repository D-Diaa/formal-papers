module

public import PaperLib.Analysis.PolyhedralBanach.Skeleton
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.HypercubeExpansion
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# 0/1-Polytopes, the Mihail–Vazirani Conjecture, and Hypercube Expansion

This module defines `0/1`-polytopes in `EuclideanSpace ℝ (Fin n)`, characterizes their extreme
points and faces, formulates the Mihail–Vazirani edge-expansion conjecture for `0/1`-polytopes as
`Convex.MihailVaziraniConjecture`, and establishes that the full `n`-dimensional unit hypercube
`[0, 1]^n` (for `1 ≤ n`), the `0/1`-segment, and the standard `0/1`-triangle satisfy the
conjecture unconditionally, while zero- and one-vertex `0/1`-polytopes demonstrate sharpness of
the two-vertex hypothesis.

## Main declarations

- `Convex.zeroOneVertex`: canonical embedding `(Fin n → Bool) → EuclideanSpace ℝ (Fin n)`.
- `Convex.zeroOneCube`: the unit hypercube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`.
- `Convex.IsZeroOnePolytope`: predicate asserting `P` is the convex hull of a finite subset of
  `{0, 1}^n`, with `_def`, `@[simp]` `_iff`, extreme-point characterization, and face closure.
- `Convex.MihailVaziraniConjecture`: every `0/1`-polytope with at least two extreme points has
  `1 ≤ (polytopeGraph P).edgeIsoperimetric`.
- `Convex.polytopeGraphZeroOneCubeIso`,
  `Convex.edgeIsoperimetric_polytopeGraph_zeroOneCube`: graph isomorphism
  `SimpleGraph.hypercubeGraph n ≃g Convex.polytopeGraph (Convex.zeroOneCube n)` and exact
  edge-isoperimetric value `1` for `1 ≤ n`.
- `Convex.edgeIsoperimetric_polytopeGraph_zeroOneSegment`, `Convex.zeroOneTriangle`,
  `Convex.edgeIsoperimetric_polytopeGraph_zeroOneTriangle`,
  `Convex.edgeIsoperimetric_polytopeGraph_zeroOneCube_zero`,
  `Convex.edgeIsoperimetric_polytopeGraph_singleton_zero`,
  `Convex.not_isZeroOnePolytope_scaledSegment`: positive witnesses (`0/1`-segment and
  `0/1`-triangle) and negative/sharpness witnesses.
-/

public section

open Set Function

namespace Convex

/-! ### 0/1-vertices, 0/1-polytopes, and extreme-point characterizations -/

section Definitions

/-- Canonical embedding of Boolean vectors `Fin n → Bool` as `{0, 1}`-vertices in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def zeroOneVertex {n : ℕ} (x : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if x i then 1 else 0

/-- Definitional unfolding of `Convex.zeroOneVertex`. -/
theorem zeroOneVertex_def {n : ℕ} (x : Fin n → Bool) :
    zeroOneVertex x = (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if x i then 1 else 0 := by
  rfl

/-- Coordinate evaluation of `Convex.zeroOneVertex`. -/
@[simp, grind =]
theorem zeroOneVertex_ofLp {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (zeroOneVertex x).ofLp i = if x i then 1 else 0 := by rfl

/-- `Convex.zeroOneVertex` is injective. -/
theorem zeroOneVertex_injective (n : ℕ) : Function.Injective (@zeroOneVertex n) := by
  intro x y hxy
  ext i
  have hi := congrFun (congrArg WithLp.ofLp hxy) i
  simp only [zeroOneVertex_ofLp] at hi
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- Equality characterization for `Convex.zeroOneVertex`. -/
@[simp]
theorem zeroOneVertex_inj {n : ℕ} {x y : Fin n → Bool} :
    zeroOneVertex x = zeroOneVertex y ↔ x = y :=
  (zeroOneVertex_injective n).eq_iff

/-- The unit `n`-dimensional hypercube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def zeroOneCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1}

/-- Definitional unfolding of `Convex.zeroOneCube`. -/
theorem zeroOneCube_def (n : ℕ) :
    zeroOneCube n = {x | ∀ i : Fin n, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1} := by rfl

/-- Membership characterization for `Convex.zeroOneCube`. -/
@[simp, grind =]
theorem mem_zeroOneCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ zeroOneCube n ↔ ∀ i : Fin n, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1 := Iff.rfl

/-- `Convex.zeroOneCube n` is convex. -/
theorem convex_zeroOneCube (n : ℕ) : Convex ℝ (zeroOneCube n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_zeroOneCube_iff] at hx hy ⊢
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩

/-- Every `0/1`-vertex lies in `Convex.zeroOneCube n`. -/
theorem zeroOneVertex_mem_zeroOneCube {n : ℕ} (x : Fin n → Bool) :
    zeroOneVertex x ∈ zeroOneCube n := by
  rw [mem_zeroOneCube_iff]
  intro i
  cases h : x i <;> simp [h]

/-- A subset `P` of `EuclideanSpace ℝ (Fin n)` is a **`0/1`-polytope** if it is the convex hull of
the image under `zeroOneVertex` of a finite set `V : Finset (Fin n → Bool)`. -/
def IsZeroOnePolytope {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ V : Finset (Fin n → Bool), P = convexHull ℝ (zeroOneVertex '' (V : Set (Fin n → Bool)))

/-- Definitional unfolding of `Convex.IsZeroOnePolytope`. -/
theorem isZeroOnePolytope_def {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) :
    IsZeroOnePolytope P =
      (∃ V : Finset (Fin n → Bool),
        P = convexHull ℝ (zeroOneVertex '' (V : Set (Fin n → Bool)))) := by rfl

/-- Characterization of `Convex.IsZeroOnePolytope`. -/
@[simp, grind =]
theorem isZeroOnePolytope_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsZeroOnePolytope P ↔
      ∃ V : Finset (Fin n → Bool),
        P = convexHull ℝ (zeroOneVertex '' (V : Set (Fin n → Bool))) := Iff.rfl

/-- Expanded characterization of `Convex.IsZeroOnePolytope` in terms of `WithLp.equiv`. -/
theorem isZeroOnePolytope_iff_exists_finset_withLp {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsZeroOnePolytope P ↔
      ∃ V : Finset (Fin n → Bool),
        P = convexHull ℝ ((fun x ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
          if x i then 1 else 0) '' (V : Set (Fin n → Bool))) := by
  simp only [isZeroOnePolytope_iff]
  rfl

/-- Every `0/1`-polytope is a convex polytope (`Convex.IsPolytope`). -/
theorem IsZeroOnePolytope.isPolytope {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsZeroOnePolytope P) : IsPolytope P := by
  classical
  obtain ⟨V, rfl⟩ := hP
  exact ⟨V.image zeroOneVertex, by rw [Finset.coe_image]⟩

/-- Every `0/1`-polytope is contained in the unit hypercube `[0, 1]^n`. -/
theorem IsZeroOnePolytope.subset_zeroOneCube {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsZeroOnePolytope P) : P ⊆ zeroOneCube n := by
  obtain ⟨V, rfl⟩ := hP
  refine convexHull_min ?_ (convex_zeroOneCube n)
  intro _ hz
  obtain ⟨x, _, rfl⟩ := hz
  exact zeroOneVertex_mem_zeroOneCube x

/-- The extreme points of the convex hull of a `0/1`-vertex set equal that vertex set. -/
theorem extremePoints_convexHull_zeroOneVertex {n : ℕ} (V : Finset (Fin n → Bool)) :
    (convexHull ℝ (zeroOneVertex '' (V : Set (Fin n → Bool)))).extremePoints ℝ =
      zeroOneVertex '' (V : Set (Fin n → Bool)) := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  intro _ hz
  obtain ⟨x, hxV, rfl⟩ := hz
  refine mem_extremePoints_iff_left.mpr
    ⟨subset_convexHull ℝ _ ⟨x, hxV, rfl⟩, fun a ha b hb hseg ↦ ?_⟩
  obtain ⟨s, t, hs, ht, hst, hab⟩ := hseg
  have haCube := (isZeroOnePolytope_iff.mpr ⟨V, rfl⟩).subset_zeroOneCube ha
  have hbCube := (isZeroOnePolytope_iff.mpr ⟨V, rfl⟩).subset_zeroOneCube hb
  rw [mem_zeroOneCube_iff] at haCube hbCube
  ext i
  have hi := congrFun (congrArg WithLp.ofLp hab) i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zeroOneVertex_ofLp] at hi ⊢
  cases hx : x i
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    nlinarith [(haCube i).1, (hbCube i).1]
  · simp only [hx, ↓reduceIte] at hi ⊢
    nlinarith [(haCube i).2, (hbCube i).2]

/-- Every `0/1`-polytope admits a `Finset (Fin n → Bool)` whose `zeroOneVertex` image gives both
its convex-hull generators and its exact set of extreme points. -/
theorem IsZeroOnePolytope.exists_finset_extremePoints_eq {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsZeroOnePolytope P) :
    ∃ V : Finset (Fin n → Bool),
      P = convexHull ℝ (zeroOneVertex '' (V : Set (Fin n → Bool))) ∧
        P.extremePoints ℝ = zeroOneVertex '' (V : Set (Fin n → Bool)) := by
  obtain ⟨V, rfl⟩ := hP; exact ⟨V, rfl, extremePoints_convexHull_zeroOneVertex V⟩

/-- Every extreme point of a `0/1`-polytope is of the form `zeroOneVertex x`. -/
theorem IsZeroOnePolytope.extremePoints_subset_range {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsZeroOnePolytope P) :
    P.extremePoints ℝ ⊆ Set.range (@zeroOneVertex n) := by
  obtain ⟨V, _, hExt⟩ := hP.exists_finset_extremePoints_eq
  rw [hExt]; rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩

/-- A subset `P ⊆ EuclideanSpace ℝ (Fin n)` is a `0/1`-polytope if and only if it is a convex
polytope all of whose extreme points have `{0, 1}` coordinates. -/
theorem isZeroOnePolytope_iff_isPolytope_and_extremePoints {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsZeroOnePolytope P ↔
      IsPolytope P ∧ ∀ v ∈ P.extremePoints ℝ, ∀ i : Fin n, v.ofLp i = 0 ∨ v.ofLp i = 1 := by
  classical
  refine ⟨fun hP ↦ ⟨hP.isPolytope, fun v hv i ↦ ?_⟩, fun ⟨hP, hcoords⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hP.extremePoints_subset_range hv
    cases hx : x i <;> simp [hx]
  · let V : Finset (Fin n → Bool) :=
      Finset.univ.filter fun x ↦ zeroOneVertex x ∈ P.extremePoints ℝ
    refine ⟨V, ?_⟩
    have himg : zeroOneVertex '' (V : Set (Fin n → Bool)) = P.extremePoints ℝ := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, V, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hx, hv⟩ ↦ hv ▸ hx, fun hv ↦ ⟨fun i ↦ decide (v.ofLp i = 1), ?_⟩⟩
      have hv_eq : zeroOneVertex (fun i ↦ decide (v.ofLp i = 1)) = v := by
        ext i; rw [zeroOneVertex_ofLp]
        rcases hcoords v hv i with h0 | h1
        · simp [h0]
        · simp [h1]
      exact ⟨hv_eq.symm ▸ hv, hv_eq⟩
    rw [himg, ← hP.convexHull_extremePoints]

/-- Every face of a `0/1`-polytope is again a `0/1`-polytope. -/
theorem IsZeroOnePolytope.of_isFace {n : ℕ} {P F : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsZeroOnePolytope P) (hF : IsFace P F) : IsZeroOnePolytope F := by
  rw [isZeroOnePolytope_iff_isPolytope_and_extremePoints]
  refine ⟨hP.isPolytope.of_isFace hF, fun v hv i ↦ ?_⟩
  exact (isZeroOnePolytope_iff_isPolytope_and_extremePoints.mp hP).2 v
    (hF.extremePoints_eq.subset hv).1 i

end Definitions

/-! ### The Mihail–Vazirani edge-expansion conjecture -/

section MihailVazirani

/-- **Mihail–Vazirani conjecture** (Mihail–Vazirani, 1989): the 1-skeleton graph
`Convex.polytopeGraph P` of every `0/1`-polytope `P ⊆ EuclideanSpace ℝ (Fin n)` with at least two
extreme points has unnormalized edge-isoperimetric number at least `1`. Stated as a `Prop` under
standard Lean axioms. -/
def MihailVaziraniConjecture : Prop :=
  ∀ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))),
    IsZeroOnePolytope P →
    ∀ [Fintype (P.extremePoints ℝ)],
      (∃ u v, u ≠ v ∧ u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ) →
      1 ≤ (polytopeGraph P).edgeIsoperimetric

/-- Definitional unfolding of `Convex.MihailVaziraniConjecture`. -/
theorem mihailVaziraniConjecture_def :
    MihailVaziraniConjecture =
      (∀ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))),
        IsZeroOnePolytope P →
        ∀ [Fintype (P.extremePoints ℝ)],
          (∃ u v, u ≠ v ∧ u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ) →
          1 ≤ (polytopeGraph P).edgeIsoperimetric) := by rfl

/-- Characterization of `Convex.MihailVaziraniConjecture`. -/
@[simp, grind =]
theorem mihailVaziraniConjecture_iff :
    MihailVaziraniConjecture ↔
      ∀ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))),
        IsZeroOnePolytope P →
        ∀ [Fintype (P.extremePoints ℝ)],
          (∃ u v, u ≠ v ∧ u ∈ P.extremePoints ℝ ∧ v ∈ P.extremePoints ℝ) →
          1 ≤ (polytopeGraph P).edgeIsoperimetric := Iff.rfl

/-- Cardinality form of `Convex.MihailVaziraniConjecture`: `2 ≤ Fintype.card (P.extremePoints ℝ)`.
-/
theorem mihailVaziraniConjecture_iff_card :
    MihailVaziraniConjecture ↔
      ∀ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))),
        IsZeroOnePolytope P →
        ∀ [Fintype (P.extremePoints ℝ)],
          2 ≤ Fintype.card (P.extremePoints ℝ) →
          1 ≤ (polytopeGraph P).edgeIsoperimetric := by
  refine ⟨fun h n P hP _ hcard ↦ ?_, fun h n P hP _ ⟨u, v, huv, hu, hv⟩ ↦ ?_⟩
  · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩ :=
      Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (P.extremePoints ℝ))
    exact h n P hP ⟨u, v, fun heq ↦ huv (Subtype.ext heq), hu, hv⟩
  · have hlt : 1 < Fintype.card (P.extremePoints ℝ) :=
      Fintype.one_lt_card_iff.mpr ⟨⟨u, hu⟩, ⟨v, hv⟩, fun heq ↦ huv (congrArg Subtype.val heq)⟩
    exact h n P hP (by omega)

private lemma card_extremePoints_convexHull_zeroOneVertex {n : ℕ} (V : Finset (Fin n → Bool))
    [Fintype ((convexHull ℝ (zeroOneVertex '' (V : Set (Fin n → Bool)))).extremePoints ℝ)] :
    Fintype.card
        ((convexHull ℝ (zeroOneVertex '' (V : Set (Fin n → Bool)))).extremePoints ℝ) =
      V.card := by
  classical
  have heq :
      ((convexHull ℝ (zeroOneVertex '' (V : Set (Fin n → Bool)))).extremePoints ℝ) =
        ((V.image zeroOneVertex : Finset _) : Set _) := by
    rw [extremePoints_convexHull_zeroOneVertex V, Finset.coe_image]
  rw [← Nat.card_eq_fintype_card, heq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injective V (zeroOneVertex_injective n)]

/-- Vertex-`Finset` form of `Convex.MihailVaziraniConjecture`. -/
theorem mihailVaziraniConjecture_iff_finset :
    MihailVaziraniConjecture ↔
      ∀ (n : ℕ) (V : Finset (Fin n → Bool))
        [Fintype
          ((convexHull ℝ (zeroOneVertex '' (V : Set (Fin n → Bool)))).extremePoints ℝ)],
        2 ≤ V.card →
        1 ≤ (polytopeGraph
          (convexHull ℝ (zeroOneVertex '' (V : Set (Fin n → Bool))))).edgeIsoperimetric := by
  rw [mihailVaziraniConjecture_iff_card]
  refine ⟨fun h n V _ hV ↦ h n _ ⟨V, rfl⟩ ?_, fun h n P hP _ hcard ↦ ?_⟩
  · rw [card_extremePoints_convexHull_zeroOneVertex V]; exact hV
  · obtain ⟨V, rfl, _⟩ := hP.exists_finset_extremePoints_eq
    have hVcard := card_extremePoints_convexHull_zeroOneVertex V
    exact h n V (by omega)

/-- Cut-size lower bound implied by `Convex.MihailVaziraniConjecture`. -/
theorem MihailVaziraniConjecture.le_outCutArcCount (hMV : MihailVaziraniConjecture) {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsZeroOnePolytope P)
    [Fintype (P.extremePoints ℝ)] (A : Finset (P.extremePoints ℝ))
    (hhalf : 2 * A.card ≤ Fintype.card (P.extremePoints ℝ)) :
    A.card ≤ (polytopeGraph P).toDigraph.outCutArcCount A := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · simp [h0]
  · have h1 := (mihailVaziraniConjecture_iff_card.mp hMV) n P hP (by omega)
    have hdiv := h1.trans ((polytopeGraph P).edgeIsoperimetric_le_div hpos hhalf)
    have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
    rw [le_div_iff₀ hApos, one_mul] at hdiv
    exact_mod_cast hdiv

end MihailVazirani

/-! ### Full hypercube witness and concrete examples -/

section Witnesses

private noncomputable def coordLinearDual {n : ℕ} (c : Fin n → ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  ∑ i : Fin n, c i •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)

private lemma coordLinearDual_apply {n : ℕ} (c : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordLinearDual c x = ∑ i : Fin n, c i * x.ofLp i := by
  simp [coordLinearDual]

/-- The unit hypercube `Convex.zeroOneCube n` equals the convex hull of all `2^n` `0/1`-vertices.
-/
theorem zeroOneCube_eq_convexHull_univ (n : ℕ) :
    zeroOneCube n =
      convexHull ℝ (zeroOneVertex '' (Finset.univ : Finset (Fin n → Bool))) := by
  have hpi :
      Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) =
        convexHull ℝ (Set.range fun b : Fin n → Bool ↦ fun i ↦ if b i then (1 : ℝ) else 0) := by
    have hrange :
        (Set.range fun b : Fin n → Bool ↦ fun i ↦ if b i then (1 : ℝ) else 0) =
          Set.pi Set.univ fun _ : Fin n ↦ ({0, 1} : Set ℝ) := by
      classical
      ext x
      rw [Set.mem_range, Set.mem_univ_pi]
      refine ⟨fun ⟨b, hb⟩ i ↦ ?_, fun hx ↦ ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩⟩
      · subst hb; cases b i <;> simp
      · rcases Set.mem_insert_iff.mp (hx i) with h | h <;> simp_all
    rw [hrange, convexHull_pi]
    exact Set.pi_congr rfl fun _ _ ↦ by rw [convexHull_pair, segment_eq_Icc zero_le_one]
  let e : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap
  have he1 : e '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) = zeroOneCube n := by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ fun i ↦ hy i (Set.mem_univ i),
      fun hx ↦ ⟨x.ofLp, fun i _ ↦ mem_zeroOneCube_iff.mp hx i, rfl⟩⟩
  have he2 :
      e '' (Set.range fun b : Fin n → Bool ↦ fun i ↦ if b i then (1 : ℝ) else 0) =
        zeroOneVertex '' (Finset.univ : Finset (Fin n → Bool)) := by
    ext x
    simp only [Set.mem_image, Set.mem_range, Finset.coe_univ, Set.mem_univ, true_and, e]
    exact ⟨fun ⟨_, ⟨b, rfl⟩, hbx⟩ ↦ ⟨b, hbx⟩, fun ⟨b, hb⟩ ↦ ⟨_, ⟨b, rfl⟩, hb⟩⟩
  rw [← he1, hpi, e.image_convexHull, he2]

/-- The unit hypercube `Convex.zeroOneCube n` is a `0/1`-polytope. -/
theorem isZeroOnePolytope_zeroOneCube (n : ℕ) : IsZeroOnePolytope (zeroOneCube n) :=
  ⟨Finset.univ, zeroOneCube_eq_convexHull_univ n⟩

/-- The extreme points of `Convex.zeroOneCube n` are precisely the `0/1`-vertices
`Set.range zeroOneVertex`. -/
theorem extremePoints_zeroOneCube (n : ℕ) :
    (zeroOneCube n).extremePoints ℝ = Set.range (@zeroOneVertex n) := by
  rw [zeroOneCube_eq_convexHull_univ n, extremePoints_convexHull_zeroOneVertex,
    Finset.coe_univ, Set.image_univ]

private lemma isFace_zeroOneCube_segment_of_adj {n : ℕ} {x y : Fin n → Bool}
    (hadj : (SimpleGraph.hypercubeGraph n).Adj x y) :
    IsFace (zeroOneCube n) (segment ℝ (zeroOneVertex x) (zeroOneVertex y)) := by
  obtain ⟨i₀, hi₀, heq⟩ := SimpleGraph.hypercubeGraph_adj.mp hadj
  rw [isFace_iff]
  intro _
  let c : Fin n → ℝ := fun j ↦ if j = i₀ then 0 else if x j then 1 else -1
  refine ⟨coordLinearDual c, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨(convex_zeroOneCube n) (zeroOneVertex_mem_zeroOneCube x)
      (zeroOneVertex_mem_zeroOneCube y) ha hb hab, fun w hw ↦ ?_⟩
    rw [coordLinearDual_apply, coordLinearDual_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j = i₀
    · simp [c, hj]
    · have hwj := mem_zeroOneCube_iff.mp hw j
      simp only [c, hj, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        zeroOneVertex_ofLp, (heq j hj).symm]
      cases hxj : x j <;> simp <;> nlinarith [hwj.1, hwj.2]
  · rintro z ⟨hzCube, hmax⟩
    have hmax_x := hmax (zeroOneVertex x) (zeroOneVertex_mem_zeroOneCube x)
    rw [coordLinearDual_apply, coordLinearDual_apply] at hmax_x
    have hterm_le : ∀ j : Fin n, c j * z.ofLp j ≤ c j * (zeroOneVertex x).ofLp j := fun j ↦ by
      have hzj := mem_zeroOneCube_iff.mp hzCube j
      by_cases hj : j = i₀
      · simp [c, hj]
      · simp only [c, hj, ↓reduceIte, zeroOneVertex_ofLp]
        cases hxj : x j <;> simp <;> linarith [hzj.1, hzj.2]
    have hterm_eq : ∀ j : Fin n, c j * z.ofLp j = c j * (zeroOneVertex x).ofLp j := fun j ↦
      (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hterm_le k).mp
        (le_antisymm (Finset.sum_le_sum fun k _ ↦ hterm_le k) hmax_x) j (Finset.mem_univ j)
    have hcoord_eq : ∀ j : Fin n, j ≠ i₀ → z.ofLp j = (zeroOneVertex x).ofLp j := fun j hj ↦ by
      have hj_eq := hterm_eq j
      simp only [c, hj, ↓reduceIte] at hj_eq
      cases hxj : x j <;> simp [hxj] at hj_eq ⊢ <;> linarith
    have hz_i₀ := mem_zeroOneCube_iff.mp hzCube i₀
    let t : ℝ := if x i₀ then 1 - z.ofLp i₀ else z.ofLp i₀
    have ht₀ : 0 ≤ t := by dsimp only [t]; split_ifs <;> linarith [hz_i₀.1, hz_i₀.2]
    have ht₁ : t ≤ 1 := by dsimp only [t]; split_ifs <;> linarith [hz_i₀.1, hz_i₀.2]
    refine ⟨1 - t, t, sub_nonneg.mpr ht₁, ht₀, sub_add_cancel 1 t, ?_⟩
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zeroOneVertex_ofLp]
    by_cases hj : j = i₀
    · subst hj; dsimp only [t]
      cases hxi : x j <;> cases hyi : y j <;> simp_all
    · rw [hcoord_eq j hj, zeroOneVertex_ofLp, (heq j hj).symm]
      cases x j <;> simp

private lemma adj_of_isFace_zeroOneCube_segment {n : ℕ} {x y : Fin n → Bool}
    (hne : zeroOneVertex x ≠ zeroOneVertex y)
    (hface : IsFace (zeroOneCube n) (segment ℝ (zeroOneVertex x) (zeroOneVertex y))) :
    (SimpleGraph.hypercubeGraph n).Adj x y := by
  have hex : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := by
    by_contra hall; push Not at hall
    exact hne (congrArg zeroOneVertex (funext hall))
  obtain ⟨i₀, hi₀⟩ := hex
  refine SimpleGraph.hypercubeGraph_adj.mpr ⟨i₀, hi₀, fun j hj ↦ ?_⟩
  by_contra hj_ne
  obtain ⟨f, hf⟩ := (isFace_iff.mp hface) ⟨zeroOneVertex x, left_mem_segment ℝ _ _⟩
  let z := zeroOneVertex (Function.update x i₀ (!x i₀))
  let w := zeroOneVertex (Function.update y i₀ (!y i₀))
  have hzw : z + w = zeroOneVertex x + zeroOneVertex y := by
    ext k
    simp only [PiLp.add_apply, zeroOneVertex_ofLp, z, w]
    by_cases hk : k = i₀
    · subst hk; cases hx : x k <;> cases hy : y k <;> simp [hx, hy] at hi₀ ⊢
    · simp [hk]
  have hf_sum : f z + f w = f (zeroOneVertex x) + f (zeroOneVertex y) := by
    rw [← map_add, ← map_add, hzw]
  have hfx_max : ∀ u ∈ zeroOneCube n, f u ≤ f (zeroOneVertex x) := fun u hu ↦ by
    have hx_mem : zeroOneVertex x ∈ segment ℝ (zeroOneVertex x) (zeroOneVertex y) :=
      left_mem_segment ℝ _ _
    rw [hf] at hx_mem; exact hx_mem.2 u hu
  have hfy_max : ∀ u ∈ zeroOneCube n, f u ≤ f (zeroOneVertex y) := fun u hu ↦ by
    have hy_mem : zeroOneVertex y ∈ segment ℝ (zeroOneVertex x) (zeroOneVertex y) :=
      right_mem_segment ℝ _ _
    rw [hf] at hy_mem; exact hy_mem.2 u hu
  have hfz_le := hfx_max z (zeroOneVertex_mem_zeroOneCube _)
  have hfw_le := hfy_max w (zeroOneVertex_mem_zeroOneCube _)
  have hfz_eq : f z = f (zeroOneVertex x) := by linarith
  have hz_mem_seg : z ∈ segment ℝ (zeroOneVertex x) (zeroOneVertex y) := by
    rw [hf]
    exact ⟨zeroOneVertex_mem_zeroOneCube _, fun u hu ↦ hfz_eq ▸ hfx_max u hu⟩
  obtain ⟨a, b, _, _, hab, hcomb⟩ := hz_mem_seg
  have hi₀_eq := congrFun (congrArg WithLp.ofLp hcomb) i₀
  have hj_eq := congrFun (congrArg WithLp.ofLp hcomb) j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zeroOneVertex_ofLp, z,
    Function.update_self, Function.update_of_ne hj] at hi₀_eq hj_eq
  have ha0 : a = 0 := by
    cases hx : x i₀ <;> cases hy : y i₀ <;> simp [hx, hy] at hi₀ hi₀_eq <;> linarith
  have hb1 : b = 1 := by linarith
  rw [ha0, hb1, zero_mul, one_mul, zero_add] at hj_eq
  cases hx : x j <;> cases hy : y j <;> simp [hx, hy] at hj_ne hj_eq

/-- Graph isomorphism between `SimpleGraph.hypercubeGraph n` and the 1-skeleton
`Convex.polytopeGraph (Convex.zeroOneCube n)` of the `n`-dimensional unit hypercube `[0, 1]^n`. -/
noncomputable def polytopeGraphZeroOneCubeIso (n : ℕ) :
    SimpleGraph.hypercubeGraph n ≃g polytopeGraph (zeroOneCube n) where
  toFun x := ⟨zeroOneVertex x, (extremePoints_zeroOneCube n).symm ▸ ⟨x, rfl⟩⟩
  invFun v := fun i ↦ decide (v.1.ofLp i = 1)
  left_inv x := by ext i; cases hx : x i <;> simp [hx]
  right_inv v := by
    obtain ⟨x, hx⟩ : v.1 ∈ Set.range (@zeroOneVertex n) := (extremePoints_zeroOneCube n) ▸ v.2
    apply Subtype.ext; ext i
    have hxi := congrFun (congrArg WithLp.ofLp hx) i
    simp only [zeroOneVertex_ofLp] at hxi ⊢
    rw [← hxi]; cases x i <;> simp
  map_rel_iff' {x y} := by
    simp only [polytopeGraph_adj, Equiv.coe_fn_mk]
    refine ⟨fun ⟨hxy, hface⟩ ↦ adj_of_isFace_zeroOneCube_segment hxy hface,
      fun hadj ↦ ⟨fun h ↦
        (SimpleGraph.hypercubeGraph n).ne_of_adj hadj (zeroOneVertex_injective n h),
        isFace_zeroOneCube_segment_of_adj hadj⟩⟩

/-- Forward application of `Convex.polytopeGraphZeroOneCubeIso`. -/
@[simp]
theorem polytopeGraphZeroOneCubeIso_apply (n : ℕ) (x : Fin n → Bool) :
    (polytopeGraphZeroOneCubeIso n x).1 = zeroOneVertex x := by rfl

/-- Inverse coordinate evaluation of `Convex.polytopeGraphZeroOneCubeIso`. -/
@[simp]
theorem polytopeGraphZeroOneCubeIso_symm_apply (n : ℕ)
    (v : (zeroOneCube n).extremePoints ℝ) (i : Fin n) :
    (polytopeGraphZeroOneCubeIso n).symm v i = decide (v.1.ofLp i = 1) := by rfl

/-- For every `1 ≤ n`, the 1-skeleton of the unit hypercube `[0, 1]^n` has unnormalized
edge-isoperimetric number equal to `1`. -/
theorem edgeIsoperimetric_polytopeGraph_zeroOneCube {n : ℕ} (hn : 1 ≤ n)
    [Fintype ((zeroOneCube n).extremePoints ℝ)] :
    (polytopeGraph (zeroOneCube n)).edgeIsoperimetric = 1 := by
  rw [(polytopeGraphZeroOneCubeIso n).edgeIsoperimetric_eq,
    PaperLib.SimpleGraph.edgeIsoperimetric_hypercubeGraph hn]

/-- For every `1 ≤ n`, the unit hypercube `[0, 1]^n` satisfies the Mihail–Vazirani edge-expansion
bound `1 ≤ (polytopeGraph (zeroOneCube n)).edgeIsoperimetric`. -/
theorem one_le_edgeIsoperimetric_polytopeGraph_zeroOneCube {n : ℕ} (hn : 1 ≤ n)
    [Fintype ((zeroOneCube n).extremePoints ℝ)] :
    1 ≤ (polytopeGraph (zeroOneCube n)).edgeIsoperimetric := by
  rw [edgeIsoperimetric_polytopeGraph_zeroOneCube hn]

/-- **0/1-segment witness** (`n = 1`): the unit `0/1`-segment `zeroOneCube 1` is a `0/1`-polytope
satisfying `edgeIsoperimetric = 1` (and hence `1 ≤ edgeIsoperimetric`). -/
theorem edgeIsoperimetric_polytopeGraph_zeroOneSegment
    {inst : Fintype ((zeroOneCube 1).extremePoints ℝ)} :
    IsZeroOnePolytope (zeroOneCube 1) ∧
      @SimpleGraph.edgeIsoperimetric _ inst (polytopeGraph (zeroOneCube 1)) = 1 :=
  ⟨isZeroOnePolytope_zeroOneCube 1, @edgeIsoperimetric_polytopeGraph_zeroOneCube 1 le_rfl inst⟩

/-- The standard `0/1`-triangle `conv{(0, 0), (1, 0), (0, 1)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def zeroOneTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (zeroOneVertex ''
    (({fun _ : Fin 2 ↦ false, ![true, false], ![false, true]} : Finset (Fin 2 → Bool)) :
      Set (Fin 2 → Bool)))

/-- Definitional unfolding of `Convex.zeroOneTriangle`. -/
theorem zeroOneTriangle_def :
    zeroOneTriangle =
      convexHull ℝ (zeroOneVertex ''
        (({fun _ : Fin 2 ↦ false, ![true, false], ![false, true]} : Finset (Fin 2 → Bool)) :
          Set (Fin 2 → Bool))) := by rfl

/-- `Convex.zeroOneTriangle` is a `0/1`-polytope. -/
theorem isZeroOnePolytope_zeroOneTriangle : IsZeroOnePolytope zeroOneTriangle :=
  ⟨{fun _ : Fin 2 ↦ false, ![true, false], ![false, true]}, rfl⟩

private lemma mem_zeroOneTriangle_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ zeroOneTriangle ↔ 0 ≤ w.ofLp 0 ∧ 0 ≤ w.ofLp 1 ∧ w.ofLp 0 + w.ofLp 1 ≤ 1 := by
  refine ⟨fun hw ↦ ?_, fun ⟨hw0, hw1, hsum⟩ ↦ ?_⟩
  · have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) |
        0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 0 + x.ofLp 1 ≤ 1} := by
      intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
        by nlinarith [hx.2.2, hy.2.2]⟩
    refine convexHull_min ?_ hconv hw
    rintro _ ⟨v, hv, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [zeroOneVertex_ofLp]
  · let v₀ := zeroOneVertex (fun _ : Fin 2 ↦ false)
    let v₁ := zeroOneVertex ![true, false]
    let v₂ := zeroOneVertex ![false, true]
    have hv₀ : v₀ ∈ zeroOneTriangle := subset_convexHull ℝ _ ⟨fun _ ↦ false, by simp, rfl⟩
    have hv₁ : v₁ ∈ zeroOneTriangle := subset_convexHull ℝ _ ⟨![true, false], by simp, rfl⟩
    have hv₂ : v₂ ∈ zeroOneTriangle := subset_convexHull ℝ _ ⟨![false, true], by simp, rfl⟩
    have hw_eq : w = (1 - w.ofLp 0 - w.ofLp 1) • v₀ + w.ofLp 0 • v₁ + w.ofLp 1 • v₂ := by
      ext i; fin_cases i <;> simp [v₀, v₁, v₂, zeroOneVertex_ofLp]
    rw [hw_eq]
    have htri : Convex ℝ zeroOneTriangle := convex_convexHull ℝ _
    by_cases hs : w.ofLp 0 + w.ofLp 1 = 0
    · have hw0' : w.ofLp 0 = 0 := by linarith
      have hw1' : w.ofLp 1 = 0 := by linarith
      simpa [hw0', hw1'] using hv₀
    · have hs_pos : 0 < w.ofLp 0 + w.ofLp 1 := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      set s : ℝ := w.ofLp 0 + w.ofLp 1
      have hq : (w.ofLp 0 / s) • v₁ + (w.ofLp 1 / s) • v₂ ∈ zeroOneTriangle :=
        htri hv₁ hv₂ (div_nonneg hw0 hs_pos.le) (div_nonneg hw1 hs_pos.le)
          (by dsimp only [s]; rw [← add_div, div_self hs_pos.ne'])
      have hcomb : (1 - s) • v₀ + s • ((w.ofLp 0 / s) • v₁ + (w.ofLp 1 / s) • v₂) =
          (1 - w.ofLp 0 - w.ofLp 1) • v₀ + w.ofLp 0 • v₁ + w.ofLp 1 • v₂ := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
          mul_div_cancel₀ _ hs_pos.ne', sub_sub]; module
      rw [← hcomb]
      exact htri hv₀ hq (sub_nonneg.mpr hsum) hs_pos.le (sub_add_cancel 1 s)

private noncomputable def triVert : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => zeroOneVertex (fun _ : Fin 2 ↦ false)
  | 1 => zeroOneVertex ![true, false]
  | 2 => zeroOneVertex ![false, true]

private lemma triVert_mem_extremePoints (k : Fin 3) :
    triVert k ∈ zeroOneTriangle.extremePoints ℝ := by
  have hExt :
      zeroOneTriangle.extremePoints ℝ =
        zeroOneVertex ''
          (({fun _ : Fin 2 ↦ false, ![true, false], ![false, true]} : Finset (Fin 2 → Bool)) :
            Set (Fin 2 → Bool)) :=
    extremePoints_convexHull_zeroOneVertex _
  rw [hExt]
  fin_cases k
  · exact ⟨fun _ ↦ false, by simp, rfl⟩
  · exact ⟨![true, false], by simp, rfl⟩
  · exact ⟨![false, true], by simp, rfl⟩

private lemma isFace_zeroOneTriangle_seg_01 :
    IsFace zeroOneTriangle (segment ℝ (triVert 0) (triVert 1)) := by
  rw [isFace_iff]; intro _
  refine ⟨coordLinearDual ![0, -1], Subset.antisymm ?_ ?_⟩
  · rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨(convex_convexHull ℝ _) (extremePoints_subset (triVert_mem_extremePoints 0))
      (extremePoints_subset (triVert_mem_extremePoints 1)) ha hb hab, fun w hw ↦ ?_⟩
    rw [coordLinearDual_apply, coordLinearDual_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
      neg_mul, one_mul, zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triVert,
      zeroOneVertex_ofLp, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    linarith [(mem_zeroOneTriangle_iff.mp hw).2.1]
  · rintro z ⟨hz, hmax⟩
    have hmax₀ := hmax (triVert 0) (extremePoints_subset (triVert_mem_extremePoints 0))
    rw [coordLinearDual_apply, coordLinearDual_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hmax₀
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
      neg_mul, one_mul, zero_add, triVert, zeroOneVertex_ofLp, Bool.false_eq_true, ↓reduceIte,
      neg_zero, neg_nonneg] at hmax₀
    have hz' := mem_zeroOneTriangle_iff.mp hz
    have hz1 : z.ofLp 1 = 0 := le_antisymm hmax₀ hz'.2.1
    refine ⟨1 - z.ofLp 0, z.ofLp 0, sub_nonneg.mpr (by linarith), hz'.1, sub_add_cancel 1 _, ?_⟩
    ext i; fin_cases i <;> simp [triVert, zeroOneVertex_ofLp, hz1]

private lemma isFace_zeroOneTriangle_seg_02 :
    IsFace zeroOneTriangle (segment ℝ (triVert 0) (triVert 2)) := by
  rw [isFace_iff]; intro _
  refine ⟨coordLinearDual ![-1, 0], Subset.antisymm ?_ ?_⟩
  · rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨(convex_convexHull ℝ _) (extremePoints_subset (triVert_mem_extremePoints 0))
      (extremePoints_subset (triVert_mem_extremePoints 2)) ha hb hab, fun w hw ↦ ?_⟩
    rw [coordLinearDual_apply, coordLinearDual_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul,
      one_mul, zero_mul, add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triVert,
      zeroOneVertex_ofLp, Bool.false_eq_true, ↓reduceIte, mul_zero]
    linarith [(mem_zeroOneTriangle_iff.mp hw).1]
  · rintro z ⟨hz, hmax⟩
    have hmax₀ := hmax (triVert 0) (extremePoints_subset (triVert_mem_extremePoints 0))
    rw [coordLinearDual_apply, coordLinearDual_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hmax₀
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul,
      one_mul, zero_mul, add_zero, triVert, zeroOneVertex_ofLp, Bool.false_eq_true, ↓reduceIte,
      neg_zero, neg_nonneg] at hmax₀
    have hz' := mem_zeroOneTriangle_iff.mp hz
    have hz0 : z.ofLp 0 = 0 := le_antisymm hmax₀ hz'.1
    refine ⟨1 - z.ofLp 1, z.ofLp 1, sub_nonneg.mpr (by linarith), hz'.2.1, sub_add_cancel 1 _, ?_⟩
    ext i; fin_cases i <;> simp [triVert, zeroOneVertex_ofLp, hz0]

private lemma isFace_zeroOneTriangle_seg_12 :
    IsFace zeroOneTriangle (segment ℝ (triVert 1) (triVert 2)) := by
  rw [isFace_iff]; intro _
  refine ⟨coordLinearDual ![1, 1], Subset.antisymm ?_ ?_⟩
  · rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨(convex_convexHull ℝ _) (extremePoints_subset (triVert_mem_extremePoints 1))
      (extremePoints_subset (triVert_mem_extremePoints 2)) ha hb hab, fun w hw ↦ ?_⟩
    rw [coordLinearDual_apply, coordLinearDual_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, triVert, zeroOneVertex_ofLp,
      Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    linarith [(mem_zeroOneTriangle_iff.mp hw).2.2, hab]
  · rintro z ⟨hz, hmax⟩
    have hmax₁ := hmax (triVert 1) (extremePoints_subset (triVert_mem_extremePoints 1))
    rw [coordLinearDual_apply, coordLinearDual_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hmax₁
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      triVert, zeroOneVertex_ofLp, ↓reduceIte, Bool.false_eq_true, add_zero] at hmax₁
    have hz' := mem_zeroOneTriangle_iff.mp hz
    have hsum1 : z.ofLp 0 + z.ofLp 1 = 1 := by linarith [hz'.2.2]
    refine ⟨z.ofLp 0, z.ofLp 1, hz'.1, hz'.2.1, hsum1, ?_⟩
    ext i; fin_cases i <;> simp [triVert, zeroOneVertex_ofLp]

private noncomputable def polytopeGraphZeroOneTriangleIso :
    (⊤ : SimpleGraph (Fin 3)) ≃g polytopeGraph zeroOneTriangle where
  toFun k := ⟨triVert k, triVert_mem_extremePoints k⟩
  invFun v := if v.1.ofLp 0 = 1 then 1 else if v.1.ofLp 1 = 1 then 2 else 0
  left_inv k := by fin_cases k <;> simp [triVert, zeroOneVertex_ofLp]
  right_inv v := by
    have hv : v.1 ∈ zeroOneVertex ''
        (({fun _ : Fin 2 ↦ false, ![true, false], ![false, true]} : Finset (Fin 2 → Bool)) :
          Set (Fin 2 → Bool)) := by
      have hExt := extremePoints_convexHull_zeroOneVertex
        {fun _ : Fin 2 ↦ false, ![true, false], ![false, true]}
      rw [← zeroOneTriangle_def] at hExt; exact hExt ▸ v.2
    obtain ⟨x, hx, hxv⟩ := hv
    have hv_eq : (v : EuclideanSpace ℝ (Fin 2)) = zeroOneVertex x := hxv.symm
    apply Subtype.ext
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hv_eq, triVert]
  map_rel_iff' {i j} := by
    simp only [SimpleGraph.top_adj, polytopeGraph_adj, Equiv.coe_fn_mk]
    refine ⟨fun ⟨hval, _⟩ h ↦ hval (congrArg triVert h), fun hne ↦ ⟨fun h ↦ hne ?_, ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> simp_all [triVert, funext_iff, Fin.forall_fin_two]
    · fin_cases i <;> fin_cases j <;> first
        | exact (hne rfl).elim
        | exact isFace_zeroOneTriangle_seg_01
        | exact isFace_zeroOneTriangle_seg_02
        | exact isFace_zeroOneTriangle_seg_12
        | (rw [segment_symm]; first
            | exact isFace_zeroOneTriangle_seg_01
            | exact isFace_zeroOneTriangle_seg_02
            | exact isFace_zeroOneTriangle_seg_12)

/-- **0/1-triangle witness** (`n = 2`): the standard `0/1`-triangle `zeroOneTriangle` has
1-skeleton isomorphic to `K_3`, hence unnormalized edge-isoperimetric number equal to `2 ≥ 1`. -/
theorem edgeIsoperimetric_polytopeGraph_zeroOneTriangle
    {inst : Fintype (zeroOneTriangle.extremePoints ℝ)} :
    @SimpleGraph.edgeIsoperimetric _ inst (polytopeGraph zeroOneTriangle) = 2 := by
  classical
  rw [@SimpleGraph.Iso.edgeIsoperimetric_eq _ _ _ inst _ _ polytopeGraphZeroOneTriangleIso]
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  refine le_antisymm ?_ ?_
  · have hcut0 :
        (⊤ : SimpleGraph (Fin 3)).toDigraph.outCutArcCount ({0} : Finset (Fin 3)) = 2 := by
      rw [SimpleGraph.outCutArcCount_toDigraph_eq_card_crossingEdges]; decide
    calc (⊤ : SimpleGraph (Fin 3)).edgeIsoperimetric
        ≤ (((⊤ : SimpleGraph (Fin 3)).toDigraph.outCutArcCount ({0} : Finset (Fin 3)) : ℝ) /
            (({0} : Finset (Fin 3)).card : ℝ)) :=
          (⊤ : SimpleGraph (Fin 3)).edgeIsoperimetric_le_div (by decide) (by decide)
      _ = 2 := by rw [hcut0]; norm_num
  · obtain ⟨A, hpos, hhalf, hEq⟩ :=
      (⊤ : SimpleGraph (Fin 3)).exists_finset_edgeIsoperimetric_eq hcard
    rw [hEq]
    have hA1 : A.card = 1 := by simp only [Fintype.card_fin] at hhalf; omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
    have hcut :
        (⊤ : SimpleGraph (Fin 3)).toDigraph.outCutArcCount ({a} : Finset (Fin 3)) = 2 := by
      rw [SimpleGraph.outCutArcCount_toDigraph_eq_card_crossingEdges]; fin_cases a <;> decide
    rw [hcut, Finset.card_singleton]; norm_num

/-- **0/1-triangle expansion bound**: `1 ≤ (polytopeGraph zeroOneTriangle).edgeIsoperimetric`. -/
theorem one_le_edgeIsoperimetric_polytopeGraph_zeroOneTriangle
    {inst : Fintype (zeroOneTriangle.extremePoints ℝ)} :
    1 ≤ @SimpleGraph.edgeIsoperimetric _ inst (polytopeGraph zeroOneTriangle) := by
  rw [@edgeIsoperimetric_polytopeGraph_zeroOneTriangle inst]; norm_num

/-- **Sharpness at `n = 0`**: the 0-dimensional `0/1`-cube has `1` vertex and
`edgeIsoperimetric = 0`, demonstrating why `MihailVaziraniConjecture` requires at least two
extreme points. -/
theorem edgeIsoperimetric_polytopeGraph_zeroOneCube_zero
    {inst : Fintype ((zeroOneCube 0).extremePoints ℝ)} :
    @SimpleGraph.edgeIsoperimetric _ inst (polytopeGraph (zeroOneCube 0)) = 0 := by
  rw [@SimpleGraph.Iso.edgeIsoperimetric_eq _ _ _ inst _ _ (polytopeGraphZeroOneCubeIso 0),
    PaperLib.SimpleGraph.edgeIsoperimetric_hypercubeGraph_zero]

/-- **Sharpness on a singleton `0/1`-polytope**: a 1-vertex `0/1`-polytope has no valid cut sets,
so its `edgeIsoperimetric` equals `0`. -/
theorem edgeIsoperimetric_polytopeGraph_singleton_zero {n : ℕ} (x : Fin n → Bool)
    [Fintype (({zeroOneVertex x} : Set (EuclideanSpace ℝ (Fin n))).extremePoints ℝ)] :
    (polytopeGraph ({zeroOneVertex x} : Set (EuclideanSpace ℝ (Fin n)))).edgeIsoperimetric =
      0 := by
  have hcard1 : Fintype.card
      (({zeroOneVertex x} : Set (EuclideanSpace ℝ (Fin n))).extremePoints ℝ) = 1 := by
    rw [← Nat.card_eq_fintype_card, extremePoints_singleton, Nat.card_coe_set_eq,
      Set.ncard_singleton]
  have hempty : {r : ℝ | ∃ A : Finset
      (({zeroOneVertex x} : Set (EuclideanSpace ℝ (Fin n))).extremePoints ℝ),
      0 < A.card ∧
      2 * A.card ≤ Fintype.card
        (({zeroOneVertex x} : Set (EuclideanSpace ℝ (Fin n))).extremePoints ℝ) ∧
      r = ((polytopeGraph ({zeroOneVertex x} :
          Set (EuclideanSpace ℝ (Fin n)))).toDigraph.outCutArcCount A : ℝ) / A.card} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by rw [hcard1] at h2; omega
  rw [SimpleGraph.edgeIsoperimetric_def, hempty, Real.sInf_empty]

/-- **Non-0/1 polytope negative witness**: the scaled segment `[0, 2] ⊂ EuclideanSpace ℝ (Fin 1)`
is a convex polytope that is not a `0/1`-polytope. -/
theorem not_isZeroOnePolytope_scaledSegment :
    IsPolytope (segment ℝ (0 : EuclideanSpace ℝ (Fin 1))
        ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2)) ∧
      ¬ IsZeroOnePolytope (segment ℝ (0 : EuclideanSpace ℝ (Fin 1))
        ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2)) := by
  refine ⟨isPolytope_segment _ _, fun hP ↦ ?_⟩
  have hmem := hP.subset_zeroOneCube (right_mem_segment ℝ (0 : EuclideanSpace ℝ (Fin 1))
    ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2))
  have h0 := (mem_zeroOneCube_iff.mp hmem 0).2
  change (2 : ℝ) ≤ 1 at h0; linarith

end Witnesses

end Convex
