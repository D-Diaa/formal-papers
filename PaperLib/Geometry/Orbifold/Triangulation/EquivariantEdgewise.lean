module

public import PaperLib.Geometry.Orbifold.Triangulation.EquivariantComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Perturbation

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.Geometry.Manifold.SmoothTriangulation.Edgewise
import TauCeti.Order.Chain

/-!
# Equivariant Edgewise Subdivision and Smooth Straightening

This module develops `G`-equivariant edgewise subdivision and smooth secant straightening for
lifted `G`-simplicial complexes over linear orthogonal orbifold charts:

1. **Cardinality-first and lifted linear orders**: given a complex `L₀`, construct a `LinearOrder`
   on `Face L₀` ordering faces by cardinality first (`faceCardLinearOrder`), and given any linearly
   ordered complex `L` over an orbifold chart `C`, lift its vertex order lexicographically to
   `LiftedVertex L C f` (`liftedVertexLinearOrder`) so that the `C.IsotropyGroup`-action preserves
   the order on every simplex of `liftedComplex L C f`.
2. **Combinatorial dimension bound**: edgewise subdivision preserves any face-cardinality bound
   `σ.card ≤ dim + 1` (`edgewiseSubdivision_card_le`).
3. **Equivariant edgewise subdivision and projection**: define the `C.IsotropyGroup`-action
   (`edgewiseSmulVertex`, `edgewiseRealizationSmul`) and base projection (`edgewiseProjVertex`,
   `edgewiseProj`) on the `p`-th edgewise subdivision `liftedEdgewiseSubdivision L C f p`, prove
   commutativity with `edgewiseSubdivisionRealizationMap`, and lift every base edgewise face to
   the lifted edgewise subdivision (`exists_liftedEdgewiseFace`).
4. **Equivariant secant maps and cutoff straightening**: show that `secantMap` and `lineMap`
   with a `G`-invariant cutoff `χ : ℝ^dim → [0, 1]` commute with the `C.IsotropyGroup`-action.
5. **Main equivariant straightening theorem**: produce a fine subdivision `p ≠ 0`, an equivariant
   injective `C^∞` star immersion `fl'` within `ε` of `liftedMap`, preserving exact pointwise
   stabilizers, agreeing with `liftedMap` where `χ = 0` and affine-linear where `χ = 1`, and
   descending to an injective stratified map `f'` on `|L.edgewiseSubdivision p|` with
   star-immersion lifts.

## Main definitions

* `PaperLib.Geometry.Orbifold.faceCardLinearOrder`: cardinality-first `LinearOrder` on `Face L₀`.
* `PaperLib.Geometry.Orbifold.liftedVertexLinearOrder`: order-lifting `LinearOrder` on
  `LiftedVertex L C f`.
* `PaperLib.Geometry.Orbifold.LiftedEdgewiseVertex`,
  `PaperLib.Geometry.Orbifold.liftedEdgewiseSubdivision`,
  `PaperLib.Geometry.Orbifold.liftedEdgewiseRealizationMap`: edgewise subdivision of
  `liftedComplex L C f` with respect to `liftedVertexLinearOrder`.
* `PaperLib.Geometry.Orbifold.edgewiseSmulVertex`,
  `PaperLib.Geometry.Orbifold.edgewiseRealizationSmul`,
  `PaperLib.Geometry.Orbifold.edgewiseProjVertex`,
  `PaperLib.Geometry.Orbifold.edgewiseProj`,
  `PaperLib.Geometry.Orbifold.equivariantLineMap`: `C.IsotropyGroup`-action, projection, and
  equivariant `lineMap` interpolation on the lifted edgewise subdivision.

## Main results

* `PaperLib.Geometry.Orbifold.edgewiseSubdivision_card_le`: edgewise subdivision preserves the
  face-cardinality bound `σ.card ≤ dim + 1`.
* `PaperLib.Geometry.Orbifold.exists_liftedEdgewiseFace`,
  `PaperLib.Geometry.Orbifold.edgewiseProj_surjective`,
  `PaperLib.Geometry.Orbifold.exists_smul_eq_of_edgewiseProj_eq`: face lifting, surjectivity, and
  orbit identification for `edgewiseProj`.
* `PaperLib.Geometry.Orbifold.secantMap_edgewiseRealizationSmul`: `G`-equivariance of `secantMap`.
* `PaperLib.Geometry.Orbifold.exists_equivariant_edgewise_straightening`: equivariant edgewise
  straightening preserving injectivity, `IsStarImmersion ∞`, exact pointwise stabilizers, and
  stratified star-immersion lifts on the quotient.

## References

* J. R. Munkres, *Elementary Differential Topology*, Annals of Math. Studies **54**, Princeton
  University Press, 1966, Chapter II, §§8–10.
* H. Edelsbrunner and D. R. Grayson, *Edgewise subdivision of a simplex*, Discrete Comput. Geom.
  **24** (2000), 707–719.
-/

public section

noncomputable section

open Filter Function Set Topology AbstractSimplicialComplex PreAbstractSimplicialComplex
  TauCeti.SetLike PaperLib.Geometry
open scoped ContDiff Manifold

namespace PaperLib.Geometry.Orbifold

/-! ### 1. Cardinality-First and Lifted Linear Orders -/

section LinearOrders

/-- Lexicographic linear order on `α` comparing `key : α → β` first and breaking ties by
`WellOrderingRel`. -/
@[instance_reducible]
private def linearOrderLexLift {α β : Type*} [LinearOrder β] (key : α → β) : LinearOrder α :=
  let _ : LinearOrder α := @linearOrderOfSTO α WellOrderingRel _ (Classical.decRel _)
  LinearOrder.lift' (fun a : α => toLex (key a, a))
    (fun _ _ h => (Prod.mk.inj (ofLex.congr_arg h)).2)

private theorem linearOrderLexLift_lt_of_key_lt {α β : Type*} [LinearOrder β] {key : α → β}
    {a b : α} (h : key a < key b) : @LT.lt α (linearOrderLexLift key).toLT a b := by
  let _ : LinearOrder α := @linearOrderOfSTO α WellOrderingRel _ (Classical.decRel _)
  exact Prod.Lex.left _ _ h

private theorem linearOrderLexLift_key_le {α β : Type*} [LinearOrder β] {key : α → β}
    {a b : α} (h : @LE.le α (linearOrderLexLift key).toLE a b) : key a ≤ key b := by
  let _ : LinearOrder α := @linearOrderOfSTO α WellOrderingRel _ (Classical.decRel _)
  change toLex (key a, a) ≤ toLex (key b, b) at h
  rcases h.lt_or_eq with hlt | heq
  · rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  · exact (Prod.mk.inj (ofLex.congr_arg heq)).1.le

private theorem linearOrderLexLift_le_iff_of_injOn {α β : Type*} [LinearOrder β] {key : α → β}
    {s : Set α} (hinj : Set.InjOn key s) {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    @LE.le α (linearOrderLexLift key).toLE a b ↔ key a ≤ key b := by
  refine ⟨linearOrderLexLift_key_le, fun h => ?_⟩
  rcases h.lt_or_eq with hlt | heq
  · exact (@le_of_lt α (linearOrderLexLift key).toPreorder _ _
      (linearOrderLexLift_lt_of_key_lt hlt))
  · rw [hinj ha hb heq]; exact @le_refl α (linearOrderLexLift key).toPreorder b

/-- A `LinearOrder` on `Face L₀` that orders simplices by cardinality first, so that on any face
of `L₀.barycentricSubdivision` the order coincides with inclusion/cardinality. -/
@[instance_reducible]
def faceCardLinearOrder {ι₀ : Type*} (L₀ : AbstractSimplicialComplex ι₀) :
    LinearOrder (Face L₀) :=
  linearOrderLexLift fun σ : Face L₀ => σ.1.card

/-- Strictly smaller cardinality implies strictly smaller in `faceCardLinearOrder L₀`. -/
theorem faceCardLinearOrder_lt_of_card_lt {ι₀ : Type*} (L₀ : AbstractSimplicialComplex ι₀)
    {σ τ : Face L₀} (h : σ.1.card < τ.1.card) :
    @LT.lt _ (faceCardLinearOrder L₀).toLT σ τ :=
  linearOrderLexLift_lt_of_key_lt h

/-- On any face of the barycentric subdivision of `L₀`, `faceCardLinearOrder L₀` coincides with the
cardinality order. -/
theorem faceCardLinearOrder_le_iff_card_le {ι₀ : Type*} (L₀ : AbstractSimplicialComplex ι₀)
    {ρ : Finset (Face L₀)}
    (hρ : ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L₀.toPreAbstractSimplicialComplex)
    {σ τ : Face L₀} (hσ : σ ∈ ρ) (hτ : τ ∈ ρ) :
    @LE.le _ (faceCardLinearOrder L₀).toLE σ τ ↔ σ.1.card ≤ τ.1.card := by
  refine linearOrderLexLift_le_iff_of_injOn (s := (ρ : Set (Face L₀))) ?_ hσ hτ
  intro a ha b hb hcard
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρ ha hb with hsub | hsub
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.ge)
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

variable {B : Type*} [TopologicalSpace B] {dim : ℕ}

/-- A `LinearOrder` on `LiftedVertex L C f` lifting `[LinearOrder ι]` lexicographically on the
base vertex coordinate `u.vertex`. -/
@[instance_reducible]
def liftedVertexLinearOrder {ι : Type*} [LinearOrder ι] (L : AbstractSimplicialComplex ι)
    (C : OrbifoldChart B dim) (f : L.Realization → B) :
    LinearOrder (LiftedVertex L C f) :=
  linearOrderLexLift fun u : LiftedVertex L C f => u.vertex

/-- Strictly smaller base vertex implies strictly smaller in `liftedVertexLinearOrder`. -/
theorem liftedVertexLinearOrder_lt_of_fst_lt {ι : Type*} [LinearOrder ι]
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim} {f : L.Realization → B}
    {u v : LiftedVertex L C f} (h : u.vertex < v.vertex) :
    @LT.lt _ (liftedVertexLinearOrder L C f).toLT u v :=
  linearOrderLexLift_lt_of_key_lt h

/-- `liftedVertexLinearOrder` is monotone with respect to projection to `u.vertex`. -/
theorem liftedVertexLinearOrder_fst_le {ι : Type*} [LinearOrder ι]
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim} {f : L.Realization → B}
    {u v : LiftedVertex L C f} (h : @LE.le _ (liftedVertexLinearOrder L C f).toLE u v) :
    u.vertex ≤ v.vertex :=
  linearOrderLexLift_key_le (key := fun w : LiftedVertex L C f => w.vertex) h

/-- On any face of `liftedComplex L C f`, `liftedVertexLinearOrder` coincides with the base vertex
order `u.vertex ≤ v.vertex`. -/
theorem liftedVertexLinearOrder_le_iff_of_mem_face {ι : Type*} [LinearOrder ι]
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim} {f : L.Realization → B}
    {s_l : Finset (LiftedVertex L C f)} (hs_l : s_l ∈ liftedComplex L C f)
    {u v : LiftedVertex L C f} (hu : u ∈ s_l) (hv : v ∈ s_l) :
    @LE.le _ (liftedVertexLinearOrder L C f).toLE u v ↔ u.vertex ≤ v.vertex :=
  linearOrderLexLift_le_iff_of_injOn (liftedComplex_fst_injOn hs_l) hu hv

/-- On any face of `liftedComplex L C f`, the `C.IsotropyGroup`-action preserves
`liftedVertexLinearOrder`. -/
theorem liftedVertexLinearOrder_smul_le_iff {ι : Type*} [LinearOrder ι]
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim} {f : L.Realization → B}
    {s_l : Finset (LiftedVertex L C f)} (hs_l : s_l ∈ liftedComplex L C f)
    {u v : LiftedVertex L C f} (hu : u ∈ s_l) (hv : v ∈ s_l) (k : C.IsotropyGroup) :
    @LE.le _ (liftedVertexLinearOrder L C f).toLE (k • u) (k • v) ↔
      @LE.le _ (liftedVertexLinearOrder L C f).toLE u v := by
  have hks := liftedComplex_smul_mem k hs_l
  have hku : k • u ∈ s_l.map ⟨(k • ·), MulAction.injective k⟩ := Finset.mem_map.mpr ⟨u, hu, rfl⟩
  have hkv : k • v ∈ s_l.map ⟨(k • ·), MulAction.injective k⟩ := Finset.mem_map.mpr ⟨v, hv, rfl⟩
  rw [liftedVertexLinearOrder_le_iff_of_mem_face hks hku hkv,
    liftedVertexLinearOrder_le_iff_of_mem_face hs_l hu hv,
    liftedVertex_smul_fst, liftedVertex_smul_fst]

end LinearOrders

/-! ### 2. Dimension Bound for Edgewise Subdivisions -/

section CardBound

/-- Edgewise subdivision preserves any upper bound `σ.card ≤ dim + 1` on face cardinalities. -/
theorem edgewiseSubdivision_card_le {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {p dim : ℕ}
    (hK : ∀ σ ∈ K, σ.card ≤ dim + 1) :
    ∀ ρ ∈ K.edgewiseSubdivision p, ρ.card ≤ dim + 1 := by
  intro ρ hρ
  have hne : ρ.Nonempty := (mem_edgewiseSubdivision_iff.mp hρ).1
  set σ : Finset ι := ρ.biUnion fun u => Finset.univ.image u.1
  have hσK : σ ∈ K := biUnion_image_mem_of_mem_edgewiseSubdivision hρ
  have hmemσ : ∀ u ∈ ρ, ∀ l, u.1 l ∈ σ := fun u hu l =>
    Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
  let r : ι → ℕ := fun v => (σ.filter (· < v)).card
  have hr_mono : ∀ {a b}, a ∈ σ → b ∈ σ → a ≤ b → r a ≤ r b := fun _ _ hab =>
    Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.trans_le hab)
  have hr_strict : ∀ {a b}, a ∈ σ → b ∈ σ → a < b → r a < r b := fun {a _} ha _ hab =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.monotone_filter_right _ fun _ _ h => h.trans hab, fun heq => by
        have : a ∈ σ.filter (· < a) := heq ▸ Finset.mem_filter.mpr ⟨ha, hab⟩
        exact (Finset.mem_filter.mp this).2.false⟩)
  have hr_lt : ∀ {a}, a ∈ σ → r a < σ.card := fun {a} ha =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq => by
        have : a ∈ σ.filter (· < a) := heq.symm ▸ ha
        exact (Finset.mem_filter.mp this).2.false⟩)
  let S : K.EdgewiseVertex p → ℕ := fun u => ∑ l : Fin p, r (u.1 l)
  have hS_strict : ∀ {u w}, u ∈ ρ → w ∈ ρ → u < w → S u < S w := fun {u w} hu hw huw => by
    have hle : ∀ l, r (u.1 l) ≤ r (w.1 l) := fun l =>
      hr_mono (hmemσ u hu l) (hmemσ w hw l) (huw.le l)
    have hne_fn : u.1 ≠ w.1 := fun h => huw.ne (Subtype.ext h)
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, u.1 l₀ ≠ w.1 l₀ := Function.ne_iff.mp hne_fn
    have hlt₀ : r (u.1 l₀) < r (w.1 l₀) :=
      hr_strict (hmemσ u hu l₀) (hmemσ w hw l₀) (lt_of_le_of_ne (huw.le l₀) hl₀)
    exact Finset.sum_lt_sum (fun l _ => hle l) ⟨l₀, Finset.mem_univ l₀, hlt₀⟩
  have hchain := (mem_edgewiseSubdivision_iff.mp hρ).2.2.1
  have hS_inj : Set.InjOn S (ρ : Set (K.EdgewiseVertex p)) := fun u hu w hw hSw => by
    rcases lt_or_eq_or_lt_of_mem_edgewiseSubdivision hρ hu hw with h | rfl | h
    · exact ((hS_strict hu hw h).ne hSw).elim
    · rfl
    · exact ((hS_strict hw hu h).ne hSw.symm).elim
  obtain ⟨u_min, hmin_mem, hmin⟩ :=
    hchain.exists_isLeast ρ.finite_toSet (Finset.coe_nonempty.mpr hne)
  obtain ⟨u_max, hmax_mem, hmax⟩ :=
    hchain.exists_isGreatest ρ.finite_toSet (Finset.coe_nonempty.mpr hne)
  have hS_mono : ∀ {u w}, u ∈ ρ → w ∈ ρ → u ≤ w → S u ≤ S w := fun hu hw h =>
    h.lt_or_eq.elim (fun hlt => (hS_strict hu hw hlt).le) (fun heq => heq ▸ le_rfl)
  have hsub : ρ.image S ⊆ Finset.Icc (S u_min) (S u_max) := fun k hk => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨hS_mono hmin_mem hu (hmin hu), hS_mono hu hmax_mem (hmax hu)⟩
  have hp_ne : p ≠ 0 := u_min.ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_ne
  have hcross_sum : ∑ l : Fin m, r (u_max.1 l.castSucc) ≤ ∑ l : Fin m, r (u_min.1 l.succ) :=
    Finset.sum_le_sum fun l _ => hr_mono (hmemσ u_max hmax_mem _) (hmemσ u_min hmin_mem _)
      (le_of_lt_of_mem_edgewiseSubdivision hρ hmax_mem hmin_mem (Fin.castSucc_lt_succ (i := l)))
  have hS_max_eq : S u_max = (∑ l : Fin m, r (u_max.1 l.castSucc)) + r (u_max.1 (Fin.last m)) :=
    Fin.sum_univ_castSucc fun l => r (u_max.1 l)
  have hS_min_eq : S u_min = r (u_min.1 0) + ∑ l : Fin m, r (u_min.1 l.succ) :=
    Fin.sum_univ_succ fun l => r (u_min.1 l)
  have hlast : r (u_max.1 (Fin.last m)) < σ.card := hr_lt (hmemσ u_max hmax_mem _)
  have hcard_le : ρ.card ≤ S u_max + 1 - S u_min := by
    calc ρ.card = (ρ.image S).card := (Finset.card_image_of_injOn hS_inj).symm
      _ ≤ (Finset.Icc (S u_min) (S u_max)).card := Finset.card_le_card hsub
      _ = S u_max + 1 - S u_min := Nat.card_Icc _ _
  have hσ_dim : σ.card ≤ dim + 1 := hK σ hσK
  omega

end CardBound

/-! ### 3. `G`-Action, Projection, and Face Lifting on the Lifted Edgewise Subdivision -/

section EquivariantEdgewiseAction

variable {B : Type*} [TopologicalSpace B] {dim : ℕ}
variable {ι : Type*} [LinearOrder ι]

/-- Vertices of the `p`-th edgewise subdivision of `liftedComplex L C f` with respect to
`liftedVertexLinearOrder L C f`. -/
abbrev LiftedEdgewiseVertex (L : AbstractSimplicialComplex ι) (C : OrbifoldChart B dim)
    (f : L.Realization → B) (p : ℕ) : Type _ :=
  @PreAbstractSimplicialComplex.EdgewiseVertex _ (liftedVertexLinearOrder L C f)
    (liftedComplex L C f).toPreAbstractSimplicialComplex p

/-- The `p`-th edgewise subdivision of `liftedComplex L C f` with respect to
`liftedVertexLinearOrder L C f`. -/
abbrev liftedEdgewiseSubdivision (L : AbstractSimplicialComplex ι) (C : OrbifoldChart B dim)
    (f : L.Realization → B) (p : ℕ) :
    AbstractSimplicialComplex (LiftedEdgewiseVertex L C f p) :=
  @PreAbstractSimplicialComplex.edgewiseSubdivision _ (liftedVertexLinearOrder L C f)
    (liftedComplex L C f).toPreAbstractSimplicialComplex p

/-- Canonical realization map from `|liftedEdgewiseSubdivision L C f p|` to
`|liftedComplex L C f|`. -/
abbrev liftedEdgewiseRealizationMap (L : AbstractSimplicialComplex ι) (C : OrbifoldChart B dim)
    (f : L.Realization → B) (p : ℕ) :
    (liftedEdgewiseSubdivision L C f p).Realization → (liftedComplex L C f).Realization :=
  @AbstractSimplicialComplex.edgewiseSubdivisionRealizationMap _ (liftedVertexLinearOrder L C f)
    (liftedComplex L C f) p

private lemma mapDomain_nonneg' {α β : Type*} (g : α → β) {x : α →₀ ℝ} (hx : ∀ a, 0 ≤ x a)
    (b : β) : 0 ≤ Finsupp.mapDomain g x b := by
  classical
  have h : Finsupp.mapDomain g x b = ∑ a ∈ x.support with g a = b, x a := by
    simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]
  rw [h]; exact Finset.sum_nonneg fun a _ => hx a

private lemma mapDomain_edgewisePoint {α β : Type*} {p : ℕ} (g : α → β) (u : Fin p → α) :
    Finsupp.mapDomain g (TauCeti.edgewisePoint u) = TauCeti.edgewisePoint (g ∘ u) := by
  classical
  ext b
  have hsum : Finsupp.mapDomain g (TauCeti.edgewisePoint u) b =
      ∑ a ∈ (TauCeti.edgewisePoint u).support with g a = b, TauCeti.edgewisePoint u a := by
    simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]
  rw [hsum, TauCeti.support_edgewisePoint, TauCeti.edgewisePoint_apply]
  simp_rw [TauCeti.edgewisePoint_apply, ← Finset.mul_sum, ← Nat.cast_sum]
  congr 2
  have hcard : ∑ a ∈ (Finset.univ.image u).filter (g · = b),
      (Finset.univ.filter fun l : Fin p => u l = a).card =
      (Finset.univ.filter fun l : Fin p => (g ∘ u) l = b).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext l
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and, Function.comp_apply]
      exact ⟨fun ⟨_, ⟨_, hgb⟩, hua⟩ => hua ▸ hgb, fun hgb => ⟨u l, ⟨⟨l, rfl⟩, hgb⟩, rfl⟩⟩
    · intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun l hl₁ hl₂ =>
        hne ((Finset.mem_filter.mp hl₁).2.symm.trans (Finset.mem_filter.mp hl₂).2)
  exact hcard

private def mkStandardSimplex {α : Type*} {σ : Finset α} (x : α →₀ ℝ)
    (hnn : ∀ a, 0 ≤ x a) (hsum : x.sum (fun _ r => r) = 1) (hsupp : x.support ⊆ σ) :
    StandardSimplex σ := by
  classical
  refine ⟨x, ?_⟩
  convert mem_standardSimplex_iff.mpr ⟨hnn, hsum, hsupp⟩ using 2
  ext z; simp

private lemma mkStandardSimplex_val {α : Type*} {σ : Finset α} (x : α →₀ ℝ)
    (hnn : ∀ a, 0 ≤ x a) (hsum : x.sum (fun _ r => r) = 1) (hsupp : x.support ⊆ σ) :
    (mkStandardSimplex x hnn hsum hsupp).1 = x := rfl

variable {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim} {f : L.Realization → B}
  {p : ℕ}

omit [LinearOrder ι] in
private lemma mem_liftedComplex_of_toPre {s : Finset (LiftedVertex L C f)}
    (hs : s ∈ (liftedComplex L C f).toPreAbstractSimplicialComplex) :
    s ∈ liftedComplex L C f := hs

omit [LinearOrder ι] in
private lemma toPre_of_mem_liftedComplex {s : Finset (LiftedVertex L C f)}
    (hs : s ∈ liftedComplex L C f) :
    s ∈ (liftedComplex L C f).toPreAbstractSimplicialComplex := hs

/-- Action of `C.IsotropyGroup` on `LiftedEdgewiseVertex L C f p`, acting entrywise on tuples. -/
def edgewiseSmulVertex (k : C.IsotropyGroup) (u : LiftedEdgewiseVertex L C f p) :
    LiftedEdgewiseVertex L C f p := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  refine ⟨fun l => k • u.1 l, fun l₁ l₂ hl => ?_, ?_⟩
  · have hu := mem_liftedComplex_of_toPre u.2.2
    exact (liftedVertexLinearOrder_smul_le_iff hu
      (by convert Finset.mem_image_of_mem u.1 (Finset.mem_univ l₁))
      (by convert Finset.mem_image_of_mem u.1 (Finset.mem_univ l₂)) k).mpr (u.2.1 hl)
  · refine toPre_of_mem_liftedComplex ?_
    have hmem := liftedComplex_smul_mem k (mem_liftedComplex_of_toPre u.2.2)
    convert hmem using 1
    ext w; simp [Finset.mem_image, Finset.mem_map]

@[simp]
theorem edgewiseSmulVertex_apply (k : C.IsotropyGroup) (u : LiftedEdgewiseVertex L C f p)
    (l : Fin p) : (edgewiseSmulVertex k u).1 l = k • u.1 l := by rfl

theorem edgewiseSmulVertex_injective (k : C.IsotropyGroup) :
    Function.Injective (edgewiseSmulVertex (L := L) (C := C) (f := f) (p := p) k) := by
  intro u v huv
  apply Subtype.ext; funext l
  exact MulAction.injective k (congrFun (congrArg Subtype.val huv) l)

theorem edgewiseSmulVertex_one (u : LiftedEdgewiseVertex L C f p) :
    edgewiseSmulVertex (1 : C.IsotropyGroup) u = u := by
  apply Subtype.ext; funext l; exact one_smul _ _

theorem edgewiseSmulVertex_mul (k₁ k₂ : C.IsotropyGroup) (u : LiftedEdgewiseVertex L C f p) :
    edgewiseSmulVertex (k₁ * k₂) u = edgewiseSmulVertex k₁ (edgewiseSmulVertex k₂ u) := by
  apply Subtype.ext; funext l; exact mul_smul _ _ _

/-- `liftedEdgewiseSubdivision L C f p` is invariant under `edgewiseSmulVertex k`. -/
theorem edgewiseSubdivision_smul_mem (k : C.IsotropyGroup)
    {ρ : Finset (LiftedEdgewiseVertex L C f p)} (hρ : ρ ∈ liftedEdgewiseSubdivision L C f p) :
    ρ.map ⟨edgewiseSmulVertex k, edgewiseSmulVertex_injective k⟩ ∈
      liftedEdgewiseSubdivision L C f p := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  rcases mem_edgewiseSubdivision_iff.mp hρ with ⟨hne, hbiU, -, hcross⟩
  have hbiU' : ρ.biUnion (fun u => Finset.univ.image u.1) ∈ liftedComplex L C f := by
    convert mem_liftedComplex_of_toPre hbiU
  have hmem : ∀ x ∈ ρ, ∀ l, x.1 l ∈ ρ.biUnion fun y => Finset.univ.image y.1 := fun x hx l =>
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
  refine mem_edgewiseSubdivision_iff.mpr ⟨hne.map, ?_, ?_, ?_⟩
  · refine toPre_of_mem_liftedComplex ?_
    have hsm := liftedComplex_smul_mem k hbiU'
    convert hsm using 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_image, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, l, hl⟩ => ⟨u.1 l, ⟨u, hu, l, rfl⟩, by simpa using hl⟩,
      fun ⟨_, ⟨u, hu, l, rfl⟩, hl⟩ => ⟨edgewiseSmulVertex k u, ⟨u, hu, rfl⟩, l, by simpa using hl⟩⟩
  · intro a ha b hb _
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    rcases le_or_le_of_mem_edgewiseSubdivision hρ hu hw with huw | hwu
    · exact Or.inl fun l =>
        (liftedVertexLinearOrder_smul_le_iff hbiU' (hmem u hu l) (hmem w hw l) k).mpr (huw l)
    · exact Or.inr fun l =>
        (liftedVertexLinearOrder_smul_le_iff hbiU' (hmem w hw l) (hmem u hu l) k).mpr (hwu l)
  · intro a ha b hb j j' hjj'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hb
    exact (liftedVertexLinearOrder_smul_le_iff hbiU' (hmem u hu j) (hmem w hw j') k).mpr
      (hcross u hu w hw j j' hjj')

/-- Induced `C.IsotropyGroup`-action on `|liftedEdgewiseSubdivision L C f p|`. -/
def edgewiseRealizationSmul (k : C.IsotropyGroup)
    (x : (liftedEdgewiseSubdivision L C f p).Realization) :
    (liftedEdgewiseSubdivision L C f p).Realization := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  let ρ := carrier (liftedEdgewiseSubdivision L C f p) x
  let kρ : Face (liftedEdgewiseSubdivision L C f p) :=
    ⟨ρ.1.map ⟨edgewiseSmulVertex k, edgewiseSmulVertex_injective k⟩,
      edgewiseSubdivision_smul_mem k ρ.2⟩
  refine (liftedEdgewiseSubdivision L C f p).faceInclusion kρ
    (mkStandardSimplex (Finsupp.mapDomain (edgewiseSmulVertex k) x.1)
      (mapDomain_nonneg' _ (Realization.nonneg _ x)) ?_ ?_)
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Realization.sum_eq_one _ x
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    exact Finset.mem_map.mpr ⟨w, (carrier_val _ x).symm ▸ hw, rfl⟩

@[simp]
theorem edgewiseRealizationSmul_val (k : C.IsotropyGroup)
    (x : (liftedEdgewiseSubdivision L C f p).Realization) :
    (edgewiseRealizationSmul k x : LiftedEdgewiseVertex L C f p →₀ ℝ) =
      Finsupp.mapDomain (edgewiseSmulVertex k) x.1 := by
  simp only [edgewiseRealizationSmul, faceInclusion_val, mkStandardSimplex_val]

@[simp]
theorem edgewiseRealizationSmul_vertex (k : C.IsotropyGroup)
    (u : LiftedEdgewiseVertex L C f p) :
    edgewiseRealizationSmul k ((liftedEdgewiseSubdivision L C f p).vertex u) =
      (liftedEdgewiseSubdivision L C f p).vertex (edgewiseSmulVertex k u) := by
  apply Subtype.ext
  rw [edgewiseRealizationSmul_val, vertex_val, vertex_val, Finsupp.mapDomain_single]

/-- `liftedEdgewiseRealizationMap` is `C.IsotropyGroup`-equivariant. -/
theorem edgewiseSubdivisionRealizationMap_smul (k : C.IsotropyGroup)
    (x : (liftedEdgewiseSubdivision L C f p).Realization) :
    liftedEdgewiseRealizationMap L C f p (edgewiseRealizationSmul k x) =
      liftedRealizationSmul k (liftedEdgewiseRealizationMap L C f p x) := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  apply Subtype.ext
  rw [edgewiseSubdivisionRealizationMap_val, edgewiseRealizationSmul_val,
    liftedRealizationSmul_val, edgewiseSubdivisionRealizationMap_val,
    Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  change (x.1.sum fun i a => a • TauCeti.edgewisePoint (edgewiseSmulVertex k i).1) =
    Finsupp.lmapDomain ℝ ℝ (k • ·) (x.1.sum fun i a => a • TauCeti.edgewisePoint i.1)
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun u _ => ?_
  rw [map_smul, Finsupp.lmapDomain_apply, mapDomain_edgewisePoint]
  rfl

/-- Vertex projection from `LiftedEdgewiseVertex L C f p` to `L.EdgewiseVertex p`. -/
def edgewiseProjVertex (u : LiftedEdgewiseVertex L C f p) : L.EdgewiseVertex p := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  refine ⟨fun l => (u.1 l).vertex, fun l₁ l₂ hl => liftedVertexLinearOrder_fst_le (u.2.1 hl), ?_⟩
  have hu : Finset.univ.image u.1 ∈ liftedComplex L C f := by
    convert mem_liftedComplex_of_toPre u.2.2
  have him := liftedComplex_image_fst_mem hu
  convert him using 1
  rw [Finset.image_image]; rfl

@[simp]
theorem edgewiseProjVertex_apply (u : LiftedEdgewiseVertex L C f p) (l : Fin p) :
    (edgewiseProjVertex u).1 l = (u.1 l).vertex := by rfl

@[simp]
theorem edgewiseProjVertex_smul (k : C.IsotropyGroup) (u : LiftedEdgewiseVertex L C f p) :
    edgewiseProjVertex (edgewiseSmulVertex k u) = edgewiseProjVertex u := by
  apply Subtype.ext; funext l; rfl

/-- Projecting a face of `liftedEdgewiseSubdivision L C f p` yields a face of
`L.edgewiseSubdivision p`, and `edgewiseProjVertex` is injective on every face. -/
theorem edgewiseProj_mem [DecidableEq (L.EdgewiseVertex p)]
    {ρ : Finset (LiftedEdgewiseVertex L C f p)} (hρ : ρ ∈ liftedEdgewiseSubdivision L C f p) :
    ρ.image edgewiseProjVertex ∈ L.edgewiseSubdivision p ∧
      Set.InjOn edgewiseProjVertex (ρ : Set (LiftedEdgewiseVertex L C f p)) := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  rcases mem_edgewiseSubdivision_iff.mp hρ with ⟨hne, hbiU, -, hcross⟩
  have hbiU' : ρ.biUnion (fun u => Finset.univ.image u.1) ∈ liftedComplex L C f := by
    convert mem_liftedComplex_of_toPre hbiU
  have hmem : ∀ u ∈ ρ, ∀ l, u.1 l ∈ ρ.biUnion fun y => Finset.univ.image y.1 := fun u hu l =>
    Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
  refine ⟨mem_edgewiseSubdivision_iff.mpr ⟨hne.image _, ?_, ?_, ?_⟩, ?_⟩
  · change (ρ.image edgewiseProjVertex).biUnion (fun u => Finset.univ.image u.1) ∈ L
    have him := liftedComplex_image_fst_mem hbiU'
    convert him using 1
    ext v; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, l, hl⟩ => ⟨u.1 l, ⟨u, hu, l, rfl⟩, by simpa using hl⟩,
      fun ⟨_, ⟨u, hu, l, rfl⟩, hl⟩ => ⟨edgewiseProjVertex u, ⟨u, hu, rfl⟩, l, by simpa using hl⟩⟩
  · intro a ha b hb _
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    rcases le_or_le_of_mem_edgewiseSubdivision hρ hu hw with huw | hwu
    · exact Or.inl fun l => liftedVertexLinearOrder_fst_le (huw l)
    · exact Or.inr fun l => liftedVertexLinearOrder_fst_le (hwu l)
  · intro a ha b hb j j' hjj'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
    exact liftedVertexLinearOrder_fst_le (hcross u hu w hw j j' hjj')
  · intro u hu w hw hproj
    apply Subtype.ext; funext l
    exact liftedComplex_fst_injOn hbiU' (Finset.mem_coe.mpr (hmem u hu l))
      (Finset.mem_coe.mpr (hmem w hw l)) (congrFun (congrArg Subtype.val hproj) l)

/-- Projection `|liftedEdgewiseSubdivision L C f p| → |L.edgewiseSubdivision p|`. -/
def edgewiseProj (x : (liftedEdgewiseSubdivision L C f p).Realization) :
    (L.edgewiseSubdivision p).Realization := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  let ρ := carrier (liftedEdgewiseSubdivision L C f p) x
  let ρbase : Face (L.edgewiseSubdivision p) :=
    ⟨ρ.1.image edgewiseProjVertex, (edgewiseProj_mem ρ.2).1⟩
  refine (L.edgewiseSubdivision p).faceInclusion ρbase
    (mkStandardSimplex (Finsupp.mapDomain edgewiseProjVertex x.1)
      (mapDomain_nonneg' _ (Realization.nonneg _ x)) ?_ ?_)
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Realization.sum_eq_one _ x
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
    exact Finset.mem_image_of_mem _ ((carrier_val _ x).symm ▸ hw)

@[simp]
theorem edgewiseProj_val (x : (liftedEdgewiseSubdivision L C f p).Realization) :
    (edgewiseProj x : L.EdgewiseVertex p →₀ ℝ) = Finsupp.mapDomain edgewiseProjVertex x.1 := by
  simp only [edgewiseProj, faceInclusion_val, mkStandardSimplex_val]

/-- `edgewiseProj` is continuous. -/
theorem edgewiseProj_continuous :
    Continuous (edgewiseProj (L := L) (C := C) (f := f) (p := p)) := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  refine continuous_iff_faceInclusion.mpr fun ρ => ?_
  let ρbase : Face (L.edgewiseSubdivision p) :=
    ⟨ρ.1.image edgewiseProjVertex, (edgewiseProj_mem ρ.2).1⟩
  have hcomp : edgewiseProj ∘ (liftedEdgewiseSubdivision L C f p).faceInclusion ρ =
      (L.edgewiseSubdivision p).faceInclusion ρbase ∘ (fun x : StandardSimplex ρ.1 =>
        mkStandardSimplex (Finsupp.mapDomain edgewiseProjVertex x.1)
          (mapDomain_nonneg' _ (fun u => x.nonneg u))
          (by
            rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
            exact x.sum_eq_one)
          (fun u hu => by
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
            exact Finset.mem_image_of_mem _ (StandardSimplex.support_subset x hw))) :=
    funext fun x => Subtype.ext (by simp only [Function.comp_apply, edgewiseProj_val,
      faceInclusion_val, mkStandardSimplex_val])
  rw [hcomp]
  refine ((L.edgewiseSubdivision p).continuous_faceInclusion ρbase).comp
    (continuous_induced_rng.mpr (continuous_pi fun v => ?_))
  have hval : (fun x : StandardSimplex ρ.1 => (Finsupp.mapDomain edgewiseProjVertex x.1) v) =
      fun x : StandardSimplex ρ.1 => ∑ u ∈ ρ.1.filter (fun u => edgewiseProjVertex u = v), x.1 u :=
    funext fun x => by
      have hsum : Finsupp.mapDomain edgewiseProjVertex x.1 v =
          ∑ u ∈ x.1.support with edgewiseProjVertex u = v, x.1 u := by
        simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]
      rw [hsum]
      refine Finset.sum_subset (Finset.filter_subset_filter _ (StandardSimplex.support_subset x))
        fun u hu1 hu2 => Finsupp.notMem_support_iff.mp fun hs =>
          hu2 (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp hu1).2⟩)
  change Continuous (fun x : StandardSimplex ρ.1 => (Finsupp.mapDomain edgewiseProjVertex x.1) v)
  rw [hval]
  exact continuous_finsetSum _ fun u _ => (continuous_apply u).comp continuous_induced_dom

/-- `edgewiseProj` is invariant under `edgewiseRealizationSmul`. -/
@[simp]
theorem edgewiseProj_smul (k : C.IsotropyGroup)
    (x : (liftedEdgewiseSubdivision L C f p).Realization) :
    edgewiseProj (edgewiseRealizationSmul k x) = edgewiseProj x := by
  apply Subtype.ext
  rw [edgewiseProj_val, edgewiseRealizationSmul_val, edgewiseProj_val, ← Finsupp.mapDomain_comp]
  rfl

/-- `edgewiseProj` commutes with the canonical edgewise realization maps and `liftedProj`. -/
theorem edgewiseSubdivisionRealizationMap_comp_edgewiseProj
    (x : (liftedEdgewiseSubdivision L C f p).Realization) :
    L.edgewiseSubdivisionRealizationMap p (edgewiseProj x) =
      liftedProj L C f (liftedEdgewiseRealizationMap L C f p x) := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  apply Subtype.ext
  rw [edgewiseSubdivisionRealizationMap_val, edgewiseProj_val, liftedProj_val,
    edgewiseSubdivisionRealizationMap_val, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  change (x.1.sum fun i a => a • TauCeti.edgewisePoint (edgewiseProjVertex i).1) =
    Finsupp.lmapDomain ℝ ℝ (fun u : LiftedVertex L C f => u.vertex)
      (x.1.sum fun i a => a • TauCeti.edgewisePoint i.1)
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun u _ => ?_
  rw [map_smul, Finsupp.lmapDomain_apply, mapDomain_edgewisePoint]
  rfl

/-- Every face of `L.edgewiseSubdivision p` lifts bijectively along `edgewiseProjVertex` to a face
of `liftedEdgewiseSubdivision L C f p`. -/
theorem exists_liftedEdgewiseFace [DecidableEq (L.EdgewiseVertex p)]
    (hStrat : HasStratifiedLifts L C f) (ρ : Face (L.edgewiseSubdivision p)) :
    ∃ (ρl : Face (liftedEdgewiseSubdivision L C f p)),
      ρl.1.image edgewiseProjVertex = ρ.1 ∧
      Set.InjOn edgewiseProjVertex (ρl.1 : Set (LiftedEdgewiseVertex L C f p)) := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  let σ : Face L := ⟨ρ.1.biUnion fun u => Finset.univ.image u.1,
    biUnion_image_mem_of_mem_edgewiseSubdivision ρ.2⟩
  obtain ⟨g, hg_proj, hg_imm, -⟩ := hStrat σ
  obtain ⟨s_l, hs_l, hs_l_mem⟩ :=
    exists_liftedFace_of_continuous_lift σ g (continuous_induced_rng.mpr hg_imm.continuous) hg_proj
  let liftV : σ.1 → LiftedVertex L C f := fun v =>
    ⟨v.1, g (stdSimplexVertex σ.1 v), by rw [hg_proj, faceInclusion_stdSimplexVertex]⟩
  have hliftV_mem : ∀ v : σ.1, liftV v ∈ s_l := fun v => (hs_l_mem _).mpr ⟨v, rfl⟩
  have hliftV_le : ∀ v w : σ.1,
      @LE.le _ (liftedVertexLinearOrder L C f).toLE (liftV v) (liftV w) ↔ v.1 ≤ w.1 := fun v w =>
    liftedVertexLinearOrder_le_iff_of_mem_face hs_l (hliftV_mem v) (hliftV_mem w)
  have hmemσ : ∀ u ∈ ρ.1, ∀ l, u.1 l ∈ σ.1 := fun u hu l =>
    Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩
  let liftU : ρ.1 → LiftedEdgewiseVertex L C f p := fun u =>
    ⟨fun l => liftV ⟨u.1.1 l, hmemσ u.1 u.2 l⟩,
     fun l₁ l₂ hl => (hliftV_le _ _).mpr (u.1.2.1 hl), by
       refine toPre_of_mem_liftedComplex ?_
       have hmem : Finset.univ.image (fun l => liftV ⟨u.1.1 l, hmemσ u.1 u.2 l⟩) ∈
           liftedComplex L C f :=
         ((liftedComplex L C f).isRelLowerSet_faces hs_l).2
           (Finset.image_subset_iff.mpr fun l _ => hliftV_mem _)
           ((Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero u.1.ne_zero⟩⟩).image _)
       convert hmem⟩
  have hproj_liftU : ∀ u : ρ.1, edgewiseProjVertex (liftU u) = u.1 := fun u =>
    Subtype.ext (funext fun _ => rfl)
  have hliftU_inj : Function.Injective liftU := fun u v huv => Subtype.ext
    ((hproj_liftU u).symm.trans ((congrArg edgewiseProjVertex huv).trans (hproj_liftU v)))
  let ρl : Finset (LiftedEdgewiseVertex L C f p) := ρ.1.attach.map ⟨liftU, hliftU_inj⟩
  have hρl_mem : ρl ∈ liftedEdgewiseSubdivision L C f p := by
    rcases mem_edgewiseSubdivision_iff.mp ρ.2 with ⟨⟨u₀, hu₀⟩, -, -, hcross⟩
    refine mem_edgewiseSubdivision_iff.mpr ⟨⟨liftU ⟨u₀, hu₀⟩,
      Finset.mem_map.mpr ⟨⟨u₀, hu₀⟩, Finset.mem_attach _ _, rfl⟩⟩, ?_, ?_, ?_⟩
    · refine toPre_of_mem_liftedComplex ?_
      have hsub : ρl.biUnion (fun u => Finset.univ.image u.1) ⊆ s_l := fun w hw => by
        obtain ⟨a, ha, ha_im⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp ha_im
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha
        exact hliftV_mem _
      have hne_biU : (ρl.biUnion fun u => Finset.univ.image u.1).Nonempty :=
        ⟨liftV ⟨u₀.1 ⟨0, Nat.pos_of_ne_zero u₀.ne_zero⟩, hmemσ u₀ hu₀ _⟩,
          Finset.mem_biUnion.mpr ⟨liftU ⟨u₀, hu₀⟩,
            Finset.mem_map.mpr ⟨⟨u₀, hu₀⟩, Finset.mem_attach _ _, rfl⟩,
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
      have hmem : (ρl.biUnion fun u => Finset.univ.image u.1) ∈ liftedComplex L C f :=
        ((liftedComplex L C f).isRelLowerSet_faces hs_l).2 hsub hne_biU
      convert hmem
    · intro a ha b hb _
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      rcases le_or_le_of_mem_edgewiseSubdivision ρ.2 u.2 w.2 with h | h
      · exact Or.inl fun l => (hliftV_le _ _).mpr (h l)
      · exact Or.inr fun l => (hliftV_le _ _).mpr (h l)
    · intro a ha b hb j j' hjj'
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hb
      exact (hliftV_le _ _).mpr (hcross u.1 u.2 w.1 w.2 j j' hjj')
  refine ⟨⟨ρl, hρl_mem⟩, ?_, (edgewiseProj_mem hρl_mem).2⟩
  ext u
  simp only [ρl, Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, ⟨v, rfl⟩, hv⟩ => hv ▸ (hproj_liftU v).symm ▸ v.2,
    fun hu => ⟨liftU ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, hproj_liftU ⟨u, hu⟩⟩⟩

/-- Coordinate-relabeling lift `StandardSimplex ρ → StandardSimplex ρl` induced by a bijective
face lift `ρl` of `ρ` along `edgewiseProjVertex`. -/
private def liftedFaceSimplexMap [DecidableEq (L.EdgewiseVertex p)]
    {ρ : Finset (L.EdgewiseVertex p)} {ρl : Finset (LiftedEdgewiseVertex L C f p)}
    (himg : ρl.image edgewiseProjVertex = ρ)
    (hinj : Set.InjOn edgewiseProjVertex (ρl : Set (LiftedEdgewiseVertex L C f p)))
    (x : StandardSimplex ρ) : StandardSimplex ρl := by
  classical
  let z : LiftedEdgewiseVertex L C f p →₀ ℝ :=
    Finsupp.onFinset ρl (fun w => if w ∈ ρl then x.1 (edgewiseProjVertex w) else 0)
      (fun w hw => by by_contra h; simp [h] at hw)
  have hz_supp : z.support ⊆ ρl := Finsupp.support_onFinset_subset
  refine mkStandardSimplex z (fun w => by
    simp only [z, Finsupp.onFinset_apply]; split_ifs
    · exact x.nonneg _
    · exact le_rfl) ?_ hz_supp
  rw [Finsupp.sum_of_support_subset z hz_supp _ (fun _ _ => rfl)]
  set x1 : L.EdgewiseVertex p →₀ ℝ := x.1
  have hsum_eq : ∑ w ∈ ρl, z w = ∑ u ∈ ρ, x1 u := by
    rw [← himg, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun w hw => by simp [z, hw, x1]
  rw [hsum_eq]
  have hx1 := x.sum_eq_one
  rw [Finsupp.sum_of_support_subset x.1 (StandardSimplex.support_subset x) _
    (fun _ _ => rfl)] at hx1
  exact hx1

private lemma liftedFaceSimplexMap_apply_mem [DecidableEq (L.EdgewiseVertex p)]
    {ρ : Finset (L.EdgewiseVertex p)} {ρl : Finset (LiftedEdgewiseVertex L C f p)}
    (himg : ρl.image edgewiseProjVertex = ρ)
    (hinj : Set.InjOn edgewiseProjVertex (ρl : Set (LiftedEdgewiseVertex L C f p)))
    (x : StandardSimplex ρ) {w : LiftedEdgewiseVertex L C f p} (hw : w ∈ ρl) :
    (liftedFaceSimplexMap himg hinj x).1 w = x.1 (edgewiseProjVertex w) := by
  classical
  simp only [liftedFaceSimplexMap, mkStandardSimplex_val, Finsupp.onFinset_apply, hw, ↓reduceIte]

private lemma liftedFaceSimplexMap_apply_not_mem [DecidableEq (L.EdgewiseVertex p)]
    {ρ : Finset (L.EdgewiseVertex p)} {ρl : Finset (LiftedEdgewiseVertex L C f p)}
    (himg : ρl.image edgewiseProjVertex = ρ)
    (hinj : Set.InjOn edgewiseProjVertex (ρl : Set (LiftedEdgewiseVertex L C f p)))
    (x : StandardSimplex ρ) {w : LiftedEdgewiseVertex L C f p} (hw : w ∉ ρl) :
    (liftedFaceSimplexMap himg hinj x).1 w = 0 := by
  classical
  simp only [liftedFaceSimplexMap, mkStandardSimplex_val, Finsupp.onFinset_apply, hw, ↓reduceIte]

private lemma mapDomain_liftedFaceSimplexMap [DecidableEq (L.EdgewiseVertex p)]
    {ρ : Finset (L.EdgewiseVertex p)} {ρl : Finset (LiftedEdgewiseVertex L C f p)}
    (himg : ρl.image edgewiseProjVertex = ρ)
    (hinj : Set.InjOn edgewiseProjVertex (ρl : Set (LiftedEdgewiseVertex L C f p)))
    (x : StandardSimplex ρ) :
    Finsupp.mapDomain edgewiseProjVertex (liftedFaceSimplexMap himg hinj x).1 = x.1 := by
  classical
  ext u
  have hsum : Finsupp.mapDomain edgewiseProjVertex (liftedFaceSimplexMap himg hinj x).1 u =
      ∑ w ∈ (liftedFaceSimplexMap himg hinj x).1.support with edgewiseProjVertex w = u,
        (liftedFaceSimplexMap himg hinj x).1 w := by
    simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]
  rw [hsum]
  by_cases hu : u ∈ ρ
  · obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp (himg.symm ▸ hu)
    by_cases hxu : x.1 u = 0
    · rw [hxu]
      refine Finset.sum_eq_zero fun w' hw' => ?_
      have hw'f := Finset.mem_filter.mp hw'
      rw [liftedFaceSimplexMap_apply_mem himg hinj x (StandardSimplex.support_subset _ hw'f.1),
        hw'f.2, hxu]
    · have hw_supp : w ∈ (liftedFaceSimplexMap himg hinj x).1.support := by
        rw [Finsupp.mem_support_iff, liftedFaceSimplexMap_apply_mem himg hinj x hw, hwu]; exact hxu
      rw [Finset.sum_eq_single_of_mem w (Finset.mem_filter.mpr ⟨hw_supp, hwu⟩)]
      · rw [liftedFaceSimplexMap_apply_mem himg hinj x hw, hwu]
      · intro w' hw' hne
        have hw'f := Finset.mem_filter.mp hw'
        exact absurd (hinj (StandardSimplex.support_subset _ hw'f.1) hw (hw'f.2.trans hwu.symm)) hne
  · rw [Finsupp.notMem_support_iff.mp (fun hs => hu (StandardSimplex.support_subset x hs))]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwf := Finset.mem_filter.mp hw
    have hwρl := StandardSimplex.support_subset _ hwf.1
    exact absurd (himg ▸ Finset.mem_image.mpr ⟨w, hwρl, hwf.2⟩) hu

private lemma liftedFaceSimplexMap_lineMap [DecidableEq (L.EdgewiseVertex p)]
    {ρ : Finset (L.EdgewiseVertex p)} {ρl : Finset (LiftedEdgewiseVertex L C f p)}
    (himg : ρl.image edgewiseProjVertex = ρ)
    (hinj : Set.InjOn edgewiseProjVertex (ρl : Set (LiftedEdgewiseVertex L C f p)))
    (b x : StandardSimplex ρ) (t : unitInterval) :
    liftedFaceSimplexMap himg hinj (StandardSimplex.lineMap b x t) =
      StandardSimplex.lineMap (liftedFaceSimplexMap himg hinj b)
        (liftedFaceSimplexMap himg hinj x) t := by
  apply Subtype.ext; ext w
  by_cases hw : w ∈ ρl
  · simp only [liftedFaceSimplexMap_apply_mem himg hinj _ hw, StandardSimplex.coe_lineMap,
      AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  · simp only [liftedFaceSimplexMap_apply_not_mem himg hinj _ hw, StandardSimplex.coe_lineMap,
      AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      mul_zero, add_zero]

private lemma edgewiseProj_liftedFaceSimplexMap [DecidableEq (L.EdgewiseVertex p)]
    {ρ : Face (L.edgewiseSubdivision p)} {ρl : Face (liftedEdgewiseSubdivision L C f p)}
    (himg : ρl.1.image edgewiseProjVertex = ρ.1)
    (hinj : Set.InjOn edgewiseProjVertex (ρl.1 : Set (LiftedEdgewiseVertex L C f p)))
    (x : StandardSimplex ρ.1) :
    edgewiseProj ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl
      (liftedFaceSimplexMap himg hinj x)) = (L.edgewiseSubdivision p).faceInclusion ρ x := by
  apply Subtype.ext
  rw [edgewiseProj_val, faceInclusion_val, faceInclusion_val, mapDomain_liftedFaceSimplexMap]

/-- `edgewiseProj` is surjective whenever `L` has stratified lifts over `C`. -/
theorem edgewiseProj_surjective (hStrat : HasStratifiedLifts L C f) :
    Function.Surjective (edgewiseProj (L := L) (C := C) (f := f) (p := p)) := by
  intro y
  let ρ := carrier (L.edgewiseSubdivision p) y
  obtain ⟨ρl, himg, hinj⟩ := exists_liftedEdgewiseFace hStrat ρ
  let y' : StandardSimplex ρ.1 := ⟨y.1, mem_convexHull_carrier _ y⟩
  refine ⟨(liftedEdgewiseSubdivision L C f p).faceInclusion ρl
    (liftedFaceSimplexMap himg hinj y'), ?_⟩
  rw [edgewiseProj_liftedFaceSimplexMap]
  exact Subtype.ext (faceInclusion_val _ _ _)

private lemma exists_smul_eq_of_proj_eq' {C : OrbifoldChart B dim} {x y : C.chartSet}
    (h : C.proj x = C.proj y) : ∃ g : C.IsotropyGroup, g • x = y := by
  have hmk : (Quotient.mk'' x : Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet)) =
      Quotient.mk'' y := C.quotientHomeomorph.injective (Subtype.ext h)
  obtain ⟨g, hg⟩ := Quotient.exact' hmk.symm
  exact ⟨g, hg⟩

/-- Two points of `|liftedEdgewiseSubdivision L C f p|` with the same `edgewiseProj` image lie in
the same `C.IsotropyGroup`-orbit. -/
theorem exists_smul_eq_of_edgewiseProj_eq
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    (hStrat : HasStratifiedLifts L C f) (hTop : HasTopVertexIsotropy L C f)
    (hf_inj : Function.Injective f)
    {x₁ x₂ : (liftedEdgewiseSubdivision L C f p).Realization}
    (hproj : edgewiseProj x₁ = edgewiseProj x₂) :
    ∃ k : C.IsotropyGroup, x₁ = edgewiseRealizationSmul k x₂ := by
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  have hlproj : liftedProj L C f (liftedEdgewiseRealizationMap L C f p x₁) =
      liftedProj L C f (liftedEdgewiseRealizationMap L C f p x₂) := by
    rw [← edgewiseSubdivisionRealizationMap_comp_edgewiseProj,
      ← edgewiseSubdivisionRealizationMap_comp_edgewiseProj, hproj]
  have hCproj : C.proj (liftedMapChart (liftedEdgewiseRealizationMap L C f p x₂)) =
      C.proj (liftedMapChart (liftedEdgewiseRealizationMap L C f p x₁)) := by
    rw [liftedMapChart_proj, liftedMapChart_proj, hlproj]
  obtain ⟨k, hk⟩ := exists_smul_eq_of_proj_eq' hCproj
  refine ⟨k, edgewiseSubdivisionRealizationMap_injective
    (liftedMap_injective ρ_act hρ_act hStrat hf_inj ?_)⟩
  change liftedMap L C f (liftedEdgewiseRealizationMap L C f p x₁) =
    liftedMap L C f (liftedEdgewiseRealizationMap L C f p (edgewiseRealizationSmul k x₂))
  rw [edgewiseSubdivisionRealizationMap_smul, liftedMap_eq_val, liftedMap_eq_val,
    liftedMapChart_smul ρ_act hρ_act hStrat hTop, hk]

end EquivariantEdgewiseAction

/-! ### 4. `G`-Equivariance of `secantMap` and Cutoff Straightening -/

section SecantEquivariance

variable {B : Type*} [TopologicalSpace B] {dim : ℕ}
variable {ι : Type*} [LinearOrder ι]
variable {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim} {f : L.Realization → B}
  {p : ℕ}

/-- The secant map of any `G`-equivariant map `F : |liftedComplex L C f| → ℝ^dim` on
`liftedEdgewiseSubdivision L C f p` is `G`-equivariant. -/
theorem secantMap_edgewiseRealizationSmul
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    {F : (liftedComplex L C f).Realization → EuclideanSpace ℝ (Fin dim)}
    (hF : ∀ k x, F (liftedRealizationSmul k x) = ρ_act k (F x))
    (k : C.IsotropyGroup) (x : (liftedEdgewiseSubdivision L C f p).Realization) :
    (liftedEdgewiseSubdivision L C f p).secantMap
        (F ∘ liftedEdgewiseRealizationMap L C f p) (edgewiseRealizationSmul k x) =
      ρ_act k ((liftedEdgewiseSubdivision L C f p).secantMap
        (F ∘ liftedEdgewiseRealizationMap L C f p) x) := by
  rw [secantMap_apply, secantMap_apply, edgewiseRealizationSmul_val,
    Finsupp.sum_mapDomain_index
      (h := fun v t => t • (F ∘ liftedEdgewiseRealizationMap L C f p)
        ((liftedEdgewiseSubdivision L C f p).vertex v))
      (fun _ => zero_smul ℝ _) (fun _ _ _ => add_smul _ _ _),
    Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Function.comp_apply, map_smul]
  rw [← edgewiseRealizationSmul_vertex, edgewiseSubdivisionRealizationMap_smul, hF]

/-- The `lineMap` interpolation between `liftedMap ∘ π` and its secant map on
`liftedEdgewiseSubdivision L C f p` using a cutoff `χ : ℝ^dim → ℝ`. -/
def equivariantLineMap (L : AbstractSimplicialComplex ι) (C : OrbifoldChart B dim)
    (f : L.Realization → B) (p : ℕ) (χ : EuclideanSpace ℝ (Fin dim) → ℝ)
    (x : (liftedEdgewiseSubdivision L C f p).Realization) : EuclideanSpace ℝ (Fin dim) :=
  AffineMap.lineMap
    (liftedMap L C f (liftedEdgewiseRealizationMap L C f p x))
    ((liftedEdgewiseSubdivision L C f p).secantMap
      (liftedMap L C f ∘ liftedEdgewiseRealizationMap L C f p) x)
    (χ (liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)))

/-- `equivariantLineMap` is `C.IsotropyGroup`-equivariant whenever `χ` is `G`-invariant. -/
theorem equivariantLineMap_smul
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    (hStrat : HasStratifiedLifts L C f) (hTop : HasTopVertexIsotropy L C f)
    {χ : EuclideanSpace ℝ (Fin dim) → ℝ} (hχ_inv : ∀ g z, χ (ρ_act g z) = χ z)
    (k : C.IsotropyGroup) (x : (liftedEdgewiseSubdivision L C f p).Realization) :
    equivariantLineMap L C f p χ (edgewiseRealizationSmul k x) =
      ρ_act k (equivariantLineMap L C f p χ x) := by
  simp only [equivariantLineMap, AffineMap.lineMap_apply_module']
  rw [edgewiseSubdivisionRealizationMap_smul,
    liftedMap_smul ρ_act hρ_act hStrat hTop,
    secantMap_edgewiseRealizationSmul ρ_act (liftedMap_smul ρ_act hρ_act hStrat hTop),
    hχ_inv, map_add, map_smul, map_sub]

end SecantEquivariance

/-! ### 5. Main Equivariant Edgewise Straightening Theorem -/

section MainStraightening

variable {B : Type*} [TopologicalSpace B] {dim : ℕ}

private lemma support_liftedEdgewiseRealizationMap_faceInclusion {ι : Type*} [LinearOrder ι]
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim} {f : L.Realization → B}
    {p : ℕ} (ρl : Face (liftedEdgewiseSubdivision L C f p))
    (x y : StandardSimplex ρl.1) (hx : ∀ u ∈ ρl.1, 0 < x.1 u) (hy : ∀ u ∈ ρl.1, 0 < y.1 u) :
    (liftedEdgewiseRealizationMap L C f p
      ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl x)).1.support =
    (liftedEdgewiseRealizationMap L C f p
      ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl y)).1.support := by
  classical
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  have hsupp : ∀ (z : StandardSimplex ρl.1), (∀ u ∈ ρl.1, 0 < z.1 u) →
      ∀ v, v ∈ (liftedEdgewiseRealizationMap L C f p
        ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl z)).1.support ↔
        ∃ u ∈ ρl.1, ∃ l : Fin p, u.1 l = v := fun z hz v => by
    have hsupp_z : z.1.support = ρl.1 :=
      Finset.Subset.antisymm (StandardSimplex.support_subset z) fun u hu =>
        Finsupp.mem_support_iff.mpr (hz u hu).ne'
    rw [edgewiseSubdivisionRealizationMap_val, faceInclusion_val, Finsupp.linearCombination_apply,
      Finsupp.mem_support_iff, Finsupp.sum, Finset.sum_apply', hsupp_z]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    have hnn : ∀ u ∈ ρl.1, 0 ≤ z.1 u * TauCeti.edgewisePoint u.1 v := fun u hu =>
      mul_nonneg (hz u hu).le (by rw [TauCeti.edgewisePoint_apply]; positivity)
    constructor
    · intro hne
      have hnot : ¬ ∀ u ∈ ρl.1, z.1 u * TauCeti.edgewisePoint u.1 v = 0 :=
        fun h => hne (Finset.sum_eq_zero h)
      push Not at hnot
      obtain ⟨u, hu, huv⟩ := hnot
      have hv_supp : v ∈ (TauCeti.edgewisePoint u.1).support :=
        Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul huv)
      rw [TauCeti.support_edgewisePoint] at hv_supp
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hv_supp
      exact ⟨u, hu, l, rfl⟩
    · rintro ⟨u, hu, l, rfl⟩ hzero
      have hterm : z.1 u * TauCeti.edgewisePoint u.1 (u.1 l) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero u hu
      have hv_supp : u.1 l ∈ (TauCeti.edgewisePoint u.1).support := by
        rw [TauCeti.support_edgewisePoint]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
      exact mul_ne_zero (hz u hu).ne' (Finsupp.mem_support_iff.mp hv_supp) hterm
  ext v; rw [hsupp x hx v, hsupp y hy v]

private lemma liftedMapChart_stab_eq_of_support_eq' {ι : Type*}
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {f : L.Realization → B} (hStrat : HasStratifiedLifts L C f) (hTop : HasTopVertexIsotropy L C f)
    {x y : (liftedComplex L C f).Realization} (hsupp : x.1.support = y.1.support)
    (h : C.IsotropyGroup) :
    h • liftedMapChart x = liftedMapChart x ↔ h • liftedMapChart y = liftedMapChart y := by
  classical
  let s_l := carrier (liftedComplex L C f) x
  obtain ⟨σ, g, hσ, -, -, hstab, hg_eq⟩ :=
    exists_stratifiedLift_of_liftedFace ρ_act hρ_act hStrat hTop s_l
  have hmk : ∀ (z : (liftedComplex L C f).Realization), z.1.support = s_l.1 →
      ∃ (xz : StandardSimplex s_l.1) (yz : StandardSimplex σ.1),
        (liftedComplex L C f).faceInclusion s_l xz = z ∧
        yz.1 = Finsupp.mapDomain (fun u : LiftedVertex L C f => u.vertex) xz.1 ∧
        ∀ v ∈ σ.1, 0 < yz.1 v := fun z hz => by
    let xz : StandardSimplex s_l.1 := ⟨z.1, hz ▸ by
      simpa only [carrier_val] using mem_convexHull_carrier _ z⟩
    let yz : StandardSimplex σ.1 :=
      ⟨Finsupp.mapDomain (fun u : LiftedVertex L C f => u.vertex) xz.1, by
        rw [Finset.coe_image, mem_standardSimplex_iff]
        refine ⟨mapDomain_nonneg' _ (fun u => xz.nonneg u), ?_, ?_⟩
        · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]; exact xz.sum_eq_one
        · intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
          rw [hσ]; exact Finset.mem_image_of_mem _ (StandardSimplex.support_subset xz hu)⟩
    refine ⟨xz, yz, Subtype.ext (faceInclusion_val _ _ _), rfl, fun v hv => ?_⟩
    rw [hσ] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hu_supp : u ∈ z.1.support := hz.symm ▸ hu
    have hpos : 0 < z.1 u :=
      lt_of_le_of_ne (Realization.nonneg _ z u) (Ne.symm (Finsupp.mem_support_iff.mp hu_supp))
    have hsum : yz.1 u.vertex = ∑ w ∈ z.1.support with w.vertex = u.vertex, z.1 w := by
      change Finsupp.mapDomain (fun w : LiftedVertex L C f => w.vertex) z.1 u.vertex = _
      simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]
    rw [hsum]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun w _ => Realization.nonneg _ z w)
      (Finset.mem_filter.mpr ⟨hu_supp, rfl⟩))
  obtain ⟨xx, yx, hxx, hyx, hyx_int⟩ := hmk x (carrier_val _ x).symm
  obtain ⟨xy, yy, hxy, hyy, hyy_int⟩ := hmk y (hsupp.symm.trans (carrier_val _ x).symm)
  rw [← hxx, ← hxy, hg_eq xx yx hyx, hg_eq xy yy hyy]
  exact hstab yx yy hyx_int hyy_int h

/-- **Main `G`-Equivariant Edgewise Straightening Theorem**.

Given a finite linearly ordered complex `L`, a linear orthogonal orbifold chart `C` with action
`ρ_act`, an injective map `f : |L| → B` with `HasStratifiedLifts`, `HasTopVertexIsotropy`, and
`IsStarImmersion ∞ (liftedMap L C f)`, a `G`-invariant smooth cutoff `χ : ℝ^dim → [0, 1]`, and
`ε > 0`, there exists `p ≠ 0` such that the `lineMap` secant interpolation `fl'` on
`liftedEdgewiseSubdivision L C f p` stays inside `C.chartSet`, is an injective `C^∞` star
immersion within `ε` of `liftedMap`, is `G`-equivariant, preserves exact pointwise stabilizers,
agrees with `liftedMap` where `χ = 0`, is affine-linear where `χ = 1`, and descends to an
injective continuous map `f'` on `|L.edgewiseSubdivision p|` with stratified star-immersion
lifts. -/
theorem exists_equivariant_edgewise_straightening {ι : Type*} [Finite ι] [LinearOrder ι]
    (L : AbstractSimplicialComplex ι) (C : OrbifoldChart B dim)
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    (f : L.Realization → B) (hf_inj : Function.Injective f)
    (hStrat : HasStratifiedLifts L C f) (hTop : HasTopVertexIsotropy L C f)
    (hStar : TauCeti.IsStarImmersion ∞ (liftedMap L C f))
    (χ : EuclideanSpace ℝ (Fin dim) → ℝ) (hχ_diff : ContDiff ℝ ∞ χ)
    (hχ_inv : ∀ g z, χ (ρ_act g z) = χ z) (hχ_01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ)
      (fl' : (liftedEdgewiseSubdivision L C f p).Realization → EuclideanSpace ℝ (Fin dim))
      (f' : (L.edgewiseSubdivision p).Realization → B),
      p ≠ 0 ∧
      (fl' = equivariantLineMap L C f p χ) ∧
      (∀ x, fl' x ∈ C.chartSet) ∧
      TauCeti.IsStarImmersion ∞ fl' ∧
      Function.Injective fl' ∧
      Continuous fl' ∧
      (∀ k x, fl' (edgewiseRealizationSmul k x) = ρ_act k (fl' x)) ∧
      (∀ x, ‖fl' x - liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)‖ < ε) ∧
      (∀ x g, ρ_act g (fl' x) = fl' x ↔
        ρ_act g (liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)) =
          liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)) ∧
      (∀ x, χ (liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)) = 0 →
        fl' x = liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)) ∧
      (∀ x, χ (liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)) = 1 →
        fl' x = (liftedEdgewiseSubdivision L C f p).secantMap
          (liftedMap L C f ∘ liftedEdgewiseRealizationMap L C f p) x) ∧
      (∀ (ρ : Face (liftedEdgewiseSubdivision L C f p)),
        (∀ x : StandardSimplex ρ.1,
          χ (liftedMap L C f (liftedEdgewiseRealizationMap L C f p
            ((liftedEdgewiseSubdivision L C f p).faceInclusion ρ x))) = 1) →
        ∀ x : StandardSimplex ρ.1,
          fl' ((liftedEdgewiseSubdivision L C f p).faceInclusion ρ x) =
            ∑ a : ρ.1, x.1 a • fl' ((liftedEdgewiseSubdivision L C f p).vertex a.1)) ∧
      (∀ (x : (liftedEdgewiseSubdivision L C f p).Realization) (hx : fl' x ∈ C.chartSet),
        C.proj ⟨fl' x, hx⟩ = f' (edgewiseProj x)) ∧
      Continuous f' ∧
      Function.Injective f' ∧
      HasStratifiedLifts (L.edgewiseSubdivision p) C f' ∧
      (∀ y : (L.edgewiseSubdivision p).Realization,
        (∀ x, edgewiseProj x = y →
          χ (liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)) = 0) →
        f' y = f (L.edgewiseSubdivisionRealizationMap p y)) ∧
      (∀ (ρ₁ ρ₂ : Face (L.edgewiseSubdivision p))
        (g₁ : StandardSimplex ρ₁.1 → C.chartSet) (g₂ : StandardSimplex ρ₂.1 → C.chartSet),
        Continuous g₁ → Continuous g₂ →
        (∀ z, C.proj (g₁ z) = f' ((L.edgewiseSubdivision p).faceInclusion ρ₁ z)) →
        (∀ z, C.proj (g₂ z) = f' ((L.edgewiseSubdivision p).faceInclusion ρ₂ z)) →
        ∀ (b x : StandardSimplex ρ₁.1) (b' y : StandardSimplex ρ₂.1)
          (u : EuclideanSpace ℝ (Fin dim)),
          (b : L.EdgewiseVertex p →₀ ℝ) = b' → g₁ b = g₂ b' →
          HasDerivWithinAt
            (Set.IccExtend zero_le_one (Subtype.val ∘ g₁ ∘ StandardSimplex.lineMap b x))
            u (Set.Icc 0 1) 0 →
          HasDerivWithinAt
            (Set.IccExtend zero_le_one (Subtype.val ∘ g₂ ∘ StandardSimplex.lineMap b' y))
            u (Set.Icc 0 1) 0 →
          (x : L.EdgewiseVertex p →₀ ℝ) = y ∧ g₁ x = g₂ y) := by
  let _ : Finite (LiftedVertex L C f) := liftedVertex_finite hStrat
  let _ : Fintype (LiftedVertex L C f) := Fintype.ofFinite _
  let _ : LinearOrder (LiftedVertex L C f) := liftedVertexLinearOrder L C f
  have hF_cont : Continuous (liftedMap L C f) := liftedMap_continuous ρ_act hρ_act hStrat hTop
  have hF_inj : Function.Injective (liftedMap L C f) :=
    liftedMap_injective ρ_act hρ_act hStrat hf_inj
  -- Uniform margin `ε₀ > 0` so that the `ε₀`-neighborhood of `range (liftedMap L C f)` stays in
  -- `C.chartSet`.
  have hcompact : IsCompact (Set.range (liftedMap L C f)) := isCompact_range hF_cont
  have hsub_open : Set.range (liftedMap L C f) ⊆ C.chartSet := by
    rintro _ ⟨x, rfl⟩; exact liftedMap_mem x
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ :=
    hcompact.exists_thickening_subset_open C.isOpen_chartSet hsub_open
  let δ : ℝ := min ε ε₀
  have hδ_pos : 0 < δ := lt_min hε hε₀_pos
  -- Smoothness of `φ := χ ∘ liftedMap L C f` on every closed simplex of `liftedComplex L C f`.
  have hφ_smooth : ∀ σ : Face (liftedComplex L C f), ∃ Φ : (σ.1 → ℝ) → ℝ,
      (∀ x : StandardSimplex σ.1,
        Φ (fun a => x.1 a) = χ (liftedMap L C f ((liftedComplex L C f).faceInclusion σ x))) ∧
      ContDiffOn ℝ ∞ Φ (Set.range fun t : Convexity.StdSimplex ℝ σ.1 => ⇑t.weights) := fun σ => by
    obtain ⟨F, hFg, hFc, -⟩ := TauCeti.isSimplexImmersion_iff.mp (hStar.isSimplexImmersion σ)
    exact ⟨χ ∘ F, fun x => by simp [hFg],
      hχ_diff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp hFc)⟩
  -- Combine TauCeti's perturbation theorem, secant value approximation, and `p ≥ 1`.
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hev_star := hStar.eventually_isStarImmersion_and_injective_lineMap_secantMap
    (φ := χ ∘ liftedMap L C f) h1le hF_inj h1le hφ_smooth
  have hev_close := hF_cont.eventually_norm_secantMap_sub_lt_edgewiseSubdivision
    (Set.toFinite (liftedComplex L C f).faces) hδ_pos
  have hev_pos : ∀ᶠ p : ℕ in atTop, p ≠ 0 :=
    (eventually_ge_atTop 1).mono fun p hp => by omega
  obtain ⟨p, hp, ⟨hfl'_star_min, hfl'_inj⟩, hsec_close⟩ :=
    (hev_pos.and (hev_star.and hev_close)).exists
  have hfl'_star : TauCeti.IsStarImmersion ∞ (equivariantLineMap L C f p χ) := by
    simp only [min_self] at hfl'_star_min
    exact hfl'_star_min
  let fl' := equivariantLineMap L C f p χ
  -- Distance bound `< δ` and membership in `C.chartSet`.
  have hfl'_dist_δ : ∀ x, ‖fl' x - liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)‖ < δ :=
    fun x => by
      have hsub : fl' x - liftedMap L C f (liftedEdgewiseRealizationMap L C f p x) =
          χ (liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)) •
            ((liftedEdgewiseSubdivision L C f p).secantMap
              (liftedMap L C f ∘ liftedEdgewiseRealizationMap L C f p) x -
              liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)) := by
        simp only [fl', equivariantLineMap, AffineMap.lineMap_apply_module', add_sub_cancel_right]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_01 _).1]
      calc χ _ * ‖_‖ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right (hχ_01 _).2 (norm_nonneg _)
        _ = ‖_‖ := one_mul _
        _ < δ := hsec_close x
  have hfl'_mem : ∀ x, fl' x ∈ C.chartSet := fun x => hε₀_sub (Metric.mem_thickening_iff.mpr
    ⟨liftedMap L C f (liftedEdgewiseRealizationMap L C f p x), ⟨_, rfl⟩, by
      rw [dist_eq_norm]; exact (hfl'_dist_δ x).trans_le (min_le_right _ _)⟩)
  have hfl'_dist : ∀ x, ‖fl' x - liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)‖ < ε :=
    fun x => (hfl'_dist_δ x).trans_le (min_le_left _ _)
  have hfl'_cont : Continuous fl' := continuous_iff_faceInclusion.mpr fun ρ =>
    (hfl'_star.isSimplexImmersion ρ).continuous
  have hfl'_smul : ∀ k x, fl' (edgewiseRealizationSmul k x) = ρ_act k (fl' x) :=
    equivariantLineMap_smul ρ_act hρ_act hStrat hTop hχ_inv
  have hfl'_stab : ∀ x g, ρ_act g (fl' x) = fl' x ↔
      ρ_act g (liftedMap L C f (liftedEdgewiseRealizationMap L C f p x)) =
        liftedMap L C f (liftedEdgewiseRealizationMap L C f p x) := fun x g => by
    constructor
    · intro hfix
      have hx : edgewiseRealizationSmul g x = x := hfl'_inj ((hfl'_smul g x).trans hfix)
      rw [← liftedMap_smul ρ_act hρ_act hStrat hTop, ← edgewiseSubdivisionRealizationMap_smul, hx]
    · intro hfix
      have hπ : liftedRealizationSmul g (liftedEdgewiseRealizationMap L C f p x) =
          liftedEdgewiseRealizationMap L C f p x :=
        hF_inj ((liftedMap_smul ρ_act hρ_act hStrat hTop g _).trans hfix)
      rw [← edgewiseSubdivisionRealizationMap_smul] at hπ
      have hx : edgewiseRealizationSmul g x = x := edgewiseSubdivisionRealizationMap_injective hπ
      rw [← hfl'_smul, hx]
  -- Define descended map `f'` on `|L.edgewiseSubdivision p|`.
  have hproj_surj : Function.Surjective (edgewiseProj (L := L) (C := C) (f := f) (p := p)) :=
    edgewiseProj_surjective hStrat
  let f' : (L.edgewiseSubdivision p).Realization → B :=
    fun y => C.proj ⟨fl' (hproj_surj y).choose, hfl'_mem _⟩
  have hf'_desc : ∀ (x : (liftedEdgewiseSubdivision L C f p).Realization)
      (hx : fl' x ∈ C.chartSet), C.proj ⟨fl' x, hx⟩ = f' (edgewiseProj x) := fun x hx => by
    have hch : edgewiseProj (hproj_surj (edgewiseProj x)).choose = edgewiseProj x :=
      (hproj_surj (edgewiseProj x)).choose_spec
    obtain ⟨k, hk⟩ :=
      exists_smul_eq_of_edgewiseProj_eq ρ_act hρ_act hStrat hTop hf_inj hch.symm
    have hpt : (⟨fl' x, hx⟩ : C.chartSet) =
        k • ⟨fl' (hproj_surj (edgewiseProj x)).choose, hfl'_mem _⟩ :=
      Subtype.ext (by
        let c : C.chartSet := ⟨fl' (hproj_surj (edgewiseProj x)).choose, hfl'_mem _⟩
        change fl' x = (k • c).1
        exact (congrArg fl' hk).trans ((hfl'_smul k _).trans (hρ_act k c).symm))
    rw [hpt, C.proj_smul]
  -- Helper: canonical stratified lift of a face `ρ` of `L.edgewiseSubdivision p` via a lifted face.
  have hlift_face : ∀ (ρ : Face (L.edgewiseSubdivision p)),
      ∃ (ρl : Face (liftedEdgewiseSubdivision L C f p))
        (himg : ρl.1.image edgewiseProjVertex = ρ.1)
        (hinj : Set.InjOn edgewiseProjVertex (ρl.1 : Set (LiftedEdgewiseVertex L C f p))),
        let g₀ : StandardSimplex ρ.1 → C.chartSet := fun z =>
          ⟨fl' ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl
            (liftedFaceSimplexMap himg hinj z)), hfl'_mem _⟩
        (∀ z, C.proj (g₀ z) = f' ((L.edgewiseSubdivision p).faceInclusion ρ z)) ∧
        TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g₀) ∧
        (∀ x y : StandardSimplex ρ.1, (∀ v ∈ ρ.1, 0 < x.1 v) → (∀ v ∈ ρ.1, 0 < y.1 v) →
          ∀ h : C.IsotropyGroup, h • g₀ x = g₀ x ↔ h • g₀ y = g₀ y) := fun ρ => by
    obtain ⟨ρl, himg, hinj⟩ := exists_liftedEdgewiseFace hStrat ρ
    refine ⟨ρl, himg, hinj, ?_, ?_, ?_⟩
    · intro z
      rw [hf'_desc, edgewiseProj_liftedFaceSimplexMap]
    · have hcomp : Subtype.val ∘ (fun z : StandardSimplex ρ.1 =>
          (⟨fl' ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl
            (liftedFaceSimplexMap himg hinj z)), hfl'_mem _⟩ : C.chartSet)) =
          (fl' ∘ (liftedEdgewiseSubdivision L C f p).faceInclusion ρl) ∘
            liftedFaceSimplexMap himg hinj := rfl
      rw [hcomp]
      let Llin : (ρ.1 → ℝ) →ₗ[ℝ] (ρl.1 → ℝ) :=
        { toFun := fun v w => v ⟨edgewiseProjVertex w.1, himg ▸ Finset.mem_image_of_mem _ w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine (hfl'_star.isSimplexImmersion ρl).comp_linear Llin (fun z => funext fun w => ?_)
        (fun v _ hv => funext fun u => ?_)
      · simp only [Llin, LinearMap.coe_mk, AddHom.coe_mk,
          liftedFaceSimplexMap_apply_mem himg hinj z w.2]
      · have huw : u.1 ∈ ρl.1.image edgewiseProjVertex := himg.symm ▸ u.2
        obtain ⟨w, hw, hwu⟩ := Finset.mem_image.mp huw
        have hvw := congrFun hv ⟨w, hw⟩
        have hequ : (⟨edgewiseProjVertex w, himg ▸ Finset.mem_image_of_mem _ hw⟩ : ρ.1) = u :=
          Subtype.ext hwu
        simpa only [Llin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hequ] using hvw
    · intro x y hx hy h
      have hpos_lift : ∀ z : StandardSimplex ρ.1, (∀ v ∈ ρ.1, 0 < z.1 v) →
          ∀ w ∈ ρl.1, 0 < (liftedFaceSimplexMap himg hinj z).1 w := fun z hz w hw => by
        rw [liftedFaceSimplexMap_apply_mem himg hinj z hw]
        exact hz _ (himg ▸ Finset.mem_image_of_mem _ hw)
      have hsupp_eq := support_liftedEdgewiseRealizationMap_faceInclusion ρl
        (liftedFaceSimplexMap himg hinj x) (liftedFaceSimplexMap himg hinj y)
        (hpos_lift x hx) (hpos_lift y hy)
      have hiff_fix : ∀ z : (liftedEdgewiseSubdivision L C f p).Realization,
          h • (⟨fl' z, hfl'_mem z⟩ : C.chartSet) = ⟨fl' z, hfl'_mem z⟩ ↔
          h • liftedMapChart (liftedEdgewiseRealizationMap L C f p z) =
            liftedMapChart (liftedEdgewiseRealizationMap L C f p z) := fun z => by
        rw [Subtype.ext_iff, Subtype.ext_iff, hρ_act, hρ_act, ← liftedMap_eq_val]
        exact hfl'_stab z h
      rw [hiff_fix, hiff_fix]
      exact liftedMapChart_stab_eq_of_support_eq' ρ_act hρ_act hStrat hTop hsupp_eq h
  have hf'_cont : Continuous f' := continuous_iff_faceInclusion.mpr fun ρ => by
    obtain ⟨ρl, himg, hinj, hproj, himm, -⟩ := hlift_face ρ
    have hcomp : f' ∘ (L.edgewiseSubdivision p).faceInclusion ρ =
        C.proj ∘ (fun z : StandardSimplex ρ.1 =>
          ⟨fl' ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl
            (liftedFaceSimplexMap himg hinj z)), hfl'_mem _⟩) := funext fun z => (hproj z).symm
    rw [hcomp]
    exact C.proj.continuous.comp (continuous_induced_rng.mpr himm.continuous)
  have hf'_inj : Function.Injective f' := fun y₁ y₂ hy => by
    obtain ⟨x₁, rfl⟩ := hproj_surj y₁
    obtain ⟨x₂, rfl⟩ := hproj_surj y₂
    have hCproj : C.proj ⟨fl' x₁, hfl'_mem x₁⟩ = C.proj ⟨fl' x₂, hfl'_mem x₂⟩ := by
      rw [hf'_desc, hf'_desc, hy]
    obtain ⟨k, hk⟩ := exists_smul_eq_of_proj_eq' hCproj
    have hfx : fl' (edgewiseRealizationSmul k x₁) = fl' x₂ := by
      rw [hfl'_smul]
      exact (hρ_act k ⟨fl' x₁, hfl'_mem x₁⟩).symm.trans (congrArg Subtype.val hk)
    rw [← edgewiseProj_smul k x₁, hfl'_inj hfx]
  have hf'_strat : HasStratifiedLifts (L.edgewiseSubdivision p) C f' := fun ρ => by
    obtain ⟨ρl, himg, hinj, hproj, himm, hstab⟩ := hlift_face ρ
    exact ⟨_, hproj, himm, hstab⟩
  -- Assemble all conclusions.
  refine ⟨p, fl', f', hp, rfl, hfl'_mem, hfl'_star, hfl'_inj, hfl'_cont, hfl'_smul, hfl'_dist,
    hfl'_stab, ?_, ?_, ?_, hf'_desc, hf'_cont, hf'_inj, hf'_strat, ?_, ?_⟩
  · intro x h0
    simp only [fl', equivariantLineMap, h0, AffineMap.lineMap_apply_zero]
  · intro x h1
    simp only [fl', equivariantLineMap, h1, AffineMap.lineMap_apply_one]
  · intro ρ hχ1 x
    have hx1 : fl' ((liftedEdgewiseSubdivision L C f p).faceInclusion ρ x) =
        (liftedEdgewiseSubdivision L C f p).secantMap
          (liftedMap L C f ∘ liftedEdgewiseRealizationMap L C f p)
          ((liftedEdgewiseSubdivision L C f p).faceInclusion ρ x) := by
      simp only [fl', equivariantLineMap, hχ1 x, AffineMap.lineMap_apply_one]
    rw [hx1, secantMap_faceInclusion]
    refine Finset.sum_congr rfl fun a _ => congrArg (x.1 a • ·) ?_
    have ha1 := hχ1 (stdSimplexVertex ρ.1 a)
    rw [faceInclusion_stdSimplexVertex] at ha1
    simp only [fl', equivariantLineMap, ha1, AffineMap.lineMap_apply_one, secantMap_vertex,
      Function.comp_apply]
  · intro y hχ0
    obtain ⟨x, rfl⟩ := hproj_surj y
    have hx0 : fl' x = liftedMap L C f (liftedEdgewiseRealizationMap L C f p x) := by
      simp only [fl', equivariantLineMap, hχ0 x rfl, AffineMap.lineMap_apply_zero]
    rw [← hf'_desc x (hfl'_mem x),
      show (⟨fl' x, hfl'_mem x⟩ : C.chartSet) =
        liftedMapChart (liftedEdgewiseRealizationMap L C f p x) from
          Subtype.ext (hx0.trans (liftedMap_eq_val _)),
      liftedMapChart_proj, ← edgewiseSubdivisionRealizationMap_comp_edgewiseProj]
  · -- Star-immersion lifts property on `L.edgewiseSubdivision p`.
    intro ρ₁ ρ₂ g₁ g₂ hg₁c hg₂c hg₁ hg₂ b x b' y u _ hgb hdu₁ hdu₂
    obtain ⟨ρl₁, himg₁, hinj₁, hproj₁, himm₁, hstab₁⟩ := hlift_face ρ₁
    obtain ⟨ρl₂, himg₂, hinj₂, hproj₂, himm₂, hstab₂⟩ := hlift_face ρ₂
    obtain ⟨k₁, hk₁⟩ := exists_smul_eq_lift ρ_act hρ_act
      (continuous_induced_rng.mpr himm₁.continuous) hg₁c hproj₁ hg₁ hstab₁
    obtain ⟨k₂, hk₂⟩ := exists_smul_eq_lift ρ_act hρ_act
      (continuous_induced_rng.mpr himm₂.continuous) hg₂c hproj₂ hg₂ hstab₂
    -- Push `ρl₁, ρl₂` along `k₁, k₂` so `g₁, g₂` become `fl' ∘ faceInclusion` directly.
    let pushFace : ∀ (ρ : Face (L.edgewiseSubdivision p))
        (ρl : Face (liftedEdgewiseSubdivision L C f p))
        (himg : ρl.1.image edgewiseProjVertex = ρ.1)
        (hinj : Set.InjOn edgewiseProjVertex (ρl.1 : Set (LiftedEdgewiseVertex L C f p)))
        (k : C.IsotropyGroup),
        ∃ (ρl' : Face (liftedEdgewiseSubdivision L C f p))
          (himg' : ρl'.1.image edgewiseProjVertex = ρ.1)
          (hinj' : Set.InjOn edgewiseProjVertex (ρl'.1 : Set (LiftedEdgewiseVertex L C f p))),
          ∀ z : StandardSimplex ρ.1,
            (liftedEdgewiseSubdivision L C f p).faceInclusion ρl'
              (liftedFaceSimplexMap himg' hinj' z) =
            edgewiseRealizationSmul k ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl
              (liftedFaceSimplexMap himg hinj z)) := fun ρ ρl himg hinj k => by
      let ρl' : Face (liftedEdgewiseSubdivision L C f p) :=
        ⟨ρl.1.map ⟨edgewiseSmulVertex k, edgewiseSmulVertex_injective k⟩,
          edgewiseSubdivision_smul_mem k ρl.2⟩
      have himg' : ρl'.1.image edgewiseProjVertex = ρ.1 := by
        rw [← himg]; ext v
        simp only [ρl', Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hv⟩ => ⟨w, hw, by simpa using hv⟩,
          fun ⟨w, hw, hv⟩ => ⟨edgewiseSmulVertex k w, ⟨w, hw, rfl⟩, by simpa using hv⟩⟩
      refine ⟨ρl', himg', (edgewiseProj_mem ρl'.2).2, fun z => Subtype.ext ?_⟩
      classical
      rw [faceInclusion_val, edgewiseRealizationSmul_val, faceInclusion_val]
      ext w
      by_cases hw : w ∈ ρl'.1
      · obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_map.mp hw
        rw [liftedFaceSimplexMap_apply_mem himg' (edgewiseProj_mem ρl'.2).2 z hw]
        simp only [Function.Embedding.coeFn_mk]
        rw [edgewiseProjVertex_smul,
          Finsupp.mapDomain_apply_of_injective (edgewiseSmulVertex_injective k),
          liftedFaceSimplexMap_apply_mem himg hinj z hw₀]
      · rw [liftedFaceSimplexMap_apply_not_mem himg' (edgewiseProj_mem ρl'.2).2 z hw]
        symm
        refine Finsupp.notMem_support_iff.mp fun hsupp => hw ?_
        obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hsupp)
        exact Finset.mem_map.mpr ⟨w₀, StandardSimplex.support_subset _ hw₀, rfl⟩
    obtain ⟨ρl₁', himg₁', hinj₁', hpush₁⟩ := pushFace ρ₁ ρl₁ himg₁ hinj₁ k₁
    obtain ⟨ρl₂', himg₂', hinj₂', hpush₂⟩ := pushFace ρ₂ ρl₂ himg₂ hinj₂ k₂
    let e₁ := liftedFaceSimplexMap himg₁' hinj₁'
    let e₂ := liftedFaceSimplexMap himg₂' hinj₂'
    have hg₁_eq : ∀ z, (g₁ z).1 =
        fl' ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl₁' (e₁ z)) :=
      fun z => by rw [hk₁, hρ_act, ← hfl'_smul, ← hpush₁ z]
    have hg₂_eq : ∀ z, (g₂ z).1 =
        fl' ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl₂' (e₂ z)) :=
      fun z => by rw [hk₂, hρ_act, ← hfl'_smul, ← hpush₂ z]
    have hbe : (e₁ b : LiftedEdgewiseVertex L C f p →₀ ℝ) = e₂ b' := by
      have hfeq : fl' ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl₁' (e₁ b)) =
          fl' ((liftedEdgewiseSubdivision L C f p).faceInclusion ρl₂' (e₂ b')) := by
        rw [← hg₁_eq, ← hg₂_eq, hgb]
      exact by simpa only [faceInclusion_val] using congrArg Subtype.val (hfl'_inj hfeq)
    have hdu₁' : HasDerivWithinAt
        (Set.IccExtend zero_le_one (fl' ∘ (liftedEdgewiseSubdivision L C f p).faceInclusion ρl₁' ∘
          StandardSimplex.lineMap (e₁ b) (e₁ x))) u (Set.Icc 0 1) 0 := by
      have hfn : (fl' ∘ (liftedEdgewiseSubdivision L C f p).faceInclusion ρl₁' ∘
          StandardSimplex.lineMap (e₁ b) (e₁ x)) =
          (Subtype.val ∘ g₁ ∘ StandardSimplex.lineMap b x) :=
        funext fun t => by
          simp only [Function.comp_apply, hg₁_eq, e₁, liftedFaceSimplexMap_lineMap]
      rwa [hfn]
    have hdu₂' : HasDerivWithinAt
        (Set.IccExtend zero_le_one (fl' ∘ (liftedEdgewiseSubdivision L C f p).faceInclusion ρl₂' ∘
          StandardSimplex.lineMap (e₂ b') (e₂ y))) u (Set.Icc 0 1) 0 := by
      have hfn : (fl' ∘ (liftedEdgewiseSubdivision L C f p).faceInclusion ρl₂' ∘
          StandardSimplex.lineMap (e₂ b') (e₂ y)) =
          (Subtype.val ∘ g₂ ∘ StandardSimplex.lineMap b' y) :=
        funext fun t => by
          simp only [Function.comp_apply, hg₂_eq, e₂, liftedFaceSimplexMap_lineMap]
      rwa [hfn]
    have hxe : (e₁ x : LiftedEdgewiseVertex L C f p →₀ ℝ) = e₂ y :=
      (TauCeti.isStarImmersion_iff.mp hfl'_star).2 ρl₁' ρl₂' (e₁ b) (e₁ x) (e₂ b') (e₂ y) u
        hbe hdu₁' hdu₂'
    refine ⟨?_, Subtype.ext ?_⟩
    · rw [← mapDomain_liftedFaceSimplexMap himg₁' hinj₁' x,
        ← mapDomain_liftedFaceSimplexMap himg₂' hinj₂' y]
      exact congrArg (Finsupp.mapDomain edgewiseProjVertex) hxe
    · rw [hg₁_eq, hg₂_eq]
      exact congrArg fl' (Subtype.ext (by simpa only [faceInclusion_val] using hxe))

end MainStraightening

end PaperLib.Geometry.Orbifold
