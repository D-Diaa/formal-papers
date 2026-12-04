/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

/-!
# Balinski's Half-Integrality Theorem and Fractional Matching Polytopes

This module develops the polyhedral geometry of the fractional matching polytope
`G.fractionalMatchingPolytope` for arbitrary finite simple graphs `G : SimpleGraph V` and proves
Balinski's theorem (1965): every extreme point of `G.fractionalMatchingPolytope` is half-integral,
and consequently every linear objective over `G.fractionalMatchingPolytope` attains its maximum at a
half-integral extreme point supported on `G.edgeSet`.

## Main declarations

- `SimpleGraph.IsHalfIntegral`: predicate that a vector `x : Sym2 V → ℝ` takes values in
  `{0, 1 / 2, 1}` at every unordered pair `e : Sym2 V`.
- `SimpleGraph.liftDoubleCover`, `SimpleGraph.projDoubleCover`: the bipartite-double-cover lift
  and averaging linear projection connecting `G.fractionalMatchingPolytope` and
  `G.bipartiteDoubleCover.fractionalMatchingPolytope`.
- `SimpleGraph.convex_fractionalMatchingPolytope`,
  `SimpleGraph.isBounded_fractionalMatchingPolytope`,
  `SimpleGraph.isClosed_fractionalMatchingPolytope`,
  `SimpleGraph.isCompact_fractionalMatchingPolytope`,
  `SimpleGraph.finite_extremePoints_fractionalMatchingPolytope`,
  `SimpleGraph.convexHull_extremePoints_fractionalMatchingPolytope_eq`,
  `SimpleGraph.nonempty_extremePoints_fractionalMatchingPolytope`: convexity, compactness,
  extreme-point finiteness, and Minkowski–Krein–Milman representation of
  `G.fractionalMatchingPolytope`.
- `SimpleGraph.extremePoints_fractionalMatchingPolytope_subset_halfIntegral`: Balinski's theorem,
  showing every extreme point of `G.fractionalMatchingPolytope` is half-integral.
- `SimpleGraph.exists_halfIntegral_extremePoint_max_fractionalMatchingPolytope`: attainment of the
  maximum of any linear edge-weight objective over `G.fractionalMatchingPolytope` at a
  half-integral extreme point supported on `G.edgeSet`.
- `SimpleGraph.k3HalfMatching_isHalfIntegral`, `SimpleGraph.k3ThirdMatching`,
  `SimpleGraph.not_isHalfIntegral_k3ThirdMatching`,
  `SimpleGraph.exists_nontrivial_halfIntegral_extremePoint_separation`: `K₂`/`K₃` non-vacuity and
  sharpness witnesses.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### Half-integral edge vectors -/

section HalfIntegral

variable {V : Type*}

/-- A vector `x : Sym2 V → ℝ` is **half-integral** if every entry belongs to `{0, 1 / 2, 1}`. -/
def IsHalfIntegral (x : Sym2 V → ℝ) : Prop :=
  ∀ e : Sym2 V, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1

/-- Definitional equality for `SimpleGraph.IsHalfIntegral`. -/
lemma isHalfIntegral_def (x : Sym2 V → ℝ) :
    IsHalfIntegral x = ∀ e : Sym2 V, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1 := rfl

/-- Characterization of `SimpleGraph.IsHalfIntegral`. -/
@[simp, grind =]
theorem isHalfIntegral_iff {x : Sym2 V → ℝ} :
    IsHalfIntegral x ↔ ∀ e : Sym2 V, x e = 0 ∨ x e = 1 / 2 ∨ x e = 1 := Iff.rfl

/-- The zero vector is half-integral. -/
theorem isHalfIntegral_zero : IsHalfIntegral (0 : Sym2 V → ℝ) :=
  fun _ ↦ .inl rfl

/-- The constant-one vector is half-integral. -/
theorem isHalfIntegral_one : IsHalfIntegral (1 : Sym2 V → ℝ) :=
  fun _ ↦ .inr (.inr rfl)

/-- An integral vector in the unit box `[0, 1]` is half-integral. -/
theorem isHalfIntegral_of_mem_intPoints {x : Sym2 V → ℝ} (hx0 : ∀ e, 0 ≤ x e)
    (hx1 : ∀ e, x e ≤ 1) (hxZ : x ∈ intPoints (Sym2 V)) : IsHalfIntegral x := by
  intro e
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxZ e
  have hz0 : 0 ≤ z := by
    have h0 : ((0 : ℤ) : ℝ) ≤ (z : ℝ) := by simpa [hz] using hx0 e
    exact Int.cast_le.mp h0
  have hz1 : z ≤ 1 := by
    have h1 : (z : ℝ) ≤ ((1 : ℤ) : ℝ) := by simpa [hz] using hx1 e
    exact Int.cast_le.mp h1
  have h01 : z = 0 ∨ z = 1 := by omega
  rcases h01 with rfl | rfl
  · exact .inl (by simpa using hz.symm)
  · exact .inr (.inr (by simpa using hz.symm))

/-- Multiplying a half-integral vector by `2` yields an integer point in `intPoints (Sym2 V)`. -/
theorem IsHalfIntegral.two_mul_mem_intPoints {x : Sym2 V → ℝ} (hx : IsHalfIntegral x) :
    (2 : ℝ) • x ∈ intPoints (Sym2 V) := by
  rw [mem_intPoints_iff]
  intro e
  rcases hx e with h0 | hhalf | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by simp [hhalf]⟩
  · exact ⟨2, by simp [h1]⟩

end HalfIntegral

/-! ### Polyhedral geometry of `fractionalMatchingPolytope` -/

section PolytopeGeometry

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma fractionalMatchingPolytope_eq_halfspace (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (m : Type u) (_ : Fintype m) (A : Matrix m (Sym2 V) ℝ) (b : m → ℝ),
      G.fractionalMatchingPolytope = A.halfspacePolyhedron b := by
  classical
  let A : Matrix (V ⊕ Sym2 V ⊕ Sym2 V) (Sym2 V) ℝ := Matrix.of fun r e ↦
    match r with
    | .inl v => G.incMatrix ℝ v e
    | .inr (.inl e') => if e = e' then 1 else 0
    | .inr (.inr e') => if e = e' then -1 else 0
  let b : V ⊕ Sym2 V ⊕ Sym2 V → ℝ := Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
  refine ⟨V ⊕ Sym2 V ⊕ Sym2 V, inferInstance, A, b, ?_⟩
  ext x
  rw [mem_fractionalMatchingPolytope_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  constructor
  · rintro ⟨h0, h1, hinc⟩ (v | e' | e')
    · simpa [A, b, Matrix.mulVec, dotProduct] using hinc v
    · simp only [A, b, Sum.elim_inr, Sum.elim_inl, Matrix.mulVec, dotProduct, Matrix.of_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact h1 e'
    · simp only [A, b, Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact neg_nonpos.mpr (h0 e')
  · intro h
    refine ⟨fun e' ↦ ?_, fun e' ↦ ?_, fun v ↦ ?_⟩
    · have he := h (.inr (.inr e'))
      simp only [A, b, Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at he
      exact neg_nonpos.mp he
    · have he := h (.inr (.inl e'))
      simp only [A, b, Sum.elim_inr, Sum.elim_inl, Matrix.mulVec, dotProduct, Matrix.of_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at he
      exact he
    · simpa [A, b, Matrix.mulVec, dotProduct] using h (.inl v)

/-- The fractional matching polytope of a finite simple graph is convex. -/
theorem convex_fractionalMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    Convex ℝ G.fractionalMatchingPolytope := by
  obtain ⟨_, _, A, b, hP⟩ := fractionalMatchingPolytope_eq_halfspace G
  rw [hP]
  exact A.convex_halfspacePolyhedron b

/-- The fractional matching polytope of a finite simple graph is closed. -/
theorem isClosed_fractionalMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsClosed G.fractionalMatchingPolytope := by
  obtain ⟨_, _, A, b, hP⟩ := fractionalMatchingPolytope_eq_halfspace G
  rw [hP]
  exact A.isClosed_halfspacePolyhedron b

/-- The fractional matching polytope of a finite simple graph is bounded. -/
theorem isBounded_fractionalMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    Bornology.IsBounded G.fractionalMatchingPolytope := by
  have hsub : G.fractionalMatchingPolytope ⊆
      Set.pi Set.univ fun _ : Sym2 V ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx e _
    rw [mem_fractionalMatchingPolytope_iff] at hx
    exact ⟨hx.1 e, hx.2.1 e⟩
  exact (isCompact_univ_pi fun _ : Sym2 V ↦ isCompact_Icc).isBounded.subset hsub

/-- The fractional matching polytope of a finite simple graph is compact. -/
theorem isCompact_fractionalMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCompact G.fractionalMatchingPolytope :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_fractionalMatchingPolytope G)
    (isBounded_fractionalMatchingPolytope G)

/-- The zero vector always belongs to `G.fractionalMatchingPolytope`. -/
theorem zero_mem_fractionalMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    (0 : Sym2 V → ℝ) ∈ G.fractionalMatchingPolytope := by
  rw [mem_fractionalMatchingPolytope_iff_sum_incidenceFinset]
  exact ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one, fun _ ↦ by simp⟩

/-- The fractional matching polytope of any finite simple graph is nonempty. -/
theorem nonempty_fractionalMatchingPolytope (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.fractionalMatchingPolytope.Nonempty :=
  ⟨0, zero_mem_fractionalMatchingPolytope G⟩

/-- The fractional matching polytope of any finite simple graph has finitely many extreme points. -/
theorem finite_extremePoints_fractionalMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] : (Set.extremePoints ℝ G.fractionalMatchingPolytope).Finite := by
  obtain ⟨_, _, A, b, hP⟩ := fractionalMatchingPolytope_eq_halfspace G
  rw [hP]
  exact A.finite_extremePoints_halfspacePolyhedron b

/-- **Minkowski–Krein–Milman theorem for the fractional matching polytope**:
`G.fractionalMatchingPolytope` equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_fractionalMatchingPolytope_eq (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    convexHull ℝ (Set.extremePoints ℝ G.fractionalMatchingPolytope) =
      G.fractionalMatchingPolytope := by
  obtain ⟨_, _, A, b, hP⟩ := fractionalMatchingPolytope_eq_halfspace G
  have hbdd := isBounded_fractionalMatchingPolytope G
  rw [hP] at hbdd ⊢
  exact A.convexHull_extremePoints_halfspacePolyhedron hbdd

/-- The extreme-point set of `G.fractionalMatchingPolytope` is nonempty. -/
theorem nonempty_extremePoints_fractionalMatchingPolytope (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Set.extremePoints ℝ G.fractionalMatchingPolytope).Nonempty := by
  rw [← convexHull_nonempty_iff (𝕜 := ℝ), convexHull_extremePoints_fractionalMatchingPolytope_eq]
  exact nonempty_fractionalMatchingPolytope G

end PolytopeGeometry

/-! ### Bipartite double-cover lift and projection maps -/

section DoubleCoverMaps

variable {V : Type*}

/-- Lifts an edge vector `x : Sym2 V → ℝ` symmetrically to the bipartite double cover `V ⊕ V`,
assigning `x s(u, v)` to both cross pairs `s(.inl u, .inr v)` and `s(.inr u, .inl v)` and `0` to
within-side pairs. -/
def liftDoubleCover (x : Sym2 V → ℝ) : Sym2 (V ⊕ V) → ℝ :=
  Sym2.lift ⟨fun a b ↦
    match a, b with
    | .inl u, .inr v => x s(u, v)
    | .inr u, .inl v => x s(u, v)
    | .inl _, .inl _ => 0
    | .inr _, .inr _ => 0, by
    intro a b
    rcases a with u | u <;> rcases b with v | v <;> simp [Sym2.eq_swap]⟩

/-- Definitional equality for `SimpleGraph.liftDoubleCover`. -/
lemma liftDoubleCover_def (x : Sym2 V → ℝ) :
    liftDoubleCover x = Sym2.lift ⟨fun a b ↦
      match a, b with
      | .inl u, .inr v => x s(u, v)
      | .inr u, .inl v => x s(u, v)
      | .inl _, .inl _ => 0
      | .inr _, .inr _ => 0, by
      intro a b
      rcases a with u | u <;> rcases b with v | v <;> simp [Sym2.eq_swap]⟩ := rfl

/-- Evaluation of `SimpleGraph.liftDoubleCover` on `(.inl u, .inr v)`. -/
@[simp, grind =]
theorem liftDoubleCover_inl_inr (x : Sym2 V → ℝ) (u v : V) :
    liftDoubleCover x s(.inl u, .inr v) = x s(u, v) := rfl

/-- Evaluation of `SimpleGraph.liftDoubleCover` on `(.inr u, .inl v)`. -/
@[simp, grind =]
theorem liftDoubleCover_inr_inl (x : Sym2 V → ℝ) (u v : V) :
    liftDoubleCover x s(.inr u, .inl v) = x s(u, v) := rfl

/-- Evaluation of `SimpleGraph.liftDoubleCover` on `(.inl u, .inl v)`. -/
@[simp, grind =]
theorem liftDoubleCover_inl_inl (x : Sym2 V → ℝ) (u v : V) :
    liftDoubleCover x s(.inl u, .inl v) = 0 := rfl

/-- Evaluation of `SimpleGraph.liftDoubleCover` on `(.inr u, .inr v)`. -/
@[simp, grind =]
theorem liftDoubleCover_inr_inr (x : Sym2 V → ℝ) (u v : V) :
    liftDoubleCover x s(.inr u, .inr v) = 0 := rfl

/-- The linear averaging projection sending `z : Sym2 (V ⊕ V) → ℝ` to the edge vector
`s(u, v) ↦ (1 / 2) * (z s(.inl u, .inr v) + z s(.inr u, .inl v))`. -/
noncomputable def projDoubleCover (V : Type*) :
    (Sym2 (V ⊕ V) → ℝ) →ₗ[ℝ] (Sym2 V → ℝ) where
  toFun z := Sym2.lift ⟨fun u v ↦ (1 / 2 : ℝ) * (z s(.inl u, .inr v) + z s(.inr u, .inl v)), by
    intro u v
    simp only [Sym2.eq_swap]
    ring⟩
  map_add' z₁ z₂ := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp only [Pi.add_apply, Sym2.lift_mk]
    ring
  map_smul' c z := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Sym2.lift_mk]
    ring

/-- Definitional equality for `SimpleGraph.projDoubleCover`. -/
lemma projDoubleCover_def (z : Sym2 (V ⊕ V) → ℝ) :
    projDoubleCover V z = Sym2.lift ⟨fun u v ↦
      (1 / 2 : ℝ) * (z s(.inl u, .inr v) + z s(.inr u, .inl v)), by
      intro u v
      simp only [Sym2.eq_swap]
      ring⟩ := rfl

/-- Pointwise evaluation of `SimpleGraph.projDoubleCover`. -/
@[simp, grind =]
theorem projDoubleCover_apply (z : Sym2 (V ⊕ V) → ℝ) (u v : V) :
    projDoubleCover V z s(u, v) = (1 / 2 : ℝ) * (z s(.inl u, .inr v) + z s(.inr u, .inl v)) := rfl

/-- `projDoubleCover V` is a left inverse to `liftDoubleCover`. -/
@[simp, grind =]
theorem projDoubleCover_liftDoubleCover (x : Sym2 V → ℝ) :
    projDoubleCover V (liftDoubleCover x) = x := by
  ext e
  refine Sym2.ind (fun u v ↦ ?_) e
  simp only [projDoubleCover_apply, liftDoubleCover_inl_inr, liftDoubleCover_inr_inl]
  ring

private lemma sum_incidenceFinset_eq_sum_neighborFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (f : Sym2 V → ℝ) :
    ∑ e ∈ G.incidenceFinset u, f e = ∑ v ∈ G.neighborFinset u, f s(u, v) := by
  classical
  symm
  refine Finset.sum_bij (fun v _ ↦ s(u, v)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro v hv
    rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff]
    exact ⟨(mem_neighborFinset G u v).mp hv, .inl rfl⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨hu1, hu2⟩
    · exact h
    · exact False.elim (G.ne_of_adj ((mem_neighborFinset G u v₁).mp hv₁) hu2.symm)
  · intro e he
    rw [mem_incidenceFinset] at he
    have hu : u ∈ e := he.2
    obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp hu
    subst hv
    have hadj : G.Adj u v := (mem_edgeSet G).mp he.1
    exact ⟨v, (mem_neighborFinset G u v).mpr hadj, rfl⟩

private lemma sum_doubleCover_incidenceFinset_inl [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (z : Sym2 (V ⊕ V) → ℝ) :
    ∑ e' ∈ G.bipartiteDoubleCover.incidenceFinset (.inl u), z e' =
      ∑ v ∈ G.neighborFinset u, z s(.inl u, .inr v) := by
  classical
  rw [sum_incidenceFinset_eq_sum_neighborFinset]
  symm
  refine Finset.sum_bij (fun v _ ↦ .inr v) ?_ (fun _ _ _ _ h ↦ Sum.inr.inj h) ?_
    (fun _ _ ↦ rfl)
  · intro v hv
    rw [mem_neighborFinset] at hv ⊢
    exact hv
  · intro w hw
    rw [mem_neighborFinset] at hw
    cases w with
    | inl v => simp at hw
    | inr v => exact ⟨v, (mem_neighborFinset G u v).mpr hw, rfl⟩

private lemma sum_doubleCover_incidenceFinset_inr [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (z : Sym2 (V ⊕ V) → ℝ) :
    ∑ e' ∈ G.bipartiteDoubleCover.incidenceFinset (.inr u), z e' =
      ∑ v ∈ G.neighborFinset u, z s(.inr u, .inl v) := by
  classical
  rw [sum_incidenceFinset_eq_sum_neighborFinset]
  symm
  refine Finset.sum_bij (fun v _ ↦ .inl v) ?_ (fun _ _ _ _ h ↦ Sum.inl.inj h) ?_
    (fun _ _ ↦ rfl)
  · intro v hv
    rw [mem_neighborFinset] at hv ⊢
    exact hv
  · intro w hw
    rw [mem_neighborFinset] at hw
    cases w with
    | inl v => exact ⟨v, (mem_neighborFinset G u v).mpr hw, rfl⟩
    | inr v => simp at hw

/-- `liftDoubleCover` maps `G.fractionalMatchingPolytope` into
`G.bipartiteDoubleCover.fractionalMatchingPolytope`. -/
theorem liftDoubleCover_mem_fractionalMatchingPolytope [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : Sym2 V → ℝ}
    (hx : x ∈ G.fractionalMatchingPolytope) :
    liftDoubleCover x ∈ G.bipartiteDoubleCover.fractionalMatchingPolytope := by
  rw [mem_fractionalMatchingPolytope_iff_sum_incidenceFinset] at hx ⊢
  rcases hx with ⟨hx0, hx1, hxdeg⟩
  refine ⟨fun e' ↦ ?_, fun e' ↦ ?_, fun w ↦ ?_⟩
  · refine Sym2.ind (fun a b ↦ ?_) e'
    rcases a with u | u <;> rcases b with v | v
    exacts [le_rfl, hx0 _, hx0 _, le_rfl]
  · refine Sym2.ind (fun a b ↦ ?_) e'
    rcases a with u | u <;> rcases b with v | v
    exacts [zero_le_one, hx1 _, hx1 _, zero_le_one]
  · cases w with
    | inl u =>
      rw [sum_doubleCover_incidenceFinset_inl]
      simp only [liftDoubleCover_inl_inr]
      rw [← sum_incidenceFinset_eq_sum_neighborFinset]
      exact hxdeg u
    | inr u =>
      rw [sum_doubleCover_incidenceFinset_inr]
      simp only [liftDoubleCover_inr_inl]
      rw [← sum_incidenceFinset_eq_sum_neighborFinset]
      exact hxdeg u

/-- `projDoubleCover` maps `G.bipartiteDoubleCover.fractionalMatchingPolytope` into
`G.fractionalMatchingPolytope`. -/
theorem projDoubleCover_mem_fractionalMatchingPolytope [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {z : Sym2 (V ⊕ V) → ℝ}
    (hz : z ∈ G.bipartiteDoubleCover.fractionalMatchingPolytope) :
    projDoubleCover V z ∈ G.fractionalMatchingPolytope := by
  rw [mem_fractionalMatchingPolytope_iff_sum_incidenceFinset] at hz ⊢
  rcases hz with ⟨hz0, hz1, hzdeg⟩
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun u ↦ ?_⟩
  · refine Sym2.ind (fun u v ↦ ?_) e
    rw [projDoubleCover_apply]
    linarith [hz0 s(.inl u, .inr v), hz0 s(.inr u, .inl v)]
  · refine Sym2.ind (fun u v ↦ ?_) e
    rw [projDoubleCover_apply]
    linarith [hz1 s(.inl u, .inr v), hz1 s(.inr u, .inl v)]
  · rw [sum_incidenceFinset_eq_sum_neighborFinset]
    simp_rw [projDoubleCover_apply, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← sum_doubleCover_incidenceFinset_inl, ← sum_doubleCover_incidenceFinset_inr]
    linarith [hzdeg (.inl u), hzdeg (.inr u)]

end DoubleCoverMaps

/-! ### Balinski's half-integrality theorem -/

section Balinski

private lemma eq_of_mem_extremePoints_of_convexComb {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ Set.extremePoints ℝ C)
    {ι : Type} [Fintype ι] {w : ι → ℝ} {z : ι → E} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hz : ∀ i, z i ∈ C) (hxsum : ∑ i, w i • z i = x)
    {i₀ : ι} (hi0 : 0 < w i₀) : z i₀ = x := by
  classical
  by_cases hi1 : w i₀ = 1
  · have hother : ∀ j, j ≠ i₀ → w j = 0 := fun j hne ↦ by
      by_contra hnz
      have hj_pos : 0 < w j := lt_of_le_of_ne (hw0 j) (Ne.symm hnz)
      have hle : w i₀ + w j ≤ ∑ k, w k := by
        calc
          w i₀ + w j = ∑ k ∈ ({i₀, j} : Finset ι), w k :=
            (Finset.sum_pair hne.symm).symm
          _ ≤ ∑ k, w k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun k _ _ ↦ hw0 k
      linarith
    rw [← hxsum, Finset.sum_eq_single i₀]
    · simp [hi1]
    · intro j _ hne
      simp [hother j hne]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i₀))
  · have hi_lt : w i₀ < 1 := by
      have hle : w i₀ ≤ ∑ k, w k :=
        Finset.single_le_sum (fun k _ ↦ hw0 k) (Finset.mem_univ i₀)
      exact lt_of_le_of_ne (hle.trans_eq hw1) hi1
    let s := Finset.univ.erase i₀
    let r : ℝ := 1 - w i₀
    have hr_pos : 0 < r := sub_pos.mpr hi_lt
    have hr_sum : ∑ j ∈ s, w j = r := by
      have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
      linarith
    let y : E := r⁻¹ • ∑ j ∈ s, w j • z j
    have hy_mem : y ∈ C := by
      let w' : s → ℝ := fun j ↦ r⁻¹ * w j.1
      have hw'0 : ∀ j : s, 0 ≤ w' j := fun j ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hw0 j.1)
      have hw'1 : ∑ j : s, w' j = 1 := by
        calc
          ∑ j : s, r⁻¹ * w j.1 = r⁻¹ * ∑ j : s, w j.1 := by rw [← Finset.mul_sum]
          _ = r⁻¹ * ∑ j ∈ s, w j := by rw [Finset.sum_coe_sort]
          _ = r⁻¹ * r := by rw [hr_sum]
          _ = 1 := inv_mul_cancel₀ hr_pos.ne'
      have hy_comb : ∑ j : s, w' j • z j.1 = y := by
        calc
          ∑ j : s, (r⁻¹ * w j.1) • z j.1 = ∑ j : s, r⁻¹ • (w j.1 • z j.1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_smul]
          _ = r⁻¹ • ∑ j : s, w j.1 • z j.1 := by rw [← Finset.smul_sum]
          _ = y := by rw [Finset.sum_coe_sort s (fun j ↦ w j • z j)]
      exact hC.convexHull_eq ▸ hy_comb ▸
        mem_convexHull_of_exists_fintype w' (fun j ↦ z j.1) hw'0 hw'1 (fun j ↦ hz j.1) rfl
    have hseg : x ∈ openSegment ℝ (z i₀) y := by
      refine ⟨w i₀, r, hi0, hr_pos, by ring, ?_⟩
      calc
        w i₀ • z i₀ + r • y = w i₀ • z i₀ + (r * r⁻¹) • ∑ j ∈ s, w j • z j := by
          simp only [y, smul_smul]
        _ = w i₀ • z i₀ + ∑ j ∈ s, w j • z j := by
          rw [mul_inv_cancel₀ hr_pos.ne', one_smul]
        _ = ∑ j, w j • z j := Finset.add_sum_erase Finset.univ (fun j ↦ w j • z j)
          (Finset.mem_univ i₀)
        _ = x := hxsum
    exact (mem_extremePoints_iff_left.mp hx).2 (z i₀) (hz i₀) y hy_mem hseg

/-- **Balinski's theorem (1965)**: every extreme point of the fractional matching polytope
`G.fractionalMatchingPolytope` of a finite simple graph `G` is half-integral, taking values only in
`{0, 1 / 2, 1}`. -/
theorem extremePoints_fractionalMatchingPolytope_subset_halfIntegral {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set.extremePoints ℝ G.fractionalMatchingPolytope ⊆ {x | IsHalfIntegral x} := by
  intro x hx
  have hlift_mem : liftDoubleCover x ∈ G.bipartiteDoubleCover.fractionalMatchingPolytope :=
    liftDoubleCover_mem_fractionalMatchingPolytope hx.1
  have hlift_hull : liftDoubleCover x ∈
      integerHull G.bipartiteDoubleCover.fractionalMatchingPolytope := by
    rwa [IsBipartite.integerHull_fractionalMatchingPolytope_eq
      (G := G.bipartiteDoubleCover) isBipartite_bipartiteDoubleCover]
  rw [integerHull_def, mem_convexHull_iff_exists_fintype] at hlift_hull
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := hlift_hull
  have hex : ∃ i₀ : ι, 0 < w i₀ := by
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ i, w i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hw0 i)
    linarith
  obtain ⟨i₀, hi0⟩ := hex
  have hproj_eq : projDoubleCover V (z i₀) = x := by
    have hmap : ∑ i, w i • projDoubleCover V (z i) = x := by
      calc
        ∑ i, w i • projDoubleCover V (z i) =
            projDoubleCover V (∑ i, w i • z i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
        _ = projDoubleCover V (liftDoubleCover x) := by rw [hsum]
        _ = x := projDoubleCover_liftDoubleCover x
    exact eq_of_mem_extremePoints_of_convexComb (convex_fractionalMatchingPolytope G) hx hw0 hw1
      (fun i ↦ projDoubleCover_mem_fractionalMatchingPolytope (hz i).1) hmap hi0
  intro e
  refine Sym2.ind (fun u v ↦ ?_) e
  have hzi := hz i₀
  have h01 : ∀ e', z i₀ e' = 0 ∨ z i₀ e' = 1 := fun e' ↦ by
    rcases hzi.1 with ⟨hz0, hz1, _⟩
    obtain ⟨k, hk⟩ := mem_intPoints_iff.mp hzi.2 e'
    have hk0 : 0 ≤ k := by
      have h0 : ((0 : ℤ) : ℝ) ≤ (k : ℝ) := by simpa [hk] using hz0 e'
      exact Int.cast_le.mp h0
    have hk1 : k ≤ 1 := by
      have h1 : (k : ℝ) ≤ ((1 : ℤ) : ℝ) := by simpa [hk] using hz1 e'
      exact Int.cast_le.mp h1
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · exact .inl (by simpa using hk.symm)
    · exact .inr (by simpa using hk.symm)
  have heq : x s(u, v) = (1 / 2 : ℝ) * (z i₀ s(.inl u, .inr v) + z i₀ s(.inr u, .inl v)) := by
    rw [← hproj_eq, projDoubleCover_apply]
  rcases h01 s(.inl u, .inr v) with h1 | h1 <;>
    rcases h01 s(.inr u, .inl v) with h2 | h2 <;>
    rw [heq, h1, h2]
  · left; norm_num
  · right; left; norm_num
  · right; left; norm_num
  · right; right; norm_num

private lemma zero_off_edgeSet_mem_extremePoints {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : Sym2 V → ℝ}
    (hx : x ∈ Set.extremePoints ℝ G.fractionalMatchingPolytope) :
    (fun e ↦ if e ∈ G.edgeSet then x e else 0) ∈
      Set.extremePoints ℝ G.fractionalMatchingPolytope := by
  classical
  let x' : Sym2 V → ℝ := fun e ↦ if e ∈ G.edgeSet then x e else 0
  have hx'_mem : x' ∈ G.fractionalMatchingPolytope := by
    rw [mem_fractionalMatchingPolytope_iff_sum_incidenceFinset]
    rcases mem_fractionalMatchingPolytope_iff_sum_incidenceFinset.mp hx.1 with ⟨hx0, hx1, hxdeg⟩
    refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun v ↦ ?_⟩
    · dsimp [x']; split_ifs; exacts [hx0 e, le_rfl]
    · dsimp [x']; split_ifs; exacts [hx1 e, zero_le_one]
    · have hsum : ∑ e ∈ G.incidenceFinset v, x' e = ∑ e ∈ G.incidenceFinset v, x e :=
        Finset.sum_congr rfl fun e he ↦ by
          have heG : e ∈ G.edgeSet := (mem_incidenceFinset.mp he).1
          simp [x', heG]
      rw [hsum]
      exact hxdeg v
  rw [mem_extremePoints_iff_left]
  refine ⟨hx'_mem, fun y₁ hy₁ y₂ hy₂ hseg ↦ ?_⟩
  rw [openSegment_eq_image] at hseg
  obtain ⟨t, ⟨ht0, ht1⟩, htxy⟩ := hseg
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hcomb (e : Sym2 V) : (1 - t) * y₁ e + t * y₂ e = x' e := by
    simpa [AffineMap.lineMap_apply_module] using congrFun htxy e
  have hy₁_off : ∀ e ∉ G.edgeSet, y₁ e = 0 := fun e he ↦ by
    have hc := hcomb e
    simp only [x', he, ↓reduceIte] at hc
    nlinarith [hy₁.1 e, hy₂.1 e]
  let z₁ : Sym2 V → ℝ := fun e ↦ if e ∈ G.edgeSet then y₁ e else x e
  let z₂ : Sym2 V → ℝ := fun e ↦ if e ∈ G.edgeSet then y₂ e else x e
  have hz_mem (y : Sym2 V → ℝ) (hy : y ∈ G.fractionalMatchingPolytope) :
      (fun e ↦ if e ∈ G.edgeSet then y e else x e) ∈ G.fractionalMatchingPolytope := by
    rw [mem_fractionalMatchingPolytope_iff_sum_incidenceFinset] at hy ⊢
    rcases mem_fractionalMatchingPolytope_iff_sum_incidenceFinset.mp hx.1 with ⟨hx0, hx1, _⟩
    refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun v ↦ ?_⟩
    · split_ifs; exacts [hy.1 e, hx0 e]
    · split_ifs; exacts [hy.2.1 e, hx1 e]
    · have hsum : ∑ e ∈ G.incidenceFinset v, (if e ∈ G.edgeSet then y e else x e) =
          ∑ e ∈ G.incidenceFinset v, y e :=
        Finset.sum_congr rfl fun e he ↦ by
          have heG : e ∈ G.edgeSet := (mem_incidenceFinset.mp he).1
          simp [heG]
      rw [hsum]
      exact hy.2.2 v
  have hx_seg : x ∈ openSegment ℝ z₁ z₂ := by
    rw [openSegment_eq_image]
    refine ⟨t, ⟨ht0, ht1⟩, funext fun e ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z₁, z₂]
    by_cases he : e ∈ G.edgeSet
    · simpa [x', he] using hcomb e
    · simp only [he, ↓reduceIte]; ring
  have hz₁_eq : z₁ = x :=
    (mem_extremePoints_iff_left.mp hx).2 z₁ (hz_mem y₁ hy₁) z₂ (hz_mem y₂ hy₂) hx_seg
  ext e
  by_cases he : e ∈ G.edgeSet
  · have h := congrFun hz₁_eq e
    simpa [z₁, x', he] using h
  · simp [he, hy₁_off e he]

/-- Every linear edge-weight objective `∑ e ∈ G.edgeFinset, w e * x e` over the fractional matching
polytope of a finite simple graph `G` attains its maximum at a half-integral extreme point supported
on `G.edgeSet`. -/
theorem exists_halfIntegral_extremePoint_max_fractionalMatchingPolytope {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∃ x ∈ Set.extremePoints ℝ G.fractionalMatchingPolytope,
      IsHalfIntegral x ∧ (∀ e ∉ G.edgeSet, x e = 0) ∧
        ∀ y ∈ G.fractionalMatchingPolytope,
          ∑ e ∈ G.edgeFinset, w e * y e ≤ ∑ e ∈ G.edgeFinset, w e * x e := by
  classical
  let E := (finite_extremePoints_fractionalMatchingPolytope G).toFinset
  have hE_ne : E.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := nonempty_extremePoints_fractionalMatchingPolytope G
    exact ⟨x₀, (finite_extremePoints_fractionalMatchingPolytope G).mem_toFinset.mpr hx₀⟩
  let obj : (Sym2 V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ e ∈ G.edgeFinset, w e * x e
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by ring }
  obtain ⟨x₀, hx₀E, hx₀_max⟩ := E.exists_max_image obj hE_ne
  have hx₀_ext : x₀ ∈ Set.extremePoints ℝ G.fractionalMatchingPolytope :=
    (finite_extremePoints_fractionalMatchingPolytope G).mem_toFinset.mp hx₀E
  let x : Sym2 V → ℝ := fun e ↦ if e ∈ G.edgeSet then x₀ e else 0
  have hx_ext : x ∈ Set.extremePoints ℝ G.fractionalMatchingPolytope :=
    zero_off_edgeSet_mem_extremePoints hx₀_ext
  have hx_half : IsHalfIntegral x :=
    extremePoints_fractionalMatchingPolytope_subset_halfIntegral G hx_ext
  have hx_obj : obj x = obj x₀ := Finset.sum_congr rfl fun e he ↦ by
    have heG : e ∈ G.edgeSet := mem_edgeFinset.mp he
    simp [x, heG]
  refine ⟨x, hx_ext, hx_half, fun e he ↦ by simp [x, he], fun y hy ↦ ?_⟩
  change obj y ≤ obj x
  rw [hx_obj]
  rw [← convexHull_extremePoints_fractionalMatchingPolytope_eq G,
    ← (finite_extremePoints_fractionalMatchingPolytope G).coe_toFinset,
    Finset.mem_convexHull'] at hy
  obtain ⟨c, hc0, hc1, hcsum⟩ := hy
  rw [← hcsum, map_sum]
  calc
    ∑ z ∈ E, obj (c z • z) = ∑ z ∈ E, c z * obj z :=
      Finset.sum_congr rfl fun z _ ↦ map_smul obj (c z) z
    _ ≤ ∑ z ∈ E, c z * obj x₀ := Finset.sum_le_sum fun z hz ↦
      mul_le_mul_of_nonneg_left (hx₀_max z hz) (hc0 z hz)
    _ = (∑ z ∈ E, c z) * obj x₀ := (Finset.sum_mul E c (obj x₀)).symm
    _ = obj x₀ := by rw [hc1, one_mul]

end Balinski

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- On `K₃ = (⊤ : SimpleGraph (Fin 3))`, the extreme point `k3HalfMatching` is half-integral. -/
theorem k3HalfMatching_isHalfIntegral : IsHalfIntegral k3HalfMatching := by
  intro e
  rw [k3HalfMatching_apply]
  split_ifs
  · exact .inl rfl
  · exact .inr (.inl rfl)

/-- The non-extreme fractional matching on `K₃` assigning `1 / 3` to every edge and `0` to
diagonals. -/
noncomputable def k3ThirdMatching : Sym2 (Fin 3) → ℝ :=
  fun e ↦ if e.IsDiag then 0 else 1 / 3

/-- Definitional equality for `SimpleGraph.k3ThirdMatching`. -/
lemma k3ThirdMatching_def : k3ThirdMatching = fun e ↦ if e.IsDiag then 0 else 1 / 3 := rfl

/-- Pointwise evaluation of `SimpleGraph.k3ThirdMatching`. -/
@[simp, grind =]
theorem k3ThirdMatching_apply (e : Sym2 (Fin 3)) :
    k3ThirdMatching e = if e.IsDiag then 0 else 1 / 3 := rfl

/-- `k3ThirdMatching` lies inside the fractional matching polytope of `K₃`. -/
theorem k3ThirdMatching_mem_fractionalMatchingPolytope :
    k3ThirdMatching ∈ (⊤ : SimpleGraph (Fin 3)).fractionalMatchingPolytope := by
  rw [mem_fractionalMatchingPolytope_iff_sum_incidenceFinset]
  refine ⟨fun e ↦ by rw [k3ThirdMatching_apply]; split_ifs <;> norm_num,
    fun e ↦ by rw [k3ThirdMatching_apply]; split_ifs <;> norm_num, fun v ↦ ?_⟩
  · fin_cases v
    · change ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).incidenceFinset 0, k3ThirdMatching e ≤ 1
      have h : (⊤ : SimpleGraph (Fin 3)).incidenceFinset 0 = {s(0, 1), s(0, 2)} := by decide
      rw [h, Finset.sum_pair (by decide : (s(0, 1) : Sym2 (Fin 3)) ≠ s(0, 2))]
      simp only [k3ThirdMatching_apply, Sym2.mk_isDiag_iff]
      norm_num
    · change ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).incidenceFinset 1, k3ThirdMatching e ≤ 1
      have h : (⊤ : SimpleGraph (Fin 3)).incidenceFinset 1 = {s(0, 1), s(1, 2)} := by decide
      rw [h, Finset.sum_pair (by decide : (s(0, 1) : Sym2 (Fin 3)) ≠ s(1, 2))]
      simp only [k3ThirdMatching_apply, Sym2.mk_isDiag_iff]
      norm_num
    · change ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).incidenceFinset 2, k3ThirdMatching e ≤ 1
      have h : (⊤ : SimpleGraph (Fin 3)).incidenceFinset 2 = {s(0, 2), s(1, 2)} := by decide
      rw [h, Finset.sum_pair (by decide : (s(0, 2) : Sym2 (Fin 3)) ≠ s(1, 2))]
      simp only [k3ThirdMatching_apply, Sym2.mk_isDiag_iff]
      norm_num

/-- `k3ThirdMatching` is not half-integral (hence cannot be an extreme point by Balinski's theorem).
-/
theorem not_isHalfIntegral_k3ThirdMatching : ¬ IsHalfIntegral k3ThirdMatching := by
  intro h
  rcases h s(0, 1) with h' | h' | h' <;> norm_num [k3ThirdMatching_apply] at h'

/-- Separating witness on `K₂` and `K₃`: every extreme point of `P(K₂)` is integral, `P(K₃)` has
a half-integral non-integral extreme point `k3HalfMatching`, and `k3ThirdMatching ∈ P(K₃)` fails
half-integrality and therefore is not extreme. -/
theorem exists_nontrivial_halfIntegral_extremePoint_separation :
    (∀ x ∈ Set.extremePoints ℝ (⊤ : SimpleGraph (Fin 2)).fractionalMatchingPolytope,
      x ∈ intPoints (Sym2 (Fin 2)) ∧ IsHalfIntegral x) ∧
    (k3HalfMatching ∈ Set.extremePoints ℝ (⊤ : SimpleGraph (Fin 3)).fractionalMatchingPolytope ∧
      IsHalfIntegral k3HalfMatching ∧ k3HalfMatching ∉ intPoints (Sym2 (Fin 3))) ∧
    (k3ThirdMatching ∈ (⊤ : SimpleGraph (Fin 3)).fractionalMatchingPolytope ∧
      ¬ IsHalfIntegral k3ThirdMatching ∧
      k3ThirdMatching ∉
        Set.extremePoints ℝ (⊤ : SimpleGraph (Fin 3)).fractionalMatchingPolytope) := by
  refine ⟨fun x hx ↦ ?_,
    ⟨k3HalfMatching_mem_extremePoints_fractionalMatchingPolytope,
      k3HalfMatching_isHalfIntegral, k3HalfMatching_notMem_intPoints⟩,
    k3ThirdMatching_mem_fractionalMatchingPolytope, not_isHalfIntegral_k3ThirdMatching,
    fun hext ↦ not_isHalfIntegral_k3ThirdMatching
      (extremePoints_fractionalMatchingPolytope_subset_halfIntegral _ hext)⟩
  have hb : (⊤ : SimpleGraph (Fin 2)).IsBipartite := ⟨⟨fun v ↦ v, fun hadj ↦ hadj⟩⟩
  exact ⟨hb.extremePoints_fractionalMatchingPolytope_subset_intPoints hx,
    extremePoints_fractionalMatchingPolytope_subset_halfIntegral _ hx⟩

end Witnesses

end SimpleGraph
