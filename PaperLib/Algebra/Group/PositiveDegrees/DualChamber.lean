/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.PositiveDegrees.Chamber
public import TauCeti.Algebra.PositiveDegrees.Map
public import TauCeti.Geometry.Convex.Cone.Basic
public import TauCeti.Geometry.Toric.Algebraic.RationalFunctional

import TauCeti.Algebra.Group.Submonoid.PositiveDegree
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Strict Dual Chambers, Cone Salience, and Integral-Lattice Characterizations

This module develops conic stability, functorial pullback, unconditional real cone salience,
and integral-lattice characterizations for strict dual chambers of additive submonoids and
positive degree structures, extending `TauCeti.Geometry.Convex.Cone.Chamber` and
`TauCeti.Algebra.PositiveDegrees.Chamber`. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

- `PaperLib.PositiveDegrees.halfPlaneWedgeMonoid`: the half-plane wedge submonoid
  `{(0, 0)} ∪ {(a, b) ∈ ℤ × ℤ | 1 ≤ a}`, showing that finite generation is essential in the
  four-way characterization.
- `PaperLib.PositiveDegrees.stdPlaneIntToReal`: the standard integral lattice embedding
  `ℤ × ℤ →+ ℝ × ℝ`.

## Main results

- `PaperLib.AddSubmonoid.positiveChamber_bot`, `PaperLib.AddSubmonoid.negativeChamber_bot`,
  `PaperLib.AddSubmonoid.zero_mem_positiveChamber_iff`,
  `PaperLib.AddSubmonoid.zero_mem_negativeChamber_iff`,
  `PaperLib.AddSubmonoid.disjoint_positiveChamber_negativeChamber_iff`: zero-submonoid
  characterization and disjointness of positive and negative chambers.
- `PaperLib.AddSubmonoid.smul_mem_positiveChamber`,
  `PaperLib.AddSubmonoid.smul_mem_negativeChamber_of_neg`,
  `PaperLib.AddSubmonoid.add_mem_positiveChamber_of_nonneg`,
  `PaperLib.AddSubmonoid.add_mem_positiveChamber`,
  `PaperLib.AddSubmonoid.smul_mem_negativeChamber`,
  `PaperLib.AddSubmonoid.smul_mem_positiveChamber_of_neg`,
  `PaperLib.AddSubmonoid.add_mem_negativeChamber_of_nonpos`,
  `PaperLib.AddSubmonoid.add_mem_negativeChamber`: positive-scalar, negative-scalar, and additive
  stability of strict dual chambers.
- `PaperLib.AddSubmonoid.comap_mem_positiveChamber`,
  `PaperLib.AddSubmonoid.comap_mem_negativeChamber`: functorial pullback of strict dual chambers
  along compatible continuous linear maps.
- `PaperLib.AddSubmonoid.pos_of_mem_hull_image`, `PaperLib.AddSubmonoid.neg_of_mem_hull_image`,
  `PaperLib.AddSubmonoid.salient_hull_image_of_positiveChamber_nonempty`,
  `PaperLib.AddSubmonoid.salient_hull_image_of_negativeChamber_nonempty`: strict positivity on
  nonzero cone elements and unconditional salience of the generated real pointed cone.
- `PaperLib.PositiveDegrees.isRationalFunctional_degreePoint`,
  `PaperLib.PositiveDegrees.positiveChamber_nonempty`,
  `PaperLib.PositiveDegrees.negativeChamber_nonempty`,
  `PaperLib.PositiveDegrees.salient_hull_monoid`,
  `PaperLib.PositiveDegrees.positiveChamber_mem_nhds_degreePoint`,
  `PaperLib.PositiveDegrees.negativeChamber_mem_nhds_neg_degreePoint`: rationality, nonemptiness,
  cone salience, and topological interiority of distinguished degree points on integral lattices,
  together with chamber pullback along `TauCeti.PositiveDegreeMap` via
  `PaperLib.PositiveDegrees.comp_extend_mem_positiveChamber` and
  `PaperLib.PositiveDegrees.comp_extend_mem_negativeChamber`.
- `PaperLib.PositiveDegrees.exists_positiveDegrees_tfae`,
  `PaperLib.PositiveDegrees.exists_positiveDegrees_iff_exists_rationalFunctional`,
  `PaperLib.PositiveDegrees.exists_positiveDegrees_iff_positiveChamber_nonempty`,
  `PaperLib.PositiveDegrees.exists_positiveDegrees_iff_salient_hull`: four-way equivalence
  characterizing positive degree existence on finitely generated submonoids of integral lattices.
- `PaperLib.PositiveDegrees.not_exists_positiveDegrees_halfPlaneWedgeMonoid`,
  `PaperLib.PositiveDegrees.not_fg_halfPlaneWedgeMonoid`, `PaperLib.PositiveDegrees.fg_top_int`,
  `PaperLib.PositiveDegrees.positiveChamber_top_intCastAddHom`,
  `PaperLib.PositiveDegrees.not_exists_rationalFunctional_top_int`,
  `PaperLib.PositiveDegrees.not_salient_hull_top_intCastAddHom`,
  `PaperLib.PositiveDegrees.not_exists_positiveDegrees_top_int`: separating counterexamples for
  non-finitely-generated and non-sharp submonoids.

## References

* [W. Bruns and J. Gubeladze, *Polytopes, Rings, and K-Theory*][bruns_gubeladze2009] (2009),
  Springer, Dordrecht, doi:10.1007/b105283.
* [W. Bruns and J. Herzog, *Cohen-Macaulay Rings*][brunsHerzog1998] (1998), Cambridge Studies in
  Advanced Mathematics 39, Cambridge University Press, doi:10.1017/cbo9780511608681.
* [E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*][miller_sturmfels2005] (2005),
  Springer, New York, doi:10.1007/b138602.

## Tags

positive degrees, dual chamber, pointed cone, integral lattice
-/

public section

namespace PaperLib

namespace AddSubmonoid

open _root_.AddSubmonoid (mem_positiveChamber mem_negativeChamber negativeChamber_eq_preimage_neg)

/-! ### Zero Submonoid, Disjointness, Conic Stability, Pullback, and Cone Salience -/

section ChamberConic

variable {M V : Type*} [AddCommMonoid M] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For the zero submonoid, the strict positive chamber is the entire continuous dual space. -/
theorem positiveChamber_bot (i : M →+ V) :
    (⊥ : AddSubmonoid M).positiveChamber i = Set.univ := by
  ext θ
  simp

/-- For the zero submonoid, the strict negative chamber is the entire continuous dual space. -/
theorem negativeChamber_bot (i : M →+ V) :
    (⊥ : AddSubmonoid M).negativeChamber i = Set.univ := by
  ext θ
  simp

/-- The zero functional belongs to the strict positive chamber if and only if the submonoid is
trivial. -/
theorem zero_mem_positiveChamber_iff {P : AddSubmonoid M} {i : M →+ V} :
    (0 : V →L[ℝ] ℝ) ∈ P.positiveChamber i ↔ P = ⊥ := by
  rw [mem_positiveChamber, eq_bot_iff]
  constructor
  · intro h n hn
    by_contra hn0
    exact (lt_irrefl (0 : ℝ)) (by simpa using h n hn hn0)
  · intro h n hn hn0
    exact (hn0 (h hn)).elim

/-- The zero functional belongs to the strict negative chamber if and only if the submonoid is
trivial. -/
theorem zero_mem_negativeChamber_iff {P : AddSubmonoid M} {i : M →+ V} :
    (0 : V →L[ℝ] ℝ) ∈ P.negativeChamber i ↔ P = ⊥ := by
  rw [negativeChamber_eq_preimage_neg, Set.mem_preimage, neg_zero, zero_mem_positiveChamber_iff]

/-- The strict positive and negative chambers of an additive submonoid are disjoint if and only if
the submonoid is nontrivial. -/
theorem disjoint_positiveChamber_negativeChamber_iff {P : AddSubmonoid M} {i : M →+ V} :
    Disjoint (P.positiveChamber i) (P.negativeChamber i) ↔ P ≠ ⊥ := by
  constructor
  · rintro h rfl
    have h0 : (0 : V →L[ℝ] ℝ) ∈ (⊥ : AddSubmonoid M).positiveChamber i ∧
        (0 : V →L[ℝ] ℝ) ∈ (⊥ : AddSubmonoid M).negativeChamber i := by
      simp [positiveChamber_bot, negativeChamber_bot]
    exact Set.disjoint_left.mp h h0.1 h0.2
  · intro hP
    rw [Set.disjoint_left]
    intro θ hpos hneg
    obtain ⟨n, hn, hn0⟩ : ∃ n ∈ P, n ≠ 0 := by
      by_contra! hall
      exact hP (eq_bot_iff.mpr hall)
    exact lt_asymm ((P.mem_positiveChamber i).mp hpos n hn hn0)
      ((P.mem_negativeChamber i).mp hneg n hn hn0)

/-- Scaling a functional in the strict positive chamber by a positive real number preserves
membership in the strict positive chamber. -/
theorem smul_mem_positiveChamber {P : AddSubmonoid M} {i : M →+ V} {θ : V →L[ℝ] ℝ}
    (hθ : θ ∈ P.positiveChamber i) {c : ℝ} (hc : 0 < c) :
    c • θ ∈ P.positiveChamber i := by
  rw [mem_positiveChamber] at hθ ⊢
  intro n hn hn0
  simp only [smul_apply, smul_eq_mul]
  exact mul_pos hc (hθ n hn hn0)

/-- Scaling a functional in the strict positive chamber by a negative real number places it in the
strict negative chamber. -/
theorem smul_mem_negativeChamber_of_neg {P : AddSubmonoid M} {i : M →+ V} {θ : V →L[ℝ] ℝ}
    (hθ : θ ∈ P.positiveChamber i) {c : ℝ} (hc : c < 0) :
    c • θ ∈ P.negativeChamber i := by
  rw [mem_positiveChamber] at hθ
  rw [mem_negativeChamber]
  intro n hn hn0
  simp only [smul_apply, smul_eq_mul]
  exact mul_neg_of_neg_of_pos hc (hθ n hn hn0)

/-- Adding a continuous functional that is nonnegative on the image of `P` preserves membership in
the strict positive chamber. -/
theorem add_mem_positiveChamber_of_nonneg {P : AddSubmonoid M} {i : M →+ V} {θ η : V →L[ℝ] ℝ}
    (hθ : θ ∈ P.positiveChamber i) (hη : ∀ n ∈ P, 0 ≤ η (i n)) :
    θ + η ∈ P.positiveChamber i := by
  rw [mem_positiveChamber] at hθ ⊢
  intro n hn hn0
  simp only [add_apply]
  exact add_pos_of_pos_of_nonneg (hθ n hn hn0) (hη n hn)

/-- The strict positive chamber is closed under addition. -/
theorem add_mem_positiveChamber {P : AddSubmonoid M} {i : M →+ V} {θ η : V →L[ℝ] ℝ}
    (hθ : θ ∈ P.positiveChamber i) (hη : η ∈ P.positiveChamber i) :
    θ + η ∈ P.positiveChamber i :=
  add_mem_positiveChamber_of_nonneg hθ fun n hn ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact ((P.mem_positiveChamber i).mp hη n hn hn0).le

/-- Scaling a functional in the strict negative chamber by a positive real number preserves
membership in the strict negative chamber. -/
theorem smul_mem_negativeChamber {P : AddSubmonoid M} {i : M →+ V} {θ : V →L[ℝ] ℝ}
    (hθ : θ ∈ P.negativeChamber i) {c : ℝ} (hc : 0 < c) :
    c • θ ∈ P.negativeChamber i := by
  rw [mem_negativeChamber] at hθ ⊢
  intro n hn hn0
  simp only [smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hc (hθ n hn hn0)

/-- Scaling a functional in the strict negative chamber by a negative real number places it in the
strict positive chamber. -/
theorem smul_mem_positiveChamber_of_neg {P : AddSubmonoid M} {i : M →+ V} {θ : V →L[ℝ] ℝ}
    (hθ : θ ∈ P.negativeChamber i) {c : ℝ} (hc : c < 0) :
    c • θ ∈ P.positiveChamber i := by
  rw [mem_negativeChamber] at hθ
  rw [mem_positiveChamber]
  intro n hn hn0
  simp only [smul_apply, smul_eq_mul]
  exact mul_pos_of_neg_of_neg hc (hθ n hn hn0)

/-- Adding a continuous functional that is nonpositive on the image of `P` preserves membership in
the strict negative chamber. -/
theorem add_mem_negativeChamber_of_nonpos {P : AddSubmonoid M} {i : M →+ V} {θ η : V →L[ℝ] ℝ}
    (hθ : θ ∈ P.negativeChamber i) (hη : ∀ n ∈ P, η (i n) ≤ 0) :
    θ + η ∈ P.negativeChamber i := by
  rw [mem_negativeChamber] at hθ ⊢
  intro n hn hn0
  simp only [add_apply]
  exact add_neg_of_neg_of_nonpos (hθ n hn hn0) (hη n hn)

/-- The strict negative chamber is closed under addition. -/
theorem add_mem_negativeChamber {P : AddSubmonoid M} {i : M →+ V} {θ η : V →L[ℝ] ℝ}
    (hθ : θ ∈ P.negativeChamber i) (hη : η ∈ P.negativeChamber i) :
    θ + η ∈ P.negativeChamber i :=
  add_mem_negativeChamber_of_nonpos hθ fun n hn ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact ((P.mem_negativeChamber i).mp hη n hn hn0).le

end ChamberConic

section ChamberPullback

variable {M M' V V' : Type*} [AddCommMonoid M] [AddCommMonoid M']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Functorial pullback of the strict positive chamber along an additive homomorphism preserving
nonzero allowed elements and a compatible continuous linear map. -/
theorem comap_mem_positiveChamber {P : AddSubmonoid M} {Q : AddSubmonoid M'}
    {i : M →+ V} {i' : M' →+ V'} (u : M →+ M') (L : V →L[ℝ] V')
    (hL : ∀ m, L (i m) = i' (u m)) (hu : ∀ m ∈ P, m ≠ 0 → u m ∈ Q ∧ u m ≠ 0)
    {θ' : V' →L[ℝ] ℝ} (hθ' : θ' ∈ Q.positiveChamber i') :
    θ'.comp L ∈ P.positiveChamber i := by
  rw [mem_positiveChamber] at hθ' ⊢
  intro m hm hm0
  obtain ⟨humQ, hum0⟩ := hu m hm hm0
  simp only [ContinuousLinearMap.comp_apply, hL]
  exact hθ' (u m) humQ hum0

/-- Functorial pullback of the strict negative chamber along an additive homomorphism preserving
nonzero allowed elements and a compatible continuous linear map. -/
theorem comap_mem_negativeChamber {P : AddSubmonoid M} {Q : AddSubmonoid M'}
    {i : M →+ V} {i' : M' →+ V'} (u : M →+ M') (L : V →L[ℝ] V')
    (hL : ∀ m, L (i m) = i' (u m)) (hu : ∀ m ∈ P, m ≠ 0 → u m ∈ Q ∧ u m ≠ 0)
    {θ' : V' →L[ℝ] ℝ} (hθ' : θ' ∈ Q.negativeChamber i') :
    θ'.comp L ∈ P.negativeChamber i := by
  rw [mem_negativeChamber] at hθ' ⊢
  intro m hm hm0
  obtain ⟨humQ, hum0⟩ := hu m hm hm0
  simp only [ContinuousLinearMap.comp_apply, hL]
  exact hθ' (u m) humQ hum0

end ChamberPullback

section ConeSalience

variable {M V : Type*} [AddCommMonoid M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : AddSubmonoid M} {i : M →+ V}

/-- Every functional in the strict positive chamber is strictly positive on every nonzero vector in
the real pointed cone generated by the image of `P`. -/
theorem pos_of_mem_hull_image {θ : V →L[ℝ] ℝ} (hθ : θ ∈ P.positiveChamber i) {v : V}
    (hv : v ∈ PointedCone.hull ℝ (i '' (P : Set M))) (hv0 : v ≠ 0) :
    0 < θ v := by
  rw [mem_positiveChamber] at hθ
  have hor : ∀ {w : V}, w ∈ PointedCone.hull ℝ (i '' (P : Set M)) → w = 0 ∨ 0 < θ w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨n, hn, rfl⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl (map_zero i)
      · exact Or.inr (hθ n hn hn0)
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
      rcases hx with rfl | hx
      · simpa using hy
      · rcases hy with rfl | hy
        · simpa using Or.inr hx
        · exact Or.inr (by rw [map_add]; exact add_pos hx hy)
    | smul c x _ hx =>
      rcases eq_or_lt_of_le (c.property : (0 : ℝ) ≤ c) with hc0 | hcpos
      · left
        change (c : ℝ) • x = 0
        rw [← hc0, zero_smul]
      · rcases hx with rfl | hx
        · exact Or.inl (smul_zero c)
        · right
          change 0 < θ ((c : ℝ) • x)
          rw [map_smul, smul_eq_mul]
          exact mul_pos hcpos hx
  exact (hor hv).resolve_left hv0

/-- Every functional in the strict negative chamber is strictly negative on every nonzero vector in
the real pointed cone generated by the image of `P`. -/
theorem neg_of_mem_hull_image {θ : V →L[ℝ] ℝ} (hθ : θ ∈ P.negativeChamber i) {v : V}
    (hv : v ∈ PointedCone.hull ℝ (i '' (P : Set M))) (hv0 : v ≠ 0) :
    θ v < 0 := by
  have hneg : -θ ∈ P.positiveChamber i := by
    rwa [← Set.mem_preimage, ← negativeChamber_eq_preimage_neg]
  have hpos : 0 < (-θ) v := pos_of_mem_hull_image hneg hv hv0
  simpa using hpos

/-- Whenever the strict positive chamber is nonempty, the real pointed cone generated by `i '' P`
is salient, without requiring finite generation of `P`, finite dimensionality of `V`, or
injectivity of `i`. -/
theorem salient_hull_image_of_positiveChamber_nonempty (h : (P.positiveChamber i).Nonempty) :
    (PointedCone.hull ℝ (i '' (P : Set M)) : ConvexCone ℝ V).Salient := by
  obtain ⟨θ, hθ⟩ := h
  intro v hv hv0 hneg
  have hpos : 0 < θ v := pos_of_mem_hull_image hθ hv hv0
  have hneg_pos : 0 < θ (-v) := pos_of_mem_hull_image hθ hneg (neg_ne_zero.mpr hv0)
  rw [map_neg] at hneg_pos
  linarith

/-- Whenever the strict negative chamber is nonempty, the real pointed cone generated by `i '' P`
is salient. -/
theorem salient_hull_image_of_negativeChamber_nonempty (h : (P.negativeChamber i).Nonempty) :
    (PointedCone.hull ℝ (i '' (P : Set M)) : ConvexCone ℝ V).Salient := by
  obtain ⟨θ, hθ⟩ := h
  refine salient_hull_image_of_positiveChamber_nonempty ⟨-θ, ?_⟩
  rwa [← Set.mem_preimage, ← negativeChamber_eq_preimage_neg]

end ConeSalience

end AddSubmonoid

namespace PositiveDegrees

open TauCeti (PositiveDegrees PositiveDegreeMap)

/-! ### Distinguished Degree Points, Chamber Pullbacks, and the Four-Way Equivalence -/

section IntegralLattice

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V}

/-- For a positive degree structure on an integral lattice, the distinguished continuous degree
functional defines a rational linear functional relative to the lattice. -/
theorem isRationalFunctional_degreePoint (d : PositiveDegrees N)
    (h : TauCeti.Toric.IsIntegralLattice i) :
    TauCeti.Toric.IsRationalFunctional h (d.degreePoint h).toLinearMap := by
  have heq : (d.degreePoint h).toLinearMap = h.realCharacter d.degree :=
    h.eq_realCharacter fun n ↦ d.degreePoint_apply h n
  rw [heq]
  exact TauCeti.Toric.IsRationalFunctional.realCharacter h d.degree.toIntLinearMap

/-- On an integral lattice, the strict positive chamber of a positive degree structure is
nonempty. -/
theorem positiveChamber_nonempty (d : PositiveDegrees N)
    (h : TauCeti.Toric.IsIntegralLattice i) :
    (d.monoid.positiveChamber i).Nonempty :=
  ⟨d.degreePoint h, d.degreePoint_mem_positiveChamber h⟩

/-- On an integral lattice, the strict negative chamber of a positive degree structure is
nonempty. -/
theorem negativeChamber_nonempty (d : PositiveDegrees N)
    (h : TauCeti.Toric.IsIntegralLattice i) :
    (d.monoid.negativeChamber i).Nonempty :=
  ⟨-d.degreePoint h, d.neg_degreePoint_mem_negativeChamber h⟩

/-- On an integral lattice, the real pointed cone generated by the allowed monoid of any positive
degree structure is salient. -/
theorem salient_hull_monoid (d : PositiveDegrees N)
    (h : TauCeti.Toric.IsIntegralLattice i) :
    (PointedCone.hull ℝ (i '' (d.monoid : Set N)) : ConvexCone ℝ V).Salient :=
  AddSubmonoid.salient_hull_image_of_positiveChamber_nonempty (positiveChamber_nonempty d h)

/-- When the allowed monoid is finitely generated, the strict positive chamber is a topological
neighborhood of the distinguished degree point. -/
theorem positiveChamber_mem_nhds_degreePoint (d : PositiveDegrees N)
    (h : TauCeti.Toric.IsIntegralLattice i) (hP : d.monoid.FG) :
    d.monoid.positiveChamber i ∈ nhds (d.degreePoint h) :=
  (d.monoid.isOpen_positiveChamber i hP).mem_nhds (d.degreePoint_mem_positiveChamber h)

/-- When the allowed monoid is finitely generated, the strict negative chamber is a topological
neighborhood of the negated distinguished degree point. -/
theorem negativeChamber_mem_nhds_neg_degreePoint (d : PositiveDegrees N)
    (h : TauCeti.Toric.IsIntegralLattice i) (hP : d.monoid.FG) :
    d.monoid.negativeChamber i ∈ nhds (-d.degreePoint h) :=
  (d.monoid.isOpen_negativeChamber i hP).mem_nhds (d.neg_degreePoint_mem_negativeChamber h)

end IntegralLattice

section PositiveDegreeMapPullback

variable {N N' V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i : N →+ V} {i' : N' →+ V'}

/-- A morphism of positive degree structures from an integral lattice into an ambient additive
group embedded in a real normed space pulls back the target strict positive chamber into the
source strict positive chamber via the continuous real extension of its underlying additive
homomorphism. -/
theorem comp_extend_mem_positiveChamber (h : TauCeti.Toric.IsIntegralLattice i)
    {d : PositiveDegrees N} {e : PositiveDegrees N'}
    (T : PositiveDegreeMap d e) {θ' : V' →L[ℝ] ℝ} (hθ' : θ' ∈ e.monoid.positiveChamber i') :
    have := h.finiteDimensional
    θ'.comp (h.extend i' T.toAddMonoidHom).toContinuousLinearMap ∈
      d.monoid.positiveChamber i := by
  let _ := h.finiteDimensional
  refine AddSubmonoid.comap_mem_positiveChamber T.toAddMonoidHom
    (h.extend i' T.toAddMonoidHom).toContinuousLinearMap
    (fun m ↦ h.extend_apply i' T.toAddMonoidHom m)
    (fun m hm hm0 ↦ ⟨T.map_mem hm, T.map_ne_zero hm hm0⟩) hθ'

/-- A morphism of positive degree structures from an integral lattice into an ambient additive
group embedded in a real normed space pulls back the target strict negative chamber into the
source strict negative chamber via the continuous real extension of its underlying additive
homomorphism. -/
theorem comp_extend_mem_negativeChamber (h : TauCeti.Toric.IsIntegralLattice i)
    {d : PositiveDegrees N} {e : PositiveDegrees N'}
    (T : PositiveDegreeMap d e) {θ' : V' →L[ℝ] ℝ} (hθ' : θ' ∈ e.monoid.negativeChamber i') :
    have := h.finiteDimensional
    θ'.comp (h.extend i' T.toAddMonoidHom).toContinuousLinearMap ∈
      d.monoid.negativeChamber i := by
  let _ := h.finiteDimensional
  refine AddSubmonoid.comap_mem_negativeChamber T.toAddMonoidHom
    (h.extend i' T.toAddMonoidHom).toContinuousLinearMap
    (fun m ↦ h.extend_apply i' T.toAddMonoidHom m)
    (fun m hm hm0 ↦ ⟨T.map_mem hm, T.map_ne_zero hm hm0⟩) hθ'

end PositiveDegreeMapPullback

section FourWayCharacterization

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V}

private lemma exists_positiveDegrees_of_salient_hull (h : TauCeti.Toric.IsIntegralLattice i)
    {P : AddSubmonoid N} (hP : P.FG)
    (hsal : (PointedCone.hull ℝ (i '' (P : Set N)) : ConvexCone ℝ V).Salient) :
    ∃ d : PositiveDegrees N, d.monoid = P := by
  -- Step 1: Choose a ℤ-basis of N and embed N into ℚ^ι compatibly with i : N →+ V.
  let _ := h.free
  let _ := h.finite
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ N
  let b : Module.Basis ι ℤ N := Module.Free.chooseBasis ℤ N
  let ιℚ : N →+ (ι → ℚ) :=
    { toFun := fun n j ↦ (b.repr n j : ℚ)
      map_zero' := by ext j; simp
      map_add' := fun x y ↦ by ext j; simp }
  let E : (ι → ℚ) →+ V :=
    { toFun := fun u ↦ ∑ j : ι, (u j : ℝ) • i (b j)
      map_zero' := by simp
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib] }
  have hE_smul (q : ℚ) (u : ι → ℚ) : E (q • u) = (q : ℝ) • E u := by
    simp only [E, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Rat.cast_mul, Finset.smul_sum, mul_smul]
  have hE_apply (n : N) : E (ιℚ n) = i n := by
    have hb : ∑ j : ι, b.repr n j • b j = n := b.sum_repr n
    calc
      E (ιℚ n) = ∑ j : ι, ((b.repr n j : ℚ) : ℝ) • i (b j) := rfl
      _ = ∑ j : ι, (b.repr n j : ℝ) • i (b j) := by simp
      _ = ∑ j : ι, i (b.repr n j • b j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_zsmul, Int.cast_smul_eq_zsmul]
      _ = i (∑ j : ι, b.repr n j • b j) := (map_sum i _ _).symm
      _ = i n := congrArg i hb
  -- Step 2: Build the finitely generated ℚ-cone C₀ from nonzero generators of P and push into V.
  obtain ⟨S₀, hS₀⟩ := AddSubmonoid.isAddFG_iff.mp hP
  let S : Finset N := S₀.erase 0
  let C₀ : PointedCone ℚ (ι → ℚ) :=
    PointedCone.hull ℚ ((S.image ιℚ : Finset (ι → ℚ)) : Set (ι → ℚ))
  have hC₀_fg : C₀.FG := Submodule.fg_span (Finset.finite_toSet _)
  have hE_mem : ∀ u ∈ C₀, E u ∈ PointedCone.hull ℝ (i '' (P : Set N)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      have hsP : s ∈ P := hS₀ ▸ AddSubmonoid.subset_closure (Finset.mem_of_mem_erase hs)
      rw [hE_apply]
      exact PointedCone.subset_hull ⟨s, hsP, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have hc : (0 : ℝ) ≤ (c : ℚ) := Rat.cast_nonneg.mpr c.property
      change E ((c : ℚ) • x) ∈ _
      rw [hE_smul]
      exact PointedCone.smul_mem _ hc hx
  -- Step 3: Use salience in V and finite cone duality over ℚ to separate each generator s ∈ S.
  have hsep : ∀ s ∈ S, ∃ φ : Module.Dual ℚ (ι → ℚ),
      (∀ u ∈ C₀, 0 ≤ φ u) ∧ 0 < φ (ιℚ s) := by
    intro s hs
    have hs0 : s ≠ 0 := Finset.ne_of_mem_erase hs
    have his0 : i s ≠ 0 := fun his ↦ hs0 (h.injective (his.trans (map_zero i).symm))
    have hsP : s ∈ P := hS₀ ▸ AddSubmonoid.subset_closure (Finset.mem_of_mem_erase hs)
    have his_mem : i s ∈ PointedCone.hull ℝ (i '' (P : Set N)) :=
      PointedCone.subset_hull ⟨s, hsP, rfl⟩
    have hnot : -ιℚ s ∉ C₀ := by
      intro hneg
      have hEneg : E (-ιℚ s) ∈ PointedCone.hull ℝ (i '' (P : Set N)) := hE_mem _ hneg
      rw [map_neg, hE_apply] at hEneg
      exact hsal (i s) his_mem his0 hEneg
    obtain ⟨φ, hφ_nonneg, hφ_lt⟩ := hC₀_fg.exists_cone_dual_nonneg_and_lt_zero hnot
    refine ⟨φ, hφ_nonneg, ?_⟩
    rw [map_neg] at hφ_lt
    linarith
  choose φ hφ using fun s : S ↦ hsep s.1 s.2
  let Φ : Module.Dual ℚ (ι → ℚ) := ∑ s : S, φ s
  have hΦ_pos : ∀ s ∈ S, 0 < Φ (ιℚ s) := by
    intro s hs
    have hmemC₀ : ιℚ s ∈ C₀ :=
      PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem ιℚ hs))
    simp only [Φ, LinearMap.sum_apply]
    exact Finset.sum_pos' (fun t _ ↦ (hφ t).1 _ hmemC₀) ⟨⟨s, hs⟩, Finset.mem_univ _, (hφ ⟨s, hs⟩).2⟩
  -- Step 4: Clear denominators of Φ on the standard basis to build δ : N →+ ℤ.
  let D : ℕ := ∏ j : ι, (Φ (Pi.single j 1)).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (Φ (Pi.single j 1)).den_pos
  have hD_int : ∀ j : ι, ∃ m : ℤ, (D : ℚ) * Φ (Pi.single j 1) = m := by
    intro j
    have hdvd : (Φ (Pi.single j 1)).den ∣ D :=
      Finset.dvd_prod_of_mem (fun l : ι ↦ (Φ (Pi.single l 1)).den) (Finset.mem_univ j)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : ℤ) * (Φ (Pi.single j 1)).num, ?_⟩
    calc
      (D : ℚ) * Φ (Pi.single j 1) = ((Φ (Pi.single j 1)).den * k : ℕ) * Φ (Pi.single j 1) := by
        rw [hk]
      _ = (k : ℚ) * (Φ (Pi.single j 1) * (Φ (Pi.single j 1)).den) := by push_cast; ring
      _ = (k : ℚ) * (Φ (Pi.single j 1)).num := by rw [Rat.mul_den_eq_num]
      _ = ((k : ℤ) * (Φ (Pi.single j 1)).num : ℤ) := by push_cast; ring
  choose m hm using hD_int
  let δ : N →+ ℤ :=
    { toFun := fun n ↦ ∑ j : ι, b.repr n j * m j
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib] }
  -- Step 5: Verify strict positivity of δ on P \ {0} and package PositiveDegrees.
  have hδ_eq (n : N) : (δ n : ℚ) = (D : ℚ) * Φ (ιℚ n) := by
    have hu : ιℚ n = ∑ j : ι, (b.repr n j : ℚ) • Pi.single j (1 : ℚ) := by
      ext k
      simp [ιℚ, Pi.single_apply]
    rw [hu, map_sum, Finset.mul_sum]
    simp only [δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul, ← mul_assoc, mul_comm (D : ℚ), mul_assoc, hm j]
  have hδ_pos : ∀ n ∈ P, n ≠ 0 → 0 < δ n := by
    have hclosure : AddSubmonoid.closure (S : Set N) = P := by
      simpa [S, Finset.coe_erase] using
        (AddSubmonoid.closure_sdiff_singleton_zero (S₀ : Set N)).trans hS₀
    rw [AddSubmonoid.forall_pos_iff_of_closure_eq hclosure δ]
    intro s hs _
    have hqpos : (0 : ℚ) < (D : ℚ) * Φ (ιℚ s) :=
      mul_pos (Nat.cast_pos.mpr hD_pos) (hΦ_pos s hs)
    rw [← hδ_eq s] at hqpos
    exact_mod_cast hqpos
  exact ⟨{
    monoid := P
    degree := δ
    degree_pos := fun hn hn0 ↦ hδ_pos _ hn hn0
    finite_le := hP.finite_degree_le δ hδ_pos
  }, rfl⟩

/-- Four-way characterization of positive degree existence on a finitely generated additive
submonoid of an integral lattice: existence of a positive degree structure on `N` with allowed
monoid `P`, existence of a strictly positive rational linear functional, nonemptiness of the strict
positive chamber, and salience of the generated real pointed cone are all equivalent. -/
theorem exists_positiveDegrees_tfae (h : TauCeti.Toric.IsIntegralLattice i)
    {P : AddSubmonoid N} (hP : P.FG) :
    List.TFAE
      [∃ d : PositiveDegrees N, d.monoid = P,
       ∃ f : Module.Dual ℝ V, TauCeti.Toric.IsRationalFunctional h f ∧
         ∀ n ∈ P, n ≠ 0 → 0 < f (i n),
       (P.positiveChamber i).Nonempty,
       (PointedCone.hull ℝ (i '' (P : Set N)) : ConvexCone ℝ V).Salient] := by
  tfae_have 1 → 2
  | ⟨d, hd⟩ => by
    refine ⟨(d.degreePoint h).toLinearMap, isRationalFunctional_degreePoint d h, ?_⟩
    intro n hn hn0
    exact (d.monoid.mem_positiveChamber i).mp (d.degreePoint_mem_positiveChamber h) n
      (hd.symm ▸ hn) hn0
  tfae_have 2 → 3
  | ⟨f, _, hf⟩ => by
    let _ := h.finiteDimensional
    refine ⟨f.toContinuousLinearMap, ?_⟩
    rw [AddSubmonoid.mem_positiveChamber]
    exact hf
  tfae_have 3 → 4 := AddSubmonoid.salient_hull_image_of_positiveChamber_nonempty
  tfae_have 4 → 1 := exists_positiveDegrees_of_salient_hull h hP
  tfae_finish

/-- On a finitely generated submonoid of an integral lattice, a positive degree structure exists if
and only if there exists a rational linear functional strictly positive away from zero. -/
theorem exists_positiveDegrees_iff_exists_rationalFunctional
    (h : TauCeti.Toric.IsIntegralLattice i) {P : AddSubmonoid N} (hP : P.FG) :
    (∃ d : PositiveDegrees N, d.monoid = P) ↔
      ∃ f : Module.Dual ℝ V, TauCeti.Toric.IsRationalFunctional h f ∧
        ∀ n ∈ P, n ≠ 0 → 0 < f (i n) :=
  (exists_positiveDegrees_tfae h hP).out 1 2

/-- On a finitely generated submonoid of an integral lattice, a positive degree structure exists if
and only if the strict positive chamber is nonempty. -/
theorem exists_positiveDegrees_iff_positiveChamber_nonempty
    (h : TauCeti.Toric.IsIntegralLattice i) {P : AddSubmonoid N} (hP : P.FG) :
    (∃ d : PositiveDegrees N, d.monoid = P) ↔ (P.positiveChamber i).Nonempty :=
  (exists_positiveDegrees_tfae h hP).out 1 3

/-- On a finitely generated submonoid of an integral lattice, a positive degree structure exists if
and only if the real pointed cone generated by the submonoid is salient. -/
theorem exists_positiveDegrees_iff_salient_hull
    (h : TauCeti.Toric.IsIntegralLattice i) {P : AddSubmonoid N} (hP : P.FG) :
    (∃ d : PositiveDegrees N, d.monoid = P) ↔
      (PointedCone.hull ℝ (i '' (P : Set N)) : ConvexCone ℝ V).Salient :=
  (exists_positiveDegrees_tfae h hP).out 1 4

end FourWayCharacterization

/-! ### Half-Plane Wedge Counterexample and Finitely Generated Negative Witness -/

section Counterexamples

/-- The half-plane wedge monoid `{(0, 0)} ∪ {(a, b) ∈ ℤ × ℤ | 1 ≤ a}`, which has nonempty strict
positive chamber and salient real cone yet admits no positive degree structure and is not finitely
generated. -/
def halfPlaneWedgeMonoid : AddSubmonoid (ℤ × ℤ) where
  carrier := {n | n = 0 ∨ 1 ≤ n.1}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | hx) (rfl | hy)
    · exact Or.inl (by simp)
    · simpa using Or.inr hy
    · simpa using Or.inr hx
    · exact Or.inr (by dsimp; omega)

/-- Carrier equation for `halfPlaneWedgeMonoid`. -/
theorem halfPlaneWedgeMonoid_def :
    (halfPlaneWedgeMonoid : Set (ℤ × ℤ)) = {n | n = 0 ∨ 1 ≤ n.1} := (rfl)

/-- Membership criterion for `halfPlaneWedgeMonoid`. -/
@[simp, grind =]
theorem mem_halfPlaneWedgeMonoid {n : ℤ × ℤ} :
    n ∈ halfPlaneWedgeMonoid ↔ n = 0 ∨ 1 ≤ n.1 := Iff.rfl

/-- The standard plane lattice embedding `ℤ × ℤ →+ ℝ × ℝ` casting each coordinate to `ℝ`. -/
def stdPlaneIntToReal : ℤ × ℤ →+ ℝ × ℝ :=
  (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

/-- Unfolding equation for `stdPlaneIntToReal`. -/
theorem stdPlaneIntToReal_def :
    stdPlaneIntToReal = (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ) := (rfl)

/-- Coordinate formula for `stdPlaneIntToReal`. -/
@[simp, grind =]
theorem stdPlaneIntToReal_apply (n : ℤ × ℤ) :
    stdPlaneIntToReal n = ((n.1 : ℝ), (n.2 : ℝ)) := (rfl)

/-- The integer cast `ℤ →+ ℝ` is an integral lattice. -/
theorem isIntegralLattice_intCastAddHom :
    TauCeti.Toric.IsIntegralLattice (Int.castAddHom ℝ) :=
  TauCeti.Toric.isIntegralLattice_of_basis (Module.Basis.singleton Unit ℤ)
    (Module.Basis.singleton Unit ℝ) fun _ ↦ by simp

/-- The standard plane embedding `stdPlaneIntToReal : ℤ × ℤ →+ ℝ × ℝ` is an integral lattice. -/
theorem isIntegralLattice_stdPlaneIntToReal :
    TauCeti.Toric.IsIntegralLattice stdPlaneIntToReal :=
  isIntegralLattice_intCastAddHom.prod isIntegralLattice_intCastAddHom

/-- First-coordinate projection belongs to the strict positive chamber of `halfPlaneWedgeMonoid`
under `stdPlaneIntToReal`. -/
theorem fst_mem_positiveChamber_halfPlaneWedgeMonoid :
    ContinuousLinearMap.fst ℝ ℝ ℝ ∈ halfPlaneWedgeMonoid.positiveChamber stdPlaneIntToReal := by
  rw [AddSubmonoid.mem_positiveChamber]
  intro n hn hn0
  rcases mem_halfPlaneWedgeMonoid.mp hn with rfl | h1
  · exact (hn0 rfl).elim
  · simp only [stdPlaneIntToReal_apply, ContinuousLinearMap.coe_fst']
    exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)

/-- The half-plane wedge monoid admits a rational linear functional relative to
`isIntegralLattice_stdPlaneIntToReal` that is strictly positive on every nonzero element. -/
theorem exists_rationalFunctional_halfPlaneWedgeMonoid :
    ∃ f : Module.Dual ℝ (ℝ × ℝ),
      TauCeti.Toric.IsRationalFunctional isIntegralLattice_stdPlaneIntToReal f ∧
        ∀ n ∈ halfPlaneWedgeMonoid, n ≠ 0 → 0 < f (stdPlaneIntToReal n) := by
  refine ⟨LinearMap.fst ℝ ℝ ℝ, ?_, ?_⟩
  · have heq : LinearMap.fst ℝ ℝ ℝ =
        isIntegralLattice_stdPlaneIntToReal.realCharacter (AddMonoidHom.fst ℤ ℤ) :=
      isIntegralLattice_stdPlaneIntToReal.eq_realCharacter fun n ↦ rfl
    rw [heq]
    exact TauCeti.Toric.IsRationalFunctional.realCharacter
      isIntegralLattice_stdPlaneIntToReal (AddMonoidHom.fst ℤ ℤ).toIntLinearMap
  · intro n hn hn0
    exact (halfPlaneWedgeMonoid.mem_positiveChamber stdPlaneIntToReal).mp
      fst_mem_positiveChamber_halfPlaneWedgeMonoid n hn hn0

/-- The strict positive chamber of `halfPlaneWedgeMonoid` under `stdPlaneIntToReal` is nonempty. -/
theorem positiveChamber_halfPlaneWedgeMonoid_nonempty :
    (halfPlaneWedgeMonoid.positiveChamber stdPlaneIntToReal).Nonempty :=
  ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fst_mem_positiveChamber_halfPlaneWedgeMonoid⟩

/-- The real pointed cone generated by `halfPlaneWedgeMonoid` in `ℝ × ℝ` is salient. -/
theorem salient_hull_halfPlaneWedgeMonoid :
    (PointedCone.hull ℝ (stdPlaneIntToReal '' (halfPlaneWedgeMonoid : Set (ℤ × ℤ))) :
      ConvexCone ℝ (ℝ × ℝ)).Salient :=
  AddSubmonoid.salient_hull_image_of_positiveChamber_nonempty
    positiveChamber_halfPlaneWedgeMonoid_nonempty

/-- No positive degree structure on `ℤ × ℤ` has `halfPlaneWedgeMonoid` as its allowed monoid,
showing that finite generation cannot be dropped in `exists_positiveDegrees_tfae`. -/
theorem not_exists_positiveDegrees_halfPlaneWedgeMonoid :
    ¬ ∃ d : PositiveDegrees (ℤ × ℤ), d.monoid = halfPlaneWedgeMonoid := by
  rintro ⟨d, hd⟩
  let α : ℤ := d.degree (1, 0)
  let β : ℤ := d.degree (0, 1)
  have hdeg (b : ℤ) : d.degree (1, b) = α + b * β := by
    have heq : ((1 : ℤ), b) = (1, 0) + b • (0, 1) := by ext <;> simp
    rw [heq, map_add, map_zsmul, zsmul_eq_mul]
    rfl
  have hpos (b : ℤ) : 0 < α + b * β := by
    rw [← hdeg b]
    apply d.degree_pos
    · rw [hd, mem_halfPlaneWedgeMonoid]
      exact Or.inr le_rfl
    · intro h0
      have := congrArg Prod.fst h0
      norm_num at this
  have hβ : β = 0 := by
    rcases lt_trichotomy β 0 with hlt | h0 | hgt
    · have := hpos (|α| + 1)
      nlinarith [le_abs_self α, abs_nonneg α, show β ≤ -1 by omega]
    · exact h0
    · have := hpos (-(|α| + 1))
      nlinarith [le_abs_self α, abs_nonneg α, show 1 ≤ β by omega]
  have hinj : Function.Injective (fun k : ℕ ↦ ((1 : ℤ), (k : ℤ))) := fun k₁ k₂ h ↦
    Int.ofNat.inj (congrArg Prod.snd h)
  have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  apply hinf.not_finite
  refine (d.finite_le α.toNat).of_injOn (f := fun k : ℕ ↦ ((1 : ℤ), (k : ℤ))) ?_ hinj.injOn
  intro k _
  refine ⟨by rw [hd, mem_halfPlaneWedgeMonoid]; exact Or.inr le_rfl, ?_⟩
  rw [hdeg (k : ℤ), hβ, mul_zero, add_zero]
  exact Int.self_le_toNat α

/-- The half-plane wedge monoid is not finitely generated as an additive submonoid of `ℤ × ℤ`. -/
theorem not_fg_halfPlaneWedgeMonoid : ¬ halfPlaneWedgeMonoid.FG := by
  intro hfg
  exact not_exists_positiveDegrees_halfPlaneWedgeMonoid
    ((exists_positiveDegrees_iff_positiveChamber_nonempty
      isIntegralLattice_stdPlaneIntToReal hfg).mpr
      positiveChamber_halfPlaneWedgeMonoid_nonempty)

/-- The full integer lattice `(⊤ : AddSubmonoid ℤ)` is finitely generated as an additive
submonoid. -/
theorem fg_top_int : (⊤ : AddSubmonoid ℤ).FG := by
  refine AddSubmonoid.isAddFG_iff.mpr ⟨({1, -1} : Finset ℤ), le_antisymm le_top ?_⟩
  intro n _
  have h1 : (1 : ℤ) ∈ AddSubmonoid.closure (({1, -1} : Finset ℤ) : Set ℤ) :=
    AddSubmonoid.subset_closure (by simp)
  have hm1 : (-1 : ℤ) ∈ AddSubmonoid.closure (({1, -1} : Finset ℤ) : Set ℤ) :=
    AddSubmonoid.subset_closure (by simp)
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using (AddSubmonoid.closure (({1, -1} : Finset ℤ) : Set ℤ)).nsmul_mem h1 k
  · simpa using (AddSubmonoid.closure (({1, -1} : Finset ℤ) : Set ℤ)).nsmul_mem hm1 k

/-- On the nontrivial finitely generated monoid `(⊤ : AddSubmonoid ℤ)`, the strict positive chamber
under `Int.castAddHom ℝ` is empty. -/
theorem positiveChamber_top_intCastAddHom :
    (⊤ : AddSubmonoid ℤ).positiveChamber (Int.castAddHom ℝ) = ∅ := by
  ext θ
  simp only [AddSubmonoid.mem_positiveChamber, AddSubmonoid.mem_top, forall_true_left,
    Set.mem_empty_iff_false, iff_false, not_forall]
  by_cases h1 : 0 < θ (Int.castAddHom ℝ 1)
  · refine ⟨-1, by decide, ?_⟩
    rw [map_neg, map_neg]
    linarith
  · exact ⟨1, by decide, h1⟩

/-- On `(⊤ : AddSubmonoid ℤ)`, no rational functional relative to `isIntegralLattice_intCastAddHom`
is strictly positive away from zero. -/
theorem not_exists_rationalFunctional_top_int :
    ¬ ∃ f : Module.Dual ℝ ℝ,
      TauCeti.Toric.IsRationalFunctional isIntegralLattice_intCastAddHom f ∧
        ∀ n ∈ (⊤ : AddSubmonoid ℤ), n ≠ 0 → 0 < f (Int.castAddHom ℝ n) := by
  intro hrat
  have hne : ((⊤ : AddSubmonoid ℤ).positiveChamber (Int.castAddHom ℝ)).Nonempty :=
    ((exists_positiveDegrees_tfae isIntegralLattice_intCastAddHom fg_top_int).out 2 3).mp hrat
  simp [positiveChamber_top_intCastAddHom] at hne

/-- The real pointed cone generated by `(⊤ : AddSubmonoid ℤ)` under `Int.castAddHom ℝ` is not
salient. -/
theorem not_salient_hull_top_intCastAddHom :
    ¬ (PointedCone.hull ℝ (Int.castAddHom ℝ '' ((⊤ : AddSubmonoid ℤ) : Set ℤ)) :
      ConvexCone ℝ ℝ).Salient := by
  intro hsal
  have h1 : (1 : ℝ) ∈ PointedCone.hull ℝ (Int.castAddHom ℝ '' ((⊤ : AddSubmonoid ℤ) : Set ℤ)) :=
    PointedCone.subset_hull ⟨1, trivial, by simp⟩
  have hm1 : (-1 : ℝ) ∈ PointedCone.hull ℝ (Int.castAddHom ℝ '' ((⊤ : AddSubmonoid ℤ) : Set ℤ)) :=
    PointedCone.subset_hull ⟨-1, trivial, by simp⟩
  exact hsal 1 h1 one_ne_zero hm1

/-- No positive degree structure on `ℤ` has `(⊤ : AddSubmonoid ℤ)` as its allowed monoid. -/
theorem not_exists_positiveDegrees_top_int :
    ¬ ∃ d : PositiveDegrees ℤ, d.monoid = ⊤ := by
  rintro ⟨d, hd⟩
  have h1 : (1 : ℤ) ∈ d.monoid := by simp [hd]
  have hm1 : (-1 : ℤ) ∈ d.monoid := by simp [hd]
  have := d.eq_zero_of_mem_of_neg_mem h1 hm1
  omega

end Counterexamples

end PositiveDegrees

end PaperLib
