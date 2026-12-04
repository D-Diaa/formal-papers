module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Finset.Sort

/-!
# Incidence Bounds for Translates of Strictly Convex Planar Curves

Establishes the single-intersection theorem and Szemerédi–Trotter-type planar incidence and
rich-point bounds for translates of strictly convex graphs $y = f(x)$ in
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms via Székely's Crossing Lemma argument built
on `SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber`.

## Main declarations

- **Planar graph curves and strictly convex chord uniqueness**:
  `EuclideanSpace.planarGraphCurve`, `EuclideanSpace.planarGraphCurve_def`,
  `EuclideanSpace.planarGraphCurve_apply_zero`, `EuclideanSpace.planarGraphCurve_apply_one`,
  `EuclideanSpace.planarGraphCurve_injective`, `EuclideanSpace.continuous_planarGraphCurve`,
  `EuclideanSpace.planarGraphCurve_sub_eq_iff`.
- **Curve translates and single-intersection property**:
  `EuclideanSpace.IsOnCurveTranslate`, `EuclideanSpace.isOnCurveTranslate_def`,
  `EuclideanSpace.isOnCurveTranslate_iff`, `EuclideanSpace.isOnCurveTranslate_iff_exists`,
  `EuclideanSpace.eq_of_isOnCurveTranslate_of_ne`.
- **Curve-translate incidences, multiplicity, rich points, and combinatorial API**:
  `EuclideanSpace.curveTranslateIncidences`, `EuclideanSpace.curveTranslateIncidences_def`,
  `EuclideanSpace.curveTranslateMultiplicity`, `EuclideanSpace.curveTranslateMultiplicity_def`,
  `EuclideanSpace.richCurveTranslatePoints`, `EuclideanSpace.richCurveTranslatePoints_def`,
  `EuclideanSpace.mem_richCurveTranslatePoints_iff`,
  `EuclideanSpace.curveTranslateIncidences_empty_left`,
  `EuclideanSpace.curveTranslateIncidences_empty_right`,
  `EuclideanSpace.curveTranslateIncidences_singleton_left`,
  `EuclideanSpace.curveTranslateIncidences_singleton_right`,
  `EuclideanSpace.curveTranslateIncidences_eq_sum_points`,
  `EuclideanSpace.curveTranslateIncidences_eq_sum_curves`,
  `EuclideanSpace.curveTranslateIncidences_mono`,
  `EuclideanSpace.curveTranslateIncidences_union_left_le`,
  `EuclideanSpace.curveTranslateIncidences_union_right_le`,
  `EuclideanSpace.curveTranslateIncidences_le_card_mul_card`.
- **Székely curve-translate incidence theorem and rich-point bound**:
  `EuclideanSpace.curveTranslateIncidences_le`,
  `EuclideanSpace.card_richPoints_curveTranslate_le`.
- **Non-vacuity and sharpness witnesses**:
  `EuclideanSpace.exists_curveTranslateIncidences_parabola_witness`,
  `EuclideanSpace.exists_not_strictConvexOn_two_intersections`.
-/

public section

namespace EuclideanSpace

open scoped unitInterval

/-! ### 1. Planar Graph Curve and Strictly Convex Chord Uniqueness -/

/-- The planar graph curve $t \mapsto (t, f(t))$ in `EuclideanSpace ℝ (Fin 2)` associated to a
real-valued function `f : ℝ → ℝ`. -/
noncomputable def planarGraphCurve (f : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, f t]

/-- Definitional expansion of `EuclideanSpace.planarGraphCurve`. -/
theorem planarGraphCurve_def (f : ℝ → ℝ) (t : ℝ) :
    planarGraphCurve f t = WithLp.toLp 2 ![t, f t] := by rfl

@[simp, grind =]
theorem planarGraphCurve_apply_zero (f : ℝ → ℝ) (t : ℝ) :
    planarGraphCurve f t 0 = t := by rfl

@[simp, grind =]
theorem planarGraphCurve_apply_one (f : ℝ → ℝ) (t : ℝ) :
    planarGraphCurve f t 1 = f t := by rfl

/-- The planar graph curve parameterization `planarGraphCurve f` is injective for every
`f : ℝ → ℝ`. -/
theorem planarGraphCurve_injective (f : ℝ → ℝ) :
    Function.Injective (planarGraphCurve f) := by
  intro s t h
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h

/-- If `f : ℝ → ℝ` is continuous, then `planarGraphCurve f` is continuous into
`EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_planarGraphCurve {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (planarGraphCurve f) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_id
  · exact hf

private lemma continuous_of_strictConvexOn_univ {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) : Continuous f :=
  continuousOn_univ.mp (by simpa using hf.convexOn.continuousOn_interior)

private lemma strictMono_add_const_sub {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {h : ℝ} (hh : 0 < h) : StrictMono (fun x ↦ f (x + h) - f x) := by
  intro x y hxy
  set D : ℝ := (y - x) + h
  have hD : 0 < D := by positivity
  set a : ℝ := (y - x) / D
  set b : ℝ := h / D
  have ha : 0 < a := div_pos (sub_pos.mpr hxy) hD
  have hb : 0 < b := div_pos hh hD
  have hab : a + b = 1 := by
    dsimp only [a, b, D]; rw [← add_div, div_self hD.ne']
  have hne : x ≠ y + h := by linarith
  have hc1 : a * x + b * (y + h) = x + h := by
    dsimp only [a, b, D]; field_simp [hD.ne']; ring
  have hc2 : b * x + a * (y + h) = y := by
    dsimp only [a, b, D]; field_simp [hD.ne']; ring
  have h1 : f (x + h) < a * f x + b * f (y + h) := by
    simpa [smul_eq_mul, hc1] using hf.2 trivial trivial hne ha hb hab
  have h2 : f y < b * f x + a * f (y + h) := by
    simpa [smul_eq_mul, hc2] using hf.2 trivial trivial hne hb ha (by linarith)
  have hsum : f (x + h) + f y < (a + b) * f x + (a + b) * f (y + h) := by linarith
  rw [hab, one_mul, one_mul] at hsum
  linarith

/-- **Strictly convex chord uniqueness**: for `f : ℝ → ℝ` strictly convex on `Set.univ` and
ordered parameter pairs `u ≤ u'`, `v ≤ v'`, the chord vectors `planarGraphCurve f u -
planarGraphCurve f u'` and `planarGraphCurve f v - planarGraphCurve f v'` are equal if and only
if both chords are degenerate (`u = u'` and `v = v'`) or their endpoints coincide (`u = v` and
`u' = v'`). -/
theorem planarGraphCurve_sub_eq_iff {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {u u' v v' : ℝ} (hu : u ≤ u') (hv : v ≤ v') :
    planarGraphCurve f u - planarGraphCurve f u' =
      planarGraphCurve f v - planarGraphCurve f v' ↔
      (u = u' ∧ v = v') ∨ (u = v ∧ u' = v') := by
  constructor
  · intro h
    have h0 : u - u' = v - v' := by
      simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    have h1 : f u - f u' = f v - f v' := by
      simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    set d := u' - u
    have hd : 0 ≤ d := sub_nonneg.mpr hu
    have hu' : u' = u + d := by ring
    have hv' : v' = v + d := by linarith
    rcases eq_or_lt_of_le hd with hd0 | hd_pos
    · exact Or.inl ⟨by linarith, by linarith⟩
    · have hfeq : f (u + d) - f u = f (v + d) - f v := by
        rw [← hu', ← hv']; linarith
      have huv : u = v := (strictMono_add_const_sub hf hd_pos).injective hfeq
      exact Or.inr ⟨huv, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · rfl

/-! ### 2. Curve Translates and Single-Intersection Property -/

/-- Predicate expressing that `p : EuclideanSpace ℝ (Fin 2)` lies on the translate by `v` of the
planar graph $y = f(x)$, i.e. $p_1 = v_1 + f(p_0 - v_0)$. -/
def IsOnCurveTranslate (f : ℝ → ℝ) (v p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  p 1 = v 1 + f (p 0 - v 0)

/-- Definitional expansion of `EuclideanSpace.IsOnCurveTranslate`. -/
theorem isOnCurveTranslate_def (f : ℝ → ℝ) (v p : EuclideanSpace ℝ (Fin 2)) :
    IsOnCurveTranslate f v p = (p 1 = v 1 + f (p 0 - v 0)) := by rfl

@[simp, grind =]
theorem isOnCurveTranslate_iff {f : ℝ → ℝ} {v p : EuclideanSpace ℝ (Fin 2)} :
    IsOnCurveTranslate f v p ↔ p 1 = v 1 + f (p 0 - v 0) := by exact Iff.rfl

/-- Decidability of `EuclideanSpace.IsOnCurveTranslate`. -/
noncomputable instance IsOnCurveTranslate.instDecidable
    (f : ℝ → ℝ) (v p : EuclideanSpace ℝ (Fin 2)) :
    Decidable (IsOnCurveTranslate f v p) :=
  inferInstanceAs (Decidable (p 1 = v 1 + f (p 0 - v 0)))

private lemma add_planarGraphCurve_of_isOnCurveTranslate {f : ℝ → ℝ}
    {v p : EuclideanSpace ℝ (Fin 2)} (h : IsOnCurveTranslate f v p) :
    v + planarGraphCurve f (p 0 - v 0) = p := by
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, PiLp.add_apply, planarGraphCurve_apply_one]
    exact (isOnCurveTranslate_iff.mp h).symm

/-- A point `p` lies on the `v`-translate of the graph of `f` if and only if `p` has the form
`v + planarGraphCurve f t` for some real parameter `t`. -/
theorem isOnCurveTranslate_iff_exists {f : ℝ → ℝ} {v p : EuclideanSpace ℝ (Fin 2)} :
    IsOnCurveTranslate f v p ↔ ∃ t : ℝ, v + planarGraphCurve f t = p := by
  constructor
  · exact fun h ↦ ⟨p 0 - v 0, add_planarGraphCurve_of_isOnCurveTranslate h⟩
  · rintro ⟨t, rfl⟩; simp

/-- **Single-intersection theorem for strictly convex curve translates**: if `f : ℝ → ℝ` is
strictly convex on `Set.univ`, then two distinct points `p ≠ q` cannot simultaneously lie on two
distinct curve translates `v` and `w`; any two translates containing both `p` and `q` are equal. -/
theorem eq_of_isOnCurveTranslate_of_ne {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {v w p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (hvp : IsOnCurveTranslate f v p) (hvq : IsOnCurveTranslate f v q)
    (hwp : IsOnCurveTranslate f w p) (hwq : IsOnCurveTranslate f w q) : v = w := by
  set t₁ := p 0 - v 0
  set t₂ := q 0 - v 0
  set s₁ := p 0 - w 0
  set s₂ := q 0 - w 0
  have hpv : v + planarGraphCurve f t₁ = p := add_planarGraphCurve_of_isOnCurveTranslate hvp
  have hqv : v + planarGraphCurve f t₂ = q := add_planarGraphCurve_of_isOnCurveTranslate hvq
  have hpw : w + planarGraphCurve f s₁ = p := add_planarGraphCurve_of_isOnCurveTranslate hwp
  have hqw : w + planarGraphCurve f s₂ = q := add_planarGraphCurve_of_isOnCurveTranslate hwq
  have ht_ne : t₁ ≠ t₂ := fun h ↦ hpq (by rw [← hpv, ← hqv, h])
  have hdiff : s₂ - s₁ = t₂ - t₁ := by dsimp only [t₁, t₂, s₁, s₂]; ring
  have hsub : planarGraphCurve f t₁ - planarGraphCurve f t₂ =
      planarGraphCurve f s₁ - planarGraphCurve f s₂ := by
    calc planarGraphCurve f t₁ - planarGraphCurve f t₂
        = (v + planarGraphCurve f t₁) - (v + planarGraphCurve f t₂) :=
            (add_sub_add_left_eq_sub _ _ v).symm
      _ = p - q := by rw [hpv, hqv]
      _ = (w + planarGraphCurve f s₁) - (w + planarGraphCurve f s₂) := by rw [hpw, hqw]
      _ = planarGraphCurve f s₁ - planarGraphCurve f s₂ := add_sub_add_left_eq_sub _ _ w
  have hts : t₁ = s₁ := by
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have hslt : s₁ < s₂ := by linarith
      rcases (planarGraphCurve_sub_eq_iff hf hlt.le hslt.le).mp hsub with ⟨heq, -⟩ | ⟨heq, -⟩
      · exact (hlt.ne heq).elim
      · exact heq
    · have hsgt : s₂ < s₁ := by linarith
      have hsub' : planarGraphCurve f t₂ - planarGraphCurve f t₁ =
          planarGraphCurve f s₂ - planarGraphCurve f s₁ := by
        rw [← neg_sub (planarGraphCurve f t₁), hsub, neg_sub]
      rcases (planarGraphCurve_sub_eq_iff hf hgt.le hsgt.le).mp hsub' with ⟨heq, -⟩ | ⟨heq, -⟩
      · exact (hgt.ne heq).elim
      · linarith
  exact add_right_cancel (hpv.trans (hts ▸ hpw.symm))

/-! ### 3. Incidence Counter, Multiplicity, Rich Points, and Combinatorial API -/

/-- Number of incidences between a finite point set `P` and a finite set `C` of translation
vectors for the graph $y = f(x)$, counting `{(p, v) ∈ P ×ˢ C | IsOnCurveTranslate f v p}`. -/
noncomputable def curveTranslateIncidences (f : ℝ → ℝ)
    (P C : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  ((P ×ˢ C).filter fun pc ↦ IsOnCurveTranslate f pc.2 pc.1).card

/-- Definitional expansion of `EuclideanSpace.curveTranslateIncidences`. -/
theorem curveTranslateIncidences_def (f : ℝ → ℝ) (P C : Finset (EuclideanSpace ℝ (Fin 2))) :
    curveTranslateIncidences f P C =
      ((P ×ˢ C).filter fun pc ↦ IsOnCurveTranslate f pc.2 pc.1).card := by
  rfl

/-- Multiplicity of a point `p` with respect to a finite family `C` of translates of the graph of
`f`, counting `{v ∈ C | IsOnCurveTranslate f v p}`. -/
noncomputable def curveTranslateMultiplicity (f : ℝ → ℝ)
    (C : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  (C.filter fun v ↦ IsOnCurveTranslate f v p).card

/-- Definitional expansion of `EuclideanSpace.curveTranslateMultiplicity`. -/
theorem curveTranslateMultiplicity_def (f : ℝ → ℝ)
    (C : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :
    curveTranslateMultiplicity f C p =
      (C.filter fun v ↦ IsOnCurveTranslate f v p).card := by
  rfl

/-- Finite subset of `r`-rich points in `P` incident to at least `r` translates in `C`. -/
noncomputable def richCurveTranslatePoints (f : ℝ → ℝ)
    (P C : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  P.filter fun p ↦ r ≤ (curveTranslateMultiplicity f C p : ℝ)

/-- Definitional expansion of `EuclideanSpace.richCurveTranslatePoints`. -/
theorem richCurveTranslatePoints_def (f : ℝ → ℝ)
    (P C : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    richCurveTranslatePoints f P C r =
      P.filter fun p ↦ r ≤ (curveTranslateMultiplicity f C p : ℝ) := by
  rfl

@[simp, grind =]
theorem mem_richCurveTranslatePoints_iff {f : ℝ → ℝ}
    {P C : Finset (EuclideanSpace ℝ (Fin 2))} {r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ richCurveTranslatePoints f P C r ↔
      p ∈ P ∧ r ≤ (curveTranslateMultiplicity f C p : ℝ) := by
  simp [richCurveTranslatePoints_def]

@[simp, grind =]
theorem curveTranslateIncidences_empty_left (f : ℝ → ℝ)
    (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    curveTranslateIncidences f ∅ C = 0 := by
  simp [curveTranslateIncidences_def]

@[simp, grind =]
theorem curveTranslateIncidences_empty_right (f : ℝ → ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    curveTranslateIncidences f P ∅ = 0 := by
  simp [curveTranslateIncidences_def]

/-- Fiber-sum expansion of `curveTranslateIncidences` summing multiplicities over `p ∈ P`. -/
theorem curveTranslateIncidences_eq_sum_points (f : ℝ → ℝ)
    (P C : Finset (EuclideanSpace ℝ (Fin 2))) :
    curveTranslateIncidences f P C = ∑ p ∈ P, curveTranslateMultiplicity f C p := by
  rw [curveTranslateIncidences_def, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [curveTranslateMultiplicity_def, Finset.card_filter]

/-- Fiber-sum expansion of `curveTranslateIncidences` summing over curve translates `v ∈ C`. -/
theorem curveTranslateIncidences_eq_sum_curves (f : ℝ → ℝ)
    (P C : Finset (EuclideanSpace ℝ (Fin 2))) :
    curveTranslateIncidences f P C =
      ∑ v ∈ C, (P.filter fun p ↦ IsOnCurveTranslate f v p).card := by
  rw [curveTranslateIncidences_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_filter]

@[simp, grind =]
theorem curveTranslateIncidences_singleton_left (f : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (C : Finset (EuclideanSpace ℝ (Fin 2))) :
    curveTranslateIncidences f {p} C = curveTranslateMultiplicity f C p := by
  rw [curveTranslateIncidences_eq_sum_points, Finset.sum_singleton]

@[simp, grind =]
theorem curveTranslateIncidences_singleton_right (f : ℝ → ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    curveTranslateIncidences f P {v} = (P.filter fun p ↦ IsOnCurveTranslate f v p).card := by
  rw [curveTranslateIncidences_eq_sum_curves, Finset.sum_singleton]

/-- Monotonicity of `curveTranslateIncidences` in both finite sets. -/
theorem curveTranslateIncidences_mono {f : ℝ → ℝ}
    {P₁ P₂ C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hP : P₁ ⊆ P₂) (hC : C₁ ⊆ C₂) :
    curveTranslateIncidences f P₁ C₁ ≤ curveTranslateIncidences f P₂ C₂ := by
  rw [curveTranslateIncidences_def, curveTranslateIncidences_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP hC))

/-- Subadditivity of `curveTranslateIncidences` under finite unions of point sets. -/
theorem curveTranslateIncidences_union_left_le (f : ℝ → ℝ)
    (P₁ P₂ C : Finset (EuclideanSpace ℝ (Fin 2))) :
    curveTranslateIncidences f (P₁ ∪ P₂) C ≤
      curveTranslateIncidences f P₁ C + curveTranslateIncidences f P₂ C := by
  rw [curveTranslateIncidences_eq_sum_curves, curveTranslateIncidences_eq_sum_curves,
    curveTranslateIncidences_eq_sum_curves, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Subadditivity of `curveTranslateIncidences` under finite unions of curve-translate sets. -/
theorem curveTranslateIncidences_union_right_le (f : ℝ → ℝ)
    (P C₁ C₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
    curveTranslateIncidences f P (C₁ ∪ C₂) ≤
      curveTranslateIncidences f P C₁ + curveTranslateIncidences f P C₂ := by
  have hmul : ∀ p : EuclideanSpace ℝ (Fin 2),
      curveTranslateMultiplicity f (C₁ ∪ C₂) p ≤
        curveTranslateMultiplicity f C₁ p + curveTranslateMultiplicity f C₂ p := fun p ↦ by
    rw [curveTranslateMultiplicity_def, curveTranslateMultiplicity_def,
      curveTranslateMultiplicity_def]
    have hfilt : ((C₁ ∪ C₂).filter fun v ↦ IsOnCurveTranslate f v p) ⊆
        (C₁.filter fun v ↦ IsOnCurveTranslate f v p) ∪
          (C₂.filter fun v ↦ IsOnCurveTranslate f v p) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
      exact hv.1.elim (fun h ↦ Or.inl ⟨h, hv.2⟩) (fun h ↦ Or.inr ⟨h, hv.2⟩)
    exact (Finset.card_le_card hfilt).trans (Finset.card_union_le _ _)
  rw [curveTranslateIncidences_eq_sum_points, curveTranslateIncidences_eq_sum_points,
    curveTranslateIncidences_eq_sum_points, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ hmul p

/-- Trivial product upper bound $I_f(P, C) \le |P| \, |C|$. -/
theorem curveTranslateIncidences_le_card_mul_card (f : ℝ → ℝ)
    (P C : Finset (EuclideanSpace ℝ (Fin 2))) :
    curveTranslateIncidences f P C ≤ P.card * C.card := by
  rw [curveTranslateIncidences_def, ← Finset.card_product]
  exact Finset.card_filter_le _ _

/-! ### 4. Székely Crossing-Lemma Construction and Rich-Point Bound -/

section SzekelyBound

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def toComplex (x : E2) : ℂ :=
  (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

private lemma toComplex_injective : Function.Injective toComplex := by
  intro x y h; ext i; fin_cases i
  · simpa [toComplex] using congrArg Complex.re h
  · simpa [toComplex] using congrArg Complex.im h

private lemma continuous_toComplex : Continuous toComplex := by
  unfold toComplex
  exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)

private lemma coord_zero_injective_on_curve {f : ℝ → ℝ} {v p q : E2}
    (hp : IsOnCurveTranslate f v p) (hq : IsOnCurveTranslate f v q) (h0 : p 0 = q 0) :
    p = q := by
  ext i; fin_cases i
  · exact h0
  · simp only [Fin.mk_one]
    rw [isOnCurveTranslate_iff.mp hp, isOnCurveTranslate_iff.mp hq, h0]

private noncomputable def sortedOnCurve (f : ℝ → ℝ) (P : Finset E2) (v : E2) : List E2 := by
  classical
  let coords : Finset ℝ := (P.filter fun p ↦ IsOnCurveTranslate f v p).image (fun p ↦ p 0)
  exact coords.sort.map fun r ↦
    if h : ∃ p ∈ P, IsOnCurveTranslate f v p ∧ p 0 = r then Classical.choose h else 0

private lemma sortedOnCurve_spec (f : ℝ → ℝ) (P : Finset E2) (v : E2) :
    (∀ p, p ∈ sortedOnCurve f P v ↔ p ∈ P ∧ IsOnCurveTranslate f v p) ∧
      (sortedOnCurve f P v).length =
        (by classical exact (P.filter fun p ↦ IsOnCurveTranslate f v p).card) ∧
      (sortedOnCurve f P v).Pairwise (fun p q ↦ p 0 < q 0) := by
  classical
  let S : Finset E2 := P.filter fun p ↦ IsOnCurveTranslate f v p
  let coords : Finset ℝ := S.image (fun p ↦ p 0)
  let lift : ℝ → E2 := fun r ↦
    if h : ∃ p ∈ P, IsOnCurveTranslate f v p ∧ p 0 = r then Classical.choose h else 0
  have hcoord_inj : Set.InjOn (fun p : E2 ↦ p 0) (S : Set E2) := fun p hp q hq h ↦
    coord_zero_injective_on_curve (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 h
  have hlift_spec : ∀ {r : ℝ}, r ∈ coords →
      lift r ∈ P ∧ IsOnCurveTranslate f v (lift r) ∧ (lift r) 0 = r := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    have hex : ∃ q ∈ P, IsOnCurveTranslate f v q ∧ q 0 = p 0 :=
      ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, rfl⟩
    simp only [lift, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hlift_coord : ∀ {p : E2}, p ∈ S → lift (p 0) = p := fun hp ↦ by
    have hsp := hlift_spec (Finset.mem_image_of_mem _ hp)
    exact coord_zero_injective_on_curve hsp.2.1 (Finset.mem_filter.mp hp).2 hsp.2.2
  have hdef : sortedOnCurve f P v = coords.sort.map lift := rfl
  rw [hdef]
  refine ⟨fun p ↦ ?_, ?_, ?_⟩
  · simp only [List.mem_map, Finset.mem_sort]
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨(hlift_spec hr).1, (hlift_spec hr).2.1⟩, fun ⟨hpP, hpv⟩ ↦
      ⟨p 0, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpP, hpv⟩),
        hlift_coord (Finset.mem_filter.mpr ⟨hpP, hpv⟩)⟩⟩
  · rw [List.length_map, Finset.length_sort, Finset.card_image_of_injOn hcoord_inj]
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {r₁ r₂} hr₁ hr₂ hlt12 ↦ ?_) coords.sortedLT_sort.pairwise
    rw [(hlift_spec (by simpa [Finset.mem_sort] using hr₁)).2.2,
      (hlift_spec (by simpa [Finset.mem_sort] using hr₂)).2.2]
    exact hlt12

private noncomputable def curveConsecEdgeSet (f : ℝ → ℝ) (P : Finset E2) (v : E2) :
    Set (Sym2 {p : E2 // p ∈ P}) :=
  {e | ∃ (i : ℕ) (hi : i + 1 < (sortedOnCurve f P v).length),
    let a := (sortedOnCurve f P v)[i]'(Nat.lt_of_succ_lt hi)
    let b := (sortedOnCurve f P v)[i + 1]'hi
    ∃ (ha : a ∈ P) (hb : b ∈ P), e = s(⟨a, ha⟩, ⟨b, hb⟩)}

private lemma curveConsecEdgeSet_endpoints_mem {f : ℝ → ℝ} {P : Finset E2} {v : E2}
    {u w : {p : E2 // p ∈ P}} (he : s(u, w) ∈ curveConsecEdgeSet f P v) :
    IsOnCurveTranslate f v u.1 ∧ IsOnCurveTranslate f v w.1 ∧ u ≠ w ∧
      ∀ q : {p : E2 // p ∈ P}, IsOnCurveTranslate f v q.1 →
        ¬ (min (u.1 0) (w.1 0) < q.1 0 ∧ q.1 0 < max (u.1 0) (w.1 0)) := by
  obtain ⟨hmem, -, hpw_list⟩ := sortedOnCurve_spec f P v
  rcases he with ⟨i, hi, _, _, heq⟩
  set L := sortedOnCurve f P v
  set a := L[i]'(Nat.lt_of_succ_lt hi); set b := L[i + 1]'hi
  have haL : IsOnCurveTranslate f v a := ((hmem a).mp (List.getElem_mem _)).2
  have hbL : IsOnCurveTranslate f v b := ((hmem b).mp (List.getElem_mem _)).2
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hab_lt : a 0 < b 0 := hpw i (i + 1) _ hi (Nat.lt_succ_self i)
  have hab_ne : a ≠ b := fun h ↦ ne_of_lt hab_lt (congrArg (fun x : E2 ↦ x 0) h)
  have hno : ∀ q : {p : E2 // p ∈ P}, IsOnCurveTranslate f v q.1 →
      ¬ (a 0 < q.1 0 ∧ q.1 0 < b 0) := by
    intro q hq ⟨h1, h2⟩
    obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp ((hmem q.1).mpr ⟨q.2, hq⟩)
    have hki : i < k := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
      · exact lt_irrefl _ (hqk ▸ h1)
      · exact lt_asymm h1 (hqk ▸ hpw k i hk (Nat.lt_of_succ_lt hi) hlt)
    have hkj : k < i + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
      · exact lt_irrefl _ (hqk ▸ h2)
      · exact lt_asymm h2 (hqk ▸ hpw (i + 1) k hi hk hlt)
    omega
  rcases Sym2.eq_iff.mp heq with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · have hu1 : u.1 = a := congrArg Subtype.val hu
    have hw1 : w.1 = b := congrArg Subtype.val hw
    refine ⟨hu1 ▸ haL, hw1 ▸ hbL,
      fun h ↦ hab_ne (hu1.symm.trans ((congrArg Subtype.val h).trans hw1)), fun q hq ↦ ?_⟩
    rw [hu1, hw1, min_eq_left hab_lt.le, max_eq_right hab_lt.le]; exact hno q hq
  · have hu1 : u.1 = b := congrArg Subtype.val hu
    have hw1 : w.1 = a := congrArg Subtype.val hw
    refine ⟨hu1 ▸ hbL, hw1 ▸ haL,
      fun h ↦ hab_ne (hw1.symm.trans ((congrArg Subtype.val h.symm).trans hu1)), fun q hq ↦ ?_⟩
    rw [hu1, hw1, min_eq_right hab_lt.le, max_eq_left hab_lt.le]; exact hno q hq

private lemma ncard_curveConsecEdgeSet (f : ℝ → ℝ) (P : Finset E2) (v : E2)
    [DecidablePred fun p : E2 ↦ IsOnCurveTranslate f v p] :
    (curveConsecEdgeSet f P v).ncard =
      (P.filter fun p ↦ IsOnCurveTranslate f v p).card - 1 := by
  obtain ⟨hmem, hlen, hpw_list⟩ := sortedOnCurve_spec f P v
  have hlen' : (sortedOnCurve f P v).length =
      (P.filter fun p ↦ IsOnCurveTranslate f v p).card := by
    rw [hlen]; congr 1; ext p; simp
  rw [← hlen']
  let g : Fin ((sortedOnCurve f P v).length - 1) → Sym2 {p : E2 // p ∈ P} := fun i ↦
    let hi : i.1 + 1 < (sortedOnCurve f P v).length := by omega
    let a := (sortedOnCurve f P v)[i.1]'(Nat.lt_of_succ_lt hi)
    let b := (sortedOnCurve f P v)[i.1 + 1]'hi
    s(⟨a, ((hmem a).mp (List.getElem_mem _)).1⟩, ⟨b, ((hmem b).mp (List.getElem_mem _)).1⟩)
  have hrange : curveConsecEdgeSet f P v = Set.range g := by
    ext e; constructor
    · rintro ⟨i, hi, _, _, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, by omega, _, _, rfl⟩
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hginj : Function.Injective g := by
    intro i j hij
    have hi : i.1 + 1 < (sortedOnCurve f P v).length := by omega
    have hj : j.1 + 1 < (sortedOnCurve f P v).length := by omega
    have h1 := hpw i.1 (i.1 + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self _)
    have h2 := hpw j.1 (j.1 + 1) (Nat.lt_of_succ_lt hj) hj (Nat.lt_succ_self _)
    rcases Sym2.eq_iff.mp hij with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have ha' : (sortedOnCurve f P v)[i.1]'(Nat.lt_of_succ_lt hi) =
          (sortedOnCurve f P v)[j.1]'(Nat.lt_of_succ_lt hj) := congrArg Subtype.val ha
      apply Fin.ext
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact (ne_of_lt (hpw i.1 j.1 _ _ hlt) (congrArg (fun x : E2 ↦ x 0) ha')).elim
      · exact heq
      · exact (ne_of_lt (hpw j.1 i.1 _ _ hgt) (congrArg (fun x : E2 ↦ x 0) ha'.symm)).elim
    · have ha' : (sortedOnCurve f P v)[i.1]'(Nat.lt_of_succ_lt hi) =
          (sortedOnCurve f P v)[j.1 + 1]'hj := congrArg Subtype.val ha
      have hb' : (sortedOnCurve f P v)[i.1 + 1]'hi =
          (sortedOnCurve f P v)[j.1]'(Nat.lt_of_succ_lt hj) := congrArg Subtype.val hb
      rw [ha', hb'] at h1; exact (lt_asymm h1 h2).elim
  rw [hrange, Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def curveIncidenceGraph (f : ℝ → ℝ) (P C : Finset E2) :
    SimpleGraph {p : E2 // p ∈ P} where
  Adj u w := ∃ v ∈ C, s(u, w) ∈ curveConsecEdgeSet f P v
  symm := ⟨fun _ _ ⟨v, hv, he⟩ ↦ ⟨v, hv, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨_, _, he⟩ ↦ (curveConsecEdgeSet_endpoints_mem he).2.2.1 rfl⟩

private lemma curveIncidenceGraph_edgeSet (f : ℝ → ℝ) (P C : Finset E2) :
    (curveIncidenceGraph f P C).edgeSet =
      ⋃ v ∈ (C : Set E2), curveConsecEdgeSet f P v := by
  ext e; induction e using Sym2.ind with | _ u w => simp [curveIncidenceGraph]

private lemma curveConsecEdgeSet_disjoint {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P : Finset E2} {v₁ v₂ : E2} (hne : v₁ ≠ v₂) :
    Disjoint (curveConsecEdgeSet f P v₁) (curveConsecEdgeSet f P v₂) := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  induction e using Sym2.ind with | _ u w =>
  obtain ⟨hu₁, hw₁, huw, -⟩ := curveConsecEdgeSet_endpoints_mem he₁
  obtain ⟨hu₂, hw₂, -, -⟩ := curveConsecEdgeSet_endpoints_mem he₂
  exact hne (eq_of_isOnCurveTranslate_of_ne hf (fun h ↦ huw (Subtype.ext h)) hu₁ hw₁ hu₂ hw₂)

private lemma ncard_edgeSet_curveIncidenceGraph {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (P C : Finset E2) :
    curveTranslateIncidences f P C ≤ (curveIncidenceGraph f P C).edgeSet.ncard + C.card := by
  classical
  have hsum : (curveIncidenceGraph f P C).edgeSet.ncard =
      ∑ v ∈ C, (curveConsecEdgeSet f P v).ncard := by
    rw [curveIncidenceGraph_edgeSet]
    have hdisj : (C : Set E2).PairwiseDisjoint (curveConsecEdgeSet f P) :=
      fun _ _ _ _ hne ↦ curveConsecEdgeSet_disjoint hf hne
    have hfin : ∀ v ∈ C, (curveConsecEdgeSet f P v).Finite := fun _ _ ↦ Set.toFinite _
    induction C using Finset.induction_on with
    | empty => simp
    | @insert v C' hnot ih =>
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hnot]
      have hdisj_ins : Disjoint (curveConsecEdgeSet f P v)
          (⋃ v' ∈ (C' : Set E2), curveConsecEdgeSet f P v') :=
        Set.disjoint_iUnion₂_right.mpr fun v' hv' ↦ hdisj (Finset.mem_insert_self v C')
          (Finset.mem_insert_of_mem hv') (fun h ↦ hnot (h ▸ hv'))
      rw [Set.ncard_union_eq hdisj_ins (hfin v (Finset.mem_insert_self _ _))
        (Set.Finite.biUnion (Finset.finite_toSet C') fun v' hv' ↦
          hfin v' (Finset.mem_insert_of_mem hv'))]
      rw [ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
        (fun v' hv' ↦ hfin v' (Finset.mem_insert_of_mem hv'))]
  rw [curveTranslateIncidences_eq_sum_curves, hsum, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [ncard_curveConsecEdgeSet f P v]; omega

private noncomputable def curveArcPath {f : ℝ → ℝ} (hf : Continuous f)
    {v a b : E2} (ha : IsOnCurveTranslate f v a) (hb : IsOnCurveTranslate f v b) :
    _root_.Path (toComplex a) (toComplex b) where
  toFun s := toComplex (v + planarGraphCurve f
    ((1 - (s : ℝ)) * (a 0 - v 0) + (s : ℝ) * (b 0 - v 0)))
  continuous_toFun := by
    refine continuous_toComplex.comp
      (continuous_const.add ((continuous_planarGraphCurve hf).comp ?_))
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  source' := by
    have h0 : (1 - ((0 : unitInterval) : ℝ)) * (a 0 - v 0) +
        ((0 : unitInterval) : ℝ) * (b 0 - v 0) = a 0 - v 0 := by simp
    rw [h0, add_planarGraphCurve_of_isOnCurveTranslate ha]
  target' := by
    have h1 : (1 - ((1 : unitInterval) : ℝ)) * (a 0 - v 0) +
        ((1 : unitInterval) : ℝ) * (b 0 - v 0) = b 0 - v 0 := by simp
    rw [h1, add_planarGraphCurve_of_isOnCurveTranslate hb]

private lemma curveArcPath_injective {f : ℝ → ℝ} (hf : Continuous f)
    {v a b : E2} (ha : IsOnCurveTranslate f v a) (hb : IsOnCurveTranslate f v b)
    (hab : a ≠ b) : Function.Injective (curveArcPath hf ha hb) := by
  have ha0 : a 0 ≠ b 0 := fun h ↦ hab (coord_zero_injective_on_curve ha hb h)
  intro s₁ s₂ heq
  have hpt := add_left_cancel (toComplex_injective heq)
  have ht := planarGraphCurve_injective f hpt
  have hmul : ((s₁ : ℝ) - (s₂ : ℝ)) * (b 0 - a 0) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hs | hba
  · exact Subtype.ext (sub_eq_zero.mp hs)
  · exact (ha0 (sub_eq_zero.mp hba).symm).elim

private lemma curveArcPath_range_swap {f : ℝ → ℝ} (hf : Continuous f)
    {v₁ v₂ a b : E2} (hv : v₁ = v₂)
    (ha₁ : IsOnCurveTranslate f v₁ a) (hb₁ : IsOnCurveTranslate f v₁ b)
    (hb₂ : IsOnCurveTranslate f v₂ b) (ha₂ : IsOnCurveTranslate f v₂ a) :
    Set.range (curveArcPath hf hb₂ ha₂) = Set.range (curveArcPath hf ha₁ hb₁) := by
  subst hv
  have hsymm : curveArcPath hf hb₂ ha₂ = (curveArcPath hf ha₁ hb₁).symm := by
    ext s
    change toComplex (v₁ + planarGraphCurve f _) =
      toComplex (v₁ + planarGraphCurve f ((1 - ((unitInterval.symm s : unitInterval) : ℝ)) *
        (a 0 - v₁ 0) + ((unitInterval.symm s : unitInterval) : ℝ) * (b 0 - v₁ 0)))
    exact congrArg (fun t ↦ toComplex (v₁ + planarGraphCurve f t))
      (by rw [unitInterval.coe_symm_eq]; ring)
  rw [hsymm, _root_.Path.symm_range]

private lemma mem_curveArcPath_image_Ioo {f : ℝ → ℝ} (hf : Continuous f)
    {v a b : E2} (ha : IsOnCurveTranslate f v a) (hb : IsOnCurveTranslate f v b)
    (hab : a ≠ b) {z : ℂ}
    (hz : z ∈ curveArcPath hf ha hb '' Set.Ioo (0 : unitInterval) 1) :
    ∃ p : E2, toComplex p = z ∧ IsOnCurveTranslate f v p ∧
      min (a 0) (b 0) < p 0 ∧ p 0 < max (a 0) (b 0) := by
  rcases hz with ⟨s, hs, rfl⟩
  set t : ℝ := (1 - (s : ℝ)) * (a 0 - v 0) + (s : ℝ) * (b 0 - v 0)
  set p : E2 := v + planarGraphCurve f t
  have hs0 : 0 < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have hp0 : p 0 = (1 - (s : ℝ)) * a 0 + (s : ℝ) * b 0 := by
    simp only [p, t, PiLp.add_apply, planarGraphCurve_apply_zero]; ring
  have ha0 : a 0 ≠ b 0 := fun h ↦ hab (coord_zero_injective_on_curve ha hb h)
  refine ⟨p, rfl, isOnCurveTranslate_iff_exists.mpr ⟨t, rfl⟩, ?_⟩
  rw [hp0]
  rcases lt_or_gt_of_ne ha0 with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def edgeCurve (f : ℝ → ℝ) (P C : Finset E2)
    (e : Sym2 {p : E2 // p ∈ P}) : E2 := by
  classical exact if h : ∃ v ∈ C, e ∈ curveConsecEdgeSet f P v then Classical.choose h else 0

private lemma edgeCurve_mem {f : ℝ → ℝ} {P C : Finset E2} {u w : {p : E2 // p ∈ P}}
    (h : (curveIncidenceGraph f P C).Adj u w) :
    edgeCurve f P C s(u, w) ∈ C := by
  classical
  have hex : ∃ v ∈ C, s(u, w) ∈ curveConsecEdgeSet f P v := h
  simp only [edgeCurve, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

private lemma edgeCurve_consec {f : ℝ → ℝ} {P C : Finset E2} {u w : {p : E2 // p ∈ P}}
    (h : (curveIncidenceGraph f P C).Adj u w) :
    s(u, w) ∈ curveConsecEdgeSet f P (edgeCurve f P C s(u, w)) := by
  classical
  have hex : ∃ v ∈ C, s(u, w) ∈ curveConsecEdgeSet f P v := h
  simp only [edgeCurve, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2

private noncomputable def curveEdgeDrawing {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P C : Finset E2} ⦃u w : {p : E2 // p ∈ P}⦄
    (h : (curveIncidenceGraph f P C).Adj u w) :
    _root_.Path (toComplex u.1) (toComplex w.1) :=
  curveArcPath (continuous_of_strictConvexOn_univ hf)
    (curveConsecEdgeSet_endpoints_mem (edgeCurve_consec h)).1
    (curveConsecEdgeSet_endpoints_mem (edgeCurve_consec h)).2.1

private lemma disjoint_open_arc_same_curve {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P C : Finset E2} {u₁ w₁ u₂ w₂ : {p : E2 // p ∈ P}}
    (h₁ : (curveIncidenceGraph f P C).Adj u₁ w₁)
    (h₂ : (curveIncidenceGraph f P C).Adj u₂ w₂)
    (hv : edgeCurve f P C s(u₁, w₁) = edgeCurve f P C s(u₂, w₂))
    (hne : s(u₁, w₁) ≠ s(u₂, w₂)) :
    Disjoint (curveEdgeDrawing hf h₁ '' Set.Ioo (0 : unitInterval) 1)
      (curveEdgeDrawing hf h₂ '' Set.Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  set v := edgeCurve f P C s(u₁, w₁)
  have he₁ : s(u₁, w₁) ∈ curveConsecEdgeSet f P v := edgeCurve_consec h₁
  have he₂ : s(u₂, w₂) ∈ curveConsecEdgeSet f P v := hv ▸ edgeCurve_consec h₂
  obtain ⟨hu₁, hw₁, huw₁, hno₁⟩ := curveConsecEdgeSet_endpoints_mem he₁
  obtain ⟨hu₂, hw₂, huw₂, hno₂⟩ := curveConsecEdgeSet_endpoints_mem he₂
  obtain ⟨p₁, hpz₁, -, hm₁⟩ := mem_curveArcPath_image_Ioo (continuous_of_strictConvexOn_univ hf)
    _ _ (fun h ↦ huw₁ (Subtype.ext h)) hz₁
  obtain ⟨p₂, hpz₂, -, hm₂⟩ := mem_curveArcPath_image_Ioo (continuous_of_strictConvexOn_univ hf)
    _ _ (fun h ↦ huw₂ (Subtype.ext h)) hz₂
  have hp_eq : p₁ = p₂ := toComplex_injective (hpz₁.trans hpz₂.symm)
  rw [hp_eq] at hm₁
  set a₁ := min (u₁.1 0) (w₁.1 0); set b₁ := max (u₁.1 0) (w₁.1 0)
  set a₂ := min (u₂.1 0) (w₂.1 0); set b₂ := max (u₂.1 0) (w₂.1 0)
  have ha_eq : a₁ = a₂ := by
    have hnot : ∀ {x y : {p : E2 // p ∈ P}},
        (∀ q : {p : E2 // p ∈ P}, IsOnCurveTranslate f v q.1 →
          ¬ (min (x.1 0) (y.1 0) < q.1 0 ∧ q.1 0 < max (x.1 0) (y.1 0))) →
        ∀ {p q : {p : E2 // p ∈ P}}, IsOnCurveTranslate f v p.1 → IsOnCurveTranslate f v q.1 →
          min (x.1 0) (y.1 0) < min (p.1 0) (q.1 0) →
          min (p.1 0) (q.1 0) < max (x.1 0) (y.1 0) → False :=
      fun hno p q hp hq hlt₁ hlt₂ ↦ by
        rcases le_total (p.1 0) (q.1 0) with h | h
        · rw [min_eq_left h] at hlt₁ hlt₂; exact hno p hp ⟨hlt₁, hlt₂⟩
        · rw [min_eq_right h] at hlt₁ hlt₂; exact hno q hq ⟨hlt₁, hlt₂⟩
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · exact (hnot hno₁ hu₂ hw₂ hlt (lt_trans hm₂.1 hm₁.2)).elim
    · exact heq
    · exact (hnot hno₂ hu₁ hw₁ hgt (lt_trans hm₁.1 hm₂.2)).elim
  have hb_eq : b₁ = b₂ := by
    have hnot : ∀ {x y : {p : E2 // p ∈ P}},
        (∀ q : {p : E2 // p ∈ P}, IsOnCurveTranslate f v q.1 →
          ¬ (min (x.1 0) (y.1 0) < q.1 0 ∧ q.1 0 < max (x.1 0) (y.1 0))) →
        ∀ {p q : {p : E2 // p ∈ P}}, IsOnCurveTranslate f v p.1 → IsOnCurveTranslate f v q.1 →
          min (x.1 0) (y.1 0) < max (p.1 0) (q.1 0) →
          max (p.1 0) (q.1 0) < max (x.1 0) (y.1 0) → False :=
      fun hno p q hp hq hlt₁ hlt₂ ↦ by
        rcases le_total (p.1 0) (q.1 0) with h | h
        · rw [max_eq_right h] at hlt₁ hlt₂; exact hno q hq ⟨hlt₁, hlt₂⟩
        · rw [max_eq_left h] at hlt₁ hlt₂; exact hno p hp ⟨hlt₁, hlt₂⟩
    rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
    · exact (hnot hno₂ hu₁ hw₁ (lt_trans hm₂.1 hm₁.2) hlt).elim
    · exact heq
    · exact (hnot hno₁ hu₂ hw₂ (lt_trans hm₁.1 hm₂.2) hgt).elim
  have hmk : ∀ {x y : {p : E2 // p ∈ P}},
      IsOnCurveTranslate f v x.1 → IsOnCurveTranslate f v y.1 → x.1 0 = y.1 0 → x = y :=
    fun hx hy h ↦ Subtype.ext (coord_zero_injective_on_curve hx hy h)
  rcases le_total (u₁.1 0) (w₁.1 0) with hl₁ | hl₁ <;>
    rcases le_total (u₂.1 0) (w₂.1 0) with hl₂ | hl₂
  · exact hne (Sym2.eq_iff.mpr (Or.inl
      ⟨hmk hu₁ hu₂ (by simpa [a₁, a₂, min_eq_left hl₁, min_eq_left hl₂] using ha_eq),
       hmk hw₁ hw₂ (by simpa [b₁, b₂, max_eq_right hl₁, max_eq_right hl₂] using hb_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr
      ⟨hmk hu₁ hw₂ (by simpa [a₁, a₂, min_eq_left hl₁, min_eq_right hl₂] using ha_eq),
       hmk hw₁ hu₂ (by simpa [b₁, b₂, max_eq_right hl₁, max_eq_left hl₂] using hb_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr
      ⟨hmk hu₁ hw₂ (by simpa [b₁, b₂, max_eq_left hl₁, max_eq_right hl₂] using hb_eq),
       hmk hw₁ hu₂ (by simpa [a₁, a₂, min_eq_right hl₁, min_eq_left hl₂] using ha_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inl
      ⟨hmk hu₁ hu₂ (by simpa [b₁, b₂, max_eq_left hl₁, max_eq_left hl₂] using hb_eq),
       hmk hw₁ hw₂ (by simpa [a₁, a₂, min_eq_right hl₁, min_eq_right hl₂] using ha_eq)⟩))

private lemma isGoodDrawing_curveIncidenceGraph {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (P C : Finset E2) :
    (curveIncidenceGraph f P C).IsGoodDrawing (fun p ↦ toComplex p.1)
      (curveEdgeDrawing hf) := by
  have hν : Function.Injective (fun p : {p : E2 // p ∈ P} ↦ toComplex p.1) :=
    toComplex_injective.comp Subtype.val_injective
  refine ⟨hν, ?_, ?_, ?_, ?_⟩
  · intro u w h
    exact curveArcPath_injective (continuous_of_strictConvexOn_univ hf) _ _
      (fun heq ↦ (curveConsecEdgeSet_endpoints_mem (edgeCurve_consec h)).2.2.1
        (Subtype.ext heq))
  · intro u w h
    exact curveArcPath_range_swap (continuous_of_strictConvexOn_univ hf)
      (congrArg (edgeCurve f P C) Sym2.eq_swap).symm _ _ _ _
  · intro u w h q hmem
    obtain ⟨hu, hw, huw, hno⟩ := curveConsecEdgeSet_endpoints_mem (edgeCurve_consec h)
    obtain ⟨p, hpz, hpv, hbtw⟩ := mem_curveArcPath_image_Ioo
      (continuous_of_strictConvexOn_univ hf) _ _ (fun heq ↦ huw (Subtype.ext heq)) hmem
    have hpq : p = q.1 := toComplex_injective hpz
    exact hno q (hpq ▸ hpv) (hpq ▸ hbtw)
  · intro u₁ w₁ u₂ w₂ h₁ h₂ hne ⟨r, hr₁, hr₂⟩
    by_cases hv : edgeCurve f P C s(u₁, w₁) = edgeCurve f P C s(u₂, w₂)
    · exact disjoint_open_arc_same_curve hf h₁ h₂ hv hne
    · rw [Set.disjoint_left]; intro z hz₁ hz₂
      obtain ⟨hu₁, hw₁, huw₁, -⟩ := curveConsecEdgeSet_endpoints_mem (edgeCurve_consec h₁)
      obtain ⟨hu₂, hw₂, huw₂, -⟩ := curveConsecEdgeSet_endpoints_mem (edgeCurve_consec h₂)
      obtain ⟨p₁, hpz₁, hpv₁, hbtw₁⟩ := mem_curveArcPath_image_Ioo
        (continuous_of_strictConvexOn_univ hf) _ _ (fun h ↦ huw₁ (Subtype.ext h)) hz₁
      obtain ⟨p₂, hpz₂, hpv₂, -⟩ := mem_curveArcPath_image_Ioo
        (continuous_of_strictConvexOn_univ hf) _ _ (fun h ↦ huw₂ (Subtype.ext h)) hz₂
      have hp_eq : p₁ = p₂ := toComplex_injective (hpz₁.trans hpz₂.symm)
      have hrv₁ : IsOnCurveTranslate f (edgeCurve f P C s(u₁, w₁)) r.1 := by
        rcases Sym2.mem_iff.mp hr₁ with rfl | rfl <;> assumption
      have hrv₂ : IsOnCurveTranslate f (edgeCurve f P C s(u₂, w₂)) r.1 := by
        rcases Sym2.mem_iff.mp hr₂ with rfl | rfl <;> assumption
      have hpr : p₁ ≠ r.1 := by
        intro heq; rw [heq] at hbtw₁
        rcases Sym2.mem_iff.mp hr₁ with rfl | rfl
        · rcases le_total (r.1 0) (w₁.1 0) with hle | hle
          · rw [min_eq_left hle] at hbtw₁; exact lt_irrefl _ hbtw₁.1
          · rw [max_eq_left hle] at hbtw₁; exact lt_irrefl _ hbtw₁.2
        · rcases le_total (u₁.1 0) (r.1 0) with hle | hle
          · rw [max_eq_right hle] at hbtw₁; exact lt_irrefl _ hbtw₁.2
          · rw [min_eq_right hle] at hbtw₁; exact lt_irrefl _ hbtw₁.1
      exact hv (eq_of_isOnCurveTranslate_of_ne hf hpr hpv₁ hrv₁ (hp_eq ▸ hpv₂) hrv₂)

private lemma eq_edges_of_same_crossing_curves {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {P C : Finset E2} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : {p : E2 // p ∈ P}} {z₁ z₂ : ℂ}
    (hab₁ : (curveIncidenceGraph f P C).Adj a₁ b₁)
    (hcd₁ : (curveIncidenceGraph f P C).Adj c₁ d₁)
    (hab₂ : (curveIncidenceGraph f P C).Adj a₂ b₂)
    (hcd₂ : (curveIncidenceGraph f P C).Adj c₂ d₂)
    (hne_v : edgeCurve f P C s(a₁, b₁) ≠ edgeCurve f P C s(c₁, d₁))
    (hv_ab : edgeCurve f P C s(a₁, b₁) = edgeCurve f P C s(a₂, b₂))
    (hv_cd : edgeCurve f P C s(c₁, d₁) = edgeCurve f P C s(c₂, d₂))
    (hz₁a : z₁ ∈ curveEdgeDrawing hf hab₁ '' Set.Ioo (0 : unitInterval) 1)
    (hz₁c : z₁ ∈ curveEdgeDrawing hf hcd₁ '' Set.Ioo (0 : unitInterval) 1)
    (hz₂a : z₂ ∈ curveEdgeDrawing hf hab₂ '' Set.Ioo (0 : unitInterval) 1)
    (hz₂c : z₂ ∈ curveEdgeDrawing hf hcd₂ '' Set.Ioo (0 : unitInterval) 1) :
    s(a₁, b₁) = s(a₂, b₂) ∧ s(c₁, d₁) = s(c₂, d₂) := by
  have hc := continuous_of_strictConvexOn_univ hf
  obtain ⟨x₁, hx₁z, hx₁_ab, -⟩ := mem_curveArcPath_image_Ioo hc _ _
    (fun h ↦ (curveConsecEdgeSet_endpoints_mem (edgeCurve_consec hab₁)).2.2.1 (Subtype.ext h))
    hz₁a
  obtain ⟨x₁', hx₁z', hx₁_cd, -⟩ := mem_curveArcPath_image_Ioo hc _ _
    (fun h ↦ (curveConsecEdgeSet_endpoints_mem (edgeCurve_consec hcd₁)).2.2.1 (Subtype.ext h))
    hz₁c
  obtain ⟨x₂, hx₂z, hx₂_ab, -⟩ := mem_curveArcPath_image_Ioo hc _ _
    (fun h ↦ (curveConsecEdgeSet_endpoints_mem (edgeCurve_consec hab₂)).2.2.1 (Subtype.ext h))
    hz₂a
  obtain ⟨x₂', hx₂z', hx₂_cd, -⟩ := mem_curveArcPath_image_Ioo hc _ _
    (fun h ↦ (curveConsecEdgeSet_endpoints_mem (edgeCurve_consec hcd₂)).2.2.1 (Subtype.ext h))
    hz₂c
  have hx₁_eq : x₁ = x₁' := toComplex_injective (hx₁z.trans hx₁z'.symm)
  have hx₂_eq : x₂ = x₂' := toComplex_injective (hx₂z.trans hx₂z'.symm)
  have hx_eq : x₁ = x₂ := by
    by_contra hne_x
    exact hne_v (eq_of_isOnCurveTranslate_of_ne hf hne_x
      hx₁_ab (hv_ab ▸ hx₂_ab) (hx₁_eq ▸ hx₁_cd) (hx₂_eq ▸ hv_cd ▸ hx₂_cd))
  have hz_eq : z₁ = z₂ := hx₁z.symm.trans ((congrArg toComplex hx_eq).trans hx₂z)
  refine ⟨?_, ?_⟩
  · by_contra hne_e
    exact Set.disjoint_left.mp (disjoint_open_arc_same_curve hf hab₁ hab₂ hv_ab hne_e)
      hz₁a (hz_eq ▸ hz₂a)
  · by_contra hne_e
    exact Set.disjoint_left.mp (disjoint_open_arc_same_curve hf hcd₁ hcd₂ hv_cd hne_e)
      hz₁c (hz_eq ▸ hz₂c)

private lemma pairCrossingCount_curveIncidenceGraph_le {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) (P C : Finset E2) :
    2 * (curveIncidenceGraph f P C).pairCrossingCount (fun p ↦ toComplex p.1)
      (curveEdgeDrawing hf) ≤ C.card ^ 2 := by
  classical
  set G := curveIncidenceGraph f P C
  set ν : {p : E2 // p ∈ P} → ℂ := fun p ↦ toComplex p.1
  set γ := curveEdgeDrawing hf (P := P) (C := C)
  set X : Set (Sym2 (Sym2 {p : E2 // p ∈ P})) := {q | G.EdgePairCrosses ν γ q}
  set target : Finset (Sym2 E2) := C.offDiag.image fun p ↦ s(p.1, p.2)
  have hmap_mem : ∀ q ∈ X,
      Sym2.map (edgeCurve f P C) q ∈ (target : Set (Sym2 E2)) := by
    rintro q ⟨u₁, w₁, u₂, w₂, h₁, h₂, rfl, hne, z, hz₁, hz₂⟩
    have hv_ne : edgeCurve f P C s(u₁, w₁) ≠ edgeCurve f P C s(u₂, w₂) := fun heq ↦
      Set.disjoint_left.mp (disjoint_open_arc_same_curve hf h₁ h₂ heq hne) hz₁ hz₂
    simp only [target, Finset.mem_coe, Finset.mem_image, Finset.mem_offDiag, Sym2.map_mk]
    exact ⟨(edgeCurve f P C s(u₁, w₁), edgeCurve f P C s(u₂, w₂)),
      ⟨edgeCurve_mem h₁, edgeCurve_mem h₂, hv_ne⟩, rfl⟩
  have hmap_inj : Set.InjOn (Sym2.map (edgeCurve f P C)) X := by
    rintro _ ⟨a₁, b₁, c₁, d₁, hab₁, hcd₁, rfl, hne₁, z₁, hz₁a, hz₁c⟩
      _ ⟨a₂, b₂, c₂, d₂, hab₂, hcd₂, rfl, _, z₂, hz₂a, hz₂c⟩ heq
    have hne_v : edgeCurve f P C s(a₁, b₁) ≠ edgeCurve f P C s(c₁, d₁) := fun h ↦
      Set.disjoint_left.mp (disjoint_open_arc_same_curve hf hab₁ hcd₁ h hne₁) hz₁a hz₁c
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨hv₁, hv₂⟩ | ⟨hv₁, hv₂⟩
    · obtain ⟨he₁, he₂⟩ := eq_edges_of_same_crossing_curves hf hab₁ hcd₁ hab₂ hcd₂
        hne_v hv₁ hv₂ hz₁a hz₁c hz₂a hz₂c
      rw [he₁, he₂]
    · obtain ⟨he₁, he₂⟩ := eq_edges_of_same_crossing_curves hf hab₁ hcd₁ hcd₂ hab₂
        hne_v hv₁ hv₂ hz₁a hz₁c hz₂c hz₂a
      rw [he₁, he₂, Sym2.eq_swap]
  have hX_le : X.ncard ≤ target.card := by
    rw [← Set.ncard_coe_finset, ← hmap_inj.ncard_image]
    exact Set.ncard_le_ncard (Set.image_subset_iff.mpr hmap_mem) (Finset.finite_toSet target)
  have htarget_card : 2 * target.card ≤ C.offDiag.card := by
    have hfib : ∑ e ∈ target, (C.offDiag.filter fun p ↦ s(p.1, p.2) = e).card =
        C.offDiag.card :=
      (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans (by
        rw [Finset.filter_true_of_mem]
        intro p hp; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [← hfib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨⟨v₁, v₂⟩, hp, rfl⟩ := Finset.mem_image.mp he
    have hne : v₁ ≠ v₂ := (Finset.mem_offDiag.mp hp).2.2
    have hsub : ({(v₁, v₂), (v₂, v₁)} : Finset _) ⊆
        C.offDiag.filter fun p ↦ s(p.1, p.2) = s(v₁, v₂) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨(Finset.mem_offDiag.mp hp).2.1, (Finset.mem_offDiag.mp hp).1, hne.symm⟩,
          Sym2.eq_swap⟩
    have hpair : ({(v₁, v₂), (v₂, v₁)} : Finset _).card = 2 :=
      Finset.card_pair (fun h ↦ hne (congrArg Prod.fst h))
    calc 2 = ({(v₁, v₂), (v₂, v₁)} : Finset _).card := hpair.symm
      _ ≤ (C.offDiag.filter fun p ↦ s(p.1, p.2) = s(v₁, v₂)).card := Finset.card_le_card hsub
  have hoff_le : C.offDiag.card ≤ C.card ^ 2 := by
    rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
  rw [SimpleGraph.pairCrossingCount_def]
  change 2 * X.ncard ≤ C.card ^ 2; omega

/-- **Székely's Curve-Translate Incidence Theorem**: for any function `f : ℝ → ℝ` strictly convex
on `Set.univ` and any finite sets `P, C ⊆ EuclideanSpace ℝ (Fin 2)`,
$$I_f(P, C) \le 4 |P|^{2/3} |C|^{2/3} + 4 |P| + |C|.$$ -/
theorem curveTranslateIncidences_le {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (P C : Finset (EuclideanSpace ℝ (Fin 2))) :
    (curveTranslateIncidences f P C : ℝ) ≤
      4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * (P.card : ℝ) + (C.card : ℝ) := by
  set G := curveIncidenceGraph f P C
  have hV : Nat.card {p : E2 // p ∈ P} = P.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hI_le : curveTranslateIncidences f P C ≤ G.edgeSet.ncard + C.card :=
    ncard_edgeSet_curveIncidenceGraph hf P C
  by_cases hsparse : G.edgeSet.ncard < 4 * P.card
  · have hreal : (curveTranslateIncidences f P C : ℝ) ≤ 4 * (P.card : ℝ) + (C.card : ℝ) := by
      exact_mod_cast (show curveTranslateIncidences f P C ≤ 4 * P.card + C.card by omega)
    have hnonneg : 0 ≤ 4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ) := by
      positivity
    linarith
  · push Not at hsparse
    have hcross_lemma : G.edgeSet.ncard ^ 3 ≤ 64 * G.pairCrossingNumber * P.card ^ 2 := by
      rw [← hV]
      exact SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber G (hV.symm ▸ hsparse)
    have hcr_le : 2 * G.pairCrossingNumber ≤ C.card ^ 2 :=
      (Nat.mul_le_mul_left 2 (isGoodDrawing_curveIncidenceGraph hf P C).pairCrossingNumber_le).trans
        (pairCrossingCount_curveIncidenceGraph_le hf P C)
    have hcube_nat : G.edgeSet.ncard ^ 3 ≤ 32 * C.card ^ 2 * P.card ^ 2 := by
      have h2 : 2 * G.edgeSet.ncard ^ 3 ≤ 2 * (32 * C.card ^ 2 * P.card ^ 2) := by
        calc 2 * G.edgeSet.ncard ^ 3
            ≤ 2 * (64 * G.pairCrossingNumber * P.card ^ 2) := Nat.mul_le_mul_left 2 hcross_lemma
          _ = 64 * (2 * G.pairCrossingNumber) * P.card ^ 2 := by ring
          _ ≤ 64 * C.card ^ 2 * P.card ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hcr_le)
          _ = 2 * (32 * C.card ^ 2 * P.card ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    have hcube_real : (G.edgeSet.ncard : ℝ) ^ 3 ≤
        (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
      have h32 : (G.edgeSet.ncard : ℝ) ^ 3 ≤ 32 * (C.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 := by
        exact_mod_cast hcube_nat
      have hrhs : (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
          64 * (P.card : ℝ) ^ 2 * (C.card : ℝ) ^ 2 := by
        have hP : ((P.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (P.card : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have hC : ((C.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (C.card : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        rw [mul_pow, mul_pow, hP, hC]; norm_num
      rw [hrhs]; nlinarith [sq_nonneg (P.card : ℝ), sq_nonneg (C.card : ℝ)]
    have hE_le : (G.edgeSet.ncard : ℝ) ≤
        4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ) := by
      by_contra hgt; push Not at hgt
      have : (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (C.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 <
          (G.edgeSet.ncard : ℝ) ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
      linarith
    have hI_real : (curveTranslateIncidences f P C : ℝ) ≤ (G.edgeSet.ncard : ℝ) + (C.card : ℝ) := by
      exact_mod_cast hI_le
    linarith [show (0 : ℝ) ≤ 4 * (P.card : ℝ) by positivity]

private lemma two_mul_card_richCurveTranslatePoints_le {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) (P C : Finset E2) {r : ℝ} (hr : 2 ≤ r) :
    2 * (richCurveTranslatePoints f P C r).card ≤ C.card ^ 2 := by
  classical
  set P' := richCurveTranslatePoints f P C r
  let F : E2 → Finset (E2 × E2) := fun p ↦ (C.filter fun v ↦ IsOnCurveTranslate f v p).offDiag
  have hdisj : (P' : Set E2).PairwiseDisjoint F := by
    intro p _ q _ hpq
    change Disjoint (F p) (F q)
    rw [Finset.disjoint_left]; intro vw hvw₁ hvw₂
    have h₁ := Finset.mem_offDiag.mp hvw₁
    have h₂ := Finset.mem_offDiag.mp hvw₂
    exact h₁.2.2 (eq_of_isOnCurveTranslate_of_ne hf hpq
      (Finset.mem_filter.mp h₁.1).2 (Finset.mem_filter.mp h₂.1).2
      (Finset.mem_filter.mp h₁.2.1).2 (Finset.mem_filter.mp h₂.2.1).2)
  have hsub : P'.biUnion F ⊆ C.offDiag := by
    intro vw hvw
    obtain ⟨p, -, hpvw⟩ := Finset.mem_biUnion.mp hvw
    have h := Finset.mem_offDiag.mp hpvw
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp h.1).1,
      (Finset.mem_filter.mp h.2.1).1, h.2.2⟩
  have h2le : ∀ p ∈ P', 2 ≤ (F p).card := by
    intro p hp
    have hmult_r : (2 : ℝ) ≤ (curveTranslateMultiplicity f C p : ℝ) :=
      hr.trans (mem_richCurveTranslatePoints_iff.mp hp).2
    have hmult : 2 ≤ (C.filter fun v ↦ IsOnCurveTranslate f v p).card := by
      rw [← curveTranslateMultiplicity_def]; exact_mod_cast hmult_r
    rw [Finset.offDiag_card]
    rcases Nat.exists_eq_add_of_le hmult with ⟨d, hd⟩
    rw [hd]
    have hsq : (2 + d) * (2 + d) = 4 + 4 * d + d * d := by ring
    omega
  calc 2 * P'.card = ∑ _p ∈ P', 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ P', (F p).card := Finset.sum_le_sum h2le
    _ = (P'.biUnion F).card := (Finset.card_biUnion hdisj).symm
    _ ≤ C.offDiag.card := Finset.card_le_card hsub
    _ ≤ C.card ^ 2 := by rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _

/-- **Rich-point bound for translates of strictly convex curves**: for `f : ℝ → ℝ` strictly
convex on `Set.univ`, finite sets `P, C ⊆ EuclideanSpace ℝ (Fin 2)`, and any threshold `2 ≤ r`,
$$|P_{f, C, \ge r}| \le \frac{4096 \, |C|^2}{r^3} + \frac{4 \, |C|}{r}.$$ -/
theorem card_richPoints_curveTranslate_le {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (P C : Finset (EuclideanSpace ℝ (Fin 2))) {r : ℝ} (hr : 2 ≤ r) :
    ((richCurveTranslatePoints f P C r).card : ℝ) ≤
      4096 * (C.card : ℝ) ^ 2 / r ^ 3 + 4 * (C.card : ℝ) / r := by
  set P' := richCurveTranslatePoints f P C r
  set n : ℝ := (P'.card : ℝ)
  set m : ℝ := (C.card : ℝ)
  have hr0 : 0 < r := by linarith
  have hr3 : 0 < r ^ 3 := pow_pos hr0 3
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  by_cases hn0 : P'.card = 0
  · simp only [n, hn0, Nat.cast_zero]; positivity
  · have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    by_cases hr8 : 8 ≤ r
    · have hlow : r * n ≤ (curveTranslateIncidences f P' C : ℝ) := by
        rw [curveTranslateIncidences_eq_sum_points, Nat.cast_sum]
        calc r * n = ∑ _p ∈ P', r := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ P', (curveTranslateMultiplicity f C p : ℝ) :=
              Finset.sum_le_sum fun p hp ↦ (mem_richCurveTranslatePoints_iff.mp hp).2
      have hupp := curveTranslateIncidences_le hf P' C
      have hhalf : (r / 2) * n ≤ 4 * n ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ) + m := by
        have h4n : (r / 2) * n + 4 * n ≤ r * n := by nlinarith
        linarith
      by_cases hlin : (r / 4) * n ≤ m
      · have hle_lin : n ≤ 4 * m / r := by
          rw [le_div_iff₀ hr0]; linarith
        linarith [show (0 : ℝ) ≤ 4096 * m ^ 2 / r ^ 3 by positivity]
      · push Not at hlin
        have hmain : r * n ≤ 16 * n ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ) := by linarith
        have hcube : (r * n) ^ 3 ≤ (16 * n ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hmain 3
        have hrhs : (16 * n ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ)) ^ 3 = 4096 * n ^ 2 * m ^ 2 := by
          have hn23 : (n ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = n ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
          have hm23 : (m ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = m ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
          rw [mul_pow, mul_pow, hn23, hm23]; norm_num
        rw [hrhs] at hcube
        have hcancel : (r ^ 3 * n) * n ^ 2 ≤ (4096 * m ^ 2) * n ^ 2 := by
          calc (r ^ 3 * n) * n ^ 2 = (r * n) ^ 3 := by ring
            _ ≤ 4096 * n ^ 2 * m ^ 2 := hcube
            _ = (4096 * m ^ 2) * n ^ 2 := by ring
        have hle_main : n ≤ 4096 * m ^ 2 / r ^ 3 := by
          rw [le_div_iff₀ hr3, mul_comm]
          exact le_of_mul_le_mul_right hcancel (sq_pos_of_pos hn_pos)
        linarith [show (0 : ℝ) ≤ 4 * m / r by positivity]
    · push Not at hr8
      have h2n : 2 * n ≤ m ^ 2 := by
        dsimp only [n, m, P']
        exact_mod_cast two_mul_card_richCurveTranslatePoints_le hf P C hr
      have hr512 : r ^ 3 < 512 := by
        calc r ^ 3 < (8 : ℝ) ^ 3 := pow_lt_pow_left₀ hr8 hr0.le (by decide)
          _ = 512 := by norm_num
      have hnr3 : n * r ^ 3 ≤ 4096 * m ^ 2 := by
        nlinarith [sq_nonneg m, hr3.le]
      have hle_main : n ≤ 4096 * m ^ 2 / r ^ 3 := (le_div_iff₀ hr3).mpr hnr3
      linarith [show (0 : ℝ) ≤ 4 * m / r by positivity]

end SzekelyBound

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete parabola witness on `EuclideanSpace ℝ (Fin 2)`: the quadratic function
`f = fun t ↦ t ^ 2` is strictly convex on `Set.univ`, and there exist a 3-point set `P` and a
2-translate set `C` realizing `curveTranslateIncidences f P C = 4` and a unique 2-rich point. -/
theorem exists_curveTranslateIncidences_parabola_witness :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) ∧
      ∃ P C : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = 3 ∧ C.card = 2 ∧
          curveTranslateIncidences (fun t : ℝ ↦ t ^ 2) P C = 4 ∧
          (richCurveTranslatePoints (fun t : ℝ ↦ t ^ 2) P C 2).card = 1 := by
  classical
  have hsc : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      rw [hb_eq]; ring
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    linarith
  let f : ℝ → ℝ := fun t ↦ t ^ 2
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p₀, p₁] at this
  have hp02 : p₀ ≠ p₂ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p₀, p₂] at this
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p₁, p₂] at this
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
  let C : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₂}
  have hP_card : P.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hp12]
    simp [hp01, hp02]
  have hC_card : C.card = 2 := Finset.card_pair hp02
  have hm0 : curveTranslateMultiplicity f C p₀ = 1 := by
    rw [curveTranslateMultiplicity_def]
    have hfilt : (C.filter fun v ↦ IsOnCurveTranslate f v p₀) = {p₀} := by
      ext v; simp only [C, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun hv ↦ ⟨Or.inl hv, by subst hv; simp [IsOnCurveTranslate, f, p₀]⟩⟩
      rintro ⟨rfl | rfl, hv⟩
      · rfl
      · norm_num [IsOnCurveTranslate, f, p₀, p₂] at hv
    rw [hfilt, Finset.card_singleton]
  have hm1 : curveTranslateMultiplicity f C p₁ = 2 := by
    rw [curveTranslateMultiplicity_def]
    have hfilt : (C.filter fun v ↦ IsOnCurveTranslate f v p₁) = C := by
      ext v; simp only [C, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> norm_num [IsOnCurveTranslate, f, p₀, p₁, p₂]
    rw [hfilt, hC_card]
  have hm2 : curveTranslateMultiplicity f C p₂ = 1 := by
    rw [curveTranslateMultiplicity_def]
    have hfilt : (C.filter fun v ↦ IsOnCurveTranslate f v p₂) = {p₂} := by
      ext v; simp only [C, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun hv ↦ ⟨Or.inr hv, by subst hv; simp [IsOnCurveTranslate, f, p₂]⟩⟩
      rintro ⟨rfl | rfl, hv⟩
      · norm_num [IsOnCurveTranslate, f, p₀, p₂] at hv
      · rfl
    rw [hfilt, Finset.card_singleton]
  have hinc : curveTranslateIncidences f P C = 4 := by
    rw [curveTranslateIncidences_eq_sum_points]
    have hnot : p₀ ∉ ({p₁, p₂} : Finset _) := by simp [hp01, hp02]
    rw [show P = insert p₀ {p₁, p₂} from rfl, Finset.sum_insert hnot, Finset.sum_pair hp12,
      hm0, hm1, hm2]
    rfl
  have hrich : richCurveTranslatePoints f P C 2 = {p₁} := by
    ext p; simp only [mem_richCurveTranslatePoints_iff, P, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun hp ↦ by subst hp; rw [hm1]; norm_num⟩
    rintro ⟨rfl | rfl | rfl, hr⟩
    · rw [hm0] at hr; norm_num at hr
    · rfl
    · rw [hm2] at hr; norm_num at hr
  exact ⟨hsc, P, C, hP_card, hC_card, hinc, by rw [hrich, Finset.card_singleton]⟩

/-- Hypothesis-sharpness witness: weakening `StrictConvexOn ℝ Set.univ f` to
`ConvexOn ℝ Set.univ f` allows two distinct curve translates `v ≠ w` to share multiple distinct
points `p ≠ q`, refuting `eq_of_isOnCurveTranslate_of_ne` without strict convexity. -/
theorem exists_not_strictConvexOn_two_intersections :
    ∃ (f : ℝ → ℝ) (v w p q : EuclideanSpace ℝ (Fin 2)),
      ConvexOn ℝ Set.univ f ∧ ¬ StrictConvexOn ℝ Set.univ f ∧
        v ≠ w ∧ p ≠ q ∧
        IsOnCurveTranslate f v p ∧ IsOnCurveTranslate f v q ∧
        IsOnCurveTranslate f w p ∧ IsOnCurveTranslate f w q := by
  let f : ℝ → ℝ := fun _ ↦ 0
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hvw : v ≠ w := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [v, w] at this
  have hpq : p ≠ q := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; norm_num [p, q] at this
  have hnot_sc : ¬ StrictConvexOn ℝ Set.univ f := fun hsc ↦ by
    have hlt := @hsc.2 0 trivial 1 trivial (by norm_num) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    simp [f] at hlt
  exact ⟨f, v, w, p, q, convexOn_const 0 convex_univ, hnot_sc, hvw, hpq,
    by simp [IsOnCurveTranslate, f, v, p],
    by simp [IsOnCurveTranslate, f, v, q],
    by simp [IsOnCurveTranslate, f, w, p],
    by simp [IsOnCurveTranslate, f, w, q]⟩

end Witnesses

end EuclideanSpace
