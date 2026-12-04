module

public import PaperLib.Analysis.GromovHyperbolicDomains.ThinTriangles
public import PaperLib.Geometry.Hyperbolic.ConvexHull

import Mathlib.Analysis.Convex.Caratheodory

/-!
# Uniform Quasi-Convexity of Cyclic Loxodromic Thin Parts in Hyperbolic Space

Unconditional proof under standard Lean axioms of uniform quasi-convexity for geodesically
star-convex subsets and
cyclic loxodromic thin parts in every finite-dimensional hyperbolic space
`HyperboloidSpace V`:

1. **Geodesic joins, iterated geodesic hulls, and star-convexity in $\mathrm{CAT}(0)$ and Rips
   hyperbolic spaces** (`Metric`):
   `Metric.geodesicSegJoin`, `Metric.iteratedGeodesicHull`, `Metric.IsGeodesicallyStarConvex`,
   `Metric.isGeodesicallyConvex_closure`, and the Rips slim-triangle induction
   `Metric.iteratedGeodesicHull_subset_cthickening` (every $j$-fold geodesic join of a
   star-convex set lies in its $(j\delta)$-neighborhood).
2. **Beltrami–Klein geodesic segments and Carathéodory finite-step hull** (`TauCeti`):
   `TauCeti.kleinBall_geodesicSegment_subset_segment`,
   `TauCeti.segment_subset_kleinBall_geodesicSegment`,
   `TauCeti.kleinBall_image_iteratedGeodesicHull_eq_convexHull`,
   `TauCeti.isGeodesicallyConvex_iteratedGeodesicHull_finrank`, and
   `TauCeti.closedGeodesicConvexHull_subset_closure_iteratedGeodesicHull`.
3. **Uniform thin-part quasi-convexity for cyclic loxodromic groups** (`TauCeti`):
   `TauCeti.thinPartQuasiConvexityConst`, `TauCeti.thinPartQuasiConvexityConst_nonneg`,
   `TauCeti.closedGeodesicConvexHull_subset_cthickening_of_starConvex`,
   `TauCeti.translationLength_zpow`, `TauCeti.isGeodesicallyStarConvex_thinPart_zpowers`,
   `TauCeti.closedGeodesicConvexHull_thinPart_zpowers_subset_cthickening`,
   `TauCeti.thickenedConvexHull_zpowers_subset_cthickening_thinPart`,
   `TauCeti.thinPart_zpowers_subset_loxodromicAxis_of_le`,
   `TauCeti.thickenedConvexHull_zpowers_subset_loxodromicAxis_of_le`,
   `TauCeti.thickenedConvexHull_zpowers_subset_cthickening_thinPart_union_axis`,
   together with concrete nontrivial positive and negative witnesses.

## Main declarations

- `Metric.geodesicSegJoin`, `Metric.iteratedGeodesicHull`, `Metric.IsGeodesicallyStarConvex`,
  `Metric.isGeodesicallyConvex_closure`, `Metric.iteratedGeodesicHull_subset_cthickening`.
- `TauCeti.kleinBall_geodesicSegment_subset_segment`,
  `TauCeti.segment_subset_kleinBall_geodesicSegment`,
  `TauCeti.kleinBall_image_iteratedGeodesicHull_eq_convexHull`,
  `TauCeti.closedGeodesicConvexHull_subset_closure_iteratedGeodesicHull`.
- `TauCeti.thinPartQuasiConvexityConst`,
  `TauCeti.closedGeodesicConvexHull_subset_cthickening_of_starConvex`,
  `TauCeti.translationLength_zpow`, `TauCeti.isGeodesicallyStarConvex_thinPart_zpowers`,
  `TauCeti.closedGeodesicConvexHull_thinPart_zpowers_subset_cthickening`,
  `TauCeti.thickenedConvexHull_zpowers_subset_cthickening_thinPart`,
  `TauCeti.thinPart_zpowers_subset_loxodromicAxis_of_le`,
  `TauCeti.thickenedConvexHull_zpowers_subset_loxodromicAxis_of_le`,
  `TauCeti.thickenedConvexHull_zpowers_subset_cthickening_thinPart_union_axis`.
-/

@[expose] public section

noncomputable section
open PaperLib.Geometry.Hyperbolic PaperLib.Geometry.Hyperbolic.HyperboloidSpace

open Metric Set
open scoped InnerProductSpace Topology

/-! ### 1. Geodesic joins, iterated geodesic hulls, and star-convexity in metric spaces -/

namespace Metric

section GeodesicJoinAndStarConvex

variable {X : Type*} [PseudoMetricSpace X]

/-- The geodesic join of two subsets $A, B \subseteq X$: the union of all images of constant-speed
minimizing geodesic segments from points of $A$ to points of $B$. -/
def geodesicSegJoin (A B : Set X) : Set X :=
  {z : X | ∃ x ∈ A, ∃ y ∈ B, ∃ γ : ℝ → X,
    TauCeti.IsGeodesicSegment γ x y ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ t = z}

/-- Definitional equality for `Metric.geodesicSegJoin`. -/
theorem geodesicSegJoin_def (A B : Set X) :
    geodesicSegJoin A B =
      {z : X | ∃ x ∈ A, ∃ y ∈ B, ∃ γ : ℝ → X,
        TauCeti.IsGeodesicSegment γ x y ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ t = z} := rfl

/-- Membership characterization for `Metric.geodesicSegJoin`. -/
@[simp, grind =] theorem mem_geodesicSegJoin_iff {A B : Set X} {z : X} :
    z ∈ geodesicSegJoin A B ↔
      ∃ x ∈ A, ∃ y ∈ B, ∃ γ : ℝ → X,
        TauCeti.IsGeodesicSegment γ x y ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ t = z := Iff.rfl

/-- Every point of $A$ belongs to `Metric.geodesicSegJoin A B` when $A \subseteq B$ or via the
constant geodesic when $A \cap B$ suffices; in particular, `A ⊆ geodesicSegJoin A A`. -/
theorem subset_geodesicSegJoin_self (A : Set X) : A ⊆ geodesicSegJoin A A :=
  fun x hx ↦ ⟨x, hx, x, hx, fun _ ↦ x, TauCeti.isGeodesicSegment_const x,
    0, left_mem_Icc.mpr zero_le_one, rfl⟩

/-- Monotonicity of `Metric.geodesicSegJoin` in both arguments. -/
theorem geodesicSegJoin_mono {A₁ A₂ B₁ B₂ : Set X} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    geodesicSegJoin A₁ B₁ ⊆ geodesicSegJoin A₂ B₂ :=
  fun _ ⟨x, hx, y, hy, γ, hγ, t, ht, htz⟩ ↦ ⟨x, hA hx, y, hB hy, γ, hγ, t, ht, htz⟩

/-- The $j$-th iterated geodesic hull of $S \subseteq X$, defined inductively by
`iteratedGeodesicHull 0 S = S` and
`iteratedGeodesicHull (j + 1) S = geodesicSegJoin (iteratedGeodesicHull j S) S`. -/
def iteratedGeodesicHull : ℕ → Set X → Set X
  | 0, S => S
  | j + 1, S => geodesicSegJoin (iteratedGeodesicHull j S) S

/-- Definitional equality for `Metric.iteratedGeodesicHull` at $j = 0$. -/
@[simp, grind =] theorem iteratedGeodesicHull_zero (S : Set X) :
    iteratedGeodesicHull 0 S = S := rfl

/-- Definitional equality for `Metric.iteratedGeodesicHull` at $j + 1$. -/
@[simp, grind =] theorem iteratedGeodesicHull_succ (j : ℕ) (S : Set X) :
    iteratedGeodesicHull (j + 1) S = geodesicSegJoin (iteratedGeodesicHull j S) S := rfl

/-- Monotonicity of `Metric.iteratedGeodesicHull` in the subset argument. -/
theorem iteratedGeodesicHull_mono_set (j : ℕ) {S T : Set X} (hST : S ⊆ T) :
    iteratedGeodesicHull j S ⊆ iteratedGeodesicHull j T := by
  induction j with
  | zero => exact hST
  | succ j ih => exact geodesicSegJoin_mono ih hST

/-- In any pseudometric space, `iteratedGeodesicHull j S ⊆ iteratedGeodesicHull (j + 1) S`. -/
theorem iteratedGeodesicHull_subset_succ (j : ℕ) (S : Set X) :
    iteratedGeodesicHull j S ⊆ iteratedGeodesicHull (j + 1) S := by
  induction j with
  | zero => exact subset_geodesicSegJoin_self S
  | succ j ih =>
      intro z ⟨x, hx, y, hy, γ, hγ, t, ht, htz⟩
      exact ⟨x, ih hx, y, hy, γ, hγ, t, ht, htz⟩

/-- `Metric.iteratedGeodesicHull` is monotone in the step count $j$. -/
theorem iteratedGeodesicHull_mono_step {i j : ℕ} (hij : i ≤ j) (S : Set X) :
    iteratedGeodesicHull i S ⊆ iteratedGeodesicHull j S := by
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (iteratedGeodesicHull_subset_succ _ S)

/-- For every $j \in \mathbb{N}$, `S ⊆ iteratedGeodesicHull j S`. -/
theorem subset_iteratedGeodesicHull (j : ℕ) (S : Set X) : S ⊆ iteratedGeodesicHull j S :=
  iteratedGeodesicHull_mono_step (Nat.zero_le j) S

/-- A subset $S \subseteq X$ is *geodesically star-convex* with respect to $p_0 \in X$ if
$p_0 \in S$ and every constant-speed minimizing geodesic segment from $p_0$ to a point of $S$
remains inside $S$. -/
def IsGeodesicallyStarConvex (p₀ : X) (S : Set X) : Prop :=
  p₀ ∈ S ∧ ∀ y ∈ S, ∀ γ : ℝ → X,
    TauCeti.IsGeodesicSegment γ p₀ y → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S

/-- Definitional equality for `Metric.IsGeodesicallyStarConvex`. -/
theorem isGeodesicallyStarConvex_def (p₀ : X) (S : Set X) :
    IsGeodesicallyStarConvex p₀ S =
      (p₀ ∈ S ∧ ∀ y ∈ S, ∀ γ : ℝ → X,
        TauCeti.IsGeodesicSegment γ p₀ y → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) := rfl

/-- Characterization of `Metric.IsGeodesicallyStarConvex`. -/
@[simp, grind =] theorem isGeodesicallyStarConvex_iff {p₀ : X} {S : Set X} :
    IsGeodesicallyStarConvex p₀ S ↔
      p₀ ∈ S ∧ ∀ y ∈ S, ∀ γ : ℝ → X,
        TauCeti.IsGeodesicSegment γ p₀ y → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := Iff.rfl

/-- Every geodesically convex subset containing $p_0$ is geodesically star-convex at $p_0$. -/
theorem IsGeodesicallyConvex.isGeodesicallyStarConvex {p₀ : X} {S : Set X}
    (hS : IsGeodesicallyConvex S) (hp₀ : p₀ ∈ S) : IsGeodesicallyStarConvex p₀ S :=
  ⟨hp₀, fun _ hy _ hγ _ ht ↦ isGeodesicallyConvex_iff.mp hS hγ hp₀ hy _ ht⟩

/-- An empty set is never geodesically star-convex. -/
theorem not_isGeodesicallyStarConvex_empty (p₀ : X) :
    ¬ IsGeodesicallyStarConvex p₀ (∅ : Set X) := fun h ↦ h.1

end GeodesicJoinAndStarConvex

section CATZeroAndRips

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- In a $\mathrm{CAT}(0)$ metric space, the closure of a geodesically convex set is geodesically
convex. -/
theorem isGeodesicallyConvex_closure {C : Set X} (hC : IsGeodesicallyConvex C) :
    IsGeodesicallyConvex (closure C) := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  rw [Metric.mem_closure_iff] at hx hy ⊢
  intro ε hε
  obtain ⟨x', hx', hxx'⟩ := hx ε hε
  obtain ⟨y', hy', hyy'⟩ := hy ε hε
  obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x' y'
  refine ⟨σ t, isGeodesicallyConvex_iff.mp hC hσ hx' hy' t ht, ?_⟩
  have hle := hγ.dist_le_add hσ ht
  have h1 : (1 - t) * dist x x' ≤ (1 - t) * ε :=
    mul_le_mul_of_nonneg_left hxx'.le (sub_nonneg.mpr ht.2)
  have h2 : t * dist y y' ≤ t * ε := mul_le_mul_of_nonneg_left hyy'.le ht.1
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith
  · have h2' : t * dist y y' < t * ε := mul_lt_mul_of_pos_left hyy' ht0
    linarith

private lemma cthickening_starConvex_join {p₀ : X} {S : Set X} {δ r : ℝ}
    (hS : IsGeodesicallyStarConvex p₀ S) (hRips : IsRipsHyperbolic X δ) (hr : 0 ≤ r) :
    geodesicSegJoin (cthickening r S) S ⊆ cthickening (r + δ) S := by
  rintro z ⟨x, hx, y, hy, γ, hγ, t, ht, rfl⟩
  have hSne : S.Nonempty := ⟨p₀, hS.1⟩
  have hδ : 0 ≤ δ := hRips.1
  have hle_inf : infDist (γ t) S ≤ r + δ := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hinf_x : infDist x S ≤ r := by
      rw [infDist, ← ENNReal.toReal_ofReal hr]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.mp hx)
    obtain ⟨x', hx', hxx'⟩ := (infDist_lt_iff hSne).mp
      (lt_of_le_of_lt hinf_x (lt_add_of_pos_right r hη))
    obtain ⟨γx'y, hγx'y⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x' y
    obtain ⟨γpx', hγpx'⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p₀ x'
    obtain ⟨γpy, hγpy⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p₀ y
    have hdist_seg : dist (γ t) (γx'y t) ≤ r + η := by
      have h1 := hγ.dist_le_add hγx'y ht
      rw [dist_self, mul_zero, add_zero] at h1
      have h2 : (1 - t) * dist x x' ≤ 1 * dist x x' :=
        mul_le_mul_of_nonneg_right (sub_le_self 1 ht.1) dist_nonneg
      linarith
    have hslim := hRips.2 p₀ x' y γpx' γx'y γpy hγpx' hγx'y hγpy
    obtain ⟨q, hq | hq, hqd⟩ := hslim.2.2.1 t ht
    · rcases hq with ⟨s, hs, rfl⟩
      have hmem : γpx' s ∈ S := hS.2 x' hx' γpx' hγpx' s hs
      have htri := dist_triangle (γ t) (γx'y t) (γpx' s)
      exact (infDist_le_dist_of_mem hmem).trans (by linarith)
    · rcases hq with ⟨s, hs, rfl⟩
      have hmem : γpy s ∈ S := hS.2 y hy γpy hγpy s hs
      have htri := dist_triangle (γ t) (γx'y t) (γpy s)
      exact (infDist_le_dist_of_mem hmem).trans (by linarith)
  rw [mem_cthickening_iff, ← ENNReal.ofReal_toReal (infEDist_ne_top hSne)]
  exact ENNReal.ofReal_le_ofReal hle_inf

/-- **Rips slim-triangle bound for star-convex sets**: in a $\mathrm{CAT}(0)$ Rips
$\delta$-hyperbolic metric space, every $j$-th iterated geodesic hull of a geodesically
star-convex set $S$ is contained in `Metric.cthickening (j * δ) S`. -/
theorem iteratedGeodesicHull_subset_cthickening {p₀ : X} {S : Set X} {δ : ℝ}
    (hS : IsGeodesicallyStarConvex p₀ S) (hRips : IsRipsHyperbolic X δ) (j : ℕ) :
    iteratedGeodesicHull j S ⊆ cthickening ((j : ℝ) * δ) S := by
  induction j with
  | zero =>
      simp only [iteratedGeodesicHull_zero, Nat.cast_zero, zero_mul]
      exact self_subset_cthickening _
  | succ j ih =>
      have hjδ : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hRips.1
      rw [iteratedGeodesicHull_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (geodesicSegJoin_mono ih Subset.rfl).trans (cthickening_starConvex_join hS hRips hjδ)

end CATZeroAndRips

end Metric

/-! ### 2. Beltrami–Klein geodesic segments and Carathéodory finite-step convex hull -/

namespace TauCeti

section KleinSegments

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma hyperboloid_geodesic_coords {p q : HyperboloidSpace V} (hpq : p ≠ q)
    {γ : ℝ → HyperboloidSpace V} (hγ : IsGeodesicSegment γ p q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ((γ t).toHyperboloid : ℝ × V) =
      (Real.sinh ((1 - t) * dist p q) / Real.sinh (dist p q)) • (p.toHyperboloid : ℝ × V) +
        (Real.sinh (t * dist p q) / Real.sinh (dist p q)) • (q.toHyperboloid : ℝ × V) := by
  set L := dist p q
  have hL : 0 < L := dist_pos.mpr hpq
  have hsh : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  have hlxy : lorentzForm (p.toHyperboloid : ℝ × V) q.toHyperboloid = -Real.cosh L := by
    linarith [HyperboloidSpace.cosh_dist p q]
  let w := Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid
  have hw_sq : lorentzForm (w : ℝ × V) w = Real.sinh L ^ 2 := by
    have h1 := Hyperboloid.lorentzForm_tangentProjection_self p.toHyperboloid q.toHyperboloid
    rw [Hyperboloid.lorentzForm_self_eq_neg_one, hlxy, neg_sq] at h1
    change lorentzForm (Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid : ℝ × V)
      (Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid) = _
    linarith [Real.cosh_sq_sub_sinh_sq L]
  let v : Hyperboloid.tangent p.toHyperboloid := (Real.sinh L)⁻¹ • w
  have hv : lorentzForm (v : ℝ × V) v = 1 := by
    change lorentzForm ((Real.sinh L)⁻¹ • (w : ℝ × V)) ((Real.sinh L)⁻¹ • (w : ℝ × V)) = 1
    simp only [map_smul, smul_apply, smul_eq_mul, hw_sq]; field_simp [hsh.ne']
  let σ : ℝ → HyperboloidSpace V := fun s ↦ HyperboloidSpace.geodesicLine p v hv (s * L)
  have hσ : IsGeodesicSegment σ p q := by
    refine ⟨by simp [σ], ?_, fun s₁ _ s₂ _ ↦ by
      simp only [σ, HyperboloidSpace.dist_geodesicLine, ← sub_mul, abs_mul, abs_of_pos hL, L]⟩
    apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    rw [show σ 1 = HyperboloidSpace.geodesicLine p v hv (1 * L) from rfl, one_mul,
      HyperboloidSpace.val_geodesicLine]
    change Real.cosh L • (p.toHyperboloid : ℝ × V) +
        Real.sinh L • ((Real.sinh L)⁻¹ • (w : ℝ × V)) = (q.toHyperboloid : ℝ × V)
    rw [smul_smul, mul_inv_cancel₀ hsh.ne', one_smul,
      show (w : ℝ × V) = _ from Hyperboloid.coe_tangentProjection _ _, hlxy, neg_smul]; abel
  have hEq : γ t = σ t := hγ.eqOn hσ ht
  rw [hEq]
  change ((HyperboloidSpace.geodesicLine p v hv (t * L)).toHyperboloid : ℝ × V) = _
  rw [HyperboloidSpace.val_geodesicLine]
  change Real.cosh (t * L) • (p.toHyperboloid : ℝ × V) +
      Real.sinh (t * L) • ((Real.sinh L)⁻¹ • (w : ℝ × V)) = _
  rw [show (w : ℝ × V) = (q.toHyperboloid : ℝ × V) +
      lorentzForm (p.toHyperboloid : ℝ × V) q.toHyperboloid • (p.toHyperboloid : ℝ × V) from
    Hyperboloid.coe_tangentProjection _ _, hlxy, neg_smul]
  have hcoeff : Real.cosh (t * L) - Real.sinh (t * L) * ((Real.sinh L)⁻¹ * Real.cosh L) =
      Real.sinh ((1 - t) * L) / Real.sinh L := by
    have hsub : (1 - t) * L = L - t * L := by ring
    rw [hsub, Real.sinh_sub]
    field_simp [hsh.ne']
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg, smul_eq_mul, ← hcoeff, div_eq_mul_inv]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_add, smul_neg, smul_smul, ← hcoeff,
      div_eq_mul_inv]
    module

/-- Every hyperbolic geodesic segment maps under the Beltrami–Klein gnomonic projection into the
Euclidean line segment between the projected endpoints. -/
theorem kleinBall_geodesicSegment_subset_segment {p q : HyperboloidSpace V}
    {γ : ℝ → HyperboloidSpace V} (hγ : IsGeodesicSegment γ p q) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (hyperboloidToKlein (γ t)).toBall.1 ∈
      segment ℝ (hyperboloidToKlein p).toBall.1 (hyperboloidToKlein q).toBall.1 := by
  by_cases hpq : p = q
  · subst hpq
    rw [hγ.eqOn (isGeodesicSegment_const p) ht]
    exact left_mem_segment ℝ _ _
  set L := dist p q
  have hL : 0 < L := dist_pos.mpr hpq
  have hsh : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  set a := Real.sinh ((1 - t) * L) / Real.sinh L
  set b := Real.sinh (t * L) / Real.sinh L
  have ha : 0 ≤ a := div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr ht.2) hL.le))
    hsh.le
  have hb : 0 ≤ b := div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ht.1 hL.le)) hsh.le
  have hcoord := hyperboloid_geodesic_coords hpq hγ ht
  set p₁ := (p.toHyperboloid : ℝ × V).1
  set q₁ := (q.toHyperboloid : ℝ × V).1
  set T := ((γ t).toHyperboloid : ℝ × V).1
  have hfst : T = a * p₁ + b * q₁ := by
    simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hcoord
  have hsnd : ((γ t).toHyperboloid : ℝ × V).2 =
      a • (p.toHyperboloid : ℝ × V).2 + b • (q.toHyperboloid : ℝ × V).2 := by
    simpa only [Prod.snd_add, Prod.smul_snd] using congrArg Prod.snd hcoord
  have hT : 0 < T := (γ t).time_pos
  have hp1 : 0 < p₁ := p.time_pos
  have hq1 : 0 < q₁ := q.time_pos
  refine ⟨a * p₁ / T, b * q₁ / T,
    div_nonneg (mul_nonneg ha hp1.le) hT.le, div_nonneg (mul_nonneg hb hq1.le) hT.le, ?_, ?_⟩
  · rw [← add_div, ← hfst, div_self hT.ne']
  · rw [val_hyperboloidToKlein, val_hyperboloidToKlein, val_hyperboloidToKlein,
      show ((γ t).toHyperboloid : ℝ × V).1 = T from rfl,
      show (p.toHyperboloid : ℝ × V).1 = p₁ from rfl,
      show (q.toHyperboloid : ℝ × V).1 = q₁ from rfl, hsnd,
      smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1; field_simp [hT.ne', hp1.ne']
    · congr 1; field_simp [hT.ne', hq1.ne']

/-- Every point on the Euclidean line segment between two projected Beltrami–Klein points lies on
the projected image of a hyperbolic geodesic segment between the two points. -/
theorem segment_subset_kleinBall_geodesicSegment {p q : HyperboloidSpace V} {x : V}
    (hx : x ∈ segment ℝ (hyperboloidToKlein p).toBall.1 (hyperboloidToKlein q).toBall.1) :
    ∃ (γ : ℝ → HyperboloidSpace V) (_ : IsGeodesicSegment γ p q) (t : ℝ),
      t ∈ Icc (0 : ℝ) 1 ∧ (hyperboloidToKlein (γ t)).toBall.1 = x := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p q
  by_cases hpq : p = q
  · subst hpq
    rw [segment_same, mem_singleton_iff] at hx
    exact ⟨γ, hγ, 0, left_mem_Icc.mpr zero_le_one, by rw [hγ.source, hx]⟩
  obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hx
  set L := dist p q
  have hL : 0 < L := dist_pos.mpr hpq
  have hsh : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  set p₁ := (p.toHyperboloid : ℝ × V).1
  set q₁ := (q.toHyperboloid : ℝ × V).1
  have hp₁ : 0 < p₁ := p.time_pos
  have hq₁ : 0 < q₁ := q.time_pos
  let f : ℝ → ℝ := fun t ↦
    (Real.sinh (t * L) / Real.sinh L * q₁) /
      (Real.sinh ((1 - t) * L) / Real.sinh L * p₁ + Real.sinh (t * L) / Real.sinh L * q₁)
  have hden_pos : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < Real.sinh ((1 - t) * L) / Real.sinh L * p₁ + Real.sinh (t * L) / Real.sinh L * q₁ := by
    intro t ht
    have hcoord := hyperboloid_geodesic_coords hpq hγ ht
    have hfst : ((γ t).toHyperboloid : ℝ × V).1 =
        Real.sinh ((1 - t) * L) / Real.sinh L * p₁ + Real.sinh (t * L) / Real.sinh L * q₁ := by
      simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hcoord
    rw [← hfst]
    exact (γ t).time_pos
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ (hden_pos t ht).ne'
  have hf0 : f 0 = 0 := by
    simp only [f, zero_mul, Real.sinh_zero, zero_div, zero_mul, sub_zero, one_mul,
      div_self hsh.ne', one_mul, add_zero, zero_div]
  have hf1 : f 1 = 1 := by
    simp only [f, one_mul, div_self hsh.ne', sub_self, zero_mul, Real.sinh_zero, zero_div,
      zero_mul, zero_add, div_self hq₁.ne']
  have hv_mem : v ∈ Icc (f 0) (f 1) := by rw [hf0, hf1]; exact ⟨hv, by linarith⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont hv_mem
  refine ⟨γ, hγ, t, ht, ?_⟩
  have hcoord := hyperboloid_geodesic_coords hpq hγ ht
  set a := Real.sinh ((1 - t) * L) / Real.sinh L
  set b := Real.sinh (t * L) / Real.sinh L
  set T := ((γ t).toHyperboloid : ℝ × V).1
  have hfst : T = a * p₁ + b * q₁ := by
    simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hcoord
  have hsnd : ((γ t).toHyperboloid : ℝ × V).2 =
      a • (p.toHyperboloid : ℝ × V).2 + b • (q.toHyperboloid : ℝ × V).2 := by
    simpa only [Prod.snd_add, Prod.smul_snd] using congrArg Prod.snd hcoord
  have hT : 0 < T := (γ t).time_pos
  have hbq : b * q₁ / T = v := by simpa only [f, a, b, T, hfst] using hft
  have hap : a * p₁ / T = u := by
    have hsum : a * p₁ / T + b * q₁ / T = 1 := by rw [← add_div, ← hfst, div_self hT.ne']
    linarith
  rw [← hcomb, ← hap, ← hbq, val_hyperboloidToKlein, val_hyperboloidToKlein,
    val_hyperboloidToKlein,
    show ((γ t).toHyperboloid : ℝ × V).1 = T from rfl,
    show (p.toHyperboloid : ℝ × V).1 = p₁ from rfl,
    show (q.toHyperboloid : ℝ × V).1 = q₁ from rfl, hsnd,
    smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1; field_simp [hT.ne', hp₁.ne']
  · congr 1; field_simp [hT.ne', hq₁.ne']

/-- The Beltrami–Klein projection sends `Metric.geodesicSegJoin A B` onto the Euclidean join of the
projected images of $A$ and $B$. -/
private lemma kleinBall_image_geodesicSegJoin (A B : Set (HyperboloidSpace V)) :
    (fun p ↦ (hyperboloidToKlein p).toBall.1) '' geodesicSegJoin A B =
      ⋃ (x ∈ (fun p ↦ (hyperboloidToKlein p).toBall.1) '' A)
        (y ∈ (fun p ↦ (hyperboloidToKlein p).toBall.1) '' B), segment ℝ x y := by
  ext z
  simp only [mem_image, mem_geodesicSegJoin_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨w, ⟨p, hp, q, hq, γ, hγ, t, ht, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, kleinBall_geodesicSegment_subset_segment hγ ht⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hz⟩
    obtain ⟨γ, hγ, t, ht, hzt⟩ := segment_subset_kleinBall_geodesicSegment hz
    exact ⟨γ t, ⟨p, hp, q, hq, γ, hγ, t, ht, rfl⟩, hzt⟩

private lemma finset_convex_comb_mem_klein_iteratedGeodesicHull {S : Set (HyperboloidSpace V)}
    {k : ℕ} :
    ∀ {ι : Type*} [Fintype ι], Fintype.card ι = k + 1 →
      ∀ (z : ι → V) (w : ι → ℝ),
        range z ⊆ (fun p ↦ (hyperboloidToKlein p).toBall.1) '' S →
        (∀ i, 0 < w i) → ∑ i, w i = 1 →
        ∑ i, w i • z i ∈
          (fun p ↦ (hyperboloidToKlein p).toBall.1) '' iteratedGeodesicHull k S := by
  induction k with
  | zero =>
      intro ι _ hcard z w hrange _ hsum
      have : Unique ι := Fintype.card_eq_one_iff_nonempty_unique.mp hcard |>.some
      have hw : w default = 1 := by simpa [Fintype.sum_unique] using hsum
      have hcomb : ∑ i, w i • z i = z default := by simp [hw]
      rw [iteratedGeodesicHull_zero, hcomb]
      exact hrange (mem_range_self default)
  | succ k ih =>
      classical
      intro ι _ hcard z w hrange hw_pos hsum
      have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨i₀⟩ := hne
      let ι' := {i : ι // i ≠ i₀}
      have hcard' : Fintype.card ι' = k + 1 := by
        have h := Fintype.card_subtype_compl (fun i : ι ↦ i = i₀)
        rw [Fintype.card_subtype_eq i₀, hcard] at h
        exact h.trans (by omega)
      have herase_sum : ∀ f : ι → ℝ, ∑ i : ι', f i.1 + f i₀ = ∑ i : ι, f i := by
        intro f
        have hsub : ∑ i : ι', f i.1 = ∑ i ∈ Finset.univ.erase i₀, f i := by
          refine (Finset.sum_bij (fun (a : ι') _ ↦ a.1)
            (fun a _ ↦ Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ a.1⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl))
        rw [hsub, add_comm, Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
      have hsum_split : ∑ i : ι', w i.1 + w i₀ = 1 := (herase_sum w).trans hsum
      set s : ℝ := ∑ i : ι', w i.1
      have hs_pos : 0 < s := by
        have hne' : Nonempty ι' := Fintype.card_pos_iff.mp (by omega)
        exact Finset.sum_pos (fun i _ ↦ hw_pos i.1) Finset.univ_nonempty
      let w' : ι' → ℝ := fun i ↦ w i.1 / s
      have hw'_pos : ∀ i : ι', 0 < w' i := fun i ↦ div_pos (hw_pos i.1) hs_pos
      have hw'_sum : ∑ i : ι', w' i = 1 := by
        simp only [w', ← Finset.sum_div]
        exact div_self hs_pos.ne'
      have hrange' : range (fun i : ι' ↦ z i.1) ⊆
          (fun p ↦ (hyperboloidToKlein p).toBall.1) '' S := by
        rintro _ ⟨i, rfl⟩
        exact hrange (mem_range_self i.1)
      have hprev := ih hcard' (fun i : ι' ↦ z i.1) w' hrange' hw'_pos hw'_sum
      have hcomb_split : ∑ i : ι, w i • z i = s • (∑ i : ι', w' i • z i.1) + w i₀ • z i₀ := by
        have h1 : ∑ i : ι, w i • z i = ∑ i : ι', w i.1 • z i.1 + w i₀ • z i₀ := by
          have hsub : ∑ i : ι', w i.1 • z i.1 = ∑ i ∈ Finset.univ.erase i₀, w i • z i :=
            Finset.sum_bij (fun (a : ι') _ ↦ a.1)
              (fun a _ ↦ Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ a.1⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsub, add_comm,
            Finset.add_sum_erase Finset.univ (fun i ↦ w i • z i) (Finset.mem_univ i₀)]
        rw [h1, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
      rw [iteratedGeodesicHull_succ, kleinBall_image_geodesicSegJoin, hcomb_split]
      simp only [mem_iUnion, exists_prop]
      exact ⟨∑ i : ι', w' i • z i.1, hprev, z i₀, hrange (mem_range_self i₀),
        s, w i₀, hs_pos.le, (hw_pos i₀).le, hsum_split, rfl⟩

/-- **Carathéodory finite-step hull in the Beltrami–Klein ball**: in finite-dimensional hyperbolic
space `HyperboloidSpace V` with $d = \dim_{\mathbb{R}} V$, the Beltrami–Klein image of
`Metric.iteratedGeodesicHull d S` equals the Euclidean convex hull of the Beltrami–Klein image
of $S$. -/
theorem kleinBall_image_iteratedGeodesicHull_eq_convexHull [FiniteDimensional ℝ V]
    (S : Set (HyperboloidSpace V)) :
    (fun p ↦ (hyperboloidToKlein p).toBall.1) ''
        iteratedGeodesicHull (Module.finrank ℝ V) S =
      convexHull ℝ ((fun p ↦ (hyperboloidToKlein p).toBall.1) '' S) := by
  let π : HyperboloidSpace V → V := fun p ↦ (hyperboloidToKlein p).toBall.1
  refine Subset.antisymm ?_ ?_
  · suffices h : ∀ j : ℕ, π '' iteratedGeodesicHull j S ⊆ convexHull ℝ (π '' S) from
      h (Module.finrank ℝ V)
    intro j
    induction j with
    | zero => exact subset_convexHull ℝ (π '' S)
    | succ j ih =>
        rw [iteratedGeodesicHull_succ, kleinBall_image_geodesicSegJoin]
        refine iUnion₂_subset fun x hx ↦ iUnion₂_subset fun y hy ↦ ?_
        exact (convex_convexHull ℝ (π '' S)).segment_subset (ih hx) (subset_convexHull ℝ _ hy)
  · intro x hx
    obtain ⟨ι, hfin, z, w, hrange, hind, hw_pos, hw_sum, hcomb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx
    have hcard_le : Fintype.card ι ≤ Module.finrank ℝ V + 1 :=
      hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    have hcard_pos : 0 < Fintype.card ι := by
      by_contra h0
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
      simp at hw_sum
    let k := Fintype.card ι - 1
    have hk_eq : Fintype.card ι = k + 1 := by omega
    have hk_le : k ≤ Module.finrank ℝ V := by omega
    have hmem_k : x ∈ π '' iteratedGeodesicHull k S := by
      rw [← hcomb]
      exact finset_convex_comb_mem_klein_iteratedGeodesicHull hk_eq z w hrange hw_pos hw_sum
    exact image_mono (iteratedGeodesicHull_mono_step hk_le S) hmem_k

/-- In finite-dimensional hyperbolic space `HyperboloidSpace V` with
$d = \dim_{\mathbb{R}} V$, `Metric.iteratedGeodesicHull d S` is geodesically convex. -/
theorem isGeodesicallyConvex_iteratedGeodesicHull_finrank [FiniteDimensional ℝ V]
    (S : Set (HyperboloidSpace V)) :
    IsGeodesicallyConvex (iteratedGeodesicHull (Module.finrank ℝ V) S) := by
  let π : HyperboloidSpace V → V := fun p ↦ (hyperboloidToKlein p).toBall.1
  have hπ_inj : Function.Injective π := fun p q h ↦
    hyperboloidToKlein.injective (KleinBall.ext h)
  rw [isGeodesicallyConvex_iff]
  intro γ p q hγ hp hq t ht
  have hseg : π (γ t) ∈ segment ℝ (π p) (π q) :=
    kleinBall_geodesicSegment_subset_segment hγ ht
  have hp' : π p ∈ convexHull ℝ (π '' S) := by
    rw [← kleinBall_image_iteratedGeodesicHull_eq_convexHull]; exact ⟨p, hp, rfl⟩
  have hq' : π q ∈ convexHull ℝ (π '' S) := by
    rw [← kleinBall_image_iteratedGeodesicHull_eq_convexHull]; exact ⟨q, hq, rfl⟩
  have hmem : π (γ t) ∈ π '' iteratedGeodesicHull (Module.finrank ℝ V) S := by
    rw [kleinBall_image_iteratedGeodesicHull_eq_convexHull]
    exact (convex_convexHull ℝ (π '' S)).segment_subset hp' hq' hseg
  rcases hmem with ⟨w, hw, hw_eq⟩
  exact hπ_inj hw_eq ▸ hw

/-- In finite-dimensional hyperbolic space `HyperboloidSpace V`, the closed geodesic convex
hull of any subset $S$ is contained in the closure of the $(\dim_{\mathbb{R}} V)$-th iterated
geodesic hull of $S$. -/
theorem closedGeodesicConvexHull_subset_closure_iteratedGeodesicHull [FiniteDimensional ℝ V]
    (S : Set (HyperboloidSpace V)) :
    closedGeodesicConvexHull S ⊆ closure (iteratedGeodesicHull (Module.finrank ℝ V) S) :=
  closedGeodesicConvexHull_min isClosed_closure
    (isGeodesicallyConvex_closure (isGeodesicallyConvex_iteratedGeodesicHull_finrank S))
    ((subset_iteratedGeodesicHull (Module.finrank ℝ V) S).trans subset_closure)

end KleinSegments

/-! ### 3. Uniform thin-part quasi-convexity for star-convex sets and cyclic loxodromic groups -/

section ThinPartQuasiConvexity

/-- The uniform quasi-convexity constant $K(V) = 4 (\dim_{\mathbb{R}} V) \log 8$ for
geodesically star-convex subsets and cyclic loxodromic thin parts in
`HyperboloidSpace V`. -/
def thinPartQuasiConvexityConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℝ :=
  (Module.finrank ℝ V : ℝ) * (4 * Real.log 8)

/-- Definitional equality for `TauCeti.thinPartQuasiConvexityConst`. -/
theorem thinPartQuasiConvexityConst_def (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    thinPartQuasiConvexityConst V = (Module.finrank ℝ V : ℝ) * (4 * Real.log 8) := rfl

/-- The uniform thin-part quasi-convexity constant `TauCeti.thinPartQuasiConvexityConst V` is
always nonnegative. -/
theorem thinPartQuasiConvexityConst_nonneg (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : 0 ≤ thinPartQuasiConvexityConst V :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

/-- **Uniform quasi-convexity of star-convex sets in finite-dimensional hyperbolic space**:
if $S \subseteq \mathbb{H}_{\mathrm{L}}(V)$ is geodesically star-convex with respect to $p_0$, then
its closed geodesic convex hull is contained in the closed $K(V)$-neighborhood of $S$. -/
theorem closedGeodesicConvexHull_subset_cthickening_of_starConvex
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {p₀ : HyperboloidSpace V} {S : Set (HyperboloidSpace V)}
    (hS : IsGeodesicallyStarConvex p₀ S) :
    closedGeodesicConvexHull S ⊆ cthickening (thinPartQuasiConvexityConst V) S := by
  have hRips : IsRipsHyperbolic (HyperboloidSpace V) (4 * Real.log 8) :=
    (isDeltaHyperbolic_hyperboloidSpace V).isThinHyperbolic.isRipsHyperbolic
  have hsub := iteratedGeodesicHull_subset_cthickening hS hRips (Module.finrank ℝ V)
  exact (closedGeodesicConvexHull_subset_closure_iteratedGeodesicHull S).trans
    (closure_minimal hsub isClosed_cthickening)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lorentzSimilarity_zpow_zero_aux (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (k : ℤ) :
    lorentzSimilarity c hc A 0 ^ k = lorentzSimilarity (c ^ k) (zpow_pos hc k) (A ^ k) 0 := by
  refine Int.induction_on k
    (by simp only [zpow_zero, lorentzSimilarity_one_zero]
        exact OrthochronousLorentz.ext fun _ ↦ rfl)
    (fun _ ih ↦ by
      rw [zpow_add, zpow_one, ih, lorentzSimilarity_mul]
      simp only [zpow_add₀ hc.ne', zpow_one, map_zero, smul_zero, add_zero]; congr 1)
    (fun _ ih ↦ by
      have hinv : (lorentzSimilarity c hc A 0)⁻¹ =
          lorentzSimilarity c⁻¹ (inv_pos.mpr hc) A⁻¹ 0 := by rw [lorentzSimilarity_inv]; simp; rfl
      rw [zpow_sub, zpow_one, ih, hinv, lorentzSimilarity_mul]
      simp only [zpow_sub₀ hc.ne', zpow_one, div_eq_mul_inv, map_zero, smul_zero, add_zero]
      congr 1; rw [zpow_sub, zpow_one]; rfl)

variable [FiniteDimensional ℝ E]

/-- Multiplicativity of translation length on integer powers of a loxodromic isometry:
$\ell(g^k) = |k| \, \ell(g)$ for every $k \in \mathbb{Z}$. -/
theorem translationLength_zpow {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsLoxodromic g) (k : ℤ) :
    translationLength (g ^ k) = |(k : ℝ)| * translationLength g := by
  obtain ⟨h, A, hconj⟩ := hg.exists_conj_similarity
  have hconj_k : h * g ^ k * h⁻¹ =
      lorentzSimilarity (Real.exp ((k : ℝ) * translationLength g)) (Real.exp_pos _) (A ^ k) 0 := by
    have hexp : Real.exp (translationLength g) ^ k =
        Real.exp ((k : ℝ) * translationLength g) := by
      rw [← Real.exp_log (zpow_pos (Real.exp_pos _) k), Real.log_zpow, Real.log_exp]
    rw [show h * g ^ k * h⁻¹ = (h * g * h⁻¹) ^ k by rw [conj_zpow], hconj,
      lorentzSimilarity_zpow_zero_aux]
    congr 1
  rw [← translationLength_conj h (g ^ k), hconj_k, translationLength_lorentzSimilarity,
    Real.log_exp, abs_mul, abs_of_pos hg.2]

private lemma dist_zpow_ge_mul_translationLength {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsLoxodromic g) (k : ℤ) (x : HyperboloidSpace (WithLp 2 (E × ℝ))) :
    |(k : ℝ)| * translationLength g ≤ dist x ((g ^ k) • x) := by
  rw [← translationLength_zpow hg k]
  exact translationLength_le (g ^ k) x.toHyperboloid

private lemma dist_zpow_on_loxodromicAxis {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : IsLoxodromic g) {p₀ : HyperboloidSpace (WithLp 2 (E × ℝ))}
    (hp₀ : p₀ ∈ loxodromicAxis g) (k : ℤ) :
    dist p₀ ((g ^ k) • p₀) = |(k : ℝ)| * translationLength g := by
  refine le_antisymm ?_ (dist_zpow_ge_mul_translationLength hg k p₀)
  have hstep : ∀ n : ℕ, dist p₀ ((g ^ n) • p₀) ≤ (n : ℝ) * translationLength g := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have h1 : dist ((g ^ n) • p₀) ((g ^ (n + 1)) • p₀) = dist p₀ (g • p₀) := by
          rw [pow_succ, mul_smul, dist_smul]
        rw [mem_loxodromicAxis_iff.mp hp₀] at h1
        have htri := dist_triangle p₀ ((g ^ n) • p₀) ((g ^ (n + 1)) • p₀)
        rw [Nat.cast_add, Nat.cast_one]
        linarith
  cases k with
  | ofNat n =>
      have habs : |(Int.ofNat n : ℝ)| = (n : ℝ) := by
        change |((n : ℤ) : ℝ)| = (n : ℝ)
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg' n)]
      rw [Int.ofNat_eq_natCast, zpow_natCast, show |((n : ℤ) : ℝ)| = (n : ℝ) from habs]
      exact hstep n
  | negSucc n =>
      have hinv : dist p₀ ((g ^ Int.negSucc n) • p₀) = dist p₀ ((g ^ (n + 1)) • p₀) := by
        rw [zpow_negSucc, ← dist_smul (g ^ (n + 1)), smul_inv_smul, dist_comm]
      have habs : |(Int.negSucc n : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
        rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
      rw [hinv, habs]
      exact hstep (n + 1)

/-- For a loxodromic isometry $g$ with $\ell(g) < \varepsilon$, the cyclic thin part
`Metric.thinPart (Subgroup.zpowers g) ε` is geodesically star-convex with respect to every point
$p_0 \in \mathrm{axis}(g)$. -/
theorem isGeodesicallyStarConvex_thinPart_zpowers
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hg : IsLoxodromic g)
    {ε : ℝ} (hε : translationLength g < ε)
    {p₀ : HyperboloidSpace (WithLp 2 (E × ℝ))} (hp₀ : p₀ ∈ loxodromicAxis g) :
    IsGeodesicallyStarConvex p₀
      (thinPart (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε) := by
  refine ⟨⟨g, Subgroup.mem_zpowers g, hg.ne_one, (mem_loxodromicAxis_iff.mp hp₀).le.trans hε.le⟩,
    ?_⟩
  rintro y ⟨h, hh, hne, hy⟩ γ hγ t ht
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  refine ⟨g ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩, hne, ?_⟩
  have hconv : dist (γ t) ((g ^ k) • γ t) ≤
      (1 - t) * dist p₀ ((g ^ k) • p₀) + t * dist y ((g ^ k) • y) :=
    hγ.dist_le_add (hγ.comp_isometry (isometry_smul _ (g ^ k))) ht
  have hp₀_le : dist p₀ ((g ^ k) • p₀) ≤ dist y ((g ^ k) • y) := by
    rw [dist_zpow_on_loxodromicAxis hg hp₀ k]
    exact dist_zpow_ge_mul_translationLength hg k y
  have hle_y : (1 - t) * dist p₀ ((g ^ k) • p₀) + t * dist y ((g ^ k) • y) ≤
      dist y ((g ^ k) • y) := by
    nlinarith [sub_nonneg.mpr ht.2, ht.1]
  exact hconv.trans (hle_y.trans hy)

/-- **Uniform quasi-convexity of cyclic loxodromic thin parts**: for every loxodromic isometry $g$
with $\ell(g) < \varepsilon$, the closed geodesic convex hull of
$\mathrm{thin}_\varepsilon(\langle g \rangle)$ is contained in its closed
`thinPartQuasiConvexityConst`-neighborhood. -/
theorem closedGeodesicConvexHull_thinPart_zpowers_subset_cthickening
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hg : IsLoxodromic g)
    {ε : ℝ} (hε : translationLength g < ε) :
    closedGeodesicConvexHull
        (thinPart (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε) ⊆
      cthickening (thinPartQuasiConvexityConst (WithLp 2 (E × ℝ)))
        (thinPart (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε) := by
  obtain ⟨p₀, hp₀⟩ := nonempty_loxodromicAxis hg
  exact closedGeodesicConvexHull_subset_cthickening_of_starConvex
    (isGeodesicallyStarConvex_thinPart_zpowers hg hε hp₀)

/-- **Uniform quasi-convexity of cyclic loxodromic thickened convex hulls** (unconditional): for
every loxodromic isometry $g$ with $\ell(g) < \varepsilon$,
$\mathrm{hull}_\varepsilon(\langle g \rangle) \subseteq
\mathcal{N}_{K(E \times \mathbb{R})}(\mathrm{thin}_\varepsilon(\langle g \rangle))$. -/
theorem thickenedConvexHull_zpowers_subset_cthickening_thinPart
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hg : IsLoxodromic g)
    {ε : ℝ} (hε : translationLength g < ε) :
    thickenedConvexHull (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε ⊆
      cthickening (thinPartQuasiConvexityConst (WithLp 2 (E × ℝ)))
        (thinPart (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε) := by
  have haxis : loxodromicAxis g ⊆
      thinPart (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε := fun _ hx ↦
    ⟨g, Subgroup.mem_zpowers g, hg.ne_one, (mem_loxodromicAxis_iff.mp hx).le.trans hε.le⟩
  have hmin : minInvariantClosedConvexHull (X := HyperboloidSpace (WithLp 2 (E × ℝ)))
      (Subgroup.zpowers g) ⊆
      thinPart (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε :=
    (minInvariantClosedConvexHull_zpowers_subset_loxodromicAxis hg).trans haxis
  rw [thickenedConvexHull_def, union_eq_right.mpr hmin]
  exact closedGeodesicConvexHull_thinPart_zpowers_subset_cthickening hg hε

/-- For a loxodromic isometry $g$ and $\varepsilon \le \ell(g)$, every point of
$\mathrm{thin}_\varepsilon(\langle g \rangle)$ lies on $\mathrm{axis}(g)$. -/
theorem thinPart_zpowers_subset_loxodromicAxis_of_le
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hg : IsLoxodromic g)
    {ε : ℝ} (hε : ε ≤ translationLength g) :
    thinPart (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε ⊆
      loxodromicAxis g := by
  rintro x ⟨h, hh, hne, hd⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  have hk0 : k ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  have hge := dist_zpow_ge_mul_translationLength hg k x
  have hlen_pos : 0 < translationLength g := hg.2
  have hk_eq_one : |(k : ℝ)| = 1 := by nlinarith
  have hd_eq : dist x ((g ^ k) • x) = translationLength g := by nlinarith
  have hk_cases : k = 1 ∨ k = -1 := by
    have habs : |k| = 1 := by exact_mod_cast hk_eq_one
    exact (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp habs
  rw [mem_loxodromicAxis_iff]
  rcases hk_cases with rfl | rfl
  · simpa only [zpow_one] using hd_eq
  · rw [zpow_neg_one, ← dist_smul g, smul_inv_smul, dist_comm] at hd_eq
    exact hd_eq

/-- For a loxodromic isometry $g$ and $\varepsilon \le \ell(g)$, the $\varepsilon$-thickened
convex hull of $\langle g \rangle$ is contained in $\mathrm{axis}(g)$. -/
theorem thickenedConvexHull_zpowers_subset_loxodromicAxis_of_le
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hg : IsLoxodromic g)
    {ε : ℝ} (hε : ε ≤ translationLength g) :
    thickenedConvexHull (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε ⊆
      loxodromicAxis g :=
  closedGeodesicConvexHull_min (isClosed_loxodromicAxis g)
    (isGeodesicallyConvex_loxodromicAxis g)
    (union_subset (minInvariantClosedConvexHull_zpowers_subset_loxodromicAxis hg)
      (thinPart_zpowers_subset_loxodromicAxis_of_le hg hε))

/-- **Unified unconditional quasi-convexity containment** valid for all $\varepsilon \in \mathbb{R}$
and every loxodromic isometry $g$ (without requiring $\ell(g) < \varepsilon$):
$\mathrm{hull}_\varepsilon(\langle g \rangle) \subseteq
\mathcal{N}_{K(E \times \mathbb{R})}(\mathrm{thin}_\varepsilon(\langle g \rangle) \cup
\mathrm{axis}(g))$. -/
theorem thickenedConvexHull_zpowers_subset_cthickening_thinPart_union_axis
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} (hg : IsLoxodromic g) (ε : ℝ) :
    thickenedConvexHull (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε ⊆
      cthickening (thinPartQuasiConvexityConst (WithLp 2 (E × ℝ)))
        (thinPart (X := HyperboloidSpace (WithLp 2 (E × ℝ))) (Subgroup.zpowers g) ε ∪
          loxodromicAxis g) := by
  rcases lt_or_ge (translationLength g) ε with hlt | hge
  · exact (thickenedConvexHull_zpowers_subset_cthickening_thinPart hg hlt).trans
      (cthickening_subset_of_subset _ subset_union_left)
  · exact (thickenedConvexHull_zpowers_subset_loxodromicAxis_of_le hg hge).trans
      (subset_union_right.trans (self_subset_cthickening _))

end ThinPartQuasiConvexity

/-! ### 4. Concrete nontrivial witnesses on $\mathbb{R}$ and $\mathbb{H}^2$ -/

section Witnesses

/-- Nontrivial negative star-convexity witness on $\mathbb{R}$: the two-point set $\{0, 2\}$ is
not geodesically star-convex at $0$. -/
theorem not_isGeodesicallyStarConvex_pair_zero_two :
    ¬ IsGeodesicallyStarConvex (0 : ℝ) ({0, 2} : Set ℝ) := by
  intro h
  have hseg : IsGeodesicSegment (fun t : ℝ ↦ 2 * t) (0 : ℝ) 2 := by
    refine ⟨by norm_num, by norm_num, fun s _ t _ ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have h1 : 2 * s - 2 * t = 2 * (s - t) := by ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show |(0 : ℝ) - 2| = 2 by norm_num, mul_comm]
  have hmem := h.2 2 (Or.inr rfl) (fun t ↦ 2 * t) hseg (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  norm_num at hmem

/-- Nontrivial positive witness on $\mathbb{H}^2$ (`WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)`):
`lorentzBoost 1` is loxodromic with translation length $1 < 2$, its $2$-thin part is geodesically
star-convex at the vertical basepoint, and its $2$-thickened convex hull lies in the uniform
`thinPartQuasiConvexityConst`-neighborhood of its $2$-thin part. -/
theorem lorentzBoost_one_thinPart_quasiConvex_witness :
    let g : OrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) := lorentzBoost 1
    IsLoxodromic g ∧ translationLength g < 2 ∧
      thickenedConvexHull (X := HyperboloidSpace (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)))
          (Subgroup.zpowers g) 2 ⊆
        cthickening (thinPartQuasiConvexityConst (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)))
          (thinPart (X := HyperboloidSpace (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)))
            (Subgroup.zpowers g) 2) := by
  intro g
  have hlox : IsLoxodromic g := by
    rw [isLoxodromic_iff_exists_conj_similarity]
    refine ⟨1, 1, LinearIsometryEquiv.refl ℝ _, zero_lt_one, ?_⟩
    simp [g, lorentzBoost_eq_similarity]
  have hlen : translationLength g = 1 := by
    rw [show g = lorentzSimilarity (Real.exp 1) (Real.exp_pos 1) (LinearIsometryEquiv.refl ℝ _) 0
      from lorentzBoost_eq_similarity 1, translationLength_lorentzSimilarity, Real.log_exp,
      abs_of_pos zero_lt_one]
  have hlt : translationLength g < 2 := by rw [hlen]; norm_num
  exact ⟨hlox, hlt, thickenedConvexHull_zpowers_subset_cthickening_thinPart hlox hlt⟩

end Witnesses

end TauCeti

end
