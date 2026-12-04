module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import PaperLib.Geometry.Hyperbolic.FermiQuadrilateral

import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon

/-! # Right-Angled Hyperbolic Hexagon and Doubled-Octagon Walks in ℍ

Develops explicit Fermi-coordinate embeddings of full six-sided right-angled hyperbolic hexagons
`H(a, b, c)` and eight-sided doubled right-angled octagons `O(a, b, c)`, orthogeodesic seam
lengths, collar half-widths, corner-vertex gluing, and non-degenerate seam-glued essential arc walks
in the upper half-plane `ℍ`.

## Main definitions

* `PaperLib.WeilPetersson.pantsAlpha`, `PaperLib.WeilPetersson.pantsBeta`,
  `PaperLib.WeilPetersson.pantsGamma`: orthogeodesic seam lengths of a right-angled hyperbolic
  hexagon with alternating cuff half-lengths `(a, b, c)`.
* `PaperLib.WeilPetersson.pantsOrthoRay`, `PaperLib.WeilPetersson.pantsAlphaRay`,
  `PaperLib.WeilPetersson.pantsCuffBRay`: unit-speed Fermi-coordinate geodesic rays along the
  hexagon seams `γ`, `α` and cuff `b`.
* `PaperLib.WeilPetersson.pantsCollarWidth`: intrinsic self-tangency half-collar width
  `arcosh (sinh a * sinh γ(a, b, c))`.
* `PaperLib.WeilPetersson.HexagonBoundaryPoint`, `PaperLib.WeilPetersson.hexagonPointToUHP`,
  `PaperLib.WeilPetersson.HexagonArcChord`, `PaperLib.WeilPetersson.IsHexagonSeamGlued`,
  `PaperLib.WeilPetersson.EssentialHexagonWalk`: full six-sided hexagon boundary coordinates,
  isometric embedding in `ℍ`, non-degenerate chords, seam-glued chains, and essential walks.
* `PaperLib.WeilPetersson.OctagonBoundaryPoint`, `PaperLib.WeilPetersson.octagonPointToUHP`,
  `PaperLib.WeilPetersson.uhpFold`, `PaperLib.WeilPetersson.OctagonArcChord`,
  `PaperLib.WeilPetersson.IsOctagonSeamChain`, `PaperLib.WeilPetersson.EssentialOctagonWalk`:
  full eight-sided doubled-octagon boundary coordinates, seam-flip involution, isometric embedding
  and 1-Lipschitz folding projection in `ℍ`, non-degenerate chords, seam-gluing chains, and
  boundary-closed essential walks.

## Main results

* `PaperLib.WeilPetersson.cosh_pantsAlpha`, `PaperLib.WeilPetersson.cosh_pantsBeta`,
  `PaperLib.WeilPetersson.cosh_pantsGamma`, `PaperLib.WeilPetersson.cosh_pantsCollarWidth`:
  hyperbolic cosine laws for right-angled hexagon seams and strict positivity of the collar
  half-width for `a, b > 0`.
* `PaperLib.WeilPetersson.dist_pantsOrthoRay`, `PaperLib.WeilPetersson.dist_pantsAlphaRay`,
  `PaperLib.WeilPetersson.dist_pantsCuffBRay`,
  `PaperLib.WeilPetersson.pantsCuffBRay_pantsGamma_eq_pantsAlphaRay`,
  `PaperLib.WeilPetersson.cosh_dist_pantsOrthoRay_fermiCoord`,
  `PaperLib.WeilPetersson.cosh_dist_pantsAlphaRay_fermiCoord`,
  `PaperLib.WeilPetersson.cosh_dist_pantsOrthoRay_pantsAlphaRay`,
  `PaperLib.WeilPetersson.cosh_dist_octagonPointToUHP_cuffA_cuffC`: unit-speed ray geodesics,
  hexagon closure identity, and exact Fermi hyperbolic cosine distance identities.
* `PaperLib.WeilPetersson.hexagonPointToUHP_sideB_eq_sideAlpha`,
  `PaperLib.WeilPetersson.octagonPointToUHP_cuffB_eq_seamAlpha`: exact corner-vertex gluing across
  all six hexagon corners and eight octagon corners, and exclusion of collapsed corner chords from
  chord validity.
* `PaperLib.WeilPetersson.dist_le_sum_length_of_isHexagonSeamGlued`,
  `PaperLib.WeilPetersson.EssentialHexagonWalk.length_pos`,
  `PaperLib.WeilPetersson.EssentialHexagonWalk.avoids_cuffB_cuffC`,
  `PaperLib.WeilPetersson.exists_essentialHexagonWalk_open_and_closed`: hexagon triangle-inequality
  bound, strict positivity of walk length, cuff avoidance, and non-degenerate open and closed walk
  existence.
* `PaperLib.WeilPetersson.dist_le_sum_length_of_isOctagonSeamChain`,
  `PaperLib.WeilPetersson.EssentialOctagonWalk.length_pos`,
  `PaperLib.WeilPetersson.EssentialOctagonWalk.avoids_cuffB`,
  `PaperLib.WeilPetersson.exists_two_chord_isOctagonSeamChain_pos_dist`,
  `PaperLib.WeilPetersson.exists_essentialOctagonWalk_open_and_seamClosed`: folded hyperbolic
  triangle inequality across `seamFlip`, strict positivity and cuff-`2b` avoidance for essential
  walks, non-degenerate 2-chord chain, and open/seam-closed octagon walk witnesses with
  cuff-shrinking monotonicity.

## References

* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
  Birkhäuser, 1992 (2010 reprint).
* H. Parlier, *Lengths of geodesics on Riemann surfaces with boundary*, *Ann. Acad. Sci. Fenn.
  Math.* **30** (2005), 227–236. -/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane

namespace PaperLib.WeilPetersson

/-! ### 1. Right-Angled Hexagon Seam Lengths, Orthogonal Rays, and Collar Width -/

/-- Orthogeodesic seam length `α(a, b, c)` between cuffs `b` and `c` opposite `a` in a right-angled
hyperbolic hexagon with alternating cuff half-lengths `(a, b, c)`. -/
@[expose] def pantsAlpha (a b c : ℝ) : ℝ :=
  Real.arcosh ((Real.cosh b * Real.cosh c + Real.cosh a) / (Real.sinh b * Real.sinh c))

/-- Orthogeodesic seam length `β(a, b, c)` between cuffs `a` and `c` opposite `b` in a right-angled
hyperbolic hexagon with alternating cuff half-lengths `(a, b, c)`. -/
@[expose] def pantsBeta (a b c : ℝ) : ℝ :=
  Real.arcosh ((Real.cosh a * Real.cosh c + Real.cosh b) / (Real.sinh a * Real.sinh c))

/-- Orthogeodesic seam length `γ(a, b, c)` between cuffs `a` and `b` opposite `c` in a right-angled
hyperbolic hexagon with alternating cuff half-lengths `(a, b, c)`. -/
@[expose] def pantsGamma (a b c : ℝ) : ℝ :=
  Real.arcosh ((Real.cosh a * Real.cosh b + Real.cosh c) / (Real.sinh a * Real.sinh b))

/-- Definitional unfolding of `PaperLib.WeilPetersson.pantsAlpha`. -/
theorem pantsAlpha_def (a b c : ℝ) :
    pantsAlpha a b c =
      Real.arcosh ((Real.cosh b * Real.cosh c + Real.cosh a) / (Real.sinh b * Real.sinh c)) :=
  rfl

/-- Definitional unfolding of `PaperLib.WeilPetersson.pantsBeta`. -/
theorem pantsBeta_def (a b c : ℝ) :
    pantsBeta a b c =
      Real.arcosh ((Real.cosh a * Real.cosh c + Real.cosh b) / (Real.sinh a * Real.sinh c)) :=
  rfl

/-- Definitional unfolding of `PaperLib.WeilPetersson.pantsGamma`. -/
theorem pantsGamma_def (a b c : ℝ) :
    pantsGamma a b c =
      Real.arcosh ((Real.cosh a * Real.cosh b + Real.cosh c) / (Real.sinh a * Real.sinh b)) :=
  rfl

/-- Symmetry of `pantsAlpha` in the two joined cuffs `b` and `c`. -/
theorem pantsAlpha_comm (a b c : ℝ) : pantsAlpha a b c = pantsAlpha a c b :=
  TauCeti.Hyperboloid.hexagonSeamLength_comm b c a

/-- Symmetry of `pantsBeta` in the two joined cuffs `a` and `c`. -/
theorem pantsBeta_comm (a b c : ℝ) : pantsBeta a b c = pantsBeta c b a :=
  TauCeti.Hyperboloid.hexagonSeamLength_comm a c b

/-- Symmetry of `pantsGamma` in the two joined cuffs `a` and `b`. -/
theorem pantsGamma_comm (a b c : ℝ) : pantsGamma a b c = pantsGamma b a c :=
  TauCeti.Hyperboloid.hexagonSeamLength_comm a b c

/-- Strict positivity of `pantsAlpha a b c` when `0 < b` and `0 < c`. -/
theorem pantsAlpha_pos (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : 0 < pantsAlpha a b c :=
  TauCeti.Hyperboloid.hexagonSeamLength_pos hb hc a

/-- Strict positivity of `pantsBeta a b c` when `0 < a` and `0 < c`. -/
theorem pantsBeta_pos {a : ℝ} (b : ℝ) {c : ℝ} (ha : 0 < a) (hc : 0 < c) : 0 < pantsBeta a b c :=
  TauCeti.Hyperboloid.hexagonSeamLength_pos ha hc b

/-- Strict positivity of `pantsGamma a b c` when `0 < a` and `0 < b`. -/
theorem pantsGamma_pos {a b : ℝ} (c : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < pantsGamma a b c :=
  TauCeti.Hyperboloid.hexagonSeamLength_pos ha hb c

/-- Hyperbolic cosine law for `pantsAlpha a b c` when `0 < b` and `0 < c`. -/
theorem cosh_pantsAlpha (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Real.cosh (pantsAlpha a b c) =
      (Real.cosh b * Real.cosh c + Real.cosh a) / (Real.sinh b * Real.sinh c) :=
  TauCeti.Hyperboloid.cosh_hexagonSeamLength hb hc a

/-- Hyperbolic cosine law for `pantsBeta a b c` when `0 < a` and `0 < c`. -/
theorem cosh_pantsBeta {a : ℝ} (b : ℝ) {c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Real.cosh (pantsBeta a b c) =
      (Real.cosh a * Real.cosh c + Real.cosh b) / (Real.sinh a * Real.sinh c) :=
  TauCeti.Hyperboloid.cosh_hexagonSeamLength ha hc b

/-- Hyperbolic cosine law for `pantsGamma a b c` when `0 < a` and `0 < b`. -/
theorem cosh_pantsGamma {a b : ℝ} (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.cosh (pantsGamma a b c) =
      (Real.cosh a * Real.cosh b + Real.cosh c) / (Real.sinh a * Real.sinh b) :=
  TauCeti.Hyperboloid.cosh_hexagonSeamLength ha hb c

/-- Unit-speed geodesic ray in `ℍ` orthogonal to `u ↦ fermiCoord 0 u` at `fermiCoord 0 a`. -/
@[expose] def pantsOrthoRay (a s : ℝ) : ℍ :=
  let u := Real.arsinh (Real.sinh a * Real.cosh s)
  UpperHalfPlane.fermiCoord (Real.arsinh (Real.sinh s / Real.cosh u)) u

/-- Unit-speed geodesic ray in `ℍ` orthogonal to `v ↦ fermiCoord β v` at `fermiCoord β c`
directed toward `t = 0`. -/
@[expose] def pantsAlphaRay (β c x : ℝ) : ℍ :=
  let u := Real.arsinh (Real.sinh c * Real.cosh x)
  UpperHalfPlane.fermiCoord (β - Real.arsinh (Real.sinh x / Real.cosh u)) u

/-- Unit-speed geodesic ray in `ℍ` along the third cuff side `b` orthogonal to
`pantsOrthoRay a` at `pantsOrthoRay a γ`. -/
@[expose] def pantsCuffBRay (a γ w : ℝ) : ℍ :=
  let u := Real.arsinh (Real.sinh a * Real.cosh γ * Real.cosh w - Real.cosh a * Real.sinh w)
  UpperHalfPlane.fermiCoord (Real.arsinh (Real.sinh γ * Real.cosh w / Real.cosh u)) u

/-- Definitional unfolding of `PaperLib.WeilPetersson.pantsOrthoRay`. -/
theorem pantsOrthoRay_def (a s : ℝ) :
    pantsOrthoRay a s =
      let u := Real.arsinh (Real.sinh a * Real.cosh s)
      UpperHalfPlane.fermiCoord (Real.arsinh (Real.sinh s / Real.cosh u)) u := rfl

/-- Definitional unfolding of `PaperLib.WeilPetersson.pantsAlphaRay`. -/
theorem pantsAlphaRay_def (β c x : ℝ) :
    pantsAlphaRay β c x =
      let u := Real.arsinh (Real.sinh c * Real.cosh x)
      UpperHalfPlane.fermiCoord (β - Real.arsinh (Real.sinh x / Real.cosh u)) u := rfl

/-- Definitional unfolding of `PaperLib.WeilPetersson.pantsCuffBRay`. -/
theorem pantsCuffBRay_def (a γ w : ℝ) :
    pantsCuffBRay a γ w =
      let u := Real.arsinh (Real.sinh a * Real.cosh γ * Real.cosh w - Real.cosh a * Real.sinh w)
      UpperHalfPlane.fermiCoord (Real.arsinh (Real.sinh γ * Real.cosh w / Real.cosh u)) u := rfl

/-- Basepoint evaluation of `pantsOrthoRay` at arc-length `0`. -/
@[simp] theorem pantsOrthoRay_zero (a : ℝ) :
    pantsOrthoRay a 0 = UpperHalfPlane.fermiCoord 0 a := by
  simp [pantsOrthoRay]

/-- Basepoint evaluation of `pantsAlphaRay` at arc-length `0`. -/
@[simp] theorem pantsAlphaRay_zero (β c : ℝ) :
    pantsAlphaRay β c 0 = UpperHalfPlane.fermiCoord β c := by
  simp [pantsAlphaRay]

/-- Basepoint evaluation of `pantsCuffBRay` at arc-length `0`. -/
@[simp] theorem pantsCuffBRay_zero (a γ : ℝ) :
    pantsCuffBRay a γ 0 = pantsOrthoRay a γ := by
  simp [pantsCuffBRay, pantsOrthoRay]

private lemma orthoRay_fermi_trig (a s : ℝ) :
    let u := Real.arsinh (Real.sinh a * Real.cosh s)
    let t := Real.arsinh (Real.sinh s / Real.cosh u)
    Real.sinh u = Real.sinh a * Real.cosh s ∧
      Real.sinh t * Real.cosh u = Real.sinh s ∧
      Real.cosh t * Real.cosh u = Real.cosh a * Real.cosh s := by
  set u := Real.arsinh (Real.sinh a * Real.cosh s)
  set t := Real.arsinh (Real.sinh s / Real.cosh u)
  have hu : Real.sinh u = Real.sinh a * Real.cosh s := Real.sinh_arsinh _
  have ht : Real.sinh t * Real.cosh u = Real.sinh s := by
    rw [Real.sinh_arsinh, div_mul_cancel₀ _ (Real.cosh_pos u).ne']
  refine ⟨hu, ht, (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_⟩
  linear_combination Real.cosh u ^ 2 * Real.cosh_sq_sub_sinh_sq t + Real.cosh_sq_sub_sinh_sq u -
    Real.cosh_sq_sub_sinh_sq s - Real.cosh s ^ 2 * Real.cosh_sq_sub_sinh_sq a +
    (Real.sinh t * Real.cosh u + Real.sinh s) * ht +
    (Real.sinh u + Real.sinh a * Real.cosh s) * hu

private lemma cuffBRay_fermi_trig (a γ w : ℝ) :
    let u := Real.arsinh (Real.sinh a * Real.cosh γ * Real.cosh w - Real.cosh a * Real.sinh w)
    let t := Real.arsinh (Real.sinh γ * Real.cosh w / Real.cosh u)
    Real.sinh u = Real.sinh a * Real.cosh γ * Real.cosh w - Real.cosh a * Real.sinh w ∧
      Real.sinh t * Real.cosh u = Real.sinh γ * Real.cosh w ∧
      Real.cosh t * Real.cosh u =
        Real.cosh a * Real.cosh γ * Real.cosh w - Real.sinh a * Real.sinh w := by
  set u := Real.arsinh (Real.sinh a * Real.cosh γ * Real.cosh w - Real.cosh a * Real.sinh w)
  set t := Real.arsinh (Real.sinh γ * Real.cosh w / Real.cosh u)
  have hu : Real.sinh u = Real.sinh a * Real.cosh γ * Real.cosh w - Real.cosh a * Real.sinh w :=
    Real.sinh_arsinh _
  have ht : Real.sinh t * Real.cosh u = Real.sinh γ * Real.cosh w := by
    rw [Real.sinh_arsinh, div_mul_cancel₀ _ (Real.cosh_pos u).ne']
  have hsa : |Real.sinh a| ≤ Real.cosh a :=
    (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos a).le).mp
      (by rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq a])
  have hsw : |Real.sinh w| ≤ Real.cosh w :=
    (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos w).le).mp
      (by rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq w])
  have hmul : Real.sinh a * Real.sinh w ≤ Real.cosh a * Real.cosh w :=
    (le_abs_self _).trans <| by
      rw [abs_mul]; exact mul_le_mul hsa hsw (abs_nonneg _) (Real.cosh_pos a).le
  have hnonneg : 0 ≤ Real.cosh a * Real.cosh γ * Real.cosh w - Real.sinh a * Real.sinh w := by
    have hγ : 1 ≤ Real.cosh γ := Real.one_le_cosh γ
    have hca_w : Real.cosh a * Real.cosh w ≤ Real.cosh a * Real.cosh γ * Real.cosh w := by
      have hpos : 0 ≤ Real.cosh a * Real.cosh w :=
        mul_nonneg (Real.cosh_pos a).le (Real.cosh_pos w).le
      nlinarith
    linarith
  refine ⟨hu, ht, (sq_eq_sq₀ (by positivity) hnonneg).mp ?_⟩
  linear_combination Real.cosh u ^ 2 * Real.cosh_sq_sub_sinh_sq t + Real.cosh_sq_sub_sinh_sq u -
    Real.cosh w ^ 2 * Real.cosh_sq_sub_sinh_sq γ - Real.cosh_sq_sub_sinh_sq w -
    (Real.cosh γ ^ 2 * Real.cosh w ^ 2 - Real.sinh w ^ 2) * Real.cosh_sq_sub_sinh_sq a +
    (Real.sinh t * Real.cosh u + Real.sinh γ * Real.cosh w) * ht +
    (Real.sinh u + (Real.sinh a * Real.cosh γ * Real.cosh w - Real.cosh a * Real.sinh w)) * hu

/-- Exact hyperbolic cosine of the distance between `pantsOrthoRay a s` and `fermiCoord t₀ u₀`. -/
theorem cosh_dist_pantsOrthoRay_fermiCoord (a s t₀ u₀ : ℝ) :
    Real.cosh (dist (pantsOrthoRay a s) (UpperHalfPlane.fermiCoord t₀ u₀)) =
      (Real.cosh a * Real.cosh t₀ * Real.cosh u₀ - Real.sinh a * Real.sinh u₀) * Real.cosh s -
        Real.sinh t₀ * Real.cosh u₀ * Real.sinh s := by
  obtain ⟨hu, ht, hct⟩ := orthoRay_fermi_trig a s
  rw [pantsOrthoRay_def]
  dsimp only at hu ht hct ⊢
  rw [UpperHalfPlane.cosh_dist_fermiCoord, Real.cosh_sub]
  linear_combination
    (Real.cosh t₀ * Real.cosh u₀) * hct - (Real.sinh t₀ * Real.cosh u₀) * ht -
      Real.sinh u₀ * hu

/-- `pantsOrthoRay a` is a unit-speed geodesic in `ℍ`. -/
theorem dist_pantsOrthoRay (a s₁ s₂ : ℝ) :
    dist (pantsOrthoRay a s₁) (pantsOrthoRay a s₂) = |s₁ - s₂| := by
  obtain ⟨hu₂, ht₂, hct₂⟩ := orthoRay_fermi_trig a s₂
  have h := cosh_dist_pantsOrthoRay_fermiCoord a s₁
    (Real.arsinh (Real.sinh s₂ / Real.cosh (Real.arsinh (Real.sinh a * Real.cosh s₂))))
    (Real.arsinh (Real.sinh a * Real.cosh s₂))
  rw [show UpperHalfPlane.fermiCoord _ _ = pantsOrthoRay a s₂ from rfl] at h
  have hcs : Real.cosh (dist (pantsOrthoRay a s₁) (pantsOrthoRay a s₂)) =
      Real.cosh |s₁ - s₂| := by
    rw [h, Real.cosh_abs, Real.cosh_sub]
    linear_combination
      (Real.cosh a * Real.cosh s₁) * hct₂ - (Real.sinh a * Real.cosh s₁) * hu₂ -
        Real.sinh s₁ * ht₂ + (Real.cosh s₁ * Real.cosh s₂) * Real.cosh_sq_sub_sinh_sq a
  exact Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg _) hcs

private lemma dist_fermiCoord_sub_left (β t₁ u₁ t₂ u₂ : ℝ) :
    dist (UpperHalfPlane.fermiCoord (β - t₁) u₁) (UpperHalfPlane.fermiCoord (β - t₂) u₂) =
      dist (UpperHalfPlane.fermiCoord t₁ u₁) (UpperHalfPlane.fermiCoord t₂ u₂) := by
  refine Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
  rw [UpperHalfPlane.cosh_dist_fermiCoord, UpperHalfPlane.cosh_dist_fermiCoord,
    show β - t₁ - (β - t₂) = -(t₁ - t₂) by ring, Real.cosh_neg]

/-- Exact hyperbolic cosine of the distance between `pantsAlphaRay β c x` and
`fermiCoord t₀ u₀`. -/
theorem cosh_dist_pantsAlphaRay_fermiCoord (β c x t₀ u₀ : ℝ) :
    Real.cosh (dist (pantsAlphaRay β c x) (UpperHalfPlane.fermiCoord t₀ u₀)) =
      (Real.cosh c * Real.cosh (β - t₀) * Real.cosh u₀ - Real.sinh c * Real.sinh u₀) *
        Real.cosh x - Real.sinh (β - t₀) * Real.cosh u₀ * Real.sinh x := by
  have hd : dist (pantsAlphaRay β c x) (UpperHalfPlane.fermiCoord t₀ u₀) =
      dist (pantsOrthoRay c x) (UpperHalfPlane.fermiCoord (β - t₀) u₀) := by
    rw [pantsAlphaRay_def, pantsOrthoRay_def]
    simpa only [sub_sub_cancel] using dist_fermiCoord_sub_left β
      (Real.arsinh (Real.sinh x / Real.cosh (Real.arsinh (Real.sinh c * Real.cosh x))))
      (Real.arsinh (Real.sinh c * Real.cosh x)) (β - t₀) u₀
  rw [hd, cosh_dist_pantsOrthoRay_fermiCoord]

/-- `pantsAlphaRay β c` is a unit-speed geodesic in `ℍ`. -/
theorem dist_pantsAlphaRay (β c x₁ x₂ : ℝ) :
    dist (pantsAlphaRay β c x₁) (pantsAlphaRay β c x₂) = |x₁ - x₂| := by
  rw [pantsAlphaRay_def, pantsAlphaRay_def, dist_fermiCoord_sub_left]
  exact dist_pantsOrthoRay c x₁ x₂

/-- Exact hyperbolic cosine of the distance between `pantsOrthoRay a y` and
`pantsAlphaRay β c x`. -/
theorem cosh_dist_pantsOrthoRay_pantsAlphaRay (a y β c x : ℝ) :
    Real.cosh (dist (pantsOrthoRay a y) (pantsAlphaRay β c x)) =
      (Real.cosh a * (Real.cosh β * Real.cosh c * Real.cosh x - Real.sinh β * Real.sinh x) -
        Real.sinh a * Real.sinh c * Real.cosh x) * Real.cosh y -
        (Real.sinh β * Real.cosh c * Real.cosh x - Real.cosh β * Real.sinh x) * Real.sinh y := by
  obtain ⟨hu, ht, hct⟩ := orthoRay_fermi_trig c x
  rw [pantsAlphaRay_def, cosh_dist_pantsOrthoRay_fermiCoord, Real.cosh_sub, Real.sinh_sub]
  linear_combination
    (Real.cosh a * Real.cosh β * Real.cosh y - Real.sinh β * Real.sinh y) * hct +
      (Real.cosh β * Real.sinh y - Real.cosh a * Real.sinh β * Real.cosh y) * ht -
      (Real.sinh a * Real.cosh y) * hu

/-- `pantsCuffBRay a γ` is a unit-speed geodesic in `ℍ`. -/
theorem dist_pantsCuffBRay (a γ w₁ w₂ : ℝ) :
    dist (pantsCuffBRay a γ w₁) (pantsCuffBRay a γ w₂) = |w₁ - w₂| := by
  obtain ⟨hu₁, ht₁, hct₁⟩ := cuffBRay_fermi_trig a γ w₁
  obtain ⟨hu₂, ht₂, hct₂⟩ := cuffBRay_fermi_trig a γ w₂
  have hcs : Real.cosh (dist (pantsCuffBRay a γ w₁) (pantsCuffBRay a γ w₂)) =
      Real.cosh |w₁ - w₂| := by
    rw [pantsCuffBRay_def, pantsCuffBRay_def]
    dsimp only at hu₁ ht₁ hct₁ hu₂ ht₂ hct₂ ⊢
    rw [UpperHalfPlane.cosh_dist_fermiCoord, Real.cosh_sub, Real.cosh_abs, Real.cosh_sub]
    set u₁ := Real.arsinh (Real.sinh a * Real.cosh γ * Real.cosh w₁ - Real.cosh a * Real.sinh w₁)
    set t₁ := Real.arsinh (Real.sinh γ * Real.cosh w₁ / Real.cosh u₁)
    set u₂ := Real.arsinh (Real.sinh a * Real.cosh γ * Real.cosh w₂ - Real.cosh a * Real.sinh w₂)
    set t₂ := Real.arsinh (Real.sinh γ * Real.cosh w₂ / Real.cosh u₂)
    calc (Real.cosh t₁ * Real.cosh t₂ - Real.sinh t₁ * Real.sinh t₂) * Real.cosh u₁ *
          Real.cosh u₂ - Real.sinh u₁ * Real.sinh u₂
        = (Real.cosh t₁ * Real.cosh u₁) * (Real.cosh t₂ * Real.cosh u₂) -
            (Real.sinh t₁ * Real.cosh u₁) * (Real.sinh t₂ * Real.cosh u₂) -
            Real.sinh u₁ * Real.sinh u₂ := by ring
      _ = Real.cosh w₁ * Real.cosh w₂ - Real.sinh w₁ * Real.sinh w₂ := by
          rw [hct₁, hct₂, ht₁, ht₂, hu₁, hu₂]
          linear_combination
            (Real.cosh γ ^ 2 * Real.cosh w₁ * Real.cosh w₂ - Real.sinh w₁ * Real.sinh w₂) *
              Real.cosh_sq_sub_sinh_sq a +
            (Real.cosh w₁ * Real.cosh w₂) * Real.cosh_sq_sub_sinh_sq γ
  exact Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg _) hcs

/-- Hexagon closure along cuff `b`: for all `a, b, c > 0`, `pantsCuffBRay a (pantsGamma a b c) b`
meets `pantsAlphaRay (pantsBeta a b c) c (pantsAlpha a b c)` in `ℍ`. -/
theorem pantsCuffBRay_pantsGamma_eq_pantsAlphaRay {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    pantsCuffBRay a (pantsGamma a b c) b =
      pantsAlphaRay (pantsBeta a b c) c (pantsAlpha a b c) := by
  set α := pantsAlpha a b c
  set β := pantsBeta a b c
  set γ := pantsGamma a b c
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  have hsα : 0 < Real.sinh α := Real.sinh_pos_iff.mpr (pantsAlpha_pos a hb hc)
  have hsβ : 0 < Real.sinh β := Real.sinh_pos_iff.mpr (pantsBeta_pos b ha hc)
  have hsγ : 0 < Real.sinh γ := Real.sinh_pos_iff.mpr (pantsGamma_pos c ha hb)
  have hcα : Real.cosh α * (Real.sinh b * Real.sinh c) =
      Real.cosh b * Real.cosh c + Real.cosh a :=
    ((div_eq_iff (mul_ne_zero hsb.ne' hsc.ne')).mp (cosh_pantsAlpha a hb hc).symm).symm
  have hcβ : Real.cosh β * (Real.sinh a * Real.sinh c) =
      Real.cosh a * Real.cosh c + Real.cosh b :=
    ((div_eq_iff (mul_ne_zero hsa.ne' hsc.ne')).mp (cosh_pantsBeta b ha hc).symm).symm
  have hcγ : Real.cosh γ * (Real.sinh a * Real.sinh b) =
      Real.cosh a * Real.cosh b + Real.cosh c :=
    ((div_eq_iff (mul_ne_zero hsa.ne' hsb.ne')).mp (cosh_pantsGamma c ha hb).symm).symm
  have hsq_eq : ∀ x y z L : ℝ,
      Real.cosh L * (Real.sinh y * Real.sinh z) = Real.cosh y * Real.cosh z + Real.cosh x →
      (Real.sinh L * (Real.sinh y * Real.sinh z)) ^ 2 =
        Real.cosh x ^ 2 + Real.cosh y ^ 2 + Real.cosh z ^ 2 +
          2 * Real.cosh x * Real.cosh y * Real.cosh z - 1 := by
    intro x y z L hL
    have h1 : (Real.sinh L * (Real.sinh y * Real.sinh z)) ^ 2 =
        (Real.cosh L * (Real.sinh y * Real.sinh z)) ^ 2 - (Real.sinh y * Real.sinh z) ^ 2 := by
      rw [mul_pow, Real.sinh_sq]; ring
    rw [h1, hL]
    linear_combination Real.cosh y ^ 2 * Real.cosh_sq_sub_sinh_sq z +
      Real.sinh z ^ 2 * Real.cosh_sq_sub_sinh_sq y - Real.cosh_sq_sub_sinh_sq z
  have hs_α : Real.sinh α * Real.sinh c = Real.sinh γ * Real.sinh a := by
    have hsq1 := hsq_eq a b c α hcα
    have hsq2 := hsq_eq c a b γ hcγ
    have hsq' : (Real.sinh α * (Real.sinh b * Real.sinh c)) ^ 2 =
        (Real.sinh γ * (Real.sinh a * Real.sinh b)) ^ 2 := by linarith
    have heq := (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq'
    exact mul_left_cancel₀ hsb.ne' (by linarith)
  have hs_β : Real.sinh β * Real.sinh c = Real.sinh γ * Real.sinh b := by
    have hsq1 := hsq_eq b a c β (by linarith [hcβ])
    have hsq2 := hsq_eq c a b γ hcγ
    have hsq' : (Real.sinh β * (Real.sinh a * Real.sinh c)) ^ 2 =
        (Real.sinh γ * (Real.sinh a * Real.sinh b)) ^ 2 := by linarith
    have heq := (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq'
    exact mul_left_cancel₀ hsa.ne' (by linarith)
  obtain ⟨hu₁, ht₁, _⟩ := cuffBRay_fermi_trig a γ b
  obtain ⟨hu₂, ht₂, hct₂⟩ := orthoRay_fermi_trig c α
  set u₁ := Real.arsinh (Real.sinh a * Real.cosh γ * Real.cosh b - Real.cosh a * Real.sinh b)
  set t₁ := Real.arsinh (Real.sinh γ * Real.cosh b / Real.cosh u₁)
  set u₂ := Real.arsinh (Real.sinh c * Real.cosh α)
  set t₂ := Real.arsinh (Real.sinh α / Real.cosh u₂)
  have hu_eq : u₁ = u₂ := Real.sinh_strictMono.injective <| mul_left_cancel₀ hsb.ne' <| by
    rw [hu₁, hu₂]
    linear_combination Real.cosh b * hcγ - hcα + Real.cosh a * Real.cosh_sq_sub_sinh_sq b
  have hcosh_u : Real.cosh u₁ = Real.cosh u₂ := congrArg Real.cosh hu_eq
  have ht_eq : t₁ = β - t₂ := Real.sinh_strictMono.injective <|
      mul_right_cancel₀ (mul_pos (Real.cosh_pos u₂)
        (mul_pos hsa (mul_pos hsb (sq_pos_of_pos hsc)))).ne' <| by
    have ht1' : Real.sinh t₁ * Real.cosh u₂ = Real.sinh γ * Real.cosh b := by
      rwa [← hcosh_u]
    have hsub : Real.sinh (β - t₂) * Real.cosh u₂ =
        Real.sinh β * (Real.cosh t₂ * Real.cosh u₂) -
          Real.cosh β * (Real.sinh t₂ * Real.cosh u₂) := by
      rw [Real.sinh_sub]; ring
    rw [show Real.sinh t₁ * (Real.cosh u₂ * (Real.sinh a * (Real.sinh b * Real.sinh c ^ 2))) =
        (Real.sinh t₁ * Real.cosh u₂) * (Real.sinh a * Real.sinh b * Real.sinh c ^ 2) by ring,
      show Real.sinh (β - t₂) * (Real.cosh u₂ * (Real.sinh a * (Real.sinh b * Real.sinh c ^ 2))) =
        (Real.sinh (β - t₂) * Real.cosh u₂) * (Real.sinh a * Real.sinh b * Real.sinh c ^ 2) by
          ring,
      ht1', hsub, hct₂, ht₂]
    symm
    calc (Real.sinh β * (Real.cosh c * Real.cosh α) - Real.cosh β * Real.sinh α) *
          (Real.sinh a * Real.sinh b * Real.sinh c ^ 2)
        = (Real.sinh β * Real.sinh c) * Real.cosh c *
            (Real.cosh α * (Real.sinh b * Real.sinh c)) * Real.sinh a -
          (Real.cosh β * (Real.sinh a * Real.sinh c)) *
            (Real.sinh α * Real.sinh c) * Real.sinh b := by ring
      _ = (Real.sinh γ * Real.sinh b) * Real.cosh c *
            (Real.cosh b * Real.cosh c + Real.cosh a) * Real.sinh a -
          (Real.cosh a * Real.cosh c + Real.cosh b) *
            (Real.sinh γ * Real.sinh a) * Real.sinh b := by rw [hs_β, hcα, hcβ, hs_α]
      _ = (Real.sinh γ * Real.cosh b) * (Real.sinh a * Real.sinh b * Real.sinh c ^ 2) := by
          linear_combination
            (Real.sinh γ * Real.sinh a * Real.sinh b * Real.cosh b) * Real.cosh_sq_sub_sinh_sq c
  rw [pantsCuffBRay_def, pantsAlphaRay_def]
  exact congrArg₂ UpperHalfPlane.fermiCoord ht_eq hu_eq

private lemma pantsCuffBRay_neg_eq (a γ w : ℝ) :
    let z := pantsCuffBRay a γ w
    pantsCuffBRay (-a) γ (-w) =
      UpperHalfPlane.fermiCoord (UpperHalfPlane.fermiCoordInv z).1
        (-(UpperHalfPlane.fermiCoordInv z).2) := by
  rw [pantsCuffBRay_def, pantsCuffBRay_def]
  dsimp only
  rw [UpperHalfPlane.fermiCoordInv_fermiCoord]
  have hu : Real.arsinh
      (Real.sinh (-a) * Real.cosh γ * Real.cosh (-w) - Real.cosh (-a) * Real.sinh (-w)) =
      -Real.arsinh (Real.sinh a * Real.cosh γ * Real.cosh w - Real.cosh a * Real.sinh w) := by
    rw [← Real.arsinh_neg]
    congr 1
    rw [Real.sinh_neg, Real.cosh_neg, Real.cosh_neg, Real.sinh_neg]
    ring
  rw [hu, Real.cosh_neg, Real.cosh_neg]

/-- Intrinsic self-tangency half-collar width `w(a, b, c) = arcosh(sinh a * sinh γ(a, b, c))`
around cuff `2b` in a pair of pants `P(2a, 2b, 2c)` (Buser 1992, eq. (4.1.2)). -/
@[expose] def pantsCollarWidth (a b c : ℝ) : ℝ :=
  Real.arcosh (Real.sinh a * Real.sinh (pantsGamma a b c))

private lemma one_lt_sinh_mul_sinh_pantsGamma {a b : ℝ} (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 < Real.sinh a * Real.sinh (pantsGamma a b c) := by
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hsγ : 0 < Real.sinh (pantsGamma a b c) := Real.sinh_pos_iff.mpr (pantsGamma_pos c ha hb)
  have hcγ := (div_eq_iff (mul_ne_zero hsa.ne' hsb.ne')).mp (cosh_pantsGamma c ha hb).symm
  have hsq : (Real.sinh a * Real.sinh (pantsGamma a b c)) ^ 2 * Real.sinh b ^ 2 =
      Real.sinh b ^ 2 + Real.cosh a ^ 2 + Real.cosh c ^ 2 +
        2 * Real.cosh a * Real.cosh b * Real.cosh c := by
    have h1 : (Real.sinh a * Real.sinh (pantsGamma a b c)) ^ 2 * Real.sinh b ^ 2 =
        (Real.cosh (pantsGamma a b c) * (Real.sinh a * Real.sinh b)) ^ 2 -
          Real.sinh a ^ 2 * Real.sinh b ^ 2 := by
      rw [mul_pow, Real.sinh_sq (pantsGamma a b c)]; ring
    rw [h1, ← hcγ]
    linear_combination Real.cosh a ^ 2 * Real.cosh_sq_sub_sinh_sq b +
      Real.sinh b ^ 2 * Real.cosh_sq_sub_sinh_sq a
  have hpos : 0 < Real.cosh a ^ 2 + Real.cosh c ^ 2 +
      2 * Real.cosh a * Real.cosh b * Real.cosh c := by
    have := Real.cosh_pos a; have := Real.cosh_pos b; have := Real.cosh_pos c; positivity
  have h1 : 1 ^ 2 < (Real.sinh a * Real.sinh (pantsGamma a b c)) ^ 2 := by
    nlinarith [sq_pos_of_pos hsb]
  nlinarith [mul_pos hsa hsγ]

/-- Strict positivity and hyperbolic cosine identity for `pantsCollarWidth a b c`. -/
theorem cosh_pantsCollarWidth {a b : ℝ} (c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < pantsCollarWidth a b c ∧
      Real.cosh (pantsCollarWidth a b c) = Real.sinh a * Real.sinh (pantsGamma a b c) :=
  let h1 := one_lt_sinh_mul_sinh_pantsGamma c ha hb
  ⟨Real.arcosh_pos h1, Real.cosh_arcosh h1.le⟩

/-! ### 2. Six-Sided Right-Angled Hexagon Boundary, Chords, and Seam-Glued Walks -/

/-- Boundary point on all six sides `{a, α, β, γ, b, c}` of a right-angled hyperbolic hexagon
`H(a, b, c)` parameterized by intrinsic arc-length coordinates: `u ∈ [0, a]` along cuff `a`,
`x ∈ [0, α]` along seam `α`, `y ∈ [0, β]` along seam `β`, `z ∈ [0, γ]` along seam `γ`,
`w ∈ [0, b]` along cuff `b`, and `v ∈ [0, c]` along cuff `c`. -/
inductive HexagonBoundaryPoint : Type
  /-- Point on cuff side `a` at distance `u ∈ [0, a]` from seam `β`. -/
  | sideA (u : ℝ) : HexagonBoundaryPoint
  /-- Point on seam `α` at distance `x ∈ [0, α]` from cuff `c`. -/
  | sideAlpha (x : ℝ) : HexagonBoundaryPoint
  /-- Point on seam `β` at distance `y ∈ [0, β]` from cuff `a`. -/
  | sideBeta (y : ℝ) : HexagonBoundaryPoint
  /-- Point on seam `γ` at distance `z ∈ [0, γ]` from cuff `a`. -/
  | sideGamma (z : ℝ) : HexagonBoundaryPoint
  /-- Point on cuff side `b` at distance `w ∈ [0, b]` from seam `γ` toward seam `α`. -/
  | sideB (w : ℝ) : HexagonBoundaryPoint
  /-- Point on cuff side `c` at distance `v ∈ [0, c]` from seam `β` toward seam `α`. -/
  | sideC (v : ℝ) : HexagonBoundaryPoint

/-- Index in `Fin 6` identifying which side of `{a, α, β, γ, b, c}` contains `p`. -/
@[expose] def HexagonBoundaryPoint.sideTag : HexagonBoundaryPoint → Fin 6
  | .sideA _ => 0
  | .sideAlpha _ => 1
  | .sideBeta _ => 2
  | .sideGamma _ => 3
  | .sideB _ => 4
  | .sideC _ => 5

@[simp] theorem HexagonBoundaryPoint.sideTag_sideA (u : ℝ) :
    (HexagonBoundaryPoint.sideA u).sideTag = 0 := by rfl

@[simp] theorem HexagonBoundaryPoint.sideTag_sideAlpha (x : ℝ) :
    (HexagonBoundaryPoint.sideAlpha x).sideTag = 1 := by rfl

@[simp] theorem HexagonBoundaryPoint.sideTag_sideBeta (y : ℝ) :
    (HexagonBoundaryPoint.sideBeta y).sideTag = 2 := by rfl

@[simp] theorem HexagonBoundaryPoint.sideTag_sideGamma (z : ℝ) :
    (HexagonBoundaryPoint.sideGamma z).sideTag = 3 := by rfl

@[simp] theorem HexagonBoundaryPoint.sideTag_sideB (w : ℝ) :
    (HexagonBoundaryPoint.sideB w).sideTag = 4 := by rfl

@[simp] theorem HexagonBoundaryPoint.sideTag_sideC (v : ℝ) :
    (HexagonBoundaryPoint.sideC v).sideTag = 5 := by rfl

/-- Boolean classifier distinguishing interior orthogeodesic seams `{α, β, γ}` (`true`) from
boundary cuffs `{a, b, c}` (`false`) on `HexagonBoundaryPoint`. -/
@[expose] def HexagonBoundaryPoint.isSeam : HexagonBoundaryPoint → Bool
  | .sideAlpha _ | .sideBeta _ | .sideGamma _ => true
  | _ => false

@[simp] theorem HexagonBoundaryPoint.isSeam_sideA (u : ℝ) :
    (HexagonBoundaryPoint.sideA u).isSeam = false := by rfl

@[simp] theorem HexagonBoundaryPoint.isSeam_sideAlpha (x : ℝ) :
    (HexagonBoundaryPoint.sideAlpha x).isSeam = true := by rfl

@[simp] theorem HexagonBoundaryPoint.isSeam_sideBeta (y : ℝ) :
    (HexagonBoundaryPoint.sideBeta y).isSeam = true := by rfl

@[simp] theorem HexagonBoundaryPoint.isSeam_sideGamma (z : ℝ) :
    (HexagonBoundaryPoint.sideGamma z).isSeam = true := by rfl

@[simp] theorem HexagonBoundaryPoint.isSeam_sideB (w : ℝ) :
    (HexagonBoundaryPoint.sideB w).isSeam = false := by rfl

@[simp] theorem HexagonBoundaryPoint.isSeam_sideC (v : ℝ) :
    (HexagonBoundaryPoint.sideC v).isSeam = false := by rfl

/-- Intrinsic domain predicate for boundary coordinates on `H(a, b, c)`. -/
@[expose] def HexagonBoundaryPoint.Valid (a b c : ℝ) : HexagonBoundaryPoint → Prop
  | .sideA u => 0 ≤ u ∧ u ≤ a
  | .sideAlpha x => 0 ≤ x ∧ x ≤ pantsAlpha a b c
  | .sideBeta y => 0 ≤ y ∧ y ≤ pantsBeta a b c
  | .sideGamma z => 0 ≤ z ∧ z ≤ pantsGamma a b c
  | .sideB w => 0 ≤ w ∧ w ≤ b
  | .sideC v => 0 ≤ v ∧ v ≤ c

@[simp] theorem HexagonBoundaryPoint.valid_sideA (a b c u : ℝ) :
    (HexagonBoundaryPoint.sideA u).Valid a b c ↔ 0 ≤ u ∧ u ≤ a := by rfl

@[simp] theorem HexagonBoundaryPoint.valid_sideAlpha (a b c x : ℝ) :
    (HexagonBoundaryPoint.sideAlpha x).Valid a b c ↔ 0 ≤ x ∧ x ≤ pantsAlpha a b c := by rfl

@[simp] theorem HexagonBoundaryPoint.valid_sideBeta (a b c y : ℝ) :
    (HexagonBoundaryPoint.sideBeta y).Valid a b c ↔ 0 ≤ y ∧ y ≤ pantsBeta a b c := by rfl

@[simp] theorem HexagonBoundaryPoint.valid_sideGamma (a b c z : ℝ) :
    (HexagonBoundaryPoint.sideGamma z).Valid a b c ↔ 0 ≤ z ∧ z ≤ pantsGamma a b c := by rfl

@[simp] theorem HexagonBoundaryPoint.valid_sideB (a b c w : ℝ) :
    (HexagonBoundaryPoint.sideB w).Valid a b c ↔ 0 ≤ w ∧ w ≤ b := by rfl

@[simp] theorem HexagonBoundaryPoint.valid_sideC (a b c v : ℝ) :
    (HexagonBoundaryPoint.sideC v).Valid a b c ↔ 0 ≤ v ∧ v ≤ c := by rfl

/-- Isometric embedding of all six sides `{a, α, β, γ, b, c}` of the right-angled hyperbolic
hexagon `H(a, b, c)` into `ℍ`. -/
@[expose] def hexagonPointToUHP (a b c : ℝ) : HexagonBoundaryPoint → ℍ
  | .sideA u => UpperHalfPlane.fermiCoord 0 u
  | .sideAlpha x => pantsAlphaRay (pantsBeta a b c) c x
  | .sideBeta y => UpperHalfPlane.fermiCoord y 0
  | .sideGamma z => pantsOrthoRay a z
  | .sideB w => pantsCuffBRay a (pantsGamma a b c) w
  | .sideC v => UpperHalfPlane.fermiCoord (pantsBeta a b c) v

@[simp] theorem hexagonPointToUHP_sideA (a b c u : ℝ) :
    hexagonPointToUHP a b c (.sideA u) = UpperHalfPlane.fermiCoord 0 u := by rfl

@[simp] theorem hexagonPointToUHP_sideAlpha (a b c x : ℝ) :
    hexagonPointToUHP a b c (.sideAlpha x) = pantsAlphaRay (pantsBeta a b c) c x := by rfl

@[simp] theorem hexagonPointToUHP_sideBeta (a b c y : ℝ) :
    hexagonPointToUHP a b c (.sideBeta y) = UpperHalfPlane.fermiCoord y 0 := by rfl

@[simp] theorem hexagonPointToUHP_sideGamma (a b c z : ℝ) :
    hexagonPointToUHP a b c (.sideGamma z) = pantsOrthoRay a z := by rfl

@[simp] theorem hexagonPointToUHP_sideB (a b c w : ℝ) :
    hexagonPointToUHP a b c (.sideB w) = pantsCuffBRay a (pantsGamma a b c) w := by rfl

@[simp] theorem hexagonPointToUHP_sideC (a b c v : ℝ) :
    hexagonPointToUHP a b c (.sideC v) = UpperHalfPlane.fermiCoord (pantsBeta a b c) v := by rfl

/-- Corner gluing at `(a, β)`: `sideA 0` and `sideBeta 0` coincide in `ℍ`. -/
theorem hexagonPointToUHP_sideA_zero_eq_sideBeta_zero (a b c : ℝ) :
    hexagonPointToUHP a b c (.sideA 0) = hexagonPointToUHP a b c (.sideBeta 0) := rfl

/-- Corner gluing at `(a, γ)`: `sideA a` and `sideGamma 0` coincide in `ℍ`. -/
theorem hexagonPointToUHP_sideA_eq_sideGamma_zero (a b c : ℝ) :
    hexagonPointToUHP a b c (.sideA a) = hexagonPointToUHP a b c (.sideGamma 0) := by
  simp

/-- Corner gluing at `(β, c)`: `sideBeta (pantsBeta a b c)` and `sideC 0` coincide in `ℍ`. -/
theorem hexagonPointToUHP_sideBeta_eq_sideC_zero (a b c : ℝ) :
    hexagonPointToUHP a b c (.sideBeta (pantsBeta a b c)) = hexagonPointToUHP a b c (.sideC 0) :=
  rfl

/-- Corner gluing at `(c, α)`: `sideC c` and `sideAlpha 0` coincide in `ℍ`. -/
theorem hexagonPointToUHP_sideC_eq_sideAlpha_zero (a b c : ℝ) :
    hexagonPointToUHP a b c (.sideC c) = hexagonPointToUHP a b c (.sideAlpha 0) := by
  simp

/-- Corner gluing at `(γ, b)`: `sideGamma (pantsGamma a b c)` and `sideB 0` coincide in `ℍ`. -/
theorem hexagonPointToUHP_sideGamma_eq_sideB_zero (a b c : ℝ) :
    hexagonPointToUHP a b c (.sideGamma (pantsGamma a b c)) = hexagonPointToUHP a b c (.sideB 0) :=
  by simp

/-- Corner gluing at `(b, α)`: for `0 < a, b, c`, `sideB b` and `sideAlpha (pantsAlpha a b c)`
coincide in `ℍ`. -/
theorem hexagonPointToUHP_sideB_eq_sideAlpha {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    hexagonPointToUHP a b c (.sideB b) = hexagonPointToUHP a b c (.sideAlpha (pantsAlpha a b c)) :=
  pantsCuffBRay_pantsGamma_eq_pantsAlphaRay ha hb hc

/-- Geodesic chord across a single right-angled hyperbolic hexagon joining distinct sides
among `{a, α, β, γ, b, c}`. -/
structure HexagonArcChord : Type where
  /-- Initial boundary endpoint of the hexagon chord. -/
  fst : HexagonBoundaryPoint
  /-- Terminal boundary endpoint of the hexagon chord. -/
  snd : HexagonBoundaryPoint
  /-- The two endpoints lie on distinct sides of `{a, α, β, γ, b, c}`. -/
  sideTag_ne : fst.sideTag ≠ snd.sideTag

/-- Hyperbolic chord length of `ch` in the right-angled hexagon `H(a, b, c)`. -/
@[expose] def HexagonArcChord.length (a b c : ℝ) (ch : HexagonArcChord) : ℝ :=
  dist (hexagonPointToUHP a b c ch.fst) (hexagonPointToUHP a b c ch.snd)

/-- Definitional unfolding of `HexagonArcChord.length`. -/
theorem HexagonArcChord.length_def (a b c : ℝ) (ch : HexagonArcChord) :
    ch.length a b c = dist (hexagonPointToUHP a b c ch.fst) (hexagonPointToUHP a b c ch.snd) := rfl

/-- Both endpoints of `ch` lie within the boundary coordinate intervals of `H(a, b, c)` and
have strictly positive hyperbolic separation (excluding collapsed corner-vertex chords). -/
@[expose] def HexagonArcChord.Valid (a b c : ℝ) (ch : HexagonArcChord) : Prop :=
  ch.fst.Valid a b c ∧ ch.snd.Valid a b c ∧ 0 < ch.length a b c

/-- Characterization of `HexagonArcChord.Valid` in terms of endpoint validity and non-degeneracy. -/
theorem HexagonArcChord.valid_iff (a b c : ℝ) (ch : HexagonArcChord) :
    ch.Valid a b c ↔
      ch.fst.Valid a b c ∧ ch.snd.Valid a b c ∧ 0 < ch.length a b c := by rfl

/-- Any valid hexagon chord has strictly positive hyperbolic length. -/
theorem HexagonArcChord.length_pos_of_valid {a b c : ℝ} {ch : HexagonArcChord}
    (hv : ch.Valid a b c) : 0 < ch.length a b c := hv.2.2

/-- Any collapsed corner-vertex hexagon chord with equal `ℍ` images fails `HexagonArcChord.Valid`.
-/
theorem HexagonArcChord.not_valid_of_pointToUHP_eq {a b c : ℝ} {ch : HexagonArcChord}
    (heq : hexagonPointToUHP a b c ch.fst = hexagonPointToUHP a b c ch.snd) :
    ¬ ch.Valid a b c := fun hv ↦ by
  have hpos := hv.2.2
  rw [HexagonArcChord.length_def, heq, dist_self] at hpos
  exact lt_irrefl 0 hpos

/-- Seam-gluing continuity predicate on a sequence of single-hexagon chords: consecutive chords
cross the same interior seam among `{α, β, γ}` (`isSeam = true`) at matching arc-length
coordinates (`c₂.fst = c₁.snd`). -/
@[expose] def IsHexagonSeamGlued : List HexagonArcChord → Prop
  | [] | [_] => True
  | c₁ :: c₂ :: rest =>
      c₁.snd.isSeam = true ∧ c₂.fst = c₁.snd ∧ IsHexagonSeamGlued (c₂ :: rest)

/-- Essential seam-glued geodesic chord walk across the right-angled hexagon `H(a, b, c)` avoiding
cuffs `{b, c}`, meeting seam `α` (`sideTag = 1`), and either starting and ending on cuff `a`
(`sideTag = 0`) or forming an even-length seam-closed loop with matching seam endpoints crossing all
three seams `{α, β, γ}`. -/
structure EssentialHexagonWalk (a b c : ℝ) : Type where
  /-- Underlying nonempty list of hexagon chords. -/
  chords : List HexagonArcChord
  seamGlued : IsHexagonSeamGlued chords
  valid : ∀ ch ∈ chords, ch.Valid a b c
  meetsAlpha : ∃ ch ∈ chords, ch.fst.sideTag = 1 ∨ ch.snd.sideTag = 1
  boundaryClosed :
    (∃ h : chords ≠ [], (chords.head h).fst.sideTag = 0 ∧ (chords.getLast h).snd.sideTag = 0) ∨
      ∃ h : chords ≠ [],
        (chords.head h).fst = (chords.getLast h).snd ∧
          (chords.head h).fst.isSeam = true ∧
          Even chords.length ∧
          (∃ ch ∈ chords, ch.fst.sideTag = 2 ∨ ch.snd.sideTag = 2) ∧
          (∃ ch ∈ chords, ch.fst.sideTag = 3 ∨ ch.snd.sideTag = 3)

/-- Total chord length of `W : EssentialHexagonWalk a₀ b₀ c₀` evaluated in `H(a, b, c)`. -/
@[expose] def EssentialHexagonWalk.length {a₀ b₀ c₀ : ℝ} (a b c : ℝ)
    (W : EssentialHexagonWalk a₀ b₀ c₀) : ℝ :=
  (W.chords.map (·.length a b c)).sum

private lemma list_sum_pos_of_mem_pos {α : Type*} {f : α → ℝ} {l : List α}
    (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < f x) : 0 < (l.map f).sum := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x xs =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hpos x (by simp)
    have hxs : 0 ≤ (xs.map f).sum :=
      List.sum_nonneg fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact (hpos z (List.mem_cons_of_mem x hz)).le
    linarith

private lemma isHexagonSeamGlued_endpoints :
    ∀ {chords : List HexagonArcChord}, IsHexagonSeamGlued chords →
      (hne : chords ≠ []) →
      ((chords.head hne).fst.sideTag = 0 ∨ (chords.head hne).fst.isSeam = true) →
      ((chords.getLast hne).snd.sideTag = 0 ∨ (chords.getLast hne).snd.isSeam = true) →
      ∀ ch ∈ chords,
        (ch.fst.sideTag = 0 ∨ ch.fst.isSeam = true) ∧
        (ch.snd.sideTag = 0 ∨ ch.snd.isSeam = true)
  | [c], _, _, hf, hl, ch, hmem => by
    obtain rfl := List.mem_singleton.mp hmem; exact ⟨hf, hl⟩
  | c₁ :: c₂ :: rest, ⟨hseam, hjoin, htail⟩, _, hf, hl, ch, hmem => by
    have hseam2 : c₂.fst.isSeam = true := by rw [hjoin]; exact hseam
    have ih := isHexagonSeamGlued_endpoints htail (List.cons_ne_nil c₂ rest)
      (Or.inr hseam2) (by simpa [List.getLast_cons] using hl)
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨hf, Or.inr hseam⟩
    · exact ih ch hmem'

/-- Every `W : EssentialHexagonWalk a b c` has strictly positive length `W.length a b c`. -/
theorem EssentialHexagonWalk.length_pos {a b c : ℝ} (W : EssentialHexagonWalk a b c) :
    0 < W.length a b c := by
  obtain ⟨ch, hch, -⟩ := W.meetsAlpha
  exact list_sum_pos_of_mem_pos (List.ne_nil_of_mem hch) fun x hx ↦ (W.valid x hx).2.2

/-- Every chord in an `EssentialHexagonWalk` avoids cuff sides `b` and `c` (`sideTag < 4`). -/
theorem EssentialHexagonWalk.avoids_cuffB_cuffC {a b c : ℝ} (W : EssentialHexagonWalk a b c) :
    ∀ ch ∈ W.chords, ch.fst.sideTag < 4 ∧ ch.snd.sideTag < 4 := by
  have hbound : ∀ p : HexagonBoundaryPoint, p.sideTag = 0 ∨ p.isSeam = true → p.sideTag < 4 := by
    intro p hp; cases p <;> simp at hp ⊢
  have hres : ∀ ch ∈ W.chords,
      (ch.fst.sideTag = 0 ∨ ch.fst.isSeam = true) ∧
      (ch.snd.sideTag = 0 ∨ ch.snd.isSeam = true) := by
    rcases W.boundaryClosed with ⟨hne, hf, hl⟩ | ⟨hne, heq, hf, -⟩
    · exact isHexagonSeamGlued_endpoints W.seamGlued hne (Or.inl hf) (Or.inl hl)
    · exact isHexagonSeamGlued_endpoints W.seamGlued hne (Or.inr hf) (Or.inr (heq ▸ hf))
  intro ch hch
  exact ⟨hbound _ (hres ch hch).1, hbound _ (hres ch hch).2⟩

private lemma fermiCoord_ne_of_fst_ne {t₁ u₁ t₂ u₂ : ℝ} (ht : t₁ ≠ t₂) :
    UpperHalfPlane.fermiCoord t₁ u₁ ≠ UpperHalfPlane.fermiCoord t₂ u₂ := fun h ↦ by
  have h' := congrArg UpperHalfPlane.fermiCoordInv h
  rw [UpperHalfPlane.fermiCoordInv_fermiCoord, UpperHalfPlane.fermiCoordInv_fermiCoord] at h'
  exact ht (congrArg Prod.fst h')

private lemma fermiCoord_ne_of_snd_ne {t₁ u₁ t₂ u₂ : ℝ} (hu : u₁ ≠ u₂) :
    UpperHalfPlane.fermiCoord t₁ u₁ ≠ UpperHalfPlane.fermiCoord t₂ u₂ := fun h ↦ by
  have h' := congrArg UpperHalfPlane.fermiCoordInv h
  rw [UpperHalfPlane.fermiCoordInv_fermiCoord, UpperHalfPlane.fermiCoordInv_fermiCoord] at h'
  exact hu (congrArg Prod.snd h')

/-- Zero-teleportation metric lower bound: any nonempty seam-glued hexagon walk satisfies the
triangle inequality in `ℍ` between its initial and terminal boundary points. -/
theorem dist_le_sum_length_of_isHexagonSeamGlued (a b c : ℝ) {chords : List HexagonArcChord}
    (hglued : IsHexagonSeamGlued chords) (hne : chords ≠ []) :
    dist (hexagonPointToUHP a b c (chords.head hne).fst)
      (hexagonPointToUHP a b c (chords.getLast hne).snd) ≤
      (chords.map (·.length a b c)).sum := by
  match chords, hglued, hne with
  | [c₁], _, _ => simp [HexagonArcChord.length_def]
  | c₁ :: c₂ :: rest, ⟨_, hjoin, htail⟩, _ =>
    have ih := dist_le_sum_length_of_isHexagonSeamGlued a b c htail (List.cons_ne_nil c₂ rest)
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil c₂ rest),
      List.map_cons, List.sum_cons, HexagonArcChord.length_def, hjoin] at ih ⊢
    linarith [dist_triangle (hexagonPointToUHP a b c c₁.fst) (hexagonPointToUHP a b c c₁.snd)
      (hexagonPointToUHP a b c ((c₂ :: rest).getLast (List.cons_ne_nil c₂ rest)).snd)]

/-- Non-degenerate open (cuff `a` to cuff `a`) and seam-closed (even-length, matching interior
seam endpoints crossing `{α, β, γ}`) `EssentialHexagonWalk` witnesses on `H(a, b, c)` for
positive cuff half-lengths `a, b, c`. -/
theorem exists_essentialHexagonWalk_open_and_closed {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∃ W : EssentialHexagonWalk a b c, 0 < W.length a b c ∧ ∃ h : W.chords ≠ [],
      (W.chords.head h).fst.sideTag = 0 ∧ (W.chords.getLast h).snd.sideTag = 0) ∧
    (∃ W : EssentialHexagonWalk a b c, 0 < W.length a b c ∧ Even W.chords.length ∧
      ∃ h : W.chords ≠ [], (W.chords.head h).fst = (W.chords.getLast h).snd ∧
        (W.chords.head h).fst.isSeam = true ∧
        (∃ ch ∈ W.chords, ch.fst.sideTag = 2 ∨ ch.snd.sideTag = 2) ∧
        (∃ ch ∈ W.chords, ch.fst.sideTag = 3 ∨ ch.snd.sideTag = 3)) := by
  have hα := pantsAlpha_pos a hb hc
  have hβ := pantsBeta_pos b ha hc
  have hγ := pantsGamma_pos c ha hb
  have hd : 0 < dist (UpperHalfPlane.fermiCoord 0 0)
      (UpperHalfPlane.fermiCoord (pantsBeta a b c) c) :=
    dist_pos.mpr (fermiCoord_ne_of_fst_ne hβ.ne)
  have hda : 0 < dist (UpperHalfPlane.fermiCoord 0 0) (UpperHalfPlane.fermiCoord 0 a) :=
    dist_pos.mpr (fermiCoord_ne_of_snd_ne ha.ne)
  let o₁ : HexagonArcChord := ⟨.sideA 0, .sideAlpha 0, by decide⟩
  let o₂ : HexagonArcChord := ⟨.sideAlpha 0, .sideA 0, by decide⟩
  let c₁ : HexagonArcChord := ⟨.sideAlpha 0, .sideBeta 0, by decide⟩
  let c₂ : HexagonArcChord := ⟨.sideBeta 0, .sideGamma 0, by decide⟩
  let c₃ : HexagonArcChord := ⟨.sideGamma 0, .sideBeta 0, by decide⟩
  let c₄ : HexagonArcChord := ⟨.sideBeta 0, .sideAlpha 0, by decide⟩
  have ho_v : ∀ ch ∈ [o₁, o₂], ch.Valid a b c := fun ch hch ↦ by
    rcases List.mem_cons.mp hch with rfl | hch
    · exact ⟨⟨le_rfl, ha.le⟩, ⟨le_rfl, hα.le⟩, by simpa [HexagonArcChord.length_def, o₁] using hd⟩
    · obtain rfl := List.mem_singleton.mp hch
      exact ⟨⟨le_rfl, hα.le⟩, ⟨le_rfl, ha.le⟩, by
        simpa [HexagonArcChord.length_def, o₂, dist_comm] using hd⟩
  have hc_v : ∀ ch ∈ [c₁, c₂, c₃, c₄], ch.Valid a b c := fun ch hch ↦ by
    rcases List.mem_cons.mp hch with rfl | hch
    · exact ⟨⟨le_rfl, hα.le⟩, ⟨le_rfl, hβ.le⟩, by
        simpa [HexagonArcChord.length_def, c₁, dist_comm] using hd⟩
    · rcases List.mem_cons.mp hch with rfl | hch
      · exact ⟨⟨le_rfl, hβ.le⟩, ⟨le_rfl, hγ.le⟩, by
          simpa [HexagonArcChord.length_def, c₂] using hda⟩
      · rcases List.mem_cons.mp hch with rfl | hch
        · exact ⟨⟨le_rfl, hγ.le⟩, ⟨le_rfl, hβ.le⟩, by
            simpa [HexagonArcChord.length_def, c₃, dist_comm] using hda⟩
        · obtain rfl := List.mem_singleton.mp hch
          exact ⟨⟨le_rfl, hβ.le⟩, ⟨le_rfl, hα.le⟩, by
            simpa [HexagonArcChord.length_def, c₄] using hd⟩
  let Wopen : EssentialHexagonWalk a b c :=
    ⟨[o₁, o₂], ⟨by decide, rfl, trivial⟩, ho_v, ⟨o₁, by simp, Or.inr rfl⟩,
      Or.inl ⟨by simp, rfl, rfl⟩⟩
  let Wclosed : EssentialHexagonWalk a b c :=
    ⟨[c₁, c₂, c₃, c₄], ⟨by decide, rfl, by decide, rfl, by decide, rfl, trivial⟩, hc_v,
      ⟨c₁, by simp, Or.inl rfl⟩,
      Or.inr ⟨by simp, rfl, by decide, ⟨2, rfl⟩, ⟨c₁, by simp, Or.inr rfl⟩,
        ⟨c₂, by simp, Or.inr rfl⟩⟩⟩
  exact ⟨⟨Wopen, Wopen.length_pos, by simp [Wopen], rfl, rfl⟩,
    ⟨Wclosed, Wclosed.length_pos, ⟨2, rfl⟩, by simp [Wclosed], rfl, by simp [Wclosed, c₁],
      ⟨c₁, by simp [Wclosed], Or.inr rfl⟩, ⟨c₂, by simp [Wclosed], Or.inr rfl⟩⟩⟩

/-! ### 3. Eight-Sided Doubled-Octagon Boundary, Symmetry Folding, Chords, and Walks -/

/-- Boundary point on all eight sides `{2a, 2c, α±, γ±, b±}` of the doubled right-angled
hyperbolic octagon `O(a, b, c) = H_+(a, b, c) ∪_β H_-(a, b, c)` parameterized by intrinsic
arc-length coordinates. -/
inductive OctagonBoundaryPoint : Type
  /-- Point on cuff side `2a` at signed arc-length `u ∈ [-a, a]` from seam `β`. -/
  | cuffA (u : ℝ) : OctagonBoundaryPoint
  /-- Point on cuff side `2c` at signed arc-length `v ∈ [-c, c]` from seam `β`. -/
  | cuffC (v : ℝ) : OctagonBoundaryPoint
  /-- Point on seam `α+` (`pos = true`) or `α-` (`pos = false`) at distance `x ∈ [0, α]`
  from cuff `2c`. -/
  | seamAlpha (pos : Bool) (x : ℝ) : OctagonBoundaryPoint
  /-- Point on seam `γ+` (`pos = true`) or `γ-` (`pos = false`) at distance `y ∈ [0, γ]`
  from cuff `2a`. -/
  | seamGamma (pos : Bool) (y : ℝ) : OctagonBoundaryPoint
  /-- Point on cuff side `b+` (`pos = true`) or `b-` (`pos = false`) at distance `w ∈ [0, b]`
  from seam `γ±` toward seam `α±`. -/
  | cuffB (pos : Bool) (w : ℝ) : OctagonBoundaryPoint

/-- Index in `Fin 8` identifying which of the eight doubled-octagon sides contains `p`. -/
@[expose] def OctagonBoundaryPoint.sideTag : OctagonBoundaryPoint → Fin 8
  | .cuffA _ => 0
  | .cuffC _ => 1
  | .seamAlpha true _ => 2
  | .seamAlpha false _ => 3
  | .seamGamma true _ => 4
  | .seamGamma false _ => 5
  | .cuffB true _ => 6
  | .cuffB false _ => 7

@[simp] theorem OctagonBoundaryPoint.sideTag_cuffA (u : ℝ) :
    (OctagonBoundaryPoint.cuffA u).sideTag = 0 := by rfl

@[simp] theorem OctagonBoundaryPoint.sideTag_cuffC (v : ℝ) :
    (OctagonBoundaryPoint.sideTag (.cuffC v)) = 1 := by rfl

@[simp] theorem OctagonBoundaryPoint.sideTag_seamAlpha_true (x : ℝ) :
    (OctagonBoundaryPoint.seamAlpha true x).sideTag = 2 := by rfl

@[simp] theorem OctagonBoundaryPoint.sideTag_seamAlpha_false (x : ℝ) :
    (OctagonBoundaryPoint.seamAlpha false x).sideTag = 3 := by rfl

@[simp] theorem OctagonBoundaryPoint.sideTag_seamGamma_true (y : ℝ) :
    (OctagonBoundaryPoint.seamGamma true y).sideTag = 4 := by rfl

@[simp] theorem OctagonBoundaryPoint.sideTag_seamGamma_false (y : ℝ) :
    (OctagonBoundaryPoint.seamGamma false y).sideTag = 5 := by rfl

@[simp] theorem OctagonBoundaryPoint.sideTag_cuffB_true (w : ℝ) :
    (OctagonBoundaryPoint.cuffB true w).sideTag = 6 := by rfl

@[simp] theorem OctagonBoundaryPoint.sideTag_cuffB_false (w : ℝ) :
    (OctagonBoundaryPoint.cuffB false w).sideTag = 7 := by rfl

/-- Boolean classifier distinguishing interior seams `{α±, γ±}` (`true`) from boundary cuffs
`{2a, 2c, b±}` (`false`) on `OctagonBoundaryPoint`. -/
@[expose] def OctagonBoundaryPoint.isSeam : OctagonBoundaryPoint → Bool
  | .seamAlpha _ _ | .seamGamma _ _ => true
  | _ => false

@[simp] theorem OctagonBoundaryPoint.isSeam_cuffA (u : ℝ) :
    (OctagonBoundaryPoint.cuffA u).isSeam = false := by rfl

@[simp] theorem OctagonBoundaryPoint.isSeam_cuffC (v : ℝ) :
    (OctagonBoundaryPoint.cuffC v).isSeam = false := by rfl

@[simp] theorem OctagonBoundaryPoint.isSeam_seamAlpha (pos : Bool) (x : ℝ) :
    (OctagonBoundaryPoint.seamAlpha pos x).isSeam = true := by rfl

@[simp] theorem OctagonBoundaryPoint.isSeam_seamGamma (pos : Bool) (y : ℝ) :
    (OctagonBoundaryPoint.seamGamma pos y).isSeam = true := by rfl

@[simp] theorem OctagonBoundaryPoint.isSeam_cuffB (pos : Bool) (w : ℝ) :
    (OctagonBoundaryPoint.cuffB pos w).isSeam = false := by rfl

/-- Boolean classifier identifying the non-collar cut cuffs `{2a, 2c}` (`sideTag < 2`). -/
@[expose] def OctagonBoundaryPoint.isCutCuff : OctagonBoundaryPoint → Bool
  | .cuffA _ | .cuffC _ => true
  | _ => false

@[simp] theorem OctagonBoundaryPoint.isCutCuff_cuffA (u : ℝ) :
    (OctagonBoundaryPoint.cuffA u).isCutCuff = true := by rfl

@[simp] theorem OctagonBoundaryPoint.isCutCuff_cuffC (v : ℝ) :
    (OctagonBoundaryPoint.cuffC v).isCutCuff = true := by rfl

@[simp] theorem OctagonBoundaryPoint.isCutCuff_seamAlpha (pos : Bool) (x : ℝ) :
    (OctagonBoundaryPoint.seamAlpha pos x).isCutCuff = false := by rfl

@[simp] theorem OctagonBoundaryPoint.isCutCuff_seamGamma (pos : Bool) (y : ℝ) :
    (OctagonBoundaryPoint.seamGamma pos y).isCutCuff = false := by rfl

@[simp] theorem OctagonBoundaryPoint.isCutCuff_cuffB (pos : Bool) (w : ℝ) :
    (OctagonBoundaryPoint.cuffB pos w).isCutCuff = false := by rfl

/-- No cut-cuff point (`sideTag < 2`) is an interior seam. -/
theorem OctagonBoundaryPoint.not_isSeam_of_sideTag_lt_two {p : OctagonBoundaryPoint}
    (h : p.sideTag < 2) : p.isSeam ≠ true := by
  cases p with
  | cuffA _ | cuffC _ => simp
  | seamAlpha pos _ | seamGamma pos _ | cuffB pos _ => cases pos <;> simp at h

/-- Membership predicate for the cuff-`2a` / seam-`γ±` cluster `{2a, γ±}` in `O(a, b, c)`. -/
@[expose] def OctagonBoundaryPoint.inClusterA : OctagonBoundaryPoint → Bool
  | .cuffA _ | .seamGamma _ _ => true
  | _ => false

@[simp] theorem OctagonBoundaryPoint.inClusterA_cuffA (u : ℝ) :
    (OctagonBoundaryPoint.cuffA u).inClusterA = true := by rfl

@[simp] theorem OctagonBoundaryPoint.inClusterA_cuffC (v : ℝ) :
    (OctagonBoundaryPoint.cuffC v).inClusterA = false := by rfl

@[simp] theorem OctagonBoundaryPoint.inClusterA_seamAlpha (pos : Bool) (x : ℝ) :
    (OctagonBoundaryPoint.seamAlpha pos x).inClusterA = false := by rfl

@[simp] theorem OctagonBoundaryPoint.inClusterA_seamGamma (pos : Bool) (y : ℝ) :
    (OctagonBoundaryPoint.seamGamma pos y).inClusterA = true := by rfl

@[simp] theorem OctagonBoundaryPoint.inClusterA_cuffB (pos : Bool) (w : ℝ) :
    (OctagonBoundaryPoint.cuffB pos w).inClusterA = false := by rfl

/-- Membership predicate for the cuff-`2c` / seam-`α±` cluster `{2c, α±}` in `O(a, b, c)`. -/
@[expose] def OctagonBoundaryPoint.inClusterC : OctagonBoundaryPoint → Bool
  | .cuffC _ | .seamAlpha _ _ => true
  | _ => false

@[simp] theorem OctagonBoundaryPoint.inClusterC_cuffA (u : ℝ) :
    (OctagonBoundaryPoint.cuffA u).inClusterC = false := by rfl

@[simp] theorem OctagonBoundaryPoint.inClusterC_cuffC (v : ℝ) :
    (OctagonBoundaryPoint.cuffC v).inClusterC = true := by rfl

@[simp] theorem OctagonBoundaryPoint.inClusterC_seamAlpha (pos : Bool) (x : ℝ) :
    (OctagonBoundaryPoint.seamAlpha pos x).inClusterC = true := by rfl

@[simp] theorem OctagonBoundaryPoint.inClusterC_seamGamma (pos : Bool) (y : ℝ) :
    (OctagonBoundaryPoint.seamGamma pos y).inClusterC = false := by rfl

@[simp] theorem OctagonBoundaryPoint.inClusterC_cuffB (pos : Bool) (w : ℝ) :
    (OctagonBoundaryPoint.cuffB pos w).inClusterC = false := by rfl

/-- Intrinsic domain predicate for boundary coordinates on the doubled octagon `O(a, b, c)`. -/
@[expose] def OctagonBoundaryPoint.Valid (a b c : ℝ) : OctagonBoundaryPoint → Prop
  | .cuffA u => |u| ≤ a
  | .cuffC v => |v| ≤ c
  | .seamAlpha _ x => 0 ≤ x ∧ x ≤ pantsAlpha a b c
  | .seamGamma _ y => 0 ≤ y ∧ y ≤ pantsGamma a b c
  | .cuffB _ w => 0 ≤ w ∧ w ≤ b

@[simp] theorem OctagonBoundaryPoint.valid_cuffA (a b c u : ℝ) :
    (OctagonBoundaryPoint.cuffA u).Valid a b c ↔ |u| ≤ a := by rfl

@[simp] theorem OctagonBoundaryPoint.valid_cuffC (a b c v : ℝ) :
    (OctagonBoundaryPoint.cuffC v).Valid a b c ↔ |v| ≤ c := by rfl

@[simp] theorem OctagonBoundaryPoint.valid_seamAlpha (a b c : ℝ) (pos : Bool) (x : ℝ) :
    (OctagonBoundaryPoint.seamAlpha pos x).Valid a b c ↔ 0 ≤ x ∧ x ≤ pantsAlpha a b c := by rfl

@[simp] theorem OctagonBoundaryPoint.valid_seamGamma (a b c : ℝ) (pos : Bool) (y : ℝ) :
    (OctagonBoundaryPoint.seamGamma pos y).Valid a b c ↔ 0 ≤ y ∧ y ≤ pantsGamma a b c := by rfl

@[simp] theorem OctagonBoundaryPoint.valid_cuffB (a b c : ℝ) (pos : Bool) (w : ℝ) :
    (OctagonBoundaryPoint.cuffB pos w).Valid a b c ↔ 0 ≤ w ∧ w ≤ b := by rfl

/-- Seam-gluing involution on `OctagonBoundaryPoint` identifying `α+ ↔ α-` and `γ+ ↔ γ-` in the
pair of pants obtained by gluing the doubled right-angled octagon `O(a, b, c)`, fixing cuffs
`2a`, `2c`, and `b±`. -/
@[expose] def OctagonBoundaryPoint.seamFlip : OctagonBoundaryPoint → OctagonBoundaryPoint
  | .seamAlpha pos x => .seamAlpha (!pos) x
  | .seamGamma pos y => .seamGamma (!pos) y
  | p => p

@[simp] theorem OctagonBoundaryPoint.seamFlip_cuffA (u : ℝ) :
    (OctagonBoundaryPoint.cuffA u).seamFlip = .cuffA u := by rfl

@[simp] theorem OctagonBoundaryPoint.seamFlip_cuffC (v : ℝ) :
    (OctagonBoundaryPoint.cuffC v).seamFlip = .cuffC v := by rfl

@[simp] theorem OctagonBoundaryPoint.seamFlip_seamAlpha (pos : Bool) (x : ℝ) :
    (OctagonBoundaryPoint.seamAlpha pos x).seamFlip = .seamAlpha (!pos) x := by rfl

@[simp] theorem OctagonBoundaryPoint.seamFlip_seamGamma (pos : Bool) (y : ℝ) :
    (OctagonBoundaryPoint.seamGamma pos y).seamFlip = .seamGamma (!pos) y := by rfl

@[simp] theorem OctagonBoundaryPoint.seamFlip_cuffB (pos : Bool) (w : ℝ) :
    (OctagonBoundaryPoint.cuffB pos w).seamFlip = .cuffB pos w := by rfl

private lemma OctagonBoundaryPoint.isSeam_seamFlip (p : OctagonBoundaryPoint) :
    p.seamFlip.isSeam = p.isSeam := by
  cases p <;> rfl

/-- Isometric embedding of all eight sides `{2a, 2c, α±, γ±, b±}` of the doubled right-angled
hyperbolic octagon `O(a, b, c)` into `ℍ`. -/
@[expose] def octagonPointToUHP (a b c : ℝ) : OctagonBoundaryPoint → ℍ
  | .cuffA u => UpperHalfPlane.fermiCoord 0 u
  | .cuffC v => UpperHalfPlane.fermiCoord (pantsBeta a b c) v
  | .seamGamma pos y => pantsOrthoRay (if pos then a else -a) y
  | .seamAlpha pos x => pantsAlphaRay (pantsBeta a b c) (if pos then c else -c) x
  | .cuffB pos w => pantsCuffBRay (if pos then a else -a) (pantsGamma a b c) (if pos then w else -w)

@[simp] theorem octagonPointToUHP_cuffA (a b c u : ℝ) :
    octagonPointToUHP a b c (.cuffA u) = UpperHalfPlane.fermiCoord 0 u := by rfl

@[simp] theorem octagonPointToUHP_cuffC (a b c v : ℝ) :
    octagonPointToUHP a b c (.cuffC v) = UpperHalfPlane.fermiCoord (pantsBeta a b c) v := by rfl

@[simp] theorem octagonPointToUHP_seamGamma (a b c : ℝ) (pos : Bool) (y : ℝ) :
    octagonPointToUHP a b c (.seamGamma pos y) = pantsOrthoRay (if pos then a else -a) y := by rfl

@[simp] theorem octagonPointToUHP_seamAlpha (a b c : ℝ) (pos : Bool) (x : ℝ) :
    octagonPointToUHP a b c (.seamAlpha pos x) =
      pantsAlphaRay (pantsBeta a b c) (if pos then c else -c) x := by rfl

@[simp] theorem octagonPointToUHP_cuffB (a b c : ℝ) (pos : Bool) (w : ℝ) :
    octagonPointToUHP a b c (.cuffB pos w) =
      pantsCuffBRay (if pos then a else -a) (pantsGamma a b c) (if pos then w else -w) := by rfl

/-- Corner gluing between `cuffA (±a)` and `seamGamma pos 0` in `O(a, b, c)`. -/
theorem octagonPointToUHP_cuffA_eq_seamGamma_zero (a b c : ℝ) (pos : Bool) :
    octagonPointToUHP a b c (.cuffA (if pos then a else -a)) =
      octagonPointToUHP a b c (.seamGamma pos 0) := by
  simp

/-- Corner gluing between `cuffC (±c)` and `seamAlpha pos 0` in `O(a, b, c)`. -/
theorem octagonPointToUHP_cuffC_eq_seamAlpha_zero (a b c : ℝ) (pos : Bool) :
    octagonPointToUHP a b c (.cuffC (if pos then c else -c)) =
      octagonPointToUHP a b c (.seamAlpha pos 0) := by
  simp

/-- Corner gluing between `seamGamma pos (pantsGamma a b c)` and `cuffB pos 0` in `O(a, b, c)`. -/
theorem octagonPointToUHP_seamGamma_eq_cuffB_zero (a b c : ℝ) (pos : Bool) :
    octagonPointToUHP a b c (.seamGamma pos (pantsGamma a b c)) =
      octagonPointToUHP a b c (.cuffB pos 0) := by
  cases pos <;> simp

/-- Corner gluing between `cuffB pos b` and `seamAlpha pos (pantsAlpha a b c)` in `O(a, b, c)`
when `0 < a, b, c`. -/
theorem octagonPointToUHP_cuffB_eq_seamAlpha {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (pos : Bool) :
    octagonPointToUHP a b c (.cuffB pos b) =
      octagonPointToUHP a b c (.seamAlpha pos (pantsAlpha a b c)) := by
  have hpos := pantsCuffBRay_pantsGamma_eq_pantsAlphaRay ha hb hc
  cases pos
  · simp only [octagonPointToUHP_cuffB, octagonPointToUHP_seamAlpha, Bool.false_eq_true, ↓reduceIte]
    rw [pantsCuffBRay_neg_eq, hpos, pantsAlphaRay_def, pantsAlphaRay_def]
    dsimp only
    rw [UpperHalfPlane.fermiCoordInv_fermiCoord]
    have hars : Real.arsinh (Real.sinh (-c) * Real.cosh (pantsAlpha a b c)) =
        -Real.arsinh (Real.sinh c * Real.cosh (pantsAlpha a b c)) := by
      rw [← Real.arsinh_neg, Real.sinh_neg]; ring_nf
    rw [hars, Real.cosh_neg]
  · exact hpos

/-- Hyperbolic cosine of the distance between `cuffA u` and `cuffC v` in `O(a, b, c)`. -/
theorem cosh_dist_octagonPointToUHP_cuffA_cuffC (a b c u v : ℝ) :
    Real.cosh (dist (octagonPointToUHP a b c (.cuffA u))
      (octagonPointToUHP a b c (.cuffC v))) =
      Real.cosh u * Real.cosh v * Real.cosh (pantsBeta a b c) - Real.sinh u * Real.sinh v := by
  rw [octagonPointToUHP_cuffA, octagonPointToUHP_cuffC, UpperHalfPlane.cosh_dist_fermiCoord,
    zero_sub, Real.cosh_neg]
  ring

/-- Folding `z ∈ ℍ` across the symmetry axis `i ℝ_{>0}` (`Re z ↦ |Re z|`), a 1-Lipschitz
retraction identifying `seamFlip`-paired sides across `O(a, b, c)`. -/
@[expose] def uhpFold (z : ℍ) : ℍ := ⟨⟨|z.re|, z.im⟩, z.im_pos⟩

private lemma sinh_abs_eq (u : ℝ) : Real.sinh |u| = |Real.sinh u| := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu)]
  · rw [abs_of_neg hu, Real.sinh_neg, abs_of_neg (Real.sinh_neg_iff.mpr hu)]

private lemma uhpFold_fermiCoord (t u : ℝ) :
    uhpFold (UpperHalfPlane.fermiCoord t u) = UpperHalfPlane.fermiCoord t |u| := by
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · simp [uhpFold, UpperHalfPlane.fermiCoord_re, abs_mul, abs_of_pos (Real.exp_pos t),
      Real.tanh_eq_sinh_div_cosh, abs_div, sinh_abs_eq, Real.cosh_abs,
      abs_of_pos (Real.cosh_pos u)]
  · simp [uhpFold, UpperHalfPlane.fermiCoord_im, Real.cosh_abs]

private lemma dist_uhpFold_le (z₁ z₂ : ℍ) : dist (uhpFold z₁) (uhpFold z₂) ≤ dist z₁ z₂ := by
  rw [← abs_of_nonneg dist_nonneg, ← abs_of_nonneg (dist_nonneg (x := z₁) (y := z₂)),
    ← Real.cosh_le_cosh]
  conv_lhs => rw [← UpperHalfPlane.fermiCoord_fermiCoordInv z₁,
    ← UpperHalfPlane.fermiCoord_fermiCoordInv z₂]
  conv_rhs => rw [← UpperHalfPlane.fermiCoord_fermiCoordInv z₁,
    ← UpperHalfPlane.fermiCoord_fermiCoordInv z₂]
  simp only [uhpFold_fermiCoord, UpperHalfPlane.cosh_dist_fermiCoord, Real.cosh_abs, sinh_abs_eq]
  linarith [(le_abs_self (Real.sinh (UpperHalfPlane.fermiCoordInv z₁).2 *
    Real.sinh (UpperHalfPlane.fermiCoordInv z₂).2)).trans_eq (abs_mul _ _)]

private lemma uhpFold_octagonPointToUHP_seamFlip (a b c : ℝ) (p : OctagonBoundaryPoint) :
    uhpFold (octagonPointToUHP a b c p.seamFlip) = uhpFold (octagonPointToUHP a b c p) := by
  cases p with
  | cuffA _ | cuffC _ | cuffB _ _ => rfl
  | seamGamma pos y | seamAlpha pos x =>
    cases pos <;> refine UpperHalfPlane.ext (Complex.ext ?_ ?_) <;>
      simp [uhpFold, octagonPointToUHP, OctagonBoundaryPoint.seamFlip, pantsOrthoRay,
        pantsAlphaRay, UpperHalfPlane.fermiCoord_re, UpperHalfPlane.fermiCoord_im, abs_mul,
        abs_of_pos (Real.exp_pos _)]

/-- Geodesic chord across the doubled right-angled hyperbolic octagon joining distinct boundary
sides among `{2a, 2c, α±, γ±, b±}`. -/
structure OctagonArcChord : Type where
  /-- Initial boundary endpoint of the octagon chord. -/
  fst : OctagonBoundaryPoint
  /-- Terminal boundary endpoint of the octagon chord. -/
  snd : OctagonBoundaryPoint
  /-- The two endpoints lie on distinct sides of the octagon boundary. -/
  sideTag_ne : fst.sideTag ≠ snd.sideTag

/-- Hyperbolic chord length of `ch` in the doubled right-angled octagon `O(a, b, c)`. -/
@[expose] def OctagonArcChord.length (a b c : ℝ) (ch : OctagonArcChord) : ℝ :=
  dist (octagonPointToUHP a b c ch.fst) (octagonPointToUHP a b c ch.snd)

/-- Definitional unfolding of `OctagonArcChord.length`. -/
theorem OctagonArcChord.length_def (a b c : ℝ) (ch : OctagonArcChord) :
    ch.length a b c = dist (octagonPointToUHP a b c ch.fst) (octagonPointToUHP a b c ch.snd) := rfl

/-- Both endpoints of `ch` lie within the boundary coordinate intervals of `O(a, b, c)` and
have strictly positive hyperbolic separation (excluding collapsed corner-vertex chords). -/
@[expose] def OctagonArcChord.Valid (a b c : ℝ) (ch : OctagonArcChord) : Prop :=
  ch.fst.Valid a b c ∧ ch.snd.Valid a b c ∧ 0 < ch.length a b c

/-- Characterization of `OctagonArcChord.Valid` in terms of endpoint validity and non-degeneracy. -/
theorem OctagonArcChord.valid_iff (a b c : ℝ) (ch : OctagonArcChord) :
    ch.Valid a b c ↔
      ch.fst.Valid a b c ∧ ch.snd.Valid a b c ∧ 0 < ch.length a b c := by rfl

/-- Any valid octagon chord has strictly positive hyperbolic length. -/
theorem OctagonArcChord.length_pos_of_valid {a b c : ℝ} {ch : OctagonArcChord}
    (hv : ch.Valid a b c) : 0 < ch.length a b c := hv.2.2

/-- Any collapsed corner-vertex octagon chord with equal `ℍ` images fails `OctagonArcChord.Valid`.
-/
theorem OctagonArcChord.not_valid_of_pointToUHP_eq {a b c : ℝ} {ch : OctagonArcChord}
    (heq : octagonPointToUHP a b c ch.fst = octagonPointToUHP a b c ch.snd) :
    ¬ ch.Valid a b c := fun hv ↦ by
  have hpos := hv.2.2
  rw [OctagonArcChord.length_def, heq, dist_self] at hpos
  exact lt_irrefl 0 hpos

/-- Seam-gluing continuity predicate on a sequence of doubled-octagon chords: consecutive chords
cross a common interior seam (`α±` or `γ±`, `isSeam = true`) at matching arc-length coordinates. -/
@[expose] def IsOctagonSeamChain : List OctagonArcChord → Prop
  | [] | [_] => True
  | c₁ :: c₂ :: rest =>
      c₁.snd.isSeam = true ∧ c₂.fst = c₁.snd.seamFlip ∧ IsOctagonSeamChain (c₂ :: rest)

/-- Essential seam-glued geodesic chord walk across the doubled octagon `O(a, b, c)` avoiding the
collar cuff `2b`, connecting the `{2a, γ±}` and `{2c, α±}` cuff-seam clusters, and either
entering and exiting on the cut cuffs `{2a, 2c}` or closing across an interior seam `{α±, γ±}`. -/
structure EssentialOctagonWalk (a b c : ℝ) : Type where
  /-- Underlying nonempty list of octagon chords. -/
  chords : List OctagonArcChord
  seamChain : IsOctagonSeamChain chords
  valid : ∀ ch ∈ chords, ch.Valid a b c
  meetsA : ∃ ch ∈ chords, ch.fst.inClusterA = true ∨ ch.snd.inClusterA = true
  meetsC : ∃ ch ∈ chords, ch.fst.inClusterC = true ∨ ch.snd.inClusterC = true
  boundaryClosed :
    (∃ h : chords ≠ [],
      (chords.head h).fst.isCutCuff = true ∧ (chords.getLast h).snd.isCutCuff = true) ∨
      ∃ h : chords ≠ [],
        (chords.getLast h).snd.isSeam = true ∧
          (chords.head h).fst = (chords.getLast h).snd.seamFlip

/-- Total chord length of `W : EssentialOctagonWalk a₀ b₀ c₀` evaluated in `O(a, b, c)`. -/
@[expose] def EssentialOctagonWalk.length {a₀ b₀ c₀ : ℝ} (a b c : ℝ)
    (W : EssentialOctagonWalk a₀ b₀ c₀) : ℝ :=
  (W.chords.map (·.length a b c)).sum

/-- Predicate that `W : EssentialOctagonWalk a b c` closes up across an interior seam (`α±` or
`γ±`) into a closed seam-glued loop inside `P(2a, 2b, 2c)`. -/
@[expose] def EssentialOctagonWalk.IsSeamClosed {a b c : ℝ}
    (W : EssentialOctagonWalk a b c) : Prop :=
  ∃ hW : W.chords ≠ [],
    (W.chords.getLast hW).snd.isSeam = true ∧
      (W.chords.head hW).fst = (W.chords.getLast hW).snd.seamFlip

private lemma isOctagonSeamChain_endpoints :
    ∀ {chords : List OctagonArcChord}, IsOctagonSeamChain chords →
      (hne : chords ≠ []) →
      ((chords.head hne).fst.isCutCuff = true ∨ (chords.head hne).fst.isSeam = true) →
      ((chords.getLast hne).snd.isCutCuff = true ∨ (chords.getLast hne).snd.isSeam = true) →
      ∀ ch ∈ chords,
        (ch.fst.isCutCuff = true ∨ ch.fst.isSeam = true) ∧
        (ch.snd.isCutCuff = true ∨ ch.snd.isSeam = true)
  | [c], _, _, hf, hl, ch, hmem => by
    obtain rfl := List.mem_singleton.mp hmem; exact ⟨hf, hl⟩
  | c₁ :: c₂ :: rest, ⟨hseam, hjoin, htail⟩, _, hf, hl, ch, hmem => by
    have hseam2 : c₂.fst.isSeam = true := by
      rw [hjoin, OctagonBoundaryPoint.isSeam_seamFlip]; exact hseam
    have ih := isOctagonSeamChain_endpoints htail (List.cons_ne_nil c₂ rest)
      (Or.inr hseam2) (by simpa [List.getLast_cons] using hl)
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨hf, Or.inr hseam⟩
    · exact ih ch hmem'

/-- Every `W : EssentialOctagonWalk a b c` has strictly positive length `W.length a b c`. -/
theorem EssentialOctagonWalk.length_pos {a b c : ℝ} (W : EssentialOctagonWalk a b c) :
    0 < W.length a b c := by
  obtain ⟨ch, hch, -⟩ := W.meetsA
  exact list_sum_pos_of_mem_pos (List.ne_nil_of_mem hch) fun x hx ↦ (W.valid x hx).2.2

/-- Every chord in an `EssentialOctagonWalk` avoids cuff `b±` (`sideTag < 6`). -/
theorem EssentialOctagonWalk.avoids_cuffB {a b c : ℝ} (W : EssentialOctagonWalk a b c) :
    ∀ ch ∈ W.chords, ch.fst.sideTag < 6 ∧ ch.snd.sideTag < 6 := by
  have hbound : ∀ p : OctagonBoundaryPoint,
      p.isCutCuff = true ∨ p.isSeam = true → p.sideTag < 6 := by
    intro p hp; cases p with
    | cuffA _ | cuffC _ => simp
    | seamAlpha pos _ | seamGamma pos _ => cases pos <;> simp
    | cuffB pos _ => cases pos <;> simp at hp
  have hres : ∀ ch ∈ W.chords,
      (ch.fst.isCutCuff = true ∨ ch.fst.isSeam = true) ∧
      (ch.snd.isCutCuff = true ∨ ch.snd.isSeam = true) := by
    rcases W.boundaryClosed with ⟨hne, hf, hl⟩ | ⟨hne, hs, heq⟩
    · exact isOctagonSeamChain_endpoints W.seamChain hne (Or.inl hf) (Or.inl hl)
    · have hf' : (W.chords.head hne).fst.isSeam = true := by
        rw [heq, OctagonBoundaryPoint.isSeam_seamFlip]; exact hs
      exact isOctagonSeamChain_endpoints W.seamChain hne (Or.inr hf') (Or.inr hs)
  intro ch hch
  exact ⟨hbound _ (hres ch hch).1, hbound _ (hres ch hch).2⟩

/-- Zero-teleportation metric lower bound across `seamFlip`: any nonempty seam-glued octagon
chain satisfies the folded hyperbolic triangle inequality in `ℍ` between its endpoints. -/
theorem dist_le_sum_length_of_isOctagonSeamChain (a b c : ℝ) {chords : List OctagonArcChord}
    (hchain : IsOctagonSeamChain chords) (hne : chords ≠ []) :
    dist (uhpFold (octagonPointToUHP a b c (chords.head hne).fst))
      (uhpFold (octagonPointToUHP a b c (chords.getLast hne).snd)) ≤
      (chords.map (·.length a b c)).sum := by
  match chords, hchain, hne with
  | [c₁], _, _ =>
    simpa [OctagonArcChord.length_def] using
      dist_uhpFold_le (octagonPointToUHP a b c c₁.fst) (octagonPointToUHP a b c c₁.snd)
  | c₁ :: c₂ :: rest, ⟨_, hjoin, htail⟩, _ =>
    have ih := dist_le_sum_length_of_isOctagonSeamChain a b c htail (List.cons_ne_nil c₂ rest)
    have h1 := dist_uhpFold_le (octagonPointToUHP a b c c₁.fst) (octagonPointToUHP a b c c₁.snd)
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil c₂ rest), List.map_cons,
      List.sum_cons, OctagonArcChord.length_def, hjoin,
      uhpFold_octagonPointToUHP_seamFlip] at ih ⊢
    linarith [dist_triangle (uhpFold (octagonPointToUHP a b c c₁.fst))
      (uhpFold (octagonPointToUHP a b c c₁.snd))
      (uhpFold (octagonPointToUHP a b c
        ((c₂ :: rest).getLast (List.cons_ne_nil c₂ rest)).snd))]

/-- Non-degenerate 2-chord seam-glued octagon chain across `α+ ↔ α-` on `O(a, b, c)` for all
`a, b, c > 0` with `0 < dist (uhpFold ...) (uhpFold ...) ≤ (chords.map (·.length a b c)).sum`. -/
theorem exists_two_chord_isOctagonSeamChain_pos_dist {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ chords : List OctagonArcChord, chords.length = 2 ∧ IsOctagonSeamChain chords ∧
      (∀ ch ∈ chords, ch.Valid a b c) ∧
      ∃ hne : chords ≠ [],
        0 < dist (uhpFold (octagonPointToUHP a b c (chords.head hne).fst))
          (uhpFold (octagonPointToUHP a b c (chords.getLast hne).snd)) ∧
        dist (uhpFold (octagonPointToUHP a b c (chords.head hne).fst))
          (uhpFold (octagonPointToUHP a b c (chords.getLast hne).snd)) ≤
          (chords.map (·.length a b c)).sum := by
  have hβ := pantsBeta_pos b ha hc
  have hd1 : 0 < dist (UpperHalfPlane.fermiCoord 0 0)
      (UpperHalfPlane.fermiCoord (pantsBeta a b c) c) :=
    dist_pos.mpr (fermiCoord_ne_of_fst_ne hβ.ne)
  have hd2 : 0 < dist (UpperHalfPlane.fermiCoord (pantsBeta a b c) (-c))
      (UpperHalfPlane.fermiCoord (pantsBeta a b c) 0) :=
    dist_pos.mpr (fermiCoord_ne_of_snd_ne (neg_ne_zero.mpr hc.ne'))
  let c₁ : OctagonArcChord := ⟨.cuffA 0, .seamAlpha true 0, by decide⟩
  let c₂ : OctagonArcChord := ⟨.seamAlpha false 0, .cuffC 0, by decide⟩
  refine ⟨[c₁, c₂], rfl, ⟨by decide, rfl, trivial⟩, fun ch hch ↦ ?_, List.cons_ne_nil _ _, ?_,
    dist_le_sum_length_of_isOctagonSeamChain a b c (chords := [c₁, c₂])
      ⟨by decide, rfl, trivial⟩ (List.cons_ne_nil _ _)⟩
  · rcases List.mem_cons.mp hch with rfl | hch
    · exact ⟨by simp [c₁, ha.le], by simp [c₁, (pantsAlpha_pos a hb hc).le], by
        simpa [OctagonArcChord.length_def, c₁] using hd1⟩
    · obtain rfl := List.mem_singleton.mp hch
      exact ⟨by simp [c₂, (pantsAlpha_pos a hb hc).le], by simp [c₂, hc.le], by
        simpa [OctagonArcChord.length_def, c₂] using hd2⟩
  · simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      c₁, c₂, octagonPointToUHP_cuffA, octagonPointToUHP_cuffC, uhpFold_fermiCoord, abs_zero,
      UpperHalfPlane.dist_fermiCoord_zero, zero_sub, abs_neg, abs_of_pos hβ]
    exact hβ

private lemma pantsAlpha_symm_antitone {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    pantsAlpha a b₂ a ≤ pantsAlpha a b₁ a := by
  have hb₂ := hb₁.trans_le hb
  rw [← abs_of_pos (pantsAlpha_pos a hb₂ ha), ← abs_of_pos (pantsAlpha_pos a hb₁ ha),
    ← Real.cosh_le_cosh, cosh_pantsAlpha a hb₂ ha, cosh_pantsAlpha a hb₁ ha]
  have hsa := Real.sinh_pos_iff.mpr ha
  have hsb₁ := Real.sinh_pos_iff.mpr hb₁; have hsb₂ := Real.sinh_pos_iff.mpr hb₂
  rw [div_le_div_iff₀ (mul_pos hsb₂ hsa) (mul_pos hsb₁ hsa)]
  have hsh := sub_nonneg.mpr (Real.sinh_le_sinh.mpr hb)
  have hsneg : Real.sinh (b₁ - b₂) ≤ 0 := Real.sinh_nonpos_iff.mpr (sub_nonpos.mpr hb)
  have hkey : (Real.cosh b₂ * Real.cosh a + Real.cosh a) * (Real.sinh b₁ * Real.sinh a) -
      (Real.cosh b₁ * Real.cosh a + Real.cosh a) * (Real.sinh b₂ * Real.sinh a) =
      Real.cosh a * Real.sinh a * Real.sinh (b₁ - b₂) -
        Real.cosh a * Real.sinh a * (Real.sinh b₂ - Real.sinh b₁) := by rw [Real.sinh_sub]; ring
  nlinarith [mul_pos (Real.cosh_pos a) hsa]

/-- Non-degenerate open (`¬ W.IsSeamClosed`) and seam-closed (`W.IsSeamClosed`) essential octagon
walks of strictly positive hyperbolic length on `O(a, b, a)` for all `a, b > 0`, satisfying cuff
shrinking domain invariance and seam-length monotonicity for every `0 < b' ≤ b`. -/
theorem exists_essentialOctagonWalk_open_and_seamClosed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ W : EssentialOctagonWalk a b a, ¬ W.IsSeamClosed ∧ 0 < W.length a b a ∧
      (∀ b', 0 < b' → b' ≤ b →
        pantsAlpha a b a ≤ pantsAlpha a b' a ∧ pantsGamma a b a ≤ pantsGamma a b' a ∧
        ∀ ch ∈ W.chords, ch.Valid a b' a)) ∧
    (∃ W : EssentialOctagonWalk a b a, W.IsSeamClosed ∧ 0 < W.length a b a ∧
      (∀ b', 0 < b' → b' ≤ b →
        pantsAlpha a b a ≤ pantsAlpha a b' a ∧ pantsGamma a b a ≤ pantsGamma a b' a ∧
        ∀ ch ∈ W.chords, ch.Valid a b' a)) := by
  have hmono : ∀ b', 0 < b' → b' ≤ b → pantsAlpha a b a ≤ pantsAlpha a b' a ∧
      pantsGamma a b a ≤ pantsGamma a b' a := fun b' hb' hle ↦
    ⟨pantsAlpha_symm_antitone ha hb' hle, by
      simpa only [pantsGamma_def, pantsAlpha_def, mul_comm, add_comm] using
        pantsAlpha_symm_antitone ha hb' hle⟩
  let o₁ : OctagonArcChord := ⟨.cuffA 0, .cuffC 0, by decide⟩
  let s₁ : OctagonArcChord := ⟨.seamGamma true 0, .seamAlpha true 0, by decide⟩
  let s₂ : OctagonArcChord := ⟨.seamAlpha false 0, .seamGamma false 0, by decide⟩
  have h_pos_ne : ∀ b', 0 < b' →
      dist (UpperHalfPlane.fermiCoord 0 0) (UpperHalfPlane.fermiCoord (pantsBeta a b' a) 0) > 0 :=
    fun b' hb' ↦ dist_pos.mpr (fermiCoord_ne_of_fst_ne (pantsBeta_pos b' ha ha).ne)
  have h_pos_ne' : ∀ b', 0 < b' →
      dist (UpperHalfPlane.fermiCoord 0 a) (UpperHalfPlane.fermiCoord (pantsBeta a b' a) a) > 0 :=
    fun b' hb' ↦ dist_pos.mpr (fermiCoord_ne_of_fst_ne (pantsBeta_pos b' ha ha).ne)
  have h_pos_ne'' : ∀ b', 0 < b' →
      dist (UpperHalfPlane.fermiCoord (pantsBeta a b' a) (-a))
        (UpperHalfPlane.fermiCoord 0 (-a)) > 0 :=
    fun b' hb' ↦ dist_pos.mpr (fermiCoord_ne_of_fst_ne (pantsBeta_pos b' ha ha).ne')
  have ho_v : ∀ {b'}, 0 < b' → ∀ ch ∈ [o₁], ch.Valid a b' a := fun hb' ch hch ↦ by
    obtain rfl := List.mem_singleton.mp hch
    exact ⟨by simp [o₁, ha.le], by simp [o₁, ha.le], by
      simpa [OctagonArcChord.length_def, o₁] using h_pos_ne _ hb'⟩
  have hs_v : ∀ {b'}, 0 < b' → ∀ ch ∈ [s₁, s₂], ch.Valid a b' a := fun {b'} hb' ch hch ↦ by
    rcases List.mem_cons.mp hch with rfl | hch
    · exact ⟨⟨le_rfl, (pantsGamma_pos a ha hb').le⟩, ⟨le_rfl, (pantsAlpha_pos a hb' ha).le⟩, by
        simpa [OctagonArcChord.length_def, s₁] using h_pos_ne' _ hb'⟩
    · obtain rfl := List.mem_singleton.mp hch
      exact ⟨⟨le_rfl, (pantsAlpha_pos a hb' ha).le⟩, ⟨le_rfl, (pantsGamma_pos a ha hb').le⟩, by
        simpa [OctagonArcChord.length_def, s₂] using h_pos_ne'' _ hb'⟩
  let Wopen : EssentialOctagonWalk a b a :=
    ⟨[o₁], trivial, ho_v hb, ⟨o₁, List.mem_cons_self, Or.inl rfl⟩,
      ⟨o₁, List.mem_cons_self, Or.inr rfl⟩, Or.inl ⟨by simp, rfl, rfl⟩⟩
  let Wclosed : EssentialOctagonWalk a b a :=
    ⟨[s₁, s₂], ⟨by decide, rfl, trivial⟩, hs_v hb,
      ⟨s₁, List.mem_cons_self, Or.inl rfl⟩,
      ⟨s₁, List.mem_cons_self, Or.inr rfl⟩,
      Or.inr ⟨List.cons_ne_nil _ _, rfl, rfl⟩⟩
  refine ⟨⟨Wopen, fun ⟨_, hseam, _⟩ ↦ by simp [Wopen, o₁] at hseam, Wopen.length_pos,
      fun b' hb' hle ↦ ⟨(hmono b' hb' hle).1, (hmono b' hb' hle).2, ho_v hb'⟩⟩,
    ⟨Wclosed, ⟨List.cons_ne_nil _ _, rfl, rfl⟩, Wclosed.length_pos,
      fun b' hb' hle ↦ ⟨(hmono b' hb' hle).1, (hmono b' hb' hle).2, hs_v hb'⟩⟩⟩

-- Anti-vacuity and non-degeneracy sanity checks (excluded corner chords, teleportation, and
-- peripheral loops).
example {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ¬ IsHexagonSeamGlued [⟨.sideA 0, .sideBeta 0, by simp⟩,
      ⟨.sideBeta (pantsBeta a b c), .sideAlpha 0, by simp⟩] := fun ⟨_, hEq, _⟩ ↦
  (pantsBeta_pos b ha hc).ne' (HexagonBoundaryPoint.sideBeta.inj hEq)

example (a b c : ℝ) :
    ¬ ∃ W : EssentialHexagonWalk a b c, W.chords =
      [⟨.sideBeta (pantsBeta a b c), .sideAlpha 0, by simp⟩,
       ⟨.sideAlpha 0, .sideBeta (pantsBeta a b c), by simp⟩] := by
  rintro ⟨W, hW⟩
  have hbc := W.boundaryClosed; rw [hW] at hbc
  rcases hbc with ⟨_, h0, _⟩ | ⟨_, _, _, _, _, ch, hch, htag⟩
  · simp at h0
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl <;> simp at htag

example {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ¬ IsOctagonSeamChain [⟨.cuffA 0, .seamAlpha true 0, by simp⟩,
      ⟨.seamAlpha false (pantsAlpha a b c), .cuffC 0, by simp⟩] := fun ⟨_, hEq, _⟩ ↦
  (pantsAlpha_pos a hb hc).ne' (OctagonBoundaryPoint.seamAlpha.inj hEq).2

example (a b c : ℝ) :
    ¬ ∃ W : EssentialOctagonWalk a b c, W.chords =
      [⟨.cuffC 0, .seamAlpha true 0, by simp⟩,
       ⟨.seamAlpha false 0, .cuffC 0, by simp⟩] := by
  rintro ⟨W, hW⟩
  rcases hW ▸ W.meetsA with ⟨ch, hch, htag⟩
  rcases by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hch with
    rfl | rfl <;> simp at htag

example (a b c : ℝ) :
    ¬ (⟨.sideA 0, .sideBeta 0, by simp⟩ : HexagonArcChord).Valid a b c ∧
    ¬ (⟨.cuffA a, .seamGamma true 0, by simp⟩ : OctagonArcChord).Valid a b c :=
  ⟨HexagonArcChord.not_valid_of_pointToUHP_eq
      (hexagonPointToUHP_sideA_zero_eq_sideBeta_zero a b c),
   OctagonArcChord.not_valid_of_pointToUHP_eq
      (octagonPointToUHP_cuffA_eq_seamGamma_zero a b c true)⟩

example :
    (∃ W : EssentialHexagonWalk 1 2 1, 0 < W.length 1 2 1 ∧ ∃ h : W.chords ≠ [],
      (W.chords.head h).fst.sideTag = 0 ∧ (W.chords.getLast h).snd.sideTag = 0) ∧
    (∃ W : EssentialHexagonWalk 1 2 1, 0 < W.length 1 2 1 ∧ Even W.chords.length ∧
      ∃ h : W.chords ≠ [], (W.chords.head h).fst = (W.chords.getLast h).snd ∧
        (W.chords.head h).fst.isSeam = true ∧
        (∃ ch ∈ W.chords, ch.fst.sideTag = 2 ∨ ch.snd.sideTag = 2) ∧
        (∃ ch ∈ W.chords, ch.fst.sideTag = 3 ∨ ch.snd.sideTag = 3)) :=
  let h := exists_essentialHexagonWalk_open_and_closed
    (a := (1 : ℝ)) (b := (2 : ℝ)) (c := (1 : ℝ)) zero_lt_one zero_lt_two zero_lt_one
  h

end PaperLib.WeilPetersson
