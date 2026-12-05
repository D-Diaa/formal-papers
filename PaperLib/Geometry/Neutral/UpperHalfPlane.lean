module

public import PaperLib.Geometry.Neutral.Dichotomy
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.InteriorAngle

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle

/-!
# The Poincaré Upper Half-Plane Model of Neutral and Hyperbolic Geometry

Axiomatic neutral and hyperbolic plane geometry on Mathlib's `UpperHalfPlane` (`ℍ`) in
`namespace BirkhoffGeometry`, constructed via an explicit isometric bijection to the planar
Lorentzian upper hyperboloid `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))` and bridged directly
to `TauCeti.UpperHalfPlane.geodesicLine` and conformal tangent angles
`UpperHalfPlane.interiorAngle`.

## Main declarations

- `BirkhoffGeometry.upperHalfPlaneToHyperboloid`,
  `BirkhoffGeometry.hyperboloidDist_upperHalfPlaneToHyperboloid`,
  `BirkhoffGeometry.comapDist_upperHalfPlaneToHyperboloid`: explicit isometric bijection between
  `UpperHalfPlane` and the planar Lorentzian hyperboloid.
- `BirkhoffGeometry.poincareVerticalLine`, `BirkhoffGeometry.poincareSemicircle`,
  `BirkhoffGeometry.poincarePlaneLines`, `BirkhoffGeometry.poincarePlaneLines_eq_comapLines`,
  `BirkhoffGeometry.poincarePlaneLines_eq_range_geodesicLine`: classical Poincaré lines (vertical
  half-lines and semicircles orthogonal to the real axis), identified both with pulled-back
  hyperboloid geodesics and with `PSL(2, ℝ)`-translates of the imaginary axis.
- `BirkhoffGeometry.poincareVerticalRuler`, `BirkhoffGeometry.poincareSemicircleRuler`,
  `BirkhoffGeometry.poincareVerticalParam`, `BirkhoffGeometry.poincareSemicircleParam`,
  `BirkhoffGeometry.isAmbientRulerFor_poincareVerticalRuler`,
  `BirkhoffGeometry.isAmbientRulerFor_poincareSemicircleRuler`,
  `BirkhoffGeometry.dist_eq_abs_log_div_of_re_eq`,
  `BirkhoffGeometry.dist_eq_abs_log_div_of_mem_poincareSemicircle`: explicit signed logarithmic
  rulers, unit-speed parametrizations, and closed-form logarithmic distance formulas.
- `BirkhoffGeometry.isHalfPlanePairFor_poincareVerticalLine`,
  `BirkhoffGeometry.isHalfPlanePairFor_poincareSemicircle`: explicit open half-plane pairs for
  vertical lines and orthogonal semicircles.
- `BirkhoffGeometry.poincarePlaneAngle`, `BirkhoffGeometry.cosh_dist_eq_law_of_cosines`,
  `BirkhoffGeometry.poincarePlaneAngle_eq_hyperboloidPlaneAngle`,
  `BirkhoffGeometry.isNeutralGeometry_poincarePlane`,
  `BirkhoffGeometry.not_satisfiesPlayfair_poincarePlane`,
  `BirkhoffGeometry.isHyperbolicNeutralGeometry_poincarePlane`: conformal tangent angles, the
  hyperbolic first law of cosines on `UpperHalfPlane`, agreement with hyperboloid angles, and
  verification that the Poincaré upper half-plane is a hyperbolic neutral geometry.
-/

@[expose] public section

open TauCeti TauCeti.Hyperboloid
open scoped MatrixGroups UpperHalfPlane

namespace BirkhoffGeometry

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "H₂" => TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))

/-! ### Explicit isometric bijection to the Lorentzian hyperboloid -/

section HyperboloidEquiv

/-- Explicit isometric bijection between the Poincaré upper half-plane `UpperHalfPlane` and the
planar Lorentzian upper hyperboloid `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def upperHalfPlaneToHyperboloid :
    UpperHalfPlane ≃ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) where
  toFun z :=
    ⟨((z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im),
      WithLp.toLp 2 ![z.re / z.im, (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)]),
      pair_mem_hyperboloid_plane (by positivity) (by
        have him : z.im ≠ 0 := z.im_pos.ne'; field_simp; ring)⟩
  invFun p :=
    UpperHalfPlane.mk
      ⟨(p : ℝ × E₂).2 0 / ((p : ℝ × E₂).1 - (p : ℝ × E₂).2 1),
       1 / ((p : ℝ × E₂).1 - (p : ℝ × E₂).2 1)⟩
      (one_div_pos.mpr <| by
        have h := lorentzForm_self_eq_neg_one p; rw [lorentzForm_plane] at h
        have habs : |(p : ℝ × E₂).2 1| < (p : ℝ × E₂).1 := by
          rw [← abs_of_pos (time_pos p)]
          exact sq_lt_sq.mp (by nlinarith [sq_nonneg ((p : ℝ × E₂).2 0)])
        linarith [le_abs_self ((p : ℝ × E₂).2 1)])
  left_inv z := by
    have him : z.im ≠ 0 := z.im_pos.ne'
    apply UpperHalfPlane.ext_re_im <;>
      (simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, Matrix.cons_val_zero,
        Matrix.cons_val_one]; field_simp; ring)
  right_inv p := by
    have hsq : (p : ℝ × E₂).2 0 ^ 2 + (p : ℝ × E₂).2 1 ^ 2 - (p : ℝ × E₂).1 ^ 2 = -1 := by
      have h := lorentzForm_self_eq_neg_one p; rw [lorentzForm_plane] at h; linear_combination h
    have hd : (p : ℝ × E₂).1 - (p : ℝ × E₂).2 1 ≠ 0 := by
      have habs : |(p : ℝ × E₂).2 1| < (p : ℝ × E₂).1 := by
        rw [← abs_of_pos (time_pos p)]
        exact sq_lt_sq.mp (by nlinarith [sq_nonneg ((p : ℝ × E₂).2 0)])
      linarith [le_abs_self ((p : ℝ × E₂).2 1)]
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]
      field_simp; linear_combination hsq
    · ext i; fin_cases i <;>
        simp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
      · field_simp
      · field_simp; linear_combination hsq

/-- Definitional coordinate formula for `BirkhoffGeometry.upperHalfPlaneToHyperboloid`. -/
lemma upperHalfPlaneToHyperboloid_def (z : UpperHalfPlane) :
    (upperHalfPlaneToHyperboloid z : ℝ × E₂) =
      ((z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im),
        WithLp.toLp 2 ![z.re / z.im, (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)]) := rfl

@[simp, grind =] theorem upperHalfPlaneToHyperboloid_fst (z : UpperHalfPlane) :
    (upperHalfPlaneToHyperboloid z : ℝ × E₂).1 = (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) := rfl

@[simp, grind =] theorem upperHalfPlaneToHyperboloid_snd_zero (z : UpperHalfPlane) :
    (upperHalfPlaneToHyperboloid z : ℝ × E₂).2 0 = z.re / z.im := rfl

@[simp, grind =] theorem upperHalfPlaneToHyperboloid_snd_one (z : UpperHalfPlane) :
    (upperHalfPlaneToHyperboloid z : ℝ × E₂).2 1 = (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im) := rfl

@[simp, grind =] theorem upperHalfPlaneToHyperboloid_symm_re (p : H₂) :
    (upperHalfPlaneToHyperboloid.symm p).re =
      (p : ℝ × E₂).2 0 / ((p : ℝ × E₂).1 - (p : ℝ × E₂).2 1) := rfl

@[simp, grind =] theorem upperHalfPlaneToHyperboloid_symm_im (p : H₂) :
    (upperHalfPlaneToHyperboloid.symm p).im = 1 / ((p : ℝ × E₂).1 - (p : ℝ × E₂).2 1) := rfl

/-- `BirkhoffGeometry.upperHalfPlaneToHyperboloid` is an isometry from the Poincaré metric `dist`
on `UpperHalfPlane` to `TauCeti.Hyperboloid.hyperboloidDist`. -/
theorem hyperboloidDist_upperHalfPlaneToHyperboloid (z w : UpperHalfPlane) :
    TauCeti.Hyperboloid.hyperboloidDist
      (upperHalfPlaneToHyperboloid z) (upperHalfPlaneToHyperboloid w) = dist z w := by
  apply Real.cosh_injOn (hyperboloidDist_nonneg _ _) dist_nonneg
  rw [cosh_hyperboloidDist, lorentzForm_plane, upperHalfPlaneToHyperboloid_fst,
    upperHalfPlaneToHyperboloid_fst, upperHalfPlaneToHyperboloid_snd_zero,
    upperHalfPlaneToHyperboloid_snd_zero, upperHalfPlaneToHyperboloid_snd_one,
    upperHalfPlaneToHyperboloid_snd_one, UpperHalfPlane.cosh_dist']
  have hz : z.im ≠ 0 := z.im_pos.ne'; have hw : w.im ≠ 0 := w.im_pos.ne'
  field_simp; ring

/-- The pullback of `TauCeti.Hyperboloid.hyperboloidDist` along
`BirkhoffGeometry.upperHalfPlaneToHyperboloid` equals the Poincaré distance `dist`. -/
theorem comapDist_upperHalfPlaneToHyperboloid :
    comapDist upperHalfPlaneToHyperboloid TauCeti.Hyperboloid.hyperboloidDist = dist := by
  ext z w; exact hyperboloidDist_upperHalfPlaneToHyperboloid z w

end HyperboloidEquiv

/-! ### Classical Poincaré lines and geodesics -/

section PoincareLines

/-- The vertical Poincaré line $\{z \in \mathbb{H} : \mathrm{Re}(z) = p\}$ at $p \in \mathbb{R}$. -/
def poincareVerticalLine (p : ℝ) : Set UpperHalfPlane := {z | z.re = p}

/-- Definitional unfolding of `BirkhoffGeometry.poincareVerticalLine`. -/
lemma poincareVerticalLine_def (p : ℝ) : poincareVerticalLine p = {z | z.re = p} := rfl

@[simp, grind =] theorem mem_poincareVerticalLine_iff {p : ℝ} {z : UpperHalfPlane} :
    z ∈ poincareVerticalLine p ↔ z.re = p := Iff.rfl

/-- Distinct vertical abscissae define distinct Poincaré vertical lines. -/
theorem poincareVerticalLine_inj {p q : ℝ}
    (h : poincareVerticalLine p = poincareVerticalLine q) : p = q := by
  have hz : UpperHalfPlane.mk ⟨p, 1⟩ one_pos ∈ poincareVerticalLine q :=
    h ▸ (mem_poincareVerticalLine_iff.mpr rfl)
  exact mem_poincareVerticalLine_iff.mp hz

/-- The Poincaré semicircle $\{z \in \mathbb{H} : (\mathrm{Re}(z) - c)^2 + \mathrm{Im}(z)^2 = r^2\}$
centered at $(c, 0)$ with radius $r$. -/
def poincareSemicircle (c r : ℝ) : Set UpperHalfPlane :=
  {z | (z.re - c) ^ 2 + z.im ^ 2 = r ^ 2}

/-- Definitional unfolding of `BirkhoffGeometry.poincareSemicircle`. -/
lemma poincareSemicircle_def (c r : ℝ) :
    poincareSemicircle c r = {z | (z.re - c) ^ 2 + z.im ^ 2 = r ^ 2} := rfl

@[simp, grind =] theorem mem_poincareSemicircle_iff {c r : ℝ} {z : UpperHalfPlane} :
    z ∈ poincareSemicircle c r ↔ (z.re - c) ^ 2 + z.im ^ 2 = r ^ 2 := Iff.rfl

/-- Two Poincaré semicircles with positive radii coincide if and only if they have the same real
center and radius. -/
theorem poincareSemicircle_eq_iff {c₁ c₂ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    poincareSemicircle c₁ r₁ = poincareSemicircle c₂ r₂ ↔ c₁ = c₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hr⟩ ↦ by rw [hc, hr]⟩
  have h1 : UpperHalfPlane.mk ⟨c₁ + 3 / 5 * r₁, 4 / 5 * r₁⟩ (by positivity) ∈
      poincareSemicircle c₂ r₂ := by
    rw [← h, mem_poincareSemicircle_iff, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]; ring
  have h2 : UpperHalfPlane.mk ⟨c₁ - 3 / 5 * r₁, 4 / 5 * r₁⟩ (by positivity) ∈
      poincareSemicircle c₂ r₂ := by
    rw [← h, mem_poincareSemicircle_iff, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]; ring
  rw [mem_poincareSemicircle_iff, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im] at h1 h2
  have hc : c₁ = c₂ := by
    have hsub : c₁ - c₂ = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 - h2 : 12 / 5 * r₁ * (c₁ - c₂) = 0)).resolve_left
        (by positivity)
    linarith
  have h0 : UpperHalfPlane.mk ⟨c₁, r₁⟩ hr₁ ∈ poincareSemicircle c₂ r₂ := by
    rw [← h, mem_poincareSemicircle_iff, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]; ring
  rw [mem_poincareSemicircle_iff, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, hc] at h0
  exact ⟨hc, (sq_eq_sq₀ hr₁.le hr₂.le).mp (by linarith)⟩

/-- No Poincaré vertical line coincides with any Poincaré semicircle. -/
theorem poincareVerticalLine_ne_poincareSemicircle (p c r : ℝ) :
    poincareVerticalLine p ≠ poincareSemicircle c r := by
  intro h
  have hz : UpperHalfPlane.mk ⟨p, |r| + 1⟩ (by positivity) ∈ poincareSemicircle c r :=
    h ▸ mem_poincareVerticalLine_iff.mpr rfl
  rw [mem_poincareSemicircle_iff, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im] at hz
  have hsq : r ^ 2 < (|r| + 1) ^ 2 := by rw [← sq_abs r]; nlinarith [abs_nonneg r]
  nlinarith [sq_nonneg (p - c)]

/-- The classical Poincaré line family on `UpperHalfPlane`, consisting of all vertical lines and all
semicircles of positive radius orthogonal to the real axis. -/
def poincarePlaneLines : Set (Set UpperHalfPlane) :=
  {l | (∃ p : ℝ, l = poincareVerticalLine p) ∨ ∃ c r : ℝ, 0 < r ∧ l = poincareSemicircle c r}

/-- Definitional unfolding of `BirkhoffGeometry.poincarePlaneLines`. -/
lemma poincarePlaneLines_def : poincarePlaneLines =
    {l | (∃ p : ℝ, l = poincareVerticalLine p) ∨ ∃ c r : ℝ, 0 < r ∧ l = poincareSemicircle c r} :=
  rfl

@[simp, grind =] theorem mem_poincarePlaneLines_iff {l : Set UpperHalfPlane} :
    l ∈ poincarePlaneLines ↔
      (∃ p : ℝ, l = poincareVerticalLine p) ∨ ∃ c r : ℝ, 0 < r ∧ l = poincareSemicircle c r :=
  Iff.rfl

private lemma lorentzForm_upperHalfPlaneToHyperboloid (z : UpperHalfPlane) (n : ℝ × E₂) :
    lorentzForm (upperHalfPlaneToHyperboloid z : ℝ × E₂) n =
      ((n.2 1 - n.1) * (z.re ^ 2 + z.im ^ 2) + 2 * n.2 0 * z.re - (n.2 1 + n.1)) /
        (2 * z.im) := by
  rw [lorentzForm_plane, upperHalfPlaneToHyperboloid_fst, upperHalfPlaneToHyperboloid_snd_zero,
    upperHalfPlaneToHyperboloid_snd_one]
  have him : z.im ≠ 0 := z.im_pos.ne'; field_simp; ring

private noncomputable def verticalNormal (p : ℝ) : ℝ × E₂ := (p, WithLp.toLp 2 ![1, p])

private lemma isSpacelikeUnit_verticalNormal (p : ℝ) : IsSpacelikeUnit (verticalNormal p) := by
  rw [isSpacelikeUnit_iff, lorentzForm_plane]
  simp only [verticalNormal, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma lorentzForm_verticalNormal (z : UpperHalfPlane) (p : ℝ) :
    lorentzForm (upperHalfPlaneToHyperboloid z : ℝ × E₂) (verticalNormal p) =
      (z.re - p) / z.im := by
  rw [lorentzForm_upperHalfPlaneToHyperboloid]
  simp only [verticalNormal, Matrix.cons_val_zero, Matrix.cons_val_one]
  have him : z.im ≠ 0 := z.im_pos.ne'; field_simp; ring

private noncomputable def semicircleNormal (c r : ℝ) : ℝ × E₂ :=
  ((r ^ 2 - c ^ 2 - 1) / (2 * r), WithLp.toLp 2 ![-c / r, (r ^ 2 - c ^ 2 + 1) / (2 * r)])

private lemma isSpacelikeUnit_semicircleNormal (c : ℝ) {r : ℝ} (hr : 0 < r) :
    IsSpacelikeUnit (semicircleNormal c r) := by
  rw [isSpacelikeUnit_iff, lorentzForm_plane]
  simp only [semicircleNormal, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hr0 : r ≠ 0 := hr.ne'; field_simp; ring

private lemma lorentzForm_semicircleNormal (z : UpperHalfPlane) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    lorentzForm (upperHalfPlaneToHyperboloid z : ℝ × E₂) (semicircleNormal c r) =
      ((z.re - c) ^ 2 + z.im ^ 2 - r ^ 2) / (2 * r * z.im) := by
  rw [lorentzForm_upperHalfPlaneToHyperboloid]
  simp only [semicircleNormal, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hr0 : r ≠ 0 := hr.ne'; have him : z.im ≠ 0 := z.im_pos.ne'; field_simp; ring

/-- The classical Poincaré line family `BirkhoffGeometry.poincarePlaneLines` coincides with the
pullback of `BirkhoffGeometry.hyperboloidPlaneLines` along
`BirkhoffGeometry.upperHalfPlaneToHyperboloid`. -/
theorem poincarePlaneLines_eq_comapLines :
    poincarePlaneLines = comapLines upperHalfPlaneToHyperboloid hyperboloidPlaneLines := by
  ext l
  rw [mem_poincarePlaneLines_iff, mem_comapLines_iff, mem_hyperboloidPlaneLines_iff]
  refine ⟨fun hl ↦ ?_, fun ⟨n, hn, hpre⟩ ↦ ?_⟩
  · rcases hl with ⟨p, rfl⟩ | ⟨c, r, hr, rfl⟩
    · refine ⟨verticalNormal p, isSpacelikeUnit_verticalNormal p, Set.ext fun q ↦ ?_⟩
      obtain ⟨z, rfl⟩ := upperHalfPlaneToHyperboloid.surjective q
      rw [Set.mem_preimage, Equiv.symm_apply_apply, mem_poincareVerticalLine_iff,
        mem_hyperboloidGeodesic, lorentzForm_verticalNormal, div_eq_zero_iff, sub_eq_zero]
      simp [z.im_pos.ne']
    · refine ⟨semicircleNormal c r, isSpacelikeUnit_semicircleNormal c hr, Set.ext fun q ↦ ?_⟩
      obtain ⟨z, rfl⟩ := upperHalfPlaneToHyperboloid.surjective q
      rw [Set.mem_preimage, Equiv.symm_apply_apply, mem_poincareSemicircle_iff,
        mem_hyperboloidGeodesic, lorentzForm_semicircleNormal z c hr, div_eq_zero_iff, sub_eq_zero]
      have hden : 2 * r * z.im ≠ 0 := by positivity
      simp [hden]
  · have hunit : n.2 0 ^ 2 + n.2 1 ^ 2 - n.1 ^ 2 = 1 := by
      have h := isSpacelikeUnit_iff.mp hn; rw [lorentzForm_plane] at h; linear_combination h
    have hmem_iff (z : UpperHalfPlane) :
        z ∈ l ↔ (n.2 1 - n.1) * (z.re ^ 2 + z.im ^ 2) + 2 * n.2 0 * z.re - (n.2 1 + n.1) = 0 := by
      have hq := Set.ext_iff.mp hpre (upperHalfPlaneToHyperboloid z)
      rw [Set.mem_preimage, Equiv.symm_apply_apply, mem_hyperboloidGeodesic,
        lorentzForm_upperHalfPlaneToHyperboloid, div_eq_zero_iff] at hq
      have hden : 2 * z.im ≠ 0 := by positivity
      simpa [hden] using hq
    by_cases hd : n.2 1 - n.1 = 0
    · have h1 : n.2 1 = n.1 := sub_eq_zero.mp hd
      have hu0 : n.2 0 ≠ 0 := fun h0 ↦ by rw [h0, h1] at hunit; norm_num at hunit
      refine Or.inl ⟨n.1 / n.2 0, Set.ext fun z ↦ ?_⟩
      rw [hmem_iff z, mem_poincareVerticalLine_iff, hd, zero_mul, zero_add, h1]
      exact ⟨fun h ↦ by field_simp [hu0]; linarith, fun h ↦ by rw [h]; field_simp [hu0]; ring⟩
    · set d : ℝ := n.2 1 - n.1; set c : ℝ := -n.2 0 / d; set r : ℝ := 1 / |d|
      refine Or.inr ⟨c, r, one_div_pos.mpr (abs_pos.mpr hd), Set.ext fun z ↦ ?_⟩
      rw [hmem_iff z, mem_poincareSemicircle_iff]
      have hkey :
          d * ((z.re - c) ^ 2 + z.im ^ 2 - r ^ 2) =
            d * (z.re ^ 2 + z.im ^ 2) + 2 * n.2 0 * z.re - (n.2 1 + n.1) := by
        have hr2 : r ^ 2 = 1 / d ^ 2 := by dsimp only [r]; rw [div_pow, one_pow, sq_abs]
        rw [hr2]; dsimp only [c]; field_simp [hd]; linear_combination hunit
      rw [← hkey, mul_eq_zero_iff_left hd, sub_eq_zero]

/-- The classical Poincaré line family `BirkhoffGeometry.poincarePlaneLines` coincides with the
family of ranges of all `PSL(2, ℝ)`-geodesics `TauCeti.UpperHalfPlane.geodesicLine`. -/
theorem poincarePlaneLines_eq_range_geodesicLine :
    poincarePlaneLines =
      {l | ∃ g : PSL(2, ℝ), l = Set.range (TauCeti.UpperHalfPlane.geodesicLine g)} := by
  have hvert (A : UpperHalfPlane) :
      Set.range (TauCeti.UpperHalfPlane.geodesicLine (UpperHalfPlane.toPoint A)) =
        poincareVerticalLine A.re := by
    ext z
    rw [TauCeti.UpperHalfPlane.mem_range_geodesicLine_iff,
      UpperHalfPlane.re_toPoint_inv_smul, div_eq_zero_iff, sub_eq_zero,
      mem_poincareVerticalLine_iff]
    simp [A.im_pos.ne']
  have hnormSq (z : UpperHalfPlane) (c : ℝ) :
      Complex.normSq ((z : ℂ) - c) = (z.re - c) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  ext l; rw [mem_poincarePlaneLines_iff, Set.mem_ofPred_eq]
  refine ⟨fun hl ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rcases hl with ⟨p, rfl⟩ | ⟨c, r, hr, rfl⟩
    · exact ⟨UpperHalfPlane.toPoint (UpperHalfPlane.mk ⟨p, 1⟩ one_pos),
        (hvert (UpperHalfPlane.mk ⟨p, 1⟩ one_pos)).symm⟩
    · let P : UpperHalfPlane := UpperHalfPlane.mk ⟨c, r⟩ hr
      let Q : UpperHalfPlane := UpperHalfPlane.mk ⟨c + 3 / 5 * r, 4 / 5 * r⟩ (by positivity)
      have hPQ : P.re ≠ Q.re := by simp only [P, Q, UpperHalfPlane.mk_re]; linarith
      have hPc : Complex.normSq ((P : ℂ) - c) = r ^ 2 := by
        rw [hnormSq]; simp only [P, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]; ring
      have hQc : Complex.normSq ((Q : ℂ) - c) = r ^ 2 := by
        rw [hnormSq]; simp only [Q, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]; ring
      have hcc : UpperHalfPlane.circleCenter P Q = c :=
        UpperHalfPlane.circleCenter_eq_of_normSq_eq hPQ (hPc.trans hQc.symm)
      refine ⟨TauCeti.UpperHalfPlane.geodesicBetween P Q, Set.ext fun z ↦ ?_⟩
      rw [TauCeti.UpperHalfPlane.mem_range_geodesicLine_geodesicBetween_iff_of_re_ne hPQ, hcc,
        hPc, hnormSq, mem_poincareSemicircle_iff]
  · subst hg
    let P := TauCeti.UpperHalfPlane.geodesicLine g 0
    let Q := TauCeti.UpperHalfPlane.geodesicLine g 1
    have hPQ : P ≠ Q := (TauCeti.UpperHalfPlane.geodesicLine_injective g).ne zero_ne_one
    have hrange :
        Set.range (TauCeti.UpperHalfPlane.geodesicLine g) =
          Set.range (TauCeti.UpperHalfPlane.geodesicLine
            (TauCeti.UpperHalfPlane.geodesicBetween P Q)) :=
      (TauCeti.UpperHalfPlane.range_geodesicLine_geodesicBetween_of_mem ⟨0, rfl⟩ ⟨1, rfl⟩ hPQ).symm
    by_cases hre : P.re = Q.re
    · refine Or.inl ⟨P.re, ?_⟩
      rcases lt_trichotomy P.im Q.im with hlt | heq | hgt
      · rw [hrange, TauCeti.UpperHalfPlane.geodesicBetween_eq_toPoint_of_re_eq hre hlt, hvert]
      · exact absurd (UpperHalfPlane.ext_re_im hre heq) hPQ
      · rw [hrange, ← TauCeti.UpperHalfPlane.range_geodesicLine_geodesicBetween_swap,
          TauCeti.UpperHalfPlane.geodesicBetween_eq_toPoint_of_re_eq hre.symm hgt, hvert, hre]
    · set c : ℝ := UpperHalfPlane.circleCenter P Q
      have hpos : 0 < Complex.normSq ((P : ℂ) - c) := by
        rw [hnormSq]; nlinarith [sq_nonneg (P.re - c), sq_pos_of_pos P.im_pos]
      refine Or.inr ⟨c, Real.sqrt (Complex.normSq ((P : ℂ) - c)), Real.sqrt_pos.mpr hpos,
        Set.ext fun z ↦ ?_⟩
      rw [hrange, TauCeti.UpperHalfPlane.mem_range_geodesicLine_geodesicBetween_iff_of_re_ne hre,
        hnormSq, mem_poincareSemicircle_iff, Real.sq_sqrt hpos.le]

end PoincareLines

/-! ### Classical logarithmic rulers and closed-form distance formulas -/

section LogarithmicRulers

/-- Ambient signed logarithmic ruler $z \mapsto \log(\mathrm{Im}(z))$ for vertical Poincaré
lines. -/
noncomputable def poincareVerticalRuler (z : UpperHalfPlane) : ℝ := Real.log z.im

/-- Definitional unfolding of `BirkhoffGeometry.poincareVerticalRuler`. -/
lemma poincareVerticalRuler_def :
    poincareVerticalRuler = fun z : UpperHalfPlane ↦ Real.log z.im := rfl

@[simp, grind =] theorem poincareVerticalRuler_apply (z : UpperHalfPlane) :
    poincareVerticalRuler z = Real.log z.im := rfl

/-- Ambient signed logarithmic ruler $z \mapsto \log((\mathrm{Re}(z) - c + r) / \mathrm{Im}(z))$
for the Poincaré semicircle of center $c$ and radius $r$. -/
noncomputable def poincareSemicircleRuler (c r : ℝ) (z : UpperHalfPlane) : ℝ :=
  Real.log ((z.re - c + r) / z.im)

/-- Definitional unfolding of `BirkhoffGeometry.poincareSemicircleRuler`. -/
lemma poincareSemicircleRuler_def (c r : ℝ) :
    poincareSemicircleRuler c r = fun z : UpperHalfPlane ↦ Real.log ((z.re - c + r) / z.im) := rfl

@[simp, grind =] theorem poincareSemicircleRuler_apply (c r : ℝ) (z : UpperHalfPlane) :
    poincareSemicircleRuler c r z = Real.log ((z.re - c + r) / z.im) := rfl

/-- Unit-speed upward parametrization $t \mapsto p + i e^t$ of
`BirkhoffGeometry.poincareVerticalLine`. -/
noncomputable def poincareVerticalParam (p t : ℝ) : UpperHalfPlane :=
  UpperHalfPlane.mk ⟨p, Real.exp t⟩ (Real.exp_pos t)

/-- Definitional unfolding of `BirkhoffGeometry.poincareVerticalParam`. -/
lemma poincareVerticalParam_def (p t : ℝ) :
    poincareVerticalParam p t = UpperHalfPlane.mk ⟨p, Real.exp t⟩ (Real.exp_pos t) := rfl

@[simp, grind =] theorem poincareVerticalParam_re (p t : ℝ) :
    (poincareVerticalParam p t).re = p := rfl

@[simp, grind =] theorem poincareVerticalParam_im (p t : ℝ) :
    (poincareVerticalParam p t).im = Real.exp t := rfl

/-- Unit-speed parametrization $t \mapsto (c + r \tanh t) + i (r / \cosh t)$ of
`BirkhoffGeometry.poincareSemicircle`. -/
noncomputable def poincareSemicircleParam (c : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) : UpperHalfPlane :=
  UpperHalfPlane.mk ⟨c + r * Real.tanh t, r / Real.cosh t⟩ (div_pos hr (Real.cosh_pos t))

/-- Definitional unfolding of `BirkhoffGeometry.poincareSemicircleParam`. -/
lemma poincareSemicircleParam_def (c : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    poincareSemicircleParam c hr t =
      UpperHalfPlane.mk ⟨c + r * Real.tanh t, r / Real.cosh t⟩ (div_pos hr (Real.cosh_pos t)) :=
  rfl

@[simp, grind =] theorem poincareSemicircleParam_re (c : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (poincareSemicircleParam c hr t).re = c + r * Real.tanh t := rfl

@[simp, grind =] theorem poincareSemicircleParam_im (c : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (poincareSemicircleParam c hr t).im = r / Real.cosh t := rfl

/-- `BirkhoffGeometry.poincareVerticalRuler` is an ambient coordinate ruler on every vertical
Poincaré line `poincareVerticalLine p`. -/
theorem isAmbientRulerFor_poincareVerticalRuler (p : ℝ) :
    IsAmbientRulerFor dist (poincareVerticalLine p) poincareVerticalRuler := by
  rw [isAmbientRulerFor_iff]
  refine ⟨⟨fun _ _ ↦ trivial, fun z hz w hw hlog ↦ ?_, fun t _ ↦ ?_⟩, fun z hz w hw ↦ ?_⟩
  · exact UpperHalfPlane.ext_re_im
      ((mem_poincareVerticalLine_iff.mp hz).trans (mem_poincareVerticalLine_iff.mp hw).symm)
      (Real.log_injOn_pos (Set.mem_Ioi.mpr z.im_pos) (Set.mem_Ioi.mpr w.im_pos) hlog)
  · exact ⟨poincareVerticalParam p t, mem_poincareVerticalLine_iff.mpr rfl, by
      rw [poincareVerticalRuler_apply, poincareVerticalParam_im, Real.log_exp]⟩
  · have hre : z.re = w.re :=
      (mem_poincareVerticalLine_iff.mp hz).trans (mem_poincareVerticalLine_iff.mp hw).symm
    rw [UpperHalfPlane.dist_of_re_eq hre, Real.dist_eq, poincareVerticalRuler_apply,
      poincareVerticalRuler_apply]

private lemma re_sub_add_pos_of_mem_poincareSemicircle {c r : ℝ} (hr : 0 < r)
    {z : UpperHalfPlane} (hz : z ∈ poincareSemicircle c r) : 0 < z.re - c + r := by
  have hsq : (z.re - c) ^ 2 < r ^ 2 := by
    have h := mem_poincareSemicircle_iff.mp hz; nlinarith [sq_pos_of_pos z.im_pos]
  have habs : |z.re - c| < r := by rw [← abs_of_pos hr]; exact sq_lt_sq.mp hsq
  linarith [(abs_lt.mp habs).1]

private lemma poincareSemicircleParam_mem (c : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    poincareSemicircleParam c hr t ∈ poincareSemicircle c r := by
  rw [mem_poincareSemicircle_iff, poincareSemicircleParam_re, poincareSemicircleParam_im,
    add_sub_cancel_left, Real.tanh_eq_sinh_div_cosh]
  have hch : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp; linear_combination -Real.cosh_sq_sub_sinh_sq t

private lemma poincareSemicircleRuler_param (c : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    poincareSemicircleRuler c r (poincareSemicircleParam c hr t) = t := by
  rw [poincareSemicircleRuler_apply, poincareSemicircleParam_re, poincareSemicircleParam_im,
    add_sub_cancel_left, Real.tanh_eq_sinh_div_cosh]
  have hch : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'; have hr0 : r ≠ 0 := hr.ne'
  have hquot : (r * (Real.sinh t / Real.cosh t) + r) / (r / Real.cosh t) = Real.exp t := by
    rw [← Real.sinh_add_cosh]; field_simp
  rw [hquot, Real.log_exp]

private lemma poincareSemicircleParam_ruler (c : ℝ) {r : ℝ} (hr : 0 < r)
    {z : UpperHalfPlane} (hz : z ∈ poincareSemicircle c r) :
    poincareSemicircleParam c hr (poincareSemicircleRuler c r z) = z := by
  have hnum : 0 < z.re - c + r := re_sub_add_pos_of_mem_poincareSemicircle hr hz
  have hu : 0 < (z.re - c + r) / z.im := div_pos hnum z.im_pos
  have hmem := mem_poincareSemicircle_iff.mp hz
  have hinv : ((z.re - c + r) / z.im)⁻¹ = (r - (z.re - c)) / z.im := by
    have him : z.im ≠ 0 := z.im_pos.ne'; have hnum0 : z.re - c + r ≠ 0 := hnum.ne'
    field_simp; linear_combination hmem
  have hexp : Real.exp (poincareSemicircleRuler c r z) = (z.re - c + r) / z.im := by
    rw [poincareSemicircleRuler_apply, Real.exp_log hu]
  have hexp_neg : Real.exp (-poincareSemicircleRuler c r z) = (r - (z.re - c)) / z.im := by
    rw [Real.exp_neg, hexp, hinv]
  have hcosh : Real.cosh (poincareSemicircleRuler c r z) = r / z.im := by
    rw [Real.cosh_eq, hexp, hexp_neg]; ring
  have hsinh : Real.sinh (poincareSemicircleRuler c r z) = (z.re - c) / z.im := by
    rw [Real.sinh_eq, hexp, hexp_neg]; ring
  have hr0 : r ≠ 0 := hr.ne'; have him : z.im ≠ 0 := z.im_pos.ne'
  apply UpperHalfPlane.ext_re_im
  · rw [poincareSemicircleParam_re, Real.tanh_eq_sinh_div_cosh, hsinh, hcosh]; field_simp; ring
  · rw [poincareSemicircleParam_im, hcosh]; field_simp

private lemma dist_poincareSemicircleParam (c : ℝ) {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    dist (poincareSemicircleParam c hr s) (poincareSemicircleParam c hr t) = |s - t| := by
  apply Real.cosh_injOn dist_nonneg (abs_nonneg _)
  rw [UpperHalfPlane.cosh_dist', poincareSemicircleParam_re, poincareSemicircleParam_re,
    poincareSemicircleParam_im, poincareSemicircleParam_im, Real.cosh_abs, Real.cosh_sub,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hr0 : r ≠ 0 := hr.ne'
  have hchs : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have hcht : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp
  linear_combination
    -(r ^ 2 * Real.cosh t ^ 2 * Real.cosh_sq_sub_sinh_sq s +
      r ^ 2 * Real.cosh s ^ 2 * Real.cosh_sq_sub_sinh_sq t)

/-- `BirkhoffGeometry.poincareSemicircleRuler c r` is an ambient coordinate ruler on every
Poincaré semicircle `poincareSemicircle c r` with $r > 0$. -/
theorem isAmbientRulerFor_poincareSemicircleRuler (c : ℝ) {r : ℝ} (hr : 0 < r) :
    IsAmbientRulerFor dist (poincareSemicircle c r) (poincareSemicircleRuler c r) := by
  rw [isAmbientRulerFor_iff]
  refine ⟨⟨fun _ _ ↦ trivial, fun z hz w hw hlog ↦ ?_, fun t _ ↦ ?_⟩, fun z hz w hw ↦ ?_⟩
  · rw [← poincareSemicircleParam_ruler c hr hz, ← poincareSemicircleParam_ruler c hr hw, hlog]
  · exact ⟨poincareSemicircleParam c hr t, poincareSemicircleParam_mem c hr t,
      poincareSemicircleRuler_param c hr t⟩
  · conv_rhs =>
      rw [← poincareSemicircleParam_ruler c hr hz, ← poincareSemicircleParam_ruler c hr hw]
    exact (dist_poincareSemicircleParam c hr _ _).symm

/-- Closed-form logarithmic distance formula along any vertical Poincaré line. -/
theorem dist_eq_abs_log_div_of_re_eq {z w : UpperHalfPlane} (h : z.re = w.re) :
    dist z w = |Real.log (w.im / z.im)| := by
  rw [UpperHalfPlane.dist_of_re_eq h, Real.dist_eq, abs_sub_comm,
    Real.log_div w.im_pos.ne' z.im_pos.ne']

/-- Closed-form logarithmic distance formula along any Poincaré semicircle of positive radius. -/
theorem dist_eq_abs_log_div_of_mem_poincareSemicircle {c r : ℝ} (hr : 0 < r)
    {z w : UpperHalfPlane} (hz : z ∈ poincareSemicircle c r) (hw : w ∈ poincareSemicircle c r) :
    dist z w = |Real.log (((z.re - c + r) / z.im) / ((w.re - c + r) / w.im))| := by
  have hz_pos : 0 < (z.re - c + r) / z.im :=
    div_pos (re_sub_add_pos_of_mem_poincareSemicircle hr hz) z.im_pos
  have hw_pos : 0 < (w.re - c + r) / w.im :=
    div_pos (re_sub_add_pos_of_mem_poincareSemicircle hr hw) w.im_pos
  rw [Real.log_div hz_pos.ne' hw_pos.ne', ← poincareSemicircleRuler_apply c r z,
    ← poincareSemicircleRuler_apply c r w]
  exact ((isAmbientRulerFor_poincareSemicircleRuler c hr).2 z hz w hw).symm

end LogarithmicRulers

/-! ### Explicit open half-planes -/

section HalfPlanes

/-- The strict half-planes $\{z : p < \mathrm{Re}(z)\}$ and $\{z : \mathrm{Re}(z) < p\}$ form a
half-plane pair for `BirkhoffGeometry.poincareVerticalLine p`. -/
theorem isHalfPlanePairFor_poincareVerticalLine (p : ℝ) :
    IsHalfPlanePairFor poincarePlaneLines dist (poincareVerticalLine p)
      {z : UpperHalfPlane | p < z.re} {z : UpperHalfPlane | z.re < p} := by
  rw [poincarePlaneLines_eq_comapLines, ← comapDist_upperHalfPlaneToHyperboloid,
    isHalfPlanePairFor_comap]
  have hl :
      upperHalfPlaneToHyperboloid.symm ⁻¹' poincareVerticalLine p =
        hyperboloidGeodesic (verticalNormal p) := by
    ext q; obtain ⟨z, rfl⟩ := upperHalfPlaneToHyperboloid.surjective q
    rw [Set.mem_preimage, Equiv.symm_apply_apply, mem_poincareVerticalLine_iff,
      mem_hyperboloidGeodesic, lorentzForm_verticalNormal, div_eq_zero_iff, sub_eq_zero]
    simp [z.im_pos.ne']
  have h1 :
      upperHalfPlaneToHyperboloid.symm ⁻¹' {z : UpperHalfPlane | p < z.re} =
        {q : H₂ | 0 < lorentzForm (q : ℝ × E₂) (verticalNormal p)} := by
    ext q; obtain ⟨z, rfl⟩ := upperHalfPlaneToHyperboloid.surjective q
    rw [Set.mem_preimage, Equiv.symm_apply_apply, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      lorentzForm_verticalNormal, div_pos_iff_of_pos_right z.im_pos, sub_pos]
  have h2 :
      upperHalfPlaneToHyperboloid.symm ⁻¹' {z : UpperHalfPlane | z.re < p} =
        {q : H₂ | lorentzForm (q : ℝ × E₂) (verticalNormal p) < 0} := by
    ext q; obtain ⟨z, rfl⟩ := upperHalfPlaneToHyperboloid.surjective q
    rw [Set.mem_preimage, Equiv.symm_apply_apply, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      lorentzForm_verticalNormal, div_neg_iff]
    exact ⟨fun hz ↦ Or.inr ⟨sub_neg.mpr hz, z.im_pos⟩, fun h ↦
      h.elim (fun ⟨_, him⟩ ↦ absurd him z.im_pos.not_gt) fun ⟨hsub, _⟩ ↦ sub_neg.mp hsub⟩
  rw [hl, h1, h2]; exact isHalfPlanePairFor_hyperboloidGeodesic (verticalNormal p)

/-- The exterior $\{z : r^2 < (\mathrm{Re}(z) - c)^2 + \mathrm{Im}(z)^2\}$ and interior
$\{z : (\mathrm{Re}(z) - c)^2 + \mathrm{Im}(z)^2 < r^2\}$ form a half-plane pair for
`BirkhoffGeometry.poincareSemicircle c r` when $r > 0$. -/
theorem isHalfPlanePairFor_poincareSemicircle (c : ℝ) {r : ℝ} (hr : 0 < r) :
    IsHalfPlanePairFor poincarePlaneLines dist (poincareSemicircle c r)
      {z : UpperHalfPlane | r ^ 2 < (z.re - c) ^ 2 + z.im ^ 2}
      {z : UpperHalfPlane | (z.re - c) ^ 2 + z.im ^ 2 < r ^ 2} := by
  rw [poincarePlaneLines_eq_comapLines, ← comapDist_upperHalfPlaneToHyperboloid,
    isHalfPlanePairFor_comap]
  have hl :
      upperHalfPlaneToHyperboloid.symm ⁻¹' poincareSemicircle c r =
        hyperboloidGeodesic (semicircleNormal c r) := by
    ext q; obtain ⟨z, rfl⟩ := upperHalfPlaneToHyperboloid.surjective q
    rw [Set.mem_preimage, Equiv.symm_apply_apply, mem_poincareSemicircle_iff,
      mem_hyperboloidGeodesic, lorentzForm_semicircleNormal z c hr, div_eq_zero_iff, sub_eq_zero]
    have hden : 2 * r * z.im ≠ 0 := by positivity
    simp [hden]
  have h1 :
      upperHalfPlaneToHyperboloid.symm ⁻¹'
        {z : UpperHalfPlane | r ^ 2 < (z.re - c) ^ 2 + z.im ^ 2} =
          {q : H₂ | 0 < lorentzForm (q : ℝ × E₂) (semicircleNormal c r)} := by
    ext q; obtain ⟨z, rfl⟩ := upperHalfPlaneToHyperboloid.surjective q
    rw [Set.mem_preimage, Equiv.symm_apply_apply, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      lorentzForm_semicircleNormal z c hr, div_pos_iff_of_pos_right (by positivity), sub_pos]
  have h2 :
      upperHalfPlaneToHyperboloid.symm ⁻¹'
        {z : UpperHalfPlane | (z.re - c) ^ 2 + z.im ^ 2 < r ^ 2} =
          {q : H₂ | lorentzForm (q : ℝ × E₂) (semicircleNormal c r) < 0} := by
    ext q; obtain ⟨z, rfl⟩ := upperHalfPlaneToHyperboloid.surjective q
    have hden : 0 < 2 * r * z.im := by positivity
    rw [Set.mem_preimage, Equiv.symm_apply_apply, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      lorentzForm_semicircleNormal z c hr, div_neg_iff]
    exact ⟨fun hz ↦ Or.inr ⟨sub_neg.mpr hz, hden⟩, fun h ↦
      h.elim (fun ⟨_, hlt⟩ ↦ absurd hlt hden.not_gt) fun ⟨hsub, _⟩ ↦ sub_neg.mp hsub⟩
  rw [hl, h1, h2]; exact isHalfPlanePairFor_hyperboloidGeodesic (semicircleNormal c r)

end HalfPlanes

/-! ### Conformal tangent angles, Hyperbolic Law of Cosines, and Neutral Geometry -/

section AnglesAndNeutralGeometry

/-- Conformal unoriented vertex-middle angle $\angle bac \in [0, \pi]$ at $a$ in the Poincaré
upper half-plane, defined as `UpperHalfPlane.interiorAngle a b c`. -/
noncomputable def poincarePlaneAngle (b a c : UpperHalfPlane) : ℝ :=
  UpperHalfPlane.interiorAngle a b c

/-- Definitional unfolding of `BirkhoffGeometry.poincarePlaneAngle`. -/
lemma poincarePlaneAngle_def :
    poincarePlaneAngle = fun b a c : UpperHalfPlane ↦ UpperHalfPlane.interiorAngle a b c := rfl

@[simp, grind =] theorem poincarePlaneAngle_apply (b a c : UpperHalfPlane) :
    poincarePlaneAngle b a c = UpperHalfPlane.interiorAngle a b c := rfl

private lemma pslMk_rotation_int_mul_pi (k : ℤ) :
    (↑(Matrix.SpecialLinearGroup.rotation (k * Real.pi)) : PSL(2, ℝ)) = 1 := by
  have hpi : Matrix.SpecialLinearGroup.rotation Real.pi = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_rotation]
  have hpi_psl : (↑(Matrix.SpecialLinearGroup.rotation Real.pi) : PSL(2, ℝ)) = 1 := by
    rw [hpi, Matrix.ProjectiveSpecialLinearGroup.mk_neg]; exact QuotientGroup.mk_one _
  induction k using Int.induction_on with
  | zero => simp [QuotientGroup.mk_one]
  | succ n ih =>
    have hadd : ((↑n + 1 : ℤ) : ℝ) * Real.pi = ((n : ℤ) : ℝ) * Real.pi + Real.pi := by
      push_cast; ring
    rw [hadd, Matrix.SpecialLinearGroup.rotation_add, QuotientGroup.mk_mul, ih, hpi_psl, mul_one]
  | pred n ih =>
    have hsub : ((-n - 1 : ℤ) : ℝ) * Real.pi = ((-n : ℤ) : ℝ) * Real.pi + -Real.pi := by
      push_cast; ring
    rw [hsub, Matrix.SpecialLinearGroup.rotation_add, ← Matrix.SpecialLinearGroup.rotation_inv,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, ih, hpi_psl, inv_one, mul_one]

private lemma exists_rotation_abs_le_pi_div_two (z : UpperHalfPlane) :
    ∃ θ : ℝ, |θ| ≤ Real.pi / 2 ∧
      TauCeti.UpperHalfPlane.geodesicBetween UpperHalfPlane.I z =
        ↑(Matrix.SpecialLinearGroup.rotation θ) := by
  obtain ⟨θ₀, hθ₀⟩ := TauCeti.UpperHalfPlane.exists_geodesicBetween_I_eq_rotation z
  set k : ℤ := round (θ₀ / Real.pi)
  refine ⟨θ₀ - k * Real.pi, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right (abs_sub_round (θ₀ / Real.pi)) Real.pi_pos.le
    have hrew : |θ₀ / Real.pi - k| * Real.pi = |θ₀ - k * Real.pi| := by
      calc |θ₀ / Real.pi - k| * Real.pi
          = |θ₀ / Real.pi - k| * |Real.pi| := by rw [abs_of_pos Real.pi_pos]
        _ = |(θ₀ / Real.pi - k) * Real.pi| := (abs_mul _ _).symm
        _ = |θ₀ - k * Real.pi| := by rw [sub_mul, div_mul_cancel₀ _ Real.pi_pos.ne']
    linarith
  · rw [hθ₀]; conv_lhs => rw [show θ₀ = (θ₀ - k * Real.pi) + k * Real.pi by ring]
    rw [Matrix.SpecialLinearGroup.rotation_add, QuotientGroup.mk_mul, pslMk_rotation_int_mul_pi,
      mul_one]

private lemma cosh_dist_vertical_rotation (d₁ d₂ θ : ℝ) :
    Real.cosh
      (dist (UpperHalfPlane.mk ⟨0, Real.exp d₁⟩ (Real.exp_pos d₁))
        (Matrix.SpecialLinearGroup.rotation θ •
          UpperHalfPlane.mk ⟨0, Real.exp d₂⟩ (Real.exp_pos d₂))) =
      Real.cosh d₁ * Real.cosh d₂ - Real.sinh d₁ * Real.sinh d₂ * Real.cos (2 * θ) := by
  set y₁ : ℝ := Real.exp d₁; set y₂ : ℝ := Real.exp d₂
  have hy₁ : 0 < y₁ := Real.exp_pos d₁; have hy₂ : 0 < y₂ := Real.exp_pos d₂
  set w : UpperHalfPlane := Matrix.SpecialLinearGroup.rotation θ • UpperHalfPlane.mk ⟨0, y₂⟩ hy₂
  set D : ℝ := Real.cos θ ^ 2 + y₂ ^ 2 * Real.sin θ ^ 2
  have hD : 0 < D := by
    rcases eq_or_ne (Real.sin θ) 0 with hs | hs
    · have hc : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      dsimp only [D]; rw [hc, hs]; norm_num
    · have hs2 : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hs
      have hy2 : 0 < y₂ ^ 2 := sq_pos_of_pos hy₂
      dsimp only [D]; nlinarith [sq_nonneg (Real.cos θ)]
  have hw_coe :
      (w : ℂ) = ((Real.sin θ : ℂ) + Complex.I * y₂ * Real.cos θ) /
        ((Real.cos θ : ℂ) - Complex.I * y₂ * Real.sin θ) := by
    dsimp only [w]; rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.algebraMap_self_apply, Complex.ofReal_neg]
    have hIy : (⟨0, y₂⟩ : ℂ) = Complex.I * y₂ := by simp [Complex.ext_iff]
    rw [hIy]; congr 1 <;> ring
  have hden_normSq : Complex.normSq ((Real.cos θ : ℂ) - Complex.I * y₂ * Real.sin θ) = D := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, D]; ring
  have hnum_normSq :
      Complex.normSq ((Real.sin θ : ℂ) + Complex.I * y₂ * Real.cos θ) =
        Real.sin θ ^ 2 + y₂ ^ 2 * Real.cos θ ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hw_sq : w.re ^ 2 + w.im ^ 2 = (Real.sin θ ^ 2 + y₂ ^ 2 * Real.cos θ ^ 2) / D := by
    have hns : Complex.normSq (w : ℂ) = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
    rw [← hns, hw_coe, map_div₀, hnum_normSq, hden_normSq]
  have hw_im : w.im = y₂ / D := by
    rw [← UpperHalfPlane.coe_im, hw_coe, Complex.div_im, hden_normSq, ← sub_div]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination y₂ * Real.sin_sq_add_cos_sq θ
  rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, zero_sub, neg_sq]
  have hy₁0 : y₁ ≠ 0 := hy₁.ne'; have hy₂0 : y₂ ≠ 0 := hy₂.ne'
  have hlhs :
      (w.re ^ 2 + y₁ ^ 2 + w.im ^ 2) / (2 * y₁ * w.im) =
        ((1 + y₁ ^ 2 * y₂ ^ 2) * Real.sin θ ^ 2 + (y₁ ^ 2 + y₂ ^ 2) * Real.cos θ ^ 2) /
          (2 * y₁ * y₂) := by
    rw [show w.re ^ 2 + y₁ ^ 2 + w.im ^ 2 = (w.re ^ 2 + w.im ^ 2) + y₁ ^ 2 by ring, hw_sq, hw_im]
    have hD0 : D ≠ 0 := hD.ne'; field_simp; dsimp only [D]; ring
  rw [hlhs, Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq, Real.cos_two_mul',
    Real.exp_neg, Real.exp_neg]
  change ((1 + y₁ ^ 2 * y₂ ^ 2) * Real.sin θ ^ 2 + (y₁ ^ 2 + y₂ ^ 2) * Real.cos θ ^ 2) /
      (2 * y₁ * y₂) =
    (y₁ + y₁⁻¹) / 2 * ((y₂ + y₂⁻¹) / 2) -
      (y₁ - y₁⁻¹) / 2 * ((y₂ - y₂⁻¹) / 2) * (Real.cos θ ^ 2 - Real.sin θ ^ 2)
  field_simp
  linear_combination (y₁ ^ 2 * y₂ ^ 2 + y₁ ^ 2 + y₂ ^ 2 + 1) * Real.sin_sq_add_cos_sq θ

/-- **Hyperbolic First Law of Cosines** on `UpperHalfPlane` for the conformal tangent angle
`BirkhoffGeometry.poincarePlaneAngle`. -/
theorem cosh_dist_eq_law_of_cosines {a b c : UpperHalfPlane} (hab : a ≠ b) (hac : a ≠ c) :
    Real.cosh (dist b c) =
      Real.cosh (dist a b) * Real.cosh (dist a c) -
        Real.sinh (dist a b) * Real.sinh (dist a c) * Real.cos (poincarePlaneAngle b a c) := by
  let g : PSL(2, ℝ) := (TauCeti.UpperHalfPlane.geodesicBetween a b)⁻¹
  let b' : UpperHalfPlane := g • b; let c' : UpperHalfPlane := g • c
  have ha' : g • a = UpperHalfPlane.I := inv_smul_eq_iff.mpr <| by
    simpa only [TauCeti.UpperHalfPlane.geodesicLine_zero] using
      (TauCeti.UpperHalfPlane.geodesicLine_geodesicBetween_zero a b).symm
  have hb' : b' = TauCeti.UpperHalfPlane.geodesicLine 1 (dist a b) := inv_smul_eq_iff.mpr <| by
    simpa only [TauCeti.UpperHalfPlane.smul_geodesicLine, mul_one] using
      (TauCeti.UpperHalfPlane.geodesicLine_geodesicBetween_dist a b).symm
  have hd_ac : dist UpperHalfPlane.I c' = dist a c := by
    rw [← ha']; exact (isometry_smul UpperHalfPlane g).dist_eq a c
  have hd_bc : dist b' c' = dist b c := (isometry_smul UpperHalfPlane g).dist_eq b c
  have hang : poincarePlaneAngle b a c = UpperHalfPlane.interiorAngle UpperHalfPlane.I b' c' := by
    rw [poincarePlaneAngle_apply, ← ha']
    exact (TauCeti.UpperHalfPlane.interiorAngle_smul g hab hac).symm
  obtain ⟨θ, hθ_le, hθ⟩ := exists_rotation_abs_le_pi_div_two c'
  have hgb_b' : TauCeti.UpperHalfPlane.geodesicBetween UpperHalfPlane.I b' = 1 :=
    hb' ▸ TauCeti.UpperHalfPlane.geodesicBetween_I_geodesicLine_one (dist_pos.mpr hab)
  have hang_eq : poincarePlaneAngle b a c = 2 * |θ| := by
    rw [hang, UpperHalfPlane.interiorAngle_def, hgb_b', hθ,
      TauCeti.UpperHalfPlane.geodesicAngle_one_rotation hθ_le]
  have hcos_eq : Real.cos (poincarePlaneAngle b a c) = Real.cos (2 * θ) := by
    rw [hang_eq, show 2 * |θ| = |2 * θ| by rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)], Real.cos_abs]
  have hb'_mk : b' = UpperHalfPlane.mk ⟨0, Real.exp (dist a b)⟩ (Real.exp_pos _) := by
    rw [hb', TauCeti.UpperHalfPlane.geodesicLine_one_apply]
  have hc'_mk :
      c' = Matrix.SpecialLinearGroup.rotation θ •
        UpperHalfPlane.mk ⟨0, Real.exp (dist a c)⟩ (Real.exp_pos _) := by
    have h := TauCeti.UpperHalfPlane.geodesicLine_geodesicBetween_dist UpperHalfPlane.I c'
    rw [hθ, hd_ac, TauCeti.UpperHalfPlane.geodesicLine_def, UpperHalfPlane.pslMk_smul] at h
    exact h.symm
  rw [← hd_bc, hb'_mk, hc'_mk, hcos_eq]
  exact cosh_dist_vertical_rotation (dist a b) (dist a c) θ

/-- For distinct rays from $a$ ($a \neq b$ and $a \neq c$), the conformal tangent angle
`BirkhoffGeometry.poincarePlaneAngle` agrees identically with
`BirkhoffGeometry.hyperboloidPlaneAngle` transported along
`BirkhoffGeometry.upperHalfPlaneToHyperboloid`. -/
theorem poincarePlaneAngle_eq_hyperboloidPlaneAngle {a b c : UpperHalfPlane}
    (hab : a ≠ b) (hac : a ≠ c) :
    poincarePlaneAngle b a c =
      hyperboloidPlaneAngle (upperHalfPlaneToHyperboloid b) (upperHalfPlaneToHyperboloid a)
        (upperHalfPlaneToHyperboloid c) := by
  apply Real.injOn_cos
    ⟨UpperHalfPlane.interiorAngle_nonneg a b c, UpperHalfPlane.interiorAngle_le_pi a b c⟩
    (hyperboloidPlaneAngle_apply _ _ _ ▸ hyperboloidAngle_mem_Icc _ _ _)
  have h1 := cosh_dist_eq_law_of_cosines hab hac
  have h2 := cosh_hyperboloidDist_eq_first_law_of_cosines
    (upperHalfPlaneToHyperboloid a) (upperHalfPlaneToHyperboloid b) (upperHalfPlaneToHyperboloid c)
  rw [hyperboloidDist_upperHalfPlaneToHyperboloid, hyperboloidDist_upperHalfPlaneToHyperboloid,
    hyperboloidDist_upperHalfPlaneToHyperboloid, ← hyperboloidPlaneAngle_apply] at h2
  have hsh : Real.sinh (dist a b) * Real.sinh (dist a c) ≠ 0 :=
    mul_ne_zero (Real.sinh_pos_iff.mpr (dist_pos.mpr hab)).ne'
      (Real.sinh_pos_iff.mpr (dist_pos.mpr hac)).ne'
  have hdiff :
      Real.sinh (dist a b) * Real.sinh (dist a c) *
        (Real.cos (poincarePlaneAngle b a c) -
          Real.cos (hyperboloidPlaneAngle (upperHalfPlaneToHyperboloid b)
            (upperHalfPlaneToHyperboloid a) (upperHalfPlaneToHyperboloid c))) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hsh)

/-- The Poincaré line family `BirkhoffGeometry.poincarePlaneLines` forms an axiomatic incidence
geometry on `UpperHalfPlane`. -/
theorem isIncidenceGeometry_poincarePlaneLines : IsIncidenceGeometry poincarePlaneLines := by
  rw [poincarePlaneLines_eq_comapLines]
  exact (isIncidenceGeometry_comapLines upperHalfPlaneToHyperboloid hyperboloidPlaneLines).mpr
    isIncidenceGeometry_hyperboloidPlaneLines

/-- The Poincaré hyperbolic distance `dist` on `UpperHalfPlane` is a distance function in the sense
of Birkhoff. -/
theorem isDistanceFunction_upperHalfPlaneDist :
    IsDistanceFunction (dist : UpperHalfPlane → UpperHalfPlane → ℝ) :=
  isDistanceFunction_iff.mpr ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm⟩

/-- `(poincarePlaneLines, dist)` satisfies Birkhoff's Ruler Postulate via the explicit signed
logarithmic rulers. -/
theorem hasRulerPostulate_poincarePlaneLines : HasRulerPostulate poincarePlaneLines dist := by
  rw [hasRulerPostulate_iff]; intro l hl
  rcases mem_poincarePlaneLines_iff.mp hl with ⟨p, rfl⟩ | ⟨c, r, hr, rfl⟩
  · exact ⟨_, (isAmbientRulerFor_poincareVerticalRuler p).isRulerFor_domRestrict⟩
  · exact ⟨_, (isAmbientRulerFor_poincareSemicircleRuler c hr).isRulerFor_domRestrict⟩

/-- `(poincarePlaneLines, dist)` is an axiomatic metric geometry. -/
theorem isMetricGeometry_poincarePlane : IsMetricGeometry poincarePlaneLines dist :=
  isMetricGeometry_iff.mpr ⟨isIncidenceGeometry_poincarePlaneLines,
    isDistanceFunction_upperHalfPlaneDist, hasRulerPostulate_poincarePlaneLines⟩

/-- `(poincarePlaneLines, dist)` satisfies the Plane Separation Axiom. -/
theorem satisfiesPlaneSeparation_poincarePlane :
    SatisfiesPlaneSeparation poincarePlaneLines dist := by
  rw [satisfiesPlaneSeparation_iff]; intro l hl
  rcases mem_poincarePlaneLines_iff.mp hl with ⟨p, rfl⟩ | ⟨c, r, hr, rfl⟩
  · exact ⟨_, _, isHalfPlanePairFor_poincareVerticalLine p⟩
  · exact ⟨_, _, isHalfPlanePairFor_poincareSemicircle c hr⟩

/-- `(poincarePlaneLines, dist)` is a Pasch geometry. -/
theorem isPaschGeometry_poincarePlane : IsPaschGeometry poincarePlaneLines dist :=
  isPaschGeometry_iff.mpr ⟨isMetricGeometry_poincarePlane, satisfiesPlaneSeparation_poincarePlane⟩

private lemma hasProtractorRayLaws_poincareComap :
    HasProtractorRayLaws poincarePlaneLines dist
      (comapAngle upperHalfPlaneToHyperboloid hyperboloidPlaneAngle) := by
  rw [poincarePlaneLines_eq_comapLines, ← comapDist_upperHalfPlaneToHyperboloid]
  exact hasProtractorRayLaws_hyperboloidPlane.comap upperHalfPlaneToHyperboloid

private lemma hasProtractorAdditionLaws_poincareComap :
    HasProtractorAdditionLaws poincarePlaneLines dist
      (comapAngle upperHalfPlaneToHyperboloid hyperboloidPlaneAngle) := by
  rw [poincarePlaneLines_eq_comapLines, ← comapDist_upperHalfPlaneToHyperboloid]
  exact hasProtractorAdditionLaws_hyperboloidPlane.comap upperHalfPlaneToHyperboloid

private lemma satisfiesSAS_poincareComap :
    SatisfiesSAS poincarePlaneLines dist
      (comapAngle upperHalfPlaneToHyperboloid hyperboloidPlaneAngle) := by
  rw [poincarePlaneLines_eq_comapLines, ← comapDist_upperHalfPlaneToHyperboloid]
  exact satisfiesSAS_hyperboloidPlane.comap upperHalfPlaneToHyperboloid

/-- `(poincarePlaneLines, dist, poincarePlaneAngle)` satisfies Birkhoff's protractor ray laws. -/
theorem hasProtractorRayLaws_poincarePlane :
    HasProtractorRayLaws poincarePlaneLines dist poincarePlaneAngle := by
  rcases hasProtractorRayLaws_poincareComap with ⟨_, hray, hIoo, huniq⟩
  rw [hasProtractorRayLaws_iff]
  refine ⟨fun a b c ↦ UpperHalfPlane.interiorAngle_comm a c b,
    fun a b b' c c' hab hac hb' hc' ↦ ?_, fun a b c hnc ↦ ?_, fun a b hab h h' hh ↦ ?_⟩
  · have hab' : a ≠ b' := (Set.mem_sdiff_singleton.mp hb').2.symm
    have hac' : a ≠ c' := (Set.mem_sdiff_singleton.mp hc').2.symm
    rw [poincarePlaneAngle_eq_hyperboloidPlaneAngle hab hac,
      poincarePlaneAngle_eq_hyperboloidPlaneAngle hab' hac']
    exact hray a b b' c c' hab hac hb' hc'
  · have hab := ne₁₂_of_not_areCollinear isIncidenceGeometry_poincarePlaneLines hnc
    have hac := ne₁₃_of_not_areCollinear isIncidenceGeometry_poincarePlaneLines hnc
    rw [poincarePlaneAngle_eq_hyperboloidPlaneAngle hab hac]; exact hIoo a b c hnc
  · obtain ⟨hex, hun⟩ := huniq a b hab h h' hh
    have hne_of_mem {c : UpperHalfPlane} (hc : c ∈ h) : a ≠ c := fun hEq ↦
      hh.notMem_line_left hc (hEq ▸ mem_lineThrough_left poincarePlaneLines a b)
    refine ⟨fun r hr ↦ ?_, fun c₁ hc₁ c₂ hc₂ hang ↦ ?_⟩
    · obtain ⟨c, hc, hcr⟩ := hex r hr
      exact ⟨c, hc, (poincarePlaneAngle_eq_hyperboloidPlaneAngle hab (hne_of_mem hc)).trans hcr⟩
    · rw [poincarePlaneAngle_eq_hyperboloidPlaneAngle hab (hne_of_mem hc₁),
        poincarePlaneAngle_eq_hyperboloidPlaneAngle hab (hne_of_mem hc₂)] at hang
      exact hun c₁ hc₁ c₂ hc₂ hang

/-- `(poincarePlaneLines, dist, poincarePlaneAngle)` satisfies Birkhoff's interior and
supplementary angle-addition laws. -/
theorem hasProtractorAdditionLaws_poincarePlane :
    HasProtractorAdditionLaws poincarePlaneLines dist poincarePlaneAngle := by
  rcases hasProtractorAdditionLaws_poincareComap with ⟨hint, hsupp⟩
  rw [hasProtractorAdditionLaws_iff]
  refine ⟨fun a b c p hnc hp ↦ ?_, fun a b c p hbtw hp ↦ ?_⟩
  · have hab := ne₁₂_of_not_areCollinear isIncidenceGeometry_poincarePlaneLines hnc
    have hac := ne₁₃_of_not_areCollinear isIncidenceGeometry_poincarePlaneLines hnc
    have hap : a ≠ p := fun hEq ↦
      (sameSide_iff.mp (mem_angleInterior_iff.mp hp).1).1
        (hEq ▸ mem_lineThrough_left poincarePlaneLines a b)
    rw [poincarePlaneAngle_eq_hyperboloidPlaneAngle hab hap,
      poincarePlaneAngle_eq_hyperboloidPlaneAngle hap hac,
      poincarePlaneAngle_eq_hyperboloidPlaneAngle hab hac]
    exact hint a b c p hnc hp
  · have hap : a ≠ p := fun hEq ↦ hp <| by
      rw [← hEq]
      exact (areCollinear_iff_mem_lineThrough isIncidenceGeometry_poincarePlaneLines
        hbtw.2.2.1 a).mp hbtw.2.2.2.1.perm₂₃
    rw [poincarePlaneAngle_eq_hyperboloidPlaneAngle hbtw.1.symm hap,
      poincarePlaneAngle_eq_hyperboloidPlaneAngle hap hbtw.2.1]
    exact hsupp a b c p hbtw hp

/-- `(poincarePlaneLines, dist, poincarePlaneAngle)` is a protractor geometry. -/
theorem isProtractorGeometry_poincarePlane :
    IsProtractorGeometry poincarePlaneLines dist poincarePlaneAngle :=
  isProtractorGeometry_iff.mpr ⟨isPaschGeometry_poincarePlane, hasProtractorRayLaws_poincarePlane,
    hasProtractorAdditionLaws_poincarePlane⟩

/-- `(poincarePlaneLines, dist, poincarePlaneAngle)` satisfies Side-Angle-Side congruence. -/
theorem satisfiesSAS_poincarePlane :
    SatisfiesSAS poincarePlaneLines dist poincarePlaneAngle := by
  rw [satisfiesSAS_iff]; intro a b c a' b' c' hnc hnc' hdab hang hdac
  have hL := isIncidenceGeometry_poincarePlaneLines
  have hab := ne₁₂_of_not_areCollinear hL hnc; have hbc := ne₂₃_of_not_areCollinear hL hnc
  have hac := ne₁₃_of_not_areCollinear hL hnc; have hab' := ne₁₂_of_not_areCollinear hL hnc'
  have hbc' := ne₂₃_of_not_areCollinear hL hnc'; have hac' := ne₁₃_of_not_areCollinear hL hnc'
  rw [poincarePlaneAngle_eq_hyperboloidPlaneAngle hab hac,
    poincarePlaneAngle_eq_hyperboloidPlaneAngle hab' hac'] at hang
  obtain ⟨hdbc, hangb, hangc⟩ := satisfiesSAS_poincareComap a b c a' b' c' hnc hnc' hdab hang hdac
  rw [poincarePlaneAngle_eq_hyperboloidPlaneAngle hab.symm hbc,
    poincarePlaneAngle_eq_hyperboloidPlaneAngle hab'.symm hbc',
    poincarePlaneAngle_eq_hyperboloidPlaneAngle hac.symm hbc.symm,
    poincarePlaneAngle_eq_hyperboloidPlaneAngle hac'.symm hbc'.symm]
  exact ⟨hdbc, hangb, hangc⟩

/-- The Poincaré upper half-plane `(poincarePlaneLines, dist, poincarePlaneAngle)` is a neutral
geometry. -/
theorem isNeutralGeometry_poincarePlane :
    IsNeutralGeometry poincarePlaneLines dist poincarePlaneAngle :=
  isNeutralGeometry_iff.mpr ⟨isProtractorGeometry_poincarePlane, satisfiesSAS_poincarePlane⟩

/-- The Poincaré upper half-plane fails Playfair's parallel postulate. -/
theorem not_satisfiesPlayfair_poincarePlane : ¬ SatisfiesPlayfair poincarePlaneLines := by
  rw [poincarePlaneLines_eq_comapLines, satisfiesPlayfair_comap]
  exact not_satisfiesPlayfair_hyperboloidPlane

/-- The Poincaré upper half-plane `(poincarePlaneLines, dist, poincarePlaneAngle)` is a hyperbolic
neutral geometry. -/
theorem isHyperbolicNeutralGeometry_poincarePlane :
    IsHyperbolicNeutralGeometry poincarePlaneLines dist poincarePlaneAngle :=
  isHyperbolicNeutralGeometry_iff.mpr
    ⟨isNeutralGeometry_poincarePlane, not_satisfiesPlayfair_poincarePlane⟩

/-- Positive non-vacuity witness for `BirkhoffGeometry.poincarePlaneLines`. -/
theorem exists_mem_poincarePlaneLines : ∃ l, l ∈ poincarePlaneLines :=
  ⟨poincareVerticalLine 0, mem_poincarePlaneLines_iff.mpr (Or.inl ⟨0, rfl⟩)⟩

/-- Negative non-tautology witness for `BirkhoffGeometry.poincarePlaneLines`. -/
theorem exists_notMem_poincarePlaneLines : ∃ l, l ∉ poincarePlaneLines :=
  ⟨∅, fun h ↦ Set.not_nonempty_empty (isIncidenceGeometry_poincarePlaneLines.nonempty_of_mem h)⟩

end AnglesAndNeutralGeometry

end BirkhoffGeometry
