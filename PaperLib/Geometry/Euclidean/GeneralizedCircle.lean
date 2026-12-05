module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import TauCeti.Geometry.Euclidean.Inversion

/-!
# Oriented Generalized Circles, Minkowski Coordinates, Inversion, and Möbius Equivariance

This module develops the inversive and Lorentzian geometry of oriented generalized circles
(Euclidean circles with orientation and oriented lines) on the complex plane `ℂ` and the Riemann
sphere `OnePoint ℂ` under standard Lean axioms:

* `EuclideanGeometry.OrientedGeneralizedCircle` and `EuclideanGeometry.lorentzInner`:
  curvature-center coordinates `(κ, ξ, κ̄)` satisfying `|ξ|² - κ κ̄ = 1` and their bijection with
  unit spacelike vectors in Minkowski space `ℝ^{3,1}`;
* Standard constructors `ofCircle`, `ofLine`, `realAxis`, `unitCircle`, orientation reversal `neg`,
  Euclidean `center` and `unsignedRadius`, and point loci `carrier : Set ℂ` and
  `locus : Set (OnePoint ℂ)`;
* The Lorentzian `inversiveInner` pairing, `IsOrientedTangent`, `IsOrthogonal`, Euclidean distance
  characterizations of circle-circle and line-circle tangency, and the unique `tangencyPoint` on
  `OnePoint ℂ`;
* Circular reflection `reflectCircle` on `OrientedGeneralizedCircle` and anti-holomorphic inversion
  `mirrorPoint` on `OnePoint ℂ`, recovering `EuclideanGeometry.inversion` on circles and complex
  conjugation on `realAxis`, with involutivity, fixed-locus characterization, and locus
  equivariance;
* The `SL(2, ℂ)` Möbius action on `OrientedGeneralizedCircle` via `2 × 2` Hermitian matrices of
  determinant `-1`, preserving `inversiveInner`, `IsOrientedTangent`, and `IsOrthogonal`, and
  intertwining `locus` with the projective action on `OnePoint ℂ`.

## Main declarations

* `EuclideanGeometry.OrientedGeneralizedCircle`, `EuclideanGeometry.lorentzInner`,
  `EuclideanGeometry.OrientedGeneralizedCircle.toLorentzVec`,
  `EuclideanGeometry.OrientedGeneralizedCircle.ofLorentzVec`: Minkowski `ℝ^{3,1}` model of oriented
  generalized circles.
* `EuclideanGeometry.OrientedGeneralizedCircle.neg`,
  `EuclideanGeometry.OrientedGeneralizedCircle.ofCircle`,
  `EuclideanGeometry.OrientedGeneralizedCircle.ofLine`,
  `EuclideanGeometry.OrientedGeneralizedCircle.realAxis`,
  `EuclideanGeometry.OrientedGeneralizedCircle.unitCircle`,
  `EuclideanGeometry.OrientedGeneralizedCircle.carrier`,
  `EuclideanGeometry.OrientedGeneralizedCircle.locus`: standard constructors and point loci.
* `EuclideanGeometry.OrientedGeneralizedCircle.inversiveInner`,
  `EuclideanGeometry.OrientedGeneralizedCircle.IsOrientedTangent`,
  `EuclideanGeometry.OrientedGeneralizedCircle.IsOrthogonal`,
  `EuclideanGeometry.OrientedGeneralizedCircle.tangencyPoint`: inversive pairing, tangency, and
  unique tangency point.
* `EuclideanGeometry.OrientedGeneralizedCircle.reflectCircle`,
  `EuclideanGeometry.OrientedGeneralizedCircle.mirrorPoint`: circular mirror reflection of circles
  and points on `OnePoint ℂ`.
* `EuclideanGeometry.OrientedGeneralizedCircle.instMulActionSL2C`: Möbius `SL(2, ℂ)` action on
  oriented generalized circles with inner-product invariance and locus equivariance.
-/

public section

open scoped Matrix MatrixGroups LinearAlgebra.Projectivization OnePoint

namespace EuclideanGeometry

/-! ### Minkowski `ℝ^{3,1}` Inner Product and Oriented Generalized Circles -/

/-- The Minkowski bilinear form of signature `(3, 1)` on `Fin 4 → ℝ`:
`u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3`. -/
def lorentzInner (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3

/-- Explicit coordinate formula for `EuclideanGeometry.lorentzInner`. -/
theorem lorentzInner_def (u v : Fin 4 → ℝ) :
    lorentzInner u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 := by
  rfl

@[grind =]
theorem lorentzInner_apply (u v : Fin 4 → ℝ) :
    lorentzInner u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 := by
  rfl

theorem lorentzInner_comm (u v : Fin 4 → ℝ) : lorentzInner u v = lorentzInner v u := by
  simp only [lorentzInner]
  ring

private lemma lorentzInner_smul_left (s : ℝ) (u v : Fin 4 → ℝ) :
    lorentzInner (s • u) v = s * lorentzInner u v := by
  simp only [lorentzInner, Pi.smul_apply, smul_eq_mul]
  ring

private lemma lorentzInner_smul_right (u : Fin 4 → ℝ) (s : ℝ) (v : Fin 4 → ℝ) :
    lorentzInner u (s • v) = s * lorentzInner u v := by
  simp only [lorentzInner, Pi.smul_apply, smul_eq_mul]
  ring

private lemma lorentzInner_add_left (u₁ u₂ v : Fin 4 → ℝ) :
    lorentzInner (u₁ + u₂) v = lorentzInner u₁ v + lorentzInner u₂ v := by
  simp only [lorentzInner, Pi.add_apply]
  ring

private lemma lorentzInner_add_right (u v₁ v₂ : Fin 4 → ℝ) :
    lorentzInner u (v₁ + v₂) = lorentzInner u v₁ + lorentzInner u v₂ := by
  simp only [lorentzInner, Pi.add_apply]
  ring

/-- An oriented generalized circle (an oriented Euclidean circle or oriented line) on the Riemann
sphere, represented by its signed curvature `κ : ℝ`, curvature-weighted center `ξ : ℂ`, and
cocurvature `κ̄ : ℝ` satisfying `|ξ|² - κ κ̄ = 1`. -/
@[ext]
structure OrientedGeneralizedCircle where
  /-- Signed curvature `κ` (`0` for oriented lines, `r⁻¹` for a circle of signed radius `r`). -/
  curvature : ℝ
  /-- Curvature-weighted center `ξ = κ c` (or unit normal `u` when `κ = 0`). -/
  curvCenter : ℂ
  /-- Cocurvature `κ̄` satisfying `|ξ|² - κ κ̄ = 1`. -/
  cocurvature : ℝ
  /-- Unit spacelike normalization `|ξ|² - κ κ̄ = 1`. -/
  normSq_sub_mul : Complex.normSq curvCenter - curvature * cocurvature = 1

namespace OrientedGeneralizedCircle

/-- Coordinates of an `OrientedGeneralizedCircle` on the unit hyperboloid in Minkowski space
`ℝ^{3,1}`: `![ξ.re, ξ.im, (κ - κ̄) / 2, (κ + κ̄) / 2]`. -/
noncomputable def toLorentzVec (C : OrientedGeneralizedCircle) : Fin 4 → ℝ :=
  ![C.curvCenter.re, C.curvCenter.im,
    (C.curvature - C.cocurvature) / 2, (C.curvature + C.cocurvature) / 2]

/-- Explicit vector formula for `OrientedGeneralizedCircle.toLorentzVec`. -/
theorem toLorentzVec_def (C : OrientedGeneralizedCircle) :
    C.toLorentzVec = ![C.curvCenter.re, C.curvCenter.im,
      (C.curvature - C.cocurvature) / 2, (C.curvature + C.cocurvature) / 2] := by
  rfl

@[simp, grind =] theorem toLorentzVec_zero (C : OrientedGeneralizedCircle) :
    C.toLorentzVec 0 = C.curvCenter.re := by rfl

@[simp, grind =] theorem toLorentzVec_one (C : OrientedGeneralizedCircle) :
    C.toLorentzVec 1 = C.curvCenter.im := by rfl

@[simp, grind =] theorem toLorentzVec_two (C : OrientedGeneralizedCircle) :
    C.toLorentzVec 2 = (C.curvature - C.cocurvature) / 2 := by rfl

@[simp, grind =] theorem toLorentzVec_three (C : OrientedGeneralizedCircle) :
    C.toLorentzVec 3 = (C.curvature + C.cocurvature) / 2 := by rfl

/-- Every `OrientedGeneralizedCircle` maps to a unit spacelike vector in `ℝ^{3,1}`. -/
@[simp]
theorem lorentzInner_toLorentzVec_self (C : OrientedGeneralizedCircle) :
    lorentzInner C.toLorentzVec C.toLorentzVec = 1 := by
  have h := C.normSq_sub_mul
  rw [Complex.normSq_apply] at h
  simp only [lorentzInner, toLorentzVec_zero, toLorentzVec_one, toLorentzVec_two,
    toLorentzVec_three]
  linarith

/-- Reconstructs an `OrientedGeneralizedCircle` from a unit spacelike vector `v` in `ℝ^{3,1}`. -/
noncomputable def ofLorentzVec (v : Fin 4 → ℝ) (hv : lorentzInner v v = 1) :
    OrientedGeneralizedCircle where
  curvature := v 2 + v 3
  curvCenter := ⟨v 0, v 1⟩
  cocurvature := v 3 - v 2
  normSq_sub_mul := by
    rw [Complex.normSq_apply]
    simp only [lorentzInner] at hv
    linarith

@[simp, grind =] theorem curvature_ofLorentzVec (v : Fin 4 → ℝ) (hv : lorentzInner v v = 1) :
    (ofLorentzVec v hv).curvature = v 2 + v 3 := by rfl

@[simp, grind =] theorem curvCenter_ofLorentzVec (v : Fin 4 → ℝ) (hv : lorentzInner v v = 1) :
    (ofLorentzVec v hv).curvCenter = ⟨v 0, v 1⟩ := by rfl

@[simp, grind =] theorem cocurvature_ofLorentzVec (v : Fin 4 → ℝ) (hv : lorentzInner v v = 1) :
    (ofLorentzVec v hv).cocurvature = v 3 - v 2 := by rfl

/-- Round-trip identity `toLorentzVec (ofLorentzVec v hv) = v`. -/
@[simp]
theorem toLorentzVec_ofLorentzVec (v : Fin 4 → ℝ) (hv : lorentzInner v v = 1) :
    (ofLorentzVec v hv).toLorentzVec = v := by
  funext i
  fin_cases i <;> simp [toLorentzVec] <;> ring

/-- Round-trip identity `ofLorentzVec C.toLorentzVec _ = C`. -/
@[simp]
theorem ofLorentzVec_toLorentzVec (C : OrientedGeneralizedCircle)
    (h : lorentzInner C.toLorentzVec C.toLorentzVec = 1 := lorentzInner_toLorentzVec_self C) :
    ofLorentzVec C.toLorentzVec h = C := by
  ext <;> simp [ofLorentzVec] <;> ring

theorem toLorentzVec_injective : Function.Injective toLorentzVec := by
  intro C₁ C₂ h
  rw [← ofLorentzVec_toLorentzVec C₁, ← ofLorentzVec_toLorentzVec C₂]
  simp only [h]

/-! ### Standard Constructors, Orientation Reversal, and Point Loci -/

/-- Reverses the orientation of `C`, negating `(κ, ξ, κ̄)`. -/
def neg (C : OrientedGeneralizedCircle) : OrientedGeneralizedCircle where
  curvature := -C.curvature
  curvCenter := -C.curvCenter
  cocurvature := -C.cocurvature
  normSq_sub_mul := by
    simpa [Complex.normSq_neg] using C.normSq_sub_mul

@[simp, grind =] theorem curvature_neg (C : OrientedGeneralizedCircle) :
    C.neg.curvature = -C.curvature := by rfl

@[simp, grind =] theorem curvCenter_neg (C : OrientedGeneralizedCircle) :
    C.neg.curvCenter = -C.curvCenter := by rfl

@[simp, grind =] theorem cocurvature_neg (C : OrientedGeneralizedCircle) :
    C.neg.cocurvature = -C.cocurvature := by rfl

@[simp] theorem neg_neg (C : OrientedGeneralizedCircle) : C.neg.neg = C := by
  ext <;> simp

@[simp] theorem toLorentzVec_neg (C : OrientedGeneralizedCircle) :
    C.neg.toLorentzVec = -C.toLorentzVec := by
  funext i
  fin_cases i <;> simp [toLorentzVec] <;> ring

/-- Oriented Euclidean circle with center `c : ℂ` and nonzero signed radius `r : ℝ` (`r > 0`
positively oriented inner disk, `r < 0` negatively oriented outer disk of radius `|r|`). -/
noncomputable def ofCircle (c : ℂ) (r : ℝ) (hr : r ≠ 0) : OrientedGeneralizedCircle where
  curvature := r⁻¹
  curvCenter := (r⁻¹ : ℝ) • c
  cocurvature := r⁻¹ * Complex.normSq c - r
  normSq_sub_mul := by
    have hns : Complex.normSq ((r⁻¹ : ℝ) • c) = (r⁻¹) ^ 2 * Complex.normSq c := by
      rw [Complex.real_smul, map_mul, Complex.normSq_ofReal, sq]
    rw [hns]
    field_simp [hr]
    ring

@[simp, grind =] theorem curvature_ofCircle (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (ofCircle c r hr).curvature = r⁻¹ := by rfl

@[simp, grind =] theorem curvCenter_ofCircle (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (ofCircle c r hr).curvCenter = (r⁻¹ : ℝ) • c := by rfl

@[simp, grind =] theorem cocurvature_ofCircle (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (ofCircle c r hr).cocurvature = r⁻¹ * Complex.normSq c - r := by rfl

/-- Euclidean center `κ⁻¹ • ξ` of an `OrientedGeneralizedCircle` (meaningful when `κ ≠ 0`). -/
noncomputable def center (C : OrientedGeneralizedCircle) : ℂ :=
  (C.curvature⁻¹ : ℝ) • C.curvCenter

theorem center_def (C : OrientedGeneralizedCircle) :
    C.center = (C.curvature⁻¹ : ℝ) • C.curvCenter := by rfl

@[simp] theorem center_ofCircle (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (ofCircle c r hr).center = c := by
  simp [center, hr]

/-- Unsigned Euclidean radius `|κ|⁻¹` of an `OrientedGeneralizedCircle`. -/
noncomputable def unsignedRadius (C : OrientedGeneralizedCircle) : ℝ :=
  |C.curvature|⁻¹

theorem unsignedRadius_def (C : OrientedGeneralizedCircle) :
    C.unsignedRadius = |C.curvature|⁻¹ := by rfl

@[simp] theorem unsignedRadius_ofCircle (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (ofCircle c r hr).unsignedRadius = |r| := by
  simp [unsignedRadius]

@[simp] theorem ofCircle_center_curvature_inv {C : OrientedGeneralizedCircle}
    (hκ : C.curvature ≠ 0) :
    ofCircle C.center C.curvature⁻¹ (inv_ne_zero hκ) = C := by
  ext
  · simp
  · simp [center, hκ]
  · have h := C.normSq_sub_mul
    have hns : Complex.normSq C.center = (C.curvature⁻¹) ^ 2 * Complex.normSq C.curvCenter := by
      rw [center, Complex.real_smul, map_mul, Complex.normSq_ofReal, sq]
    simp only [cocurvature_ofCircle, inv_inv, hns]
    field_simp [hκ]
    linarith

/-- Oriented Euclidean line `{z : ℂ | 2 * Re(ū z) = d}` with unit normal `u` (`|u|² = 1`) and
signed offset `d`. -/
def ofLine (u : ℂ) (d : ℝ) (hu : Complex.normSq u = 1) : OrientedGeneralizedCircle where
  curvature := 0
  curvCenter := u
  cocurvature := d
  normSq_sub_mul := by simp [hu]

@[simp, grind =] theorem curvature_ofLine (u : ℂ) (d : ℝ) (hu : Complex.normSq u = 1) :
    (ofLine u d hu).curvature = 0 := by rfl

@[simp, grind =] theorem curvCenter_ofLine (u : ℂ) (d : ℝ) (hu : Complex.normSq u = 1) :
    (ofLine u d hu).curvCenter = u := by rfl

@[simp, grind =] theorem cocurvature_ofLine (u : ℂ) (d : ℝ) (hu : Complex.normSq u = 1) :
    (ofLine u d hu).cocurvature = d := by rfl

/-- Oriented real axis `{z : ℂ | z.im = 0}` bounding the upper half-plane (`u = -i`, `d = 0`). -/
def realAxis : OrientedGeneralizedCircle :=
  ofLine (-Complex.I) 0 (by simp)

@[simp, grind =] theorem curvature_realAxis : realAxis.curvature = 0 := by rfl

@[simp, grind =] theorem curvCenter_realAxis : realAxis.curvCenter = -Complex.I := by rfl

@[simp, grind =] theorem cocurvature_realAxis : realAxis.cocurvature = 0 := by rfl

/-- The positively oriented unit circle centered at the origin (`c = 0`, `r = 1`). -/
noncomputable def unitCircle : OrientedGeneralizedCircle :=
  ofCircle 0 1 one_ne_zero

@[simp, grind =] theorem curvature_unitCircle : unitCircle.curvature = 1 := by simp [unitCircle]

@[simp, grind =] theorem curvCenter_unitCircle : unitCircle.curvCenter = 0 := by simp [unitCircle]

@[simp, grind =] theorem cocurvature_unitCircle : unitCircle.cocurvature = -1 := by
  simp [unitCircle]

/-- Quadratic defining function `κ |z|² - 2 (ξ.re * z.re + ξ.im * z.im) + κ̄` on `ℂ`. -/
noncomputable def quadEval (C : OrientedGeneralizedCircle) (z : ℂ) : ℝ :=
  C.curvature * Complex.normSq z -
    2 * (C.curvCenter.re * z.re + C.curvCenter.im * z.im) + C.cocurvature

theorem quadEval_def (C : OrientedGeneralizedCircle) (z : ℂ) :
    C.quadEval z = C.curvature * Complex.normSq z -
      2 * (C.curvCenter.re * z.re + C.curvCenter.im * z.im) + C.cocurvature := by
  rfl

@[simp, grind =] theorem quadEval_neg (C : OrientedGeneralizedCircle) (z : ℂ) :
    C.neg.quadEval z = -C.quadEval z := by
  simp only [quadEval, curvature_neg, curvCenter_neg, cocurvature_neg, Complex.neg_re,
    Complex.neg_im]
  ring

/-- Finite point locus `{z : ℂ | C.quadEval z = 0}` in `ℂ`. -/
def carrier (C : OrientedGeneralizedCircle) : Set ℂ :=
  {z : ℂ | C.quadEval z = 0}

theorem carrier_def (C : OrientedGeneralizedCircle) : C.carrier = {z : ℂ | C.quadEval z = 0} := by
  rfl

@[simp, grind =] theorem mem_carrier_iff {C : OrientedGeneralizedCircle} {z : ℂ} :
    z ∈ C.carrier ↔ C.quadEval z = 0 := by
  rfl

/-- Extended point locus on the Riemann sphere `OnePoint ℂ`, adjoining `∞` iff `C.curvature = 0`. -/
noncomputable def locus (C : OrientedGeneralizedCircle) : Set (OnePoint ℂ) :=
  (fun z : ℂ ↦ (z : OnePoint ℂ)) '' C.carrier ∪ if C.curvature = 0 then {∞} else ∅

theorem locus_def (C : OrientedGeneralizedCircle) :
    C.locus = (fun z : ℂ ↦ (z : OnePoint ℂ)) '' C.carrier ∪
      if C.curvature = 0 then {∞} else ∅ := by
  rfl

@[simp, grind =]
theorem coe_mem_locus_iff {C : OrientedGeneralizedCircle} {z : ℂ} :
    (z : OnePoint ℂ) ∈ C.locus ↔ z ∈ C.carrier := by
  rw [locus, Set.mem_union]
  constructor
  · rintro (⟨w, hw, hwz⟩ | hinf)
    · exact OnePoint.coe_eq_coe.mp hwz ▸ hw
    · split_ifs at hinf <;> simp at hinf
  · intro hz
    exact Or.inl ⟨z, hz, rfl⟩

@[simp, grind =]
theorem infty_mem_locus_iff {C : OrientedGeneralizedCircle} :
    (∞ : OnePoint ℂ) ∈ C.locus ↔ C.curvature = 0 := by
  rw [locus, Set.mem_union]
  constructor
  · rintro (⟨w, _, hw⟩ | hinf)
    · exact absurd hw (OnePoint.coe_ne_infty w)
    · split_ifs at hinf with hκ
      · exact hκ
      · simp at hinf
  · intro hκ
    exact Or.inr (by simp [hκ])

/-- The finite carrier of `ofCircle c r hr` is the Euclidean circle `Metric.sphere c |r|`. -/
@[simp]
theorem carrier_ofCircle (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (ofCircle c r hr).carrier = Metric.sphere c |r| := by
  ext z
  have hid : (ofCircle c r hr).quadEval z = r⁻¹ * (Complex.normSq (z - c) - r ^ 2) := by
    simp only [quadEval, curvature_ofCircle, curvCenter_ofCircle, cocurvature_ofCircle,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    field_simp [hr]
    ring
  rw [mem_carrier_iff, hid, mul_eq_zero, or_iff_right (inv_ne_zero hr), sub_eq_zero,
    Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r), sq_abs,
    Complex.normSq_eq_norm_sq]

/-- The finite carrier of `realAxis` is `{z : ℂ | z.im = 0}`. -/
@[simp]
theorem carrier_realAxis : realAxis.carrier = {z : ℂ | z.im = 0} := by
  ext z
  simp [quadEval]

@[simp]
theorem carrier_neg (C : OrientedGeneralizedCircle) : C.neg.carrier = C.carrier := by
  ext z
  simp

@[simp]
theorem locus_neg (C : OrientedGeneralizedCircle) : C.neg.locus = C.locus := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => simp

/-! ### Projective Light-Cone Representatives of `OnePoint ℂ` (Internal) -/

private noncomputable def lightConeVec (x : OnePoint ℂ) : Fin 4 → ℝ :=
  OnePoint.rec ![0, 0, -1, 1]
    (fun z : ℂ ↦ ![z.re, z.im, (1 - Complex.normSq z) / 2, (1 + Complex.normSq z) / 2]) x

private lemma lightConeVec_infty : lightConeVec ∞ = ![0, 0, -1, 1] := rfl

private lemma lightConeVec_coe (z : ℂ) :
    lightConeVec z = ![z.re, z.im, (1 - Complex.normSq z) / 2, (1 + Complex.normSq z) / 2] := rfl

private lemma lorentzInner_toLorentzVec_lightConeVec_coe (C : OrientedGeneralizedCircle) (z : ℂ) :
    lorentzInner C.toLorentzVec (lightConeVec z) = -C.quadEval z / 2 := by
  rw [lightConeVec_coe]
  simp only [lorentzInner, toLorentzVec_zero, toLorentzVec_one, toLorentzVec_two,
    toLorentzVec_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, quadEval]
  ring

private lemma lorentzInner_toLorentzVec_lightConeVec_infty (C : OrientedGeneralizedCircle) :
    lorentzInner C.toLorentzVec (lightConeVec ∞) = -C.curvature := by
  rw [lightConeVec_infty]
  simp only [lorentzInner, toLorentzVec_zero, toLorentzVec_one, toLorentzVec_two,
    toLorentzVec_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

private lemma mem_locus_iff_lorentzInner_lightConeVec {C : OrientedGeneralizedCircle}
    {x : OnePoint ℂ} :
    x ∈ C.locus ↔ lorentzInner C.toLorentzVec (lightConeVec x) = 0 := by
  induction x using OnePoint.rec with
  | infty =>
    rw [infty_mem_locus_iff, lorentzInner_toLorentzVec_lightConeVec_infty, neg_eq_zero]
  | coe z =>
    rw [coe_mem_locus_iff, mem_carrier_iff, lorentzInner_toLorentzVec_lightConeVec_coe]
    constructor <;> intro h <;> linarith

private lemma lorentzInner_lightConeVec_self (x : OnePoint ℂ) :
    lorentzInner (lightConeVec x) (lightConeVec x) = 0 := by
  induction x using OnePoint.rec with
  | infty =>
    rw [lightConeVec_infty]
    norm_num [lorentzInner]
  | coe z =>
    rw [lightConeVec_coe]
    simp only [lorentzInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Complex.normSq_apply]
    ring

private lemma lorentzInner_lightConeVec_eq_zero_iff {x y : OnePoint ℂ} :
    lorentzInner (lightConeVec x) (lightConeVec y) = 0 ↔ x = y := by
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty =>
      rw [lightConeVec_infty]
      norm_num [lorentzInner]
    | coe w =>
      rw [lightConeVec_infty, lightConeVec_coe]
      simp only [lorentzInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        OnePoint.infty_ne_coe, iff_false]
      intro h
      linarith
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      rw [lightConeVec_coe, lightConeVec_infty]
      simp only [lorentzInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        OnePoint.coe_ne_infty, iff_false]
      intro h
      linarith
    | coe w =>
      rw [OnePoint.coe_eq_coe, lightConeVec_coe, lightConeVec_coe]
      have hid : lorentzInner
          ![z.re, z.im, (1 - Complex.normSq z) / 2, (1 + Complex.normSq z) / 2]
          ![w.re, w.im, (1 - Complex.normSq w) / 2, (1 + Complex.normSq w) / 2] =
          -Complex.normSq (z - w) / 2 := by
        simp only [lorentzInner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
          Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
      rw [hid, div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0), neg_eq_zero,
        Complex.normSq_eq_zero, sub_eq_zero]

/-! ### Inversive Inner Product, Oriented Tangency, and Orthogonality -/

/-- The inversive inner product on `OrientedGeneralizedCircle`:
`(ξ₁.re * ξ₂.re + ξ₁.im * ξ₂.im) - (κ₁ * κ̄₂ + κ̄₁ * κ₂) / 2`. -/
noncomputable def inversiveInner (C₁ C₂ : OrientedGeneralizedCircle) : ℝ :=
  (C₁.curvCenter.re * C₂.curvCenter.re + C₁.curvCenter.im * C₂.curvCenter.im) -
    (C₁.curvature * C₂.cocurvature + C₁.cocurvature * C₂.curvature) / 2

theorem inversiveInner_def (C₁ C₂ : OrientedGeneralizedCircle) :
    C₁.inversiveInner C₂ =
      (C₁.curvCenter.re * C₂.curvCenter.re + C₁.curvCenter.im * C₂.curvCenter.im) -
        (C₁.curvature * C₂.cocurvature + C₁.cocurvature * C₂.curvature) / 2 := by
  rfl

/-- Identification of `inversiveInner` with the Minkowski `ℝ^{3,1}` inner product. -/
theorem inversiveInner_eq_lorentzInner (C₁ C₂ : OrientedGeneralizedCircle) :
    C₁.inversiveInner C₂ = lorentzInner C₁.toLorentzVec C₂.toLorentzVec := by
  simp only [inversiveInner, lorentzInner, toLorentzVec_zero, toLorentzVec_one,
    toLorentzVec_two, toLorentzVec_three]
  ring

theorem inversiveInner_comm (C₁ C₂ : OrientedGeneralizedCircle) :
    C₁.inversiveInner C₂ = C₂.inversiveInner C₁ := by
  rw [inversiveInner_eq_lorentzInner, inversiveInner_eq_lorentzInner, lorentzInner_comm]

@[simp]
theorem inversiveInner_self (C : OrientedGeneralizedCircle) : C.inversiveInner C = 1 := by
  rw [inversiveInner_eq_lorentzInner, lorentzInner_toLorentzVec_self]

@[simp]
theorem inversiveInner_neg_left (C₁ C₂ : OrientedGeneralizedCircle) :
    C₁.neg.inversiveInner C₂ = -C₁.inversiveInner C₂ := by
  simp only [inversiveInner, curvature_neg, curvCenter_neg, cocurvature_neg, Complex.neg_re,
    Complex.neg_im]
  ring

@[simp]
theorem inversiveInner_neg_right (C₁ C₂ : OrientedGeneralizedCircle) :
    C₁.inversiveInner C₂.neg = -C₁.inversiveInner C₂ := by
  rw [inversiveInner_comm, inversiveInner_neg_left, inversiveInner_comm]

/-- Two oriented generalized circles are tangent with compatible orientations (`⟨C₁, C₂⟩ = -1`). -/
def IsOrientedTangent (C₁ C₂ : OrientedGeneralizedCircle) : Prop :=
  C₁.inversiveInner C₂ = -1

theorem isOrientedTangent_def (C₁ C₂ : OrientedGeneralizedCircle) :
    C₁.IsOrientedTangent C₂ ↔ C₁.inversiveInner C₂ = -1 := by
  rfl

@[grind =]
theorem isOrientedTangent_iff {C₁ C₂ : OrientedGeneralizedCircle} :
    C₁.IsOrientedTangent C₂ ↔ C₁.inversiveInner C₂ = -1 := by
  rfl

theorem IsOrientedTangent.symm {C₁ C₂ : OrientedGeneralizedCircle}
    (h : C₁.IsOrientedTangent C₂) : C₂.IsOrientedTangent C₁ := by
  rwa [IsOrientedTangent, inversiveInner_comm]

theorem isOrientedTangent_comm {C₁ C₂ : OrientedGeneralizedCircle} :
    C₁.IsOrientedTangent C₂ ↔ C₂.IsOrientedTangent C₁ :=
  ⟨IsOrientedTangent.symm, IsOrientedTangent.symm⟩

/-- Two oriented generalized circles meet orthogonally (`⟨C₁, C₂⟩ = 0`). -/
def IsOrthogonal (C₁ C₂ : OrientedGeneralizedCircle) : Prop :=
  C₁.inversiveInner C₂ = 0

theorem isOrthogonal_def (C₁ C₂ : OrientedGeneralizedCircle) :
    C₁.IsOrthogonal C₂ ↔ C₁.inversiveInner C₂ = 0 := by
  rfl

@[grind =]
theorem isOrthogonal_iff {C₁ C₂ : OrientedGeneralizedCircle} :
    C₁.IsOrthogonal C₂ ↔ C₁.inversiveInner C₂ = 0 := by
  rfl

theorem IsOrthogonal.symm {C₁ C₂ : OrientedGeneralizedCircle} (h : C₁.IsOrthogonal C₂) :
    C₂.IsOrthogonal C₁ := by
  rwa [IsOrthogonal, inversiveInner_comm]

theorem isOrthogonal_comm {C₁ C₂ : OrientedGeneralizedCircle} :
    C₁.IsOrthogonal C₂ ↔ C₂.IsOrthogonal C₁ :=
  ⟨IsOrthogonal.symm, IsOrthogonal.symm⟩

/-- Euclidean center-distance characterization of oriented tangency between two circles:
`|c₁ - c₂|² = (r₁ + r₂)²`. -/
theorem isOrientedTangent_ofCircle_iff (c₁ : ℂ) (r₁ : ℝ) (hr₁ : r₁ ≠ 0)
    (c₂ : ℂ) (r₂ : ℝ) (hr₂ : r₂ ≠ 0) :
    (ofCircle c₁ r₁ hr₁).IsOrientedTangent (ofCircle c₂ r₂ hr₂) ↔
      dist c₁ c₂ ^ 2 = (r₁ + r₂) ^ 2 := by
  rw [IsOrientedTangent, dist_eq_norm, ← Complex.normSq_eq_norm_sq]
  have hid : (ofCircle c₁ r₁ hr₁).inversiveInner (ofCircle c₂ r₂ hr₂) + 1 =
      ((r₁ + r₂) ^ 2 - Complex.normSq (c₁ - c₂)) / (2 * r₁ * r₂) := by
    simp only [inversiveInner, curvature_ofCircle, curvCenter_ofCircle, cocurvature_ofCircle,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    field_simp [hr₁, hr₂]
    ring
  have hden : 2 * r₁ * r₂ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hr₁) hr₂
  constructor
  · intro h
    have h0 : (ofCircle c₁ r₁ hr₁).inversiveInner (ofCircle c₂ r₂ hr₂) + 1 = 0 := by linarith
    rw [hid, div_eq_zero_iff, or_iff_left hden, sub_eq_zero] at h0
    exact h0.symm
  · intro h
    have h0 : (ofCircle c₁ r₁ hr₁).inversiveInner (ofCircle c₂ r₂ hr₂) + 1 = 0 := by
      rw [hid, h, sub_self, zero_div]
    linarith

/-- External tangency of two positively oriented circles (`0 < r₁`, `0 < r₂`). -/
theorem isOrientedTangent_ofCircle_pos_iff {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (ofCircle c₁ r₁ hr₁.ne').IsOrientedTangent (ofCircle c₂ r₂ hr₂.ne') ↔
      dist c₁ c₂ = r₁ + r₂ := by
  rw [isOrientedTangent_ofCircle_iff, sq_eq_sq₀ dist_nonneg (add_pos hr₁ hr₂).le]

/-- Internal tangency of an inner circle (`0 < r₂`) inside an outer enclosing circle (`r₁ < 0`). -/
theorem isOrientedTangent_ofCircle_neg_pos_iff {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : r₁ < 0) (hr₂ : 0 < r₂) :
    (ofCircle c₁ r₁ hr₁.ne).IsOrientedTangent (ofCircle c₂ r₂ hr₂.ne') ↔
      dist c₁ c₂ = |(-r₁) - r₂| := by
  rw [isOrientedTangent_ofCircle_iff, ← sq_abs (r₁ + r₂), sq_eq_sq₀ dist_nonneg (abs_nonneg _)]
  have habs : |r₁ + r₂| = |(-r₁) - r₂| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [habs]

/-- Oriented tangency with `realAxis` holds if and only if `c.im = r`. -/
@[simp]
theorem realAxis_isOrientedTangent_ofCircle_iff (c : ℂ) (r : ℝ) (hr : r ≠ 0) :
    realAxis.IsOrientedTangent (ofCircle c r hr) ↔ c.im = r := by
  simp only [IsOrientedTangent, inversiveInner, curvature_realAxis, curvCenter_realAxis,
    cocurvature_realAxis, curvature_ofCircle, curvCenter_ofCircle, cocurvature_ofCircle,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> intro h
  · field_simp [hr] at h
    linarith
  · subst h
    field_simp [hr]
    ring

/-- The unique tangency point on `OnePoint ℂ` of two distinct compatibly tangent generalized
circles, constructed from the null sum `C₁.toLorentzVec + C₂.toLorentzVec`. -/
noncomputable def tangencyPoint (C₁ C₂ : OrientedGeneralizedCircle) : OnePoint ℂ :=
  if C₁.curvature + C₂.curvature = 0 then ∞
  else ↑((C₁.curvCenter + C₂.curvCenter) / ((C₁.curvature + C₂.curvature : ℝ) : ℂ))

theorem tangencyPoint_def (C₁ C₂ : OrientedGeneralizedCircle) :
    tangencyPoint C₁ C₂ =
      if C₁.curvature + C₂.curvature = 0 then ∞
      else ↑((C₁.curvCenter + C₂.curvCenter) / ((C₁.curvature + C₂.curvature : ℝ) : ℂ)) := by
  rfl

theorem tangencyPoint_comm (C₁ C₂ : OrientedGeneralizedCircle) :
    tangencyPoint C₁ C₂ = tangencyPoint C₂ C₁ := by
  simp [tangencyPoint, add_comm]

private lemma add_toLorentzVec_eq_smul_lightConeVec {C₁ C₂ : OrientedGeneralizedCircle}
    (htan : C₁.IsOrientedTangent C₂) (hne : C₁ ≠ C₂.neg) :
    ∃ s : ℝ, s ≠ 0 ∧
      C₁.toLorentzVec + C₂.toLorentzVec = s • lightConeVec (tangencyPoint C₁ C₂) := by
  have h1 := C₁.normSq_sub_mul
  have h2 := C₂.normSq_sub_mul
  rw [Complex.normSq_apply] at h1 h2
  rw [IsOrientedTangent, inversiveInner] at htan
  have hnull : (C₁.curvCenter.re + C₂.curvCenter.re) ^ 2 +
      (C₁.curvCenter.im + C₂.curvCenter.im) ^ 2 =
      (C₁.curvature + C₂.curvature) * (C₁.cocurvature + C₂.cocurvature) := by
    nlinarith
  by_cases hκ : C₁.curvature + C₂.curvature = 0
  · have hnull0 : (C₁.curvCenter.re + C₂.curvCenter.re) ^ 2 +
        (C₁.curvCenter.im + C₂.curvCenter.im) ^ 2 = 0 := by
      rw [hκ, zero_mul] at hnull
      exact hnull
    have hre : C₁.curvCenter.re + C₂.curvCenter.re = 0 := by nlinarith
    have him : C₁.curvCenter.im + C₂.curvCenter.im = 0 := by nlinarith
    have hξ : C₁.curvCenter = -C₂.curvCenter := by
      apply Complex.ext
      · simp only [Complex.neg_re]; linarith
      · simp only [Complex.neg_im]; linarith
    have hκ1 : C₁.curvature = 0 := by
      have hκ2' : C₂.curvature = -C₁.curvature := by linarith
      have hre' : C₂.curvCenter.re = -C₁.curvCenter.re := by linarith
      have him' : C₂.curvCenter.im = -C₁.curvCenter.im := by linarith
      rw [hκ2', hre', him'] at h2
      have hmul : C₁.curvature * (C₁.cocurvature + C₂.cocurvature) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | hcocurv
      · exact h0
      · exfalso
        apply hne
        ext
        · simp only [curvature_neg]; linarith
        · exact hξ
        · simp only [cocurvature_neg]; linarith
    have hκ2 : C₂.curvature = 0 := by linarith
    have hcocurv_ne : C₁.cocurvature + C₂.cocurvature ≠ 0 := by
      intro hc
      apply hne
      ext
      · simp [hκ1, hκ2]
      · exact hξ
      · simp only [cocurvature_neg]; linarith
    refine ⟨(C₁.cocurvature + C₂.cocurvature) / 2, div_ne_zero hcocurv_ne two_ne_zero, ?_⟩
    have htp : tangencyPoint C₁ C₂ = ∞ := by simp [tangencyPoint, hκ]
    rw [htp, lightConeVec_infty]
    funext i
    fin_cases i <;> simp [toLorentzVec, hκ1, hκ2] <;> linarith
  · refine ⟨C₁.curvature + C₂.curvature, hκ, ?_⟩
    set z : ℂ := (C₁.curvCenter + C₂.curvCenter) / ((C₁.curvature + C₂.curvature : ℝ) : ℂ)
    have htp : tangencyPoint C₁ C₂ = z := by simp [tangencyPoint, hκ, z]
    rw [htp, lightConeVec_coe]
    have hz_re : z.re =
        (C₁.curvCenter.re + C₂.curvCenter.re) / (C₁.curvature + C₂.curvature) := by
      change ((C₁.curvCenter + C₂.curvCenter) / ((C₁.curvature + C₂.curvature : ℝ) : ℂ)).re = _
      rw [Complex.div_ofReal_re, Complex.add_re]
    have hz_im : z.im =
        (C₁.curvCenter.im + C₂.curvCenter.im) / (C₁.curvature + C₂.curvature) := by
      change ((C₁.curvCenter + C₂.curvCenter) / ((C₁.curvature + C₂.curvature : ℝ) : ℂ)).im = _
      rw [Complex.div_ofReal_im, Complex.add_im]
    have hz_ns : Complex.normSq z =
        (C₁.cocurvature + C₂.cocurvature) / (C₁.curvature + C₂.curvature) := by
      rw [Complex.normSq_apply, hz_re, hz_im]
      field_simp [hκ]
      linarith
    funext i
    fin_cases i <;> simp [toLorentzVec, hz_re, hz_im, hz_ns] <;>
      field_simp [hκ] <;> ring

/-- If `C₁` and `C₂` are compatibly tangent and `C₁ ≠ C₂.neg`, then `tangencyPoint C₁ C₂` belongs
to both `C₁.locus` and `C₂.locus`. -/
theorem tangencyPoint_mem_locus {C₁ C₂ : OrientedGeneralizedCircle}
    (htan : C₁.IsOrientedTangent C₂) (hne : C₁ ≠ C₂.neg) :
    tangencyPoint C₁ C₂ ∈ C₁.locus ∧ tangencyPoint C₁ C₂ ∈ C₂.locus := by
  obtain ⟨s, hs, hvec⟩ := add_toLorentzVec_eq_smul_lightConeVec htan hne
  have h12 : lorentzInner C₁.toLorentzVec C₂.toLorentzVec = -1 := by
    rwa [← inversiveInner_eq_lorentzInner]
  have h1 : lorentzInner C₁.toLorentzVec (C₁.toLorentzVec + C₂.toLorentzVec) = 0 := by
    rw [lorentzInner_add_right, lorentzInner_toLorentzVec_self, h12]; ring
  have h2 : lorentzInner C₂.toLorentzVec (C₁.toLorentzVec + C₂.toLorentzVec) = 0 := by
    rw [lorentzInner_add_right, lorentzInner_comm C₂.toLorentzVec, h12,
      lorentzInner_toLorentzVec_self]; ring
  rw [hvec, lorentzInner_smul_right, mul_eq_zero, or_iff_right hs] at h1 h2
  exact ⟨mem_locus_iff_lorentzInner_lightConeVec.mpr h1,
    mem_locus_iff_lorentzInner_lightConeVec.mpr h2⟩

/-- When `C₁.curvature + C₂.curvature ≠ 0`, `C₁ ≠ C₂.neg` holds automatically, so
`tangencyPoint C₁ C₂` lies on both loci whenever `C₁.IsOrientedTangent C₂`. -/
theorem tangencyPoint_mem_locus_of_add_curvature_ne_zero {C₁ C₂ : OrientedGeneralizedCircle}
    (htan : C₁.IsOrientedTangent C₂) (hκ : C₁.curvature + C₂.curvature ≠ 0) :
    tangencyPoint C₁ C₂ ∈ C₁.locus ∧ tangencyPoint C₁ C₂ ∈ C₂.locus := by
  refine tangencyPoint_mem_locus htan (fun h ↦ hκ ?_)
  rw [h]; simp

/-- Any generalized circle `M` satisfying `M.inversiveInner C₁ + M.inversiveInner C₂ = 0` passes
through the tangency point of two distinct compatibly tangent circles `C₁, C₂`. -/
theorem tangencyPoint_mem_locus_of_add_inversiveInner_eq_zero
    {M C₁ C₂ : OrientedGeneralizedCircle} (htan : C₁.IsOrientedTangent C₂) (hne : C₁ ≠ C₂.neg)
    (horth : M.inversiveInner C₁ + M.inversiveInner C₂ = 0) :
    tangencyPoint C₁ C₂ ∈ M.locus := by
  obtain ⟨s, hs, hvec⟩ := add_toLorentzVec_eq_smul_lightConeVec htan hne
  rw [mem_locus_iff_lorentzInner_lightConeVec]
  rw [inversiveInner_eq_lorentzInner, inversiveInner_eq_lorentzInner] at horth
  have hadd : lorentzInner M.toLorentzVec (C₁.toLorentzVec + C₂.toLorentzVec) = 0 := by
    rwa [lorentzInner_add_right]
  rwa [hvec, lorentzInner_smul_right, mul_eq_zero, or_iff_right hs] at hadd

/-- Uniqueness of the tangency point: for `C₁.IsOrientedTangent C₂` with `C₁ ≠ C₂.neg`, the
intersection `C₁.locus ∩ C₂.locus` is the singleton `{tangencyPoint C₁ C₂}`. -/
theorem locus_inter_eq_singleton_tangencyPoint {C₁ C₂ : OrientedGeneralizedCircle}
    (htan : C₁.IsOrientedTangent C₂) (hne : C₁ ≠ C₂.neg) :
    C₁.locus ∩ C₂.locus = {tangencyPoint C₁ C₂} := by
  obtain ⟨s, hs, hvec⟩ := add_toLorentzVec_eq_smul_lightConeVec htan hne
  ext x
  rw [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun h ↦ h ▸ tangencyPoint_mem_locus htan hne⟩
  rw [mem_locus_iff_lorentzInner_lightConeVec] at hx1 hx2
  have hsum : lorentzInner (C₁.toLorentzVec + C₂.toLorentzVec) (lightConeVec x) = 0 := by
    rw [lorentzInner_add_left, hx1, hx2, add_zero]
  rw [hvec, lorentzInner_smul_left, mul_eq_zero, or_iff_right hs,
    lorentzInner_lightConeVec_eq_zero_iff] at hsum
  exact hsum.symm

/-! ### Circular Mirror Inversion on `OrientedGeneralizedCircle` and `OnePoint ℂ` -/

private noncomputable def lorentzReflect (M : OrientedGeneralizedCircle) (v : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  v - (2 * lorentzInner M.toLorentzVec v) • M.toLorentzVec

private lemma lorentzInner_lorentzReflect (M : OrientedGeneralizedCircle) (u v : Fin 4 → ℝ) :
    lorentzInner (lorentzReflect M u) (lorentzReflect M v) = lorentzInner u v := by
  have hM := lorentzInner_toLorentzVec_self M
  set c₁ : ℝ := lorentzInner M.toLorentzVec u
  set c₂ : ℝ := lorentzInner M.toLorentzVec v
  change lorentzInner (u - (2 * c₁) • M.toLorentzVec) (v - (2 * c₂) • M.toLorentzVec) =
    lorentzInner u v
  have hexp : lorentzInner (u - (2 * c₁) • M.toLorentzVec) (v - (2 * c₂) • M.toLorentzVec) =
      lorentzInner u v - 2 * c₁ * lorentzInner M.toLorentzVec v -
        2 * c₂ * lorentzInner M.toLorentzVec u +
        4 * c₁ * c₂ * lorentzInner M.toLorentzVec M.toLorentzVec := by
    simp only [lorentzInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hexp, hM]
  change lorentzInner u v - 2 * c₁ * c₂ - 2 * c₂ * c₁ + 4 * c₁ * c₂ * 1 = lorentzInner u v
  ring

private lemma lorentzReflect_involutive (M : OrientedGeneralizedCircle) (v : Fin 4 → ℝ) :
    lorentzReflect M (lorentzReflect M v) = v := by
  have hM := lorentzInner_toLorentzVec_self M
  set c : ℝ := lorentzInner M.toLorentzVec v
  have hinner : lorentzInner M.toLorentzVec (lorentzReflect M v) = -c := by
    change lorentzInner M.toLorentzVec (v - (2 * c) • M.toLorentzVec) = -c
    have hexp : lorentzInner M.toLorentzVec (v - (2 * c) • M.toLorentzVec) =
        lorentzInner M.toLorentzVec v -
          2 * c * lorentzInner M.toLorentzVec M.toLorentzVec := by
      simp only [lorentzInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hM]
    change c - 2 * c * 1 = -c
    ring
  funext i
  change (v - (2 * c) • M.toLorentzVec) i -
      (2 * lorentzInner M.toLorentzVec (lorentzReflect M v)) * M.toLorentzVec i = v i
  rw [hinner]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Reflection (inversion) of an oriented generalized circle `C` across a circular mirror `M`,
given in Minkowski `ℝ^{3,1}` coordinates by `w_C - 2 ⟨w_M, w_C⟩ w_M`. -/
noncomputable def reflectCircle (M C : OrientedGeneralizedCircle) : OrientedGeneralizedCircle :=
  ofLorentzVec (C.toLorentzVec - (2 * M.inversiveInner C) • M.toLorentzVec) (by
    have heq : C.toLorentzVec - (2 * M.inversiveInner C) • M.toLorentzVec =
        lorentzReflect M C.toLorentzVec := by
      rw [inversiveInner_eq_lorentzInner, lorentzReflect]
    rw [heq, lorentzInner_lorentzReflect, lorentzInner_toLorentzVec_self])

theorem reflectCircle_def (M C : OrientedGeneralizedCircle) :
    (reflectCircle M C).toLorentzVec =
      C.toLorentzVec - (2 * M.inversiveInner C) • M.toLorentzVec := by
  simp [reflectCircle]

@[simp]
theorem toLorentzVec_reflectCircle (M C : OrientedGeneralizedCircle) :
    (reflectCircle M C).toLorentzVec =
      C.toLorentzVec - (2 * M.inversiveInner C) • M.toLorentzVec :=
  reflectCircle_def M C

private lemma toLorentzVec_reflectCircle_eq_lorentzReflect (M C : OrientedGeneralizedCircle) :
    (reflectCircle M C).toLorentzVec = lorentzReflect M C.toLorentzVec := by
  rw [toLorentzVec_reflectCircle, inversiveInner_eq_lorentzInner, lorentzReflect]

@[simp]
theorem reflectCircle_reflectCircle (M C : OrientedGeneralizedCircle) :
    reflectCircle M (reflectCircle M C) = C := by
  apply toLorentzVec_injective
  rw [toLorentzVec_reflectCircle_eq_lorentzReflect,
    toLorentzVec_reflectCircle_eq_lorentzReflect, lorentzReflect_involutive]

@[simp]
theorem inversiveInner_reflectCircle (M C₁ C₂ : OrientedGeneralizedCircle) :
    (reflectCircle M C₁).inversiveInner (reflectCircle M C₂) = C₁.inversiveInner C₂ := by
  rw [inversiveInner_eq_lorentzInner, inversiveInner_eq_lorentzInner,
    toLorentzVec_reflectCircle_eq_lorentzReflect,
    toLorentzVec_reflectCircle_eq_lorentzReflect, lorentzInner_lorentzReflect]

@[simp]
theorem isOrientedTangent_reflectCircle_iff (M C₁ C₂ : OrientedGeneralizedCircle) :
    (reflectCircle M C₁).IsOrientedTangent (reflectCircle M C₂) ↔ C₁.IsOrientedTangent C₂ := by
  simp [IsOrientedTangent]

@[simp]
theorem isOrthogonal_reflectCircle_iff (M C₁ C₂ : OrientedGeneralizedCircle) :
    (reflectCircle M C₁).IsOrthogonal (reflectCircle M C₂) ↔ C₁.IsOrthogonal C₂ := by
  simp [IsOrthogonal]

@[simp]
theorem reflectCircle_self (M : OrientedGeneralizedCircle) : reflectCircle M M = M.neg := by
  apply toLorentzVec_injective
  funext i
  simp only [toLorentzVec_reflectCircle, inversiveInner_self, toLorentzVec_neg, Pi.sub_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

@[simp]
theorem reflectCircle_eq_self_iff (M C : OrientedGeneralizedCircle) :
    reflectCircle M C = C ↔ M.IsOrthogonal C := by
  constructor
  · intro h
    have hv := congrArg toLorentzVec h
    rw [toLorentzVec_reflectCircle, sub_eq_self] at hv
    have hM_ne : M.toLorentzVec ≠ 0 := by
      intro h0
      have h1 := lorentzInner_toLorentzVec_self M
      rw [h0] at h1
      norm_num [lorentzInner] at h1
    rcases smul_eq_zero.mp hv with hmul | h0
    · rw [IsOrthogonal]
      linarith
    · exact absurd h0 hM_ne
  · intro h
    apply toLorentzVec_injective
    rw [toLorentzVec_reflectCircle, isOrthogonal_iff.mp h, mul_zero, zero_smul, sub_zero]

/-- Anti-holomorphic circular reflection (inversion) of a point on `OnePoint ℂ` across `M`. -/
noncomputable def mirrorPoint (M : OrientedGeneralizedCircle) (x : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec
    (if M.curvature = 0 then ∞ else ↑(M.curvCenter / (M.curvature : ℂ)))
    (fun z : ℂ ↦
      if (M.curvature : ℂ) * starRingEnd ℂ z - starRingEnd ℂ M.curvCenter = 0 then ∞
      else ↑((M.curvCenter * starRingEnd ℂ z - (M.cocurvature : ℂ)) /
        ((M.curvature : ℂ) * starRingEnd ℂ z - starRingEnd ℂ M.curvCenter)))
    x

theorem mirrorPoint_infty (M : OrientedGeneralizedCircle) :
    mirrorPoint M ∞ = if M.curvature = 0 then ∞ else ↑(M.curvCenter / (M.curvature : ℂ)) := by
  rfl

theorem mirrorPoint_coe (M : OrientedGeneralizedCircle) (z : ℂ) :
    mirrorPoint M z =
      if (M.curvature : ℂ) * starRingEnd ℂ z - starRingEnd ℂ M.curvCenter = 0 then ∞
      else ↑((M.curvCenter * starRingEnd ℂ z - (M.cocurvature : ℂ)) /
        ((M.curvature : ℂ) * starRingEnd ℂ z - starRingEnd ℂ M.curvCenter)) := by
  rfl

/-- On `ofCircle c R hR` away from `c`, `mirrorPoint` agrees with `EuclideanGeometry.inversion`. -/
theorem mirrorPoint_ofCircle_coe (c : ℂ) (R : ℝ) (hR : R ≠ 0) {z : ℂ} (hz : z ≠ c) :
    mirrorPoint (ofCircle c R hR) (z : OnePoint ℂ) = ↑(EuclideanGeometry.inversion c |R| z) := by
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hconj_ne : starRingEnd ℂ z - starRingEnd ℂ c ≠ 0 := by
    rw [← map_sub]
    exact (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr (sub_ne_zero.mpr hz)
  have hden_eq : ((ofCircle c R hR).curvature : ℂ) * starRingEnd ℂ z -
      starRingEnd ℂ (ofCircle c R hR).curvCenter =
      (R : ℂ)⁻¹ * (starRingEnd ℂ z - starRingEnd ℂ c) := by
    simp only [curvature_ofCircle, curvCenter_ofCircle, Complex.real_smul, map_mul,
      Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
    ring
  have hden_ne : ((ofCircle c R hR).curvature : ℂ) * starRingEnd ℂ z -
      starRingEnd ℂ (ofCircle c R hR).curvCenter ≠ 0 := by
    rw [hden_eq]
    exact mul_ne_zero (inv_ne_zero hRC) hconj_ne
  rw [mirrorPoint_coe, ite_eq_right_iff.mpr (fun h ↦ absurd h hden_ne), OnePoint.coe_eq_coe,
    hden_eq, TauCeti.inversion_eq_conj_reciprocal]
  have hRsq : (RCLike.ofReal |R| : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    change ((|R| : ℝ) : ℂ) ^ 2 = (R : ℂ) ^ 2
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  have hcns : ((Complex.normSq c : ℝ) : ℂ) = c * starRingEnd ℂ c :=
    (Complex.mul_conj c).symm
  rw [hRsq, map_sub]
  simp only [curvCenter_ofCircle, cocurvature_ofCircle, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_inv, hcns]
  field_simp [hRC, hconj_ne]
  ring

/-- On `realAxis`, `mirrorPoint` is complex conjugation on `ℂ`. -/
@[simp]
theorem mirrorPoint_realAxis_coe (z : ℂ) :
    mirrorPoint realAxis (z : OnePoint ℂ) = ↑(starRingEnd ℂ z) := by
  rw [mirrorPoint_coe]
  have hden : (realAxis.curvature : ℂ) * starRingEnd ℂ z - starRingEnd ℂ realAxis.curvCenter =
      -Complex.I := by
    simp
  have hne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  rw [hden, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), OnePoint.coe_eq_coe]
  simp only [curvCenter_realAxis, cocurvature_realAxis, Complex.ofReal_zero, sub_zero]
  field_simp [Complex.I_ne_zero]

private lemma lorentzReflect_lightConeVec (M : OrientedGeneralizedCircle) (x : OnePoint ℂ) :
    ∃ s : ℝ, 0 < s ∧ lorentzReflect M (lightConeVec x) = s • lightConeVec (mirrorPoint M x) := by
  have hM := M.normSq_sub_mul
  rw [Complex.normSq_apply] at hM
  induction x using OnePoint.rec with
  | infty =>
    by_cases hκ : M.curvature = 0
    · refine ⟨1, one_pos, ?_⟩
      have hmp : mirrorPoint M ∞ = ∞ := by simp [mirrorPoint_infty, hκ]
      rw [hmp, lorentzReflect, lorentzInner_toLorentzVec_lightConeVec_infty, hκ]
      simp
    · refine ⟨2 * M.curvature ^ 2, by positivity, ?_⟩
      set w : ℂ := M.curvCenter / (M.curvature : ℂ)
      have hmp : mirrorPoint M ∞ = w := by simp [mirrorPoint_infty, hκ, w]
      rw [hmp, lorentzReflect, lorentzInner_toLorentzVec_lightConeVec_infty,
        lightConeVec_infty, lightConeVec_coe]
      have hw_re : w.re = M.curvCenter.re / M.curvature := by simp [w, Complex.div_ofReal_re]
      have hw_im : w.im = M.curvCenter.im / M.curvature := by simp [w, Complex.div_ofReal_im]
      have hw_ns : Complex.normSq w = (1 + M.curvature * M.cocurvature) / M.curvature ^ 2 := by
        rw [Complex.normSq_apply, hw_re, hw_im]
        field_simp [hκ]
        linarith
      funext i
      fin_cases i <;> simp [toLorentzVec, hw_re, hw_im, hw_ns] <;> field_simp [hκ] <;> ring
  | coe z =>
    set D : ℂ := (M.curvature : ℂ) * starRingEnd ℂ z - starRingEnd ℂ M.curvCenter
    set N : ℂ := M.curvCenter * starRingEnd ℂ z - (M.cocurvature : ℂ)
    have hD_ns : Complex.normSq D = 1 + M.curvature * M.quadEval z := by
      simp only [D, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        quadEval]
      linarith
    have hN_ns : Complex.normSq N = Complex.normSq z + M.cocurvature * M.quadEval z := by
      simp only [N, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        quadEval]
      nlinarith
    have hND_re : (N * starRingEnd ℂ D).re = z.re + M.quadEval z * M.curvCenter.re := by
      simp only [N, D, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, quadEval,
        Complex.normSq_apply]
      linear_combination z.re * hM
    have hND_im : (N * starRingEnd ℂ D).im = z.im + M.quadEval z * M.curvCenter.im := by
      simp only [N, D, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, quadEval,
        Complex.normSq_apply]
      linear_combination z.im * hM
    by_cases hD : D = 0
    · have hD0 : Complex.normSq D = 0 := by simp [hD]
      have hre0 : z.re + M.quadEval z * M.curvCenter.re = 0 := by
        have h0 : (N * starRingEnd ℂ D).re = 0 := by simp [hD]
        linarith
      have him0 : z.im + M.quadEval z * M.curvCenter.im = 0 := by
        have h0 : (N * starRingEnd ℂ D).im = 0 := by simp [hD]
        linarith
      have hN_pos : 0 < Complex.normSq N := by
        by_contra hle
        have hN0 : N = 0 :=
          Complex.normSq_eq_zero.mp (le_antisymm (not_lt.mp hle) (Complex.normSq_nonneg N))
        have hDre : M.curvature * z.re - M.curvCenter.re = 0 := by
          simpa [D, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] using
            congrArg Complex.re hD
        have hDim : -(M.curvature * z.im) + M.curvCenter.im = 0 := by
          simpa [D, Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im] using
            congrArg Complex.im hD
        have hNre : M.curvCenter.re * z.re + M.curvCenter.im * z.im - M.cocurvature = 0 := by
          simpa [N, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im] using
            congrArg Complex.re hN0
        have hre_eq : M.curvCenter.re = M.curvature * z.re := by linarith
        have him_eq : M.curvCenter.im = M.curvature * z.im := by linarith
        have hcoc_eq : M.cocurvature = M.curvature * (z.re * z.re + z.im * z.im) := by
          rw [hre_eq, him_eq] at hNre
          linarith
        rw [hre_eq, him_eq, hcoc_eq] at hM
        have hzero : M.curvature * z.re * (M.curvature * z.re) +
            M.curvature * z.im * (M.curvature * z.im) -
            M.curvature * (M.curvature * (z.re * z.re + z.im * z.im)) = 0 := by
          ring
        linarith
      refine ⟨Complex.normSq N / 2, half_pos hN_pos, ?_⟩
      have hmp : mirrorPoint M z = ∞ := by
        rw [mirrorPoint_coe]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hD h)
      rw [hmp, lorentzReflect, lorentzInner_toLorentzVec_lightConeVec_coe,
        lightConeVec_coe, lightConeVec_infty]
      funext i
      fin_cases i <;> simp [toLorentzVec] <;> linarith
    · have hD_pos : 0 < Complex.normSq D := Complex.normSq_pos.mpr hD
      refine ⟨Complex.normSq D, hD_pos, ?_⟩
      set w : ℂ := N / D
      have hmp : mirrorPoint M z = w := by
        rw [mirrorPoint_coe]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hD)
      rw [hmp, lorentzReflect, lorentzInner_toLorentzVec_lightConeVec_coe,
        lightConeVec_coe, lightConeVec_coe]
      have hw_eq : w = (N * starRingEnd ℂ D) / (Complex.normSq D : ℂ) := by
        change N / D = (N * starRingEnd ℂ D) / (Complex.normSq D : ℂ)
        rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc]
        simp [div_eq_mul_inv]
      have hw_re : w.re = (z.re + M.quadEval z * M.curvCenter.re) / Complex.normSq D := by
        rw [hw_eq, Complex.div_ofReal_re, hND_re]
      have hw_im : w.im = (z.im + M.quadEval z * M.curvCenter.im) / Complex.normSq D := by
        rw [hw_eq, Complex.div_ofReal_im, hND_im]
      have hw_ns : Complex.normSq w = Complex.normSq N / Complex.normSq D := map_div₀ _ N D
      funext i
      fin_cases i <;> simp [toLorentzVec, hw_re, hw_im, hw_ns] <;>
        field_simp [hD_pos.ne'] <;> linarith

/-- Circular reflection `mirrorPoint M` is an involution on `OnePoint ℂ`. -/
@[simp]
theorem mirrorPoint_mirrorPoint (M : OrientedGeneralizedCircle) (x : OnePoint ℂ) :
    mirrorPoint M (mirrorPoint M x) = x := by
  obtain ⟨s₁, hs₁, h₁⟩ := lorentzReflect_lightConeVec M x
  obtain ⟨s₂, hs₂, h₂⟩ := lorentzReflect_lightConeVec M (mirrorPoint M x)
  have hinv := lorentzReflect_involutive M (lightConeVec x)
  have hlin : lorentzReflect M (s₁ • lightConeVec (mirrorPoint M x)) =
      s₁ • lorentzReflect M (lightConeVec (mirrorPoint M x)) := by
    funext i; simp only [lorentzReflect, lorentzInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h₁, hlin, h₂, smul_smul] at hinv
  have hinner := congrArg (lorentzInner (lightConeVec x)) hinv
  rw [lorentzInner_smul_right, lorentzInner_lightConeVec_self, mul_eq_zero,
    or_iff_right (mul_pos hs₁ hs₂).ne', lorentzInner_lightConeVec_eq_zero_iff] at hinner
  exact hinner.symm

/-- Fixed-locus theorem: `mirrorPoint M x = x` if and only if `x ∈ M.locus`. -/
@[simp]
theorem mirrorPoint_eq_self_iff (M : OrientedGeneralizedCircle) (x : OnePoint ℂ) :
    mirrorPoint M x = x ↔ x ∈ M.locus := by
  obtain ⟨s, hs, hrefl⟩ := lorentzReflect_lightConeVec M x
  rw [mem_locus_iff_lorentzInner_lightConeVec]
  constructor
  · intro hx
    rw [hx] at hrefl
    have hdiff : (1 - s) • lightConeVec x =
        (2 * lorentzInner M.toLorentzVec (lightConeVec x)) • M.toLorentzVec := by
      funext i; have hi := congrFun hrefl i
      simp only [lorentzReflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
    have hnorm := congrArg (fun v ↦ lorentzInner v v) hdiff
    rw [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_lightConeVec_self,
      lorentzInner_toLorentzVec_self] at hnorm
    nlinarith
  · intro h0
    have hid : lorentzReflect M (lightConeVec x) = lightConeVec x := by
      funext i; simp only [lorentzReflect, h0, mul_zero, zero_smul, sub_zero]
    rw [hid] at hrefl
    have hinner := congrArg (lorentzInner (lightConeVec x)) hrefl
    rw [lorentzInner_lightConeVec_self, lorentzInner_smul_right, eq_comm, mul_eq_zero,
      or_iff_right hs.ne', lorentzInner_lightConeVec_eq_zero_iff] at hinner
    exact hinner.symm

/-- Equivariance of circle loci under circular mirror inversion:
`mirrorPoint M x ∈ (reflectCircle M C).locus ↔ x ∈ C.locus`. -/
@[simp]
theorem mirrorPoint_mem_reflectCircle_locus_iff (M C : OrientedGeneralizedCircle)
    (x : OnePoint ℂ) :
    mirrorPoint M x ∈ (reflectCircle M C).locus ↔ x ∈ C.locus := by
  obtain ⟨s, hs, hrefl⟩ := lorentzReflect_lightConeVec M x
  rw [mem_locus_iff_lorentzInner_lightConeVec, mem_locus_iff_lorentzInner_lightConeVec,
    toLorentzVec_reflectCircle_eq_lorentzReflect]
  have hpreserve := lorentzInner_lorentzReflect M C.toLorentzVec (lightConeVec x)
  rw [hrefl, lorentzInner_smul_right] at hpreserve
  rw [← hpreserve, mul_eq_zero, or_iff_right hs.ne']

/-! ### `SL(2, ℂ)` Möbius Action via `2 × 2` Hermitian Matrices -/

/-- The `2 × 2` Hermitian matrix of determinant `-1` representing `C`:
`Matrix.of ![![κ, -ξ], ![-conj ξ, κ̄]]`. -/
noncomputable def hermMat (C : OrientedGeneralizedCircle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (C.curvature : ℂ)
    | 0, 1 => -C.curvCenter
    | 1, 0 => -starRingEnd ℂ C.curvCenter
    | 1, 1 => (C.cocurvature : ℂ)

theorem hermMat_def (C : OrientedGeneralizedCircle) :
    C.hermMat = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (C.curvature : ℂ)
      | 0, 1 => -C.curvCenter
      | 1, 0 => -starRingEnd ℂ C.curvCenter
      | 1, 1 => (C.cocurvature : ℂ) := by
  rfl

@[simp] theorem hermMat_zero_zero (C : OrientedGeneralizedCircle) :
    C.hermMat 0 0 = (C.curvature : ℂ) := by rfl

@[simp] theorem hermMat_zero_one (C : OrientedGeneralizedCircle) :
    C.hermMat 0 1 = -C.curvCenter := by rfl

@[simp] theorem hermMat_one_zero (C : OrientedGeneralizedCircle) :
    C.hermMat 1 0 = -starRingEnd ℂ C.curvCenter := by rfl

@[simp] theorem hermMat_one_one (C : OrientedGeneralizedCircle) :
    C.hermMat 1 1 = (C.cocurvature : ℂ) := by rfl

@[simp]
theorem det_hermMat (C : OrientedGeneralizedCircle) : C.hermMat.det = -1 := by
  rw [Matrix.det_fin_two]
  have h := C.normSq_sub_mul
  have hmul : C.curvCenter * starRingEnd ℂ C.curvCenter = (Complex.normSq C.curvCenter : ℂ) :=
    Complex.mul_conj C.curvCenter
  simp only [hermMat_zero_zero, hermMat_zero_one, hermMat_one_zero, hermMat_one_one,
    neg_mul_neg, hmul]
  exact_mod_cast (by linarith : C.curvature * C.cocurvature - Complex.normSq C.curvCenter = -1)

@[simp]
theorem conjTranspose_hermMat (C : OrientedGeneralizedCircle) :
    C.hermMat.conjTranspose = C.hermMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

theorem hermMat_injective : Function.Injective hermMat := by
  intro C₁ C₂ h
  have h00 := congrArg (fun M ↦ (M 0 0).re) h
  have h01 := congrArg (fun M ↦ -M 0 1) h
  have h11 := congrArg (fun M ↦ (M 1 1).re) h
  ext
  · simpa using h00
  · simpa using h01
  · simpa using h11

/-- Scalar multiplication of `SL(2, ℂ)` on `OrientedGeneralizedCircle` via
`H(g • C) = (g⁻¹)ᴴ * H(C) * g⁻¹`. -/
noncomputable instance instSMulSL2C : SMul SL(2, ℂ) OrientedGeneralizedCircle where
  smul g C :=
    let A : Matrix (Fin 2) (Fin 2) ℂ := (g⁻¹ : SL(2, ℂ)).1
    let H : Matrix (Fin 2) (Fin 2) ℂ := A.conjTranspose * C.hermMat * A
    { curvature := (H 0 0).re
      curvCenter := -H 0 1
      cocurvature := (H 1 1).re
      normSq_sub_mul := by
        have hH_herm : H.conjTranspose = H := by
          simp [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        have hH_det : H.det = -1 := by
          have hdetA : A.det = 1 := (g⁻¹ : SL(2, ℂ)).2
          simp [H, Matrix.det_mul, Matrix.det_conjTranspose, hdetA]
        have h00 : (H 0 0 : ℂ) = ((H 0 0).re : ℂ) := by
          have hc := congrFun (congrFun hH_herm 0) 0
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at hc
          exact (Complex.conj_eq_iff_re.mp hc).symm
        have h11 : (H 1 1 : ℂ) = ((H 1 1).re : ℂ) := by
          have hc := congrFun (congrFun hH_herm 1) 1
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at hc
          exact (Complex.conj_eq_iff_re.mp hc).symm
        have h10 : H 1 0 = starRingEnd ℂ (H 0 1) := by
          have hc := congrFun (congrFun hH_herm 1) 0
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using hc.symm
        rw [Matrix.det_fin_two, h00, h11, h10, mul_comm (H 0 1),
          ← Complex.normSq_eq_conj_mul_self] at hH_det
        have hreal : (H 0 0).re * (H 1 1).re - Complex.normSq (H 0 1) = -1 := by
          exact_mod_cast hH_det
        rw [Complex.normSq_neg]
        linarith }

@[simp]
theorem hermMat_smul (g : SL(2, ℂ)) (C : OrientedGeneralizedCircle) :
    (g • C).hermMat =
      (g⁻¹ : SL(2, ℂ)).1.conjTranspose * C.hermMat * (g⁻¹ : SL(2, ℂ)).1 := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := (g⁻¹ : SL(2, ℂ)).1
  set H : Matrix (Fin 2) (Fin 2) ℂ := A.conjTranspose * C.hermMat * A
  have hH_herm : H.conjTranspose = H := by
    simp [H, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcurv : (g • C).curvature = (H 0 0).re := rfl
  have hcent : (g • C).curvCenter = -H 0 1 := rfl
  have hcoc : (g • C).cocurvature = (H 1 1).re := rfl
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · dsimp
    rw [hermMat_zero_zero, hcurv]
    have hc := congrFun (congrFun hH_herm 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hc
    exact Complex.conj_eq_iff_re.mp hc
  · dsimp
    rw [hermMat_zero_one, hcent]
    ring
  · dsimp
    rw [hermMat_one_zero, hcent, map_neg]
    have hc := congrFun (congrFun hH_herm 1) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hc
    linear_combination hc
  · dsimp
    rw [hermMat_one_one, hcoc]
    have hc := congrFun (congrFun hH_herm 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hc
    exact Complex.conj_eq_iff_re.mp hc

/-- Möbius `SL(2, ℂ)` action on `OrientedGeneralizedCircle`. -/
noncomputable instance instMulActionSL2C : MulAction SL(2, ℂ) OrientedGeneralizedCircle where
  one_smul C := hermMat_injective (by simp)
  mul_smul g₁ g₂ C := hermMat_injective (by
    simp [mul_inv_rev, Matrix.conjTranspose_mul, Matrix.mul_assoc])

private lemma trace_hermMat_mul_adjugate (C₁ C₂ : OrientedGeneralizedCircle) :
    Matrix.trace (C₁.hermMat * Matrix.adjugate C₂.hermMat) =
      ((-2 * C₁.inversiveInner C₂ : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    hermMat_zero_zero, hermMat_zero_one, hermMat_one_zero, hermMat_one_one, inversiveInner]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring

/-- The `SL(2, ℂ)` Möbius action preserves `inversiveInner`. -/
@[simp]
theorem inversiveInner_smul (g : SL(2, ℂ)) (C₁ C₂ : OrientedGeneralizedCircle) :
    (g • C₁).inversiveInner (g • C₂) = C₁.inversiveInner C₂ := by
  have htr : Matrix.trace ((g • C₁).hermMat * Matrix.adjugate (g • C₂).hermMat) =
      Matrix.trace (C₁.hermMat * Matrix.adjugate C₂.hermMat) := by
    set A : Matrix (Fin 2) (Fin 2) ℂ := (g⁻¹ : SL(2, ℂ)).1
    have hdetA : A.det = 1 := (g⁻¹ : SL(2, ℂ)).2
    have hdetAh : A.conjTranspose.det = 1 := by simp [Matrix.det_conjTranspose, hdetA]
    have hA_adj : A * Matrix.adjugate A = 1 := by simp [Matrix.mul_adjugate, hdetA]
    have hAh_adj : Matrix.adjugate A.conjTranspose * A.conjTranspose = 1 := by
      simp [Matrix.adjugate_mul, hdetAh]
    rw [hermMat_smul, hermMat_smul]
    simp only [Matrix.adjugate_mul_distrib]
    calc Matrix.trace ((A.conjTranspose * C₁.hermMat * A) *
            (Matrix.adjugate A * (Matrix.adjugate C₂.hermMat *
              Matrix.adjugate A.conjTranspose)))
        = Matrix.trace (A.conjTranspose *
            (C₁.hermMat * (A * Matrix.adjugate A) * Matrix.adjugate C₂.hermMat *
              Matrix.adjugate A.conjTranspose)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A.conjTranspose * (C₁.hermMat * Matrix.adjugate C₂.hermMat)) *
            Matrix.adjugate A.conjTranspose) := by
          rw [hA_adj, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Matrix.adjugate A.conjTranspose * A.conjTranspose) *
            (C₁.hermMat * Matrix.adjugate C₂.hermMat)) := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = Matrix.trace (C₁.hermMat * Matrix.adjugate C₂.hermMat) := by
          rw [hAh_adj, Matrix.one_mul]
  rw [trace_hermMat_mul_adjugate, trace_hermMat_mul_adjugate] at htr
  have hreal : -2 * (g • C₁).inversiveInner (g • C₂) = -2 * C₁.inversiveInner C₂ :=
    Complex.ofReal_injective htr
  linarith

@[simp]
theorem isOrientedTangent_smul_iff (g : SL(2, ℂ)) (C₁ C₂ : OrientedGeneralizedCircle) :
    (g • C₁).IsOrientedTangent (g • C₂) ↔ C₁.IsOrientedTangent C₂ := by
  simp [IsOrientedTangent]

@[simp]
theorem isOrthogonal_smul_iff (g : SL(2, ℂ)) (C₁ C₂ : OrientedGeneralizedCircle) :
    (g • C₁).IsOrthogonal (g • C₂) ↔ C₁.IsOrthogonal C₂ := by
  simp [IsOrthogonal]

private lemma mem_locus_iff_dotProduct_hermMat (C : OrientedGeneralizedCircle)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ v hv) ∈ C.locus ↔
      dotProduct (star v) (C.hermMat *ᵥ v) = 0 := by
  classical
  rw [OnePoint.equivProjectivization_symm_apply_mk]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by funext i; fin_cases i <;> assumption)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv1 h), infty_mem_locus_iff]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
      Complex.star_def, hv1, map_zero, mul_zero, add_zero, zero_mul,
      hermMat_zero_zero, hermMat_one_zero]
    have hmul : starRingEnd ℂ (v 0) * ((C.curvature : ℂ) * v 0) =
        (C.curvature : ℂ) * (Complex.normSq (v 0) : ℂ) := by
      rw [← mul_assoc, mul_comm (starRingEnd ℂ (v 0)), mul_assoc,
        mul_comm (starRingEnd ℂ (v 0)) (v 0), Complex.mul_conj]
    have hns_ne : (Complex.normSq (v 0) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hv0).ne'
    rw [hmul, mul_eq_zero, or_iff_left hns_ne, Complex.ofReal_eq_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv1), coe_mem_locus_iff, mem_carrier_iff]
    set z : ℂ := (v 1)⁻¹ * v 0
    have hv0 : v 0 = z * v 1 := by simp [z, mul_comm, hv1]
    have hexp : dotProduct (star v) (C.hermMat *ᵥ v) =
        (Complex.normSq (v 1) : ℂ) * (C.quadEval z : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
        Complex.star_def, hermMat_zero_zero, hermMat_zero_one, hermMat_one_zero, hermMat_one_one,
        hv0, map_mul]
      apply Complex.ext <;>
        simp [quadEval, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im] <;> ring
    have hns_ne : (Complex.normSq (v 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hv1).ne'
    rw [hexp, mul_eq_zero, or_iff_right hns_ne, Complex.ofReal_eq_zero]

/-- Locus equivariance under `SL(2, ℂ)`: `x ∈ (g • C).locus ↔ (g⁻¹ : PSL(2, ℂ)) • x ∈ C.locus`. -/
theorem mem_smul_locus_iff (g : SL(2, ℂ)) (C : OrientedGeneralizedCircle) (x : OnePoint ℂ) :
    x ∈ (g • C).locus ↔ ((g⁻¹ : SL(2, ℂ)) : PSL(2, ℂ)) • x ∈ C.locus := by
  classical
  rw [OnePoint.pslMk_smul]
  let p := OnePoint.equivProjectivization ℂ x
  let v : Fin 2 → ℂ := p.rep
  have hv : v ≠ 0 := p.rep_ne_zero
  have hvx : Projectivization.mk ℂ v hv = p := Projectivization.mk_rep p
  have hx : x = (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ v hv) := by
    rw [hvx]
    exact (Equiv.symm_apply_apply (OnePoint.equivProjectivization ℂ) x).symm
  let A : Matrix (Fin 2) (Fin 2) ℂ := (g⁻¹ : SL(2, ℂ)).1
  have hAv_ne : A *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have hinv : g.1 * A = 1 := Subtype.ext_iff.mp (mul_inv_cancel g)
    have hmul := congrArg (g.1 *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  have hgx : ((g⁻¹ : SL(2, ℂ)) : GL (Fin 2) ℂ) • x =
      (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ (A *ᵥ v) hAv_ne) := by
    rw [hx, OnePoint.equivProjectivization_symm_toGL_smul]
    rfl
  conv_lhs => rw [hx]
  rw [mem_locus_iff_dotProduct_hermMat (g • C) hv, hgx,
    mem_locus_iff_dotProduct_hermMat C hAv_ne, hermMat_smul]
  have hquad : dotProduct (star v) ((A.conjTranspose * C.hermMat * A) *ᵥ v) =
      dotProduct (star (A *ᵥ v)) (C.hermMat *ᵥ (A *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.isValue, Pi.star_apply, star_add, star_mul']
    ring
  rw [hquad]

theorem smul_mem_smul_locus_iff (g : SL(2, ℂ)) (C : OrientedGeneralizedCircle) (x : OnePoint ℂ) :
    ((g : SL(2, ℂ)) : PSL(2, ℂ)) • x ∈ (g • C).locus ↔ x ∈ C.locus := by
  classical
  rw [mem_smul_locus_iff]
  have hinv : ((g⁻¹ : SL(2, ℂ)) : PSL(2, ℂ)) * (g : PSL(2, ℂ)) = 1 := by
    rw [← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one]
  rw [← mul_smul, hinv, one_smul]

end OrientedGeneralizedCircle

end EuclideanGeometry
