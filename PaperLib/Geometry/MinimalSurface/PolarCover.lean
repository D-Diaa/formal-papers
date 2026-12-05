module

public import PaperLib.Geometry.MinimalSurface.Basic

/-!
# Polar Covering of the Punctured Plane

Universal polar covering `𝒫 = (0, ∞) × ℝ` of the punctured horizontal plane `ℝ² \ {0}`,
open planar annuli `A(r₁, r₂) = {x ∈ ℝ² | r₁ < ‖x‖ ∧ ‖x‖ < r₂}`, open and closed polar sector
rectangles, and three-dimensional cylindrical graph lifts `polarGraphPoint` and `polarGraphImage`,
bridged to `MinimalSurface.horizontalProj`, `MinimalSurface.heightCoord`,
`MinimalSurface.horizontalIncl`, `MinimalSurface.heightReflection`,
`MinimalSurface.cylindricalRadius`, and `TauCeti.graphImmersion`.

## Main declarations

- `MinimalSurface.puncturedPlane`: punctured horizontal plane `{x : ℝ² | x ≠ 0}`, openness,
  norm characterization, and positive/negative witnesses.
- `MinimalSurface.planarAnnulus`: open planar annulus `{x : ℝ² | r₁ < ‖x‖ ∧ ‖x‖ < r₂}`, bridge
  to `Metric.ball 0 r₂ \ Metric.closedBall 0 r₁`, monotonicity, radial scaling, exact
  nonemptiness/emptiness characterizations, and witnesses.
- `MinimalSurface.polarCover`: universal polar cover `{p : ℝ × ℝ | 0 < p.1}`, openness, angular
  translation invariance, and witnesses.
- `MinimalSurface.polarCoords`: polar parameterization `(ρ, θ) ↦ (ρ cos θ, ρ sin θ) ∈ ℝ²`, norms,
  inner product, deck-transformation periodicity, exact positive-radius fiber characterization
  `polarCoords_eq_iff`, surjectivity angle lift `exists_angle_polarCoords`, and sharpness witnesses
  at zero and negative radii.
- `MinimalSurface.polarMap`: uncurried covering map `p ↦ polarCoords p.1 p.2`, mapping properties
  (`polarMap_mapsTo_puncturedPlane`, `polarMap_surjOn_puncturedPlane`, `image_polarMap_polarCover`,
  `polarMap_mapsTo_annulus`, `image_polarMap_radialStrip`), continuity, and smoothness `C^n`.
- `MinimalSurface.polarDomain`, `MinimalSurface.polarClosedDomain`: open and compact polar sector
  rectangles `(r₁, r₂) × (θ₁, θ₂)` and `[r₁, r₂] × [θ₁, θ₂]`, inclusion into `polarCover`,
  injectivity of `polarMap` on sectors of angular width `≤ 2π`, and witnesses.
- `MinimalSurface.polarGraphPoint`, `MinimalSurface.polarGraphImage`: 3D cylindrical lift
  `(ρ cos θ, ρ sin θ, u (ρ, θ))` and its image over a polar domain, bridged to `horizontalProj`,
  `heightCoord`, `horizontalIncl`, `heightReflection`, `cylindricalRadius`,
  `TauCeti.graphImmersion`, regularity (`ContinuousOn`, `Continuous`, `ContDiffOn`, `ContDiff`),
  and compactness of lifted images.
-/

public section

namespace MinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Punctured horizontal plane `ℝ² \ {0}` -/

/-- The punctured horizontal plane `{x : ℝ² | x ≠ 0}`. -/
def puncturedPlane : Set ℝ² := {x : ℝ² | x ≠ 0}

/-- Unfolding identity for `puncturedPlane`. -/
theorem puncturedPlane_def : puncturedPlane = {x : ℝ² | x ≠ 0} := by rfl

/-- Membership characterization for `puncturedPlane`. -/
@[simp, grind =] theorem mem_puncturedPlane_iff {x : ℝ²} : x ∈ puncturedPlane ↔ x ≠ 0 := by rfl

/-- `puncturedPlane` equals the complement of `{0}` in `ℝ²`. -/
theorem puncturedPlane_eq_compl_singleton : puncturedPlane = ({0} : Set ℝ²)ᶜ := by ext x; simp

/-- A point belongs to `puncturedPlane` iff its Euclidean norm is strictly positive. -/
theorem mem_puncturedPlane_iff_norm_pos {x : ℝ²} : x ∈ puncturedPlane ↔ 0 < ‖x‖ := by
  simp [norm_pos_iff]

/-- Every point of `puncturedPlane` has strictly positive Euclidean norm. -/
theorem norm_pos_of_mem_puncturedPlane {x : ℝ²} (hx : x ∈ puncturedPlane) : 0 < ‖x‖ :=
  mem_puncturedPlane_iff_norm_pos.mp hx

/-- The punctured horizontal plane is open in `ℝ²`. -/
theorem isOpen_puncturedPlane : IsOpen puncturedPlane := by
  rw [puncturedPlane_eq_compl_singleton]; exact isClosed_singleton.isOpen_compl

/-- Negative witness: the origin does not belong to `puncturedPlane`. -/
theorem zero_notMem_puncturedPlane : (0 : ℝ²) ∉ puncturedPlane := by simp

/-- Positive witness: the first standard basis vector `e₀` belongs to `puncturedPlane`. -/
theorem single_zero_mem_puncturedPlane : EuclideanSpace.single 0 (1 : ℝ) ∈ puncturedPlane := by
  rw [mem_puncturedPlane_iff]; intro h; simpa using congrArg (fun v : ℝ² ↦ v 0) h

/-- The punctured horizontal plane is nonempty. -/
theorem nonempty_puncturedPlane : puncturedPlane.Nonempty :=
  ⟨EuclideanSpace.single 0 1, single_zero_mem_puncturedPlane⟩

/-! ### Open planar annulus `A(r₁, r₂)` -/

/-- The open planar annulus `{x : ℝ² | r₁ < ‖x‖ ∧ ‖x‖ < r₂}`. -/
def planarAnnulus (r₁ r₂ : ℝ) : Set ℝ² := {x : ℝ² | r₁ < ‖x‖ ∧ ‖x‖ < r₂}

/-- Unfolding identity for `planarAnnulus`. -/
theorem planarAnnulus_def (r₁ r₂ : ℝ) :
    planarAnnulus r₁ r₂ = {x : ℝ² | r₁ < ‖x‖ ∧ ‖x‖ < r₂} := by rfl

/-- Membership characterization for `planarAnnulus r₁ r₂`. -/
@[simp, grind =] theorem mem_planarAnnulus_iff {r₁ r₂ : ℝ} {x : ℝ²} :
    x ∈ planarAnnulus r₁ r₂ ↔ r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by rfl

/-- `planarAnnulus r₁ r₂` equals `Metric.ball 0 r₂ \ Metric.closedBall 0 r₁`. -/
theorem planarAnnulus_eq_diff_closedBall (r₁ r₂ : ℝ) :
    planarAnnulus r₁ r₂ = Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ := by ext x; simp [and_comm]

/-- For every `r₁, r₂ : ℝ`, the open planar annulus `planarAnnulus r₁ r₂` is open in `ℝ²`. -/
theorem isOpen_planarAnnulus (r₁ r₂ : ℝ) : IsOpen (planarAnnulus r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- When `0 ≤ r₁`, the annulus `planarAnnulus r₁ r₂` lies inside `puncturedPlane`. -/
theorem planarAnnulus_subset_puncturedPlane {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ : ℝ) :
    planarAnnulus r₁ r₂ ⊆ puncturedPlane :=
  fun _ hx ↦ mem_puncturedPlane_iff_norm_pos.mpr (hr₁.trans_lt hx.1)

/-- When `0 ≤ r₁`, every point in `planarAnnulus r₁ r₂` has strictly positive norm. -/
theorem norm_pos_of_mem_planarAnnulus {r₁ r₂ : ℝ} {x : ℝ²} (hr₁ : 0 ≤ r₁)
    (hx : x ∈ planarAnnulus r₁ r₂) : 0 < ‖x‖ := hr₁.trans_lt hx.1

/-- `planarAnnulus r₁ r₂` is contained in the open ball `Metric.ball 0 r₂`. -/
theorem planarAnnulus_subset_ball (r₁ r₂ : ℝ) : planarAnnulus r₁ r₂ ⊆ Metric.ball 0 r₂ :=
  fun _ hx ↦ by simpa using hx.2

/-- Monotonicity of `planarAnnulus` in the inner and outer radii. -/
theorem planarAnnulus_mono {r₁ r₂ s₁ s₂ : ℝ} (h₁ : s₁ ≤ r₁) (h₂ : r₂ ≤ s₂) :
    planarAnnulus r₁ r₂ ⊆ planarAnnulus s₁ s₂ :=
  fun _ hx ↦ ⟨h₁.trans_lt hx.1, hx.2.trans_le h₂⟩

/-- Exact nonemptiness criterion for `planarAnnulus r₁ r₂`: both `r₁ < r₂` and `0 < r₂` hold. -/
theorem planarAnnulus_nonempty_iff {r₁ r₂ : ℝ} :
    (planarAnnulus r₁ r₂).Nonempty ↔ r₁ < r₂ ∧ 0 < r₂ := by
  refine ⟨fun ⟨x, h1, h2⟩ ↦ ⟨h1.trans h2, (norm_nonneg x).trans_lt h2⟩, fun ⟨h12, h2⟩ ↦ ?_⟩
  let c : ℝ := (max r₁ 0 + r₂) / 2
  have hmax : max r₁ 0 < r₂ := max_lt h12 h2
  have hc_pos : 0 < c := by dsimp [c]; linarith [le_max_right r₁ 0]
  refine ⟨EuclideanSpace.single 0 c, ?_, ?_⟩ <;>
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hc_pos] <;>
    dsimp [c] <;> linarith [le_max_left r₁ 0]

/-- Exact emptiness criterion for `planarAnnulus r₁ r₂`. -/
theorem planarAnnulus_eq_empty_iff {r₁ r₂ : ℝ} :
    planarAnnulus r₁ r₂ = ∅ ↔ r₂ ≤ r₁ ∨ r₂ ≤ 0 := by
  rw [← Set.not_nonempty_iff_eq_empty, planarAnnulus_nonempty_iff, not_and_or, not_lt, not_lt]

/-- If `r₂ ≤ r₁`, then `planarAnnulus r₁ r₂` is empty. -/
theorem planarAnnulus_eq_empty_of_le {r₁ r₂ : ℝ} (h : r₂ ≤ r₁) : planarAnnulus r₁ r₂ = ∅ :=
  planarAnnulus_eq_empty_iff.mpr (Or.inl h)

/-- If `r₂ ≤ 0`, then `planarAnnulus r₁ r₂` is empty because norms are nonnegative. -/
theorem planarAnnulus_eq_empty_of_nonpos {r₁ r₂ : ℝ} (h : r₂ ≤ 0) : planarAnnulus r₁ r₂ = ∅ :=
  planarAnnulus_eq_empty_iff.mpr (Or.inr h)

/-- `planarAnnulus r₁ r₂` is symmetric under negation. -/
theorem neg_mem_planarAnnulus_iff {r₁ r₂ : ℝ} {x : ℝ²} :
    -x ∈ planarAnnulus r₁ r₂ ↔ x ∈ planarAnnulus r₁ r₂ := by simp

/-- Scaling an open planar annulus by any nonzero scalar `c ≠ 0` scales radii by `|c|`. -/
theorem smul_mem_planarAnnulus_iff {c r₁ r₂ : ℝ} (hc : c ≠ 0) {x : ℝ²} :
    c • x ∈ planarAnnulus (|c| * r₁) (|c| * r₂) ↔ x ∈ planarAnnulus r₁ r₂ := by
  simp only [mem_planarAnnulus_iff, norm_smul, Real.norm_eq_abs,
    mul_lt_mul_iff_right₀ (abs_pos.mpr hc)]

/-- Positive scaling of an open planar annulus `A(r₁, r₂)` for `0 < c`. -/
theorem smul_mem_planarAnnulus_iff_of_pos {c r₁ r₂ : ℝ} (hc : 0 < c) {x : ℝ²} :
    c • x ∈ planarAnnulus (c * r₁) (c * r₂) ↔ x ∈ planarAnnulus r₁ r₂ := by
  simpa [abs_of_pos hc] using smul_mem_planarAnnulus_iff hc.ne'

/-- Negative witness: for `0 ≤ r₁`, the origin never belongs to `planarAnnulus r₁ r₂`. -/
theorem zero_notMem_planarAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) : (0 : ℝ²) ∉ planarAnnulus r₁ r₂ := by
  simp [hr₁]

/-- An axis vector `c • e₀` belongs to `planarAnnulus r₁ r₂` whenever `r₁ < |c| < r₂`. -/
theorem single_zero_mem_planarAnnulus {r₁ r₂ c : ℝ} (h₁ : r₁ < |c|) (h₂ : |c| < r₂) :
    EuclideanSpace.single 0 c ∈ planarAnnulus r₁ r₂ := by
  simpa [PiLp.norm_single] using And.intro h₁ h₂

/-- Concrete positive witness: `(3 / 2) • e₀ ∈ planarAnnulus 1 2`. -/
theorem witness_planarAnnulus_mem : EuclideanSpace.single 0 (3 / 2 : ℝ) ∈ planarAnnulus 1 2 :=
  single_zero_mem_planarAnnulus (by norm_num) (by norm_num)

/-- Concrete negative witness: `0 ∉ planarAnnulus 1 2` and `2 • e₀ ∉ planarAnnulus 1 2`. -/
theorem witness_planarAnnulus_notMem :
    (0 : ℝ²) ∉ planarAnnulus 1 2 ∧ EuclideanSpace.single 0 (2 : ℝ) ∉ planarAnnulus 1 2 :=
  ⟨zero_notMem_planarAnnulus zero_le_one, by simp [PiLp.norm_single]⟩

/-! ### Universal polar cover `𝒫 = (0, ∞) × ℝ` -/

/-- The universal polar cover `{p : ℝ × ℝ | 0 < p.1}` of the punctured plane. -/
def polarCover : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1}

/-- Unfolding identity for `polarCover`. -/
theorem polarCover_def : polarCover = {p : ℝ × ℝ | 0 < p.1} := by rfl

/-- Membership characterization for `polarCover`. -/
@[simp, grind =] theorem mem_polarCover_iff {p : ℝ × ℝ} : p ∈ polarCover ↔ 0 < p.1 := by rfl

/-- `polarCover` equals the Cartesian product `(0, ∞) × ℝ`. -/
theorem polarCover_eq_prod : polarCover = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by ext p; simp

/-- The universal polar cover is open in `ℝ × ℝ`. -/
theorem isOpen_polarCover : IsOpen polarCover := isOpen_lt continuous_const continuous_fst

/-- Shifting the angular coordinate preserves membership in `polarCover`. -/
theorem shift_mem_polarCover_iff {p : ℝ × ℝ} (c : ℝ) :
    (p.1, p.2 + c) ∈ polarCover ↔ p ∈ polarCover := by simp

/-- The universal polar cover is nonempty. -/
theorem nonempty_polarCover : polarCover.Nonempty := ⟨(1, 0), by norm_num [mem_polarCover_iff]⟩

/-- Concrete positive witness: `(1, 0) ∈ polarCover`. -/
theorem witness_polarCover_mem : ((1 : ℝ), (0 : ℝ)) ∈ polarCover := by
  rw [mem_polarCover_iff]; exact zero_lt_one

/-- Concrete negative witness: `(0, 0) ∉ polarCover`. -/
theorem witness_polarCover_notMem : ((0 : ℝ), (0 : ℝ)) ∉ polarCover := by
  rw [mem_polarCover_iff]; exact lt_irrefl 0

/-! ### Polar coordinate parameterization `polarCoords` -/

/-- Polar coordinate parameterization `(ρ, θ) ↦ (ρ cos θ, ρ sin θ)` into `ℝ²`. -/
noncomputable def polarCoords (ρ θ : ℝ) : ℝ² :=
  WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ]

/-- Unfolding identity for `polarCoords`. -/
theorem polarCoords_def (ρ θ : ℝ) :
    polarCoords ρ θ = WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ] := by rfl

/-- First coordinate of `polarCoords ρ θ`. -/
@[simp, grind =] theorem polarCoords_apply_zero (ρ θ : ℝ) :
    polarCoords ρ θ 0 = ρ * Real.cos θ := by rfl

/-- Second coordinate of `polarCoords ρ θ`. -/
@[simp, grind =] theorem polarCoords_apply_one (ρ θ : ℝ) :
    polarCoords ρ θ 1 = ρ * Real.sin θ := by rfl

/-- Zero radius collapses `polarCoords 0 θ` to the origin `0 ∈ ℝ²`. -/
@[simp, grind =] theorem polarCoords_zero_left (θ : ℝ) : polarCoords 0 θ = 0 := by
  ext i; fin_cases i <;> simp

/-- Angle `0` places `polarCoords ρ 0` on the horizontal axis `ρ • e₀`. -/
theorem polarCoords_zero_right (ρ : ℝ) : polarCoords ρ 0 = EuclideanSpace.single 0 ρ := by
  ext i; fin_cases i <;> simp

/-- Angle `π / 2` places `polarCoords ρ (π / 2)` on the vertical axis `ρ • e₁`. -/
theorem polarCoords_pi_div_two (ρ : ℝ) :
    polarCoords ρ (Real.pi / 2) = EuclideanSpace.single 1 ρ := by ext i; fin_cases i <;> simp

/-- Angle `π` places `polarCoords ρ π` at `(-ρ) • e₀`. -/
theorem polarCoords_pi (ρ : ℝ) : polarCoords ρ Real.pi = EuclideanSpace.single 0 (-ρ) := by
  ext i; fin_cases i <;> simp

/-- Scalar multiplication scales the radial argument of `polarCoords`. -/
theorem polarCoords_mul_left (c ρ θ : ℝ) : polarCoords (c * ρ) θ = c • polarCoords ρ θ := by
  ext i; fin_cases i <;> simp [mul_assoc]

/-- Negating the radial coordinate negates `polarCoords ρ θ`. -/
@[simp, grind =] theorem polarCoords_neg_left (ρ θ : ℝ) :
    polarCoords (-ρ) θ = -polarCoords ρ θ := by ext i; fin_cases i <;> simp

/-- Shifting the angle by `π` negates `polarCoords ρ θ`. -/
theorem polarCoords_add_pi (ρ θ : ℝ) : polarCoords ρ (θ + Real.pi) = -polarCoords ρ θ := by
  ext i; fin_cases i <;> simp

/-- Squared Euclidean norm of `polarCoords ρ θ` equals `ρ ^ 2`. -/
theorem norm_polarCoords_sq (ρ θ : ℝ) : ‖polarCoords ρ θ‖ ^ 2 = ρ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [polarCoords_apply_zero, polarCoords_apply_one]
  calc
    (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
        = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- The Euclidean norm of `polarCoords ρ θ` equals `|ρ|`. -/
@[simp, grind =] theorem norm_polarCoords (ρ θ : ℝ) : ‖polarCoords ρ θ‖ = |ρ| := by
  calc
    ‖polarCoords ρ θ‖ = √(‖polarCoords ρ θ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = √(ρ ^ 2) := by rw [norm_polarCoords_sq]
    _ = |ρ| := Real.sqrt_sq_eq_abs ρ

/-- For `ρ ≥ 0`, the Euclidean norm of `polarCoords ρ θ` equals `ρ`. -/
theorem norm_polarCoords_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ‖polarCoords ρ θ‖ = ρ := by
  rw [norm_polarCoords, abs_of_nonneg hρ]

/-- `polarCoords ρ θ = 0` holds if and only if `ρ = 0`. -/
theorem polarCoords_eq_zero_iff {ρ : ℝ} (θ : ℝ) : polarCoords ρ θ = 0 ↔ ρ = 0 := by
  rw [← norm_eq_zero, norm_polarCoords, abs_eq_zero]

/-- For `ρ > 0`, `polarCoords ρ θ` is nonzero, so it lies in `puncturedPlane`. -/
theorem polarCoords_ne_zero_of_pos {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) : polarCoords ρ θ ≠ 0 :=
  (polarCoords_eq_zero_iff θ).not.mpr hρ.ne'

/-- Euclidean inner product of two vectors in polar coordinates. -/
theorem inner_polarCoords (ρ₁ θ₁ ρ₂ θ₂ : ℝ) :
    inner ℝ (polarCoords ρ₁ θ₁) (polarCoords ρ₂ θ₂) = ρ₁ * ρ₂ * Real.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [polarCoords_apply_zero, polarCoords_apply_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Deck transformation periodicity: shifting `θ` by `2π` preserves `polarCoords`. -/
@[simp, grind =] theorem polarCoords_add_two_pi (ρ θ : ℝ) :
    polarCoords ρ (θ + 2 * Real.pi) = polarCoords ρ θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Deck transformation periodicity: subtracting `2π` from `θ` preserves `polarCoords`. -/
@[simp, grind =] theorem polarCoords_sub_two_pi (ρ θ : ℝ) :
    polarCoords ρ (θ - 2 * Real.pi) = polarCoords ρ θ := by
  ext i; fin_cases i <;> simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi]

/-- Deck transformation periodicity under arbitrary integer multiples of `2π`. -/
theorem polarCoords_add_int_mul_two_pi (ρ θ : ℝ) (k : ℤ) :
    polarCoords ρ (θ + k * (2 * Real.pi)) = polarCoords ρ θ := by
  ext i; fin_cases i
  · simp [Real.cos_periodic.int_mul k θ]
  · simp [Real.sin_periodic.int_mul k θ]

/-- Exact fiber characterization of `polarCoords` on `polarCover`: for `ρ₁, ρ₂ > 0`, two polar
points map to the same point in `ℝ²` iff `ρ₁ = ρ₂` and `θ₂ - θ₁ ∈ 2πℤ`. -/
theorem polarCoords_eq_iff {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) {θ₁ θ₂ : ℝ} :
    polarCoords ρ₁ θ₁ = polarCoords ρ₂ θ₂ ↔
      ρ₁ = ρ₂ ∧ ∃ k : ℤ, θ₂ = θ₁ + k * (2 * Real.pi) := by
  constructor
  · intro h
    have hρ : ρ₁ = ρ₂ := by
      have hn := congrArg norm h
      rwa [norm_polarCoords_of_nonneg hρ₁.le, norm_polarCoords_of_nonneg hρ₂.le] at hn
    subst hρ
    have hcos : Real.cos θ₁ = Real.cos θ₂ :=
      mul_left_cancel₀ hρ₁.ne' (congrArg (fun x : ℝ² ↦ x 0) h)
    have hsin : Real.sin θ₁ = Real.sin θ₂ :=
      mul_left_cancel₀ hρ₁.ne' (congrArg (fun x : ℝ² ↦ x 1) h)
    have hsub : Real.cos (θ₂ - θ₁) = 1 := by
      rw [Real.cos_sub, ← hcos, ← hsin]
      simpa [sq] using Real.cos_sq_add_sin_sq θ₁
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (θ₂ - θ₁)).mp hsub
    exact ⟨rfl, k, by linarith⟩
  · rintro ⟨rfl, k, rfl⟩; exact (polarCoords_add_int_mul_two_pi ρ₁ θ₁ k).symm

/-- Every nonzero point `x ∈ ℝ²` admits a polar angle `θ ∈ (-π, π]` with `polarCoords ‖x‖ θ = x`. -/
theorem exists_angle_polarCoords {x : ℝ²} (hx : x ≠ 0) :
    ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi, polarCoords ‖x‖ θ = x := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hnorm : ‖z‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hz : z ≠ 0 := fun h0 ↦ hx (norm_eq_zero.mp (by rw [← hnorm, h0, norm_zero]))
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, ?_⟩
  ext i; fin_cases i
  · change polarCoords ‖x‖ z.arg 0 = x 0
    rw [polarCoords_apply_zero, ← hnorm, Complex.cos_arg hz]; exact mul_div_cancel₀ z.re hzn
  · change polarCoords ‖x‖ z.arg 1 = x 1
    rw [polarCoords_apply_one, ← hnorm, Complex.sin_arg]; exact mul_div_cancel₀ z.im hzn

/-- Sharpness witness for `polarCoords_eq_iff` at zero radius: `polarCoords 0 0 = 0` and
`polarCoords 0 1 = 0`, yet `1 ∉ 2πℤ`, so the fiber equivalence fails at `ρ = 0`. -/
theorem witness_polarCoords_zero_radius_nonunique :
    polarCoords 0 0 = 0 ∧ polarCoords 0 1 = 0 ∧
      ¬∃ k : ℤ, (1 : ℝ) = 0 + k * (2 * Real.pi) := by
  refine ⟨polarCoords_zero_left 0, polarCoords_zero_left 1, ?_⟩
  rintro ⟨k, hk⟩
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith [Real.two_le_pi]
  · norm_num at hk
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith [Real.two_le_pi]

/-- Sharpness witness for `polarCoords_eq_iff` at negative radius: `(-1, 0)` and `(1, π)` share
the same image despite distinct radial coordinates. -/
theorem witness_polarCoords_neg_radius_antipodal :
    polarCoords (-1) 0 = polarCoords 1 Real.pi ∧ (-1 : ℝ) ≠ 1 :=
  ⟨by ext i; fin_cases i <;> simp, by norm_num⟩

/-! ### Uncurried polar covering map `polarMap` -/

/-- Uncurried polar covering map `p = (ρ, θ) ↦ polarCoords ρ θ` from `ℝ × ℝ` to `ℝ²`. -/
noncomputable def polarMap (p : ℝ × ℝ) : ℝ² := polarCoords p.1 p.2

/-- Unfolding identity for `polarMap`. -/
theorem polarMap_def : polarMap = fun p : ℝ × ℝ ↦ polarCoords p.1 p.2 := by rfl

/-- Pointwise evaluation formula for `polarMap`. -/
@[simp, grind =] theorem polarMap_apply (p : ℝ × ℝ) : polarMap p = polarCoords p.1 p.2 := by rfl

/-- The Euclidean norm of `polarMap p` equals `|p.1|`. -/
theorem norm_polarMap (p : ℝ × ℝ) : ‖polarMap p‖ = |p.1| := norm_polarCoords p.1 p.2

/-- For `0 ≤ p.1`, the Euclidean norm of `polarMap p` equals `p.1`. -/
theorem norm_polarMap_of_nonneg {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ‖polarMap p‖ = p.1 :=
  norm_polarCoords_of_nonneg hp p.2

/-- Fiber characterization of `polarMap` on `polarCover`. -/
theorem polarMap_eq_iff {p q : ℝ × ℝ} (hp : p ∈ polarCover) (hq : q ∈ polarCover) :
    polarMap p = polarMap q ↔ p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k * (2 * Real.pi) :=
  polarCoords_eq_iff hp hq

/-- `polarMap` maps the universal polar cover into `puncturedPlane`. -/
theorem polarMap_mapsTo_puncturedPlane : Set.MapsTo polarMap polarCover puncturedPlane :=
  fun _ hp ↦ polarCoords_ne_zero_of_pos hp _

/-- `polarMap` surjects from the universal polar cover onto `puncturedPlane`. -/
theorem polarMap_surjOn_puncturedPlane : Set.SurjOn polarMap polarCover puncturedPlane := by
  intro x hx
  obtain ⟨θ, _, hθ⟩ := exists_angle_polarCoords hx
  exact ⟨(‖x‖, θ), norm_pos_of_mem_puncturedPlane hx, hθ⟩

/-- The image of `polarCover` under `polarMap` is exactly `puncturedPlane`. -/
theorem image_polarMap_polarCover : polarMap '' polarCover = puncturedPlane :=
  Set.Subset.antisymm polarMap_mapsTo_puncturedPlane.image_subset polarMap_surjOn_puncturedPlane

/-- The polar covering map `polarMap` is smooth (`ContDiff ℝ n` for every order `n`). -/
theorem contDiff_polarMap {n : WithTop ℕ∞} : ContDiff ℝ n polarMap := by
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)
  · exact contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)

/-- The polar covering map `polarMap` is continuous on `ℝ × ℝ`. -/
theorem continuous_polarMap : Continuous polarMap := (contDiff_polarMap (n := 0)).continuous

/-! ### Open and closed polar sector domains -/

/-- Open polar coordinate rectangle `(r₁, r₂) × (θ₁, θ₂) ⊂ ℝ × ℝ`. -/
def polarDomain (r₁ r₂ θ₁ θ₂ : ℝ) : Set (ℝ × ℝ) := Set.Ioo r₁ r₂ ×ˢ Set.Ioo θ₁ θ₂

/-- Unfolding identity for `polarDomain`. -/
theorem polarDomain_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarDomain r₁ r₂ θ₁ θ₂ = Set.Ioo r₁ r₂ ×ˢ Set.Ioo θ₁ θ₂ := by rfl

/-- Membership characterization for `polarDomain r₁ r₂ θ₁ θ₂`. -/
@[simp, grind =] theorem mem_polarDomain_iff {r₁ r₂ θ₁ θ₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ polarDomain r₁ r₂ θ₁ θ₂ ↔ r₁ < p.1 ∧ p.1 < r₂ ∧ θ₁ < p.2 ∧ p.2 < θ₂ := by
  simp only [polarDomain_def, Set.mem_prod, Set.mem_Ioo, and_assoc]

/-- Every open polar sector rectangle `polarDomain r₁ r₂ θ₁ θ₂` is open in `ℝ × ℝ`. -/
theorem isOpen_polarDomain (r₁ r₂ θ₁ θ₂ : ℝ) : IsOpen (polarDomain r₁ r₂ θ₁ θ₂) :=
  isOpen_Ioo.prod isOpen_Ioo

/-- When `0 ≤ r₁`, `polarDomain r₁ r₂ θ₁ θ₂` is contained in `polarCover`. -/
theorem polarDomain_subset_polarCover {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ θ₁ θ₂ : ℝ) :
    polarDomain r₁ r₂ θ₁ θ₂ ⊆ polarCover := fun _ hp ↦ hr₁.trans_lt hp.1.1

/-- Monotonicity of `polarDomain` in its radial and angular endpoints. -/
theorem polarDomain_mono {r₁ r₂ s₁ s₂ θ₁ θ₂ φ₁ φ₂ : ℝ} (hr₁ : s₁ ≤ r₁) (hr₂ : r₂ ≤ s₂)
    (hθ₁ : φ₁ ≤ θ₁) (hθ₂ : θ₂ ≤ φ₂) :
    polarDomain r₁ r₂ θ₁ θ₂ ⊆ polarDomain s₁ s₂ φ₁ φ₂ :=
  Set.prod_mono (Set.Ioo_subset_Ioo hr₁ hr₂) (Set.Ioo_subset_Ioo hθ₁ hθ₂)

/-- Exact nonemptiness criterion for `polarDomain r₁ r₂ θ₁ θ₂`. -/
theorem polarDomain_nonempty_iff {r₁ r₂ θ₁ θ₂ : ℝ} :
    (polarDomain r₁ r₂ θ₁ θ₂).Nonempty ↔ r₁ < r₂ ∧ θ₁ < θ₂ := by
  rw [polarDomain_def, Set.prod_nonempty_iff, Set.nonempty_Ioo, Set.nonempty_Ioo]

/-- `polarMap` maps an open polar sheet `(r₁, r₂) × (θ₁, θ₂)` with `0 ≤ r₁` into the open planar
annulus `planarAnnulus r₁ r₂`. -/
theorem polarMap_mapsTo_annulus {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    Set.MapsTo polarMap (polarDomain r₁ r₂ θ₁ θ₂) (planarAnnulus r₁ r₂) := fun _ hp ↦ by
  rw [mem_planarAnnulus_iff, norm_polarMap_of_nonneg (hr₁.trans hp.1.1.le)]; exact hp.1

/-- When `0 ≤ r₁`, the image of the full radial strip `(r₁, r₂) × ℝ` under `polarMap` is
precisely the open planar annulus `planarAnnulus r₁ r₂`. -/
theorem image_polarMap_radialStrip {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    polarMap '' (Set.Ioo r₁ r₂ ×ˢ Set.univ) = planarAnnulus r₁ r₂ := by
  ext x
  refine ⟨fun ⟨p, ⟨⟨h1, h2⟩, _⟩, hp⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hp, mem_planarAnnulus_iff, norm_polarMap_of_nonneg (hr₁.trans h1.le)]; exact ⟨h1, h2⟩
  · obtain ⟨θ, _, hθ⟩ := exists_angle_polarCoords (planarAnnulus_subset_puncturedPlane hr₁ r₂ hx)
    exact ⟨(‖x‖, θ), ⟨⟨hx.1, hx.2⟩, trivial⟩, hθ⟩

/-- On any open polar sector with `0 ≤ r₁` and angular width `θ₂ - θ₁ ≤ 2π`, the covering map
`polarMap` is injective. -/
theorem polarMap_injOn_polarDomain {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hwidth : θ₂ - θ₁ ≤ 2 * Real.pi) : Set.InjOn polarMap (polarDomain r₁ r₂ θ₁ θ₂) := by
  intro p hp q hq heq
  obtain ⟨hρ, k, hk⟩ := (polarMap_eq_iff (polarDomain_subset_polarCover hr₁ r₂ θ₁ θ₂ hp)
    (polarDomain_subset_polarCover hr₁ r₂ θ₁ θ₂ hq)).mp heq
  rw [mem_polarDomain_iff] at hp hq
  have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk_gt : (-1 : ℝ) < k := by nlinarith
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : -1 < k := by exact_mod_cast hk_gt
    omega
  subst hk0; exact Prod.ext hρ (by simpa using hk.symm)

/-- Concrete positive witness: `(1, 0) ∈ polarDomain 0 2 (-1) 1`. -/
theorem witness_polarDomain_mem : ((1 : ℝ), (0 : ℝ)) ∈ polarDomain 0 2 (-1) 1 := by
  rw [mem_polarDomain_iff]; norm_num

/-- Concrete negative witness: `(0, 0) ∉ polarDomain 0 2 (-1) 1`. -/
theorem witness_polarDomain_notMem : ((0 : ℝ), (0 : ℝ)) ∉ polarDomain 0 2 (-1) 1 := by
  rw [mem_polarDomain_iff]; norm_num

/-- Closed polar coordinate rectangle `[r₁, r₂] × [θ₁, θ₂] ⊂ ℝ × ℝ`. -/
def polarClosedDomain (r₁ r₂ θ₁ θ₂ : ℝ) : Set (ℝ × ℝ) := Set.Icc r₁ r₂ ×ˢ Set.Icc θ₁ θ₂

/-- Unfolding identity for `polarClosedDomain`. -/
theorem polarClosedDomain_def (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarClosedDomain r₁ r₂ θ₁ θ₂ = Set.Icc r₁ r₂ ×ˢ Set.Icc θ₁ θ₂ := by rfl

/-- Membership characterization for `polarClosedDomain r₁ r₂ θ₁ θ₂`. -/
@[simp, grind =] theorem mem_polarClosedDomain_iff {r₁ r₂ θ₁ θ₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ polarClosedDomain r₁ r₂ θ₁ θ₂ ↔ r₁ ≤ p.1 ∧ p.1 ≤ r₂ ∧ θ₁ ≤ p.2 ∧ p.2 ≤ θ₂ := by
  simp only [polarClosedDomain_def, Set.mem_prod, Set.mem_Icc, and_assoc]

/-- Every closed polar sector rectangle `polarClosedDomain r₁ r₂ θ₁ θ₂` is compact in `ℝ × ℝ`. -/
theorem isCompact_polarClosedDomain (r₁ r₂ θ₁ θ₂ : ℝ) :
    IsCompact (polarClosedDomain r₁ r₂ θ₁ θ₂) := isCompact_Icc.prod isCompact_Icc

/-- Every closed polar sector rectangle `polarClosedDomain r₁ r₂ θ₁ θ₂` is closed in `ℝ × ℝ`. -/
theorem isClosed_polarClosedDomain (r₁ r₂ θ₁ θ₂ : ℝ) :
    IsClosed (polarClosedDomain r₁ r₂ θ₁ θ₂) := isClosed_Icc.prod isClosed_Icc

/-- The open polar sector rectangle is contained in the closed one. -/
theorem polarDomain_subset_polarClosedDomain (r₁ r₂ θ₁ θ₂ : ℝ) :
    polarDomain r₁ r₂ θ₁ θ₂ ⊆ polarClosedDomain r₁ r₂ θ₁ θ₂ :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

/-- When `0 < r₁`, the closed polar rectangle `polarClosedDomain r₁ r₂ θ₁ θ₂` lies in
`polarCover`. -/
theorem polarClosedDomain_subset_polarCover {r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ θ₁ θ₂ : ℝ) :
    polarClosedDomain r₁ r₂ θ₁ θ₂ ⊆ polarCover := fun _ hp ↦ hr₁.trans_le hp.1.1

/-- Monotonicity of `polarClosedDomain` in its radial and angular endpoints. -/
theorem polarClosedDomain_mono {r₁ r₂ s₁ s₂ θ₁ θ₂ φ₁ φ₂ : ℝ} (hr₁ : s₁ ≤ r₁) (hr₂ : r₂ ≤ s₂)
    (hθ₁ : φ₁ ≤ θ₁) (hθ₂ : θ₂ ≤ φ₂) :
    polarClosedDomain r₁ r₂ θ₁ θ₂ ⊆ polarClosedDomain s₁ s₂ φ₁ φ₂ :=
  Set.prod_mono (Set.Icc_subset_Icc hr₁ hr₂) (Set.Icc_subset_Icc hθ₁ hθ₂)

/-- Exact nonemptiness criterion for `polarClosedDomain r₁ r₂ θ₁ θ₂`. -/
theorem polarClosedDomain_nonempty_iff {r₁ r₂ θ₁ θ₂ : ℝ} :
    (polarClosedDomain r₁ r₂ θ₁ θ₂).Nonempty ↔ r₁ ≤ r₂ ∧ θ₁ ≤ θ₂ := by
  rw [polarClosedDomain_def, Set.prod_nonempty_iff, Set.nonempty_Icc, Set.nonempty_Icc]

/-- Sharpness witness for `polarClosedDomain_subset_polarCover`: strict positivity `0 < r₁` cannot
be relaxed to `0 ≤ r₁`, as `(0, 0) ∈ polarClosedDomain 0 1 0 1` fails to lie in `polarCover`. -/
theorem polarClosedDomain_not_subset_polarCover_zero :
    ¬polarClosedDomain 0 1 0 1 ⊆ polarCover := fun h ↦
  witness_polarCover_notMem (h (by rw [mem_polarClosedDomain_iff]; norm_num))

/-- Concrete positive witness: `(1, 0) ∈ polarClosedDomain 1 2 (-1) 1`. -/
theorem witness_polarClosedDomain_mem : ((1 : ℝ), (0 : ℝ)) ∈ polarClosedDomain 1 2 (-1) 1 := by
  rw [mem_polarClosedDomain_iff]; norm_num

/-- Concrete negative witness: `(0, 0) ∉ polarClosedDomain 1 2 (-1) 1`. -/
theorem witness_polarClosedDomain_notMem : ((0 : ℝ), (0 : ℝ)) ∉ polarClosedDomain 1 2 (-1) 1 := by
  rw [mem_polarClosedDomain_iff]; norm_num

/-! ### Three-dimensional cylindrical graph lifts -/

/-- Three-dimensional lift `(ρ cos θ, ρ sin θ, u (ρ, θ)) ∈ ℝ³` of a function `u : ℝ × ℝ → ℝ`
in polar coordinates. -/
noncomputable def polarGraphPoint (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ, u (ρ, θ)]

/-- Unfolding identity for `polarGraphPoint`. -/
theorem polarGraphPoint_def (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    polarGraphPoint u ρ θ = WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ, u (ρ, θ)] := by rfl

/-- First coordinate of `polarGraphPoint u ρ θ`. -/
@[simp, grind =] theorem polarGraphPoint_apply_zero (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    polarGraphPoint u ρ θ 0 = ρ * Real.cos θ := by rfl

/-- Second coordinate of `polarGraphPoint u ρ θ`. -/
@[simp, grind =] theorem polarGraphPoint_apply_one (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    polarGraphPoint u ρ θ 1 = ρ * Real.sin θ := by rfl

/-- Third coordinate of `polarGraphPoint u ρ θ`. -/
@[simp, grind =] theorem polarGraphPoint_apply_two (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    polarGraphPoint u ρ θ 2 = u (ρ, θ) := by rfl

/-- Orthogonal horizontal projection of `polarGraphPoint u ρ θ` recovers `polarCoords ρ θ`. -/
@[simp, grind =] theorem horizontalProj_polarGraphPoint (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    horizontalProj (polarGraphPoint u ρ θ) = polarCoords ρ θ := by ext i; fin_cases i <;> simp

/-- The vertical height coordinate of `polarGraphPoint u ρ θ` equals `u (ρ, θ)`. -/
theorem heightCoord_polarGraphPoint (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    heightCoord (polarGraphPoint u ρ θ) = u (ρ, θ) := by simp

/-- The cylindrical radius of `polarGraphPoint u ρ θ` equals `|ρ|`. -/
@[simp, grind =] theorem cylindricalRadius_polarGraphPoint (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    cylindricalRadius (polarGraphPoint u ρ θ) = |ρ| := by
  rw [cylindricalRadius_def, horizontalProj_polarGraphPoint, norm_polarCoords]

/-- For `ρ ≥ 0`, the cylindrical radius of `polarGraphPoint u ρ θ` equals `ρ`. -/
theorem cylindricalRadius_polarGraphPoint_of_nonneg (u : ℝ × ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θ : ℝ) : cylindricalRadius (polarGraphPoint u ρ θ) = ρ := by
  rw [cylindricalRadius_polarGraphPoint, abs_of_nonneg hρ]

/-- Vertical reflection sends the polar graph of `u` to the polar graph of `-u`. -/
@[simp, grind =] theorem heightReflection_polarGraphPoint (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    heightReflection (polarGraphPoint u ρ θ) = polarGraphPoint (-u) ρ θ := by
  ext j; fin_cases j <;> simp

/-- Orthogonal cylindrical decomposition of `polarGraphPoint u ρ θ`. -/
theorem polarGraphPoint_eq_horizontalIncl_add (u : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    polarGraphPoint u ρ θ =
      horizontalIncl (polarCoords ρ θ) + u (ρ, θ) • EuclideanSpace.single 2 1 := by
  simpa [heightCoord_polarGraphPoint] using
    eq_horizontalIncl_add_heightCoord (polarGraphPoint u ρ θ)

/-- When `u (ρ, θ) = f (polarCoords ρ θ)`, `polarGraphPoint u ρ θ` coincides with
`TauCeti.graphImmersion f (polarCoords ρ θ)`. -/
theorem polarGraphPoint_eq_graphImmersion {u : ℝ × ℝ → ℝ} {f : ℝ² → ℝ} {ρ θ : ℝ}
    (h : u (ρ, θ) = f (polarCoords ρ θ)) :
    polarGraphPoint u ρ θ = TauCeti.graphImmersion f (polarCoords ρ θ) := by
  rw [eq_iff_horizontalProj_and_heightCoord]
  exact ⟨by simp, by rw [heightCoord_polarGraphPoint, heightCoord_graphImmersion, h]⟩

/-- Specialization of `polarGraphPoint_eq_graphImmersion` to pullbacks `f ∘ polarMap`. -/
theorem polarGraphPoint_comp_polarMap (f : ℝ² → ℝ) (ρ θ : ℝ) :
    polarGraphPoint (f ∘ polarMap) ρ θ = TauCeti.graphImmersion f (polarCoords ρ θ) :=
  polarGraphPoint_eq_graphImmersion rfl

/-- Equality of lifted 3D points splits into equality of horizontal `polarCoords` and heights. -/
theorem polarGraphPoint_eq_iff {u : ℝ × ℝ → ℝ} {ρ₁ θ₁ ρ₂ θ₂ : ℝ} :
    polarGraphPoint u ρ₁ θ₁ = polarGraphPoint u ρ₂ θ₂ ↔
      polarCoords ρ₁ θ₁ = polarCoords ρ₂ θ₂ ∧ u (ρ₁, θ₁) = u (ρ₂, θ₂) := by
  rw [eq_iff_horizontalProj_and_heightCoord, horizontalProj_polarGraphPoint,
    horizontalProj_polarGraphPoint, heightCoord_polarGraphPoint, heightCoord_polarGraphPoint]

/-- Fiber equality characterization of `polarGraphPoint` for positive radii `ρ₁, ρ₂ > 0`. -/
theorem polarGraphPoint_eq_iff_of_pos {u : ℝ × ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    {θ₁ θ₂ : ℝ} :
    polarGraphPoint u ρ₁ θ₁ = polarGraphPoint u ρ₂ θ₂ ↔
      ρ₁ = ρ₂ ∧ (∃ k : ℤ, θ₂ = θ₁ + k * (2 * Real.pi)) ∧ u (ρ₁, θ₁) = u (ρ₂, θ₂) := by
  rw [polarGraphPoint_eq_iff, polarCoords_eq_iff hρ₁ hρ₂, and_assoc]

private theorem polarGraphPoint_uncurry_eq (u : ℝ × ℝ → ℝ) :
    (fun p : ℝ × ℝ ↦ polarGraphPoint u p.1 p.2) =
      fun p ↦ horizontalIncl.toContinuousLinearMap (polarMap p) +
        u p • EuclideanSpace.single 2 1 :=
  funext fun p ↦ polarGraphPoint_eq_horizontalIncl_add u p.1 p.2

/-- Continuity on `S` of the lifted 3D graph parameterization `p ↦ polarGraphPoint u p.1 p.2`. -/
theorem continuousOn_polarGraphPoint {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hu : ContinuousOn u S) :
    ContinuousOn (fun p : ℝ × ℝ ↦ polarGraphPoint u p.1 p.2) S := by
  rw [polarGraphPoint_uncurry_eq]
  exact (horizontalIncl.toContinuousLinearMap.continuous.comp continuous_polarMap).continuousOn.add
    (hu.smul continuousOn_const)

/-- Global continuity of the lifted 3D graph parameterization when `u` is continuous. -/
theorem continuous_polarGraphPoint {u : ℝ × ℝ → ℝ} (hu : Continuous u) :
    Continuous (fun p : ℝ × ℝ ↦ polarGraphPoint u p.1 p.2) := by
  rw [polarGraphPoint_uncurry_eq]
  exact (horizontalIncl.toContinuousLinearMap.continuous.comp continuous_polarMap).add
    (hu.smul continuous_const)

/-- Smoothness (`ContDiffOn ℝ n`) of the lifted 3D graph parameterization on `S`. -/
theorem contDiffOn_polarGraphPoint {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {n : WithTop ℕ∞}
    (hu : ContDiffOn ℝ n u S) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ polarGraphPoint u p.1 p.2) S := by
  rw [polarGraphPoint_uncurry_eq]
  exact (horizontalIncl.toContinuousLinearMap.contDiff.comp contDiff_polarMap).contDiffOn.add
    (hu.smul contDiffOn_const)

/-- Global smoothness (`ContDiff ℝ n`) of the lifted 3D graph parameterization when `u` is `C^n`. -/
theorem contDiff_polarGraphPoint {u : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ polarGraphPoint u p.1 p.2) := by
  rw [polarGraphPoint_uncurry_eq]
  exact (horizontalIncl.toContinuousLinearMap.contDiff.comp contDiff_polarMap).add
    (hu.smul contDiff_const)

/-! ### Geometric polar graph image `polarGraphImage` -/

/-- Geometric image `{(ρ cos θ, ρ sin θ, u (ρ, θ)) | (ρ, θ) ∈ S} ⊂ ℝ³` of `u` over a polar
domain `S`. -/
noncomputable def polarGraphImage (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : Set ℝ³ :=
  (fun p : ℝ × ℝ ↦ polarGraphPoint u p.1 p.2) '' S

/-- Unfolding identity for `polarGraphImage`. -/
theorem polarGraphImage_def (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    polarGraphImage u S = (fun p : ℝ × ℝ ↦ polarGraphPoint u p.1 p.2) '' S := by rfl

/-- Membership characterization for `polarGraphImage u S`. -/
@[simp, grind =] theorem mem_polarGraphImage_iff {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {x : ℝ³} :
    x ∈ polarGraphImage u S ↔ ∃ p ∈ S, polarGraphPoint u p.1 p.2 = x := by rfl

/-- The polar graph image over the empty set is empty. -/
@[simp, grind =] theorem polarGraphImage_empty (u : ℝ × ℝ → ℝ) :
    polarGraphImage u ∅ = ∅ := by rw [polarGraphImage_def, Set.image_empty]

/-- Monotonicity of `polarGraphImage` in the polar domain `S`. -/
theorem polarGraphImage_mono {u : ℝ × ℝ → ℝ} {S T : Set (ℝ × ℝ)} (h : S ⊆ T) :
    polarGraphImage u S ⊆ polarGraphImage u T := Set.image_mono h

/-- Horizontal projection of `polarGraphImage u S` recovers `polarMap '' S`. -/
theorem horizontalProj_image_polarGraphImage (u : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    horizontalProj '' polarGraphImage u S = polarMap '' S := by
  rw [polarGraphImage_def, ← Set.image_comp]
  exact Set.image_congr fun p _ ↦ horizontalProj_polarGraphPoint u p.1 p.2

/-- When `u = f ∘ polarMap`, `polarGraphImage u S` equals the `TauCeti.graphImmersion f` image of
`polarMap '' S`. -/
theorem polarGraphImage_comp_polarMap (f : ℝ² → ℝ) (S : Set (ℝ × ℝ)) :
    polarGraphImage (f ∘ polarMap) S = TauCeti.graphImmersion f '' (polarMap '' S) := by
  rw [polarGraphImage_def, ← Set.image_comp]
  exact Set.image_congr fun p _ ↦ polarGraphPoint_comp_polarMap f p.1 p.2

/-- The polar graph image of a compact domain under a continuous height function is compact. -/
theorem isCompact_polarGraphImage {u : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hu : ContinuousOn u S) : IsCompact (polarGraphImage u S) :=
  hS.image_of_continuousOn (continuousOn_polarGraphPoint hu)

/-- Concrete positive witness: the point `(1, 0, 0)` belongs to `polarGraphImage 0 polarCover`. -/
theorem witness_polarGraphImage_mem :
    polarGraphPoint (0 : ℝ × ℝ → ℝ) 1 0 ∈ polarGraphImage (0 : ℝ × ℝ → ℝ) polarCover :=
  ⟨(1, 0), witness_polarCover_mem, rfl⟩

/-- Concrete negative witness: the origin `0 ∈ ℝ³` does not belong to
`polarGraphImage u polarCover` for any height function `u`. -/
theorem witness_polarGraphImage_notMem (u : ℝ × ℝ → ℝ) :
    (0 : ℝ³) ∉ polarGraphImage u polarCover := by
  rintro ⟨p, hp, h0⟩
  have hproj := congrArg horizontalProj h0
  simp only [horizontalProj_polarGraphPoint, map_zero] at hproj
  exact polarCoords_ne_zero_of_pos hp p.2 hproj

end MinimalSurface
