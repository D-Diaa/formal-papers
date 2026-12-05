module

public import PaperLib.Geometry.EuclideanConeSurface.ConeSector
public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral
public import PaperLib.Geometry.Metric.ReshetnyakGluing.DoubleChordCurves

/-!
# Local Cone-Sector Charts on Metric Doubles of Planar Convex Bodies

This module constructs explicit apex-fixing isometric cone charts (`Metric.MetricCone`) and
computes exact half-plane and sub-sector pullbacks on the metric double
`PolyhedralSurface.PlanarBodyDouble K₂` of a compact planar convex body
`K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))` under standard Lean axioms:

1. **Interior flat cone charts (`exists_interior_coneChart_left`,
   `exists_interior_coneChart_right`)**: around any interior point `p ∈ interior K₂`, both sheets
   `inl p` and `inr p` admit flat closed-ball charts modeled on
   `Metric.MetricCone (AddCircle (2 * Real.pi))` pulling every half-plane pair through `p` back to
   complementary closed sectors of angle $\pi$.
2. **Boundary wedge exact cone chart (`exists_boundary_wedge_coneChart`)**: around any boundary
   point `p ∈ frontier K₂` where `K₂ ∩ closedBall p R` is a circular sector of opening angle
   $\theta \in (0, \pi]$, the metric double admits an exact isometric cone chart of radius
   $r \le R / 3$ modeled on `Metric.MetricCone (AddCircle (2 * θ))` mapping `[0, θ]` to the left
   sheet and `(θ, 2θ)` (reflected) to the right sheet.
3. **Boundary sector pullbacks (`hasConeSectorAngles_doubleChord_at_boundary`,
   `hasConeSectorAngles_frontSubsector_at_boundary`)**: exact cone-sector preimages at a boundary
   wedge for a double chord through `p` and for a front-sheet sub-sector `[a, b] ⊆ [0, θ]`.

## Main declarations

- `PolyhedralSurface.PlanarBodyDouble.exists_interior_coneChart_left`
- `PolyhedralSurface.PlanarBodyDouble.exists_interior_coneChart_right`
- `PolyhedralSurface.PlanarBodyDouble.exists_boundary_wedge_coneChart`
- `PolyhedralSurface.PlanarBodyDouble.hasConeSectorAngles_doubleChord_at_boundary`
- `PolyhedralSurface.PlanarBodyDouble.hasConeSectorAngles_frontSubsector_at_boundary`
-/

public section

open Set Metric Topology Filter
open scoped RealInnerProductSpace

namespace PolyhedralSurface.PlanarBodyDouble

/-! ### 1. Planar Polar Geometry, Supporting Half-Planes, and Circle Representatives -/

private noncomputable def unitDir (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos α, Real.sin α]

private lemma unitDir_apply_zero (α : ℝ) : unitDir α 0 = Real.cos α := rfl

private lemma unitDir_apply_one (α : ℝ) : unitDir α 1 = Real.sin α := rfl

private lemma unitDir_add_pi (α : ℝ) : unitDir (α + Real.pi) = -unitDir α := by
  ext i; fin_cases i
  · change Real.cos (α + Real.pi) = -Real.cos α; exact Real.cos_add_pi α
  · change Real.sin (α + Real.pi) = -Real.sin α; exact Real.sin_add_pi α

private lemma norm_unitDir (α : ℝ) : ‖unitDir α‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [unitDir_apply_zero, unitDir_apply_one, Real.norm_eq_abs, sq_abs,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma norm_smul_unitDir {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ) : ‖ρ • unitDir α‖ = ρ := by
  rw [norm_smul, Real.norm_of_nonneg hρ, norm_unitDir, mul_one]

private lemma dist_smul_unitDir (ρ₁ ρ₂ α₁ α₂ : ℝ) :
    dist (ρ₁ • unitDir α₁) (ρ₂ • unitDir α₂) =
      Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (α₁ - α₂)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one,
    Real.dist_eq, sq_abs, Real.cos_sub]
  linear_combination ρ₁ ^ 2 * Real.sin_sq_add_cos_sq α₁ + ρ₂ ^ 2 * Real.sin_sq_add_cos_sq α₂

private lemma continuous_unitDir : Continuous unitDir :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin)

private lemma inner_unitDir_unitDir (α β : ℝ) : ⟪unitDir α, unitDir β⟫ = Real.cos (α - β) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [RCLike.inner_apply, conj_trivial, unitDir_apply_zero, unitDir_apply_one]; ring

private lemma inner_unitDir_perpVec2 (α β : ℝ) :
    ⟪unitDir α, EuclideanGeometry.rot90 (unitDir β)⟫ = Real.sin (α - β) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.sin_sub]
  simp only [RCLike.inner_apply, conj_trivial, unitDir_apply_zero, unitDir_apply_one,
    EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one]; ring

private lemma perpVec2_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.rot90 (c • u) = c • EuclideanGeometry.rot90 u := by
  ext i; fin_cases i <;>
    simp [EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one]

private lemma mul_nonpos_iff_right_of_pos {a b : ℝ} (ha : 0 < a) : a * b ≤ 0 ↔ b ≤ 0 :=
  ⟨fun h ↦ nonpos_of_mul_nonpos_right h ha, fun h ↦ mul_nonpos_of_nonneg_of_nonpos ha.le h⟩

private lemma exists_polar_Ioc (v : EuclideanSpace ℝ (Fin 2)) (ψ₀ : ℝ) :
    ∃ α ∈ Ioc (-Real.pi) Real.pi, v = ‖v‖ • unitDir (ψ₀ + α) := by
  set c : ℝ := v 0 * Real.cos ψ₀ + v 1 * Real.sin ψ₀
  set s : ℝ := -v 0 * Real.sin ψ₀ + v 1 * Real.cos ψ₀
  let z : ℂ := ⟨c, s⟩
  have hnorm_v : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs, sq_abs]
  have hcs_sq : c ^ 2 + s ^ 2 = ‖v‖ ^ 2 := by
    rw [hnorm_v]; dsimp [c, s]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq ψ₀
  have hz_norm : ‖z‖ = ‖v‖ := by
    rw [Complex.norm_def, Complex.normSq_mk, show c * c + s * s = ‖v‖ ^ 2 by nlinarith [hcs_sq],
      Real.sqrt_sq (norm_nonneg v)]
  refine ⟨Complex.arg z, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, ?_⟩
  have hre : ‖v‖ * Real.cos (Complex.arg z) = c := by
    rw [← hz_norm]; exact Complex.norm_mul_cos_arg z
  have him : ‖v‖ * Real.sin (Complex.arg z) = s := by
    rw [← hz_norm]; exact Complex.norm_mul_sin_arg z
  ext i; fin_cases i
  · change v 0 = ‖v‖ * Real.cos (ψ₀ + Complex.arg z); rw [Real.cos_add]
    have h0 : c * Real.cos ψ₀ - s * Real.sin ψ₀ = v 0 := by
      dsimp [c, s]; linear_combination v 0 * Real.cos_sq_add_sin_sq ψ₀
    linear_combination -h0 - Real.cos ψ₀ * hre + Real.sin ψ₀ * him
  · change v 1 = ‖v‖ * Real.sin (ψ₀ + Complex.arg z); rw [Real.sin_add]
    have h1 : c * Real.sin ψ₀ + s * Real.cos ψ₀ = v 1 := by
      dsimp [c, s]; linear_combination v 1 * Real.cos_sq_add_sin_sq ψ₀
    linear_combination -h1 - Real.sin ψ₀ * hre - Real.cos ψ₀ * him

private lemma smul_unitDir_inj {ρ₁ ρ₂ α₁ α₂ ψ₀ θ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hθ_le : θ ≤ Real.pi) (hα₁ : α₁ ∈ Icc 0 θ) (hα₂ : α₂ ∈ Icc 0 θ)
    (heq : ρ₁ • unitDir (ψ₀ + α₁) = ρ₂ • unitDir (ψ₀ + α₂)) : ρ₁ = ρ₂ ∧ α₁ = α₂ := by
  have hρ : ρ₁ = ρ₂ := by
    have hn := congrArg (‖·‖) heq; rwa [norm_smul_unitDir hρ₁.le, norm_smul_unitDir hρ₂.le] at hn
  subst hρ
  have hu : unitDir (ψ₀ + α₁) = unitDir (ψ₀ + α₂) := smul_right_injective _ hρ₁.ne' heq
  have hcos : Real.cos |α₁ - α₂| = 1 := by
    rw [Real.cos_abs]
    have hi : ⟪unitDir (ψ₀ + α₁), unitDir (ψ₀ + α₂)⟫ = 1 := by
      rw [hu, real_inner_self_eq_norm_sq, norm_unitDir, one_pow]
    rw [inner_unitDir_unitDir] at hi; simpa [add_sub_add_left_eq_sub] using hi
  have habs_le : |α₁ - α₂| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith [hα₁.1, hα₂.2], by linarith [hα₁.2, hα₂.1]⟩
  have h0 := Real.injOn_cos ⟨abs_nonneg _, habs_le⟩ ⟨le_rfl,
    Real.pi_pos.le⟩ (by rwa [Real.cos_zero])
  exact ⟨rfl, sub_eq_zero.mp (abs_eq_zero.mp h0)⟩

private lemma inner_pos_of_ball_unit {p₀ x y n : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hn : ‖n‖ = 1) (hyx : ‖y - x‖ < δ) (hδ : δ ≤ ⟪x - p₀, n⟫) : 0 < ⟪y - p₀, n⟫ := by
  have hdiff : |⟪y - x, n⟫| ≤ ‖y - x‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [hn, mul_one])
  rw [show ⟪y - p₀, n⟫ = ⟪y - x, n⟫ + ⟪x - p₀, n⟫ by rw [← inner_add_left, sub_add_sub_cancel]]
  linarith [(abs_le.mp hdiff).1]

private lemma open_wedge_mem_interior {A : Set (EuclideanSpace ℝ (Fin 2))}
    {p₀ : EuclideanSpace ℝ (Fin 2)} {ψ α R : ℝ} (hα_le : α ≤ Real.pi)
    (hsub : ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ R → φ ∈ Icc 0 α → p₀ + ρ • unitDir (ψ + φ) ∈ A)
    {ρ φ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < R) (hφ_pos : 0 < φ) (hφ_lt : φ < α) :
    p₀ + ρ • unitDir (ψ + φ) ∈ interior A := by
  set x := p₀ + ρ • unitDir (ψ + φ)
  have hsin₁ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos (hφ_lt.trans_le hα_le)
  have hsin₂ : 0 < Real.sin (α - φ) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφ_lt) (by linarith)
  set δ := min (R - ρ) (min (ρ * Real.sin φ) (ρ * Real.sin (α - φ)))
  have hδ_pos : 0 < δ :=
    lt_min (sub_pos.mpr hρ_lt) (lt_min (mul_pos hρ_pos hsin₁) (mul_pos hρ_pos hsin₂))
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  have hyx : ‖y - x‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  have hdist_R : ‖y - p₀‖ ≤ R := by
    have h1 : ‖y - p₀‖ ≤ ‖y - x‖ + ‖x - p₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - p₀)
    have h2 : ‖x - p₀‖ = ρ := by
      simp only [x, add_sub_cancel_left]; exact norm_smul_unitDir hρ_pos.le _
    linarith [min_le_left (R - ρ) (min (ρ * Real.sin φ) (ρ * Real.sin (α - φ)))]
  have hip1 : 0 < ⟪y - p₀, EuclideanGeometry.rot90 (unitDir ψ)⟫ := by
    refine inner_pos_of_ball_unit (by rw [EuclideanGeometry.norm_rot90, norm_unitDir]) hyx ?_
    simp only [x, add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real,
      inner_unitDir_perpVec2, add_sub_cancel_left]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hip2 : 0 < ⟪y - p₀, -EuclideanGeometry.rot90 (unitDir (ψ + α))⟫ := by
    refine inner_pos_of_ball_unit
      (by rw [norm_neg, EuclideanGeometry.norm_rot90, norm_unitDir]) hyx ?_
    simp only [x, add_sub_cancel_left, inner_neg_right, inner_smul_left, RCLike.conj_to_real,
      inner_unitDir_perpVec2, show ψ + φ - (ψ + α) = -(α - φ) by ring, Real.sin_neg, mul_neg,
      neg_neg]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hy_ne : y - p₀ ≠ 0 := fun h0 ↦ by simp [h0] at hip1
  obtain ⟨β, hβ_Ioc, hy_pol⟩ := exists_polar_Ioc (y - p₀) ψ
  have hβ_sin1 : 0 < Real.sin β := by
    rw [hy_pol, inner_smul_left, RCLike.conj_to_real, inner_unitDir_perpVec2,
      add_sub_cancel_left] at hip1
    exact pos_of_mul_pos_right hip1 (norm_nonneg _)
  have hβ_nn : 0 ≤ β := by
    by_contra hneg; push Not at hneg
    have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [hβ_Ioc.1])
    rw [Real.sin_neg] at hpos; linarith
  have hβ_le : β ≤ α := by
    rcases eq_or_lt_of_le hα_le with rfl | hα_lt
    · exact hβ_Ioc.2
    · by_contra hgt; push Not at hgt
      rw [hy_pol, inner_neg_right, inner_smul_left, RCLike.conj_to_real, inner_unitDir_perpVec2,
        show ψ + β - (ψ + α) = β - α by ring] at hip2
      have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith [hβ_Ioc.2])
      linarith [mul_nonneg (norm_nonneg (y - p₀)) hpos.le]
  rw [show y = p₀ + ‖y - p₀‖ • unitDir (ψ + β) by rw [← hy_pol, add_sub_cancel]]
  exact hsub ‖y - p₀‖ β (norm_pos_iff.mpr hy_ne) hdist_R ⟨hβ_nn, hβ_le⟩

private noncomputable def circleRep {P : ℝ} [Fact (0 < P)] (u : AddCircle P) : ℝ :=
  (AddCircle.equivIco P 0 u).1

private lemma circleRep_mem {P : ℝ} [Fact (0 < P)] (u : AddCircle P) : circleRep u ∈ Ico 0 P := by
  simpa [circleRep, zero_add] using (AddCircle.equivIco P 0 u).2

private lemma coe_circleRep {P : ℝ} [Fact (0 < P)] (u : AddCircle P) :
    ((circleRep u : ℝ) : AddCircle P) = u := (AddCircle.equivIco P 0).symm_apply_apply u

private lemma circleRep_coe {P : ℝ} [Fact (0 < P)] {t : ℝ} (ht0 : 0 ≤ t) (htP : t < P) :
    circleRep (t : AddCircle P) = t :=
  congrArg Subtype.val ((AddCircle.equivIco P 0).apply_symm_apply ⟨t, ht0, by linarith⟩)

private lemma coneAngle_addCircle_of_abs_le {P a b : ℝ} [hP : Fact (0 < P)]
    (hP_le : P ≤ 2 * Real.pi) (hab : |a - b| ≤ P / 2) :
    Metric.coneAngle (a : AddCircle P) (b : AddCircle P) = |a - b| := by
  have hP_pos : 0 < P := hP.out
  have hd : dist (a : AddCircle P) (b : AddCircle P) = |a - b| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    exact (AddCircle.norm_coe_eq_abs_iff P hP_pos.ne').mpr (by rwa [abs_of_pos hP_pos])
  rw [Metric.coneAngle_def, hd]; exact min_eq_left (by linarith)

/-! ### 2. Flat Polar Map and Interior Cone Charts -/

private noncomputable def polarTwoPi :
    Metric.MetricCone (AddCircle (2 * Real.pi)) → EuclideanSpace ℝ (Fin 2)
  | .vertex => 0
  | .ray θ r _ =>
      WithLp.toLp 2 ![r * Real.Angle.cos (θ : Real.Angle), r * Real.Angle.sin (θ : Real.Angle)]

private lemma polarTwoPi_ray_coe (u : ℝ) {r : ℝ} (hr : 0 < r) :
    polarTwoPi (.ray (u : AddCircle (2 * Real.pi)) r hr) = r • unitDir u := by
  ext i; fin_cases i
  · change r * Real.Angle.cos (u : Real.Angle) = r * Real.cos u; rw [Real.Angle.cos_coe]
  · change r * Real.Angle.sin (u : Real.Angle) = r * Real.sin u; rw [Real.Angle.sin_coe]

private lemma norm_polarTwoPi (z : Metric.MetricCone (AddCircle (2 * Real.pi))) :
    ‖polarTwoPi z‖ = z.rad := by
  cases z with
  | vertex => simp [polarTwoPi]
  | ray θ r hr =>
    let α : Real.Angle := θ
    rw [show θ = ((Real.Angle.toReal α : ℝ) : AddCircle (2 * Real.pi)) from
      (Real.Angle.coe_toReal α).symm, polarTwoPi_ray_coe, norm_smul_unitDir hr.le,
      Metric.MetricCone.rad_ray]

private lemma isometry_polarTwoPi : Isometry polarTwoPi := Isometry.of_dist_eq fun x₁ x₂ ↦ by
  cases x₁ with
  | vertex => cases x₂ with
    | vertex => simp [polarTwoPi]
    | ray θ₂ r₂ h₂ =>
      simpa [polarTwoPi, dist_zero_left, Metric.MetricCone.dist_vertex_ray] using
        norm_polarTwoPi (.ray θ₂ r₂ h₂)
  | ray θ₁ r₁ h₁ => cases x₂ with
    | vertex =>
      simpa [polarTwoPi, dist_zero_right, Metric.MetricCone.dist_ray_vertex] using
        norm_polarTwoPi (.ray θ₁ r₁ h₁)
    | ray θ₂ r₂ h₂ =>
      let α₁ : Real.Angle := θ₁; let α₂ : Real.Angle := θ₂; let δ : Real.Angle := α₁ - α₂
      have h1 : θ₁ = ((α₁.toReal : ℝ) : AddCircle (2 * Real.pi)) := (Real.Angle.coe_toReal α₁).symm
      have h2 : θ₂ = ((α₂.toReal : ℝ) : AddCircle (2 * Real.pi)) := (Real.Angle.coe_toReal α₂).symm
      rw [h1, h2, polarTwoPi_ray_coe, polarTwoPi_ray_coe, dist_smul_unitDir,
        Metric.MetricCone.dist_ray_ray]; congr 1
      have hd : dist θ₁ θ₂ = |δ.toReal| := by
        rw [dist_eq_norm]
        have habs : |δ.toReal| ≤ |2 * Real.pi| / 2 := by
          rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ Real.pi two_ne_zero]
          exact Real.Angle.abs_toReal_le_pi δ
        have hnorm := (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr habs
        rwa [show (δ.toReal : AddCircle (2 * Real.pi)) =
          θ₁ - θ₂ from Real.Angle.coe_toReal δ] at hnorm
      have hca : Metric.coneAngle θ₁ θ₂ = |δ.toReal| := by
        rw [Metric.coneAngle_def, hd]; exact min_eq_left (Real.Angle.abs_toReal_le_pi δ)
      rw [← h1, ← h2, hca, Real.cos_abs, Real.Angle.cos_toReal, ← Real.Angle.cos_coe,
        show ((α₁.toReal - α₂.toReal : ℝ) : Real.Angle) = δ by simp [δ]]

private lemma surjective_polarTwoPi : Function.Surjective polarTwoPi := fun v ↦ by
  by_cases hv : v = 0
  · exact ⟨.vertex, by simp [polarTwoPi, hv]⟩
  · obtain ⟨α, _, hv_pol⟩ := exists_polar_Ioc v 0
    refine ⟨.ray (α : AddCircle (2 * Real.pi)) ‖v‖ (norm_pos_iff.mpr hv), ?_⟩
    rw [polarTwoPi_ray_coe]; simpa [zero_add] using hv_pol.symm

private lemma polarTwoPi_inner_unitDir_nonneg_iff
    (z : Metric.MetricCone (AddCircle (2 * Real.pi))) (γ : ℝ) :
    0 ≤ ⟪polarTwoPi z, unitDir γ⟫ ↔
      z ∈ coneSector (2 * Real.pi) (γ - Real.pi / 2) (γ - Real.pi / 2 + Real.pi) := by
  cases z with
  | vertex => simp [polarTwoPi]
  | ray θ ρ hρ =>
    let β : Real.Angle := θ; let δ : Real.Angle := β - (γ : Real.Angle)
    have hip : ⟪polarTwoPi (.ray θ ρ hρ), unitDir γ⟫ = ρ * Real.cos δ.toReal := by
      rw [show θ = ((β.toReal : ℝ) : AddCircle (2 * Real.pi)) from (Real.Angle.coe_toReal β).symm,
        polarTwoPi_ray_coe, inner_smul_left, RCLike.conj_to_real, inner_unitDir_unitDir,
        Real.Angle.cos_toReal, ← Real.Angle.cos_coe]; congr 2; simp [δ]
    rw [hip, mul_nonneg_iff_right_nonneg_of_pos hρ, ray_mem_coneSector_iff hρ]
    refine ⟨fun hcos ↦ ?_, fun ⟨u, hu, heq⟩ ↦ ?_⟩
    · have habs : |δ.toReal| ≤ Real.pi / 2 := by
        by_contra hgt; push Not at hgt
        have hneg : Real.cos δ.toReal < 0 := by
          rw [← Real.cos_abs]
          exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt
            ((Real.Angle.abs_toReal_le_pi δ).trans_lt (by linarith [Real.pi_pos]))
        linarith
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs
      refine ⟨γ + δ.toReal, ⟨by linarith, by linarith⟩, ?_⟩
      change ((γ + δ.toReal : ℝ) : Real.Angle) = β
      rw [Real.Angle.coe_add, Real.Angle.coe_toReal]; simp [δ]
    · subst heq
      have hdiff : u - γ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [show δ = ((u - γ : ℝ) : Real.Angle) from (Real.Angle.coe_sub u γ).symm,
        Real.Angle.toReal_coe_eq_self_iff.mpr
          ⟨by linarith [hdiff.1, Real.pi_pos], by linarith [hdiff.2, Real.pi_pos]⟩]
      exact Real.cos_nonneg_of_mem_Icc hdiff

private lemma inl_eq_inr_of_mem_frontier {K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {x : (K₂ : Set (EuclideanSpace ℝ (Fin 2)))}
    (hx_fr : x.1 ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) x =
      PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x := by
  have hfx : frontierToBody K₂ ⟨x.1, hx_fr⟩ = x := Subtype.ext (coe_frontierToBody K₂ _)
  simpa only [hfx] using PaperLib.Metric.MetricGlue.inl_map_eq_inr_map
    (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) ⟨x.1, hx_fr⟩

private lemma inl_mem_liftUnion_iff {K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (S : Set (EuclideanSpace ℝ (Fin 2))) (x : (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) x ∈
      PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) S ∪
        PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂) S ↔ x.1 ∈ S := by
  have : CompleteSpace (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isClosed_frontier.completeSpace_coe
  simp only [Set.mem_union, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff,
    PaperLib.Metric.MetricGlue.mem_liftBodySetRight_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨_, hy, heq⟩ ↦ by
    rwa [← (PaperLib.Metric.MetricGlue.isometry_inl _ _).injective heq]) (fun ⟨_, hy, heq⟩ ↦ ?_),
    fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩
  obtain ⟨_, ha1, ha2⟩ := (PaperLib.Metric.MetricGlue.inl_eq_inr_iff _ _ x _).mp heq.symm
  rwa [← ha2.symm.trans ha1]

private lemma inr_mem_liftUnion_iff {K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (S : Set (EuclideanSpace ℝ (Fin 2))) (x : (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) x ∈
      PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) S ∪
        PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂) S ↔ x.1 ∈ S := by
  have : CompleteSpace (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isClosed_frontier.completeSpace_coe
  simp only [Set.mem_union, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff,
    PaperLib.Metric.MetricGlue.mem_liftBodySetRight_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨_, hy, heq⟩ ↦ ?_) (fun ⟨_, hy, heq⟩ ↦ by
    rwa [← (PaperLib.Metric.MetricGlue.isometry_inr _ _).injective heq]), fun hx ↦ Or.inr ⟨x, hx,
      rfl⟩⟩
  obtain ⟨_, ha1, ha2⟩ := (PaperLib.Metric.MetricGlue.inl_eq_inr_iff _ _ _ x).mp heq
  rwa [← ha1.symm.trans ha2]

private lemma swapSheets_preimage_liftUnion (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    swapSheets K₂ ⁻¹' (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) S ∪
        PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂) S) =
      PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) S ∪
        PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂) S := by
  ext q; simp only [Set.mem_preimage]
  induction q using PaperLib.Metric.MetricGlue.ind with
  | hl x => rw [swapSheets_inl, inr_mem_liftUnion_iff, inl_mem_liftUnion_iff]
  | hr x => rw [swapSheets_inr, inl_mem_liftUnion_iff, inr_mem_liftUnion_iff]

/-- **Interior flat cone chart on the left sheet**: every interior point `p ∈ interior K₂` admits
a closed-ball isometric chart modeled on `Metric.MetricCone (AddCircle (2 * Real.pi))` around
`inl p`, pulling every half-plane partition through `p` (both double-sided and front-sheet/cap
variants) back to complementary closed sectors of angle $\pi$. -/
theorem exists_interior_coneChart_left
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (p : (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hp : p.1 ∈ interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall
          (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r → PlanarBodyDouble K₂),
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ =
        PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) p ∧
      Set.range φ = Metric.closedBall
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) p) r ∧
      (∀ {v : EuclideanSpace ℝ (Fin 2)}, v ≠ 0 →
        let Hpos := {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ ⟪x - p.1, v⟫}
        let Hneg := {x : EuclideanSpace ℝ (Fin 2) | ⟪x - p.1, v⟫ ≤ 0}
        ∃ u₀ : ℝ,
          φ ⁻¹' (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) Hpos ∪
            PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂) Hpos) =
            {z | z.1 ∈ coneSector (2 * Real.pi) u₀ (u₀ + Real.pi)} ∧
          φ ⁻¹' (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) Hneg ∪
            PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂) Hneg) =
            {z | z.1 ∈ coneSector (2 * Real.pi) (u₀ + Real.pi) (u₀ + 2 * Real.pi)} ∧
          φ ⁻¹' PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) Hpos =
            {z | z.1 ∈ coneSector (2 * Real.pi) u₀ (u₀ + Real.pi)} ∧
          φ ⁻¹' (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂)
              (closure ((K₂ : Set (EuclideanSpace ℝ (Fin 2))) \ Hpos)) ∪
            Set.range (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂))) =
            {z | z.1 ∈ coneSector (2 * Real.pi) (u₀ + Real.pi) (u₀ + 2 * Real.pi)}) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : CompleteSpace (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isClosed_frontier.completeSpace_coe
  obtain ⟨R, hR_pos, hball_int⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_interior hp)
  set r : ℝ := R / 3; have hr_pos : 0 < r := by positivity
  have h2r_sub : Metric.closedBall p.1 (2 * r) ⊆ interior (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball_int
  have hpt_int : ∀ z : Metric.closedBall
      (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r,
      p.1 + polarTwoPi z.1 ∈ interior (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := fun z ↦ by
    apply h2r_sub
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_polarTwoPi]
    have hz : z.1.rad ≤ r := by
      have h := Metric.mem_closedBall.mp z.2; rwa [Metric.MetricCone.dist_left_vertex] at h
    linarith
  let φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r →
      PlanarBodyDouble K₂ := fun z ↦
    PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)
      ⟨p.1 + polarTwoPi z.1, interior_subset (hpt_int z)⟩
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun z₁ z₂ ↦ by
    dsimp only [φ]
    rw [PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, Subtype.dist_eq, dist_add_left,
      isometry_polarTwoPi.dist_eq]
  have hφ_vert : φ ⟨.vertex, Metric.mem_closedBall_self hr_pos.le⟩ =
      PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) p := by
    dsimp only [φ]; congr 1; exact Subtype.ext (by simp [polarTwoPi])
  have hφ_rng : Set.range φ = Metric.closedBall
      (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) p) r := by
    ext q
    refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ by
        rw [Metric.mem_closedBall, ← hφ_vert, hφ_iso.dist_eq]; exact Metric.mem_closedBall.mp z.2,
      fun hq ↦ ?_⟩
    rw [Metric.mem_closedBall] at hq
    induction q using PaperLib.Metric.MetricGlue.ind with
    | hl x =>
      rw [PaperLib.Metric.MetricGlue.dist_inl_inl] at hq
      obtain ⟨z, hz⟩ := surjective_polarTwoPi (x.1 - p.1)
      have hz_ball : z ∈ Metric.closedBall
          (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r := by
        rwa [Metric.mem_closedBall, Metric.MetricCone.dist_left_vertex, ← norm_polarTwoPi, hz,
          ← dist_eq_norm]
      exact ⟨⟨z, hz_ball⟩, by dsimp only [φ]; congr 1; exact Subtype.ext (by simp [hz])⟩
    | hr y =>
      rw [PaperLib.Metric.MetricGlue.dist_inr_inl] at hq
      have h2r_le : 2 * r ≤ PaperLib.Metric.MetricGlue.seamDist
          (frontierToBody K₂) (frontierToBody K₂) p y := by
        refine PaperLib.Metric.MetricGlue.le_seamDist fun a ↦ ?_
        have hnot_ball : a.1 ∉ Metric.closedBall p.1 (2 * r) := fun hmem ↦ a.2.2 (h2r_sub hmem)
        rw [Metric.mem_closedBall, not_le] at hnot_ball
        have hd1 : 2 * r < dist p (frontierToBody K₂ a) := by
          simpa [Subtype.dist_eq, coe_frontierToBody, dist_comm] using hnot_ball
        linarith [dist_nonneg (x := frontierToBody K₂ a) (y := y)]
      linarith
  refine ⟨r, hr_pos, φ, hφ_iso, hφ_vert, hφ_rng, ?_⟩
  intro v hv Hpos Hneg
  obtain ⟨α, _, hv_pol⟩ := exists_polar_Ioc v 0
  have hv_eq : v = ‖v‖ • unitDir α := by simpa [zero_add] using hv_pol
  have hnorm_v_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u₀ : ℝ := α - Real.pi / 2
  have hpos_iff : ∀ z : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r,
      p.1 + polarTwoPi z.1 ∈ Hpos ↔ z.1 ∈ coneSector (2 * Real.pi) u₀ (u₀ + Real.pi) := fun z ↦ by
    change 0 ≤ ⟪p.1 + polarTwoPi z.1 - p.1, v⟫ ↔ _
    rw [add_sub_cancel_left]; nth_rw 1 [hv_eq]
    rw [inner_smul_right, mul_nonneg_iff_right_nonneg_of_pos hnorm_v_pos]
    exact polarTwoPi_inner_unitDir_nonneg_iff z.1 α
  have hneg_iff : ∀ z : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r,
      p.1 + polarTwoPi z.1 ∈ Hneg ↔
        z.1 ∈ coneSector (2 * Real.pi) (u₀ + Real.pi) (u₀ + 2 * Real.pi) := fun z ↦ by
    change ⟪p.1 + polarTwoPi z.1 - p.1, v⟫ ≤ 0 ↔ _
    rw [add_sub_cancel_left]; nth_rw 1 [hv_eq]
    rw [inner_smul_right, mul_nonpos_iff_right_of_pos hnorm_v_pos, ← neg_nonneg, ← inner_neg_right,
      ← unitDir_add_pi α]
    have h1 := polarTwoPi_inner_unitDir_nonneg_iff z.1 (α + Real.pi)
    rw [show α + Real.pi - Real.pi / 2 = u₀ + Real.pi by dsimp [u₀]; ring,
      show u₀ + Real.pi + Real.pi = u₀ + 2 * Real.pi by ring] at h1
    exact h1
  have hcl_iff : ∀ z : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r,
      p.1 + polarTwoPi z.1 ∈ closure ((K₂ : Set (EuclideanSpace ℝ (Fin 2))) \ Hpos) ↔
        p.1 + polarTwoPi z.1 ∈ Hneg := fun z ↦ by
    set x := p.1 + polarTwoPi z.1
    refine ⟨fun hx_cl ↦ closure_minimal (fun y hy ↦ by
        change ⟪y - p.1, v⟫ ≤ 0; exact (lt_of_not_ge hy.2).le)
        (isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)
        hx_cl, fun hx_neg ↦ mem_closure_iff_nhds.mpr fun U hU ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hU (IsOpen.mem_nhds isOpen_interior (hpt_int z)))
    set ε : ℝ := δ / (2 * ‖v‖); have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos two_pos hnorm_v_pos)
    let y : EuclideanSpace ℝ (Fin 2) := x - ε • v
    have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = -(ε • v) by dsimp [y]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
      have : ε * ‖v‖ = δ / 2 := by dsimp [ε]; field_simp [hnorm_v_pos.ne']
      linarith
    have hy_not : y ∉ Hpos := by
      simp only [Hpos, mem_ofPred_eq, not_le]
      rw [show y - p.1 = (x - p.1) - ε • v by dsimp [y]; abel, inner_sub_left,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hx_le : ⟪x - p.1, v⟫ ≤ 0 := hx_neg
      linarith [mul_pos hε_pos (sq_pos_of_pos hnorm_v_pos)]
    exact ⟨y, (hδ_sub hy_ball).1, interior_subset (hδ_sub hy_ball).2, hy_not⟩
  have hnot_inr : ∀ z : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r,
      φ z ∉ Set.range (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂)) := by
    rintro z ⟨y, hy⟩
    obtain ⟨a, ha1, _⟩ := (PaperLib.Metric.MetricGlue.inl_eq_inr_iff _ _ _ y).mp hy.symm
    have hfr : p.1 + polarTwoPi z.1 = a.1 := by
      have := congrArg Subtype.val ha1; simpa [coe_frontierToBody] using this.symm
    exact (hfr ▸ a.2).2 (hpt_int z)
  refine ⟨u₀, ?_, ?_, ?_, ?_⟩
  · ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; rw [inl_mem_liftUnion_iff]
    exact hpos_iff z
  · ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; rw [inl_mem_liftUnion_iff]
    exact hneg_iff z
  · ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff]
    refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_,
      fun hz ↦ ⟨⟨p.1 + polarTwoPi z.1, interior_subset (hpt_int z)⟩, (hpos_iff z).mpr hz, rfl⟩⟩
    have hval : x.1 = p.1 + polarTwoPi z.1 :=
      congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl _ _).injective heq)
    exact (hpos_iff z).mp (hval ▸ hx)
  · ext z
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq,
      PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff]
    refine ⟨fun h ↦ h.elim (fun ⟨x, hx, heq⟩ ↦ ?_) (fun hinr ↦ absurd hinr (hnot_inr z)),
      fun hz ↦ Or.inl ⟨⟨p.1 + polarTwoPi z.1, interior_subset (hpt_int z)⟩,
        (hcl_iff z).mpr ((hneg_iff z).mpr hz), rfl⟩⟩
    have hval : x.1 = p.1 + polarTwoPi z.1 :=
      congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl _ _).injective heq)
    exact (hneg_iff z).mp ((hcl_iff z).mp (hval ▸ hx))

/-- **Interior flat cone chart on the right sheet**: every interior point `p ∈ interior K₂` admits
a closed-ball isometric chart modeled on `Metric.MetricCone (AddCircle (2 * Real.pi))` around
`inr p`, pulling every double-sided half-plane partition through `p` back to complementary closed
sectors of angle $\pi$. -/
theorem exists_interior_coneChart_right
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (p : (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hp : p.1 ∈ interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall
          (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r → PlanarBodyDouble K₂),
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ =
        PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) p ∧
      Set.range φ = Metric.closedBall
        (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) p) r ∧
      (∀ {v : EuclideanSpace ℝ (Fin 2)}, v ≠ 0 →
        let Hpos := {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ ⟪x - p.1, v⟫}
        let Hneg := {x : EuclideanSpace ℝ (Fin 2) | ⟪x - p.1, v⟫ ≤ 0}
        ∃ u₀ : ℝ,
          φ ⁻¹' (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) Hpos ∪
            PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂) Hpos) =
            {z | z.1 ∈ coneSector (2 * Real.pi) u₀ (u₀ + Real.pi)} ∧
          φ ⁻¹' (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) Hneg ∪
            PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂) Hneg) =
            {z | z.1 ∈ coneSector (2 * Real.pi) (u₀ + Real.pi) (u₀ + 2 * Real.pi)}) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  obtain ⟨r, hr, φL, hφL_iso, hφL_vert, hφL_rng, hφL_half⟩ :=
    exists_interior_coneChart_left K₂ p hp
  refine ⟨r, hr, swapSheets K₂ ∘ φL, (swapSheets K₂).isometry.comp hφL_iso,
    by simp only [Function.comp_apply, hφL_vert, swapSheets_inl], ?_, ?_⟩
  · rw [Set.range_comp, hφL_rng]; ext q; simp only [Set.mem_image, Metric.mem_closedBall]
    refine ⟨fun ⟨w, hw, h⟩ ↦ h ▸ by
        rw [← swapSheets_inl K₂ p, (swapSheets K₂).isometry.dist_eq]; exact hw,
      fun hq ↦ ⟨swapSheets K₂ q,
        by rw [← swapSheets_inr K₂ p, (swapSheets K₂).isometry.dist_eq]; exact hq,
        by simpa [swapSheets_symm] using (swapSheets K₂).apply_symm_apply q⟩⟩
  · intro v hv Hpos Hneg; obtain ⟨u₀, hpos, hneg, _, _⟩ := hφL_half hv
    exact ⟨u₀, by rw [Set.preimage_comp, swapSheets_preimage_liftUnion, hpos],
      by rw [Set.preimage_comp, swapSheets_preimage_liftUnion, hneg]⟩

/-! ### 3. Boundary Wedge Cone Chart and Reflection Seam-Minimizer Lemmas -/

private lemma mem_frontier_of_supporting_ball
    {K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))} {p₀ x n : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hx_K : x ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) (hx_ball : x ∈ Metric.ball p₀ R)
    (hn : ‖n‖ = 1) (hx_ip : ⟪x - p₀, n⟫ = 0)
    (hsupp : ∀ z ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p₀ R,
      0 ≤ ⟪z - p₀, n⟫) :
    x ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨subset_closure hx_K, fun hx_int ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_interior hx_int)
  have hx_lt : ‖x - p₀‖ < R := by rwa [Metric.mem_ball, dist_eq_norm] at hx_ball
  set ε : ℝ := min (δ / 2) ((R - ‖x - p₀‖) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hx_lt))
  let y : EuclideanSpace ℝ (Fin 2) := x - ε • n
  have hyx_norm : ‖y - x‖ = ε := by
    rw [show y - x = -(ε • n) by dsimp [y]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hε_pos.le, hn, mul_one]
  have hy_K : y ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := interior_subset (hδ_sub (by
    rw [Metric.mem_ball, dist_eq_norm, hyx_norm]; linarith [min_le_left (δ / 2) ((R - ‖x -
      p₀‖) / 2)]))
  have hy_cl : y ∈ Metric.closedBall p₀ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖y - p₀‖ ≤ ‖y - x‖ + ‖x - p₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - p₀)
    linarith [min_le_right (δ / 2) ((R - ‖x - p₀‖) / 2)]
  have hy_ip : ⟪y - p₀, n⟫ = -ε := by
    rw [show y - p₀ = (x - p₀) - ε • n by dsimp [y]; abel, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, hx_ip, real_inner_self_eq_norm_sq, hn]; ring
  linarith [hsupp y ⟨hy_K, hy_cl⟩]

private lemma frontier_ray_zero_mem
    {K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))} {p : (K₂ : Set (EuclideanSpace ℝ (Fin 2)))}
    {θ ψ₀ R s : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ Real.pi)
    (hW : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R =
      {x ∈ Metric.closedBall p.1 R |
        x = p.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ ∧ x = p.1 + ρ • unitDir (ψ₀ + φ)})
    (hs_nn : 0 ≤ s) (hs_lt : s < R) :
    p.1 + s • unitDir ψ₀ ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hx_ball : p.1 + s • unitDir ψ₀ ∈ Metric.ball p.1 R := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hs_nn]; exact hs_lt
  have hx_K : p.1 + s • unitDir ψ₀ ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    (by rw [hW]; refine ⟨Metric.ball_subset_closedBall hx_ball, ?_⟩
        rcases eq_or_lt_of_le hs_nn with rfl | hs_pos
        · exact Or.inl (by simp)
        · exact Or.inr ⟨s, 0, hs_pos, ⟨le_rfl, hθ_pos.le⟩, by simp⟩ :
      p.1 + s • unitDir ψ₀ ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R).1
  refine mem_frontier_of_supporting_ball (n := EuclideanGeometry.rot90 (unitDir ψ₀)) (R := R)
    hx_K hx_ball (by rw [EuclideanGeometry.norm_rot90, norm_unitDir])
    (by rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real,
      EuclideanGeometry.inner_self_rot90, mul_zero]) fun z hz ↦ ?_
  rw [hW] at hz
  rcases hz.2 with rfl | ⟨ρ, φ, hρ_pos, hφ_Icc, rfl⟩
  · simp
  · rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real, inner_unitDir_perpVec2,
      add_sub_cancel_left]
    exact mul_nonneg hρ_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi hφ_Icc.1 (hφ_Icc.2.trans hθ_le))

private lemma frontier_ray_theta_mem
    {K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))} {p : (K₂ : Set (EuclideanSpace ℝ (Fin 2)))}
    {θ ψ₀ R s : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ Real.pi)
    (hW : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R =
      {x ∈ Metric.closedBall p.1 R |
        x = p.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ ∧ x = p.1 + ρ • unitDir (ψ₀ + φ)})
    (hs_nn : 0 ≤ s) (hs_lt : s < R) :
    p.1 + s • unitDir (ψ₀ + θ) ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hx_ball : p.1 + s • unitDir (ψ₀ + θ) ∈ Metric.ball p.1 R := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hs_nn]; exact hs_lt
  have hx_K : p.1 + s • unitDir (ψ₀ + θ) ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    (by rw [hW]; refine ⟨Metric.ball_subset_closedBall hx_ball, ?_⟩
        rcases eq_or_lt_of_le hs_nn with rfl | hs_pos
        · exact Or.inl (by simp)
        · exact Or.inr ⟨s, θ, hs_pos, ⟨hθ_pos.le, le_rfl⟩, rfl⟩ :
      p.1 + s • unitDir (ψ₀ + θ) ∈
        (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R).1
  refine mem_frontier_of_supporting_ball (n := -EuclideanGeometry.rot90 (unitDir (ψ₀ + θ))) (R := R)
    hx_K hx_ball (by rw [norm_neg, EuclideanGeometry.norm_rot90, norm_unitDir])
    (by rw [add_sub_cancel_left, inner_neg_right, inner_smul_left, RCLike.conj_to_real,
      EuclideanGeometry.inner_self_rot90, mul_zero, neg_zero]) fun z hz ↦ ?_
  rw [hW] at hz
  rcases hz.2 with rfl | ⟨ρ, φ, hρ_pos, hφ_Icc, rfl⟩
  · simp
  · rw [add_sub_cancel_left, inner_neg_right, inner_smul_left, RCLike.conj_to_real,
      inner_unitDir_perpVec2, show ψ₀ + φ - (ψ₀ + θ) = -(θ - φ) by ring, Real.sin_neg, mul_neg,
      neg_neg]
    exact mul_nonneg hρ_pos.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hφ_Icc.2) (by linarith [hφ_Icc.1]))

private lemma frontier_ball_wedge_cases
    {K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))} {p : (K₂ : Set (EuclideanSpace ℝ (Fin 2)))}
    {θ ψ₀ R : ℝ} (hθ_le : θ ≤ Real.pi)
    (hW : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R =
      {x ∈ Metric.closedBall p.1 R |
        x = p.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ ∧ x = p.1 + ρ • unitDir (ψ₀ + φ)})
    {w : EuclideanSpace ℝ (Fin 2)} (hw_fr : w ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_ball : w ∈ Metric.ball p.1 R) :
    ∃ s : ℝ, 0 ≤ s ∧ s < R ∧ (w = p.1 + s • unitDir ψ₀ ∨ w = p.1 + s • unitDir (ψ₀ + θ)) := by
  have hw_W : w ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R :=
    ⟨K₂.isClosed.frontier_subset hw_fr, Metric.ball_subset_closedBall hw_ball⟩
  rw [hW] at hw_W
  rcases hw_W.2 with rfl | ⟨ρ, φ, hρ_pos, hφ_Icc, rfl⟩
  · exact ⟨0, le_rfl, by simpa using Metric.mem_ball.mp hw_ball, Or.inl (by simp)⟩
  · have hρ_lt : ρ < R := by
      have h1 := Metric.mem_ball.mp hw_ball
      rwa [dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hρ_pos.le] at h1
    rcases eq_or_lt_of_le hφ_Icc.1 with rfl | hφ_pos
    · exact ⟨ρ, hρ_pos.le, hρ_lt, Or.inl (by simp)⟩
    · rcases eq_or_lt_of_le hφ_Icc.2 with rfl | hφ_lt
      · exact ⟨ρ, hρ_pos.le, hρ_lt, Or.inr rfl⟩
      · exact absurd (open_wedge_mem_interior hθ_le (fun ρ' φ' hρ' hρ'R hφ' ↦ (by
          rw [hW]; refine ⟨?_, Or.inr ⟨ρ', φ', hρ', hφ', rfl⟩⟩
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hρ'.le]
          exact hρ'R : p.1 + ρ' • unitDir (ψ₀ + φ') ∈
            (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R).1)
          hρ_pos hρ_lt hφ_pos hφ_lt) hw_fr.2

private lemma exists_ray_minimizer_of_sum_le_pi
    {p₀ : EuclideanSpace ℝ (Fin 2)} {ψ ρ₁ ρ₂ α₁ α₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hα₁_nn : 0 ≤ α₁) (hα₂_pos : 0 < α₂)
    (hα₂_lt : α₂ < Real.pi) (hsum_le : α₁ + α₂ ≤ Real.pi) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ max ρ₁ ρ₂ ∧
      dist (p₀ + ρ₁ • unitDir (ψ + α₁)) (p₀ + s • unitDir ψ) +
        dist (p₀ + s • unitDir ψ) (p₀ + ρ₂ • unitDir (ψ + α₂)) =
        Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (α₁ + α₂)) := by
  set y₁ : ℝ := ρ₁ * Real.sin α₁; set y₂ : ℝ := ρ₂ * Real.sin α₂
  have hy₁_nn : 0 ≤ y₁ :=
    mul_nonneg hρ₁.le (Real.sin_nonneg_of_nonneg_of_le_pi hα₁_nn (by linarith))
  have hy₂_pos : 0 < y₂ := mul_pos hρ₂ (Real.sin_pos_of_pos_of_lt_pi hα₂_pos hα₂_lt)
  have hden_pos : 0 < y₁ + y₂ := by linarith
  set lam : ℝ := y₁ / (y₁ + y₂)
  have hlam_nn : 0 ≤ lam := div_nonneg hy₁_nn hden_pos.le
  have h1m_pos : 0 < 1 - lam := by rw [sub_pos, div_lt_one hden_pos]; linarith
  set x₁ : EuclideanSpace ℝ (Fin 2) := p₀ + ρ₁ • unitDir (ψ + α₁)
  set x₂' : EuclideanSpace ℝ (Fin 2) := p₀ + ρ₂ • unitDir (ψ - α₂)
  set w : EuclideanSpace ℝ (Fin 2) := (1 - lam) • x₁ + lam • x₂'
  set s : ℝ := ρ₁ * ρ₂ * Real.sin (α₁ + α₂) / (y₁ + y₂)
  have hs_nn : 0 ≤ s := div_nonneg (mul_nonneg (mul_nonneg hρ₁.le hρ₂.le)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hsum_le)) hden_pos.le
  have hw_diff : w - p₀ = (1 - lam) • (ρ₁ • unitDir (ψ + α₁)) +
      lam • (ρ₂ • unitDir (ψ - α₂)) := by dsimp [w, x₁, x₂']; module
  have hw_eq : w = p₀ + s • unitDir ψ := by
    have h1m_eq : 1 - lam = y₂ / (y₁ + y₂) := by dsimp [lam]; field_simp [hden_pos.ne']; ring
    have hcoord : w - p₀ = s • unitDir ψ := by
      rw [hw_diff]; ext i; fin_cases i
      · change (1 - lam) * (ρ₁ * Real.cos (ψ + α₁)) + lam * (ρ₂ * Real.cos (ψ - α₂)) =
            s * Real.cos ψ
        rw [h1m_eq]; dsimp [lam, s, y₁, y₂]; rw [Real.cos_add, Real.cos_sub, Real.sin_add]
        field_simp [hden_pos.ne']; ring
      · change (1 - lam) * (ρ₁ * Real.sin (ψ + α₁)) + lam * (ρ₂ * Real.sin (ψ - α₂)) =
            s * Real.sin ψ
        rw [h1m_eq]; dsimp [lam, s, y₁, y₂]; rw [Real.sin_add, Real.sin_sub, Real.sin_add]
        field_simp [hden_pos.ne']; ring
    rw [← add_sub_cancel p₀ w, hcoord]
  have hs_le : s ≤ max ρ₁ ρ₂ := by
    rw [show s = ‖w - p₀‖ by rw [hw_eq, add_sub_cancel_left, norm_smul_unitDir hs_nn], hw_diff]
    calc ‖(1 - lam) • (ρ₁ • unitDir (ψ + α₁)) + lam • (ρ₂ • unitDir (ψ - α₂))‖
        ≤ ‖(1 - lam) • (ρ₁ • unitDir (ψ + α₁))‖ + ‖lam • (ρ₂ • unitDir (ψ - α₂))‖ :=
          norm_add_le _ _
      _ = (1 - lam) * ρ₁ + lam * ρ₂ := by
          rw [norm_smul (1 - lam), norm_smul lam, Real.norm_of_nonneg h1m_pos.le,
            Real.norm_of_nonneg hlam_nn, norm_smul_unitDir hρ₁.le, norm_smul_unitDir hρ₂.le]
      _ ≤ max ρ₁ ρ₂ := by nlinarith [le_max_left ρ₁ ρ₂, le_max_right ρ₁ ρ₂]
  refine ⟨s, hs_nn, hs_le, ?_⟩
  have hrefl : dist (p₀ + s • unitDir ψ) (p₀ + ρ₂ • unitDir (ψ + α₂)) =
      dist (p₀ + s • unitDir ψ) x₂' := by
    dsimp [x₂']; rw [dist_add_left, dist_add_left, dist_smul_unitDir, dist_smul_unitDir]
    congr 1; rw [show ψ - (ψ + α₂) = -α₂ by ring, show ψ - (ψ - α₂) = α₂ by ring, Real.cos_neg]
  rw [hrefl, ← hw_eq]
  have hd1 : dist x₁ w = lam * dist x₁ x₂' := by
    rw [dist_eq_norm, dist_eq_norm, show x₁ - w = lam • (x₁ - x₂') by dsimp [w]; module,
      norm_smul, Real.norm_of_nonneg hlam_nn]
  have hd2 : dist w x₂' = (1 - lam) * dist x₁ x₂' := by
    rw [dist_eq_norm, dist_eq_norm, show w - x₂' = (1 - lam) • (x₁ - x₂') by dsimp [w]; module,
      norm_smul, Real.norm_of_nonneg h1m_pos.le]
  rw [hd1, hd2, show lam * dist x₁ x₂' + (1 - lam) * dist x₁ x₂' = dist x₁ x₂' by ring]
  dsimp [x₁, x₂']; rw [dist_add_left, dist_smul_unitDir, show ψ + α₁ - (ψ - α₂) = α₁ + α₂ by ring]

private lemma dist_ray_lower_bound
    {p₀ : EuclideanSpace ℝ (Fin 2)} {ψ ρ₁ ρ₂ α₁ α₂ s D : ℝ}
    (hs : 0 ≤ s) (hα₁ : α₁ ∈ Icc 0 Real.pi) (hα₂ : α₂ ∈ Icc 0 Real.pi)
    (hD_le_add : D ≤ ρ₁ + ρ₂)
    (hD_le_cos : α₁ + α₂ ≤ Real.pi →
      D ≤ Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (α₁ + α₂))) :
    D ≤ dist (p₀ + ρ₁ • unitDir (ψ + α₁)) (p₀ + s • unitDir ψ) +
      dist (p₀ + s • unitDir ψ) (p₀ + ρ₂ • unitDir (ψ + α₂)) := by
  by_cases hle : α₁ + α₂ ≤ Real.pi
  · refine (hD_le_cos hle).trans ?_
    set x₁ := p₀ + ρ₁ • unitDir (ψ + α₁); set x₂' := p₀ + ρ₂ • unitDir (ψ - α₂)
    set w := p₀ + s • unitDir ψ
    have hrefl : dist w (p₀ + ρ₂ • unitDir (ψ + α₂)) = dist w x₂' := by
      dsimp [w, x₂']; rw [dist_add_left, dist_add_left, dist_smul_unitDir, dist_smul_unitDir]
      congr 1; rw [show ψ - (ψ + α₂) = -α₂ by ring, show ψ - (ψ - α₂) = α₂ by ring, Real.cos_neg]
    have hx12' : dist x₁ x₂' = Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (α₁ + α₂)) := by
      dsimp [x₁, x₂']
      rw [dist_add_left, dist_smul_unitDir, show ψ + α₁ - (ψ - α₂) = α₁ + α₂ by ring]
    rw [hrefl, ← hx12']; exact dist_triangle x₁ w x₂'
  · push Not at hle; refine hD_le_add.trans ?_
    have hcs : ∀ (ρ α : ℝ),
        ρ - s * Real.cos α ≤ dist (p₀ + ρ • unitDir (ψ + α)) (p₀ + s • unitDir ψ) := fun ρ α ↦ by
      rw [dist_add_left, dist_eq_norm]
      calc ρ - s * Real.cos α
          = ⟪ρ • unitDir (ψ + α) - s • unitDir ψ, unitDir (ψ + α)⟫ := by
            rw [inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
              RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_unitDir,
              inner_unitDir_unitDir, show ψ - (ψ + α) = -α by ring, Real.cos_neg]; ring
        _ ≤ ‖ρ • unitDir (ψ + α) - s • unitDir ψ‖ * ‖unitDir (ψ + α)‖ := real_inner_le_norm _ _
        _ = ‖ρ • unitDir (ψ + α) - s • unitDir ψ‖ := by rw [norm_unitDir, mul_one]
    have h1 := Real.strictAntiOn_cos.antitoneOn
      ⟨sub_nonneg.mpr hα₂.2, by linarith [hα₂.1]⟩ hα₁ (by linarith)
    rw [Real.cos_pi_sub] at h1
    have hd1 := hcs ρ₁ α₁; have hd2 := hcs ρ₂ α₂
    rw [dist_comm (p₀ + s • unitDir ψ)]; nlinarith

private lemma dist_wedge_ray_theta_eq (p₀ : EuclideanSpace ℝ (Fin 2)) (ψ₀ θ ρ₁ ρ₂ t₁ s₂ s : ℝ) :
    dist (p₀ + ρ₁ • unitDir (ψ₀ + t₁)) (p₀ + s • unitDir (ψ₀ + θ)) +
        dist (p₀ + s • unitDir (ψ₀ + θ)) (p₀ + ρ₂ • unitDir (ψ₀ + s₂)) =
      dist (p₀ + ρ₁ • unitDir (-(ψ₀ + θ) + (θ - t₁))) (p₀ + s • unitDir (-(ψ₀ + θ))) +
        dist (p₀ + s • unitDir (-(ψ₀ + θ))) (p₀ + ρ₂ • unitDir (-(ψ₀ + θ) + (θ - s₂))) := by
  congr 1 <;>
    (rw [dist_add_left, dist_add_left, dist_smul_unitDir, dist_smul_unitDir]; congr 1)
  · rw [show ψ₀ + t₁ - (ψ₀ + θ) = -(θ - t₁) by ring,
      show -(ψ₀ + θ) + (θ - t₁) - -(ψ₀ + θ) = θ - t₁ by ring, Real.cos_neg]
  · rw [show ψ₀ + θ - (ψ₀ + s₂) = θ - s₂ by ring,
      show -(ψ₀ + θ) - (-(ψ₀ + θ) + (θ - s₂)) = -(θ - s₂) by ring, Real.cos_neg]

private lemma dist_addCircle_two_theta {θ t₁ t₂ : ℝ} (hθ : 0 < θ)
    (ht₁ : t₁ ∈ Icc 0 θ) (ht₂ : t₂ ∈ Ioo θ (2 * θ)) :
    have : Fact (0 < 2 * θ) := ⟨by positivity⟩
    dist (t₁ : AddCircle (2 * θ)) (t₂ : AddCircle (2 * θ)) =
      min (t₁ + (2 * θ - t₂)) (t₂ - t₁) := by
  have : Fact (0 < 2 * θ) := ⟨by positivity⟩; have h2θ : 0 < 2 * θ := by positivity
  set α₀ := t₁ + (2 * θ - t₂); set αθ := t₂ - t₁
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; linarith [ht₁.1, ht₂.2]
  have hαθ_pos : 0 < αθ := by dsimp [αθ]; linarith [ht₁.2, ht₂.1]
  have hsum : α₀ + αθ = 2 * θ := by dsimp [α₀, αθ]; ring
  rw [dist_comm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  by_cases hle : α₀ ≤ αθ
  · rw [min_eq_left hle]
    have hcoe : ((t₂ - t₁ : ℝ) : AddCircle (2 * θ)) = -((α₀ : ℝ) : AddCircle (2 * θ)) := by
      rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
      exact ⟨-1, by dsimp [α₀]; rw [neg_one_smul]; ring⟩
    rw [hcoe, norm_neg, (AddCircle.norm_coe_eq_abs_iff (2 * θ) h2θ.ne').mpr
      (by rw [abs_of_pos hα₀_pos, abs_of_pos h2θ]; linarith), abs_of_pos hα₀_pos]
  · have hlt : αθ < α₀ := lt_of_not_ge hle
    rw [min_eq_right hlt.le, show t₂ - t₁ = αθ from rfl,
      (AddCircle.norm_coe_eq_abs_iff (2 * θ) h2θ.ne').mpr
        (by rw [abs_of_pos hαθ_pos, abs_of_pos h2θ]; linarith), abs_of_pos hαθ_pos]

/-- **Boundary wedge exact cone chart**: at any boundary point `p ∈ frontier K₂` where
`K₂ ∩ closedBall p R` is a circular sector of opening angle $\theta \in (0, \pi]$, the metric
double `PlanarBodyDouble K₂` admits an apex-fixing closed-ball isometric chart of radius
`r ≤ R / 3` modeled on `Metric.MetricCone (AddCircle (2 * θ))`, mapping `[0, θ]` to the left sheet
and `(θ, 2θ)` (reflected across the boundary rays) to the right sheet. -/
theorem exists_boundary_wedge_coneChart
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (p : (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hp_fr : p.1 ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {θ ψ₀ R : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ Real.pi) (hR : 0 < R)
    (hW : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R =
      {x ∈ Metric.closedBall p.1 R |
        x = p.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ ∧
          x = p.1 + ρ • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]}) :
    have : Fact (0 < 2 * θ) := ⟨by positivity⟩
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall
          (.vertex : Metric.MetricCone (AddCircle (2 * θ))) r → PlanarBodyDouble K₂),
      r ≤ R / 3 ∧ Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ =
        PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) p ∧
      Set.range φ = Metric.closedBall
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) p) r ∧
      (∀ (t ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r), 0 ≤ t → t ≤ θ →
        ∃ (hxK : p.1 + ρ • WithLp.toLp 2 ![Real.cos (ψ₀ + t), Real.sin (ψ₀ + t)] ∈
          (K₂ : Set (EuclideanSpace ℝ (Fin 2)))),
        φ ⟨.ray (t : AddCircle (2 * θ)) ρ hρ, by simpa [Metric.mem_closedBall] using hρr⟩ =
          PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)
            ⟨_, hxK⟩) ∧
      (∀ (t ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r), θ < t → t < 2 * θ →
        ∃ (hxK : p.1 + ρ • WithLp.toLp 2 ![Real.cos (ψ₀ + (2 * θ - t)),
            Real.sin (ψ₀ + (2 * θ - t))] ∈
          (K₂ : Set (EuclideanSpace ℝ (Fin 2)))),
        φ ⟨.ray (t : AddCircle (2 * θ)) ρ hρ, by simpa [Metric.mem_closedBall] using hρr⟩ =
          PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)
            ⟨_, hxK⟩) := by
  have h2θ_pos : 0 < 2 * θ := by positivity
  have : Fact (0 < 2 * θ) := ⟨h2θ_pos⟩
  have hW' : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R =
      {x ∈ Metric.closedBall p.1 R |
        x = p.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ ∧ x = p.1 + ρ • unitDir (ψ₀ + φ)} := hW
  set r : ℝ := R / 3
  have hr_pos : 0 < r := by positivity
  have hr_lt_R : r < R := by dsimp [r]; linarith
  have hinl_eq_inr_p := inl_eq_inr_of_mem_frontier (x := p) hp_fr
  have hwedge_mem : ∀ {ρ α : ℝ}, 0 < ρ → ρ ≤ R → α ∈ Icc 0 θ →
      p.1 + ρ • unitDir (ψ₀ + α) ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun hρ hρR hα ↦ (by
      rw [hW']; refine ⟨?_, Or.inr ⟨_, _, hρ, hα, rfl⟩⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hρ.le]
      exact hρR : p.1 + _ • unitDir (ψ₀ + _) ∈
        (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R).1
  let φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * θ))) r →
      PlanarBodyDouble K₂ := fun z ↦
    match h : z.1 with
    | .vertex =>
        PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) p
    | .ray u ρ hρ =>
        have hρr : ρ ≤ r := by
          have hz := Metric.mem_closedBall.mp z.2; rw [h, Metric.MetricCone.dist_ray_vertex] at hz
          exact hz
        if ht : circleRep u ≤ θ then
          PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)
            ⟨p.1 + ρ • unitDir (ψ₀ + circleRep u),
              hwedge_mem hρ (hρr.trans hr_lt_R.le) ⟨(circleRep_mem u).1, ht⟩⟩
        else
          PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)
            ⟨p.1 + ρ • unitDir (ψ₀ + (2 * θ - circleRep u)),
              hwedge_mem hρ (hρr.trans hr_lt_R.le)
                ⟨by linarith [(circleRep_mem u).2], by linarith [not_le.mp ht]⟩⟩
  have hcross_dist : ∀ {u₁ u₂ : AddCircle (2 * θ)} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
      (hρ₁r : ρ₁ ≤ r) (hρ₂r : ρ₂ ≤ r) (ht₁ : circleRep u₁ ≤ θ) (ht₂ : θ < circleRep u₂),
      dist
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)
          ⟨p.1 + ρ₁ • unitDir (ψ₀ + circleRep u₁),
            hwedge_mem hρ₁ (hρ₁r.trans hr_lt_R.le) ⟨(circleRep_mem u₁).1, ht₁⟩⟩)
        (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)
          ⟨p.1 + ρ₂ • unitDir (ψ₀ + (2 * θ - circleRep u₂)),
            hwedge_mem hρ₂ (hρ₂r.trans hr_lt_R.le)
              ⟨by linarith [(circleRep_mem u₂).2], by linarith⟩⟩) =
        dist (Metric.MetricCone.ray u₁ ρ₁ hρ₁) (.ray u₂ ρ₂ hρ₂) := by
    intro u₁ u₂ ρ₁ ρ₂ hρ₁ hρ₂ hρ₁r hρ₂r ht₁ ht₂
    set t₁ := circleRep u₁; set t₂ := circleRep u₂; set s₂ := 2 * θ - t₂
    have ht₁_mem : t₁ ∈ Icc 0 θ := ⟨(circleRep_mem u₁).1, ht₁⟩
    have ht₂_mem : t₂ ∈ Ioo θ (2 * θ) := ⟨ht₂, (circleRep_mem u₂).2⟩
    have hs₂_pos : 0 < s₂ := by dsimp [s₂]; linarith [ht₂_mem.2]
    have hs₂_lt : s₂ < θ := by dsimp [s₂]; linarith [ht₂_mem.1]
    set α₀ := t₁ + s₂; set αθ := (θ - t₁) + (θ - s₂)
    have hmin_nn : 0 ≤ min α₀ αθ :=
      le_min (by dsimp [α₀]; linarith [ht₁_mem.1, hs₂_pos])
        (by dsimp [αθ]; linarith [ht₁_mem.2, hs₂_lt])
    have hmin_le : min α₀ αθ ≤ Real.pi := by
      have : min α₀ αθ ≤ θ := by
        rcases le_total α₀ αθ with hle | hle
        · rw [min_eq_left hle]; linarith [show α₀ + αθ = 2 * θ by dsimp [α₀, αθ]; ring]
        · rw [min_eq_right hle]; linarith [show α₀ + αθ = 2 * θ by dsimp [α₀, αθ]; ring]
      exact this.trans hθ_le
    have hca : Metric.coneAngle u₁ u₂ = min α₀ αθ := by
      rw [Metric.coneAngle_def, ← coe_circleRep u₁, ← coe_circleRep u₂,
        dist_addCircle_two_theta hθ_pos ht₁_mem ht₂_mem, show t₂ - t₁ = αθ by dsimp [αθ, s₂]; ring]
      exact min_eq_left hmin_le
    set D := dist (Metric.MetricCone.ray u₁ ρ₁ hρ₁) (.ray u₂ ρ₂ hρ₂)
    have hD_eq : D = Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (min α₀ αθ)) := by
      dsimp [D]; rw [Metric.MetricCone.dist_ray_ray, hca]
    have hD_le_add : D ≤ ρ₁ + ρ₂ := Metric.MetricCone.dist_le_add_rad _ _
    have hD_le_sqrt : ∀ {γ : ℝ}, min α₀ αθ ≤ γ → γ ≤ Real.pi →
        D ≤ Real.sqrt (ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos γ) := fun hlo hhi ↦ by
      rw [hD_eq]; refine Real.sqrt_le_sqrt ?_
      have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hmin_nn, hmin_le⟩ ⟨hmin_nn.trans hlo, hhi⟩ hlo
      nlinarith [mul_nonneg (mul_nonneg zero_le_two hρ₁.le) hρ₂.le]
    rw [PaperLib.Metric.MetricGlue.dist_inl_inr]
    refine le_antisymm ?_ (PaperLib.Metric.MetricGlue.le_seamDist fun a ↦ ?_)
    · rcases le_total α₀ αθ with hle | hle
      · obtain ⟨s, hs_nn, hs_le, hsum_eq⟩ := exists_ray_minimizer_of_sum_le_pi (p₀ := p.1)
          (ψ := ψ₀) hρ₁ hρ₂ ht₁_mem.1 hs₂_pos (hs₂_lt.trans_le hθ_le)
          (by rwa [min_eq_left hle] at hmin_le)
        let a : frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
          ⟨p.1 + s • unitDir ψ₀,
            frontier_ray_zero_mem hθ_pos hθ_le hW' hs_nn (by linarith [max_le hρ₁r hρ₂r])⟩
        calc PaperLib.Metric.MetricGlue.seamDist (frontierToBody K₂) (frontierToBody K₂) _ _
            ≤ dist _ (frontierToBody K₂ a) + dist (frontierToBody K₂ a) _ :=
              PaperLib.Metric.MetricGlue.seamDist_le _ _ a
          _ = D := by
              rw [Subtype.dist_eq, Subtype.dist_eq, coe_frontierToBody]
              exact hsum_eq.trans (by rw [hD_eq, min_eq_left hle])
      · obtain ⟨s, hs_nn, hs_le, hsum_eq⟩ := exists_ray_minimizer_of_sum_le_pi (p₀ := p.1)
          (ψ := -(ψ₀ + θ)) hρ₁ hρ₂ (sub_nonneg.mpr ht₁_mem.2) (sub_pos.mpr hs₂_lt)
          (by linarith) (by rwa [min_eq_right hle] at hmin_le)
        let a : frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
          ⟨p.1 + s • unitDir (ψ₀ + θ),
            frontier_ray_theta_mem hθ_pos hθ_le hW' hs_nn (by linarith [max_le hρ₁r hρ₂r])⟩
        calc PaperLib.Metric.MetricGlue.seamDist (frontierToBody K₂) (frontierToBody K₂) _ _
            ≤ dist _ (frontierToBody K₂ a) + dist (frontierToBody K₂ a) _ :=
              PaperLib.Metric.MetricGlue.seamDist_le _ _ a
          _ = D := by
              rw [Subtype.dist_eq, Subtype.dist_eq, coe_frontierToBody]
              exact (dist_wedge_ray_theta_eq p.1 ψ₀ θ ρ₁ ρ₂ t₁ s₂ s).trans
                (hsum_eq.trans (by rw [hD_eq, min_eq_right hle]))
    · rw [Subtype.dist_eq, Subtype.dist_eq, coe_frontierToBody]
      change D ≤ dist (p.1 + ρ₁ • unitDir (ψ₀ + t₁)) a.1 +
        dist a.1 (p.1 + ρ₂ • unitDir (ψ₀ + s₂))
      by_cases ha_ball : a.1 ∈ Metric.ball p.1 R
      · obtain ⟨s, hs_nn, _, ha_eq | ha_eq⟩ := frontier_ball_wedge_cases hθ_le hW' a.2 ha_ball
        · rw [ha_eq]
          exact dist_ray_lower_bound (p₀ := p.1) (ψ := ψ₀) hs_nn
            ⟨ht₁_mem.1, ht₁_mem.2.trans hθ_le⟩ ⟨hs₂_pos.le, hs₂_lt.le.trans hθ_le⟩
            hD_le_add fun hpi ↦ hD_le_sqrt (min_le_left _ _) hpi
        · rw [ha_eq, dist_wedge_ray_theta_eq]
          exact dist_ray_lower_bound (p₀ := p.1) (ψ := -(ψ₀ + θ)) hs_nn
            ⟨sub_nonneg.mpr ht₁_mem.2, by linarith [ht₁_mem.1]⟩
            ⟨sub_nonneg.mpr hs₂_lt.le, by linarith [hs₂_pos]⟩
            hD_le_add fun hpi ↦ hD_le_sqrt (min_le_right _ _) hpi
      · rw [Metric.mem_ball, not_lt] at ha_ball
        have ht1 := dist_triangle a.1 (p.1 + ρ₁ • unitDir (ψ₀ + t₁)) p.1
        have ht2 := dist_triangle a.1 (p.1 + ρ₂ • unitDir (ψ₀ + s₂)) p.1
        rw [show dist (p.1 + ρ₁ • unitDir (ψ₀ + t₁)) p.1 = ρ₁ by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hρ₁.le],
          dist_comm a.1 (p.1 + ρ₁ • unitDir (ψ₀ + t₁))] at ht1
        rw [show dist (p.1 + ρ₂ • unitDir (ψ₀ + s₂)) p.1 = ρ₂ by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hρ₂.le]] at ht2
        dsimp [r] at hρ₁r hρ₂r; linarith
  have hca_same : ∀ {u₁ u₂ : AddCircle (2 * θ)}, |circleRep u₁ - circleRep u₂| ≤ θ →
      Metric.coneAngle u₁ u₂ = |circleRep u₁ - circleRep u₂| := fun {u₁ u₂} hab ↦ by
    calc Metric.coneAngle u₁ u₂
        = Metric.coneAngle (circleRep u₁ : AddCircle (2 * θ))
            (circleRep u₂ : AddCircle (2 * θ)) := by rw [coe_circleRep, coe_circleRep]
      _ = |circleRep u₁ - circleRep u₂| :=
          coneAngle_addCircle_of_abs_le (by linarith) (by linarith)
  have hdist_vert_ray : ∀ (u : AddCircle (2 * θ)) (ρ : ℝ) (hρ : 0 < ρ)
      (h1 : (.vertex : Metric.MetricCone (AddCircle (2 * θ))) ∈ Metric.closedBall .vertex r)
      (h2 : Metric.MetricCone.ray u ρ hρ ∈ Metric.closedBall .vertex r),
      dist (φ ⟨.vertex, h1⟩) (φ ⟨.ray u ρ hρ, h2⟩) = ρ := fun u ρ hρ _ _ ↦ by
    dsimp only [φ]
    split_ifs
    · rw [PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, dist_comm, dist_eq_norm,
        add_sub_cancel_left, norm_smul_unitDir hρ.le]
    · rw [hinl_eq_inr_p, PaperLib.Metric.MetricGlue.dist_inr_inr, Subtype.dist_eq, dist_comm,
        dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hρ.le]
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ by
    cases x₁ with
    | vertex =>
      cases x₂ with
      | vertex => simp [φ]
      | ray u₂ ρ₂ hρ₂ =>
        rw [hdist_vert_ray u₂ ρ₂ hρ₂ hx₁ hx₂, Subtype.dist_eq, Metric.MetricCone.dist_vertex_ray]
    | ray u₁ ρ₁ hρ₁ =>
      have hρ₁r : ρ₁ ≤ r := by
        simpa [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex] using hx₁
      cases x₂ with
      | vertex =>
        rw [dist_comm, hdist_vert_ray u₁ ρ₁ hρ₁ hx₂ hx₁, Subtype.dist_eq,
          Metric.MetricCone.dist_ray_vertex]
      | ray u₂ ρ₂ hρ₂ =>
        have hρ₂r : ρ₂ ≤ r := by
          simpa [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex] using hx₂
        dsimp only [φ]
        split_ifs with ht₁ ht₂ ht₂
        · rw [PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, Subtype.dist_eq,
            dist_add_left, dist_smul_unitDir, Metric.MetricCone.dist_ray_ray]; congr 1
          rw [hca_same (abs_le.mpr ⟨by linarith [(circleRep_mem u₁).1, ht₂],
            by linarith [ht₁, (circleRep_mem u₂).1]⟩), Real.cos_abs, add_sub_add_left_eq_sub]
        · exact hcross_dist hρ₁ hρ₂ hρ₁r hρ₂r ht₁ (not_le.mp ht₂)
        · rw [dist_comm]
          exact (hcross_dist hρ₂ hρ₁ hρ₂r hρ₁r ht₂ (not_le.mp ht₁)).trans (dist_comm _ _)
        · rw [PaperLib.Metric.MetricGlue.dist_inr_inr, Subtype.dist_eq, Subtype.dist_eq,
            dist_add_left, dist_smul_unitDir, Metric.MetricCone.dist_ray_ray]; congr 1
          rw [hca_same (abs_le.mpr ⟨by linarith [(circleRep_mem u₂).2, not_le.mp ht₁],
            by linarith [(circleRep_mem u₁).2, not_le.mp ht₂]⟩), Real.cos_abs,
            show ψ₀ + (2 * θ - circleRep u₁) - (ψ₀ + (2 * θ - circleRep u₂)) =
              -(circleRep u₁ - circleRep u₂) by ring, Real.cos_neg]
  have hφ_vert : φ ⟨.vertex, Metric.mem_closedBall_self hr_pos.le⟩ =
      PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) p :=
        rfl
  have hφ_left : ∀ (t ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r), 0 ≤ t → t ≤ θ →
      ∃ (hxK : p.1 + ρ • unitDir (ψ₀ + t) ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2)))),
        φ ⟨.ray (t : AddCircle (2 * θ)) ρ hρ, by simpa [Metric.mem_closedBall] using hρr⟩ =
          PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)
            ⟨_, hxK⟩ := fun t ρ hρ hρr ht0 htθ ↦ by
    have hrep_t : circleRep (t : AddCircle (2 * θ)) = t := circleRep_coe ht0 (by linarith)
    refine ⟨hwedge_mem hρ (hρr.trans hr_lt_R.le) ⟨ht0, htθ⟩, ?_⟩
    dsimp only [φ]; rw [dite_eq_left (by rwa [hrep_t])]; congr 1
    exact Subtype.ext (by simp [hrep_t])
  have hφ_right : ∀ (t ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r), θ < t → t < 2 * θ →
      ∃ (hxK : p.1 + ρ • unitDir (ψ₀ + (2 * θ - t)) ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2)))),
        φ ⟨.ray (t : AddCircle (2 * θ)) ρ hρ, by simpa [Metric.mem_closedBall] using hρr⟩ =
          PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)
            ⟨_, hxK⟩ := fun t ρ hρ hρr htθ ht2 ↦ by
    have hrep_t : circleRep (t : AddCircle (2 * θ)) = t := circleRep_coe (by linarith) ht2
    refine ⟨hwedge_mem hρ (hρr.trans hr_lt_R.le) ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only [φ]; rw [dite_eq_right (by rw [hrep_t]; exact not_le.mpr htθ)]
    congr 1; exact Subtype.ext (by simp [hrep_t])
  have hφ_rng : Set.range φ = Metric.closedBall
      (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) p) r := by
    ext q
    refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ by
        rw [Metric.mem_closedBall, ← hφ_vert,
          hφ_iso.dist_eq z ⟨.vertex, Metric.mem_closedBall_self hr_pos.le⟩]
        exact Metric.mem_closedBall.mp z.2,
      fun hq ↦ ?_⟩
    rw [Metric.mem_closedBall] at hq
    have hdecomp : ∀ x : (K₂ : Set (EuclideanSpace ℝ (Fin 2))), dist x p ≤ r →
        x = p ∨ ∃ (ρ s : ℝ), 0 < ρ ∧ ρ ≤ r ∧ s ∈ Icc 0 θ ∧
          x.1 = p.1 + ρ • unitDir (ψ₀ + s) := fun x hx ↦ by
      have hx_W : x.1 ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R :=
        ⟨x.2, Metric.mem_closedBall.mpr (hx.trans hr_lt_R.le)⟩
      rw [hW'] at hx_W
      rcases hx_W.2 with hx_p | ⟨ρ, s, hρ_pos, hs_Icc, hx_eq⟩
      · exact Or.inl (Subtype.ext hx_p)
      · have hρr : ρ ≤ r := by
          have h1 : dist x.1 p.1 ≤ r := hx
          rwa [hx_eq, dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hρ_pos.le] at h1
        exact Or.inr ⟨ρ, s, hρ_pos, hρr, hs_Icc, hx_eq⟩
    induction q using PaperLib.Metric.MetricGlue.ind with
    | hl x =>
      rw [PaperLib.Metric.MetricGlue.dist_inl_inl] at hq
      rcases hdecomp x hq with rfl | ⟨ρ, t, hρ_pos, hρr, ht_Icc, hx_eq⟩
      · exact ⟨⟨.vertex, Metric.mem_closedBall_self hr_pos.le⟩, hφ_vert⟩
      · obtain ⟨_, hφ_eq⟩ := hφ_left t ρ hρ_pos hρr ht_Icc.1 ht_Icc.2
        exact ⟨⟨.ray (t : AddCircle (2 * θ)) ρ hρ_pos, by simpa [Metric.mem_closedBall] using hρr⟩,
          by rw [hφ_eq]; exact congrArg _ (Subtype.ext hx_eq.symm)⟩
    | hr x =>
      rw [hinl_eq_inr_p, PaperLib.Metric.MetricGlue.dist_inr_inr] at hq
      rcases hdecomp x hq with rfl | ⟨ρ, s, hρ_pos, hρr, hs_Icc, hx_eq⟩
      · exact ⟨⟨.vertex, Metric.mem_closedBall_self hr_pos.le⟩, hφ_vert.trans hinl_eq_inr_p⟩
      · rcases eq_or_lt_of_le hs_Icc.1 with h0 | hs_pos
        · have hx_fr : x.1 ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
            rw [hx_eq, ← h0, add_zero]
            exact frontier_ray_zero_mem hθ_pos hθ_le hW' hρ_pos.le (hρr.trans_lt hr_lt_R)
          obtain ⟨_, hφ_eq⟩ := hφ_left 0 ρ hρ_pos hρr le_rfl hθ_pos.le
          exact ⟨⟨.ray ((0 : ℝ) : AddCircle (2 * θ)) ρ hρ_pos,
            by simpa [Metric.mem_closedBall] using hρr⟩,
            by rw [hφ_eq, ← inl_eq_inr_of_mem_frontier hx_fr]
               exact congrArg _ (Subtype.ext (by rw [hx_eq, ← h0]))⟩
        · rcases eq_or_lt_of_le hs_Icc.2 with hseq | hs_lt
          · have hx_fr : x.1 ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
              rw [hx_eq, hseq]
              exact frontier_ray_theta_mem hθ_pos hθ_le hW' hρ_pos.le (hρr.trans_lt hr_lt_R)
            obtain ⟨_, hφ_eq⟩ := hφ_left θ ρ hρ_pos hρr hθ_pos.le le_rfl
            exact ⟨⟨.ray (θ : AddCircle (2 * θ)) ρ hρ_pos,
              by simpa [Metric.mem_closedBall] using hρr⟩,
              by rw [hφ_eq, ← inl_eq_inr_of_mem_frontier hx_fr]
                 exact congrArg _ (Subtype.ext (by rw [hx_eq, hseq]))⟩
          · obtain ⟨_, hφ_eq⟩ :=
              hφ_right (2 * θ - s) ρ hρ_pos hρr (by linarith) (by linarith)
            exact ⟨⟨.ray ((2 * θ - s : ℝ) : AddCircle (2 * θ)) ρ hρ_pos,
              by simpa [Metric.mem_closedBall] using hρr⟩,
              by rw [hφ_eq]; exact congrArg _ (Subtype.ext (by rw [hx_eq]; ring_nf))⟩
  exact ⟨r, hr_pos, φ, le_rfl, hφ_iso, hφ_vert, hφ_rng, hφ_left, hφ_right⟩

/-! ### 4. Boundary Wedge Sector Pullbacks -/

private lemma mem_addCircle_image_Icc_of_lt_period {P t a b : ℝ} (hP : 0 < P)
    (ht0 : 0 ≤ t) (htP : t < P) (ha0 : 0 ≤ a) (hbP : b < P) :
    (t : AddCircle P) ∈ (fun u : ℝ ↦ (u : AddCircle P)) '' Icc a b ↔ t ∈ Icc a b := by
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun ht ↦ ⟨t, ht, rfl⟩⟩
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp heq
  dsimp at hk; rw [zsmul_eq_mul] at hk
  have hk_eq : (k : ℝ) * P = t - u := by linarith
  have h1 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith [hu.2])
  have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [hu.1])
  have hk0 : k = 0 := by omega
  subst hk0; exact (show u = t by simp at hk_eq; linarith) ▸ hu

private lemma mem_addCircle_image_Icc_wrap {P t c e : ℝ} (hP : 0 < P)
    (ht0 : 0 ≤ t) (htP : t < P) (he0 : 0 ≤ e) (hec : e < c) (hcP : c < P) :
    (t : AddCircle P) ∈ (fun u : ℝ ↦ (u : AddCircle P)) '' Icc c (P + e) ↔
      c ≤ t ∨ t ≤ e := by
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun h ↦ h.elim (fun hct ↦ ⟨t, ⟨hct, by linarith⟩, rfl⟩)
    (fun hte ↦ ⟨t + P, ⟨by linarith, by linarith⟩,
      QuotientAddGroup.eq.mpr ⟨-1, by dsimp; rw [neg_one_smul]; ring⟩⟩)⟩
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp heq
  dsimp at hk; rw [zsmul_eq_mul] at hk
  have hk_eq : (k : ℝ) * P = t - u := by linarith
  have h1 : -2 < k := by exact_mod_cast (show (-2 : ℝ) < k by nlinarith [hu.2])
  have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [hu.1])
  have hk01 : k = 0 ∨ k = -1 := by omega
  rcases hk01 with rfl | rfl
  · left; simp at hk_eq; linarith [hu.1]
  · right; simp at hk_eq; linarith [hu.2]

/-- **Double-chord half-plane pullback at a boundary wedge**: if `K₂ ∩ closedBall p R` is a wedge
of angle $\theta \in (0, \pi]$ and `q - p` points along an interior angle
$\varphi_q \in (0, \theta)$, then the boundary wedge cone chart of `PlanarBodyDouble K₂` at `inl p`
pulls the double-sided half-planes `Hpos` and `Hneg` back to complementary cone sectors of angles
$2(\theta - \varphi_q)$ and $2\varphi_q$. -/
theorem hasConeSectorAngles_doubleChord_at_boundary
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (p q : (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hp_fr : p.1 ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {θ ψ₀ R φ_q L : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ Real.pi) (hR : 0 < R)
    (hφq_pos : 0 < φ_q) (hφq_lt : φ_q < θ) (hL : 0 < L)
    (hq_dir : q.1 - p.1 =
      L • WithLp.toLp 2 ![Real.cos (ψ₀ + φ_q), Real.sin (ψ₀ + φ_q)])
    (hW : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R =
      {x ∈ Metric.closedBall p.1 R |
        x = p.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ ∧
          x = p.1 + ρ • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]}) :
    have : Fact (0 < 2 * θ) := ⟨by positivity⟩
    let Hpos := {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ ⟪x - p.1, EuclideanGeometry.rot90 (q.1 - p.1)⟫}
    let Hneg := {x : EuclideanSpace ℝ (Fin 2) | ⟪x - p.1, EuclideanGeometry.rot90 (q.1 - p.1)⟫ ≤ 0}
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall
          (.vertex : Metric.MetricCone (AddCircle (2 * θ))) r → PlanarBodyDouble K₂),
      Isometry φ ∧ φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ =
        PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) p ∧
      Set.range φ = Metric.closedBall
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) p) r ∧
      φ ⁻¹' (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) Hpos ∪
        PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂) Hpos) =
        {z | z.1 ∈ coneSector (2 * θ) φ_q (2 * θ - φ_q)} ∧
      φ ⁻¹' (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) Hneg ∪
        PaperLib.Metric.MetricGlue.liftBodySetRight (isometry_frontierToBody K₂) Hneg) =
        {z | z.1 ∈ coneSector (2 * θ) (2 * θ - φ_q) (2 * θ + φ_q)} := by
  have h2θ_pos : 0 < 2 * θ := by positivity
  have : Fact (0 < 2 * θ) := ⟨h2θ_pos⟩
  intro Hpos Hneg
  obtain ⟨r, hr, φ, _, hφ_iso, hφ_vert, hφ_rng, hφ_left, hφ_right⟩ :=
    exists_boundary_wedge_coneChart K₂ p hp_fr hθ_pos hθ_le hR hW
  have hinner_dir : ∀ {ρ s : ℝ},
      ⟪ρ • unitDir (ψ₀ + s), EuclideanGeometry.rot90 (q.1 - p.1)⟫ =
        ρ * L * Real.sin (s - φ_q) := fun {ρ s} ↦ by
    rw [hq_dir, perpVec2_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    change ρ * (L * ⟪unitDir (ψ₀ + s), EuclideanGeometry.rot90 (unitDir (ψ₀ + φ_q))⟫) = _
    rw [inner_unitDir_perpVec2, show ψ₀ + s - (ψ₀ + φ_q) = s - φ_q by ring]; ring
  have hsin_nn : ∀ {s : ℝ}, s ∈ Icc 0 θ → (0 ≤ Real.sin (s - φ_q) ↔ φ_q ≤ s) := fun {s} hs ↦
    ⟨fun hnn ↦ by
      by_contra hlt; push Not at hlt
      have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [hs.1])
      rw [show s - φ_q = -(φ_q - s) by ring, Real.sin_neg] at hnn; linarith,
     fun hle ↦ Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) (by linarith [hs.2])⟩
  have hsin_np : ∀ {s : ℝ}, s ∈ Icc 0 θ → (Real.sin (s - φ_q) ≤ 0 ↔ s ≤ φ_q) := fun {s} hs ↦
    ⟨fun hnp ↦ by
      by_contra hgt; push Not at hgt
      linarith [Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith [hs.2])],
     fun hle ↦ by
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) (by linarith [hs.1])
      rw [show s - φ_q = -(φ_q - s) by ring, Real.sin_neg]; linarith⟩
  refine ⟨r, hr, φ, hφ_iso, hφ_vert, hφ_rng, ?_, ?_⟩
  · ext ⟨z, hz⟩; cases z with
    | vertex =>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, vertex_mem_coneSector, iff_true]
      rw [hφ_vert, inl_mem_liftUnion_iff]
      change 0 ≤ ⟪p.1 - p.1, EuclideanGeometry.rot90 (q.1 - p.1)⟫; simp
    | ray u ρ hρ =>
      have hρr : ρ ≤ r := by
        simpa [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex] using hz
      set t := circleRep u; have ht := circleRep_mem u
      rw [← coe_circleRep u]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ]
      rw [mem_addCircle_image_Icc_of_lt_period h2θ_pos ht.1 ht.2 hφq_pos.le (by linarith)]
      by_cases htθ : t ≤ θ
      · obtain ⟨_, hφ_eq⟩ := hφ_left t ρ hρ hρr ht.1 htθ
        rw [hφ_eq, inl_mem_liftUnion_iff]
        change 0 ≤ ⟪p.1 + ρ • unitDir (ψ₀ + t) - p.1, EuclideanGeometry.rot90 (q.1 - p.1)⟫ ↔ _
        rw [add_sub_cancel_left, hinner_dir, mul_nonneg_iff_right_nonneg_of_pos (mul_pos hρ hL),
          hsin_nn ⟨ht.1, htθ⟩]
        exact ⟨fun h ↦ ⟨h, by linarith⟩, fun h ↦ h.1⟩
      · obtain ⟨_, hφ_eq⟩ := hφ_right t ρ hρ hρr (not_le.mp htθ) ht.2
        rw [hφ_eq, inr_mem_liftUnion_iff]
        change 0 ≤ ⟪p.1 + ρ • unitDir (ψ₀ + (2 * θ - t)) - p.1,
            EuclideanGeometry.rot90 (q.1 - p.1)⟫ ↔ _
        rw [add_sub_cancel_left, hinner_dir, mul_nonneg_iff_right_nonneg_of_pos (mul_pos hρ hL),
          hsin_nn ⟨by linarith [ht.2], by linarith [not_le.mp htθ]⟩]
        exact ⟨fun h ↦ ⟨by linarith [not_le.mp htθ], by linarith⟩, fun h ↦ by linarith [h.2]⟩
  · ext ⟨z, hz⟩; cases z with
    | vertex =>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, vertex_mem_coneSector, iff_true]
      rw [hφ_vert, inl_mem_liftUnion_iff]
      change ⟪p.1 - p.1, EuclideanGeometry.rot90 (q.1 - p.1)⟫ ≤ 0; simp
    | ray u ρ hρ =>
      have hρr : ρ ≤ r := by
        simpa [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex] using hz
      set t := circleRep u; have ht := circleRep_mem u
      rw [← coe_circleRep u]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ]
      rw [mem_addCircle_image_Icc_wrap h2θ_pos ht.1 ht.2 hφq_pos.le (by linarith) (by linarith)]
      by_cases htθ : t ≤ θ
      · obtain ⟨_, hφ_eq⟩ := hφ_left t ρ hρ hρr ht.1 htθ
        rw [hφ_eq, inl_mem_liftUnion_iff]
        change ⟪p.1 + ρ • unitDir (ψ₀ + t) - p.1, EuclideanGeometry.rot90 (q.1 - p.1)⟫ ≤ 0 ↔ _
        rw [add_sub_cancel_left, hinner_dir, mul_nonpos_iff_right_of_pos (mul_pos hρ hL),
          hsin_np ⟨ht.1, htθ⟩]
        exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h1 ↦ by linarith) id⟩
      · obtain ⟨_, hφ_eq⟩ := hφ_right t ρ hρ hρr (not_le.mp htθ) ht.2
        rw [hφ_eq, inr_mem_liftUnion_iff]
        change ⟪p.1 + ρ • unitDir (ψ₀ + (2 * θ - t)) - p.1,
            EuclideanGeometry.rot90 (q.1 - p.1)⟫ ≤ 0 ↔ _
        rw [add_sub_cancel_left, hinner_dir, mul_nonpos_iff_right_of_pos (mul_pos hρ hL),
          hsin_np ⟨by linarith [ht.2], by linarith [not_le.mp htθ]⟩]
        exact ⟨fun h ↦ Or.inl (by linarith),
          fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ by linarith [not_le.mp htθ])⟩

/-- **Front-sheet sub-sector pullback at a boundary wedge**: if `K₂ ∩ closedBall p R` is a wedge of
angle $\theta \in (0, \pi]$ and `S ⊆ ℝ²` cuts out the sub-sector `[a, b] ⊆ [0, θ]` inside
`closedBall p R` ($0 \le a < b \le \theta$), then the boundary wedge cone chart of
`PlanarBodyDouble K₂` at `inl p` pulls `liftBodySetLeft S` and
`liftBodySetLeft (closure (K₂ \ S)) ∪ Set.range inr` back to the complementary cone sectors
`[a, b]` (angle $b - a$) and `[b, a + 2θ]` (angle $2\theta - (b - a)$). -/
theorem hasConeSectorAngles_frontSubsector_at_boundary
    (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (p : (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hp_fr : p.1 ∈ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))
    {θ ψ₀ R a b : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ Real.pi) (hR : 0 < R)
    (ha0 : 0 ≤ a) (hab : a < b) (hbθ : b ≤ θ)
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R =
      {x ∈ Metric.closedBall p.1 R |
        x = p.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ ∧
          x = p.1 + ρ • WithLp.toLp 2 ![Real.cos (ψ₀ + φ), Real.sin (ψ₀ + φ)]})
    (hS : S ∩ Metric.closedBall p.1 R =
      {x ∈ Metric.closedBall p.1 R |
        x = p.1 ∨ ∃ (ρ t : ℝ), 0 < ρ ∧ t ∈ Set.Icc a b ∧
          x = p.1 + ρ • WithLp.toLp 2 ![Real.cos (ψ₀ + t), Real.sin (ψ₀ + t)]}) :
    have : Fact (0 < 2 * θ) := ⟨by positivity⟩
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall
          (.vertex : Metric.MetricCone (AddCircle (2 * θ))) r → PlanarBodyDouble K₂),
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ =
        PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) p ∧
      Set.range φ = Metric.closedBall
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) p) r ∧
      φ ⁻¹' PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) S =
        {z | z.1 ∈ coneSector (2 * θ) a b} ∧
      φ ⁻¹' (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂)
          (closure ((K₂ : Set (EuclideanSpace ℝ (Fin 2))) \ S)) ∪
        Set.range (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂))) =
        {z | z.1 ∈ coneSector (2 * θ) b (a + 2 * θ)} := by
  have h2θ_pos : 0 < 2 * θ := by positivity
  have : Fact (0 < 2 * θ) := ⟨h2θ_pos⟩
  have : CompleteSpace (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isClosed_frontier.completeSpace_coe
  have hW' : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R =
      {x ∈ Metric.closedBall p.1 R |
        x = p.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θ ∧ x = p.1 + ρ • unitDir (ψ₀ + φ)} := hW
  have hS' : S ∩ Metric.closedBall p.1 R =
      {x ∈ Metric.closedBall p.1 R |
        x = p.1 ∨ ∃ (ρ t : ℝ), 0 < ρ ∧ t ∈ Set.Icc a b ∧ x = p.1 + ρ • unitDir (ψ₀ + t)} := hS
  obtain ⟨r, hr, φ, hr_le, hφ_iso, hφ_vert, hφ_rng, hφ_left, hφ_right⟩ :=
    exists_boundary_wedge_coneChart K₂ p hp_fr hθ_pos hθ_le hR hW
  have hr_lt_R : r < R := by linarith
  have hwedge_mem : ∀ {ρ α : ℝ}, 0 < ρ → ρ ≤ R → α ∈ Icc 0 θ →
      p.1 + ρ • unitDir (ψ₀ + α) ∈ (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun hρ hρR hα ↦ (by
      rw [hW']; refine ⟨?_, Or.inr ⟨_, _, hρ, hα, rfl⟩⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hρ.le]
      exact hρR : p.1 + _ • unitDir (ψ₀ + _) ∈
        (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall p.1 R).1
  have hS_mem_iff : ∀ {ρ t : ℝ}, 0 < ρ → ρ ≤ R → t ∈ Icc 0 θ →
      (p.1 + ρ • unitDir (ψ₀ + t) ∈ S ↔ t ∈ Icc a b) := fun {ρ t} hρ hρR ht ↦ by
    have hcl : p.1 + ρ • unitDir (ψ₀ + t) ∈ Metric.closedBall p.1 R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_unitDir hρ.le]
      exact hρR
    refine ⟨fun hxS ↦ ?_, fun htab ↦ (by rw [hS']; exact ⟨hcl, Or.inr ⟨ρ, t, hρ, htab, rfl⟩⟩ :
      p.1 + ρ • unitDir (ψ₀ + t) ∈ S ∩ Metric.closedBall p.1 R).1⟩
    have hmem : p.1 + ρ • unitDir (ψ₀ + t) ∈ S ∩ Metric.closedBall p.1 R := ⟨hxS, hcl⟩
    rw [hS'] at hmem
    rcases hmem.2 with hp_eq | ⟨ρ', t', hρ', ht', heq⟩
    · have hn := congrArg (‖·‖) (show ρ • unitDir (ψ₀ + t) = 0 by simpa using hp_eq)
      rw [norm_smul_unitDir hρ.le, norm_zero] at hn; linarith
    · exact (smul_unitDir_inj hρ hρ' hθ_le ht ⟨ha0.trans ht'.1, ht'.2.trans hbθ⟩
        (by simpa [add_left_cancel_iff] using heq)).2 ▸ ht'
  have hopen_not_fr : ∀ {ρ s : ℝ}, 0 < ρ → ρ < R → 0 < s → s < θ →
      p.1 + ρ • unitDir (ψ₀ + s) ∉ frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun hρ hρR hs0 hsθ hfr ↦ hfr.2 (open_wedge_mem_interior hθ_le
      (fun _ _ hρ' hρ'R hφ' ↦ hwedge_mem hρ' hρ'R hφ') hρ hρR hs0 hsθ)
  have hcl_of_step : ∀ {ρ t d : ℝ}, 0 < ρ → ρ ≤ R →
      (∀ n : ℕ, t + d / ((n : ℝ) + 2) ∈ Icc 0 θ ∧ t + d / ((n : ℝ) + 2) ∉ Icc a b) →
      p.1 + ρ • unitDir (ψ₀ + t) ∈ closure ((K₂ : Set (EuclideanSpace ℝ (Fin 2))) \ S) := by
    intro ρ t d hρ hρR hstep
    have harg : Tendsto (fun n : ℕ ↦ ψ₀ + (t + d / ((n : ℝ) + 2))) atTop (𝓝 (ψ₀ + t)) := by
      simpa [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.add
        ((tendsto_const_div_atTop_nhds_zero_nat d).comp (tendsto_add_atTop_nat 2)))
    have htend : Tendsto (fun n : ℕ ↦ p.1 + ρ • unitDir (ψ₀ + (t + d / ((n : ℝ) + 2))))
        atTop (𝓝 (p.1 + ρ • unitDir (ψ₀ + t))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.smul ((continuous_unitDir.tendsto _).comp harg))
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      ⟨hwedge_mem hρ hρR (hstep n).1,
        by rw [hS_mem_iff hρ hρR (hstep n).1]; exact (hstep n).2⟩)
  refine ⟨r, hr, φ, hφ_iso, hφ_vert, hφ_rng, ?_, ?_⟩
  · ext ⟨z, hz⟩; cases z with
    | vertex =>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, vertex_mem_coneSector, iff_true]
      rw [hφ_vert, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff]
      exact ⟨p, (by rw [hS']; exact ⟨Metric.mem_closedBall_self hR.le, Or.inl rfl⟩ :
        p.1 ∈ S ∩ Metric.closedBall p.1 R).1, rfl⟩
    | ray u ρ hρ =>
      have hρr : ρ ≤ r := by
        simpa [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex] using hz
      set t := circleRep u; have ht := circleRep_mem u
      rw [← coe_circleRep u]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ]
      rw [mem_addCircle_image_Icc_of_lt_period h2θ_pos ht.1 ht.2 ha0 (by linarith)]
      by_cases htθ : t ≤ θ
      · obtain ⟨hxK, hφ_eq⟩ := hφ_left t ρ hρ hρr ht.1 htθ
        rw [hφ_eq, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff]
        refine ⟨fun ⟨x, hxS, heq⟩ ↦ ?_, fun htab ↦ ⟨⟨p.1 + ρ • unitDir (ψ₀ + t), hxK⟩,
            (hS_mem_iff hρ (hρr.trans hr_lt_R.le) ⟨ht.1, htθ⟩).mpr htab, rfl⟩⟩
        have hval : x.1 = p.1 + ρ • unitDir (ψ₀ + t) :=
          congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl _ _).injective heq)
        exact (hS_mem_iff hρ (hρr.trans hr_lt_R.le) ⟨ht.1, htθ⟩).mp (hval ▸ hxS)
      · obtain ⟨hxK, hφ_eq⟩ := hφ_right t ρ hρ hρr (not_le.mp htθ) ht.2
        rw [hφ_eq, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff]
        refine ⟨fun ⟨x, _, heq⟩ ↦ ?_, fun htab ↦ by linarith [htab.2, not_le.mp htθ]⟩
        let y : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
          ⟨p.1 + ρ • unitDir (ψ₀ + (2 * θ - t)), hxK⟩
        obtain ⟨a_fr, _, ha2⟩ := (PaperLib.Metric.MetricGlue.inl_eq_inr_iff _ _ x y).mp heq
        have hfr : p.1 + ρ • unitDir (ψ₀ + (2 * θ - t)) = a_fr.1 := by
          have := congrArg Subtype.val ha2; simpa [y, coe_frontierToBody] using this.symm
        exact absurd (hfr ▸ a_fr.2)
          (hopen_not_fr hρ (hρr.trans_lt hr_lt_R) (by linarith [ht.2])
            (by linarith [not_le.mp htθ]))
  · ext ⟨z, hz⟩; cases z with
    | vertex =>
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, vertex_mem_coneSector,
        iff_true]
      exact Or.inr ⟨p, by rw [hφ_vert, inl_eq_inr_of_mem_frontier hp_fr]⟩
    | ray u ρ hρ =>
      have hρr : ρ ≤ r := by
        simpa [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex] using hz
      set t := circleRep u; have ht := circleRep_mem u
      rw [← coe_circleRep u]
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq,
        PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff, ray_mem_coneSector_iff hρ]
      rw [show a + 2 * θ = 2 * θ + a by ring,
        mem_addCircle_image_Icc_wrap h2θ_pos ht.1 ht.2 ha0 hab (by linarith)]
      by_cases htθ : t ≤ θ
      · obtain ⟨hxK, hφ_eq⟩ := hφ_left t ρ hρ hρr ht.1 htθ
        let xK : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) := ⟨p.1 + ρ • unitDir (ψ₀ + t), hxK⟩
        rw [hφ_eq]; constructor
        · intro hmem; by_contra hnot; push Not at hnot
          obtain ⟨ht_lt_b, ha_lt_t⟩ := hnot
          rcases hmem with ⟨x, hx_cl, heq⟩ | ⟨y, heq⟩
          · have hval : x.1 = p.1 + ρ • unitDir (ψ₀ + t) :=
              congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl _ _).injective heq)
            have hsubS : ∀ ρ' φ' : ℝ, 0 < ρ' → ρ' ≤ R → φ' ∈ Icc 0 (b - a) →
                p.1 + ρ' • unitDir ((ψ₀ + a) + φ') ∈ S := fun ρ' φ' hρ' hρ'R hφ' ↦ by
              rw [show (ψ₀ + a) + φ' = ψ₀ + (a + φ') by ring]
              exact (hS_mem_iff hρ' hρ'R ⟨by linarith [hφ'.1], by linarith [hφ'.2]⟩).mpr
                ⟨by linarith [hφ'.1], by linarith [hφ'.2]⟩
            have hx_intS : p.1 + ρ • unitDir (ψ₀ + t) ∈ interior S := by
              have hint := open_wedge_mem_interior (by linarith) hsubS
                hρ (hρr.trans_lt hr_lt_R) (sub_pos.mpr ha_lt_t) (sub_lt_sub_right ht_lt_b a)
              rwa [show (ψ₀ + a) + (t - a) = ψ₀ + t by ring] at hint
            have hsubC : (K₂ : Set (EuclideanSpace ℝ (Fin 2))) \ S ⊆ Sᶜ := fun _ hw ↦ hw.2
            have hnot_int : p.1 + ρ • unitDir (ψ₀ + t) ∉ interior S := by
              rw [interior_eq_compl_closure_compl, Set.mem_compl_iff, not_not]
              exact (closure_mono hsubC) (hval ▸ hx_cl)
            exact hnot_int hx_intS
          · obtain ⟨a_fr, ha1, _⟩ :=
              (PaperLib.Metric.MetricGlue.inl_eq_inr_iff _ _ xK y).mp heq.symm
            have hfr : p.1 + ρ • unitDir (ψ₀ + t) = a_fr.1 := by
              have := congrArg Subtype.val ha1; simpa [xK, coe_frontierToBody] using this.symm
            exact hopen_not_fr hρ (hρr.trans_lt hr_lt_R) (by linarith) (by linarith) (hfr ▸ a_fr.2)
        · rintro (hbt | hta)
          · rcases eq_or_lt_of_le htθ with ht_eq | ht_lt
            · exact Or.inr ⟨xK, (inl_eq_inr_of_mem_frontier (x := xK) (by
                dsimp only [xK]; rw [ht_eq]
                exact frontier_ray_theta_mem hθ_pos hθ_le hW' hρ.le (hρr.trans_lt hr_lt_R))).symm⟩
            · refine Or.inl ⟨xK, hcl_of_step hρ (hρr.trans hr_lt_R.le) (d := θ - t) fun n ↦ ?_, rfl⟩
              have hpos : 0 < (θ - t) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht_lt) (by positivity)
              have hle : (θ - t) / ((n : ℝ) + 2) ≤ θ - t :=
                div_le_self (sub_nonneg.mpr ht_lt.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact ⟨⟨by linarith [ht.1], by linarith⟩, fun h ↦ by linarith [h.2]⟩
          · rcases eq_or_lt_of_le ht.1 with h0 | ht_pos
            · exact Or.inr ⟨xK, (inl_eq_inr_of_mem_frontier (x := xK) (by
                dsimp only [xK, t]; rw [← h0, add_zero]
                exact frontier_ray_zero_mem hθ_pos hθ_le hW' hρ.le (hρr.trans_lt hr_lt_R))).symm⟩
            · refine Or.inl ⟨xK, hcl_of_step hρ (hρr.trans hr_lt_R.le) (d := -t) fun n ↦ ?_, rfl⟩
              have hneg : (-t) / ((n : ℝ) + 2) < 0 :=
                div_neg_of_neg_of_pos (neg_lt_zero.mpr ht_pos) (by positivity)
              have hge : -t ≤ (-t) / ((n : ℝ) + 2) := by
                rw [neg_div, neg_le_neg_iff]
                exact div_le_self ht_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact ⟨⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.1]⟩
      · obtain ⟨hxK, hφ_eq⟩ := hφ_right t ρ hρ hρr (not_le.mp htθ) ht.2
        rw [hφ_eq]
        exact ⟨fun _ ↦ Or.inl (by linarith [not_le.mp htθ]),
          fun _ ↦ Or.inr ⟨⟨p.1 + ρ • unitDir (ψ₀ + (2 * θ - t)), hxK⟩, rfl⟩⟩

end PolyhedralSurface.PlanarBodyDouble
