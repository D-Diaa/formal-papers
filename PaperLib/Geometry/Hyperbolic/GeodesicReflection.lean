module

public import PaperLib.Geometry.Hyperbolic.NECIsometry
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon
public import PaperLib.Topology.SurfaceMappingClass.IdealBoundaryMap
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.InteriorAngle
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment

import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-!
# Geodesic Reflection Decompositions and Angle-Bisector Symmetry in `ℍ`

Layer 3 hyperbolic reflection-product calculus and angle-bisector symmetry on `UpperHalfPlane`
(`ℍ`) and `PSL(2, ℝ)`:
1. Intrinsic `Matrix.ProjectiveSpecialLinearGroup.translationLength`, equivalence of dilation and
   trace hyperbolicity, `|trace| = 2 cosh (L / 2)`, mutual-position trichotomy for
   `geodesicReflectionComp`, invariant-axis uniqueness, `2 * d` translation formulas, and converse
   reflection factorization of hyperbolic isometries.
2. Reflection preservation of `AreOrthogonal`, `orthoInter`, and `AreUltraparallel`,
   `IsAngleBisectorAt` ray/segment/midpoint/perpendicular exchange, `exists_isAngleBisectorAt`, and
   `IsAngleBisectorAt.commonPerpendicular_three_lines`.
3. Concrete ultraparallel vs. orthogonal-intersecting reflection pairs and bisector witnesses.

## Main declarations

- `Matrix.ProjectiveSpecialLinearGroup.translationLength`
- `TauCeti.UpperHalfPlane.isHyperbolic_iff_pslIsHyperbolic`
- `TauCeti.UpperHalfPlane.abs_trace_eq_two_mul_cosh_half_translationLength`
- `TauCeti.UpperHalfPlane.isElliptic_geodesicReflectionComp_of_inter`
- `TauCeti.UpperHalfPlane.abs_trace_geodesicReflectionComp_of_geodesicLine_zero_eq`
- `TauCeti.UpperHalfPlane.geodesicReflectionComp_sq_eq_one_and_ne_one_iff`
- `TauCeti.UpperHalfPlane.orderOf_geodesicReflectionComp_eq_two_iff`
- `TauCeti.UpperHalfPlane.isHyperbolic_geodesicReflectionComp_iff_areUltraparallel`
- `TauCeti.UpperHalfPlane.translationLength_geodesicReflectionComp_eq_two_mul_dist`
- `TauCeti.UpperHalfPlane.dist_geodesicReflectionComp_smul_of_mem_commonPerp`
- `TauCeti.UpperHalfPlane.abs_trace_geodesicReflectionComp_eq_two_mul_cosh_dist`
- `TauCeti.UpperHalfPlane.exists_geodesicReflectionComp_eq_of_isHyperbolic`
- `TauCeti.UpperHalfPlane.geodesicReflection_geodesicLine_of_areOrthogonal`
- `TauCeti.UpperHalfPlane.IsAngleBisectorAt`
- `TauCeti.UpperHalfPlane.exists_isAngleBisectorAt`
- `TauCeti.UpperHalfPlane.IsAngleBisectorAt.commonPerpendicular_three_lines`
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Metric Real Set UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real UpperHalfPlane

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.SpecialLinearGroup (dilation dilation_add dilation_inv dilation_zero
  pslMk_rotation_pi_div_two rotation rotation_add rotation_inv rotation_zero trace_dilation)

/-- The intrinsic hyperbolic translation length `⨅ z : ℍ, dist (g • z) z` of `g : PSL(2, ℝ)`. -/
def translationLength (g : PSL(2, ℝ)) : ℝ := ⨅ z : ℍ, dist (g • z) z

/-- Definitional unfolding of `Matrix.ProjectiveSpecialLinearGroup.translationLength`. -/
lemma translationLength_def (g : PSL(2, ℝ)) : translationLength g = ⨅ z : ℍ, dist (g • z) z := by
  rfl

private lemma bddBelow_range_dist_smul (g : PSL(2, ℝ)) :
    BddBelow (Set.range fun z : ℍ ↦ dist (g • z) z) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩

/-- The translation length of every `g : PSL(2, ℝ)` is nonnegative. -/
theorem translationLength_nonneg (g : PSL(2, ℝ)) : 0 ≤ translationLength g := by
  rw [translationLength_def]; exact Real.iInf_nonneg fun _ ↦ dist_nonneg

/-- Every point `z : ℍ` is displaced by at least `translationLength g`. -/
theorem translationLength_le_dist_smul (g : PSL(2, ℝ)) (z : ℍ) :
    translationLength g ≤ dist (g • z) z := by
  rw [translationLength_def]; exact ciInf_le (bddBelow_range_dist_smul g) z

/-- The identity element has translation length `0`. -/
@[simp]
theorem translationLength_one : translationLength (1 : PSL(2, ℝ)) = 0 := by
  refine le_antisymm ?_ (translationLength_nonneg 1)
  simpa only [one_smul, dist_self] using translationLength_le_dist_smul 1 UpperHalfPlane.I

/-- Conjugation in `PSL(2, ℝ)` preserves `translationLength`. -/
@[simp]
theorem translationLength_conj (h g : PSL(2, ℝ)) :
    translationLength (h * g * h⁻¹) = translationLength g := by
  have aux : ∀ k a : PSL(2, ℝ), translationLength (k * a * k⁻¹) ≤ translationLength a :=
    fun k a ↦ by
      rw [translationLength_def]; refine le_ciInf fun z ↦ ?_
      have hle := translationLength_le_dist_smul (k * a * k⁻¹) (k • z)
      rwa [mul_smul, mul_smul, inv_smul_smul, (isometry_smul ℍ k).dist_eq] at hle
  exact le_antisymm (aux h g) (by simpa [mul_assoc] using aux h⁻¹ (h * g * h⁻¹))

/-- Inversion in `PSL(2, ℝ)` preserves `translationLength`. -/
@[simp]
theorem translationLength_inv (g : PSL(2, ℝ)) : translationLength g⁻¹ = translationLength g := by
  have aux : ∀ k : PSL(2, ℝ), translationLength k⁻¹ ≤ translationLength k := fun k ↦ by
    rw [translationLength_def]; refine le_ciInf fun z ↦ ?_
    have hle := translationLength_le_dist_smul k⁻¹ (k • z)
    rwa [inv_smul_smul, dist_comm] at hle
  exact le_antisymm (aux g) (by simpa only [inv_inv] using aux g⁻¹)

/-- The projective class of `dilation s` in `PSL(2, ℝ)` has translation length `|s|`. -/
@[simp]
theorem translationLength_dilation (s : ℝ) :
    translationLength ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) = |s| :=
  le_antisymm
    ((translationLength_le_dist_smul _ UpperHalfPlane.I).trans_eq (by simp))
    (by rw [translationLength_def]
        simpa using le_ciInf (Matrix.SpecialLinearGroup.abs_le_dist_conj_dilation_smul 1 s))

/-- A conjugate of `dilation s` in `PSL(2, ℝ)` has translation length `|s|`. -/
theorem translationLength_conj_dilation (σ : PSL(2, ℝ)) (s : ℝ) :
    translationLength (σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) = |s| := by
  rw [translationLength_conj, translationLength_dilation]

end Matrix.ProjectiveSpecialLinearGroup

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation dilation_add dilation_inv dilation_zero
  pslMk_rotation_pi_div_two rotation rotation_add rotation_inv rotation_zero trace_dilation)

/-! ### 1. Reflection-Product Trichotomy & Ultraparallel Hyperbolic Translation Decomposition -/

section ReflectionDecomposition

private lemma abs_trace_conj_sl (A B : SL(2, ℝ)) :
    |((A * B * A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace| =
      |(B : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mul]

private lemma trace_dilation_eq_two_mul_cosh (s : ℝ) :
    ((dilation s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cosh (s / 2) := by
  rw [trace_dilation, Real.cosh_eq]; ring

private lemma rotation_int_mul_pi_psl (m : ℤ) :
    (↑(rotation ((m : ℝ) * Real.pi)) : PSL(2, ℝ)) = 1 := by
  have hpi : (↑(rotation Real.pi) : PSL(2, ℝ)) = 1 := by
    rw [show rotation Real.pi = -1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_rotation],
      Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]
  induction m using Int.induction_on with
  | zero => simp [QuotientGroup.mk_one]
  | succ n ih =>
    rw [show (((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi = ((n : ℤ) : ℝ) * Real.pi + Real.pi by
      push_cast; ring, rotation_add, QuotientGroup.mk_mul, ih, hpi, mul_one]
  | pred n ih =>
    rw [show ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi = ((-(n : ℤ) : ℤ) : ℝ) * Real.pi + -Real.pi by
      push_cast; ring, rotation_add, ← rotation_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      ih, hpi, inv_one, mul_one]

/-- Every element of `PSL(2, ℝ)` fixing `UpperHalfPlane.I` equals `rotation θ` for some
`|θ| ≤ π / 2`. -/
theorem exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I {k : PSL(2, ℝ)}
    (hk : k • UpperHalfPlane.I = UpperHalfPlane.I) :
    ∃ θ : ℝ, |θ| ≤ Real.pi / 2 ∧ k = ↑(rotation θ) := by
  obtain ⟨θ₀, hθ₀⟩ := exists_rotation_eq_of_smul_I_eq_I hk
  set m : ℤ := round (θ₀ / Real.pi); set θ : ℝ := θ₀ - m * Real.pi
  have hθ_eq : k = ↑(rotation θ) := by
    rw [hθ₀, show θ₀ = θ + m * Real.pi by dsimp [θ]; ring, rotation_add, QuotientGroup.mk_mul,
      rotation_int_mul_pi_psl m, mul_one]
  have hm := mul_le_mul_of_nonneg_right (abs_sub_round (θ₀ / Real.pi)) Real.pi_pos.le
  have hrw : |θ₀ / Real.pi - m| * Real.pi = |θ| := by
    calc |θ₀ / Real.pi - m| * Real.pi
      _ = |θ₀ / Real.pi - m| * |Real.pi| := by rw [abs_of_pos Real.pi_pos]
      _ = |(θ₀ / Real.pi - m) * Real.pi| := (abs_mul _ _).symm
      _ = |θ| := by rw [sub_mul, div_mul_cancel₀ _ Real.pi_pos.ne']
  exact ⟨θ, by linarith, hθ_eq⟩

/-- Positive-dilation hyperbolicity `TauCeti.UpperHalfPlane.IsHyperbolic` coincides with
trace hyperbolicity `Matrix.ProjectiveSpecialLinearGroup.IsHyperbolic`. -/
theorem isHyperbolic_iff_pslIsHyperbolic (g : PSL(2, ℝ)) :
    IsHyperbolic g ↔ Matrix.ProjectiveSpecialLinearGroup.IsHyperbolic g := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨σ, s, hs, rfl⟩ := (isHyperbolic_def g).mp hg
    induction σ using QuotientGroup.induction_on with | _ S =>
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      isHyperbolic_mk_iff_two_lt_abs_trace, abs_trace_conj_sl, trace_dilation_eq_two_mul_cosh,
      abs_of_pos (mul_pos zero_lt_two (Real.cosh_pos (s / 2)))]
    linarith [Real.one_lt_cosh.mpr (div_ne_zero hs.ne' two_ne_zero)]
  · induction g using QuotientGroup.induction_on with | _ A =>
    exact isHyperbolic_of_two_lt_abs_trace ((isHyperbolic_mk_iff_two_lt_abs_trace A).mp hg)

/-- `translationLength g` vanishes for every non-hyperbolic `g : PSL(2, ℝ)`. -/
theorem translationLength_eq_zero_of_not_isHyperbolic {g : PSL(2, ℝ)} (hg : ¬ IsHyperbolic g) :
    translationLength g = 0 := by
  rcases classification_trichotomy g with rfl | hell | hpar | hhyp
  · exact translationLength_one
  · obtain ⟨z, hz⟩ := exists_smul_eq_self_of_isElliptic hell
    refine le_antisymm ?_ (translationLength_nonneg g)
    have hle := translationLength_le_dist_smul g z; rwa [hz, dist_self] at hle
  · obtain ⟨σ, x, -, rfl⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hpar
    rw [translationLength_conj]; apply le_antisymm _ (translationLength_nonneg _)
    by_contra! hpos
    set u := translationLength (upperRightHom x) / 2
    have hu : 0 < u := div_pos hpos zero_lt_two
    have hsinh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    let y : ℝ := |x| / Real.sinh u + 1
    have hy : 0 < y := add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg x) hsinh.le) one_pos
    let z : ℍ := ⟨⟨0, y⟩, hy⟩
    have hle := translationLength_le_dist_smul (upperRightHom x) z
    have hcosh : Real.cosh (dist (upperRightHom x • z) z) = 1 + x ^ 2 / (2 * y ^ 2) := by
      rw [UpperHalfPlane.cosh_dist']
      have hre : (upperRightHom x • z).re = x := by
        rw [upperRightHom_smul, UpperHalfPlane.vadd_re]; change x + (0 : ℝ) = x; ring
      have him : (upperRightHom x • z).im = y := by
        rw [upperRightHom_smul, UpperHalfPlane.vadd_im]; rfl
      rw [hre, him, show z.re = 0 from rfl, show z.im = y from rfl]; field_simp [hy.ne']; ring
    have h1 : |x| < y * Real.sinh u := (div_lt_iff₀ hsinh).mp (by dsimp [y]; linarith)
    have hsq_lt : x ^ 2 < y ^ 2 * Real.sinh u ^ 2 := by
      simpa only [sq_abs, mul_pow] using pow_lt_pow_left₀ h1 (abs_nonneg x) two_ne_zero
    have hcosh_tl : Real.cosh (translationLength (upperRightHom x)) = 1 + 2 * Real.sinh u ^ 2 := by
      rw [show translationLength (upperRightHom x) = 2 * u by dsimp [u]; ring,
        Real.cosh_two_mul, Real.cosh_sq]; ring
    have hcosh_le : Real.cosh (translationLength (upperRightHom x)) ≤
        Real.cosh (dist (upperRightHom x • z) z) := by
      rwa [Real.cosh_le_cosh, abs_of_pos hpos, abs_of_nonneg dist_nonneg]
    rw [hcosh, hcosh_tl] at hcosh_le
    have : x ^ 2 / (2 * y ^ 2) < 2 * Real.sinh u ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg (Real.sinh u * y)]
    linarith
  · exact absurd ((isHyperbolic_iff_pslIsHyperbolic g).mpr hhyp) hg

/-- `0 < translationLength g` if and only if `g` is hyperbolic. -/
theorem translationLength_pos_iff_isHyperbolic (g : PSL(2, ℝ)) :
    0 < translationLength g ↔ IsHyperbolic g := by
  refine ⟨fun hpos ↦ ?_, fun hg ↦ ?_⟩
  · by_contra hnh; linarith [translationLength_eq_zero_of_not_isHyperbolic hnh]
  · obtain ⟨σ, s, hs, rfl⟩ := (isHyperbolic_def g).mp hg
    rwa [translationLength_conj_dilation, abs_of_pos hs]

private lemma abs_trace_eq_of_pslMk_eq {A B : SL(2, ℝ)} (h : (A : PSL(2, ℝ)) = (B : PSL(2, ℝ))) :
    |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| = |(B : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp h with rfl | hneg
  · rfl
  · subst B; rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, abs_neg]

/-- Every `SL(2, ℝ)` lift of a hyperbolic element `g : PSL(2, ℝ)` has absolute trace equal to
`2 * cosh (translationLength g / 2)`. -/
theorem abs_trace_eq_two_mul_cosh_half_translationLength {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {A : SL(2, ℝ)} (hA : (A : PSL(2, ℝ)) = g) :
    |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 * Real.cosh (translationLength g / 2) := by
  obtain ⟨σ, s, hs, rfl⟩ := (isHyperbolic_def g).mp hg
  rw [translationLength_conj_dilation, abs_of_pos hs]
  obtain ⟨S, hS⟩ := QuotientGroup.mk_surjective σ
  have hmk : (A : PSL(2, ℝ)) = ↑(S * dilation s * S⁻¹) := by
    rw [hA, ← hS, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [abs_trace_eq_of_pslMk_eq hmk, abs_trace_conj_sl, trace_dilation_eq_two_mul_cosh,
    abs_of_pos (mul_pos zero_lt_two (Real.cosh_pos _))]

/-- The composite `geodesicReflectionComp g₁ g₂` is `1` iff the two geodesics have the same
range. -/
theorem geodesicReflectionComp_eq_one_iff (g₁ g₂ : PSL(2, ℝ)) :
    geodesicReflectionComp g₁ g₂ = 1 ↔
      Set.range (geodesicLine g₁) = Set.range (geodesicLine g₂) := by
  refine ⟨fun h1 ↦ ?_, fun hr ↦ ?_⟩
  · ext z; rw [← geodesicReflection_apply_eq_self_iff, ← geodesicReflection_apply_eq_self_iff]
    exact ⟨fun hz ↦ by
        have hs := geodesicReflectionComp_smul g₂ g₁ z
        rw [← geodesicReflectionComp_inv, h1, inv_one, one_smul, hz] at hs; exact hs.symm,
      fun hz ↦ by
        have hs := geodesicReflectionComp_smul g₁ g₂ z
        rw [h1, one_smul, hz] at hs; exact hs.symm⟩
  · rw [geodesicReflectionComp_eq_of_range_eq hr rfl, geodesicReflectionComp_self]

/-- If two distinct geodesics `g₁, g₂` intersect at a point `z ∈ ℍ`, then
`geodesicReflectionComp g₁ g₂` fixes `z`, is elliptic, and is not hyperbolic. -/
theorem isElliptic_geodesicReflectionComp_of_inter {g₁ g₂ : PSL(2, ℝ)} {z : ℍ}
    (hne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂))
    (hz₁ : z ∈ Set.range (geodesicLine g₁)) (hz₂ : z ∈ Set.range (geodesicLine g₂)) :
    geodesicReflectionComp g₁ g₂ • z = z ∧
      Matrix.ProjectiveSpecialLinearGroup.IsElliptic (geodesicReflectionComp g₁ g₂) ∧
      ¬ IsHyperbolic (geodesicReflectionComp g₁ g₂) := by
  have hfix : geodesicReflectionComp g₁ g₂ • z = z := by
    rw [geodesicReflectionComp_smul, (geodesicReflection_apply_eq_self_iff g₂ z).mpr hz₂,
      (geodesicReflection_apply_eq_self_iff g₁ z).mpr hz₁]
  have hne1 : geodesicReflectionComp g₁ g₂ ≠ 1 :=
    mt (geodesicReflectionComp_eq_one_iff g₁ g₂).mp hne
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (geodesicReflectionComp g₁ g₂)
  have hAz : A • z = z := by rwa [← UpperHalfPlane.pslMk_smul, hA]
  have hell : Matrix.ProjectiveSpecialLinearGroup.IsElliptic (geodesicReflectionComp g₁ g₂) := by
    rw [← hA, isElliptic_mk_iff]
    exact Matrix.SpecialLinearGroup.isElliptic_of_smul_eq_self_of_ne_one hAz (hA ▸ hne1)
  exact ⟨hfix, hell, fun hh ↦ hell.not_isHyperbolic ((isHyperbolic_iff_pslIsHyperbolic _).mp hh)⟩

/-- Exact trace of `geodesicReflectionComp` for two geodesics intersecting at angle `θ` in `ℍ`:
every `SL(2, ℝ)` lift has `|trace A| = 2 * |cos θ|`. -/
theorem abs_trace_geodesicReflectionComp_of_geodesicLine_zero_eq {g₁ g₂ : PSL(2, ℝ)}
    (h0 : geodesicLine g₁ 0 = geodesicLine g₂ 0) {A : SL(2, ℝ)}
    (hA : (A : PSL(2, ℝ)) = geodesicReflectionComp g₁ g₂) :
    |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 * |Real.cos (geodesicAngle g₁ g₂)| := by
  have hkI : (g₁⁻¹ * g₂) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, inv_smul_eq_iff, ← geodesicLine_zero g₁, ← geodesicLine_zero g₂, h0]
  obtain ⟨θ, hθ_le, hθ_eq⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hkI
  have hang : geodesicAngle g₁ g₂ = 2 * |θ| := by
    have hm := geodesicAngle_mul g₁ 1 (g₁⁻¹ * g₂)
      (by rw [geodesicLine_zero, geodesicLine_zero, one_smul, hkI])
    rw [mul_one, mul_inv_cancel_left] at hm
    rw [hm, hθ_eq, geodesicAngle_one_rotation hθ_le]
  have hcomp : geodesicReflectionComp g₁ g₂ = g₁ * ↑(rotation (-2 * θ)) * g₁⁻¹ := by
    have hg₂ : g₂ = g₁ * ↑(rotation θ) := by rw [← hθ_eq, mul_inv_cancel_left]
    rw [geodesicReflectionComp_def, hθ_eq, pslConjJ_rotation, hg₂, mul_inv_rev,
      show g₁ * ↑(rotation (-θ)) * ((↑(rotation θ) : PSL(2, ℝ))⁻¹ * g₁⁻¹) =
        g₁ * (↑(rotation (-θ)) * (↑(rotation θ) : PSL(2, ℝ))⁻¹) * g₁⁻¹ by group,
      ← QuotientGroup.mk_inv, rotation_inv, ← QuotientGroup.mk_mul, ← rotation_add,
      show -θ + -θ = -2 * θ by ring]
  obtain ⟨G₁, hG₁⟩ := QuotientGroup.mk_surjective g₁
  have hcomp' : (A : PSL(2, ℝ)) = ↑(G₁ * rotation (-2 * θ) * G₁⁻¹) := by
    rw [hA, hcomp, ← hG₁, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [abs_trace_eq_of_pslMk_eq hcomp', abs_trace_conj_sl, hang,
    show 2 * |θ| = |2 * θ| by rw [abs_mul, abs_two], Real.cos_abs]
  have hrot_tr : ((rotation (-2 * θ) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 * Real.cos (2 * θ) := by
    simp [Matrix.SpecialLinearGroup.coe_rotation, Matrix.trace_fin_two,
      show -2 * θ = -(2 * θ) by ring, Real.cos_neg]; ring
  rw [hrot_tr, abs_mul, abs_two]

/-- The reflection product `geodesicReflectionComp g₂ g₁` satisfies `g ^ 2 = 1` and `g ≠ 1` if and
only if the geodesics `g₁` and `g₂` are orthogonal. -/
theorem geodesicReflectionComp_sq_eq_one_and_ne_one_iff (g₁ g₂ : PSL(2, ℝ)) :
    geodesicReflectionComp g₂ g₁ ^ 2 = 1 ∧ geodesicReflectionComp g₂ g₁ ≠ 1 ↔
      AreOrthogonal g₁ g₂ := by
  rw [areOrthogonal_iff_reflection_comm, and_comm]
  refine and_congr ⟨fun hne hr ↦ hne ((geodesicReflectionComp_eq_one_iff g₂ g₁).mpr hr.symm),
    fun hr h1 ↦ hr ((geodesicReflectionComp_eq_one_iff g₂ g₁).mp h1).symm⟩ ?_
  refine ⟨fun hsq ↦ funext fun z ↦ ?_, fun hcomm ↦ ?_⟩
  · have heq : geodesicReflectionComp g₂ g₁ = geodesicReflectionComp g₁ g₂ := by
      calc geodesicReflectionComp g₂ g₁
          = (geodesicReflectionComp g₂ g₁)⁻¹ :=
            (inv_eq_of_mul_eq_one_right (sq (geodesicReflectionComp g₂ g₁) ▸ hsq)).symm
        _ = geodesicReflectionComp g₁ g₂ := geodesicReflectionComp_inv g₂ g₁
    simpa only [Function.comp_apply, ← geodesicReflectionComp_smul] using
      congrArg (· • z) heq.symm
  · rw [sq]
    apply FaithfulSMul.eq_of_smul_eq_smul (α := ℍ); intro z
    rw [mul_smul, one_smul, geodesicReflectionComp_smul, geodesicReflectionComp_smul]
    have hz := congrFun hcomm (geodesicReflection g₁ z)
    simp only [Function.comp_apply, geodesicReflection_geodesicReflection] at hz
    rw [hz, geodesicReflection_geodesicReflection]

/-- The reflection product `geodesicReflectionComp g₂ g₁` has group order `2` in `PSL(2, ℝ)` if and
only if the geodesics `g₁` and `g₂` are orthogonal. -/
theorem orderOf_geodesicReflectionComp_eq_two_iff (g₁ g₂ : PSL(2, ℝ)) :
    orderOf (geodesicReflectionComp g₂ g₁) = 2 ↔ AreOrthogonal g₁ g₂ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← geodesicReflectionComp_sq_eq_one_and_ne_one_iff]
  refine ⟨fun h ↦ ⟨?_, fun h1 ↦ by simp [h1] at h⟩, fun ⟨hsq, hne⟩ ↦ orderOf_eq_prime hsq hne⟩
  have hpow := pow_orderOf_eq_one (geodesicReflectionComp g₂ g₁)
  rwa [h] at hpow

/-- The orthogonal feet of `commonPerpendicular h` on two ultraparallel geodesics are strictly
distinct (`0 < dist`). -/
theorem dist_orthoInter_commonPerpendicular_pos {g₁ g₂ : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) :
    0 < dist (orthoInter (areOrthogonal_left_commonPerpendicular h))
      (orthoInter (areOrthogonal_commonPerpendicular_right h).symm) := by
  rw [dist_pos]; intro heq
  exact Set.disjoint_left.mp (((areUltraparallel_iff_disjoint g₁ g₂).mp h).1)
    (orthoInter_mem_left (areOrthogonal_left_commonPerpendicular h))
    (heq ▸ orthoInter_mem_left (areOrthogonal_commonPerpendicular_right h).symm)

private lemma commonPerpendicular_reflectionComp_data {g₁ g₂ : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) :
    ∃ s₁ s₂ : ℝ, s₂ ≠ s₁ ∧
      geodesicReflectionComp g₂ g₁ =
        commonPerpendicular h * ↑(dilation (2 * (s₂ - s₁))) * (commonPerpendicular h)⁻¹ ∧
      2 * dist (orthoInter (areOrthogonal_left_commonPerpendicular h))
        (orthoInter (areOrthogonal_commonPerpendicular_right h).symm) = |2 * (s₂ - s₁)| := by
  set α := commonPerpendicular h
  have h₁ : AreOrthogonal g₁ α := areOrthogonal_left_commonPerpendicular h
  have h₂ : AreOrthogonal g₂ α := (areOrthogonal_commonPerpendicular_right h).symm
  obtain ⟨s₁, hs₁⟩ := orthoInter_mem_right h₁
  obtain ⟨s₂, hs₂⟩ := orthoInter_mem_right h₂
  have hcomp := geodesicReflectionComp_of_areOrthogonal h₂ h₁ hs₂ hs₁
  have hne : s₂ ≠ s₁ := fun he ↦ (dist_orthoInter_commonPerpendicular_pos h).ne' <| by
    rw [← hs₁, ← hs₂, he, dist_self]
  have hd := dist_orthoInter_eq_half_abs_of_geodesicReflectionComp h₂ h₁ hcomp
  rw [dist_comm] at hd
  exact ⟨s₁, s₂, hne, hcomp, by rw [hd, mul_div_cancel₀ _ two_ne_zero]⟩

/-- **Ultraparallel geodesic reflection decomposition**: if `g₁` and `g₂` are ultraparallel, then
`geodesicReflectionComp g₂ g₁` is hyperbolic. -/
theorem isHyperbolic_geodesicReflectionComp_of_ultraparallel {g₁ g₂ : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) :
    IsHyperbolic (geodesicReflectionComp g₂ g₁) := by
  obtain ⟨s₁, s₂, hne, hcomp, -⟩ := commonPerpendicular_reflectionComp_data h
  set α := commonPerpendicular h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine (isHyperbolic_def _).mpr ⟨α * pslS, 2 * (s₁ - s₂), by linarith, ?_⟩
    rw [hcomp, show α * pslS * ↑(dilation (2 * (s₁ - s₂))) * (α * pslS)⁻¹ =
      α * (pslS * ↑(dilation (2 * (s₁ - s₂))) * pslS) * α⁻¹ by
        simp only [mul_inv_rev, pslS_inv, mul_assoc],
      pslS_mul_dilation_mul_pslS, show -(2 * (s₁ - s₂)) = 2 * (s₂ - s₁) by ring]
  · exact (isHyperbolic_def _).mpr ⟨α, 2 * (s₂ - s₁), by linarith, hcomp⟩

/-- Uniqueness of the invariant geodesic axis of `σ * dilation L * σ⁻¹` (`L ≠ 0`): a geodesic `k`
is `g`-invariant setwise iff `range (geodesicLine k) = range (geodesicLine σ)`. -/
theorem smul_range_geodesicLine_eq_iff_of_conj_dilation {σ k : PSL(2, ℝ)} {L : ℝ} (hL : L ≠ 0) :
    (σ * ((dilation L : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) • Set.range (geodesicLine k) =
        Set.range (geodesicLine k) ↔
      Set.range (geodesicLine k) = Set.range (geodesicLine σ) := by
  set g := σ * ((dilation L : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹
  refine ⟨fun hk ↦ ?_, fun hr ↦ ?_⟩
  · have hgk : Set.range (geodesicLine (g * k)) = Set.range (geodesicLine k) := by
      ext z; refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨t, rfl⟩; rw [← smul_geodesicLine, ← hk]; exact ⟨geodesicLine k t, ⟨t, rfl⟩, rfl⟩
      · rw [← hk] at hz; obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hz; exact ⟨t, (smul_geodesicLine g k t).symm⟩
    have hfix_dil : ∀ {ξ : OnePoint ℝ},
        ((dilation L : SL(2, ℝ)) : PSL(2, ℝ)) • ξ = ξ → ξ = ((0 : ℝ) : OnePoint ℝ) ∨ ξ = ∞ := by
      intro ξ; induction ξ using OnePoint.rec with
      | infty => exact fun _ ↦ Or.inr rfl
      | coe x =>
        rw [dilation_smul_coe, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe]
        simp only [OnePoint.coe_ne_infty, or_false]; intro hx
        exact (mul_eq_zero.mp (show (Real.exp L - 1) * x = 0 by linarith)).resolve_left
          (sub_ne_zero.mpr (mt (Real.exp_eq_one_iff L).mp hL))
    have hfix_g : ∀ {ξ : OnePoint ℝ}, g • ξ = ξ →
        ξ = σ • ((0 : ℝ) : OnePoint ℝ) ∨ ξ = σ • (∞ : OnePoint ℝ) := fun {ξ} hξ ↦ by
      rcases hfix_dil (by simpa [g, mul_smul] using congrArg (σ⁻¹ • ·) hξ) with h0 | hi
      · exact Or.inl (by rw [← h0, smul_inv_smul])
      · exact Or.inr (by rw [← hi, smul_inv_smul])
    rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hgk.symm with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · have h0 : g • (k • ((0 : ℝ) : OnePoint ℝ)) = k • ((0 : ℝ) : OnePoint ℝ) := by
        rw [← mul_smul, hs, mul_smul, dilation_smul_zero]
      have hi : g • (k • (∞ : OnePoint ℝ)) = k • (∞ : OnePoint ℝ) := by
        rw [← mul_smul, hs, mul_smul, dilation_smul_infty]
      have hne_end : k • ((0 : ℝ) : OnePoint ℝ) ≠ k • (∞ : OnePoint ℝ) :=
        (MulAction.injective k).ne (OnePoint.coe_ne_infty 0)
      rcases hfix_g h0 with h0a | h0b <;> rcases hfix_g hi with hia | hib
      · exact absurd (h0a.trans hia.symm) hne_end
      · obtain ⟨t, ht⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq h0a hib
        rw [ht, range_geodesicLine_mul_dilation]
      · obtain ⟨t, ht⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq
          (show (σ * pslS) • ((0 : ℝ) : OnePoint ℝ) = k • ((0 : ℝ) : OnePoint ℝ) by
            rw [mul_smul, pslS_smul_zero, h0b])
          (show (σ * pslS) • (∞ : OnePoint ℝ) = k • (∞ : OnePoint ℝ) by
            rw [mul_smul, pslS_smul_infty, hia])
        rw [ht, range_geodesicLine_mul_dilation, range_geodesicLine_mul_pslS]
      · exact absurd (h0b.trans hib.symm) hne_end
    · exfalso
      have hfix_pt : g • geodesicLine k (-(s / 2)) = geodesicLine k (-(s / 2)) := by
        rw [smul_geodesicLine, hs, geodesicLine_mul_dilation,
          show s + -(s / 2) = s / 2 by ring, geodesicLine_mul_pslS]
      have h0 := Matrix.SpecialLinearGroup.abs_le_dist_conj_dilation_smul σ L
        (geodesicLine k (-(s / 2)))
      rw [show σ * ((dilation L : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ = g from rfl,
        hfix_pt, dist_self] at h0
      exact abs_pos.mpr hL |>.not_ge h0
  · rw [hr]; ext z; simp only [Set.mem_smul_set, Set.mem_range]; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; refine ⟨t + L, ?_⟩; dsimp [g]
      rw [mul_smul, mul_smul, smul_geodesicLine, inv_mul_cancel, smul_geodesicLine, mul_one,
        smul_geodesicLine, geodesicLine_mul_dilation, add_comm]
    · rintro ⟨t, rfl⟩; refine ⟨geodesicLine σ (t - L), ⟨t - L, rfl⟩, ?_⟩; dsimp [g]
      rw [mul_smul, mul_smul, smul_geodesicLine, inv_mul_cancel, smul_geodesicLine, mul_one,
        smul_geodesicLine, geodesicLine_mul_dilation, add_sub_cancel]

/-- For ultraparallel `g₁, g₂`, a geodesic `k` is invariant under `geodesicReflectionComp g₂ g₁`
if and only if `k` has the same range as `commonPerpendicular h`. -/
theorem smul_range_geodesicLine_geodesicReflectionComp_iff {g₁ g₂ k : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) :
    geodesicReflectionComp g₂ g₁ • Set.range (geodesicLine k) = Set.range (geodesicLine k) ↔
      Set.range (geodesicLine k) = Set.range (geodesicLine (commonPerpendicular h)) := by
  obtain ⟨s₁, s₂, hne, hcomp, -⟩ := commonPerpendicular_reflectionComp_data h
  rw [hcomp, smul_range_geodesicLine_eq_iff_of_conj_dilation
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne))]

/-- `commonPerpendicular h` is setwise invariant under `geodesicReflectionComp g₂ g₁`. -/
theorem smul_range_commonPerpendicular_geodesicReflectionComp {g₁ g₂ : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) :
    geodesicReflectionComp g₂ g₁ • Set.range (geodesicLine (commonPerpendicular h)) =
      Set.range (geodesicLine (commonPerpendicular h)) :=
  (smul_range_geodesicLine_geodesicReflectionComp_iff h).mpr rfl

/-- The translation length of `geodesicReflectionComp g₂ g₁` for ultraparallel `g₁, g₂` equals
twice the distance between their orthogonal feet on `commonPerpendicular h`. -/
theorem translationLength_geodesicReflectionComp_eq_two_mul_dist {g₁ g₂ : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) :
    translationLength (geodesicReflectionComp g₂ g₁) =
      2 * dist (orthoInter (areOrthogonal_left_commonPerpendicular h))
        (orthoInter (areOrthogonal_commonPerpendicular_right h).symm) := by
  obtain ⟨s₁, s₂, -, hcomp, hd⟩ := commonPerpendicular_reflectionComp_data h
  rw [hcomp, translationLength_conj_dilation, hd]

/-- Every point `z` on `commonPerpendicular h` is displaced by `2 * d` under
`geodesicReflectionComp g₂ g₁`. -/
theorem dist_geodesicReflectionComp_smul_of_mem_commonPerp {g₁ g₂ : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) {z : ℍ}
    (hz : z ∈ Set.range (geodesicLine (commonPerpendicular h))) :
    dist (geodesicReflectionComp g₂ g₁ • z) z =
      2 * dist (orthoInter (areOrthogonal_left_commonPerpendicular h))
        (orthoInter (areOrthogonal_commonPerpendicular_right h).symm) := by
  obtain ⟨s₁, s₂, -, hcomp, hd⟩ := commonPerpendicular_reflectionComp_data h
  obtain ⟨t, rfl⟩ := hz
  rw [hcomp, mul_smul, mul_smul, smul_geodesicLine, inv_mul_cancel, smul_geodesicLine, mul_one,
    smul_geodesicLine, geodesicLine_mul_dilation, dist_geodesicLine,
    show 2 * (s₂ - s₁) + t - t = 2 * (s₂ - s₁) by ring, hd]

/-- Every `SL(2, ℝ)` lift of `geodesicReflectionComp g₂ g₁` for ultraparallel `g₁, g₂` has
`|trace A| = 2 * cosh d`, where `d` is the distance between `g₁` and `g₂` along their common
perpendicular. -/
theorem abs_trace_geodesicReflectionComp_eq_two_mul_cosh_dist {g₁ g₂ : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) {A : SL(2, ℝ)}
    (hA : (A : PSL(2, ℝ)) = geodesicReflectionComp g₂ g₁) :
    |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| =
      2 * Real.cosh (dist (orthoInter (areOrthogonal_left_commonPerpendicular h))
        (orthoInter (areOrthogonal_commonPerpendicular_right h).symm)) := by
  rw [abs_trace_eq_two_mul_cosh_half_translationLength
    (isHyperbolic_geodesicReflectionComp_of_ultraparallel h) hA,
    translationLength_geodesicReflectionComp_eq_two_mul_dist h,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- **Exact hyperbolicity characterization for reflection products**: `geodesicReflectionComp g₂ g₁`
is hyperbolic if and only if `g₁` and `g₂` are ultraparallel. -/
theorem isHyperbolic_geodesicReflectionComp_iff_areUltraparallel (g₁ g₂ : PSL(2, ℝ)) :
    IsHyperbolic (geodesicReflectionComp g₂ g₁) ↔ AreUltraparallel g₁ g₂ := by
  refine ⟨fun hh ↦ ?_, isHyperbolic_geodesicReflectionComp_of_ultraparallel⟩
  rw [areUltraparallel_comm, areUltraparallel_iff_disjoint]
  have hne : Set.range (geodesicLine g₂) ≠ Set.range (geodesicLine g₁) := fun heq ↦
    not_isHyperbolic_one ((isHyperbolic_iff_pslIsHyperbolic _).mp
      ((geodesicReflectionComp_eq_one_iff g₂ g₁).mpr heq ▸ hh))
  refine ⟨Set.disjoint_left.mpr fun z hz₂ hz₁ ↦
    (isElliptic_geodesicReflectionComp_of_inter hne hz₂ hz₁).2.2 hh,
    Set.disjoint_left.mpr fun ξ hξ₂ hξ₁ ↦ ?_⟩
  have align : ∀ {x : PSL(2, ℝ)}, ξ ∈ ({x • ((0 : ℝ) : OnePoint ℝ), x • ∞} : Set _) →
      ∃ x' : PSL(2, ℝ), Set.range (geodesicLine x') = Set.range (geodesicLine x) ∧
        x' • (∞ : OnePoint ℝ) = ξ := fun {x} hξ ↦ by
    rcases hξ with rfl | rfl
    · exact ⟨x * pslS, range_geodesicLine_mul_pslS x, by rw [mul_smul, pslS_smul_infty]⟩
    · exact ⟨x, rfl, rfl⟩
  obtain ⟨g₂', hr₂, hi₂⟩ := align hξ₂
  obtain ⟨g₁', hr₁, hi₁⟩ := align hξ₁
  have hne₀ : g₂' • ((0 : ℝ) : OnePoint ℝ) ≠ g₁' • ((0 : ℝ) : OnePoint ℝ) := fun h0 ↦ by
    obtain ⟨s, hs⟩ :=
      exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq h0 (hi₂.trans hi₁.symm)
    exact hne (hr₂.symm.trans ((hs ▸ range_geodesicLine_mul_dilation g₂' s).symm.trans hr₁))
  have hpar : IsParabolic (geodesicReflectionComp g₂ g₁) := by
    rw [geodesicReflectionComp_eq_of_range_eq hr₂.symm hr₁.symm]
    exact (isParabolic_geodesicReflectionComp_iff (hi₂.trans hi₁.symm)).mpr hne₀
  exact hpar.not_isHyperbolic ((isHyperbolic_iff_pslIsHyperbolic _).mp hh)

private lemma mem_range_geodesicLine_perp_at (α : PSL(2, ℝ)) (s : ℝ) :
    geodesicLine α s ∈ Set.range (geodesicLine (α * ↑(dilation s) * ↑(rotation (π / 4)))) :=
  ⟨0, by rw [geodesicLine_zero, mul_smul, UpperHalfPlane.pslMk_smul, rotation_smul_I,
    ← geodesicLine_zero, geodesicLine_mul_dilation, add_zero]⟩

/-- **Converse reflection factorization of any hyperbolic isometry**: for `g = α * dilation L * α⁻¹`
(`0 < L`) and any `s : ℝ`, the perpendiculars `h₁, h₂` to `α` at `s` and `s + L / 2` are
ultraparallel, have foot separation `L / 2`, and satisfy `g = geodesicReflectionComp h₂ h₁`. -/
theorem exists_geodesicReflectionComp_eq_of_conj_dilation {g α : PSL(2, ℝ)} {L : ℝ}
    (hL : 0 < L) (hg_eq : g = α * ((dilation L : SL(2, ℝ)) : PSL(2, ℝ)) * α⁻¹) (s : ℝ) :
    ∃ h₁ h₂ : PSL(2, ℝ), ∃ (ho₁ : AreOrthogonal h₁ α) (ho₂ : AreOrthogonal h₂ α),
      orthoInter ho₁ = geodesicLine α s ∧ orthoInter ho₂ = geodesicLine α (s + L / 2) ∧
      dist (orthoInter ho₁) (orthoInter ho₂) = L / 2 ∧
      AreUltraparallel h₁ h₂ ∧ g = geodesicReflectionComp h₂ h₁ := by
  let h₁ : PSL(2, ℝ) := α * ↑(dilation s) * ↑(rotation (π / 4))
  let h₂ : PSL(2, ℝ) := α * ↑(dilation (s + L / 2)) * ↑(rotation (π / 4))
  have ho₁ : AreOrthogonal h₁ α := ((areOrthogonal_iff_exists_range_eq α h₁).mpr ⟨s, rfl⟩).symm
  have ho₂ : AreOrthogonal h₂ α :=
    ((areOrthogonal_iff_exists_range_eq α h₂).mpr ⟨s + L / 2, rfl⟩).symm
  have hf₁ : orthoInter ho₁ = geodesicLine α s :=
    (orthoInter_eq_of_mem ho₁ (mem_range_geodesicLine_perp_at α s) ⟨s, rfl⟩).symm
  have hf₂ : orthoInter ho₂ = geodesicLine α (s + L / 2) :=
    (orthoInter_eq_of_mem ho₂ (mem_range_geodesicLine_perp_at α (s + L / 2)) ⟨s + L / 2, rfl⟩).symm
  have hcomp : g = geodesicReflectionComp h₂ h₁ := by
    rw [geodesicReflectionComp_of_areOrthogonal ho₂ ho₁ hf₂.symm hf₁.symm,
      show 2 * (s + L / 2 - s) = L by ring, ← hg_eq]
  have hd : dist (orthoInter ho₁) (orthoInter ho₂) = L / 2 := by
    rw [hf₁, hf₂, dist_geodesicLine, show s - (s + L / 2) = -(L / 2) by ring, abs_neg,
      abs_of_pos (div_pos hL zero_lt_two)]
  have hg : IsHyperbolic g := (isHyperbolic_def g).mpr ⟨α, L, hL, hg_eq⟩
  exact ⟨h₁, h₂, ho₁, ho₂, hf₁, hf₂, hd,
    (isHyperbolic_geodesicReflectionComp_iff_areUltraparallel h₁ h₂).mp (hcomp ▸ hg), hcomp⟩

/-- **Converse reflection factorization** in pure `IsHyperbolic g` form: every hyperbolic
`g : PSL(2, ℝ)` admits an oriented invariant axis `α` along which, at every `s : ℝ`, the
perpendiculars at `s` and `s + translationLength g / 2` factor `g` as `geodesicReflectionComp`. -/
theorem exists_geodesicReflectionComp_eq_of_isHyperbolic {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    ∃ α : PSL(2, ℝ),
      g = α * ((dilation (translationLength g) : SL(2, ℝ)) : PSL(2, ℝ)) * α⁻¹ ∧
      ∀ s : ℝ, ∃ h₁ h₂ : PSL(2, ℝ), ∃ (ho₁ : AreOrthogonal h₁ α) (ho₂ : AreOrthogonal h₂ α),
        orthoInter ho₁ = geodesicLine α s ∧
        orthoInter ho₂ = geodesicLine α (s + translationLength g / 2) ∧
        dist (orthoInter ho₁) (orthoInter ho₂) = translationLength g / 2 ∧
        AreUltraparallel h₁ h₂ ∧ g = geodesicReflectionComp h₂ h₁ := by
  obtain ⟨α, L, hL, hg_eq⟩ := (isHyperbolic_def g).mp hg
  have htl : translationLength g = L := by
    rw [hg_eq, translationLength_conj_dilation, abs_of_pos hL]
  exact ⟨α, htl ▸ hg_eq, fun s ↦ htl ▸ exists_geodesicReflectionComp_eq_of_conj_dilation hL hg_eq s⟩

end ReflectionDecomposition

/-! ### 2. Angle-Bisector Reflection Symmetry & Three-Line Common Perpendicular -/

section AngleBisector

/-- Geodesic reflection preserves `AreOrthogonal`. -/
theorem areOrthogonal_reflection (c : PSL(2, ℝ)) {g₁ g₂ : PSL(2, ℝ)} (h : AreOrthogonal g₁ g₂) :
    AreOrthogonal (c * pslConjJ (c⁻¹ * g₁)) (c * pslConjJ (c⁻¹ * g₂)) := by
  obtain ⟨t₁, t₂, hpt, hang⟩ := (areOrthogonal_def g₁ g₂).mp h
  refine (areOrthogonal_def _ _).mpr ⟨t₁, t₂, ?_, ?_⟩
  · rw [← geodesicLine_reflection, ← geodesicLine_reflection, hpt]
  · have h0 : geodesicLine (pslConjJ (c⁻¹ * g₁) * ↑(dilation t₁)) 0 =
        geodesicLine (pslConjJ (c⁻¹ * g₂) * ↑(dilation t₂)) 0 := by
      rw [geodesicLine_mul_dilation, geodesicLine_mul_dilation, add_zero, add_zero,
        geodesicLine_pslConjJ, geodesicLine_pslConjJ, ← smul_geodesicLine, ← smul_geodesicLine, hpt]
    have hmul0 : geodesicLine (g₁ * ↑(dilation t₁)) 0 =
        geodesicLine (g₂ * ↑(dilation t₂)) 0 := by
      rw [geodesicLine_mul_dilation, geodesicLine_mul_dilation, add_zero, add_zero, hpt]
    rw [mul_assoc c, mul_assoc c, geodesicAngle_mul c _ _ h0,
      ← pslConjJ_dilation t₁, ← pslConjJ_dilation t₂, ← map_mul, ← map_mul,
      geodesicAngle_pslConjJ, mul_assoc c⁻¹, mul_assoc c⁻¹, geodesicAngle_mul c⁻¹ _ _ hmul0, hang]

/-- Geodesic reflection transports `orthoInter` to `orthoInter` of the reflected orthogonal pair. -/
theorem geodesicReflection_orthoInter (c : PSL(2, ℝ)) {g₁ g₂ : PSL(2, ℝ)}
    (h : AreOrthogonal g₁ g₂) :
    geodesicReflection c (orthoInter h) = orthoInter (areOrthogonal_reflection c h) := by
  obtain ⟨t₁, ht₁⟩ := orthoInter_mem_left h; obtain ⟨t₂, ht₂⟩ := orthoInter_mem_right h
  exact orthoInter_eq_of_mem (areOrthogonal_reflection c h)
    ⟨t₁, by rw [← geodesicLine_reflection, ht₁]⟩ ⟨t₂, by rw [← geodesicLine_reflection, ht₂]⟩

/-- Geodesic reflection preserves `AreUltraparallel`. -/
theorem areUltraparallel_reflection (c : PSL(2, ℝ)) {g₁ g₂ : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) :
    AreUltraparallel (c * pslConjJ (c⁻¹ * g₁)) (c * pslConjJ (c⁻¹ * g₂)) := by
  rw [← isHyperbolic_geodesicReflectionComp_iff_areUltraparallel]
  have hcomp : geodesicReflectionComp (c * pslConjJ (c⁻¹ * g₂)) (c * pslConjJ (c⁻¹ * g₁)) =
      c * pslConjJ (c⁻¹ * geodesicReflectionComp g₂ g₁ * c) * c⁻¹ := by
    rw [geodesicReflectionComp_def, geodesicReflectionComp_def]
    simp only [mul_inv_rev, inv_inv, map_mul, map_inv, pslConjJ_pslConjJ]; group
  rw [hcomp, isHyperbolic_iff_pslIsHyperbolic, isHyperbolic_conj_iff, isHyperbolic_pslConjJ_iff,
    isHyperbolic_conj_iff', ← isHyperbolic_iff_pslIsHyperbolic]
  exact (isHyperbolic_geodesicReflectionComp_iff_areUltraparallel g₁ g₂).mpr h

private lemma rotation_pi_div_four_mul_pslConjJ_inv :
    (↑(rotation (π / 4)) : PSL(2, ℝ)) * pslConjJ ((↑(rotation (π / 4)) : PSL(2, ℝ))⁻¹) = pslS := by
  rw [map_inv, pslConjJ_rotation, ← QuotientGroup.mk_inv, rotation_inv, neg_neg,
    ← QuotientGroup.mk_mul, ← rotation_add, show π / 4 + π / 4 = π / 2 by ring,
    pslMk_rotation_pi_div_two]

private lemma param_eq_of_areOrthogonal_range_eq {g h : PSL(2, ℝ)} (ho : AreOrthogonal h g)
    {t s : ℝ} (hr : Set.range (geodesicLine h) =
      Set.range (geodesicLine (g * ↑(dilation t) * ↑(rotation (π / 4)))))
    (hf : orthoInter ho = geodesicLine g s) : t = s :=
  geodesicLine_injective g <|
    (orthoInter_eq_of_mem ho (hr ▸ mem_range_geodesicLine_perp_at g t) ⟨t, rfl⟩).trans hf

/-- Reflection across `h ⊥ g` at `geodesicLine g s` sends `geodesicLine g t` to
`geodesicLine g (2 * s - t)`. -/
theorem geodesicReflection_geodesicLine_of_areOrthogonal {g h : PSL(2, ℝ)}
    (ho : AreOrthogonal h g) {s : ℝ} (hf : orthoInter ho = geodesicLine g s) (t : ℝ) :
    geodesicReflection h (geodesicLine g t) = geodesicLine g (2 * s - t) := by
  obtain ⟨t', hr⟩ := (areOrthogonal_iff_exists_range_eq g h).mp ho.symm
  rw [param_eq_of_areOrthogonal_range_eq ho hr hf] at hr
  rw [geodesicReflection_eq_of_range_eq hr]
  set a := g * ↑(dilation s)
  have hgt : geodesicLine g t = geodesicLine a (t - s) := by
    rw [geodesicLine_mul_dilation, add_sub_cancel]
  have hgs : geodesicLine g (2 * s - t) = geodesicLine a (-(t - s)) := by
    rw [geodesicLine_mul_dilation]; congr 1; ring
  have hcalc : (a * ↑(rotation (π / 4))) * pslConjJ ((a * ↑(rotation (π / 4)))⁻¹ * a) =
      a * pslS := by
    rw [show (a * ↑(rotation (π / 4)))⁻¹ * a = (↑(rotation (π / 4)) : PSL(2, ℝ))⁻¹ by group,
      mul_assoc, rotation_pi_div_four_mul_pslConjJ_inv]
  rw [hgt, hgs, geodesicLine_reflection, hcalc, geodesicLine_mul_pslS]

/-- A geodesic `c : PSL(2, ℝ)` is an **angle bisector at `P` between the rays toward `Q₁` and
`Q₂`** if `P` lies on `c` and `geodesicReflection c` exchanges `geodesicLine (geodesicBetween P Q₁)`
and `geodesicLine (geodesicBetween P Q₂)` at equal parameters. -/
def IsAngleBisectorAt (c : PSL(2, ℝ)) (P Q₁ Q₂ : ℍ) : Prop :=
  P ∈ Set.range (geodesicLine c) ∧
    ∀ t : ℝ, geodesicReflection c (geodesicLine (geodesicBetween P Q₁) t) =
      geodesicLine (geodesicBetween P Q₂) t

/-- Definitional unfolding of `IsAngleBisectorAt`. -/
lemma isAngleBisectorAt_def (c : PSL(2, ℝ)) (P Q₁ Q₂ : ℍ) :
    IsAngleBisectorAt c P Q₁ Q₂ =
      (P ∈ Set.range (geodesicLine c) ∧
        ∀ t : ℝ, geodesicReflection c (geodesicLine (geodesicBetween P Q₁) t) =
          geodesicLine (geodesicBetween P Q₂) t) := by rfl

/-- Characterization of `IsAngleBisectorAt`. -/
@[simp, grind =]
lemma isAngleBisectorAt_iff {c : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ} :
    IsAngleBisectorAt c P Q₁ Q₂ ↔
      P ∈ Set.range (geodesicLine c) ∧
        ∀ t : ℝ, geodesicReflection c (geodesicLine (geodesicBetween P Q₁) t) =
          geodesicLine (geodesicBetween P Q₂) t := by rfl

namespace IsAngleBisectorAt

/-- Symmetry of `IsAngleBisectorAt` in `Q₁` and `Q₂`. -/
theorem symm {c : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ} (hc : IsAngleBisectorAt c P Q₁ Q₂) :
    IsAngleBisectorAt c P Q₂ Q₁ :=
  ⟨hc.1, fun t ↦ by rw [← hc.2 t, geodesicReflection_geodesicReflection]⟩

/-- `geodesicReflection c` fixes the vertex `P`. -/
theorem geodesicReflection_vertex {c : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ}
    (hc : IsAngleBisectorAt c P Q₁ Q₂) : geodesicReflection c P = P :=
  (geodesicReflection_apply_eq_self_iff c P).mpr hc.1

/-- `IsAngleBisectorAt` depends on `c` only through `Set.range (geodesicLine c)`. -/
theorem of_range_eq {c c' : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ} (hc : IsAngleBisectorAt c P Q₁ Q₂)
    (hr : Set.range (geodesicLine c) = Set.range (geodesicLine c')) :
    IsAngleBisectorAt c' P Q₁ Q₂ :=
  ⟨hr ▸ hc.1, fun t ↦ by rw [← geodesicReflection_eq_of_range_eq hr, hc.2 t]⟩

/-- Reversing orientation of `c` via `pslS` preserves `IsAngleBisectorAt`. -/
theorem mul_pslS {c : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ} (hc : IsAngleBisectorAt c P Q₁ Q₂) :
    IsAngleBisectorAt (c * pslS) P Q₁ Q₂ :=
  hc.of_range_eq (range_geodesicLine_mul_pslS c).symm

/-- `geodesicReflection c` maps the segment of length `ℓ ≥ 0` on ray `P → Q₁` onto ray `P → Q₂`. -/
theorem geodesicReflection_image_geodesicSegment {c : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ}
    (hc : IsAngleBisectorAt c P Q₁ Q₂) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    geodesicReflection c '' geodesicSegment P (geodesicLine (geodesicBetween P Q₁) ℓ) =
      geodesicSegment P (geodesicLine (geodesicBetween P Q₂) ℓ) := by
  have seg : ∀ Q : ℍ, geodesicSegment P (geodesicLine (geodesicBetween P Q) ℓ) =
      geodesicLine (geodesicBetween P Q) '' Set.Icc 0 ℓ := fun Q ↦ by
    change geodesicSegment (id P) (geodesicLine (geodesicBetween P Q) ℓ) = _
    rw [show id P = geodesicLine (geodesicBetween P Q) 0 from
      (geodesicLine_geodesicBetween_zero P Q).symm,
      geodesicSegment_geodesicLine, Set.uIcc_of_le hℓ]
  rw [seg Q₁, seg Q₂, ← Set.image_comp]; ext z; simp only [Set.mem_image, Function.comp_apply, hc.2]

/-- `geodesicReflection c` maps the midpoint at `ℓ / 2` on ray `P → Q₁` to that on ray `P → Q₂`. -/
theorem geodesicReflection_midpoint {c : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ}
    (hc : IsAngleBisectorAt c P Q₁ Q₂) (ℓ : ℝ) :
    geodesicReflection c (geodesicLine (geodesicBetween P Q₁) (ℓ / 2)) =
      geodesicLine (geodesicBetween P Q₂) (ℓ / 2) := hc.2 (ℓ / 2)

/-- `geodesicReflection c` exchanges the perpendiculars `r₁, r₂` at parameter `s` along the rays. -/
theorem range_geodesicLine_reflection_perp {c r₁ r₂ : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ}
    (hc : IsAngleBisectorAt c P Q₁ Q₂) {s : ℝ}
    (ho₁ : AreOrthogonal r₁ (geodesicBetween P Q₁))
    (ho₂ : AreOrthogonal r₂ (geodesicBetween P Q₂))
    (hf₁ : orthoInter ho₁ = geodesicLine (geodesicBetween P Q₁) s)
    (hf₂ : orthoInter ho₂ = geodesicLine (geodesicBetween P Q₂) s) :
    geodesicReflection c '' Set.range (geodesicLine r₁) = Set.range (geodesicLine r₂) := by
  set γ₁ := geodesicBetween P Q₁; set γ₂ := geodesicBetween P Q₂
  have hr_γ : Set.range (geodesicLine (c * pslConjJ (c⁻¹ * γ₁))) = Set.range (geodesicLine γ₂) := by
    rw [← range_geodesicLine_reflection]; ext z; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨t, rfl⟩, hz⟩ ↦ ⟨t, (hc.2 t).symm.trans hz⟩,
      fun ⟨t, hz⟩ ↦ ⟨geodesicLine γ₁ t, ⟨t, rfl⟩, (hc.2 t).trans hz⟩⟩
  have ho₁' : AreOrthogonal (c * pslConjJ (c⁻¹ * r₁)) γ₂ :=
    (areOrthogonal_of_range_eq rfl hr_γ).mp (areOrthogonal_reflection c ho₁)
  have hf₁' : orthoInter ho₁' = geodesicLine γ₂ s := by
    have hpt := geodesicReflection_orthoInter c ho₁; rw [hf₁, hc.2 s] at hpt
    exact orthoInter_eq_of_range_eq rfl hr_γ (areOrthogonal_reflection c ho₁) ho₁' ▸ hpt.symm
  obtain ⟨t₁, hr₁'⟩ := (areOrthogonal_iff_exists_range_eq γ₂ (c * pslConjJ (c⁻¹ * r₁))).mp ho₁'.symm
  obtain ⟨t₂, hr₂⟩ := (areOrthogonal_iff_exists_range_eq γ₂ r₂).mp ho₂.symm
  rw [range_geodesicLine_reflection, hr₁', param_eq_of_areOrthogonal_range_eq ho₁' hr₁' hf₁',
    ← param_eq_of_areOrthogonal_range_eq ho₂ hr₂ hf₂, ← hr₂]

/-- Reflection across `c` conjugates `geodesicReflection r₁` to `geodesicReflection r₂`, giving
`geodesicReflectionComp r₁ c = geodesicReflectionComp c r₂` and
`geodesicReflectionComp r₁ r₂ = (geodesicReflectionComp r₁ c) ^ 2`. -/
theorem geodesicReflectionComp_perp_eq {c r₁ r₂ : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ}
    (hc : IsAngleBisectorAt c P Q₁ Q₂) {s : ℝ}
    (ho₁ : AreOrthogonal r₁ (geodesicBetween P Q₁))
    (ho₂ : AreOrthogonal r₂ (geodesicBetween P Q₂))
    (hf₁ : orthoInter ho₁ = geodesicLine (geodesicBetween P Q₁) s)
    (hf₂ : orthoInter ho₂ = geodesicLine (geodesicBetween P Q₂) s) :
    geodesicReflectionComp r₁ c = geodesicReflectionComp c r₂ ∧
      geodesicReflectionComp r₁ r₂ = geodesicReflectionComp r₁ c ^ 2 := by
  have himg := hc.range_geodesicLine_reflection_perp ho₁ ho₂ hf₁ hf₂
  rw [range_geodesicLine_reflection] at himg
  have hr_eq : geodesicReflection (c * pslConjJ (c⁻¹ * r₁)) = geodesicReflection r₂ :=
    geodesicReflection_eq_of_range_eq himg
  have hcomm : geodesicReflectionComp r₁ c = geodesicReflectionComp c r₂ := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := ℍ); intro z
    rw [geodesicReflectionComp_smul, geodesicReflectionComp_smul, ← hr_eq]
    have hconj : ∀ w : ℍ, geodesicReflection (c * pslConjJ (c⁻¹ * r₁)) w =
        geodesicReflection c (geodesicReflection r₁ (geodesicReflection c w)) := fun w ↦ by
      have hlhs := geodesicReflectionComp_smul c (c * pslConjJ (c⁻¹ * r₁)) w
      have hrhs : geodesicReflectionComp c (c * pslConjJ (c⁻¹ * r₁)) =
          geodesicReflectionComp r₁ c := by
        rw [geodesicReflectionComp_def, geodesicReflectionComp_def]
        simp only [mul_inv_rev, inv_inv, map_mul, map_inv, pslConjJ_pslConjJ]; group
      rw [hrhs, geodesicReflectionComp_smul] at hlhs
      simpa only [geodesicReflection_geodesicReflection] using
        (congrArg (geodesicReflection c) hlhs).symm
    rw [hconj, geodesicReflection_geodesicReflection]
  exact ⟨hcomm, by rw [sq, ← geodesicReflectionComp_mul_geodesicReflectionComp r₁ c r₂, hcomm]⟩

/-- **Three-line common perpendicular and doubled reflection translation theorem**:
suppose `c` is an angle bisector at `P` between rays `P → Q₁` and `P → Q₂`, and `r₁, r₂` are the
perpendiculars at `ℓ / 2`. If `c` and `r₂` are ultraparallel with common perpendicular `α`, then
`α` is simultaneously orthogonal to `r₁, c, r₂`, `geodesicReflection c` maps `S₂` to `S₁` across
`T`, `U = geodesicReflectionComp r₂ c` has translation length `dist S₁ S₂ = 2 * dist T S₂` and
sends `geodesicLine γ₁ t ↦ geodesicLine γ₂ (ℓ - t)`, and `geodesicReflectionComp r₁ r₂` has
translation length `2 * dist S₁ S₂`. -/
theorem commonPerpendicular_three_lines {c r₁ r₂ : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ}
    (hc : IsAngleBisectorAt c P Q₁ Q₂) {ℓ : ℝ}
    (ho₁ : AreOrthogonal r₁ (geodesicBetween P Q₁))
    (ho₂ : AreOrthogonal r₂ (geodesicBetween P Q₂))
    (hf₁ : orthoInter ho₁ = geodesicLine (geodesicBetween P Q₁) (ℓ / 2))
    (hf₂ : orthoInter ho₂ = geodesicLine (geodesicBetween P Q₂) (ℓ / 2))
    (hu : AreUltraparallel c r₂) :
    ∃ (hor₁ : AreOrthogonal r₁ (commonPerpendicular hu))
      (hur : AreUltraparallel r₁ r₂),
      let α := commonPerpendicular hu
      let hcα := areOrthogonal_left_commonPerpendicular hu
      let hr₂α := (areOrthogonal_commonPerpendicular_right hu).symm
      geodesicReflection c '' Set.range (geodesicLine α) = Set.range (geodesicLine α) ∧
      Set.range (geodesicLine (commonPerpendicular hur)) = Set.range (geodesicLine α) ∧
      geodesicReflection c (orthoInter hr₂α) = orthoInter hor₁ ∧
      dist (orthoInter hor₁) (orthoInter hcα) = dist (orthoInter hcα) (orthoInter hr₂α) ∧
      dist (orthoInter hor₁) (orthoInter hr₂α) = 2 * dist (orthoInter hcα) (orthoInter hr₂α) ∧
      translationLength (geodesicReflectionComp r₂ c) = dist (orthoInter hor₁) (orthoInter hr₂α) ∧
      translationLength (geodesicReflectionComp r₁ r₂) =
        2 * dist (orthoInter hor₁) (orthoInter hr₂α) ∧
      (∀ t : ℝ, geodesicReflectionComp r₂ c • geodesicLine (geodesicBetween P Q₁) t =
        geodesicLine (geodesicBetween P Q₂) (ℓ - t)) := by
  set α := commonPerpendicular hu
  have hcα : AreOrthogonal c α := areOrthogonal_left_commonPerpendicular hu
  have hr₂α : AreOrthogonal r₂ α := (areOrthogonal_commonPerpendicular_right hu).symm
  have hα_inv : geodesicReflection c '' Set.range (geodesicLine α) = Set.range (geodesicLine α) :=
    ((areOrthogonal_iff_reflection_image_eq c α).mp hcα).2
  have hr₂_img := hc.symm.range_geodesicLine_reflection_perp ho₂ ho₁ hf₂ hf₁
  have hor₁ : AreOrthogonal r₁ α := by
    have hrefl := areOrthogonal_reflection c hr₂α
    rw [range_geodesicLine_reflection] at hr₂_img hα_inv
    exact (areOrthogonal_of_range_eq hr₂_img hα_inv).mp hrefl
  have hS_refl : geodesicReflection c (orthoInter hr₂α) = orthoInter hor₁ :=
    orthoInter_eq_of_mem hor₁
      (by rw [← hr₂_img]; exact ⟨orthoInter hr₂α, orthoInter_mem_left hr₂α, rfl⟩)
      (by rw [← hα_inv]; exact ⟨orthoInter hr₂α, orthoInter_mem_right hr₂α, rfl⟩)
  obtain ⟨t₀, ht₀⟩ := orthoInter_mem_right hcα
  obtain ⟨s₂, hs₂⟩ := orthoInter_mem_right hr₂α
  obtain ⟨s₁, hs₁⟩ := orthoInter_mem_right hor₁
  have hne_s₂ : s₂ ≠ t₀ := fun he ↦ (dist_orthoInter_commonPerpendicular_pos hu).ne' <| by
    rw [← ht₀, ← hs₂, he, dist_self]
  have hs₁_eq : s₁ = 2 * t₀ - s₂ := geodesicLine_injective α <| by
    rw [hs₁, ← hS_refl, ← hs₂, geodesicReflection_geodesicLine_of_areOrthogonal hcα ht₀.symm]
  have hd_eq : dist (orthoInter hor₁) (orthoInter hcα) =
      dist (orthoInter hcα) (orthoInter hr₂α) := by
    rw [← hs₁, ← ht₀, ← hs₂, dist_geodesicLine, dist_geodesicLine, hs₁_eq,
      show 2 * t₀ - s₂ - t₀ = t₀ - s₂ by ring]
  have hd_two : dist (orthoInter hor₁) (orthoInter hr₂α) =
      2 * dist (orthoInter hcα) (orthoInter hr₂α) := by
    rw [← hs₁, ← ht₀, ← hs₂, dist_geodesicLine, dist_geodesicLine, hs₁_eq,
      show 2 * t₀ - s₂ - s₂ = 2 * (t₀ - s₂) by ring, abs_mul, abs_two]
  have hcomp_r : geodesicReflectionComp r₂ r₁ = α * ↑(dilation (4 * (s₂ - t₀))) * α⁻¹ := by
    rw [geodesicReflectionComp_of_areOrthogonal hr₂α hor₁ hs₂ hs₁,
      show 2 * (s₂ - s₁) = 4 * (s₂ - t₀) by rw [hs₁_eq]; ring]
  have hur : AreUltraparallel r₁ r₂ := by
    rw [← isHyperbolic_geodesicReflectionComp_iff_areUltraparallel]
    rcases lt_or_gt_of_ne hne_s₂ with hlt | hgt
    · refine (isHyperbolic_def _).mpr ⟨α * pslS, 4 * (t₀ - s₂), by linarith, ?_⟩
      rw [hcomp_r, show α * pslS * ↑(dilation (4 * (t₀ - s₂))) * (α * pslS)⁻¹ =
        α * (pslS * ↑(dilation (4 * (t₀ - s₂))) * pslS) * α⁻¹ by
          simp only [mul_inv_rev, pslS_inv, mul_assoc],
        pslS_mul_dilation_mul_pslS, show -(4 * (t₀ - s₂)) = 4 * (s₂ - t₀) by ring]
    · exact (isHyperbolic_def _).mpr ⟨α, 4 * (s₂ - t₀), by linarith, hcomp_r⟩
  have hcp_eq : Set.range (geodesicLine (commonPerpendicular hur)) = Set.range (geodesicLine α) :=
    (range_eq_commonPerpendicular_of_areOrthogonal hur hor₁ hr₂α.symm).symm
  have htl_rc : translationLength (geodesicReflectionComp r₂ c) =
      dist (orthoInter hor₁) (orthoInter hr₂α) := by
    rw [translationLength_geodesicReflectionComp_eq_two_mul_dist hu, hd_two]
  have htl_rr : translationLength (geodesicReflectionComp r₁ r₂) =
      2 * dist (orthoInter hor₁) (orthoInter hr₂α) := by
    rw [← translationLength_inv, geodesicReflectionComp_inv, hcomp_r,
      translationLength_conj_dilation, ← hs₁, ← hs₂, dist_geodesicLine, hs₁_eq,
      show 2 * t₀ - s₂ - s₂ = -(2 * (s₂ - t₀)) by ring, abs_neg,
      show 4 * (s₂ - t₀) = 2 * (2 * (s₂ - t₀)) by ring, abs_mul, abs_two]
  have hact : ∀ t : ℝ, geodesicReflectionComp r₂ c • geodesicLine (geodesicBetween P Q₁) t =
      geodesicLine (geodesicBetween P Q₂) (ℓ - t) := fun t ↦ by
    rw [geodesicReflectionComp_smul, hc.2 t,
      geodesicReflection_geodesicLine_of_areOrthogonal ho₂ hf₂,
      show 2 * (ℓ / 2) - t = ℓ - t by ring]
  exact ⟨hor₁, hur, hα_inv, hcp_eq, hS_refl, hd_eq, hd_two, htl_rc, htl_rr, hact⟩

end IsAngleBisectorAt

private lemma geodesicAngle_mul_rotation_right (γ₁ : PSL(2, ℝ)) (α : ℝ) (hα : |α| ≤ Real.pi / 2) :
    geodesicAngle γ₁ (γ₁ * ↑(rotation α)) = 2 * |α| := by
  have hm := geodesicAngle_mul γ₁ 1 (↑(rotation α))
    (by rw [geodesicLine_zero, geodesicLine_zero, one_smul, UpperHalfPlane.pslMk_smul,
      rotation_smul_I])
  rwa [mul_one, geodesicAngle_one_rotation hα] at hm

private lemma half_angles_of_rotation_bisector {P Q₁ Q₂ : ℍ} {φ : ℝ}
    (hφ_le : |φ| ≤ Real.pi / 2)
    (hγ₂ : geodesicBetween P Q₂ = geodesicBetween P Q₁ * ↑(rotation φ)) :
    let c₀ : PSL(2, ℝ) := geodesicBetween P Q₁ * ↑(rotation (φ / 2))
    geodesicLine c₀ 0 = P ∧ IsAngleBisectorAt c₀ P Q₁ Q₂ ∧
    ∀ {t : ℝ}, 0 < t →
      interiorAngle P Q₁ (geodesicLine c₀ t) = interiorAngle P Q₁ Q₂ / 2 ∧
      interiorAngle P (geodesicLine c₀ t) Q₂ = interiorAngle P Q₁ Q₂ / 2 := by
  let γ₁ := geodesicBetween P Q₁; let c₀ : PSL(2, ℝ) := γ₁ * ↑(rotation (φ / 2))
  have hc0 : geodesicLine c₀ 0 = P := by
    rw [geodesicLine_zero, mul_smul, UpperHalfPlane.pslMk_smul, rotation_smul_I,
      ← geodesicLine_zero γ₁, geodesicLine_geodesicBetween_zero]
  have hbis : IsAngleBisectorAt c₀ P Q₁ Q₂ := ⟨⟨0, hc0⟩, fun t ↦ by
    rw [geodesicLine_reflection]; congr 1; dsimp [c₀]
    rw [show (γ₁ * ↑(rotation (φ / 2)))⁻¹ * γ₁ = (↑(rotation (φ / 2)) : PSL(2, ℝ))⁻¹ by group,
      map_inv, pslConjJ_rotation, ← QuotientGroup.mk_inv, rotation_inv, neg_neg, mul_assoc,
      ← QuotientGroup.mk_mul, ← rotation_add, add_halves, ← hγ₂]⟩
  have hang_tot : interiorAngle P Q₁ Q₂ = 2 * |φ| := by
    rw [interiorAngle_def, hγ₂, geodesicAngle_mul_rotation_right γ₁ φ hφ_le]
  refine ⟨hc0, hbis, fun {t} ht ↦ ?_⟩
  have hbet_c : geodesicBetween P (geodesicLine c₀ t) = c₀ := by
    conv_lhs => rw [← hc0]
    rw [geodesicBetween_geodesicLine_of_lt c₀ ht, dilation_zero, QuotientGroup.mk_one, mul_one]
  have hφ2_le : |φ / 2| ≤ Real.pi / 2 := by rw [abs_div, abs_two]; linarith [abs_nonneg φ]
  have h1 : interiorAngle P Q₁ (geodesicLine c₀ t) = |φ| := by
    rw [interiorAngle_def, hbet_c, geodesicAngle_mul_rotation_right γ₁ (φ / 2) hφ2_le,
      abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero]
  have h2 : interiorAngle P (geodesicLine c₀ t) Q₂ = |φ| := by
    rw [interiorAngle_def, hbet_c, hγ₂,
      geodesicAngle_mul γ₁ (↑(rotation (φ / 2))) (↑(rotation φ))
        (by rw [geodesicLine_zero, geodesicLine_zero, UpperHalfPlane.pslMk_smul,
          UpperHalfPlane.pslMk_smul, rotation_smul_I, rotation_smul_I]),
      geodesicAngle_rotation_rotation
        (by rw [show φ / 2 - φ = -(φ / 2) by ring, abs_neg]; exact hφ2_le),
      show φ / 2 - φ = -(φ / 2) by ring, abs_neg, abs_div, abs_two, mul_div_cancel₀ _ two_ne_zero]
  rw [h1, h2, hang_tot, mul_div_cancel_left₀ _ two_ne_zero]; exact ⟨rfl, rfl⟩

/-- **Existence and half-angle property of the angle bisector at `P`**: for any `P, Q₁, Q₂ : ℍ`,
there exists `c : PSL(2, ℝ)` with `geodesicLine c 0 = P`, `IsAngleBisectorAt c P Q₁ Q₂`, and
equal half-angles `interiorAngle P Q₁ Q₂ / 2` for all `t > 0`. -/
theorem exists_isAngleBisectorAt (P Q₁ Q₂ : ℍ) :
    ∃ c : PSL(2, ℝ), geodesicLine c 0 = P ∧ IsAngleBisectorAt c P Q₁ Q₂ ∧
      ∀ {t : ℝ}, 0 < t →
        interiorAngle P Q₁ (geodesicLine c t) = interiorAngle P Q₁ Q₂ / 2 ∧
        interiorAngle P (geodesicLine c t) Q₂ = interiorAngle P Q₁ Q₂ / 2 := by
  let γ₁ := geodesicBetween P Q₁; let γ₂ := geodesicBetween P Q₂
  have hkI : (γ₁⁻¹ * γ₂) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, inv_smul_eq_iff, ← geodesicLine_zero γ₁, ← geodesicLine_zero γ₂,
      geodesicLine_geodesicBetween_zero, geodesicLine_geodesicBetween_zero]
  obtain ⟨φ, hφ_le, hφ_eq⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hkI
  exact ⟨_, half_angles_of_rotation_bisector hφ_le
    (by change γ₂ = γ₁ * ↑(rotation φ); rw [← hφ_eq, mul_inv_cancel_left])⟩

/-- Any angle bisector `c` at `P` with `geodesicLine c 0 = P` and `interiorAngle P Q₁ Q₂ < π`
either already points into the acute bisector ray or its orientation reversal `c * pslS` does. -/
theorem IsAngleBisectorAt.exists_oriented_eq_or_mul_pslS {c : PSL(2, ℝ)} {P Q₁ Q₂ : ℍ}
    (hc : IsAngleBisectorAt c P Q₁ Q₂) (hc0 : geodesicLine c 0 = P)
    (hθ_lt : interiorAngle P Q₁ Q₂ < π) :
    ∃ c' : PSL(2, ℝ), (c' = c ∨ c' = c * pslS) ∧
      geodesicLine c' 0 = P ∧ IsAngleBisectorAt c' P Q₁ Q₂ ∧
      Set.range (geodesicLine c') = Set.range (geodesicLine c) ∧
      ∀ {t : ℝ}, 0 < t →
        interiorAngle P Q₁ (geodesicLine c' t) = interiorAngle P Q₁ Q₂ / 2 ∧
        interiorAngle P (geodesicLine c' t) Q₂ = interiorAngle P Q₁ Q₂ / 2 := by
  let γ₁ := geodesicBetween P Q₁; let γ₂ := geodesicBetween P Q₂
  have hkI : (γ₁⁻¹ * γ₂) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, inv_smul_eq_iff, ← geodesicLine_zero γ₁, ← geodesicLine_zero γ₂,
      geodesicLine_geodesicBetween_zero, geodesicLine_geodesicBetween_zero]
  have hcI : (γ₁⁻¹ * c) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, inv_smul_eq_iff, ← geodesicLine_zero γ₁, ← geodesicLine_zero c,
      geodesicLine_geodesicBetween_zero, hc0]
  obtain ⟨φ, hφ_le, hφ_eq⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hkI
  obtain ⟨ψ, hψ_le, hψ_eq⟩ := exists_rotation_abs_le_pi_div_two_of_smul_I_eq_I hcI
  have hγ₂ : geodesicBetween P Q₂ = γ₁ * ↑(rotation φ) := by
    change γ₂ = γ₁ * ↑(rotation φ); rw [← hφ_eq, mul_inv_cancel_left]
  have hc_eq : c = γ₁ * ↑(rotation ψ) := by rw [← hψ_eq, mul_inv_cancel_left]
  have hang_tot : interiorAngle P Q₁ Q₂ = 2 * |φ| := by
    rw [interiorAngle_def, hγ₂, geodesicAngle_mul_rotation_right γ₁ φ hφ_le]
  have hφ_lt : |φ| < Real.pi / 2 := by linarith
  have hbis1 := hc.2 1
  rw [geodesicLine_reflection, show c⁻¹ * γ₁ = (↑(rotation ψ) : PSL(2, ℝ))⁻¹ by
    rw [hc_eq]; group, map_inv, pslConjJ_rotation, ← QuotientGroup.mk_inv, rotation_inv, neg_neg,
    hc_eq, mul_assoc, ← QuotientGroup.mk_mul, ← rotation_add, ← two_mul] at hbis1
  have hbet_eq : γ₁ * ↑(rotation (2 * ψ)) = γ₁ * ↑(rotation φ) := by
    have hb : ∀ α : ℝ, geodesicBetween P (geodesicLine (γ₁ * ↑(rotation α)) 1) =
        γ₁ * ↑(rotation α) := fun α ↦ by
      have h0 : geodesicLine (γ₁ * ↑(rotation α)) 0 = P := by
        rw [geodesicLine_zero, mul_smul, UpperHalfPlane.pslMk_smul, rotation_smul_I,
          ← geodesicLine_zero γ₁, geodesicLine_geodesicBetween_zero]
      conv_lhs => rw [← h0]
      rw [geodesicBetween_geodesicLine_of_lt _ zero_lt_one, dilation_zero, QuotientGroup.mk_one,
        mul_one]
    rw [hγ₂] at hbis1; rw [← hb (2 * ψ), hbis1, hb φ]
  have hrot1 : (↑(rotation (2 * ψ - φ)) : PSL(2, ℝ)) = ↑(1 : SL(2, ℝ)) := by
    rw [sub_eq_add_neg, rotation_add, ← rotation_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_one, mul_inv_eq_one]; exact mul_left_cancel hbet_eq
  have hsin0 : Real.sin (2 * ψ - φ) = 0 := by
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hrot1 with h1 | hm1
    · simpa [Matrix.SpecialLinearGroup.coe_rotation] using
        (congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h1).symm
    · simpa [Matrix.SpecialLinearGroup.coe_rotation] using
        congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hm1
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hdiff_lt : |2 * ψ - φ| < 3 * Real.pi / 2 := by
    linarith [abs_sub (2 * ψ) φ, show |2 * ψ| = 2 * |ψ| by rw [abs_mul, abs_two]]
  have hk_lt : |(k : ℝ)| < 3 / 2 := by
    have h1 : |(k : ℝ) * Real.pi| < 3 * Real.pi / 2 := by rwa [hk]
    rw [abs_mul, abs_of_pos Real.pi_pos] at h1; nlinarith [Real.pi_pos]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by
    have hi1 : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by linarith [le_abs_self (k : ℝ)])
    have hi2 : -2 < k := by
      exact_mod_cast (show (-2 : ℝ) < (k : ℝ) by linarith [neg_le_abs (k : ℝ)])
    omega
  obtain ⟨hc₀0, hbis₀, hang₀⟩ := half_angles_of_rotation_bisector hφ_le hγ₂
  let c₀ : PSL(2, ℝ) := γ₁ * ↑(rotation (φ / 2))
  rcases hk_cases with rfl | rfl | rfl
  · have hcc : c₀ = c := by
      rw [hc_eq, show ψ = φ / 2 by linarith [show 2 * ψ - φ = 0 by simpa using hk.symm]]
    exact ⟨c₀, Or.inl hcc, hc₀0, hbis₀, by rw [hcc], hang₀⟩
  · have hcc : c₀ = c * pslS := by
      rw [hc_eq, show ψ = φ / 2 + Real.pi / 2 by
        linarith [show 2 * ψ - φ = Real.pi by simpa using hk.symm],
        rotation_add, QuotientGroup.mk_mul, pslMk_rotation_pi_div_two]
      simp only [c₀, mul_assoc, pslS_mul_self, mul_one]
    exact ⟨c₀, Or.inr hcc, hc₀0, hbis₀, by rw [hcc, range_geodesicLine_mul_pslS], hang₀⟩
  · have hcc : c₀ = c * pslS := by
      rw [hc_eq, show ψ = φ / 2 + -(Real.pi / 2) by
        linarith [show 2 * ψ - φ = -Real.pi by simpa using hk.symm],
        rotation_add, ← rotation_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        pslMk_rotation_pi_div_two, pslS_inv]
      simp only [c₀, mul_assoc, pslS_mul_self, mul_one]
    exact ⟨c₀, Or.inr hcc, hc₀0, hbis₀, by rw [hcc, range_geodesicLine_mul_pslS], hang₀⟩

end AngleBisector

/-! ### 3. Concrete Non-Vacuity & Non-Tautology Witnesses -/

section Witnesses

/-- Concrete ultraparallel reflection-pair witness with translation length `2`. -/
theorem exists_ultraparallel_reflectionComp_translationLength_pos :
    ∃ g₁ g₂ : PSL(2, ℝ), AreUltraparallel g₁ g₂ ∧
      IsHyperbolic (geodesicReflectionComp g₂ g₁) ∧
      translationLength (geodesicReflectionComp g₂ g₁) = 2 := by
  obtain ⟨h₁, h₂, -, -, -, -, -, hu, hcomp⟩ :=
    exists_geodesicReflectionComp_eq_of_conj_dilation zero_lt_two
      (g := (1 : PSL(2, ℝ)) * ↑(dilation 2) * (1 : PSL(2, ℝ))⁻¹) rfl 0
  refine ⟨h₁, h₂, hu, hcomp ▸ (isHyperbolic_def _).mpr ⟨1, 2, zero_lt_two, rfl⟩, ?_⟩
  rw [← hcomp, translationLength_conj_dilation, abs_of_pos zero_lt_two]

/-- Concrete orthogonal-intersecting reflection-pair witness of order `2` and `0` translation. -/
theorem exists_orthogonal_reflectionComp_order_two :
    ∃ g₁ g₂ : PSL(2, ℝ), AreOrthogonal g₁ g₂ ∧
      geodesicReflectionComp g₂ g₁ ≠ 1 ∧ geodesicReflectionComp g₂ g₁ ^ 2 = 1 ∧
      ¬ IsHyperbolic (geodesicReflectionComp g₂ g₁) ∧
      translationLength (geodesicReflectionComp g₂ g₁) = 0 := by
  let g₁ : PSL(2, ℝ) := 1; let g₂ : PSL(2, ℝ) := ↑(rotation (π / 4))
  have hcomp : geodesicReflectionComp g₂ g₁ = pslS := by
    rw [geodesicReflectionComp_def, inv_one, mul_one, mul_one]
    exact rotation_pi_div_four_mul_pslConjJ_inv
  have hne : geodesicReflectionComp g₂ g₁ ≠ 1 := by
    rw [hcomp]; intro h1
    have h0 := congrArg (fun g : PSL(2, ℝ) ↦ g • ((0 : ℝ) : OnePoint ℝ)) h1
    rw [pslS_smul_zero, one_smul] at h0; exact OnePoint.coe_ne_infty (0 : ℝ) h0.symm
  have hnot_hyp : ¬ IsHyperbolic (geodesicReflectionComp g₂ g₁) := fun hh ↦ by
    have hpos := (translationLength_pos_iff_isHyperbolic _).mpr hh
    have hle := translationLength_le_dist_smul pslS UpperHalfPlane.I
    rw [pslS_smul_I, dist_self] at hle; rw [hcomp] at hpos; linarith
  exact ⟨g₁, g₂, areOrthogonal_one_rotation_pi_div_four, hne,
    by rw [hcomp, sq, pslS_mul_self], hnot_hyp,
    translationLength_eq_zero_of_not_isHyperbolic hnot_hyp⟩

/-- Concrete positive and negative witnesses for `IsAngleBisectorAt` at `P = I`. -/
theorem exists_isAngleBisectorAt_and_not :
    ∃ (P Q₁ Q₂ : ℍ) (c₁ c₂ : PSL(2, ℝ)),
      P ≠ Q₁ ∧ P ≠ Q₂ ∧ IsAngleBisectorAt c₁ P Q₁ Q₂ ∧ ¬ IsAngleBisectorAt c₂ P Q₁ Q₂ := by
  let r₁ : PSL(2, ℝ) := ↑(rotation (-(π / 4))); let r₂ : PSL(2, ℝ) := ↑(rotation (π / 4))
  let P : ℍ := UpperHalfPlane.I; let Q₁ : ℍ := geodesicLine r₁ 1; let Q₂ : ℍ := geodesicLine r₂ 1
  have hr₁0 : geodesicLine r₁ 0 = P := by
    rw [geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I]
  have hr₂0 : geodesicLine r₂ 0 = P := by
    rw [geodesicLine_zero, UpperHalfPlane.pslMk_smul, rotation_smul_I]
  have hbet₁ : geodesicBetween P Q₁ = r₁ := by
    rw [← hr₁0, geodesicBetween_geodesicLine_of_lt r₁ zero_lt_one, dilation_zero,
      QuotientGroup.mk_one, mul_one]
  have hbet₂ : geodesicBetween P Q₂ = r₂ := by
    rw [← hr₂0, geodesicBetween_geodesicLine_of_lt r₂ zero_lt_one, dilation_zero,
      QuotientGroup.mk_one, mul_one]
  have hbis : IsAngleBisectorAt (1 : PSL(2, ℝ)) P Q₁ Q₂ :=
    ⟨⟨0, by rw [geodesicLine_zero, one_smul]⟩, fun t ↦ by
      rw [hbet₁, hbet₂, geodesicLine_reflection]; congr 1; simp [r₁, r₂, pslConjJ_rotation]⟩
  have hnbis : ¬ IsAngleBisectorAt r₂ P Q₁ Q₂ := fun h ↦ by
    have h1 := h.symm.2 1
    rw [hbet₁, hbet₂, (geodesicReflection_apply_eq_self_iff r₂ _).mpr ⟨1, rfl⟩] at h1
    have h0 := congrArg (fun g : PSL(2, ℝ) ↦ g • ((0 : ℝ) : OnePoint ℝ))
      (show r₂ = r₁ by rw [← hbet₁, ← hbet₂]; exact congrArg (geodesicBetween P) h1)
    have hrot : ∀ ψ : ℝ, Real.cos ψ ≠ 0 →
        (↑(rotation ψ) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) = ((Real.tan ψ : ℝ) : OnePoint ℝ) :=
      fun ψ hcos ↦ by
        rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
        simp [Matrix.SpecialLinearGroup.coe_rotation, hcos, Real.tan_eq_sin_div_cos]
    have hcos_pos : Real.cos (π / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
    rw [hrot _ hcos_pos, hrot _ (by rwa [Real.cos_neg]), OnePoint.coe_eq_coe, Real.tan_neg,
      Real.tan_pi_div_four] at h0
    norm_num at h0
  exact ⟨P, Q₁, Q₂, 1, r₂,
    by rw [← hr₁0]; exact (geodesicLine_injective r₁).ne zero_ne_one,
    by rw [← hr₂0]; exact (geodesicLine_injective r₂).ne zero_ne_one, hbis, hnbis⟩

end Witnesses

end TauCeti.UpperHalfPlane
