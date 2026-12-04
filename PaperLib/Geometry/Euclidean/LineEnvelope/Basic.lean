module

public import PaperLib.Geometry.Convex.PlanarSupport
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Affine Line Families, Smooth Circle Lifting, Envelopes, and Creative Families

Foundational definitions and analytic toolkit for envelopes of smooth one-parameter families of
affine lines in the Euclidean plane $\mathbb{R}^2 = \mathrm{EuclideanSpace}\,\mathbb{R}\,
(\mathrm{Fin}\,2)$, formalized under standard Lean axioms:

- **Affine lines and Gauss maps**: `PaperLib.EuclideanGeometry.affineLine` parametrizes the
  affine line $L(\theta, a) = \{X \in \mathbb{R}^2 \mid \langle X, e(\theta) \rangle = a\}$
  using the radial unit frame `ConvexBody.planarUnitVec` from
  `PaperLib.Geometry.Convex.PlanarSupport`. Given a direction angle function
  $\theta \colon \mathbb{R} \to \mathbb{R}$, the Gauss map
  `PaperLib.EuclideanGeometry.lineGaussMap` (with sphere-valued lift
  `PaperLib.EuclideanGeometry.lineGaussMapSphere`) is $t \mapsto e(\theta(t))$, and
  regularity/singularity of a unit normal map $\nu \colon \mathbb{R} \to \mathbb{R}^2$ is given by
  `PaperLib.EuclideanGeometry.IsRegularGaussPoint`,
  `PaperLib.EuclideanGeometry.IsSingularGaussPoint`, and
  `PaperLib.EuclideanGeometry.IsNonSingularGaussMap`.
- **Smooth $S^1$-lifting**: every $C^n$ ($1 \le n \le \infty$) unit vector map
  $\nu \colon \mathbb{R} \to \mathbb{R}^2$ admits a global $C^n$ angle lift $\theta$ with
  $e(\theta(t)) = \nu(t)$ (`PaperLib.EuclideanGeometry.exists_contDiff_planarUnitVec_eq_enat`,
  `PaperLib.EuclideanGeometry.exists_contDiff_planarUnitVec_eq`), unique up to an additive constant
  $2\pi k$ ($k \in \mathbb{Z}$)
  (`PaperLib.EuclideanGeometry.exists_int_mul_two_pi_add_of_planarUnitVec_eq`), so $\theta'$ is
  uniquely determined (`PaperLib.EuclideanGeometry.deriv_eq_of_planarUnitVec_eq`).
- **Envelopes, smooth planar frontals, and creative families**:
  `PaperLib.EuclideanGeometry.IsLineFamilyEnvelope`,
  `PaperLib.EuclideanGeometry.IsFrontalWithGauss`, and
  `PaperLib.EuclideanGeometry.IsFrontalCurve` are related by explicit equivalence
  (`PaperLib.EuclideanGeometry.isFrontalCurve_iff_exists_lineFamilyEnvelope`). A family
  $(\theta, a)$ is creative (`PaperLib.EuclideanGeometry.IsCreativeLineFamily`) when
  $a'(t) = b(t)\theta'(t)$ for some smooth creator $b$
  (`PaperLib.EuclideanGeometry.IsLineFamilyCreator`), in which case the envelope parametrization
  `PaperLib.EuclideanGeometry.envelopeParam` yields an envelope
  (`PaperLib.EuclideanGeometry.isLineFamilyEnvelope_envelopeParam`).
- **Basic witnesses**: positive unit-circle and negative parallel-translating-line witnesses.

## Main definitions

* `PaperLib.EuclideanGeometry.affineLine`: normalized affine line $L(\theta, a)$ in $\mathbb{R}^2$.
* `PaperLib.EuclideanGeometry.lineGaussMap`, `PaperLib.EuclideanGeometry.lineGaussMapSphere`:
  Gauss map $t \mapsto e(\theta(t))$ in $\mathbb{R}^2$ and in $S^1 \subset \mathbb{R}^2$.
* `PaperLib.EuclideanGeometry.IsRegularGaussPoint`,
  `PaperLib.EuclideanGeometry.IsSingularGaussPoint`,
  `PaperLib.EuclideanGeometry.IsNonSingularGaussMap`: regularity predicates for planar Gauss maps.
* `PaperLib.EuclideanGeometry.IsLineFamilyEnvelope`,
  `PaperLib.EuclideanGeometry.IsFrontalWithGauss`, `PaperLib.EuclideanGeometry.IsFrontalCurve`:
  envelopes of affine line families and smooth planar frontal curves.
* `PaperLib.EuclideanGeometry.IsLineFamilyCreator`,
  `PaperLib.EuclideanGeometry.IsCreativeLineFamily`, `PaperLib.EuclideanGeometry.envelopeParam`:
  creators, creative affine line families, and the canonical envelope parametrization.

## Main results

* `PaperLib.EuclideanGeometry.mem_affineLine_iff`,
  `PaperLib.EuclideanGeometry.mem_affineLine_iff_coords`,
  `PaperLib.EuclideanGeometry.affineLine_eq_of_normalize`,
  `PaperLib.EuclideanGeometry.nonempty_affineLine`,
  `PaperLib.EuclideanGeometry.not_subsingleton_affineLine`,
  `PaperLib.EuclideanGeometry.convex_affineLine`,
  `PaperLib.EuclideanGeometry.isClosed_affineLine`,
  `PaperLib.EuclideanGeometry.eq_inner_planarUnitVec_smul_add_planarTangentVec`,
  `PaperLib.EuclideanGeometry.mem_affineLine_iff_exists_eq`.
* `PaperLib.EuclideanGeometry.hasDerivAt_lineGaussMap`,
  `PaperLib.EuclideanGeometry.deriv_lineGaussMap`,
  `PaperLib.EuclideanGeometry.contDiff_lineGaussMap`,
  `PaperLib.EuclideanGeometry.isRegularGaussPoint_lineGaussMap_iff`,
  `PaperLib.EuclideanGeometry.isSingularGaussPoint_lineGaussMap_iff`,
  `PaperLib.EuclideanGeometry.isNonSingularGaussMap_lineGaussMap_iff`.
* `PaperLib.EuclideanGeometry.exists_contDiff_planarUnitVec_eq_enat`,
  `PaperLib.EuclideanGeometry.exists_contDiff_planarUnitVec_eq`,
  `PaperLib.EuclideanGeometry.exists_int_mul_two_pi_add_of_planarUnitVec_eq`,
  `PaperLib.EuclideanGeometry.deriv_eq_of_planarUnitVec_eq`.
* `PaperLib.EuclideanGeometry.isFrontalCurve_iff_exists_lineFamilyEnvelope`.
* `PaperLib.EuclideanGeometry.contDiff_envelopeParam`,
  `PaperLib.EuclideanGeometry.hasDerivAt_envelopeParam`,
  `PaperLib.EuclideanGeometry.inner_deriv_envelopeParam_lineGaussMap`,
  `PaperLib.EuclideanGeometry.isLineFamilyEnvelope_envelopeParam`,
  `PaperLib.EuclideanGeometry.isLineFamilyEnvelope_envelopeParam_iff`.
* `PaperLib.EuclideanGeometry.isCreativeLineFamily_id_one`,
  `PaperLib.EuclideanGeometry.isLineFamilyEnvelope_id_one_unitCircle`,
  `PaperLib.EuclideanGeometry.not_isCreativeLineFamily_zero_id`,
  `PaperLib.EuclideanGeometry.isNonSingularGaussMap_lineGaussMap_id`,
  `PaperLib.EuclideanGeometry.isSingularGaussPoint_lineGaussMap_zero`,
  `PaperLib.EuclideanGeometry.isFrontalCurve_unitCircle`.

## References

* V. I. Arnold, *Singularities of Caustics and Wave Fronts*, Springer Netherlands, 1990,
  `doi:10.1007/978-94-011-3330-2`.
* J. W. Bruce and P. J. Giblin, *Curves and Singularities*, Cambridge University Press, 1992,
  `doi:10.1017/cbo9781139172615`.
* T. Fukunaga and M. Takahashi, *Existence and uniqueness for Legendre curves*, Journal of
  Geometry 104 (2013), 297–307, `doi:10.1007/s00022-013-0162-6`.
* S. Honda and M. Takahashi, *Framed curves in the Euclidean space*, Advances in Geometry 16
  (2016), 265–276, `doi:10.1515/advgeom-2015-0035`.
* G. Ishikawa, *Singularities of frontals*, Advanced Studies in Pure Mathematics, Mathematical
  Society of Japan, 2018, 55–106, `doi:10.2969/aspm/07810055`.
* R. Schneider, *Convex Bodies: The Brunn-Minkowski Theory*, Cambridge University Press, 2014,
  `doi:10.1017/cbo9781139003858`.
-/

public section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace PaperLib.EuclideanGeometry

/-! ### Private planar-coordinate helpers -/

private lemma inner_finTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_finTwo]
  ring

private lemma exists_planarUnitVec_of_norm_eq_one {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) : ∃ θ : ℝ, ConvexBody.planarUnitVec θ = v := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    rw [← norm_sq_finTwo, hv, one_pow]
  set z : ℂ := ⟨v 0, v 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change √(v 0 ^ 2 + v 1 ^ 2) = 1
    rw [hsq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hznorm
    norm_num at hznorm
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · change ConvexBody.planarUnitVec z.arg 0 = v 0
    rw [ConvexBody.planarUnitVec_zero_coord, Complex.cos_arg hz_ne, hznorm, div_one]
  · change ConvexBody.planarUnitVec z.arg 1 = v 1
    rw [ConvexBody.planarUnitVec_one_coord, Complex.sin_arg, hznorm, div_one]

/-! ### 1. Affine straight lines in the Euclidean plane -/

/-- The affine straight line in $\mathbb{R}^2$ with unit normal `ConvexBody.planarUnitVec θ` and
offset `a`: $\{X \in \mathbb{R}^2 \mid \langle X, e(\theta) \rangle = a\}$. -/
noncomputable def affineLine (θ a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {X | ⟪X, ConvexBody.planarUnitVec θ⟫_ℝ = a}

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.affineLine`. -/
theorem affineLine_def (θ a : ℝ) :
    affineLine θ a = {X | ⟪X, ConvexBody.planarUnitVec θ⟫_ℝ = a} := by rfl

/-- Membership criterion for `PaperLib.EuclideanGeometry.affineLine`. -/
@[simp, grind =]
theorem mem_affineLine_iff (θ a : ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ affineLine θ a ↔ ⟪X, ConvexBody.planarUnitVec θ⟫_ℝ = a := Iff.rfl

/-- Coordinate form of membership in `PaperLib.EuclideanGeometry.affineLine`. -/
theorem mem_affineLine_iff_coords (θ a : ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ affineLine θ a ↔ X 0 * Real.cos θ + X 1 * Real.sin θ = a := by
  rw [mem_affineLine_iff, inner_finTwo, ConvexBody.planarUnitVec_zero_coord,
    ConvexBody.planarUnitVec_one_coord]

/-- Any affine line $\{X \mid \langle X, v \rangle = c\}$ defined by a nonzero normal `v ≠ 0`
equals `affineLine θ (c / ‖v‖)` for an angle `θ` satisfying `planarUnitVec θ = ‖v‖⁻¹ • v`. -/
theorem affineLine_eq_of_normalize {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (c : ℝ) :
    ∃ θ : ℝ, ConvexBody.planarUnitVec θ = ‖v‖⁻¹ • v ∧
      {X : EuclideanSpace ℝ (Fin 2) | ⟪X, v⟫_ℝ = c} = affineLine θ (c / ‖v‖) := by
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨θ, hθ⟩ := exists_planarUnitVec_of_norm_eq_one hunit
  refine ⟨θ, hθ, ?_⟩
  ext X
  rw [mem_ofPred_eq, mem_affineLine_iff, hθ, real_inner_smul_right, div_eq_inv_mul]
  constructor
  · intro hX
    rw [hX]
  · intro hX
    exact mul_left_cancel₀ (inv_ne_zero hnorm_pos.ne') hX

/-- Every affine line `affineLine θ a` is nonempty. -/
theorem nonempty_affineLine (θ a : ℝ) : (affineLine θ a).Nonempty := by
  refine ⟨a • ConvexBody.planarUnitVec θ, ?_⟩
  rw [mem_affineLine_iff, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec,
    sub_self, Real.cos_zero, mul_one]

/-- Every affine line `affineLine θ a` contains at least two distinct points. -/
theorem not_subsingleton_affineLine (θ a : ℝ) : ¬ (affineLine θ a).Subsingleton := by
  intro hsub
  have hp : a • ConvexBody.planarUnitVec θ ∈ affineLine θ a := by
    rw [mem_affineLine_iff, real_inner_smul_left, ConvexBody.inner_planarUnitVec_planarUnitVec,
      sub_self, Real.cos_zero, mul_one]
  have hq : a • ConvexBody.planarUnitVec θ + ConvexBody.planarTangentVec θ ∈ affineLine θ a := by
    rw [mem_affineLine_iff, inner_add_left, real_inner_smul_left,
      ConvexBody.inner_planarUnitVec_planarUnitVec, sub_self, Real.cos_zero, mul_one,
      ConvexBody.inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero, add_zero]
  have heq := hsub hp hq
  have hzero : ConvexBody.planarTangentVec θ = 0 :=
    (add_left_cancel (show a • ConvexBody.planarUnitVec θ + 0 =
      a • ConvexBody.planarUnitVec θ + ConvexBody.planarTangentVec θ by
      rw [add_zero]; exact heq)).symm
  have hnorm := ConvexBody.norm_planarTangentVec θ
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Every affine line `affineLine θ a` is convex. -/
theorem convex_affineLine (θ a : ℝ) : Convex ℝ (affineLine θ a) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  rw [mem_affineLine_iff] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy]
  calc c₁ * a + c₂ * a = (c₁ + c₂) * a := by ring
    _ = a := by rw [hsum, one_mul]

/-- Every affine line `affineLine θ a` is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_affineLine (θ a : ℝ) : IsClosed (affineLine θ a) := by
  rw [affineLine_def]
  exact isClosed_eq (continuous_id.inner continuous_const) continuous_const

/-- Periodicity of `affineLine`: `affineLine (θ + 2 * π) a = affineLine θ a`. -/
@[simp, grind =]
theorem affineLine_add_two_pi (θ a : ℝ) :
    affineLine (θ + 2 * Real.pi) a = affineLine θ a := by
  ext X
  rw [mem_affineLine_iff, ConvexBody.planarUnitVec_add_two_pi, mem_affineLine_iff]

/-- Orthonormal frame expansion of any vector `X` in $\mathbb{R}^2$ along
`(ConvexBody.planarUnitVec θ, ConvexBody.planarTangentVec θ)`. -/
theorem eq_inner_planarUnitVec_smul_add_planarTangentVec (θ : ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) :
    X = ⟪X, ConvexBody.planarUnitVec θ⟫_ℝ • ConvexBody.planarUnitVec θ +
      ⟪X, ConvexBody.planarTangentVec θ⟫_ℝ • ConvexBody.planarTangentVec θ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i
  fin_cases i
  · change X 0 = (⟪X, ConvexBody.planarUnitVec θ⟫_ℝ • ConvexBody.planarUnitVec θ +
      ⟪X, ConvexBody.planarTangentVec θ⟫_ℝ • ConvexBody.planarTangentVec θ) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_finTwo,
      ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord,
      ConvexBody.planarTangentVec_zero_coord, ConvexBody.planarTangentVec_one_coord]
    linear_combination -X 0 * hcs
  · change X 1 = (⟪X, ConvexBody.planarUnitVec θ⟫_ℝ • ConvexBody.planarUnitVec θ +
      ⟪X, ConvexBody.planarTangentVec θ⟫_ℝ • ConvexBody.planarTangentVec θ) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_finTwo,
      ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarUnitVec_one_coord,
      ConvexBody.planarTangentVec_zero_coord, ConvexBody.planarTangentVec_one_coord]
    linear_combination -X 1 * hcs

/-- Parametric description of points on `affineLine θ a`. -/
theorem mem_affineLine_iff_exists_eq (θ a : ℝ) (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ affineLine θ a ↔
      ∃ s : ℝ, X = a • ConvexBody.planarUnitVec θ + s • ConvexBody.planarTangentVec θ := by
  constructor
  · intro hX
    refine ⟨⟪X, ConvexBody.planarTangentVec θ⟫_ℝ, ?_⟩
    rw [mem_affineLine_iff] at hX
    conv_lhs => rw [eq_inner_planarUnitVec_smul_add_planarTangentVec θ X, hX]
  · rintro ⟨s, rfl⟩
    rw [mem_affineLine_iff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ConvexBody.inner_planarUnitVec_planarUnitVec, ConvexBody.inner_planarTangentVec_planarUnitVec,
      sub_self, Real.cos_zero, Real.sin_zero]
    ring

/-! ### 2. Gauss map and regularity -/

/-- The Gauss map $t \mapsto e(\theta(t)) \in \mathbb{R}^2$ associated to a direction angle
function $\theta \colon \mathbb{R} \to \mathbb{R}$. -/
noncomputable def lineGaussMap (θ : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ConvexBody.planarUnitVec (θ t)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.lineGaussMap`. -/
theorem lineGaussMap_def (θ : ℝ → ℝ) :
    lineGaussMap θ = fun t ↦ ConvexBody.planarUnitVec (θ t) := by rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.lineGaussMap`. -/
@[simp, grind =]
theorem lineGaussMap_apply (θ : ℝ → ℝ) (t : ℝ) :
    lineGaussMap θ t = ConvexBody.planarUnitVec (θ t) := by rfl

/-- Every value of `PaperLib.EuclideanGeometry.lineGaussMap` has Euclidean norm `1`. -/
@[grind =]
theorem norm_lineGaussMap (θ : ℝ → ℝ) (t : ℝ) : ‖lineGaussMap θ t‖ = 1 := by
  rw [lineGaussMap_apply, ConvexBody.norm_planarUnitVec]

/-- The sphere-valued Gauss map $t \mapsto e(\theta(t)) \in S^1 \subset \mathbb{R}^2$. -/
noncomputable def lineGaussMapSphere (θ : ℝ → ℝ) (t : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨lineGaussMap θ t, mem_sphere_zero_iff_norm.mpr (norm_lineGaussMap θ t)⟩

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.lineGaussMapSphere`. -/
theorem lineGaussMapSphere_def (θ : ℝ → ℝ) (t : ℝ) :
    lineGaussMapSphere θ t =
      ⟨lineGaussMap θ t, mem_sphere_zero_iff_norm.mpr (norm_lineGaussMap θ t)⟩ := by rfl

/-- Coercion of `PaperLib.EuclideanGeometry.lineGaussMapSphere` to $\mathbb{R}^2$. -/
@[simp, grind =]
theorem coe_lineGaussMapSphere (θ : ℝ → ℝ) (t : ℝ) :
    (lineGaussMapSphere θ t : EuclideanSpace ℝ (Fin 2)) = lineGaussMap θ t := by rfl

/-- Derivative of `lineGaussMap θ` given a derivative of `θ`:
$\frac{d}{dt} e(\theta(t)) = \theta'(t) \, e'(\theta(t))$. -/
theorem hasDerivAt_lineGaussMap {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (lineGaussMap θ) (θ' • ConvexBody.planarTangentVec (θ t)) t :=
  (ConvexBody.hasDerivAt_planarUnitVec (θ t)).scomp t hθ

/-- Derivative formula for `lineGaussMap θ` when `θ` is differentiable at `t`. -/
theorem deriv_lineGaussMap {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t) :
    deriv (lineGaussMap θ) t = deriv θ t • ConvexBody.planarTangentVec (θ t) :=
  (hasDerivAt_lineGaussMap hθ.hasDerivAt).deriv

/-- When `θ` is differentiable at `t`, `(lineGaussMap θ)'(t) = 0` iff `θ'(t) = 0`. -/
theorem deriv_lineGaussMap_eq_zero_iff {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t) :
    deriv (lineGaussMap θ) t = 0 ↔ deriv θ t = 0 := by
  rw [deriv_lineGaussMap hθ, smul_eq_zero]
  have hne : ConvexBody.planarTangentVec (θ t) ≠ 0 := by
    intro h0
    have hn := ConvexBody.norm_planarTangentVec (θ t)
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact or_iff_left hne

/-- When `θ` is differentiable at `t`, `(lineGaussMap θ)'(t) ≠ 0` iff `θ'(t) ≠ 0`. -/
theorem deriv_lineGaussMap_ne_zero_iff {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t) :
    deriv (lineGaussMap θ) t ≠ 0 ↔ deriv θ t ≠ 0 :=
  not_congr (deriv_lineGaussMap_eq_zero_iff hθ)

/-- The radial unit frame `ConvexBody.planarUnitVec` is $C^n$ for every
$n \in \mathbb{N}^\infty_\omega$. -/
theorem contDiff_planarUnitVec (n : WithTop ℕ∞) :
    ContDiff ℝ n ConvexBody.planarUnitVec := by
  rw [contDiff_piLp, Fin.forall_fin_two]
  exact ⟨by simpa only [ConvexBody.planarUnitVec_zero_coord] using Real.contDiff_cos,
    by simpa only [ConvexBody.planarUnitVec_one_coord] using Real.contDiff_sin⟩

/-- The tangent unit frame `ConvexBody.planarTangentVec` is $C^n$ for every
$n \in \mathbb{N}^\infty_\omega$. -/
theorem contDiff_planarTangentVec (n : WithTop ℕ∞) :
    ContDiff ℝ n ConvexBody.planarTangentVec := by
  rw [contDiff_piLp, Fin.forall_fin_two]
  exact ⟨by simpa only [ConvexBody.planarTangentVec_zero_coord] using Real.contDiff_sin.neg,
    by simpa only [ConvexBody.planarTangentVec_one_coord] using Real.contDiff_cos⟩

/-- If `θ` is $C^n$, then `lineGaussMap θ` is $C^n$. -/
theorem contDiff_lineGaussMap {n : WithTop ℕ∞} {θ : ℝ → ℝ} (hθ : ContDiff ℝ n θ) :
    ContDiff ℝ n (lineGaussMap θ) :=
  (contDiff_planarUnitVec n).comp hθ

/-- If `θ` is $C^n$ at `t`, then `lineGaussMap θ` is $C^n$ at `t`. -/
theorem contDiffAt_lineGaussMap {n : WithTop ℕ∞} {θ : ℝ → ℝ} {t : ℝ}
    (hθ : ContDiffAt ℝ n θ t) : ContDiffAt ℝ n (lineGaussMap θ) t :=
  (contDiff_planarUnitVec n).contDiffAt.comp t hθ

/-- A point `t : ℝ` is a regular point of a Gauss map `ν : ℝ → ℝ²` when `deriv ν t ≠ 0`. -/
def IsRegularGaussPoint (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  deriv ν t ≠ 0

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsRegularGaussPoint`. -/
theorem isRegularGaussPoint_def (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    IsRegularGaussPoint ν t ↔ deriv ν t ≠ 0 := Iff.rfl

/-- A point `t : ℝ` is a singular point of a Gauss map `ν : ℝ → ℝ²` when `deriv ν t = 0`. -/
def IsSingularGaussPoint (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  deriv ν t = 0

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsSingularGaussPoint`. -/
theorem isSingularGaussPoint_def (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    IsSingularGaussPoint ν t ↔ deriv ν t = 0 := Iff.rfl

/-- A Gauss map `ν : ℝ → ℝ²` is non-singular when every point `t : ℝ` is a regular point of
`ν`. -/
def IsNonSingularGaussMap (ν : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t, IsRegularGaussPoint ν t

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsNonSingularGaussMap`. -/
theorem isNonSingularGaussMap_def (ν : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsNonSingularGaussMap ν ↔ ∀ t, IsRegularGaussPoint ν t := Iff.rfl

/-- When `θ` is differentiable at `t`, `t` is a regular point of `lineGaussMap θ` iff
`deriv θ t ≠ 0`. -/
theorem isRegularGaussPoint_lineGaussMap_iff {θ : ℝ → ℝ} {t : ℝ}
    (hθ : DifferentiableAt ℝ θ t) :
    IsRegularGaussPoint (lineGaussMap θ) t ↔ deriv θ t ≠ 0 := by
  rw [isRegularGaussPoint_def, deriv_lineGaussMap_ne_zero_iff hθ]

/-- When `θ` is differentiable at `t`, `t` is a singular point of `lineGaussMap θ` iff
`deriv θ t = 0`. -/
theorem isSingularGaussPoint_lineGaussMap_iff {θ : ℝ → ℝ} {t : ℝ}
    (hθ : DifferentiableAt ℝ θ t) :
    IsSingularGaussPoint (lineGaussMap θ) t ↔ deriv θ t = 0 := by
  rw [isSingularGaussPoint_def, deriv_lineGaussMap_eq_zero_iff hθ]

/-- A point `t : ℝ` is a regular point of `ν` if and only if it is not a singular point of
`ν`. -/
theorem isRegularGaussPoint_iff_not_isSingularGaussPoint
    (ν : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    IsRegularGaussPoint ν t ↔ ¬ IsSingularGaussPoint ν t := Iff.rfl

/-- When `θ` is differentiable on `ℝ`, `lineGaussMap θ` is non-singular iff `deriv θ t ≠ 0`
for every `t : ℝ`. -/
theorem isNonSingularGaussMap_lineGaussMap_iff {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) :
    IsNonSingularGaussMap (lineGaussMap θ) ↔ ∀ t, deriv θ t ≠ 0 := by
  simp only [isNonSingularGaussMap_def]
  exact forall_congr' fun t ↦ isRegularGaussPoint_lineGaussMap_iff (hθ t)

/-! ### 3. Smooth $S^1$-lifting theorem -/

/-- Every $C^n$ ($1 \le n \le \infty$) unit vector map $\nu \colon \mathbb{R} \to \mathbb{R}^2$
admits a global $C^n$ angle lift $\theta \colon \mathbb{R} \to \mathbb{R}$ satisfying
`ConvexBody.planarUnitVec (θ t) = ν t` for every `t`. -/
theorem exists_contDiff_planarUnitVec_eq_enat {n : ℕ∞} (hn : 1 ≤ n)
    {ν : ℝ → EuclideanSpace ℝ (Fin 2)} (hν : ContDiff ℝ n ν) (hunit : ∀ t, ‖ν t‖ = 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ n θ ∧ ∀ t, ConvexBody.planarUnitVec (θ t) = ν t := by
  let x : ℝ → ℝ := fun t ↦ ν t 0
  let y : ℝ → ℝ := fun t ↦ ν t 1
  have hxy_cd : ContDiff ℝ n x ∧ ContDiff ℝ n y := by
    have hpi := (contDiff_piLp (p := (2 : ENNReal))).mp hν
    exact ⟨hpi 0, hpi 1⟩
  have hx1 : ContDiff ℝ 1 x := hxy_cd.1.of_le (by exact_mod_cast hn)
  have hy1 : ContDiff ℝ 1 y := hxy_cd.2.of_le (by exact_mod_cast hn)
  have hx_diff : Differentiable ℝ x := hx1.differentiable one_ne_zero
  have hy_diff : Differentiable ℝ y := hy1.differentiable one_ne_zero
  have hdx_cont : Continuous (deriv x) := hx1.continuous_deriv le_rfl
  have hdy_cont : Continuous (deriv y) := hy1.continuous_deriv le_rfl
  let angVel : ℝ → ℝ := fun t ↦ x t * deriv y t - y t * deriv x t
  have hangVel_cont : Continuous angVel :=
    (hx1.continuous.mul hdy_cont).sub (hy1.continuous.mul hdx_cont)
  obtain ⟨θ₀, hθ₀⟩ := exists_planarUnitVec_of_norm_eq_one (hunit 0)
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, angVel s
  have hθ_hasDeriv : ∀ t, HasDerivAt θ (angVel t) t := by
    intro t
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hangVel_cont.intervalIntegrable 0 t)
      (hangVel_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hangVel_cont.continuousAt
    exact hint.const_add θ₀
  have hθ_diff : Differentiable ℝ θ := fun t ↦ (hθ_hasDeriv t).differentiableAt
  have hderiv_θ : deriv θ = angVel := funext fun t ↦ (hθ_hasDeriv t).deriv
  have hsq : ∀ t, x t ^ 2 + y t ^ 2 = 1 := fun t ↦ by
    have ht := hunit t
    rw [← norm_sq_finTwo (ν t), ht, one_pow]
  have horth : ∀ t, x t * deriv x t + y t * deriv y t = 0 := fun t ↦ by
    have hconst : (fun s ↦ x s ^ 2 + y s ^ 2) = fun _ ↦ (1 : ℝ) := funext hsq
    have hd : HasDerivAt (fun s ↦ x s ^ 2 + y s ^ 2)
        (2 * x t * deriv x t + 2 * y t * deriv y t) t := by
      have hxsq := (hx_diff t).hasDerivAt.pow 2
      have hysq := (hy_diff t).hasDerivAt.pow 2
      convert hxsq.add hysq using 1
      ring
    rw [hconst] at hd
    have h0 := hd.unique (hasDerivAt_const t (1 : ℝ))
    linarith
  let u : ℝ → ℝ := fun t ↦ x t * Real.cos (θ t) + y t * Real.sin (θ t)
  have hu_deriv : ∀ t, HasDerivAt u 0 t := fun t ↦ by
    have hdx_eq : deriv x t + y t * angVel t = 0 := by
      dsimp [angVel]; linear_combination -deriv x t * hsq t + x t * horth t
    have hdy_eq : deriv y t - x t * angVel t = 0 := by
      dsimp [angVel]; linear_combination -deriv y t * hsq t + y t * horth t
    have hc := (Real.hasDerivAt_cos (θ t)).comp t (hθ_hasDeriv t)
    have hs := (Real.hasDerivAt_sin (θ t)).comp t (hθ_hasDeriv t)
    have hu' : HasDerivAt u
        ((deriv x t * Real.cos (θ t) + x t * (-Real.sin (θ t) * angVel t)) +
          (deriv y t * Real.sin (θ t) + y t * (Real.cos (θ t) * angVel t))) t :=
      ((hx_diff t).hasDerivAt.mul hc).add ((hy_diff t).hasDerivAt.mul hs)
    convert hu' using 1
    calc (0 : ℝ) = (deriv x t + y t * angVel t) * Real.cos (θ t) +
          (deriv y t - x t * angVel t) * Real.sin (θ t) := by rw [hdx_eq, hdy_eq]; ring
      _ = deriv x t * Real.cos (θ t) + x t * (-Real.sin (θ t) * angVel t) +
          (deriv y t * Real.sin (θ t) + y t * (Real.cos (θ t) * angVel t)) := by ring
  have hu_const : ∀ t, u t = u 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hu_deriv s).differentiableAt)
      (fun s ↦ (hu_deriv s).deriv) t 0
  have hθ0_val : θ 0 = θ₀ := by simp [θ]
  have hu0 : u 0 = 1 := by
    have hcos0 : Real.cos (θ 0) = x 0 := by
      rw [hθ0_val, ← ConvexBody.planarUnitVec_zero_coord, hθ₀]
    have hsin0 : Real.sin (θ 0) = y 0 := by
      rw [hθ0_val, ← ConvexBody.planarUnitVec_one_coord, hθ₀]
    simp only [u, hcos0, hsin0]
    linarith [hsq 0]
  have hlift : ∀ t, ConvexBody.planarUnitVec (θ t) = ν t := fun t ↦ by
    have hut : x t * Real.cos (θ t) + y t * Real.sin (θ t) = 1 := by
      simpa only [u, hu0] using hu_const t
    have hdiffsq : (Real.cos (θ t) - x t) ^ 2 + (Real.sin (θ t) - y t) ^ 2 = 0 := by
      calc (Real.cos (θ t) - x t) ^ 2 + (Real.sin (θ t) - y t) ^ 2
          = (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) + (x t ^ 2 + y t ^ 2) -
            2 * (x t * Real.cos (θ t) + y t * Real.sin (θ t)) := by ring
        _ = 1 + 1 - 2 * 1 := by rw [Real.cos_sq_add_sin_sq, hsq t, hut]
        _ = 0 := by ring
    have hcos_eq : Real.cos (θ t) = x t := by
      nlinarith [sq_nonneg (Real.cos (θ t) - x t), sq_nonneg (Real.sin (θ t) - y t)]
    have hsin_eq : Real.sin (θ t) = y t := by
      nlinarith [sq_nonneg (Real.cos (θ t) - x t), sq_nonneg (Real.sin (θ t) - y t)]
    ext i
    fin_cases i
    · change ConvexBody.planarUnitVec (θ t) 0 = ν t 0
      rw [ConvexBody.planarUnitVec_zero_coord]
      exact hcos_eq
    · change ConvexBody.planarUnitVec (θ t) 1 = ν t 1
      rw [ConvexBody.planarUnitVec_one_coord]
      exact hsin_eq
  refine ⟨θ, ?_, hlift⟩
  cases n with
  | top =>
    have hdx_inf : ContDiff ℝ ∞ (deriv x) := (contDiff_infty_iff_deriv.mp hxy_cd.1).2
    have hdy_inf : ContDiff ℝ ∞ (deriv y) := (contDiff_infty_iff_deriv.mp hxy_cd.2).2
    exact contDiff_infty_iff_deriv.mpr ⟨hθ_diff, by
      rw [hderiv_θ]; exact (hxy_cd.1.mul hdy_inf).sub (hxy_cd.2.mul hdx_inf)⟩
  | coe m =>
    rcases m with _ | k
    · exact absurd hn (by decide)
    · have hk_eq : ((↑(k + 1) : ℕ∞) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by norm_cast
      have hdx_k : ContDiff ℝ k (deriv x) := (hxy_cd.1.of_le (le_of_eq hk_eq)).deriv'
      have hdy_k : ContDiff ℝ k (deriv y) := (hxy_cd.2.of_le (le_of_eq hk_eq)).deriv'
      rw [hk_eq, contDiff_succ_iff_deriv]
      refine ⟨hθ_diff, fun h ↦ absurd h (by simp), ?_⟩
      rw [hderiv_θ]
      exact ((hxy_cd.1.of_le (by exact_mod_cast Nat.le_succ k)).mul hdy_k).sub
        ((hxy_cd.2.of_le (by exact_mod_cast Nat.le_succ k)).mul hdx_k)

/-- Every $C^\infty$ unit vector map $\nu \colon \mathbb{R} \to \mathbb{R}^2$ admits a global
$C^\infty$ angle lift $\theta \colon \mathbb{R} \to \mathbb{R}$ satisfying
`ConvexBody.planarUnitVec (θ t) = ν t` for every `t`. -/
theorem exists_contDiff_planarUnitVec_eq {ν : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ t, ‖ν t‖ = 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ t, ConvexBody.planarUnitVec (θ t) = ν t :=
  exists_contDiff_planarUnitVec_eq_enat (n := (⊤ : ℕ∞)) le_top hν hunit

/-- Two continuous angle functions `θ₁` and `θ₂` with identical unit radial vector
`ConvexBody.planarUnitVec (θ₁ t) = ConvexBody.planarUnitVec (θ₂ t)` differ by a global integer
multiple of $2\pi$. -/
theorem exists_int_mul_two_pi_add_of_planarUnitVec_eq {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : Continuous θ₁) (h₂ : Continuous θ₂)
    (heq : ∀ t, ConvexBody.planarUnitVec (θ₁ t) = ConvexBody.planarUnitVec (θ₂ t)) :
    ∃ k : ℤ, ∀ t, θ₁ t = θ₂ t + 2 * Real.pi * k := by
  let d : ℝ → ℝ := fun t ↦ (θ₁ t - θ₂ t) / (2 * Real.pi)
  have hd_cont : Continuous d := (h₁.sub h₂).div_const (2 * Real.pi)
  have hd_int : ∀ t, ∃ k : ℤ, d t = k := fun t ↦ by
    have hcos : Real.cos (θ₁ t) = Real.cos (θ₂ t) := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (heq t)
      simpa only [ConvexBody.planarUnitVec_zero_coord] using h0
    have hsin : Real.sin (θ₁ t) = Real.sin (θ₂ t) := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (heq t)
      simpa only [ConvexBody.planarUnitVec_one_coord] using h1
    have hcos_sub : Real.cos (θ₁ t - θ₂ t) = 1 := by
      rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos_sub
    exact ⟨k, by dsimp [d]; rw [← hk, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩
  obtain ⟨k, hk0⟩ := hd_int 0
  let S : Set ℝ := d ⁻¹' {(k : ℝ)}
  have hS_eq : S = d ⁻¹' Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
    ext t
    simp only [S, mem_preimage, mem_singleton_iff, mem_Ioo]
    refine ⟨fun hdt ↦ by rw [hdt]; constructor <;> linarith, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    obtain ⟨m, hm⟩ := hd_int t
    rw [hm] at hlo hhi ⊢
    have hkm : k = m := by
      have hlt1 : (k : ℤ) - 1 < m := by exact_mod_cast (show (k : ℝ) - 1 < m by linarith)
      have hlt2 : m < (k : ℤ) + 1 := by exact_mod_cast (show (m : ℝ) < k + 1 by linarith)
      omega
    rw [hkm]
  have hS_clopen : IsClopen S :=
    ⟨isClosed_singleton.preimage hd_cont, hS_eq ▸ isOpen_Ioo.preimage hd_cont⟩
  have hS_univ : S = univ := (isClopen_iff.mp hS_clopen).resolve_left fun h0 ↦ by
    have hmem : (0 : ℝ) ∈ S := hk0
    rwa [h0] at hmem
  refine ⟨k, fun t ↦ ?_⟩
  have ht : t ∈ S := hS_univ ▸ mem_univ t
  have hdt : (θ₁ t - θ₂ t) / (2 * Real.pi) = k := ht
  have hsub : θ₁ t - θ₂ t = (k : ℝ) * (2 * Real.pi) := (div_eq_iff Real.two_pi_pos.ne').mp hdt
  linarith

/-- Two continuous angle functions `θ₁` and `θ₂` with identical unit radial vector have identical
derivatives everywhere. -/
theorem deriv_eq_of_planarUnitVec_eq {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : Continuous θ₁) (h₂ : Continuous θ₂)
    (heq : ∀ t, ConvexBody.planarUnitVec (θ₁ t) = ConvexBody.planarUnitVec (θ₂ t)) :
    deriv θ₁ = deriv θ₂ := by
  obtain ⟨k, hk⟩ := exists_int_mul_two_pi_add_of_planarUnitVec_eq h₁ h₂ heq
  have hfun : θ₁ = fun t ↦ θ₂ t + 2 * Real.pi * k := funext hk
  rw [hfun]
  exact deriv_add_const' (2 * Real.pi * k)

/-! ### 4. Envelopes, smooth planar frontal curves, and creative families -/

/-- A $C^\infty$ curve $f \colon \mathbb{R} \to \mathbb{R}^2$ is an envelope of the affine line
family $\{L(\theta(t), a(t))\}_{t \in \mathbb{R}}$ if $\langle f'(t), e(\theta(t)) \rangle = 0$
and $f(t) \in L(\theta(t), a(t))$ for all $t \in \mathbb{R}$. -/
def IsLineFamilyEnvelope (θ a : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ t, ⟪deriv f t, lineGaussMap θ t⟫_ℝ = 0 ∧ f t ∈ affineLine (θ t) (a t)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsLineFamilyEnvelope`. -/
theorem isLineFamilyEnvelope_def (θ a : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsLineFamilyEnvelope θ a f ↔
      ContDiff ℝ ∞ f ∧ ∀ t, ⟪deriv f t, lineGaussMap θ t⟫_ℝ = 0 ∧
        f t ∈ affineLine (θ t) (a t) := Iff.rfl

/-- An envelope curve is $C^\infty$. -/
theorem IsLineFamilyEnvelope.contDiff {θ a : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IsLineFamilyEnvelope θ a f) : ContDiff ℝ ∞ f := hf.1

/-- An envelope curve is orthogonal to `lineGaussMap θ t` at every parameter `t`. -/
theorem IsLineFamilyEnvelope.inner_deriv_lineGaussMap {θ a : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : IsLineFamilyEnvelope θ a f) (t : ℝ) :
    ⟪deriv f t, lineGaussMap θ t⟫_ℝ = 0 := (hf.2 t).1

/-- An envelope curve lies in `affineLine (θ t) (a t)` at every parameter `t`. -/
theorem IsLineFamilyEnvelope.mem_affineLine {θ a : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IsLineFamilyEnvelope θ a f) (t : ℝ) :
    f t ∈ affineLine (θ t) (a t) := (hf.2 t).2

/-- Projection of an envelope curve onto `lineGaussMap θ t` equals `a t`. -/
theorem IsLineFamilyEnvelope.inner_lineGaussMap {θ a : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : IsLineFamilyEnvelope θ a f) (t : ℝ) :
    ⟪f t, lineGaussMap θ t⟫_ℝ = a t := by
  rw [lineGaussMap_apply, ← mem_affineLine_iff]
  exact hf.mem_affineLine t

/-- A $C^\infty$ curve $f \colon \mathbb{R} \to \mathbb{R}^2$ together with a $C^\infty$ unit
vector field $\nu \colon \mathbb{R} \to \mathbb{R}^2$ is a planar frontal with Gauss map $\nu$
when $\langle f'(t), \nu(t) \rangle = 0$ for all $t \in \mathbb{R}$. -/
def IsFrontalWithGauss (f ν : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ ν ∧ (∀ t, ‖ν t‖ = 1) ∧ ∀ t, ⟪deriv f t, ν t⟫_ℝ = 0

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsFrontalWithGauss`. -/
theorem isFrontalWithGauss_def (f ν : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsFrontalWithGauss f ν ↔
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ ν ∧ (∀ t, ‖ν t‖ = 1) ∧
        ∀ t, ⟪deriv f t, ν t⟫_ℝ = 0 := Iff.rfl

/-- A frontal curve is $C^\infty$. -/
theorem IsFrontalWithGauss.contDiff_front {f ν : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IsFrontalWithGauss f ν) : ContDiff ℝ ∞ f := hf.1

/-- The Gauss map of a frontal is $C^\infty$. -/
theorem IsFrontalWithGauss.contDiff_gauss {f ν : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IsFrontalWithGauss f ν) : ContDiff ℝ ∞ ν := hf.2.1

/-- The Gauss map of a frontal takes values on the unit circle. -/
theorem IsFrontalWithGauss.norm_gauss {f ν : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IsFrontalWithGauss f ν) (t : ℝ) : ‖ν t‖ = 1 := hf.2.2.1 t

/-- The velocity of a frontal is orthogonal to its Gauss map everywhere. -/
theorem IsFrontalWithGauss.inner_deriv_gauss {f ν : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IsFrontalWithGauss f ν) (t : ℝ) : ⟪deriv f t, ν t⟫_ℝ = 0 := hf.2.2.2 t

/-- A curve $f \colon \mathbb{R} \to \mathbb{R}^2$ is a smooth planar frontal curve if it admits a
smooth Gauss map `ν` satisfying `IsFrontalWithGauss f ν`. -/
def IsFrontalCurve (f : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ ν, IsFrontalWithGauss f ν

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsFrontalCurve`. -/
theorem isFrontalCurve_def (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsFrontalCurve f ↔ ∃ ν, IsFrontalWithGauss f ν := Iff.rfl

/-- A frontal curve with a specified Gauss map `ν` satisfies `IsFrontalCurve`. -/
theorem IsFrontalWithGauss.isFrontalCurve {f ν : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IsFrontalWithGauss f ν) : IsFrontalCurve f := ⟨ν, hf⟩

/-- An envelope of a smooth-angle affine line family is a planar frontal with Gauss map
`lineGaussMap θ`. -/
theorem IsLineFamilyEnvelope.isFrontalWithGauss {θ a : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ContDiff ℝ ∞ θ) (hf : IsLineFamilyEnvelope θ a f) :
    IsFrontalWithGauss f (lineGaussMap θ) :=
  ⟨hf.1, contDiff_lineGaussMap hθ, norm_lineGaussMap θ, fun t ↦ (hf.2 t).1⟩

/-- An envelope of a smooth-angle affine line family is a smooth planar frontal curve. -/
theorem IsLineFamilyEnvelope.isFrontalCurve {θ a : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ContDiff ℝ ∞ θ) (hf : IsLineFamilyEnvelope θ a f) :
    IsFrontalCurve f :=
  ⟨lineGaussMap θ, hf.isFrontalWithGauss hθ⟩

/-- Every planar frontal `f` with smooth unit Gauss map `ν` is an envelope of a smooth affine line
family `(θ, a)` whose Gauss map equals `ν`. -/
theorem IsFrontalWithGauss.exists_lineFamilyEnvelope {f ν : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IsFrontalWithGauss f ν) :
    ∃ θ a : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ a ∧
      (∀ t, lineGaussMap θ t = ν t) ∧ IsLineFamilyEnvelope θ a f := by
  rcases hf with ⟨hf_cd, hν_cd, hν_unit, hν_orth⟩
  obtain ⟨θ, hθ_cd, hθ_eq⟩ := exists_contDiff_planarUnitVec_eq hν_cd hν_unit
  let a : ℝ → ℝ := fun t ↦ ⟪f t, ν t⟫_ℝ
  have ha_cd : ContDiff ℝ ∞ a := hf_cd.inner ℝ hν_cd
  refine ⟨θ, a, hθ_cd, ha_cd, hθ_eq, hf_cd, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [lineGaussMap_apply, hθ_eq t]
    exact hν_orth t
  · rw [mem_affineLine_iff, hθ_eq t]

/-- A curve $f \colon \mathbb{R} \to \mathbb{R}^2$ is a smooth planar frontal curve if and only if
it is an envelope of some smooth affine line family $(\theta, a)$. -/
theorem isFrontalCurve_iff_exists_lineFamilyEnvelope (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsFrontalCurve f ↔
      ∃ θ a : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ a ∧ IsLineFamilyEnvelope θ a f := by
  constructor
  · rintro ⟨ν, hν⟩
    obtain ⟨θ, a, hθ, ha, _, henv⟩ := hν.exists_lineFamilyEnvelope
    exact ⟨θ, a, hθ, ha, henv⟩
  · rintro ⟨θ, a, hθ, _, henv⟩
    exact henv.isFrontalCurve hθ

/-- A $C^\infty$ function $b \colon \mathbb{R} \to \mathbb{R}$ is a creator for the affine line
family $(\theta, a)$ if $a'(t) = b(t) \theta'(t)$ for all $t \in \mathbb{R}$. -/
def IsLineFamilyCreator (θ a b : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ b ∧ ∀ t, deriv a t = b t * deriv θ t

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsLineFamilyCreator`. -/
theorem isLineFamilyCreator_def (θ a b : ℝ → ℝ) :
    IsLineFamilyCreator θ a b ↔ ContDiff ℝ ∞ b ∧ ∀ t, deriv a t = b t * deriv θ t := Iff.rfl

/-- A creator function `b` is $C^\infty$. -/
theorem IsLineFamilyCreator.contDiff {θ a b : ℝ → ℝ} (hb : IsLineFamilyCreator θ a b) :
    ContDiff ℝ ∞ b := hb.1

/-- The creator equation `deriv a t = b t * deriv θ t`. -/
theorem IsLineFamilyCreator.deriv_eq {θ a b : ℝ → ℝ} (hb : IsLineFamilyCreator θ a b) (t : ℝ) :
    deriv a t = b t * deriv θ t := hb.2 t

/-- An affine line family $(\theta, a)$ is creative if there exists a $C^\infty$ creator
$b \colon \mathbb{R} \to \mathbb{R}$ satisfying $a'(t) = b(t)\theta'(t)$. -/
def IsCreativeLineFamily (θ a : ℝ → ℝ) : Prop :=
  ∃ b, IsLineFamilyCreator θ a b

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsCreativeLineFamily`. -/
theorem isCreativeLineFamily_def (θ a : ℝ → ℝ) :
    IsCreativeLineFamily θ a ↔ ∃ b, IsLineFamilyCreator θ a b := Iff.rfl

/-- A line family admitting a creator `b` is creative. -/
theorem IsLineFamilyCreator.isCreativeLineFamily {θ a b : ℝ → ℝ}
    (hb : IsLineFamilyCreator θ a b) : IsCreativeLineFamily θ a := ⟨b, hb⟩

/-- The canonical envelope parametrization associated to `(θ, a, b)`:
$\gamma(t) = a(t) e(\theta(t)) + b(t) e'(\theta(t))$. -/
noncomputable def envelopeParam (θ a b : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a t • ConvexBody.planarUnitVec (θ t) + b t • ConvexBody.planarTangentVec (θ t)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.envelopeParam`. -/
theorem envelopeParam_def (θ a b : ℝ → ℝ) :
    envelopeParam θ a b = fun t ↦
      a t • ConvexBody.planarUnitVec (θ t) + b t • ConvexBody.planarTangentVec (θ t) := by rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.envelopeParam`. -/
@[simp, grind =]
theorem envelopeParam_apply (θ a b : ℝ → ℝ) (t : ℝ) :
    envelopeParam θ a b t =
      a t • ConvexBody.planarUnitVec (θ t) + b t • ConvexBody.planarTangentVec (θ t) := by rfl

/-- First coordinate of `PaperLib.EuclideanGeometry.envelopeParam`. -/
theorem envelopeParam_apply_zero (θ a b : ℝ → ℝ) (t : ℝ) :
    envelopeParam θ a b t 0 = a t * Real.cos (θ t) - b t * Real.sin (θ t) := by
  rw [envelopeParam_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarTangentVec_zero_coord]
  ring

/-- Second coordinate of `PaperLib.EuclideanGeometry.envelopeParam`. -/
theorem envelopeParam_apply_one (θ a b : ℝ → ℝ) (t : ℝ) :
    envelopeParam θ a b t 1 = a t * Real.sin (θ t) + b t * Real.cos (θ t) := by
  rw [envelopeParam_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ConvexBody.planarUnitVec_one_coord, ConvexBody.planarTangentVec_one_coord]

/-- Radial projection of `envelopeParam θ a b t` onto `planarUnitVec (θ t)` recovers `a t`. -/
theorem inner_envelopeParam_planarUnitVec (θ a b : ℝ → ℝ) (t : ℝ) :
    ⟪envelopeParam θ a b t, ConvexBody.planarUnitVec (θ t)⟫_ℝ = a t := by
  rw [envelopeParam_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    ConvexBody.inner_planarUnitVec_planarUnitVec, ConvexBody.inner_planarTangentVec_planarUnitVec,
    sub_self, Real.cos_zero, Real.sin_zero]
  ring

/-- Tangential projection of `envelopeParam θ a b t` onto `planarTangentVec (θ t)` recovers
`b t`. -/
theorem inner_envelopeParam_planarTangentVec (θ a b : ℝ → ℝ) (t : ℝ) :
    ⟪envelopeParam θ a b t, ConvexBody.planarTangentVec (θ t)⟫_ℝ = b t := by
  rw [envelopeParam_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    ConvexBody.inner_planarUnitVec_planarTangentVec,
    ConvexBody.inner_planarTangentVec_planarTangentVec, sub_self, Real.cos_zero]
  ring

/-- If `θ`, `a`, and `b` are $C^n$, then `envelopeParam θ a b` is $C^n$. -/
theorem contDiff_envelopeParam {n : WithTop ℕ∞} {θ a b : ℝ → ℝ}
    (hθ : ContDiff ℝ n θ) (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n (envelopeParam θ a b) :=
  (ha.smul ((contDiff_planarUnitVec n).comp hθ)).add
    (hb.smul ((contDiff_planarTangentVec n).comp hθ))

/-- Derivative formula for `envelopeParam θ a b` given derivatives of `θ`, `a`, and `b` at `t`:
$\frac{d}{dt}\gamma(t) = (a'(t) - b(t)\theta'(t)) e(\theta(t)) +
(b'(t) + a(t)\theta'(t)) e'(\theta(t))$. -/
theorem hasDerivAt_envelopeParam {θ a b : ℝ → ℝ} {θ' a' b' t : ℝ}
    (hθ : HasDerivAt θ θ' t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (envelopeParam θ a b)
      ((a' - b t * θ') • ConvexBody.planarUnitVec (θ t) +
        (b' + a t * θ') • ConvexBody.planarTangentVec (θ t)) t := by
  have he : HasDerivAt (fun s ↦ ConvexBody.planarUnitVec (θ s))
      (θ' • ConvexBody.planarTangentVec (θ t)) t :=
    (ConvexBody.hasDerivAt_planarUnitVec (θ t)).scomp t hθ
  have he' : HasDerivAt (fun s ↦ ConvexBody.planarTangentVec (θ s))
      (θ' • (-ConvexBody.planarUnitVec (θ t))) t :=
    (ConvexBody.hasDerivAt_planarTangentVec (θ t)).scomp t hθ
  have h1 := ha.smul he
  have h2 := hb.smul he'
  rw [show envelopeParam θ a b = (a • fun s ↦ ConvexBody.planarUnitVec (θ s)) +
      b • fun s ↦ ConvexBody.planarTangentVec (θ s) from
    funext fun s ↦ envelopeParam_apply θ a b s]
  convert h1.add h2 using 1
  rw [sub_smul, add_smul, smul_neg, smul_neg, smul_smul, smul_smul]
  module

/-- Every point `envelopeParam θ a b t` lies on `affineLine (θ t) (a t)`. -/
theorem envelopeParam_mem_affineLine (θ a b : ℝ → ℝ) (t : ℝ) :
    envelopeParam θ a b t ∈ affineLine (θ t) (a t) := by
  rw [mem_affineLine_iff, inner_envelopeParam_planarUnitVec]

/-- When `θ`, `a`, and `b` are differentiable at `t`, the normal component of the velocity of
`envelopeParam θ a b` is `deriv a t - b t * deriv θ t`. -/
theorem inner_deriv_envelopeParam_lineGaussMap {θ a b : ℝ → ℝ} {t : ℝ}
    (hθ : DifferentiableAt ℝ θ t) (ha : DifferentiableAt ℝ a t)
    (hb : DifferentiableAt ℝ b t) :
    ⟪deriv (envelopeParam θ a b) t, lineGaussMap θ t⟫_ℝ = deriv a t - b t * deriv θ t := by
  rw [(hasDerivAt_envelopeParam hθ.hasDerivAt ha.hasDerivAt hb.hasDerivAt).deriv,
    lineGaussMap_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    ConvexBody.inner_planarUnitVec_planarUnitVec, ConvexBody.inner_planarTangentVec_planarUnitVec,
    sub_self, Real.cos_zero, Real.sin_zero]
  ring

/-- If `θ` and `a` are $C^\infty$ and `b` is a creator for `(θ, a)`, then `envelopeParam θ a b`
is an envelope of `(θ, a)`. -/
theorem isLineFamilyEnvelope_envelopeParam {θ a b : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) (hb : IsLineFamilyCreator θ a b) :
    IsLineFamilyEnvelope θ a (envelopeParam θ a b) := by
  refine ⟨contDiff_envelopeParam hθ ha hb.1, fun t ↦ ⟨?_, envelopeParam_mem_affineLine θ a b t⟩⟩
  rw [inner_deriv_envelopeParam_lineGaussMap
    (hθ.differentiable (by simp) t)
    (ha.differentiable (by simp) t)
    (hb.1.differentiable (by simp) t), hb.2 t, sub_self]

/-- When `θ`, `a`, and `b` are $C^\infty$, `envelopeParam θ a b` is an envelope of `(θ, a)`
if and only if `b` is a creator for `(θ, a)`. -/
theorem isLineFamilyEnvelope_envelopeParam_iff {θ a b : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    IsLineFamilyEnvelope θ a (envelopeParam θ a b) ↔ IsLineFamilyCreator θ a b := by
  refine ⟨fun henv ↦ ⟨hb, fun t ↦ ?_⟩, isLineFamilyEnvelope_envelopeParam hθ ha⟩
  have horth := henv.inner_deriv_lineGaussMap t
  rw [inner_deriv_envelopeParam_lineGaussMap
    (hθ.differentiable (by simp) t)
    (ha.differentiable (by simp) t)
    (hb.differentiable (by simp) t), sub_eq_zero] at horth
  exact horth

/-! ### 5. Basic non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: the tangent line family of the unit circle ($\theta = \mathrm{id}$,
$a \equiv 1$) is creative (with creator $b \equiv 0$). -/
theorem isCreativeLineFamily_id_one : IsCreativeLineFamily id (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ 0, contDiff_const, fun t ↦ ?_⟩
  simp

/-- Non-vacuity witness: the unit circle `ConvexBody.planarUnitVec` is an envelope of the affine
line family $(\mathrm{id}, 1)$. -/
theorem isLineFamilyEnvelope_id_one_unitCircle :
    IsLineFamilyEnvelope id (fun _ ↦ 1) ConvexBody.planarUnitVec := by
  refine ⟨contDiff_planarUnitVec ∞, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [(ConvexBody.hasDerivAt_planarUnitVec t).deriv, lineGaussMap_apply, id_eq,
      real_inner_comm, ConvexBody.inner_planarUnitVec_planarTangentVec]
  · rw [mem_affineLine_iff, id_eq, ConvexBody.inner_planarUnitVec_planarUnitVec,
      sub_self, Real.cos_zero]

/-- Sharpness witness: the parallel translating line family ($\theta \equiv 0$, $a = \mathrm{id}$)
is not creative. -/
theorem not_isCreativeLineFamily_zero_id : ¬ IsCreativeLineFamily (fun _ ↦ 0) id := by
  rintro ⟨b, _, hb⟩
  have h0 := hb 0
  simp at h0

/-- Non-vacuity witness: the identity angle map produces a non-singular Gauss map. -/
theorem isNonSingularGaussMap_lineGaussMap_id :
    IsNonSingularGaussMap (lineGaussMap id) := by
  rw [isNonSingularGaussMap_lineGaussMap_iff differentiable_id]
  intro t
  simp

/-- Sharpness witness: every point is a singular point of the constant Gauss map
`lineGaussMap (fun _ ↦ 0)`. -/
theorem isSingularGaussPoint_lineGaussMap_zero (t : ℝ) :
    IsSingularGaussPoint (lineGaussMap (fun _ ↦ 0)) t := by
  rw [isSingularGaussPoint_lineGaussMap_iff (differentiableAt_const 0)]
  simp

/-- Non-vacuity witness: the unit circle `ConvexBody.planarUnitVec` is a smooth planar frontal
curve. -/
theorem isFrontalCurve_unitCircle : IsFrontalCurve ConvexBody.planarUnitVec :=
  isLineFamilyEnvelope_id_one_unitCircle.isFrontalCurve contDiff_id

end PaperLib.EuclideanGeometry
