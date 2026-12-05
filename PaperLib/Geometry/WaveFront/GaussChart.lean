module

public import PaperLib.Geometry.WaveFront.Defs

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Spherical Gauss-Map Charts and Singularity Bridge (`WaveFront.GaussChart`)

Bridges smooth unit normal maps $\nu : U \to S^2 \subset \mathbb{R}^3$ to planar map singularities
on $\mathbb{R}^2$ via canonical positively oriented tangent-plane projections
$\pi_{\nu(p)} : \mathbb{R}^3 \to \mathbb{R}^2$:

1. **Orthonormal tangent frame & chart**: `WaveFront.unitNormalBasisVec1`,
   `WaveFront.unitNormalBasisVec2`, `WaveFront.sphereTangentProj`, `WaveFront.gaussChart`.
2. **Exact Jacobian identity**: `WaveFront.planarJacDet_gaussChart_eq_mul_gaussIdentifier`
   showing $\det d(\pi_{\nu(p)} \circ \nu)(q) = \langle \nu(q), \nu(p) \rangle \Lambda(q)$, so
   $\Lambda = \det(\nu_u, \nu_v, \nu)$ is canonically a singularity identifier
   (`WaveFront.isPlanarIdentifierAt_gaussIdentifier`).
3. **Spherical $\mathcal{A}$-equivalence & two-sided criterion independence**:
   `WaveFront.IsGaussFoldAt`, `WaveFront.IsGaussCuspAt`, `WaveFront.IsGaussSwallowtailAt`,
   `WaveFront.IsGaussLipsAt`, `WaveFront.IsGaussBeaksAt`, IFT smooth division
   `WaveFront.exists_mul_of_eq_zero_on_levelSet`, null-field decomposition
   `WaveFront.IsPlanarNullFieldAt.exists_decomp_of_fderiv_ne_zero`, and two-sided
   identifier/null-field independence for all five Whitney–Rieger–Saji criteria
   (`satisfiesPlanarCuspCriterionAt_iff_of_identifier_null`,
   `satisfiesPlanarSwallowtailCriterionAt_iff_of_identifier_null`,
   `satisfiesPlanarBeaksCriterionAt_iff_of_identifier_null`, and spherical counterparts).

## Main declarations

* `WaveFront.gaussChart`, `WaveFront.planarJacDet_gaussChart_eq_mul_gaussIdentifier`,
  `WaveFront.isPlanarIdentifierAt_gaussIdentifier`, `WaveFront.fderiv_gaussChart_eq_zero_iff`.
* `WaveFront.IsGaussFoldAt`, `WaveFront.IsGaussCuspAt`, `WaveFront.IsGaussSwallowtailAt`,
  `WaveFront.IsGaussLipsAt`, `WaveFront.IsGaussBeaksAt`.
* `WaveFront.exists_mul_of_eq_zero_on_levelSet`,
  `WaveFront.satisfiesPlanarCuspCriterionAt_iff_of_identifier_null`,
  `WaveFront.satisfiesPlanarSwallowtailCriterionAt_iff_of_identifier_null`,
  `WaveFront.satisfiesPlanarBeaksCriterionAt_iff_of_identifier_null`.
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- First tangent unit vector `e₁` extending any unit vector `n` (`‖n‖ = 1`) to a right-handed
orthonormal frame `(e₁, e₂, n)` of `ℝ³`. -/
def unitNormalBasisVec1 (n : ℝ³) : ℝ³ :=
  let a : ℝ³ := if |n 0| ≤ (1 : ℝ) / 2 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  let w : ℝ³ := cross3 a n
  ‖w‖⁻¹ • w

/-- Second tangent unit vector `e₂ = n × e₁` completing `(e₁, e₂, n)` to a positively oriented
orthonormal frame of `ℝ³`. -/
def unitNormalBasisVec2 (n : ℝ³) : ℝ³ :=
  cross3 n (unitNormalBasisVec1 n)

/-- Orthogonal projection `π_n : ℝ³ → ℝ²` onto `nᗮ` in the positively oriented orthonormal frame
`(e₁, e₂, n)`. Near `n`, `π_n|_{S²}` is a local positively oriented coordinate chart on `S²`. -/
def sphereTangentProj (n : ℝ³) : ℝ³ →L[ℝ] ℝ² :=
  (innerSL ℝ (unitNormalBasisVec1 n)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
  (innerSL ℝ (unitNormalBasisVec2 n)).smulRight (EuclideanSpace.single 1 (1 : ℝ))

/-- Local planar chart representation `π_{ν(p)} ∘ ν : ℝ² → ℝ²` of a unit normal map
`ν : ℝ² → S² ⊂ ℝ³` centered at `p`. -/
def gaussChart (ν : ℝ² → ℝ³) (p : ℝ²) (q : ℝ²) : ℝ² :=
  sphereTangentProj (ν p) (ν q)

/-- Definitional unfolding of `WaveFront.gaussChart`. -/
theorem gaussChart_def (ν : ℝ² → ℝ³) (p q : ℝ²) :
    gaussChart ν p q = sphereTangentProj (ν p) (ν q) := rfl

/-- Orthonormality and right-handed orientation of `(e₁, e₂, n)` for any unit vector `n`. -/
theorem unitNormalBasis_orthonormal {n : ℝ³} (hn : ‖n‖ = 1) :
    ‖unitNormalBasisVec1 n‖ = 1 ∧ ‖unitNormalBasisVec2 n‖ = 1 ∧
    inner ℝ (unitNormalBasisVec1 n) n = 0 ∧
    inner ℝ (unitNormalBasisVec2 n) n = 0 ∧
    inner ℝ (unitNormalBasisVec1 n) (unitNormalBasisVec2 n) = 0 ∧
    cross3 (unitNormalBasisVec1 n) (unitNormalBasisVec2 n) = n := by
  let a : ℝ³ := if |n 0| ≤ (1 : ℝ) / 2 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  have ha_norm : ‖a‖ = 1 := by
    by_cases h0 : |n 0| ≤ (1 : ℝ) / 2
    · have ha : a = EuclideanSpace.single 0 (1 : ℝ) := ite_eq_left_iff.mpr fun h ↦ absurd h0 h
      rw [ha]; simp
    · have ha : a = EuclideanSpace.single 1 (1 : ℝ) := ite_eq_right_iff.mpr fun h ↦ absurd h h0
      rw [ha]; simp
  have han_lt : |inner ℝ a n| < 1 := by
    have hsum : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      have hsq : ‖n‖ ^ 2 = 1 := by rw [hn]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
    by_cases h0 : |n 0| ≤ (1 : ℝ) / 2
    · have ha : a = EuclideanSpace.single 0 (1 : ℝ) := ite_eq_left_iff.mpr fun h ↦ absurd h0 h
      rw [ha, EuclideanSpace.inner_single_left]; simp; linarith
    · have ha : a = EuclideanSpace.single 1 (1 : ℝ) := ite_eq_right_iff.mpr fun h ↦ absurd h h0
      rw [ha, EuclideanSpace.inner_single_left]; simp
      push Not at h0
      have h0sq : (1 : ℝ) / 4 < n 0 ^ 2 := by
        have h1 := sq_lt_sq' (by linarith [abs_nonneg (n 0)]) h0
        simpa [sq_abs] using by linarith [sq_abs (n 0)]
      have h1sq : n 1 ^ 2 < 1 := by nlinarith [sq_nonneg (n 2)]
      nlinarith [sq_abs (n 1), abs_nonneg (n 1)]
  have hw_ne : cross3 a n ≠ 0 := by
    intro hw0
    have hsq := norm_cross3_sq a n
    rw [hw0, norm_zero, zero_pow two_ne_zero, ha_norm, hn, one_pow, mul_one] at hsq
    have h1 : |inner ℝ a n| ^ 2 = 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (inner ℝ a n)]
  have he1_norm : ‖unitNormalBasisVec1 n‖ = 1 := by
    change ‖‖cross3 a n‖⁻¹ • cross3 a n‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have he1_orth : inner ℝ (unitNormalBasisVec1 n) n = 0 := by
    change inner ℝ (‖cross3 a n‖⁻¹ • cross3 a n) n = 0
    rw [real_inner_smul_left, inner_cross3_right_self, mul_zero]
  have he2_norm : ‖unitNormalBasisVec2 n‖ = 1 := by
    rw [unitNormalBasisVec2, norm_cross3_of_inner_eq_zero (by rw [real_inner_comm]; exact he1_orth),
      hn, he1_norm, mul_one]
  have he2_orth : inner ℝ (unitNormalBasisVec2 n) n = 0 := by
    rw [unitNormalBasisVec2, inner_cross3_left_self]
  have he12_orth : inner ℝ (unitNormalBasisVec1 n) (unitNormalBasisVec2 n) = 0 := by
    rw [unitNormalBasisVec2, real_inner_comm, inner_cross3_right_self]
  have hcross : cross3 (unitNormalBasisVec1 n) (unitNormalBasisVec2 n) = n := by
    rw [unitNormalBasisVec2, cross3_cross3_right, real_inner_self_eq_norm_sq, he1_norm, one_pow,
      one_smul, he1_orth, zero_smul, sub_zero]
  exact ⟨he1_norm, he2_norm, he1_orth, he2_orth, he12_orth, hcross⟩

/-- First coordinate of `sphereTangentProj n v`. -/
@[simp] theorem sphereTangentProj_apply_zero (n v : ℝ³) :
    sphereTangentProj n v 0 = inner ℝ (unitNormalBasisVec1 n) v := by
  simp [sphereTangentProj]

/-- Second coordinate of `sphereTangentProj n v`. -/
@[simp] theorem sphereTangentProj_apply_one (n v : ℝ³) :
    sphereTangentProj n v 1 = inner ℝ (unitNormalBasisVec2 n) v := by
  simp [sphereTangentProj]

/-- Fréchet derivative of `gaussChart ν p`. -/
theorem fderiv_gaussChart {ν : ℝ² → ℝ³} {p q : ℝ²} (hν : DifferentiableAt ℝ ν q) :
    fderiv ℝ (gaussChart ν p) q = (sphereTangentProj (ν p)).comp (fderiv ℝ ν q) := by
  change fderiv ℝ ((sphereTangentProj (ν p)) ∘ ν) q = _
  exact ((sphereTangentProj (ν p)).hasFDerivAt.comp q hν.hasFDerivAt).fderiv

/-- Smoothness of `gaussChart ν p` inherited from smoothness of `ν`. -/
theorem ContDiffAt.gaussChart {ν : ℝ² → ℝ³} {p q : ℝ²} {m : WithTop ℕ∞}
    (hν : ContDiffAt ℝ m ν q) : ContDiffAt ℝ m (gaussChart ν p) q :=
  (sphereTangentProj (ν p)).contDiff.contDiffAt.comp q hν

/-- Orthogonal decomposition of any vector in `ℝ³` in the orthonormal frame
`(unitNormalBasisVec1 n, unitNormalBasisVec2 n, n)`. -/
theorem eq_orthonormal_decomp_unitNormal {n : ℝ³} (hn : ‖n‖ = 1) (v : ℝ³) :
    v = inner ℝ (unitNormalBasisVec1 n) v • unitNormalBasisVec1 n +
        inner ℝ (unitNormalBasisVec2 n) v • unitNormalBasisVec2 n +
        inner ℝ n v • n := by
  have hf := unitNormalBasis_orthonormal hn
  set e1 := unitNormalBasisVec1 n
  set e2 := unitNormalBasisVec2 n
  set d := v - (inner ℝ e1 v • e1 + inner ℝ e2 v • e2 + inner ℝ n v • n)
  have he12 : inner ℝ e1 e2 = 0 := hf.2.2.2.2.1
  have he21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm]; exact he12
  have he1n : inner ℝ e1 n = 0 := hf.2.2.1
  have he2n : inner ℝ e2 n = 0 := hf.2.2.2.1
  have hne1 : inner ℝ n e1 = 0 := by rw [real_inner_comm]; exact he1n
  have hne2 : inner ℝ n e2 = 0 := by rw [real_inner_comm]; exact he2n
  have hd1 : inner ℝ e1 d = 0 := by
    simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hf.1, one_pow, mul_one, he12, he1n, mul_zero, add_zero, sub_self]
  have hd2 : inner ℝ e2 d = 0 := by
    simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hf.2.1, one_pow, mul_one, he21, he2n, mul_zero, zero_add,
      add_zero, sub_self]
  have hd3 : inner ℝ n d = 0 := by
    simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one, hne1, hne2, mul_zero, zero_add, sub_self]
  have hd_cross : cross3 d n = 0 := by
    rw [← hf.2.2.2.2.2, cross3_cross3_right, real_inner_comm e2 d, hd2, zero_smul,
      real_inner_comm e1 d, hd1, zero_smul, sub_zero]
  have hsq := norm_cross3_sq d n
  rw [hd_cross, norm_zero, zero_pow two_ne_zero, hn, one_pow, mul_one,
    real_inner_comm n d, hd3, zero_pow two_ne_zero, sub_zero] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm))

/-- Differentiating `‖ν r‖ = 1` gives `inner ℝ (fderiv ℝ ν q w) (ν q) = 0`. -/
theorem inner_fderiv_unitNormal_eq_zero {ν : ℝ² → ℝ³} {U : Set ℝ²} {q : ℝ²}
    (hopen : IsOpen U) (hq : q ∈ U) (hνd : DifferentiableAt ℝ ν q)
    (hunit : ∀ r ∈ U, ‖ν r‖ = 1) (w : ℝ²) :
    inner ℝ (fderiv ℝ ν q w) (ν q) = 0 := by
  have hnorm_sq : (fun r : ℝ² ↦ inner ℝ (ν r) (ν r)) =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hq) fun r hr ↦ by
      change inner ℝ (ν r) (ν r) = 1
      rw [real_inner_self_eq_norm_sq, hunit r hr, one_pow]
  have h0 : fderiv ℝ (fun r : ℝ² ↦ inner ℝ (ν r) (ν r)) q w = 0 := by
    rw [hnorm_sq.fderiv_eq]; simp
  have h1 : fderiv ℝ (fun r : ℝ² ↦ inner ℝ (ν r) (ν r)) q w =
      inner ℝ (ν q) (fderiv ℝ ν q w) + inner ℝ (fderiv ℝ ν q w) (ν q) := by
    rw [(hνd.hasFDerivAt.inner ℝ hνd.hasFDerivAt).fderiv]; rfl
  rw [h1, real_inner_comm (fderiv ℝ ν q w) (ν q)] at h0
  linarith

/-- Key geometric identity: the planar Jacobian determinant of the spherical chart
`gaussChart ν p` at any `q ∈ U` equals `inner ℝ (ν q) (ν p) * gaussIdentifier ν q`. -/
theorem planarJacDet_gaussChart_eq_mul_gaussIdentifier {ν : ℝ² → ℝ³} {U : Set ℝ²} {p q : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hq : q ∈ U)
    (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1) :
    planarJacDet (gaussChart ν p) q = inner ℝ (ν q) (ν p) * gaussIdentifier ν q := by
  have hνd : DifferentiableAt ℝ ν q :=
    (hνc.differentiableOn (by simp) q hq).differentiableAt (hopen.mem_nhds hq)
  have hframe := unitNormalBasis_orthonormal (hunit p hp)
  have hfq := unitNormalBasis_orthonormal (hunit q hq)
  have hU : partialU (gaussChart ν p) q = sphereTangentProj (ν p) (partialU ν q) := by
    rw [partialU_def, fderiv_gaussChart hνd]; rfl
  have hV : partialV (gaussChart ν p) q = sphereTangentProj (ν p) (partialV ν q) := by
    rw [partialV_def, fderiv_gaussChart hνd]; rfl
  have hνu_orth : inner ℝ (partialU ν q) (ν q) = 0 :=
    inner_fderiv_unitNormal_eq_zero hopen hq hνd hunit (EuclideanSpace.single 0 1)
  have hνv_orth : inner ℝ (partialV ν q) (ν q) = 0 :=
    inner_fderiv_unitNormal_eq_zero hopen hq hνd hunit (EuclideanSpace.single 1 1)
  set e1 := unitNormalBasisVec1 (ν q)
  set e2 := unitNormalBasisVec2 (ν q)
  have hu_eq : partialU ν q = inner ℝ e1 (partialU ν q) • e1 + inner ℝ e2 (partialU ν q) • e2 := by
    have h := eq_orthonormal_decomp_unitNormal (hunit q hq) (partialU ν q)
    rwa [real_inner_comm (partialU ν q) (ν q), hνu_orth, zero_smul, add_zero] at h
  have hv_eq : partialV ν q = inner ℝ e1 (partialV ν q) • e1 + inner ℝ e2 (partialV ν q) • e2 := by
    have h := eq_orthonormal_decomp_unitNormal (hunit q hq) (partialV ν q)
    rwa [real_inner_comm (partialV ν q) (ν q), hνv_orth, zero_smul, add_zero] at h
  have hc : cross3 (partialU ν q) (partialV ν q) =
      (inner ℝ e1 (partialU ν q) * inner ℝ e2 (partialV ν q) -
        inner ℝ e2 (partialU ν q) * inner ℝ e1 (partialV ν q)) • ν q := by
    conv_lhs => rw [hu_eq, hv_eq]
    rw [cross3_add_left, cross3_add_right, cross3_add_right,
      cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero,
      cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right,
      cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero,
      zero_add, add_zero, cross3_anticomm e2 e1, hfq.2.2.2.2.2,
      smul_neg, smul_neg, smul_smul, smul_smul, ← sub_eq_add_neg, ← sub_smul]
  have hΛ : gaussIdentifier ν q =
      inner ℝ e1 (partialU ν q) * inner ℝ e2 (partialV ν q) -
        inner ℝ e2 (partialU ν q) * inner ℝ e1 (partialV ν q) := by
    rw [gaussIdentifier_def, tripleProduct3_eq_inner_cross3_left, hc, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hunit q hq, one_pow, mul_one]
  have hcross_col : cross3 (partialU ν q) (partialV ν q) = gaussIdentifier ν q • ν q := by
    rw [hc, hΛ]
  rw [planarJacDet_def, hU, hV, sphereTangentProj_apply_zero, sphereTangentProj_apply_one,
    sphereTangentProj_apply_zero, sphereTangentProj_apply_one]
  calc inner ℝ (unitNormalBasisVec1 (ν p)) (partialU ν q) *
        inner ℝ (unitNormalBasisVec2 (ν p)) (partialV ν q) -
      inner ℝ (unitNormalBasisVec2 (ν p)) (partialU ν q) *
        inner ℝ (unitNormalBasisVec1 (ν p)) (partialV ν q)
      = inner ℝ (cross3 (unitNormalBasisVec1 (ν p)) (unitNormalBasisVec2 (ν p)))
          (cross3 (partialU ν q) (partialV ν q)) := by
            rw [inner_cross3_cross3]; ring
    _ = inner ℝ (ν p) (gaussIdentifier ν q • ν q) := by rw [hframe.2.2.2.2.2, hcross_col]
    _ = inner ℝ (ν q) (ν p) * gaussIdentifier ν q := by
            rw [real_inner_smul_right, real_inner_comm (ν p), mul_comm]

/-- For a smooth unit normal map `ν : U → S² ⊂ ℝ³`, `gaussIdentifier ν` is a canonical
singularity identifier of `gaussChart ν p` at `p`. -/
theorem isPlanarIdentifierAt_gaussIdentifier {ν : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1) :
    IsPlanarIdentifierAt (gaussChart ν p) (gaussIdentifier ν) p := by
  have hν_at : ContDiffAt ℝ ∞ ν p := hνc.contDiffAt (hopen.mem_nhds hp)
  have hμ_at : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ inner ℝ (ν q) (ν p)) p :=
    hν_at.inner ℝ contDiffAt_const
  have hμp : inner ℝ (ν p) (ν p) = 1 := by rw [real_inner_self_eq_norm_sq, hunit p hp, one_pow]
  have hΛ_at : ContDiffAt ℝ ∞ (gaussIdentifier ν) p := by
    have hU : ContDiffAt ℝ ∞ (partialU ν) p := hν_at.partialU (m := ∞) (by simp)
    have hV : ContDiffAt ℝ ∞ (partialV ν) p := hν_at.partialV (m := ∞) (by simp)
    have hfun : gaussIdentifier ν = fun q ↦ inner ℝ (cross3 (partialU ν q) (partialV ν q)) (ν q) :=
      funext fun _ ↦ tripleProduct3_eq_inner_cross3_left _ _ _
    rw [hfun]
    exact (contDiff_cross3_prod.contDiffAt.comp p (hU.prodMk hV)).inner ℝ hν_at
  refine ⟨hΛ_at, fun q ↦ inner ℝ (ν q) (ν p), hμ_at, ?_, ?_⟩
  · change inner ℝ (ν p) (ν p) ≠ 0; rw [hμp]; exact one_ne_zero
  · exact Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq ↦
      planarJacDet_gaussChart_eq_mul_gaussIdentifier hopen hp hq hνc hunit

/-- For a smooth unit normal map `ν : U → S²` near `p`, `fderiv ℝ (gaussChart ν p) q w = 0` iff
`fderiv ℝ ν q w = 0` whenever `inner ℝ (ν q) (ν p) ≠ 0`. -/
theorem fderiv_gaussChart_eq_zero_iff {ν : ℝ² → ℝ³} {U : Set ℝ²} {p q : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hq : q ∈ U)
    (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hpos : inner ℝ (ν q) (ν p) ≠ 0) (w : ℝ²) :
    fderiv ℝ (gaussChart ν p) q w = 0 ↔ fderiv ℝ ν q w = 0 := by
  have hνd : DifferentiableAt ℝ ν q :=
    (hνc.differentiableOn (by simp) q hq).differentiableAt (hopen.mem_nhds hq)
  rw [fderiv_gaussChart hνd, ContinuousLinearMap.comp_apply]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  set v := fderiv ℝ ν q w
  have hv_orth_q : inner ℝ v (ν q) = 0 :=
    inner_fderiv_unitNormal_eq_zero hopen hq hνd hunit w
  have hv1 : inner ℝ (unitNormalBasisVec1 (ν p)) v = 0 := by
    have h := congrArg (fun z : ℝ² ↦ z 0) h0
    simpa [sphereTangentProj_apply_zero] using h
  have hv2 : inner ℝ (unitNormalBasisVec2 (ν p)) v = 0 := by
    have h := congrArg (fun z : ℝ² ↦ z 1) h0
    simpa [sphereTangentProj_apply_one] using h
  have hv_col : v = inner ℝ (ν p) v • ν p := by
    have h := eq_orthonormal_decomp_unitNormal (hunit p hp) v
    rwa [hv1, hv2, zero_smul, zero_smul, zero_add, zero_add] at h
  have hsc : inner ℝ (ν p) v = 0 := by
    have h := hv_orth_q
    rw [hv_col, real_inner_smul_left, real_inner_comm (ν q) (ν p)] at h
    exact (mul_eq_zero.mp h).resolve_right hpos
  rw [hv_col, hsc, zero_smul]

/-- Intrinsic spherical fold singularity predicate for a unit normal map `ν : ℝ² → S²`. -/
def IsGaussFoldAt (ν : ℝ² → ℝ³) (p : ℝ²) : Prop := IsPlanarFoldAt (gaussChart ν p) p

/-- Intrinsic spherical cusp singularity predicate for a unit normal map `ν : ℝ² → S²`. -/
def IsGaussCuspAt (ν : ℝ² → ℝ³) (p : ℝ²) : Prop := IsPlanarCuspAt (gaussChart ν p) p

/-- Intrinsic spherical swallowtail singularity predicate for a unit normal map `ν : ℝ² → S²`. -/
def IsGaussSwallowtailAt (ν : ℝ² → ℝ³) (p : ℝ²) : Prop := IsPlanarSwallowtailAt (gaussChart ν p) p

/-- Intrinsic spherical lips singularity predicate for a unit normal map `ν : ℝ² → S²`. -/
def IsGaussLipsAt (ν : ℝ² → ℝ³) (p : ℝ²) : Prop := IsPlanarLipsAt (gaussChart ν p) p

/-- Intrinsic spherical beaks singularity predicate for a unit normal map `ν : ℝ² → S²`. -/
def IsGaussBeaksAt (ν : ℝ² → ℝ³) (p : ℝ²) : Prop := IsPlanarBeaksAt (gaussChart ν p) p

/-- Definitional unfolding of `WaveFront.IsGaussFoldAt`. -/
theorem isGaussFoldAt_def (ν : ℝ² → ℝ³) (p : ℝ²) :
    IsGaussFoldAt ν p ↔ IsPlanarFoldAt (gaussChart ν p) p := Iff.rfl

/-- Definitional unfolding of `WaveFront.IsGaussCuspAt`. -/
theorem isGaussCuspAt_def (ν : ℝ² → ℝ³) (p : ℝ²) :
    IsGaussCuspAt ν p ↔ IsPlanarCuspAt (gaussChart ν p) p := Iff.rfl

/-- Definitional unfolding of `WaveFront.IsGaussSwallowtailAt`. -/
theorem isGaussSwallowtailAt_def (ν : ℝ² → ℝ³) (p : ℝ²) :
    IsGaussSwallowtailAt ν p ↔ IsPlanarSwallowtailAt (gaussChart ν p) p := Iff.rfl

/-- Definitional unfolding of `WaveFront.IsGaussLipsAt`. -/
theorem isGaussLipsAt_def (ν : ℝ² → ℝ³) (p : ℝ²) :
    IsGaussLipsAt ν p ↔ IsPlanarLipsAt (gaussChart ν p) p := Iff.rfl

/-- Definitional unfolding of `WaveFront.IsGaussBeaksAt`. -/
theorem isGaussBeaksAt_def (ν : ℝ² → ℝ³) (p : ℝ²) :
    IsGaussBeaksAt ν p ↔ IsPlanarBeaksAt (gaussChart ν p) p := Iff.rfl

/-- Bridge lemma: for a smooth unit normal map `ν : U → S²` with `gaussIdentifier ν p = 0` and
`fderiv ℝ ν p ≠ 0`, `gaussChart ν p` has planar corank 1 at `p`. -/
theorem isPlanarCorankOneAt_gaussChart {ν : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0) :
    IsPlanarCorankOneAt (gaussChart ν p) p := by
  refine ⟨?_, fun h0 ↦ hdne ?_⟩
  · rw [planarJacDet_gaussChart_eq_mul_gaussIdentifier hopen hp hp hνc hunit, hΛ0, mul_zero]
  · apply ContinuousLinearMap.ext; intro w
    have hpos : inner ℝ (ν p) (ν p) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq, hunit p hp, one_pow]; exact one_ne_zero
    have hw : fderiv ℝ (gaussChart ν p) p w = 0 := by simp [h0]
    exact (fderiv_gaussChart_eq_zero_iff hopen hp hp hνc hunit hpos w).mp hw

/-- Bridge lemma: if `η` is a smooth nonvanishing vector field near `p` satisfying
`fderiv ℝ ν q (η q) = 0` whenever `Λ q = 0` near `p`, then `η` is a planar null field of
`gaussChart ν p` with identifier `Λ`. -/
theorem isPlanarNullFieldAt_gaussChart_of_fderiv {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ} {η : ℝ² → ℝ²}
    {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hηc : ContDiffAt ℝ ∞ η p) (hη0 : η p ≠ 0)
    (hnull : ∀ᶠ q in 𝓝 p, Λ q = 0 → fderiv ℝ ν q (η q) = 0) :
    IsPlanarNullFieldAt (gaussChart ν p) Λ η p := by
  refine ⟨hηc, hη0, ?_⟩
  have hν_at : ContDiffAt ℝ ∞ ν p := hνc.contDiffAt (hopen.mem_nhds hp)
  have hpos_ev : ∀ᶠ q in 𝓝 p, inner ℝ (ν q) (ν p) ≠ 0 := by
    have hcont : ContinuousAt (fun q : ℝ² ↦ inner ℝ (ν q) (ν p)) p :=
      hν_at.continuousAt.inner continuousAt_const
    exact hcont.eventually_ne
      (by rw [real_inner_self_eq_norm_sq, hunit p hp, one_pow]; exact one_ne_zero)
  filter_upwards [hopen.mem_nhds hp, hpos_ev, hnull] with q hq hpos hnq hΛq
  exact (fderiv_gaussChart_eq_zero_iff hopen hp hq hνc hunit hpos (η q)).mpr (hnq hΛq)

/-- If `Λ` is a smooth function agreeing with `gaussIdentifier ν` up to a smooth nonvanishing
factor `μ` near `p` (`gaussIdentifier ν =ᶠ[𝓝 p] μ * Λ`), then `Λ` is a planar singularity
identifier of `gaussChart ν p` at `p`. -/
theorem isPlanarIdentifierAt_gaussChart_of_mul {ν : ℝ² → ℝ³} {Λ μ : ℝ² → ℝ}
    {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛc : ContDiffAt ℝ ∞ Λ p) (hμc : ContDiffAt ℝ ∞ μ p) (hμ0 : μ p ≠ 0)
    (heq : gaussIdentifier ν =ᶠ[𝓝 p] fun q ↦ μ q * Λ q) :
    IsPlanarIdentifierAt (gaussChart ν p) Λ p := by
  obtain ⟨_, μ₀, hμ₀c, hμ₀0, heq₀⟩ :=
    isPlanarIdentifierAt_gaussIdentifier hopen hp hνc hunit
  refine ⟨hΛc, fun q ↦ μ₀ q * μ q, hμ₀c.mul hμc, mul_ne_zero hμ₀0 hμ0, ?_⟩
  filter_upwards [heq₀, heq] with q hq₀ hq
  rw [hq₀, hq, mul_assoc]

/-- **Identifier and null-field independence for the planar beaks criterion**: if `g : ℝ² → ℝ²`
has corank `1` at `p`, `Λ` is any smooth singularity identifier of `g` at `p`, and `η` is any
smooth null vector field of `g` along `Λ = 0` near `p`, then `SatisfiesPlanarBeaksCriterionAt g p`
holds iff `fderiv ℝ Λ p = 0`, `(planarHessian Λ p).det < 0`, and `iterDirDeriv η 2 Λ p ≠ 0`. -/
theorem satisfiesPlanarBeaksCriterionAt_iff_of_identifier_null {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ}
    {η : ℝ² → ℝ²} {p : ℝ²}
    (hcor : IsPlanarCorankOneAt g p) (hΛ : IsPlanarIdentifierAt g Λ p)
    (hη : IsPlanarNullFieldAt g Λ η p) :
    SatisfiesPlanarBeaksCriterionAt g p ↔
      fderiv ℝ Λ p = 0 ∧ (planarHessian Λ p).det < 0 ∧ iterDirDeriv η 2 Λ p ≠ 0 := by
  refine ⟨fun ⟨Λ', η', _, hΛ', hη', hcrit', hneg', h2ne'⟩ ↦ ?_,
    fun ⟨hc, hn, h2⟩ ↦ ⟨Λ, η, hcor, hΛ, hη, hc, hn, h2⟩⟩
  obtain ⟨μ, hμc, hμ0, heqΛ⟩ := hΛ.exists_mul_eventuallyEq hΛ'
  have hΛ0 : Λ p = 0 := hΛ.eq_zero_iff.mpr hcor.1
  have hcrit : fderiv ℝ Λ p = 0 := by
    rw [hΛ.fderiv_eq_zero_iff hΛ0, ← hΛ'.fderiv_eq_zero_iff (hΛ'.eq_zero_iff.mpr hcor.1)]
    exact hcrit'
  have hdet : (planarHessian Λ p).det < 0 := by
    have hhess : planarHessian Λ' p = planarHessian (fun q ↦ μ q * Λ q) p := by
      ext i j; simp only [planarHessian_apply]
      have hf : (fun q ↦ fderiv ℝ Λ' q (EuclideanSpace.single j 1)) =ᶠ[𝓝 p]
          fun q ↦ fderiv ℝ (fun r ↦ μ r * Λ r) q (EuclideanSpace.single j 1) :=
        heqΛ.eventually_nhds.mono fun q (hq : Λ' =ᶠ[𝓝 q] fun r ↦ μ r * Λ r) ↦ by
          dsimp only; rw [hq.fderiv_eq]
      rw [hf.fderiv_eq]
    rw [hhess, planarHessian_det_mul_of_critical (hμc.of_le (by simp)) (hΛ.1.of_le (by simp))
      hΛ0 hcrit] at hneg'
    exact (mul_neg_iff.mp hneg').resolve_right (fun ⟨h1, _⟩ ↦ not_lt.mpr (sq_nonneg (μ p)) h1) |>.2
  have hη'_on : IsPlanarNullFieldAt g Λ η' p := by
    refine ⟨hη'.1, hη'.2.1, ?_⟩
    filter_upwards [heqΛ, hη'.2.2] with q hq hnull hΛq
    exact hnull (by simp [hq, hΛq])
  obtain ⟨c, hc0, hsmul⟩ := hη.exists_smul_at hcor hΛ hη'_on
  -- At a critical point (fderiv ℝ f p = 0), iterDirDeriv X 2 f p depends only on X p
  have hconst_of_crit : ∀ (X : ℝ² → ℝ²) (f : ℝ² → ℝ),
      DifferentiableAt ℝ X p → ContDiffAt ℝ 2 f p → fderiv ℝ f p = 0 →
      iterDirDeriv X 2 f p = iterDirDeriv (fun _ ↦ X p) 2 f p := by
    intro X f hXd hfc2 hcritf
    rw [iterDirDeriv_two, iterDirDeriv_two, dirDeriv_def, dirDeriv_def]
    have hpart_d (j : Fin 2) :
        DifferentiableAt ℝ (fun q ↦ fderiv ℝ f q (EuclideanSpace.single j 1)) p := by
      have h1 := (hfc2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).differentiableAt.comp p h1
    have hX0d : DifferentiableAt ℝ (fun q : ℝ² ↦ X q 0) p :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).differentiableAt.comp p hXd
    have hX1d : DifferentiableAt ℝ (fun q : ℝ² ↦ X q 1) p :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt.comp p hXd
    have hdir_eq : dirDeriv X f = fun q ↦
        X q 0 * fderiv ℝ f q (EuclideanSpace.single 0 1) +
        X q 1 * fderiv ℝ f q (EuclideanSpace.single 1 1) := by
      funext q
      rw [dirDeriv_def, fderiv_eq_partialU_add_partialV, partialU_def, partialV_def]
      simp [smul_eq_mul]
    have hdir_c : dirDeriv (fun _ ↦ X p) f = fun q ↦
        X p 0 * fderiv ℝ f q (EuclideanSpace.single 0 1) +
        X p 1 * fderiv ℝ f q (EuclideanSpace.single 1 1) := by
      funext q
      rw [dirDeriv_def, fderiv_eq_partialU_add_partialV, partialU_def, partialV_def]
      simp [smul_eq_mul]
    have h00 : fderiv ℝ f p (EuclideanSpace.single 0 1) = 0 := by simp [hcritf]
    have h01 : fderiv ℝ f p (EuclideanSpace.single 1 1) = 0 := by simp [hcritf]
    have h1 : fderiv ℝ (dirDeriv X f) p =
        X p 0 • fderiv ℝ (fun q ↦ fderiv ℝ f q (EuclideanSpace.single 0 1)) p +
        X p 1 • fderiv ℝ (fun q ↦ fderiv ℝ f q (EuclideanSpace.single 1 1)) p := by
      rw [hdir_eq, fderiv_fun_add (hX0d.fun_mul (hpart_d 0)) (hX1d.fun_mul (hpart_d 1)),
        fderiv_fun_mul hX0d (hpart_d 0), fderiv_fun_mul hX1d (hpart_d 1),
        h00, h01, zero_smul, zero_smul, add_zero, add_zero]
    have h2 : fderiv ℝ (dirDeriv (fun _ ↦ X p) f) p =
        X p 0 • fderiv ℝ (fun q ↦ fderiv ℝ f q (EuclideanSpace.single 0 1)) p +
        X p 1 • fderiv ℝ (fun q ↦ fderiv ℝ f q (EuclideanSpace.single 1 1)) p := by
      rw [hdir_c,
        fderiv_fun_add ((differentiableAt_const _).fun_mul (hpart_d 0))
          ((differentiableAt_const _).fun_mul (hpart_d 1)),
        fderiv_fun_mul (differentiableAt_const _) (hpart_d 0),
        fderiv_fun_mul (differentiableAt_const _) (hpart_d 1),
        h00, h01, zero_smul, zero_smul, add_zero, add_zero]
    rw [h1, h2]
  have hconst_eq := hconst_of_crit η' Λ' (hη'.1.differentiableAt (by simp))
    (hΛ'.1.of_le (by simp)) hcrit'
  have hconst_η := hconst_of_crit η Λ (hη.1.differentiableAt (by simp))
    (hΛ.1.of_le (by simp)) hcrit
  have h2_scale : iterDirDeriv η' 2 Λ' p = c ^ 2 * (μ p * iterDirDeriv η 2 Λ p) := by
    rw [hconst_eq, hconst_η]
    have h1_ev : dirDeriv (fun _ ↦ η' p) Λ' =ᶠ[𝓝 p]
        dirDeriv (fun _ ↦ c • η p) (fun q ↦ μ q * Λ q) := by
      filter_upwards [heqΛ.eventually_nhds] with q (hq : Λ' =ᶠ[𝓝 q] fun r ↦ μ r * Λ r)
      rw [dirDeriv_def, dirDeriv_def, hsmul, hq.fderiv_eq]
    rw [iterDirDeriv_two, dirDeriv_def, h1_ev.fderiv_eq, hsmul]
    change iterDirDeriv (fun _ ↦ c • η p) 2 (fun q ↦ μ q * Λ q) p = _
    have hdir0 : dirDeriv (fun _ ↦ η p) (fun q ↦ μ q * Λ q) p = 0 := by
      rw [dirDeriv_mul_of_eq_zero (hμc.differentiableAt (by simp))
        (hΛ.1.differentiableAt (by simp)) hΛ0, dirDeriv_def, hcrit]
      simp
    have hμΛ_c2 : ContDiffAt ℝ 2 (fun q ↦ μ q * Λ q) p := (hμc.mul hΛ.1).of_le (by simp)
    have hXμΛ_d : DifferentiableAt ℝ (dirDeriv (fun _ ↦ η p) (fun q ↦ μ q * Λ q)) p :=
      ((contDiffAt_const (c := η p)).dirDeriv hμΛ_c2 (m := 1) (by norm_num)).differentiableAt
        one_ne_zero
    rw [iterDirDeriv_two_smul_field_of_eq_zero (differentiableAt_const c) hXμΛ_d hdir0,
      iterDirDeriv_two_mul_of_eq_zero contDiffAt_const (hμc.of_le (by simp)) (hΛ.1.of_le (by simp))
        hΛ0 (by rw [dirDeriv_def, hcrit]; simp), smul_eq_mul]
  refine ⟨hcrit, hdet, fun h20 ↦ h2ne' ?_⟩
  rw [h2_scale, h20, mul_zero, mul_zero]

/-! ### 4. Two-sided cusp and swallowtail independence and spherical Gauss bridge -/

/-- Pointwise $C^\infty$ smoothness of `verticalFactor W y₀` at `y₀` for any $C^\infty$ germ `W`. -/
theorem contDiffAt_verticalFactor_of_contDiffAt {W : ℝ² → ℝ} {y₀ : ℝ²}
    (hWc : ContDiffAt ℝ ∞ W y₀) : ContDiffAt ℝ ∞ (verticalFactor W y₀) y₀ := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let ψ : ℝ² × ℝ → ℝ² := fun z ↦ toLp 2 ![z.1 0, y₀ 1 + z.2 * (z.1 1 - y₀ 1)]
  have hψ : ContDiff ℝ ∞ ψ := by
    rw [show ψ = fun z : ℝ² × ℝ ↦ P0 z.1 • EuclideanSpace.single 0 (1 : ℝ) +
        (y₀ 1 + z.2 * (P1 z.1 - y₀ 1)) • EuclideanSpace.single 1 (1 : ℝ) by
      funext z; ext i; fin_cases i <;> simp [ψ, P0, P1]]
    exact ((P0.contDiff.comp contDiff_fst).smul contDiff_const).add
      ((contDiff_const.add (contDiff_snd.mul
        ((P1.contDiff.comp contDiff_fst).sub contDiff_const))).smul contDiff_const)
  have hseg : ∀ {r : ℝ} {q : ℝ²} {t : ℝ}, q ∈ Metric.ball y₀ r → 0 ≤ t → t ≤ 1 →
      ψ (q, t) ∈ Metric.ball y₀ r := by
    intro r q t hq ht0 ht1
    rw [Metric.mem_ball] at hq ⊢
    calc dist (ψ (q, t)) y₀
        = ‖ψ (q, t) - y₀‖ := dist_eq_norm _ _
      _ ≤ ‖q - y₀‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          apply Real.sqrt_le_sqrt
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, ψ,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel_left]
          have ht2 : t ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (q 1 - y₀ 1)]
      _ = dist q y₀ := (dist_eq_norm _ _).symm
      _ < r := hq
  rw [contDiffAt_infty]
  intro n
  have hW_n1 : ContDiffAt ℝ (n + 1 : ℕ) W y₀ := hWc.of_le (by simp)
  obtain ⟨s, hs_mem, hWs⟩ := hW_n1.contDiffOn (m := (n + 1 : ℕ)) le_rfl (by simp)
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp hs_mem
  have hWb : ContDiffOn ℝ (n + 1 : ℕ) W (Metric.ball y₀ r') := hWs.mono hr'_sub
  have hpar_n : ContDiffOn ℝ (n : WithTop ℕ∞) (partialV W) (Metric.ball y₀ r') :=
    hWb.partialV Metric.isOpen_ball (by norm_cast)
  let I := Set.Icc (0 : ℝ) 1
  have hvf_n : ContDiffOn ℝ (n : WithTop ℕ∞) (verticalFactor W y₀) (Metric.ball y₀ r') := by
    refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := (MeasureTheory.volume :
        MeasureTheory.Measure I))
      (g := fun _ : I ↦ (1 : ℝ)) (MeasureTheory.integrable_const 1) continuous_subtype_val
      (Metric.isOpen_ball.preimage hψ.continuous)
      (hpar_n.comp (hψ.of_le (by simp)).contDiffOn fun _ hz ↦ hz)
      fun q hq t ↦ hseg hq t.2.1 t.2.2).congr fun q _ ↦ ?_
    simp only [verticalFactor_def, one_smul, ψ]
    rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
    rfl
  exact hvf_n.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr'_pos))

/-- **Smooth division lemma along a regular level curve**: if `Λ : ℝ² → ℝ` is $C^\infty$ at `p`
with `Λ p = 0` and `fderiv ℝ Λ p ≠ 0`, and `w : ℝ² → ℝ` is $C^\infty$ at `p` and vanishes whenever
`Λ q = 0` near `p`, then `w =ᶠ[𝓝 p] fun q ↦ h q * Λ q` for some $C^\infty$ function `h` near `p`.
Proved by straightening `Λ` locally via the inverse function theorem and applying
`WaveFront.verticalFactor_mul_eq`. -/
theorem exists_mul_of_eq_zero_on_levelSet {Λ w : ℝ² → ℝ} {p : ℝ²}
    (hΛc : ContDiffAt ℝ ∞ Λ p) (hΛ0 : Λ p = 0) (hdΛ : fderiv ℝ Λ p ≠ 0)
    (hwc : ContDiffAt ℝ ∞ w p) (hw0 : ∀ᶠ q in 𝓝 p, Λ q = 0 → w q = 0) :
    ∃ h : ℝ² → ℝ, ContDiffAt ℝ ∞ h p ∧ w =ᶠ[𝓝 p] fun q ↦ h q * Λ q := by
  have hne : partialU Λ p ≠ 0 ∨ partialV Λ p ≠ 0 :=
    (fderiv_ne_zero_iff_partialU_or_partialV Λ p).mp hdΛ
  let Φ : ℝ² → ℝ² :=
    if partialV Λ p = 0 then fun q ↦ toLp 2 ![q 1, Λ q] else fun q ↦ toLp 2 ![q 0, Λ q]
  have hΦc : ContDiffAt ℝ ∞ Φ p := by
    have hp0 : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ q 0) p :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt
    have hp1 : ContDiffAt ℝ ∞ (fun q : ℝ² ↦ q 1) p :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt
    have hfun : ∀ f₁ : ℝ² → ℝ, ContDiffAt ℝ ∞ f₁ p →
        ContDiffAt ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![f₁ q, Λ q] : ℝ²)) p := by
      intro f₁ hf₁
      have heq : (fun q : ℝ² ↦ (toLp 2 ![f₁ q, Λ q] : ℝ²)) =
          fun q ↦ f₁ q • EuclideanSpace.single 0 (1 : ℝ) +
            Λ q • EuclideanSpace.single 1 (1 : ℝ) := by
        funext q; ext i; fin_cases i <;> simp
      rw [heq]; exact (hf₁.smul contDiffAt_const).add (hΛc.smul contDiffAt_const)
    by_cases hv : partialV Λ p = 0
    · simpa [Φ, hv] using hfun _ hp1
    · simpa [Φ, hv] using hfun _ hp0
  have hΦ_snd : ∀ q, Φ q 1 = Λ q := fun q ↦ by by_cases hv : partialV Λ p = 0 <;> simp [Φ, hv]
  have hΦ_det : planarJacDet Φ p ≠ 0 := by
    have hΛd : DifferentiableAt ℝ Λ p := hΛc.differentiableAt (by simp)
    have hcomp_u (f₁ : ℝ² → ℝ) (hf₁ : DifferentiableAt ℝ f₁ p) :
        partialU (fun q : ℝ² ↦ (toLp 2 ![f₁ q, Λ q] : ℝ²)) p =
          toLp 2 ![partialU f₁ p, partialU Λ p] := by
      have heq : (fun q : ℝ² ↦ (toLp 2 ![f₁ q, Λ q] : ℝ²)) =
          fun q ↦ f₁ q • EuclideanSpace.single 0 (1 : ℝ) +
            Λ q • EuclideanSpace.single 1 (1 : ℝ) := by
        funext q; ext i; fin_cases i <;> simp
      rw [heq, partialU_add (hf₁.fun_smul (differentiableAt_const _))
        (hΛd.fun_smul (differentiableAt_const _)),
        partialU_smul hf₁ (differentiableAt_const _),
        partialU_smul hΛd (differentiableAt_const _),
        partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero]
      ext i; fin_cases i <;> simp
    have hcomp_v (f₁ : ℝ² → ℝ) (hf₁ : DifferentiableAt ℝ f₁ p) :
        partialV (fun q : ℝ² ↦ (toLp 2 ![f₁ q, Λ q] : ℝ²)) p =
          toLp 2 ![partialV f₁ p, partialV Λ p] := by
      have heq : (fun q : ℝ² ↦ (toLp 2 ![f₁ q, Λ q] : ℝ²)) =
          fun q ↦ f₁ q • EuclideanSpace.single 0 (1 : ℝ) +
            Λ q • EuclideanSpace.single 1 (1 : ℝ) := by
        funext q; ext i; fin_cases i <;> simp
      rw [heq, partialV_add (hf₁.fun_smul (differentiableAt_const _))
        (hΛd.fun_smul (differentiableAt_const _)),
        partialV_smul hf₁ (differentiableAt_const _),
        partialV_smul hΛd (differentiableAt_const _),
        partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero]
      ext i; fin_cases i <;> simp
    let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    by_cases hv : partialV Λ p = 0
    · have hu : partialU Λ p ≠ 0 := hne.resolve_right (not_not.mpr hv)
      have hΦeq : Φ = fun q ↦ toLp 2 ![P1 q, Λ q] := by funext q; simp [Φ, hv, P1]
      rw [hΦeq, planarJacDet_def, hcomp_u P1 P1.differentiableAt, hcomp_v P1 P1.differentiableAt]
      have h1u : partialU P1 p = 0 := by rw [partialU_def, P1.fderiv]; simp [P1]
      have h1v : partialV P1 p = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
      simp [h1u, h1v, hu]
    · have hΦeq : Φ = fun q ↦ toLp 2 ![P0 q, Λ q] := by funext q; simp [Φ, hv, P0]
      rw [hΦeq, planarJacDet_def, hcomp_u P0 P0.differentiableAt, hcomp_v P0 P0.differentiableAt]
      have h0u : partialU P0 p = 1 := by rw [partialU_def, P0.fderiv]; simp [P0]
      have h0v : partialV P0 p = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
      simp [h0u, h0v, hv]
  set A := fderiv ℝ Φ p
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hA_ker : LinearMap.ker (A : ℝ² →ₗ[ℝ] ℝ²) = ⊥ := by
    have hdet_mat : (LinearMap.toMatrix b b (A : ℝ² →ₗ[ℝ] ℝ²)).det ≠ 0 := by
      rwa [← planarJacDet_eq_det_toMatrix]
    rw [Submodule.eq_bot_iff]; intro v hv
    have hAv : A v = 0 := hv
    have hmv : (LinearMap.toMatrix b b (A : ℝ² →ₗ[ℝ] ℝ²)).mulVec (b.repr v) = 0 := by
      rw [LinearMap.toMatrix_mulVec_repr]; change ⇑(b.repr (A v)) = 0; simp [hAv]
    have hrepr : ⇑(b.repr v) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_mat hmv
    have hrepr' : b.repr v = 0 := Finsupp.ext fun i ↦ congrFun hrepr i
    exact b.repr.injective (by simpa using hrepr')
  have hA_range : LinearMap.range (A : ℝ² →ₗ[ℝ] ℝ²) = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hA_ker)
  let e : ℝ² ≃L[ℝ] ℝ² := ContinuousLinearEquiv.ofBijective A hA_ker hA_range
  have hΦ_fderiv : HasFDerivAt Φ (e : ℝ² →L[ℝ] ℝ²) p :=
    (hΦc.differentiableAt (by simp)).hasFDerivAt
  let Ψ : ℝ² → ℝ² := hΦc.localInverse hΦ_fderiv (by simp)
  have hΨc : ContDiffAt ℝ ∞ Ψ (Φ p) := hΦc.to_localInverse hΦ_fderiv (by simp)
  have hΨ_img : Ψ (Φ p) = p := hΦc.localInverse_apply_image hΦ_fderiv (by simp)
  have hΨ_left : ∀ᶠ q in 𝓝 p, Ψ (Φ q) = q :=
    (hΦc.hasStrictFDerivAt hΦ_fderiv (by simp)).eventually_left_inverse
  have hΨ_right : ∀ᶠ y in 𝓝 (Φ p), Φ (Ψ y) = y :=
    (hΦc.hasStrictFDerivAt hΦ_fderiv (by simp)).eventually_right_inverse
  have hΨ_tendsto : Tendsto Ψ (𝓝 (Φ p)) (𝓝 p) :=
    (hΦc.hasStrictFDerivAt hΦ_fderiv (by simp)).localInverse_tendsto
  set W : ℝ² → ℝ := fun y ↦ w (Ψ y)
  have hWc : ContDiffAt ℝ ∞ W (Φ p) := (hΨ_img.symm ▸ hwc).comp (Φ p) hΨc
  have hW_van : ∀ᶠ y in 𝓝 (Φ p), y 1 = 0 → W y = 0 := by
    filter_upwards [hΨ_tendsto.eventually hw0, hΨ_right] with y hy hright hy1
    exact hy (by rw [← hΦ_snd, hright, hy1])
  have hΦp1 : (Φ p) 1 = 0 := by rw [hΦ_snd, hΛ0]
  refine ⟨fun q ↦ verticalFactor W (Φ p) (Φ q),
    (contDiffAt_verticalFactor_of_contDiffAt hWc).comp p hΦc, ?_⟩
  have hW_1 : ContDiffAt ℝ (1 : ℕ) W (Φ p) := hWc.of_le (by simp)
  obtain ⟨s, hs_mem, hWs_1⟩ := hW_1.contDiffOn (m := (1 : ℕ)) le_rfl (by simp)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs_mem hW_van)
  have hW_ball_1 : ContDiffOn ℝ 1 W (Metric.ball (Φ p) r₁) := by
    simpa using hWs_1.mono fun y hy ↦ (hr₁_sub hy).1
  have hW_ball_0 : ∀ y ∈ Metric.ball (Φ p) r₁, y 1 = (Φ p) 1 → W y = 0 :=
    fun y hy hy1 ↦ (hr₁_sub hy).2 (hy1.trans hΦp1)
  have hΦ_ball : ∀ᶠ q in 𝓝 p, Φ q ∈ Metric.ball (Φ p) r₁ :=
    hΦc.continuousAt.eventually (Metric.ball_mem_nhds (Φ p) hr₁_pos)
  filter_upwards [hΨ_left, hΦ_ball] with q hleft hmem
  have hmul := verticalFactor_mul_eq hW_ball_1 hW_ball_0 hmem
  dsimp only [W] at hmul
  rw [hleft, hΦ_snd, hΦp1, sub_zero, smul_eq_mul] at hmul
  rw [mul_comm]; exact hmul

/-- **Smooth decomposition of two null vector fields along a regular singular curve**:
if `g` has corank 1 at `p`, `Λ` is an identifier with `fderiv ℝ Λ p ≠ 0`, and `η, η'` are two
smooth null fields of `g` along `Λ = 0`, then near `p` there exist smooth `c : ℝ² → ℝ` (`c p ≠ 0`)
and smooth `Z : ℝ² → ℝ²` such that `η' =ᶠ[𝓝 p] fun q ↦ c q • η q + Λ q • Z q`. -/
theorem IsPlanarNullFieldAt.exists_decomp_of_fderiv_ne_zero {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ}
    {η η' : ℝ² → ℝ²} {p : ℝ²}
    (hcor : IsPlanarCorankOneAt g p) (hΛ : IsPlanarIdentifierAt g Λ p)
    (hdΛ : fderiv ℝ Λ p ≠ 0) (hg_c : ContDiffAt ℝ ∞ g p)
    (hη : IsPlanarNullFieldAt g Λ η p) (hη' : IsPlanarNullFieldAt g Λ η' p) :
    ∃ (c : ℝ² → ℝ) (Z : ℝ² → ℝ²), ContDiffAt ℝ ∞ c p ∧ ContDiffAt ℝ ∞ Z p ∧ c p ≠ 0 ∧
      η' =ᶠ[𝓝 p] fun q ↦ c q • η q + Λ q • Z q := by
  -- Pick a fixed vector w₀ linearly independent from η p (namely rotated by 90°)
  let w₀ : ℝ² := toLp 2 ![-η p 1, η p 0]
  let D : ℝ² → ℝ := fun q ↦ η q 0 * w₀ 1 - η q 1 * w₀ 0
  have hDp : D p ≠ 0 := by
    have hval : D p = η p 0 ^ 2 + η p 1 ^ 2 := by simp [D, w₀]; ring
    rw [hval]
    intro h0
    have h00 : η p 0 = 0 := by nlinarith [sq_nonneg (η p 0), sq_nonneg (η p 1)]
    have h01 : η p 1 = 0 := by nlinarith [sq_nonneg (η p 0), sq_nonneg (η p 1)]
    exact hη.2.1 (by ext i; fin_cases i <;> assumption)
  have hη0c : ContDiffAt ℝ ∞ (fun q ↦ η q 0) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt.comp p hη.1
  have hη1c : ContDiffAt ℝ ∞ (fun q ↦ η q 1) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt.comp p hη.1
  have hη'0c : ContDiffAt ℝ ∞ (fun q ↦ η' q 0) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt.comp p hη'.1
  have hη'1c : ContDiffAt ℝ ∞ (fun q ↦ η' q 1) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt.comp p hη'.1
  have hDc : ContDiffAt ℝ ∞ D p :=
    (hη0c.mul contDiffAt_const).sub (hη1c.mul contDiffAt_const)
  -- Express η'(q) = c(q) • η(q) + d(q) • w₀ by Cramer's rule
  let c : ℝ² → ℝ := fun q ↦ (η' q 0 * w₀ 1 - η' q 1 * w₀ 0) / D q
  let detη : ℝ² → ℝ := fun q ↦ η q 0 * η' q 1 - η q 1 * η' q 0
  have hcc : ContDiffAt ℝ ∞ c p :=
    ((hη'0c.mul contDiffAt_const).sub (hη'1c.mul contDiffAt_const)).div hDc hDp
  have hdetη_c : ContDiffAt ℝ ∞ detη p := (hη0c.mul hη'1c).sub (hη1c.mul hη'0c)
  -- Near p, fderiv g q ≠ 0, so whenever Λ q = 0 we have detη q = 0
  have hfderiv_ne_ev : ∀ᶠ q in 𝓝 p, fderiv ℝ g q ≠ 0 := by
    have hcont : ContinuousAt (fderiv ℝ g) p :=
      (hg_c.fderiv_right (m := 1) (by simp)).continuousAt
    exact hcont.eventually_ne hcor.2
  have hdetη_van : ∀ᶠ q in 𝓝 p, Λ q = 0 → detη q = 0 := by
    filter_upwards [hfderiv_ne_ev, hη.2.2, hη'.2.2] with q hne hnull hnull' hΛq
    have hk₁ : η q 0 • partialU g q + η q 1 • partialV g q = 0 := by
      rw [← fderiv_eq_partialU_add_partialV]; exact hnull hΛq
    have hk₂ : η' q 0 • partialU g q + η' q 1 • partialV g q = 0 := by
      rw [← fderiv_eq_partialU_add_partialV]; exact hnull' hΛq
    rcases (fderiv_ne_zero_iff_partialU_or_partialV g q).mp hne with hu | hv
    · have hcomb : detη q • partialU g q = 0 := by
        have h1 := congrArg (fun v : ℝ² ↦ η' q 1 • v) hk₁
        have h2 := congrArg (fun v : ℝ² ↦ η q 1 • v) hk₂
        simp only [smul_add, smul_smul, smul_zero] at h1 h2
        have hsub := congrArg₂ (· - ·) h1 h2
        simp only [sub_zero] at hsub
        rw [← hsub]; dsimp only [detη]; module
      exact (smul_eq_zero.mp hcomb).resolve_right hu
    · have hcomb : detη q • partialV g q = 0 := by
        have h1 := congrArg (fun v : ℝ² ↦ η q 0 • v) hk₂
        have h2 := congrArg (fun v : ℝ² ↦ η' q 0 • v) hk₁
        simp only [smul_add, smul_smul, smul_zero] at h1 h2
        have hsub := congrArg₂ (· - ·) h1 h2
        simp only [sub_zero] at hsub
        rw [← hsub]; dsimp only [detη]; module
      exact (smul_eq_zero.mp hcomb).resolve_right hv
  obtain ⟨h, hhc, hdet_eq⟩ := exists_mul_of_eq_zero_on_levelSet hΛ.1
    (hΛ.eq_zero_iff.mpr hcor.1) hdΛ hdetη_c hdetη_van
  let Z : ℝ² → ℝ² := fun q ↦ (h q / D q) • w₀
  have hZc : ContDiffAt ℝ ∞ Z p := (hhc.div hDc hDp).smul contDiffAt_const
  have hdecomp : η' =ᶠ[𝓝 p] fun q ↦ c q • η q + Λ q • Z q := by
    filter_upwards [hDc.continuousAt.eventually_ne hDp, hdet_eq] with q hDq hdetq
    have h1 : η q 0 * η' q 1 - η q 1 * η' q 0 = h q * Λ q := hdetq
    ext i; fin_cases i
    · change η' q 0 = c q * η q 0 + Λ q * ((h q / D q) * w₀ 0)
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', ← add_div, eq_div_iff hDq]
      dsimp only [D]; linear_combination w₀ 0 * h1
    · change η' q 1 = c q * η q 1 + Λ q * ((h q / D q) * w₀ 1)
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', ← add_div, eq_div_iff hDq]
      dsimp only [D]; linear_combination w₀ 1 * h1
  have hcp0 : c p ≠ 0 := by
    intro hc0
    have hη'p : η' p = 0 := by
      have hp_eq : η' p = c p • η p + Λ p • Z p := hdecomp.self_of_nhds
      rw [hp_eq, hc0, zero_smul, hΛ.eq_zero_iff.mpr hcor.1, zero_smul, add_zero]
    exact hη'.2.1 hη'p
  exact ⟨c, Z, hcc, hZc, hcp0, hdecomp⟩

/-- **Scaling of `dirDeriv`, `iterDirDeriv 2`, and `iterDirDeriv 3` under a field perturbation
`η' = c • η + Λ • Z` along `{Λ = 0}`**:
- `η'(Λ)(p) = c(p) * η(Λ)(p)` when `Λ(p) = 0`,
- `η'²(Λ)(p) = c(p)² * η²(Λ)(p)` when `Λ(p) = 0` and `η(Λ)(p) = 0`,
- `η'³(Λ)(p) = c(p)³ * η³(Λ)(p)` when `Λ(p) = 0`, `η(Λ)(p) = 0`, and `η²(Λ)(p) = 0`. -/
theorem iterDirDeriv_add_mul_field_of_eq_zero {Λ c : ℝ² → ℝ} {η Z : ℝ² → ℝ²} {p : ℝ²}
    (hΛc : ContDiffAt ℝ ∞ Λ p) (hcc : ContDiffAt ℝ ∞ c p)
    (hηc : ContDiffAt ℝ ∞ η p) (hZc : ContDiffAt ℝ ∞ Z p)
    (hΛ0 : Λ p = 0) :
    let η' : ℝ² → ℝ² := fun q ↦ c q • η q + Λ q • Z q
    dirDeriv η' Λ p = c p * dirDeriv η Λ p ∧
    (dirDeriv η Λ p = 0 → iterDirDeriv η' 2 Λ p = c p ^ 2 * iterDirDeriv η 2 Λ p) ∧
    (dirDeriv η Λ p = 0 → iterDirDeriv η 2 Λ p = 0 →
      iterDirDeriv η' 3 Λ p = c p ^ 3 * iterDirDeriv η 3 Λ p) := by
  intro η'
  have hη'c : ContDiffAt ℝ ∞ η' p := (hcc.smul hηc).add (hΛc.smul hZc)
  have hdir1_eq : dirDeriv η' Λ = fun q ↦ c q * dirDeriv η Λ q + Λ q * dirDeriv Z Λ q := by
    funext q; simp only [η', dirDeriv_def, map_add, map_smul, smul_eq_mul]
  have h1 : dirDeriv η' Λ p = c p * dirDeriv η Λ p := by
    rw [hdir1_eq]; simp [hΛ0]
  have hηΛ_c : ContDiffAt ℝ ∞ (dirDeriv η Λ) p := hηc.dirDeriv hΛc (m := ∞) (by simp)
  have hZΛ_c : ContDiffAt ℝ ∞ (dirDeriv Z Λ) p := hZc.dirDeriv hΛc (m := ∞) (by simp)
  have hη2Λ_c : ContDiffAt ℝ ∞ (iterDirDeriv η 2 Λ) p :=
    (hηc.dirDeriv hηΛ_c (m := ∞) (by simp))
  have h2_fun : ∀ q, DifferentiableAt ℝ c q → DifferentiableAt ℝ (dirDeriv η Λ) q →
      DifferentiableAt ℝ Λ q → DifferentiableAt ℝ (dirDeriv Z Λ) q →
      iterDirDeriv η' 2 Λ q =
        dirDeriv η' c q * dirDeriv η Λ q + c q * dirDeriv η' (dirDeriv η Λ) q +
        (dirDeriv η' Λ q * dirDeriv Z Λ q + Λ q * dirDeriv η' (dirDeriv Z Λ) q) := by
    intro q hcd hηΛd hΛd hZΛd
    rw [iterDirDeriv_two]
    calc dirDeriv η' (dirDeriv η' Λ) q
        = dirDeriv η' (fun r ↦ c r * dirDeriv η Λ r + Λ r * dirDeriv Z Λ r) q := by rw [hdir1_eq]
      _ = dirDeriv η' (fun r ↦ c r * dirDeriv η Λ r) q +
          dirDeriv η' (fun r ↦ Λ r * dirDeriv Z Λ r) q :=
            dirDeriv_add (hcd.fun_mul hηΛd) (hΛd.fun_mul hZΛd)
      _ = (dirDeriv η' c q * dirDeriv η Λ q + c q * dirDeriv η' (dirDeriv η Λ) q) +
          (dirDeriv η' Λ q * dirDeriv Z Λ q + Λ q * dirDeriv η' (dirDeriv Z Λ) q) := by
            rw [dirDeriv_mul hcd hηΛd, dirDeriv_mul hΛd hZΛd]
  have hη'ηΛ_eq : dirDeriv η' (dirDeriv η Λ) =
      fun q ↦ c q * iterDirDeriv η 2 Λ q + Λ q * dirDeriv Z (dirDeriv η Λ) q := by
    funext q; simp only [η', iterDirDeriv_two, dirDeriv_def, map_add, map_smul, smul_eq_mul]
  have h2 : dirDeriv η Λ p = 0 → iterDirDeriv η' 2 Λ p = c p ^ 2 * iterDirDeriv η 2 Λ p := by
    intro h0
    rw [h2_fun p (hcc.differentiableAt (by simp)) (hηΛ_c.differentiableAt (by simp))
      (hΛc.differentiableAt (by simp)) (hZΛ_c.differentiableAt (by simp)),
      h0, mul_zero, zero_add, h1, h0, mul_zero, zero_mul, hΛ0, zero_mul, add_zero, add_zero,
      hη'ηΛ_eq]
    dsimp only; rw [hΛ0, zero_mul, add_zero]; ring
  have h3 : dirDeriv η Λ p = 0 → iterDirDeriv η 2 Λ p = 0 →
      iterDirDeriv η' 3 Λ p = c p ^ 3 * iterDirDeriv η 3 Λ p := by
    intro h0 h20
    have h2_ev : iterDirDeriv η' 2 Λ =ᶠ[𝓝 p] fun q ↦
        dirDeriv η' c q * dirDeriv η Λ q +
        c q * (c q * iterDirDeriv η 2 Λ q + Λ q * dirDeriv Z (dirDeriv η Λ) q) +
        (dirDeriv η' Λ q * dirDeriv Z Λ q + Λ q * dirDeriv η' (dirDeriv Z Λ) q) := by
      have hc_ev := ((hcc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun q (hq : ContDiffAt ℝ 1 c q) ↦ hq.differentiableAt one_ne_zero
      have hηΛ_ev := ((hηΛ_c.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun q (hq : ContDiffAt ℝ 1 _ q) ↦ hq.differentiableAt one_ne_zero
      have hΛ_ev := ((hΛc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun q (hq : ContDiffAt ℝ 1 Λ q) ↦ hq.differentiableAt one_ne_zero
      have hZΛ_ev := ((hZΛ_c.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun q (hq : ContDiffAt ℝ 1 _ q) ↦ hq.differentiableAt one_ne_zero
      filter_upwards [hc_ev, hηΛ_ev, hΛ_ev, hZΛ_ev] with q h1' h2' h3' h4'
      rw [h2_fun q h1' h2' h3' h4', hη'ηΛ_eq]
    have hη'c_d := (hη'c.dirDeriv hcc (m := ∞) (by simp)).differentiableAt (by simp)
    have hηΛ_d := hηΛ_c.differentiableAt (by simp)
    have hc_d := hcc.differentiableAt (by simp)
    have hη2Λ_d := hη2Λ_c.differentiableAt (by simp)
    have hΛ_d := hΛc.differentiableAt (by simp)
    have hZηΛ_d := (hZc.dirDeriv hηΛ_c (m := ∞) (by simp)).differentiableAt (by simp)
    have hη'Λ_d := (hη'c.dirDeriv hΛc (m := ∞) (by simp)).differentiableAt (by simp)
    have hZΛ_d := hZΛ_c.differentiableAt (by simp)
    have hη'ZΛ_d := (hη'c.dirDeriv hZΛ_c (m := ∞) (by simp)).differentiableAt (by simp)
    have hT1_d := hη'c_d.fun_mul hηΛ_d
    have hT2_in_d := (hc_d.fun_mul hη2Λ_d).fun_add (hΛ_d.fun_mul hZηΛ_d)
    have hT2_d := hc_d.fun_mul hT2_in_d
    have hT3_d := (hη'Λ_d.fun_mul hZΛ_d).fun_add (hΛ_d.fun_mul hη'ZΛ_d)
    have hη'Λ0 : dirDeriv η' Λ p = 0 := by rw [h1, h0, mul_zero]
    have hη'2Λ0 : dirDeriv η' (dirDeriv η' Λ) p = 0 := by
      change iterDirDeriv η' 2 Λ p = 0
      rw [h2 h0, h20, mul_zero]
    have hη'ηΛ0 : dirDeriv η' (dirDeriv η Λ) p = 0 := by
      rw [hη'ηΛ_eq]; dsimp only; rw [h20, hΛ0, mul_zero, zero_mul, add_zero]
    have hη'η2Λ : dirDeriv η' (iterDirDeriv η 2 Λ) p = c p * iterDirDeriv η 3 Λ p := by
      rw [dirDeriv_def]; dsimp only [η']
      rw [map_add, map_smul, map_smul, hΛ0, zero_smul, add_zero, smul_eq_mul, ← dirDeriv_def]
      rfl
    have h3_step : iterDirDeriv η' 3 Λ p = dirDeriv η' (iterDirDeriv η' 2 Λ) p := rfl
    rw [h3_step, dirDeriv_def, h2_ev.fderiv_eq, ← dirDeriv_def]
    rw [dirDeriv_add (hT1_d.fun_add hT2_d) hT3_d, dirDeriv_add hT1_d hT2_d,
      dirDeriv_mul hη'c_d hηΛ_d, dirDeriv_mul hc_d hT2_in_d,
      dirDeriv_add (hc_d.fun_mul hη2Λ_d) (hΛ_d.fun_mul hZηΛ_d),
      dirDeriv_mul hc_d hη2Λ_d, dirDeriv_mul hΛ_d hZηΛ_d,
      dirDeriv_add (hη'Λ_d.fun_mul hZΛ_d) (hΛ_d.fun_mul hη'ZΛ_d),
      dirDeriv_mul hη'Λ_d hZΛ_d, dirDeriv_mul hΛ_d hη'ZΛ_d]
    rw [h0, hη'ηΛ0, h20, hΛ0, hη'Λ0, hη'2Λ0, hη'η2Λ]
    ring
  exact ⟨h1, h2, h3⟩

/-- **Two-sided identifier and null-field independence of the cusp criterion**:
if `g` is smooth of corank 1 at `p`, `Λ` is a singularity identifier with `fderiv ℝ Λ p ≠ 0`, and
`η` is a smooth null field of `g` along `Λ = 0`, then
`SatisfiesPlanarCuspCriterionAt g p ↔ dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p ≠ 0`. -/
theorem satisfiesPlanarCuspCriterionAt_iff_of_identifier_null {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ}
    {η : ℝ² → ℝ²} {p : ℝ²}
    (hg_c : ContDiffAt ℝ ∞ g p) (hcor : IsPlanarCorankOneAt g p)
    (hΛ : IsPlanarIdentifierAt g Λ p) (hdΛ : fderiv ℝ Λ p ≠ 0)
    (hη : IsPlanarNullFieldAt g Λ η p) :
    SatisfiesPlanarCuspCriterionAt g p ↔ dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p ≠ 0 := by
  refine ⟨fun ⟨Λ', η', _, hΛ', hη', _, h1', h2'⟩ ↦ ?_,
    fun ⟨h1, h2⟩ ↦ ⟨Λ, η, hcor, hΛ, hη, hdΛ, h1, h2⟩⟩
  obtain ⟨μ, hμc, hμ0, heqΛ⟩ := hΛ.exists_mul_eventuallyEq hΛ'
  have hΛ0 : Λ p = 0 := hΛ.eq_zero_iff.mpr hcor.1
  have hη'_on : IsPlanarNullFieldAt g Λ η' p := by
    refine ⟨hη'.1, hη'.2.1, ?_⟩
    filter_upwards [heqΛ, hη'.2.2] with q hq hnull hΛq
    exact hnull (by simp [hq, hΛq])
  obtain ⟨c, Z, hcc, hZc, hc0, hdecomp⟩ :=
    hη.exists_decomp_of_fderiv_ne_zero hcor hΛ hdΛ hg_c hη'_on
  set η_dec : ℝ² → ℝ² := fun q ↦ c q • η q + Λ q • Z q
  have hstep := iterDirDeriv_add_mul_field_of_eq_zero hΛ.1 hcc hη.1 hZc hΛ0
  have h1_eq : dirDeriv η' Λ' p = μ p * (c p * dirDeriv η Λ p) := by
    rw [dirDeriv_def, heqΛ.fderiv_eq, hdecomp.self_of_nhds, ← dirDeriv_def]
    rw [dirDeriv_mul_of_eq_zero (hμc.differentiableAt (by simp))
      (hΛ.1.differentiableAt (by simp)) hΛ0, hstep.1]
  have h1 : dirDeriv η Λ p = 0 := by
    rw [h1_eq] at h1'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hμ0)).resolve_left hc0
  have h2_eq : iterDirDeriv η' 2 Λ' p = μ p * (c p ^ 2 * iterDirDeriv η 2 Λ p) := by
    have hdir_ev : dirDeriv η' Λ' =ᶠ[𝓝 p] dirDeriv η_dec (fun q ↦ μ q * Λ q) := by
      filter_upwards [heqΛ.eventually_nhds, hdecomp] with q (hq : Λ' =ᶠ[𝓝 q] _) hqη
      rw [dirDeriv_def, dirDeriv_def, hq.fderiv_eq, hqη]
    rw [iterDirDeriv_two, dirDeriv_def, hdir_ev.fderiv_eq, hdecomp.self_of_nhds, ← dirDeriv_def,
      ← iterDirDeriv_two]
    have hη_dec_c : ContDiffAt ℝ ∞ η_dec p := (hcc.smul hη.1).add (hΛ.1.smul hZc)
    have hdec1 : dirDeriv η_dec Λ p = 0 := by rw [hstep.1, h1, mul_zero]
    rw [iterDirDeriv_two_mul_of_eq_zero (hη_dec_c.of_le (by simp)) (hμc.of_le (by simp))
      (hΛ.1.of_le (by simp)) hΛ0 hdec1, hstep.2.1 h1]
  refine ⟨h1, fun h20 ↦ h2' ?_⟩
  rw [h2_eq, h20, mul_zero, mul_zero]

/-- **Two-sided identifier and null-field independence of the swallowtail criterion**:
if `g` is smooth of corank 1 at `p`, `Λ` is a singularity identifier with `fderiv ℝ Λ p ≠ 0`, and
`η` is a smooth null field of `g` along `Λ = 0`, then
`SatisfiesPlanarSwallowtailCriterionAt g p` holds iff
`dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p = 0 ∧ iterDirDeriv η 3 Λ p ≠ 0`. -/
theorem satisfiesPlanarSwallowtailCriterionAt_iff_of_identifier_null {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ}
    {η : ℝ² → ℝ²} {p : ℝ²} (hg_c : ContDiffAt ℝ ∞ g p) (hcor : IsPlanarCorankOneAt g p)
    (hΛ : IsPlanarIdentifierAt g Λ p) (hdΛ : fderiv ℝ Λ p ≠ 0)
    (hη : IsPlanarNullFieldAt g Λ η p) :
    SatisfiesPlanarSwallowtailCriterionAt g p ↔
      dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p = 0 ∧ iterDirDeriv η 3 Λ p ≠ 0 := by
  refine ⟨fun ⟨Λ', η', _, hΛ', hη', _, h1', h2', h3'⟩ ↦ ?_,
    fun ⟨h1, h2, h3⟩ ↦ ⟨Λ, η, hcor, hΛ, hη, hdΛ, h1, h2, h3⟩⟩
  obtain ⟨μ, hμc, hμ0, heqΛ⟩ := hΛ.exists_mul_eventuallyEq hΛ'
  have hΛ0 : Λ p = 0 := hΛ.eq_zero_iff.mpr hcor.1
  have hη'_on : IsPlanarNullFieldAt g Λ η' p := by
    refine ⟨hη'.1, hη'.2.1, ?_⟩
    filter_upwards [heqΛ, hη'.2.2] with q hq hnull hΛq
    exact hnull (by simp [hq, hΛq])
  obtain ⟨c, Z, hcc, hZc, hc0, hdecomp⟩ :=
    hη.exists_decomp_of_fderiv_ne_zero hcor hΛ hdΛ hg_c hη'_on
  set η_dec : ℝ² → ℝ² := fun q ↦ c q • η q + Λ q • Z q
  have hη_dec_c : ContDiffAt ℝ ∞ η_dec p := (hcc.smul hη.1).add (hΛ.1.smul hZc)
  have hstep := iterDirDeriv_add_mul_field_of_eq_zero hΛ.1 hcc hη.1 hZc hΛ0
  have h1_eq : dirDeriv η' Λ' p = μ p * (c p * dirDeriv η Λ p) := by
    rw [dirDeriv_def, heqΛ.fderiv_eq, hdecomp.self_of_nhds, ← dirDeriv_def]
    rw [dirDeriv_mul_of_eq_zero (hμc.differentiableAt (by simp))
      (hΛ.1.differentiableAt (by simp)) hΛ0, hstep.1]
  have h1 : dirDeriv η Λ p = 0 := by
    rw [h1_eq] at h1'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hμ0)).resolve_left hc0
  have hdec1 : dirDeriv η_dec Λ p = 0 := by rw [hstep.1, h1, mul_zero]
  have hdir1_ev : dirDeriv η' Λ' =ᶠ[𝓝 p] dirDeriv η_dec (fun q ↦ μ q * Λ q) := by
    filter_upwards [heqΛ.eventually_nhds, hdecomp] with q (hq : Λ' =ᶠ[𝓝 q] _) hqη
    rw [dirDeriv_def, dirDeriv_def, hq.fderiv_eq, hqη]
  have h2_eq : iterDirDeriv η' 2 Λ' p = μ p * (c p ^ 2 * iterDirDeriv η 2 Λ p) := by
    rw [iterDirDeriv_two, dirDeriv_def, hdir1_ev.fderiv_eq, hdecomp.self_of_nhds, ← dirDeriv_def,
      ← iterDirDeriv_two]
    rw [iterDirDeriv_two_mul_of_eq_zero (hη_dec_c.of_le (by simp)) (hμc.of_le (by simp))
      (hΛ.1.of_le (by simp)) hΛ0 hdec1, hstep.2.1 h1]
  have h2 : iterDirDeriv η 2 Λ p = 0 := by
    rw [h2_eq] at h2'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hμ0)).resolve_left (pow_ne_zero 2 hc0)
  have hdec2 : iterDirDeriv η_dec 2 Λ p = 0 := by rw [hstep.2.1 h1, h2, mul_zero]
  have hdir2_ev : iterDirDeriv η' 2 Λ' =ᶠ[𝓝 p] iterDirDeriv η_dec 2 (fun q ↦ μ q * Λ q) := by
    filter_upwards [hdir1_ev.eventually_nhds, hdecomp] with q (hq : dirDeriv η' Λ' =ᶠ[𝓝 q] _) hqη
    rw [iterDirDeriv_two, iterDirDeriv_two, dirDeriv_def, dirDeriv_def, hq.fderiv_eq, hqη]
  have h3_eq : iterDirDeriv η' 3 Λ' p = μ p * (c p ^ 3 * iterDirDeriv η 3 Λ p) := by
    have h3_step : iterDirDeriv η' 3 Λ' p = dirDeriv η' (iterDirDeriv η' 2 Λ') p := rfl
    rw [h3_step, dirDeriv_def, hdir2_ev.fderiv_eq, hdecomp.self_of_nhds, ← dirDeriv_def]
    change iterDirDeriv η_dec 3 (fun q ↦ μ q * Λ q) p = _
    rw [iterDirDeriv_three_mul_of_eq_zero (hη_dec_c.of_le (by simp)) (hμc.of_le (by simp))
      (hΛ.1.of_le (by simp)) hΛ0 hdec1 hdec2, hstep.2.2 h1 h2]
  refine ⟨h1, h2, fun h30 ↦ h3' ?_⟩
  rw [h3_eq, h30, mul_zero, mul_zero]

/-- Pullback of `gaussChart` under any basepoint-preserving map `ψ` (`ψ p' = p`). -/
theorem gaussChart_comp_of_eq {ν : ℝ² → ℝ³} {ψ : ℝ² → ℝ²} {p p' : ℝ²} (hψ : ψ p' = p) :
    gaussChart (ν ∘ ψ) p' = (gaussChart ν p) ∘ ψ := by
  funext q; simp [gaussChart, hψ]

/-- **Spherical Gauss-map fold differential criterion** for any smooth unit normal map `ν : U → S²`
with corank-1 Gauss map at `p`, identifier `Λ`, and null field `η`. -/
theorem satisfiesGaussFoldCriterionAt_iff_of_identifier_null {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ}
    {η : ℝ² → ℝ²} {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0)
    (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p)
    (hη : IsPlanarNullFieldAt (gaussChart ν p) Λ η p) :
    SatisfiesPlanarFoldCriterionAt (gaussChart ν p) p ↔ dirDeriv η Λ p ≠ 0 :=
  satisfiesPlanarFoldCriterionAt_iff_of_identifier_null
    (isPlanarCorankOneAt_gaussChart hopen hp hνc hunit hΛ0 hdne) hΛ hη

/-- **Spherical Gauss-map cusp differential criterion** for any smooth unit normal map `ν : U → S²`
with corank-1 Gauss map at `p`, regular identifier `Λ` (`fderiv ℝ Λ p ≠ 0`), and null field `η`. -/
theorem satisfiesGaussCuspCriterionAt_iff_of_identifier_null {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ}
    {η : ℝ² → ℝ²} {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0)
    (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p) (hdΛ : fderiv ℝ Λ p ≠ 0)
    (hη : IsPlanarNullFieldAt (gaussChart ν p) Λ η p) :
    SatisfiesPlanarCuspCriterionAt (gaussChart ν p) p ↔
      dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p ≠ 0 :=
  satisfiesPlanarCuspCriterionAt_iff_of_identifier_null
    (ContDiffAt.gaussChart (hνc.contDiffAt (hopen.mem_nhds hp)))
    (isPlanarCorankOneAt_gaussChart hopen hp hνc hunit hΛ0 hdne) hΛ hdΛ hη

/-- **Spherical Gauss-map swallowtail differential criterion** for any smooth unit normal map
`ν : U → S²` with corank-1 Gauss map at `p`, regular identifier `Λ` (`fderiv ℝ Λ p ≠ 0`), and
null field `η`. -/
theorem satisfiesGaussSwallowtailCriterionAt_iff_of_identifier_null {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ}
    {η : ℝ² → ℝ²} {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0)
    (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p) (hdΛ : fderiv ℝ Λ p ≠ 0)
    (hη : IsPlanarNullFieldAt (gaussChart ν p) Λ η p) :
    SatisfiesPlanarSwallowtailCriterionAt (gaussChart ν p) p ↔
      dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p = 0 ∧ iterDirDeriv η 3 Λ p ≠ 0 :=
  satisfiesPlanarSwallowtailCriterionAt_iff_of_identifier_null
    (ContDiffAt.gaussChart (hνc.contDiffAt (hopen.mem_nhds hp)))
    (isPlanarCorankOneAt_gaussChart hopen hp hνc hunit hΛ0 hdne) hΛ hdΛ hη

/-- **Spherical Gauss-map lips differential criterion** for any smooth unit normal map `ν : U → S²`
with corank-1 Gauss map at `p` and identifier `Λ`. -/
theorem satisfiesGaussLipsCriterionAt_iff_of_identifier {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ} {U : Set ℝ²}
    {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0)
    (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p) :
    SatisfiesPlanarLipsCriterionAt (gaussChart ν p) p ↔
      fderiv ℝ Λ p = 0 ∧ 0 < (planarHessian Λ p).det :=
  satisfiesPlanarLipsCriterionAt_iff_of_identifier
    (isPlanarCorankOneAt_gaussChart hopen hp hνc hunit hΛ0 hdne) hΛ

/-- **Spherical Gauss-map beaks differential criterion** for any smooth unit normal map `ν : U → S²`
with corank-1 Gauss map at `p`, identifier `Λ`, and null field `η`. -/
theorem satisfiesGaussBeaksCriterionAt_iff_of_identifier_null {ν : ℝ² → ℝ³} {Λ : ℝ² → ℝ}
    {η : ℝ² → ℝ²} {U : Set ℝ²} {p : ℝ²}
    (hopen : IsOpen U) (hp : p ∈ U) (hνc : ContDiffOn ℝ ∞ ν U) (hunit : ∀ r ∈ U, ‖ν r‖ = 1)
    (hΛ0 : gaussIdentifier ν p = 0) (hdne : fderiv ℝ ν p ≠ 0)
    (hΛ : IsPlanarIdentifierAt (gaussChart ν p) Λ p)
    (hη : IsPlanarNullFieldAt (gaussChart ν p) Λ η p) :
    SatisfiesPlanarBeaksCriterionAt (gaussChart ν p) p ↔
      fderiv ℝ Λ p = 0 ∧ (planarHessian Λ p).det < 0 ∧ iterDirDeriv η 2 Λ p ≠ 0 :=
  satisfiesPlanarBeaksCriterionAt_iff_of_identifier_null
    (isPlanarCorankOneAt_gaussChart hopen hp hνc hunit hΛ0 hdne) hΛ hη

/-! ### 5. Non-vacuity and separation witnesses for planar singularity criteria -/

private lemma planarGraph_corankOne_nullField {F : ℝ² → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFv0 : partialV F 0 = 0) :
    let g : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, F q]
    ContDiff ℝ ∞ g ∧ planarJacDet g = partialV F ∧ IsPlanarCorankOneAt g 0 ∧
    IsPlanarNullFieldAt g (partialV F) (fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)) 0 := by
  intro g
  let e0 : ℝ² := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : ℝ² := EuclideanSpace.single 1 (1 : ℝ)
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  have hfun : g = fun q : ℝ² ↦ P0 q • e0 + F q • e1 := by
    funext q; ext i; fin_cases i <;> simp [g, P0, e0, e1]
  have hg : ContDiff ℝ ∞ g := by
    rw [hfun]; exact (P0.contDiff.smul contDiff_const).add (hF.smul contDiff_const)
  have hjac : planarJacDet g = partialV F :=
    funext fun q ↦ planarJacDet_graph (hF.differentiable (by simp) q)
  have hcor : IsPlanarCorankOneAt g 0 := by
    refine ⟨by rw [hjac, hFv0], fun h0 ↦ ?_⟩
    have hU : partialU g 0 = toLp 2 ![1, partialU F 0] := by
      rw [hfun, partialU_add (P0.differentiableAt.fun_smul (differentiableAt_const _))
        ((hF.differentiable (by simp) 0).fun_smul (differentiableAt_const _)),
        partialU_smul P0.differentiableAt (differentiableAt_const _),
        partialU_smul (hF.differentiable (by simp) 0) (differentiableAt_const _),
        partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero]
      have hP0 : partialU P0 0 = 1 := by rw [partialU_def, P0.fderiv]; simp [P0]
      ext i; fin_cases i <;> simp [hP0, e0, e1]
    have hU0 : partialU g 0 = 0 := by simp [partialU_def, h0]
    have h01 := congrArg (fun v : ℝ² ↦ v 0) (hU.symm.trans hU0); simp at h01
  have hnull : IsPlanarNullFieldAt g (partialV F) (fun _ ↦ e1) 0 := by
    refine ⟨contDiffAt_const, fun h0 ↦ by
        have := congrArg (fun v : ℝ² ↦ v 1) h0; simp [e1] at this, ?_⟩
    filter_upwards with q hq
    rw [← partialV_def, hfun, partialV_add (P0.differentiableAt.fun_smul (differentiableAt_const _))
      ((hF.differentiable (by simp) q).fun_smul (differentiableAt_const _)),
      partialV_smul P0.differentiableAt (differentiableAt_const _),
      partialV_smul (hF.differentiable (by simp) q) (differentiableAt_const _),
      partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero]
    have hP0v : partialV P0 q = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
    rw [hP0v, hq, zero_smul, zero_smul, add_zero]
  exact ⟨hg, hjac, hcor, hnull⟩

/-- Positive witness for `SatisfiesPlanarCuspCriterionAt`: `planarCuspModel` satisfies the cusp
differential criterion at `0`. -/
theorem satisfiesPlanarCuspCriterionAt_planarCuspModel_zero :
    SatisfiesPlanarCuspCriterionAt planarCuspModel 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hF : ContDiff ℝ ∞ (fun q : ℝ² ↦ q 1 ^ 3 + q 0 * q 1) :=
    (P1.contDiff.pow 3).add (P0.contDiff.mul P1.contDiff)
  have hFv : partialV (fun q : ℝ² ↦ q 1 ^ 3 + q 0 * q 1) = fun q : ℝ² ↦ 3 * q 1 ^ 2 + q 0 := by
    funext q; rw [partialV_eq_deriv (hF.differentiable (by simp) q)]
    have h1 : (fun t : ℝ ↦ (toLp 2 ![q 0, t] : ℝ²) 1 ^ 3 + (toLp 2 ![q 0, t] : ℝ²) 0 *
        (toLp 2 ![q 0, t] : ℝ²) 1) = fun t ↦ t ^ 3 + q 0 * t := by funext t; simp
    rw [h1]
    exact ((hasDerivAt_pow 3 (q 1)).add ((hasDerivAt_id (q 1)).const_mul (q 0))).deriv.trans
      (by ring)
  obtain ⟨hg, hjac, hcor, hnull⟩ := planarGraph_corankOne_nullField hF (by rw [hFv]; simp)
  have hId : IsPlanarIdentifierAt planarCuspModel
      (partialV fun q : ℝ² ↦ q 1 ^ 3 + q 0 * q 1) 0 := by
    rw [← hjac]; exact isPlanarIdentifierAt_planarJacDet hg.contDiffAt
  let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)
  have hΛd : ∀ q : ℝ², DifferentiableAt ℝ (fun r : ℝ² ↦ 3 * r 1 ^ 2 + r 0) q := fun q ↦
    ((differentiableAt_const (3 : ℝ)).fun_mul (P1.differentiableAt.fun_pow 2)).fun_add
      P0.differentiableAt
  have hdΛ : fderiv ℝ (fun q : ℝ² ↦ 3 * q 1 ^ 2 + q 0) 0 ≠ 0 := by
    intro h0
    have hu : partialU (fun q : ℝ² ↦ 3 * q 1 ^ 2 + q 0) 0 = 0 := by rw [partialU_def, h0]; simp
    rw [partialU_eq_deriv (hΛd 0)] at hu
    have h1 : (fun t : ℝ ↦ 3 * (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 1 ^ 2 +
        (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 0) = id := by funext t; simp
    rw [h1] at hu; simp at hu
  have hη1 : dirDeriv η (fun q : ℝ² ↦ 3 * q 1 ^ 2 + q 0) = fun q : ℝ² ↦ 6 * q 1 := by
    funext q; rw [dirDeriv_def, ← partialV_def, partialV_eq_deriv (hΛd q)]
    have h1 : (fun t : ℝ ↦ 3 * (toLp 2 ![q 0, t] : ℝ²) 1 ^ 2 + (toLp 2 ![q 0, t] : ℝ²) 0) =
        fun t ↦ 3 * t ^ 2 + q 0 := by funext t; simp
    rw [h1]
    exact (((hasDerivAt_pow 2 (q 1)).const_mul (3 : ℝ)).add_const (q 0)).deriv.trans (by ring)
  have hη2 : iterDirDeriv η 2 (fun q : ℝ² ↦ 3 * q 1 ^ 2 + q 0) 0 = 6 := by
    rw [iterDirDeriv_succ, iterDirDeriv_one, hη1, dirDeriv_def, ← partialV_def]
    have hd : DifferentiableAt ℝ (fun r : ℝ² ↦ 6 * r 1) 0 :=
      (differentiableAt_const (6 : ℝ)).fun_mul P1.differentiableAt
    rw [partialV_eq_deriv hd]
    have h1 : (fun t : ℝ ↦ 6 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1) = fun t ↦ 6 * t := by
      funext t; simp
    rw [h1]; simp
  refine ⟨partialV (fun q : ℝ² ↦ q 1 ^ 3 + q 0 * q 1), η, hcor, hId, hnull,
    by rwa [hFv], by rw [hFv, hη1]; simp, by rw [hFv, hη2]; norm_num⟩

/-- Negative witness: the identity map on `ℝ²` does not satisfy the cusp criterion at `0`. -/
theorem not_satisfiesPlanarCuspCriterionAt_id_zero :
    ¬ SatisfiesPlanarCuspCriterionAt (id : ℝ² → ℝ²) 0 :=
  fun ⟨_, _, hcor, _⟩ ↦ not_isPlanarCorankOneAt_id hcor

/-- Positive witness for `SatisfiesPlanarSwallowtailCriterionAt`: `planarSwallowtailModel`
satisfies the swallowtail differential criterion at `0`. -/
theorem satisfiesPlanarSwallowtailCriterionAt_planarSwallowtailModel_zero :
    SatisfiesPlanarSwallowtailCriterionAt planarSwallowtailModel 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hF : ContDiff ℝ ∞ (fun q : ℝ² ↦ q 1 ^ 4 + q 0 * q 1) :=
    (P1.contDiff.pow 4).add (P0.contDiff.mul P1.contDiff)
  have hFv : partialV (fun q : ℝ² ↦ q 1 ^ 4 + q 0 * q 1) = fun q : ℝ² ↦ 4 * q 1 ^ 3 + q 0 := by
    funext q; rw [partialV_eq_deriv (hF.differentiable (by simp) q)]
    have h1 : (fun t : ℝ ↦ (toLp 2 ![q 0, t] : ℝ²) 1 ^ 4 + (toLp 2 ![q 0, t] : ℝ²) 0 *
        (toLp 2 ![q 0, t] : ℝ²) 1) = fun t ↦ t ^ 4 + q 0 * t := by funext t; simp
    rw [h1]
    exact ((hasDerivAt_pow 4 (q 1)).add ((hasDerivAt_id (q 1)).const_mul (q 0))).deriv.trans
      (by ring)
  obtain ⟨hg, hjac, hcor, hnull⟩ := planarGraph_corankOne_nullField hF (by rw [hFv]; simp)
  have hId : IsPlanarIdentifierAt planarSwallowtailModel
      (partialV fun q : ℝ² ↦ q 1 ^ 4 + q 0 * q 1) 0 := by
    rw [← hjac]; exact isPlanarIdentifierAt_planarJacDet hg.contDiffAt
  let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)
  have hΛd : ∀ q : ℝ², DifferentiableAt ℝ (fun r : ℝ² ↦ 4 * r 1 ^ 3 + r 0) q := fun q ↦
    ((differentiableAt_const (4 : ℝ)).fun_mul (P1.differentiableAt.fun_pow 3)).fun_add
      P0.differentiableAt
  have hdΛ : fderiv ℝ (fun q : ℝ² ↦ 4 * q 1 ^ 3 + q 0) 0 ≠ 0 := by
    intro h0
    have hu : partialU (fun q : ℝ² ↦ 4 * q 1 ^ 3 + q 0) 0 = 0 := by rw [partialU_def, h0]; simp
    rw [partialU_eq_deriv (hΛd 0)] at hu
    have h1 : (fun t : ℝ ↦ 4 * (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 1 ^ 3 +
        (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 0) = id := by funext t; simp
    rw [h1] at hu; simp at hu
  have hη1 : dirDeriv η (fun q : ℝ² ↦ 4 * q 1 ^ 3 + q 0) = fun q : ℝ² ↦ 12 * q 1 ^ 2 := by
    funext q; rw [dirDeriv_def, ← partialV_def, partialV_eq_deriv (hΛd q)]
    have h1 : (fun t : ℝ ↦ 4 * (toLp 2 ![q 0, t] : ℝ²) 1 ^ 3 + (toLp 2 ![q 0, t] : ℝ²) 0) =
        fun t ↦ 4 * t ^ 3 + q 0 := by funext t; simp
    rw [h1]
    exact (((hasDerivAt_pow 3 (q 1)).const_mul (4 : ℝ)).add_const (q 0)).deriv.trans (by ring)
  have hη2 : iterDirDeriv η 2 (fun q : ℝ² ↦ 4 * q 1 ^ 3 + q 0) = fun q : ℝ² ↦ 24 * q 1 := by
    funext q; rw [iterDirDeriv_succ, iterDirDeriv_one, hη1, dirDeriv_def, ← partialV_def]
    have hd : DifferentiableAt ℝ (fun r : ℝ² ↦ 12 * r 1 ^ 2) q :=
      (differentiableAt_const (12 : ℝ)).fun_mul (P1.differentiableAt.fun_pow 2)
    rw [partialV_eq_deriv hd]
    have h1 : (fun t : ℝ ↦ 12 * (toLp 2 ![q 0, t] : ℝ²) 1 ^ 2) = fun t ↦ 12 * t ^ 2 := by
      funext t; simp
    rw [h1]; exact ((hasDerivAt_pow 2 (q 1)).const_mul (12 : ℝ)).deriv.trans (by ring)
  have hη3 : iterDirDeriv η 3 (fun q : ℝ² ↦ 4 * q 1 ^ 3 + q 0) 0 = 24 := by
    rw [iterDirDeriv_succ, hη2, dirDeriv_def, ← partialV_def]
    have hd : DifferentiableAt ℝ (fun r : ℝ² ↦ 24 * r 1) 0 :=
      (differentiableAt_const (24 : ℝ)).fun_mul P1.differentiableAt
    rw [partialV_eq_deriv hd]
    have h1 : (fun t : ℝ ↦ 24 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1) = fun t ↦ 24 * t := by
      funext t; simp
    rw [h1]; simp
  refine ⟨partialV (fun q : ℝ² ↦ q 1 ^ 4 + q 0 * q 1), η, hcor, hId, hnull,
    by rwa [hFv], by rw [hFv, hη1]; simp, by rw [hFv, hη2]; simp, by rw [hFv, hη3]; norm_num⟩

/-- Negative witness: the identity map on `ℝ²` does not satisfy the swallowtail criterion at `0`. -/
theorem not_satisfiesPlanarSwallowtailCriterionAt_id_zero :
    ¬ SatisfiesPlanarSwallowtailCriterionAt (id : ℝ² → ℝ²) 0 :=
  fun ⟨_, _, hcor, _⟩ ↦ not_isPlanarCorankOneAt_id hcor

/-- Positive witness for `SatisfiesPlanarLipsCriterionAt`: `planarLipsModel`
`(u, v) ↦ (u, v^3 + u^2 v)` satisfies the lips differential criterion at `0`. -/
theorem satisfiesPlanarLipsCriterionAt_planarLipsModel_zero :
    SatisfiesPlanarLipsCriterionAt planarLipsModel 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hF : ContDiff ℝ ∞ (fun q : ℝ² ↦ q 1 ^ 3 + q 0 ^ 2 * q 1) :=
    (P1.contDiff.pow 3).add ((P0.contDiff.pow 2).mul P1.contDiff)
  have hFv : partialV (fun q : ℝ² ↦ q 1 ^ 3 + q 0 ^ 2 * q 1) =
      fun q : ℝ² ↦ 3 * q 1 ^ 2 + q 0 ^ 2 := by
    funext q; rw [partialV_eq_deriv (hF.differentiable (by simp) q)]
    have h1 : (fun t : ℝ ↦ (toLp 2 ![q 0, t] : ℝ²) 1 ^ 3 + (toLp 2 ![q 0, t] : ℝ²) 0 ^ 2 *
        (toLp 2 ![q 0, t] : ℝ²) 1) = fun t ↦ t ^ 3 + q 0 ^ 2 * t := by funext t; simp
    rw [h1]
    exact ((hasDerivAt_pow 3 (q 1)).add ((hasDerivAt_id (q 1)).const_mul (q 0 ^ 2))).deriv.trans
      (by ring)
  obtain ⟨hg, hjac, hcor, _⟩ := planarGraph_corankOne_nullField hF (by rw [hFv]; simp)
  have hId : IsPlanarIdentifierAt planarLipsModel
      (partialV fun q : ℝ² ↦ q 1 ^ 3 + q 0 ^ 2 * q 1) 0 := by
    rw [← hjac]; exact isPlanarIdentifierAt_planarJacDet hg.contDiffAt
  have hΛd : ∀ q : ℝ², DifferentiableAt ℝ (fun r : ℝ² ↦ 3 * r 1 ^ 2 + r 0 ^ 2) q := fun q ↦
    ((differentiableAt_const (3 : ℝ)).fun_mul (P1.differentiableAt.fun_pow 2)).fun_add
      (P0.differentiableAt.fun_pow 2)
  have hΛu : partialU (fun q : ℝ² ↦ 3 * q 1 ^ 2 + q 0 ^ 2) = fun q : ℝ² ↦ 2 * q 0 := by
    funext q; rw [partialU_eq_deriv (hΛd q)]
    have h1 : (fun t : ℝ ↦ 3 * (toLp 2 ![t, q 1] : ℝ²) 1 ^ 2 + (toLp 2 ![t, q 1] : ℝ²) 0 ^ 2) =
        fun t ↦ 3 * q 1 ^ 2 + t ^ 2 := by funext t; simp
    rw [h1]
    exact ((hasDerivAt_const (q 0) (3 * q 1 ^ 2)).add (hasDerivAt_pow 2 (q 0))).deriv.trans
      (by ring)
  have hΛv : partialV (fun q : ℝ² ↦ 3 * q 1 ^ 2 + q 0 ^ 2) = fun q : ℝ² ↦ 6 * q 1 := by
    funext q; rw [partialV_eq_deriv (hΛd q)]
    have h1 : (fun t : ℝ ↦ 3 * (toLp 2 ![q 0, t] : ℝ²) 1 ^ 2 + (toLp 2 ![q 0, t] : ℝ²) 0 ^ 2) =
        fun t ↦ 3 * t ^ 2 + q 0 ^ 2 := by funext t; simp
    rw [h1]
    exact (((hasDerivAt_pow 2 (q 1)).const_mul (3 : ℝ)).add_const (q 0 ^ 2)).deriv.trans (by ring)
  have hcrit : fderiv ℝ (fun q : ℝ² ↦ 3 * q 1 ^ 2 + q 0 ^ 2) 0 = 0 := by
    ext v; rw [fderiv_eq_partialU_add_partialV, hΛu, hΛv]; simp
  have hd0 : DifferentiableAt ℝ (fun q : ℝ² ↦ 2 * q 0) 0 :=
    (differentiableAt_const (2 : ℝ)).fun_mul P0.differentiableAt
  have hd1 : DifferentiableAt ℝ (fun q : ℝ² ↦ 6 * q 1) 0 :=
    (differentiableAt_const (6 : ℝ)).fun_mul P1.differentiableAt
  have hdet_pos : 0 < (planarHessian (fun q : ℝ² ↦ 3 * q 1 ^ 2 + q 0 ^ 2) 0).det := by
    rw [planarHessian_det_eq, hΛu, hΛv]
    have huu : partialU (fun q : ℝ² ↦ 2 * q 0) 0 = 2 := by
      rw [partialU_eq_deriv hd0]
      have h1 : (fun t : ℝ ↦ 2 * (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 0) = fun t ↦ 2 * t := by
        funext t; simp
      rw [h1]; simp
    have hvv : partialV (fun q : ℝ² ↦ 6 * q 1) 0 = 6 := by
      rw [partialV_eq_deriv hd1]
      have h1 : (fun t : ℝ ↦ 6 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1) = fun t ↦ 6 * t := by
        funext t; simp
      rw [h1]; simp
    have huv : partialU (fun q : ℝ² ↦ 6 * q 1) 0 = 0 := by
      rw [partialU_eq_deriv hd1]
      have h1 : (fun t : ℝ ↦ 6 * (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 1) = fun _ ↦ 0 := by
        funext t; simp
      rw [h1]; simp
    have hvu : partialV (fun q : ℝ² ↦ 2 * q 0) 0 = 0 := by
      rw [partialV_eq_deriv hd0]
      have h1 : (fun t : ℝ ↦ 2 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 0) = fun _ ↦ 0 := by
        funext t; simp
      rw [h1]; simp
    rw [huu, hvv, huv, hvu]; norm_num
  exact ⟨partialV (fun q : ℝ² ↦ q 1 ^ 3 + q 0 ^ 2 * q 1), hcor, hId, by rwa [hFv], by rwa [hFv]⟩

/-- Positive witness for `SatisfiesPlanarBeaksCriterionAt`: `planarBeaksModel` satisfies the beaks
differential criterion at `0`. -/
theorem satisfiesPlanarBeaksCriterionAt_planarBeaksModel_zero :
    SatisfiesPlanarBeaksCriterionAt planarBeaksModel 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hF : ContDiff ℝ ∞ (fun q : ℝ² ↦ q 1 ^ 3 - q 0 ^ 2 * q 1) :=
    (P1.contDiff.pow 3).sub ((P0.contDiff.pow 2).mul P1.contDiff)
  have hFv : partialV (fun q : ℝ² ↦ q 1 ^ 3 - q 0 ^ 2 * q 1) =
      fun q : ℝ² ↦ 3 * q 1 ^ 2 - q 0 ^ 2 := by
    funext q; rw [partialV_eq_deriv (hF.differentiable (by simp) q)]
    have h1 : (fun t : ℝ ↦ (toLp 2 ![q 0, t] : ℝ²) 1 ^ 3 - (toLp 2 ![q 0, t] : ℝ²) 0 ^ 2 *
        (toLp 2 ![q 0, t] : ℝ²) 1) = fun t ↦ t ^ 3 - q 0 ^ 2 * t := by funext t; simp
    rw [h1]
    exact ((hasDerivAt_pow 3 (q 1)).sub ((hasDerivAt_id (q 1)).const_mul (q 0 ^ 2))).deriv.trans
      (by ring)
  obtain ⟨hg, hjac, hcor, hnull⟩ := planarGraph_corankOne_nullField hF (by rw [hFv]; simp)
  have hId : IsPlanarIdentifierAt planarBeaksModel
      (partialV fun q : ℝ² ↦ q 1 ^ 3 - q 0 ^ 2 * q 1) 0 := by
    rw [← hjac]; exact isPlanarIdentifierAt_planarJacDet hg.contDiffAt
  let η : ℝ² → ℝ² := fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)
  have hΛd : ∀ q : ℝ², DifferentiableAt ℝ (fun r : ℝ² ↦ 3 * r 1 ^ 2 - r 0 ^ 2) q := fun q ↦
    ((differentiableAt_const (3 : ℝ)).fun_mul (P1.differentiableAt.fun_pow 2)).fun_sub
      (P0.differentiableAt.fun_pow 2)
  have hΛu : partialU (fun q : ℝ² ↦ 3 * q 1 ^ 2 - q 0 ^ 2) = fun q : ℝ² ↦ -2 * q 0 := by
    funext q; rw [partialU_eq_deriv (hΛd q)]
    have h1 : (fun t : ℝ ↦ 3 * (toLp 2 ![t, q 1] : ℝ²) 1 ^ 2 - (toLp 2 ![t, q 1] : ℝ²) 0 ^ 2) =
        fun t ↦ 3 * q 1 ^ 2 - t ^ 2 := by funext t; simp
    rw [h1]
    exact ((hasDerivAt_const (q 0) (3 * q 1 ^ 2)).sub (hasDerivAt_pow 2 (q 0))).deriv.trans
      (by ring)
  have hΛv : partialV (fun q : ℝ² ↦ 3 * q 1 ^ 2 - q 0 ^ 2) = fun q : ℝ² ↦ 6 * q 1 := by
    funext q; rw [partialV_eq_deriv (hΛd q)]
    have h1 : (fun t : ℝ ↦ 3 * (toLp 2 ![q 0, t] : ℝ²) 1 ^ 2 - (toLp 2 ![q 0, t] : ℝ²) 0 ^ 2) =
        fun t ↦ 3 * t ^ 2 - q 0 ^ 2 := by funext t; simp
    rw [h1]
    exact (((hasDerivAt_pow 2 (q 1)).const_mul (3 : ℝ)).sub_const (q 0 ^ 2)).deriv.trans (by ring)
  have hcrit : fderiv ℝ (fun q : ℝ² ↦ 3 * q 1 ^ 2 - q 0 ^ 2) 0 = 0 := by
    ext v; rw [fderiv_eq_partialU_add_partialV, hΛu, hΛv]; simp
  have hd0 : DifferentiableAt ℝ (fun q : ℝ² ↦ -2 * q 0) 0 :=
    (differentiableAt_const (-2 : ℝ)).fun_mul P0.differentiableAt
  have hd1 : DifferentiableAt ℝ (fun q : ℝ² ↦ 6 * q 1) 0 :=
    (differentiableAt_const (6 : ℝ)).fun_mul P1.differentiableAt
  have hvv : partialV (fun q : ℝ² ↦ 6 * q 1) 0 = 6 := by
    rw [partialV_eq_deriv hd1]
    have h1 : (fun t : ℝ ↦ 6 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1) = fun t ↦ 6 * t := by
      funext t; simp
    rw [h1]; simp
  have hdet_neg : (planarHessian (fun q : ℝ² ↦ 3 * q 1 ^ 2 - q 0 ^ 2) 0).det < 0 := by
    rw [planarHessian_det_eq, hΛu, hΛv, hvv]
    have huu : partialU (fun q : ℝ² ↦ -2 * q 0) 0 = -2 := by
      rw [partialU_eq_deriv hd0]
      have h1 : (fun t : ℝ ↦ -2 * (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 0) = fun t ↦ -2 * t := by
        funext t; simp
      rw [h1]; simp
    have huv : partialU (fun q : ℝ² ↦ 6 * q 1) 0 = 0 := by
      rw [partialU_eq_deriv hd1]
      have h1 : (fun t : ℝ ↦ 6 * (toLp 2 ![t, (0 : ℝ²) 1] : ℝ²) 1) = fun _ ↦ 0 := by
        funext t; simp
      rw [h1]; simp
    have hvu : partialV (fun q : ℝ² ↦ -2 * q 0) 0 = 0 := by
      rw [partialV_eq_deriv hd0]
      have h1 : (fun t : ℝ ↦ -2 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 0) = fun _ ↦ 0 := by
        funext t; simp
      rw [h1]; simp
    rw [huu, huv, hvu]; norm_num
  have hη2 : iterDirDeriv η 2 (fun q : ℝ² ↦ 3 * q 1 ^ 2 - q 0 ^ 2) 0 = 6 := by
    rw [iterDirDeriv_succ, iterDirDeriv_one]
    have h1 : dirDeriv η (fun q : ℝ² ↦ 3 * q 1 ^ 2 - q 0 ^ 2) = fun q : ℝ² ↦ 6 * q 1 := by
      funext q; rw [dirDeriv_def, ← partialV_def, hΛv]
    rw [h1, dirDeriv_def, ← partialV_def, hvv]
  refine ⟨partialV (fun q : ℝ² ↦ q 1 ^ 3 - q 0 ^ 2 * q 1), η, hcor, hId, hnull,
    by rwa [hFv], by rwa [hFv], by rw [hFv, hη2]; norm_num⟩

/-- Negative witness: the identity map on `ℝ²` does not satisfy the beaks criterion at `0`. -/
theorem not_satisfiesPlanarBeaksCriterionAt_id_zero :
    ¬ SatisfiesPlanarBeaksCriterionAt (id : ℝ² → ℝ²) 0 :=
  fun ⟨_, _, hcor, _⟩ ↦ not_isPlanarCorankOneAt_id hcor

end

end WaveFront
