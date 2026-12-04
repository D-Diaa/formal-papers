module

public import PaperLib.Geometry.Sphere.EquatorialFrame

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical Dual Curve, Frenet Identities, and Cap Boundary Benchmarks

Working on `E3 = EuclideanSpace ℝ (Fin 3)` and `S2 = Metric.sphere (0 : E3) 1`, this module
develops the differential-geometric Frenet and dual-curve identities for `C²` unit-speed spherical
curves `γ : ℝ → E3`:

1. **Dual curve and Frenet invariants**: `Geometry.Sphere.dualCurve` (`γ* = γ × γ'`),
   `Geometry.Sphere.geodesicCurvature3D` (`k_g = [γ, γ', γ'']`),
   `Geometry.Sphere.ambientCurvature3D` (`κ = ‖γ''‖`), and `Geometry.Sphere.binormal3D`
   (`B = κ⁻¹ • (γ' × γ'')`).
2. **Spherical Frenet and dual-curve identities (`Geometry.Sphere.spherical_frenet_dual`)**:
   - `⟪γ, γ'⟫ = 0`, `⟪γ, γ''⟫ = -1`, `1 ≤ κ`, `⟪γ', γ''⟫ = 0`;
   - `(γ*)' = γ × γ'' = -k_g • γ'`;
   - `γ* × (γ*)' = k_g • γ`;
   - `γ × γ' + γ* × (γ*)' = γ' × γ'' = κ • B`;
   - `κ² = 1 + k_g²`;
   together with integrated forms over `[0, ℓ]` (`Geometry.Sphere.integral_dualCurve_cross_deriv`,
   `Geometry.Sphere.integral_cross3_add_dualCurve`).
3. **Spherical cap boundary witness (`Geometry.Sphere.capBoundary`)**: exact `C^∞` unit-speed
   verification and curvature/centroid integral evaluations for the latitude circle at colatitude
   `ω ∈ (0, π / 2)` (`Geometry.Sphere.capBoundary_witness`).

## Main declarations

- `Geometry.Sphere.dualCurve`, `Geometry.Sphere.geodesicCurvature3D`,
  `Geometry.Sphere.ambientCurvature3D`, `Geometry.Sphere.binormal3D`
- `Geometry.Sphere.spherical_frenet_dual`, `Geometry.Sphere.integral_dualCurve_cross_deriv`,
  `Geometry.Sphere.integral_cross3_add_dualCurve`
- `Geometry.Sphere.capBoundary`, `Geometry.Sphere.capBoundary_witness`
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Topology

namespace Geometry.Sphere

/-! ### 1. Dual Curve and Spherical Frenet Invariants -/

section Definitions

/-- Dual curve `γ*(t) = γ(t) × γ'(t)` of a curve `γ : ℝ → E3`. -/
@[expose] def dualCurve (γ : ℝ → E3) (t : ℝ) : E3 :=
  cross3 (γ t) (deriv γ t)

/-- Definitional unfolding of `Geometry.Sphere.dualCurve`. -/
@[simp]
theorem dualCurve_def (γ : ℝ → E3) (t : ℝ) :
    dualCurve γ t = cross3 (γ t) (deriv γ t) := rfl

/-- Geodesic curvature `k_g(t) = [γ(t), γ'(t), γ''(t)]` of `γ : ℝ → E3`. -/
@[expose] def geodesicCurvature3D (γ : ℝ → E3) (t : ℝ) : ℝ :=
  tripleProd3 (γ t) (deriv γ t) (deriv (deriv γ) t)

/-- Definitional unfolding of `Geometry.Sphere.geodesicCurvature3D`. -/
theorem geodesicCurvature3D_def (γ : ℝ → E3) (t : ℝ) :
    geodesicCurvature3D γ t = tripleProd3 (γ t) (deriv γ t) (deriv (deriv γ) t) := rfl

/-- Ambient Euclidean curvature `κ(t) = ‖γ''(t)‖` of `γ : ℝ → E3`. -/
@[expose] def ambientCurvature3D (γ : ℝ → E3) (t : ℝ) : ℝ :=
  ‖deriv (deriv γ) t‖

/-- Definitional unfolding of `Geometry.Sphere.ambientCurvature3D`. -/
theorem ambientCurvature3D_def (γ : ℝ → E3) (t : ℝ) :
    ambientCurvature3D γ t = ‖deriv (deriv γ) t‖ := rfl

/-- Ambient Frenet binormal `B(t) = κ(t)⁻¹ • (γ'(t) × γ''(t))` of `γ : ℝ → E3`. -/
@[expose] def binormal3D (γ : ℝ → E3) (t : ℝ) : E3 :=
  (ambientCurvature3D γ t)⁻¹ • cross3 (deriv γ t) (deriv (deriv γ) t)

/-- Definitional unfolding of `Geometry.Sphere.binormal3D`. -/
theorem binormal3D_def (γ : ℝ → E3) (t : ℝ) :
    binormal3D γ t = (ambientCurvature3D γ t)⁻¹ • cross3 (deriv γ t) (deriv (deriv γ) t) := rfl

end Definitions

/-! ### 2. Pointwise and Integrated Spherical Frenet Identities -/

section FrenetIdentities

private lemma inner_self_deriv_near {γ : ℝ → E3} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖γ s‖ = 1) :
    ∀ᶠ s in 𝓝 t, ⟪γ s, deriv γ s⟫_ℝ = 0 := by
  filter_upwards [hγ.eventually (by decide), hunit.eventually_nhds] with s hs hs_unit
  have hd : HasDerivAt γ (deriv γ s) s := (hs.differentiableAt (by decide)).hasDerivAt
  have hsq : (fun x ↦ ⟪γ x, γ x⟫_ℝ) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hs_unit] with x hx
    rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hder := (hd.inner ℝ hd).deriv
  rw [hsq.deriv_eq, deriv_const] at hder
  linarith [real_inner_comm (deriv γ s) (γ s)]

private lemma inner_deriv_deriv_deriv_at {γ : ℝ → E3} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hspeed : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    ⟪deriv γ t, deriv (deriv γ) t⟫_ℝ = 0 := by
  have hd' : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv γ) t).differentiableAt
      one_ne_zero).hasDerivAt
  have hsq : (fun x ↦ ⟪deriv γ x, deriv γ x⟫_ℝ) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hspeed] with x hx
    rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hder := (hd'.inner ℝ hd').deriv
  rw [hsq.deriv_eq, deriv_const] at hder
  linarith [real_inner_comm (deriv (deriv γ) t) (deriv γ t)]

private lemma inner_self_deriv_deriv_at {γ : ℝ → E3} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖γ s‖ = 1)
    (hspeed : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    ⟪γ t, deriv (deriv γ) t⟫_ℝ = -1 := by
  have hd : HasDerivAt γ (deriv γ t) t := (hγ.differentiableAt (by decide)).hasDerivAt
  have hd' : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv γ) t).differentiableAt
      one_ne_zero).hasDerivAt
  have h0 : (fun s ↦ ⟪γ s, deriv γ s⟫_ℝ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := inner_self_deriv_near hγ hunit
  have hder := (hd.inner ℝ hd').deriv
  rw [h0.deriv_eq, deriv_const] at hder
  have hsp : ⟪deriv γ t, deriv γ t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hspeed.self_of_nhds, one_pow]
  linarith

private lemma deriv_deriv_expansion {γ : ℝ → E3} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hunit : ∀ᶠ s in 𝓝 t, ‖γ s‖ = 1)
    (hspeed : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    deriv (deriv γ) t = -γ t + geodesicCurvature3D γ t • dualCurve γ t := by
  have hg1 : ‖γ t‖ = 1 := hunit.self_of_nhds
  have hd1 : ‖deriv γ t‖ = 1 := hspeed.self_of_nhds
  have h01 : ⟪γ t, deriv γ t⟫_ℝ = 0 := (inner_self_deriv_near hγ hunit).self_of_nhds
  have hc1 : ‖dualCurve γ t‖ = 1 := by
    have hsq : ‖dualCurve γ t‖ ^ 2 = 1 := by
      rw [dualCurve_def, norm_sq_cross3, hg1, hd1, h01]; ring
    nlinarith [norm_nonneg (dualCurve γ t)]
  have ho : Orthonormal ℝ ![γ t, deriv γ t, dualCurve γ t] :=
    orthonormal_triple hg1 hd1 hc1 h01 (inner_self_cross3 _ _) (inner_cross3_self _ _)
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range ![γ t, deriv γ t, dualCurve γ t]) :=
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card ho.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  have hsum := (OrthonormalBasis.mk ho htop).sum_repr' (deriv (deriv γ) t)
  rw [Fin.sum_univ_three] at hsum
  simp only [OrthonormalBasis.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hsum
  have ha : ⟪γ t, deriv (deriv γ) t⟫_ℝ = -1 := inner_self_deriv_deriv_at hγ hunit hspeed
  have hb : ⟪deriv γ t, deriv (deriv γ) t⟫_ℝ = 0 := inner_deriv_deriv_deriv_at hγ hspeed
  have hc : ⟪dualCurve γ t, deriv (deriv γ) t⟫_ℝ = geodesicCurvature3D γ t := by
    rw [geodesicCurvature3D_def, tripleProd3_cyclic, tripleProd3_cyclic, tripleProd3_def,
      real_inner_comm, dualCurve_def]
  rw [ha, hb, hc, zero_smul, add_zero, neg_one_smul] at hsum
  exact hsum.symm

/-- **Spherical Frenet and dual-curve identities.** For any curve `γ : ℝ → E3` that is `C²` at `t`
and unit-speed on `S²` in a neighborhood of `t`, establishes all five Frenet and dual-curve
identities at `t`:
(a) `⟪γ t, γ' t⟫ = 0`, `⟪γ t, γ'' t⟫ = -1`, `1 ≤ κ(t)`, and `⟪γ' t, γ'' t⟫ = 0`;
(b) `HasDerivAt (dualCurve γ) (cross3 (γ t) (γ'' t)) t` and `(γ*)'(t) = -k_g(t) • γ'(t)`;
(c) `γ*(t) × (γ*)'(t) = k_g(t) • γ(t)`;
(d) `γ(t) × γ'(t) + γ*(t) × (γ*)'(t) = γ'(t) × γ''(t) = κ(t) • B(t)`;
(e) `κ(t)² = 1 + k_g(t)²`. -/
theorem spherical_frenet_dual {γ : ℝ → E3} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t)
    (hunit : ∀ᶠ s in 𝓝 t, ‖γ s‖ = 1)
    (hspeed : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    (⟪γ t, deriv γ t⟫_ℝ = 0 ∧
      ⟪γ t, deriv (deriv γ) t⟫_ℝ = -1 ∧
      1 ≤ ambientCurvature3D γ t ∧
      ⟪deriv γ t, deriv (deriv γ) t⟫_ℝ = 0) ∧
    (HasDerivAt (dualCurve γ) (cross3 (γ t) (deriv (deriv γ) t)) t ∧
      deriv (dualCurve γ) t = (-geodesicCurvature3D γ t) • deriv γ t) ∧
    cross3 (dualCurve γ t) (deriv (dualCurve γ) t) = geodesicCurvature3D γ t • γ t ∧
    (cross3 (γ t) (deriv γ t) + cross3 (dualCurve γ t) (deriv (dualCurve γ) t) =
        cross3 (deriv γ t) (deriv (deriv γ) t) ∧
      cross3 (deriv γ t) (deriv (deriv γ) t) = ambientCurvature3D γ t • binormal3D γ t) ∧
    ambientCurvature3D γ t ^ 2 = 1 + geodesicCurvature3D γ t ^ 2 := by
  have hg1 : ‖γ t‖ = 1 := hunit.self_of_nhds
  have hd1 : ‖deriv γ t‖ = 1 := hspeed.self_of_nhds
  have h01 : ⟪γ t, deriv γ t⟫_ℝ = 0 := (inner_self_deriv_near hγ hunit).self_of_nhds
  have h10 : ⟪deriv γ t, γ t⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have h02 : ⟪γ t, deriv (deriv γ) t⟫_ℝ = -1 := inner_self_deriv_deriv_at hγ hunit hspeed
  have h12 : ⟪deriv γ t, deriv (deriv γ) t⟫_ℝ = 0 := inner_deriv_deriv_deriv_at hγ hspeed
  have hκ1 : 1 ≤ ambientCurvature3D γ t := by
    have hcs := abs_real_inner_le_norm (γ t) (deriv (deriv γ) t)
    rw [h02, abs_neg, abs_one, hg1, one_mul] at hcs
    exact hcs
  have hκ0 : ambientCurvature3D γ t ≠ 0 := by linarith
  have hexp : deriv (deriv γ) t = -γ t + geodesicCurvature3D γ t • dualCurve γ t :=
    deriv_deriv_expansion hγ hunit hspeed
  have hd_at : HasDerivAt γ (deriv γ t) t := (hγ.differentiableAt (by decide)).hasDerivAt
  have hd'_at : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv γ) t).differentiableAt
      one_ne_zero).hasDerivAt
  have hdual_at : HasDerivAt (dualCurve γ) (cross3 (γ t) (deriv (deriv γ) t)) t := by
    have hcr := hasDerivAt_cross3 hd_at hd'_at
    rwa [cross3_self, zero_add] at hcr
  have hdual_deriv : deriv (dualCurve γ) t = (-geodesicCurvature3D γ t) • deriv γ t := by
    rw [hdual_at.deriv, hexp, cross3_add_right, cross3_neg_right, cross3_self, neg_zero, zero_add,
      cross3_smul_right, dualCurve_def, cross3_cross3, h01, real_inner_self_eq_norm_sq, hg1,
      one_pow, one_smul, zero_smul, zero_sub, smul_neg, neg_smul]
  have hdual_cross :
      cross3 (dualCurve γ t) (deriv (dualCurve γ) t) = geodesicCurvature3D γ t • γ t := by
    rw [hdual_deriv, cross3_smul_right, dualCurve_def, cross3_cross3_left, h01,
      real_inner_self_eq_norm_sq, hd1, one_pow, one_smul, zero_smul, zero_sub]
    module
  have hbin_eq : cross3 (deriv γ t) (deriv (deriv γ) t) =
      ambientCurvature3D γ t • binormal3D γ t := by
    rw [binormal3D_def, smul_smul, mul_inv_cancel₀ hκ0, one_smul]
  have hadd_eq : cross3 (γ t) (deriv γ t) + cross3 (dualCurve γ t) (deriv (dualCurve γ) t) =
      cross3 (deriv γ t) (deriv (deriv γ) t) := by
    rw [hdual_cross]
    conv_rhs => rw [hexp]
    rw [cross3_add_right, cross3_neg_right, cross3_smul_right, dualCurve_def, cross3_cross3,
      real_inner_self_eq_norm_sq, hd1, one_pow, one_smul, h10, zero_smul, sub_zero,
      cross3_anticomm (γ t) (deriv γ t), neg_neg]
  have hc1 : ‖dualCurve γ t‖ = 1 := by
    have hsq : ‖dualCurve γ t‖ ^ 2 = 1 := by
      rw [dualCurve_def, norm_sq_cross3, hg1, hd1, h01]; ring
    nlinarith [norm_nonneg (dualCurve γ t)]
  have hκ_sq : ambientCurvature3D γ t ^ 2 = 1 + geodesicCurvature3D γ t ^ 2 := by
    rw [ambientCurvature3D_def, hexp, norm_add_sq_real, inner_neg_left, real_inner_smul_right,
      dualCurve_def, inner_self_cross3, mul_zero, neg_zero, mul_zero, add_zero, norm_neg,
      norm_smul, hg1, ← dualCurve_def, hc1, mul_one, one_pow, Real.norm_eq_abs, sq_abs]
  exact ⟨⟨h01, h02, hκ1, h12⟩, ⟨hdual_at, hdual_deriv⟩, hdual_cross, ⟨hadd_eq, hbin_eq⟩, hκ_sq⟩

/-- Integrated dual-curve cross-derivative formula over `[0, ℓ]` for a `C²` unit-speed
spherical curve. -/
theorem integral_dualCurve_cross_deriv {γ : ℝ → E3} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) ℓ, ContDiffAt ℝ 2 γ t)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) ℓ, ∀ᶠ s in 𝓝 t, ‖γ s‖ = 1)
    (hspeed : ∀ t ∈ Set.Icc (0 : ℝ) ℓ, ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    ∫ t in (0 : ℝ)..ℓ, cross3 (dualCurve γ t) (deriv (dualCurve γ) t) =
      ∫ t in (0 : ℝ)..ℓ, geodesicCurvature3D γ t • γ t := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hℓ] at ht
  exact (spherical_frenet_dual (hγ t ht) (hunit t ht) (hspeed t ht)).2.2.1

/-- Integrated spherical Frenet sum identity over `[0, ℓ]`:
`∫ γ × γ' + ∫ γ* × (γ*)' = ∫ κ B`. -/
theorem integral_cross3_add_dualCurve {γ : ℝ → E3} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ : ∀ t ∈ Set.Icc (0 : ℝ) ℓ, ContDiffAt ℝ 2 γ t)
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) ℓ, ∀ᶠ s in 𝓝 t, ‖γ s‖ = 1)
    (hspeed : ∀ t ∈ Set.Icc (0 : ℝ) ℓ, ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    (∫ t in (0 : ℝ)..ℓ, cross3 (γ t) (deriv γ t)) +
        (∫ t in (0 : ℝ)..ℓ, cross3 (dualCurve γ t) (deriv (dualCurve γ) t)) =
      ∫ t in (0 : ℝ)..ℓ, ambientCurvature3D γ t • binormal3D γ t := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) ℓ,
      cross3 (γ t) (deriv γ t) + cross3 (dualCurve γ t) (deriv (dualCurve γ) t) =
        ambientCurvature3D γ t • binormal3D γ t := fun t ht ↦ by
    rw [uIcc_of_le hℓ] at ht
    have hsf := spherical_frenet_dual (hγ t ht) (hunit t ht) (hspeed t ht)
    exact hsf.2.2.2.1.1.trans hsf.2.2.2.1.2
  have hcont_γ : ContinuousOn γ (Set.Icc 0 ℓ) :=
    fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt
  have hcont_d1 : ContinuousOn (deriv γ) (Set.Icc 0 ℓ) := fun t ht ↦
    ((hγ t ht).derivWithin (by norm_num) :
      ContDiffAt ℝ 1 (deriv γ) t).continuousAt.continuousWithinAt
  have hcont_d2 : ContinuousOn (deriv (deriv γ)) (Set.Icc 0 ℓ) := fun t ht ↦ by
    have hd1 : ContDiffAt ℝ 1 (deriv γ) t := (hγ t ht).derivWithin (by norm_num)
    exact (hd1.derivWithin (by norm_num) :
      ContDiffAt ℝ 0 (deriv (deriv γ)) t).continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn (fun t ↦ cross3 (γ t) (deriv γ t)) (Set.Icc 0 ℓ) :=
    continuous_cross3.comp_continuousOn (hcont_γ.prodMk hcont_d1)
  have hcont_ddual : ContinuousOn (fun t ↦ deriv (dualCurve γ) t) (Set.Icc 0 ℓ) := by
    refine ContinuousOn.congr (continuous_cross3.comp_continuousOn (hcont_γ.prodMk hcont_d2)) ?_
    exact fun t ht ↦ (spherical_frenet_dual (hγ t ht) (hunit t ht) (hspeed t ht)).2.1.1.deriv
  have hcont2 :
      ContinuousOn (fun t ↦ cross3 (dualCurve γ t) (deriv (dualCurve γ) t)) (Set.Icc 0 ℓ) :=
    continuous_cross3.comp_continuousOn (hcont1.prodMk hcont_ddual)
  have hi1 : IntervalIntegrable (fun t ↦ cross3 (γ t) (deriv γ t)) volume 0 ℓ :=
    hcont1.intervalIntegrable_of_Icc hℓ
  have hi2 :
      IntervalIntegrable (fun t ↦ cross3 (dualCurve γ t) (deriv (dualCurve γ) t)) volume 0 ℓ :=
    hcont2.intervalIntegrable_of_Icc hℓ
  rw [← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_congr hcongr

end FrenetIdentities

/-! ### 3. Spherical Cap Boundary Benchmark -/

section CapBenchmark

/-- Unit-speed counterclockwise boundary circle of the closed spherical cap of colatitude `ω`
around `stdBasisS2 2`. -/
@[expose] def capBoundary (ω t : ℝ) : E3 :=
  (Real.sin ω * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
    (Real.sin ω * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3) +
    Real.cos ω • (stdBasisS2 2 : E3)

/-- Definitional unfolding of `Geometry.Sphere.capBoundary`. -/
theorem capBoundary_def (ω t : ℝ) :
    capBoundary ω t =
      (Real.sin ω * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
        (Real.sin ω * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3) +
        Real.cos ω • (stdBasisS2 2 : E3) := rfl

private lemma inner_stdBasis_eq {i j : Fin 3} (hij : i ≠ j) :
    ⟪(stdBasisS2 i : E3), (stdBasisS2 j : E3)⟫_ℝ = 0 := by
  simp [coe_stdBasisS2, EuclideanSpace.inner_single_right, hij]

private lemma inner_stdBasis_self (i : Fin 3) :
    ⟪(stdBasisS2 i : E3), (stdBasisS2 i : E3)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

private lemma norm_sq_lincomb_stdBasis (a b c : ℝ) :
    ‖a • (stdBasisS2 0 : E3) + b • (stdBasisS2 1 : E3) + c • (stdBasisS2 2 : E3)‖ ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 := by
  have h01 := inner_stdBasis_eq (i := 0) (j := 1) (by decide)
  have h02 := inner_stdBasis_eq (i := 0) (j := 2) (by decide)
  have h12 := inner_stdBasis_eq (i := 1) (j := 2) (by decide)
  rw [norm_add_sq_real, norm_add_sq_real,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    h01, h02, h12, norm_smul, norm_smul, norm_smul,
    norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, mul_one,
    sq_abs, sq_abs, sq_abs]
  ring

private lemma hasDerivAt_div_sin {ω : ℝ} (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s / Real.sin ω) (Real.sin ω)⁻¹ t := by
  have h := (hasDerivAt_id' t).div_const (Real.sin ω)
  rwa [one_div] at h

private lemma hasDerivAt_cos_div_sin (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (s / Real.sin ω))
      (-(Real.sin ω)⁻¹ * Real.sin (t / Real.sin ω)) t := by
  have h := (Real.hasDerivAt_cos (t / Real.sin ω)).scomp t (hasDerivAt_div_sin (ω := ω) t)
  exact h.congr_deriv (by rw [smul_eq_mul]; ring)

private lemma hasDerivAt_sin_div_sin (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (s / Real.sin ω))
      ((Real.sin ω)⁻¹ * Real.cos (t / Real.sin ω)) t := by
  have h := (Real.hasDerivAt_sin (t / Real.sin ω)).scomp t (hasDerivAt_div_sin (ω := ω) t)
  exact h.congr_deriv (by rw [smul_eq_mul])

/-- Exact derivative of `capBoundary ω` when `Real.sin ω ≠ 0`. -/
theorem hasDerivAt_capBoundary {ω : ℝ} (hsin : Real.sin ω ≠ 0) (t : ℝ) :
    HasDerivAt (capBoundary ω)
      ((-Real.sin (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
        Real.cos (t / Real.sin ω) • (stdBasisS2 1 : E3)) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ Real.sin ω * Real.cos (s / Real.sin ω))
      (-Real.sin (t / Real.sin ω)) t :=
    ((hasDerivAt_cos_div_sin ω t).const_mul (Real.sin ω)).congr_deriv (by field_simp)
  have hs : HasDerivAt (fun s : ℝ ↦ Real.sin ω * Real.sin (s / Real.sin ω))
      (Real.cos (t / Real.sin ω)) t :=
    ((hasDerivAt_sin_div_sin ω t).const_mul (Real.sin ω)).congr_deriv (by field_simp)
  exact ((hc.smul_const (stdBasisS2 0 : E3)).add
    (hs.smul_const (stdBasisS2 1 : E3))).add_const (Real.cos ω • (stdBasisS2 2 : E3))

/-- Smoothness (`C^∞`) of `capBoundary ω`. -/
theorem contDiff_capBoundary (ω : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (capBoundary ω) := by
  unfold capBoundary
  fun_prop

/-- Unit sphere and unit speed identities along `capBoundary ω`. -/
theorem norm_capBoundary {ω : ℝ} (hsin : Real.sin ω ≠ 0) (t : ℝ) :
    ‖capBoundary ω t‖ = 1 ∧ ‖deriv (capBoundary ω) t‖ = 1 := by
  have hn1 : ‖capBoundary ω t‖ = 1 := by
    have hsq : ‖capBoundary ω t‖ ^ 2 = 1 := by
      rw [capBoundary_def, norm_sq_lincomb_stdBasis]
      nlinarith [Real.sin_sq_add_cos_sq (t / Real.sin ω), Real.sin_sq_add_cos_sq ω]
    nlinarith [norm_nonneg (capBoundary ω t)]
  have hn2 : ‖deriv (capBoundary ω) t‖ = 1 := by
    have hsq : ‖deriv (capBoundary ω) t‖ ^ 2 = 1 := by
      rw [(hasDerivAt_capBoundary hsin t).deriv,
        show (-Real.sin (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
            Real.cos (t / Real.sin ω) • (stdBasisS2 1 : E3) =
          (-Real.sin (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
            Real.cos (t / Real.sin ω) • (stdBasisS2 1 : E3) +
            (0 : ℝ) • (stdBasisS2 2 : E3) by simp,
        norm_sq_lincomb_stdBasis]
      nlinarith [Real.sin_sq_add_cos_sq (t / Real.sin ω)]
    nlinarith [norm_nonneg (deriv (capBoundary ω) t)]
  exact ⟨hn1, hn2⟩

/-- Explicit curvature, dual cross-integral, and geodesic curvature benchmark for the cap
boundary `capBoundary ω` (`0 < ω < π / 2`, `ℓ = 2 * π * sin ω`). -/
theorem capBoundary_witness {ω : ℝ} (hω0 : 0 < ω) (hωpi : ω < Real.pi / 2) :
    let ℓ : ℝ := 2 * Real.pi * Real.sin ω
    capBoundary ω 0 = capBoundary ω ℓ ∧
      (∀ t : ℝ, ‖capBoundary ω t‖ = 1 ∧ ‖deriv (capBoundary ω) t‖ = 1) ∧
      (∀ t : ℝ, geodesicCurvature3D (capBoundary ω) t = Real.cos ω / Real.sin ω) ∧
      (∀ t : ℝ, ambientCurvature3D (capBoundary ω) t = (Real.sin ω)⁻¹) ∧
      (∫ t in (0 : ℝ)..ℓ, cross3 (capBoundary ω t) (deriv (capBoundary ω) t)) =
        (2 * Real.pi * Real.sin ω ^ 2) • (stdBasisS2 2 : E3) ∧
      (∫ t in (0 : ℝ)..ℓ, geodesicCurvature3D (capBoundary ω) t • capBoundary ω t) =
        (2 * Real.pi * Real.cos ω ^ 2) • (stdBasisS2 2 : E3) := by
  intro ℓ
  have hsin_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω0 (by linarith [Real.pi_pos])
  have hsin : Real.sin ω ≠ 0 := hsin_pos.ne'
  have hclosed : capBoundary ω 0 = capBoundary ω ℓ := by
    simp only [capBoundary, ℓ, zero_div, mul_div_cancel_right₀ _ hsin, Real.cos_zero,
      Real.sin_zero, Real.cos_two_pi, Real.sin_two_pi]
  have hnorm : ∀ t : ℝ, ‖capBoundary ω t‖ = 1 ∧ ‖deriv (capBoundary ω) t‖ = 1 :=
    norm_capBoundary hsin
  have hd_eq : deriv (capBoundary ω) = fun t ↦
      (-Real.sin (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
        Real.cos (t / Real.sin ω) • (stdBasisS2 1 : E3) :=
    funext fun t ↦ (hasDerivAt_capBoundary hsin t).deriv
  have hd2_at (t : ℝ) : HasDerivAt (deriv (capBoundary ω))
      ((-(Real.sin ω)⁻¹ * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
        (-(Real.sin ω)⁻¹ * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3)) t := by
    rw [hd_eq]
    have hc1 : HasDerivAt (fun s : ℝ ↦ -Real.sin (s / Real.sin ω))
        (-(Real.sin ω)⁻¹ * Real.cos (t / Real.sin ω)) t :=
      (hasDerivAt_sin_div_sin ω t).neg.congr_deriv (by ring)
    have hc2 := hasDerivAt_cos_div_sin ω t
    exact (hc1.smul_const (stdBasisS2 0 : E3)).add (hc2.smul_const (stdBasisS2 1 : E3))
  have hcr01 : cross3 (stdBasisS2 0 : E3) (stdBasisS2 1 : E3) = (stdBasisS2 2 : E3) := by
    rw [← coe_orthBasisFrame_stdBasisS2_two_zero, ← coe_orthBasisFrame_stdBasisS2_two_one,
      cross3_orthBasisFrame]
  have hcr12 : cross3 (stdBasisS2 1 : E3) (stdBasisS2 2 : E3) = (stdBasisS2 0 : E3) := by
    calc cross3 (stdBasisS2 1 : E3) (stdBasisS2 2 : E3)
        = cross3 (stdBasisS2 1 : E3) (cross3 (stdBasisS2 0 : E3) (stdBasisS2 1 : E3)) := by
          rw [hcr01]
      _ = (stdBasisS2 0 : E3) := by
          rw [cross3_cross3, inner_stdBasis_self, inner_stdBasis_eq (by decide), one_smul,
            zero_smul, sub_zero]
  have hcr20 : cross3 (stdBasisS2 2 : E3) (stdBasisS2 0 : E3) = (stdBasisS2 1 : E3) := by
    rw [← coe_orthBasisFrame_stdBasisS2_two_zero, ← coe_orthBasisFrame_stdBasisS2_two_one,
      cross3_pole_orthBasisFrame_zero]
  have hcr10 : cross3 (stdBasisS2 1 : E3) (stdBasisS2 0 : E3) = -(stdBasisS2 2 : E3) := by
    rw [cross3_anticomm, hcr01]
  have hcr21 : cross3 (stdBasisS2 2 : E3) (stdBasisS2 1 : E3) = -(stdBasisS2 0 : E3) := by
    rw [cross3_anticomm, hcr12]
  have hcross_fn (t : ℝ) :
      cross3 (capBoundary ω t) (deriv (capBoundary ω) t) =
        (-Real.cos ω * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
          (-Real.cos ω * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3) +
          Real.sin ω • (stdBasisS2 2 : E3) := by
    rw [capBoundary_def, hd_eq, cross3_add_left, cross3_add_left,
      cross3_add_right, cross3_add_right, cross3_add_right,
      cross3_smul_left, cross3_smul_left, cross3_smul_left,
      cross3_smul_left, cross3_smul_left, cross3_smul_left,
      cross3_smul_right, cross3_smul_right, cross3_smul_right,
      cross3_smul_right, cross3_smul_right, cross3_smul_right,
      cross3_self, cross3_self, hcr01, hcr10, hcr20, hcr21,
      smul_zero, smul_zero, smul_zero, smul_zero]
    have hsc := Real.sin_sq_add_cos_sq (t / Real.sin ω)
    calc (0 : E3) + (Real.sin ω * Real.cos (t / Real.sin ω)) •
            (Real.cos (t / Real.sin ω) • (stdBasisS2 2 : E3)) +
          ((Real.sin ω * Real.sin (t / Real.sin ω)) •
              ((-Real.sin (t / Real.sin ω)) • -(stdBasisS2 2 : E3)) + 0) +
          (Real.cos ω • ((-Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3)) +
            Real.cos ω • (Real.cos (t / Real.sin ω) • -(stdBasisS2 0 : E3)))
        = (-Real.cos ω * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
            (-Real.cos ω * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3) +
            (Real.sin ω * (Real.sin (t / Real.sin ω) ^ 2 +
              Real.cos (t / Real.sin ω) ^ 2)) • (stdBasisS2 2 : E3) := by module
      _ = _ := by rw [hsc, mul_one]
  have hkg (t : ℝ) : geodesicCurvature3D (capBoundary ω) t = Real.cos ω / Real.sin ω := by
    rw [geodesicCurvature3D_def, tripleProd3_cyclic, tripleProd3_cyclic, tripleProd3_def,
      real_inner_comm, hcross_fn, (hd2_at t).deriv]
    rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      inner_stdBasis_self, inner_stdBasis_self, inner_stdBasis_eq (by decide),
      inner_stdBasis_eq (by decide), inner_stdBasis_eq (by decide), inner_stdBasis_eq (by decide)]
    have hsc := Real.sin_sq_add_cos_sq (t / Real.sin ω)
    calc (-Real.cos ω * Real.cos (t / Real.sin ω)) *
            ((-(Real.sin ω)⁻¹ * Real.cos (t / Real.sin ω)) * 1) +
          (-Real.cos ω * Real.cos (t / Real.sin ω)) *
            ((-(Real.sin ω)⁻¹ * Real.sin (t / Real.sin ω)) * 0) +
          ((-Real.cos ω * Real.sin (t / Real.sin ω)) *
            ((-(Real.sin ω)⁻¹ * Real.cos (t / Real.sin ω)) * 0) +
          (-Real.cos ω * Real.sin (t / Real.sin ω)) *
            ((-(Real.sin ω)⁻¹ * Real.sin (t / Real.sin ω)) * 1)) +
          (Real.sin ω * ((-(Real.sin ω)⁻¹ * Real.cos (t / Real.sin ω)) * 0) +
            Real.sin ω * ((-(Real.sin ω)⁻¹ * Real.sin (t / Real.sin ω)) * 0))
        = (Real.cos ω / Real.sin ω) *
            (Real.sin (t / Real.sin ω) ^ 2 + Real.cos (t / Real.sin ω) ^ 2) := by
          rw [div_eq_mul_inv]; ring
      _ = Real.cos ω / Real.sin ω := by rw [hsc, mul_one]
  have hκ (t : ℝ) : ambientCurvature3D (capBoundary ω) t = (Real.sin ω)⁻¹ := by
    rw [ambientCurvature3D_def, (hd2_at t).deriv]
    have hsq : ‖(-(Real.sin ω)⁻¹ * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
        (-(Real.sin ω)⁻¹ * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3)‖ ^ 2 =
        (Real.sin ω)⁻¹ ^ 2 := by
      rw [show (-(Real.sin ω)⁻¹ * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
            (-(Real.sin ω)⁻¹ * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3) =
          (-(Real.sin ω)⁻¹ * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3) +
            (-(Real.sin ω)⁻¹ * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3) +
            (0 : ℝ) • (stdBasisS2 2 : E3) by simp,
        norm_sq_lincomb_stdBasis]
      nlinarith [Real.sin_sq_add_cos_sq (t / Real.sin ω)]
    exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hsin_pos.le)).mp hsq
  have hcos_int : ∫ t in (0 : ℝ)..ℓ, Real.cos (t / Real.sin ω) = 0 := by
    have hd_s (t : ℝ) : HasDerivAt (fun s ↦ Real.sin ω * Real.sin (s / Real.sin ω))
        (Real.cos (t / Real.sin ω)) t :=
      ((hasDerivAt_sin_div_sin ω t).const_mul (Real.sin ω)).congr_deriv (by field_simp)
    have hcont : Continuous fun t : ℝ ↦ Real.cos (t / Real.sin ω) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_s t)
      (hcont.intervalIntegrable _ _)]
    simp [ℓ, hsin]
  have hsin_int : ∫ t in (0 : ℝ)..ℓ, Real.sin (t / Real.sin ω) = 0 := by
    have hd_c (t : ℝ) : HasDerivAt (fun s ↦ (-Real.sin ω) * Real.cos (s / Real.sin ω))
        (Real.sin (t / Real.sin ω)) t :=
      ((hasDerivAt_cos_div_sin ω t).const_mul (-Real.sin ω)).congr_deriv (by field_simp)
    have hcont : Continuous fun t : ℝ ↦ Real.sin (t / Real.sin ω) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_c t)
      (hcont.intervalIntegrable _ _)]
    simp [ℓ, hsin]
  have hic0 : IntervalIntegrable (fun t : ℝ ↦
      (-Real.cos ω * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3)) volume 0 ℓ :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (-Real.cos ω * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3)).intervalIntegrable _ _
  have hic1 : IntervalIntegrable (fun t : ℝ ↦
      (-Real.cos ω * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3)) volume 0 ℓ :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (-Real.cos ω * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3)).intervalIntegrable _ _
  have hic2 : IntervalIntegrable (fun _ : ℝ ↦ Real.sin ω • (stdBasisS2 2 : E3)) volume 0 ℓ :=
    continuous_const.intervalIntegrable _ _
  have hint_cross :
      ∫ t in (0 : ℝ)..ℓ, cross3 (capBoundary ω t) (deriv (capBoundary ω) t) =
        (2 * Real.pi * Real.sin ω ^ 2) • (stdBasisS2 2 : E3) := by
    simp_rw [hcross_fn]
    rw [intervalIntegral.integral_add (hic0.add hic1) hic2,
      intervalIntegral.integral_add hic0 hic1]
    have hz0 : ∫ t in (0 : ℝ)..ℓ,
        (-Real.cos ω * Real.cos (t / Real.sin ω)) • (stdBasisS2 0 : E3) = 0 := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
        hcos_int, mul_zero, zero_smul]
    have hz1 : ∫ t in (0 : ℝ)..ℓ,
        (-Real.cos ω * Real.sin (t / Real.sin ω)) • (stdBasisS2 1 : E3) = 0 := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
        hsin_int, mul_zero, zero_smul]
    rw [hz0, hz1, zero_add, zero_add, intervalIntegral.integral_const, sub_zero, smul_smul]
    congr 1; simp only [ℓ]; ring
  have hint_kg :
      ∫ t in (0 : ℝ)..ℓ, geodesicCurvature3D (capBoundary ω) t • capBoundary ω t =
        (2 * Real.pi * Real.cos ω ^ 2) • (stdBasisS2 2 : E3) := by
    simp_rw [hkg, capBoundary_def, smul_add, smul_smul]
    have h0 : IntervalIntegrable (fun t : ℝ ↦
        ((Real.cos ω / Real.sin ω) * (Real.sin ω * Real.cos (t / Real.sin ω))) •
          (stdBasisS2 0 : E3)) volume 0 ℓ :=
      (by fun_prop : Continuous fun t : ℝ ↦
        ((Real.cos ω / Real.sin ω) * (Real.sin ω * Real.cos (t / Real.sin ω))) •
          (stdBasisS2 0 : E3)).intervalIntegrable _ _
    have h1 : IntervalIntegrable (fun t : ℝ ↦
        ((Real.cos ω / Real.sin ω) * (Real.sin ω * Real.sin (t / Real.sin ω))) •
          (stdBasisS2 1 : E3)) volume 0 ℓ :=
      (by fun_prop : Continuous fun t : ℝ ↦
        ((Real.cos ω / Real.sin ω) * (Real.sin ω * Real.sin (t / Real.sin ω))) •
          (stdBasisS2 1 : E3)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun _ : ℝ ↦
        ((Real.cos ω / Real.sin ω) * Real.cos ω) • (stdBasisS2 2 : E3)) volume 0 ℓ :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1]
    have hz0 : ∫ t in (0 : ℝ)..ℓ,
        ((Real.cos ω / Real.sin ω) * (Real.sin ω * Real.cos (t / Real.sin ω))) •
          (stdBasisS2 0 : E3) = 0 := by
      rw [intervalIntegral.integral_smul_const]
      simp_rw [← mul_assoc]
      rw [intervalIntegral.integral_const_mul, hcos_int, mul_zero, zero_smul]
    have hz1 : ∫ t in (0 : ℝ)..ℓ,
        ((Real.cos ω / Real.sin ω) * (Real.sin ω * Real.sin (t / Real.sin ω))) •
          (stdBasisS2 1 : E3) = 0 := by
      rw [intervalIntegral.integral_smul_const]
      simp_rw [← mul_assoc]
      rw [intervalIntegral.integral_const_mul, hsin_int, mul_zero, zero_smul]
    rw [hz0, hz1, zero_add, zero_add, intervalIntegral.integral_const, sub_zero, smul_smul]
    congr 1
    simp only [ℓ]
    field_simp
  exact ⟨hclosed, hnorm, hkg, hκ, hint_cross, hint_kg⟩

end CapBenchmark

end Geometry.Sphere

end
