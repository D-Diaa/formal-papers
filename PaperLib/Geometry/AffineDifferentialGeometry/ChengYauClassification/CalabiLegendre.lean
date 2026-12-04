module

public import PaperLib.Geometry.AffineDifferentialGeometry.HyperbolicSphere.Asymptotics

import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.RadialPotential
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Calabi–Cheng–Yau Legendre Conormal Duality for Hyperbolic Affine Spheres

Pure-proof under standard Lean axioms of `TauCeti.cheng_yau_calabi_legendre_duality` from the
global radial cross-section
Monge–Ampère support potential constructed in `ChengYauClassification.RadialPotential`.

## Main results

- `TauCeti.cheng_yau_calabi_legendre_duality_proof`: proves `HasLegendreDualInOpenDualCone` for any
  Blaschke-normalized hyperbolic affine sphere asymptotic to a sharp open convex cone.
-/

@[expose] public section

open Bornology Bundle Filter Function Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Manifold

namespace TauCeti

universe u

section EuclideanMongeAmpereConvexity

variable {n : ℕ}

/-- Strict first-order tangent inequality for a smooth function on a convex open set in `ℝⁿ`
whose gradient has strictly positive-definite derivative. -/
private lemma strict_tangent_lt {UΩ : Set (EuclideanSpace ℝ (Fin n))}
    (hUΩ_open : IsOpen UΩ) (hUΩ_conv : Convex ℝ UΩ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_smooth : ContDiffOn ℝ ∞ u UΩ)
    (hg_diff : ∀ z ∈ UΩ, DifferentiableAt ℝ
      (fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z)
    (hg_pos : ∀ z ∈ UΩ, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < inner ℝ (fderiv ℝ (fun z' ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z v) v)
    {z w : EuclideanSpace ℝ (Fin n)} (hz : z ∈ UΩ) (hw : w ∈ UΩ) (hne : z ≠ w) :
    u z + fderiv ℝ u z (w - z) < u w := by
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')
  let d : EuclideanSpace ℝ (Fin n) := w - z
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne.symm
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ z + t • d
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ UΩ := fun t ht ↦ by
    have heq : γ t = (1 - t) • z + t • w := by dsimp only [γ, d]; module
    rw [heq]
    exact hUΩ_conv hz hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let Ldγ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d
  have hγ_fderiv : ∀ t : ℝ, HasFDerivAt γ Ldγ t := fun t ↦ Ldγ.hasFDerivAt.const_add z
  let φ : ℝ → ℝ := fun t ↦ u (γ t)
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ u (γ t) d
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := fun t ht ↦ by
    have hdu := ((hu_smooth.contDiffAt (hUΩ_open.mem_nhds (hγ_mem t ht))).differentiableAt
      (by simp)).hasFDerivAt
    have h1 : HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (Ldγ 1)) t :=
      (hdu.comp t (hγ_fderiv t)).hasDerivAt
    simpa only [Function.comp_def, φ, ψ, Ldγ, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul] using h1
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (inner ℝ (fderiv ℝ g (γ t) d) d) t :=
    fun t ht ↦ by
      let Ld : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ d
      have hψ_eq : ψ = fun s ↦ Ld (g (γ s)) := by
        funext s
        simp only [ψ, Ld, innerSL_apply_apply, g]
        rw [real_inner_comm,
          InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))]
      rw [hψ_eq]
      have h1 : HasDerivAt ((Ld ∘ g) ∘ γ) (Ld (fderiv ℝ g (γ t) (Ldγ 1))) t :=
        ((Ld.hasFDerivAt.comp (γ t)
          (hg_diff (γ t) (hγ_mem t ht)).hasFDerivAt).comp t (hγ_fderiv t)).hasDerivAt
      simpa only [Function.comp_def, Ld, Ldγ, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, one_smul, innerSL_apply_apply, real_inner_comm] using h1
  have hψ_strict : StrictMonoOn ψ (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    rw [(hψ_deriv t ht_cc).deriv]
    exact hg_pos (γ t) (hγ_mem t ht_cc) d hd_ne
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ ψ zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t (Set.Ioo_subset_Icc_self ht))
  have hψ_lt : ψ 0 < ψ c :=
    hψ_strict (Set.left_mem_Icc.mpr zero_le_one) (Set.Ioo_subset_Icc_self hc_mem) hc_mem.1
  have hφ0 : φ 0 = u z := by simp [φ, γ]
  have hφ1 : φ 1 = u w := by simp [φ, γ, d]
  have hψ0 : ψ 0 = fderiv ℝ u z (w - z) := by simp [ψ, γ, d]
  rw [hφ0, hφ1, sub_zero, div_one] at hc_eq
  linarith

/-- Non-strict first-order tangent inequality on `UΩ`. -/
private lemma tangent_le {UΩ : Set (EuclideanSpace ℝ (Fin n))}
    (hUΩ_open : IsOpen UΩ) (hUΩ_conv : Convex ℝ UΩ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_smooth : ContDiffOn ℝ ∞ u UΩ)
    (hg_diff : ∀ z ∈ UΩ, DifferentiableAt ℝ
      (fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z)
    (hg_pos : ∀ z ∈ UΩ, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < inner ℝ (fderiv ℝ (fun z' ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z v) v)
    {z w : EuclideanSpace ℝ (Fin n)} (hz : z ∈ UΩ) (hw : w ∈ UΩ) :
    u z + fderiv ℝ u z (w - z) ≤ u w := by
  rcases eq_or_ne z w with rfl | hne
  · simp
  · exact (strict_tangent_lt hUΩ_open hUΩ_conv hu_smooth hg_diff hg_pos hz hw hne).le

/-- Injectivity of the Euclidean gradient `g z = (toDual).symm (fderiv ℝ u z)` on `UΩ`. -/
private lemma grad_injOn {UΩ : Set (EuclideanSpace ℝ (Fin n))}
    (hUΩ_open : IsOpen UΩ) (hUΩ_conv : Convex ℝ UΩ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_smooth : ContDiffOn ℝ ∞ u UΩ)
    (hg_diff : ∀ z ∈ UΩ, DifferentiableAt ℝ
      (fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z)
    (hg_pos : ∀ z ∈ UΩ, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < inner ℝ (fderiv ℝ (fun z' ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z v) v) :
    Set.InjOn
      (fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z'))
      UΩ := by
  intro z hz w hw hgw
  by_contra hne
  have hdu : fderiv ℝ u z = fderiv ℝ u w :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.injective hgw
  have h1 := strict_tangent_lt hUΩ_open hUΩ_conv hu_smooth hg_diff hg_pos hz hw hne
  have h2 := strict_tangent_lt hUΩ_open hUΩ_conv hu_smooth hg_diff hg_pos hw hz (Ne.symm hne)
  rw [← hdu, show z - w = -(w - z) from (neg_sub w z).symm, map_neg] at h2
  linarith

/-- Convexity of `u` on `UΩ` from the first-order supporting-tangent inequality. -/
private lemma convexOn_of_tangent_le {UΩ : Set (EuclideanSpace ℝ (Fin n))}
    (hUΩ_conv : Convex ℝ UΩ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (htan : ∀ z ∈ UΩ, ∀ w ∈ UΩ, u z + fderiv ℝ u z (w - z) ≤ u w) :
    ConvexOn ℝ UΩ u := by
  refine ⟨hUΩ_conv, fun z hz w hw a b ha hb hab ↦ ?_⟩
  let m := a • z + b • w
  have hm : m ∈ UΩ := hUΩ_conv hz hw ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (htan m hm z hz) ha
  have h2 := mul_le_mul_of_nonneg_left (htan m hm w hw) hb
  have hzero : a * fderiv ℝ u m (z - m) + b * fderiv ℝ u m (w - m) = 0 := by
    have hv : a • (z - m) + b • (w - m) = 0 := by
      dsimp only [m]
      calc a • (z - (a • z + b • w)) + b • (w - (a • z + b • w))
          = (a • z + b • w) - (a + b) • (a • z + b • w) := by module
        _ = 0 := by rw [hab, one_smul, sub_self]
    have hmap := congrArg (fderiv ℝ u m) hv
    simpa only [map_add, map_smul, smul_eq_mul, map_zero] using hmap
  have hsum : a * u m + b * u m = u m := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- Strict tangent-plane negativity up to `closure UΩ`: if `u < 0` on `UΩ` and `u` satisfies the
strict tangent inequality on `UΩ`, then `u z + fderiv ℝ u z (y - z) < 0` for all `z ∈ UΩ` and
`y ∈ closure UΩ`. -/
private lemma tangent_lt_zero_closure {UΩ : Set (EuclideanSpace ℝ (Fin n))}
    (hUΩ_open : IsOpen UΩ) (hUΩ_conv : Convex ℝ UΩ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_smooth : ContDiffOn ℝ ∞ u UΩ)
    (hu_neg : ∀ z ∈ UΩ, u z < 0)
    (hg_diff : ∀ z ∈ UΩ, DifferentiableAt ℝ
      (fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z)
    (hg_pos : ∀ z ∈ UΩ, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < inner ℝ (fderiv ℝ (fun z' ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z v) v)
    {z y : EuclideanSpace ℝ (Fin n)} (hz : z ∈ UΩ) (hy : y ∈ closure UΩ) :
    u z + fderiv ℝ u z (y - z) < 0 := by
  rcases eq_or_ne z y with rfl | hne
  · simpa using hu_neg z hz
  let m := (2⁻¹ : ℝ) • z + (2⁻¹ : ℝ) • y
  have hm : m ∈ UΩ := by
    have h := hUΩ_conv.combo_interior_closure_mem_interior
      (hUΩ_open.interior_eq.symm ▸ hz) hy
      (a := (2⁻¹ : ℝ)) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    rwa [hUΩ_open.interior_eq] at h
  have hmz : z ≠ m := fun h ↦ hne <| by
    have h1 : (2⁻¹ : ℝ) • y = (2⁻¹ : ℝ) • z := by
      have : (2⁻¹ : ℝ) • z + (2⁻¹ : ℝ) • y = z := h.symm
      calc (2⁻¹ : ℝ) • y = ((2⁻¹ : ℝ) • z + (2⁻¹ : ℝ) • y) - (2⁻¹ : ℝ) • z := by abel
        _ = z - (2⁻¹ : ℝ) • z := by rw [this]
        _ = (2⁻¹ : ℝ) • z := by module
    have h2 := congrArg ((2 : ℝ) • ·) h1
    simpa [smul_smul] using h2.symm
  have h1 := strict_tangent_lt hUΩ_open hUΩ_conv hu_smooth hg_diff hg_pos hz hm hmz
  have h2 := strict_tangent_lt hUΩ_open hUΩ_conv hu_smooth hg_diff hg_pos hm hz hmz.symm
  have hsub_eq : y - z = (2 : ℝ) • (m - z) := by dsimp only [m]; module
  have hym_eq : y - m = m - z := by dsimp only [m]; module
  have hzm_eq : z - m = -(m - z) := (neg_sub m z).symm
  rw [hzm_eq, map_neg] at h2
  have hstrict : u z + fderiv ℝ u z (y - z) < u m + fderiv ℝ u m (y - m) := by
    rw [hsub_eq, map_smul, smul_eq_mul, hym_eq]
    linarith
  have hnonpos : u m + fderiv ℝ u m (y - m) ≤ 0 := by
    have hlim : Tendsto (fun t : ℝ ↦ u m + t * fderiv ℝ u m (y - m))
        (𝓝[<] (1 : ℝ)) (𝓝 (u m + 1 * fderiv ℝ u m (y - m))) :=
      tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _)
    rw [one_mul] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    let qt := (1 - t) • m + t • y
    have hqt : qt ∈ UΩ := by
      have h := hUΩ_conv.combo_interior_closure_mem_interior
        (hUΩ_open.interior_eq.symm ▸ hm) hy (sub_pos.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
      rwa [hUΩ_open.interior_eq] at h
    have hqdiff : qt - m = t • (y - m) := by dsimp only [qt]; module
    have htan := tangent_le hUΩ_open hUΩ_conv hu_smooth hg_diff hg_pos hm hqt
    rw [hqdiff, map_smul, smul_eq_mul] at htan
    linarith [hu_neg qt hqt]
  linarith

/-- **Master Boundary-Slope Blowup Lemma**:
If `u` is a negative smooth strictly convex solution of the Monge–Ampère equation
`det (D² u) = K (-u)^{-(n+2)}` on a convex open domain `UΩ ⊆ ℝⁿ` containing `0`, then the inward
radial slope of `-u` at every boundary point `y ∈ frontier UΩ` is unbounded. -/
private lemma exists_infinite_boundary_slope {UΩ : Set (EuclideanSpace ℝ (Fin n))}
    (hUΩ_open : IsOpen UΩ) (hUΩ_conv : Convex ℝ UΩ)
    (h0_UΩ : (0 : EuclideanSpace ℝ (Fin n)) ∈ UΩ)
    {K : ℝ} (hK_pos : 0 < K)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_smooth : ContDiffOn ℝ ∞ u UΩ)
    (hu_neg : ∀ z ∈ UΩ, u z < 0)
    (hg_diff : ∀ z ∈ UΩ, DifferentiableAt ℝ
      (fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z)
    (hg_pos : ∀ z ∈ UΩ, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
      0 < inner ℝ (fderiv ℝ (fun z' ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z v) v)
    (hg_det : ∀ z ∈ UΩ, (fderiv ℝ (fun z' ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z).det =
        K * (-u z)⁻¹ ^ (n + 2))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ frontier UΩ) (A : ℝ) :
    ∃ ε ∈ Set.Ioc (0 : ℝ) 1, A * ε < -u ((1 - ε) • y) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : E → E := fun z' ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u z')
  by_contra hno
  push Not at hno
  let A' : ℝ := max A 1
  have hA'_pos : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hA'_bound : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, -u ((1 - ε) • y) ≤ A' * ε := fun ε hε ↦
    (hno ε hε).trans (mul_le_mul_of_nonneg_right (le_max_left A 1) hε.1.le)
  obtain ⟨r', hr'_pos, hr'_ball⟩ := Metric.isOpen_iff.mp hUΩ_open 0 h0_UΩ
  let r : ℝ := r' / 2
  have hr_pos : 0 < r := half_pos hr'_pos
  have hr_sub : closedBall (0 : E) r ⊆ UΩ :=
    (closedBall_subset_ball (half_lt_self hr'_pos)).trans hr'_ball
  have htan : ∀ z ∈ UΩ, ∀ w ∈ UΩ, u z + fderiv ℝ u z (w - z) ≤ u w := fun z hz w hw ↦
    tangent_le hUΩ_open hUΩ_conv hu_smooth hg_diff hg_pos hz hw
  have hu_conv : ConvexOn ℝ UΩ u := convexOn_of_tangent_le hUΩ_conv htan
  have hgrad_inj : Set.InjOn g UΩ := grad_injOn hUΩ_open hUΩ_conv hu_smooth hg_diff hg_pos
  let vol1 : ℝ≥0∞ := (volume : Measure E) (ball (0 : E) 1)
  have hvol1_ne0 : vol1 ≠ 0 := (measure_ball_pos volume (0 : E) zero_lt_one).ne'
  have hvol1_top : vol1 ≠ ⊤ := measure_ball_lt_top.ne
  let C₁ : ℝ := K * (2 * A')⁻¹ ^ (n + 2) * (r / 2) ^ n
  let C₂ : ℝ := (4 * A' / r) ^ n
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  have hineq : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, C₁ * ε⁻¹ ^ 2 ≤ C₂ := fun ε hε ↦ by
    have hε_pos : 0 < ε := hε.1
    let c : E := (1 - ε) • y
    let ρ : ℝ := ε * r / 2
    have hρ_pos : 0 < ρ := by positivity
    let B : Set E := closedBall c ρ
    have hbig_sub : closedBall c (ε * r) ⊆ UΩ := fun x hx ↦ by
      have hv_mem : ε⁻¹ • (x - c) ∈ closedBall (0 : E) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
        have hdist : ‖x - c‖ ≤ ε * r := by simpa [dist_eq_norm] using mem_closedBall.mp hx
        calc ε⁻¹ * ‖x - c‖ ≤ ε⁻¹ * (ε * r) :=
              mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hε_pos.le)
          _ = r := by field_simp [hε_pos.ne']
      have hx_eq : x = (1 - ε) • y + ε • (ε⁻¹ • (x - c)) := by
        rw [smul_inv_smul₀ hε_pos.ne']
        dsimp only [c]
        abel
      rw [hx_eq]
      have h := hUΩ_conv.combo_closure_interior_mem_interior hy.1
        (hUΩ_open.interior_eq.symm ▸ hr_sub hv_mem) (sub_nonneg.mpr hε.2) hε_pos
        (sub_add_cancel 1 ε)
      rwa [hUΩ_open.interior_eq] at h
    have hB_sub : B ⊆ UΩ :=
      (closedBall_subset_closedBall (by dsimp only [ρ]; linarith [mul_pos hε_pos hr_pos])).trans
        hbig_sub
    have hB_shift : ∀ z ∈ B, ∀ h : E, ‖h‖ ≤ ρ → z + h ∈ UΩ := fun z hz h hh ↦ by
      apply hbig_sub
      rw [mem_closedBall, dist_eq_norm]
      have hz' : ‖z - c‖ ≤ ρ := by simpa [dist_eq_norm] using mem_closedBall.mp hz
      calc ‖z + h - c‖ = ‖(z - c) + h‖ := by congr 1; abel
        _ ≤ ‖z - c‖ + ‖h‖ := norm_add_le _ _
        _ ≤ ρ + ρ := add_le_add hz' hh
        _ = ε * r := by dsimp only [ρ]; ring
    have hu_bound : ∀ z ∈ B, -u z < 2 * A' * ε := fun z hz ↦ by
      let z' : E := (2 : ℝ) • c - z
      have hz'_B : z' ∈ B := by
        rw [mem_closedBall, dist_eq_norm]
        have heq : z' - c = -(z - c) := by dsimp only [z']; module
        rw [heq, norm_neg]
        simpa [dist_eq_norm] using mem_closedBall.mp hz
      have hmid : (2⁻¹ : ℝ) • z + (2⁻¹ : ℝ) • z' = c := by dsimp only [z']; module
      have hconv := hu_conv.2 (hB_sub hz) (hB_sub hz'_B)
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
      rw [hmid] at hconv
      simp only [smul_eq_mul] at hconv
      have huz' : u z' < 0 := hu_neg z' (hB_sub hz'_B)
      have huc : -u c ≤ A' * ε := hA'_bound ε hε
      linarith
    have hgrad_bound : ∀ z ∈ B, g z ∈ closedBall (0 : E) (4 * A' / r) := fun z hz ↦ by
      rw [mem_closedBall_zero_iff]
      have hnorm_eq : ‖g z‖ = ‖fderiv ℝ u z‖ :=
        (InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ u z)
      rw [hnorm_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      by_cases hv0 : v = 0
      · simp [hv0]
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let h : E := (ρ / ‖v‖) • v
      have hh_norm : ‖h‖ = ρ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
      have hz_plus : z + h ∈ UΩ := hB_shift z hz h hh_norm.le
      have hz_minus : z + (-h) ∈ UΩ := hB_shift z hz (-h) (by rw [norm_neg]; exact hh_norm.le)
      have hp := htan z (hB_sub hz) (z + h) hz_plus
      have hm := htan z (hB_sub hz) (z + (-h)) hz_minus
      rw [add_sub_cancel_left] at hp hm
      rw [map_neg] at hm
      have huz_lt : -u z < 2 * A' * ε := hu_bound z hz
      have hdu_pos : fderiv ℝ u z h < 2 * A' * ε := by linarith [hu_neg (z + h) hz_plus]
      have hdu_neg : -(fderiv ℝ u z h) < 2 * A' * ε := by linarith [hu_neg (z + (-h)) hz_minus]
      have habs : |fderiv ℝ u z h| ≤ 2 * A' * ε := abs_le.mpr ⟨by linarith, by linarith⟩
      have hscale : fderiv ℝ u z h = (ρ / ‖v‖) * fderiv ℝ u z v := by
        simp [h, map_smul, smul_eq_mul]
      rw [hscale, abs_mul, abs_of_pos (div_pos hρ_pos hvn)] at habs
      rw [Real.norm_eq_abs]
      have hmul := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (div_pos hρ_pos hvn).le)
      rw [← mul_assoc, inv_mul_cancel₀ (div_pos hρ_pos hvn).ne', one_mul] at hmul
      calc |fderiv ℝ u z v| ≤ (ρ / ‖v‖)⁻¹ * (2 * A' * ε) := hmul
        _ = (4 * A' / r) * ‖v‖ := by
          dsimp only [ρ]
          field_simp [hε_pos.ne', hr_pos.ne', hvn.ne']
          ring
    let mDet : ℝ := K * (2 * A' * ε)⁻¹ ^ (n + 2)
    have hmDet_pos : 0 < mDet := by positivity
    have hdet_ge : ∀ z ∈ B, mDet ≤ |(fderiv ℝ g z).det| := fun z hz ↦ by
      rw [hg_det z (hB_sub hz)]
      have hpos : 0 < -u z := neg_pos.mpr (hu_neg z (hB_sub hz))
      have hlt : -u z < 2 * A' * ε := hu_bound z hz
      have hinv : (2 * A' * ε)⁻¹ ≤ (-u z)⁻¹ := (inv_lt_inv₀ (by positivity) hpos |>.mpr hlt).le
      rw [abs_of_pos (mul_pos hK_pos (pow_pos (inv_pos.mpr hpos) _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv _) hK_pos.le
    have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure E)) measurableSet_closedBall
      (fun z hz ↦ (hg_diff z (hB_sub hz)).hasFDerivAt.hasFDerivWithinAt)
      (hgrad_inj.mono hB_sub) (fun _ ↦ (1 : ℝ≥0∞))
    have hvol_le : ENNReal.ofReal mDet * volume B ≤
        volume (closedBall (0 : E) (4 * A' / r)) := by
      calc ENNReal.ofReal mDet * volume B
          = ∫⁻ _ in B, ENNReal.ofReal mDet ∂volume := by
            rw [MeasureTheory.setLIntegral_const]
        _ ≤ ∫⁻ z in B, ENNReal.ofReal |(fderiv ℝ g z).det| * 1 ∂volume := by
            refine MeasureTheory.setLIntegral_mono' measurableSet_closedBall fun z hz ↦ ?_
            rw [mul_one]
            exact ENNReal.ofReal_le_ofReal (hdet_ge z hz)
        _ = ∫⁻ _ in g '' B, (1 : ℝ≥0∞) ∂volume := hjac.symm
        _ = volume (g '' B) := by rw [MeasureTheory.setLIntegral_const, one_mul]
        _ ≤ volume (closedBall (0 : E) (4 * A' / r)) :=
            measure_mono fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ hgrad_bound z hz
    rw [Measure.addHaar_closedBall (volume : Measure E) c hρ_pos.le,
      Measure.addHaar_closedBall (volume : Measure E) (0 : E) (by positivity),
      finrank_euclideanSpace_fin] at hvol_le
    rw [← mul_assoc, ← ENNReal.ofReal_mul hmDet_pos.le] at hvol_le
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol1_top) hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at htoReal
    have hreal_le : mDet * ρ ^ n ≤ (4 * A' / r) ^ n :=
      le_of_mul_le_mul_right htoReal (ENNReal.toReal_pos hvol1_ne0 hvol1_top)
    have hsimp : mDet * ρ ^ n = C₁ * ε⁻¹ ^ 2 := by
      dsimp only [mDet, ρ, C₁]
      have hεne : ε ≠ 0 := hε_pos.ne'
      have h2Ane : 2 * A' ≠ 0 := by positivity
      rw [mul_inv, mul_pow, mul_div_assoc, mul_pow, inv_pow, inv_pow, inv_pow]
      field_simp [hεne, h2Ane]
      ring
    rwa [hsimp] at hreal_le
  let ε₀ : ℝ := min (1 / 2) (C₁ / (2 * (C₂ + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le_half : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hε₀_le_one : ε₀ ≤ 1 := hε₀_le_half.trans (by norm_num)
  have hε₀_le_ratio : ε₀ ≤ C₁ / (2 * (C₂ + 1)) := min_le_right _ _
  have hstep := hineq ε₀ ⟨hε₀_pos, hε₀_le_one⟩
  have hinv_ge_one : 1 ≤ ε₀⁻¹ := one_le_inv₀ hε₀_pos |>.mpr hε₀_le_one
  have hinv_le_sq : ε₀⁻¹ ≤ ε₀⁻¹ ^ 2 := by nlinarith
  have hC₁_inv : 2 * (C₂ + 1) ≤ C₁ * ε₀⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hε₀_le_ratio (by positivity : 0 ≤ 2 * (C₂ + 1))
    rw [mul_div_cancel₀ _ (by positivity : (2 * (C₂ + 1) : ℝ) ≠ 0)] at hmul
    have hdiv := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hε₀_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hε₀_pos.ne', mul_one] at hdiv
    exact hdiv
  have hC₁_sq : 2 * (C₂ + 1) ≤ C₁ * ε₀⁻¹ ^ 2 :=
    hC₁_inv.trans (mul_le_mul_of_nonneg_left hinv_le_sq hC₁_pos.le)
  linarith

end EuclideanMongeAmpereConvexity

section CrossSectionProjections

variable {n : ℕ} {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linear projection `V →L[ℝ] EuclideanSpace ℝ (Fin n)` along `x₀` onto `ker φ₀`. -/
private noncomputable def clProj {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    V →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  eH.toContinuousLinearMap.comp
    (ContinuousLinearMap.codRestrict
      (ContinuousLinearMap.id ℝ V - φ₀.smulRight x₀)
      (LinearMap.ker φ₀.toLinearMap)
      fun v ↦ by
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_smul,
          smul_eq_mul, hx₀, mul_one, sub_self])

private lemma clProj_apply_ιH {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    clProj hx₀ eH (x₀ + (eH.symm z : V)) = z := by
  have hker : φ₀ (eH.symm z : V) = 0 := (eH.symm z).2
  change eH ⟨x₀ + (eH.symm z : V) - φ₀ (x₀ + (eH.symm z : V)) • x₀, _⟩ = z
  have heq : (⟨x₀ + (eH.symm z : V) - φ₀ (x₀ + (eH.symm z : V)) • x₀, by
      simp [map_add, hx₀, hker]⟩ : LinearMap.ker φ₀.toLinearMap) = eH.symm z := by
    apply Subtype.ext
    simp [map_add, hx₀, hker]
  rw [heq, eH.apply_symm_apply]

private lemma ιH_clProj {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {w : V} (hw : φ₀ w = 1) :
    x₀ + (eH.symm (clProj hx₀ eH w) : V) = w := by
  have h1 : (eH.symm (clProj hx₀ eH w) : V) = w - φ₀ w • x₀ := by
    change ((eH.symm (eH ⟨w - φ₀ w • x₀, _⟩) : LinearMap.ker φ₀.toLinearMap) : V) = _
    rw [eH.symm_apply_apply]
  simp [h1, hw]

private lemma ιV_clProj_sub {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (w : V) :
    (eH.symm (clProj hx₀ eH w - φ₀ w • z) : V) = w - φ₀ w • (x₀ + (eH.symm z : V)) := by
  have h1 : (eH.symm (clProj hx₀ eH w) : V) = w - φ₀ w • x₀ := by
    change ((eH.symm (eH ⟨w - φ₀ w • x₀, _⟩) : LinearMap.ker φ₀.toLinearMap) : V) = _
    rw [eH.symm_apply_apply]
  rw [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul_of_tower, h1, smul_add]
  abel

private lemma φ₀_apply_ιH {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    φ₀ (x₀ + (eH.symm z : V)) = 1 := by
  have hker : φ₀ (eH.symm z : V) = 0 := (eH.symm z).2
  simp [map_add, hx₀, hker]

private lemma clProj_mem_closure_UΩ {C : Set V} (hC : IsSharpConvexCone C)
    {φ₀ : StrongDual ℝ V} (hφ₀ : φ₀ ∈ openDualCone C)
    {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {w : V} (hw_cl : w ∈ closure C) (hw_φ₀ : φ₀ w = 1) :
    clProj hx₀ eH w ∈ closure {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C} := by
  have hw_cs : w ∈ closure (coneCrossSection C φ₀) := by
    rw [hC.closure_coneCrossSection hφ₀]
    exact ⟨hw_cl, hw_φ₀⟩
  have himg_sub : clProj hx₀ eH '' coneCrossSection C φ₀ ⊆
      {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C} := by
    rintro _ ⟨v, ⟨hvC, hv1⟩, rfl⟩
    change x₀ + (eH.symm (clProj hx₀ eH v) : V) ∈ C
    rwa [ιH_clProj hx₀ eH hv1]
  exact closure_mono himg_sub (image_closure_subset_closure_image (clProj hx₀ eH).continuous
    ⟨w, hw_cs, rfl⟩)

end CrossSectionProjections

section ConormalDualityHelpers

variable {n : ℕ} {M V : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Conormal Dual Ray Existence and Uniqueness** via Euclidean minimization of `(-u)⁻¹ * φ ∘ ιH`
on `UΩ` and strict pairing. -/
private lemma conormal_dual_unique_ray
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n) → M} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h0_UΩ : (0 : EuclideanSpace ℝ (Fin n)) ∈ {z | x₀ + (eH.symm z : V) ∈ C})
    (hUΩ_open : IsOpen {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hUΩ_conv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hUΩ_cl_comp : IsCompact (closure {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}))
    (hρ_mem : ∀ p : M, clProj hx₀ eH ((φ₀ (f p))⁻¹ • f p) ∈
      {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hs_ρ : ∀ p : M, s (clProj hx₀ eH ((φ₀ (f p))⁻¹ • f p)) = p)
    (hu_cont : ContinuousOn u (closure {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}))
    (hu_smooth : ContDiffOn ℝ ∞ u {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hu_neg : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, u z < 0)
    (hu_fr : ∀ z ∈ frontier {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, u z = 0)
    (hf_s : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      f (s z) = (-u z)⁻¹ • (x₀ + (eH.symm z : V)))
    (hcon : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, ∀ w : V,
      lam * ν (s z) w = φ₀ w * (-u z) - fderiv ℝ u z (clProj hx₀ eH w - φ₀ w • z))
    (hg_diff : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      DifferentiableAt ℝ
        (fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z)
    (hg_pos : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
        0 < inner ℝ (fderiv ℝ (fun z' ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z v) v)
    {φ : StrongDual ℝ V} (hφ : φ ∈ openDualCone C) :
    ∃! p : M, ∃ t : ℝ, 0 < t ∧ ν p = t • φ := by
  let E := EuclideanSpace ℝ (Fin n)
  let ιV : E →L[ℝ] V := (LinearMap.ker φ₀.toLinearMap).subtypeL.comp eH.symm.toContinuousLinearMap
  let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
  let UΩ : Set E := {z : E | ιH z ∈ C}
  let ρ : M → E := fun p ↦ clProj hx₀ eH ((φ₀ (f p))⁻¹ • f p)
  have hιH_cont : Continuous ιH := continuous_const.add ιV.continuous
  have hιH_cl : ∀ z ∈ closure UΩ, ιH z ∈ closure C := fun z hz ↦
    closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hy)
      (image_closure_subset_closure_image hιH_cont ⟨z, hz, rfl⟩)
  have hιH_ne : ∀ z : E, ιH z ≠ 0 := fun z h0 ↦ by
    have h1 : φ₀ (ιH z) = 1 := φ₀_apply_ιH hx₀ eH z
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hcon_ιH : ∀ z ∈ UΩ, ∀ y : E, lam * ν (s z) (ιH y) = -(u z + fderiv ℝ u z (y - z)) :=
    fun z hz y ↦ by
      have h1 := hcon z hz (ιH y)
      rw [φ₀_apply_ιH hx₀ eH y, clProj_apply_ιH hx₀ eH y, one_mul, one_smul] at h1
      linarith
  have hstrict_pair : ∀ p₁ p₂ : M, p₁ ≠ p₂ → 1 < lam * ν p₁ (f p₂) := fun p₁ p₂ hne ↦ by
    have hz_ne : ρ p₁ ≠ ρ p₂ := fun h ↦ hne (by rw [← hs_ρ p₁, ← hs_ρ p₂]; exact congrArg s h)
    have h1 := hcon_ιH (ρ p₁) (hρ_mem p₁) (ρ p₂)
    rw [hs_ρ p₁] at h1
    have hlt := strict_tangent_lt hUΩ_open hUΩ_conv hu_smooth hg_diff hg_pos
      (hρ_mem p₁) (hρ_mem p₂) hz_ne
    have hgt : -u (ρ p₂) < lam * ν p₁ (ιH (ρ p₂)) := by linarith
    have hf2 : f p₂ = (-u (ρ p₂))⁻¹ • ιH (ρ p₂) := by
      have := hf_s (ρ p₂) (hρ_mem p₂)
      rwa [hs_ρ p₂] at this
    rw [hf2, map_smul, smul_eq_mul, ← mul_assoc, mul_comm lam, mul_assoc]
    have hpos : 0 < -u (ρ p₂) := neg_pos.mpr (hu_neg (ρ p₂) (hρ_mem p₂))
    calc 1 = (-u (ρ p₂))⁻¹ * (-u (ρ p₂)) := (inv_mul_cancel₀ hpos.ne').symm
      _ < (-u (ρ p₂))⁻¹ * (lam * ν p₁ (ιH (ρ p₂))) :=
          mul_lt_mul_of_pos_left hgt (inv_pos.mpr hpos)
  let H : E → ℝ := fun z ↦ (-u z)⁻¹ * φ (ιH z)
  obtain ⟨zₘ, hzₘ_cl, hzₘ_min⟩ := hUΩ_cl_comp.exists_isMinOn ⟨0, subset_closure h0_UΩ⟩
    (φ.continuous.comp hιH_cont).continuousOn
  let m : ℝ := φ (ιH zₘ)
  have hm_pos : 0 < m := pos_of_mem_openDualCone_closure hφ (hιH_ne zₘ) (hιH_cl zₘ hzₘ_cl)
  have hm_le : ∀ z ∈ closure UΩ, m ≤ φ (ιH z) := fun z hz ↦ hzₘ_min hz
  let S : Set E := closure UΩ ∩ (fun z ↦ H 0 * (-u z)) ⁻¹' Set.Ici m
  have hS_closed : IsClosed S :=
    (continuousOn_const.mul hu_cont.neg).preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hS_comp : IsCompact S := hUΩ_cl_comp.of_isClosed_subset hS_closed inter_subset_left
  have h0_S : (0 : E) ∈ S := by
    refine ⟨subset_closure h0_UΩ, ?_⟩
    change m ≤ H 0 * (-u 0)
    have hu0_ne : -u 0 ≠ 0 := (neg_pos.mpr (hu_neg 0 h0_UΩ)).ne'
    have hEq : H 0 * (-u 0) = φ (ιH 0) := by
      dsimp only [H]
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hu0_ne, one_mul]
    rw [hEq]
    exact hm_le 0 (subset_closure h0_UΩ)
  have hS_sub : S ⊆ UΩ := fun z hz ↦ by
    by_contra hnot
    have hfr : z ∈ frontier UΩ := ⟨hz.1, by rwa [hUΩ_open.interior_eq]⟩
    have hmle : m ≤ H 0 * (-u z) := hz.2
    rw [hu_fr z hfr, neg_zero, mul_zero] at hmle
    linarith
  have hH_cont : ContinuousOn H UΩ :=
    (hu_smooth.continuousOn.neg.inv₀ fun z hz ↦ (neg_pos.mpr (hu_neg z hz)).ne').mul
      (φ.continuous.comp hιH_cont).continuousOn
  obtain ⟨zStar, hzStar_S, hzStar_min⟩ :=
    hS_comp.exists_isMinOn ⟨0, h0_S⟩ (hH_cont.mono hS_sub)
  have hzStar_U : zStar ∈ UΩ := hS_sub hzStar_S
  have hzStar_glob : ∀ z ∈ UΩ, H zStar ≤ H z := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · exact hzStar_min hzS
    · have hnot_le : ¬ (m ≤ H 0 * (-u z)) := fun h ↦ hzS ⟨subset_closure hz, h⟩
      push Not at hnot_le
      have hpos : 0 < -u z := neg_pos.mpr (hu_neg z hz)
      have hlt : H 0 < H z := by
        have h1 : H 0 * (-u z) < φ (ιH z) := lt_of_lt_of_le hnot_le (hm_le z (subset_closure hz))
        have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hpos)
        rw [← mul_assoc, mul_comm ((-u z)⁻¹), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at h2
        exact h2
      exact (hzStar_min h0_S).trans hlt.le
  have hlocMin : IsLocalMin H zStar := by
    filter_upwards [hUΩ_open.mem_nhds hzStar_U] with z hz
    exact hzStar_glob z hz
  have hduStar : HasFDerivAt u (fderiv ℝ u zStar) zStar :=
    ((hu_smooth.contDiffAt (hUΩ_open.mem_nhds hzStar_U)).differentiableAt (by simp)).hasFDerivAt
  have hneStar : -u zStar ≠ 0 := (neg_pos.mpr (hu_neg zStar hzStar_U)).ne'
  have hinv_fderiv : HasFDerivAt (fun z ↦ (-u z)⁻¹)
      (((-u zStar) ^ 2)⁻¹ • fderiv ℝ u zStar) zStar := by
    have h1 := (hasDerivAt_inv hneStar).comp_hasFDerivAt zStar hduStar.neg
    simpa only [Function.comp_def, Pi.neg_apply, smul_neg, neg_smul, neg_neg] using h1
  have hφι_fderiv : HasFDerivAt (fun z ↦ φ (ιH z)) (φ.comp ιV) zStar := by
    have h1 : (fun z ↦ φ (ιH z)) = fun z ↦ φ x₀ + (φ.comp ιV) z := by
      funext z; simp [ιH, ιV, map_add]
    rw [h1]
    exact (φ.comp ιV).hasFDerivAt.const_add (φ x₀)
  have hH_fderiv : HasFDerivAt H
      ((-u zStar)⁻¹ • (φ.comp ιV) + φ (ιH zStar) • (((-u zStar) ^ 2)⁻¹ • fderiv ℝ u zStar))
      zStar := hinv_fderiv.mul hφι_fderiv
  have hH_zero := hlocMin.hasFDerivAt_eq_zero hH_fderiv
  have hφ_zStar_pos : 0 < φ (ιH zStar) := pos_of_mem_openDualCone hC hφ hzStar_U
  have hdu_eq : ∀ h : E, fderiv ℝ u zStar h = -((-u zStar) / φ (ιH zStar)) * φ (ιV h) := fun h ↦ by
    have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L h) hH_zero
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      smul_eq_mul] at happ
    have huStar_ne : u zStar ≠ 0 := (hu_neg zStar hzStar_U).ne
    have hφne : φ (ιH zStar) ≠ 0 := hφ_zStar_pos.ne'
    field_simp [huStar_ne, hφne] at happ ⊢
    linarith
  let tStar : ℝ := (-u zStar) / (lam * φ (ιH zStar))
  have htStar_pos : 0 < tStar := div_pos (neg_pos.mpr (hu_neg zStar hzStar_U))
    (mul_pos hS.lam_pos hφ_zStar_pos)
  have hνStar : ν (s zStar) = tStar • φ := by
    ext w
    have h1 := hcon zStar hzStar_U w
    rw [hdu_eq] at h1
    change lam * ν (s zStar) w = φ₀ w * (-u zStar) -
      -(-u zStar / φ (ιH zStar)) * φ (eH.symm (clProj hx₀ eH w - φ₀ w • zStar) : V) at h1
    rw [ιV_clProj_sub hx₀ eH zStar w, map_sub, map_smul, smul_eq_mul] at h1
    have hlam_ne : lam ≠ 0 := hS.lam_pos.ne'
    have hφne : φ (ιH zStar) ≠ 0 := hφ_zStar_pos.ne'
    simp only [smul_apply, smul_eq_mul, tStar]
    field_simp [hlam_ne, hφne] at h1 ⊢
    linarith
  refine ⟨s zStar, ⟨tStar, htStar_pos, hνStar⟩, ?_⟩
  rintro p ⟨t, ht_pos, hνp⟩
  by_contra hne
  have h1 := hstrict_pair p (s zStar) hne
  have h2 := hstrict_pair (s zStar) p (Ne.symm hne)
  have hp_id : lam * ν p (f p) = 1 := by
    rw [hS.conormal_imm p, mul_inv_cancel₀ hS.lam_pos.ne']
  have hs_id : lam * ν (s zStar) (f (s zStar)) = 1 := by
    rw [hS.conormal_imm (s zStar), mul_inv_cancel₀ hS.lam_pos.ne']
  rw [hνp, smul_apply, smul_eq_mul] at h1 hp_id
  rw [hνStar, smul_apply, smul_eq_mul] at h2 hs_id
  have h1' : tStar < t := by
    have hφ_pos : 0 < lam * φ (f (s zStar)) := by
      have : tStar * (lam * φ (f (s zStar))) = 1 := by linarith
      nlinarith
    nlinarith
  have h2' : t < tStar := by
    have hφ_pos : 0 < lam * φ (f p) := by
      have : t * (lam * φ (f p)) = 1 := by linarith
      nlinarith
    nlinarith
  linarith

/-- **Properness of the Conormal Map** via the infinite-boundary-slope blowup lemma. -/
private lemma conormal_isProperMap [FiniteDimensional ℝ V]
    {C : Set V} {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {φ₀ : StrongDual ℝ V} {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n) → M} {u : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ}
    (hK_pos : 0 < K)
    (h0_UΩ : (0 : EuclideanSpace ℝ (Fin n)) ∈ {z | x₀ + (eH.symm z : V) ∈ C})
    (hUΩ_open : IsOpen {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hUΩ_conv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hUΩ_cl_comp : IsCompact (closure {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}))
    (hρ_mem : ∀ p : M, clProj hx₀ eH ((φ₀ (f p))⁻¹ • f p) ∈
      {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hs_ρ : ∀ p : M, s (clProj hx₀ eH ((φ₀ (f p))⁻¹ • f p)) = p)
    (hs_cont : ContinuousOn s {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hu_cont : ContinuousOn u (closure {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}))
    (hu_smooth : ContDiffOn ℝ ∞ u {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hu_neg : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, u z < 0)
    (hu_fr : ∀ z ∈ frontier {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, u z = 0)
    (hcon : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, ∀ w : V,
      lam * ν (s z) w = φ₀ w * (-u z) - fderiv ℝ u z (clProj hx₀ eH w - φ₀ w • z))
    (hg_diff : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      DifferentiableAt ℝ
        (fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z)
    (hg_pos : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
        0 < inner ℝ (fderiv ℝ (fun z' ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z v) v)
    (hg_det : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      (fderiv ℝ (fun z' ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z).det =
          K * (-u z)⁻¹ ^ (n + 2)) :
    IsProperMap ν := by
  let E := EuclideanSpace ℝ (Fin n)
  let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
  let UΩ : Set E := {z : E | ιH z ∈ C}
  let ρ : M → E := fun p ↦ clProj hx₀ eH ((φ₀ (f p))⁻¹ • f p)
  have hιH_cont : Continuous ιH :=
    continuous_const.add (continuous_subtype_val.comp eH.symm.continuous)
  have hcon_ιH : ∀ z ∈ UΩ, ∀ y : E, lam * ν (s z) (ιH y) = -(u z + fderiv ℝ u z (y - z)) :=
    fun z hz y ↦ by
      have h1 := hcon z hz (ιH y)
      rw [φ₀_apply_ιH hx₀ eH y, clProj_apply_ιH hx₀ eH y, one_mul, one_smul] at h1
      linarith
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hS.contMDiff_conormal.continuous, fun K_dual hK_dual ↦ ?_⟩
  obtain ⟨R, hK_sub⟩ := hK_dual.isBounded.subset_closedBall (0 : StrongDual ℝ V)
  let S : Set M := ν ⁻¹' K_dual
  have hS_closed : IsClosed S := hK_dual.isClosed.preimage hS.contMDiff_conormal.continuous
  by_contra hnot_comp
  have hneBot : (cocompact M ⊓ 𝓟 S).NeBot := Filter.inf_principal_neBot_iff.mpr fun A hA ↦ by
    rcases Filter.mem_cocompact.mp hA with ⟨C_M, hC_M, hC_sub⟩
    exact (by_contra fun he ↦ hnot_comp (hC_M.of_isClosed_subset hS_closed fun p hpS ↦
      by_contra fun hpC ↦ Set.notMem_empty p
        ((not_nonempty_iff_eq_empty.mp he) ▸ ⟨hpC, hpS⟩)) :
      (C_Mᶜ ∩ S).Nonempty).mono (inter_subset_inter_left S hC_sub)
  let Φ : M → E × StrongDual ℝ V := fun p ↦ (ρ p, ν p)
  have _ : (Filter.map Φ (cocompact M ⊓ 𝓟 S)).NeBot := Filter.map_neBot (hf := hneBot)
  have hΦ_maps : ∀ p ∈ S, Φ p ∈ closure UΩ ×ˢ closedBall (0 : StrongDual ℝ V) R := fun p hpS ↦
    ⟨subset_closure (hρ_mem p), hK_sub hpS⟩
  obtain ⟨⟨y, ψ⟩, ⟨hy_cl, _⟩, hcl⟩ :=
    (hUΩ_cl_comp.prod (isCompact_closedBall (0 : StrongDual ℝ V) R)).exists_clusterPt
      (f := Filter.map Φ (cocompact M ⊓ 𝓟 S))
      (Filter.le_principal_iff.mpr
        (Filter.mem_map.mpr (Filter.mem_inf_of_right (Filter.mem_principal.mpr hΦ_maps))))
  have hy_notU : y ∉ UΩ := fun hyU ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUΩ_open y hyU
    have hcb_sub : closedBall y (r / 2) ⊆ UΩ :=
      (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    let K_M : Set M := s '' closedBall y (r / 2)
    have hKM_comp : IsCompact K_M :=
      (isCompact_closedBall y (r / 2)).image_of_continuousOn (hs_cont.mono hcb_sub)
    have hnhds : (ball y (r / 2) ×ˢ (Set.univ : Set (StrongDual ℝ V))) ∈ 𝓝 (y, ψ) :=
      prod_mem_nhds (ball_mem_nhds y (half_pos hr_pos)) univ_mem
    obtain ⟨_, ⟨hρ_ball, -⟩, p, ⟨hpK, -⟩, hΦeq⟩ := hcl.nonempty_of_mem (Filter.inter_mem_inf hnhds
      (Filter.image_mem_map (Filter.inter_mem_inf hKM_comp.compl_mem_cocompact
        (mem_principal_self S))))
    have hp_ball : ρ p ∈ closedBall y (r / 2) :=
      ball_subset_closedBall (by simpa [← hΦeq] using hρ_ball)
    exact hpK ⟨ρ p, hp_ball, hs_ρ p⟩
  have hy_fr : y ∈ frontier UΩ := ⟨hy_cl, by rwa [hUΩ_open.interior_eq]⟩
  have hψ_ge : ∀ z ∈ UΩ, -u z ≤ lam * ψ (ιH z) := fun z hz ↦ by
    by_contra hlt
    push Not at hlt
    let W : Set (E × StrongDual ℝ V) := {q | lam * q.2 (ιH z) < -u z}
    have hW_open : IsOpen W := isOpen_lt
      (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ (ιH z)).continuous.comp continuous_snd))
      continuous_const
    obtain ⟨_, hqW, p, -, hΦeq⟩ := hcl.nonempty_of_mem (Filter.inter_mem_inf
      (hW_open.mem_nhds hlt) (Filter.image_mem_map (mem_inf_of_right (mem_principal_self S))))
    have hlt_p : lam * ν p (ιH z) < -u z := by rw [← hΦeq] at hqW; exact hqW
    have h1 := hcon_ιH (ρ p) (hρ_mem p) z
    rw [hs_ρ p] at h1
    have htan := tangent_le hUΩ_open hUΩ_conv hu_smooth hg_diff hg_pos (hρ_mem p) hz
    linarith
  have hψ_zero : ψ (ιH y) = 0 := by
    by_contra hne
    have hval_ne : lam * ψ (ιH y) + u y ≠ 0 := by
      rw [hu_fr y hy_fr, add_zero]
      exact mul_ne_zero hS.lam_pos.ne' hne
    let G : E × StrongDual ℝ V → ℝ := fun q ↦ lam * q.2 (ιH q.1) + u q.1
    have hpair_cont : Continuous (fun q : E × StrongDual ℝ V ↦ q.2 (ιH q.1)) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := ℝ)).continuous.comp
        (continuous_snd.prodMk (hιH_cont.comp continuous_fst))
    have hG_cont : ContinuousOn G (closure UΩ ×ˢ Set.univ) :=
      (continuous_const.mul hpair_cont).continuousOn.add
        (hu_cont.comp continuousOn_fst fun _ h ↦ h.1)
    have hG_nhds : {q : E × StrongDual ℝ V | G q ≠ 0} ∈
        𝓝[closure UΩ ×ˢ Set.univ] (y, ψ) :=
      hG_cont (y, ψ) ⟨hy_cl, trivial⟩ (isOpen_ne.mem_nhds hval_ne)
    obtain ⟨U₀, hU₀_open, hU₀_mem, hU₀_sub⟩ := mem_nhdsWithin.mp hG_nhds
    obtain ⟨_, hqU₀, p, _, hΦeq⟩ := hcl.nonempty_of_mem (Filter.inter_mem_inf
      (hU₀_open.mem_nhds hU₀_mem) (Filter.image_mem_map (mem_inf_of_right (mem_principal_self S))))
    have hGp_ne : G (Φ p) ≠ 0 := hU₀_sub ⟨hΦeq ▸ hqU₀, subset_closure (hρ_mem p), trivial⟩
    have hGp_eq : G (Φ p) = 0 := by
      have h1 := hcon_ιH (ρ p) (hρ_mem p) (ρ p)
      rw [hs_ρ p, sub_self, map_zero, add_zero] at h1
      dsimp only [G, Φ]
      linarith
    exact hGp_ne hGp_eq
  obtain ⟨ε, hε, hblow⟩ := exists_infinite_boundary_slope hUΩ_open hUΩ_conv h0_UΩ hK_pos
    hu_smooth hu_neg hg_diff hg_pos hg_det hy_fr (lam * ψ x₀)
  let zε : E := (1 - ε) • y
  have hzε_U : zε ∈ UΩ := by
    have h := hUΩ_conv.combo_closure_interior_mem_interior hy_cl
      (hUΩ_open.interior_eq.symm ▸ h0_UΩ) (sub_nonneg.mpr hε.2) hε.1 (sub_add_cancel 1 ε)
    rw [hUΩ_open.interior_eq, smul_zero, add_zero] at h
    exact h
  have hιH_zε : ιH zε = (1 - ε) • ιH y + ε • x₀ := by
    dsimp only [ιH, zε]
    rw [map_smul, Submodule.coe_smul_of_tower, smul_add]
    module
  have hge := hψ_ge zε hzε_U
  rw [hιH_zε, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hψ_zero, mul_zero,
    zero_add] at hge
  linarith

/-- **Boundary Distance Convergence for the Conormal Map**: `infDist (ν p) (frontier C*) → 0`
along `cocompact M`. -/
private lemma conormal_tendsto_infDist [FiniteDimensional ℝ V]
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {φ₀ : StrongDual ℝ V} (hφ₀ : φ₀ ∈ openDualCone C)
    {x₀ : V} (hx₀ : x₀ ∈ coneCrossSection C φ₀)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n) → M} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUΩ_open : IsOpen {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hUΩ_cl_comp : IsCompact (closure {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}))
    (hρ_mem : ∀ p : M, clProj hx₀.2 eH ((φ₀ (f p))⁻¹ • f p) ∈
      {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hs_ρ : ∀ p : M, s (clProj hx₀.2 eH ((φ₀ (f p))⁻¹ • f p)) = p)
    (hs_cont : ContinuousOn s {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hu_cont : ContinuousOn u (closure {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}))
    (hu_neg : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, u z < 0)
    (hu_fr : ∀ z ∈ frontier {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, u z = 0)
    (hcon : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, ∀ w : V,
      lam * ν (s z) w = φ₀ w * (-u z) - fderiv ℝ u z (clProj hx₀.2 eH w - φ₀ w • z))
    (hν_cone : ∀ p : M, ν p ∈ openDualCone C) :
    Tendsto (fun p : M ↦ Metric.infDist (ν p) (frontier (openDualCone C)))
      (cocompact M) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
  let UΩ : Set E := {z : E | ιH z ∈ C}
  let ρ : M → E := fun p ↦ clProj hx₀.2 eH ((φ₀ (f p))⁻¹ • f p)
  let SΩ : Set V := closure (coneCrossSection C φ₀)
  have hSΩ_comp : IsCompact SΩ := hC.isCompact_closure_coneCrossSection hφ₀
  have hSΩ_eq : SΩ = closure C ∩ {w : V | φ₀ w = 1} := hC.closure_coneCrossSection hφ₀
  have hbound : ∀ p : M,
      Metric.infDist (ν p) (frontier (openDualCone C)) ≤ lam⁻¹ * ‖φ₀‖ * (-u (ρ p)) := fun p ↦ by
    obtain ⟨wp, hwp_mem, hwp_min⟩ :=
      hSΩ_comp.exists_isMinOn ⟨x₀, subset_closure hx₀⟩ (ν p).continuous.continuousOn
    have hwp_cl : wp ∈ closure C := (hSΩ_eq ▸ hwp_mem).1
    have hwp_φ₀ : φ₀ wp = 1 := (hSΩ_eq ▸ hwp_mem).2
    have hwp_ne : wp ≠ 0 := fun h0 ↦ by simp [h0] at hwp_φ₀
    let tp : ℝ := ν p wp
    have htp_pos : 0 < tp := pos_of_mem_openDualCone_closure (hν_cone p) hwp_ne hwp_cl
    let ηp : StrongDual ℝ V := ν p - tp • φ₀
    have hη_cl : ηp ∈ closure (openDualCone C) := by
      rw [mem_closure_openDualCone_iff hC]
      intro w hw
      by_cases hw0 : w = 0
      · simp [hw0]
      have hφw_pos : 0 < φ₀ w := pos_of_mem_openDualCone_closure hφ₀ hw0 hw
      have hw_SΩ : (φ₀ w)⁻¹ • w ∈ SΩ := by
        rw [hSΩ_eq]
        refine ⟨hC.closure_smul_mem hw (inv_nonneg.mpr hφw_pos.le), ?_⟩
        simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hφw_pos.ne']
      have hmin : tp ≤ ν p ((φ₀ w)⁻¹ • w) := hwp_min hw_SΩ
      rw [map_smul, smul_eq_mul] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin hφw_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hφw_pos.ne', one_mul] at hmul
      simp only [ηp, sub_apply, smul_apply, smul_eq_mul]
      linarith
    have hη_notOpen : ηp ∉ openDualCone C := fun hmem ↦ by
      have hpos := pos_of_mem_openDualCone_closure hmem hwp_ne hwp_cl
      have hzero : ηp wp = 0 := by simp [ηp, tp, hwp_φ₀]
      linarith
    have hη_fr : ηp ∈ frontier (openDualCone C) :=
      hC.isSharpConvexCone_openDualCone.frontier_eq.symm ▸ ⟨hη_cl, hη_notOpen⟩
    have hι_SΩ : ιH (ρ p) ∈ SΩ := subset_closure ⟨hρ_mem p, φ₀_apply_ιH hx₀.2 eH (ρ p)⟩
    have htp_le : tp ≤ lam⁻¹ * (-u (ρ p)) := by
      have h1 : tp ≤ ν p (ιH (ρ p)) := hwp_min hι_SΩ
      have h2 := hcon (ρ p) (hρ_mem p) (ιH (ρ p))
      rw [hs_ρ p, φ₀_apply_ιH hx₀.2 eH (ρ p), clProj_apply_ιH hx₀.2 eH (ρ p), one_mul, one_smul,
        sub_self, map_zero, sub_zero] at h2
      have h3 : ν p (ιH (ρ p)) = lam⁻¹ * (-u (ρ p)) := by
        rw [← h2, inv_mul_cancel_left₀ hS.lam_pos.ne']
      linarith
    calc Metric.infDist (ν p) (frontier (openDualCone C))
        ≤ dist (ν p) ηp := Metric.infDist_le_dist_of_mem hη_fr
      _ = ‖tp • φ₀‖ := by simp [ηp]
      _ = tp * ‖φ₀‖ := by rw [norm_smul, Real.norm_of_nonneg htp_pos.le]
      _ ≤ lam⁻¹ * (-u (ρ p)) * ‖φ₀‖ := mul_le_mul_of_nonneg_right htp_le (norm_nonneg _)
      _ = lam⁻¹ * ‖φ₀‖ * (-u (ρ p)) := by ring
  have hu_tendsto : Tendsto (fun p : M ↦ -u (ρ p)) (cocompact M) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let Kδ : Set E := closure UΩ ∩ u ⁻¹' Set.Iic (-δ)
    have hKδ_closed : IsClosed Kδ :=
      hu_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    have hKδ_comp : IsCompact Kδ := hUΩ_cl_comp.of_isClosed_subset hKδ_closed inter_subset_left
    have hKδ_sub : Kδ ⊆ UΩ := fun z hz ↦ by
      by_contra hnot
      have hfr : z ∈ frontier UΩ := ⟨hz.1, by rwa [hUΩ_open.interior_eq]⟩
      have hle : u z ≤ -δ := hz.2
      rw [hu_fr z hfr] at hle
      linarith
    have hsKδ_comp : IsCompact (s '' Kδ) := hKδ_comp.image_of_continuousOn (hs_cont.mono hKδ_sub)
    refine Filter.mem_of_superset hsKδ_comp.compl_mem_cocompact fun p hp ↦ ?_
    change dist (-u (ρ p)) 0 < δ
    have hρ_not : ρ p ∉ Kδ := fun hmem ↦ hp ⟨ρ p, hmem, hs_ρ p⟩
    have hlt : -u (ρ p) < δ := by
      have hnot_le : ¬ (u (ρ p) ≤ -δ) := fun h ↦ hρ_not ⟨subset_closure (hρ_mem p), h⟩
      linarith
    rw [Real.dist_0_eq_abs, abs_of_pos (neg_pos.mpr (hu_neg (ρ p) (hρ_mem p)))]
    exact hlt
  have hrhs : Tendsto (fun p : M ↦ lam⁻¹ * ‖φ₀‖ * (-u (ρ p))) (cocompact M) (𝓝 0) := by
    simpa only [mul_zero] using hu_tendsto.const_mul (lam⁻¹ * ‖φ₀‖)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun p ↦ Metric.infDist_nonneg) hbound

/-- **Joint Supporting-Incidence Ray Accumulation** for `(f, ν)` via the penalized Euclidean
minimization `F_t(z) = u(z) + t φ(ιH z) + ‖z - y‖²`. -/
private lemma conormal_joint_supporting_acc
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam)
    {φ₀ : StrongDual ℝ V} (hφ₀ : φ₀ ∈ openDualCone C)
    {x₀ : V} (hx₀ : φ₀ x₀ = 1)
    (eH : LinearMap.ker φ₀.toLinearMap ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n) → M} {u : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ}
    (hK_pos : 0 < K)
    (h0_UΩ : (0 : EuclideanSpace ℝ (Fin n)) ∈ {z | x₀ + (eH.symm z : V) ∈ C})
    (hUΩ_open : IsOpen {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hUΩ_conv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hUΩ_cl_comp : IsCompact (closure {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}))
    (hρ_mem : ∀ p : M, clProj hx₀ eH ((φ₀ (f p))⁻¹ • f p) ∈
      {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hρ_s : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      clProj hx₀ eH ((φ₀ (f (s z)))⁻¹ • f (s z)) = z)
    (hρ_cont : Continuous fun p : M ↦ clProj hx₀ eH ((φ₀ (f p))⁻¹ • f p))
    (hu_cont : ContinuousOn u (closure {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}))
    (hu_smooth : ContDiffOn ℝ ∞ u {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C})
    (hu_neg : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, u z < 0)
    (hu_fr : ∀ z ∈ frontier {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, u z = 0)
    (hf_s : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      f (s z) = (-u z)⁻¹ • (x₀ + (eH.symm z : V)))
    (hcon : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C}, ∀ w : V,
      lam * ν (s z) w = φ₀ w * (-u z) - fderiv ℝ u z (clProj hx₀ eH w - φ₀ w • z))
    (hg_diff : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      DifferentiableAt ℝ
        (fun z' ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z)
    (hg_pos : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 →
        0 < inner ℝ (fderiv ℝ (fun z' ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z v) v)
    (hg_det : ∀ z ∈ {z : EuclideanSpace ℝ (Fin n) | x₀ + (eH.symm z : V) ∈ C},
      (fderiv ℝ (fun z' ↦
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u z')) z).det =
          K * (-u z)⁻¹ ^ (n + 2))
    {v : V} {φ : StrongDual ℝ V} (hsupp : IsPosSupportingFunctionalAt C v φ)
    {U : Set V} (hU : U ∈ 𝓝 v) {W : Set (StrongDual ℝ V)} (hW : W ∈ 𝓝 φ)
    {K_M : Set M} (hKM : IsCompact K_M) :
    ∃ p : M, p ∉ K_M ∧ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c • f p ∈ U ∧ d • ν p ∈ W := by
  let E := EuclideanSpace ℝ (Fin n)
  let ιV : E →L[ℝ] V := (LinearMap.ker φ₀.toLinearMap).subtypeL.comp eH.symm.toContinuousLinearMap
  let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
  let UΩ : Set E := {z : E | ιH z ∈ C}
  let πH : V →L[ℝ] E := clProj hx₀ eH
  let ρ : M → E := fun p ↦ πH ((φ₀ (f p))⁻¹ • f p)
  have hιH_cont : Continuous ιH := continuous_const.add ιV.continuous
  have hιH_cl : ∀ z ∈ closure UΩ, ιH z ∈ closure C := fun z hz ↦
    closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hw)
      (image_closure_subset_closure_image hιH_cont ⟨z, hz, rfl⟩)
  have hφ₀_v_pos : 0 < φ₀ v := pos_of_mem_openDualCone_closure hφ₀ hsupp.1 hsupp.2.2.1.1
  let v₁ : V := (φ₀ v)⁻¹ • v
  have hv₁_φ₀ : φ₀ v₁ = 1 := by
    simp [v₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hφ₀_v_pos.ne']
  have hv₁_fr : v₁ ∈ frontier C := hC.frontier_smul_mem hsupp.2.2.1 (inv_pos.mpr hφ₀_v_pos)
  let y : E := πH v₁
  have hιH_y : ιH y = v₁ := ιH_clProj hx₀ eH hv₁_φ₀
  have hy_cl : y ∈ closure UΩ := clProj_mem_closure_UΩ hC hφ₀ hx₀ eH hv₁_fr.1 hv₁_φ₀
  have hy_notU : y ∉ UΩ := fun hyU ↦ by
    have hv₁_C : v₁ ∈ C := hιH_y ▸ hyU
    exact hv₁_fr.2 (hC.isOpen.interior_eq.symm ▸ hv₁_C)
  have hy_fr : y ∈ frontier UΩ := ⟨hy_cl, by rwa [hUΩ_open.interior_eq]⟩
  have hφ_y : φ (ιH y) = 0 := by simp [hιH_y, v₁, map_smul, hsupp.2.2.2.1]
  have hφ_nonneg : ∀ z ∈ closure UΩ, 0 ≤ φ (ιH z) := fun z hz ↦ hsupp.2.2.2.2 (hιH_cl z hz)
  have hφ_pos : ∀ z ∈ UΩ, 0 < φ (ιH z) := fun z hz ↦ hsupp.pos_on_cone hC hz
  obtain ⟨δ_U, hδU_pos, hδU_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ_W, hδW_pos, hδW_sub⟩ := Metric.mem_nhds_iff.mp hW
  have hρK_closed : IsClosed (ρ '' K_M) := (hKM.image hρ_cont).isClosed
  have hy_not_ρK : y ∉ ρ '' K_M := fun ⟨p, _, hp⟩ ↦ hy_notU (hp ▸ hρ_mem p)
  obtain ⟨r_K, hrK_pos, hrK_ball⟩ := Metric.isOpen_iff.mp hρK_closed.isOpen_compl y hy_not_ρK
  obtain ⟨R_Ω, hRΩ_sub⟩ := hUΩ_cl_comp.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R_Ω 1
  have hR_norm : ∀ z ∈ closure UΩ, ‖z‖ ≤ R := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hRΩ_sub hz)).trans (le_max_left R_Ω 1)
  obtain ⟨z_max, _, hz_max⟩ := hUΩ_cl_comp.exists_isMaxOn ⟨0, subset_closure h0_UΩ⟩ hu_cont.neg
  let M_u : ℝ := max (-u z_max) 1
  have hMu_pos : 0 < M_u := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hMu_le : ∀ z ∈ closure UΩ, -u z ≤ M_u := fun z hz ↦ (hz_max hz).trans (le_max_left _ 1)
  let r_target : ℝ := min r_K (δ_U / (φ₀ v * (‖ιV‖ + 1)))
  have hr_target_pos : 0 < r_target := lt_min hrK_pos (by positivity)
  let η : ℝ := r_target ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos hr_target_pos
  let K_η : Set E := closure UΩ ∩ u ⁻¹' Set.Iic (-η)
  have hKη_closed : IsClosed K_η :=
    hu_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hKη_comp : IsCompact K_η := hUΩ_cl_comp.of_isClosed_subset hKη_closed inter_subset_left
  have hKη_sub : K_η ⊆ UΩ := fun z hz ↦ by
    by_contra hnot
    have hfr : z ∈ frontier UΩ := ⟨hz.1, by rwa [hUΩ_open.interior_eq]⟩
    have hle : u z ≤ -η := hz.2
    rw [hu_fr z hfr] at hle
    linarith
  have hmη_ex : ∃ m_η : ℝ, 0 < m_η ∧ ∀ z ∈ K_η, m_η ≤ φ (ιH z) := by
    by_cases hne : K_η.Nonempty
    · obtain ⟨zₘ, hzₘ, hmin⟩ :=
        hKη_comp.exists_isMinOn hne (φ.continuous.comp hιH_cont).continuousOn
      exact ⟨φ (ιH zₘ), hφ_pos zₘ (hKη_sub hzₘ), fun z hz ↦ hmin hz⟩
    · refine ⟨1, zero_lt_one, fun z hz ↦ False.elim (hne ⟨z, hz⟩)⟩
  obtain ⟨m_η, hmη_pos, hmη_le⟩ := hmη_ex
  let B_err : ℝ := ‖φ₀‖ * M_u + 2 * (R + ‖y‖) * (‖πH‖ + ‖φ₀‖ * R)
  have hBerr_nonneg : 0 ≤ B_err := by
    have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right R_Ω 1)
    positivity
  let t : ℝ := max (M_u / m_η) (B_err / δ_W) + 1
  have ht_pos : 0 < t := by positivity
  have ht_gt_Mu : M_u / m_η < t := by linarith [le_max_left (M_u / m_η) (B_err / δ_W)]
  have ht_gt_Berr : B_err / δ_W < t := by linarith [le_max_right (M_u / m_η) (B_err / δ_W)]
  let F : E → ℝ := fun z ↦ u z + t * φ (ιH z) + ‖z - y‖ ^ 2
  have hF_cont : ContinuousOn F (closure UΩ) :=
    (hu_cont.add (continuousOn_const.mul (φ.continuous.comp hιH_cont).continuousOn)).add
      ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  obtain ⟨zt, hzt_cl, hzt_min⟩ := hUΩ_cl_comp.exists_isMinOn ⟨0, subset_closure h0_UΩ⟩ hF_cont
  have hFzt_neg : F zt < 0 := by
    obtain ⟨ε, hε, hblow⟩ := exists_infinite_boundary_slope hUΩ_open hUΩ_conv h0_UΩ hK_pos
      hu_smooth hu_neg hg_diff hg_pos hg_det hy_fr (t * φ x₀ + ‖y‖ ^ 2)
    let z₀ : E := (1 - ε) • y
    have hz₀_U : z₀ ∈ UΩ := by
      have h := hUΩ_conv.combo_closure_interior_mem_interior hy_cl
        (hUΩ_open.interior_eq.symm ▸ h0_UΩ) (sub_nonneg.mpr hε.2) hε.1 (sub_add_cancel 1 ε)
      rw [hUΩ_open.interior_eq, smul_zero, add_zero] at h
      exact h
    have hιH_z₀ : ιH z₀ = (1 - ε) • ιH y + ε • x₀ := by
      dsimp only [ιH, z₀]
      rw [map_smul, Submodule.coe_smul_of_tower, smul_add]
      module
    have hφ_z₀ : φ (ιH z₀) = ε * φ x₀ := by
      rw [hιH_z₀, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφ_y, mul_zero, zero_add]
    have hdiff_z₀ : z₀ - y = (-ε) • y := by dsimp only [z₀]; module
    have hnorm_z₀ : ‖z₀ - y‖ ^ 2 ≤ ε * ‖y‖ ^ 2 := by
      rw [hdiff_z₀, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε.1, mul_pow]
      have hsq : ε ^ 2 ≤ ε := by nlinarith [hε.1, hε.2]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hFz₀_neg : F z₀ < 0 := by
      dsimp only [F]
      rw [hφ_z₀]
      linarith
    exact (hzt_min (subset_closure hz₀_U)).trans_lt hFz₀_neg
  have hzt_U : zt ∈ UΩ := by
    by_contra hnot
    have hfr : zt ∈ frontier UΩ := ⟨hzt_cl, by rwa [hUΩ_open.interior_eq]⟩
    have hge : 0 ≤ F zt := by
      dsimp only [F]
      rw [hu_fr zt hfr, zero_add]
      exact add_nonneg (mul_nonneg ht_pos.le (hφ_nonneg zt hzt_cl)) (sq_nonneg _)
    linarith
  have hzt_dist : ‖zt - y‖ < r_target := by
    have hφt_lt : φ (ιH zt) < m_η := by
      have h1 : t * φ (ιH zt) < -u zt := by
        dsimp only [F] at hFzt_neg
        nlinarith [sq_nonneg ‖zt - y‖]
      have h2 : t * φ (ιH zt) < t * m_η := by
        have hMu_lt : M_u < t * m_η := (div_lt_iff₀ hmη_pos).mp ht_gt_Mu
        linarith [hMu_le zt hzt_cl]
      exact lt_of_mul_lt_mul_left h2 ht_pos.le
    have hzt_notKη : zt ∉ K_η := fun hmem ↦ (hmη_le zt hmem).not_gt hφt_lt
    have hu_gt : -η < u zt := by
      have hnot_le : ¬ (u zt ≤ -η) := fun h ↦ hzt_notKη ⟨hzt_cl, h⟩
      linarith
    have hsq_lt : ‖zt - y‖ ^ 2 < r_target ^ 2 := by
      dsimp only [F] at hFzt_neg
      have hφnn : 0 ≤ t * φ (ιH zt) := mul_nonneg ht_pos.le (hφ_nonneg zt hzt_cl)
      dsimp only [η] at hu_gt
      linarith
    nlinarith [norm_nonneg (zt - y), hr_target_pos]
  have hszt_notK : s zt ∉ K_M := fun hmem ↦ by
    have hball : zt ∈ ball y r_K := by
      rw [mem_ball, dist_eq_norm]
      exact hzt_dist.trans_le (min_le_left _ _)
    exact hrK_ball hball ⟨s zt, hmem, hρ_s zt hzt_U⟩
  have hF_locMin : IsLocalMin F zt := by
    filter_upwards [hUΩ_open.mem_nhds hzt_U] with z hz
    exact hzt_min (subset_closure hz)
  have hdu_zt : HasFDerivAt u (fderiv ℝ u zt) zt :=
    ((hu_smooth.contDiffAt (hUΩ_open.mem_nhds hzt_U)).differentiableAt (by simp)).hasFDerivAt
  have hφι_zt : HasFDerivAt (fun z ↦ φ (ιH z)) (φ.comp ιV) zt := by
    have h1 : (fun z ↦ φ (ιH z)) = fun z ↦ φ x₀ + (φ.comp ιV) z := by
      funext z; simp [ιH, ιV, map_add]
    rw [h1]
    exact (φ.comp ιV).hasFDerivAt.const_add (φ x₀)
  have hF_fderiv :=
    (hdu_zt.add (hφι_zt.const_mul t)).add (((hasFDerivAt_id zt).sub_const y).norm_sq)
  have hF_zero := hF_locMin.hasFDerivAt_eq_zero hF_fderiv
  have hdu_zt_eq : ∀ h : E, fderiv ℝ u zt h = -(t * φ (ιV h)) - 2 * inner ℝ (zt - y) h := fun h ↦ by
    have happ := congrArg (fun L : E →L[ℝ] ℝ ↦ L h) hF_zero
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, zero_apply] at happ
    change fderiv ℝ u zt h + t * φ (ιV h) + (2 : ℕ) * inner ℝ (zt - y) h = 0 at happ
    norm_num at happ
    linarith
  let c : ℝ := φ₀ v * (-u zt)
  have hc_pos : 0 < c := mul_pos hφ₀_v_pos (neg_pos.mpr (hu_neg zt hzt_U))
  let d : ℝ := lam / t
  have hd_pos : 0 < d := div_pos hS.lam_pos ht_pos
  have hcf_U : c • f (s zt) ∈ U := by
    apply hδU_sub
    rw [mem_ball, dist_eq_norm]
    have hcf_eq : c • f (s zt) = φ₀ v • ιH zt := by
      rw [hf_s zt hzt_U, smul_smul]
      dsimp only [c]
      rw [mul_assoc, mul_inv_cancel₀ (neg_pos.mpr (hu_neg zt hzt_U)).ne', mul_one]
    have hv_eq : φ₀ v • ιH y = v := by
      rw [hιH_y]
      dsimp only [v₁]
      rw [smul_smul, mul_inv_cancel₀ hφ₀_v_pos.ne', one_smul]
    have hsub : c • f (s zt) - v = φ₀ v • ιV (zt - y) := by
      calc c • f (s zt) - v = φ₀ v • ιH zt - φ₀ v • ιH y := by rw [hcf_eq, hv_eq]
        _ = φ₀ v • (ιH zt - ιH y) := (smul_sub _ _ _).symm
        _ = φ₀ v • ιV (zt - y) := by congr 1; simp only [ιH, ιV, map_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hφ₀_v_pos.le]
    have h1 : φ₀ v * ‖ιV (zt - y)‖ ≤ φ₀ v * ‖ιV‖ * ‖zt - y‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ιV.le_opNorm (zt - y)) hφ₀_v_pos.le
    have h2 : φ₀ v * ‖ιV‖ * ‖zt - y‖ < φ₀ v * (‖ιV‖ + 1) * r_target := by
      calc φ₀ v * ‖ιV‖ * ‖zt - y‖ ≤ φ₀ v * (‖ιV‖ + 1) * ‖zt - y‖ := by
            have hle : φ₀ v * ‖ιV‖ ≤ φ₀ v * (‖ιV‖ + 1) := by linarith
            exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ < φ₀ v * (‖ιV‖ + 1) * r_target :=
            mul_lt_mul_of_pos_left hzt_dist (by positivity)
    have h3 : φ₀ v * (‖ιV‖ + 1) * r_target ≤ δ_U := by
      have hrt : r_target ≤ δ_U / (φ₀ v * (‖ιV‖ + 1)) := min_le_right _ _
      calc φ₀ v * (‖ιV‖ + 1) * r_target
          ≤ φ₀ v * (‖ιV‖ + 1) * (δ_U / (φ₀ v * (‖ιV‖ + 1))) :=
            mul_le_mul_of_nonneg_left hrt (by positivity)
        _ = δ_U := mul_div_cancel₀ _ (by positivity)
    linarith
  have hdν_W : d • ν (s zt) ∈ W := by
    apply hδW_sub
    rw [mem_ball, dist_eq_norm]
    have hnorm_le : ‖d • ν (s zt) - φ‖ ≤ B_err / t := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      have hcon_w := hcon zt hzt_U w
      rw [hdu_zt_eq] at hcon_w
      change lam * ν (s zt) w = φ₀ w * (-u zt) -
        (-(t * φ (eH.symm (πH w - φ₀ w • zt) : V)) - 2 * inner ℝ (zt - y) (πH w - φ₀ w • zt))
        at hcon_w
      rw [ιV_clProj_sub hx₀ eH zt w, map_sub, map_smul, smul_eq_mul] at hcon_w
      have hdiff : (d • ν (s zt) - φ) w =
          (φ₀ w * (-u zt - t * φ (ιH zt)) +
            2 * inner ℝ (zt - y) (πH w - φ₀ w • zt)) / t := by
        simp only [sub_apply, smul_apply, smul_eq_mul, d]
        field_simp [ht_pos.ne']
        linarith
      have hrem_pos : 0 ≤ -u zt - t * φ (ιH zt) := by
        dsimp only [F] at hFzt_neg
        nlinarith [sq_nonneg ‖zt - y‖]
      have hrem_le : -u zt - t * φ (ιH zt) ≤ M_u := by
        have h1 : 0 ≤ t * φ (ιH zt) := mul_nonneg ht_pos.le (hφ_nonneg zt hzt_cl)
        linarith [hMu_le zt hzt_cl]
      have hterm1 : |φ₀ w * (-u zt - t * φ (ιH zt))| ≤ ‖φ₀‖ * M_u * ‖w‖ := by
        rw [abs_mul, abs_of_nonneg hrem_pos]
        have hφw : |φ₀ w| ≤ ‖φ₀‖ * ‖w‖ := by simpa [Real.norm_eq_abs] using φ₀.le_opNorm w
        calc |φ₀ w| * (-u zt - t * φ (ιH zt)) ≤ (‖φ₀‖ * ‖w‖) * M_u :=
              mul_le_mul hφw hrem_le hrem_pos (by positivity)
          _ = ‖φ₀‖ * M_u * ‖w‖ := by ring
      have hzt_y_le : ‖zt - y‖ ≤ R + ‖y‖ :=
        (norm_sub_le zt y).trans (add_le_add (hR_norm zt hzt_cl) le_rfl)
      have hvec_le : ‖πH w - φ₀ w • zt‖ ≤ (‖πH‖ + ‖φ₀‖ * R) * ‖w‖ := by
        calc ‖πH w - φ₀ w • zt‖ ≤ ‖πH w‖ + ‖φ₀ w • zt‖ := norm_sub_le _ _
          _ ≤ ‖πH‖ * ‖w‖ + |φ₀ w| * ‖zt‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              exact add_le_add (πH.le_opNorm w) le_rfl
          _ ≤ ‖πH‖ * ‖w‖ + (‖φ₀‖ * ‖w‖) * R := by
              have hφw : |φ₀ w| ≤ ‖φ₀‖ * ‖w‖ := by simpa [Real.norm_eq_abs] using φ₀.le_opNorm w
              exact add_le_add le_rfl
                (mul_le_mul hφw (hR_norm zt hzt_cl) (norm_nonneg _) (by positivity))
          _ = (‖πH‖ + ‖φ₀‖ * R) * ‖w‖ := by ring
      have hterm2 : |2 * inner ℝ (zt - y) (πH w - φ₀ w • zt)| ≤
          2 * (R + ‖y‖) * (‖πH‖ + ‖φ₀‖ * R) * ‖w‖ := by
        rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        have hcs : |inner ℝ (zt - y) (πH w - φ₀ w • zt)| ≤ ‖zt - y‖ * ‖πH w - φ₀ w • zt‖ :=
          abs_real_inner_le_norm _ _
        have hmul : ‖zt - y‖ * ‖πH w - φ₀ w • zt‖ ≤
            (R + ‖y‖) * ((‖πH‖ + ‖φ₀‖ * R) * ‖w‖) :=
          mul_le_mul hzt_y_le hvec_le (norm_nonneg _) (by
            have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right R_Ω 1)
            positivity)
        linarith
      rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos ht_pos]
      have hnum : |φ₀ w * (-u zt - t * φ (ιH zt)) +
          2 * inner ℝ (zt - y) (πH w - φ₀ w • zt)| ≤ B_err * ‖w‖ := by
        calc |φ₀ w * (-u zt - t * φ (ιH zt)) + 2 * inner ℝ (zt - y) (πH w - φ₀ w • zt)|
            ≤ |φ₀ w * (-u zt - t * φ (ιH zt))| +
                |2 * inner ℝ (zt - y) (πH w - φ₀ w • zt)| := abs_add_le _ _
          _ ≤ ‖φ₀‖ * M_u * ‖w‖ + 2 * (R + ‖y‖) * (‖πH‖ + ‖φ₀‖ * R) * ‖w‖ :=
              add_le_add hterm1 hterm2
          _ = B_err * ‖w‖ := by dsimp only [B_err]; ring
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum ht_pos.le
    have hlt : B_err / t < δ_W := (div_lt_iff₀ ht_pos).mpr
      (by linarith [(div_lt_iff₀ hδW_pos).mp ht_gt_Berr])
    exact hnorm_le.trans_lt hlt
  exact ⟨s zt, hszt_notK, c, d, hc_pos, hd_pos, hcf_U, hdν_W⟩

end ConormalDualityHelpers

section MainTheorem

/-- **Proof (under standard Lean axioms) of Calabi–Cheng–Yau Legendre Conormal Duality**:
For any Blaschke-normalized hyperbolic affine sphere `(f, ν, lam)` on `(M, g)` (`n ≥ 1`) in
`(V, vol)` asymptotic to a sharp open convex cone `C ⊆ V`, its conormal Legendre dual satisfies
`HasLegendreDualInOpenDualCone vol C f ν lam`. -/
theorem cheng_yau_calabi_legendre_duality_proof
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) :
    HasLegendreDualInOpenDualCone vol C f ν lam := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨φ₀, hφ₀, x₀, hx₀, eH, s, u, K, hK_pos, h0_UΩ, hUΩ_open, hUΩ_conv, hUΩ_cl_comp,
    hρ_mem, hρ_s, hs_ρ, hρ_cont, hs_cont, hu_cont, hu_smooth, hu_neg, hu_fr, hf_s, hcon,
    hg_diff, _, hg_pos, hg_det⟩ :=
    exists_global_radial_potential hn hdim hvol hC hS hB hasymp
  have hx₀1 : φ₀ x₀ = 1 := hx₀.2
  let ιH : E → V := fun z ↦ x₀ + (eH.symm z : V)
  let ρ : M → E := fun p ↦ clProj hx₀1 eH ((φ₀ (f p))⁻¹ • f p)
  have hs_ρ' : ∀ p : M, s (ρ p) = p := hs_ρ
  have hν_cone : ∀ p : M, ν p ∈ openDualCone C := fun p w hw0 hw_cl ↦ by
    have hφw_pos : 0 < φ₀ w := pos_of_mem_openDualCone_closure hφ₀ hw0 hw_cl
    let w₁ : V := (φ₀ w)⁻¹ • w
    have hw₁_φ₀ : φ₀ w₁ = 1 := by
      simp [w₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hφw_pos.ne']
    let y : E := clProj hx₀1 eH w₁
    have hιH_y : ιH y = w₁ := ιH_clProj hx₀1 eH hw₁_φ₀
    have hy_cl := clProj_mem_closure_UΩ hC hφ₀ hx₀1 eH
      (hC.closure_smul_mem hw_cl (inv_nonneg.mpr hφw_pos.le)) hw₁_φ₀
    have h1 := hcon (ρ p) (hρ_mem p) (ιH y)
    change lam * ν (s (ρ p)) (ιH y) =
      φ₀ (ιH y) * (-u (ρ p)) - fderiv ℝ u (ρ p) (clProj hx₀1 eH (ιH y) - φ₀ (ιH y) • ρ p) at h1
    rw [hs_ρ' p, φ₀_apply_ιH hx₀1 eH y, clProj_apply_ιH hx₀1 eH y, one_mul, one_smul] at h1
    have hlt := tangent_lt_zero_closure hUΩ_open hUΩ_conv hu_smooth hu_neg hg_diff hg_pos
      (hρ_mem p) hy_cl
    change u (ρ p) + fderiv ℝ u (ρ p) (y - ρ p) < 0 at hlt
    have hνw₁_pos : 0 < ν p w₁ := by
      have hmul_pos : 0 < lam * ν p w₁ := by rw [← hιH_y]; linarith
      exact pos_of_mul_pos_right hmul_pos hS.lam_pos.le
    have hw_eq : w = φ₀ w • w₁ := by
      dsimp only [w₁]; rw [smul_smul, mul_inv_cancel₀ hφw_pos.ne', one_smul]
    rw [hw_eq, map_smul, smul_eq_mul]
    exact mul_pos hφw_pos hνw₁_pos
  have hdual_ray : ∀ φ ∈ openDualCone C, ∃! p : M, ∃ t : ℝ, 0 < t ∧ ν p = t • φ := fun φ hφ ↦
    conormal_dual_unique_ray hC hS hx₀1 eH h0_UΩ hUΩ_open hUΩ_conv hUΩ_cl_comp hρ_mem hs_ρ
      hu_cont hu_smooth hu_neg hu_fr hf_s hcon hg_diff hg_pos hφ
  have hν_inj : Function.Injective ν := fun p₁ p₂ heq ↦
    (hdual_ray (ν p₂) (hν_cone p₂)).unique
      ⟨1, zero_lt_one, by simpa using heq⟩ ⟨1, zero_lt_one, by simp⟩
  have hν_proper : IsProperMap ν :=
    conormal_isProperMap hS hx₀1 eH hK_pos h0_UΩ hUΩ_open hUΩ_conv hUΩ_cl_comp hρ_mem hs_ρ
      hs_cont hu_cont hu_smooth hu_neg hu_fr hcon hg_diff hg_pos hg_det
  have hν_closedEmb : Topology.IsClosedEmbedding ν :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      hS.contMDiff_conormal.continuous hν_inj hν_proper.isClosedMap
  have hν_infDist : Tendsto (fun p : M ↦ Metric.infDist (ν p) (frontier (openDualCone C)))
      (cocompact M) (𝓝 0) :=
    conormal_tendsto_infDist hC hS hφ₀ hx₀ eH hUΩ_open hUΩ_cl_comp hρ_mem hs_ρ hs_cont
      hu_cont hu_neg hu_fr hcon hν_cone
  have hjoint : ∀ ⦃v : V⦄ ⦃φ : StrongDual ℝ V⦄, IsPosSupportingFunctionalAt C v φ →
      ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃W : Set (StrongDual ℝ V)⦄, W ∈ 𝓝 φ →
        ∀ ⦃K_M : Set M⦄, IsCompact K_M →
          ∃ p : M, p ∉ K_M ∧ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c • f p ∈ U ∧ d • ν p ∈ W :=
    fun _ _ hsupp _ hU _ hW _ hKM ↦
      conormal_joint_supporting_acc hC hS hφ₀ hx₀1 eH hK_pos h0_UΩ hUΩ_open hUΩ_conv hUΩ_cl_comp
        hρ_mem hρ_s hρ_cont hu_cont hu_smooth hu_neg hu_fr hf_s hcon hg_diff hg_pos hg_det
        hsupp hU hW hKM
  have hray_eq : rayAccumulationSet ν =
      {φ : StrongDual ℝ V | φ ≠ 0 ∧ φ ∈ frontier (openDualCone C)} := by
    refine Subset.antisymm
      (rayAccumulationSet_subset_frontier_of_tendsto_infDist hC.isSharpConvexCone_openDualCone
        hν_proper hν_infDist) ?_
    rintro φ ⟨hφ0, hφ_fr⟩
    have hφ_notOpen : φ ∉ openDualCone C :=
      (hC.isSharpConvexCone_openDualCone.frontier_eq ▸ hφ_fr).2
    rw [mem_openDualCone_iff] at hφ_notOpen
    push Not at hφ_notOpen
    obtain ⟨v, hv0, hv_cl, hφv_le⟩ := hφ_notOpen
    have hφv_eq : φ v = 0 :=
      le_antisymm hφv_le (nonneg_of_mem_closure_openDualCone hφ_fr.1 hv_cl)
    have hv_notC : v ∉ C := fun hvC ↦
      (hC.mem_iff_forall_closure_openDualCone.mp hvC φ hφ_fr.1 hφ0).ne' hφv_eq
    have hv_fr : v ∈ frontier C := hC.frontier_eq.symm ▸ ⟨hv_cl, hv_notC⟩
    have hsupp : IsPosSupportingFunctionalAt C v φ :=
      ⟨hv0, hφ0, hv_fr, hφv_eq, fun _ hw ↦ nonneg_of_mem_closure_openDualCone hφ_fr.1 hw⟩
    refine ⟨hφ0, fun W hW K_M hKM ↦ ?_⟩
    obtain ⟨p, hpK, _, d, _, hd, _, hdW⟩ := hjoint hsupp univ_mem hW hKM
    exact ⟨p, hpK, d, hd, hdW⟩
  exact
    { rawDual_sphere := hS.legendreDual
      rawDual_blaschke := hB.legendreDual hdim hvol hS
      normalizedDual_sphere := hS.volumeNormalizedLegendreDual
      normalizedDual_blaschke := hB.volumeNormalizedLegendreDual hdim hvol hS
      dual_asymptotic :=
        { range_subset := by rintro _ ⟨p, rfl⟩; exact hν_cone p
          isClosedEmbedding := hν_closedEmb
          isProperMap := hν_proper
          tendsto_infDist := hν_infDist
          rayAccumulationSet_eq := hray_eq }
      dual_unique_ray := hdual_ray
      joint_supporting_acc := hjoint }

end MainTheorem

end TauCeti
