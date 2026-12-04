module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import TauCeti.Analysis.Convex.Section.Basic

import PaperLib.Analysis.PDE.MongeAmpere.BoundaryHeight
import PaperLib.Analysis.PDE.MongeAmpere.DomainGeometry
import PaperLib.Analysis.PDE.MongeAmpere.GlobalBounds
import PaperLib.Analysis.PDE.MongeAmpere.Sb.MongeAmpereC2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Boundary Tangent-Section Localization for the Real Monge–Ampère Equation

Foundational boundary tangent-section localization theorems for classical convex solutions
`u ∈ C(closure Ω) ∩ C²(Ω)` of `lam ≤ mongeAmpereDet u ≤ Lam` on bounded convex domains
`Ω ⊆ ℝⁿ` (`n ≥ 1`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external regularity axioms.

## Main results

- `PaperLib.MongeAmpere.Regularity.exists_unimodular_interior_section_normalization`
- `PaperLib.MongeAmpere.Regularity.mongeAmpere_maximal_tangent_section_localization`
- `PaperLib.MongeAmpere.Regularity.savin_tangent_section_localization_of_hessian_bound`
- `PaperLib.MongeAmpere.Regularity.savin_tangent_section_localization_dim_one`
- `PaperLib.MongeAmpere.Regularity.savin_tangent_section_localization_c4_domain`

## References

- O. Savin, *Pointwise $C^{2,\alpha}$ estimates at the boundary for the Monge–Ampère equation*,
  J. Amer. Math. Soc. 26 (2013), 63–99.
- A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2017, Chapter 3.
- C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016.
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian
  dotProduct_mongeAmpereHessian_mulVec isUniformlyConvexDomainOfClass_ball
  isUniformlyConvexDomainOfClass_iff mongeAmpereDet mongeAmpereDet_apply
  mongeAmpereDet_mongeAmpereBowl mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_posSemidef_of_convexOn uniformlyEllipticOn_hessian_and_cofactor_of_bounds)
open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open TauCeti TauCeti.PDE TauCeti.PDE.MongeAmpere
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace PaperLib.MongeAmpere.Regularity

section Helpers

private def coordZeroFlip {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let i₀ : Fin n := ⟨0, hn⟩
  let fn : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ if i = i₀ then -x i else x i)
  let lm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fn
      map_add' := fun x y ↦ by ext i; simp only [fn, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i; simp only [fn, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }
  have hinv : ∀ x, fn (fn x) = x := fun x ↦ by
    ext i; change (if i = i₀ then -(if i = i₀ then -x i else x i)
      else if i = i₀ then -x i else x i) = x i; split_ifs <;> simp
  (LinearEquiv.mk lm fn hinv hinv).toContinuousLinearEquiv

private lemma coordZeroFlip_norm {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖coordZeroFlip hn x‖ = ‖x‖ := by
  have hsq : ‖coordZeroFlip hn x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ‖(if i = ⟨0, hn⟩ then -x i else x i)‖ ^ 2 = ‖x i‖ ^ 2; split_ifs <;> simp
  nlinarith [norm_nonneg (coordZeroFlip hn x), norm_nonneg x]

private lemma coordZeroFlip_det {n : ℕ} (hn : 0 < n) :
    (coordZeroFlip hn).toLinearMap.det = -1 := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b (coordZeroFlip hn).toLinearMap =
      Matrix.diagonal (fun i : Fin n ↦ if i = ⟨0, hn⟩ then (-1 : ℝ) else 1) by
    ext i j; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change (if i = ⟨0, hn⟩ then -(EuclideanSpace.single j (1 : ℝ) i) else
      EuclideanSpace.single j (1 : ℝ) i) = _
    by_cases hij : i = j
    · subst hij; simp only [EuclideanSpace.single, PiLp.single_apply, ite_true]
    · simp only [EuclideanSpace.single, PiLp.single_apply, hij, ite_false, neg_zero, ite_self],
    Matrix.det_diagonal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
  simp only [ite_true]
  rw [Finset.prod_eq_one (fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]), mul_one]

private lemma mongeAmpereDet_sub_affine {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (v₀ : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    mongeAmpereDet (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀)) x = mongeAmpereDet u x := by
  have hfd_eq : fderiv ℝ (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀)) =ᶠ[𝓝 x]
      fun w ↦ fderiv ℝ u w - innerSL ℝ v₀ := by
    filter_upwards [hΩ.mem_nhds hx] with w hw
    have hdL : HasFDerivAt (fun z ↦ ⟪v₀, z⟫_ℝ + c₀) (innerSL ℝ v₀) w :=
      (innerSL ℝ v₀).hasFDerivAt.add_const c₀
    rw [fderiv_fun_sub ((hu_cd.contDiffAt (hΩ.mem_nhds hw)).differentiableAt two_ne_zero)
      hdL.differentiableAt, hdL.fderiv]
  have hfd2_eq : fderiv ℝ (fderiv ℝ (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀))) x =
      fderiv ℝ (fderiv ℝ u) x := by
    rw [hfd_eq.fderiv_eq, fderiv_fun_sub
      (((hu_cd.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by norm_num)).differentiableAt
        one_ne_zero) (differentiableAt_const _), fderiv_const_apply, sub_zero]
  rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian]
  congr 1; ext i j; rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, hfd2_eq]

private lemma supporting_gradient_le_open {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_conv : ConvexOn ℝ Ω u) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    ∀ x ∈ Ω, u y + ⟪∇ u y, x - y⟫_ℝ ≤ u x := fun x hx ↦ by
  have hdiff := (hu_cd.contDiffAt (hΩ.mem_nhds hy)).differentiableAt two_ne_zero
  have hderiv : HasDerivAt (fun r : ℝ ↦ u (y + r • (x - y))) ⟪∇ u y, x - y⟫_ℝ 0 := by
    have hline : HasDerivAt (fun r : ℝ ↦ y + r • (x - y)) (x - y) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (x - y)).const_add y
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (by simpa using hdiff.hasGradientAt.hasFDerivAt : HasFDerivAt u _ (y + (0 : ℝ) • (x - y)))
        |>.comp_hasDerivAt 0 hline
  have hle : ⟪∇ u y, x - y⟫_ℝ ≤ u x - u y := by
    refine le_of_tendsto (by simpa [slope_def_field, div_eq_inv_mul] using
      hderiv.tendsto_slope_zero_right) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hcv := hu_conv.2 hy hx (show (0 : ℝ) ≤ 1 - r by linarith [hr.2]) hr.1.le (by ring)
    rw [show (1 - r) • y + r • x = y + r • (x - y) by module, smul_eq_mul, smul_eq_mul] at hcv
    rw [inv_mul_le_iff₀ hr.1]; linarith
  linarith

private lemma ball_infDist_frontier_subset {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    ball y (Metric.infDist y (frontier Ω)) ⊆ Ω := by
  intro z hz; by_contra hzΩ
  have hne : z - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hzΩ (h ▸ hy)
  obtain ⟨t, ht_pos, ht_in, ht_fr⟩ := ma_ray_exit_frontier hΩo hΩb hy hne
  have ht_le : t ≤ 1 := by
    by_contra ht_gt; exact hzΩ (by simpa using ht_in 1 ⟨zero_le_one, lt_of_not_ge ht_gt⟩)
  have hinf := Metric.infDist_le_dist_of_mem (x := y) ht_fr
  rw [dist_eq_norm, show y - (y + t • (z - y)) = -(t • (z - y)) by abel, norm_neg, norm_smul,
    Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm, dist_comm z y] at hinf
  rw [mem_ball, dist_comm] at hz; nlinarith [dist_nonneg (x := y) (y := z)]

private lemma infDist_frontier_pos {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) :
    0 < Metric.infDist y (frontier Ω) :=
  (isClosed_frontier.notMem_iff_infDist_pos
    (frontier_nonempty_of_bounded_open_nonempty hn hΩo hΩb hΩne)).mp
    fun h ↦ h.2 (by rwa [hΩo.interior_eq])

private lemma neg_defining_ge_mul_infDist {n : ℕ} (hn : 0 < n)
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {c D_Ω : ℝ}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) (hΩc : Convex ℝ Ω)
    (hclW : closure Ω ⊆ W) (hρ2 : ContDiffOn ℝ 2 ρ W)
    (hc : 0 < c) (hD_Ω : 0 < D_Ω)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0) (hfr : ∀ x ∈ frontier Ω, ρ x = 0)
    (hhess : ∀ x ∈ W, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) :
    ∃ c_ρ > 0, ∀ y ∈ Ω, c_ρ * Metric.infDist y (frontier Ω) ≤ -ρ y := by
  obtain ⟨x_int, hx_int⟩ := hΩne
  have hρ_int_pos : 0 < -ρ x_int :=
    neg_pos.mpr ((hsign x_int (hclW (subset_closure hx_int))).1 hx_int)
  have hρ_conv : ConvexOn ℝ Ω ρ :=
    convexOn_of_contDiffOn_two_inner_nonneg hΩo hΩc (hρ2.mono (subset_closure.trans hclW))
      (fun x hx v ↦ le_trans (by positivity) (hhess x (hclW (subset_closure hx)) v))
  have hρ_cont : ContinuousOn ρ (closure Ω) := hρ2.continuousOn.mono hclW
  refine ⟨(-ρ x_int) / D_Ω, div_pos hρ_int_pos hD_Ω, fun y hy ↦ ?_⟩
  by_cases hyx : y = x_int
  · subst hyx
    obtain ⟨z₀, hz₀⟩ := frontier_nonempty_of_bounded_open_nonempty hn hΩo hΩb ⟨y, hy⟩
    have hd_le : Metric.infDist y (frontier Ω) ≤ D_Ω :=
      (Metric.infDist_le_dist_of_mem hz₀).trans
        (by rw [dist_eq_norm]; exact hdiam y (subset_closure hy) z₀ (frontier_subset_closure hz₀))
    exact (mul_le_mul_of_nonneg_left hd_le (by positivity)).trans_eq (div_mul_cancel₀ _ hD_Ω.ne')
  · set a : ℝ := ‖y - x_int‖
    have ha_pos : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    set v : EuclideanSpace ℝ (Fin n) := a⁻¹ • (y - x_int)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
    have hv_ne : v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv_norm; norm_num at hv_norm
    obtain ⟨t, ht_pos, -, ht_fr⟩ := ma_ray_exit_frontier hΩo hΩb hy hv_ne
    set z : EuclideanSpace ℝ (Fin n) := y + t • v
    have hz_cl : z ∈ closure Ω := frontier_subset_closure ht_fr
    have hzx_eq : z - x_int = ((a + t) / a) • (y - x_int) := by
      simp only [z, v, smul_smul]
      rw [show (a + t) / a = 1 + t * a⁻¹ by field_simp [ha_pos.ne'], add_smul, one_smul]; abel
    have hat_le : a + t ≤ D_Ω :=
      (show ‖z - x_int‖ = a + t by
        rw [hzx_eq, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ ha_pos.ne']) ▸
        hdiam z hz_cl x_int (subset_closure hx_int)
    have hd_le_t : Metric.infDist y (frontier Ω) ≤ t := by
      have h1 := Metric.infDist_le_dist_of_mem (x := y) ht_fr
      rwa [dist_eq_norm, show y - z = -(t • v) by simp [z], norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le, hv_norm, mul_one] at h1
    set θ : ℝ := a / (a + t)
    have hθ_lt : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hρy_le : ρ y ≤ (t / (a + t)) * ρ x_int := by
      have hpath : Continuous (fun s : ℝ ↦ (1 - s) • x_int + s • z) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hmem_Ω : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - s) • x_int + s • z ∈ Ω := fun s hs ↦ by
        have h := combo_mem_open_convex_of_mem_closure hΩo hΩc hz_cl hx_int
          (show 0 < 1 - s by linarith [hs.2]) (show 1 - s ≤ 1 by linarith [hs.1])
        rwa [sub_sub_cancel, add_comm] at h
      have hdiv : Tendsto (fun s : ℝ ↦ θ / s) (𝓝[<] 1) (𝓝 (θ / 1)) :=
        (tendsto_const_nhds.div tendsto_id one_ne_zero).mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun s : ℝ ↦ (1 - θ / s) * ρ x_int + (θ / s) *
          ρ ((1 - s) • x_int + s • z)) (𝓝[<] 1) (𝓝 ((1 - θ / 1) * ρ x_int + (θ / 1) * ρ z)) :=
        ((tendsto_const_nhds.sub hdiv).mul tendsto_const_nhds).add (hdiv.mul
          ((hρ_cont z hz_cl).tendsto.comp (tendsto_nhdsWithin_iff.mpr
            ⟨by simpa using (hpath.tendsto 1).mono_left nhdsWithin_le_nhds, by
              filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
              exact subset_closure (hmem_Ω s hs)⟩)))
      rw [show (1 - θ / 1) * ρ x_int + (θ / 1) * ρ z = (t / (a + t)) * ρ x_int by
        rw [hfr z ht_fr, mul_zero, add_zero, div_one]; simp only [θ]
        field_simp [show a + t ≠ 0 by positivity]; ring] at hlim
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hθ_lt, Ioo_mem_nhdsLT zero_lt_one] with s hs hs01
      have hcomb : (1 - θ / s) • x_int + (θ / s) • ((1 - s) • x_int + s • z) = y := by
        have hθz : θ • (z - x_int) = y - x_int := by
          rw [hzx_eq, smul_smul]; simp only [θ]
          have hne : a + t ≠ 0 := by positivity
          rw [show a / (a + t) * ((a + t) / a) = 1 by field_simp [ha_pos.ne', hne], one_smul]
        calc (1 - θ / s) • x_int + (θ / s) • ((1 - s) • x_int + s • z)
            = x_int + (θ / s) • (s • (z - x_int)) := by module
          _ = x_int + θ • (z - x_int) := by rw [smul_smul, div_mul_cancel₀ θ hs01.1.ne']
          _ = y := by rw [hθz]; abel
      have hθs_le : θ / s ≤ 1 := (div_le_one hs01.1).mpr hs.1.le
      simpa only [hcomb, smul_eq_mul] using
        hρ_conv.2 hx_int (hmem_Ω s hs01) (show (0 : ℝ) ≤ 1 - θ / s by linarith)
          (show (0 : ℝ) ≤ θ / s from div_nonneg (div_nonneg ha_pos.le (by positivity)) hs01.1.le)
          (by ring)
    have hfrac : Metric.infDist y (frontier Ω) / D_Ω ≤ t / (a + t) :=
      (div_le_div_of_nonneg_right hd_le_t hD_Ω.le).trans
        (div_le_div_of_nonneg_left ht_pos.le (by positivity) hat_le)
    calc (-ρ x_int) / D_Ω * Metric.infDist y (frontier Ω)
        = (-ρ x_int) * (Metric.infDist y (frontier Ω) / D_Ω) := by ring
      _ ≤ (-ρ x_int) * (t / (a + t)) := mul_le_mul_of_nonneg_left hfrac hρ_int_pos.le
      _ ≤ -ρ y := by linarith

private lemma maximalHeight_core_properties {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩne : Ω.Nonempty) (hΩc : Convex ℝ Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c : ContinuousOn u (closure Ω))
    (hu_conv : ConvexOn ℝ Ω u) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlb : ∀ z ∈ frontier Ω, c₀ ≤ u z - (u y + ⟪∇ u y, z - y⟫_ℝ)) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)
    let h : ℝ := sInf (F '' frontier Ω)
    c₀ ≤ h ∧ 0 < h ∧ (∀ z ∈ frontier Ω, h ≤ F z) ∧
      (frontier Ω ∩ closure (convexSection Ω u y
        (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h)).Nonempty ∧
      (∀ h' : ℝ, 0 < h' → h' < h →
        closure (convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆ Ω) := by
  intro F h
  have hfr_ne := frontier_nonempty_of_bounded_open_nonempty hn hΩo hΩb hΩne
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hF_cont : ContinuousOn F (closure Ω) :=
    hu_c.sub (continuous_const.add
      ((innerSL ℝ (∇ u y)).continuous.comp (continuous_id.sub continuous_const))).continuousOn
  obtain ⟨z_min, hz_min_fr, hz_min⟩ :=
    hfr_comp.exists_isMinOn hfr_ne (hF_cont.mono frontier_subset_closure)
  have hF_bdd : BddBelow (F '' frontier Ω) := ⟨c₀, by rintro _ ⟨z, hz, rfl⟩; exact hlb z hz⟩
  have hh_eq : h = F z_min := le_antisymm (csInf_le hF_bdd ⟨z_min, hz_min_fr, rfl⟩)
    (le_csInf (hfr_ne.image F) (by rintro _ ⟨z, hz, rfl⟩; exact hz_min hz))
  have hc₀_le : c₀ ≤ h := hh_eq ▸ hlb z_min hz_min_fr
  have hh_pos : 0 < h := lt_of_lt_of_le hc₀ hc₀_le
  have hh_le_fr : ∀ z ∈ frontier Ω, h ≤ F z := fun z hz ↦ csInf_le hF_bdd ⟨z, hz, rfl⟩
  have htouch : (frontier Ω ∩ closure (convexSection Ω u y
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h)).Nonempty := by
    have hz_cl : z_min ∈ closure Ω := frontier_subset_closure hz_min_fr
    have hpath : Tendsto (fun t : ℝ ↦ (1 - t) • z_min + t • y) (𝓝[>] 0) (𝓝 z_min) := by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) • z_min + t • y) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ⟨z_min, hz_min_fr, mem_closure_of_tendsto hpath
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)⟩
    obtain ⟨s, hsΩ, hs_lim⟩ := mem_closure_iff_seq_limit.mp hz_cl
    have hw_Ω := combo_mem_open_convex_of_mem_closure hΩo hΩc hz_cl hy ht.1 ht.2.le
    have hconv_end : u ((1 - t) • z_min + t • y) ≤ (1 - t) * u z_min + t * u y :=
      le_of_tendsto_of_tendsto
        ((hu_c _ (subset_closure hw_Ω)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨(hs_lim.const_smul (1 - t)).add tendsto_const_nhds, Eventually.of_forall fun k ↦
            subset_closure (hΩc (hsΩ k) hy (by linarith [ht.2]) ht.1.le (by ring))⟩))
        ((((hu_c z_min hz_cl).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hs_lim, Eventually.of_forall fun k ↦ subset_closure (hsΩ k)⟩)).const_mul
            (1 - t)).add tendsto_const_nhds)
        (Eventually.of_forall fun k ↦ by
          simpa [smul_eq_mul] using
            hu_conv.2 (hsΩ k) hy (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring))
    rw [mem_convexSection_iff, innerₗ_apply_apply]
    refine ⟨hw_Ω, ?_⟩
    rw [show (1 - t) • z_min + t • y - y = (1 - t) • (z_min - y) by module, real_inner_smul_right]
    have hFz : u z_min - (u y + ⟪∇ u y, z_min - y⟫_ℝ) = h := hh_eq.symm
    nlinarith [ht.1]
  have hsub : ∀ h' : ℝ, 0 < h' → h' < h →
      closure (convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆ Ω := by
    intro h' _ hh'_lt x hx
    have hx_cl : x ∈ closure Ω := closure_mono convexSection_subset hx
    by_contra hxΩ
    obtain ⟨s, hsS, hs_lim⟩ := mem_closure_iff_seq_limit.mp hx
    have hFx_le : F x ≤ h' := le_of_tendsto
      ((hF_cont x hx_cl).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hs_lim, Eventually.of_forall fun k ↦ subset_closure (convexSection_subset (hsS k))⟩))
      (Eventually.of_forall fun k ↦ by
        have hk := (mem_convexSection_iff.mp (hsS k)).2
        simp only [F, Function.comp_apply, innerₗ_apply_apply] at hk ⊢; linarith)
    have hge := hh_le_fr x (by rw [frontier, hΩo.interior_eq]; exact ⟨hx_cl, hxΩ⟩)
    dsimp only [F] at hFx_le hge; linarith
  exact ⟨hc₀_le, hh_pos, hh_le_fr, htouch, hsub⟩

end Helpers

/-! ### Section 1: Unimodular normalization of strictly interior sections -/

section InteriorNormalization

/-- **Unimodular affine normalization of strictly interior Monge–Ampère sections**:
given `n ≥ 1` and `0 < lam ≤ Lam`, there exist universal radii `0 < r₁ ≤ r₂` such that for
every bounded open convex `Ω ⊆ ℝⁿ`, convex `u ∈ C²(Ω)` with `lam ≤ mongeAmpereDet u ≤ Lam`,
`y ∈ Ω`, and `h > 0` with `closure S_u(y, h) ⊆ Ω`, there exists `A` with `det A = 1` and
`ball 0 r₁ ⊆ (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) '' S_u(y, h) ⊆ ball 0 r₂`. -/
theorem exists_unimodular_interior_section_normalization {n : ℕ} (hn : 0 < n)
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (r₁ r₂ : ℝ), 0 < r₁ ∧ r₁ ≤ r₂ ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
        {y : EuclideanSpace ℝ (Fin n)} {h : ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
        ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        y ∈ Ω → 0 < h →
        let S := convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
        closure S ⊆ Ω →
        ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
          A.toLinearMap.det = 1 ∧
          ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
            (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) '' S ∧
          (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) '' S ⊆
            ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := by
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  have hlam_coe : ENNReal.ofReal lam = (lam.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hlam.le]
  have hLam_coe : ENNReal.ofReal Lam = (Lam.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hLam.le]
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  obtain ⟨r₀, hr₀_pos, hnorm⟩ :=
    exists_affineEquiv_ball_subset_image_subset_ball (EuclideanSpace ℝ (Fin n))
  obtain ⟨C_eng, hC_eng⟩ :=
    exists_add_smul_sub_mem_of_mongeAmpereMeasure_le volume (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨C_lo, hC_lo⟩ :=
    exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure volume
      (E := EuclideanSpace ℝ (Fin n))
  obtain ⟨C_hi, hC_hi⟩ :=
    exists_mul_measure_convexSection_sq_le_mul_ofReal_pow volume (E := EuclideanSpace ℝ (Fin n))
  let t₀ : ℝ := lam / (2 * ((C_eng : ℝ) + 1) * Lam)
  have ht₀_pos : 0 < t₀ := by positivity
  let r_cen : ℝ := (t₀ / (1 + t₀)) * r₀
  have hr_cen_pos : 0 < r_cen := by positivity
  let V_lo : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r_cen)).toReal
  let V_hi : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 2)).toReal
  have hV_lo_pos : 0 < V_lo :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr_cen_pos).ne' measure_ball_lt_top.ne
  have hV_hi_pos : 0 < V_hi :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 two_pos).ne' measure_ball_lt_top.ne
  let K_lo : ℝ := ((C_lo : ℝ) + 1) * Lam; let K_hi : ℝ := ((C_hi : ℝ) + 1) / lam
  have hK_lo_pos : 0 < K_lo := by positivity
  have hK_hi_pos : 0 < K_hi := by positivity
  let c_s : ℝ := (V_lo / Real.sqrt K_hi) ^ (n : ℝ)⁻¹
  let C_s : ℝ := (V_hi * Real.sqrt K_lo) ^ (n : ℝ)⁻¹
  have hc_s_pos : 0 < c_s := Real.rpow_pos_of_pos (by positivity) _
  have hC_s_pos : 0 < C_s := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min (r_cen / C_s) (2 / c_s), max (r_cen / C_s) (2 / c_s),
    lt_min (by positivity) (by positivity), min_le_max,
    fun {Ω u y h} hΩo hΩb _ hu_cd hu_conv hdet hy hh hclS ↦ ?_⟩
  classical
  set ℓy : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)
  set S := convexSection Ω u y ℓy h
  have hu_c : ContinuousOn u Ω := hu_cd.continuousOn
  have hS_open : IsOpen S := isOpen_convexSection hΩo hu_c ℓy.continuous_of_finiteDimensional
  have hS_sub : S ⊆ Ω := convexSection_subset
  have hS_bdd : Bornology.IsBounded S := hΩb.subset hS_sub
  have hS_conv : Convex ℝ S := convex_convexSection hu_conv
  have hy_S : y ∈ S := mem_convexSection_iff.mpr ⟨hy, by simp [hh]⟩
  have hsupp : ∀ x ∈ Ω, u y + (ℓy x - ℓy y) ≤ u x := fun x hx ↦ by
    simpa [ℓy, inner_sub_right] using supporting_gradient_le_open hΩo hu_cd hu_conv hy x hx
  obtain ⟨T₀, hT₀_lo, hT₀_hi⟩ := hnorm S hS_conv hS_bdd ⟨y, hS_open.interior_eq.symm ▸ hy_S⟩
  have hbal : ∀ z ∈ S, y + t₀ • (y - z) ∈ S := by
    set v₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ u w - (u y + ⟪∇ u y, w - y⟫_ℝ) - h
    have hv₀_eq1 : v₀ = fun w ↦ u w - (⟪∇ u y, w⟫_ℝ + (u y - ⟪∇ u y, y⟫_ℝ + h)) := by
      ext w; simp only [v₀, inner_sub_right]; ring
    have hv₀_eq2 : v₀ = fun w ↦ u w + (-ℓy) w + (ℓy y - u y - h) := by
      ext w; simp only [v₀, ℓy, LinearMap.neg_apply, innerₗ_apply_apply, inner_sub_right]; ring
    have hv₀_cd : ContDiffOn ℝ 2 v₀ S := hv₀_eq1 ▸ (hu_cd.mono hS_sub).sub
      ((((innerSL ℝ (∇ u y)).contDiff.of_le le_top).add contDiff_const).contDiffOn)
    have hv₀_conv : ConvexOn ℝ S v₀ :=
      hv₀_eq2 ▸ convexOn_convexSection_add_linearMap hu_conv (-ℓy) _
    have hv₀_c : ContinuousOn v₀ (closure S) := hv₀_eq2 ▸
      continuousOn_closure_convexSection_add_linearMap hu_c (-ℓy).continuous_of_finiteDimensional
        hclS _
    have hv₀_fr : ∀ z ∈ frontier S, v₀ z = 0 := fun z hz ↦ by
      have h := eq_of_mem_frontier_convexSection hΩo hu_c
        ℓy.continuous_of_finiteDimensional hclS hz
      simp only [v₀, ℓy, innerₗ_apply_apply, inner_sub_right] at h ⊢; linarith
    obtain ⟨hMA_lo', hMA_hi'⟩ := mongeAmpereMeasure_bounds_of_det_bounds hS_open hv₀_conv hv₀_cd
      (fun x hx ↦ by
        rw [← mongeAmpereDet_apply, hv₀_eq1, mongeAmpereDet_sub_affine hΩo hu_cd _ _ (hS_sub hx)]
        exact hdet x (hS_sub hx))
    rw [hlam_coe] at hMA_lo'; rw [hLam_coe] at hMA_hi'
    have hMA_hi_S : mongeAmpereMeasure volume
        (fun w ↦ if w ∈ S then (v₀ w : EReal) else ⊤) S ≤ Lam.toNNReal * volume S := by
      simpa [Measure.restrict_apply_self] using Measure.le_iff'.1 hMA_hi' S
    have hlt : (C_eng : ℝ) * (Lam.toNNReal : ℝ) * h ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t₀ <
        (lam.toNNReal : ℝ) * h ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [Real.coe_toNNReal Lam hLam.le, Real.coe_toNNReal lam hlam.le]
      have h1 : (C_eng : ℝ) * Lam * t₀ < lam := by
        rw [show (C_eng : ℝ) * Lam * t₀ = ((C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1))) * lam by
          simp only [t₀]; field_simp [hLam.ne', (show (C_eng : ℝ) + 1 ≠ 0 by positivity)]]
        have hfrac : (C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [C_eng.coe_nonneg]
        nlinarith
      exact (mul_lt_mul_of_pos_right h1 (pow_pos hh _)).trans_eq' (by ring)
    exact fun z hz ↦ hC_eng S v₀ lam.toNNReal Lam.toNNReal h h hS_open hS_bdd hv₀_conv hv₀_c
      hv₀_fr (fun w hw ↦ by
        have := supporting_gradient_le_open hΩo hu_cd hu_conv hy w (hS_sub hw)
        simp only [v₀]; linarith)
      hMA_lo' hMA_hi_S y hy_S hh.le (by simp [v₀]) z hz t₀ ht₀_pos.le hlt
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    T₀.linear.toContinuousLinearEquiv
  have hL_apply : ∀ z, L (z - y) = T₀ z - T₀ y := fun z ↦ T₀.toAffineMap.linear_apply_vsub z y
  have hS_cen_lo : ball (0 : EuclideanSpace ℝ (Fin n)) r_cen ⊆ (fun z ↦ L (z - y)) '' S := by
    intro v hv; rw [mem_ball_zero_iff] at hv
    obtain ⟨x₀, hx₀_S, hx₀_eq⟩ := hT₀_lo (mem_ball_self hr₀_pos)
    set z₁ := y + t₀ • (y - x₀)
    obtain ⟨x₂, hx₂_S, hx₂_eq⟩ := hT₀_lo (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hv (show 0 < (1 + t₀) / t₀ by positivity)
      have hsimp : (1 + t₀) / t₀ * r_cen = r₀ := by
        simp only [r_cen]; field_simp [ht₀_pos.ne', (show (1 + t₀ : ℝ) ≠ 0 by positivity)]
      linarith : ((1 + t₀) / t₀) • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀)
    set a₁ : ℝ := 1 / (1 + t₀); set a₂ : ℝ := t₀ / (1 + t₀)
    have hsum : a₁ + a₂ = 1 := by
      simp only [a₁, a₂]; field_simp [show (1 + t₀ : ℝ) ≠ 0 by positivity]
    refine ⟨a₁ • z₁ +
      a₂ • x₂, hS_conv (hbal x₀ hx₀_S) hx₂_S (by positivity) (by positivity) hsum, ?_⟩
    have hTz₁ : T₀ z₁ = (1 + t₀) • T₀ y := by
      have hlin : T₀ z₁ - T₀ y = t₀ • (T₀ y - T₀ x₀) := by
        rw [← hL_apply, show z₁ - y = t₀ • (y - x₀) by simp [z₁], map_smul,
          show L (y - x₀) = T₀ y - T₀ x₀ from T₀.toAffineMap.linear_apply_vsub y x₀]
      rw [hx₀_eq, sub_zero] at hlin
      calc T₀ z₁ = (T₀ z₁ - T₀ y) + T₀ y := (sub_add_cancel _ _).symm
        _ = t₀ • T₀ y + T₀ y := by rw [hlin]
        _ = (1 + t₀) • T₀ y := by rw [add_smul, one_smul, add_comm]
    have hTz : T₀ (a₁ • z₁ + a₂ • x₂) = T₀ y + v := by
      rw [show a₁ • z₁ + a₂ • x₂ = AffineMap.lineMap z₁ x₂ a₂ by
          rw [AffineMap.lineMap_apply_module, show 1 - a₂ = a₁ by linarith],
        AffineEquiv.apply_lineMap, AffineMap.lineMap_apply_module, show 1 - a₂ = a₁ by linarith,
        hTz₁, hx₂_eq, smul_smul, smul_smul,
        show a₁ * (1 + t₀) = 1 by simp only [a₁]; field_simp [show (1 + t₀ : ℝ) ≠ 0 by positivity],
        show a₂ * ((1 + t₀) / t₀) = 1 by
          simp only [a₂]; field_simp [ht₀_pos.ne', (show (1 + t₀ : ℝ) ≠ 0 by positivity)],
        one_smul, one_smul]
    dsimp only; rw [hL_apply, hTz, add_sub_cancel_left]
  have hS_cen_hi : (fun z ↦ L (z - y)) '' S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 2 := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [hL_apply, mem_ball_zero_iff]
    have hz1 : ‖T₀ z‖ < 1 := by simpa using hT₀_hi (mem_image_of_mem T₀ hz)
    have hy1 : ‖T₀ y‖ < 1 := by simpa using hT₀_hi (mem_image_of_mem T₀ hy_S)
    linarith [norm_sub_le (T₀ z) (T₀ y)]
  set d : ℝ := |L.toLinearMap.det|
  have hd_pos : 0 < d := abs_pos.mpr fun h0 ↦ by
    have h1 : L.toLinearMap.det * L.symm.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp, show L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id by
        ext v; simp, LinearMap.det_id]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hvol_eq : volume ((fun z ↦ L (z - y)) '' S) = ENNReal.ofReal d * volume S := by
    have hcomp : (fun z ↦ L (z - y)) '' S = L.toLinearMap '' ((fun w ↦ w + y) ⁻¹' S) := by
      ext w; exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z - y, by simpa using hz, h⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨x + y, hx, by simpa using h⟩⟩
    rw [hcomp, Measure.addHaar_image_linearMap volume L.toLinearMap, measure_preimage_add_right]
  have hS_vol_lt : volume S < ⊤ := hS_bdd.measure_lt_top
  have hS_toReal_pos : 0 < (volume S).toReal :=
    ENNReal.toReal_pos (hS_open.measure_pos volume ⟨y, hy_S⟩).ne' hS_vol_lt.ne
  obtain ⟨hMA_u_lo, hMA_u_hi⟩ := mongeAmpereMeasure_bounds_of_det_bounds hΩo hu_conv hu_cd
    (fun x hx ↦ by simpa [mongeAmpereDet_apply] using hdet x hx)
  rw [hlam_coe] at hMA_u_lo; rw [hLam_coe] at hMA_u_hi
  have hvolS_sq_lo : h ^ n ≤ K_lo * (volume S).toReal ^ 2 := by
    have h1 := hC_lo Ω u y ℓy h hΩo hu_conv hy hS_bdd hclS
    have hMA_S : mongeAmpereMeasure volume
        (fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤) S ≤ Lam.toNNReal * volume S := by
      have hm := Measure.le_iff'.1 hMA_u_hi S
      rwa [smul_apply, smul_eq_mul, Measure.restrict_apply hS_open.measurableSet,
        inter_eq_left.mpr hS_sub] at hm
    have h2 : ENNReal.ofReal h ^ n ≤ ENNReal.ofReal K_lo * volume S ^ 2 := by
      rw [finrank_euclideanSpace_fin] at h1
      calc ENNReal.ofReal h ^ n
          ≤ C_lo * volume S * (Lam.toNNReal * volume S) := h1.trans (by gcongr)
        _ = (C_lo * Lam.toNNReal : ℝ≥0∞) * volume S ^ 2 := by ring
        _ ≤ ENNReal.ofReal K_lo * volume S ^ 2 := by
            gcongr; rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul C_lo.coe_nonneg, Real.coe_toNNReal Lam hLam.le]
            exact ENNReal.ofReal_le_ofReal (by simp only [K_lo]; nlinarith)
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top hS_vol_lt.ne)) h2
    rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hK_lo_pos.le, ENNReal.toReal_pow] at h3
  have hvolS_sq_hi : (volume S).toReal ^ 2 ≤ K_hi * h ^ n := by
    have h1 := hC_hi Ω u y ℓy h lam.toNNReal hΩo hu_conv hsupp hS_bdd hclS hMA_u_lo
    rw [finrank_euclideanSpace_fin] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, Real.coe_toNNReal lam hlam.le,
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le] at h2
    exact (show (volume S).toReal ^ 2 ≤ ((C_hi : ℝ) / lam) * h ^ n by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hlam.le)
        (pow_nonneg hh.le n))
  have hvol_toReal_lo : V_lo ≤ d * (volume S).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_vol_lt.ne)
      (show ENNReal.ofReal V_lo ≤ ENNReal.ofReal d * volume S by
        rw [← hvol_eq, ENNReal.ofReal_toReal measure_ball_lt_top.ne]; exact measure_mono hS_cen_lo)
    rwa [ENNReal.toReal_ofReal hV_lo_pos.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hd_pos.le] at h
  have hvol_toReal_hi : d * (volume S).toReal ≤ V_hi := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (show ENNReal.ofReal d * volume S ≤ ENNReal.ofReal V_hi by
        rw [← hvol_eq, ENNReal.ofReal_toReal measure_ball_lt_top.ne]; exact measure_mono hS_cen_hi)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd_pos.le,
      ENNReal.toReal_ofReal hV_hi_pos.le] at h
  have hS_hi_sqrt : (volume S).toReal ≤ Real.sqrt K_hi * (Real.sqrt h) ^ n := by
    have h1 : (volume S).toReal ^ 2 ≤ (Real.sqrt K_hi * (Real.sqrt h) ^ n) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hK_hi_pos.le, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hh.le]
    nlinarith [hS_toReal_pos, show 0 ≤ Real.sqrt K_hi * (Real.sqrt h) ^ n by positivity]
  have hS_lo_sqrt : (Real.sqrt h) ^ n ≤ Real.sqrt K_lo * (volume S).toReal := by
    have h1 : ((Real.sqrt h) ^ n) ^ 2 ≤ (Real.sqrt K_lo * (volume S).toReal) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hK_lo_pos.le, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hh.le]
    nlinarith [show 0 ≤ (Real.sqrt h) ^ n by positivity,
      show 0 ≤ Real.sqrt K_lo * (volume S).toReal by positivity]
  set s : ℝ := d ^ (n : ℝ)⁻¹ * Real.sqrt h
  have hs_pos : 0 < s := by positivity
  have hs_pow : s ^ n = d * (Real.sqrt h) ^ n := by
    simp only [s, mul_pow, Real.rpow_inv_natCast_pow hd_pos.le hn.ne']
  have hs_lo : c_s ≤ s := by
    have h1 : V_lo / Real.sqrt K_hi ≤ s ^ n := by
      rw [hs_pow, div_le_iff₀ (Real.sqrt_pos.mpr hK_hi_pos)]
      have hm := mul_le_mul_of_nonneg_left hS_hi_sqrt hd_pos.le; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
    rwa [← Real.rpow_natCast s n, ← Real.rpow_mul hs_pos.le,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one] at h2
  have hs_hi : s ≤ C_s := by
    have h1 : s ^ n ≤ V_hi * Real.sqrt K_lo := by
      rw [hs_pow]
      have hm := mul_le_mul_of_nonneg_left hS_lo_sqrt hd_pos.le
      have h2 := mul_le_mul_of_nonneg_right hvol_toReal_hi (Real.sqrt_nonneg K_lo); linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity)
    rwa [← Real.rpow_natCast s n, ← Real.rpow_mul hs_pos.le,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one] at h2
  set scale : ℝ := d ^ (-(n : ℝ)⁻¹)
  have hscale_pos : 0 < scale := Real.rpow_pos_of_pos hd_pos _
  let A₀ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    L.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 scale hscale_pos.ne'))
  have hA₀_det : |A₀.toLinearMap.det| = 1 := by
    rw [show A₀.toLinearMap = scale • L.toLinearMap from by ext v; simp [A₀],
      LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, abs_mul,
      abs_of_pos (pow_pos hscale_pos n), show scale ^ n = d⁻¹ by simp only [scale,
        Real.rpow_neg hd_pos.le, inv_pow, Real.rpow_inv_natCast_pow hd_pos.le hn.ne'],
      inv_mul_cancel₀ hd_pos.ne']
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    if 0 ≤ A₀.toLinearMap.det then A₀ else A₀.trans (coordZeroFlip hn)
  have hA_det : A.toLinearMap.det = 1 := by
    by_cases hpos : 0 ≤ A₀.toLinearMap.det
    · simp only [A, hpos, ite_true]; rwa [abs_of_nonneg hpos] at hA₀_det
    · simp only [A, hpos, ite_false]
      rw [show (A₀.trans (coordZeroFlip hn)).toLinearMap =
        (coordZeroFlip hn).toLinearMap.comp A₀.toLinearMap from by ext v; simp,
        LinearMap.det_comp, coordZeroFlip_det hn,
        show A₀.toLinearMap.det = -1 by rw [abs_of_neg (lt_of_not_ge hpos)] at hA₀_det; linarith]
      ring
  let Q : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    if 0 ≤ A₀.toLinearMap.det then ContinuousLinearEquiv.refl ℝ _ else coordZeroFlip hn
  have hQ_norm : ∀ x, ‖Q x‖ = ‖x‖ := fun x ↦ by
    by_cases hpos : 0 ≤ A₀.toLinearMap.det
    · simp [Q, hpos]
    · simp [Q, hpos, coordZeroFlip_norm]
  have hA_eq_Q : ∀ x, (Real.sqrt h)⁻¹ • A x = s⁻¹ • Q (L x) := fun x ↦ by
    have hsc : (Real.sqrt h)⁻¹ * scale = s⁻¹ := by
      simp only [s, scale, Real.rpow_neg hd_pos.le, mul_inv]; ring
    by_cases hpos : 0 ≤ A₀.toLinearMap.det
    · simp only [A, Q, hpos, ite_true, ContinuousLinearEquiv.refl_apply,
        show A₀ x = scale • L x from rfl, smul_smul, hsc]
    · simp only [A, Q, hpos, ite_false, ContinuousLinearEquiv.trans_apply,
        show A₀ x = scale • L x from rfl, map_smul, smul_smul, hsc]
  refine ⟨A, hA_det, ?_, ?_⟩
  · intro w hw; rw [mem_ball_zero_iff] at hw
    have hu_w_ball : s • Q.symm w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_cen := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le,
        show ‖Q.symm w‖ = ‖w‖ by simpa using (hQ_norm (Q.symm w)).symm]
      calc s * ‖w‖ ≤ C_s * ‖w‖ := mul_le_mul_of_nonneg_right hs_hi (norm_nonneg _)
        _ < C_s * (r_cen / C_s) := mul_lt_mul_of_pos_left (hw.trans_le (min_le_left _ _)) hC_s_pos
        _ = r_cen := mul_div_cancel₀ r_cen hC_s_pos.ne'
    obtain ⟨z, hz_S, hz_eq⟩ := hS_cen_lo hu_w_ball
    refine ⟨z, hz_S, ?_⟩
    dsimp only at hz_eq ⊢; rw [hA_eq_Q, hz_eq]
    simp [map_smul, smul_smul, inv_mul_cancel₀ hs_pos.ne']
  · rintro _ ⟨z, hz_S, rfl⟩; dsimp only
    rw [mem_ball_zero_iff, hA_eq_Q, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
      hQ_norm]
    have hLz : ‖L (z - y)‖ < 2 := by
      simpa [mem_ball_zero_iff] using hS_cen_hi (mem_image_of_mem (fun w ↦ L (w - y)) hz_S)
    calc s⁻¹ * ‖L (z - y)‖ < s⁻¹ * 2 := mul_lt_mul_of_pos_left hLz (inv_pos.mpr hs_pos)
      _ ≤ c_s⁻¹ * 2 :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ hs_pos hc_s_pos).mpr hs_lo) zero_le_two
      _ = 2 / c_s := by rw [div_eq_inv_mul]
      _ ≤ max (r_cen / C_s) (2 / c_s) := le_max_right _ _

end InteriorNormalization

/-! ### Section 2: Maximal tangent-section localization on uniformly convex `C³` domains -/

section MaximalLocalization

/-- **Maximal tangent-section localization on uniformly convex `C³` domains (`n ≥ 1`)**:
for every convex `u ∈ C(closure Ω) ∩ C²(Ω)` with `lam ≤ mongeAmpereDet u ≤ Lam` agreeing with a
`C³` boundary datum `φ` bounded by `Mφ`, and every `y ∈ Ω`, the maximal interior section height
`h := sInf ((fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)) '' frontier Ω)` obeys
`c₁ * d(y, ∂Ω)² ≤ h ≤ C₁ * d(y, ∂Ω)`, touches `frontier Ω`, stays strictly interior for all
`0 < h' < h`, and admits a unimodular normalization `A` (`det A = 1`). -/
theorem mongeAmpere_maximal_tangent_section_localization
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (r₁ r₂ c₁ C₁ : ℝ), 0 < r₁ ∧ r₁ ≤ r₂ ∧ 0 < c₁ ∧ 0 < C₁ ∧
      ∀ {u φ : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 3 φ Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ∀ y ∈ Ω,
          let h : ℝ := sInf ((fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)) '' frontier Ω)
          let S := convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
          ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
            0 < h ∧ c₁ * (Metric.infDist y (frontier Ω)) ^ 2 ≤ h ∧
            h ≤ C₁ * Metric.infDist y (frontier Ω) ∧
            (frontier Ω ∩ closure S).Nonempty ∧
            (∀ h' : ℝ, 0 < h' → h' < h →
              closure (convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆ Ω) ∧
            A.toLinearMap.det = 1 ∧
            ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
              (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) '' S ∧
            (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) '' S ⊆
              ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := by
  obtain ⟨hn, hΩo, hΩb, hΩne, hΩc, W, ρ, c, hWo, hclW, hρ2, hρ3, hc, hsign, hfrρ, hhessρ⟩ :=
    (isUniformlyConvexDomainOfClass_iff 3 Ω).mp hΩ
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  obtain ⟨δ_W, D_Ω, _, M₁, _, _, hδ_W, hD_Ω, _, hM₁, _, _, _, hdiam, _, hρ_bds⟩ :=
    exists_domain_bounds hn hΩo hΩb hΩne hWo hclW hρ3 hfrρ
  obtain ⟨c_ρ, hc_ρ, hneg_ρ⟩ := neg_defining_ge_mul_infDist hn hΩo hΩb hΩne hΩc hclW hρ2 hc
    hD_Ω hsign (fun z hz ↦ (hfrρ z hz).1) hhessρ hdiam
  obtain ⟨c_H, _, hc_H, _, hbdry_h⟩ := exists_boundary_section_height_lower_bound hn hΩo hΩb hΩne
    hΩc hWo hclW hρ3 hc hsign hfrρ hhessρ hlam hlamLam hMφ
  obtain ⟨_, _, _, L₀, _, _, _, hL₀, hglob⟩ := global_barriers_and_gradient_bound hn hΩo hΩb hΩne
    hΩc hWo hclW hρ2 hc hD_Ω hM₁ hLam hMφ hfrρ hhessρ hdiam
    (fun x hx ↦ (hρ_bds x hx x (mem_closedBall_self hδ_W.le)).1)
  obtain ⟨r₁', r₂', hr₁'_pos, hr₁'_le, hnorm⟩ :=
    exists_unimodular_interior_section_normalization hn hlam hlamLam
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hr₁_le_r₂ : r₁' / Real.sqrt 2 ≤ Real.sqrt 2 * r₂' := by
    have hsq2 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_self hr₁'_pos.le hsq2).trans
      (hr₁'_le.trans (le_mul_of_one_le_left (hr₁'_pos.le.trans hr₁'_le) hsq2))
  refine ⟨r₁' / Real.sqrt 2, Real.sqrt 2 * r₂', c_H * c_ρ ^ 2, 2 * L₀, by positivity, hr₁_le_r₂,
    by positivity, by positivity,
    fun {u φ} hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_b hbdry y hy ↦ ?_⟩
  intro h S
  have hdet' : ∀ x ∈ Ω, lam ≤ (fderiv ℝ (∇ u) x).det ∧ (fderiv ℝ (∇ u) x).det ≤ Lam :=
    fun x hx ↦ by simpa [mongeAmpereDet_apply] using hdet x hx
  have hH_y := (hbdry_h hu_c hu_cd hu_conv hdet' hφ_c hφ_cd hφ_b hbdry y hy).1
  obtain ⟨_, _, hgrad_le, hlip⟩ :=
    hglob hu_c hu_cd hu_conv (fun x hx ↦ (hdet' x hx).2) hφ_c hφ_cd hφ_b hbdry
  set d : ℝ := Metric.infDist y (frontier Ω)
  have hd_pos : 0 < d := infDist_frontier_pos hn hΩo hΩb hΩne hy
  have hlb_fr : ∀ z ∈ frontier Ω, c_H * c_ρ ^ 2 * d ^ 2 ≤ u z - (u y + ⟪∇ u y, z - y⟫_ℝ) := by
    intro z hz
    have h1 := hH_y z hz; have h2 : c_ρ * d ≤ -ρ y := hneg_ρ y hy
    have hsq : (c_ρ * d) ^ 2 ≤ (-ρ y) ^ 2 := by nlinarith [mul_pos hc_ρ hd_pos]
    have h3 : c_H * c_ρ ^ 2 * d ^ 2 ≤ c_H * (-ρ y) ^ 2 := by nlinarith
    linarith
  obtain ⟨hc_le_h, hh_pos, hh_le_fr, htouch, hsub⟩ :=
    maximalHeight_core_properties hn hΩo hΩb hΩne hΩc hu_c hu_conv hy (by positivity) hlb_fr
  have hh_upper : h ≤ 2 * L₀ * d := by
    have hfr_ne := frontier_nonempty_of_bounded_open_nonempty hn hΩo hΩb hΩne
    have hfr_comp : IsCompact (frontier Ω) :=
      hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨z₀, hz₀_fr, hz₀_dist⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne y
    have hF_le : h ≤ u z₀ - (u y + ⟪∇ u y, z₀ - y⟫_ℝ) := hh_le_fr z₀ hz₀_fr
    have hlip_z := hlip z₀ (frontier_subset_closure hz₀_fr) y (subset_closure hy)
    have hcs : |⟪∇ u y, z₀ - y⟫_ℝ| ≤ L₀ * ‖z₀ - y‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hgrad_le y hy) (norm_nonneg _))
    rw [show ‖z₀ - y‖ = d by rw [← dist_eq_norm, dist_comm, ← hz₀_dist]] at hlip_z hcs
    linarith [le_abs_self (u z₀ - u y), neg_abs_le ⟪∇ u y, z₀ - y⟫_ℝ]
  obtain ⟨A, hA_det, hA_lo, hA_hi⟩ := hnorm hΩo hΩb hΩc hu_cd hu_conv hdet hy (half_pos hh_pos)
    (hsub (h / 2) (half_pos hh_pos) (half_lt_self hh_pos))
  have hsqrt_half : (Real.sqrt (h / 2))⁻¹ = Real.sqrt 2 * (Real.sqrt h)⁻¹ := by
    rw [Real.sqrt_div hh_pos.le, inv_div, div_eq_mul_inv]
  refine ⟨A, hh_pos, hc_le_h, hh_upper, htouch, hsub, hA_det, ?_, ?_⟩
  · intro w hw; rw [mem_ball_zero_iff] at hw
    obtain ⟨z, hz_half, hz_eq⟩ := hA_lo (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hsq2_pos.le]
      exact (mul_lt_mul_of_pos_left hw hsq2_pos).trans_eq (mul_div_cancel₀ r₁' hsq2_pos.ne') :
      Real.sqrt 2 • w ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁')
    refine ⟨z, convexSection_mono_height (by linarith) hz_half, ?_⟩
    dsimp only at hz_eq ⊢; rw [hsqrt_half, mul_smul] at hz_eq
    exact smul_right_injective _ hsq2_pos.ne' hz_eq
  · rintro _ ⟨z, hz_S, rfl⟩; dsimp only
    set z' := (1 / 2 : ℝ) • (z - y) + y
    have hz'_half : z' ∈ convexSection Ω u y
        (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) (h / 2) := by
      have h1 := smul_sub_add_mem_convexSection hu_conv hy hz_S (by positivity : (0 : ℝ) < 1 / 2)
        (by norm_num)
      rwa [show (1 / 2 : ℝ) * h = h / 2 by ring] at h1
    have hmem := hA_hi (mem_image_of_mem (fun x ↦ (Real.sqrt (h / 2))⁻¹ • A (x - y)) hz'_half)
    rw [mem_ball_zero_iff] at hmem ⊢
    have hrel : (Real.sqrt (h / 2))⁻¹ • A (z' - y) =
        (Real.sqrt 2)⁻¹ • ((Real.sqrt h)⁻¹ • A (z - y)) := by
      rw [show z' - y = (1 / 2 : ℝ) • (z - y) by simp [z'], map_smul, smul_smul, smul_smul,
        hsqrt_half]
      congr 1; field_simp [hsq2_pos.ne']; rw [Real.sq_sqrt zero_le_two]
    rw [hrel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq2_pos.le)] at hmem
    have hmul := mul_lt_mul_of_pos_left hmem hsq2_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hsq2_pos.ne', one_mul] at hmul

end MaximalLocalization

/-! ### Section 3: Sharp Savin localization under `C²` bounds, in `n = 1`, and on `C⁴` domains -/

section SharpLocalization

/-- **Full sharp Savin tangent-section localization under uniform `C²` bounds (`n ≥ 1`)**:
on any bounded nonempty open convex domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), for every convex
`u ∈ C(closure Ω) ∩ C²(Ω)` satisfying `lam ≤ mongeAmpereDet u` and `‖D²u‖ ≤ M₂` on `Ω`,
every interior point `y ∈ Ω` satisfies all ten Savin localization estimates with sharp quadratic
height `c₁ * d(y, ∂Ω)² ≤ h ≤ C₁ * d(y, ∂Ω)²` and identity normalization `A = id`. -/
theorem savin_tangent_section_localization_of_hessian_bound
    {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) (hΩc : Convex ℝ Ω)
    {lam M₂ : ℝ} (hlam : 0 < lam) (hM₂ : 0 ≤ M₂) :
    ∃ (r₁ r₂ c₁ C₁ K₀ : ℝ), 0 < r₁ ∧ r₁ ≤ r₂ ∧ 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < K₀ ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂) →
        ∀ y ∈ Ω,
          ∃ (h : ℝ) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
            0 < h ∧ c₁ * (Metric.infDist y (frontier Ω)) ^ 2 ≤ h ∧
            h ≤ C₁ * (Metric.infDist y (frontier Ω)) ^ 2 ∧
            (frontier Ω ∩ closure (convexSection Ω u y
              (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h)).Nonempty ∧
            (∀ h' : ℝ, 0 < h' → h' < h →
              closure (convexSection Ω u y
                (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆ Ω) ∧
            A.toLinearMap.det = 1 ∧
            ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
              K₀ * (1 + |Real.log h|) ∧
            ‖(A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
              K₀ * (1 + |Real.log h|) ∧
            ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
              (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
                convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h ∧
            (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
                convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h ⊆
              ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := by
  let M : ℝ := max M₂ (lam ^ (n : ℝ)⁻¹) + 1
  have hM_pos : 0 < M := lt_of_le_of_lt (hM₂.trans (le_max_left _ _)) (lt_add_one _)
  have hM₂_le : M₂ ≤ M := le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one
  have hlam_le_Mn : lam ≤ M ^ n := by
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hlam.le (n : ℝ)⁻¹)
      (le_add_of_le_of_nonneg (le_max_right M₂ (lam ^ (n : ℝ)⁻¹)) zero_le_one) n
    rwa [Real.rpow_inv_natCast_pow hlam.le hn.ne'] at h2
  let lam_H : ℝ := lam / M ^ (n - 1)
  have hlamH_pos : 0 < lam_H := div_pos hlam (pow_pos hM_pos (n - 1))
  have hlamH_le : lam_H ≤ M := by
    rw [div_le_iff₀ (pow_pos hM_pos (n - 1))]
    have hMn : M * M ^ (n - 1) = M ^ n := by conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    linarith
  let r₁ : ℝ := Real.sqrt (2 / M); let r₂ : ℝ := Real.sqrt (2 / lam_H)
  let c₁ : ℝ := lam_H / 2; let C₁ : ℝ := M / 2
  refine ⟨r₁, r₂, c₁, C₁, 1, Real.sqrt_pos.mpr (by positivity),
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two hlamH_pos hlamH_le),
    half_pos hlamH_pos, div_le_div_of_nonneg_right hlamH_le zero_le_two, zero_lt_one,
    fun {u} hu_c hu_cd hu_conv hdet hhess y hy ↦ ?_⟩
  have hEll := (uniformlyEllipticOn_hessian_and_cofactor_of_bounds hn hlam hM_pos hlam_le_Mn
    (fun x hx ↦ mongeAmpereHessian_posSemidef_of_convexOn hΩo hu_conv hu_cd hx) hdet
    (fun x hx ↦ (hhess x hx).trans hM₂_le)).1
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)
  have hquad_open : ∀ x ∈ Ω, c₁ * ‖x - y‖ ^ 2 ≤ F x ∧ F x ≤ C₁ * ‖x - y‖ ^ 2 := fun x hx ↦ by
    have hseg : segment ℝ y x ⊆ Ω := hΩc.segment_subset hy hx
    obtain ⟨ξ, hξ_seg, hξ_eq⟩ := segment_taylor_two hΩo hu_cd hseg
    have hinner_eq : ⟪fderiv ℝ (∇ u) ξ (x - y), x - y⟫_ℝ =
        (mongeAmpereHessian u ξ).toQuadraticForm' (x - y) := by
      rw [Matrix.toQuadraticForm'_apply, dotProduct_mongeAmpereHessian_mulVec,
        TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
      rfl
    have hlo : lam_H * ‖x - y‖ ^ 2 ≤ ⟪fderiv ℝ (∇ u) ξ (x - y), x - y⟫_ℝ :=
      hinner_eq ▸ hEll.lower_bound (hseg hξ_seg) (x - y)
    have hhi : ⟪fderiv ℝ (∇ u) ξ (x - y), x - y⟫_ℝ ≤ M * ‖x - y‖ ^ 2 := by
      rw [hinner_eq, Matrix.toQuadraticForm'_apply]
      calc WithLp.ofLp (x - y) ⬝ᵥ (mongeAmpereHessian u ξ *ᵥ WithLp.ofLp (x - y))
          ≤ |WithLp.ofLp (x - y) ⬝ᵥ (mongeAmpereHessian u ξ *ᵥ WithLp.ofLp (x - y))| :=
            le_abs_self _
        _ ≤ M * ‖x - y‖ * ‖x - y‖ := hEll.upper_bound (hseg hξ_seg) (x - y) (x - y)
        _ = M * ‖x - y‖ ^ 2 := by ring
    simp only [F, c₁, C₁]; constructor <;> linarith
  have hquad_cl : ∀ x ∈ closure Ω, c₁ * ‖x - y‖ ^ 2 ≤ F x ∧ F x ≤ C₁ * ‖x - y‖ ^ 2 := fun x hx ↦ by
    have hF_cont : ContinuousOn F (closure Ω) :=
      hu_c.sub (continuous_const.add
        ((innerSL ℝ (∇ u y)).continuous.comp (continuous_id.sub continuous_const))).continuousOn
    have hpath_c : Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hF_lim : Tendsto (fun t : ℝ ↦ F ((1 - t) • x + t • y)) (𝓝[>] 0) (𝓝 (F x)) :=
      (hF_cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (hpath_c.tendsto 0).mono_left nhdsWithin_le_nhds, by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          exact subset_closure (combo_mem_open_convex_of_mem_closure hΩo hΩc hx hy ht.1 ht.2.le)⟩)
    have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖(1 - t) • x + t • y - y‖ ^ 2) (𝓝[>] 0)
        (𝓝 (‖x - y‖ ^ 2)) := by
      have hc : Continuous (fun t : ℝ ↦ ‖(1 - t) • x + t • y - y‖ ^ 2) :=
        (hpath_c.sub continuous_const).norm.pow 2
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ⟨le_of_tendsto_of_tendsto (hnorm_lim.const_mul c₁) hF_lim ?_,
      le_of_tendsto_of_tendsto hF_lim (hnorm_lim.const_mul C₁) ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact (hquad_open _ (combo_mem_open_convex_of_mem_closure hΩo hΩc hx hy ht.1 ht.2.le)).1
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact (hquad_open _ (combo_mem_open_convex_of_mem_closure hΩo hΩc hx hy ht.1 ht.2.le)).2
  set d : ℝ := Metric.infDist y (frontier Ω)
  have hd_pos : 0 < d := infDist_frontier_pos hn hΩo hΩb hΩne hy
  set h : ℝ := sInf (F '' frontier Ω)
  have hlb_fr : ∀ z ∈ frontier Ω, c₁ * d ^ 2 ≤ F z := fun z hz ↦ by
    have hd_le : d ≤ ‖z - y‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using Metric.infDist_le_dist_of_mem (x := y) hz
    exact (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)).trans
      (hquad_cl z (frontier_subset_closure hz)).1
  obtain ⟨hc₁_le_h, hh_pos', hh_le_fr, htouch, hsub⟩ :=
    maximalHeight_core_properties hn hΩo hΩb hΩne hΩc hu_c hu_conv hy (by positivity) hlb_fr
  have hh_pos : 0 < h := hh_pos'
  have hh_le_C₁ : h ≤ C₁ * d ^ 2 := by
    have hfr_ne := frontier_nonempty_of_bounded_open_nonempty hn hΩo hΩb hΩne
    have hfr_comp : IsCompact (frontier Ω) :=
      hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨z₀, hz₀_fr, hz₀_dist⟩ := hfr_comp.exists_infDist_eq_dist hfr_ne y
    have h1 : h ≤ F z₀ := hh_le_fr z₀ hz₀_fr
    have h2 := (hquad_cl z₀ (frontier_subset_closure hz₀_fr)).2
    rw [show ‖z₀ - y‖ = d by rw [← dist_eq_norm, dist_comm, ← hz₀_dist]] at h2
    exact h1.trans h2
  have hid_bd : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ 1 * (1 + |Real.log h|) :=
    ContinuousLinearMap.norm_id_le.trans (by linarith [abs_nonneg (Real.log h)])
  refine ⟨h, ContinuousLinearEquiv.refl ℝ _, hh_pos, hc₁_le_h, hh_le_C₁, htouch, hsub,
    LinearMap.det_id, hid_bd, hid_bd, ?_, ?_⟩
  · intro w hw; rw [mem_ball_zero_iff] at hw
    set z := y + Real.sqrt h • w
    have hzy : z - y = Real.sqrt h • w := add_sub_cancel_left y _
    have hzy_norm : ‖z - y‖ = Real.sqrt h * ‖w‖ := by
      rw [hzy, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h)]
    have hsq_lt : C₁ * ‖z - y‖ ^ 2 < h := by
      have hw_sq : ‖w‖ ^ 2 < 2 / M := by
        have h1 : ‖w‖ ^ 2 < r₁ ^ 2 := by nlinarith [norm_nonneg w, Real.sqrt_nonneg (2 / M)]
        rwa [Real.sq_sqrt (by positivity)] at h1
      rw [hzy_norm, mul_pow, Real.sq_sqrt hh_pos.le]
      exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hw_sq hh_pos) (by positivity)).trans_eq
        (by simp only [C₁]; field_simp [hM_pos.ne'])
    have hz_Ω : z ∈ Ω := ball_infDist_frontier_subset hΩo hΩb hy (by
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖z - y‖ ^ 2 < d ^ 2 := by nlinarith [show 0 < C₁ by positivity]
      nlinarith [norm_nonneg (z - y), hd_pos])
    refine ⟨z, mem_convexSection_iff.mpr ⟨hz_Ω, by
      have hF_le := (hquad_open z hz_Ω).2; simp only [F] at hF_le; simp only [innerₗ_apply_apply]
      linarith⟩, ?_⟩
    dsimp only; rw [ContinuousLinearEquiv.refl_apply, hzy, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hh_pos).ne', one_smul]
  · rintro _ ⟨z, hz_S, rfl⟩; dsimp only
    rw [mem_ball_zero_iff, ContinuousLinearEquiv.refl_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg h))]
    obtain ⟨hz_Ω, hlt⟩ := mem_convexSection_iff.mp hz_S
    simp only [innerₗ_apply_apply] at hlt
    have hF_ge := (hquad_open z hz_Ω).1; simp only [F] at hF_ge
    have hratio_sq : ((Real.sqrt h)⁻¹ * ‖z - y‖) ^ 2 < r₂ ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hh_pos.le, Real.sq_sqrt (by positivity), inv_mul_eq_div,
        div_lt_iff₀ hh_pos, show 2 / lam_H * h =
          h / c₁ by simp only [c₁]; field_simp [hlamH_pos.ne'],
        lt_div_iff₀ (show 0 < c₁ by positivity)]
      linarith
    nlinarith [mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg h)) (norm_nonneg (z - y)),
      Real.sqrt_nonneg (2 / lam_H)]

/-- **Unconditional sharp Savin tangent-section localization in dimension `n = 1`**:
establishes the full ten-conjunct Savin tangent-section localization on every uniformly convex
`C³` domain `Ω ⊆ ℝ¹` without requiring boundary-datum hypotheses, under standard Lean axioms. -/
theorem savin_tangent_section_localization_dim_one
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (r₁ r₂ c₁ C₁ K₀ : ℝ), 0 < r₁ ∧ r₁ ≤ r₂ ∧ 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < K₀ ∧
      ∀ {u : EuclideanSpace ℝ (Fin 1) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ∀ y ∈ Ω,
          ∃ (h : ℝ) (A : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1)),
            0 < h ∧ c₁ * (Metric.infDist y (frontier Ω)) ^ 2 ≤ h ∧
            h ≤ C₁ * (Metric.infDist y (frontier Ω)) ^ 2 ∧
            (frontier Ω ∩ closure (convexSection Ω u y
              (innerₗ (EuclideanSpace ℝ (Fin 1)) (∇ u y)) h)).Nonempty ∧
            (∀ h' : ℝ, 0 < h' → h' < h →
              closure (convexSection Ω u y
                (innerₗ (EuclideanSpace ℝ (Fin 1)) (∇ u y)) h') ⊆ Ω) ∧
            A.toLinearMap.det = 1 ∧
            ‖(A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ ≤
              K₀ * (1 + |Real.log h|) ∧
            ‖(A.symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ ≤
              K₀ * (1 + |Real.log h|) ∧
            ball (0 : EuclideanSpace ℝ (Fin 1)) r₁ ⊆
              (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
                convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin 1)) (∇ u y)) h ∧
            (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
                convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin 1)) (∇ u y)) h ⊆
              ball (0 : EuclideanSpace ℝ (Fin 1)) r₂ := by
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  obtain ⟨r₁, r₂, c₁, C₁, K₀, hr₁, hr₁₂, hc₁, hc₁₂, hK₀, hspec⟩ :=
    savin_tangent_section_localization_of_hessian_bound hΩ.dim_pos hΩ.isOpen hΩ.isBounded
      hΩ.nonempty hΩ.convex hlam hLam.le
  refine ⟨r₁, r₂, c₁, C₁, K₀, hr₁, hr₁₂, hc₁, hc₁₂, hK₀,
    fun {u} hu_c hu_cd hu_conv hdet y hy ↦ ?_⟩
  have hhess : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ Lam := fun x hx ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound hLam.le fun m ↦ ?_
    have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
      have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg v, abs_nonneg (v 0)]
    have hvec : ∀ v : EuclideanSpace ℝ (Fin 1), v = (v 0) • EuclideanSpace.single 0 (1 : ℝ) :=
      fun v ↦ by ext i; fin_cases i; simp
    have heval : iteratedFDeriv ℝ 2 u x m = (m 0 0) * (m 1 0) * mongeAmpereDet u x := by
      have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
      rw [hm, iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      conv_lhs => rw [hvec (m 0), hvec (m 1)]
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
        ← mongeAmpereHessian_apply, ← det_mongeAmpereHessian, Matrix.det_fin_one]; ring
    rw [heval, Real.norm_eq_abs, abs_mul, abs_mul, Fin.prod_univ_two, hnorm1 (m 0), hnorm1 (m 1)]
    have hdet_abs : |mongeAmpereDet u x| ≤ Lam :=
      abs_le.mpr ⟨by linarith [(hdet x hx).1], (hdet x hx).2⟩
    nlinarith [mul_nonneg (abs_nonneg (m 0 0)) (abs_nonneg (m 1 0))]
  exact hspec hu_c hu_cd hu_conv (fun x hx ↦ (hdet x hx).1) hhess y hy

/-- **Unconditional sharp Savin tangent-section localization on uniformly convex `C⁴` domains
(`n ≥ 1`)**: combines `exists_mongeAmpere_c2_bound_of_g_bounds` with
`savin_tangent_section_localization_of_hessian_bound` under standard Lean axioms. -/
theorem savin_tangent_section_localization_c4_domain
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 4 Ω)
    {c_g C_g K_g Mφ : ℝ} (hc_g : 0 < c_g) (hCg : c_g ≤ C_g) (hKg : 0 ≤ K_g) (hMφ : 0 ≤ Mφ) :
    ∃ (r₁ r₂ c₁ C₁ K₀ : ℝ), 0 < r₁ ∧ r₁ ≤ r₂ ∧ 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < K₀ ∧
      ∀ {u φ g : EuclideanSpace ℝ (Fin n) → ℝ}
        {D1u : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
        {D2u : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 4 u Ω → ConvexOn ℝ Ω u →
        ContinuousOn D1u (closure Ω) → (∀ x ∈ Ω, D1u x = fderiv ℝ u x) →
        ContinuousOn D2u (closure Ω) → (∀ x ∈ Ω, D2u x = fderiv ℝ (fderiv ℝ u) x) →
        ContDiffOn ℝ 2 g Ω → (∀ x ∈ Ω, c_g ≤ g x ∧ g x ≤ C_g) →
        (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ K_g) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K_g) →
        ContinuousOn φ (closure Ω) → ContDiffOn ℝ 4 φ Ω →
        (∀ m ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ x‖ ≤ Mφ) →
        Set.EqOn u φ (frontier Ω) →
        ∀ y ∈ Ω,
          ∃ (h : ℝ) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
            0 < h ∧ c₁ * (Metric.infDist y (frontier Ω)) ^ 2 ≤ h ∧
            h ≤ C₁ * (Metric.infDist y (frontier Ω)) ^ 2 ∧
            (frontier Ω ∩ closure (convexSection Ω u y
              (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h)).Nonempty ∧
            (∀ h' : ℝ, 0 < h' → h' < h →
              closure (convexSection Ω u y
                (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆ Ω) ∧
            A.toLinearMap.det = 1 ∧
            ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
              K₀ * (1 + |Real.log h|) ∧
            ‖(A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
              K₀ * (1 + |Real.log h|) ∧
            ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
              (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
                convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h ∧
            (fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)) ''
                convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h ⊆
              ball (0 : EuclideanSpace ℝ (Fin n)) r₂ := by
  obtain ⟨M₂, _, _, _, _, hM₂, _, _, _, _, hc2⟩ :=
    exists_mongeAmpere_c2_bound_of_g_bounds hΩ hc_g hCg hKg hMφ
  obtain ⟨r₁, r₂, c₁, C₁, K₀, hr₁, hr₁₂, hc₁, hc₁₂, hK₀, hloc⟩ :=
    savin_tangent_section_localization_of_hessian_bound hΩ.dim_pos hΩ.isOpen hΩ.isBounded
      hΩ.nonempty hΩ.convex hc_g hM₂.le
  refine ⟨r₁, r₂, c₁, C₁, K₀, hr₁, hr₁₂, hc₁, hc₁₂, hK₀,
    fun {u φ g D1u D2u} hu_c hu_cd hu_conv hD1_c hD1_eq hD2_c hD2_eq hg_cd hg_bnd hdet hg1 hg2
      hφ_c hφ_cd hφ_b hbdry y hy ↦ ?_⟩
  obtain ⟨hiter, _, _⟩ := hc2 hu_c hu_cd hu_conv hD1_c hD1_eq hD2_c hD2_eq hg_cd hg_bnd hdet
    hg1 hg2 hφ_c hφ_cd hφ_b hbdry
  exact hloc hu_c (hu_cd.of_le (by norm_num)) hu_conv
    (fun x hx ↦ hdet x hx ▸ (hg_bnd x hx).1) (fun x hx ↦ hiter 2 le_rfl x hx) y hy

end SharpLocalization

/-! ### Section 4: Non-degenerate radial and degenerate sharpness witnesses -/

section Witnesses

/-- **Non-degenerate radial witness** on the radial Dirichlet bowl
`u(x) = (α / 2) (‖x - x₀‖² - R²)` on `ball x₀ R ⊆ ℝⁿ` (`n ≥ 1`, `R > 0`, `α > 0`). -/
private theorem tangentSectionLocalization_radialBowl_witness {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R α : ℝ} (hR : 0 < R) (hα : 0 < α) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ R
    let u : EuclideanSpace ℝ (Fin n) → ℝ := mongeAmpereBowl α x₀ R
    IsUniformlyConvexDomainOfClass ⊤ Ω ∧
      ContinuousOn u (closure Ω) ∧ ContDiff ℝ ⊤ u ∧ ConvexOn ℝ Ω u ∧
      (∀ z ∈ frontier Ω, u z = 0) ∧ (∀ x ∈ Ω, mongeAmpereDet u x = α ^ n) ∧
      ∀ y ∈ Ω,
        let d : ℝ := Metric.infDist y (frontier Ω)
        let h : ℝ := (α / 2) * d ^ 2
        let S := convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
        d = R - ‖y - x₀‖ ∧ 0 < d ∧ 0 < h ∧
          h = sInf ((fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)) '' frontier Ω) ∧
          S = ball y d ∧ (frontier Ω ∩ closure S).Nonempty ∧
          (∀ h' : ℝ, 0 < h' → h' < h →
            closure (convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆ Ω) ∧
          (fun z ↦ (Real.sqrt h)⁻¹ • ContinuousLinearEquiv.refl ℝ _ (z - y)) '' S =
            ball 0 (Real.sqrt (2 / α)) := by
  intro Ω u
  have hu_eq : u = mongeAmpereParaboloid α x₀ 0 (-(α / 2 * R ^ 2)) :=
    mongeAmpereBowl_eq_mongeAmpereParaboloid α x₀ R
  have hu_cd : ContDiff ℝ ⊤ u := hu_eq ▸ contDiff_mongeAmpereParaboloid α x₀ 0 _
  have hu_conv : ConvexOn ℝ Ω u :=
    hu_eq ▸ (convexOn_mongeAmpereParaboloid hα.le x₀ 0 _).subset (subset_univ Ω) (convex_ball x₀ R)
  have hu_grad : ∀ y, ∇ u y = α • (y - x₀) := fun y ↦ by
    rw [hu_eq, gradient_mongeAmpereParaboloid]; simp
  refine ⟨isUniformlyConvexDomainOfClass_ball hn ⊤ x₀ hR, hu_cd.continuous.continuousOn, hu_cd,
    hu_conv, fun z hz ↦ mongeAmpereBowl_eq_zero_of_mem_sphere (frontier_ball x₀ hR.ne' ▸ hz),
    fun x _ ↦ mongeAmpereDet_mongeAmpereBowl α x₀ R x, fun y hy ↦ ?_⟩
  intro d h S
  set d₀ : ℝ := R - ‖y - x₀‖
  have hd₀_pos : 0 < d₀ := sub_pos.mpr (by simpa [Ω, mem_ball, dist_eq_norm] using hy)
  have hfr_eq : frontier Ω = sphere x₀ R := frontier_ball x₀ hR.ne'
  obtain ⟨zStar, hzStar_sph, hzStar_dist⟩ : ∃ zStar ∈ sphere x₀ R, dist y zStar = d₀ := by
    by_cases hyx : y = x₀
    · exact ⟨x₀ + R • EuclideanSpace.single ⟨0, hn⟩ 1, by simp [norm_smul, abs_of_pos hR],
        by simp [hyx, d₀, dist_eq_norm, norm_smul, abs_of_pos hR]⟩
    · have hyn : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      refine ⟨x₀ + (R / ‖y - x₀‖) • (y - x₀), ?_, ?_⟩
      · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hR hyn), div_mul_cancel₀ R hyn.ne']
      · rw [dist_eq_norm, show y - (x₀ + (R / ‖y - x₀‖) • (y - x₀)) = -((d₀ / ‖y - x₀‖) • (y - x₀))
          by rw [show d₀ / ‖y - x₀‖ = R / ‖y - x₀‖ - 1 by dsimp only [d₀]; field_simp [hyn.ne'],
            sub_smul, one_smul]; abel,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hd₀_pos hyn),
          div_mul_cancel₀ d₀ hyn.ne']
  have hd_eq : d = d₀ := le_antisymm
    ((Metric.infDist_le_dist_of_mem (hfr_eq ▸ hzStar_sph)).trans_eq hzStar_dist)
    ((Metric.le_infDist ⟨zStar, hfr_eq ▸ hzStar_sph⟩).mpr fun z hz ↦ by
      rw [hfr_eq, mem_sphere, dist_eq_norm] at hz; rw [dist_eq_norm, norm_sub_rev]
      have htri := norm_sub_le (z - y) (x₀ - y)
      rw [show (z - y) - (x₀ - y) = z - x₀ by abel, hz, norm_sub_rev x₀ y] at htri; linarith)
  have hd_pos : 0 < d := hd_eq ▸ hd₀_pos
  have hh_pos : 0 < h := by positivity
  have hquad_id : ∀ z, u z - (u y + ⟪∇ u y, z - y⟫_ℝ) = (α / 2) * ‖z - y‖ ^ 2 := fun z ↦ by
    rw [hu_grad y, real_inner_smul_left, real_inner_comm (z - y) (y - x₀)]
    simp only [u, mongeAmpereBowl_apply, show z - x₀ = (z - y) + (y - x₀) by abel, norm_add_sq_real]
    ring
  have hh_sInf : h = sInf ((fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)) '' frontier Ω) := by
    have hbdd : BddBelow ((fun x ↦ u x - (u y + ⟪∇ u y, x - y⟫_ℝ)) '' frontier Ω) :=
      ⟨0, by rintro _ ⟨z, -, rfl⟩; dsimp only; rw [hquad_id]; positivity⟩
    refine le_antisymm (le_csInf ⟨_, ⟨zStar, hfr_eq ▸ hzStar_sph, rfl⟩⟩ ?_)
      ((csInf_le hbdd ⟨zStar, hfr_eq ▸ hzStar_sph, rfl⟩).trans_eq (by
        dsimp only; rw [hquad_id, ← dist_eq_norm, dist_comm, hzStar_dist, ← hd_eq]))
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [hquad_id]
    have hdz : d ≤ ‖z - y‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using Metric.infDist_le_dist_of_mem (x := y) hz
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hS_eq : S = ball y d := by
    ext z; simp only [S, mem_convexSection_iff, innerₗ_apply_apply, mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨-, hlt⟩
      have hsq : ‖z - y‖ ^ 2 < d ^ 2 := lt_of_mul_lt_mul_left
        (by have := hquad_id z; dsimp only [h] at hlt; linarith :
          (α / 2) * ‖z - y‖ ^ 2 < (α / 2) * d ^ 2) (by positivity)
      nlinarith [norm_nonneg (z - y), hd_pos]
    · intro hz
      refine ⟨by rw [mem_ball, dist_eq_norm, show z - x₀ = (z - y) + (y - x₀) by abel]
                 have := norm_add_le (z - y) (y - x₀); linarith, ?_⟩
      have hsq : ‖z - y‖ ^ 2 < d ^ 2 := by nlinarith [norm_nonneg (z - y), hd_pos]
      have := mul_lt_mul_of_pos_left hsq (half_pos hα); have := hquad_id z; dsimp only [h]; linarith
  have htouch : (frontier Ω ∩ closure S).Nonempty :=
    ⟨zStar, hfr_eq ▸ hzStar_sph, by
      rw [hS_eq, closure_ball y hd_pos.ne', mem_closedBall, dist_comm, hzStar_dist, hd_eq]⟩
  have hsub : ∀ h' : ℝ, 0 < h' → h' < h →
      closure (convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆ Ω := by
    intro h' hh'_pos hh'_lt
    have hcl : closure (convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h') ⊆
        closedBall y (Real.sqrt (2 * h' / α)) := closure_minimal (fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have hlt := (mem_convexSection_iff.mp hz).2; simp only [innerₗ_apply_apply] at hlt
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
        (by rw [le_div_iff₀ hα]; have := hquad_id z; linarith)) isClosed_closedBall
    refine hcl.trans fun z hz ↦ ?_
    rw [mem_closedBall, dist_eq_norm] at hz
    have hrad_lt : Real.sqrt (2 * h' / α) < d := (Real.sqrt_lt' hd_pos).mpr
      (by rw [div_lt_iff₀ hα]; dsimp only [h] at hh'_lt; linarith)
    rw [mem_ball, dist_eq_norm, show z - x₀ = (z - y) + (y - x₀) by abel]
    linarith [norm_add_le (z - y) (y - x₀)]
  have hsqrt_h : Real.sqrt h = Real.sqrt (α / 2) * d := by
    dsimp only [h]; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hd_pos.le]
  have himg : (fun z ↦ (Real.sqrt h)⁻¹ • ContinuousLinearEquiv.refl ℝ _ (z - y)) '' S =
      ball 0 (Real.sqrt (2 / α)) := by
    rw [hS_eq]; ext w
    simp only [mem_image, mem_ball, dist_eq_norm, sub_zero, ContinuousLinearEquiv.refl_apply]
    have hpos : 0 < Real.sqrt (α / 2) * d := mul_pos (Real.sqrt_pos.mpr (by positivity)) hd_pos
    have hrad : (Real.sqrt (α / 2) * d)⁻¹ * d = Real.sqrt (2 / α) := by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one, ← Real.sqrt_inv, inv_div]
    refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun hw ↦ ⟨y + Real.sqrt h • w, ?_, by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hh_pos).ne',
        one_smul]⟩⟩
    · rw [← hzw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hh_pos)),
        hsqrt_h, ← hrad]
      exact mul_lt_mul_of_pos_left hz (inv_pos.mpr hpos)
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h), hsqrt_h]
      exact (mul_lt_mul_of_pos_left hw hpos).trans_eq
        (by rw [← hrad, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul])
  exact ⟨hd_eq, hd_pos, hh_pos, hh_sInf, hS_eq, htouch, hsub, himg⟩

/-- **Degenerate sharpness witness**: on `ball 0 1 ⊆ ℝ²`, `u(x) = (x 0)² / 2` has
`mongeAmpereDet u = 0`, `infDist 0 (frontier (ball 0 1)) = 1`, `h_max(0) = 0`, and for every
`h > 0` the closure of `S_u(0, h)` intersects `frontier (ball 0 1)` at `(0, 1)`. -/
private theorem tangentSectionLocalization_degenerate_sharpness_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 / 2
    IsUniformlyConvexDomainOfClass ⊤ Ω ∧
      ContinuousOn u (closure Ω) ∧ ContDiff ℝ ⊤ u ∧ ConvexOn ℝ Ω u ∧
      (∀ x ∈ Ω, mongeAmpereDet u x = 0) ∧
      Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) (frontier Ω) = 1 ∧
      sInf ((fun x ↦ u x - (u 0 + ⟪∇ u 0, x - 0⟫_ℝ)) '' frontier Ω) = 0 ∧
      (∀ h : ℝ, 0 < h →
        (frontier Ω ∩ closure (convexSection Ω u 0
          (innerₗ (EuclideanSpace ℝ (Fin 2)) (∇ u 0)) h)).Nonempty) ∧
      (¬ ∃ h : ℝ, 0 < h ∧
        ∀ h' : ℝ, 0 < h' → h' < h →
          closure (convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin 2)) (∇ u 0)) h') ⊆ Ω) := by
  intro Ω u
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hu_cd : ContDiff ℝ ⊤ u := (p₀.contDiff.pow 2).div_const 2
  have hu_conv : ConvexOn ℝ Ω u := by
    have hsq : ConvexOn ℝ (univ : Set ℝ) (fun t : ℝ ↦ t ^ 2 / 2) := by
      simpa [div_eq_inv_mul] using (even_two.convexOn_pow).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact (hsq.comp_linearMap p₀.toLinearMap).subset (subset_univ Ω) (convex_ball 0 1)
  have hu_fderiv : fderiv ℝ u = fun x ↦ (x 0) • p₀ := funext fun x ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (p₀ y) ^ 2) ((2 * p₀ x) • p₀) x := by
      simpa [Function.comp_def, pow_one] using
        (hasDerivAt_pow 2 (p₀ x)).comp_hasFDerivAt x p₀.hasFDerivAt
    have hd : HasFDerivAt u _ x := (h1.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [u, p₀]; ring)
    rw [hd.fderiv]; ext w; simp [p₀]; ring
  have hu_grad0 : ∇ u 0 = 0 := by simp [gradient, hu_fderiv]
  have hu_det : ∀ x ∈ Ω, mongeAmpereDet u x = 0 := fun x _ ↦ by
    have hd2 : fderiv ℝ (fderiv ℝ u) x = p₀.smulRight p₀ := by
      rw [hu_fderiv]; exact (p₀.hasFDerivAt.smul_const p₀).fderiv
    have hhess : mongeAmpereHessian u x =
        Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
      ext i j; rw [mongeAmpereHessian_apply, hd2, ContinuousLinearMap.smulRight_apply]
      simp only [smul_apply, smul_eq_mul, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp [p₀]
    rw [← det_mongeAmpereHessian, hhess, Matrix.det_fin_two]; simp
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have he₁_fr : e₁ ∈ frontier Ω := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere, dist_zero_right,
      he₁_norm]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have hinfDist : Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) (frontier Ω) = 1 := le_antisymm
    ((Metric.infDist_le_dist_of_mem he₁_fr).trans_eq (by rw [dist_zero_left, he₁_norm]))
    ((Metric.le_infDist ⟨e₁, he₁_fr⟩).mpr fun z hz ↦ by
      rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere,
        dist_zero_right] at hz
      rw [dist_zero_left, hz])
  have hsInf0 : sInf ((fun x ↦ u x - (u 0 + ⟪∇ u 0, x - 0⟫_ℝ)) '' frontier Ω) = 0 := by
    have hF0 : ∀ z, u z - (u 0 + ⟪∇ u 0, z - 0⟫_ℝ) = (z 0) ^ 2 / 2 := fun z ↦ by
      simp [u, hu_grad0]
    have hbdd : BddBelow ((fun x ↦ u x - (u 0 + ⟪∇ u 0, x - 0⟫_ℝ)) '' frontier Ω) :=
      ⟨0, by rintro _ ⟨z, -, rfl⟩; dsimp only; rw [hF0]; positivity⟩
    exact le_antisymm ((csInf_le hbdd ⟨e₁, he₁_fr, rfl⟩).trans_eq (by simp [u, hu_grad0, he₁_0]))
      (le_csInf ⟨_, ⟨e₁, he₁_fr, rfl⟩⟩ (by rintro _ ⟨z, -, rfl⟩; dsimp only; rw [hF0]; positivity))
  have htouch_all : ∀ h : ℝ, 0 < h →
      (frontier Ω ∩ closure (convexSection Ω u 0
        (innerₗ (EuclideanSpace ℝ (Fin 2)) (∇ u 0)) h)).Nonempty := fun h hh ↦ by
    have hpath : Tendsto (fun t : ℝ ↦ t • e₁) (𝓝[<] 1) (𝓝 e₁) := by
      have hc : Continuous (fun t : ℝ ↦ t • e₁) := continuous_id.smul continuous_const
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine ⟨e₁, he₁_fr, mem_closure_of_tendsto hpath
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ ?_)⟩
    refine mem_convexSection_iff.mpr ⟨?_, by simp [u, hu_grad0, he₁_0, hh]⟩
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le, he₁_norm, mul_one]
    exact ht.2
  have hnot_strict : ¬ ∃ h : ℝ, 0 < h ∧
      ∀ h' : ℝ, 0 < h' → h' < h →
        closure (convexSection Ω u 0 (innerₗ (EuclideanSpace ℝ (Fin 2)) (∇ u 0)) h') ⊆ Ω := by
    rintro ⟨h, hh, hsub⟩
    obtain ⟨z, hz_fr, hz_cl⟩ := htouch_all (h / 2) (half_pos hh)
    have hz_Ω : z ∈ Ω := hsub (h / 2) (half_pos hh) (half_lt_self hh) hz_cl
    exact hz_fr.2 (by rwa [(isOpen_ball : IsOpen Ω).interior_eq])
  exact ⟨isUniformlyConvexDomainOfClass_ball (by norm_num) ⊤ 0 zero_lt_one,
    hu_cd.continuous.continuousOn, hu_cd, hu_conv, hu_det, hinfDist, hsInf0, htouch_all,
    hnot_strict⟩

end Witnesses

end PaperLib.MongeAmpere.Regularity
