module

public import PaperLib.Analysis.PDE.MongeAmpere.LinearizedOperator

import PaperLib.Analysis.PDE.MongeAmpere.DomainBarriers
import PaperLib.Analysis.PDE.MongeAmpere.GreenStep
import PaperLib.Analysis.PDE.MongeAmpere.LinearizedGlobalDecay
import PaperLib.Analysis.PDE.MongeAmpere.LinearizedInteriorLq
import PaperLib.Analysis.PDE.MongeAmpere.OneDimHolder
import PaperLib.Analysis.PDE.MongeAmpere.SectionLocalization
import PaperLib.Analysis.PDE.MongeAmpere.SectionNormalize
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Convex.MongeAmpere.Engulfing
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Global Hölder Regularity for Driftless Linearized Monge–Ampère Equations

Under standard Lean axioms, assembly of the global `C^{0, β}` estimate for classical solutions of
the driftless
linearized Monge–Ampère equation `L_{u, 0} v = f` (`f ∈ L^q(Ω)`, `q > n / 2`, `1 ≤ q < ∞`) on a
bounded uniformly convex `C³` domain `Ω ⊆ EuclideanSpace ℝ (Fin n)` with `C^{0, α}` boundary data
`ψ` and `C³` Monge–Ampère boundary datum `φ_u` (Le 2013; Le–Nguyen 2014, 2017):

* **Section 1**: Geometric helpers (`ball_subset_open_of_infDist`,
  `mongeAmpereDet_sub_affine_gh`, `sectionMap_homeomorph_gh`,
  `section_inscribed_ball_and_diameter`), combining quantitative height localization, global
  gradient bounds, and chord balance on `S_{3/4}` to bound both the inscribed ball radius
  `r_x = c_ball * δ_x ^ P` and the section diameter `O(√δ_x)`.
* **Section 2**: Interior two-point estimates split into the near regime (`‖y - x‖ < r_x`, via
  unimodular section normalization, `opNorm_le_of_ball_subset_section`, and
  `linearizedMongeAmpere_interior_lq_holder`) and the far regime (`r_x ≤ ‖y - x‖`, via triangle
  inequality to nearest boundary points and `linearizedMongeAmpere_global_sup_and_boundary_holder`).
* **Section 3**: Main theorem `leNguyen_linearizedMongeAmpere_global_holder_proof`, handling
  `n = 0` (vacuous), `n = 1` (delegated to `OneDimHolder`), and `n ≥ 2` (closure extension).
-/

public section

noncomputable section

open PaperLib.PDE (IsUniformlyConvexDomainOfClass det_mongeAmpereHessian mongeAmpereDet
  mongeAmpereHessian_apply)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section Helpers

/-- In a bounded open convex domain `Ω`, any ball centered at `x ∈ Ω` of radius strictly smaller
than `infDist x (frontier Ω)` is contained in `Ω`. -/
private lemma ball_subset_open_of_infDist {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : Convex ℝ Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {r : ℝ}
    (hr : r < infDist x (frontier Ω)) :
    ball x r ⊆ Ω := fun z hz ↦ by
  by_cases hzx : z = x
  · rwa [hzx]
  have hv : z - x ≠ 0 := sub_ne_zero.mpr hzx
  obtain ⟨t, ht_pos, ht_fr, hray⟩ := exists_ray_mem_frontier hΩo hΩb hΩc hx hv
  have hnorm_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr hv
  have hz_lt : ‖z - x‖ < infDist x (frontier Ω) :=
    (by simpa [mem_ball, dist_eq_norm] using hz : ‖z - x‖ < r).trans hr
  have hinf_le : infDist x (frontier Ω) ≤ t * ‖z - x‖ := by
    have h1 := infDist_le_dist_of_mem (x := x) ht_fr
    have h2 : dist x (x + t • (z - x)) = t * ‖z - x‖ := by
      rw [dist_eq_norm, show x - (x + t • (z - x)) = -(t • (z - x)) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    exact h2 ▸ h1
  have ht_gt1 : 1 < t := by
    have hlt : 1 * ‖z - x‖ < t * ‖z - x‖ := by
      rw [one_mul]; exact hz_lt.trans_le hinf_le
    exact lt_of_mul_lt_mul_right hlt hnorm_pos.le
  have hmem := hray 1 ⟨zero_le_one, ht_gt1⟩
  simpa using hmem

/-- Subtracting an affine function leaves the Monge–Ampère determinant unchanged. -/
private lemma mongeAmpereDet_sub_affine_gh {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (v₀ : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    mongeAmpereDet (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀)) x = mongeAmpereDet u x := by
  have hfd_eq : fderiv ℝ (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀)) =ᶠ[𝓝 x]
      fun w ↦ fderiv ℝ u w - innerSL ℝ v₀ := by
    filter_upwards [hΩ.mem_nhds hx] with w hw
    have hdu : DifferentiableAt ℝ u w :=
      (hu_cd.contDiffAt (hΩ.mem_nhds hw)).differentiableAt two_ne_zero
    have hdL : HasFDerivAt (fun z ↦ ⟪v₀, z⟫_ℝ + c₀) (innerSL ℝ v₀) w :=
      (innerSL ℝ v₀).hasFDerivAt.add_const c₀
    rw [fderiv_fun_sub hdu hdL.differentiableAt, hdL.fderiv]
  have hfd2_eq : fderiv ℝ (fderiv ℝ (fun w ↦ u w - (⟪v₀, w⟫_ℝ + c₀))) x =
      fderiv ℝ (fderiv ℝ u) x := by
    rw [hfd_eq.fderiv_eq]
    have hdfu : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (by norm_num)).differentiableAt one_ne_zero
    rw [fderiv_fun_sub hdfu (differentiableAt_const _), fderiv_const_apply, sub_zero]
  rw [← det_mongeAmpereHessian, ← det_mongeAmpereHessian]
  congr 1
  ext i j
  rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, hfd2_eq]

/-- Homeomorphism underlying `mongeAmpereSectionMap y h A`. -/
private lemma sectionMap_homeomorph_gh {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {h : ℝ}
    (hh : 0 < h) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      ⇑e = mongeAmpereSectionMap y h A := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  refine ⟨
    { toFun := mongeAmpereSectionMap y h A
      invFun := fun z ↦ (Real.sqrt h)⁻¹ • A (z - y)
      left_inv := fun z ↦ by
        simp [mongeAmpereSectionMap_apply, smul_smul, inv_mul_cancel₀ hs.ne']
      right_inv := fun z ↦ by
        simp [mongeAmpereSectionMap_apply, smul_smul, mul_inv_cancel₀ hs.ne']
      continuous_toFun := by
        have : mongeAmpereSectionMap y h A = fun z ↦ y + Real.sqrt h • A.symm z :=
          funext fun z ↦ mongeAmpereSectionMap_apply y h A z
        rw [this]; fun_prop
      continuous_invFun := by fun_prop }, rfl⟩

/-- Combined geometric bounds on the strictly interior three-quarter section `S_{3/4}` centered at
any `x₀ ∈ Ω` (`n ≥ 2`):
* two-sided height bounds `c_h * δ₀ ^ P ≤ h₀ ≤ C_h * δ₀` (`δ₀ = infDist x₀ (frontier Ω)`),
* strictly interior closure `closure S_{3/4} ⊆ Ω`,
* inscribed Euclidean ball `ball x₀ (c_ball * δ₀ ^ P) ⊆ Ω` on which `ut < h₀ / 4`, and
* quadratic boundary-separation diameter bound `‖z - p₀‖ ≤ C_diam * √δ₀` for all `z ∈ S_{3/4}`
  relative to a nearest frontier point `p₀ ∈ frontier Ω` (`dist x₀ p₀ = δ₀`). -/
private lemma section_inscribed_ball_and_diameter {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ) :
    ∃ (P : ℕ) (c_h C_h c_ball C_diam D_Ω : ℝ),
      1 ≤ P ∧ 0 < c_h ∧ 0 < C_h ∧ 0 < c_ball ∧ 0 < C_diam ∧ 1 ≤ D_Ω ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω) ∧
      ∀ {u φ_u : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ_u (closure Ω) → ContDiffOn ℝ 3 φ_u Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ) →
        Set.EqOn u φ_u (frontier Ω) →
        ∀ x₀ ∈ Ω,
          let δ₀ : ℝ := infDist x₀ (frontier Ω)
          let ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)
          let h₀ : ℝ := sInf (ut '' frontier Ω)
          let h' : ℝ := (3 / 4) * h₀
          let S' := TauCeti.convexSection Ω u x₀ (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h'
          let r_x : ℝ := c_ball * δ₀ ^ P
          0 < δ₀ ∧ δ₀ ≤ D_Ω ∧
          0 < h₀ ∧ c_h * δ₀ ^ P ≤ h₀ ∧ h₀ ≤ C_h * δ₀ ∧
          closure S' ⊆ Ω ∧
          (∀ z ∈ ball x₀ r_x, z ∈ Ω ∧ ut z < h₀ / 4) ∧
          ∃ p₀ ∈ frontier Ω, dist x₀ p₀ = δ₀ ∧
            ∀ z ∈ S', ‖z - p₀‖ ≤ C_diam * Real.sqrt δ₀ := by
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨hfr_ne, hinf_pos, hinf_diam⟩ := frontier_nonempty_and_infDist_of_uniformlyConvex hΩ
  obtain ⟨W, ρ, c_ρ, -, g_min, g_max, -, -, -, -, -, -,
    hc_ρ, -, hg_min, hg_min_le, -, -, -, -, hρ_le0, hfr_ρ, -, -, hquad_ρ, -, -⟩ :=
    exists_uniformlyConvex_domain_geometry hΩ
  have hg_max : 0 < g_max := hg_min.trans_le hg_min_le
  obtain ⟨P, c_h, C_h, hP1, hc_h, hC_h, hheight⟩ :=
    mongeAmpere_interior_section_height_bounds hn hΩ hlam hlamLam hMφ
  obtain ⟨C₀, hC₀_pos, hC01⟩ := mongeAmpere_global_c01_bounds hΩ hLam hMφ
  obtain ⟨C_eng, hC_eng⟩ :=
    TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le volume
      (E := EuclideanSpace ℝ (Fin n))
  let D_Ω : ℝ := max 1 (Metric.diam (closure Ω))
  have hD_ge1 : 1 ≤ D_Ω := le_max_left _ _
  have hD_pos : 0 < D_Ω := by linarith only [hD_ge1]
  have hdiam_cl : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D_Ω := fun x hx y hy ↦ by
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem hΩ.isBounded.closure hx hy).trans (le_max_right _ _)
  let t₀ : ℝ := lam / (2 * ((C_eng : ℝ) + 1) * Lam)
  have ht₀_pos : 0 < t₀ := by positivity
  let C₄ : ℝ := (1 + t₀) / t₀
  have hC₄_pos : 0 < C₄ := by positivity
  let C_diam : ℝ := Real.sqrt (2 * g_max * C₄ / c_ρ)
  have hC_diam_pos : 0 < C_diam := Real.sqrt_pos.mpr (by positivity)
  let c_ball : ℝ := min (1 / (2 * D_Ω ^ (P - 1))) (c_h / (16 * C₀))
  have hc_ball_pos : 0 < c_ball := lt_min (by positivity) (by positivity)
  refine ⟨P, c_h, C_h, c_ball, C_diam, D_Ω, hP1, hc_h, hC_h, hc_ball_pos, hC_diam_pos, hD_ge1,
    hdiam_cl, ?_⟩
  intro u φ_u hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_bd hbdry x₀ hx₀
  classical
  have hgrad_bd : ∀ z ∈ Ω, ‖∇ u z‖ ≤ C₀ :=
    (hC01 hu_c hu_cd hu_conv (fun z hz ↦ (hdet z hz).2) hφ_c hφ_cd hφ_bd hbdry).2
  set δ₀ : ℝ := infDist x₀ (frontier Ω)
  set ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u x - (u x₀ + ⟪∇ u x₀, x - x₀⟫_ℝ)
  set h₀ : ℝ := sInf (ut '' frontier Ω)
  set h' : ℝ := (3 / 4) * h₀
  set S' := TauCeti.convexSection Ω u x₀ (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) h'
  set r_x : ℝ := c_ball * δ₀ ^ P
  have hδ₀_pos : 0 < δ₀ := hinf_pos x₀ hx₀
  have hδ₀_le_D : δ₀ ≤ D_Ω := by
    have h1 : diam Ω ≤ diam (closure Ω) := by rw [diam_closure]
    exact (hinf_diam x₀ hx₀).trans (h1.trans (le_max_right _ _))
  obtain ⟨-, hh₀_pos, hh₀_lo, hh₀_hi, hsub_cl, -⟩ :=
    hheight hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_bd hbdry x₀ hx₀
  have hh'_pos : 0 < h' := by simp only [h']; linarith only [hh₀_pos]
  have hh'_lt : h' < h₀ := by simp only [h']; linarith only [hh₀_pos]
  have hS'_cl : closure S' ⊆ Ω := hsub_cl h' hh'_pos hh'_lt
  -- Inscribed Euclidean ball `ball x₀ r_x ⊆ Ω` with `ut z < h₀ / 4`.
  have hrx_lt_δ₀ : r_x < δ₀ := by
    have hpow : δ₀ ^ P = δ₀ ^ (P - 1) * δ₀ := by
      have h1 : P = (P - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_add, pow_one]
    have hpow_le : δ₀ ^ (P - 1) ≤ D_Ω ^ (P - 1) :=
      pow_le_pow_left₀ hδ₀_pos.le hδ₀_le_D (P - 1)
    have hc1 : c_ball ≤ 1 / (2 * D_Ω ^ (P - 1)) := min_le_left _ _
    have h1 : r_x ≤ δ₀ / 2 := by
      calc r_x = c_ball * (δ₀ ^ (P - 1) * δ₀) := by rw [← hpow]
        _ ≤ (1 / (2 * D_Ω ^ (P - 1))) * (D_Ω ^ (P - 1) * δ₀) :=
            mul_le_mul hc1 (mul_le_mul_of_nonneg_right hpow_le hδ₀_pos.le)
              (by positivity) (by positivity)
        _ = δ₀ / 2 := by field_simp [(pow_ne_zero (P - 1) hD_pos.ne')]
    linarith only [h1, hδ₀_pos]
  have hball_sub_Ω : ball x₀ r_x ⊆ Ω :=
    ball_subset_open_of_infDist hΩ.isOpen hΩ.isBounded hΩ.convex hx₀ hrx_lt_δ₀
  have hball_ut : ∀ z ∈ ball x₀ r_x, z ∈ Ω ∧ ut z < h₀ / 4 := fun z hz ↦ by
    have hz_Ω : z ∈ Ω := hball_sub_Ω hz
    have hnorm_lt : ‖z - x₀‖ < r_x := by simpa [mem_ball, dist_eq_norm] using hz
    have hmvt : |u z - u x₀| ≤ C₀ * ‖z - x₀‖ := by
      have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := u) (f' := fun w ↦ InnerProductSpace.toDual ℝ _ (∇ u w))
        (s := Ω) (C := C₀)
        (fun w hw ↦ ((hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hw)).differentiableAt
          two_ne_zero).hasGradientAt.hasFDerivAt.hasFDerivWithinAt)
        (fun w hw ↦ by rw [LinearIsometryEquiv.norm_map]; exact hgrad_bd w hw)
        hΩ.convex hx₀ hz_Ω
      rwa [Real.norm_eq_abs] at h
    have hgrad_in : |⟪∇ u x₀, z - x₀⟫_ℝ| ≤ C₀ * ‖z - x₀‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hgrad_bd x₀ hx₀) (norm_nonneg _))
    have hut_le : ut z ≤ 2 * C₀ * ‖z - x₀‖ := by
      have h1 := (abs_le.mp hmvt).2
      have h2 := (abs_le.mp hgrad_in).1
      simp only [ut]; linarith only [h1, h2]
    have hrx_bd : 2 * C₀ * r_x ≤ h₀ / 8 := by
      have hc2 : c_ball ≤ c_h / (16 * C₀) := min_le_right _ _
      calc 2 * C₀ * r_x = 2 * C₀ * (c_ball * δ₀ ^ P) := rfl
        _ ≤ 2 * C₀ * ((c_h / (16 * C₀)) * δ₀ ^ P) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 (by positivity))
              (by positivity)
        _ = (c_h * δ₀ ^ P) / 8 := by field_simp [hC₀_pos.ne']; ring
        _ ≤ h₀ / 8 := by linarith only [hh₀_lo]
    have hlt_rx : 2 * C₀ * ‖z - x₀‖ < 2 * C₀ * r_x :=
      mul_lt_mul_of_pos_left hnorm_lt (by positivity)
    exact ⟨hz_Ω, by linarith only [hut_le, hlt_rx, hrx_bd, hh₀_pos]⟩
  -- Diameter bound on `S'` around nearest frontier point `p₀` (`dist x₀ p₀ = δ₀`).
  obtain ⟨p₀, hp₀_fr, hp₀_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x₀
  have hρp₀ := hfr_ρ p₀ hp₀_fr
  have hgp₀_pos : 0 < ‖∇ ρ p₀‖ := hg_min.trans_le hρp₀.2.1
  set ν : EuclideanSpace ℝ (Fin n) := -(‖∇ ρ p₀‖⁻¹ • ∇ ρ p₀)
  have hν_unit : ‖ν‖ = 1 := by
    simp only [ν, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgp₀_pos.le)]
    exact inv_mul_cancel₀ hgp₀_pos.ne'
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪ν, z - p₀⟫_ℝ
  have hquad_ℓ : ∀ z ∈ closure Ω, 0 ≤ ℓ z ∧ (c_ρ / 2) * ‖z - p₀‖ ^ 2 ≤ g_max * ℓ z :=
    fun z hz ↦ by
      have hq := hquad_ρ p₀ (frontier_subset_closure hp₀_fr) z hz
      rw [hρp₀.1, zero_add] at hq
      have hρz : ρ z ≤ 0 := hρ_le0 z hz
      have hinner : -⟪∇ ρ p₀, z - p₀⟫_ℝ = ‖∇ ρ p₀‖ * ℓ z := by
        simp only [ℓ, ν, inner_neg_left, real_inner_smul_left]
        field_simp [hgp₀_pos.ne']
      have h1 : (c_ρ / 2) * ‖z - p₀‖ ^ 2 ≤ ‖∇ ρ p₀‖ * ℓ z := by linarith only [hq, hρz, hinner]
      have hℓ_nn : 0 ≤ ℓ z :=
        nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (c_ρ / 2) * ‖z - p₀‖ ^ 2).trans h1)
          hgp₀_pos
      exact ⟨hℓ_nn, h1.trans (mul_le_mul_of_nonneg_right hρp₀.2.2 hℓ_nn)⟩
  have hℓx₀_le : ℓ x₀ ≤ δ₀ := by
    calc ℓ x₀ ≤ |⟪ν, x₀ - p₀⟫_ℝ| := le_abs_self _
      _ ≤ ‖ν‖ * ‖x₀ - p₀‖ := abs_real_inner_le_norm ν (x₀ - p₀)
      _ = δ₀ := by rw [hν_unit, one_mul, ← dist_eq_norm, ← hp₀_dist]
  -- Chord balance on `S'` via Aleksandrov–Monge–Ampère engulfing.
  have hS'_open : IsOpen S' :=
    TauCeti.isOpen_convexSection hΩ.isOpen hu_cd.continuousOn
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)).continuous_of_finiteDimensional
  have hS'_sub : S' ⊆ Ω := TauCeti.convexSection_subset
  have hS'_bdd : Bornology.IsBounded S' := hΩ.isBounded.subset hS'_sub
  have hS'_conv : Convex ℝ S' := TauCeti.convex_convexSection hu_conv
  have hx₀_S' : x₀ ∈ S' := TauCeti.mem_convexSection_iff.mpr ⟨hx₀, by simp [hh'_pos]⟩
  have hfr_S' := (closure_and_frontier_convexSection hΩ.isOpen hΩ.convex hu_cd hu_conv hx₀
    hh'_pos hS'_cl).2
  have hbal : ∀ z ∈ S', x₀ + t₀ • (x₀ - z) ∈ S' := by
    set v₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ut w - h'
    have hv₀_eq : v₀ = fun w ↦ u w - (⟪∇ u x₀, w⟫_ℝ + (u x₀ - ⟪∇ u x₀, x₀⟫_ℝ + h')) := by
      ext w; simp only [v₀, ut, inner_sub_right]; ring
    have hv₀_cd : ContDiffOn ℝ 2 v₀ S' := by
      rw [hv₀_eq]
      have haff : ContDiff ℝ 2 (fun w ↦ ⟪∇ u x₀, w⟫_ℝ + (u x₀ - ⟪∇ u x₀, x₀⟫_ℝ + h')) :=
        ((innerSL ℝ (∇ u x₀)).contDiff.of_le le_top).add contDiff_const
      exact (hu_cd.mono hS'_sub).sub haff.contDiffOn
    have hv₀_conv : ConvexOn ℝ S' v₀ := by
      set ℓ₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)
      have heq : v₀ = fun w ↦ u w + (-ℓ₀) w + (ℓ₀ x₀ - u x₀ - h') := by
        ext w; simp only [v₀, ut, ℓ₀, LinearMap.neg_apply, innerₗ_apply_apply, inner_sub_right]
        ring
      rw [heq]
      exact TauCeti.convexOn_convexSection_add_linearMap hu_conv (-ℓ₀) (ℓ₀ x₀ - u x₀ - h')
    have hv₀_c : ContinuousOn v₀ (closure S') := by
      have h1 : ContinuousOn ut Ω :=
        hu_cd.continuousOn.sub (continuousOn_const.add
          ((innerSL ℝ (∇ u x₀)).continuous.continuousOn.comp
            (continuousOn_id.sub continuousOn_const) (mapsTo_univ _ _)))
      exact (h1.mono hS'_cl).sub continuousOn_const
    have hv₀_fr : ∀ z ∈ frontier S', v₀ z = 0 := fun z hz ↦ by
      have h := (hfr_S' z).mp hz
      simp only [v₀, ut]; linarith only [h.2]
    have hv₀_lo : ∀ w ∈ S', -h' ≤ v₀ w := fun w hw ↦ by
      have hsup := supporting_gradient_le hΩ.isOpen hu_cd hu_conv hx₀ w (hS'_sub hw)
      simp only [v₀, ut]; linarith only [hsup]
    have hv₀_det : ∀ x ∈ S', lam ≤ mongeAmpereDet v₀ x ∧ mongeAmpereDet v₀ x ≤ Lam := fun x hx ↦ by
      rw [hv₀_eq, mongeAmpereDet_sub_affine_gh hΩ.isOpen hu_cd _ _ (hS'_sub hx)]
      exact hdet x (hS'_sub hx)
    obtain ⟨hMA_lo, hMA_hi⟩ := ln_maMeas_bds_of_det_bds hS'_open hv₀_cd hv₀_conv
      hlam.le hLam.le hv₀_det
    have hMA_hi_S' : TauCeti.mongeAmpereMeasure volume
        (fun w ↦ if w ∈ S' then (v₀ w : EReal) else ⊤) S' ≤ Lam.toNNReal * volume S' := by
      simpa [Measure.restrict_apply_self] using Measure.le_iff'.1 hMA_hi S'
    have hlt : (C_eng : ℝ) * (Lam.toNNReal : ℝ) * h' ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t₀ <
        (lam.toNNReal : ℝ) * h' ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [Real.coe_toNNReal Lam hLam.le, Real.coe_toNNReal lam hlam.le]
      have hpow : 0 < h' ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := pow_pos hh'_pos _
      have h1 : (C_eng : ℝ) * Lam * t₀ < lam := by
        have hsimp : (C_eng : ℝ) * Lam * t₀ =
            ((C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1))) * lam := by
          simp only [t₀]; field_simp [hLam.ne', (show (C_eng : ℝ) + 1 ≠ 0 by positivity)]
        rw [hsimp]
        have hfrac : (C_eng : ℝ) / (2 * ((C_eng : ℝ) + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [C_eng.coe_nonneg]
        nlinarith only [hfrac, hlam]
      calc (C_eng : ℝ) * Lam * h' ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) * t₀
          = ((C_eng : ℝ) * Lam * t₀) * h' ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by ring
        _ < lam * h' ^ finrank ℝ (EuclideanSpace ℝ (Fin n)) := mul_lt_mul_of_pos_right h1 hpow
    intro z hz
    exact hC_eng S' v₀ lam.toNNReal Lam.toNNReal h' h' hS'_open hS'_bdd hv₀_conv hv₀_c hv₀_fr
      hv₀_lo hMA_lo hMA_hi_S' x₀ hx₀_S' hh'_pos.le (by simp [v₀, ut]) z hz t₀ ht₀_pos.le hlt
  have hdiam_S' : ∀ z ∈ S', ‖z - p₀‖ ≤ C_diam * Real.sqrt δ₀ := fun z hz ↦ by
    set z' := x₀ + t₀ • (x₀ - z)
    have hz'_cl : z' ∈ closure Ω := subset_closure (hS'_sub (hbal z hz))
    have hℓz'_nn : 0 ≤ ℓ z' := (hquad_ℓ z' hz'_cl).1
    have haff : ℓ z' = (1 + t₀) * ℓ x₀ - t₀ * ℓ z := by
      have hsub : z' - p₀ = (1 + t₀) • (x₀ - p₀) - t₀ • (z - p₀) := by
        simp only [z']; module
      change ⟪ν, z' - p₀⟫_ℝ = (1 + t₀) * ⟪ν, x₀ - p₀⟫_ℝ - t₀ * ⟪ν, z - p₀⟫_ℝ
      rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have hℓz_le : ℓ z ≤ C₄ * δ₀ := by
      have h1 : t₀ * ℓ z ≤ (1 + t₀) * ℓ x₀ := by linarith only [hℓz'_nn, haff]
      have h2 : ℓ z ≤ ((1 + t₀) / t₀) * ℓ x₀ := by
        have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht₀_pos.le)
        have hl : t₀⁻¹ * (t₀ * ℓ z) = ℓ z := by field_simp [ht₀_pos.ne']
        have hr : t₀⁻¹ * ((1 + t₀) * ℓ x₀) = ((1 + t₀) / t₀) * ℓ x₀ := by ring
        linarith only [hm, hl, hr]
      exact h2.trans (mul_le_mul_of_nonneg_left hℓx₀_le hC₄_pos.le)
    have hq := (hquad_ℓ z (subset_closure (hS'_sub hz))).2
    have hsq : ‖z - p₀‖ ^ 2 ≤ (2 * g_max * C₄ / c_ρ) * δ₀ := by
      have h1 : (c_ρ / 2) * ‖z - p₀‖ ^ 2 ≤ g_max * (C₄ * δ₀) :=
        hq.trans (mul_le_mul_of_nonneg_left hℓz_le hg_max.le)
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / c_ρ)
      have hl : (2 / c_ρ) * ((c_ρ / 2) * ‖z - p₀‖ ^ 2) = ‖z - p₀‖ ^ 2 := by
        field_simp [hc_ρ.ne']
      have hr : (2 / c_ρ) * (g_max * (C₄ * δ₀)) = (2 * g_max * C₄ / c_ρ) * δ₀ := by ring
      linarith only [hm, hl, hr]
    rw [← Real.sqrt_sq (norm_nonneg (z - p₀)),
      ← Real.sqrt_mul (by positivity : 0 ≤ 2 * g_max * C₄ / c_ρ)]
    exact Real.sqrt_le_sqrt hsq
  exact ⟨hδ₀_pos, hδ₀_le_D, hh₀_pos, hh₀_lo, hh₀_hi, hS'_cl, hball_ut,
    ⟨p₀, hp₀_fr, hp₀_dist.symm, hdiam_S'⟩⟩

end Helpers

section TwoPointEstimates

/-- **Near-pair interior Hölder bound (`‖y - x‖ < r_x`)**: normalizes `S_{3/4}` centered at `x`,
cancels `√h'` via `opNorm_le_of_ball_subset_section`, and applies
`linearizedMongeAmpere_interior_lq_holder` at sublevel `s = 1 / 2`. -/
private lemma interior_pair_near_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam : ℝ}
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤)
    {P : ℕ} {C_h c_ball C_diam D_Ω γ₀ C_b r₁ r₂ β_in C_in β_real : ℝ}
    (hCh : 0 < C_h) (hc_ball : 0 < c_ball) (hC_diam : 0 < C_diam)
    (hD_ge1 : 1 ≤ D_Ω) (hγ₀_pos : 0 < γ₀) (hCb_pos : 0 < C_b)
    (hr₁_pos : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hβin_pos : 0 < β_in) (hCin_pos : 0 < C_in)
    (hβ_pos : 0 < β_real) (hβ_le_in : β_real ≤ β_in)
    (hPβ_le_half : (P : ℝ) * β_real ≤ γ₀ / 2)
    (hPβ_le_σ : (P : ℝ) * β_real ≤ 1 - (n : ℝ) / (2 * q.toReal))
    {u v ψ f : EuclideanSpace ℝ (Fin n) → ℝ} {Mψ Kψ : ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u)
    (hdet : ∀ z ∈ Ω, lam ≤ mongeAmpereDet u z ∧ mongeAmpereDet u z ≤ Lam)
    (hMψ : 0 ≤ Mψ) (hKψ : 0 ≤ Kψ) (hf_mem : MemLp f q (volume.restrict Ω))
    (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hf_eq : ∀ z ∈ Ω, linearizedMongeAmpereDriftOp u 0 v z = f z)
    (hbdry : ∀ z ∈ closure Ω, ∀ p ∈ frontier Ω,
      |v z - ψ p| ≤ C_b * (Kψ + (eLpNorm f q (volume.restrict Ω)).toReal) * ‖z - p‖ ^ γ₀)
    (hnorm_sec : ∀ {y : EuclideanSpace ℝ (Fin n)} {h : ℝ},
      y ∈ Ω → 0 < h →
      let S := TauCeti.convexSection Ω u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h
      closure S ⊆ Ω →
      ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        A.toLinearMap.det = 1 ∧
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ mongeAmpereSectionMap y h A ⁻¹' S ∧
        mongeAmpereSectionMap y h A ⁻¹' S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
    (hint_hol : ∀ {S : Set (EuclideanSpace ℝ (Fin n))},
      IsOpen S → Convex ℝ S →
      ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S →
      S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ →
      ∀ {u' v' f' : EuclideanSpace ℝ (Fin n) → ℝ} {m M : ℝ},
        ContinuousOn u' (closure S) → ContDiffOn ℝ 2 u' S → ConvexOn ℝ S u' →
        u' 0 = 0 → (∀ z ∈ S, 0 ≤ u' z) → (∀ z ∈ S, u' z ≤ 1) →
        (∀ z ∈ frontier S, u' z = 1) →
        (∀ z ∈ S, lam ≤ mongeAmpereDet u' z ∧ mongeAmpereDet u' z ≤ Lam) →
        ContDiffOn ℝ 2 v' S → (∀ z ∈ S, m ≤ v' z ∧ v' z ≤ M) →
        (∀ z ∈ S, linearizedMongeAmpereDriftOp u' 0 v' z = f' z) →
        eLpNorm f' q (volume.restrict S) ≠ ⊤ →
        ∀ a ∈ S, u' a ≤ (1 / 2 : ℝ) → ∀ b ∈ S, u' b ≤ (1 / 2 : ℝ) →
          |v' a - v' b| ≤ C_in * ‖a - b‖ ^ β_in *
            ((M - m) + (eLpNorm f' q (volume.restrict S)).toReal))
    {x y p₀ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hp₀ : p₀ ∈ frontier Ω)
    (hδ_pos : 0 < infDist x (frontier Ω)) (hδ_le_D : infDist x (frontier Ω) ≤ D_Ω)
    {h₀ : ℝ} (hh₀_pos : 0 < h₀) (hh₀_hi : h₀ ≤ C_h * infDist x (frontier Ω))
    (hSh_cl : closure (TauCeti.convexSection Ω u x
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x)) ((3 / 4) * h₀)) ⊆ Ω)
    (hball_ut : ∀ z ∈ ball x (c_ball * infDist x (frontier Ω) ^ P),
      z ∈ Ω ∧ u z - (u x + ⟪∇ u x, z - x⟫_ℝ) < h₀ / 4)
    (hdiam_Sh : ∀ z ∈ TauCeti.convexSection Ω u x
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x)) ((3 / 4) * h₀),
      ‖z - p₀‖ ≤ C_diam * Real.sqrt (infDist x (frontier Ω)))
    (hy_near : ‖y - x‖ < c_ball * infDist x (frontier Ω) ^ P) :
    let σ : ℝ := 1 - (n : ℝ) / (2 * q.toReal)
    let η : ℝ := min (γ₀ / 2) σ
    let K₁ : ℝ := 2 * C_b * C_diam ^ γ₀ * D_Ω ^ (γ₀ / 2 - η) + C_h ^ σ * D_Ω ^ (σ - η)
    let C_near : ℝ :=
      C_in * r₂ ^ β_in * (D_Ω ^ (η - (P : ℝ) * β_real) / c_ball ^ β_real) * K₁
    let N : ℝ := Mψ + Kψ + (eLpNorm f q (volume.restrict Ω)).toReal
    |v x - v y| ≤ C_near * N * ‖x - y‖ ^ β_real := by
  have hD_pos : 0 < D_Ω := by linarith only [hD_ge1]
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr₁r₂
  set δ_x : ℝ := infDist x (frontier Ω)
  set r_x : ℝ := c_ball * δ_x ^ P
  have hrx_pos : 0 < r_x := by positivity
  set σ : ℝ := 1 - (n : ℝ) / (2 * q.toReal)
  have hq_real_pos : 0 < q.toReal := by
    have h1 : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this]
    have hlt : (n : ℝ) / 2 < q.toReal := by
      rw [← ENNReal.toReal_ofReal h1.le]
      exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hq_top).mpr hq
    linarith only [h1, hlt]
  have hσ_pos : 0 < σ := by
    have h1 : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this]
    have hlt : (n : ℝ) / 2 < q.toReal := by
      rw [← ENNReal.toReal_ofReal h1.le]
      exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hq_top).mpr hq
    have hdiv : (n : ℝ) / (2 * q.toReal) < 1 := by
      rw [div_lt_one (by positivity)]; linarith only [hlt]
    simp only [σ]; linarith only [hdiv]
  set η : ℝ := min (γ₀ / 2) σ
  have hη_le_half : η ≤ γ₀ / 2 := min_le_left _ _
  have hη_le_σ : η ≤ σ := min_le_right _ _
  have hPβ_le_η : (P : ℝ) * β_real ≤ η := le_min hPβ_le_half hPβ_le_σ
  set K₁ : ℝ := 2 * C_b * C_diam ^ γ₀ * D_Ω ^ (γ₀ / 2 - η) + C_h ^ σ * D_Ω ^ (σ - η)
  set C_near : ℝ :=
    C_in * r₂ ^ β_in * (D_Ω ^ (η - (P : ℝ) * β_real) / c_ball ^ β_real) * K₁
  set F_norm : ℝ := (eLpNorm f q (volume.restrict Ω)).toReal
  set N : ℝ := Mψ + Kψ + F_norm
  have hF_nn : 0 ≤ F_norm := ENNReal.toReal_nonneg
  have hN_nn : 0 ≤ N := by linarith only [hMψ, hKψ, hF_nn]
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hCnear_nn : 0 ≤ C_near := by positivity
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, abs_zero, norm_zero]
    rw [Real.zero_rpow hβ_pos.ne', mul_zero]
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  set h' : ℝ := (3 / 4) * h₀
  have hh'_pos : 0 < h' := by simp only [h']; linarith only [hh₀_pos]
  set S_h := TauCeti.convexSection Ω u x (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x)) h'
  have hSh_open : IsOpen S_h :=
    TauCeti.isOpen_convexSection hΩ.isOpen hu_cd.continuousOn
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x)).continuous_of_finiteDimensional
  have hSh_sub : S_h ⊆ Ω := TauCeti.convexSection_subset
  have hball_sub_Sh : ball x r_x ⊆ S_h := fun z hz ↦ by
    obtain ⟨hz_Ω, hut⟩ := hball_ut z hz
    refine TauCeti.mem_convexSection_iff.mpr ⟨hz_Ω, ?_⟩
    simp only [innerₗ_apply_apply, h']
    linarith only [hut, hh₀_pos]
  obtain ⟨A, hdetA, hball₁, hball₂⟩ := hnorm_sec hx hh'_pos hSh_cl
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := mongeAmpereSectionMap x h' A
  set S' : Set (EuclideanSpace ℝ (Fin n)) := T ⁻¹' S_h
  obtain ⟨eT, heT⟩ := sectionMap_homeomorph_gh x hh'_pos A
  have heT' : ⇑eT = T := heT
  have hT_cont : Continuous T := heT' ▸ eT.continuous
  have hT_cd : ContDiff ℝ ∞ T := by
    have heq : T = fun z ↦ x + Real.sqrt h' • A.symm z :=
      funext fun z ↦ mongeAmpereSectionMap_apply x h' A z
    rw [heq]
    exact contDiff_const.add ((A.symm.contDiff.of_le le_top).const_smul _)
  have hS'_open : IsOpen S' := hSh_open.preimage hT_cont
  have hS'_sub_pre : S' ⊆ T ⁻¹' Ω := preimage_mono hSh_sub
  have hS'_cl_eq : closure S' = T ⁻¹' closure S_h := by
    change closure (T ⁻¹' S_h) = T ⁻¹' closure S_h
    rw [← heT']; exact (eT.preimage_closure S_h).symm
  have hS'_fr_eq : frontier S' = T ⁻¹' frontier S_h := by
    change frontier (T ⁻¹' S_h) = T ⁻¹' frontier S_h
    rw [← heT']; exact (eT.preimage_frontier S_h).symm
  have hS'_cl_pre : closure S' ⊆ T ⁻¹' Ω := by
    rw [hS'_cl_eq]; exact preimage_mono hSh_cl
  have hS'_conv : Convex ℝ S' := by
    have heq := mongeAmpereSection_convexSection Ω u x hh'_pos A 1
    rw [one_mul] at heq
    rw [show S' = T ⁻¹' S_h from rfl, ← heq]
    exact TauCeti.convex_convexSection
      (mongeAmpereSectionPotential_props hΩ.isOpen hx hh'_pos A hu_cd hu_conv).2.2.2
  let u' := mongeAmpereSectionPotential u x h' A
  let v' : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ v (T z)
  let f' := mongeAmpereSectionRHS f x h' A
  obtain ⟨hu'0, -, -, hu'_conv_pre⟩ :=
    mongeAmpereSectionPotential_props hΩ.isOpen hx hh'_pos A hu_cd hu_conv
  have hu'_cd_pre : ContDiffOn ℝ 2 u' (T ⁻¹' Ω) := by
    have hlin : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) ↦
        Real.sqrt h' * ⟪∇ u x, A.symm z⟫_ℝ) :=
      contDiff_const.mul
        (((innerSL ℝ (∇ u x)).comp A.symm.toContinuousLinearMap).contDiff)
    have heq : u' = fun z ↦ h'⁻¹ * (u (T z) - u x - Real.sqrt h' * ⟪∇ u x, A.symm z⟫_ℝ) := by
      ext z; simp only [u', T, mongeAmpereSectionPotential_apply, real_inner_smul_right]
    rw [heq]
    exact contDiffOn_const.mul
      (((hu_cd.comp (hT_cd.contDiffOn.of_le (by simp)) (mapsTo_preimage _ _)).sub
        contDiffOn_const).sub hlin.contDiffOn)
  have hu'_cont : ContinuousOn u' (closure S') := hu'_cd_pre.continuousOn.mono hS'_cl_pre
  have hu'_cd : ContDiffOn ℝ 2 u' S' := hu'_cd_pre.mono hS'_sub_pre
  have hu'_conv : ConvexOn ℝ S' u' := hu'_conv_pre.subset hS'_sub_pre hS'_conv
  have hu'_nn : ∀ z ∈ S', 0 ≤ u' z := fun z hz ↦ by
    simp only [u', mongeAmpereSectionPotential_apply, real_inner_smul_right]
    have hsup := supporting_gradient_le hΩ.isOpen hu_cd hu_conv hx (T z) (hSh_sub hz)
    have hsub : T z - x = Real.sqrt h' • A.symm z := by
      simp only [T, mongeAmpereSectionMap_apply]; abel
    rw [hsub, real_inner_smul_right] at hsup
    exact mul_nonneg (inv_nonneg.mpr hh'_pos.le) (by linarith only [hsup])
  have hu'_le1 : ∀ z ∈ S', u' z ≤ 1 := fun z hz ↦ by
    simp only [u', mongeAmpereSectionPotential_apply, real_inner_smul_right]
    have hmem := (TauCeti.mem_convexSection_iff.mp hz).2
    have hsub : T z - x = Real.sqrt h' • A.symm z := by
      simp only [T, mongeAmpereSectionMap_apply]; abel
    simp only [innerₗ_apply_apply, hsub, real_inner_smul_right] at hmem
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hmem] :
        u (T z) - u x - Real.sqrt h' * ⟪∇ u x, A.symm z⟫_ℝ ≤ h') (inv_nonneg.mpr hh'_pos.le)
    rwa [inv_mul_cancel₀ hh'_pos.ne'] at hmul
  have hu'_fr : ∀ z ∈ frontier S', u' z = 1 := fun z hz ↦ by
    rw [hS'_fr_eq] at hz
    have hfr_eq := ((closure_and_frontier_convexSection hΩ.isOpen hΩ.convex hu_cd hu_conv hx
      hh'_pos hSh_cl).2 (T z)).mp hz
    simp only [u', mongeAmpereSectionPotential_apply, real_inner_smul_right]
    have hsub : T z - x = Real.sqrt h' • A.symm z := by
      simp only [T, mongeAmpereSectionMap_apply]; abel
    rw [hsub, real_inner_smul_right] at hfr_eq
    rw [show u (T z) - u x - Real.sqrt h' * ⟪∇ u x, A.symm z⟫_ℝ = h' by
      linarith only [hfr_eq.2], inv_mul_cancel₀ hh'_pos.ne']
  have hu'_det : ∀ z ∈ S', lam ≤ mongeAmpereDet u' z ∧ mongeAmpereDet u' z ≤ Lam := fun z hz ↦ by
    have hzΩ : T z ∈ Ω := hSh_sub hz
    have hid := (mongeAmpere_sectionPotential_identities (u := u) hh'_pos hdetA
      (hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hzΩ))).2.1
    rw [hid]; exact hdet (T z) hzΩ
  have hv'_cd : ContDiffOn ℝ 2 v' S' :=
    hv_cd.comp (hT_cd.contDiffOn.of_le (by simp)) ((mapsTo_preimage T Ω).mono_left hS'_sub_pre)
  have hv'_pde : ∀ z ∈ S', linearizedMongeAmpereDriftOp u' 0 v' z = f' z := fun z hz ↦ by
    have hzΩ : T z ∈ Ω := hSh_sub hz
    have hdrift0 : mongeAmpereSectionDrift (0 : EuclideanSpace ℝ (Fin n) → _) x h' A = 0 := by
      ext w; simp [mongeAmpereSectionDrift_apply]
    have hres := linearizedMongeAmpereDriftOp_sectionRescale (u := u) (v := v) 0 x hh'_pos
      hdetA 0 (hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hzΩ))
      (hv_cd.contDiffAt (hΩ.isOpen.mem_nhds hzΩ))
    rw [hdrift0, hf_eq (T z) hzΩ] at hres
    have heq_sol : mongeAmpereSectionSol v x h' A 0 = v' := by
      ext w; simp [mongeAmpereSectionSol_apply, v', T]
    simpa only [u', f', heq_sol, mongeAmpereSectionRHS_apply] using hres
  -- Oscillation bound on `S'` from boundary Hölder estimate at `p₀` and diameter `C_diam * √δ_x`.
  set M_osc : ℝ := C_b * (Kψ + F_norm) * C_diam ^ γ₀ * δ_x ^ (γ₀ / 2)
  have hv'_bd : ∀ z ∈ S', ψ p₀ - M_osc ≤ v' z ∧ v' z ≤ ψ p₀ + M_osc := fun z hz ↦ by
    have hbd := hbdry (T z) (subset_closure (hSh_sub hz)) p₀ hp₀
    have hdist : ‖T z - p₀‖ ≤ C_diam * Real.sqrt δ_x := hdiam_Sh (T z) hz
    have hpow : ‖T z - p₀‖ ^ γ₀ ≤ C_diam ^ γ₀ * δ_x ^ (γ₀ / 2) := by
      have hsq : (Real.sqrt δ_x) ^ γ₀ = δ_x ^ (γ₀ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ_pos.le]; congr 1; ring
      calc ‖T z - p₀‖ ^ γ₀ ≤ (C_diam * Real.sqrt δ_x) ^ γ₀ :=
            Real.rpow_le_rpow (norm_nonneg _) hdist hγ₀_pos.le
        _ = C_diam ^ γ₀ * (Real.sqrt δ_x) ^ γ₀ :=
            Real.mul_rpow hC_diam.le (Real.sqrt_nonneg _)
        _ = C_diam ^ γ₀ * δ_x ^ (γ₀ / 2) := by rw [hsq]
    have habs : |v' z - ψ p₀| ≤ M_osc := by
      calc |v' z - ψ p₀| ≤ C_b * (Kψ + F_norm) * ‖T z - p₀‖ ^ γ₀ := hbd
        _ ≤ C_b * (Kψ + F_norm) * (C_diam ^ γ₀ * δ_x ^ (γ₀ / 2)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = M_osc := by simp only [M_osc]; ring
    have h1 := abs_le.mp habs
    exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
  -- `L^q` scaling on `S'`.
  have hf'_scale := (mongeAmpereSectionRHS_memLp_and_eLpNorm_lq (f := f) x hh'_pos hdetA
    hSh_open.measurableSet hq1 hq_top).2
  have hf_ne_Ω : eLpNorm f q (volume.restrict Ω) ≠ ⊤ := hf_mem.eLpNorm_lt_top.ne
  have hf_le_Ω : eLpNorm f q (volume.restrict S_h) ≤ eLpNorm f q (volume.restrict Ω) :=
    eLpNorm_mono_measure f (Measure.restrict_mono hSh_sub le_rfl)
  have hf'_ne : eLpNorm f' q (volume.restrict S') ≠ ⊤ := by
    change eLpNorm (mongeAmpereSectionRHS f x h' A) q (volume.restrict (T ⁻¹' S_h)) ≠ ⊤
    rw [hf'_scale]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hf_ne_Ω hf_le_Ω)
  have hf'_toReal : (eLpNorm f' q (volume.restrict S')).toReal ≤ h' ^ σ * F_norm := by
    change (eLpNorm (mongeAmpereSectionRHS f x h' A) q (volume.restrict (T ⁻¹' S_h))).toReal ≤ _
    rw [hf'_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hh'_pos.le _)]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf_ne_Ω hf_le_Ω)
      (Real.rpow_nonneg hh'_pos.le _)
  -- Normalized coordinates `0` and `y' = (√h')⁻¹ • A (y - x)` with `T y' = y`, `u' y' ≤ 1 / 2`.
  have hs_pos : 0 < Real.sqrt h' := Real.sqrt_pos.mpr hh'_pos
  set y' : EuclideanSpace ℝ (Fin n) := (Real.sqrt h')⁻¹ • A (y - x)
  have hT0 : T 0 = x := by simp [T, mongeAmpereSectionMap_apply]
  have hTy' : T y' = y := by
    simp only [T, y', mongeAmpereSectionMap_apply, map_smul, smul_smul,
      mul_inv_cancel₀ hs_pos.ne', one_smul, ContinuousLinearEquiv.symm_apply_apply,
      add_sub_cancel]
  have h0_S' : 0 ∈ S' := by
    change T 0 ∈ S_h; rw [hT0]
    exact TauCeti.mem_convexSection_iff.mpr ⟨hx, by simp [hh'_pos]⟩
  have hy_ball : y ∈ ball x r_x := by simpa [mem_ball, dist_eq_norm] using hy_near
  have hy'_S' : y' ∈ S' := by
    change T y' ∈ S_h; rw [hTy']; exact hball_sub_Sh hy_ball
  have hu'0_le : u' 0 ≤ 1 / 2 := by rw [show u' 0 = 0 from hu'0]; norm_num
  have hu'y'_le : u' y' ≤ 1 / 2 := by
    have hut_y := (hball_ut y hy_ball).2
    have heq : u' y' = h'⁻¹ * (u y - (u x + ⟪∇ u x, y - x⟫_ℝ)) := by
      have hsub : Real.sqrt h' • A.symm y' = y - x := by
        have h1 : T y' - x = Real.sqrt h' • A.symm y' := by
          simp only [T, mongeAmpereSectionMap_apply]; abel
        rw [← h1, hTy']
      simp only [u', mongeAmpereSectionPotential_apply]
      have hTy'' : mongeAmpereSectionMap x h' A y' = y := hTy'
      rw [hTy'', hsub]; ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hut_y.le (inv_nonneg.mpr hh'_pos.le)
    have hcalc : h'⁻¹ * (h₀ / 4) = 1 / 3 := by
      simp only [h']; field_simp [hh₀_pos.ne']
    linarith only [hmul, hcalc]
  -- Operator norm bound cancels `√h'` cleanly: `‖y'‖ ≤ r₂ * (‖y - x‖ / r_x)`.
  have hA_op : ‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      r₂ * Real.sqrt h' / r_x :=
    opNorm_le_of_ball_subset_section hh'_pos hrx_pos hr₂_pos.le A hball_sub_Sh hball₂
  have hy'_norm : ‖0 - y'‖ ≤ r₂ * (‖y - x‖ / r_x) := by
    rw [zero_sub, norm_neg]
    calc ‖y'‖ = (Real.sqrt h')⁻¹ * ‖A (y - x)‖ := by
          simp only [y', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      _ ≤ (Real.sqrt h')⁻¹ *
            (‖(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left (A.toContinuousLinearMap.le_opNorm (y - x))
            (inv_nonneg.mpr hs_pos.le)
      _ ≤ (Real.sqrt h')⁻¹ * ((r₂ * Real.sqrt h' / r_x) * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hA_op (norm_nonneg _)) (inv_nonneg.mpr hs_pos.le)
      _ = r₂ * (‖y - x‖ / r_x) := by field_simp [hs_pos.ne', hrx_pos.ne']
  -- Apply interior `L^q` Hölder theorem at `0` and `y'`.
  have hmain := hint_hol hS'_open hS'_conv hball₁ hball₂ hu'_cont hu'_cd hu'_conv hu'0 hu'_nn
    hu'_le1 hu'_fr hu'_det hv'_cd hv'_bd hv'_pde hf'_ne 0 h0_S' hu'0_le y' hy'_S' hu'y'_le
  have hratio_pos : 0 < ‖y - x‖ / r_x := div_pos hnorm_pos hrx_pos
  have hratio_le1 : ‖y - x‖ / r_x ≤ 1 := (div_le_one hrx_pos).mpr hy_near.le
  have hpow_y' : ‖0 - y'‖ ^ β_in ≤ r₂ ^ β_in * (‖x - y‖ ^ β_real / r_x ^ β_real) := by
    calc ‖0 - y'‖ ^ β_in ≤ (r₂ * (‖y - x‖ / r_x)) ^ β_in :=
          Real.rpow_le_rpow (norm_nonneg _) hy'_norm hβin_pos.le
      _ = r₂ ^ β_in * (‖y - x‖ / r_x) ^ β_in :=
          Real.mul_rpow hr₂_pos.le hratio_pos.le
      _ ≤ r₂ ^ β_in * (‖y - x‖ / r_x) ^ β_real :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hβ_le_in) (by positivity)
      _ = r₂ ^ β_in * (‖x - y‖ ^ β_real / r_x ^ β_real) := by
          rw [Real.div_rpow (norm_nonneg _) hrx_pos.le, norm_sub_rev]
  have hosc_bd : (ψ p₀ + M_osc - (ψ p₀ - M_osc)) + (eLpNorm f' q (volume.restrict S')).toReal ≤
      K₁ * N * δ_x ^ η := by
    have hKFN : Kψ + F_norm ≤ N := by simp only [N]; linarith only [hMψ]
    have hFN : F_norm ≤ N := by simp only [N]; linarith only [hMψ, hKψ]
    have hδ_half : δ_x ^ (γ₀ / 2) ≤ D_Ω ^ (γ₀ / 2 - η) * δ_x ^ η := by
      rw [show δ_x ^ (γ₀ / 2) = δ_x ^ (γ₀ / 2 - η) * δ_x ^ η by
        rw [← Real.rpow_add hδ_pos, sub_add_cancel]]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hδ_pos.le hδ_le_D (sub_nonneg.mpr hη_le_half)) (by positivity)
    have hδ_σ : δ_x ^ σ ≤ D_Ω ^ (σ - η) * δ_x ^ η := by
      rw [show δ_x ^ σ = δ_x ^ (σ - η) * δ_x ^ η by
        rw [← Real.rpow_add hδ_pos, sub_add_cancel]]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hδ_pos.le hδ_le_D (sub_nonneg.mpr hη_le_σ)) (by positivity)
    have ht1 : 2 * M_osc ≤ 2 * C_b * C_diam ^ γ₀ * D_Ω ^ (γ₀ / 2 - η) * N * δ_x ^ η := by
      calc 2 * M_osc = 2 * C_b * C_diam ^ γ₀ * (Kψ + F_norm) * δ_x ^ (γ₀ / 2) := by
            simp only [M_osc]; ring
        _ ≤ 2 * C_b * C_diam ^ γ₀ * N * (D_Ω ^ (γ₀ / 2 - η) * δ_x ^ η) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hKFN (by positivity)) hδ_half
              (by positivity) (by positivity)
        _ = 2 * C_b * C_diam ^ γ₀ * D_Ω ^ (γ₀ / 2 - η) * N * δ_x ^ η := by ring
    have ht2 : h' ^ σ * F_norm ≤ C_h ^ σ * D_Ω ^ (σ - η) * N * δ_x ^ η := by
      have hh'_le : h' ≤ C_h * δ_x := (by simp only [h']; linarith only [hh₀_pos] : h' ≤ h₀).trans
        hh₀_hi
      have hpow_h' : h' ^ σ ≤ C_h ^ σ * δ_x ^ σ := by
        calc h' ^ σ ≤ (C_h * δ_x) ^ σ := Real.rpow_le_rpow hh'_pos.le hh'_le hσ_pos.le
          _ = C_h ^ σ * δ_x ^ σ := Real.mul_rpow hCh.le hδ_pos.le
      calc h' ^ σ * F_norm ≤ (C_h ^ σ * (D_Ω ^ (σ - η) * δ_x ^ η)) * N :=
            mul_le_mul (hpow_h'.trans (mul_le_mul_of_nonneg_left hδ_σ (by positivity))) hFN
              hF_nn (by positivity)
        _ = C_h ^ σ * D_Ω ^ (σ - η) * N * δ_x ^ η := by ring
    have heq_mm : ψ p₀ + M_osc - (ψ p₀ - M_osc) = 2 * M_osc := by ring
    have heq_sum : K₁ * N * δ_x ^ η =
        2 * C_b * C_diam ^ γ₀ * D_Ω ^ (γ₀ / 2 - η) * N * δ_x ^ η +
        C_h ^ σ * D_Ω ^ (σ - η) * N * δ_x ^ η := by simp only [K₁]; ring
    linarith only [heq_mm, ht1, ht2, hf'_toReal, heq_sum]
  have hδ_cancel : δ_x ^ η / r_x ^ β_real ≤ D_Ω ^ (η - (P : ℝ) * β_real) / c_ball ^ β_real := by
    have hrx_pow : r_x ^ β_real = c_ball ^ β_real * δ_x ^ ((P : ℝ) * β_real) := by
      simp only [r_x]
      rw [Real.mul_rpow hc_ball.le (pow_nonneg hδ_pos.le P), ← Real.rpow_natCast δ_x P,
        ← Real.rpow_mul hδ_pos.le]
    have hδ_split : δ_x ^ η = δ_x ^ (η - (P : ℝ) * β_real) * δ_x ^ ((P : ℝ) * β_real) := by
      rw [← Real.rpow_add hδ_pos, sub_add_cancel]
    rw [hrx_pow, hδ_split,
      show δ_x ^ (η - (P : ℝ) * β_real) * δ_x ^ ((P : ℝ) * β_real) /
          (c_ball ^ β_real * δ_x ^ ((P : ℝ) * β_real)) =
          δ_x ^ (η - (P : ℝ) * β_real) / c_ball ^ β_real by
        field_simp [(Real.rpow_pos_of_pos hδ_pos _).ne', (Real.rpow_pos_of_pos hc_ball _).ne']]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hδ_pos.le hδ_le_D (sub_nonneg.mpr hPβ_le_η)) (by positivity)
  have hvx : v' 0 = v x := by simp only [v', hT0]
  have hvy : v' y' = v y := by simp only [v', hTy']
  rw [hvx, hvy] at hmain
  have hcomb : C_in * (r₂ ^ β_in * (‖x - y‖ ^ β_real / r_x ^ β_real)) * (K₁ * N * δ_x ^ η) =
      C_in * r₂ ^ β_in * (δ_x ^ η / r_x ^ β_real) * K₁ * N * ‖x - y‖ ^ β_real := by ring
  calc |v x - v y|
      ≤ C_in * ‖0 - y'‖ ^ β_in *
          ((ψ p₀ + M_osc - (ψ p₀ - M_osc)) + (eLpNorm f' q (volume.restrict S')).toReal) := hmain
    _ ≤ C_in * (r₂ ^ β_in * (‖x - y‖ ^ β_real / r_x ^ β_real)) * (K₁ * N * δ_x ^ η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_y' hCin_pos.le) hosc_bd
          (add_nonneg (by
            have hMosc_nn : 0 ≤ M_osc := by positivity
            linarith only [hMosc_nn]) ENNReal.toReal_nonneg) (by positivity)
    _ = C_in * r₂ ^ β_in * (δ_x ^ η / r_x ^ β_real) * K₁ * N * ‖x - y‖ ^ β_real := hcomb
    _ ≤ C_near * N * ‖x - y‖ ^ β_real := by
        simp only [C_near]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hδ_cancel (by positivity)) hK₁_nn) hN_nn) (by positivity)

/-- **Far-pair interior Hölder bound (`r_x ≤ ‖y - x‖`)**: bridges `x` and `y` (`δ_y ≤ δ_x`) to
nearest frontier points `p_x, p_y ∈ frontier Ω` via the boundary Hölder estimate and the `C^{0,α}`
regularity of `ψ`. -/
private lemma interior_pair_far_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hfr_ne : (frontier Ω).Nonempty)
    {P : ℕ} {α : ℝ≥0} {c_ball D_Ω γ₀ C_b β_real : ℝ}
    (hP1 : 1 ≤ P) (hα : 0 < α) (hc_ball : 0 < c_ball) (hD_ge1 : 1 ≤ D_Ω)
    (hγ₀_pos : 0 < γ₀) (hCb_pos : 0 < C_b)
    (hβ_le_γP : β_real ≤ γ₀ / (P : ℝ))
    (hβ_le_αP : β_real ≤ (α : ℝ) / (P : ℝ))
    {v ψ f : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ≥0∞} {Mψ Kψ : ℝ}
    (hMψ : 0 ≤ Mψ) (hKψ : 0 ≤ Kψ)
    (hψ_hol : HolderOnWith Kψ.toNNReal α ψ (frontier Ω))
    (hbdry : ∀ z ∈ closure Ω, ∀ p ∈ frontier Ω,
      |v z - ψ p| ≤ C_b * (Kψ + (eLpNorm f q (volume.restrict Ω)).toReal) * ‖z - p‖ ^ γ₀)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hδx_pos : 0 < infDist x (frontier Ω))
    (hδy_le_x : infDist y (frontier Ω) ≤ infDist x (frontier Ω))
    (hxy_le_D : ‖x - y‖ ≤ D_Ω)
    (hy_far : c_ball * infDist x (frontier Ω) ^ P ≤ ‖y - x‖) :
    let K_p : ℝ := D_Ω ^ (1 - 1 / (P : ℝ)) + 2 * c_ball⁻¹ ^ (1 / (P : ℝ))
    let C_far : ℝ :=
      2 * C_b * c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) +
        K_p ^ (α : ℝ) * D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real)
    let N : ℝ := Mψ + Kψ + (eLpNorm f q (volume.restrict Ω)).toReal
    |v x - v y| ≤ C_far * N * ‖x - y‖ ^ β_real := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hinvP_pos : 0 < 1 / (P : ℝ) := by positivity
  have hinvP_le1 : 1 / (P : ℝ) ≤ 1 := by rw [div_le_one hP_pos]; exact hP_ge1
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα
  set δ_x : ℝ := infDist x (frontier Ω)
  set δ_y : ℝ := infDist y (frontier Ω)
  set F_norm : ℝ := (eLpNorm f q (volume.restrict Ω)).toReal
  set N : ℝ := Mψ + Kψ + F_norm
  have hF_nn : 0 ≤ F_norm := ENNReal.toReal_nonneg
  have hKFN : Kψ + F_norm ≤ N := by simp only [N]; linarith only [hMψ]
  have hKN : Kψ ≤ N := by simp only [N]; linarith only [hMψ, hF_nn]
  have hxy_pos : 0 < ‖x - y‖ := by
    rw [norm_sub_rev]
    exact lt_of_lt_of_le (mul_pos hc_ball (pow_pos hδx_pos P)) hy_far
  have hfar' : c_ball * δ_x ^ P ≤ ‖x - y‖ := by rwa [norm_sub_rev] at hy_far
  have hδ_pow : δ_x ^ P ≤ c_ball⁻¹ * ‖x - y‖ := by
    have h1 := mul_le_mul_of_nonneg_left hfar' (inv_nonneg.mpr hc_ball.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_ball.ne', one_mul] at h1
  have hδ_le : δ_x ≤ c_ball⁻¹ ^ (1 / (P : ℝ)) * ‖x - y‖ ^ (1 / (P : ℝ)) := by
    have h1 : (δ_x ^ (P : ℝ)) ^ (1 / (P : ℝ)) = δ_x := by
      rw [← Real.rpow_mul hδx_pos.le, show (P : ℝ) * (1 / (P : ℝ)) = 1 by
        field_simp [hP_pos.ne'], Real.rpow_one]
    rw [← h1]
    calc (δ_x ^ (P : ℝ)) ^ (1 / (P : ℝ))
        = (δ_x ^ P) ^ (1 / (P : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ (c_ball⁻¹ * ‖x - y‖) ^ (1 / (P : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hδx_pos.le P) hδ_pow hinvP_pos.le
      _ = c_ball⁻¹ ^ (1 / (P : ℝ)) * ‖x - y‖ ^ (1 / (P : ℝ)) :=
          Real.mul_rpow (by positivity) hxy_pos.le
  obtain ⟨px, hpx_fr, hpx_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
  obtain ⟨py, hpy_fr, hpy_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne y
  have hnorm_xpx : ‖x - px‖ = δ_x := by rw [← dist_eq_norm, ← hpx_dist]
  have hnorm_ypy : ‖y - py‖ = δ_y := by rw [← dist_eq_norm, ← hpy_dist]
  have hδy_nn : 0 ≤ δ_y := infDist_nonneg
  have hδ_pow_γ : δ_x ^ γ₀ ≤
      c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real := by
    have h1 : (c_ball⁻¹ ^ (1 / (P : ℝ)) * ‖x - y‖ ^ (1 / (P : ℝ))) ^ γ₀ =
        c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * ‖x - y‖ ^ (γ₀ / (P : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hxy_pos.le,
        show (1 / (P : ℝ)) * γ₀ = γ₀ / (P : ℝ) by ring]
    have h2 : ‖x - y‖ ^ (γ₀ / (P : ℝ)) ≤ D_Ω ^ (γ₀ / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real := by
      rw [show ‖x - y‖ ^ (γ₀ / (P : ℝ)) =
          ‖x - y‖ ^ (γ₀ / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real by
        rw [← Real.rpow_add hxy_pos, sub_add_cancel]]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hxy_pos.le hxy_le_D (sub_nonneg.mpr hβ_le_γP)) (by positivity)
    calc δ_x ^ γ₀ ≤ (c_ball⁻¹ ^ (1 / (P : ℝ)) * ‖x - y‖ ^ (1 / (P : ℝ))) ^ γ₀ :=
          Real.rpow_le_rpow hδx_pos.le hδ_le hγ₀_pos.le
      _ = c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * ‖x - y‖ ^ (γ₀ / (P : ℝ)) := h1
      _ ≤ c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * (D_Ω ^ (γ₀ / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real := by ring
  have hvx : |v x - ψ px| ≤
      C_b * c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) * N * ‖x - y‖ ^ β_real := by
    have h1 := hbdry x (subset_closure hx) px hpx_fr
    rw [hnorm_xpx] at h1
    calc |v x - ψ px| ≤ C_b * (Kψ + F_norm) * δ_x ^ γ₀ := h1
      _ ≤ C_b * N *
            (c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKFN hCb_pos.le) hδ_pow_γ (by positivity)
            (mul_nonneg hCb_pos.le (by linarith only [hMψ, hKψ, hF_nn]))
      _ = C_b * c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) *
            N * ‖x - y‖ ^ β_real := by ring
  have hvy : |v y - ψ py| ≤
      C_b * c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) * N * ‖x - y‖ ^ β_real := by
    have h1 := hbdry y (subset_closure hy) py hpy_fr
    rw [hnorm_ypy] at h1
    have hδy_pow : δ_y ^ γ₀ ≤ δ_x ^ γ₀ :=
      Real.rpow_le_rpow hδy_nn hδy_le_x hγ₀_pos.le
    calc |v y - ψ py| ≤ C_b * (Kψ + F_norm) * δ_y ^ γ₀ := h1
      _ ≤ C_b * N *
            (c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKFN hCb_pos.le) (hδy_pow.trans hδ_pow_γ)
            (by positivity)
            (mul_nonneg hCb_pos.le (by linarith only [hMψ, hKψ, hF_nn]))
      _ = C_b * c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) *
            N * ‖x - y‖ ^ β_real := by ring
  set K_p : ℝ := D_Ω ^ (1 - 1 / (P : ℝ)) + 2 * c_ball⁻¹ ^ (1 / (P : ℝ))
  have hKp_nn : 0 ≤ K_p := by positivity
  have hpxpy_norm : ‖px - py‖ ≤ K_p * ‖x - y‖ ^ (1 / (P : ℝ)) := by
    have htri : ‖px - py‖ ≤ ‖x - px‖ + ‖x - y‖ + ‖y - py‖ := by
      have heq : px - py = -(x - px) + (x - y) + (y - py) := by abel
      rw [heq]
      calc ‖-(x - px) + (x - y) + (y - py)‖
          ≤ ‖-(x - px) + (x - y)‖ + ‖y - py‖ := norm_add_le _ _
        _ ≤ (‖-(x - px)‖ + ‖x - y‖) + ‖y - py‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖x - px‖ + ‖x - y‖ + ‖y - py‖ := by rw [norm_neg]
    have hxy_pow : ‖x - y‖ ≤ D_Ω ^ (1 - 1 / (P : ℝ)) * ‖x - y‖ ^ (1 / (P : ℝ)) := by
      calc ‖x - y‖ = ‖x - y‖ ^ (1 - 1 / (P : ℝ)) * ‖x - y‖ ^ (1 / (P : ℝ)) := by
            rw [← Real.rpow_add hxy_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ D_Ω ^ (1 - 1 / (P : ℝ)) * ‖x - y‖ ^ (1 / (P : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hxy_pos.le hxy_le_D (sub_nonneg.mpr hinvP_le1)) (by positivity)
    rw [hnorm_xpx, hnorm_ypy] at htri
    calc ‖px - py‖ ≤ ‖x - y‖ + 2 * δ_x := by linarith only [htri, hδy_le_x]
      _ ≤ D_Ω ^ (1 - 1 / (P : ℝ)) * ‖x - y‖ ^ (1 / (P : ℝ)) +
            2 * (c_ball⁻¹ ^ (1 / (P : ℝ)) * ‖x - y‖ ^ (1 / (P : ℝ))) :=
          add_le_add hxy_pow (mul_le_mul_of_nonneg_left hδ_le (by norm_num))
      _ = K_p * ‖x - y‖ ^ (1 / (P : ℝ)) := by simp only [K_p]; ring
  have hψ_diff : |ψ px - ψ py| ≤
      K_p ^ (α : ℝ) * D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real) * N * ‖x - y‖ ^ β_real := by
    have hhol : |ψ px - ψ py| ≤ Kψ * ‖px - py‖ ^ (α : ℝ) := by
      have h1 := hψ_hol px hpx_fr py hpy_fr
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal Kψ hKψ,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) α.coe_nonneg,
        ← ENNReal.ofReal_mul hKψ] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hpow_α : ‖px - py‖ ^ (α : ℝ) ≤
        K_p ^ (α : ℝ) * D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real := by
      have h1 : (K_p * ‖x - y‖ ^ (1 / (P : ℝ))) ^ (α : ℝ) =
          K_p ^ (α : ℝ) * ‖x - y‖ ^ ((α : ℝ) / (P : ℝ)) := by
        rw [Real.mul_rpow hKp_nn (by positivity), ← Real.rpow_mul hxy_pos.le,
          show (1 / (P : ℝ)) * (α : ℝ) = (α : ℝ) / (P : ℝ) by ring]
      have h2 : ‖x - y‖ ^ ((α : ℝ) / (P : ℝ)) ≤
          D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real := by
        rw [show ‖x - y‖ ^ ((α : ℝ) / (P : ℝ)) =
            ‖x - y‖ ^ ((α : ℝ) / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real by
          rw [← Real.rpow_add hxy_pos, sub_add_cancel]]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hxy_pos.le hxy_le_D (sub_nonneg.mpr hβ_le_αP)) (by positivity)
      calc ‖px - py‖ ^ (α : ℝ) ≤ (K_p * ‖x - y‖ ^ (1 / (P : ℝ))) ^ (α : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hpxpy_norm hα_pos.le
        _ = K_p ^ (α : ℝ) * ‖x - y‖ ^ ((α : ℝ) / (P : ℝ)) := h1
        _ ≤ K_p ^ (α : ℝ) * (D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = K_p ^ (α : ℝ) * D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real := by ring
    calc |ψ px - ψ py| ≤ Kψ * ‖px - py‖ ^ (α : ℝ) := hhol
      _ ≤ N * (K_p ^ (α : ℝ) * D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real) * ‖x - y‖ ^ β_real) :=
          mul_le_mul hKN hpow_α (by positivity) (by linarith only [hMψ, hKψ, hF_nn])
      _ = K_p ^ (α : ℝ) * D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real) * N * ‖x - y‖ ^ β_real := by ring
  have htri_v : |v x - v y| ≤ |v x - ψ px| + |ψ px - ψ py| + |v y - ψ py| := by
    have heq : v x - v y = (v x - ψ px) + (ψ px - ψ py) + (ψ py - v y) := by ring
    rw [heq]
    have h1 := (abs_add_le ((v x - ψ px) + (ψ px - ψ py)) (ψ py - v y)).trans
      (add_le_add (abs_add_le (v x - ψ px) (ψ px - ψ py)) le_rfl)
    rwa [abs_sub_comm (ψ py) (v y)] at h1
  have hsum : (2 * C_b * c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) +
      K_p ^ (α : ℝ) * D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real)) * N * ‖x - y‖ ^ β_real =
      (C_b * c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) * N * ‖x - y‖ ^ β_real) +
      (K_p ^ (α : ℝ) * D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real) * N * ‖x - y‖ ^ β_real) +
      (C_b * c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) * N * ‖x - y‖ ^ β_real) :=
    by ring
  linarith only [htri_v, hvx, hvy, hψ_diff, hsum]

end TwoPointEstimates

section MainTheorem

/-- **Pure-proof under standard Lean axioms of
`TauCeti.PDE.leNguyen_linearizedMongeAmpere_global_holder`**:
global `C^{0, β}(closure Ω)` regularity for driftless linearized Monge–Ampère equations
`L_{u, 0} v = f` (`f ∈ L^q(Ω)`, `q > n / 2`, `1 ≤ q < ∞`) on a bounded uniformly convex `C³`
domain `Ω ⊆ EuclideanSpace ℝ (Fin n)`. -/
theorem leNguyen_linearizedMongeAmpere_global_holder_proof
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsUniformlyConvexDomainOfClass 3 Ω)
    {lam Lam Mφ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hMφ : 0 ≤ Mφ)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    ∃ (β : ℝ≥0) (C : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ {u φ_u v ψ f : EuclideanSpace ℝ (Fin n) → ℝ} {Mψ Kψ : ℝ},
        ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω → ConvexOn ℝ Ω u →
        (∀ x ∈ Ω, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam) →
        ContinuousOn φ_u (closure Ω) → ContDiffOn ℝ 3 φ_u Ω →
        (∀ m ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ m φ_u x‖ ≤ Mφ) →
        Set.EqOn u φ_u (frontier Ω) →
        0 ≤ Mψ → 0 ≤ Kψ →
        (∀ z ∈ frontier Ω, |ψ z| ≤ Mψ) →
        HolderOnWith Kψ.toNNReal α ψ (frontier Ω) →
        MemLp f q (volume.restrict Ω) →
        ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
        Set.EqOn v ψ (frontier Ω) →
        (∀ x ∈ Ω, linearizedMongeAmpereDriftOp u 0 v x = f x) →
        let N := Mψ + Kψ + (eLpNorm f q (volume.restrict Ω)).toReal
        (∀ x ∈ closure Ω, |v x| ≤ C * N) ∧ HolderOnWith (C * N).toNNReal β v (closure Ω) := by
  match n with
  | 0 =>
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    have huniv : Ω = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      have heq : x = x₀ := by ext i; exact Fin.elim0 i
      exact heq ▸ hx₀
    obtain ⟨p, hp⟩ := (frontier_nonempty_and_infDist_of_uniformlyConvex hΩ).1
    rw [huniv, frontier_univ] at hp
    exact hp.elim
  | 1 =>
    obtain ⟨β, C, hβ0, hβ1, hC0, h1⟩ := leNguyen_linearizedMongeAmpere_global_holder_oneDim hΩ hq1
    exact ⟨β, C, hβ0, hβ1, hC0,
      fun _ _ _ _ _ _ _ _ hMψ hKψ hψ_bd _ hf_mem hv_c hv_cd hv_fr hf_eq ↦
        h1 hMψ hKψ hψ_bd hf_mem hv_c hv_cd hv_fr hf_eq⟩
  | n + 2 =>
    have hn : 2 ≤ n + 2 := by omega
    have hfr_ne : (frontier Ω).Nonempty := (frontier_nonempty_and_infDist_of_uniformlyConvex hΩ).1
    obtain ⟨P, c_h, C_h, c_ball, C_diam, D_Ω, hP1, _, hCh, hc_ball, hC_diam, hD_ge1, hdiam_cl,
      hsec_geom⟩ := section_inscribed_ball_and_diameter hn hΩ hlam hlamLam hMφ
    obtain ⟨γ₀, C_sup, C_b, hγ₀_pos, _, hCsup_pos, hCb_pos, hglob⟩ :=
      linearizedMongeAmpere_global_sup_and_boundary_holder hn hΩ hlam hlamLam hα hα1 hq hq_top
    obtain ⟨r₁, r₂, hr₁_pos, hr₁r₂, hnorm⟩ :=
      mongeAmpere_interior_section_normalize (by omega : 0 < n + 2) hlam hlamLam
    obtain ⟨β_in, C_in, hβin_pos, _, hCin_pos, hint⟩ :=
      linearizedMongeAmpere_interior_lq_holder hn hr₁_pos hr₁r₂ hlam hlamLam
        (s := 1 / 2) (by norm_num) (by norm_num) hq hq_top
    have hq_real_pos : 0 < q.toReal := by
      have h1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) / 2 := by positivity
      have hlt : ((n + 2 : ℕ) : ℝ) / 2 < q.toReal := by
        rw [← ENNReal.toReal_ofReal h1.le]
        exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hq_top).mpr hq
      linarith only [h1, hlt]
    set σ : ℝ := 1 - ((n + 2 : ℕ) : ℝ) / (2 * q.toReal)
    have hσ_pos : 0 < σ := by
      have h1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) / 2 := by positivity
      have hlt : ((n + 2 : ℕ) : ℝ) / 2 < q.toReal := by
        rw [← ENNReal.toReal_ofReal h1.le]
        exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hq_top).mpr hq
      have hdiv : ((n + 2 : ℕ) : ℝ) / (2 * q.toReal) < 1 := by
        rw [div_lt_one (by positivity)]; linarith only [hlt]
      simp only [σ]; linarith only [hdiv]
    set η : ℝ := min (γ₀ / 2) σ
    have hη_pos : 0 < η := lt_min (half_pos hγ₀_pos) hσ_pos
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
    have hα_pos : (0 : ℝ) < (α : ℝ) := hα
    set β_real : ℝ :=
      min (min β_in (η / (P : ℝ))) (min (γ₀ / (P : ℝ)) (min ((α : ℝ) / (P : ℝ)) (1 / 2)))
    have hβ_pos : 0 < β_real :=
      lt_min (lt_min hβin_pos (by positivity))
        (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
    have hβ_le_half : β_real ≤ 1 / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hβ_lt1 : β_real < 1 := by linarith only [hβ_le_half]
    have hβ_le_in : β_real ≤ β_in := (min_le_left _ _).trans (min_le_left _ _)
    have hβ_le_ηP : β_real ≤ η / (P : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
    have hPβ_le_η : (P : ℝ) * β_real ≤ η := by
      have h := mul_le_mul_of_nonneg_left hβ_le_ηP hP_pos.le
      rwa [show (P : ℝ) * (η / (P : ℝ)) = η by field_simp [hP_pos.ne']] at h
    have hPβ_le_half : (P : ℝ) * β_real ≤ γ₀ / 2 := hPβ_le_η.trans (min_le_left _ _)
    have hPβ_le_σ : (P : ℝ) * β_real ≤ σ := hPβ_le_η.trans (min_le_right _ _)
    have hβ_le_γP : β_real ≤ γ₀ / (P : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    have hβ_le_αP : β_real ≤ (α : ℝ) / (P : ℝ) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    let β : ℝ≥0 := ⟨β_real, hβ_pos.le⟩
    have hβ_nn_pos : 0 < β := hβ_pos
    have hβ_nn_lt1 : β < 1 := hβ_lt1
    have hD_pos : 0 < D_Ω := by linarith only [hD_ge1]
    have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr₁r₂
    set K₁ : ℝ := 2 * C_b * C_diam ^ γ₀ * D_Ω ^ (γ₀ / 2 - η) + C_h ^ σ * D_Ω ^ (σ - η)
    set C_near : ℝ :=
      C_in * r₂ ^ β_in * (D_Ω ^ (η - (P : ℝ) * β_real) / c_ball ^ β_real) * K₁
    set K_p : ℝ := D_Ω ^ (1 - 1 / (P : ℝ)) + 2 * c_ball⁻¹ ^ (1 / (P : ℝ))
    set C_far : ℝ :=
      2 * C_b * c_ball⁻¹ ^ (γ₀ / (P : ℝ)) * D_Ω ^ (γ₀ / (P : ℝ) - β_real) +
        K_p ^ (α : ℝ) * D_Ω ^ ((α : ℝ) / (P : ℝ) - β_real)
    set C : ℝ := max (max 1 C_sup) (max C_near C_far)
    have hC_pos : 0 < C :=
      lt_of_lt_of_le zero_lt_one ((le_max_left 1 C_sup).trans (le_max_left _ _))
    refine ⟨β, C, hβ_nn_pos, hβ_nn_lt1, hC_pos, ?_⟩
    intro u φ_u v ψ f Mψ Kψ hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_bd hbdry_u
      hMψ hKψ hψ_bd hψ_hol hf_mem hv_c hv_cd hv_fr hf_eq
    set F_norm : ℝ := (eLpNorm f q (volume.restrict Ω)).toReal
    set N : ℝ := Mψ + Kψ + F_norm
    have hF_nn : 0 ≤ F_norm := ENNReal.toReal_nonneg
    have hN_nn : 0 ≤ N := by linarith only [hMψ, hKψ, hF_nn]
    obtain ⟨hsup_cl, hbdry_cl⟩ := hglob hu_c hu_cd hu_conv hdet hMψ hKψ hψ_bd hψ_hol hf_mem
      hv_c hv_cd hv_fr hf_eq
    have hsup_final : ∀ x ∈ closure Ω, |v x| ≤ C * N := fun x hx ↦ by
      have h1 := hsup_cl x hx
      have hC1 : 1 ≤ C := (le_max_left 1 C_sup).trans (le_max_left _ _)
      have hC2 : C_sup ≤ C := (le_max_right 1 C_sup).trans (le_max_left _ _)
      calc |v x| ≤ Mψ + C_sup * F_norm := h1
        _ ≤ C * Mψ + C * F_norm :=
            add_le_add (le_mul_of_one_le_left hMψ hC1) (mul_le_mul_of_nonneg_right hC2 hF_nn)
        _ ≤ C * Mψ + C * Kψ + C * F_norm := by
            have h0 : 0 ≤ C * Kψ := mul_nonneg hC_pos.le hKψ
            linarith only [h0]
        _ = C * N := by simp only [N]; ring
    have hpair_ordered : ∀ x ∈ Ω, ∀ y ∈ Ω,
        infDist y (frontier Ω) ≤ infDist x (frontier Ω) →
        |v x - v y| ≤ C * N * ‖x - y‖ ^ β_real := fun x hx y hy hδ_ord ↦ by
      obtain ⟨hδ_pos, hδ_le_D, hh₀_pos, -, hh₀_hi, hSh_cl, hball_ut, p₀, hp₀_fr, -, hdiam_Sh⟩ :=
        hsec_geom hu_c hu_cd hu_conv hdet hφ_c hφ_cd hφ_bd hbdry_u x hx
      by_cases hnear : ‖y - x‖ < c_ball * infDist x (frontier Ω) ^ P
      · have h1 := interior_pair_near_bound hn hΩ hq1 hq hq_top hCh hc_ball
          hC_diam hD_ge1 hγ₀_pos hCb_pos hr₁_pos hr₁r₂ hβin_pos hCin_pos hβ_pos hβ_le_in
          hPβ_le_half hPβ_le_σ hu_cd hu_conv hdet hMψ hKψ hf_mem hv_cd hf_eq hbdry_cl
          (fun {z} {h} hz hh hcl ↦ hnorm hΩ.isOpen hΩ.isBounded hΩ.convex hu_cd hu_conv hdet
            hz hh hcl)
          (fun {S} hSo hSc hb₁ hb₂ {u' v' f'} {m M} hu'_c hu'_cd hu'_cv hu'0 hu'_nn hu'_le1 hu'_fr
            hu'_det hv'_cd hv'_bd hf'_eq hf'_ne a ha hua b hb hub ↦
            hint hSo hSc hb₁ hb₂ hu'_c hu'_cd hu'_cv hu'0 hu'_nn hu'_le1 hu'_fr hu'_det
              hv'_cd hv'_bd hf'_eq hf'_ne a ha hua b hb hub)
          hx hp₀_fr hδ_pos hδ_le_D hh₀_pos hh₀_hi hSh_cl hball_ut hdiam_Sh hnear
        have hC_ge : C_near ≤ C := (le_max_left C_near C_far).trans (le_max_right _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge hN_nn) (by positivity))
      · have hfar : c_ball * infDist x (frontier Ω) ^ P ≤ ‖y - x‖ := not_lt.mp hnear
        have h1 := interior_pair_far_bound hfr_ne hP1 hα hc_ball hD_ge1 hγ₀_pos hCb_pos
          hβ_le_γP hβ_le_αP hMψ hKψ hψ_hol hbdry_cl hx hy hδ_pos hδ_ord
          (hdiam_cl x (subset_closure hx) y (subset_closure hy)) hfar
        have hC_ge : C_far ≤ C := (le_max_right C_near C_far).trans (le_max_right _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge hN_nn) (by positivity))
    have hpair_Ω : ∀ x ∈ Ω, ∀ y ∈ Ω, |v x - v y| ≤ C * N * ‖x - y‖ ^ β_real := fun x hx y hy ↦ by
      rcases le_total (infDist y (frontier Ω)) (infDist x (frontier Ω)) with hle | hle
      · exact hpair_ordered x hx y hy hle
      · rw [abs_sub_comm, norm_sub_rev]
        exact hpair_ordered y hy x hx hle
    have hpair_cl : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |v x - v y| ≤ C * N * ‖x - y‖ ^ β_real := fun x hx y hy ↦ by
      obtain ⟨sx, hsx_mem, hsx_lim⟩ := mem_closure_iff_seq_limit.mp hx
      obtain ⟨sy, hsy_mem, hsy_lim⟩ := mem_closure_iff_seq_limit.mp hy
      have hvx_lim : Tendsto (fun k ↦ v (sx k)) atTop (𝓝 (v x)) :=
        (hv_c x hx).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx_lim
            (Eventually.of_forall fun k ↦ subset_closure (hsx_mem k)))
      have hvy_lim : Tendsto (fun k ↦ v (sy k)) atTop (𝓝 (v y)) :=
        (hv_c y hy).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy_lim
            (Eventually.of_forall fun k ↦ subset_closure (hsy_mem k)))
      have hl_lim : Tendsto (fun k ↦ |v (sx k) - v (sy k)|) atTop (𝓝 |v x - v y|) :=
        (hvx_lim.sub hvy_lim).abs
      have hr_lim : Tendsto (fun k ↦ C * N * ‖sx k - sy k‖ ^ β_real) atTop
          (𝓝 (C * N * ‖x - y‖ ^ β_real)) :=
        ((Real.continuous_rpow_const hβ_pos.le).continuousAt.tendsto.comp
          (hsx_lim.sub hsy_lim).norm).const_mul (C * N)
      exact le_of_tendsto_of_tendsto hl_lim hr_lim
        (Eventually.of_forall fun k ↦ hpair_Ω (sx k) (hsx_mem k) (sy k) (hsy_mem k))
    refine ⟨hsup_final, fun x hx y hy ↦ ?_⟩
    have hCN_nn : 0 ≤ C * N := mul_nonneg hC_pos.le hN_nn
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal (C * N) hCN_nn,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg,
      ← ENNReal.ofReal_mul hCN_nn]
    exact ENNReal.ofReal_le_ofReal (hpair_cl x hx y hy)

end MainTheorem

end TauCeti.PDE
