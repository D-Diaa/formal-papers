module

public import PaperLib.Geometry.StrebelDessinModuli.ConeGlobalDev
public import PaperLib.Geometry.StrebelDessinModuli.StrebelConeMetric

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Global Quadratic Differential of a Slit-Plane Developing Atlas

Constructs the global meromorphic quadratic differential `SlitDevAtlas.quadDiff B` associated to a
normalized slit-plane developing atlas `B : SlitDevAtlas g`, rules out the all-diagonal (coaxial)
monodromy case via `QuadraticDifferential.degree_divisor_sphere = -4`, proves existence of an
all-anti-diagonal non-collinear atlas for every `g : FourThreePiConeMetric` with
`∞ ∉ g.1.divisor.support`, and establishes the complete pole/zero/residue profile of `B.quadDiff`
(four unit-circumference Strebel ring poles and four simple zeros at the cone points).
-/

public noncomputable section

open Complex Filter Function Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups
open PaperLib.Geometry.StrebelDessinModuli

namespace TauCeti.RiemannSurface

open AlgebraicGeometry WeilDivisor

/-! ### 1. Constructing Quadratic Differentials on `OnePoint ℂ` -/

/-- Construct a quadratic differential on `OnePoint ℂ` with prescribed affine-chart coefficient
`c_aff : ℂ → ℂ` and inversion-chart value `c_inf : ℂ` at `∞`. -/
@[expose] def mkSphereQuadDiff (c_aff : ℂ → ℂ) (c_inf : ℂ) : QuadraticDifferential (OnePoint ℂ) :=
  fun x ↦ OnePoint.rec
    (c_inf • OneForm.sq (mvfderiv 𝓘(ℂ) invChart) ∞)
    (fun z : ℂ ↦ c_aff z • OneForm.sq (mvfderiv 𝓘(ℂ) affineChart) (z : OnePoint ℂ)) x

@[simp] lemma coeff_mkSphereQuadDiff_affineChart (c_aff : ℂ → ℂ) (c_inf : ℂ) (z : ℂ) :
    (mkSphereQuadDiff c_aff c_inf).coeff affineChart z = c_aff z := by
  have h := (QuadraticDifferential.coeff_eq_iff (mkSphereQuadDiff c_aff c_inf)
    affineChart_mem_maxAtlas (y := (z : OnePoint ℂ))
    (by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z) (c := c_aff z)).mpr rfl
  simpa [OnePoint.affineChart_coe] using h

@[simp] lemma coeff_mkSphereQuadDiff_invChart_zero (c_aff : ℂ → ℂ) (c_inf : ℂ) :
    (mkSphereQuadDiff c_aff c_inf).coeff invChart 0 = c_inf := by
  have h := (QuadraticDifferential.coeff_eq_iff (mkSphereQuadDiff c_aff c_inf)
    invChart_mem_maxAtlas (y := (∞ : OnePoint ℂ))
    (by rw [OnePoint.invChart_source]; exact (OnePoint.coe_ne_infty 0).symm) (c := c_inf)).mpr rfl
  simpa [OnePoint.invChart_infty] using h

lemma coeff_mkSphereQuadDiff_invChart_ne_zero (c_aff : ℂ → ℂ) (c_inf : ℂ) {w : ℂ} (hw : w ≠ 0) :
    (mkSphereQuadDiff c_aff c_inf).coeff invChart w = c_aff w⁻¹ / w ^ 4 := by
  rw [coeff_invChart_of_affineChart _ hw, coeff_mkSphereQuadDiff_affineChart]

lemma mkSphereQuadDiff_coe_eq_zero_of {c_aff : ℂ → ℂ} {c_inf : ℂ} {z : ℂ} (h : c_aff z = 0) :
    mkSphereQuadDiff c_aff c_inf (z : OnePoint ℂ) = 0 := by
  change c_aff z • OneForm.sq (mvfderiv 𝓘(ℂ) affineChart) (z : OnePoint ℂ) = 0
  rw [h, zero_smul]

lemma mkSphereQuadDiff_infty_eq_zero_of {c_aff : ℂ → ℂ} {c_inf : ℂ} (h : c_inf = 0) :
    mkSphereQuadDiff c_aff c_inf ∞ = 0 := by
  change c_inf • OneForm.sq (mvfderiv 𝓘(ℂ) invChart) ∞ = 0
  rw [h, zero_smul]

/-! ### 2. `IsDiagOrAntiDiagSU2` Invariance and Local Analysis of `quadDiffOfDev` -/

lemma isDiagOrAntiDiagSU2_iff_su2GL {M : GL (Fin 2) ℂ} :
    IsDiagOrAntiDiagSU2 M ↔
      ∃ a b : ℂ, ∃ hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1, M = su2GL a b hab ∧ (a = 0 ∨ b = 0) :=
  isDiagOrAntiDiagSU2_iff_exists_su2GL

lemma mem_zero_infty_smul_of_diagOrAntiDiag {M : GL (Fin 2) ℂ} (hM : IsDiagOrAntiDiagSU2 M)
    (x : OnePoint ℂ) :
    (M • x = ((0 : ℂ) : OnePoint ℂ) ∨ M • x = ∞) ↔
      (x = ((0 : ℂ) : OnePoint ℂ) ∨ x = ∞) := by
  suffices hfwd : ∀ {N : GL (Fin 2) ℂ}, IsDiagOrAntiDiagSU2 N → ∀ y : OnePoint ℂ,
      (y = ((0 : ℂ) : OnePoint ℂ) ∨ y = ∞) →
      (N • y = ((0 : ℂ) : OnePoint ℂ) ∨ N • y = ∞) by
    constructor
    · intro h
      have h' := hfwd (isDiagOrAntiDiagSU2_inv hM) (M • x) h
      simpa using h'
    · exact hfwd hM x
  intro N hN y hy
  obtain ⟨a, b, hab, rfl, h0⟩ := isDiagOrAntiDiagSU2_iff_su2GL.mp hN
  rcases h0 with rfl | rfl
  · have hb : b ≠ 0 := by
      intro hb0; simp [hb0] at hab
    rcases hy with rfl | rfl
    · right
      rw [OnePoint.smul_some_eq_infty_iff]
      simp
    · left
      rw [OnePoint.smul_infty_eq_ite]
      simp [hb]
  · have ha : a ≠ 0 := by
      intro ha0; simp [ha0] at hab
    rcases hy with rfl | rfl
    · left
      rw [OnePoint.smul_some_eq_ite]
      simp [ha]
    · right
      rw [OnePoint.smul_infty_eq_ite]
      simp

lemma quadDiffOfDev_smul_of_diagOrAntiDiag {f : ℂ → OnePoint ℂ} {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hz : z ∈ U)
    (hinf : f z ≠ ∞) (hzero : f z ≠ ((0 : ℂ) : OnePoint ℂ))
    {M : GL (Fin 2) ℂ} (hM : IsDiagOrAntiDiagSU2 M) :
    quadDiffOfDev (fun t ↦ M • f t) z = quadDiffOfDev f z := by
  obtain ⟨a, b, hab, rfl, h0⟩ := isDiagOrAntiDiagSU2_iff_su2GL.mp hM
  exact quadDiffOfDev_smul_su2_of_diag_or_antiDiag hUo hmd hz hinf hzero hab h0

lemma quadDiffOfDev_congr {f g : ℂ → OnePoint ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    quadDiffOfDev f z = quadDiffOfDev g z := by
  have hcomp : (affineChart ∘ f) =ᶠ[𝓝 z] (affineChart ∘ g) := h.mono fun t ht ↦ by
    simp only [Function.comp_apply, ht]
  change -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (deriv (affineChart ∘ f) z / affineChart (f z)) ^ 2 =
    -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (deriv (affineChart ∘ g) z / affineChart (g z)) ^ 2
  rw [hcomp.deriv_eq, h.self_of_nhds]

lemma quadDiffOfDev_comp_inv {G : ℂ → OnePoint ℂ} {V : Set ℂ} {w : ℂ}
    (hVo : IsOpen V) (hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G V) (hw : w ∈ V) (hw0 : w ≠ 0)
    (hinf : G w ≠ ∞) :
    quadDiffOfDev (fun z ↦ G z⁻¹) w⁻¹ / w ^ 4 = quadDiffOfDev G w := by
  have hGd : DifferentiableAt ℂ (affineChart ∘ G) w := by
    have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) affineChart (G w) :=
      mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas
        (by rwa [OnePoint.affineChart_source])
    exact mdifferentiableAt_iff_differentiableAt.mp
      (haff.comp w (hmd.mdifferentiableAt (hVo.mem_nhds hw)))
  have hinv_d : HasDerivAt (fun z : ℂ ↦ z⁻¹) (-((w⁻¹) ^ 2)⁻¹) w⁻¹ :=
    hasDerivAt_inv (inv_ne_zero hw0)
  have hcomp : HasDerivAt (affineChart ∘ fun z : ℂ ↦ G z⁻¹)
      (deriv (affineChart ∘ G) w * (-((w⁻¹) ^ 2)⁻¹)) w⁻¹ := by
    have h1 : HasDerivAt (affineChart ∘ G) (deriv (affineChart ∘ G) w) (w⁻¹)⁻¹ := by
      rw [inv_inv]; exact hGd.hasDerivAt
    exact h1.comp w⁻¹ hinv_d
  change -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (deriv (affineChart ∘ fun z : ℂ ↦ G z⁻¹) w⁻¹ / affineChart (G (w⁻¹)⁻¹)) ^ 2 / w ^ 4 =
    -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (deriv (affineChart ∘ G) w / affineChart (G w)) ^ 2
  rw [hcomp.deriv, inv_inv]
  have hneg : (-((w⁻¹) ^ 2)⁻¹) = -w ^ 2 := by field_simp [hw0]
  rw [hneg]
  field_simp [hw0]

lemma quadDiffOfDev_comp_add_exp {f : ℂ → OnePoint ℂ} {U : Set ℂ} {s w : ℂ}
    (hUo : IsOpen U) (hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (hz : s + Complex.exp w ∈ U) (hinf : f (s + Complex.exp w) ≠ ∞) :
    -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (deriv (affineChart ∘ fun t ↦ f (s + Complex.exp t)) w /
          (Complex.exp w * affineChart (f (s + Complex.exp w)))) ^ 2 =
      quadDiffOfDev f (s + Complex.exp w) := by
  have hfd : DifferentiableAt ℂ (affineChart ∘ f) (s + Complex.exp w) := by
    have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) affineChart (f (s + Complex.exp w)) :=
      mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas
        (by rwa [OnePoint.affineChart_source])
    exact mdifferentiableAt_iff_differentiableAt.mp
      (haff.comp _ (hmd.mdifferentiableAt (hUo.mem_nhds hz)))
  have hcomp : HasDerivAt (affineChart ∘ fun t ↦ f (s + Complex.exp t))
      (deriv (affineChart ∘ f) (s + Complex.exp w) * Complex.exp w) w :=
    hfd.hasDerivAt.comp w ((Complex.hasDerivAt_exp w).const_add s)
  have hexp : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  change -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (deriv (affineChart ∘ fun t ↦ f (s + Complex.exp t)) w /
        (Complex.exp w * affineChart (f (s + Complex.exp w)))) ^ 2 =
    -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (deriv (affineChart ∘ f) (s + Complex.exp w) /
        affineChart (f (s + Complex.exp w))) ^ 2
  rw [hcomp.deriv]
  congr 1
  field_simp [hexp]

/-- At any point `z ∈ U` where `ρ z > 0` and `f z ∉ {0, ∞}`, `quadDiffOfDev f` is analytic and
nonzero at `z`. -/
lemma quadDiffOfDev_analyticAt_ne_zero {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hf : IsSphericalDevMap ρ f U) (hz : z ∈ U) (hρ : 0 < ρ z)
    (hinf : f z ≠ ∞) (hzero : f z ≠ ((0 : ℂ) : OnePoint ℂ)) :
    AnalyticAt ℂ (quadDiffOfDev f) z ∧ quadDiffOfDev f z ≠ 0 := by
  have hcont : ContinuousOn f U := hf.1.continuousOn
  let V : Set ℂ := U ∩ (f ⁻¹' ({∞}ᶜ ∩ {((0 : ℂ) : OnePoint ℂ)}ᶜ))
  have hVo : IsOpen V :=
    hcont.isOpen_inter_preimage hUo (isOpen_ne.inter isOpen_ne)
  have hzV : z ∈ V := ⟨hz, hinf, hzero⟩
  have hdiff_aff : DifferentiableOn ℂ (affineChart ∘ f) V := fun t ht ↦
    (hf.differentiableAt_affine hUo ht.1 ht.2.1).differentiableWithinAt
  have hdiff_q : DifferentiableOn ℂ (quadDiffOfDev f) V := fun t ht ↦ by
    have hd1 : DifferentiableAt ℂ (affineChart ∘ f) t :=
      hdiff_aff.differentiableAt (hVo.mem_nhds ht)
    have hd2 : DifferentiableAt ℂ (deriv (affineChart ∘ f)) t :=
      (hdiff_aff.deriv hVo).differentiableAt (hVo.mem_nhds ht)
    have hft0 : affineChart (f t) ≠ 0 := by
      cases hx : f t with
      | infty => exact absurd hx ht.2.1
      | coe w =>
        simp only [OnePoint.affineChart_coe]
        exact fun hw ↦ ht.2.2 (by simp [hx, hw])
    exact (((differentiableAt_const _).mul
      ((hd2.div hd1 hft0).pow 2))).differentiableWithinAt
  have han : AnalyticAt ℂ (quadDiffOfDev f) z := hdiff_q.analyticAt (hVo.mem_nhds hzV)
  have hder_ne : deriv (affineChart ∘ f) z ≠ 0 := by
    intro h0
    have heq := hf.2.1 z hz hinf
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at heq
    linarith
  have hfz0 : affineChart (f z) ≠ 0 := by
    cases hx : f z with
    | infty => exact absurd hx hinf
    | coe w =>
      simp only [OnePoint.affineChart_coe]
      exact fun hw ↦ hzero (by rw [hx, hw])
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hconst_ne : -(1 / (4 * (Real.pi : ℂ) ^ 2)) ≠ 0 :=
    neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)))
  exact ⟨han, mul_ne_zero hconst_ne (pow_ne_zero 2 (div_ne_zero hder_ne hfz0))⟩

/-- At any point `z ∈ U` where `ρ z > 0` and `f z ∈ {0, ∞}`, `f` avoids `{0, ∞}` on a punctured
neighborhood of `z` and `quadDiffOfDev f` has a double pole of unit Strebel residue `-1/(4π²)`. -/
lemma quadDiffOfDev_pole_at_zero_or_infty {ρ : ℂ → ℝ} {f : ℂ → OnePoint ℂ} {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hf : IsSphericalDevMap ρ f U) (hz : z ∈ U) (hρ : 0 < ρ z)
    (hpol : f z = ((0 : ℂ) : OnePoint ℂ) ∨ f z = ∞) :
    (∀ᶠ w in 𝓝[≠] z, f w ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f w ≠ ∞) ∧
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = -(1 / (4 * (Real.pi : ℂ) ^ 2)) ∧
      (quadDiffOfDev f =ᶠ[𝓝[≠] z] fun w ↦ (w - z) ^ (-2 : ℤ) • g w) := by
  -- Prove the `f z = 0` case first.
  have hzero_case : ∀ {f₀ : ℂ → OnePoint ℂ}, IsSphericalDevMap ρ f₀ U →
      f₀ z = ((0 : ℂ) : OnePoint ℂ) →
      (∀ᶠ w in 𝓝[≠] z, f₀ w ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f₀ w ≠ ∞) ∧
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = -(1 / (4 * (Real.pi : ℂ) ^ 2)) ∧
        (quadDiffOfDev f₀ =ᶠ[𝓝[≠] z] fun w ↦ (w - z) ^ (-2 : ℤ) • g w) := by
    intro f₀ hf₀ hf₀z
    have hinf₀ : f₀ z ≠ ∞ := by rw [hf₀z]; exact OnePoint.coe_ne_infty 0
    have hcont : ContinuousOn f₀ U := hf₀.1.continuousOn
    let V : Set ℂ := U ∩ (f₀ ⁻¹' {∞}ᶜ)
    have hVo : IsOpen V := hcont.isOpen_inter_preimage hUo isOpen_ne
    have hzV : z ∈ V := ⟨hz, hinf₀⟩
    have hdiff_aff : DifferentiableOn ℂ (affineChart ∘ f₀) V := fun t ht ↦
      (hf₀.differentiableAt_affine hUo ht.1 ht.2).differentiableWithinAt
    let h₁ : ℂ → ℂ := affineChart ∘ f₀
    have hh₁z : h₁ z = 0 := by simp [h₁, hf₀z]
    have hder_ne : deriv h₁ z ≠ 0 := by
      intro h0
      have heq := hf₀.2.1 z hz hinf₀
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at heq
      linarith
    let k : ℂ → ℂ := dslope h₁ z
    have hk_diff : DifferentiableOn ℂ k V :=
      (Complex.differentiableOn_dslope (hVo.mem_nhds hzV)).mpr hdiff_aff
    have hk_an : AnalyticAt ℂ k z := hk_diff.analyticAt (hVo.mem_nhds hzV)
    have hkz : k z = deriv h₁ z := dslope_same h₁ z
    have hkz_ne : k z ≠ 0 := hkz ▸ hder_ne
    have hk_ne_ev : ∀ᶠ w in 𝓝 z, k w ≠ 0 :=
      hk_an.continuousAt.eventually (isOpen_ne.mem_nhds hkz_ne)
    have hV_ev : ∀ᶠ w in 𝓝 z, w ∈ V := hVo.mem_nhds hzV
    have havoid : ∀ᶠ w in 𝓝[≠] z, f₀ w ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f₀ w ≠ ∞ := by
      filter_upwards [nhdsWithin_le_nhds hV_ev, nhdsWithin_le_nhds hk_ne_ev,
        self_mem_nhdsWithin] with w hwV hkw hne
      have hh1_eq : h₁ w = (w - z) * k w := by
        simpa [hh₁z, smul_eq_mul, k] using (sub_smul_dslope h₁ z w).symm
      have hh1_ne : h₁ w ≠ 0 := by
        rw [hh1_eq]; exact mul_ne_zero (sub_ne_zero.mpr hne) hkw
      refine ⟨fun h0 ↦ hh1_ne ?_, hwV.2⟩
      simp [h₁, h0]
    let g : ℂ → ℂ := fun w ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (1 + (w - z) * deriv k w / k w) ^ 2
    have hg_an : AnalyticAt ℂ g z := by
      have hkd_an : AnalyticAt ℂ (deriv k) z := hk_an.deriv
      have hdiv : AnalyticAt ℂ (fun w ↦ (w - z) * deriv k w / k w) z :=
        ((analyticAt_id.sub analyticAt_const).mul hkd_an).div hk_an hkz_ne
      exact analyticAt_const.mul ((analyticAt_const.add hdiv).pow 2)
    have hg_val : g z = -(1 / (4 * (Real.pi : ℂ) ^ 2)) := by
      simp [g]
    refine ⟨havoid, g, hg_an, hg_val, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hV_ev, nhdsWithin_le_nhds hk_ne_ev,
      self_mem_nhdsWithin] with w hwV hkw hne
    have hkd : HasDerivAt k (deriv k w) w :=
      (hk_diff.differentiableAt (hVo.mem_nhds hwV)).hasDerivAt
    have hh1_eq_all : h₁ = fun t ↦ (t - z) * k t := funext fun t ↦ by
      simpa [hh₁z, smul_eq_mul, k] using (sub_smul_dslope h₁ z t).symm
    have hh1_der : HasDerivAt h₁ (k w + (w - z) * deriv k w) w := by
      have hm : HasDerivAt (fun t : ℂ ↦ (t - z) * k t) (1 * k w + (w - z) * deriv k w) w :=
        ((hasDerivAt_id w).sub_const z).mul hkd
      rw [hh1_eq_all]
      exact hm.congr_deriv (by ring)
    have hsub : w - z ≠ 0 := sub_ne_zero.mpr hne
    have hh1_w : h₁ w = (w - z) * k w := by rw [hh1_eq_all]
    change -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (deriv h₁ w / h₁ w) ^ 2 =
      (w - z) ^ (-2 : ℤ) * (-(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (1 + (w - z) * deriv k w / k w) ^ 2)
    rw [hh1_der.deriv, hh1_w, _root_.zpow_neg, zpow_ofNat]
    field_simp [hsub, hkw]
  rcases hpol with h0 | hinf
  · exact hzero_case hf h0
  · let f₁ : ℂ → OnePoint ℂ := fun t ↦ su2InvGL • f t
    have hf₁ : IsSphericalDevMap ρ f₁ U := hf.smul_su2 hUo isSU2_su2InvGL
    have hf₁z : f₁ z = ((0 : ℂ) : OnePoint ℂ) := by simp [f₁, hinf, su2InvGL_smul_infty]
    obtain ⟨havoid₁, g, hg_an, hg_val, hev₁⟩ := hzero_case hf₁ hf₁z
    have hinv_diag : IsDiagOrAntiDiagSU2 su2InvGL := isDiagOrAntiDiagSU2_su2InvGL
    have havoid : ∀ᶠ w in 𝓝[≠] z, f w ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f w ≠ ∞ := by
      filter_upwards [havoid₁] with w ⟨h0, hinf'⟩
      have hnot : ¬ (f w = ((0 : ℂ) : OnePoint ℂ) ∨ f w = ∞) := by
        rw [← mem_zero_infty_smul_of_diagOrAntiDiag hinv_diag (f w)]
        rintro (h | h)
        · exact h0 h
        · exact hinf' h
      exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr h)⟩
    refine ⟨havoid, g, hg_an, hg_val, ?_⟩
    filter_upwards [hev₁, havoid, nhdsWithin_le_nhds (hUo.mem_nhds hz)] with w hw ⟨hw0, hwinf⟩ hwU
    rw [← quadDiffOfDev_smul_of_diagOrAntiDiag hUo hf.1 hwU hwinf hw0 hinv_diag]
    exact hw

/-! ### 3. Global Polar Set and Quadratic Differential of a Normalized `SlitDevAtlas` -/

namespace SlitDevAtlas

variable {g : FourThreePiConeMetric} (B : SlitDevAtlas g)

lemma u_norm (i : Fin 4) : ‖B.u i‖ = 1 := by
  rw [B.u_eq i]; exact Complex.norm_exp_ofReal_mul_I (B.θ i)

lemma u_mul_star (i : Fin 4) : B.u i * star (B.u i) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, B.u_norm i]; norm_num

lemma disjoint_coneHalfStrip {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (coneHalfStrip (B.s i) (B.u i) B.ε) (coneHalfStrip (B.s j) (B.u j) B.ε) := by
  rw [Set.disjoint_left]
  intro z hi hj
  let p_i : ℂ := B.s i + (((z - B.s i) * star (B.u i)).re : ℂ) * B.u i
  let p_j : ℂ := B.s j + (((z - B.s j) * star (B.u j)).re : ℂ) * B.u j
  have hpi : p_i ∈ coneRay (B.s i) (B.u i) :=
    (mem_coneRay_iff (B.u_norm i)).mpr ⟨((z - B.s i) * star (B.u i)).re, hi.1.le, rfl⟩
  have hpj : p_j ∈ coneRay (B.s j) (B.u j) :=
    (mem_coneRay_iff (B.u_norm j)).mpr ⟨((z - B.s j) * star (B.u j)).re, hj.1.le, rfl⟩
  have hdist_i : ‖z - p_i‖ < B.ε := by
    have heq : (z - p_i) * star (B.u i) =
        (((z - B.s i) * star (B.u i)).im : ℂ) * I := by
      have h1 : (z - p_i) * star (B.u i) =
          (z - B.s i) * star (B.u i) - (((z - B.s i) * star (B.u i)).re : ℂ) := by
        simp only [p_i]
        calc (z - (B.s i + ↑((z - B.s i) * star (B.u i)).re * B.u i)) * star (B.u i)
            = (z - B.s i) * star (B.u i) -
                ↑((z - B.s i) * star (B.u i)).re * (B.u i * star (B.u i)) := by ring
          _ = _ := by rw [B.u_mul_star i, mul_one]
      rw [h1]
      apply Complex.ext <;> simp
    have hnorm : ‖(z - p_i) * star (B.u i)‖ = ‖z - p_i‖ := by
      rw [norm_mul, norm_star, B.u_norm i, mul_one]
    rw [← hnorm, heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hi.2
  have hdist_j : ‖z - p_j‖ < B.ε := by
    have heq : (z - p_j) * star (B.u j) =
        (((z - B.s j) * star (B.u j)).im : ℂ) * I := by
      have h1 : (z - p_j) * star (B.u j) =
          (z - B.s j) * star (B.u j) - (((z - B.s j) * star (B.u j)).re : ℂ) := by
        simp only [p_j]
        calc (z - (B.s j + ↑((z - B.s j) * star (B.u j)).re * B.u j)) * star (B.u j)
            = (z - B.s j) * star (B.u j) -
                ↑((z - B.s j) * star (B.u j)).re * (B.u j * star (B.u j)) := by ring
          _ = _ := by rw [B.u_mul_star j, mul_one]
      rw [h1]
      apply Complex.ext <;> simp
    have hnorm : ‖(z - p_j) * star (B.u j)‖ = ‖z - p_j‖ := by
      rw [norm_mul, norm_star, B.u_norm j, mul_one]
    rw [← hnorm, heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hj.2
  have hsep := B.rays_sep i j hij p_i hpi p_j hpj
  have htri : ‖p_i - p_j‖ ≤ ‖p_i - z‖ + ‖z - p_j‖ := norm_sub_le_norm_sub_add_norm_sub p_i z p_j
  rw [norm_sub_rev p_i z] at htri
  linarith [B.ε_pos]

lemma mem_slitPlane_or_halfStrip_or_s (z : ℂ) :
    z ∈ slitPlaneOf B.s B.u ∨
      (∃ i : Fin 4, z ∈ coneHalfStrip (B.s i) (B.u i) B.ε) ∨
      (∃ i : Fin 4, z = B.s i) := by
  by_cases hsl : z ∈ slitPlaneOf B.s B.u
  · exact Or.inl hsl
  · rw [mem_slitPlaneOf_iff] at hsl; push Not at hsl
    obtain ⟨i, hi⟩ := hsl
    obtain ⟨t, ht, rfl⟩ := (mem_coneRay_iff (B.u_norm i)).mp hi
    rcases eq_or_lt_of_le ht with rfl | htpos
    · right; right; exact ⟨i, by simp⟩
    · right; left; refine ⟨i, ?_⟩
      have h1 : (B.s i + (t : ℂ) * B.u i - B.s i) * star (B.u i) = (t : ℂ) := by
        calc (B.s i + (t : ℂ) * B.u i - B.s i) * star (B.u i)
            = (t : ℂ) * (B.u i * star (B.u i)) := by ring
          _ = (t : ℂ) := by rw [B.u_mul_star i, mul_one]
      change 0 < ((B.s i + (t : ℂ) * B.u i - B.s i) * star (B.u i)).re ∧
        |((B.s i + (t : ℂ) * B.u i - B.s i) * star (B.u i)).im| < B.ε
      rw [h1]
      exact ⟨by simpa using htpos, by simpa using B.ε_pos⟩

lemma s_notMem_slitPlane (i : Fin 4) : B.s i ∉ slitPlaneOf B.s B.u := by
  intro h
  exact h (Set.mem_iUnion.mpr ⟨i, self_mem_coneRay _ _⟩)

lemma s_notMem_coneHalfStrip (i j : Fin 4) : B.s i ∉ coneHalfStrip (B.s j) (B.u j) B.ε := by
  intro hj
  by_cases hij : i = j
  · subst hij
    have hre : 0 < ((B.s i - B.s i) * star (B.u i)).re := hj.1
    simp at hre
  · let p_j : ℂ := B.s j + (((B.s i - B.s j) * star (B.u j)).re : ℂ) * B.u j
    have hpj : p_j ∈ coneRay (B.s j) (B.u j) :=
      (mem_coneRay_iff (B.u_norm j)).mpr ⟨((B.s i - B.s j) * star (B.u j)).re, hj.1.le, rfl⟩
    have hsi : B.s i ∈ coneRay (B.s i) (B.u i) := self_mem_coneRay _ _
    have hsep := B.rays_sep i j hij (B.s i) hsi p_j hpj
    have hdist : ‖B.s i - p_j‖ < B.ε := by
      have heq : (B.s i - p_j) * star (B.u j) =
          (((B.s i - B.s j) * star (B.u j)).im : ℂ) * I := by
        have h1 : (B.s i - p_j) * star (B.u j) =
            (B.s i - B.s j) * star (B.u j) - (((B.s i - B.s j) * star (B.u j)).re : ℂ) := by
          simp only [p_j]
          calc (B.s i - (B.s j + ↑((B.s i - B.s j) * star (B.u j)).re * B.u j)) * star (B.u j)
              = (B.s i - B.s j) * star (B.u j) -
                  ↑((B.s i - B.s j) * star (B.u j)).re * (B.u j * star (B.u j)) := by ring
            _ = _ := by rw [B.u_mul_star j, mul_one]
        rw [h1]; apply Complex.ext <;> simp
      have hnorm : ‖(B.s i - p_j) * star (B.u j)‖ = ‖B.s i - p_j‖ := by
        rw [norm_mul, norm_star, B.u_norm j, mul_one]
      rw [← hnorm, heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hj.2
    linarith [B.ε_pos]

lemma halfStrip_inter_slitPlane_eq (i : Fin 4) {z : ℂ}
    (hzH : z ∈ coneHalfStrip (B.s i) (B.u i) B.ε) (hzS : z ∈ slitPlaneOf B.s B.u) :
    z ∈ coneHalfStripPos (B.s i) (B.u i) B.ε ∨ z ∈ coneHalfStripNeg (B.s i) (B.u i) B.ε := by
  have him_ne : ((z - B.s i) * star (B.u i)).im ≠ 0 := by
    intro him0
    exact hzS (Set.mem_iUnion.mpr ⟨i, hzH.1.le, him0⟩)
  have habs : -B.ε < ((z - B.s i) * star (B.u i)).im ∧
      ((z - B.s i) * star (B.u i)).im < B.ε := abs_lt.mp hzH.2
  rcases lt_or_gt_of_ne him_ne with hlt | hgt
  · exact Or.inr ⟨hzH.1, habs.1, hlt⟩
  · exact Or.inl ⟨hzH.1, hgt, habs.2⟩

lemma add_exp_mem_slitPlane {i : Fin 4} {w : ℂ}
    (hre : w.re < Real.log B.ε) (hlo : B.θ i < w.im) (hhi : w.im < B.θ i + 2 * Real.pi) :
    B.s i + Complex.exp w ∈ slitPlaneOf B.s B.u := by
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
  by_cases hji : j = i
  · subst hji
    have hexp : (B.s j + Complex.exp w - B.s j) * star (B.u j) =
        (Real.exp w.re : ℂ) * Complex.exp (((w.im - B.θ j : ℝ) : ℂ) * I) := by
      rw [add_sub_cancel_left, B.u_eq j, Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; apply Complex.ext <;> simp [sub_eq_add_neg]
    have hre_ge : 0 ≤ ((B.s j + Complex.exp w - B.s j) * star (B.u j)).re := hj.1
    have him_eq : ((B.s j + Complex.exp w - B.s j) * star (B.u j)).im = 0 := hj.2
    rw [hexp] at hre_ge him_eq
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
      at hre_ge him_eq
    have hsin0 : Real.sin (w.im - B.θ j) = 0 :=
      (mul_eq_zero.mp him_eq).resolve_left (Real.exp_pos _).ne'
    have hcos_ge : 0 ≤ Real.cos (w.im - B.θ j) :=
      nonneg_of_mul_nonneg_right hre_ge (Real.exp_pos _)
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hk_gt : (0 : ℝ) < (k : ℝ) :=
      pos_of_mul_pos_left (show 0 < (k : ℝ) * Real.pi by linarith) Real.pi_pos.le
    have hk_lt : (k : ℝ) < 2 :=
      lt_of_mul_lt_mul_right (show (k : ℝ) * Real.pi < 2 * Real.pi by linarith) Real.pi_pos.le
    have hk1 : k = 1 := by
      have h1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
      omega
    rw [← hk, hk1, Int.cast_one, one_mul, Real.cos_pi] at hcos_ge
    linarith
  · have hsi : B.s i ∈ coneRay (B.s i) (B.u i) := self_mem_coneRay _ _
    have h3ε := B.rays_sep i j (Ne.symm hji) (B.s i) hsi (B.s i + Complex.exp w) hj
    have hnorm : ‖B.s i - (B.s i + Complex.exp w)‖ < B.ε := by
      rw [sub_add_cancel_left, norm_neg, Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr hre).trans_eq (Real.exp_log B.ε_pos)
    linarith [B.ε_pos]

/-- Far-field radius beyond which every finite point lies either in an exterior angular sector of
`slitPlaneOf` or in a far half-strip, so its developing map equals `B.aInf k • B.gInf (·⁻¹)`. -/
@[expose] def effRadius : ℝ :=
  max B.rBig (B.tFar + ∑ i : Fin 4, ‖B.s i - B.z₀‖) + ‖B.z₀‖ + 2

lemma effRadius_pos : 0 < B.effRadius := by
  have h1 : B.rBig ≤ max B.rBig (B.tFar + ∑ i : Fin 4, ‖B.s i - B.z₀‖) := le_max_left _ _
  have h2 : 0 ≤ ‖B.z₀‖ := norm_nonneg _
  dsimp only [effRadius]
  linarith [B.R_big_pos]

/-- Every point `z : ℂ` with `B.effRadius < ‖z‖` satisfies `z ≠ 0`, `z⁻¹ ∈ ball 0 B.δInf`, and
locally near `z`, either `B.f` or some `B.H i` equals `B.aInf k • B.gInf (·⁻¹)`. -/
lemma far_field_chart_eq {z : ℂ} (hz : B.effRadius < ‖z‖) :
    z ≠ 0 ∧ z⁻¹ ∈ ball (0 : ℂ) B.δInf ∧
    ((z ∈ slitPlaneOf B.s B.u ∧ ∃ k : Fin 4,
        B.f =ᶠ[𝓝 z] fun t ↦ B.aInf k • B.gInf t⁻¹) ∨
     (∃ i : Fin 4, z ∈ coneHalfStrip (B.s i) (B.u i) B.ε ∧
        B.H i =ᶠ[𝓝 z] fun t ↦ B.aInf i • B.gInf t⁻¹)) := by
  have hdist_big : B.rBig < ‖z - B.z₀‖ := by
    have htri : ‖z‖ - ‖B.z₀‖ ≤ ‖z - B.z₀‖ := norm_sub_norm_le z B.z₀
    have hle : B.rBig ≤ max B.rBig (B.tFar + ∑ i : Fin 4, ‖B.s i - B.z₀‖) := le_max_left _ _
    simp only [effRadius] at hz
    linarith
  have hdist_far : ∀ i : Fin 4, B.tFar + ‖B.s i - B.z₀‖ < ‖z - B.z₀‖ := fun i ↦ by
    have htri : ‖z‖ - ‖B.z₀‖ ≤ ‖z - B.z₀‖ := norm_sub_norm_le z B.z₀
    have hle1 : ‖B.s i - B.z₀‖ ≤ ∑ j : Fin 4, ‖B.s j - B.z₀‖ :=
      Finset.single_le_sum (f := fun j ↦ ‖B.s j - B.z₀‖) (fun j _ ↦ norm_nonneg _)
        (Finset.mem_univ i)
    have hle2 : B.tFar + ∑ j : Fin 4, ‖B.s j - B.z₀‖ ≤
        max B.rBig (B.tFar + ∑ j : Fin 4, ‖B.s j - B.z₀‖) := le_max_right _ _
    simp only [effRadius] at hz
    linarith
  obtain ⟨hz0, hzinv⟩ := B.inv_mem_ball_inf z hdist_big
  refine ⟨hz0, hzinv, ?_⟩
  by_cases hsl : z ∈ slitPlaneOf B.s B.u
  · left
    refine ⟨hsl, ?_⟩
    have hne_z₀ : z - B.z₀ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hdist_big; linarith [B.R_big_pos]
    let r : ℝ := ‖z - B.z₀‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hne_z₀
    let α₀ : ℝ := Complex.arg (z - B.z₀)
    let α : ℝ := if B.θ 0 ≤ α₀ then α₀ else α₀ + 2 * Real.pi
    have hα_lo : B.θ 0 ≤ α := by
      by_cases h : B.θ 0 ≤ α₀
      · simp [α, h]
      · simp only [α, h, ↓reduceIte]
        have := Complex.neg_pi_lt_arg (z - B.z₀)
        have := (B.θ_mem 0).2
        linarith
    have hα_hi : α < B.θ 0 + 2 * Real.pi := by
      by_cases h : B.θ 0 ≤ α₀
      · simp only [α, h, ↓reduceIte]
        have := Complex.arg_le_pi (z - B.z₀)
        have := (B.θ_mem 0).1
        linarith
      · simp only [α, h, ↓reduceIte]
        push Not at h; linarith
    have hexp_α : Complex.exp ((α : ℂ) * I) = Complex.exp ((α₀ : ℂ) * I) := by
      by_cases h : B.θ 0 ≤ α₀
      · simp [α, h]
      · simp only [α, h, ↓reduceIte]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hz_eq : z = B.z₀ + Complex.exp ((Real.log r : ℂ) + (α : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos, hexp_α]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (z - B.z₀)
      change (r : ℂ) * Complex.exp ((α₀ : ℂ) * I) = z - B.z₀ at hpolar
      rw [hpolar]; ring
    have hα_ne : ∀ i : Fin 4, α ≠ B.θ i := by
      intro i hαi
      apply hsl
      refine Set.mem_iUnion.mpr ⟨i, (mem_coneRay_iff (B.u_norm i)).mpr ?_⟩
      refine ⟨r - ‖B.s i - B.z₀‖, by linarith [hdist_far i, B.T_far_pos], ?_⟩
      have h1 : z - B.z₀ = (r : ℂ) * B.u i := by
        rw [B.u_eq i, ← hαi, hexp_α]
        exact (Complex.norm_mul_exp_arg_mul_I (z - B.z₀)).symm
      have h2 := B.s_sub_z₀ i
      push_cast
      linear_combination h1 - h2
    have hθ01 : B.θ 0 < B.θ 1 := B.θ_strictMono (by decide)
    have hθ12 : B.θ 1 < B.θ 2 := B.θ_strictMono (by decide)
    have hθ23 : B.θ 2 < B.θ 3 := B.θ_strictMono (by decide)
    obtain ⟨k, hklo, hkhi⟩ : ∃ k : Fin 4, sectorLo B.θ k < α ∧ α < sectorHi B.θ k := by
      have hα0 : B.θ 0 < α := lt_of_le_of_ne hα_lo (hα_ne 0).symm
      by_cases h1 : α < B.θ 1
      · exact ⟨0, hα0, h1⟩
      · have hα1 : B.θ 1 < α := lt_of_le_of_ne (not_lt.mp h1) (hα_ne 1).symm
        by_cases h2 : α < B.θ 2
        · exact ⟨1, hα1, h2⟩
        · have hα2 : B.θ 2 < α := lt_of_le_of_ne (not_lt.mp h2) (hα_ne 2).symm
          by_cases h3 : α < B.θ 3
          · exact ⟨2, hα2, h3⟩
          · have hα3 : B.θ 3 < α := lt_of_le_of_ne (not_lt.mp h3) (hα_ne 3).symm
            exact ⟨3, hα3, hα_hi⟩
    refine ⟨k, ?_⟩
    let w₀ : ℂ := (Real.log r : ℂ) + (α : ℂ) * I
    have hw₀_re : Real.log B.rBig < w₀.re := by
      simpa [w₀] using Real.log_lt_log B.R_big_pos hdist_big
    have hw₀_lo : sectorLo B.θ k < w₀.im := by simpa [w₀] using hklo
    have hw₀_hi : w₀.im < sectorHi B.θ k := by simpa [w₀] using hkhi
    have hexp_w₀ : Complex.exp w₀ = z - B.z₀ := by linear_combination -hz_eq
    let g_inv : ℂ → ℂ := fun t ↦ w₀ + Complex.log (1 + (t - z) * Complex.exp (-w₀))
    have hg_cont : ContinuousAt g_inv z := by
      have h1 : ContinuousAt (fun t : ℂ ↦ 1 + (t - z) * Complex.exp (-w₀)) z := by fun_prop
      have hval : (1 : ℂ) + (z - z) * Complex.exp (-w₀) = 1 := by simp
      have hlog : ContinuousAt Complex.log ((fun t : ℂ ↦ 1 + (t - z) * Complex.exp (-w₀)) z) := by
        change ContinuousAt Complex.log (1 + (z - z) * Complex.exp (-w₀))
        rw [hval]; exact (Complex.hasDerivAt_log (Or.inl one_pos)).continuousAt
      exact continuousAt_const.add
        (ContinuousAt.comp (f := fun t : ℂ ↦ 1 + (t - z) * Complex.exp (-w₀)) hlog h1)
    have hg_z : g_inv z = w₀ := by simp [g_inv]
    let S_open : Set ℂ := {w : ℂ | Real.log B.rBig < w.re ∧
      sectorLo B.θ k < w.im ∧ w.im < sectorHi B.θ k}
    have hS_open : IsOpen S_open :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hpre : g_inv ⁻¹' S_open ∈ 𝓝 z :=
      hg_cont.preimage_mem_nhds (hS_open.mem_nhds (by rw [hg_z]; exact ⟨hw₀_re, hw₀_lo, hw₀_hi⟩))
    have hne_ev : ∀ᶠ t in 𝓝 z, 1 + (t - z) * Complex.exp (-w₀) ≠ 0 := by
      have h1 : ContinuousAt (fun t : ℂ ↦ 1 + (t - z) * Complex.exp (-w₀)) z := by fun_prop
      exact h1.eventually (isOpen_ne.mem_nhds (by simp))
    filter_upwards [hpre, hne_ev] with t ht_S ht_ne
    have ht_eq : t = B.z₀ + Complex.exp (g_inv t) := by
      simp only [g_inv]
      rw [Complex.exp_add, Complex.exp_log ht_ne, mul_add, mul_one, ← mul_assoc,
        mul_comm (Complex.exp w₀) (t - z), mul_assoc, ← Complex.exp_add, add_neg_cancel,
        Complex.exp_zero, mul_one, hexp_w₀]
      ring
    rw [ht_eq]
    exact B.f_eq_A_inf k (g_inv t) ht_S.1 ht_S.2.1 ht_S.2.2
  · right
    rw [mem_slitPlaneOf_iff] at hsl; push Not at hsl
    obtain ⟨i, hi⟩ := hsl
    have hfar := B.ray_far_in_strip i z hi (hdist_far i)
    refine ⟨i, ⟨lt_trans B.T_far_pos hfar.1, hfar.2⟩, ?_⟩
    let W_open : Set ℂ := {t : ℂ | B.tFar < ((t - B.s i) * star (B.u i)).re ∧
      |((t - B.s i) * star (B.u i)).im| < B.ε}
    have hW_open : IsOpen W_open :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp
        ((continuous_id.sub continuous_const).mul continuous_const))).inter
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp
        ((continuous_id.sub continuous_const).mul continuous_const))) continuous_const)
    filter_upwards [hW_open.mem_nhds hfar] with t ht
    exact B.H_eq_A_inf i t ht.1 ht.2

/-- Polar points of a normalized `SlitDevAtlas`: points where the local developing map takes the
value `0` or `∞` (away from the four cone points `B.s i`). -/
@[expose] def IsPolar (x : OnePoint ℂ) : Prop :=
  OnePoint.rec (B.gInf 0 = ((0 : ℂ) : OnePoint ℂ) ∨ B.gInf 0 = ∞)
    (fun z : ℂ ↦
      (z ∈ slitPlaneOf B.s B.u ∧ (B.f z = ((0 : ℂ) : OnePoint ℂ) ∨ B.f z = ∞)) ∨
      (z ∉ slitPlaneOf B.s B.u ∧ ∃ i : Fin 4, z ∈ coneHalfStrip (B.s i) (B.u i) B.ε ∧
        (B.H i z = ((0 : ℂ) : OnePoint ℂ) ∨ B.H i z = ∞))) x

lemma isPolar_infty_iff : B.IsPolar ∞ ↔ B.gInf 0 = ((0 : ℂ) : OnePoint ℂ) ∨ B.gInf 0 = ∞ :=
  Iff.rfl

lemma isPolar_coe_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlaneOf B.s B.u) :
    B.IsPolar (z : OnePoint ℂ) ↔ B.f z = ((0 : ℂ) : OnePoint ℂ) ∨ B.f z = ∞ := by
  change ((z ∈ slitPlaneOf B.s B.u ∧ _) ∨ (z ∉ slitPlaneOf B.s B.u ∧ _)) ↔ _
  simp [hz]

lemma isPolar_coe_of_mem_halfStrip (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i))
    {i : Fin 4} {z : ℂ} (hz : z ∈ coneHalfStrip (B.s i) (B.u i) B.ε) :
    B.IsPolar (z : OnePoint ℂ) ↔ B.H i z = ((0 : ℂ) : OnePoint ℂ) ∨ B.H i z = ∞ := by
  by_cases hsl : z ∈ slitPlaneOf B.s B.u
  · rw [B.isPolar_coe_of_mem_slitPlane hsl]
    rcases B.halfStrip_inter_slitPlane_eq i hz hsl with hpos | hneg
    · rw [B.H_eq_f_pos i z hpos]
    · rw [B.f_eq_R_H_neg i z hneg, mem_zero_infty_smul_of_diagOrAntiDiag (hR i)]
  · change ((z ∈ slitPlaneOf B.s B.u ∧ _) ∨ (z ∉ slitPlaneOf B.s B.u ∧ _)) ↔ _
    simp only [hsl, false_and, not_false_eq_true, true_and, false_or]
    constructor
    · rintro ⟨j, hjH, hjpol⟩
      have hji : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (B.disjoint_coneHalfStrip hne) hjH hz
      subst hji; exact hjpol
    · exact fun h ↦ ⟨i, hz, h⟩

lemma not_isPolar_s (i : Fin 4) : ¬ B.IsPolar (B.s i : OnePoint ℂ) := by
  change ¬ ((B.s i ∈ slitPlaneOf B.s B.u ∧ _) ∨ (B.s i ∉ slitPlaneOf B.s B.u ∧ _))
  simp only [B.s_notMem_slitPlane i, false_and, not_false_eq_true, true_and, false_or]
  rintro ⟨j, hj, _⟩
  exact B.s_notMem_coneHalfStrip i j hj

/-- The global affine coefficient function of `B.quadDiff`. -/
@[expose] def quadDiffAffCoeff (z : ℂ) : ℂ := by
  classical
  exact if B.IsPolar (z : OnePoint ℂ) then 0
    else if z ∈ slitPlaneOf B.s B.u then quadDiffOfDev B.f z
    else if h : ∃ i : Fin 4, z ∈ coneHalfStrip (B.s i) (B.u i) B.ε then
      quadDiffOfDev (B.H (Classical.choose h)) z
    else 0

/-- The global inversion-chart value at `∞` of `B.quadDiff`. -/
@[expose] def quadDiffInfCoeff : ℂ := by
  classical
  exact if B.IsPolar ∞ then 0 else quadDiffOfDev B.gInf 0

/-- The global quadratic differential associated to a normalized `SlitDevAtlas`. -/
@[expose] def quadDiff : QuadraticDifferential (OnePoint ℂ) :=
  mkSphereQuadDiff B.quadDiffAffCoeff B.quadDiffInfCoeff

lemma quadDiff_eq_zero_of_isPolar {x : OnePoint ℂ} (hx : B.IsPolar x) :
    B.quadDiff x = 0 := by
  cases x with
  | infty =>
    apply mkSphereQuadDiff_infty_eq_zero_of
    classical simp [quadDiffInfCoeff, hx]
  | coe z =>
    apply mkSphereQuadDiff_coe_eq_zero_of
    classical simp [quadDiffAffCoeff, hx]

lemma quadDiff_coeff_eq_f {z : ℂ} (hz : z ∈ slitPlaneOf B.s B.u)
    (hnp : ¬ B.IsPolar (z : OnePoint ℂ)) :
    B.quadDiff.coeff affineChart z = quadDiffOfDev B.f z := by
  rw [quadDiff, coeff_mkSphereQuadDiff_affineChart]
  classical simp [quadDiffAffCoeff, hnp, hz]

lemma quadDiff_coeff_invChart_zero_of_not_polar (hnp : ¬ B.IsPolar ∞) :
    B.quadDiff.coeff invChart 0 = quadDiffOfDev B.gInf 0 := by
  rw [quadDiff, coeff_mkSphereQuadDiff_invChart_zero]
  classical simp [quadDiffInfCoeff, hnp]

lemma quadDiff_coeff_eq_H (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i))
    {i : Fin 4} {z : ℂ} (hz : z ∈ coneHalfStrip (B.s i) (B.u i) B.ε)
    (hnp : ¬ B.IsPolar (z : OnePoint ℂ)) :
    B.quadDiff.coeff affineChart z = quadDiffOfDev (B.H i) z := by
  rw [quadDiff, coeff_mkSphereQuadDiff_affineChart]
  by_cases hsl : z ∈ slitPlaneOf B.s B.u
  · have hval : B.quadDiffAffCoeff z = quadDiffOfDev B.f z := by
      classical simp [quadDiffAffCoeff, hnp, hsl]
    rw [hval]
    have hH_ne : B.H i z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ B.H i z ≠ ∞ := by
      have hnp' := (B.isPolar_coe_of_mem_halfStrip hR hz).not.mp hnp
      exact ⟨fun h ↦ hnp' (Or.inl h), fun h ↦ hnp' (Or.inr h)⟩
    rcases B.halfStrip_inter_slitPlane_eq i hz hsl with hpos | hneg
    · refine quadDiffOfDev_congr ?_
      filter_upwards [(isOpen_coneHalfStripPos (B.s i) (B.u i) B.ε).mem_nhds hpos] with t ht
      exact (B.H_eq_f_pos i t ht).symm
    · have hev : B.f =ᶠ[𝓝 z] fun t ↦ B.R i • B.H i t := by
        filter_upwards [(isOpen_coneHalfStripNeg (B.s i) (B.u i) B.ε).mem_nhds hneg] with t ht
        exact B.f_eq_R_H_neg i t ht
      rw [quadDiffOfDev_congr hev]
      exact quadDiffOfDev_smul_of_diagOrAntiDiag
        (isOpen_coneHalfStrip (B.s i) (B.u i) B.ε) (B.H_dev i).1 hz hH_ne.2 hH_ne.1 (hR i)
  · have hex : ∃ j : Fin 4, z ∈ coneHalfStrip (B.s j) (B.u j) B.ε := ⟨i, hz⟩
    classical
    simp only [quadDiffAffCoeff, hnp, hsl, hex, ↓reduceIte, ↓reduceDIte]
    have hch : Classical.choose hex = i := by
      by_contra hne
      exact Set.disjoint_left.mp (B.disjoint_coneHalfStrip hne) (Classical.choose_spec hex) hz
    rw [hch]

lemma quadDiff_coeff_s (i : Fin 4) : B.quadDiff.coeff affineChart (B.s i) = 0 := by
  rw [quadDiff, coeff_mkSphereQuadDiff_affineChart]
  have hnotH : ¬ ∃ j : Fin 4, B.s i ∈ coneHalfStrip (B.s j) (B.u j) B.ε := by
    rintro ⟨j, hj⟩; exact B.s_notMem_coneHalfStrip i j hj
  classical
  simp [quadDiffAffCoeff, B.not_isPolar_s i, B.s_notMem_slitPlane i, hnotH]

/-- On a punctured neighborhood of `∞`, `B.quadDiff.coeff invChart` agrees with
`quadDiffOfDev B.gInf` away from polar points, and polar points match `B.gInf w ∈ {0, ∞}`. -/
lemma quadDiff_coeff_invChart_far (h0 : B.aInf 0 = 1) (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i))
    {w : ℂ} (hw0 : w ≠ 0) (hw_small : ‖w‖ < B.effRadius⁻¹) :
    w ∈ ball (0 : ℂ) B.δInf ∧
    (B.IsPolar ((w⁻¹ : ℂ) : OnePoint ℂ) ↔ B.gInf w = ((0 : ℂ) : OnePoint ℂ) ∨ B.gInf w = ∞) ∧
    (B.gInf w ≠ ((0 : ℂ) : OnePoint ℂ) → B.gInf w ≠ ∞ →
      B.quadDiff.coeff invChart w = quadDiffOfDev B.gInf w) := by
  have hAinf := B.isDiagOrAntiDiag_A_inf h0 hR
  have hnorm_inv : B.effRadius < ‖w⁻¹‖ := by
    rw [norm_inv]
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    calc B.effRadius = (B.effRadius⁻¹)⁻¹ := (inv_inv _).symm
      _ < ‖w‖⁻¹ := (inv_lt_inv₀ (inv_pos.mpr B.effRadius_pos) hnw).mpr hw_small
  obtain ⟨_, hwinv, hchart⟩ := B.far_field_chart_eq hnorm_inv
  rw [inv_inv] at hwinv
  refine ⟨hwinv, ?_, ?_⟩
  · rcases hchart with ⟨hsl, k, hev⟩ | ⟨i, hzH, hev⟩
    · have hself : B.f w⁻¹ = B.aInf k • B.gInf w := by simpa using hev.self_of_nhds
      rw [B.isPolar_coe_of_mem_slitPlane hsl, hself,
        mem_zero_infty_smul_of_diagOrAntiDiag (hAinf k)]
    · have hself : B.H i w⁻¹ = B.aInf i • B.gInf w := by simpa using hev.self_of_nhds
      rw [B.isPolar_coe_of_mem_halfStrip hR hzH, hself,
        mem_zero_infty_smul_of_diagOrAntiDiag (hAinf i)]
  · intro hG0 hGinf
    have hnp : ¬ B.IsPolar ((w⁻¹ : ℂ) : OnePoint ℂ) := by
      rcases hchart with ⟨hsl, k, hev⟩ | ⟨i, hzH, hev⟩
      · have hself : B.f w⁻¹ = B.aInf k • B.gInf w := by simpa using hev.self_of_nhds
        rw [B.isPolar_coe_of_mem_slitPlane hsl, hself,
          mem_zero_infty_smul_of_diagOrAntiDiag (hAinf k)]
        exact fun h ↦ h.elim hG0 hGinf
      · have hself : B.H i w⁻¹ = B.aInf i • B.gInf w := by simpa using hev.self_of_nhds
        rw [B.isPolar_coe_of_mem_halfStrip hR hzH, hself,
          mem_zero_infty_smul_of_diagOrAntiDiag (hAinf i)]
        exact fun h ↦ h.elim hG0 hGinf
    rw [quadDiff, coeff_mkSphereQuadDiff_invChart_ne_zero _ _ hw0]
    have hmd_inv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun t : ℂ ↦ B.gInf t⁻¹)
        ({t : ℂ | t ≠ 0} ∩ (Inv.inv ⁻¹' ball (0 : ℂ) B.δInf)) := by
      intro t ht
      have hinv_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u : ℂ ↦ u⁻¹) t :=
        (differentiableAt_inv ht.1).mdifferentiableAt
      have hG_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) B.gInf t⁻¹ :=
        B.G_inf_dev.1.mdifferentiableAt (isOpen_ball.mem_nhds ht.2)
      exact (hG_md.comp t hinv_md).mdifferentiableWithinAt
    have hUinv_o : IsOpen ({t : ℂ | t ≠ 0} ∩ (Inv.inv ⁻¹' ball (0 : ℂ) B.δInf)) :=
      continuousOn_inv₀.isOpen_inter_preimage isOpen_ne isOpen_ball
    have hw_mem_Uinv : w⁻¹ ∈ ({t : ℂ | t ≠ 0} ∩ (Inv.inv ⁻¹' ball (0 : ℂ) B.δInf)) :=
      ⟨inv_ne_zero hw0, by simpa using hwinv⟩
    rcases hchart with ⟨hsl, k, hev⟩ | ⟨i, hzH, hev⟩
    · have hc := B.quadDiff_coeff_eq_f hsl hnp
      rw [quadDiff, coeff_mkSphereQuadDiff_affineChart] at hc
      rw [hc, quadDiffOfDev_congr hev,
        quadDiffOfDev_smul_of_diagOrAntiDiag hUinv_o hmd_inv hw_mem_Uinv
          (by simpa using hGinf) (by simpa using hG0) (hAinf k)]
      exact quadDiffOfDev_comp_inv isOpen_ball B.G_inf_dev.1 hwinv hw0 hGinf
    · have hc := B.quadDiff_coeff_eq_H hR hzH hnp
      rw [quadDiff, coeff_mkSphereQuadDiff_affineChart] at hc
      rw [hc, quadDiffOfDev_congr hev,
        quadDiffOfDev_smul_of_diagOrAntiDiag hUinv_o hmd_inv hw_mem_Uinv
          (by simpa using hGinf) (by simpa using hG0) (hAinf i)]
      exact quadDiffOfDev_comp_inv isOpen_ball B.G_inf_dev.1 hwinv hw0 hGinf

/-- Local meromorphic / holomorphic / ring-pole behavior of `B.quadDiff` at any point `x` outside
the four cone points `B.s i`. -/
lemma quadDiff_local_away_from_cones (h0 : B.aInf 0 = 1) (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i))
    {x : OnePoint ℂ} (hx : ∀ i : Fin 4, x ≠ (B.s i : OnePoint ℂ)) :
    (B.IsPolar x → B.quadDiff.IsStrebelRingPole x 1 ∧ B.quadDiff.MeromorphicAt x ∧
      B.quadDiff.order x = (-2 : ℤ)) ∧
    (¬ B.IsPolar x → B.quadDiff.HolomorphicAt x ∧ B.quadDiff.MeromorphicAt x ∧
      B.quadDiff.order x = (0 : ℤ)) := by
  cases x with
  | infty =>
    have hρ0 : 0 < B.ρInf 0 := B.ρ_inf_pos 0 (mem_ball_self B.δ_inf_pos)
    have hcoeff_inf_ne : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        B.gInf w ≠ ((0 : ℂ) : OnePoint ℂ) → B.gInf w ≠ ∞ →
          B.quadDiff.coeff invChart w = quadDiffOfDev B.gInf w := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (inv_pos.mpr B.effRadius_pos)),
        self_mem_nhdsWithin] with w hw hne
      exact (B.quadDiff_coeff_invChart_far h0 hR hne (by simpa [Metric.mem_ball] using hw)).2.2
    constructor
    · intro hpol
      have hGpol : B.gInf 0 = ((0 : ℂ) : OnePoint ℂ) ∨ B.gInf 0 = ∞ := hpol
      obtain ⟨havoid, g₀, hg₀_an, hg₀_val, hev⟩ :=
        quadDiffOfDev_pole_at_zero_or_infty isOpen_ball B.G_inf_dev (mem_ball_self B.δ_inf_pos)
          hρ0 hGpol
      have hq_ev : B.quadDiff.coeff (chartAt ℂ (∞ : OnePoint ℂ)) =ᶠ[𝓝[≠] (0 : ℂ)]
          fun w ↦ (w - 0) ^ (-2 : ℤ) • g₀ w := by
        rw [OnePoint.chartAt_infty]
        filter_upwards [hcoeff_inf_ne, havoid, hev] with w hc ⟨h0', hinf'⟩ heq
        rw [hc h0' hinf', heq]
      have hmero : B.quadDiff.MeromorphicAt ∞ := by
        rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_infty,
          OnePoint.invChart_infty]
        rw [OnePoint.chartAt_infty] at hq_ev
        exact MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-2, g₀, hg₀_an, hq_ev⟩
      have hring : B.quadDiff.IsStrebelRingPole ∞ 1 :=
        isStrebelRingPole_of_coeff_eventuallyEq zero_lt_one hmero
          (by simpa [OnePoint.chartAt_infty, OnePoint.invChart_infty] using hg₀_an)
          (by
            simp only [OnePoint.chartAt_infty, OnePoint.invChart_infty, hg₀_val]
            push_cast; ring)
          (by simpa [OnePoint.chartAt_infty, OnePoint.invChart_infty] using hq_ev)
      exact ⟨hring, hmero, hring.2.2.1⟩
    · intro hnp
      have hG0 : B.gInf 0 ≠ ((0 : ℂ) : OnePoint ℂ) := fun h ↦ hnp (Or.inl h)
      have hGinf : B.gInf 0 ≠ ∞ := fun h ↦ hnp (Or.inr h)
      obtain ⟨han, hne0⟩ := quadDiffOfDev_analyticAt_ne_zero isOpen_ball B.G_inf_dev
        (mem_ball_self B.δ_inf_pos) hρ0 hGinf hG0
      have hcont : ContinuousAt B.gInf 0 :=
        (B.G_inf_dev.1.mdifferentiableAt (Metric.ball_mem_nhds 0 B.δ_inf_pos)).continuousAt
      have hev_eq : B.quadDiff.coeff invChart =ᶠ[𝓝 (0 : ℂ)] quadDiffOfDev B.gInf := by
        filter_upwards [Metric.ball_mem_nhds 0 (inv_pos.mpr B.effRadius_pos),
          hcont.eventually (isOpen_ne.mem_nhds hG0),
          hcont.eventually (isOpen_ne.mem_nhds hGinf)] with w hw hw0 hwinf
        by_cases h0w : w = 0
        · subst h0w
          rw [quadDiff, coeff_mkSphereQuadDiff_invChart_zero]
          classical simp [quadDiffInfCoeff, hnp]
        · exact (B.quadDiff_coeff_invChart_far h0 hR h0w
            (by simpa [Metric.mem_ball] using hw)).2.2 hw0 hwinf
      have hhol : B.quadDiff.HolomorphicAt ∞ := by
        rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_infty,
          OnePoint.invChart_infty]
        exact han.congr hev_eq.symm
      have hord : B.quadDiff.order ∞ = (0 : ℤ) := by
        rw [QuadraticDifferential.order_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
          _root_.meromorphicOrderAt_congr (nhdsWithin_le_nhds hev_eq), han.meromorphicOrderAt_eq,
          analyticOrderAt_eq_zero.mpr (Or.inr hne0)]
        rfl
      exact ⟨hhol, hhol.meromorphicAt, hord⟩
  | coe z =>
    have hnot_supp : (z : OnePoint ℂ) ∉ g.1.divisor.support := by
      rw [B.support_eq]
      rintro ⟨i, rfl⟩
      exact hx i rfl
    have hρz : 0 < g.1.density z := g.1.density_pos z hnot_supp
    -- Pick the local developing chart `dev` on an open neighborhood `U` of `z`.
    have hchart : ∃ (U : Set ℂ) (dev : ℂ → OnePoint ℂ),
        IsOpen U ∧ z ∈ U ∧ IsSphericalDevMap g.1.density dev U ∧
        (∀ t ∈ U, B.IsPolar (t : OnePoint ℂ) ↔ dev t = ((0 : ℂ) : OnePoint ℂ) ∨ dev t = ∞) ∧
        (∀ t ∈ U, ¬ B.IsPolar (t : OnePoint ℂ) →
          B.quadDiff.coeff affineChart t = quadDiffOfDev dev t) := by
      rcases B.mem_slitPlane_or_halfStrip_or_s z with hsl | ⟨i, hzH⟩ | ⟨i, rfl⟩
      · exact ⟨slitPlaneOf B.s B.u, B.f, isOpen_slitPlaneOf B.s B.u, hsl, B.f_dev,
          fun t ht ↦ B.isPolar_coe_of_mem_slitPlane ht,
          fun t ht hnp ↦ B.quadDiff_coeff_eq_f ht hnp⟩
      · exact ⟨coneHalfStrip (B.s i) (B.u i) B.ε, B.H i,
          isOpen_coneHalfStrip (B.s i) (B.u i) B.ε, hzH, B.H_dev i,
          fun t ht ↦ B.isPolar_coe_of_mem_halfStrip hR ht,
          fun t ht hnp ↦ B.quadDiff_coeff_eq_H hR ht hnp⟩
      · exact absurd rfl (hx i)
    obtain ⟨U, dev, hUo, hzU, hdev, hpol_iff, hcoeff_eq⟩ := hchart
    constructor
    · intro hpol
      have hdpol : dev z = ((0 : ℂ) : OnePoint ℂ) ∨ dev z = ∞ := (hpol_iff z hzU).mp hpol
      obtain ⟨havoid, g₀, hg₀_an, hg₀_val, hev⟩ :=
        quadDiffOfDev_pole_at_zero_or_infty hUo hdev hzU hρz hdpol
      have hq_ev : B.quadDiff.coeff (chartAt ℂ (z : OnePoint ℂ)) =ᶠ[𝓝[≠] z]
          fun w ↦ (w - z) ^ (-2 : ℤ) • g₀ w := by
        rw [OnePoint.chartAt_coe]
        filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hzU), havoid, hev]
          with w hwU ⟨h0', hinf'⟩ heq
        have hnpw : ¬ B.IsPolar (w : OnePoint ℂ) := by
          rw [hpol_iff w hwU]; exact fun h ↦ h.elim h0' hinf'
        rw [hcoeff_eq w hwU hnpw, heq]
      have hmero : B.quadDiff.MeromorphicAt (z : OnePoint ℂ) := by
        rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
        rw [OnePoint.chartAt_coe] at hq_ev
        exact MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-2, g₀, hg₀_an, hq_ev⟩
      have hring : B.quadDiff.IsStrebelRingPole (z : OnePoint ℂ) 1 :=
        isStrebelRingPole_of_coeff_eventuallyEq zero_lt_one hmero
          (by simpa [OnePoint.chartAt_coe, OnePoint.affineChart_coe] using hg₀_an)
          (by
            simp only [OnePoint.chartAt_coe, OnePoint.affineChart_coe, hg₀_val]
            push_cast; ring)
          (by simpa [OnePoint.chartAt_coe, OnePoint.affineChart_coe] using hq_ev)
      exact ⟨hring, hmero, hring.2.2.1⟩
    · intro hnp
      have hd0 : dev z ≠ ((0 : ℂ) : OnePoint ℂ) := fun h ↦ hnp ((hpol_iff z hzU).mpr (Or.inl h))
      have hdinf : dev z ≠ ∞ := fun h ↦ hnp ((hpol_iff z hzU).mpr (Or.inr h))
      obtain ⟨han, hne0⟩ := quadDiffOfDev_analyticAt_ne_zero hUo hdev hzU hρz hdinf hd0
      have hcont : ContinuousAt dev z := (hdev.1.mdifferentiableAt (hUo.mem_nhds hzU)).continuousAt
      have hev_eq : B.quadDiff.coeff affineChart =ᶠ[𝓝 z] quadDiffOfDev dev := by
        filter_upwards [hUo.mem_nhds hzU, hcont.eventually (isOpen_ne.mem_nhds hd0),
          hcont.eventually (isOpen_ne.mem_nhds hdinf)] with w hwU hw0 hwinf
        have hnpw : ¬ B.IsPolar (w : OnePoint ℂ) := by
          rw [hpol_iff w hwU]; exact fun h ↦ h.elim hw0 hwinf
        exact hcoeff_eq w hwU hnpw
      have hhol : B.quadDiff.HolomorphicAt (z : OnePoint ℂ) := by
        rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
        exact han.congr hev_eq.symm
      have hord : B.quadDiff.order (z : OnePoint ℂ) = (0 : ℤ) := by
        rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
          _root_.meromorphicOrderAt_congr (nhdsWithin_le_nhds hev_eq), han.meromorphicOrderAt_eq,
          analyticOrderAt_eq_zero.mpr (Or.inr hne0)]
        rfl
      exact ⟨hhol, hhol.meromorphicAt, hord⟩

/-- Helper relating `B.quadDiff.coeff affineChart (B.s i + exp w)` to `B.fLoc i w` for every
`w` with `w.re < log B.ε` and `B.θ i ≤ w.im < B.θ i + 2π`. -/
private lemma quadDiff_coeff_at_add_exp (hR : ∀ i, IsDiagOrAntiDiagSU2 (B.R i)) (i : Fin 4)
    {w : ℂ} (hre : w.re < Real.log B.ε) (hlo : B.θ i ≤ w.im) (hhi : w.im < B.θ i + 2 * Real.pi)
    (hF0 : B.fLoc i w ≠ ((0 : ℂ) : OnePoint ℂ)) (hFinf : B.fLoc i w ≠ ∞) :
    B.quadDiff.coeff affineChart (B.s i + Complex.exp w) =
      -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (deriv (affineChart ∘ B.fLoc i) w /
          (Complex.exp w * affineChart (B.fLoc i w))) ^ 2 := by
  rcases eq_or_lt_of_le hlo with hθeq | hθlt
  · -- `w.im = B.θ i`: `s i + exp w ∈ coneHalfStrip (B.s i) (B.u i) B.ε`.
    have hzH : B.s i + Complex.exp w ∈ coneHalfStrip (B.s i) (B.u i) B.ε := by
      have hexp : (B.s i + Complex.exp w - B.s i) * star (B.u i) = (Real.exp w.re : ℂ) := by
        rw [add_sub_cancel_left, B.u_eq i, Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
        rw [Complex.ofReal_exp]
        congr 1; apply Complex.ext <;> simp [hθeq]
      change 0 < ((B.s i + Complex.exp w - B.s i) * star (B.u i)).re ∧
        |((B.s i + Complex.exp w - B.s i) * star (B.u i)).im| < B.ε
      rw [hexp]
      exact ⟨by simpa only [Complex.ofReal_re] using Real.exp_pos w.re,
        by simpa only [Complex.ofReal_im, abs_zero] using B.ε_pos⟩
    have hev_F : B.fLoc i =ᶠ[𝓝 w] fun t ↦ B.H i (B.s i + Complex.exp t) := by
      have hopen : IsOpen {t : ℂ | t.re < Real.log B.ε ∧ |t.im - B.θ i| < Real.pi / 4} :=
        (isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
            continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hre, by rw [← hθeq, sub_self, abs_zero]; positivity⟩]
        with t ht
      exact B.F_loc_eq_H i t ht.1 ht.2
    have hself_H : B.fLoc i w = B.H i (B.s i + Complex.exp w) := hev_F.self_of_nhds
    have hH0 : B.H i (B.s i + Complex.exp w) ≠ ((0 : ℂ) : OnePoint ℂ) := hself_H ▸ hF0
    have hHinf : B.H i (B.s i + Complex.exp w) ≠ ∞ := hself_H ▸ hFinf
    have hnp : ¬ B.IsPolar ((B.s i + Complex.exp w : ℂ) : OnePoint ℂ) := by
      rw [B.isPolar_coe_of_mem_halfStrip hR hzH]
      exact fun h ↦ h.elim hH0 hHinf
    rw [B.quadDiff_coeff_eq_H hR hzH hnp,
      ← quadDiffOfDev_comp_add_exp (isOpen_coneHalfStrip (B.s i) (B.u i) B.ε)
        (B.H_dev i).1 hzH hHinf]
    have haff_ev : (affineChart ∘ B.fLoc i) =ᶠ[𝓝 w]
        (affineChart ∘ fun t ↦ B.H i (B.s i + Complex.exp t)) :=
      hev_F.mono fun t ht ↦ by simp only [Function.comp_apply, ht]
    rw [haff_ev.deriv_eq, hself_H]
  · -- `B.θ i < w.im < B.θ i + 2π`: `s i + exp w ∈ slitPlaneOf B.s B.u`.
    have hzS : B.s i + Complex.exp w ∈ slitPlaneOf B.s B.u := B.add_exp_mem_slitPlane hre hθlt hhi
    have hev_F : B.fLoc i =ᶠ[𝓝 w] fun t ↦ B.f (B.s i + Complex.exp t) := by
      have hopen : IsOpen {t : ℂ | t.re < Real.log B.ε ∧ B.θ i < t.im ∧
          t.im < B.θ i + 2 * Real.pi} :=
        (isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const))
      filter_upwards [hopen.mem_nhds ⟨hre, hθlt, hhi⟩] with t ht
      exact B.F_loc_eq_f i t ht.1 ht.2.1 ht.2.2
    have hself_f : B.fLoc i w = B.f (B.s i + Complex.exp w) := hev_F.self_of_nhds
    have hf0 : B.f (B.s i + Complex.exp w) ≠ ((0 : ℂ) : OnePoint ℂ) := hself_f ▸ hF0
    have hfinf : B.f (B.s i + Complex.exp w) ≠ ∞ := hself_f ▸ hFinf
    have hnp : ¬ B.IsPolar ((B.s i + Complex.exp w : ℂ) : OnePoint ℂ) := by
      rw [B.isPolar_coe_of_mem_slitPlane hzS]
      exact fun h ↦ h.elim hf0 hfinf
    rw [B.quadDiff_coeff_eq_f hzS hnp,
      ← quadDiffOfDev_comp_add_exp (isOpen_slitPlaneOf B.s B.u) B.f_dev.1 hzS hfinf]
    have haff_ev : (affineChart ∘ B.fLoc i) =ᶠ[𝓝 w]
        (affineChart ∘ fun t ↦ B.f (B.s i + Complex.exp t)) :=
      hev_F.mono fun t ht ↦ by simp only [Function.comp_apply, ht]
    rw [haff_ev.deriv_eq, hself_f]

/-- Helper: every `z ∈ ball (B.s i) r \ {B.s i}` can be written as `B.s i + exp w` with
`w.re < log r` and `B.θ i ≤ w.im < B.θ i + 2π`. -/
private lemma exists_log_in_cone_strip (i : Fin 4) {r : ℝ}
    {z : ℂ} (hz : z ∈ ball (B.s i) r) (hne : z ≠ B.s i) :
    ∃ w : ℂ, B.s i + Complex.exp w = z ∧ w.re < Real.log r ∧
      B.θ i ≤ w.im ∧ w.im < B.θ i + 2 * Real.pi := by
  have hsub : z - B.s i ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ‖z - B.s i‖ := norm_pos_iff.mpr hsub
  have hnorm_lt : ‖z - B.s i‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  let α₀ : ℝ := Complex.arg (z - B.s i)
  let α : ℝ := if B.θ i ≤ α₀ then α₀ else α₀ + 2 * Real.pi
  have hα_lo : B.θ i ≤ α := by
    by_cases h : B.θ i ≤ α₀
    · simp [α, h]
    · simp only [α, h, ↓reduceIte]
      have := Complex.neg_pi_lt_arg (z - B.s i)
      have := (B.θ_mem i).2
      linarith
  have hα_hi : α < B.θ i + 2 * Real.pi := by
    by_cases h : B.θ i ≤ α₀
    · simp only [α, h, ↓reduceIte]
      have := Complex.arg_le_pi (z - B.s i)
      have := (B.θ_mem i).1
      linarith
    · simp only [α, h, ↓reduceIte]
      push Not at h; linarith
  refine ⟨(Real.log ‖z - B.s i‖ : ℂ) + (α : ℂ) * I, ?_, ?_, ?_, ?_⟩
  · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hnorm_pos]
    have hexp : Complex.exp ((α : ℂ) * I) = Complex.exp ((α₀ : ℂ) * I) := by
      by_cases h : B.θ i ≤ α₀
      · simp [α, h]
      · simp only [α, h, ↓reduceIte]; push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, Complex.norm_mul_exp_arg_mul_I (z - B.s i)]
    ring
  · simpa using Real.log_lt_log hnorm_pos hnorm_lt
  · simpa using hα_lo
  · simpa using hα_hi

/-- At a cone point `B.s i` with anti-diagonal monodromy `B.R i`, `B.quadDiff` is holomorphic with
a simple zero (`order = 1`). -/
lemma quadDiff_at_cone_antiDiag (hR : ∀ j, IsDiagOrAntiDiagSU2 (B.R j))
    {i : Fin 4} (hanti : IsAntiDiagSU2 (B.R i)) :
    B.quadDiff.HolomorphicAt (B.s i : OnePoint ℂ) ∧
      B.quadDiff.order (B.s i : OnePoint ℂ) = (1 : ℤ) := by
  obtain ⟨a, b, hab, hUinv, hnorm_eq⟩ := su2_norm_eq_of_conj_antiDiag (B.U_su2 i) isSU2_one
    (B.U_diag i).1 (B.U_diag i).2.1 (B.U_diag i).2.2 (by simpa using hanti)
  have hF_eq : ∀ w : ℂ, w.re < Real.log (B.r₂ i) →
      B.fLoc i w = su2GL a b hab •
        ((Complex.exp ((((3 : ℕ) : ℂ) / 2) * w) *
          B.K i (B.s i + Complex.exp w) : ℂ) : OnePoint ℂ) := by
    intro w hw
    have h1 : (1 : GL (Fin 2) ℂ) * (B.U i)⁻¹ = su2GL a b hab := hUinv
    rw [one_mul] at h1
    simp only [Nat.cast_ofNat]
    rw [← h1, ← B.U_F_loc_eq i w hw, inv_smul_smul]
  obtain ⟨r₃, hr₃_pos, hr₃_le, Q, hQ_diff, hQs_ne, hQ_eq⟩ :=
    quadDiffOfDev_halfInt_zero_of_norm_eq (by decide : 2 ≤ 3) (B.r₂_pos i) (B.K_diff i)
      (B.K_ne i) hab hnorm_eq hF_eq
  have hr₃_le_ε : r₃ ≤ B.ε := hr₃_le.trans (B.r₂_le i)
  have hev_ball : ∀ z ∈ ball (B.s i) r₃,
      B.quadDiff.coeff affineChart z = (z - B.s i) * Q z := by
    intro z hz
    by_cases hzs : z = B.s i
    · subst hzs; rw [B.quadDiff_coeff_s i, sub_self, zero_mul]
    · obtain ⟨w, hw_eq, hw_re, hw_lo, hw_hi⟩ := B.exists_log_in_cone_strip i hz hzs
      obtain ⟨hFinf, hF0, hval⟩ := hQ_eq w hw_re
      have hre_ε : w.re < Real.log B.ε := lt_of_lt_of_le hw_re (Real.log_le_log hr₃_pos hr₃_le_ε)
      have hcoeff_eq : -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
          (deriv (affineChart ∘ B.fLoc i) w /
            (Complex.exp w * affineChart (B.fLoc i w))) ^ 2 =
          quadDiffOfDev (B.fLoc i) w / (Complex.exp w) ^ 2 := by
        change _ = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
            (deriv (affineChart ∘ B.fLoc i) w / affineChart (B.fLoc i w)) ^ 2 /
          (Complex.exp w) ^ 2
        ring
      rw [← hw_eq, B.quadDiff_coeff_at_add_exp hR i hre_ε hw_lo hw_hi hF0 hFinf, hcoeff_eq, hval,
        pow_one, add_sub_cancel_left]
  have hQ_an : AnalyticAt ℂ Q (B.s i) := hQ_diff.analyticAt (Metric.ball_mem_nhds (B.s i) hr₃_pos)
  have hprod_an : AnalyticAt ℂ (fun z ↦ (z - B.s i) * Q z) (B.s i) :=
    (analyticAt_id.sub analyticAt_const).mul hQ_an
  have hev : B.quadDiff.coeff affineChart =ᶠ[𝓝 (B.s i)] fun z ↦ (z - B.s i) * Q z :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (B.s i) hr₃_pos) hev_ball
  have hhol : B.quadDiff.HolomorphicAt (B.s i : OnePoint ℂ) := by
    rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    exact hprod_an.congr hev.symm
  have hord : B.quadDiff.order (B.s i : OnePoint ℂ) = (1 : ℤ) := by
    rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      _root_.meromorphicOrderAt_congr (nhdsWithin_le_nhds hev)]
    have hsub : _root_.MeromorphicAt (fun z : ℂ ↦ z - B.s i) (B.s i) :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt
    change _root_.meromorphicOrderAt ((fun z : ℂ ↦ z - B.s i) * Q) (B.s i) = (1 : ℤ)
    rw [_root_.meromorphicOrderAt_mul hsub hQ_an.meromorphicAt, meromorphicOrderAt_id_sub_const,
      hQ_an.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr hQs_ne)]
    simp
  exact ⟨hhol, hord⟩

/-- At a cone point `B.s i` with diagonal monodromy `B.R i`, `B.quadDiff` is meromorphic with
a double pole (`order = -2`). -/
lemma quadDiff_at_cone_diag (hR : ∀ j, IsDiagOrAntiDiagSU2 (B.R j))
    {i : Fin 4} (hdiag : IsDiagSU2 (B.R i)) :
    B.quadDiff.MeromorphicAt (B.s i : OnePoint ℂ) ∧
      B.quadDiff.order (B.s i : OnePoint ℂ) = (-2 : ℤ) := by
  obtain ⟨a, b, hab, hUinv, h0⟩ := su2_zero_of_conj_diag (B.U_su2 i) isSU2_one
    (B.U_diag i).1 (B.U_diag i).2.1 (B.U_diag i).2.2 (by simpa using hdiag)
  have hF_eq : ∀ w : ℂ, w.re < Real.log (B.r₂ i) →
      B.fLoc i w = su2GL a b hab •
        ((Complex.exp ((3 / 2 : ℂ) * w) * B.K i (B.s i + Complex.exp w) : ℂ) : OnePoint ℂ) := by
    intro w hw
    have h1 : (1 : GL (Fin 2) ℂ) * (B.U i)⁻¹ = su2GL a b hab := hUinv
    rw [one_mul] at h1
    rw [← h1, ← B.U_F_loc_eq i w hw, inv_smul_smul]
  obtain ⟨r₃, hr₃_pos, hr₃_le, hA_eq, _⟩ :=
    quadDiffOfDev_residue_of_diag_or_antiDiag (B.r₂_pos i) (B.K_diff i) (B.K_ne i) hab h0 hF_eq
  have hr₃_le_ε : r₃ ≤ B.ε := hr₃_le.trans (B.r₂_le i)
  let Φ : ℂ → ℂ := fun z ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
    (((3 / 2 : ℂ) * B.K i z + (z - B.s i) * deriv (B.K i) z) / B.K i z) ^ 2
  have hK_an : AnalyticAt ℂ (B.K i) (B.s i) :=
    (B.K_diff i).analyticAt (Metric.ball_mem_nhds (B.s i) (B.r₂_pos i))
  have hΦ_an : AnalyticAt ℂ Φ (B.s i) := by
    have hnum : AnalyticAt ℂ (fun z ↦ (3 / 2 : ℂ) * B.K i z + (z - B.s i) * deriv (B.K i) z)
        (B.s i) :=
      (analyticAt_const.mul hK_an).add ((analyticAt_id.sub analyticAt_const).mul hK_an.deriv)
    exact analyticAt_const.mul ((hnum.div hK_an (B.K_ne i)).pow 2)
  have hΦ_val : Φ (B.s i) = -(9 / (16 * (Real.pi : ℂ) ^ 2)) := by
    simp only [Φ, sub_self, zero_mul, add_zero, mul_div_cancel_right₀ _ (B.K_ne i)]
    ring
  have hΦ_ne : Φ (B.s i) ≠ 0 := by
    rw [hΦ_val]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact neg_ne_zero.mpr (div_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)))
  have hev : B.quadDiff.coeff affineChart =ᶠ[𝓝[≠] (B.s i)]
      fun z ↦ (z - B.s i) ^ (-2 : ℤ) • Φ z := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (B.s i) hr₃_pos),
      self_mem_nhdsWithin] with z hz hzs
    obtain ⟨w, hw_eq, hw_re, hw_lo, hw_hi⟩ := B.exists_log_in_cone_strip i hz hzs
    obtain ⟨hFinf, hF0, hval⟩ := hA_eq w hw_re
    have hre_ε : w.re < Real.log B.ε := lt_of_lt_of_le hw_re (Real.log_le_log hr₃_pos hr₃_le_ε)
    have hcoeff := B.quadDiff_coeff_at_add_exp hR i hre_ε hw_lo hw_hi hF0 hFinf
    rw [← hw_eq, hcoeff]
    simp only [add_sub_cancel_left, smul_eq_mul, _root_.zpow_neg, zpow_ofNat]
    have hdiv : -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (deriv (affineChart ∘ B.fLoc i) w / (Complex.exp w * affineChart (B.fLoc i w))) ^ 2 =
        ((Complex.exp w) ^ 2)⁻¹ * Φ (B.s i + Complex.exp w) := by
      have hLHS : -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
          (deriv (affineChart ∘ B.fLoc i) w /
            (Complex.exp w * affineChart (B.fLoc i w))) ^ 2 =
          quadDiffOfDev (B.fLoc i) w / (Complex.exp w) ^ 2 := by
        change _ = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
            (deriv (affineChart ∘ B.fLoc i) w / affineChart (B.fLoc i w)) ^ 2 /
          (Complex.exp w) ^ 2
        ring
      rw [hLHS, hval, _root_.zpow_neg, zpow_ofNat]
      simp only [Φ, add_sub_cancel_left]
    exact hdiv
  have hmero : B.quadDiff.MeromorphicAt (B.s i : OnePoint ℂ) := by
    rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    exact MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr ⟨-2, Φ, hΦ_an, hev⟩
  have hord : B.quadDiff.order (B.s i : OnePoint ℂ) = (-2 : ℤ) := by
    rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      _root_.meromorphicOrderAt_congr hev]
    have hsub : _root_.MeromorphicAt (fun z : ℂ ↦ z - B.s i) (B.s i) :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt
    change _root_.meromorphicOrderAt (((fun z : ℂ ↦ z - B.s i) ^ (-2 : ℤ)) • Φ) (B.s i) = (-2 : ℤ)
    rw [_root_.meromorphicOrderAt_smul (hsub.zpow (-2)) hΦ_an.meromorphicAt,
      _root_.meromorphicOrderAt_zpow hsub, meromorphicOrderAt_id_sub_const,
      hΦ_an.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr hΦ_ne)]
    simp
  exact ⟨hmero, hord⟩

end SlitDevAtlas

/-! ### 4. Ruling Out the All-Diagonal Case and Pole/Zero Profile -/

/-- No `SlitDevAtlas g` can have all four cone monodromies diagonal: otherwise `B.quadDiff` would
have double poles at all four cone points and no zeros anywhere, forcing `deg div(q) ≤ -8`,
contradicting `QuadraticDifferential.degree_divisor_sphere = -4`. -/
theorem not_all_diag_slitDevAtlas {g : FourThreePiConeMetric} (A : SlitDevAtlas g)
    (hdiag : ∀ i : Fin 4, IsDiagSU2 (A.R i)) : False := by
  classical
  let B : SlitDevAtlas g := A.conj 1 isSU2_one
  have hB0 : B.aInf 0 = 1 := A.conj_A_inf_zero 1 isSU2_one
  have hBdiag : ∀ i : Fin 4, IsDiagSU2 (B.R i) := fun i ↦ by
    have : B.R i = A.R i := by simp [B]
    rw [this]; exact hdiag i
  have hBR : ∀ i : Fin 4, IsDiagOrAntiDiagSU2 (B.R i) := fun i ↦ Or.inl (hBdiag i)
  have hmero : ∀ x : OnePoint ℂ, B.quadDiff.MeromorphicAt x := fun x ↦ by
    by_cases hx : ∃ i : Fin 4, x = (B.s i : OnePoint ℂ)
    · obtain ⟨i, rfl⟩ := hx
      exact (B.quadDiff_at_cone_diag hBR (hBdiag i)).1
    · push Not at hx
      by_cases hpol : B.IsPolar x
      · exact ((B.quadDiff_local_away_from_cones hB0 hBR hx).1 hpol).2.1
      · exact ((B.quadDiff_local_away_from_cones hB0 hBR hx).2 hpol).2.1
  have hord_le : ∀ x : OnePoint ℂ,
      B.quadDiff.order x ≠ ⊤ ∧ WeilDivisor.coeff B.quadDiff.divisor x ≤ 0 := fun x ↦ by
    rw [QuadraticDifferential.coeff_divisor hmero]
    by_cases hx : ∃ i : Fin 4, x = (B.s i : OnePoint ℂ)
    · obtain ⟨i, rfl⟩ := hx
      have ho := (B.quadDiff_at_cone_diag hBR (hBdiag i)).2
      rw [ho]; exact ⟨by decide, by norm_num⟩
    · push Not at hx
      by_cases hpol : B.IsPolar x
      · have ho := ((B.quadDiff_local_away_from_cones hB0 hBR hx).1 hpol).2.2
        rw [ho]; exact ⟨by decide, by norm_num⟩
      · have ho := ((B.quadDiff_local_away_from_cones hB0 hBR hx).2 hpol).2.2
        rw [ho]; exact ⟨by decide, by norm_num⟩
  have hnt : ∀ x, B.quadDiff.order x ≠ ⊤ := fun x ↦ (hord_le x).1
  have hdeg : WeilDivisor.degree B.quadDiff.divisor = -4 :=
    QuadraticDifferential.degree_divisor_sphere hmero hnt
  let S : Finset (OnePoint ℂ) := Finset.univ.image fun i : Fin 4 ↦ (B.s i : OnePoint ℂ)
  have hS_card : S.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ B.s_inj (OnePoint.coe_injective h)),
      Finset.card_fin]
  have hS_sub : S ⊆ B.quadDiff.divisor.support := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Finsupp.mem_support_iff]
    change WeilDivisor.coeff B.quadDiff.divisor (B.s i : OnePoint ℂ) ≠ 0
    rw [QuadraticDifferential.coeff_divisor hmero, (B.quadDiff_at_cone_diag hBR (hBdiag i)).2]
    decide
  have hdeg_le : WeilDivisor.degree B.quadDiff.divisor ≤ -8 := by
    have hdeg_sum : WeilDivisor.degree B.quadDiff.divisor =
        ∑ x ∈ B.quadDiff.divisor.support, WeilDivisor.coeff B.quadDiff.divisor x := rfl
    rw [hdeg_sum]
    have hsplit := Finset.sum_sdiff hS_sub (f := fun x ↦ WeilDivisor.coeff B.quadDiff.divisor x)
    have hrest_le : ∑ x ∈ B.quadDiff.divisor.support \ S,
        WeilDivisor.coeff B.quadDiff.divisor x ≤ 0 :=
      Finset.sum_nonpos fun x _ ↦ (hord_le x).2
    have hS_sum : ∑ x ∈ S, WeilDivisor.coeff B.quadDiff.divisor x = -8 := by
      have hterm : ∀ x ∈ S, WeilDivisor.coeff B.quadDiff.divisor x = -2 := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rw [QuadraticDifferential.coeff_divisor hmero, (B.quadDiff_at_cone_diag hBR (hBdiag i)).2]
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS_card]
      norm_num
    linarith
  omega

/-- Every `g : FourThreePiConeMetric` with `∞ ∉ g.1.divisor.support` admits a normalized
`SlitDevAtlas g` with `B.aInf 0 = 1` and all four cone monodromies anti-diagonal `SU(2)`. -/
theorem exists_antiDiag_slitDevAtlas (g : FourThreePiConeMetric)
    (hinf : (∞ : OnePoint ℂ) ∉ g.1.divisor.support) :
    ∃ B : SlitDevAtlas g, B.aInf 0 = 1 ∧ ∀ i : Fin 4, IsAntiDiagSU2 (B.R i) := by
  obtain ⟨A⟩ := exists_slitDevAtlas g hinf
  obtain ⟨W, hW, hcase⟩ := exists_su2_conj_four_traceZero A.R A.R_traceZero A.R_prod
  let B : SlitDevAtlas g := A.conj W hW
  have hB0 : B.aInf 0 = 1 := A.conj_A_inf_zero W hW
  rcases hcase with hanti | hdiag
  · exact ⟨B, hB0, hanti⟩
  · exact absurd hdiag (not_all_diag_slitDevAtlas B)

/-- In an all-anti-diagonal `SlitDevAtlas g`, the four cone monodromies cannot all be `± B.R 0`. -/
theorem exists_noncollinear_antiDiag {g : FourThreePiConeMetric} (B : SlitDevAtlas g)
    (hanti : ∀ i : Fin 4, IsAntiDiagSU2 (B.R i)) :
    ∃ i : Fin 4,
      (B.R i : Matrix (Fin 2) (Fin 2) ℂ) ≠ (B.R 0 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (B.R i : Matrix (Fin 2) (Fin 2) ℂ) ≠ -(B.R 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  by_contra h
  push Not at h
  have hcol : ∀ i : Fin 4,
      (B.R i : Matrix (Fin 2) (Fin 2) ℂ) = (B.R 0 : Matrix (Fin 2) (Fin 2) ℂ) ∨
      (B.R i : Matrix (Fin 2) (Fin 2) ℂ) = -(B.R 0 : Matrix (Fin 2) (Fin 2) ℂ) := fun i ↦ by
    by_cases h1 : (B.R i : Matrix (Fin 2) (Fin 2) ℂ) = (B.R 0 : Matrix (Fin 2) (Fin 2) ℂ)
    · exact Or.inl h1
    · exact Or.inr (h i h1)
  obtain ⟨W, hW, hdiag⟩ := exists_su2_conj_all_diag_of_antiDiag_collinear hanti hcol
  exact not_all_diag_slitDevAtlas (B.conj W hW) hdiag

/-- Complete meromorphic, holomorphic, pole-count, residue, and zero-count profile of `B.quadDiff`
for an all-anti-diagonal normalized `SlitDevAtlas g`. -/
theorem SlitDevAtlas.quadDiff_profile {g : FourThreePiConeMetric} (B : SlitDevAtlas g)
    (h0 : B.aInf 0 = 1) (hanti : ∀ i : Fin 4, IsAntiDiagSU2 (B.R i)) :
    (∀ x : OnePoint ℂ, B.quadDiff.MeromorphicAt x) ∧
    (∀ x : OnePoint ℂ, B.quadDiff.order x ≠ ⊤) ∧
    (∀ x : OnePoint ℂ, x ∈ B.quadDiff.poleFinset ↔ B.IsPolar x) ∧
    (∀ x : OnePoint ℂ, x ∉ B.quadDiff.poleFinset → B.quadDiff.HolomorphicAt x) ∧
    (∀ p ∈ B.quadDiff.poleFinset, B.quadDiff.IsStrebelRingPole p 1 ∧ B.quadDiff p = 0) ∧
    (∀ x : OnePoint ℂ, (0 : WithTop ℤ) < B.quadDiff.order x ↔
      ∃ i : Fin 4, x = (B.s i : OnePoint ℂ)) ∧
    B.quadDiff.poleFinset.card = 4 ∧
    {z : OnePoint ℂ | (0 : WithTop ℤ) < B.quadDiff.order z}.ncard = 4 := by
  classical
  have hR : ∀ i : Fin 4, IsDiagOrAntiDiagSU2 (B.R i) := fun i ↦ Or.inr (hanti i)
  have hmero : ∀ x : OnePoint ℂ, B.quadDiff.MeromorphicAt x := fun x ↦ by
    by_cases hx : ∃ i : Fin 4, x = (B.s i : OnePoint ℂ)
    · obtain ⟨i, rfl⟩ := hx; exact (B.quadDiff_at_cone_antiDiag hR (hanti i)).1.meromorphicAt
    · push Not at hx
      by_cases hpol : B.IsPolar x
      · exact ((B.quadDiff_local_away_from_cones h0 hR hx).1 hpol).2.1
      · exact ((B.quadDiff_local_away_from_cones h0 hR hx).2 hpol).2.1
  have hnt : ∀ x : OnePoint ℂ, B.quadDiff.order x ≠ ⊤ := fun x ↦ by
    by_cases hx : ∃ i : Fin 4, x = (B.s i : OnePoint ℂ)
    · obtain ⟨i, rfl⟩ := hx; rw [(B.quadDiff_at_cone_antiDiag hR (hanti i)).2]; decide
    · push Not at hx
      by_cases hpol : B.IsPolar x
      · rw [((B.quadDiff_local_away_from_cones h0 hR hx).1 hpol).2.2]; decide
      · rw [((B.quadDiff_local_away_from_cones h0 hR hx).2 hpol).2.2]; decide
  have hpole_iff : ∀ x : OnePoint ℂ, x ∈ B.quadDiff.poleFinset ↔ B.IsPolar x := fun x ↦ by
    rw [QuadraticDifferential.mem_poleFinset_iff hmero hnt]
    by_cases hx : ∃ i : Fin 4, x = (B.s i : OnePoint ℂ)
    · obtain ⟨i, rfl⟩ := hx
      rw [(B.quadDiff_at_cone_antiDiag hR (hanti i)).2]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (B.not_isPolar_s i)⟩
    · push Not at hx
      by_cases hpol : B.IsPolar x
      · rw [((B.quadDiff_local_away_from_cones h0 hR hx).1 hpol).2.2]
        exact ⟨fun _ ↦ hpol, fun _ ↦ by decide⟩
      · rw [((B.quadDiff_local_away_from_cones h0 hR hx).2 hpol).2.2]
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hpol⟩
  have hhol_off : ∀ x : OnePoint ℂ, x ∉ B.quadDiff.poleFinset → B.quadDiff.HolomorphicAt x := by
    intro x hxP
    have hnp : ¬ B.IsPolar x := fun h ↦ hxP ((hpole_iff x).mpr h)
    by_cases hx : ∃ i : Fin 4, x = (B.s i : OnePoint ℂ)
    · obtain ⟨i, rfl⟩ := hx; exact (B.quadDiff_at_cone_antiDiag hR (hanti i)).1
    · push Not at hx; exact ((B.quadDiff_local_away_from_cones h0 hR hx).2 hnp).1
  have hring : ∀ p ∈ B.quadDiff.poleFinset,
      B.quadDiff.IsStrebelRingPole p 1 ∧ B.quadDiff p = 0 := by
    intro p hp
    have hpol : B.IsPolar p := (hpole_iff p).mp hp
    have hx : ∀ i : Fin 4, p ≠ (B.s i : OnePoint ℂ) := fun i hi ↦ by
      rw [hi] at hpol; exact B.not_isPolar_s i hpol
    exact ⟨((B.quadDiff_local_away_from_cones h0 hR hx).1 hpol).1,
      B.quadDiff_eq_zero_of_isPolar hpol⟩
  have hzero_iff : ∀ x : OnePoint ℂ, (0 : WithTop ℤ) < B.quadDiff.order x ↔
      ∃ i : Fin 4, x = (B.s i : OnePoint ℂ) := fun x ↦ by
    by_cases hx : ∃ i : Fin 4, x = (B.s i : OnePoint ℂ)
    · obtain ⟨i, rfl⟩ := hx
      rw [(B.quadDiff_at_cone_antiDiag hR (hanti i)).2]
      exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ by decide⟩
    · push Not at hx
      by_cases hpol : B.IsPolar x
      · rw [((B.quadDiff_local_away_from_cones h0 hR hx).1 hpol).2.2]
        exact ⟨fun h ↦ absurd h (by decide), fun ⟨i, hi⟩ ↦ absurd hi (hx i)⟩
      · rw [((B.quadDiff_local_away_from_cones h0 hR hx).2 hpol).2.2]
        exact ⟨fun h ↦ absurd h (by decide), fun ⟨i, hi⟩ ↦ absurd hi (hx i)⟩
  let Z : Finset (OnePoint ℂ) := Finset.univ.image fun i : Fin 4 ↦ (B.s i : OnePoint ℂ)
  have hZ_card : Z.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ B.s_inj (OnePoint.coe_injective h)),
      Finset.card_fin]
  have hZ_eq_set : {z : OnePoint ℂ | (0 : WithTop ℤ) < B.quadDiff.order z} =
      (Z : Set (OnePoint ℂ)) := by
    ext x
    change (0 : WithTop ℤ) < B.quadDiff.order x ↔ x ∈ (Z : Set (OnePoint ℂ))
    rw [hzero_iff x]
    simp [Z, eq_comm]
  have hZ_ncard : {z : OnePoint ℂ | (0 : WithTop ℤ) < B.quadDiff.order z}.ncard = 4 := by
    rw [hZ_eq_set, Set.ncard_coe_finset, hZ_card]
  have hP_card : B.quadDiff.poleFinset.card = 4 := by
    have hdeg : WeilDivisor.degree B.quadDiff.divisor = -4 :=
      QuadraticDifferential.degree_divisor_sphere hmero hnt
    have hdisj : Disjoint B.quadDiff.poleFinset Z := Finset.disjoint_left.mpr fun x hxP hxZ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxZ
      exact B.not_isPolar_s i ((hpole_iff _).mp hxP)
    have hsupp : B.quadDiff.divisor.support = B.quadDiff.poleFinset ∪ Z := by
      ext x
      rw [Finsupp.mem_support_iff, Finset.mem_union, hpole_iff]
      change WeilDivisor.coeff B.quadDiff.divisor x ≠ 0 ↔ _
      rw [QuadraticDifferential.coeff_divisor hmero]
      by_cases hx : ∃ i : Fin 4, x = (B.s i : OnePoint ℂ)
      · obtain ⟨i, rfl⟩ := hx
        rw [(B.quadDiff_at_cone_antiDiag hR (hanti i)).2]
        simp [Z]
      · push Not at hx
        have hxZ : x ∉ Z := by
          simp only [Z, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          exact fun i hi ↦ hx i hi.symm
        by_cases hpol : B.IsPolar x
        · rw [((B.quadDiff_local_away_from_cones h0 hR hx).1 hpol).2.2]
          simp [hpol]
        · rw [((B.quadDiff_local_away_from_cones h0 hR hx).2 hpol).2.2]
          simp [hpol, hxZ]
    have hdeg_sum : WeilDivisor.degree B.quadDiff.divisor =
        ∑ x ∈ B.quadDiff.divisor.support, WeilDivisor.coeff B.quadDiff.divisor x := rfl
    rw [hdeg_sum, hsupp, Finset.sum_union hdisj] at hdeg
    have hPsum : ∑ x ∈ B.quadDiff.poleFinset, WeilDivisor.coeff B.quadDiff.divisor x =
        -2 * (B.quadDiff.poleFinset.card : ℤ) := by
      have hterm : ∀ x ∈ B.quadDiff.poleFinset, WeilDivisor.coeff B.quadDiff.divisor x = -2 := by
        intro x hxP
        rw [QuadraticDifferential.coeff_divisor hmero, (hring x hxP).1.2.2.1]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hZsum : ∑ x ∈ Z, WeilDivisor.coeff B.quadDiff.divisor x = 4 := by
      have hterm : ∀ x ∈ Z, WeilDivisor.coeff B.quadDiff.divisor x = 1 := by
        intro x hxZ
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxZ
        rw [QuadraticDifferential.coeff_divisor hmero,
          (B.quadDiff_at_cone_antiDiag hR (hanti i)).2]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hZ_card]; norm_num
    rw [hPsum, hZsum] at hdeg
    omega
  exact ⟨hmero, hnt, hpole_iff, hhol_off, hring, hzero_iff, hP_card, hZ_ncard⟩

end TauCeti.RiemannSurface
