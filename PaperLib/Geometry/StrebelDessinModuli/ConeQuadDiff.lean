module

public import PaperLib.Geometry.StrebelDessinModuli.ConeMonodromy

/-!
# Local Strebel Quadratic Differentials of Spherical Developing Maps

This module defines the local Strebel quadratic differential coefficient
`quadDiffOfDev f z = -(1 / (4 π²)) (f'(z) / f(z))²` associated to a spherical developing map
`f : ℂ → OnePoint ℂ`, characterizes the `SU(2)` transformations preserving it (diagonal and
anti-diagonal matrices), and establishes the local singular expansions at cone points with
equal-norm (`‖a‖² = ‖b‖²`) and diagonal or anti-diagonal (`a = 0 ∨ b = 0`) `SU(2)` monodromy.

All declarations compile under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.StrebelDessinModuli.quadDiffOfDev`: local quadratic differential coefficient
  `-(1 / (4 π²)) (f'(z) / f(z))²` in the standard affine chart on `OnePoint ℂ`.

## Main results

* `PaperLib.Geometry.StrebelDessinModuli.quadDiffOfDev_smul_su2_of_diag_or_antiDiag`: diagonal
  (`b = 0`) and anti-diagonal (`a = 0`) `SU(2)` transformations preserve `quadDiffOfDev`.
* `PaperLib.Geometry.StrebelDessinModuli.su2_diag_or_antiDiag_of_quadDiffOfDev_eq`: conversely,
  any `SU(2)` transformation preserving `quadDiffOfDev f` near a non-polar regular point is
  diagonal or anti-diagonal.
* `PaperLib.Geometry.StrebelDessinModuli.quadDiffOfDev_halfInt_of_norm_eq`: at a cone point with
  half-integer exponent `(n : ℂ) / 2` (`1 ≤ n`) and equal-norm monodromy entries `‖a‖² = ‖b‖²`,
  `quadDiffOfDev F w / (Complex.exp w) ^ 2` factors as
  `(Complex.exp w) ^ ((n : ℤ) - 2) * h (s + Complex.exp w)` with `h` holomorphic near `s` and
  `h s ≠ 0` (and `quadDiffOfDev_halfInt_zero_of_norm_eq` for `2 ≤ n` with
  `(Complex.exp w) ^ (n - 2)`).
* `PaperLib.Geometry.StrebelDessinModuli.quadDiffOfDev_residue_of_diag_or_antiDiag`: at a cone
  point with arbitrary exponent `α : ℂ` and diagonal or anti-diagonal `SU(2)` monodromy
  (`a = 0 ∨ b = 0`), `quadDiffOfDev F w / (Complex.exp w) ^ 2` has quadratic residue
  `-(α ^ 2 / (4 * π ^ 2))` at `s` (giving a double pole when `α ≠ 0`).

## References

* K. Strebel, *Quadratic Differentials*, Ergebnisse der Mathematik und ihrer Grenzgebiete,
  Springer, 1984. DOI: `10.1007/978-3-662-02414-0`.
* A. Eremenko, *Metrics of positive curvature with conic singularities on the sphere*,
  Proceedings of the American Mathematical Society 132 (2004), 3349–3355.
  DOI: `10.1090/s0002-9939-04-07439-8`.
* H. M. Farkas and I. Kra, *Riemann Surfaces*, Graduate Texts in Mathematics, vol. 71,
  Springer, 1992. DOI: `10.1007/978-1-4612-2034-3`.
-/

public noncomputable section

open Complex Filter Function Matrix Metric OnePoint Set Topology
open TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

namespace PaperLib.Geometry.StrebelDessinModuli

/-! ### 1. Local Strebel Quadratic Differential and `SU(2)` Invariance -/

/-- The local Strebel quadratic differential coefficient `-(1 / (4 π²)) (f'(z) / f(z))²`
associated to a spherical developing map `f : ℂ → OnePoint ℂ` in the affine coordinate. -/
@[expose] def quadDiffOfDev (f : ℂ → OnePoint ℂ) (z : ℂ) : ℂ :=
  -(1 / (4 * (Real.pi : ℂ) ^ 2)) * (deriv (affineChart ∘ f) z / affineChart (f z)) ^ 2

private lemma su2_det_identity {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    a * star a - b * (-star b) = 1 := by
  have ha : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have habC : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hab
  rw [Complex.ofReal_add] at habC
  linear_combination ha + hb + habC

private lemma neg_inv_four_pi_sq_ne_zero : -(1 / (4 * (Real.pi : ℂ) ^ 2)) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)))

private lemma su2GL_smul_coe_of_den_ne {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) {w : ℂ}
    (hden : -star b * w + star a ≠ 0) :
    su2GL a b hab • (w : OnePoint ℂ) =
      (((a * w + b) / (-star b * w + star a) : ℂ) : OnePoint ℂ) := by
  simp only [OnePoint.smul_some_eq_ite, su2GL_00, su2GL_01, su2GL_10, su2GL_11, hden, ↓reduceIte]

/-- Diagonal (`b = 0`) and anti-diagonal (`a = 0`) `SU(2)` transformations preserve
`quadDiffOfDev` at every finite nonzero point of `f`. -/
theorem quadDiffOfDev_smul_su2_of_diag_or_antiDiag {f : ℂ → OnePoint ℂ} {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hz : z ∈ U)
    (hinf : f z ≠ ∞) (hzero : f z ≠ ((0 : ℂ) : OnePoint ℂ))
    {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (hdiag : a = 0 ∨ b = 0) :
    quadDiffOfDev (fun t ↦ su2GL a b hab • f t) z = quadDiffOfDev f z := by
  have hfd : DifferentiableAt ℂ (affineChart ∘ f) z := by
    have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) affineChart (f z) :=
      mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas
        (by rwa [OnePoint.affineChart_source])
    exact mdifferentiableAt_iff_differentiableAt.mp
      (haff.comp z (hmd.mdifferentiableAt (hUo.mem_nhds hz)))
  have hfz_ne0 : affineChart (f z) ≠ 0 := by
    cases hx : f z with
    | infty => exact absurd hx hinf
    | coe w =>
      simp only [OnePoint.affineChart_coe]
      exact fun hw ↦ hzero (by rw [hx, hw])
  have hcont : ContinuousAt f z := (hmd.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
  have hev_ne : ∀ᶠ t in 𝓝 z, f t ≠ ∞ ∧ f t ≠ ((0 : ℂ) : OnePoint ℂ) :=
    (hcont.eventually (isOpen_ne.mem_nhds hinf)).and (hcont.eventually (isOpen_ne.mem_nhds hzero))
  rcases hdiag with rfl | rfl
  · -- Anti-diagonal `a = 0`: `su2GL 0 b • w = -b² * w⁻¹`.
    have hb_norm : ‖b‖ = 1 := by
      rw [norm_zero, zero_pow two_ne_zero, zero_add] at hab; nlinarith [norm_nonneg b]
    have hb_ne : b ≠ 0 := by rw [← norm_ne_zero_iff, hb_norm]; norm_num
    have hsb_ne : -star b ≠ 0 := neg_ne_zero.mpr (star_ne_zero.mpr hb_ne)
    let c : ℂ := b / (-star b)
    have hc_ne : c ≠ 0 := div_ne_zero hb_ne hsb_ne
    have hev : (affineChart ∘ fun t ↦ su2GL 0 b hab • f t) =ᶠ[𝓝 z]
        fun t ↦ c * (affineChart (f t))⁻¹ := by
      filter_upwards [hev_ne] with t ⟨htinf, ht0⟩
      cases hx : f t with
      | infty => exact absurd hx htinf
      | coe w =>
        have hw : w ≠ 0 := fun h0 ↦ ht0 (by rw [hx, h0])
        have hden : -star b * w + star (0 : ℂ) ≠ 0 := by simpa using mul_ne_zero hsb_ne hw
        rw [Function.comp_apply, hx, su2GL_smul_coe_of_den_ne hab hden,
          OnePoint.affineChart_coe, OnePoint.affineChart_coe]
        simp only [zero_mul, zero_add, star_zero, add_zero, c]
        field_simp [hsb_ne, hw]
    have hder : deriv (affineChart ∘ fun t ↦ su2GL 0 b hab • f t) z =
        c * (-(deriv (affineChart ∘ f) z) / (affineChart (f z)) ^ 2) := by
      rw [hev.deriv_eq]
      exact ((hfd.hasDerivAt.inv hfz_ne0).const_mul c).deriv
    have hval : affineChart (su2GL 0 b hab • f z) = c * (affineChart (f z))⁻¹ := hev.self_of_nhds
    simp only [quadDiffOfDev, hder, hval]
    congr 1; field_simp [hc_ne, hfz_ne0]
  · -- Diagonal `b = 0`: `su2GL a 0 • w = a² * w`.
    have ha_norm : ‖a‖ = 1 := by
      rw [norm_zero, zero_pow two_ne_zero, add_zero] at hab; nlinarith [norm_nonneg a]
    have ha_ne : a ≠ 0 := by rw [← norm_ne_zero_iff, ha_norm]; norm_num
    have hsa_ne : star a ≠ 0 := star_ne_zero.mpr ha_ne
    let c : ℂ := a / star a
    have hc_ne : c ≠ 0 := div_ne_zero ha_ne hsa_ne
    have hev : (affineChart ∘ fun t ↦ su2GL a 0 hab • f t) =ᶠ[𝓝 z]
        fun t ↦ c * affineChart (f t) := by
      filter_upwards [hev_ne] with t ⟨htinf, _⟩
      cases hx : f t with
      | infty => exact absurd hx htinf
      | coe w =>
        have hden : -star (0 : ℂ) * w + star a ≠ 0 := by simpa using hsa_ne
        rw [Function.comp_apply, hx, su2GL_smul_coe_of_den_ne hab hden,
          OnePoint.affineChart_coe, OnePoint.affineChart_coe]
        simp only [add_zero, star_zero, neg_zero, zero_mul, zero_add, c]
        field_simp [hsa_ne]
    have hder : deriv (affineChart ∘ fun t ↦ su2GL a 0 hab • f t) z =
        c * deriv (affineChart ∘ f) z := by
      rw [hev.deriv_eq]; exact (hfd.hasDerivAt.const_mul c).deriv
    have hval : affineChart (su2GL a 0 hab • f z) = c * affineChart (f z) := hev.self_of_nhds
    simp only [quadDiffOfDev, hder, hval]
    congr 1; field_simp [hc_ne, hfz_ne0]

/-- Conversely, if `su2GL a b hab` preserves `quadDiffOfDev f` near a point `z₀` where `f` is
holomorphic, `f z₀ ∉ {0, ∞}`, `(su2GL a b hab • f) z₀ ∉ {0, ∞}`, and
`deriv (affineChart ∘ f) z₀ ≠ 0`, then `a = 0 ∨ b = 0` (the matrix is diagonal or
anti-diagonal). -/
theorem su2_diag_or_antiDiag_of_quadDiffOfDev_eq {f : ℂ → OnePoint ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hUo : IsOpen U) (hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hz₀ : z₀ ∈ U)
    (hinf : f z₀ ≠ ∞) (hzero : f z₀ ≠ ((0 : ℂ) : OnePoint ℂ))
    (hder_ne : deriv (affineChart ∘ f) z₀ ≠ 0)
    {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (hAinf : su2GL a b hab • f z₀ ≠ ∞) (hAzero : su2GL a b hab • f z₀ ≠ ((0 : ℂ) : OnePoint ℂ))
    (heq : ∀ᶠ z in 𝓝 z₀,
      quadDiffOfDev (fun t ↦ su2GL a b hab • f t) z = quadDiffOfDev f z) :
    a = 0 ∨ b = 0 := by
  let g : ℂ → ℂ := affineChart ∘ f
  have hgd : DifferentiableOn ℂ g (U ∩ f ⁻¹' {∞}ᶜ) := by
    intro z ⟨hzU, hzinf⟩
    have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) affineChart (f z) :=
      mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas
        (by rwa [OnePoint.affineChart_source])
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (haff.comp z (hmd.mdifferentiableAt (hUo.mem_nhds hzU)))).differentiableWithinAt
  have hcont_f : ContinuousAt f z₀ := (hmd.mdifferentiableAt (hUo.mem_nhds hz₀)).continuousAt
  have hU_ev : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ f z ≠ ∞ ∧ f z ≠ ((0 : ℂ) : OnePoint ℂ) := by
    filter_upwards [hUo.mem_nhds hz₀, hcont_f.eventually (isOpen_ne.mem_nhds hinf),
      hcont_f.eventually (isOpen_ne.mem_nhds hzero)] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  have hmem_nhds_inter : ∀ {z : ℂ}, z ∈ U → f z ≠ ∞ → U ∩ f ⁻¹' {∞}ᶜ ∈ 𝓝 z := by
    intro z hzU hzinf
    have hcf : ContinuousAt f z := (hmd.mdifferentiableAt (hUo.mem_nhds hzU)).continuousAt
    filter_upwards [hUo.mem_nhds hzU, hcf.eventually (isOpen_ne.mem_nhds hzinf)] with t ht1 ht2
    exact ⟨ht1, ht2⟩
  have hg_an : AnalyticAt ℂ g z₀ := by
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hU_ev
    have hdiff_ball : DifferentiableOn ℂ g (ball z₀ δ) := fun z hz ↦ by
      have ⟨hzU, hzinf, _⟩ := hδ_sub hz
      exact (hgd.differentiableAt (hmem_nhds_inter hzU hzinf)).differentiableWithinAt
    exact hdiff_ball.analyticAt (Metric.ball_mem_nhds z₀ hδ)
  -- Express `quadDiffOfDev (A • f) z` explicitly via `g z` near `z₀`.
  have hden_ne : -star b * g z₀ + star a ≠ 0 := by
    cases hx : f z₀ with
    | infty => exact absurd hx hinf
    | coe w =>
      intro hd
      apply hAinf
      have hdw : -star b * w + star a = 0 := by simpa [g, hx, OnePoint.affineChart_coe] using hd
      rw [hx]
      simp only [OnePoint.smul_some_eq_ite, su2GL_10, su2GL_11, hdw, ↓reduceIte]
  have hnum_ne : a * g z₀ + b ≠ 0 := by
    cases hx : f z₀ with
    | infty => exact absurd hx hinf
    | coe w =>
      intro h0
      apply hAzero
      have hdw : -star b * w + star a ≠ 0 := by
        simpa [g, hx, OnePoint.affineChart_coe] using hden_ne
      have hw : a * w + b = 0 := by simpa [g, hx, OnePoint.affineChart_coe] using h0
      rw [hx, su2GL_smul_coe_of_den_ne hab hdw, hw, zero_div]
  have hdet : a * star a - b * (-star b) = 1 := su2_det_identity hab
  have hpoly_ev : ∀ᶠ z in 𝓝 z₀,
      ((a * g z + b) * (-star b * g z + star a)) ^ 2 = (g z) ^ 2 := by
    have hcont_g : ContinuousAt g z₀ := hg_an.continuousAt
    have hcont_dg : ContinuousAt (deriv g) z₀ := hg_an.deriv.continuousAt
    filter_upwards [heq, hU_ev, hcont_dg.eventually (isOpen_ne.mem_nhds hder_ne),
      ((continuousAt_const.mul hcont_g).add continuousAt_const).eventually
        (isOpen_ne.mem_nhds hnum_ne),
      ((continuousAt_const.mul hcont_g).add continuousAt_const).eventually
        (isOpen_ne.mem_nhds hden_ne)] with z hqz ⟨hzU, hzinf, hz0⟩ hdg hnz hdz
    have hgz_ne : g z ≠ 0 := by
      cases hx : f z with
      | infty => exact absurd hx hzinf
      | coe w =>
        simp only [g, Function.comp_apply, hx, OnePoint.affineChart_coe]
        exact fun hw ↦ hz0 (by rw [hx, hw])
    have hev_mob : (affineChart ∘ fun t ↦ su2GL a b hab • f t) =ᶠ[𝓝 z]
        fun t ↦ (a * g t + b) / (-star b * g t + star a) := by
      have hcf := (hmd.mdifferentiableAt (hUo.mem_nhds hzU)).continuousAt
      have hcg := (hgd.differentiableAt (hmem_nhds_inter hzU hzinf)).continuousAt
      filter_upwards [hcf.eventually (isOpen_ne.mem_nhds hzinf),
        ((continuousAt_const.mul hcg).add continuousAt_const).eventually
          (isOpen_ne.mem_nhds hdz)] with t htinf htden
      cases hx : f t with
      | infty => exact absurd hx htinf
      | coe w =>
        have hdw : -star b * w + star a ≠ 0 := by
          simpa [g, hx, OnePoint.affineChart_coe] using htden
        rw [Function.comp_apply, hx, su2GL_smul_coe_of_den_ne hab hdw, OnePoint.affineChart_coe]
        simp [g, hx, OnePoint.affineChart_coe]
    have hgz_d : HasDerivAt g (deriv g z) z :=
      (hgd.differentiableAt (hmem_nhds_inter hzU hzinf)).hasDerivAt
    have hder_mob : deriv (affineChart ∘ fun t ↦ su2GL a b hab • f t) z =
        deriv g z / (-star b * g z + star a) ^ 2 := by
      rw [hev_mob.deriv_eq]
      have h1 : HasDerivAt (fun t ↦ (a * g t + b) / (-star b * g t + star a))
          ((a * deriv g z * (-star b * g z + star a) -
            (a * g z + b) * (-star b * deriv g z)) / (-star b * g z + star a) ^ 2) z :=
        ((hgz_d.const_mul a).add_const b).div
          ((hgz_d.const_mul (-star b)).add_const (star a)) hdz
      rw [h1.deriv]; congr 1; linear_combination deriv g z * hdet
    have hval_mob : affineChart (su2GL a b hab • f z) = (a * g z + b) / (-star b * g z + star a) :=
      hev_mob.self_of_nhds
    simp only [quadDiffOfDev] at hqz
    have hsq_eq := mul_left_cancel₀ neg_inv_four_pi_sq_ne_zero hqz
    rw [hder_mob, hval_mob] at hsq_eq
    change ((deriv g z / (-star b * g z + star a) ^ 2) /
        ((a * g z + b) / (-star b * g z + star a))) ^ 2 = (deriv g z / g z) ^ 2 at hsq_eq
    have hsimp : (deriv g z / (-star b * g z + star a) ^ 2) /
        ((a * g z + b) / (-star b * g z + star a)) =
        deriv g z / ((a * g z + b) * (-star b * g z + star a)) := by
      field_simp [hdz, hnz]
    rw [hsimp, div_pow, div_pow] at hsq_eq
    have hdg2 : deriv g z ^ 2 ≠ 0 := pow_ne_zero 2 hdg
    have hprod_ne : ((a * g z + b) * (-star b * g z + star a)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero hnz hdz)
    have hgz2 : g z ^ 2 ≠ 0 := pow_ne_zero 2 hgz_ne
    have hcross := (div_eq_div_iff hprod_ne hgz2).mp hsq_eq
    exact (mul_left_cancel₀ hdg2 (by linear_combination hcross)).symm
  let Q : ℂ → ℂ := fun w ↦ (a * w + b) * (-star b * w + star a)
  have hQ_sub_or_add : (∀ᶠ z in 𝓝 z₀, Q (g z) = g z) ∨ (∀ᶠ z in 𝓝 z₀, Q (g z) = -g z) := by
    have h0 := hpoly_ev.self_of_nhds
    have hfac : (Q (g z₀) - g z₀) * (Q (g z₀) + g z₀) = 0 := by linear_combination h0
    have hgz0_ne : g z₀ ≠ 0 := by
      cases hx : f z₀ with
      | infty => exact absurd hx hinf
      | coe w =>
        simp only [g, Function.comp_apply, hx, OnePoint.affineChart_coe]
        exact fun hw ↦ hzero (by rw [hx, hw])
    have hQ_cont : ContinuousAt (fun z ↦ Q (g z)) z₀ :=
      (((continuousAt_const.mul hg_an.continuousAt).add continuousAt_const).mul
        ((continuousAt_const.mul hg_an.continuousAt).add continuousAt_const))
    rcases mul_eq_zero.mp hfac with hminus | hplus
    · left
      have hne_add : Q (g z₀) + g z₀ ≠ 0 := by
        have hQ0 : Q (g z₀) = g z₀ := sub_eq_zero.mp hminus
        rw [hQ0]; intro h2; apply hgz0_ne; linear_combination (1 / 2 : ℂ) * h2
      filter_upwards [hpoly_ev, (hQ_cont.add hg_an.continuousAt).eventually
        (isOpen_ne.mem_nhds hne_add)] with z hz hne
      have hfz : (Q (g z) - g z) * (Q (g z) + g z) = 0 := by linear_combination hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfz).resolve_right hne)
    · right
      have hne_sub : Q (g z₀) - g z₀ ≠ 0 := by
        have hQ0 : Q (g z₀) = -g z₀ := eq_neg_of_add_eq_zero_left hplus
        rw [hQ0]; intro h2; apply hgz0_ne; linear_combination -(1 / 2 : ℂ) * h2
      filter_upwards [hpoly_ev, (hQ_cont.sub hg_an.continuousAt).eventually
        (isOpen_ne.mem_nhds hne_sub)] with z hz hne
      have hfz : (Q (g z) - g z) * (Q (g z) + g z) = 0 := by linear_combination hz
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfz).resolve_left hne)
  have hQ_deg2 : ∀ σ : ℂ, (∀ᶠ z in 𝓝 z₀, Q (g z) = σ * g z) → a * star b = 0 := by
    intro σ hσ
    let c₂ : ℂ := -a * star b
    let c₁ : ℂ := a * star a - b * star b - σ
    let c₀ : ℂ := b * star a
    have hpoly : ∀ᶠ z in 𝓝 z₀, c₂ * (g z) ^ 2 + c₁ * g z + c₀ = 0 := by
      filter_upwards [hσ] with z hz
      simp only [c₂, c₁, c₀]; simp only [Q] at hz; linear_combination hz
    have hlin : ∀ᶠ z in 𝓝 z₀, 2 * c₂ * g z + c₁ = 0 := by
      have hev_d := hpoly.eventually_nhds
      filter_upwards [hev_d, hg_an.eventually_analyticAt,
        hg_an.deriv.continuousAt.eventually (isOpen_ne.mem_nhds hder_ne)] with z hzp hga hdg
      have hevq : (fun t ↦ c₂ * (g t) ^ 2 + c₁ * g t + c₀) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := hzp
      have hder0 : deriv (fun t ↦ c₂ * (g t) ^ 2 + c₁ * g t + c₀) z = 0 := by
        rw [hevq.deriv_eq, deriv_const]
      have hgd_z := hga.differentiableAt.hasDerivAt
      have hder_calc : deriv (fun t ↦ c₂ * (g t) ^ 2 + c₁ * g t + c₀) z =
          (2 * c₂ * g z + c₁) * deriv g z := by
        have h1 : HasDerivAt (fun t ↦ c₂ * (g t) ^ 2 + c₁ * g t + c₀)
            (c₂ * ((2 : ℕ) * g z ^ (2 - 1) * deriv g z) + c₁ * deriv g z) z :=
          (((hgd_z.pow 2).const_mul c₂).add (hgd_z.const_mul c₁)).add_const c₀
        rw [h1.deriv]; push_cast; ring
      rw [hder_calc] at hder0
      exact (mul_eq_zero.mp hder0).resolve_right hdg
    have hevl : (fun t ↦ 2 * c₂ * g t + c₁) =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℂ) := hlin
    have hder2 : deriv (fun t ↦ 2 * c₂ * g t + c₁) z₀ = 0 := by
      rw [hevl.deriv_eq, deriv_const]
    have hder2_calc : deriv (fun t ↦ 2 * c₂ * g t + c₁) z₀ = 2 * c₂ * deriv g z₀ := by
      have h1 : HasDerivAt (fun t ↦ 2 * c₂ * g t + c₁) (2 * c₂ * deriv g z₀) z₀ :=
        (hg_an.differentiableAt.hasDerivAt.const_mul (2 * c₂)).add_const c₁
      rw [h1.deriv]
    rw [hder2_calc] at hder2
    have hc₂0 : c₂ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hder2).resolve_right hder_ne)).resolve_left two_ne_zero
    simpa [c₂] using hc₂0
  have hab0 : a * star b = 0 := by
    rcases hQ_sub_or_add with h1 | h2
    · exact hQ_deg2 1 (by simpa using h1)
    · exact hQ_deg2 (-1) (by simpa using h2)
  rcases mul_eq_zero.mp hab0 with ha0 | hsb0
  · exact Or.inl ha0
  · exact Or.inr (star_eq_zero.mp hsb0)

/-! ### 2. Local Cone-Point Expansions under Equal-Norm and Diagonal `SU(2)` Monodromy -/

/-- At a cone point `s` with half-integer exponent `(n : ℂ) / 2` (`1 ≤ n`) and equal-norm `SU(2)`
matrix entries (`‖a‖² = ‖b‖²`), the local `z`-coordinate quadratic differential
`quadDiffOfDev F w / (Complex.exp w) ^ 2` factors on a punctured neighborhood of `s` as
`(Complex.exp w) ^ ((n : ℤ) - 2) * h (s + Complex.exp w)`, where `h` is holomorphic on `ball s r₃`
and `h s ≠ 0` (yielding a simple pole for `n = 1`, regularity for `n = 2`, and a zero of order
`n - 2` for `n ≥ 3`). -/
theorem quadDiffOfDev_halfInt_of_norm_eq {n : ℕ} (hn : 1 ≤ n)
    {s : ℂ} {r₂ : ℝ} (hr₂ : 0 < r₂)
    {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K (ball s r₂)) (hKs : K s ≠ 0)
    {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (heq_norm : ‖a‖ ^ 2 = ‖b‖ ^ 2)
    {F : ℂ → OnePoint ℂ}
    (hF : ∀ w : ℂ, w.re < Real.log r₂ →
      F w = su2GL a b hab •
        ((Complex.exp (((n : ℂ) / 2) * w) * K (s + Complex.exp w) : ℂ) : OnePoint ℂ)) :
    ∃ r₃ > 0, r₃ ≤ r₂ ∧ ∃ h : ℂ → ℂ,
      DifferentiableOn ℂ h (ball s r₃) ∧ h s ≠ 0 ∧
      ∀ w : ℂ, w.re < Real.log r₃ →
        F w ≠ ∞ ∧ F w ≠ ((0 : ℂ) : OnePoint ℂ) ∧
        quadDiffOfDev F w / (Complex.exp w) ^ 2 =
          (Complex.exp w) ^ ((n : ℤ) - 2) * h (s + Complex.exp w) := by
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  have ha_sq : ‖a‖ ^ 2 = 1 / 2 := by linarith
  have hb_sq : ‖b‖ ^ 2 = 1 / 2 := by linarith
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at ha_sq; norm_num at ha_sq
  have hb_ne : b ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hb_sq; norm_num at hb_sq
  have hdet : a * star a - b * (-star b) = 1 := su2_det_identity hab
  have hcancel_lin : a * star a - b * star b = 0 := by
    have ha : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [ha, hb, heq_norm, sub_self]
  let D : ℂ → ℂ := fun z ↦ b * star a - a * star b * (z - s) ^ n * (K z) ^ 2
  have hD_diff : DifferentiableOn ℂ D (ball s r₂) :=
    (differentiableOn_const _).sub
      (((differentiableOn_const _).mul ((differentiableOn_id.sub_const s).pow n)).mul (hK.pow 2))
  have hDs : D s = b * star a := by simp [D, hn_ne]
  have hDs_ne : D s ≠ 0 := by rw [hDs]; exact mul_ne_zero hb_ne (star_ne_zero.mpr ha_ne)
  -- Pick `r₃ ∈ (0, r₂]` so `D z ≠ 0` and `‖(z - s)^(n/2) * K z‖ < 1/2` on `ball s r₃`.
  have hK_cont : ContinuousAt K s := (hK.differentiableAt (Metric.ball_mem_nhds s hr₂)).continuousAt
  have hD_cont : ContinuousAt D s :=
    (hD_diff.differentiableAt (Metric.ball_mem_nhds s hr₂)).continuousAt
  have hev_small : ∀ᶠ z in 𝓝 s, D z ≠ 0 ∧ ‖z - s‖ ^ n * ‖K z‖ ^ 2 < 1 / 4 := by
    refine (hD_cont.eventually (isOpen_ne.mem_nhds hDs_ne)).and ?_
    have hcont0 : ContinuousAt (fun z : ℂ ↦ ‖z - s‖ ^ n * ‖K z‖ ^ 2) s :=
      (((continuous_id.sub continuous_const).norm.pow n).continuousAt).mul
        ((hK_cont.norm).pow 2)
    exact hcont0.eventually (Iio_mem_nhds (by simp [hn_ne]))
  obtain ⟨r₃', hr₃'_pos, hr₃'⟩ := Metric.eventually_nhds_iff.mp hev_small
  let r₃ : ℝ := min r₂ r₃'
  have hr₃_pos : 0 < r₃ := lt_min hr₂ hr₃'_pos
  have hr₃_le : r₃ ≤ r₂ := min_le_left _ _
  let h : ℂ → ℂ := fun z ↦
    -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      (((n : ℂ) / 2) * K z + (z - s) * deriv K z) ^ 2 / (D z) ^ 2
  have hh_diff : DifferentiableOn ℂ h (ball s r₃) := by
    have hK3 := hK.mono (Metric.ball_subset_ball hr₃_le)
    have hD3 := hD_diff.mono (Metric.ball_subset_ball hr₃_le)
    refine ((differentiableOn_const _).mul
      ((((differentiableOn_const _).mul hK3).add
        ((differentiableOn_id.sub_const s).mul (hK3.deriv isOpen_ball))).pow 2)).div
      (hD3.pow 2) fun z hz ↦ pow_ne_zero 2 (hr₃' (Metric.ball_subset_ball (min_le_right _ _) hz)).1
  have hh_s_ne : h s ≠ 0 := by
    simp only [h, sub_self, zero_mul, add_zero]
    have h2 : (((n : ℂ) / 2) * K s) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (div_ne_zero hnC_ne two_ne_zero) hKs)
    exact div_ne_zero (mul_ne_zero neg_inv_four_pi_sq_ne_zero h2) (pow_ne_zero 2 hDs_ne)
  refine ⟨r₃, hr₃_pos, hr₃_le, h, hh_diff, hh_s_ne, ?_⟩
  intro w hw
  let u : ℂ → ℂ := fun t ↦ Complex.exp (((n : ℂ) / 2) * t) * K (s + Complex.exp t)
  have hz_ball : s + Complex.exp w ∈ ball s r₃ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hr₃_pos)
  have hu_sq_norm : ‖u w‖ ^ 2 < 1 / 4 := by
    have h1 : ‖u w‖ ^ 2 = ‖s + Complex.exp w - s‖ ^ n * ‖K (s + Complex.exp w)‖ ^ 2 := by
      simp only [u, add_sub_cancel_left, norm_mul, Complex.norm_exp, mul_pow]
      have hre : (((n : ℂ) / 2) * w).re = ((n : ℝ) / 2) * w.re := by simp
      rw [hre, sq, ← Real.exp_add,
        show ((n : ℝ) / 2) * w.re + ((n : ℝ) / 2) * w.re = (n : ℝ) * w.re by ring,
        Real.exp_nat_mul]
    rw [h1]
    exact (hr₃' (Metric.ball_subset_ball (min_le_right _ _) hz_ball)).2
  have hu_lt1 : ‖u w‖ < 1 := by nlinarith [norm_nonneg (u w)]
  have hden_ne : -star b * u w + star a ≠ 0 := by
    intro h0
    have h1 : star a = star b * u w := by linear_combination h0
    have h2 : ‖star a‖ ^ 2 = ‖star b‖ ^ 2 * ‖u w‖ ^ 2 := by rw [h1, norm_mul, mul_pow]
    rw [norm_star, norm_star, ha_sq, hb_sq] at h2
    nlinarith
  have hnum_ne : a * u w + b ≠ 0 := by
    intro h0
    have h1 : b = -a * u w := by linear_combination h0
    have h2 : ‖b‖ ^ 2 = ‖a‖ ^ 2 * ‖u w‖ ^ 2 := by rw [h1, norm_mul, norm_neg, mul_pow]
    rw [ha_sq, hb_sq] at h2
    nlinarith
  have hFw_eq : F w = (((a * u w + b) / (-star b * u w + star a) : ℂ) : OnePoint ℂ) := by
    rw [hF w (lt_of_lt_of_le hw (Real.log_le_log hr₃_pos hr₃_le))]
    exact su2GL_smul_coe_of_den_ne hab hden_ne
  refine ⟨by rw [hFw_eq]; exact OnePoint.coe_ne_infty _,
    by rw [hFw_eq]; intro h0; exact div_ne_zero hnum_ne hden_ne (OnePoint.coe_injective h0), ?_⟩
  -- Compute `deriv (affineChart ∘ F) w`.
  have hu_der : HasDerivAt u
      (Complex.exp (((n : ℂ) / 2) * w) *
        (((n : ℂ) / 2) * K (s + Complex.exp w) +
          Complex.exp w * deriv K (s + Complex.exp w))) w := by
    have hKd := (hK.differentiableAt (isOpen_ball.mem_nhds
      (Metric.ball_subset_ball hr₃_le hz_ball))).hasDerivAt
    have h1 : HasDerivAt (fun t : ℂ ↦ Complex.exp (((n : ℂ) / 2) * t))
        (((n : ℂ) / 2) * Complex.exp (((n : ℂ) / 2) * w)) w := by
      refine ((Complex.hasDerivAt_exp (((n : ℂ) / 2) * w)).comp w
        ((hasDerivAt_id w).const_mul ((n : ℂ) / 2))).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t : ℂ ↦ K (s + Complex.exp t))
        (deriv K (s + Complex.exp w) * Complex.exp w) w :=
      hKd.comp w ((Complex.hasDerivAt_exp w).const_add s)
    refine (h1.mul h2).congr_deriv ?_; ring
  have hev_aff : (affineChart ∘ F) =ᶠ[𝓝 w]
      fun t ↦ (a * u t + b) / (-star b * u t + star a) := by
    have hu_cont : ContinuousAt u w := hu_der.continuousAt
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (lt_of_lt_of_le hw (Real.log_le_log hr₃_pos hr₃_le)),
      ((continuousAt_const.mul hu_cont).add continuousAt_const).eventually
        (isOpen_ne.mem_nhds hden_ne)] with t ht htd
    rw [Function.comp_apply, hF t ht, su2GL_smul_coe_of_den_ne hab htd, OnePoint.affineChart_coe]
  have hder_F : deriv (affineChart ∘ F) w =
      (Complex.exp (((n : ℂ) / 2) * w) *
        (((n : ℂ) / 2) * K (s + Complex.exp w) +
          Complex.exp w * deriv K (s + Complex.exp w))) /
        (-star b * u w + star a) ^ 2 := by
    rw [hev_aff.deriv_eq]
    let u' : ℂ := Complex.exp (((n : ℂ) / 2) * w) *
      (((n : ℂ) / 2) * K (s + Complex.exp w) + Complex.exp w * deriv K (s + Complex.exp w))
    have hq : HasDerivAt (fun t ↦ (a * u t + b) / (-star b * u t + star a))
        ((a * u' * (-star b * u w + star a) - (a * u w + b) * (-star b * u')) /
          (-star b * u w + star a) ^ 2) w :=
      ((hu_der.const_mul a).add_const b).div
        ((hu_der.const_mul (-star b)).add_const (star a)) hden_ne
    rw [hq.deriv]; congr 1
    linear_combination u' * hdet
  have hval_F : affineChart (F w) = (a * u w + b) / (-star b * u w + star a) :=
    hev_aff.self_of_nhds
  have hexp_sq : (Complex.exp (((n : ℂ) / 2) * w)) ^ 2 = (Complex.exp w) ^ n := by
    rw [sq, ← Complex.exp_add,
      show ((n : ℂ) / 2) * w + ((n : ℂ) / 2) * w = (n : ℕ) * w by ring,
      Complex.exp_nat_mul]
  have hprod_D : (a * u w + b) * (-star b * u w + star a) = D (s + Complex.exp w) := by
    have hu2 : (u w) ^ 2 = (Complex.exp w) ^ n * (K (s + Complex.exp w)) ^ 2 := by
      simp only [u, mul_pow, hexp_sq]
    simp only [D, add_sub_cancel_left]
    linear_combination u w * hcancel_lin - a * star b * hu2
  have hDne : D (s + Complex.exp w) ≠ 0 := by
    rw [← hprod_D]; exact mul_ne_zero hnum_ne hden_ne
  have hexp_ne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  have hqd : quadDiffOfDev F w =
      -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        (Complex.exp (((n : ℂ) / 2) * w) *
          (((n : ℂ) / 2) * K (s + Complex.exp w) +
            Complex.exp w * deriv K (s + Complex.exp w)) /
          D (s + Complex.exp w)) ^ 2 := by
    rw [quadDiffOfDev, hder_F, hval_F]
    congr 1
    rw [← hprod_D]
    field_simp [hden_ne, hnum_ne]
  have hzpow : (Complex.exp w) ^ n / (Complex.exp w) ^ 2 = (Complex.exp w) ^ ((n : ℤ) - 2) := by
    rw [zpow_sub₀ hexp_ne, zpow_natCast, zpow_ofNat]
  rw [hqd, div_pow, mul_pow, hexp_sq]
  simp only [h, add_sub_cancel_left]
  rw [← hzpow]
  field_simp [hexp_ne, hDne]

/-- Specialization of `quadDiffOfDev_halfInt_of_norm_eq` to exponents `(n : ℂ) / 2` with `2 ≤ n`:
`quadDiffOfDev F w / (Complex.exp w) ^ 2 = (Complex.exp w) ^ (n - 2) * h (s + Complex.exp w)`,
giving a holomorphic function on `ball s r₃` with a zero of order `n - 2` at `s`. -/
theorem quadDiffOfDev_halfInt_zero_of_norm_eq {n : ℕ} (hn : 2 ≤ n)
    {s : ℂ} {r₂ : ℝ} (hr₂ : 0 < r₂)
    {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K (ball s r₂)) (hKs : K s ≠ 0)
    {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (heq_norm : ‖a‖ ^ 2 = ‖b‖ ^ 2)
    {F : ℂ → OnePoint ℂ}
    (hF : ∀ w : ℂ, w.re < Real.log r₂ →
      F w = su2GL a b hab •
        ((Complex.exp (((n : ℂ) / 2) * w) * K (s + Complex.exp w) : ℂ) : OnePoint ℂ)) :
    ∃ r₃ > 0, r₃ ≤ r₂ ∧ ∃ h : ℂ → ℂ,
      DifferentiableOn ℂ h (ball s r₃) ∧ h s ≠ 0 ∧
      ∀ w : ℂ, w.re < Real.log r₃ →
        F w ≠ ∞ ∧ F w ≠ ((0 : ℂ) : OnePoint ℂ) ∧
        quadDiffOfDev F w / (Complex.exp w) ^ 2 =
          (Complex.exp w) ^ (n - 2) * h (s + Complex.exp w) := by
  obtain ⟨r₃, hr₃, hr₃_le, h, hh_diff, hhs, hw⟩ :=
    quadDiffOfDev_halfInt_of_norm_eq (by omega) hr₂ hK hKs hab heq_norm hF
  refine ⟨r₃, hr₃, hr₃_le, h, hh_diff, hhs, fun w hre ↦ ?_⟩
  obtain ⟨hinf, h0, hq⟩ := hw w hre
  refine ⟨hinf, h0, ?_⟩
  rwa [show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast] at hq

/-- At a cone point `s` with arbitrary exponent `α : ℂ` and diagonal or anti-diagonal `SU(2)`
monodromy (`a = 0 ∨ b = 0`), `quadDiffOfDev F w / (Complex.exp w) ^ 2` admits a Laurent factor
`(Complex.exp w) ^ (-2 : ℤ) * Φ (s + Complex.exp w)` whose quadratic residue `Φ s` equals
`-(α ^ 2 / (4 * π ^ 2))` (a double pole when `α ≠ 0`). -/
theorem quadDiffOfDev_residue_of_diag_or_antiDiag {α s : ℂ} {r₂ : ℝ} (hr₂ : 0 < r₂)
    {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K (ball s r₂)) (hKs : K s ≠ 0)
    {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (hdiag : a = 0 ∨ b = 0)
    {F : ℂ → OnePoint ℂ}
    (hF : ∀ w : ℂ, w.re < Real.log r₂ →
      F w = su2GL a b hab •
        ((Complex.exp (α * w) * K (s + Complex.exp w) : ℂ) : OnePoint ℂ)) :
    ∃ r₃ > 0, r₃ ≤ r₂ ∧
      (∀ w : ℂ, w.re < Real.log r₃ →
        F w ≠ ∞ ∧ F w ≠ ((0 : ℂ) : OnePoint ℂ) ∧
        quadDiffOfDev F w / (Complex.exp w) ^ 2 =
          (Complex.exp w) ^ (-2 : ℤ) *
            (-(1 / (4 * (Real.pi : ℂ) ^ 2)) *
              ((α * K (s + Complex.exp w) +
                Complex.exp w * deriv K (s + Complex.exp w)) / K (s + Complex.exp w)) ^ 2)) ∧
      Tendsto (fun z : ℂ ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
          ((α * K z + (z - s) * deriv K z) / K z) ^ 2)
        (𝓝 s) (𝓝 (-(α ^ 2 / (4 * (Real.pi : ℂ) ^ 2)))) := by
  have hK_cont : ContinuousAt K s := (hK.differentiableAt (Metric.ball_mem_nhds s hr₂)).continuousAt
  obtain ⟨r₃', hr₃'_pos, hr₃'⟩ := Metric.eventually_nhds_iff.mp
    (hK_cont.eventually (isOpen_ne.mem_nhds hKs))
  let r₃ : ℝ := min r₂ r₃'
  have hr₃_pos : 0 < r₃ := lt_min hr₂ hr₃'_pos
  have hr₃_le : r₃ ≤ r₂ := min_le_left _ _
  let U : Set ℂ := {t : ℂ | t.re < Real.log r₃}
  have hUo : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  let u : ℂ → ℂ := fun t ↦ Complex.exp (α * t) * K (s + Complex.exp t)
  let f₀ : ℂ → OnePoint ℂ := fun t ↦ (u t : OnePoint ℂ)
  have hu_diff : DifferentiableOn ℂ u U := by
    intro t ht
    have htz : s + Complex.exp t ∈ ball s r₂ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      exact ((Real.exp_lt_exp.mpr ht).trans_eq (Real.exp_log hr₃_pos)).trans_le hr₃_le
    have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.exp (α * x)) t :=
      (Complex.differentiableAt_exp).comp t ((differentiableAt_id).const_mul α)
    have h2 : DifferentiableAt ℂ (fun x : ℂ ↦ K (s + Complex.exp x)) t :=
      (hK.differentiableAt (isOpen_ball.mem_nhds htz)).comp t
        ((Complex.differentiableAt_exp).const_add s)
    exact (h1.mul h2).differentiableWithinAt
  have hf₀_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f₀ U := fun t ht ↦
    (((OnePoint.contMDiff_coe (𝕜 := ℂ) _).mdifferentiableAt (by simp)).comp t
      (hu_diff.differentiableAt (hUo.mem_nhds ht)).mdifferentiableAt).mdifferentiableWithinAt
  refine ⟨r₃, hr₃_pos, hr₃_le, ?_, ?_⟩
  · intro w hw
    have hz_ball : s + Complex.exp w ∈ ball s r₃ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log hr₃_pos)
    have hKz_ne : K (s + Complex.exp w) ≠ 0 :=
      hr₃' (Metric.ball_subset_ball (min_le_right _ _) hz_ball)
    have hu_ne : u w ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hKz_ne
    have hprod_sq : ((a * u w + b) * (-star b * u w + star a)) ^ 2 = (u w) ^ 2 := by
      rcases hdiag with rfl | rfl
      · have hb_sq : b * star b = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [norm_zero, zero_pow two_ne_zero, zero_add] at hab; exact_mod_cast hab
        have : (0 * u w + b) * (-star b * u w + star 0) = -(b * star b) * u w := by simp; ring
        rw [this, hb_sq]; ring
      · have ha_sq : a * star a = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [norm_zero, zero_pow two_ne_zero, add_zero] at hab; exact_mod_cast hab
        have : (a * u w + 0) * (-star 0 * u w + star a) = (a * star a) * u w := by simp; ring
        rw [this, ha_sq]; ring
    have hnum_ne : a * u w + b ≠ 0 := by
      intro h0; rw [h0, zero_mul, zero_pow two_ne_zero] at hprod_sq
      exact pow_ne_zero 2 hu_ne hprod_sq.symm
    have hden_ne : -star b * u w + star a ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_pow two_ne_zero] at hprod_sq
      exact pow_ne_zero 2 hu_ne hprod_sq.symm
    have hFw_eq : F w = (((a * u w + b) / (-star b * u w + star a) : ℂ) : OnePoint ℂ) := by
      rw [hF w (lt_of_lt_of_le hw (Real.log_le_log hr₃_pos hr₃_le))]
      exact su2GL_smul_coe_of_den_ne hab hden_ne
    refine ⟨by rw [hFw_eq]; exact OnePoint.coe_ne_infty _,
      by rw [hFw_eq]; intro h0; exact div_ne_zero hnum_ne hden_ne (OnePoint.coe_injective h0), ?_⟩
    have hev_F : F =ᶠ[𝓝 w] fun t ↦ su2GL a b hab • f₀ t := by
      filter_upwards [hUo.mem_nhds hw] with t ht
      exact hF t (lt_of_lt_of_le ht (Real.log_le_log hr₃_pos hr₃_le))
    have hqd_F : quadDiffOfDev F w = quadDiffOfDev (fun t ↦ su2GL a b hab • f₀ t) w := by
      have haff : (affineChart ∘ F) =ᶠ[𝓝 w] (affineChart ∘ fun t ↦ su2GL a b hab • f₀ t) :=
        hev_F.mono fun t ht ↦ by simp only [Function.comp_apply, ht]
      simp only [quadDiffOfDev, haff.deriv_eq, hev_F.self_of_nhds]
    have hqd_inv : quadDiffOfDev (fun t ↦ su2GL a b hab • f₀ t) w = quadDiffOfDev f₀ w :=
      quadDiffOfDev_smul_su2_of_diag_or_antiDiag hUo hf₀_md hw
        (OnePoint.coe_ne_infty _) (fun h0 ↦ hu_ne (OnePoint.coe_injective h0)) hab hdiag
    have hu_der : HasDerivAt u
        (Complex.exp (α * w) *
          (α * K (s + Complex.exp w) + Complex.exp w * deriv K (s + Complex.exp w))) w := by
      have hKd := (hK.differentiableAt (isOpen_ball.mem_nhds
        (Metric.ball_subset_ball hr₃_le hz_ball))).hasDerivAt
      have h1 : HasDerivAt (fun t : ℂ ↦ Complex.exp (α * t)) (α * Complex.exp (α * w)) w := by
        refine ((Complex.hasDerivAt_exp (α * w)).comp w
          ((hasDerivAt_id w).const_mul α)).congr_deriv ?_; ring
      have h2 : HasDerivAt (fun t : ℂ ↦ K (s + Complex.exp t))
          (deriv K (s + Complex.exp w) * Complex.exp w) w :=
        hKd.comp w ((Complex.hasDerivAt_exp w).const_add s)
      refine (h1.mul h2).congr_deriv ?_; ring
    have haff0 : affineChart ∘ f₀ = u := funext fun t ↦ OnePoint.affineChart_coe (u t)
    have hval0 : affineChart (f₀ w) = u w := OnePoint.affineChart_coe (u w)
    have hexp_ne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
    have hexpα_ne : Complex.exp (α * w) ≠ 0 := Complex.exp_ne_zero _
    rw [hqd_F, hqd_inv, quadDiffOfDev, haff0, hval0, hu_der.deriv, _root_.zpow_neg, zpow_ofNat]
    simp only [u]
    field_simp [hexp_ne, hexpα_ne, hKz_ne]
  · -- Limit at `s` is `-(α^2 / (4π²))`.
    have hKd_cont : ContinuousAt (deriv K) s :=
      (hK.deriv isOpen_ball).continuousOn.continuousAt (Metric.ball_mem_nhds s hr₂)
    have hnum_cont : ContinuousAt (fun z : ℂ ↦ α * K z + (z - s) * deriv K z) s :=
      (continuousAt_const.mul hK_cont).add ((continuousAt_id.sub continuousAt_const).mul hKd_cont)
    have htot : ContinuousAt
        (fun z : ℂ ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
          ((α * K z + (z - s) * deriv K z) / K z) ^ 2) s :=
      continuousAt_const.mul ((hnum_cont.div hK_cont hKs).pow 2)
    have hval : -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        ((α * K s + (s - s) * deriv K s) / K s) ^ 2 =
        -(α ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) := by
      rw [sub_self, zero_mul, add_zero, mul_div_cancel_right₀ _ hKs]; ring
    have ht := htot.tendsto
    rw [hval] at ht
    exact ht

end PaperLib.Geometry.StrebelDessinModuli
