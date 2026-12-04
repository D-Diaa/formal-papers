module

public import PaperLib.Geometry.StrebelDessinModuli.ConeQuadInverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Sequences
import PaperLib.Geometry.StrebelDessinModuli.ConeLiouvilleMap

/-!
# Rational Parameterization and Exponential Developing Maps on the Riemann Sphere

Complex-analytic and projective-algebraic infrastructure (under standard Lean axioms) for
meromorphic quadratic differentials and constant-curvature `+1` spherical densities on `OnePoint ℂ`:

## Main definitions

* `PaperLib.Geometry.StrebelDessinModuli.isUnitVec`, `homPoint`, `homLin`, `hDet`: homogeneous
  coordinates on `S³ ⊂ ℂ × ℂ`, projective projection to `OnePoint ℂ`, linear forms, and `2 × 2`
  homogeneous determinants.
* `PaperLib.Geometry.StrebelDessinModuli.ratFun`, `qRat`: homogeneous rational functions and
  associated meromorphic quadratic differentials on `OnePoint ℂ` for arbitrary finite pole and zero
  index types.
* `PaperLib.Geometry.StrebelDessinModuli.mobOfThree`, `homCrossRatio`: explicit polynomial
  three-point Möbius normalizer and homogeneous cross-ratio.

## Main results

* `PaperLib.Geometry.StrebelDessinModuli.exists_exp_devMap_on_ball_of_subball`,
  `exists_exp_devMap_on_ball`: normalized exponential developing maps and `cosh` density formulas
  for `C²` Liouville spherical densities and arbitrary unit-circumference Jenkins--Strebel
  differentials.
* `PaperLib.Geometry.StrebelDessinModuli.meromorphicAt_qRat`, `order_qRat_coe`,
  `order_qRat_infty`, `order_qRat`, `exists_rat_param`: meromorphy, exact divisor orders, and
  compact `S³` rational parameterization of arbitrary double-pole meromorphic quadratic
  differentials on `OnePoint ℂ`.
* `PaperLib.Geometry.StrebelDessinModuli.exists_uniform_sqrt_primitive`, `exists_two_rat_re_ne`,
  `trichotomy_pos_seq`, `tendstoUniformlyOn_ratFun`: uniform holomorphic square-root primitives,
  Gaussian-rational sampling, and convergence tools.

## References

* K. Strebel, *Quadratic Differentials*, Springer, 1984. DOI: `10.1007/978-3-662-02414-0`.
* R. Miranda, *Algebraic Curves and Riemann Surfaces*, AMS, 1995. DOI: `10.1090/gsm/005`.
* J. B. Conway, *Functions of One Complex Variable I*, Springer, 1978.
  DOI: `10.1007/978-1-4612-6313-5`.
-/

public noncomputable section

open Complex Filter Function Matrix Metric OnePoint Set Topology
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

namespace PaperLib.Geometry.StrebelDessinModuli

/-! ### 1. Exponential Developing Map Formula on a Ball -/

/-- Round-sphere pullback formula for `exp w`. -/
lemma roundSphereDensity_exp_mul (w d : ℂ) :
    roundSphereDensity (Complex.exp w) * ‖Complex.exp w * d‖ ^ 2 =
      ‖d‖ ^ 2 / (Real.cosh w.re) ^ 2 := by
  have hexp_pos : 0 < Real.exp w.re := Real.exp_pos w.re
  have hcosh : Real.cosh w.re = (1 + (Real.exp w.re) ^ 2) / (2 * Real.exp w.re) := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp [hexp_pos.ne']
    ring
  rw [roundSphereDensity_def, norm_mul, mul_pow, Complex.norm_exp, hcosh, div_pow]
  have hden : (1 + (Real.exp w.re) ^ 2) ≠ 0 := by positivity
  field_simp [hexp_pos.ne', hden]
  ring

private lemma exists_su2_mul_pos {u : ℂ} (hu : u ≠ 0) :
    ∃ (A : GL (Fin 2) ℂ) (b : ℝ), IsSU2 A ∧
      ∀ z : ℂ, A • ((u * z : ℂ) : OnePoint ℂ) = ((Complex.exp (b : ℂ) * z : ℂ) : OnePoint ℂ) := by
  have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let c : ℂ := ((‖u‖ : ℝ) : ℂ) / u
  have hc_norm : ‖c‖ = 1 := by
    simp only [c, norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
      div_self hn_pos.ne']
  obtain ⟨A, hA, hA_smul⟩ := exists_su2_rotation hc_norm
  refine ⟨A, Real.log ‖u‖, hA, fun z ↦ ?_⟩
  rw [hA_smul, ← Complex.ofReal_exp, Real.exp_log hn_pos]
  congr 1
  simp only [c]
  field_simp [hu]

private lemma eqOn_ball_of_mdiff_eq_on_subball {z₀ z₁ : ℂ} {r r₁ : ℝ}
    (hr₁ : 0 < r₁) (hsub : ball z₁ r₁ ⊆ ball z₀ r) {F₁ F₂ : ℂ → OnePoint ℂ}
    (hF₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F₁ (ball z₀ r))
    (hF₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F₂ (ball z₀ r))
    (hF₂_fin : ∀ z ∈ ball z₀ r, F₂ z ≠ ∞) (heq : ∀ z ∈ ball z₁ r₁, F₁ z = F₂ z) :
    ∀ z ∈ ball z₀ r, F₁ z = F₂ z := by
  let S : Set ℂ := {z ∈ ball z₀ r | F₁ =ᶠ[𝓝 z] F₂}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun z ⟨hzB, hev⟩ ↦ by
    filter_upwards [isOpen_ball.mem_nhds hzB, hev.eventually_nhds] with w hwB hwev using ⟨hwB, hwev⟩
  have hS_compl_open : IsOpen (ball z₀ r \ S) := isOpen_iff_mem_nhds.mpr fun z ⟨hzB, hznotS⟩ ↦ by
    have hcont₁ := (hF₁.mdifferentiableAt (isOpen_ball.mem_nhds hzB)).continuousAt
    by_cases hval : F₁ z = F₂ z
    · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp <|
        Filter.inter_mem (isOpen_ball.mem_nhds hzB)
          (hcont₁.eventually (isOpen_ne.mem_nhds (hval.symm ▸ hF₂_fin z hzB)))
      have han : ∀ {F : ℂ → OnePoint ℂ}, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (ball z₀ r) →
          (∀ w ∈ ball z δ, F w ≠ ∞) → AnalyticOnNhd ℂ (affineChart ∘ F) (ball z δ) :=
        fun hF hfin ↦ DifferentiableOn.analyticOnNhd (fun w hw ↦
          (mdifferentiableAt_iff_differentiableAt.mp <|
            (mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas
              (by rw [OnePoint.affineChart_source]; exact hfin w hw)).comp w
              (hF.mdifferentiableAt (isOpen_ball.mem_nhds (hδ_sub hw).1))).differentiableWithinAt)
          isOpen_ball
      have han₁ := han hF₁ fun w hw ↦ (hδ_sub hw).2
      have han₂ := han hF₂ fun w hw ↦ hF₂_fin w (hδ_sub hw).1
      filter_upwards [ball_mem_nhds z hδ_pos] with w hw
      refine ⟨(hδ_sub hw).1, fun hwS ↦ hznotS ⟨hzB, ?_⟩⟩
      have haff_eq := han₁.eqOn_of_preconnected_of_eventuallyEq han₂
        (convex_ball z δ).isPreconnected hw (hwS.2.mono fun t ht ↦ congrArg affineChart ht)
      filter_upwards [ball_mem_nhds z hδ_pos] with t ht
      have h1 := haff_eq ht
      cases hFt1 : F₁ t with
      | infty => exact absurd hFt1 (hδ_sub ht).2
      | coe a =>
        cases hFt2 : F₂ t with
        | infty => exact absurd hFt2 (hF₂_fin t (hδ_sub ht).1)
        | coe b =>
          simp only [Function.comp_apply, hFt1, hFt2, OnePoint.affineChart_coe] at h1
          exact congrArg ((↑) : ℂ → OnePoint ℂ) h1
    · have hcont₂ := (hF₂.mdifferentiableAt (isOpen_ball.mem_nhds hzB)).continuousAt
      have hne_ev := (hcont₁.prodMk hcont₂).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hval)
      filter_upwards [isOpen_ball.mem_nhds hzB, hne_ev] with w hwB hne
      exact ⟨hwB, fun hwS ↦ hne hwS.2.eq_of_nhds⟩
  have hsub_S : ball z₀ r ⊆ S := by
    by_contra hnot
    obtain ⟨w, hwB, hwNotS⟩ := Set.not_subset.mp hnot
    obtain ⟨_, _, h1, _, h2⟩ := (convex_ball z₀ r).isPreconnected S (ball z₀ r \ S)
      hS_open hS_compl_open (fun x hx ↦ (em (x ∈ S)).imp id fun h ↦ ⟨hx, h⟩)
      ⟨z₁, hsub (mem_ball_self hr₁), hsub (mem_ball_self hr₁),
        Filter.eventually_of_mem (ball_mem_nhds z₁ hr₁) heq⟩
      ⟨w, hwB, hwB, hwNotS⟩
    exact h2 h1
  exact fun z hz ↦ (hsub_S hz).2.eq_of_nhds

/-- If a positive `C²` spherical density `ρ` solving `Δ log ρ = -2 ρ` on `ball z₀ r` matches on a
subball `ball z₁ r₁ ⊆ ball z₀ r` the spherical pullback of a nonvanishing holomorphic map `ψ`
with `(ψ')² = (ψ * H')²`, then `z ↦ exp (b + H z)` is a spherical developing map for `ρ` on
`ball z₀ r` and `ρ z = ‖deriv H z‖² / cosh²(b + (H z).re)`. -/
lemma exists_exp_devMap_on_ball_of_subball {ρ : ℂ → ℝ} {z₀ z₁ : ℂ} {r r₁ : ℝ}
    (hr : 0 < r) (hr₁ : 0 < r₁) (hsub₁ : ball z₁ r₁ ⊆ ball z₀ r)
    (hpos : ∀ z ∈ ball z₀ r, 0 < ρ z)
    (hcd : ∀ z ∈ ball z₀ r, ContDiffAt ℝ 2 (fun w ↦ Real.log (ρ w)) z)
    (hcurv : ∀ z ∈ ball z₀ r, complexLaplacian (fun w ↦ Real.log (ρ w)) z = -2 * ρ z)
    {H ψ : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball z₀ r))
    (hψ_diff : DifferentiableOn ℂ ψ (ball z₁ r₁))
    (hψ_ne : ∀ z ∈ ball z₁ r₁, ψ z ≠ 0)
    (hψ_dev : IsSphericalDevMap ρ (fun z ↦ (ψ z : OnePoint ℂ)) (ball z₁ r₁))
    (hψ_sq : ∀ z ∈ ball z₁ r₁, (deriv ψ z) ^ 2 = (ψ z * deriv H z) ^ 2) :
    ∃ b : ℝ,
      IsSphericalDevMap ρ
        (fun z ↦ (Complex.exp ((b : ℂ) + H z) : OnePoint ℂ)) (ball z₀ r) ∧
      ∀ z ∈ ball z₀ r,
        ρ z = ‖deriv H z‖ ^ 2 / (Real.cosh (b + (H z).re)) ^ 2 := by
  obtain ⟨f, hf_dev⟩ := exists_local_developing_map hr hpos hcd hcurv
  obtain ⟨W, hW, hW_eq⟩ := psu2_rigidity_onePoint isOpen_ball (convex_ball z₁ r₁).isPreconnected
    ⟨z₁, mem_ball_self hr₁⟩ (fun z hz ↦ hpos z (hsub₁ hz)) (hf_dev.mono hsub₁) hψ_dev
  -- Compare `deriv ψ / ψ` with `± deriv H` via `g₁ = ψ * exp (-H)` and `g₂ = ψ * exp H`.
  let g₁ : ℂ → ℂ := fun z ↦ ψ z * Complex.exp (-H z)
  let g₂ : ℂ → ℂ := fun z ↦ ψ z * Complex.exp (H z)
  have hg₁_diff : DifferentiableOn ℂ g₁ (ball z₁ r₁) :=
    hψ_diff.mul ((hH.mono hsub₁).neg.cexp)
  have hg₂_diff : DifferentiableOn ℂ g₂ (ball z₁ r₁) :=
    hψ_diff.mul ((hH.mono hsub₁).cexp)
  have hder_g₁ : ∀ z ∈ ball z₁ r₁,
      deriv g₁ z = (deriv ψ z - ψ z * deriv H z) * Complex.exp (-H z) := by
    intro z hz
    have h1 := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := ((hH.mono hsub₁).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd := h1.mul (h2.neg.cexp)
    have hEq : g₁ = ψ * fun x ↦ Complex.exp ((-H) x) := rfl
    rw [hEq, hd.deriv]; simp only [Pi.neg_apply]; ring
  have hder_g₂ : ∀ z ∈ ball z₁ r₁,
      deriv g₂ z = (deriv ψ z + ψ z * deriv H z) * Complex.exp (H z) := by
    intro z hz
    have h1 := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := ((hH.mono hsub₁).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd := h1.mul h2.cexp
    have hEq : g₂ = ψ * fun x ↦ Complex.exp (H x) := rfl
    rw [hEq, hd.deriv]; ring
  have hprod_zero : ∀ z ∈ ball z₁ r₁, deriv g₁ z = 0 ∨ deriv g₂ z = 0 := by
    intro z hz
    have hfac : (deriv ψ z - ψ z * deriv H z) * (deriv ψ z + ψ z * deriv H z) = 0 := by
      linear_combination hψ_sq z hz
    rcases mul_eq_zero.mp hfac with hm | hp
    · exact Or.inl (by rw [hder_g₁ z hz, hm, zero_mul])
    · exact Or.inr (by rw [hder_g₂ z hz, hp, zero_mul])
  -- Produce a subball `ball z₂ r₂ ⊆ ball z₀ r`, `A : SU(2)`, and `b : ℝ` with
  -- `A • f = exp (b + H)`.
  have hex_sub : ∃ (z₂ : ℂ) (r₂ : ℝ) (A : GL (Fin 2) ℂ) (b : ℝ),
      0 < r₂ ∧ ball z₂ r₂ ⊆ ball z₀ r ∧ IsSU2 A ∧
      ∀ z ∈ ball z₂ r₂, A • f z = (Complex.exp ((b : ℂ) + H z) : OnePoint ℂ) := by
    by_cases hall : ∀ z ∈ ball z₁ r₁, deriv g₁ z = 0
    · obtain ⟨u, hu⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
        (convex_ball z₁ r₁).isPreconnected hg₁_diff hall
      have hu_ne : u ≠ 0 := by
        rw [← hu z₁ (mem_ball_self hr₁)]
        exact mul_ne_zero (hψ_ne z₁ (mem_ball_self hr₁)) (Complex.exp_ne_zero _)
      obtain ⟨R, b, hR, hR_smul⟩ := exists_su2_mul_pos hu_ne
      refine ⟨z₁, r₁, R * W, b, hr₁, hsub₁, isSU2_mul hR hW, fun z hz ↦ ?_⟩
      have hψ_eq : ψ z = u * Complex.exp (H z) := by
        have := hu z hz
        simp only [g₁] at this
        calc ψ z = ψ z * Complex.exp (-H z) * Complex.exp (H z) := by
              rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
          _ = u * Complex.exp (H z) := by rw [this]
      rw [mul_smul, ← hW_eq z hz, hψ_eq, hR_smul, ← Complex.exp_add]
    · push Not at hall
      obtain ⟨z₂, hz₂, hdg₁_ne⟩ := hall
      have hcont : ContinuousAt (deriv g₁) z₂ :=
        (hg₁_diff.analyticOnNhd isOpen_ball z₂ hz₂).deriv.continuousAt
      have hmem : ball z₁ r₁ ∩ {z | deriv g₁ z ≠ 0} ∈ 𝓝 z₂ :=
        Filter.inter_mem (isOpen_ball.mem_nhds hz₂) (hcont.eventually (isOpen_ne.mem_nhds hdg₁_ne))
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hmem
      have hsub₂ : ball z₂ r₂ ⊆ ball z₁ r₁ := fun z hz ↦ (hr₂_sub hz).1
      have hdg₂_zero : ∀ z ∈ ball z₂ r₂, deriv g₂ z = 0 := fun z hz ↦
        (hprod_zero z (hsub₂ hz)).resolve_left (hr₂_sub hz).2
      obtain ⟨u, hu⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
        (convex_ball z₂ r₂).isPreconnected (hg₂_diff.mono hsub₂) hdg₂_zero
      have hu_ne : u ≠ 0 := by
        rw [← hu z₂ (mem_ball_self hr₂)]
        exact mul_ne_zero (hψ_ne z₂ (hsub₂ (mem_ball_self hr₂))) (Complex.exp_ne_zero _)
      obtain ⟨R, b, hR, hR_smul⟩ := exists_su2_mul_pos (inv_ne_zero hu_ne)
      refine ⟨z₂, r₂, R * (su2InvGL * W), b, hr₂, hsub₂.trans hsub₁,
        isSU2_mul hR (isSU2_mul isSU2_su2InvGL hW), fun z hz ↦ ?_⟩
      have hψ_eq : ψ z = u * Complex.exp (-H z) := by
        have := hu z hz
        simp only [g₂] at this
        calc ψ z = ψ z * Complex.exp (H z) * Complex.exp (-H z) := by
              rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
          _ = u * Complex.exp (-H z) := by rw [this]
      rw [mul_smul, mul_smul, ← hW_eq z (hsub₂ hz), su2InvGL_smul_coe,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hψ_ne z (hsub₂ hz))),
        hψ_eq, mul_inv, ← Complex.exp_neg, neg_neg, hR_smul, ← Complex.exp_add]
  obtain ⟨z₂, r₂, A, b, hr₂, hsub₂, hA, hA_eq⟩ := hex_sub
  let fExp : ℂ → OnePoint ℂ := fun z ↦ (Complex.exp ((b : ℂ) + H z) : OnePoint ℂ)
  have hfA_dev : IsSphericalDevMap ρ (fun z ↦ A • f z) (ball z₀ r) :=
    hf_dev.smul_su2 isOpen_ball hA
  have hfExp_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) fExp (ball z₀ r) := fun z hz ↦
    ((OnePoint.contMDiff_coe (𝕜 := ℂ) _).mdifferentiableAt (by simp)).comp z
      (((differentiableAt_const (b : ℂ)).add
        (hH.differentiableAt (isOpen_ball.mem_nhds hz))).cexp.mdifferentiableAt)
        |>.mdifferentiableWithinAt
  have hall_eq : ∀ z ∈ ball z₀ r, A • f z = fExp z :=
    eqOn_ball_of_mdiff_eq_on_subball hr₂ hsub₂ hfA_dev.1 hfExp_mdiff
      (fun _ _ ↦ OnePoint.coe_ne_infty _) hA_eq
  have hfExp_dev : IsSphericalDevMap ρ fExp (ball z₀ r) := by
    refine ⟨hfExp_mdiff, fun z hz _ ↦ ?_, fun _ _ h ↦ absurd h (OnePoint.coe_ne_infty _)⟩
    have hev : (affineChart ∘ fun t ↦ A • f t) =ᶠ[𝓝 z] (affineChart ∘ fExp) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun t ht ↦ by
        simp only [Function.comp_apply, hall_eq t ht]
    have hmet := hfA_dev.2.1 z hz (by dsimp only; rw [hall_eq z hz]; exact OnePoint.coe_ne_infty _)
    dsimp only at hmet
    rw [hev.deriv_eq, hall_eq z hz] at hmet
    exact hmet
  refine ⟨b, hfExp_dev, fun z hz ↦ ?_⟩
  have hmet := hfExp_dev.2.1 z hz (OnePoint.coe_ne_infty _)
  have haff : affineChart ∘ fExp = fun w ↦ Complex.exp ((b : ℂ) + H w) :=
    funext fun w ↦ OnePoint.affineChart_coe _
  have hder : deriv (fun w ↦ Complex.exp ((b : ℂ) + H w)) z =
      Complex.exp ((b : ℂ) + H z) * deriv H z :=
    (((hH.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_add (b : ℂ)).cexp).deriv
  rw [haff, OnePoint.affineChart_coe, hder, roundSphereDensity_exp_mul] at hmet
  simpa only [Complex.add_re, Complex.ofReal_re] using hmet.symm

/-- Existence of a normalized exponential developing map on a ball avoiding poles and zeros of an
arbitrary unit-circumference Jenkins--Strebel quadratic differential on `OnePoint ℂ`. -/
lemma exists_exp_devMap_on_ball
    {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    (hst : q.IsStrebelOn P (fun _ ↦ 1)) (D : RingAtlas q P)
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {H : ℂ → ℂ}
    (havoid : ∀ z ∈ ball z₀ r, (z : OnePoint ℂ) ∉ P ∧ (z : OnePoint ℂ) ∉ q.zeroFinset)
    (hH : DifferentiableOn ℂ H (ball z₀ r))
    (hH_sq : ∀ z ∈ ball z₀ r,
      (deriv H z) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) * q.coeff affineChart z) :
    ∃ b : ℝ,
      IsSphericalDevMap (strebelDensityOf D)
        (fun z ↦ (Complex.exp ((b : ℂ) + H z) : OnePoint ℂ)) (ball z₀ r) ∧
      ∀ z ∈ ball z₀ r,
        strebelDensityOf D z = ‖deriv H z‖ ^ 2 / (Real.cosh (b + (H z).re)) ^ 2 := by
  have hB_open : IsOpen (((↑) : ℂ → OnePoint ℂ) '' ball z₀ r) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨_, ⟨z₁, hz₁_ball, rfl⟩, hz₁_U⟩ := D.dense_iUnion.inter_open_nonempty
    (((↑) : ℂ → OnePoint ℂ) '' ball z₀ r) hB_open ⟨(z₀ : OnePoint ℂ), z₀, mem_ball_self hr, rfl⟩
  obtain ⟨p, hz₁_p⟩ := Set.mem_iUnion.mp hz₁_U
  have hW₀_open : IsOpen (ball z₀ r ∩ ((↑) : ℂ → OnePoint ℂ) ⁻¹' D.U p) :=
    isOpen_ball.inter ((D.isOpen_mem p).1.preimage OnePoint.continuous_coe)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hW₀_open z₁ ⟨hz₁_ball, hz₁_p⟩
  have hsub₁ : ball z₁ r₁ ⊆ ball z₀ r := fun z hz ↦ (hr₁_sub hz).1
  have hU₁ : ∀ z ∈ ball z₁ r₁, (z : OnePoint ℂ) ∈ D.U p := fun z hz ↦ (hr₁_sub hz).2
  have hnep₁ : ∀ z ∈ ball z₁ r₁, (z : OnePoint ℂ) ≠ p.1 := fun z hz heq ↦
    (havoid z (hsub₁ hz)).1 (heq ▸ p.2)
  let ψ : ℂ → ℂ := fun z ↦ D.ψ p (z : OnePoint ℂ)
  refine exists_exp_devMap_on_ball_of_subball hr hr₁ hsub₁
    (fun z hz ↦ (strebelDensityOf_pos_smooth_curvature hst D (havoid z hz).2).1)
    (fun z hz ↦ (strebelDensityOf_pos_smooth_curvature hst D (havoid z hz).2).2.1)
    (fun z hz ↦ (strebelDensityOf_pos_smooth_curvature hst D (havoid z hz).2).2.2)
    hH (fun z hz ↦ (D.differentiableAt_ψ_coe p (hU₁ z hz)).differentiableWithinAt)
    (fun z hz ↦ mt (D.ψ_eq_zero_iff p (hU₁ z hz)).mp (hnep₁ z hz)) ?_ ?_
  · refine ⟨fun z hz ↦ ?_, fun z hz _ ↦ ?_, fun _ _ h ↦ absurd h (OnePoint.coe_ne_infty _)⟩
    · exact ((OnePoint.contMDiff_coe (𝕜 := ℂ) _).mdifferentiableAt (by simp)).comp z
        (D.differentiableAt_ψ_coe p (hU₁ z hz)).mdifferentiableAt |>.mdifferentiableWithinAt
    · have haff : affineChart ∘ (fun u : ℂ ↦ (ψ u : OnePoint ℂ)) = ψ :=
        funext fun u ↦ OnePoint.affineChart_coe _
      rw [haff, OnePoint.affineChart_coe, ← strebelDensityOf_of_mem D (hU₁ z hz)]
  · intro z hz
    have hdψ := D.deriv_ψ_coe_sq p (hU₁ z hz) (hnep₁ z hz)
    rw [mul_pow, hH_sq z (hsub₁ hz)]
    linear_combination hdψ

/-! ### 2. Homogeneous Rational Parameterization of Double-Pole Differentials -/

/-- Unit-sphere predicate `‖v.1‖² + ‖v.2‖² = 1` on `ℂ × ℂ`. -/
@[expose] def isUnitVec (v : ℂ × ℂ) : Prop := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 1

private lemma isUnitVec_ne_zero {v : ℂ × ℂ} (hv : isUnitVec v) : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
  by_contra h
  push Not at h
  simp only [isUnitVec, h.1, h.2, norm_zero, zero_pow two_ne_zero, add_zero] at hv
  norm_num at hv

/-- The unit sphere `{v : ℂ × ℂ | isUnitVec v}` is compact. -/
lemma isCompact_isUnitVec : IsCompact {v : ℂ × ℂ | isUnitVec v} := by
  have hcl : IsClosed {v : ℂ × ℂ | isUnitVec v} :=
    isClosed_eq (by fun_prop) continuous_const
  have hbd : Bornology.IsBounded {v : ℂ × ℂ | isUnitVec v} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℂ)]
    refine ⟨1, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    have h1 : ‖v.1‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖v.2‖, show ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 1 from hv]
    have h2 : ‖v.2‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖v.1‖, show ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 1 from hv]
    exact ⟨by nlinarith [norm_nonneg v.1], by nlinarith [norm_nonneg v.2]⟩
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

/-- Projective projection `ℂ × ℂ → OnePoint ℂ` sending `(a, b)` to `a / b` (or `∞` when `b = 0`). -/
@[expose] def homPoint (v : ℂ × ℂ) : OnePoint ℂ :=
  if v.2 = 0 then ∞ else ((v.1 / v.2 : ℂ) : OnePoint ℂ)

private def toUnitVec : OnePoint ℂ → ℂ × ℂ
  | OnePoint.infty => (1, 0)
  | OnePoint.some z =>
    let r : ℝ := Real.sqrt (‖z‖ ^ 2 + 1)
    (z / (r : ℂ), 1 / (r : ℂ))

private lemma isUnitVec_toUnitVec (x : OnePoint ℂ) : isUnitVec (toUnitVec x) := by
  cases x with
  | infty => simp [toUnitVec, isUnitVec]
  | coe z =>
    simp only [toUnitVec, isUnitVec]
    set r : ℝ := Real.sqrt (‖z‖ ^ 2 + 1)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = ‖z‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    rw [norm_div, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      div_pow, div_pow, one_pow, ← add_div, hr_sq, div_self (by positivity)]

private lemma homPoint_toUnitVec (x : OnePoint ℂ) : homPoint (toUnitVec x) = x := by
  cases x with
  | infty => simp [toUnitVec, homPoint]
  | coe z =>
    set r : ℝ := Real.sqrt (‖z‖ ^ 2 + 1)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hden : (toUnitVec (z : OnePoint ℂ)).2 ≠ 0 := one_div_ne_zero hrc
    simp only [homPoint, hden, ↓reduceIte]
    congr 1
    simp only [toUnitVec]
    field_simp [hrc]
    exact mul_div_cancel_right₀ z hrc

/-- Linear homogeneous factor `v.2 * z - v.1` vanishing at `homPoint v`. -/
@[expose] def homLin (v : ℂ × ℂ) (z : ℂ) : ℂ := v.2 * z - v.1

/-- Continuity of `z ↦ homLin v z`. -/
lemma continuous_homLin (v : ℂ × ℂ) : Continuous (homLin v) := by unfold homLin; fun_prop

/-- Differentiability of `z ↦ homLin v z`. -/
lemma differentiable_homLin (v : ℂ × ℂ) : Differentiable ℂ (homLin v) := by
  unfold homLin; fun_prop

/-- Analyticity of `z ↦ homLin v z`. -/
lemma analyticAt_homLin (v : ℂ × ℂ) (z : ℂ) : AnalyticAt ℂ (homLin v) z := by
  unfold homLin; fun_prop

private def homLinInf (v : ℂ × ℂ) (w : ℂ) : ℂ := v.2 - v.1 * w

private lemma analyticAt_homLinInf (v : ℂ × ℂ) (w : ℂ) : AnalyticAt ℂ (homLinInf v) w := by
  unfold homLinInf; fun_prop

/-- `homLin v z = 0` iff `(z : OnePoint ℂ) = homPoint v` for a unit vector `v`. -/
lemma homLin_eq_zero_iff {v : ℂ × ℂ} (hv : isUnitVec v) (z : ℂ) :
    homLin v z = 0 ↔ (z : OnePoint ℂ) = homPoint v := by
  unfold homLin homPoint
  by_cases hv2 : v.2 = 0
  · have hv1 : v.1 ≠ 0 := (isUnitVec_ne_zero hv).resolve_right (not_not.mpr hv2)
    simp [hv2, hv1, OnePoint.coe_ne_infty]
  · simp only [hv2, ↓reduceIte, OnePoint.coe_eq_coe]
    constructor
    · intro h
      have h1 : v.2 * z = v.1 := sub_eq_zero.mp h
      field_simp [hv2]; linear_combination h1
    · intro h; rw [h]; field_simp [hv2]; ring

private lemma homLinInf_zero_eq_zero_iff (v : ℂ × ℂ) :
    homLinInf v 0 = 0 ↔ (∞ : OnePoint ℂ) = homPoint v := by
  unfold homLinInf homPoint
  by_cases hv2 : v.2 = 0
  · simp [hv2]
  · simp [hv2, (OnePoint.coe_ne_infty _).symm]

private lemma meromorphicOrderAt_homLin {v : ℂ × ℂ} (hv : isUnitVec v) (z₀ : ℂ)
    [Decidable (homPoint v = (z₀ : OnePoint ℂ))] :
    _root_.meromorphicOrderAt (homLin v) z₀ =
      if homPoint v = (z₀ : OnePoint ℂ) then ((1 : ℤ) : WithTop ℤ) else ((0 : ℤ) : WithTop ℤ) := by
  have han : AnalyticAt ℂ (homLin v) z₀ := analyticAt_homLin v z₀
  by_cases h : homPoint v = (z₀ : OnePoint ℂ)
  · simp only [h, ↓reduceIte]
    have hv2 : v.2 ≠ 0 := by
      intro h0; simp only [homPoint, h0, ↓reduceIte] at h
      exact (OnePoint.coe_ne_infty z₀).symm h
    have hz₀ : z₀ = v.1 / v.2 := by
      simp only [homPoint, hv2, ↓reduceIte, OnePoint.coe_eq_coe] at h; exact h.symm
    have hfac : homLin v = (fun z : ℂ ↦ z - z₀) * (fun _ : ℂ ↦ v.2) := by
      funext z; simp only [homLin, Pi.mul_apply, hz₀]; field_simp [hv2]
    rw [hfac, _root_.meromorphicOrderAt_mul
      (analyticAt_id.sub analyticAt_const).meromorphicAt analyticAt_const.meromorphicAt,
      _root_.meromorphicOrderAt_id_sub_const, _root_.meromorphicOrderAt_const z₀ v.2]
    simp [hv2]
  · simp only [h, ↓reduceIte]
    have hne : homLin v z₀ ≠ 0 := fun h0 ↦ h ((homLin_eq_zero_iff hv z₀).mp h0).symm
    exact han.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne

private lemma meromorphicOrderAt_homLinInf_zero {v : ℂ × ℂ} (hv : isUnitVec v)
    [Decidable (homPoint v = ∞)] :
    _root_.meromorphicOrderAt (homLinInf v) 0 =
      if homPoint v = ∞ then ((1 : ℤ) : WithTop ℤ) else ((0 : ℤ) : WithTop ℤ) := by
  have han : AnalyticAt ℂ (homLinInf v) 0 := analyticAt_homLinInf v 0
  by_cases h : homPoint v = ∞
  · simp only [h, ↓reduceIte]
    have hv2 : v.2 = 0 := by
      by_contra h2
      simp only [homPoint, h2, ↓reduceIte] at h
      exact OnePoint.coe_ne_infty _ h
    have hv1 : -v.1 ≠ 0 := neg_ne_zero.mpr ((isUnitVec_ne_zero hv).resolve_right (not_not.mpr hv2))
    have hfac : homLinInf v = (fun w : ℂ ↦ w - 0) * (fun _ : ℂ ↦ -v.1) := by
      funext w; simp only [homLinInf, Pi.mul_apply, hv2, sub_zero]; ring
    rw [hfac, _root_.meromorphicOrderAt_mul
      (analyticAt_id.sub analyticAt_const).meromorphicAt analyticAt_const.meromorphicAt,
      _root_.meromorphicOrderAt_id_sub_const, _root_.meromorphicOrderAt_const 0 (-v.1)]
    simp [hv1]
  · simp only [h, ↓reduceIte]
    have hne : homLinInf v 0 ≠ 0 := fun h0 ↦ h ((homLinInf_zero_eq_zero_iff v).mp h0).symm
    exact han.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne

/-- Homogeneous rational function `∏ i, homLin (Z i) z / ∏ j, homLin (P j) z ^ 2` for arbitrary
finite pole and zero index types. -/
@[expose] def ratFun {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    (P : ιP → ℂ × ℂ) (Z : ιZ → ℂ × ℂ) (z : ℂ) : ℂ :=
  (∏ i : ιZ, homLin (Z i) z) / (∏ j : ιP, homLin (P j) z ^ 2)

private def ratFunInf {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    (P : ιP → ℂ × ℂ) (Z : ιZ → ℂ × ℂ) (w : ℂ) : ℂ :=
  (∏ i : ιZ, homLinInf (Z i) w) / (∏ j : ιP, homLinInf (P j) w ^ 2)

private lemma ratFun_inv_div_pow_four_general {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    (P : ιP → ℂ × ℂ) (Z : ιZ → ℂ × ℂ) {w : ℂ} (hw : w ≠ 0) :
    ratFun P Z w⁻¹ / w ^ 4 =
      (w ^ (2 * Fintype.card ιP) / w ^ (Fintype.card ιZ + 4)) * ratFunInf P Z w := by
  unfold ratFun ratFunInf
  have hZ : ∏ i : ιZ, homLin (Z i) w⁻¹ =
      (∏ i : ιZ, homLinInf (Z i) w) / w ^ Fintype.card ιZ := by
    have h1 : ∀ i : ιZ, homLin (Z i) w⁻¹ = homLinInf (Z i) w / w := fun i ↦ by
      unfold homLin homLinInf; field_simp [hw]
    simp_rw [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  have hP : ∏ j : ιP, homLin (P j) w⁻¹ ^ 2 =
      (∏ j : ιP, homLinInf (P j) w ^ 2) / w ^ (2 * Fintype.card ιP) := by
    have h1 : ∀ j : ιP, homLin (P j) w⁻¹ ^ 2 = homLinInf (P j) w ^ 2 / w ^ 2 := fun j ↦ by
      unfold homLin homLinInf; field_simp [hw]
    simp_rw [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  rw [hZ, hP]
  by_cases hD : ∏ j : ιP, homLinInf (P j) w ^ 2 = 0
  · simp [hD]
  · rw [pow_add]; field_simp [hw, hD]

private lemma ratFun_inv_div_pow_four {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    (hdeg : Fintype.card ιZ + 4 = 2 * Fintype.card ιP)
    (P : ιP → ℂ × ℂ) (Z : ιZ → ℂ × ℂ) {w : ℂ} (hw : w ≠ 0) :
    ratFun P Z w⁻¹ / w ^ 4 = ratFunInf P Z w := by
  rw [ratFun_inv_div_pow_four_general P Z hw, hdeg, div_self (pow_ne_zero _ hw), one_mul]

/-- Quadratic differential on `OnePoint ℂ` with affine coefficient `c * ratFun P Z`. -/
@[expose] def qRat {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    (c : ℂ) (P : ιP → ℂ × ℂ) (Z : ιZ → ℂ × ℂ) : QuadraticDifferential (OnePoint ℂ) :=
  mkSphereQuadDiff (fun z ↦ c * ratFun P Z z) 0

private lemma analyticAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ j ∈ s, AnalyticAt ℂ (f j) z₀) :
    AnalyticAt ℂ (fun z ↦ ∏ j ∈ s, f j z) z₀ :=
  (Finset.analyticAt_prod s hf).congr (Filter.Eventually.of_forall fun z ↦ Finset.prod_apply z s f)

private lemma meromorphicAt_ratFun {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    (P : ιP → ℂ × ℂ) (Z : ιZ → ℂ × ℂ) (z₀ : ℂ) :
    _root_.MeromorphicAt (ratFun P Z) z₀ := by
  unfold ratFun
  exact (analyticAt_finset_prod Finset.univ
    fun i _ ↦ analyticAt_homLin (Z i) z₀).meromorphicAt.div
    (analyticAt_finset_prod Finset.univ
      fun j _ ↦ (analyticAt_homLin (P j) z₀).pow 2).meromorphicAt

private lemma meromorphicAt_ratFunInf {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    (P : ιP → ℂ × ℂ) (Z : ιZ → ℂ × ℂ) (w₀ : ℂ) :
    _root_.MeromorphicAt (ratFunInf P Z) w₀ := by
  unfold ratFunInf
  exact (analyticAt_finset_prod Finset.univ
    fun i _ ↦ analyticAt_homLinInf (Z i) w₀).meromorphicAt.div
    (analyticAt_finset_prod Finset.univ
      fun j _ ↦ (analyticAt_homLinInf (P j) w₀).pow 2).meromorphicAt

/-- `qRat c P Z` is meromorphic everywhere on `OnePoint ℂ` for arbitrary finite pole/zero types. -/
lemma meromorphicAt_qRat {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    (c : ℂ) (P : ιP → ℂ × ℂ) (Z : ιZ → ℂ × ℂ) (x : OnePoint ℂ) :
    (qRat c P Z).MeromorphicAt x := by
  cases x with
  | coe z₀ =>
    rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    have hfun : (qRat c P Z).coeff affineChart = fun z ↦ c * ratFun P Z z :=
      funext fun z ↦ coeff_mkSphereQuadDiff_affineChart _ _ z
    rw [hfun]
    exact analyticAt_const.meromorphicAt.mul (meromorphicAt_ratFun P Z z₀)
  | infty =>
    rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_infty, OnePoint.invChart_infty]
    have hpow : _root_.MeromorphicAt
        (fun w : ℂ ↦ w ^ (2 * Fintype.card ιP) / w ^ (Fintype.card ιZ + 4)) 0 :=
      (analyticAt_id.pow _).meromorphicAt.div (analyticAt_id.pow _).meromorphicAt
    refine ((analyticAt_const (v := c)).meromorphicAt.mul
      (hpow.mul (meromorphicAt_ratFunInf P Z 0))).congr ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [Pi.mul_apply]
    rw [qRat, coeff_mkSphereQuadDiff_invChart_ne_zero _ _ hw, mul_div_assoc,
      ratFun_inv_div_pow_four_general P Z hw]

private lemma meromorphicOrderAt_prod_ind {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {z₀ : ℂ} {p : ι → Prop} [DecidablePred p]
    (hm : ∀ j ∈ s, _root_.MeromorphicAt (f j) z₀)
    (ho : ∀ j ∈ s, _root_.meromorphicOrderAt (f j) z₀ =
      if p j then ((1 : ℤ) : WithTop ℤ) else ((0 : ℤ) : WithTop ℤ)) :
    _root_.meromorphicOrderAt (fun z ↦ ∏ j ∈ s, f j z) z₀ =
      (((s.filter p).card : ℤ) : WithTop ℤ) := by
  have hcast : (∑ j ∈ s, if p j then ((1 : ℤ) : WithTop ℤ) else ((0 : ℤ) : WithTop ℤ)) =
      (((∑ j ∈ s, if p j then (1 : ℤ) else (0 : ℤ)) : ℤ) : WithTop ℤ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> rfl
  rw [_root_.meromorphicOrderAt_fun_prod hm, Finset.sum_congr rfl ho, hcast, Finset.sum_boole]

private lemma meromorphicOrderAt_prod_sq_ind {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {z₀ : ℂ} {p : ι → Prop} [DecidablePred p]
    (hm : ∀ j ∈ s, _root_.MeromorphicAt (f j) z₀)
    (ho : ∀ j ∈ s, _root_.meromorphicOrderAt (f j) z₀ =
      if p j then ((1 : ℤ) : WithTop ℤ) else ((0 : ℤ) : WithTop ℤ)) :
    _root_.meromorphicOrderAt (fun z ↦ ∏ j ∈ s, f j z ^ 2) z₀ =
      ((2 * ((s.filter p).card : ℤ) : ℤ) : WithTop ℤ) := by
  have heq : (fun z ↦ ∏ j ∈ s, f j z ^ 2) = (fun z ↦ ∏ j ∈ s, f j z) ^ 2 :=
    funext fun z ↦ Finset.prod_pow s 2 (fun j ↦ f j z)
  rw [heq, _root_.meromorphicOrderAt_pow (_root_.MeromorphicAt.fun_prod hm),
    meromorphicOrderAt_prod_ind s hm ho]
  rfl

/-- Exact order of `qRat c P Z` at any finite point `z₀ : ℂ`. -/
lemma order_qRat_coe {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ] [DecidableEq (OnePoint ℂ)]
    {c : ℂ} (hc : c ≠ 0) {P : ιP → ℂ × ℂ} {Z : ιZ → ℂ × ℂ}
    (hP : ∀ j, isUnitVec (P j)) (hZ : ∀ i, isUnitVec (Z i)) (z₀ : ℂ) :
    (qRat c P Z).order (z₀ : OnePoint ℂ) =
      ((((Finset.univ.filter (fun i : ιZ ↦ homPoint (Z i) = (z₀ : OnePoint ℂ))).card : ℤ) -
        2 * ((Finset.univ.filter (fun j : ιP ↦ homPoint (P j) = (z₀ : OnePoint ℂ))).card : ℤ) :
          ℤ) : WithTop ℤ) := by
  rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
  have hfun : (qRat c P Z).coeff affineChart = (fun _ : ℂ ↦ c) * ratFun P Z :=
    funext fun z ↦ coeff_mkSphereQuadDiff_affineChart _ _ z
  rw [hfun, _root_.meromorphicOrderAt_mul analyticAt_const.meromorphicAt
      (meromorphicAt_ratFun P Z z₀), _root_.meromorphicOrderAt_const z₀ c]
  simp only [hc, ↓reduceIte]
  have hnum : _root_.MeromorphicAt (fun z ↦ ∏ i : ιZ, homLin (Z i) z) z₀ :=
    (analyticAt_finset_prod Finset.univ fun i _ ↦ analyticAt_homLin (Z i) z₀).meromorphicAt
  have hden : _root_.MeromorphicAt (fun z ↦ ∏ j : ιP, homLin (P j) z ^ 2) z₀ :=
    (analyticAt_finset_prod Finset.univ fun j _ ↦ (analyticAt_homLin (P j) z₀).pow 2).meromorphicAt
  have hdiv_eq : ratFun P Z =
      (fun z ↦ ∏ i : ιZ, homLin (Z i) z) / (fun z ↦ ∏ j : ιP, homLin (P j) z ^ 2) := rfl
  rw [hdiv_eq, _root_.meromorphicOrderAt_div hnum hden,
    meromorphicOrderAt_prod_ind Finset.univ
      (fun i _ ↦ (analyticAt_homLin (Z i) z₀).meromorphicAt)
      (fun i _ ↦ meromorphicOrderAt_homLin (hZ i) z₀),
    meromorphicOrderAt_prod_sq_ind Finset.univ
      (fun j _ ↦ (analyticAt_homLin (P j) z₀).meromorphicAt)
      (fun j _ ↦ meromorphicOrderAt_homLin (hP j) z₀)]
  norm_cast; ring

/-- Exact order of `qRat c P Z` at `∞` for arbitrary finite pole and zero index types. -/
lemma order_qRat_infty {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ] [DecidableEq (OnePoint ℂ)]
    {c : ℂ} (hc : c ≠ 0) {P : ιP → ℂ × ℂ} {Z : ιZ → ℂ × ℂ}
    (hP : ∀ j, isUnitVec (P j)) (hZ : ∀ i, isUnitVec (Z i)) :
    (qRat c P Z).order ∞ =
      ((((Finset.univ.filter (fun i : ιZ ↦ homPoint (Z i) = ∞)).card : ℤ) -
        2 * ((Finset.univ.filter (fun j : ιP ↦ homPoint (P j) = ∞)).card : ℤ) +
        (2 * (Fintype.card ιP : ℤ) - (Fintype.card ιZ : ℤ) - 4) : ℤ) : WithTop ℤ) := by
  rw [QuadraticDifferential.order_def, OnePoint.chartAt_infty, OnePoint.invChart_infty]
  let pPow : ℂ → ℂ := fun w ↦ w ^ (2 * Fintype.card ιP) / w ^ (Fintype.card ιZ + 4)
  have hmpPow : _root_.MeromorphicAt pPow 0 :=
    (analyticAt_id.pow _).meromorphicAt.div (analyticAt_id.pow _).meromorphicAt
  have hev : (qRat c P Z).coeff invChart =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun _ : ℂ ↦ c) * (pPow * ratFunInf P Z) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [Pi.mul_apply, pPow]
    rw [qRat, coeff_mkSphereQuadDiff_invChart_ne_zero _ _ hw, mul_div_assoc,
      ratFun_inv_div_pow_four_general P Z hw]
  rw [_root_.meromorphicOrderAt_congr hev,
    _root_.meromorphicOrderAt_mul analyticAt_const.meromorphicAt
      (hmpPow.mul (meromorphicAt_ratFunInf P Z 0)),
    _root_.meromorphicOrderAt_const 0 c,
    _root_.meromorphicOrderAt_mul hmpPow (meromorphicAt_ratFunInf P Z 0)]
  simp only [hc, ↓reduceIte]
  have hpPow_ord : _root_.meromorphicOrderAt pPow 0 =
      (((2 * (Fintype.card ιP : ℤ) - ((Fintype.card ιZ : ℤ) + 4) : ℤ)) : WithTop ℤ) := by
    have h1 : pPow = ((fun w : ℂ ↦ w - 0) ^ (2 * Fintype.card ιP)) /
        ((fun w : ℂ ↦ w - 0) ^ (Fintype.card ιZ + 4)) := by funext w; simp [pPow]
    have hlin : _root_.MeromorphicAt (fun w : ℂ ↦ w - 0) 0 :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt
    rw [h1, _root_.meromorphicOrderAt_div (hlin.pow _) (hlin.pow _),
      _root_.meromorphicOrderAt_pow hlin, _root_.meromorphicOrderAt_pow hlin,
      _root_.meromorphicOrderAt_id_sub_const]
    simp only [mul_one, sub_eq_add_neg, ← WithTop.coe_natCast,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    exact congrArg WithTop.some (by push_cast; ring)
  have hnum : _root_.MeromorphicAt (fun w ↦ ∏ i : ιZ, homLinInf (Z i) w) 0 :=
    (analyticAt_finset_prod Finset.univ fun i _ ↦ analyticAt_homLinInf (Z i) 0).meromorphicAt
  have hden : _root_.MeromorphicAt (fun w ↦ ∏ j : ιP, homLinInf (P j) w ^ 2) 0 :=
    (analyticAt_finset_prod Finset.univ
      fun j _ ↦ (analyticAt_homLinInf (P j) 0).pow 2).meromorphicAt
  have hdiv_eq : ratFunInf P Z =
      (fun w ↦ ∏ i : ιZ, homLinInf (Z i) w) / (fun w ↦ ∏ j : ιP, homLinInf (P j) w ^ 2) := rfl
  rw [hpPow_ord, hdiv_eq, _root_.meromorphicOrderAt_div hnum hden,
    meromorphicOrderAt_prod_ind Finset.univ
      (fun i _ ↦ (analyticAt_homLinInf (Z i) 0).meromorphicAt)
      (fun i _ ↦ meromorphicOrderAt_homLinInf_zero (hZ i)),
    meromorphicOrderAt_prod_sq_ind Finset.univ
      (fun j _ ↦ (analyticAt_homLinInf (P j) 0).meromorphicAt)
      (fun j _ ↦ meromorphicOrderAt_homLinInf_zero (hP j))]
  simp only [zero_add, sub_eq_add_neg, ← WithTop.LinearOrderedAddCommGroup.coe_neg,
    ← WithTop.coe_add]
  exact congrArg WithTop.some (by ring)

/-- Exact order of `qRat c P Z` at every point of `OnePoint ℂ` under the canonical bundle degree
relation `Fintype.card ιZ + 4 = 2 * Fintype.card ιP`. -/
lemma order_qRat {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ] [DecidableEq (OnePoint ℂ)]
    (hdeg : Fintype.card ιZ + 4 = 2 * Fintype.card ιP)
    {c : ℂ} (hc : c ≠ 0) {P : ιP → ℂ × ℂ} {Z : ιZ → ℂ × ℂ}
    (hP : ∀ j, isUnitVec (P j)) (hZ : ∀ i, isUnitVec (Z i)) (x : OnePoint ℂ) :
    (qRat c P Z).order x =
      ((((Finset.univ.filter (fun i : ιZ ↦ homPoint (Z i) = x)).card : ℤ) -
        2 * ((Finset.univ.filter (fun j : ιP ↦ homPoint (P j) = x)).card : ℤ) : ℤ) :
          WithTop ℤ) := by
  cases x with
  | coe z₀ => exact order_qRat_coe hc hP hZ z₀
  | infty =>
    rw [order_qRat_infty hc hP hZ]
    have h0 : 2 * (Fintype.card ιP : ℤ) - (Fintype.card ιZ : ℤ) - 4 = 0 := by omega
    rw [h0, add_zero]

/-- Homogeneous rational parameterization of an arbitrary double-pole meromorphic quadratic
differential on `OnePoint ℂ`: if `q` is everywhere meromorphic of finite order, holomorphic outside
`q.poleFinset`, and every pole has order `-2`, then `n = q.poleFinset.card ≥ 2` and `q` is
represented by unit pole/zero vectors `P : Fin n → S³`, `Z : Fin (2 * n - 4) → S³` and a nonzero
scaling factor `M * u`. -/
lemma exists_rat_param {q : QuadraticDifferential (OnePoint ℂ)}
    (hm : ∀ x, q.MeromorphicAt x) (hnt : ∀ x, q.order x ≠ ⊤)
    (hhol : ∀ x, x ∉ q.poleFinset → q.HolomorphicAt x)
    (hpole : ∀ x ∈ q.poleFinset, q.order x = ((-2 : ℤ) : WithTop ℤ))
    {n : ℕ} (hcard : q.poleFinset.card = n) :
    2 ≤ n ∧
    ∃ (P : Fin n → ℂ × ℂ) (Z : Fin (2 * n - 4) → ℂ × ℂ) (M : ℝ) (u : ℂ),
      (∀ j, isUnitVec (P j)) ∧ (∀ i, isUnitVec (Z i)) ∧ 0 < M ∧ ‖u‖ = 1 ∧
      Function.Injective (fun j ↦ homPoint (P j)) ∧
      (∀ x : OnePoint ℂ, x ∈ q.poleFinset ↔ ∃ j : Fin n, homPoint (P j) = x) ∧
      (∀ x : OnePoint ℂ, x ∈ q.zeroFinset ↔ ∃ i : Fin (2 * n - 4), homPoint (Z i) = x) ∧
      (∀ x : OnePoint ℂ, q.order x = (qRat ((M : ℂ) * u) P Z).order x) ∧
      (∀ z : ℂ, (z : OnePoint ℂ) ∉ q.poleFinset →
        q.coeff affineChart z = (M : ℂ) * u * ratFun P Z z) := by
  classical
  let m : OnePoint ℂ → ℕ := fun x ↦ (q.order x).untop₀.toNat
  have hdisj : Disjoint q.poleFinset q.zeroFinset := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    not_lt.mpr ((QuadraticDifferential.mem_poleFinset_iff hm hnt).mp hp1).le
      ((QuadraticDifferential.mem_zeroFinset_iff hm hnt).mp hp2)
  have hunion : q.divisor.support = q.poleFinset ∪ q.zeroFinset := by
    ext x
    rw [Finset.mem_union, QuadraticDifferential.mem_poleFinset_iff hm hnt,
      QuadraticDifferential.mem_zeroFinset_iff hm hnt, Finsupp.mem_support_iff,
      show q.divisor x = WeilDivisor.coeff q.divisor x from rfl,
      QuadraticDifferential.coeff_divisor hm]
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hnt x)
    rw [← hk, WithTop.untop₀_coe, show (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from rfl,
      WithTop.coe_lt_coe, WithTop.coe_lt_coe]
    exact ⟨lt_or_gt_of_ne, fun h ↦ h.elim ne_of_lt ne_of_gt⟩
  have hdeg := QuadraticDifferential.degree_divisor_sphere hm hnt
  change ∑ x ∈ q.divisor.support, WeilDivisor.coeff q.divisor x = -4 at hdeg
  rw [hunion, Finset.sum_union hdisj] at hdeg
  have hsumP : ∑ p ∈ q.poleFinset, WeilDivisor.coeff q.divisor p = -(2 * (n : ℤ)) := by
    have h2 : ∀ p ∈ q.poleFinset, WeilDivisor.coeff q.divisor p = -2 :=
      fun p hp ↦ by rw [QuadraticDifferential.coeff_divisor hm, hpole p hp]; rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_const, hcard]; simp; ring
  have hm_pos : ∀ x ∈ q.zeroFinset, 0 < m x ∧ ((m x : ℤ) : WithTop ℤ) = q.order x := fun x hx ↦ by
    have hlt := (QuadraticDifferential.mem_zeroFinset_iff hm hnt).mp hx
    have hu : 0 < (q.order x).untop₀ :=
      WithTop.coe_lt_coe.mp (WithTop.coe_untop₀_of_ne_top (hnt x) ▸ hlt)
    refine ⟨show 0 < (q.order x).untop₀.toNat by omega, ?_⟩
    rw [show (m x : ℤ) = (q.order x).untop₀ from Int.toNat_of_nonneg hu.le,
      WithTop.coe_untop₀_of_ne_top (hnt x)]
  have hsumZ_eq : (∑ x ∈ q.zeroFinset, (m x : ℤ)) = 2 * (n : ℤ) - 4 := by
    have hZ_congr : ∀ x ∈ q.zeroFinset, WeilDivisor.coeff q.divisor x = (m x : ℤ) := fun x hx ↦ by
      rw [QuadraticDifferential.coeff_divisor hm]
      exact WithTop.coe_injective
        ((WithTop.coe_untop₀_of_ne_top (hnt x)).trans (hm_pos x hx).2.symm)
    rw [← Finset.sum_congr rfl hZ_congr]; linarith
  have hsumZ_nonneg : (0 : ℤ) ≤ ∑ x ∈ q.zeroFinset, (m x : ℤ) :=
    Finset.sum_nonneg fun x _ ↦ Nat.cast_nonneg _
  have hn_ge : 2 ≤ n := by omega
  have hsumZ_nat : ∑ x ∈ q.zeroFinset, m x = 2 * n - 4 := by
    have hcast : ((∑ x ∈ q.zeroFinset, m x : ℕ) : ℤ) = 2 * (n : ℤ) - 4 := by
      push_cast; exact hsumZ_eq
    omega
  have hdeg_fin : Fintype.card (Fin (2 * n - 4)) + 4 = 2 * Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]; omega
  let eP : Fin n ≃ q.poleFinset := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let ZSig := Σ x : q.zeroFinset, Fin (m x.1)
  have hcardZSig : Fintype.card ZSig = 2 * n - 4 := by
    rw [Fintype.card_sigma]
    simpa [Fintype.card_fin, Finset.sum_attach] using hsumZ_nat
  let eZ : Fin (2 * n - 4) ≃ ZSig := (Fintype.equivFinOfCardEq hcardZSig).symm
  let P : Fin n → ℂ × ℂ := fun j ↦ toUnitVec (eP j).1
  let Z : Fin (2 * n - 4) → ℂ × ℂ := fun i ↦ toUnitVec (eZ i).1.1
  have hP_unit : ∀ j, isUnitVec (P j) := fun _ ↦ isUnitVec_toUnitVec _
  have hZ_unit : ∀ i, isUnitVec (Z i) := fun _ ↦ isUnitVec_toUnitVec _
  have hP_inj : Function.Injective (fun j ↦ homPoint (P j)) := fun _ _ h ↦ by
    simp only [P, homPoint_toUnitVec] at h; exact eP.injective (Subtype.ext h)
  have hP_mem : ∀ x, x ∈ q.poleFinset ↔ ∃ j, homPoint (P j) = x := fun x ↦
    ⟨fun hx ↦ ⟨eP.symm ⟨x, hx⟩, by simp [P, homPoint_toUnitVec]⟩,
      fun ⟨j, hj⟩ ↦ by rw [← hj]; simp only [P, homPoint_toUnitVec]; exact (eP j).2⟩
  have hZ_mem : ∀ x, x ∈ q.zeroFinset ↔ ∃ i, homPoint (Z i) = x := fun x ↦
    ⟨fun hx ↦ ⟨eZ.symm ⟨⟨x, hx⟩, ⟨0, (hm_pos x hx).1⟩⟩, by simp [Z, homPoint_toUnitVec]⟩,
      fun ⟨i, hi⟩ ↦ by rw [← hi]; simp only [Z, homPoint_toUnitVec]; exact (eZ i).1.2⟩
  have hord_eq_of_ne : ∀ {c : ℂ}, c ≠ 0 → ∀ x : OnePoint ℂ, q.order x = (qRat c P Z).order x := by
    intro c hc x
    rw [order_qRat hdeg_fin hc hP_unit hZ_unit x]
    have hcard_P : (Finset.univ.filter (fun j : Fin n ↦ homPoint (P j) = x)).card =
        if x ∈ q.poleFinset then 1 else 0 := by
      by_cases hx : x ∈ q.poleFinset
      · simp only [hx, ↓reduceIte]
        obtain ⟨j₀, hj₀⟩ := (hP_mem x).mp hx
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ homPoint (P j) = x) = {j₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ hP_inj (h.trans hj₀.symm), fun h ↦ h ▸ hj₀⟩
        rw [hfilt, Finset.card_singleton]
      · simp only [hx, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ h; exact hx ((hP_mem x).mpr ⟨j, h⟩)
    have hcard_Z : (Finset.univ.filter (fun i : Fin (2 * n - 4) ↦ homPoint (Z i) = x)).card =
        if x ∈ q.zeroFinset then m x else 0 := by
      by_cases hx : x ∈ q.zeroFinset
      · simp only [hx, ↓reduceIte]
        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (m x))))
          (fun i hi ↦ (eZ i).2.cast (by
            have hEq : (eZ i).1.1 = x := by
              simpa [Z, homPoint_toUnitVec] using (Finset.mem_filter.mp hi).2
            rw [hEq]))
          (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun k _ ↦ ?_)).trans
          (by simp)
        · have hx₁ : (eZ i₁).1.1 = x := by
            simpa [Z, homPoint_toUnitVec] using (Finset.mem_filter.mp hi₁).2
          have hx₂ : (eZ i₂).1.1 = x := by
            simpa [Z, homPoint_toUnitVec] using (Finset.mem_filter.mp hi₂).2
          have hval : ((eZ i₁).2 : ℕ) = ((eZ i₂).2 : ℕ) := by simpa using congrArg Fin.val heq
          apply eZ.injective
          cases h1 : eZ i₁ with
          | mk a₁ b₁ =>
            cases h2 : eZ i₂ with
            | mk a₂ b₂ =>
              rw [h1] at hx₁ hval; rw [h2] at hx₂ hval
              have ha : a₁ = a₂ := Subtype.ext (hx₁.trans hx₂.symm)
              subst ha; exact congrArg (Sigma.mk a₁) (Fin.ext hval)
        · refine ⟨eZ.symm ⟨⟨x, hx⟩, k⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Z, homPoint_toUnitVec]⟩,
            Fin.ext (by simp only [Fin.val_cast]; rw [eZ.apply_symm_apply])⟩
      · simp only [hx, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ h; exact hx ((hZ_mem x).mpr ⟨i, h⟩)
    rw [hcard_P, hcard_Z]
    by_cases hxP : x ∈ q.poleFinset
    · have hxZ : x ∉ q.zeroFinset := fun hz ↦ Finset.disjoint_left.mp hdisj hxP hz
      simp only [hxP, hxZ, ↓reduceIte]; rw [hpole x hxP]; norm_num
    · by_cases hxZ : x ∈ q.zeroFinset
      · simp only [hxP, hxZ, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
        exact (hm_pos x hxZ).2.symm
      · simp only [hxP, hxZ, ↓reduceIte]
        have hle : q.order x ≤ 0 := not_lt.mp fun hlt ↦
          hxZ ((QuadraticDifferential.mem_zeroFinset_iff hm hnt).mpr hlt)
        have hge : 0 ≤ q.order x := not_lt.mp fun hlt ↦
          hxP ((QuadraticDifferential.mem_poleFinset_iff hm hnt).mpr hlt)
        simpa using le_antisymm hle hge
  have hord_eq : ∀ x : OnePoint ℂ, q.order x = (qRat 1 P Z).order x := hord_eq_of_ne one_ne_zero
  -- The meromorphic quotient `q.coeff affineChart / ratFun P Z` has order `0` everywhere including
  -- `∞`, hence extends to a bounded entire function, hence a nonzero constant `c`.
  let hAff : ℂ → ℂ := fun z ↦ q.coeff affineChart z / ratFun P Z z
  have hhAff_mero : _root_.MeromorphicOn hAff univ := fun z _ ↦ by
    have hm1 : _root_.MeromorphicAt (q.coeff affineChart) z := by
      simpa [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_coe,
        OnePoint.affineChart_coe] using hm (z : OnePoint ℂ)
    exact hm1.div (meromorphicAt_ratFun P Z z)
  have hhAff_ord : ∀ z : ℂ, _root_.meromorphicOrderAt hAff z = (0 : ℤ) := fun z ↦ by
    have hm1 : _root_.MeromorphicAt (q.coeff affineChart) z := by
      simpa [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_coe,
        OnePoint.affineChart_coe] using hm (z : OnePoint ℂ)
    have hq_ord : _root_.meromorphicOrderAt (q.coeff affineChart) z = q.order (z : OnePoint ℂ) := by
      rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    have hr_ord : _root_.meromorphicOrderAt (ratFun P Z) z =
        (qRat 1 P Z).order (z : OnePoint ℂ) := by
      rw [QuadraticDifferential.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
        show (qRat 1 P Z).coeff affineChart = ratFun P Z from
          funext fun t ↦ by rw [qRat, coeff_mkSphereQuadDiff_affineChart, one_mul]]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, q.order (z : OnePoint ℂ) = (k : WithTop ℤ) :=
      ⟨(q.order (z : OnePoint ℂ)).untop₀, (WithTop.coe_untop₀_of_ne_top (hnt _)).symm⟩
    rw [show hAff = q.coeff affineChart / ratFun P Z from rfl,
      _root_.meromorphicOrderAt_div hm1 (meromorphicAt_ratFun P Z z),
      hq_ord, hr_ord, ← hord_eq (z : OnePoint ℂ), hk,
      sub_eq_add_neg, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add,
      add_neg_cancel]
  let h : ℂ → ℂ := toMeromorphicNFOn hAff univ
  have hh_an : ∀ z : ℂ, AnalyticAt ℂ h z := fun z ↦
    (meromorphicNFOn_toMeromorphicNFOn hAff univ
      (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by rw [meromorphicOrderAt_toMeromorphicNFOn hhAff_mero (mem_univ z), hhAff_ord z]; decide)
  have hh_diff : Differentiable ℂ h := fun z ↦ (hh_an z).differentiableAt
  let hInf : ℂ → ℂ := fun w ↦ q.coeff invChart w / ratFunInf P Z w
  have hmInf1 : _root_.MeromorphicAt (q.coeff invChart) 0 := by
    simpa [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_infty,
      OnePoint.invChart_infty] using hm ∞
  have hmInf2 : _root_.MeromorphicAt (ratFunInf P Z) 0 := meromorphicAt_ratFunInf P Z 0
  have hhInf_ord : _root_.meromorphicOrderAt hInf 0 = (0 : ℤ) := by
    have hq_ord : _root_.meromorphicOrderAt (q.coeff invChart) 0 = q.order ∞ := by
      rw [QuadraticDifferential.order_def, OnePoint.chartAt_infty, OnePoint.invChart_infty]
    have hr_ord : _root_.meromorphicOrderAt (ratFunInf P Z) 0 = (qRat 1 P Z).order ∞ := by
      rw [QuadraticDifferential.order_def, OnePoint.chartAt_infty, OnePoint.invChart_infty]
      refine (_root_.meromorphicOrderAt_congr ?_).symm
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [qRat, coeff_mkSphereQuadDiff_invChart_ne_zero _ _ hw, one_mul,
        ratFun_inv_div_pow_four hdeg_fin P Z hw]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, q.order ∞ = (k : WithTop ℤ) :=
      ⟨(q.order ∞).untop₀, (WithTop.coe_untop₀_of_ne_top (hnt ∞)).symm⟩
    rw [show hInf = q.coeff invChart / ratFunInf P Z from rfl,
      _root_.meromorphicOrderAt_div hmInf1 hmInf2, hq_ord, hr_ord, ← hord_eq ∞, hk,
      sub_eq_add_neg, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add,
      add_neg_cancel]
  have hmInf : _root_.MeromorphicAt hInf 0 := hmInf1.div hmInf2
  have hnfInf_an : AnalyticAt ℂ (toMeromorphicNFAt hInf 0) 0 := by
    have hnf : MeromorphicNFAt (toMeromorphicNFAt hInf 0) 0 := meromorphicNFAt_toMeromorphicNFAt
    rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt,
      hmInf.meromorphicOrderAt_toMeromorphicNFAt, hhInf_ord]; decide
  have hInf_bd : ∃ R > 0, ∃ C : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖h z‖ ≤ C := by
    have hmem : ∀ᶠ w in 𝓝 (0 : ℂ),
        ‖toMeromorphicNFAt hInf 0 w‖ ≤ ‖toMeromorphicNFAt hInf 0 0‖ + 1 :=
      hnfInf_an.continuousAt.norm.eventually (ge_mem_nhds (by linarith))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hmem (eventually_nhdsWithin_iff.mp hmInf.eq_nhdsNE_toMeromorphicNFAt.symm))
    let S : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹'
      ((q.poleFinset ∪ q.zeroFinset : Finset (OnePoint ℂ)) : Set (OnePoint ℂ))
    have hS_fin : S.Finite :=
      (q.poleFinset ∪ q.zeroFinset).finite_toSet.preimage OnePoint.coe_injective.injOn
    obtain ⟨r₀, hr₀⟩ := hS_fin.isBounded.subset_ball (0 : ℂ)
    let R : ℝ := max (2 / δ) (max r₀ 1 + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨R, hR_pos, ‖toMeromorphicNFAt hInf 0 0‖ + 1, fun z hzR ↦ ?_⟩
    have hz_ne0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR_pos hzR)
    have hz_notS : z ∉ S := fun hzS ↦ by
      have h1 : ‖z‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hr₀ hzS
      have h2 := le_trans (le_max_right (2 / δ) (max r₀ 1 + 1)) hzR
      linarith [le_max_left r₀ (1 : ℝ)]
    have hz_notP : (z : OnePoint ℂ) ∉ q.poleFinset := fun h1 ↦ hz_notS (Finset.mem_union_left _ h1)
    have hz_notZ : (z : OnePoint ℂ) ∉ q.zeroFinset := fun h1 ↦ hz_notS (Finset.mem_union_right _ h1)
    have hrat_ne : ratFun P Z z ≠ 0 := div_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦
        hz_notZ ((hZ_mem _).mpr ⟨i, ((homLin_eq_zero_iff (hZ_unit i) z).mp h0).symm⟩))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 fun h0 ↦
        hz_notP ((hP_mem _).mpr ⟨j, ((homLin_eq_zero_iff (hP_unit j) z).mp h0).symm⟩))
    have hq_an : AnalyticAt ℂ (q.coeff affineChart) z := by
      simpa [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe,
        OnePoint.affineChart_coe] using hhol _ hz_notP
    have hr_an : AnalyticAt ℂ (ratFun P Z) z :=
      (analyticAt_finset_prod Finset.univ fun i _ ↦ analyticAt_homLin (Z i) z).div
        (analyticAt_finset_prod Finset.univ fun j _ ↦ (analyticAt_homLin (P j) z).pow 2)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 fun h0 ↦
          hz_notP ((hP_mem _).mpr ⟨j, ((homLin_eq_zero_iff (hP_unit j) z).mp h0).symm⟩))
    have hhAff_an : AnalyticAt ℂ hAff z := hq_an.div hr_an hrat_ne
    have hh_eq : h z = hAff z := by
      have h1 := toMeromorphicNFOn_eq_toMeromorphicNFAt hhAff_mero (mem_univ z)
      rwa [toMeromorphicNFAt_eq_self.mpr hhAff_an.meromorphicNFAt] at h1
    have hinv_ball : z⁻¹ ∈ ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      have h2 : (‖z‖)⁻¹ ≤ (2 / δ)⁻¹ := inv_anti₀ (by positivity) (le_trans (le_max_left _ _) hzR)
      have h3 : (2 / δ)⁻¹ = δ / 2 := by field_simp [hδ_pos.ne']
      linarith
    have hbd_z := hδ_sub hinv_ball
    have hinf_eq : hInf z⁻¹ = hAff z := by
      simp only [hInf, hAff, coeff_invChart_of_affineChart q (inv_ne_zero hz_ne0), inv_inv,
        ← ratFun_inv_div_pow_four hdeg_fin P Z (inv_ne_zero hz_ne0), inv_inv]
      have hw4 : (z⁻¹) ^ 4 ≠ 0 := pow_ne_zero 4 (inv_ne_zero hz_ne0)
      field_simp [hw4]
    rw [hh_eq, ← hinf_eq, ← hbd_z.2 (inv_ne_zero hz_ne0)]
    exact hbd_z.1
  obtain ⟨R, hR_pos, C₁, hC₁⟩ := hInf_bd
  obtain ⟨x, _, hC₂⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    (nonempty_closedBall.mpr hR_pos.le) hh_diff.continuous.norm.continuousOn
  have hbd_range : Bornology.IsBounded (range h) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max C₁ ‖h x‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases le_or_gt R ‖z‖ with hge | hlt
    · exact (hC₁ z hge).trans (le_max_left _ _)
    · exact (hC₂ (by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le)).trans
        (le_max_right _ _)
  let c : ℂ := h 0
  have hh_const : ∀ z : ℂ, h z = c := fun z ↦ hh_diff.apply_eq_apply_of_bounded hbd_range z 0
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hord0 : _root_.meromorphicOrderAt h 0 = (0 : ℤ) := by
      rw [meromorphicOrderAt_toMeromorphicNFOn hhAff_mero (mem_univ 0), hhAff_ord 0]
    rw [show h = fun _ ↦ 0 from funext fun z ↦ (hh_const z).trans hc0,
      _root_.meromorphicOrderAt_const] at hord0
    simp at hord0
  let M : ℝ := ‖c‖
  have hM_pos : 0 < M := norm_pos_iff.mpr hc_ne
  let u : ℂ := c / (M : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, M, norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      div_self hM_pos.ne']
  have hc_eq : (M : ℂ) * u = c := mul_div_cancel₀ c (Complex.ofReal_ne_zero.mpr hM_pos.ne')
  refine ⟨hn_ge, P, Z, M, u, hP_unit, hZ_unit, hM_pos, hu_norm, hP_inj, hP_mem, hZ_mem,
    hc_eq.symm ▸ hord_eq_of_ne hc_ne, fun z hzP ↦ ?_⟩
  rw [hc_eq]
  have hq_cont : ContinuousAt (q.coeff affineChart) z := by
    have hhol' := hhol _ hzP
    rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe,
      OnePoint.affineChart_coe] at hhol'
    exact hhol'.continuousAt
  have hr_cont : ContinuousAt (fun t ↦ c * ratFun P Z t) z := by
    have hden_ne : ∏ j : Fin n, homLin (P j) z ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 fun h0 ↦
        hzP ((hP_mem _).mpr ⟨j, ((homLin_eq_zero_iff (hP_unit j) z).mp h0).symm⟩)
    unfold ratFun
    exact continuousAt_const.mul
      ((continuous_finsetProd _ fun i _ ↦ continuous_homLin (Z i)).continuousAt.div
        (continuous_finsetProd _ fun j _ ↦ (continuous_homLin (P j)).pow 2).continuousAt hden_ne)
  refine tendsto_nhds_unique (hq_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
    ((hr_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))).congr' ?_)
  have hS_fin : (((↑) : ℂ → OnePoint ℂ) ⁻¹'
      ((q.poleFinset ∪ q.zeroFinset : Finset (OnePoint ℂ)) : Set (OnePoint ℂ))).Finite :=
    (q.poleFinset ∪ q.zeroFinset).finite_toSet.preimage OnePoint.coe_injective.injOn
  filter_upwards [hhAff_mero.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z),
    eventually_nhdsWithin_avoid_finite hS_fin z] with t ht htS
  have hrat_ne : ratFun P Z t ≠ 0 := div_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ htS (Finset.mem_union_right _
      ((hZ_mem _).mpr ⟨i, ((homLin_eq_zero_iff (hZ_unit i) t).mp h0).symm⟩)))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 fun h0 ↦ htS (Finset.mem_union_left _
      ((hP_mem _).mpr ⟨j, ((homLin_eq_zero_iff (hP_unit j) t).mp h0).symm⟩)))
  rw [(hh_const t).symm.trans ht, div_mul_cancel₀ _ hrat_ne]

/-! ### 3. Explicit Polynomial Three-Point Möbius Normalizer -/

/-- Homogeneous `2 × 2` determinant `v.1 * w.2 - v.2 * w.1`. -/
@[expose] def hDet (v w : ℂ × ℂ) : ℂ := v.1 * w.2 - v.2 * w.1

/-- `hDet v w = 0` iff `homPoint v = homPoint w` on the unit sphere. -/
lemma hDet_eq_zero_iff {v w : ℂ × ℂ} (hv : isUnitVec v) (hw : isUnitVec w) :
    hDet v w = 0 ↔ homPoint v = homPoint w := by
  unfold hDet homPoint
  by_cases hv2 : v.2 = 0 <;> by_cases hw2 : w.2 = 0
  · simp [hv2, hw2]
  · have hv1 : v.1 ≠ 0 := (isUnitVec_ne_zero hv).resolve_right (not_not.mpr hv2)
    simp [hv2, hw2, mul_ne_zero hv1 hw2, (OnePoint.coe_ne_infty _).symm]
  · have hw1 : w.1 ≠ 0 := (isUnitVec_ne_zero hw).resolve_right (not_not.mpr hw2)
    simp [hv2, hw2, mul_ne_zero hv2 hw1, OnePoint.coe_ne_infty]
  · simp only [hv2, hw2, ↓reduceIte, OnePoint.coe_eq_coe]
    constructor
    · intro h; field_simp [hv2, hw2]; linear_combination h
    · intro h
      have h1 : v.1 * w.2 = w.1 * v.2 := by
        have := congrArg (fun t ↦ t * (v.2 * w.2)) h
        field_simp [hv2, hw2] at this
        linear_combination this
      linear_combination h1

/-- Polynomial Möbius matrix sending `(0, 1, ∞)` to `(homPoint v₀, homPoint v₁, homPoint v₂)`. -/
@[expose] def mobOfThree (v₀ v₁ v₂ : ℂ × ℂ)
    (h01 : hDet v₀ v₁ ≠ 0) (h12 : hDet v₁ v₂ ≠ 0) (h02 : hDet v₀ v₂ ≠ 0) : GL (Fin 2) ℂ :=
  mkGL2 (hDet v₀ v₁ * v₂.1) (hDet v₁ v₂ * v₀.1)
    (hDet v₀ v₁ * v₂.2) (hDet v₁ v₂ * v₀.2) (by
      have hfac : hDet v₀ v₁ * v₂.1 * (hDet v₁ v₂ * v₀.2) -
          hDet v₁ v₂ * v₀.1 * (hDet v₀ v₁ * v₂.2) =
          -(hDet v₀ v₁ * hDet v₁ v₂ * hDet v₀ v₂) := by unfold hDet; ring
      rw [hfac]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h01 h12) h02))

private lemma smul_of_proportional {a b c d t : ℂ} (hdet : a * d - b * c ≠ 0)
    (ht : t ≠ 0) (v : ℂ × ℂ) {z : ℂ} (hnum : a * z + b = t * v.1) (hden : c * z + d = t * v.2) :
    mkGL2 a b c d hdet • (z : OnePoint ℂ) = homPoint v := by
  rw [OnePoint.smul_some_eq_ite]
  have hd : mkGL2 a b c d hdet 1 0 * z + mkGL2 a b c d hdet 1 1 = t * v.2 := by
    simpa [mkGL2_val] using hden
  have hn : mkGL2 a b c d hdet 0 0 * z + mkGL2 a b c d hdet 0 1 = t * v.1 := by
    simpa [mkGL2_val] using hnum
  rw [hd, hn]
  unfold homPoint
  by_cases hv2 : v.2 = 0
  · simp [hv2]
  · have htv2 : t * v.2 ≠ 0 := mul_ne_zero ht hv2
    simp only [htv2, hv2, ↓reduceIte, OnePoint.coe_eq_coe]
    field_simp [ht, hv2]

/-- `mobOfThree` maps `0` to `homPoint v₀`. -/
lemma mobOfThree_smul_zero {v₀ v₁ v₂ : ℂ × ℂ}
    (h01 : hDet v₀ v₁ ≠ 0) (h12 : hDet v₁ v₂ ≠ 0) (h02 : hDet v₀ v₂ ≠ 0) :
    mobOfThree v₀ v₁ v₂ h01 h12 h02 • ((0 : ℂ) : OnePoint ℂ) = homPoint v₀ :=
  smul_of_proportional _ h12 v₀ (by ring) (by ring)

/-- `mobOfThree` maps `1` to `homPoint v₁`. -/
lemma mobOfThree_smul_one {v₀ v₁ v₂ : ℂ × ℂ}
    (h01 : hDet v₀ v₁ ≠ 0) (h12 : hDet v₁ v₂ ≠ 0) (h02 : hDet v₀ v₂ ≠ 0) :
    mobOfThree v₀ v₁ v₂ h01 h12 h02 • ((1 : ℂ) : OnePoint ℂ) = homPoint v₁ :=
  smul_of_proportional _ h02 v₁ (by unfold hDet; ring) (by unfold hDet; ring)

/-- `mobOfThree` maps `∞` to `homPoint v₂`. -/
lemma mobOfThree_smul_infty {v₀ v₁ v₂ : ℂ × ℂ}
    (h01 : hDet v₀ v₁ ≠ 0) (h12 : hDet v₁ v₂ ≠ 0) (h02 : hDet v₀ v₂ ≠ 0) :
    mobOfThree v₀ v₁ v₂ h01 h12 h02 • (∞ : OnePoint ℂ) = homPoint v₂ := by
  rw [OnePoint.smul_infty_eq_ite]
  have h10 : mobOfThree v₀ v₁ v₂ h01 h12 h02 1 0 = hDet v₀ v₁ * v₂.2 := by simp [mobOfThree]
  have h00 : mobOfThree v₀ v₁ v₂ h01 h12 h02 0 0 = hDet v₀ v₁ * v₂.1 := by simp [mobOfThree]
  rw [h10, h00]
  unfold homPoint
  by_cases hv2 : v₂.2 = 0
  · simp [hv2]
  · have hden : hDet v₀ v₁ * v₂.2 ≠ 0 := mul_ne_zero h01 hv2
    simp only [hden, hv2, ↓reduceIte, OnePoint.coe_eq_coe]
    field_simp [h01, hv2]

/-- Homogeneous cross-ratio of four vectors in `ℂ × ℂ`. -/
@[expose] def homCrossRatio (v₀ v₁ v₂ v₃ : ℂ × ℂ) : ℂ :=
  (hDet v₁ v₂ * hDet v₃ v₀) / (hDet v₀ v₁ * hDet v₂ v₃)

/-- `mobOfThree` maps `homCrossRatio v₀ v₁ v₂ v₃` to `homPoint v₃`. -/
lemma mobOfThree_smul_homCrossRatio {v₀ v₁ v₂ v₃ : ℂ × ℂ}
    (h01 : hDet v₀ v₁ ≠ 0) (h12 : hDet v₁ v₂ ≠ 0) (h02 : hDet v₀ v₂ ≠ 0)
    (h23 : hDet v₂ v₃ ≠ 0) :
    mobOfThree v₀ v₁ v₂ h01 h12 h02 • ((homCrossRatio v₀ v₁ v₂ v₃ : ℂ) : OnePoint ℂ) =
      homPoint v₃ := by
  let t : ℂ := -(hDet v₁ v₂ * hDet v₀ v₂ / hDet v₂ v₃)
  have ht : t ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero h12 h02) h23)
  refine smul_of_proportional _ ht v₃ ?_ ?_
  · simp only [homCrossRatio, t]
    field_simp [h01, h23]
    unfold hDet; ring
  · simp only [homCrossRatio, t]
    field_simp [h01, h23]
    unfold hDet; ring

/-- Affine-chart coefficient transformation of a quadratic differential under Möbius pullback. -/
lemma coeff_pullback_mobius (q : QuadraticDifferential (OnePoint ℂ))
    (g : GL (Fin 2) ℂ) {z : ℂ} (hz : g 1 0 * z + g 1 1 ≠ 0) :
    (q.pullback (mobiusDiffeomorph g)).coeff affineChart z =
      q.coeff affineChart ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) *
        ((g : Matrix (Fin 2) (Fin 2) ℂ).det / (g 1 0 * z + g 1 1) ^ 2) ^ 2 := by
  have hgz : mobiusDiffeomorph g (z : OnePoint ℂ) =
      (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ) := by
    rw [mobiusDiffeomorph_apply, OnePoint.smul_some_eq_ite]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hz
  have hpb := q.coeff_pullback (φ := mobiusDiffeomorph g) (x := (z : OnePoint ℂ))
    affineChart_mem_maxAtlas affineChart_mem_maxAtlas (by simp) (by simp [hgz])
    ((mobiusDiffeomorph g).contMDiff.mdifferentiable (by simp) _)
  rw [OnePoint.affineChart_coe, hgz, OnePoint.affineChart_coe] at hpb
  have hcont : ContinuousAt (fun w : ℂ ↦ g 1 0 * w + g 1 1) z := by fun_prop
  have hev : ((affineChart ∘ mobiusDiffeomorph g) ∘ affineChart.symm) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1) := by
    filter_upwards [hcont.eventually_ne hz] with w hw
    simp only [Function.comp_apply, OnePoint.affineChart_symm_apply, mobiusDiffeomorph_apply,
      OnePoint.smul_some_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h hw),
      OnePoint.affineChart_coe]
  have hd : HasDerivAt (fun w : ℂ ↦ (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1))
      ((g : Matrix (Fin 2) (Fin 2) ℂ).det / (g 1 0 * z + g 1 1) ^ 2) z := by
    refine ((((hasDerivAt_id' z).const_mul (g 0 0)).add_const (g 0 1)).div
      (((hasDerivAt_id' z).const_mul (g 1 0)).add_const (g 1 1)) hz).congr_deriv ?_
    rw [Matrix.det_fin_two]; ring
  rw [hpb, hev.deriv_eq, hd.deriv]

/-! ### 4. Uniform Holomorphic Primitives and Gaussian-Rational Sampling -/

/-- Gaussian rationals `ℚ + i ℚ` are dense in `ℂ`. -/
lemma dense_gaussRat : Dense (range fun p : ℚ × ℚ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) := by
  rw [Metric.dense_iff]; intro z r hr
  obtain ⟨a, ha⟩ := exists_rat_btwn (show z.re - r / 2 < z.re + r / 2 by linarith)
  obtain ⟨b, hb⟩ := exists_rat_btwn (show z.im - r / 2 < z.im + r / 2 by linarith)
  refine ⟨(a : ℂ) + (b : ℂ) * I, ?_, ⟨(a, b), rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, show ((a : ℂ) + (b : ℂ) * I) - z =
    (((a : ℝ) - z.re : ℝ) : ℂ) + (((b : ℝ) - z.im : ℝ) : ℂ) * I by apply Complex.ext <;> simp]
  have hre : ‖(((a : ℝ) - z.re : ℝ) : ℂ)‖ < r / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have him : ‖(((b : ℝ) - z.im : ℝ) : ℂ) * I‖ < r / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- A holomorphic function with nonzero derivative at `z₀` takes distinct real parts at two
Gaussian rationals in `ball z₀ r`. -/
lemma exists_two_rat_re_ne {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (ball z₀ r)) (hd_ne : deriv H z₀ ≠ 0) :
    ∃ (a₁ b₁ a₂ b₂ : ℚ),
      ((a₁ : ℂ) + (b₁ : ℂ) * I) ∈ ball z₀ r ∧
      ((a₂ : ℂ) + (b₂ : ℂ) * I) ∈ ball z₀ r ∧
      (H ((a₁ : ℂ) + (b₁ : ℂ) * I)).re ≠ (H ((a₂ : ℂ) + (b₂ : ℂ) * I)).re := by
  obtain ⟨_, hmem₁, ⟨⟨a₁, b₁⟩, rfl⟩⟩ :=
    dense_gaussRat.inter_open_nonempty (ball z₀ r) isOpen_ball ⟨z₀, mem_ball_self hr⟩
  by_contra hall; push Not at hall
  have hconst_ball : ∀ z ∈ ball z₀ r, (H z).re = (H ((a₁ : ℂ) + (b₁ : ℂ) * I)).re := by
    intro z hz
    let D : Set ℂ := ball z₀ r ∩ range (fun p : ℚ × ℚ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
    have hcl : z ∈ closure D := Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨y, ⟨hyB, hyε⟩, hyR⟩ := dense_gaussRat.inter_open_nonempty _
        (isOpen_ball.inter isOpen_ball) ⟨z, hz, mem_ball_self hε⟩
      exact ⟨y, ⟨hyB, hyR⟩, by simpa [dist_comm] using hyε⟩
    have hne_bot : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    refine tendsto_nhds_unique
      ((Complex.continuous_re.comp_continuousOn hH.continuousOn).continuousAt
        (isOpen_ball.mem_nhds hz) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := D)))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall ?_))
    rintro w ⟨hwB, ⟨⟨a₂, b₂⟩, rfl⟩⟩; exact hall a₁ b₁ a₂ b₂ hmem₁ hwB
  have hre_dir : ∀ v : ℂ, (deriv H z₀ * v).re = 0 := fun v ↦ by
    have hdH := (hH.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ z₀ + (t : ℂ) * v) v 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const v).const_add z₀
    have hd_line : HasDerivAt (fun t : ℝ ↦ H (z₀ + (t : ℂ) * v)) (deriv H z₀ * v) 0 := by
      refine (((show HasDerivAt H (deriv H z₀) (z₀ + ((0 : ℝ) : ℂ) * v) by simpa using hdH
        ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 h1).congr_deriv (by simp [mul_comm])
    have hev_const : (fun t : ℝ ↦ (H (z₀ + (t : ℂ) * v)).re) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ (H ((a₁ : ℂ) + (b₁ : ℂ) * I)).re := by
      have hcont : ContinuousAt (fun t : ℝ ↦ z₀ + (t : ℂ) * v) 0 := by fun_prop
      have hmem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z₀ + (t : ℂ) * v ∈ ball z₀ r :=
        hcont.eventually (show ball z₀ r ∈ 𝓝 (z₀ + ((0 : ℝ) : ℂ) * v) by
          simpa using ball_mem_nhds z₀ hr)
      exact hmem.mono fun t ht ↦ hconst_ball _ ht
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_line).unique
      ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev_const)
  exact hd_ne (Complex.ext (by simpa using hre_dir 1) (by
    have := hre_dir I
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub,
      neg_eq_zero] at this
    exact this))

/-- Uniform holomorphic square-root primitives for uniformly converging nonvanishing holomorphic
functions on a ball. -/
lemma exists_uniform_sqrt_primitive {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {FSeq : ℕ → ℂ → ℂ} {FStar : ℂ → ℂ}
    (hFSeq_diff : ∀ n, DifferentiableOn ℂ (FSeq n) (ball z₀ r))
    (hFStar_diff : DifferentiableOn ℂ FStar (ball z₀ r))
    (hFStar_ne : FStar z₀ ≠ 0)
    (hFStar_close : ∀ z ∈ closedBall z₀ r, ‖FStar z / FStar z₀ - 1‖ ≤ 1 / 4)
    (hF_unif : TendstoUniformlyOn FSeq FStar atTop (closedBall z₀ r)) :
    ∃ (N : ℕ) (HSeq : ℕ → ℂ → ℂ) (HStar : ℂ → ℂ),
      DifferentiableOn ℂ HStar (ball z₀ r) ∧
      (∀ z ∈ ball z₀ r, (deriv HStar z) ^ 2 = FStar z) ∧
      (∀ n ≥ N, DifferentiableOn ℂ (HSeq n) (ball z₀ r) ∧
        ∀ z ∈ ball z₀ r, (deriv (HSeq n) z) ^ 2 = FSeq n z) ∧
      TendstoUniformlyOn HSeq HStar atTop (ball z₀ r) ∧
      TendstoUniformlyOn (fun n ↦ deriv (HSeq n)) (deriv HStar) atTop (ball z₀ r) := by
  let α : ℂ := FStar z₀
  let s₀ : ℂ := Complex.exp (Complex.log α / 2)
  have hs₀_sq : s₀ ^ 2 = α := by
    change Complex.exp (Complex.log α / 2) ^ 2 = α
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hFStar_ne]
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hFStar_ne
  have hdiv_unif : TendstoUniformlyOn (fun n z ↦ FSeq n z / α) (fun z ↦ FStar z / α)
      atTop (closedBall z₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff] at hF_unif ⊢
    intro ε hε
    filter_upwards [hF_unif (ε * ‖α‖) (mul_pos hε hα_pos)] with n hn z hz
    rw [dist_eq_norm, ← sub_div, norm_div, div_lt_iff₀ hα_pos]
    simpa [dist_eq_norm] using hn z hz
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, ∀ z ∈ closedBall z₀ r, ‖FSeq n z / α - 1‖ ≤ 1 / 2 :=
    eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hdiv_unif (1 / 4) (by norm_num)).mono
      fun n hn z hz ↦ by
        have h1 : ‖FSeq n z / α - FStar z / α‖ < 1 / 4 := by
          simpa [dist_eq_norm, norm_sub_rev] using hn z hz
        calc ‖FSeq n z / α - 1‖ = ‖(FSeq n z / α - FStar z / α) + (FStar z / α - 1)‖ := by ring_nf
          _ ≤ ‖FSeq n z / α - FStar z / α‖ + ‖FStar z / α - 1‖ := norm_add_le _ _
          _ ≤ 1 / 2 := by linarith [hFStar_close z hz])
  let φ : ℂ → ℂ := fun w ↦ s₀ * Complex.exp (Complex.log w / 2)
  have hslit_of_ball : ∀ w ∈ closedBall (1 : ℂ) (1 / 2), w ∈ Complex.slitPlane := fun w hw ↦ by
    rw [Complex.mem_slitPlane_iff]; left
    have h1 : ‖w - 1‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hre := (abs_le.mp (Complex.abs_re_le_norm (w - 1))).1
    simp only [Complex.sub_re, Complex.one_re] at hre; linarith
  have hφ_diff : ∀ w ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ φ w := fun w hw ↦
    (differentiableAt_const s₀).mul
      (((Complex.differentiableAt_log (hslit_of_ball w hw)).div_const 2).cexp)
  have hφ_uc : UniformContinuousOn φ (closedBall (1 : ℂ) (1 / 2)) :=
    (isCompact_closedBall (1 : ℂ) (1 / 2)).uniformContinuousOn_of_continuous fun w hw ↦
      (hφ_diff w hw).continuousAt.continuousWithinAt
  have hφ_sq : ∀ w ∈ closedBall (1 : ℂ) (1 / 2), (φ w) ^ 2 = α * w := fun w hw ↦ by
    change (s₀ * Complex.exp (Complex.log w / 2)) ^ 2 = α * w
    rw [mul_pow, hs₀_sq, sq, ← Complex.exp_add, add_halves,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit_of_ball w hw))]
  let hSeq : ℕ → ℂ → ℂ := fun n z ↦ φ (FSeq n z / α)
  let hStar : ℂ → ℂ := fun z ↦ φ (FStar z / α)
  have hmemStar : ∀ z ∈ closedBall z₀ r, FStar z / α ∈ closedBall (1 : ℂ) (1 / 2) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (hFStar_close z hz).trans (by norm_num)
  have hmemSeq : ∀ n ≥ N, ∀ z ∈ closedBall z₀ r, FSeq n z / α ∈ closedBall (1 : ℂ) (1 / 2) :=
    fun n hn z hz ↦ by rw [Metric.mem_closedBall, dist_eq_norm]; exact hN n hn z hz
  have hhStar_diff : DifferentiableOn ℂ hStar (ball z₀ r) := fun z hz ↦
    ((hφ_diff _ (hmemStar z (ball_subset_closedBall hz))).comp (g := φ) z
      ((hFStar_diff.differentiableAt (isOpen_ball.mem_nhds hz)).div_const α)).differentiableWithinAt
  have hhSeq_diff : ∀ n ≥ N, DifferentiableOn ℂ (hSeq n) (ball z₀ r) := fun n hn z hz ↦
    ((hφ_diff _ (hmemSeq n hn z (ball_subset_closedBall hz))).comp (g := φ) z
      (((hFSeq_diff n).differentiableAt
        (isOpen_ball.mem_nhds hz)).div_const α)).differentiableWithinAt
  have hh_unif : TendstoUniformlyOn hSeq hStar atTop (closedBall z₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hφ_uc ε hε
    filter_upwards [eventually_ge_atTop N,
      Metric.tendstoUniformlyOn_iff.mp hdiv_unif δ hδ_pos] with n hn hclose z hz
    exact hδ _ (hmemStar z hz) _ (hmemSeq n hn z hz) (hclose z hz)
  obtain ⟨HStar0, hHStar0⟩ := hhStar_diff.isExactOn_ball
  let HStar : ℂ → ℂ := fun z ↦ HStar0 z - HStar0 z₀
  have hHStar_deriv : ∀ z ∈ ball z₀ r, HasDerivAt HStar (hStar z) z := fun z hz ↦
    (hHStar0 z hz).sub_const (HStar0 z₀)
  have hHSeq_ex : ∀ n, ∃ H : ℂ → ℂ, H z₀ = 0 ∧
      (n ≥ N → ∀ z ∈ ball z₀ r, HasDerivAt H (hSeq n z) z) := fun n ↦ by
    by_cases hn : n ≥ N
    · obtain ⟨H0, hH0⟩ := (hhSeq_diff n hn).isExactOn_ball
      exact ⟨fun z ↦ H0 z - H0 z₀, sub_self _, fun _ z hz ↦ (hH0 z hz).sub_const (H0 z₀)⟩
    · exact ⟨fun _ ↦ 0, rfl, fun h ↦ absurd h hn⟩
  choose HSeq hHSeq0 hHSeq_deriv using hHSeq_ex
  refine ⟨N, HSeq, HStar, fun z hz ↦ (hHStar_deriv z hz).differentiableAt.differentiableWithinAt,
    fun z hz ↦ by
      rw [(hHStar_deriv z hz).deriv, show (hStar z) ^ 2 = (φ (FStar z / α)) ^ 2 from rfl,
        hφ_sq _ (hmemStar z (ball_subset_closedBall hz)), mul_div_cancel₀ _ hFStar_ne],
    fun n hn ↦ ⟨fun z hz ↦ (hHSeq_deriv n hn z hz).differentiableAt.differentiableWithinAt,
      fun z hz ↦ by
        rw [(hHSeq_deriv n hn z hz).deriv, show (hSeq n z) ^ 2 = (φ (FSeq n z / α)) ^ 2 from rfl,
          hφ_sq _ (hmemSeq n hn z (ball_subset_closedBall hz)), mul_div_cancel₀ _ hFStar_ne]⟩,
    ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff] at hh_unif ⊢; intro ε hε
    filter_upwards [eventually_ge_atTop N, hh_unif (ε / (2 * r)) (by positivity)] with
      n hn hclose z hz
    have hmv := (convex_ball z₀ r).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ ((hHStar_deriv w hw).sub (hHSeq_deriv n hn w hw)).differentiableAt)
      (fun w hw ↦ by
        rw [((hHStar_deriv w hw).sub (hHSeq_deriv n hn w hw)).deriv]
        exact le_of_lt (by simpa [dist_eq_norm] using hclose w (ball_subset_closedBall hw)))
      (mem_ball_self hr) hz
    rw [Pi.sub_apply, Pi.sub_apply, show HStar z₀ - HSeq n z₀ = 0 by simp [HStar, hHSeq0 n],
      sub_zero] at hmv
    have hzr : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hmul : ε / (2 * r) * ‖z - z₀‖ < ε / (2 * r) * r :=
      mul_lt_mul_of_pos_left hzr (by positivity)
    have heq_r : ε / (2 * r) * r = ε / 2 := by field_simp [hr.ne']
    rw [dist_eq_norm]; linarith
  · rw [Metric.tendstoUniformlyOn_iff] at hh_unif ⊢; intro ε hε
    filter_upwards [eventually_ge_atTop N, hh_unif ε hε] with n hn hclose z hz
    rw [(hHStar_deriv z hz).deriv, (hHSeq_deriv n hn z hz).deriv]
    exact hclose z (ball_subset_closedBall hz)

/-! ### 5. Subsequence Extraction and Uniform Rational Convergence -/

/-- Positive real sequence subsequence trichotomy: converges to `0`, diverges to `+∞`, or
converges to a positive limit. -/
lemma trichotomy_pos_seq {M : ℕ → ℝ} (hM : ∀ n, 0 < M n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (M ∘ φ) atTop (𝓝 0) ∨ Tendsto (M ∘ φ) atTop atTop ∨
        ∃ MStar > 0, Tendsto (M ∘ φ) atTop (𝓝 MStar)) := by
  let t : ℕ → ℝ := fun n ↦ M n / (1 + M n)
  have ht_mem : ∀ n, t n ∈ Icc (0 : ℝ) 1 := fun n ↦
    ⟨div_nonneg (hM n).le (by linarith [hM n]), (div_le_one (by linarith [hM n])).mpr (by linarith)⟩
  obtain ⟨L, hL_mem, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq ht_mem
  have hrecover : ∀ k, M (φ k) = t (φ k) / (1 - t (φ k)) := fun k ↦ by
    have hd : 1 + M (φ k) ≠ 0 := by linarith [hM (φ k)]
    simp only [t]; field_simp [hd]; ring
  refine ⟨φ, hφ, ?_⟩
  rcases eq_or_lt_of_le hL_mem.1 with rfl | hL_pos
  · left
    have h1 : Tendsto (fun k ↦ t (φ k) / (1 - t (φ k))) atTop (𝓝 (0 / (1 - 0))) :=
      hlim.div (tendsto_const_nhds.sub hlim) (by norm_num)
    simpa [Function.comp_def, hrecover] using h1
  · rcases eq_or_lt_of_le hL_mem.2 with rfl | hL_lt1
    · right; left; rw [tendsto_atTop_atTop]; intro C
      have h1 : Tendsto (fun k ↦ 1 - t (φ k)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
      have hpos : ∀ k, 0 < 1 - t (φ k) := fun k ↦ by
        simp only [t]; rw [sub_pos, div_lt_one (by linarith [hM (φ k)])]; linarith
      let ε : ℝ := 1 / (2 * max C 1)
      have hm_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((h1.eventually (Iio_mem_nhds (by positivity : 0 < ε))).and
          (hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨h1k, h2k⟩ := hN k hk
      dsimp only [Function.comp_apply] at h2k
      rw [Function.comp_apply, hrecover k, le_div_iff₀ (hpos k)]
      have hprod : C * (1 - t (φ k)) ≤ max C 1 * ε :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hpos k).le).trans
          (mul_le_mul_of_nonneg_left h1k.le hm_pos.le)
      have hhalf : max C 1 * ε = 1 / 2 := by simp only [ε]; field_simp [hm_pos.ne']
      linarith
    · right; right
      refine ⟨L / (1 - L), div_pos hL_pos (sub_pos.mpr hL_lt1), ?_⟩
      have h1 : Tendsto (fun k ↦ t (φ k) / (1 - t (φ k))) atTop (𝓝 (L / (1 - L))) :=
        hlim.div (tendsto_const_nhds.sub hlim) (sub_ne_zero.mpr hL_lt1.ne')
      simpa [Function.comp_def, hrecover] using h1

/-- Uniform convergence of `u_n * ratFun P_n Z_n` on a closed ball avoiding limit poles. -/
lemma tendstoUniformlyOn_ratFun {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {PSeq : ℕ → ιP → ℂ × ℂ} {ZSeq : ℕ → ιZ → ℂ × ℂ}
    {PStar : ιP → ℂ × ℂ} {ZStar : ιZ → ℂ × ℂ}
    {uSeq : ℕ → ℂ} {uStar : ℂ}
    (hP_lim : Tendsto PSeq atTop (𝓝 PStar))
    (hZ_lim : Tendsto ZSeq atTop (𝓝 ZStar))
    (hu_lim : Tendsto uSeq atTop (𝓝 uStar))
    (hden_ne : ∀ z ∈ closedBall z₀ r, ∀ j : ιP, homLin (PStar j) z ≠ 0) :
    TendstoUniformlyOn
      (fun n z ↦ uSeq n * ratFun (PSeq n) (ZSeq n) z)
      (fun z ↦ uStar * ratFun PStar ZStar z)
      atTop (closedBall z₀ r) := by
  let α := (ιP → ℂ × ℂ) × (ιZ → ℂ × ℂ) × ℂ
  let xStar : α := (PStar, ZStar, uStar)
  let xSeq : ℕ → α := fun n ↦ (PSeq n, ZSeq n, uSeq n)
  have hx_lim : Tendsto xSeq atTop (𝓝 xStar) := hP_lim.prodMk_nhds (hZ_lim.prodMk_nhds hu_lim)
  let Ψ : α × ℂ → ℂ := fun p ↦ p.1.2.2 * ratFun p.1.1 p.1.2.1 p.2
  have hden_pos : ∃ m > 0, ∀ z ∈ closedBall z₀ r, ∀ j : ιP, m ≤ ‖homLin (PStar j) z‖ := by
    rcases isEmpty_or_nonempty ιP with hE | hNE
    · exact ⟨1, one_pos, fun _ _ j ↦ hE.elim j⟩
    · have hne : (closedBall z₀ r).Nonempty := nonempty_closedBall.mpr hr.le
      have hmin : ∀ j : ιP, ∃ m > 0, ∀ z ∈ closedBall z₀ r, m ≤ ‖homLin (PStar j) z‖ := fun j ↦ by
        have hcont : ContinuousOn (fun z ↦ ‖homLin (PStar j) z‖) (closedBall z₀ r) := by
          unfold homLin; fun_prop
        obtain ⟨z₁, hz₁, hle⟩ := (isCompact_closedBall z₀ r).exists_isMinOn hne hcont
        exact ⟨‖homLin (PStar j) z₁‖, norm_pos_iff.mpr (hden_ne z₁ hz₁ j), fun z hz ↦ hle hz⟩
      choose mf hmf_pos hmf_le using hmin
      refine ⟨Finset.univ.inf' Finset.univ_nonempty mf,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hmf_pos j,
        fun z hz j ↦ (Finset.inf'_le mf (Finset.mem_univ j)).trans (hmf_le j z hz)⟩
  obtain ⟨m, hm_pos, hm_le⟩ := hden_pos
  let Rz : ℝ := ‖z₀‖ + r + 1
  let δ : ℝ := m / (2 * (Rz + 1))
  have hδ_pos : 0 < δ := by positivity
  let S : Set (α × ℂ) := closedBall xStar δ ×ˢ closedBall z₀ r
  have hΨ_cont : ContinuousOn Ψ S := fun p hp ↦ by
    have hden_p : ∏ j : ιP, homLin (p.1.1 j) p.2 ^ 2 ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 fun h0 ↦ ?_
      have hdist_P : dist (p.1.1 j) (PStar j) ≤ δ := by
        have h1 : dist p.1 xStar ≤ δ := hp.1
        have h2 : dist p.1.1 PStar ≤ dist p.1 xStar := le_max_left _ _
        exact (dist_le_pi_dist p.1.1 PStar j).trans (h2.trans h1)
      rw [Prod.dist_eq, max_le_iff] at hdist_P
      have h1_le : ‖(p.1.1 j).1 - (PStar j).1‖ ≤ δ := by simpa [dist_eq_norm] using hdist_P.1
      have h2_le : ‖(p.1.1 j).2 - (PStar j).2‖ ≤ δ := by simpa [dist_eq_norm] using hdist_P.2
      have hz_bd : ‖p.2‖ ≤ Rz := by
        have hzr : ‖p.2 - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
        have htri : ‖p.2‖ ≤ ‖p.2 - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (p.2 - z₀) z₀
        linarith
      have hdiff : ‖homLin (p.1.1 j) p.2 - homLin (PStar j) p.2‖ ≤ m / 2 := by
        rw [show homLin (p.1.1 j) p.2 - homLin (PStar j) p.2 =
            ((p.1.1 j).2 - (PStar j).2) * p.2 - ((p.1.1 j).1 - (PStar j).1) by unfold homLin; ring]
        calc ‖((p.1.1 j).2 - (PStar j).2) * p.2 - ((p.1.1 j).1 - (PStar j).1)‖
            ≤ ‖(p.1.1 j).2 - (PStar j).2‖ * ‖p.2‖ + ‖(p.1.1 j).1 - (PStar j).1‖ := by
              simpa [norm_mul] using
                norm_sub_le (((p.1.1 j).2 - (PStar j).2) * p.2) ((p.1.1 j).1 - (PStar j).1)
          _ ≤ δ * Rz + δ := by nlinarith [norm_nonneg p.2]
          _ = m / 2 := by simp only [δ]; field_simp [show Rz + 1 ≠ 0 by positivity]
      have hrev : ‖homLin (PStar j) p.2‖ ≤ ‖homLin (p.1.1 j) p.2 - homLin (PStar j) p.2‖ := by
        rw [h0, zero_sub, norm_neg]
      linarith [hm_le p.2 hp.2 j]
    have hnum_c : Continuous (fun q : α × ℂ ↦ ∏ i : ιZ, homLin (q.1.2.1 i) q.2) :=
      continuous_finsetProd _ fun i _ ↦ by
        change Continuous (fun q : α × ℂ ↦ (q.1.2.1 i).2 * q.2 - (q.1.2.1 i).1)
        have hq : Continuous (fun q : α × ℂ ↦ q.1.2.1 i) :=
          (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
        exact ((continuous_snd.comp hq).mul continuous_snd).sub (continuous_fst.comp hq)
    have hden_c : Continuous (fun q : α × ℂ ↦ ∏ j : ιP, homLin (q.1.1 j) q.2 ^ 2) :=
      continuous_finsetProd _ fun j _ ↦ by
        change Continuous (fun q : α × ℂ ↦ ((q.1.1 j).2 * q.2 - (q.1.1 j).1) ^ 2)
        have hq : Continuous (fun q : α × ℂ ↦ q.1.1 j) :=
          (continuous_apply j).comp (continuous_fst.comp continuous_fst)
        exact (((continuous_snd.comp hq).mul continuous_snd).sub (continuous_fst.comp hq)).pow 2
    have hu_c : Continuous (fun q : α × ℂ ↦ q.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_fst)
    unfold Ψ ratFun
    exact (hu_c.continuousAt.mul
      (hnum_c.continuousAt.div hden_c.continuousAt hden_p)).continuousWithinAt
  have hS_comp : IsCompact S := (isCompact_closedBall xStar δ).prod (isCompact_closedBall z₀ r)
  have hΨ_uc : UniformContinuousOn Ψ S := hS_comp.uniformContinuousOn_of_continuous hΨ_cont
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hΨ_uc ε hε
  have hlim_min : ∀ᶠ n in atTop, dist (xSeq n) xStar < min δ η :=
    hx_lim.eventually (Metric.ball_mem_nhds xStar (lt_min hδ_pos hη_pos))
  filter_upwards [hlim_min] with n hn z hz
  have h1 : (xStar, z) ∈ S := ⟨Metric.mem_closedBall_self hδ_pos.le, hz⟩
  have h2 : (xSeq n, z) ∈ S := ⟨(lt_of_lt_of_le hn (min_le_left _ _)).le, hz⟩
  have hdist : dist (xStar, z) (xSeq n, z) < η := by
    rw [Prod.dist_eq, dist_self, dist_comm, max_eq_left dist_nonneg]
    exact lt_of_lt_of_le hn (min_le_right _ _)
  exact hη _ h1 _ h2 hdist

/-! ### 6. Public `@[simp]` and Definitional API Lemmas -/

/-- Definitional formula for `isUnitVec`. -/
lemma isUnitVec_def (v : ℂ × ℂ) : isUnitVec v ↔ ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 1 := Iff.rfl

/-- Definitional formula for `homPoint`. -/
lemma homPoint_def (v : ℂ × ℂ) :
    homPoint v = if v.2 = 0 then ∞ else ((v.1 / v.2 : ℂ) : OnePoint ℂ) := rfl

/-- `homPoint v = ∞` when `v.2 = 0`. -/
@[simp] lemma homPoint_of_snd_eq_zero {v : ℂ × ℂ} (h : v.2 = 0) : homPoint v = ∞ := by
  simp [homPoint, h]

/-- `homPoint v = ((v.1 / v.2 : ℂ) : OnePoint ℂ)` when `v.2 ≠ 0`. -/
@[simp] lemma homPoint_of_snd_ne_zero {v : ℂ × ℂ} (h : v.2 ≠ 0) :
    homPoint v = ((v.1 / v.2 : ℂ) : OnePoint ℂ) := by
  simp [homPoint, h]

/-- Definitional formula for `homLin`. -/
lemma homLin_def (v : ℂ × ℂ) (z : ℂ) : homLin v z = v.2 * z - v.1 := rfl

/-- Definitional formula for `ratFun`. -/
lemma ratFun_def {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    (P : ιP → ℂ × ℂ) (Z : ιZ → ℂ × ℂ) (z : ℂ) :
    ratFun P Z z = (∏ i : ιZ, homLin (Z i) z) / (∏ j : ιP, homLin (P j) z ^ 2) := rfl

/-- Affine-chart coefficient of `qRat c P Z`. -/
@[simp] lemma coeff_qRat_affineChart {ιP ιZ : Type*} [Fintype ιP] [Fintype ιZ]
    (c : ℂ) (P : ιP → ℂ × ℂ) (Z : ιZ → ℂ × ℂ) (z : ℂ) :
    (qRat c P Z).coeff affineChart z = c * ratFun P Z z :=
  coeff_mkSphereQuadDiff_affineChart _ _ z

/-- Definitional formula for `hDet`. -/
lemma hDet_def (v w : ℂ × ℂ) : hDet v w = v.1 * w.2 - v.2 * w.1 := rfl

/-- `(0, 0)` entry of `mobOfThree`. -/
@[simp] lemma mobOfThree_00 {v₀ v₁ v₂ : ℂ × ℂ}
    (h01 : hDet v₀ v₁ ≠ 0) (h12 : hDet v₁ v₂ ≠ 0) (h02 : hDet v₀ v₂ ≠ 0) :
    mobOfThree v₀ v₁ v₂ h01 h12 h02 0 0 = hDet v₀ v₁ * v₂.1 := by simp [mobOfThree]

/-- `(0, 1)` entry of `mobOfThree`. -/
@[simp] lemma mobOfThree_01 {v₀ v₁ v₂ : ℂ × ℂ}
    (h01 : hDet v₀ v₁ ≠ 0) (h12 : hDet v₁ v₂ ≠ 0) (h02 : hDet v₀ v₂ ≠ 0) :
    mobOfThree v₀ v₁ v₂ h01 h12 h02 0 1 = hDet v₁ v₂ * v₀.1 := by simp [mobOfThree]

/-- `(1, 0)` entry of `mobOfThree`. -/
@[simp] lemma mobOfThree_10 {v₀ v₁ v₂ : ℂ × ℂ}
    (h01 : hDet v₀ v₁ ≠ 0) (h12 : hDet v₁ v₂ ≠ 0) (h02 : hDet v₀ v₂ ≠ 0) :
    mobOfThree v₀ v₁ v₂ h01 h12 h02 1 0 = hDet v₀ v₁ * v₂.2 := by simp [mobOfThree]

/-- `(1, 1)` entry of `mobOfThree`. -/
@[simp] lemma mobOfThree_11 {v₀ v₁ v₂ : ℂ × ℂ}
    (h01 : hDet v₀ v₁ ≠ 0) (h12 : hDet v₁ v₂ ≠ 0) (h02 : hDet v₀ v₂ ≠ 0) :
    mobOfThree v₀ v₁ v₂ h01 h12 h02 1 1 = hDet v₁ v₂ * v₀.2 := by simp [mobOfThree]

/-- Definitional formula for `homCrossRatio`. -/
lemma homCrossRatio_def (v₀ v₁ v₂ v₃ : ℂ × ℂ) :
    homCrossRatio v₀ v₁ v₂ v₃ = (hDet v₁ v₂ * hDet v₃ v₀) / (hDet v₀ v₁ * hDet v₂ v₃) := rfl

end PaperLib.Geometry.StrebelDessinModuli
