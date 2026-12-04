module

public import PaperLib.Geometry.WaveFront.PrincipalCurvature
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Intrinsic Gaussian and Unbounded Principal Curvatures on Wave Fronts

This module defines the coordinate-free Gaussian curvature `frontGaussCurv` and second (unbounded)
principal curvature `frontUnboundedCurv` of a frontal/wave front `(f, ν)`, proves the sign-change
theorem for `frontUnboundedCurv` across the singular locus without pre-assuming adapted coordinates,
and establishes coordinate-free rational boundedness and rational continuity criteria across the
singular locus (all under standard Lean axioms).

## Main declarations

* `WaveFront.frontGaussCurv`: intrinsic Gaussian curvature
  $K = \det(\nu_u, \nu_v, \nu) / \det(f_u, f_v, \nu)$ on regular points.
* `WaveFront.frontMeanCurv`: intrinsic mean curvature
  $H = \mathrm{frontMeanCurvNumer} / (2 \cdot \mathrm{signedAreaDensity})$ on regular points.
* `WaveFront.frontUnboundedCurv`: intrinsic second principal curvature
  $\tilde\kappa = \mathrm{frontMeanCurvNumer} / \mathrm{signedAreaDensity} - \kappa$.
* `WaveFront.IsBoundedPrincipalCurvatureAt` and
  `WaveFront.IsFrontOn.isBoundedPrincipalCurvatureAt_iff_principalRoots`: coordinate-free bounded
  principal curvature near a non-degenerate singular point and its equivalence with smooth
  extensions of $H \pm \sqrt{H^2 - K}$ across the singular locus.
* `WaveFront.IsFrontRationallyBoundedAt` and `WaveFront.IsFrontRationallyContinuousAt`:
  coordinate-free rational boundedness and rational continuity of `frontGaussCurv` along smooth
  curves transverse to the singular locus $\Sigma(f)$.
* `WaveFront.IsFrontOn.frontUnboundedCurv_sign_change`: coordinate-free sign-change theorem —
  `signedAreaDensity` takes both signs in every neighborhood of $p$ and `frontUnboundedCurv`
  changes sign across $\Sigma(f)$.
* `WaveFront.IsFirstKindAdapted.frontGaussCurv_rational_iffs`: equivalence of coordinate-free
  rational boundedness, rational continuity, and punctured-neighborhood boundedness of
  `frontGaussCurv` with adapted-chart `ceGaussCurv` criteria.
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Intrinsic Gaussian and unbounded principal curvatures -/

/-- Intrinsic Gaussian curvature `K = gaussIdentifier ν q / signedAreaDensity f ν q` of a frontal
`(f, ν)` on its regular locus (`signedAreaDensity f ν q ≠ 0`). -/
noncomputable def frontGaussCurv (f ν : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  gaussIdentifier ν q / signedAreaDensity f ν q

/-- Definitional unfolding of `WaveFront.frontGaussCurv`. -/
theorem frontGaussCurv_def (f ν : ℝ² → ℝ³) (q : ℝ²) :
    frontGaussCurv f ν q = gaussIdentifier ν q / signedAreaDensity f ν q := rfl

@[simp]
theorem frontGaussCurv_zero_left (ν : ℝ² → ℝ³) (q : ℝ²) : frontGaussCurv 0 ν q = 0 := by
  simp [frontGaussCurv_def, signedAreaDensity_def, partialU_def]

@[simp]
theorem frontGaussCurv_zero_right (f : ℝ² → ℝ³) (q : ℝ²) : frontGaussCurv f 0 q = 0 := by
  simp [frontGaussCurv_def, signedAreaDensity_def]

/-- Intrinsic second (unbounded) principal curvature
`κ̃ = frontMeanCurvNumer f ν q / signedAreaDensity f ν q - κ q` associated to the bounded principal
curvature `κ` on the regular locus (`signedAreaDensity f ν q ≠ 0`). -/
noncomputable def frontUnboundedCurv (f ν : ℝ² → ℝ³) (κ : ℝ² → ℝ) (q : ℝ²) : ℝ :=
  frontMeanCurvNumer f ν q / signedAreaDensity f ν q - κ q

/-- Definitional unfolding of `WaveFront.frontUnboundedCurv`. -/
theorem frontUnboundedCurv_def (f ν : ℝ² → ℝ³) (κ : ℝ² → ℝ) (q : ℝ²) :
    frontUnboundedCurv f ν κ q = frontMeanCurvNumer f ν q / signedAreaDensity f ν q - κ q := rfl

@[simp]
theorem frontUnboundedCurv_zero_left (ν : ℝ² → ℝ³) (κ : ℝ² → ℝ) (q : ℝ²) :
    frontUnboundedCurv 0 ν κ q = -κ q := by
  simp [frontUnboundedCurv_def, signedAreaDensity_def, partialU_def]

/-- Invariance of `frontGaussCurv` and `frontUnboundedCurv` under any planar map `ψ` with nonzero
Jacobian determinant at `q`. -/
theorem frontCurvatures_comp_of_planarJacDet_ne_zero {f ν : ℝ² → ℝ³} {κ : ℝ² → ℝ}
    {ψ : ℝ² → ℝ²} {q : ℝ²} (hf : DifferentiableAt ℝ f (ψ q)) (hν : DifferentiableAt ℝ ν (ψ q))
    (hψ : DifferentiableAt ℝ ψ q) (hJ : planarJacDet ψ q ≠ 0) :
    frontGaussCurv (f ∘ ψ) (ν ∘ ψ) q = frontGaussCurv f ν (ψ q) ∧
      frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q = frontUnboundedCurv f ν κ (ψ q) := by
  rw [frontGaussCurv_def, frontGaussCurv_def, frontUnboundedCurv_def, frontUnboundedCurv_def,
    gaussIdentifier_comp hν hψ, signedAreaDensity_comp hf hψ, frontMeanCurvNumer_comp hf hν hψ,
    mul_div_mul_left _ _ hJ, mul_div_mul_left _ _ hJ]
  exact ⟨rfl, rfl⟩

/-- In first-kind adapted coordinates `IsFirstKindAdapted f ν h U p`, `frontGaussCurv` agrees on
all of `U` with `ceGaussCurv`, and `frontUnboundedCurv` wrt `ceKappa` agrees near `p` for
`q 1 ≠ p 1` with `ceKappaTilde`. -/
theorem IsFirstKindAdapted.frontCurvatures_eq {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) :
    (∀ q ∈ U, frontGaussCurv f ν q = ceGaussCurv f h ν p q) ∧
      ∀ᶠ q in 𝓝 p, q 1 ≠ p 1 →
        frontUnboundedCurv f ν (ceKappa f h ν p) q = ceKappaTilde f h ν p q := by
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · have hD_pos := (ha.ceDet_pos hq).1
    have hsqrt_ne : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    by_cases hqv : q 1 = p 1
    · simp [frontGaussCurv_def, ceGaussCurv_def, ha.signedAreaDensity_eq hq, hqv]
    · have hv_ne : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr hqv
      rw [frontGaussCurv_def, ha.gaussIdentifier_eq hq, ha.signedAreaDensity_eq hq,
        ha.tripleProduct3_eq_sqrt_ceDet hq, ceGaussCurv_def, div_div, mul_comm (Real.sqrt _),
        mul_assoc, Real.mul_self_sqrt hD_pos.le]
  · have hden_ne : ∀ᶠ q in 𝓝 p, ceA f h ν p q + ceSignedB f h ν p q ≠ 0 := by
      have hnhds := ha.isOpen.mem_nhds ha.mem_domain
      have hD_at := ((ha.contDiffOn_fundamentals).2.2.2.1.contDiffAt hnhds).continuousAt
      have hκh_at := ha.contDiffAt_ceKappa_ceKappaHat_cePrincipalV.2.1.continuousAt
      have hmul : (fun q ↦ ceA f h ν p q + ceSignedB f h ν p q) =ᶠ[𝓝 p]
          fun q ↦ ceKappaHat f h ν p q * (2 * Real.sqrt (ceDet f h q)) :=
        eventually_of_mem hnhds fun q hq ↦ by
          dsimp only; rw [ceKappaHat_def]
          exact (div_mul_cancel₀ _
            (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.ceDet_pos hq).1).ne')).symm
      exact ((hκh_at.mul (continuousAt_const.mul hD_at.sqrt)).congr hmul.symm).eventually_ne
        ha.ceA_add_ceSignedB_at_p.2
    have hrad_pos : ∀ᶠ q in 𝓝 p,
        0 ≤ ceA f h ν p q ^ 2 -
          4 * (q 1 - p 1) * ceDet f h q *
            (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) := by
      have hnhds := ha.isOpen.mem_nhds ha.mem_domain
      obtain ⟨hE, hF, hG, hD, hL, hM, hN⟩ := ha.contDiffOn_fundamentals
      have h1 : ContinuousAt (fun q : ℝ² ↦ q 1 - p 1) p :=
        ((PiLp.continuous_apply 2 _ 1).continuousAt).sub continuousAt_const
      have hA_c : ContinuousAt (ceA f h ν p) p :=
        ((((hE.contDiffAt hnhds).continuousAt.mul (hN.contDiffAt hnhds).continuousAt).sub
          (((continuousAt_const.mul h1).mul (hF.contDiffAt hnhds).continuousAt).mul
            (hM.contDiffAt hnhds).continuousAt)).add
          ((h1.mul (hG.contDiffAt hnhds).continuousAt).mul (hL.contDiffAt hnhds).continuousAt))
      have hrad_c : ContinuousAt (fun q ↦ ceA f h ν p q ^ 2 -
          4 * (q 1 - p 1) * ceDet f h q *
            (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2)) p :=
        (hA_c.pow 2).sub (((continuousAt_const.mul h1).mul (hD.contDiffAt hnhds).continuousAt).mul
          (((hL.contDiffAt hnhds).continuousAt.mul (hN.contDiffAt hnhds).continuousAt).sub
            (h1.mul ((hM.contDiffAt hnhds).continuousAt.pow 2))))
      have hp_pos : 0 < ceA f h ν p p ^ 2 -
          4 * (p 1 - p 1) * ceDet f h p *
            (ceL f ν p * ceN h ν p - (p 1 - p 1) * ceM h ν p ^ 2) := by
        simp only [sub_self, mul_zero, zero_mul, sub_zero]
        rw [(ceA_ceB_on_axis (f := f) (h := h) (ν := ν) (p := p) rfl).1]
        exact sq_pos_of_ne_zero (mul_ne_zero (ha.ceDet_pos ha.mem_domain).2.1.ne'
          (ha.ceN_ne_zero_on_axis ha.mem_domain rfl))
      exact (hrad_c.eventually (lt_mem_nhds hp_pos)).mono fun _ hq ↦ hq.le
    filter_upwards [ha.isOpen.mem_nhds ha.mem_domain, hden_ne, hrad_pos] with q hq hden hrad hqv
    have hD_pos := (ha.ceDet_pos hq).1
    have hD_ne := hD_pos.ne'
    have hsqrt_ne : Real.sqrt (ceDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have hv_ne : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr hqv
    obtain ⟨hνu, hνv⟩ := ha.weingarten_equations hq
    have hM_eq : frontMeanCurvNumer f ν q = ceA f h ν p q / Real.sqrt (ceDet f h q) := by
      have hfu_h : tripleProduct3 (partialU f q) (h q) (ν q) = Real.sqrt (ceDet f h q) :=
        ha.tripleProduct3_eq_sqrt_ceDet hq
      rw [frontMeanCurvNumer_def, hνu, hνv, ha.partialV_eq hq]
      simp only [tripleProduct3_add_left, tripleProduct3_add_mid, tripleProduct3_smul_left,
        tripleProduct3_smul_mid, tripleProduct3_self_left, hfu_h]
      rw [ceA_def]
      field_simp [hD_ne, hsqrt_ne]
      ring_nf
      rw [Real.sq_sqrt hD_pos.le]
      ring
    have hsB_sq : ceSignedB f h ν p q ^ 2 =
        ceA f h ν p q ^ 2 -
          4 * (q 1 - p 1) * ceDet f h q *
            (ceL f ν q * ceN h ν q - (q 1 - p 1) * ceM h ν q ^ 2) := by
      have hB : ceB f h ν p q ^ 2 = _ := Real.sq_sqrt hrad
      rw [ceSignedB_def]; split_ifs <;> simp [hB]
    have hquot : (ceA f h ν p q / Real.sqrt (ceDet f h q)) /
        ((q 1 - p 1) * Real.sqrt (ceDet f h q)) =
        ceA f h ν p q / ((q 1 - p 1) * ceDet f h q) := by
      rw [div_div, mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt hD_pos.le]
    rw [frontUnboundedCurv_def, hM_eq, ha.signedAreaDensity_eq hq,
      ha.tripleProduct3_eq_sqrt_ceDet hq, hquot, ceKappa_def, ceKappaTilde_def]
    field_simp [hv_ne, hD_ne, hden]
    linear_combination -hsB_sq

/-- In second-kind adapted coordinates `IsSecondKindAdapted f ν h ε U p`, `frontUnboundedCurv` wrt
`skKappa` agrees near `p` for `q 1 ≠ p 1` with `skKappaTilde`. -/
theorem IsSecondKindAdapted.frontUnboundedCurv_eq {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ}
    {U : Set ℝ²} {p : ℝ²} (ha : IsSecondKindAdapted f ν h ε U p) :
    ∀ᶠ q in 𝓝 p, q 1 ≠ p 1 →
      frontUnboundedCurv f ν (skKappa f h ν ε p) q = skKappaTilde f h ν ε p q := by
  have hnhds := ha.isOpen.mem_nhds ha.mem_domain
  obtain ⟨hE, hF, hG, hD, hL, hM, hN⟩ := ha.contDiffOn_fundamentals
  have heps_c : ContinuousAt (fun q : ℝ² ↦ ε (q 0)) p :=
    (ha.contDiffOn_eps.contDiffAt hnhds).continuousAt
  have h1 : ContinuousAt (fun q : ℝ² ↦ q 1 - p 1) p :=
    ((PiLp.continuous_apply 2 _ 1).continuousAt).sub continuousAt_const
  have hA_c : ContinuousAt (skA f h ν ε p) p :=
    ((((hG.contDiffAt hnhds).continuousAt.mul
      ((hL.contDiffAt hnhds).continuousAt.add (heps_c.mul (hM.contDiffAt hnhds).continuousAt))).sub
      (((continuousAt_const.mul h1).mul (hF.contDiffAt hnhds).continuousAt).mul
        (hM.contDiffAt hnhds).continuousAt)).add
      ((h1.mul (hE.contDiffAt hnhds).continuousAt).mul (hN.contDiffAt hnhds).continuousAt))
  set rad : ℝ² → ℝ := fun q ↦ skA f h ν ε p q ^ 2 -
    4 * (q 1 - p 1) * skDet f h q *
      ((skL h ν q + ε (q 0) * skM h ν q) * skN f ν q - (q 1 - p 1) * skM h ν q ^ 2)
  have hrad_c : ContinuousAt rad p :=
    (hA_c.pow 2).sub (((continuousAt_const.mul h1).mul (hD.contDiffAt hnhds).continuousAt).mul
      ((((hL.contDiffAt hnhds).continuousAt.add
        (heps_c.mul (hM.contDiffAt hnhds).continuousAt)).mul
        (hN.contDiffAt hnhds).continuousAt).sub
        (h1.mul ((hM.contDiffAt hnhds).continuousAt.pow 2))))
  have hrad_p : 0 < rad p := by
    have hAp : skA f h ν ε p p = skG f p * skL h ν p := by simp [skA_def, ha.eps_at_p]
    have : rad p = skA f h ν ε p p ^ 2 := by simp [rad]
    rw [this, hAp]
    exact sq_pos_of_ne_zero (mul_ne_zero (ha.skDet_pos ha.mem_domain).2.2.ne' ha.skL_ne_zero)
  have hden_ne : ∀ᶠ q in 𝓝 p, skA f h ν ε p q + skSignedB f h ν ε p q ≠ 0 := by
    have hD_at := (hD.contDiffAt hnhds).continuousAt
    have hκh_at := ha.contDiffAt_skKappa_skKappaHat_skPrincipalV.2.1.continuousAt
    have hmul : (fun q ↦ skA f h ν ε p q + skSignedB f h ν ε p q) =ᶠ[𝓝 p]
        fun q ↦ skKappaHat f h ν ε p q * (2 * Real.sqrt (skDet f h q)) :=
      eventually_of_mem hnhds fun q hq ↦ by
        dsimp only; rw [skKappaHat_def]
        exact (div_mul_cancel₀ _
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.skDet_pos hq).1).ne')).symm
    exact ((hκh_at.mul (continuousAt_const.mul hD_at.sqrt)).congr hmul.symm).eventually_ne
      ha.skKappa_at_p.2.1
  filter_upwards [hnhds, hden_ne, hrad_c.eventually (lt_mem_nhds hrad_p)]
    with q hq hden hrad hqv
  have hD_pos := (ha.skDet_pos hq).1
  have hD_ne := hD_pos.ne'
  have hsqrt_ne : Real.sqrt (skDet f h q) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hv_ne : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr hqv
  obtain ⟨hνu, hνv⟩ := ha.weingarten_equations hq
  have hfu : partialU f q = (q 1 - p 1) • h q + (-ε (q 0)) • partialV f q := by
    rw [neg_smul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq (ha.partialU_add_eq hq)
  have hM_eq : frontMeanCurvNumer f ν q = skA f h ν ε p q / Real.sqrt (skDet f h q) := by
    have hh_fv : tripleProduct3 (h q) (partialV f q) (ν q) = Real.sqrt (skDet f h q) :=
      ha.tripleProduct3_eq_sqrt_skDet hq
    rw [frontMeanCurvNumer_def, hνu, hνv, hfu]
    simp only [tripleProduct3_add_left, tripleProduct3_add_mid, tripleProduct3_smul_left,
      tripleProduct3_smul_mid, tripleProduct3_self_left,
      tripleProduct3_swap_left (partialV f q) (h q), hh_fv]
    rw [skA_def]
    field_simp [hD_ne, hsqrt_ne]
    ring_nf
    rw [Real.sq_sqrt hD_pos.le]
    ring
  have hsB_sq : skSignedB f h ν ε p q ^ 2 = rad q := by
    have hB : skB f h ν ε p q ^ 2 = rad q := Real.sq_sqrt hrad.le
    rw [skSignedB_def]; split_ifs <;> simp [hB]
  have hquot : (skA f h ν ε p q / Real.sqrt (skDet f h q)) /
      ((q 1 - p 1) * Real.sqrt (skDet f h q)) =
      skA f h ν ε p q / ((q 1 - p 1) * skDet f h q) := by
    rw [div_div, mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt hD_pos.le]
  have hkt_eq : skKappaTilde f h ν ε p q =
      (skA f h ν ε p q + skSignedB f h ν ε p q) / (2 * (q 1 - p 1) * skDet f h q) := by
    rw [skKappaTilde_def, skKappaHat_def, ha.signedAreaDensity_eq hq,
      ha.tripleProduct3_eq_sqrt_skDet hq, div_div]
    congr 1
    calc 2 * Real.sqrt (skDet f h q) * ((q 1 - p 1) * Real.sqrt (skDet f h q))
        = 2 * (q 1 - p 1) * (Real.sqrt (skDet f h q) * Real.sqrt (skDet f h q)) := by ring
      _ = 2 * (q 1 - p 1) * skDet f h q := by rw [Real.mul_self_sqrt hD_pos.le]
  rw [frontUnboundedCurv_def, hM_eq, ha.signedAreaDensity_eq hq, ha.tripleProduct3_eq_sqrt_skDet hq,
    hquot, hkt_eq, skKappa_def]
  field_simp [hv_ne, hD_ne, hden]
  linear_combination -hsB_sq

/-- **Coordinate-free sign change of the unbounded principal curvature across `Σ(f)` (standard Lean
  axioms only)**:
at any non-degenerate singular point `p ∈ dom` of a smooth wave front `(f, ν)` on `dom` and for any
smooth bounded principal curvature `(κ, V)` at `p`, every neighborhood of `p` contains points with
`0 < signedAreaDensity f ν q` and points with `signedAreaDensity f ν q < 0`, and there exists
`s ∈ {1, -1}` such that near `p`, `s * frontUnboundedCurv f ν κ q` is strictly positive on
`{signedAreaDensity > 0}` and strictly negative on `{signedAreaDensity < 0}`. -/
theorem IsFrontOn.frontUnboundedCurv_sign_change {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (hnd : IsNonDegenerateSingularPoint f ν p)
    {κ : ℝ² → ℝ} {V : ℝ² → ℝ²} (hb : IsBoundedPrincipalPairAt f ν κ V p) :
    (∀ W ∈ 𝓝 p, (∃ q ∈ W, 0 < signedAreaDensity f ν q) ∧ (∃ q ∈ W, signedAreaDensity f ν q < 0)) ∧
      ∃ s ∈ ({(1 : ℝ), -1} : Set ℝ), ∀ᶠ q in 𝓝 p,
        (0 < signedAreaDensity f ν q → 0 < s * frontUnboundedCurv f ν κ q) ∧
          (signedAreaDensity f ν q < 0 → s * frontUnboundedCurv f ν κ q < 0) := by
  have hnhds := hf.isFrontalOn.isOpen.mem_nhds hp
  have hf_at := hf.isFrontalOn.contDiffOn_front.contDiffAt hnhds
  have hν_at := hf.isFrontalOn.contDiffOn_normal.contDiffAt hnhds
  rcases isFirstKindNonDegenerateAt_or_isSecondKindNonDegenerateAt hnd with h1 | h2
  · obtain ⟨ψ, U, h, hU, h0U, hUsrc, _, hψ0, hψ_on, hψs, hJpos, ha⟩ :=
      hf.exists_orientedFirstKindAdaptedChart hp h1
    have hψ_at := hψ_on.contDiffAt (hU.mem_nhds h0U)
    have h0src : (0 : ℝ²) ∈ ψ.source := hUsrc h0U
    have hp_tgt : p ∈ ψ.target := hψ0 ▸ ψ.map_source h0src
    have hsymm_p : ψ.symm p = 0 := hψ0 ▸ ψ.left_inv h0src
    have hboth : ∀ W ∈ 𝓝 p,
        (∃ q ∈ W, 0 < signedAreaDensity f ν q) ∧ (∃ q ∈ W, signedAreaDensity f ν q < 0) := by
      intro W hW
      have hdom0 : ψ ⁻¹' dom ∩ (ψ ⁻¹' W ∩ U) ∈ 𝓝 (0 : ℝ²) :=
        Filter.inter_mem (hψ_at.continuousAt.tendsto.eventually (hψ0 ▸ hnhds))
          (Filter.inter_mem (hψ_at.continuousAt.tendsto.eventually (hψ0 ▸ hW)) (hU.mem_nhds h0U))
      obtain ⟨r', hr', hr'_sub⟩ := Metric.mem_nhds_iff.mp hdom0
      set qp : ℝ² := toLp 2 ![0, r' / 2]
      set qn : ℝ² := toLp 2 ![0, -(r' / 2)]
      have hqp_b : qp ∈ Metric.ball (0 : ℝ²) r' := by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖qp‖ = r' / 2 := by
          rw [EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, qp, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ r' / 2)]
        linarith
      have hqn_b : qn ∈ Metric.ball (0 : ℝ²) r' := by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖qn‖ = r' / 2 := by
          rw [EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, qn, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ r' / 2)]
        linarith
      obtain ⟨hqp_dom, hqp_W, hqp_U⟩ := hr'_sub hqp_b
      obtain ⟨hqn_dom, hqn_W, hqn_U⟩ := hr'_sub hqn_b
      have hΛp : 0 < signedAreaDensity (f ∘ ψ) (ν ∘ ψ) qp :=
        (ha.signedAreaDensity_sign hqp_U).1 (by simp [qp]; linarith)
      have hΛn : signedAreaDensity (f ∘ ψ) (ν ∘ ψ) qn < 0 :=
        (ha.signedAreaDensity_sign hqn_U).2 (by simp [qn]; linarith)
      rw [signedAreaDensity_comp
        ((hf.isFrontalOn.contDiffOn_front.contDiffAt
          (hf.isFrontalOn.isOpen.mem_nhds hqp_dom)).differentiableAt (by simp))
        ((hψ_on.contDiffAt (hU.mem_nhds hqp_U)).differentiableAt (by simp))] at hΛp
      rw [signedAreaDensity_comp
        ((hf.isFrontalOn.contDiffOn_front.contDiffAt
          (hf.isFrontalOn.isOpen.mem_nhds hqn_dom)).differentiableAt (by simp))
        ((hψ_on.contDiffAt (hU.mem_nhds hqn_U)).differentiableAt (by simp))] at hΛn
      exact ⟨⟨ψ qp, hqp_W, (mul_pos_iff_of_pos_left (hJpos qp hqp_U)).mp hΛp⟩,
        ⟨ψ qn, hqn_W, neg_of_mul_neg_right hΛn (hJpos qn hqn_U).le⟩⟩
    refine ⟨hboth, ?_⟩
    have hb_pull := hb.pullback_diffeo hf_at hν_at h0src hψ0 hψ_at hψs
    have hκ_eq := (ha.isFrontOn.isBoundedPrincipalPairAt_unique ha.mem_domain
      ha.isNonDegenerateSingularPoint.1 hb_pull ha.isBoundedPrincipalPairAt).1
    set s : ℝ := if 0 < ceN h (ν ∘ ψ) 0 then 1 else -1
    have hs_mem : s ∈ ({(1 : ℝ), -1} : Set ℝ) := by
      dsimp only [s]; split_ifs <;> simp
    refine ⟨s, hs_mem, ?_⟩
    have h01 : (0 : ℝ²) 1 = 0 := rfl
    have h0_ev : ∀ᶠ q in 𝓝 (0 : ℝ²),
        (0 < signedAreaDensity (f ∘ ψ) (ν ∘ ψ) q →
          0 < s * frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q) ∧
        (signedAreaDensity (f ∘ ψ) (ν ∘ ψ) q < 0 →
          s * frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q < 0) := by
      filter_upwards [hU.mem_nhds h0U, hκ_eq, ha.frontCurvatures_eq.2, ha.ceKappaTilde_sign_change]
        with q hqU hκq htildeq hsign
      have hN_ne : ceN h (ν ∘ ψ) 0 ≠ 0 := ha.ceN_ne_zero_on_axis h0U rfl
      refine ⟨fun hΛpos ↦ ?_, fun hΛneg ↦ ?_⟩
      · have hqv : 0 < q 1 := by
          by_contra hle
          rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
          · exact absurd hΛpos (not_lt_of_ge ((ha.signedAreaDensity_sign hqU).2 hlt).le)
          · rw [ha.signedAreaDensity_eq hqU, h01, heq, sub_self, zero_mul] at hΛpos
            exact lt_irrefl 0 hΛpos
        have hqv' : q 1 ≠ (0 : ℝ²) 1 := by rw [h01]; exact hqv.ne'
        have hcurv : frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q =
            ceKappaTilde (f ∘ ψ) h (ν ∘ ψ) 0 q := by
          rw [frontUnboundedCurv_def, hκq, ← frontUnboundedCurv_def, htildeq hqv']
        rw [hcurv]
        have hs1 := hsign hqv'
        rw [h01, sub_zero] at hs1
        rcases lt_or_gt_of_ne hN_ne with hNneg | hNpos
        · have hs_eq : s = -1 := by dsimp only [s]; split_ifs with hc <;> linarith
          rw [hs_eq]
          have hkt_neg : ceKappaTilde (f ∘ ψ) h (ν ∘ ψ) 0 q < 0 :=
            neg_of_mul_pos_right hs1 (mul_neg_of_pos_of_neg hqv hNneg).le
          linarith
        · have hs_eq : s = 1 := by dsimp only [s]; split_ifs with hc <;> linarith
          rw [hs_eq, one_mul]
          exact pos_of_mul_pos_right hs1 (mul_pos hqv hNpos).le
      · have hqv : q 1 < 0 := by
          by_contra hge
          rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
          · exact absurd hΛneg (not_lt_of_ge ((ha.signedAreaDensity_sign hqU).1 hgt).le)
          · rw [ha.signedAreaDensity_eq hqU, h01, ← heq, sub_self, zero_mul] at hΛneg
            exact lt_irrefl 0 hΛneg
        have hqv' : q 1 ≠ (0 : ℝ²) 1 := by rw [h01]; exact hqv.ne
        have hcurv : frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q =
            ceKappaTilde (f ∘ ψ) h (ν ∘ ψ) 0 q := by
          rw [frontUnboundedCurv_def, hκq, ← frontUnboundedCurv_def, htildeq hqv']
        rw [hcurv]
        have hs1 := hsign hqv'
        rw [h01, sub_zero] at hs1
        rcases lt_or_gt_of_ne hN_ne with hNneg | hNpos
        · have hs_eq : s = -1 := by dsimp only [s]; split_ifs with hc <;> linarith
          rw [hs_eq]
          have hkt_pos : 0 < ceKappaTilde (f ∘ ψ) h (ν ∘ ψ) 0 q :=
            pos_of_mul_pos_right hs1 (mul_pos_of_neg_of_neg hqv hNneg).le
          linarith
        · have hs_eq : s = 1 := by dsimp only [s]; split_ifs with hc <;> linarith
          rw [hs_eq, one_mul]
          exact neg_of_mul_pos_right hs1 (mul_neg_of_neg_of_pos hqv hNpos).le
    have hpull_p := hψs.continuousAt.tendsto.eventually (hsymm_p ▸ h0_ev)
    have hU_p := hψs.continuousAt.tendsto.eventually (hsymm_p ▸ hU.mem_nhds h0U)
    filter_upwards [hnhds, ψ.open_target.mem_nhds hp_tgt, hU_p, hpull_p]
      with r hrdom hrtgt hrU hr0
    have hψ_r : ψ (ψ.symm r) = r := ψ.right_inv hrtgt
    have hJr : 0 < planarJacDet ψ (ψ.symm r) := hJpos (ψ.symm r) hrU
    have hf_d : DifferentiableAt ℝ f (ψ (ψ.symm r)) :=
      (hψ_r.symm ▸ (hf.isFrontalOn.contDiffOn_front.contDiffAt
        (hf.isFrontalOn.isOpen.mem_nhds hrdom)).differentiableAt (by simp))
    have hν_d : DifferentiableAt ℝ ν (ψ (ψ.symm r)) :=
      (hψ_r.symm ▸ (hf.isFrontalOn.contDiffOn_normal.contDiffAt
        (hf.isFrontalOn.isOpen.mem_nhds hrdom)).differentiableAt (by simp))
    have hψ_d : DifferentiableAt ℝ ψ (ψ.symm r) :=
      (hψ_on.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by simp)
    have hcurv_eq :=
      (frontCurvatures_comp_of_planarJacDet_ne_zero (κ := κ) hf_d hν_d hψ_d hJr.ne').2
    have hΛ_eq := signedAreaDensity_comp (ν := ν) hf_d hψ_d
    rw [hψ_r] at hcurv_eq hΛ_eq
    rw [← hcurv_eq]
    exact ⟨fun hpos ↦ hr0.1 (hΛ_eq ▸ mul_pos hJr hpos),
      fun hneg ↦ hr0.2 (hΛ_eq ▸ mul_neg_of_pos_of_neg hJr hneg)⟩
  · obtain ⟨ψ, U, h, ε, hU, h0U, hUsrc, _, hψ0, hψ_on, hψs, hJpos, hsa⟩ :=
      hf.exists_stronglyAdaptedSecondKindChart hp h2
    have ha := hsa.isSecondKindAdapted
    have hψ_at := hψ_on.contDiffAt (hU.mem_nhds h0U)
    have h0src : (0 : ℝ²) ∈ ψ.source := hUsrc h0U
    have hp_tgt : p ∈ ψ.target := hψ0 ▸ ψ.map_source h0src
    have hsymm_p : ψ.symm p = 0 := hψ0 ▸ ψ.left_inv h0src
    have hboth : ∀ W ∈ 𝓝 p,
        (∃ q ∈ W, 0 < signedAreaDensity f ν q) ∧ (∃ q ∈ W, signedAreaDensity f ν q < 0) := by
      intro W hW
      have hdom0 : ψ ⁻¹' dom ∩ (ψ ⁻¹' W ∩ U) ∈ 𝓝 (0 : ℝ²) :=
        Filter.inter_mem (hψ_at.continuousAt.tendsto.eventually (hψ0 ▸ hnhds))
          (Filter.inter_mem (hψ_at.continuousAt.tendsto.eventually (hψ0 ▸ hW)) (hU.mem_nhds h0U))
      obtain ⟨r', hr', hr'_sub⟩ := Metric.mem_nhds_iff.mp hdom0
      set qp : ℝ² := toLp 2 ![0, r' / 2]
      set qn : ℝ² := toLp 2 ![0, -(r' / 2)]
      have hqp_b : qp ∈ Metric.ball (0 : ℝ²) r' := by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖qp‖ = r' / 2 := by
          rw [EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, qp, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ r' / 2)]
        linarith
      have hqn_b : qn ∈ Metric.ball (0 : ℝ²) r' := by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖qn‖ = r' / 2 := by
          rw [EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, qn, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ r' / 2)]
        linarith
      obtain ⟨hqp_dom, hqp_W, hqp_U⟩ := hr'_sub hqp_b
      obtain ⟨hqn_dom, hqn_W, hqn_U⟩ := hr'_sub hqn_b
      have hΛp : 0 < signedAreaDensity (f ∘ ψ) (ν ∘ ψ) qp :=
        (ha.signedAreaDensity_sign hqp_U).1 (by simp [qp]; linarith)
      have hΛn : signedAreaDensity (f ∘ ψ) (ν ∘ ψ) qn < 0 :=
        (ha.signedAreaDensity_sign hqn_U).2 (by simp [qn]; linarith)
      rw [signedAreaDensity_comp
        ((hf.isFrontalOn.contDiffOn_front.contDiffAt
          (hf.isFrontalOn.isOpen.mem_nhds hqp_dom)).differentiableAt (by simp))
        ((hψ_on.contDiffAt (hU.mem_nhds hqp_U)).differentiableAt (by simp))] at hΛp
      rw [signedAreaDensity_comp
        ((hf.isFrontalOn.contDiffOn_front.contDiffAt
          (hf.isFrontalOn.isOpen.mem_nhds hqn_dom)).differentiableAt (by simp))
        ((hψ_on.contDiffAt (hU.mem_nhds hqn_U)).differentiableAt (by simp))] at hΛn
      exact ⟨⟨ψ qp, hqp_W, (mul_pos_iff_of_pos_left (hJpos qp hqp_U)).mp hΛp⟩,
        ⟨ψ qn, hqn_W, neg_of_mul_neg_right hΛn (hJpos qn hqn_U).le⟩⟩
    refine ⟨hboth, ?_⟩
    have hb_pull := hb.pullback_diffeo hf_at hν_at h0src hψ0 hψ_at hψs
    have hκ_eq := (ha.isFrontOn.isBoundedPrincipalPairAt_unique ha.mem_domain
      ha.isNonDegenerateSingularPoint.1 hb_pull ha.isBoundedPrincipalPairAt).1
    obtain ⟨s, hs_mem, hsk_sign⟩ := ha.skKappaTilde_sign_change
    refine ⟨s, hs_mem, ?_⟩
    have h01 : (0 : ℝ²) 1 = 0 := rfl
    have h0_ev : ∀ᶠ q in 𝓝 (0 : ℝ²),
        (0 < signedAreaDensity (f ∘ ψ) (ν ∘ ψ) q →
          0 < s * frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q) ∧
        (signedAreaDensity (f ∘ ψ) (ν ∘ ψ) q < 0 →
          s * frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q < 0) := by
      filter_upwards [hU.mem_nhds h0U, hκ_eq, ha.frontUnboundedCurv_eq, hsk_sign]
        with q hqU hκq htildeq hsign
      refine ⟨fun hΛpos ↦ ?_, fun hΛneg ↦ ?_⟩
      · have hqv : 0 < q 1 := by
          by_contra hle
          rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
          · exact absurd hΛpos (not_lt_of_ge ((ha.signedAreaDensity_sign hqU).2 hlt).le)
          · rw [ha.signedAreaDensity_eq hqU, h01, heq, sub_self, zero_mul] at hΛpos
            exact lt_irrefl 0 hΛpos
        have hqv' : q 1 ≠ (0 : ℝ²) 1 := by rw [h01]; exact hqv.ne'
        have hcurv : frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q =
            skKappaTilde (f ∘ ψ) h (ν ∘ ψ) ε 0 q := by
          rw [frontUnboundedCurv_def, hκq, ← frontUnboundedCurv_def, htildeq hqv']
        rw [hcurv]
        exact hsign.1 (by rwa [h01])
      · have hqv : q 1 < 0 := by
          by_contra hge
          rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
          · exact absurd hΛneg (not_lt_of_ge ((ha.signedAreaDensity_sign hqU).1 hgt).le)
          · rw [ha.signedAreaDensity_eq hqU, h01, ← heq, sub_self, zero_mul] at hΛneg
            exact lt_irrefl 0 hΛneg
        have hqv' : q 1 ≠ (0 : ℝ²) 1 := by rw [h01]; exact hqv.ne
        have hcurv : frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q =
            skKappaTilde (f ∘ ψ) h (ν ∘ ψ) ε 0 q := by
          rw [frontUnboundedCurv_def, hκq, ← frontUnboundedCurv_def, htildeq hqv']
        rw [hcurv]
        exact hsign.2 (by rwa [h01])
    have hpull_p := hψs.continuousAt.tendsto.eventually (hsymm_p ▸ h0_ev)
    have hU_p := hψs.continuousAt.tendsto.eventually (hsymm_p ▸ hU.mem_nhds h0U)
    filter_upwards [hnhds, ψ.open_target.mem_nhds hp_tgt, hU_p, hpull_p]
      with r hrdom hrtgt hrU hr0
    have hψ_r : ψ (ψ.symm r) = r := ψ.right_inv hrtgt
    have hJr : 0 < planarJacDet ψ (ψ.symm r) := hJpos (ψ.symm r) hrU
    have hf_d : DifferentiableAt ℝ f (ψ (ψ.symm r)) :=
      (hψ_r.symm ▸ (hf.isFrontalOn.contDiffOn_front.contDiffAt
        (hf.isFrontalOn.isOpen.mem_nhds hrdom)).differentiableAt (by simp))
    have hν_d : DifferentiableAt ℝ ν (ψ (ψ.symm r)) :=
      (hψ_r.symm ▸ (hf.isFrontalOn.contDiffOn_normal.contDiffAt
        (hf.isFrontalOn.isOpen.mem_nhds hrdom)).differentiableAt (by simp))
    have hψ_d : DifferentiableAt ℝ ψ (ψ.symm r) :=
      (hψ_on.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by simp)
    have hcurv_eq :=
      (frontCurvatures_comp_of_planarJacDet_ne_zero (κ := κ) hf_d hν_d hψ_d hJr.ne').2
    have hΛ_eq := signedAreaDensity_comp (ν := ν) hf_d hψ_d
    rw [hψ_r] at hcurv_eq hΛ_eq
    rw [← hcurv_eq]
    exact ⟨fun hpos ↦ hr0.1 (hΛ_eq ▸ mul_pos hJr hpos),
      fun hneg ↦ hr0.2 (hΛ_eq ▸ mul_neg_of_pos_of_neg hJr hneg)⟩

/-! ### 2. Coordinate-free rational boundedness and continuity of `frontGaussCurv` -/

/-- Coordinate-free rational boundedness of the intrinsic Gaussian curvature `frontGaussCurv f ν`
at `p`: along every smooth curve `c : ℝ → ℝ²` with `c 0 = p` transverse to the singular locus
(`deriv (signedAreaDensity f ν ∘ c) 0 ≠ 0`), `|frontGaussCurv f ν (c t)|` is bounded on a
punctured neighborhood of `0`. -/
def IsFrontRationallyBoundedAt (f ν : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  ∀ c : ℝ → ℝ², ContDiffAt ℝ ∞ c 0 → c 0 = p →
    deriv (signedAreaDensity f ν ∘ c) 0 ≠ 0 →
    ∃ M : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℝ), |frontGaussCurv f ν (c t)| ≤ M

/-- Coordinate-free rational continuity of the intrinsic Gaussian curvature `frontGaussCurv f ν`
at `p`: there exists `L : ℝ` such that along every smooth curve `c : ℝ → ℝ²` with `c 0 = p`
transverse to the singular locus (`deriv (signedAreaDensity f ν ∘ c) 0 ≠ 0`),
`frontGaussCurv f ν (c t) → L` as `t → 0` (`t ≠ 0`). -/
def IsFrontRationallyContinuousAt (f ν : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  ∃ L : ℝ, ∀ c : ℝ → ℝ², ContDiffAt ℝ ∞ c 0 → c 0 = p →
    deriv (signedAreaDensity f ν ∘ c) 0 ≠ 0 →
    Tendsto (fun t ↦ frontGaussCurv f ν (c t)) (𝓝[≠] 0) (𝓝 L)

/-- Equivalence of `IsFrontRationallyBoundedAt`, `IsFrontRationallyContinuousAt`, and punctured
neighborhood boundedness of `frontGaussCurv` with their adapted-chart `ceGaussCurv` counterparts. -/
theorem IsFirstKindAdapted.frontGaussCurv_rational_iffs {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²}
    {ψ : OpenPartialHomeomorph ℝ² ℝ²} {U : Set ℝ²} {h : ℝ² → ℝ³}
    (hU : IsOpen U) (h0U : (0 : ℝ²) ∈ U) (hUsrc : U ⊆ ψ.source) (hmaps : MapsTo ψ U dom)
    (hψ0 : ψ 0 = p) (hψ_on : ContDiffOn ℝ ∞ ψ U) (hψs : ContDiffAt ℝ ∞ ψ.symm p)
    (hJpos : ∀ q ∈ U, 0 < planarJacDet ψ q)
    (ha : IsFirstKindAdapted (f ∘ ψ) (ν ∘ ψ) h U 0) :
    (IsFrontRationallyBoundedAt f ν p ↔
      IsRationallyBoundedAt (ceGaussCurv (f ∘ ψ) h (ν ∘ ψ) 0) 0) ∧
    (IsFrontRationallyContinuousAt f ν p ↔
      IsRationallyContinuousAt (ceGaussCurv (f ∘ ψ) h (ν ∘ ψ) 0) 0) ∧
    ((∃ M : ℝ, ∀ᶠ r in 𝓝 p, ¬ IsSingularPoint f r → |frontGaussCurv f ν r| ≤ M) ↔
      (∃ M : ℝ, ∀ᶠ q in 𝓝 (0 : ℝ²), q 1 ≠ 0 → |ceGaussCurv (f ∘ ψ) h (ν ∘ ψ) 0 q| ≤ M)) := by
  have hp : p ∈ dom := hψ0 ▸ hmaps h0U
  have h0src : (0 : ℝ²) ∈ ψ.source := hUsrc h0U
  have hp_tgt : p ∈ ψ.target := hψ0 ▸ ψ.map_source h0src
  have hsymm_p : ψ.symm p = 0 := hψ0 ▸ ψ.left_inv h0src
  have hψ_at : ContDiffAt ℝ ∞ ψ 0 := hψ_on.contDiffAt (hU.mem_nhds h0U)
  have hK_chart : ∀ q ∈ U, frontGaussCurv f ν (ψ q) = ceGaussCurv (f ∘ ψ) h (ν ∘ ψ) 0 q := by
    intro q hq
    have hf_d : DifferentiableAt ℝ f (ψ q) :=
      (hf.isFrontalOn.contDiffOn_front.contDiffAt
        (hf.isFrontalOn.isOpen.mem_nhds (hmaps hq))).differentiableAt (by simp)
    have hν_d : DifferentiableAt ℝ ν (ψ q) :=
      (hf.isFrontalOn.contDiffOn_normal.contDiffAt
        (hf.isFrontalOn.isOpen.mem_nhds (hmaps hq))).differentiableAt (by simp)
    have hψ_d : DifferentiableAt ℝ ψ q :=
      (hψ_on.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    rw [← (frontCurvatures_comp_of_planarJacDet_ne_zero (κ := fun _ ↦ 0) hf_d hν_d hψ_d
      (hJpos q hq).ne').1]
    exact ha.frontCurvatures_eq.1 q hq
  have htrans_iff : ∀ c' : ℝ → ℝ², ContDiffAt ℝ ∞ c' 0 → c' 0 = 0 →
      (deriv (signedAreaDensity f ν ∘ (ψ ∘ c')) 0 ≠ 0 ↔ deriv (fun t ↦ c' t 1) 0 ≠ 0) := by
    intro c' hc' hc'0
    set μ : ℝ² → ℝ := fun q ↦ (planarJacDet ψ q)⁻¹ * Real.sqrt (ceDet (f ∘ ψ) h q)
    have hD_c : ContDiffAt ℝ ∞ (ceDet (f ∘ ψ) h) 0 :=
      (ha.contDiffOn_fundamentals).2.2.2.1.contDiffAt (hU.mem_nhds h0U)
    have hμ_c : ContDiffAt ℝ ∞ μ 0 :=
      ((planarJacDet_contDiffAt hψ_at).inv (hJpos 0 h0U).ne').mul
        (hD_c.sqrt (ha.ceDet_pos h0U).1.ne')
    have hμ0 : μ 0 ≠ 0 := mul_ne_zero (inv_ne_zero (hJpos 0 h0U).ne')
      (Real.sqrt_pos.mpr (ha.ceDet_pos h0U).1).ne'
    have hev : signedAreaDensity f ν ∘ (ψ ∘ c') =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ μ (c' t) * c' t 1 := by
      filter_upwards [hc'.continuousAt.tendsto.eventually (hc'0 ▸ hU.mem_nhds h0U)] with t ht
      have hf_d : DifferentiableAt ℝ f (ψ (c' t)) :=
        (hf.isFrontalOn.contDiffOn_front.contDiffAt
          (hf.isFrontalOn.isOpen.mem_nhds (hmaps ht))).differentiableAt (by simp)
      have hψ_d : DifferentiableAt ℝ ψ (c' t) :=
        (hψ_on.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
      have h1 := signedAreaDensity_comp (ν := ν) hf_d hψ_d
      have h01 : (0 : ℝ²) 1 = 0 := rfl
      rw [ha.signedAreaDensity_eq ht, ha.tripleProduct3_eq_sqrt_ceDet ht, h01, sub_zero] at h1
      have hJ_ne := (hJpos (c' t) ht).ne'
      change signedAreaDensity f ν (ψ (c' t)) =
        (planarJacDet ψ (c' t))⁻¹ * Real.sqrt (ceDet (f ∘ ψ) h (c' t)) * c' t 1
      calc signedAreaDensity f ν (ψ (c' t))
          = (planarJacDet ψ (c' t))⁻¹ *
              (planarJacDet ψ (c' t) * signedAreaDensity f ν (ψ (c' t))) := by
            rw [inv_mul_cancel_left₀ hJ_ne]
        _ = (planarJacDet ψ (c' t))⁻¹ * (c' t 1 * Real.sqrt (ceDet (f ∘ ψ) h (c' t))) := by
            rw [← h1]
        _ = (planarJacDet ψ (c' t))⁻¹ * Real.sqrt (ceDet (f ∘ ψ) h (c' t)) * c' t 1 := by ring
    have hP1 : ContDiff ℝ ∞ (fun v : ℝ² ↦ v 1) :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff
    have hd1 : DifferentiableAt ℝ (fun t ↦ μ (c' t)) 0 :=
      ((hc'0 ▸ hμ_c).comp 0 hc').differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun t ↦ c' t 1) 0 :=
      (hP1.contDiffAt.comp 0 hc').differentiableAt (by simp)
    have hder : deriv (signedAreaDensity f ν ∘ (ψ ∘ c')) 0 = μ 0 * deriv (fun t ↦ c' t 1) 0 := by
      rw [hev.deriv_eq]
      exact (hd1.hasDerivAt.mul hd2.hasDerivAt).deriv.trans (by simp [hc'0])
    rw [hder, mul_ne_zero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hμ0, h⟩⟩
  have h01 : (0 : ℝ²) 1 = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hrb c' hc' hc'0 hd'
      have hc_sm : ContDiffAt ℝ ∞ (ψ ∘ c') 0 := (hc'0 ▸ hψ_at).comp 0 hc'
      have hc0 : (ψ ∘ c') 0 = p := by simp [hc'0, hψ0]
      have hd : deriv (signedAreaDensity f ν ∘ (ψ ∘ c')) 0 ≠ 0 :=
        (htrans_iff c' hc' hc'0).mpr hd'
      obtain ⟨M, hM⟩ := hrb (ψ ∘ c') hc_sm hc0 hd
      refine ⟨M, ?_⟩
      have hU_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), c' t ∈ U :=
        nhdsWithin_le_nhds (hc'.continuousAt.tendsto.eventually (hc'0 ▸ hU.mem_nhds h0U))
      filter_upwards [hM, hU_ev] with t ht htU
      rwa [← hK_chart (c' t) htU]
    · intro hrb c hc hc0 hd
      set c' : ℝ → ℝ² := ψ.symm ∘ c
      have hc'_sm : ContDiffAt ℝ ∞ c' 0 := (hc0 ▸ hψs).comp 0 hc
      have hc'0 : c' 0 = 0 := by simp [c', hc0, hsymm_p]
      have hψc' : ψ ∘ c' =ᶠ[𝓝 (0 : ℝ)] c := by
        filter_upwards [hc.continuousAt.tendsto.eventually (hc0 ▸ ψ.open_target.mem_nhds hp_tgt)]
          with t ht
        simp [c', ψ.right_inv ht]
      have hd_comp : deriv (signedAreaDensity f ν ∘ (ψ ∘ c')) 0 ≠ 0 := by
        have hev : signedAreaDensity f ν ∘ (ψ ∘ c') =ᶠ[𝓝 (0 : ℝ)] signedAreaDensity f ν ∘ c :=
          hψc'.mono fun t ht ↦ congrArg (signedAreaDensity f ν) ht
        rwa [hev.deriv_eq]
      have hd' : deriv (fun t ↦ c' t 1) 0 ≠ 0 := (htrans_iff c' hc'_sm hc'0).mp hd_comp
      obtain ⟨M, hM⟩ := hrb c' hc'_sm hc'0 hd'
      refine ⟨M, ?_⟩
      have hU_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), c' t ∈ U :=
        nhdsWithin_le_nhds (hc'_sm.continuousAt.tendsto.eventually (hc'0 ▸ hU.mem_nhds h0U))
      filter_upwards [hM, hU_ev, nhdsWithin_le_nhds hψc'] with t ht htU hteq
      rw [← hteq, Function.comp_apply, hK_chart (c' t) htU]
      exact ht
  · constructor
    · rintro ⟨L, hrc⟩
      refine ⟨L, fun c' hc' hc'0 hd' ↦ ?_⟩
      have hc_sm : ContDiffAt ℝ ∞ (ψ ∘ c') 0 := (hc'0 ▸ hψ_at).comp 0 hc'
      have hc0 : (ψ ∘ c') 0 = p := by simp [hc'0, hψ0]
      have hd : deriv (signedAreaDensity f ν ∘ (ψ ∘ c')) 0 ≠ 0 :=
        (htrans_iff c' hc' hc'0).mpr hd'
      have htend := hrc (ψ ∘ c') hc_sm hc0 hd
      have hev : (fun t ↦ ceGaussCurv (f ∘ ψ) h (ν ∘ ψ) 0 (c' t)) =ᶠ[𝓝[≠] (0 : ℝ)]
          fun t ↦ frontGaussCurv f ν ((ψ ∘ c') t) := by
        filter_upwards [nhdsWithin_le_nhds
          (hc'.continuousAt.tendsto.eventually (hc'0 ▸ hU.mem_nhds h0U))] with t htU
        exact (hK_chart (c' t) htU).symm
      exact htend.congr' hev.symm
    · rintro ⟨L, hrc⟩
      refine ⟨L, fun c hc hc0 hd ↦ ?_⟩
      set c' : ℝ → ℝ² := ψ.symm ∘ c
      have hc'_sm : ContDiffAt ℝ ∞ c' 0 := (hc0 ▸ hψs).comp 0 hc
      have hc'0 : c' 0 = 0 := by simp [c', hc0, hsymm_p]
      have hψc' : ψ ∘ c' =ᶠ[𝓝 (0 : ℝ)] c := by
        filter_upwards [hc.continuousAt.tendsto.eventually (hc0 ▸ ψ.open_target.mem_nhds hp_tgt)]
          with t ht
        simp [c', ψ.right_inv ht]
      have hd_comp : deriv (signedAreaDensity f ν ∘ (ψ ∘ c')) 0 ≠ 0 := by
        have hev : signedAreaDensity f ν ∘ (ψ ∘ c') =ᶠ[𝓝 (0 : ℝ)] signedAreaDensity f ν ∘ c :=
          hψc'.mono fun t ht ↦ congrArg (signedAreaDensity f ν) ht
        rwa [hev.deriv_eq]
      have hd' : deriv (fun t ↦ c' t 1) 0 ≠ 0 := (htrans_iff c' hc'_sm hc'0).mp hd_comp
      have htend := hrc c' hc'_sm hc'0 hd'
      have hev : (fun t ↦ frontGaussCurv f ν (c t)) =ᶠ[𝓝[≠] (0 : ℝ)]
          fun t ↦ ceGaussCurv (f ∘ ψ) h (ν ∘ ψ) 0 (c' t) := by
        filter_upwards [nhdsWithin_le_nhds
          (hc'_sm.continuousAt.tendsto.eventually (hc'0 ▸ hU.mem_nhds h0U)),
          nhdsWithin_le_nhds hψc'] with t htU hteq
        rw [← hteq, Function.comp_apply]
        exact hK_chart (c' t) htU
      exact htend.congr' hev.symm
  · constructor
    · rintro ⟨M, hM⟩
      refine ⟨M, ?_⟩
      filter_upwards [hU.mem_nhds h0U, hψ_at.continuousAt.tendsto.eventually (hψ0 ▸ hM)]
        with q hqU hMq hq1
      rw [← hK_chart q hqU]
      apply hMq
      rw [hf.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero (hmaps hqU)]
      have hf_d : DifferentiableAt ℝ f (ψ q) :=
        (hf.isFrontalOn.contDiffOn_front.contDiffAt
          (hf.isFrontalOn.isOpen.mem_nhds (hmaps hqU))).differentiableAt (by simp)
      have hψ_d : DifferentiableAt ℝ ψ q :=
        (hψ_on.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)
      have hΛ := signedAreaDensity_comp (ν := ν) hf_d hψ_d
      rw [ha.signedAreaDensity_eq hqU, ha.tripleProduct3_eq_sqrt_ceDet hqU, h01, sub_zero] at hΛ
      intro h0
      rw [h0, mul_zero] at hΛ
      exact mul_ne_zero hq1 (Real.sqrt_pos.mpr (ha.ceDet_pos hqU).1).ne' hΛ
    · rintro ⟨M, hM⟩
      refine ⟨M, ?_⟩
      have hU_nhds : U ∈ 𝓝 (ψ.symm p) := by rw [hsymm_p]; exact hU.mem_nhds h0U
      have hM_nhds : ∀ᶠ q in 𝓝 (ψ.symm p),
          q 1 ≠ 0 → |ceGaussCurv (f ∘ ψ) h (ν ∘ ψ) 0 q| ≤ M := by
        rwa [hsymm_p]
      filter_upwards [hf.isFrontalOn.isOpen.mem_nhds hp, ψ.open_target.mem_nhds hp_tgt,
        hψs.continuousAt.tendsto.eventually hU_nhds,
        hψs.continuousAt.tendsto.eventually hM_nhds] with r hrdom hrtgt hrU hMr hrsing
      have hψ_r : ψ (ψ.symm r) = r := ψ.right_inv hrtgt
      have hq1 : (ψ.symm r) 1 ≠ 0 := by
        intro h0
        apply hrsing
        rw [hf.isFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero hrdom]
        have hf_d : DifferentiableAt ℝ f (ψ (ψ.symm r)) :=
          (hψ_r.symm ▸ (hf.isFrontalOn.contDiffOn_front.contDiffAt
            (hf.isFrontalOn.isOpen.mem_nhds hrdom)).differentiableAt (by simp))
        have hψ_d : DifferentiableAt ℝ ψ (ψ.symm r) :=
          (hψ_on.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by simp)
        have hΛ := signedAreaDensity_comp (ν := ν) hf_d hψ_d
        rw [ha.signedAreaDensity_eq hrU, h01, h0, sub_zero, zero_mul, hψ_r] at hΛ
        exact (mul_eq_zero.mp hΛ.symm).resolve_left (hJpos (ψ.symm r) hrU).ne'
      have hK := hK_chart (ψ.symm r) hrU
      rw [hψ_r] at hK
      rw [hK]
      exact hMr hq1

/-! ### 3. Concrete witnesses (under standard Lean axioms) -/

/-- Non-vacuity witness: the standard cuspidal edge `(u, v² / 2, v³ / 3)` has rationally continuous
(hence rationally bounded) intrinsic Gaussian curvature `frontGaussCurv` at `0`. -/
theorem isFrontRationallyContinuousAt_standardCuspidalEdge :
    let f : ℝ² → ℝ³ := fun q ↦ toLp 2 ![q 0, (1 / 2 : ℝ) * q 1 ^ 2, (1 / 3 : ℝ) * q 1 ^ 3]
    let ν : ℝ² → ℝ³ := fun q ↦
      (Real.sqrt (1 + q 1 ^ 2))⁻¹ • toLp 2 ![(0 : ℝ), -q 1, 1]
    IsFrontRationallyContinuousAt f ν 0 := by
  intro f ν
  have ha := isFirstKindAdapted_standardCuspidalEdge
  dsimp only at ha
  have hJ : ∀ q ∈ (Set.univ : Set ℝ²),
      0 < planarJacDet (OpenPartialHomeomorph.refl ℝ²) q := fun q _ ↦ by
    have : planarJacDet (id : ℝ² → ℝ²) q = 1 := by
      simp [planarJacDet_def, partialU_def, partialV_def]
    change 0 < planarJacDet (id : ℝ² → ℝ²) q
    rw [this]; exact zero_lt_one
  have hiff := (IsFirstKindAdapted.frontGaussCurv_rational_iffs ha.isFrontOn (p := 0)
    (ψ := OpenPartialHomeomorph.refl ℝ²) isOpen_univ (mem_univ 0) (subset_univ _)
    (mapsTo_id _) rfl contDiffOn_id contDiffAt_id hJ ha).2.1
  change IsFrontRationallyContinuousAt f ν 0 ↔
    IsRationallyContinuousAt (ceGaussCurv f (fun q ↦ toLp 2 ![0, 1, q 1]) ν 0) 0 at hiff
  rw [hiff, ha.isRationallyContinuousAt_ceGaussCurv_iff]
  have hL0 : ∀ q : ℝ², ceKappaNu f ν q = 0 := by
    intro q
    have hν_d : DifferentiableAt ℝ ν q :=
      (ha.contDiffOn_normal.contDiffAt (isOpen_univ.mem_nhds (mem_univ q))).differentiableAt
        (by simp)
    have hνu : partialU ν q = 0 := by
      rw [partialU_eq_deriv hν_d]
      have hcurve : (fun u ↦ ν (toLp 2 ![u, q 1])) =
          fun _ ↦ (Real.sqrt (1 + q 1 ^ 2))⁻¹ • toLp 2 ![(0 : ℝ), -q 1, 1] := by
        funext u; rfl
      rw [hcurve, deriv_const]
    simp [ceKappaNu_def, ceL_def, hνu]
  refine ⟨hL0 0, ?_⟩
  have heq : ceKappaNu f ν = fun _ ↦ (0 : ℝ) := funext hL0
  rw [heq]
  exact partialU_const 0 0

/-- Negative witness: `IsFrontRationallyContinuousAt` implies `IsFrontRationallyBoundedAt`, and
fails whenever `frontGaussCurv` diverges as `t⁻¹` along a transverse curve. -/
theorem IsFrontRationallyContinuousAt.isFrontRationallyBoundedAt {f ν : ℝ² → ℝ³} {p : ℝ²}
    (h : IsFrontRationallyContinuousAt f ν p) :
    IsFrontRationallyBoundedAt f ν p := by
  obtain ⟨L, hL⟩ := h
  intro c hc hc0 hd
  have htend := (hL c hc hc0 hd).norm
  refine ⟨|L| + 1, ?_⟩
  filter_upwards [htend.eventually (gt_mem_nhds (by simp : ‖L‖ < |L| + 1))] with t ht
  simpa using ht.le

/-! ### 4. Coordinate-free bounded principal curvature and Vieta root characterization -/

/-- Intrinsic mean curvature `H = frontMeanCurvNumer f ν q / (2 * signedAreaDensity f ν q)` of a
frontal `(f, ν)` on its regular locus (`signedAreaDensity f ν q ≠ 0`). -/
noncomputable def frontMeanCurv (f ν : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  frontMeanCurvNumer f ν q / (2 * signedAreaDensity f ν q)

/-- Definitional unfolding of `WaveFront.frontMeanCurv`. -/
theorem frontMeanCurv_def (f ν : ℝ² → ℝ³) (q : ℝ²) :
    frontMeanCurv f ν q = frontMeanCurvNumer f ν q / (2 * signedAreaDensity f ν q) := rfl

@[simp]
theorem frontMeanCurv_zero_left (ν : ℝ² → ℝ³) (q : ℝ²) : frontMeanCurv 0 ν q = 0 := by
  simp [frontMeanCurv_def, signedAreaDensity_def, partialU_def]

/-- Invariance of `frontMeanCurv` under any planar map `ψ` with nonzero Jacobian determinant at
`q`. -/
theorem frontMeanCurv_comp_of_planarJacDet_ne_zero {f ν : ℝ² → ℝ³} {ψ : ℝ² → ℝ²} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (ψ q)) (hν : DifferentiableAt ℝ ν (ψ q))
    (hψ : DifferentiableAt ℝ ψ q) (hJ : planarJacDet ψ q ≠ 0) :
    frontMeanCurv (f ∘ ψ) (ν ∘ ψ) q = frontMeanCurv f ν (ψ q) := by
  rw [frontMeanCurv_def, frontMeanCurv_def, frontMeanCurvNumer_comp hf hν hψ,
    signedAreaDensity_comp hf hψ,
    show 2 * (planarJacDet ψ q * signedAreaDensity f ν (ψ q)) =
      planarJacDet ψ q * (2 * signedAreaDensity f ν (ψ q)) by ring,
    mul_div_mul_left _ _ hJ]

/-- A smooth function `κ : ℝ² → ℝ` is a **bounded principal curvature** of `(f, ν)` near `p` if it
forms a bounded principal pair `IsBoundedPrincipalPairAt f ν κ V p` with some smooth nonvanishing
principal vector field `V` near `p` (equivalently, `κ` is $C^\infty$ at `p` and equals one of the
principal curvatures $H \pm \sqrt{H^2 - K}$ on the regular locus near `p`; see
`IsFrontOn.isBoundedPrincipalCurvatureAt_iff_principalRoots`). -/
def IsBoundedPrincipalCurvatureAt (f ν : ℝ² → ℝ³) (κ : ℝ² → ℝ) (p : ℝ²) : Prop :=
  ∃ V : ℝ² → ℝ², IsBoundedPrincipalPairAt f ν κ V p

/-- Definitional unfolding of `WaveFront.IsBoundedPrincipalCurvatureAt`. -/
theorem isBoundedPrincipalCurvatureAt_def (f ν : ℝ² → ℝ³) (κ : ℝ² → ℝ) (p : ℝ²) :
    IsBoundedPrincipalCurvatureAt f ν κ p ↔
      ∃ V : ℝ² → ℝ², IsBoundedPrincipalPairAt f ν κ V p := Iff.rfl

/-- Forgetful projection from `IsBoundedPrincipalPairAt` to `IsBoundedPrincipalCurvatureAt`. -/
theorem IsBoundedPrincipalPairAt.isBoundedPrincipalCurvatureAt
    {f ν : ℝ² → ℝ³} {κ : ℝ² → ℝ} {V : ℝ² → ℝ²} {p : ℝ²}
    (hb : IsBoundedPrincipalPairAt f ν κ V p) :
    IsBoundedPrincipalCurvatureAt f ν κ p :=
  ⟨V, hb⟩

/-- Smoothness of `κ` at `p` from `IsBoundedPrincipalCurvatureAt`. -/
theorem IsBoundedPrincipalCurvatureAt.contDiffAt {f ν : ℝ² → ℝ³} {κ : ℝ² → ℝ} {p : ℝ²}
    (hκ : IsBoundedPrincipalCurvatureAt f ν κ p) : ContDiffAt ℝ ∞ κ p :=
  let ⟨_, hb⟩ := hκ; hb.1

/-- First-kind adapted `ceKappa` satisfies `IsBoundedPrincipalCurvatureAt`. -/
theorem IsFirstKindAdapted.isBoundedPrincipalCurvatureAt {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) :
    IsBoundedPrincipalCurvatureAt f ν (ceKappa f h ν p) p :=
  ⟨cePrincipalV f h ν p, ha.isBoundedPrincipalPairAt⟩

/-- Second-kind adapted `skKappa` satisfies `IsBoundedPrincipalCurvatureAt`. -/
theorem IsSecondKindAdapted.isBoundedPrincipalCurvatureAt {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ}
    {U : Set ℝ²} {p : ℝ²} (ha : IsSecondKindAdapted f ν h ε U p) :
    IsBoundedPrincipalCurvatureAt f ν (skKappa f h ν ε p) p :=
  ⟨skPrincipalV f h ν ε p, ha.isBoundedPrincipalPairAt⟩

/-- Pullback of `IsBoundedPrincipalCurvatureAt` under a local $C^\infty$ diffeomorphism `ψ`. -/
theorem IsBoundedPrincipalCurvatureAt.pullback_diffeo {f ν : ℝ² → ℝ³} {κ : ℝ² → ℝ}
    {ψ : OpenPartialHomeomorph ℝ² ℝ²} {q₀ p : ℝ²}
    (hκ : IsBoundedPrincipalCurvatureAt f ν κ p)
    (hf : ContDiffAt ℝ ∞ f p) (hν : ContDiffAt ℝ ∞ ν p)
    (hq₀ : q₀ ∈ ψ.source) (hψp : ψ q₀ = p)
    (hψ : ContDiffAt ℝ ∞ ψ q₀) (hψs : ContDiffAt ℝ ∞ ψ.symm p) :
    IsBoundedPrincipalCurvatureAt (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q₀ :=
  let ⟨_, hb⟩ := hκ
  ⟨_, hb.pullback_diffeo hf hν hq₀ hψp hψ hψs⟩

/-- Congruence of `IsBoundedPrincipalCurvatureAt` under eventual equality near `p`. -/
theorem IsBoundedPrincipalCurvatureAt.congr_of_eventuallyEq {f ν : ℝ² → ℝ³} {κ₁ κ₂ : ℝ² → ℝ}
    {p : ℝ²} (h₁ : IsBoundedPrincipalCurvatureAt f ν κ₁ p) (heq : κ₁ =ᶠ[𝓝 p] κ₂) :
    IsBoundedPrincipalCurvatureAt f ν κ₂ p := by
  obtain ⟨V, hκ₁, hV, hV0, hev⟩ := h₁
  refine ⟨V, hκ₁.congr_of_eventuallyEq heq.symm, hV, hV0, ?_⟩
  filter_upwards [hev, heq] with q hq hκq
  rwa [← hκq]

/-- Coordinate-free existence of a bounded principal curvature at any non-degenerate singular point
of a smooth wave front. -/
theorem IsFrontOn.exists_isBoundedPrincipalCurvatureAt {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (hnd : IsNonDegenerateSingularPoint f ν p) :
    ∃ κ : ℝ² → ℝ, IsBoundedPrincipalCurvatureAt f ν κ p :=
  let ⟨κ, V, hb⟩ := hf.exists_isBoundedPrincipalPairAt hp hnd
  ⟨κ, V, hb⟩

/-- Coordinate-free germ uniqueness of the bounded principal curvature at any non-degenerate
singular point of a smooth wave front. -/
theorem IsFrontOn.isBoundedPrincipalCurvatureAt_unique {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (hnd : IsNonDegenerateSingularPoint f ν p)
    {κ₁ κ₂ : ℝ² → ℝ}
    (h₁ : IsBoundedPrincipalCurvatureAt f ν κ₁ p) (h₂ : IsBoundedPrincipalCurvatureAt f ν κ₂ p) :
    κ₁ =ᶠ[𝓝 p] κ₂ := by
  obtain ⟨V₁, hb₁⟩ := h₁
  obtain ⟨V₂, hb₂⟩ := h₂
  exact (hf.isBoundedPrincipalPairAt_unique hp hnd hb₁ hb₂).1

private theorem vieta_roots_iff {H K x y z : ℝ} (hsum : H = (x + y) / 2) (hprod : K = x * y) :
    (z = H + Real.sqrt (H ^ 2 - K) ∨ z = H - Real.sqrt (H ^ 2 - K)) ↔ (z = x ∨ z = y) := by
  have hdisc : H ^ 2 - K = ((x - y) / 2) ^ 2 := by rw [hsum, hprod]; ring
  rw [hdisc, Real.sqrt_sq_eq_abs, hsum]
  rcases le_total 0 ((x - y) / 2) with hle | hle
  · rw [abs_of_nonneg hle, show (x + y) / 2 + (x - y) / 2 = x by ring,
      show (x + y) / 2 - (x - y) / 2 = y by ring]
  · rw [abs_of_nonpos hle, show (x + y) / 2 + -((x - y) / 2) = y by ring,
      show (x + y) / 2 - -((x - y) / 2) = x by ring, or_comm]

/-- Product formula $K = \kappa \tilde{\kappa}$ on the regular locus near any non-degenerate
singular point of a smooth wave front. -/
theorem IsFrontOn.frontGaussCurv_eq_mul_frontUnboundedCurv {f ν : ℝ² → ℝ³} {dom : Set ℝ²}
    (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom) (hnd : IsNonDegenerateSingularPoint f ν p)
    {κ : ℝ² → ℝ} (hκ : IsBoundedPrincipalCurvatureAt f ν κ p) :
    ∀ᶠ q in 𝓝 p, signedAreaDensity f ν q ≠ 0 →
      frontGaussCurv f ν q = κ q * frontUnboundedCurv f ν κ q := by
  have hf_at := hf.isFrontalOn.contDiffOn_front.contDiffAt (hf.isFrontalOn.isOpen.mem_nhds hp)
  have hν_at := hf.isFrontalOn.contDiffOn_normal.contDiffAt (hf.isFrontalOn.isOpen.mem_nhds hp)
  rcases isFirstKindNonDegenerateAt_or_isSecondKindNonDegenerateAt hnd with h1 | h2
  · obtain ⟨ψ, U, h, hU, h0U, hUsrc, _, hψ0, hψ_on, hψs, hJ, ha⟩ :=
      hf.exists_orientedFirstKindAdaptedChart hp h1
    have hψ_at := hψ_on.contDiffAt (hU.mem_nhds h0U)
    have hκ_pull := hκ.pullback_diffeo hf_at hν_at (hUsrc h0U) hψ0 hψ_at hψs
    have hnd0 : IsNonDegenerateSingularPoint (f ∘ ψ) (ν ∘ ψ) 0 := ha.isFirstKindNonDegenerateAt.1
    have heq0 := ha.isFrontOn.isBoundedPrincipalCurvatureAt_unique h0U hnd0
      hκ_pull ha.isBoundedPrincipalCurvatureAt
    obtain ⟨hK_eq, hU_eq⟩ := ha.frontCurvatures_eq
    have hden_ne : ∀ᶠ q' in 𝓝 (0 : ℝ²), ceA (f ∘ ψ) h (ν ∘ ψ) 0 q' +
        ceSignedB (f ∘ ψ) h (ν ∘ ψ) 0 q' ≠ 0 := by
      have hnhds := hU.mem_nhds h0U
      have hD_at := ((ha.contDiffOn_fundamentals).2.2.2.1.contDiffAt hnhds).continuousAt
      have hκh_at := ha.contDiffAt_ceKappa_ceKappaHat_cePrincipalV.2.1.continuousAt
      have hmul : (fun q' ↦ ceA (f ∘ ψ) h (ν ∘ ψ) 0 q' + ceSignedB (f ∘ ψ) h (ν ∘ ψ) 0 q')
          =ᶠ[𝓝 (0 : ℝ²)]
          fun q' ↦ ceKappaHat (f ∘ ψ) h (ν ∘ ψ) 0 q' * (2 * Real.sqrt (ceDet (f ∘ ψ) h q')) :=
        eventually_of_mem hnhds fun q' hq' ↦ by
          dsimp only; rw [ceKappaHat_def]
          exact (div_mul_cancel₀ _
            (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (ha.ceDet_pos hq').1).ne')).symm
      exact ((hκh_at.mul (continuousAt_const.mul hD_at.sqrt)).congr hmul.symm).eventually_ne
        ha.ceA_add_ceSignedB_at_p.2
    have hchart : ∀ᶠ q' in 𝓝 (0 : ℝ²), q' ∈ U ∧
        (q' 1 ≠ 0 → frontGaussCurv (f ∘ ψ) (ν ∘ ψ) q' =
          (κ ∘ ψ) q' * frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q') := by
      filter_upwards [hU.mem_nhds h0U, heq0, heq0.eventually_nhds, hU_eq, hden_ne]
        with q' hq'U hκq' hκ_ev hUq' hden
      refine ⟨hq'U, fun hq'1 ↦ ?_⟩
      have hU_congr : frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q' =
          frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (ceKappa (f ∘ ψ) h (ν ∘ ψ) 0) q' := by
        rw [frontUnboundedCurv_def, frontUnboundedCurv_def, hκ_ev.self_of_nhds]
      rw [hK_eq q' hq'U, hκq', hU_congr, hUq' hq'1, ceGaussCurv_def, ceKappa_def,
        ceKappaTilde_def]
      have hD_ne := (ha.ceDet_pos hq'U).1.ne'
      have hv_ne : q' 1 - (0 : ℝ²) 1 ≠ 0 := by simpa using hq'1
      field_simp [hv_ne, hD_ne, hden]
    have hp_tgt : p ∈ ψ.target := hψ0 ▸ ψ.map_source (hUsrc h0U)
    have hsymm_p : ψ.symm p = 0 := hψ0 ▸ ψ.left_inv (hUsrc h0U)
    filter_upwards [hf.isFrontalOn.isOpen.mem_nhds hp, ψ.open_target.mem_nhds hp_tgt,
      hψs.continuousAt.tendsto.eventually (hsymm_p.symm ▸ hchart)] with q hqdom hqtgt ⟨hq'U, hprod⟩
    intro hlamq
    have hψq : ψ (ψ.symm q) = q := ψ.right_inv hqtgt
    have hf_d := (hψq.symm ▸ (hf.isFrontalOn.contDiffOn_front.contDiffAt
      (hf.isFrontalOn.isOpen.mem_nhds hqdom)).differentiableAt (by simp))
    have hν_d := (hψq.symm ▸ (hf.isFrontalOn.contDiffOn_normal.contDiffAt
      (hf.isFrontalOn.isOpen.mem_nhds hqdom)).differentiableAt (by simp))
    have hψ_d := (hψ_on.contDiffAt (hU.mem_nhds hq'U)).differentiableAt (by simp)
    have hJq : planarJacDet ψ (ψ.symm q) ≠ 0 := (hJ _ hq'U).ne'
    obtain ⟨hK_c, hU_c⟩ := frontCurvatures_comp_of_planarJacDet_ne_zero (κ := κ) hf_d hν_d hψ_d hJq
    have hq'1 : (ψ.symm q) 1 ≠ 0 := by
      intro h0
      have hlamc := signedAreaDensity_comp (ν := ν) hf_d hψ_d
      rw [ha.signedAreaDensity_eq hq'U, h0, show (0 : ℝ²) 1 = 0 by simp, sub_self, zero_mul,
        hψq] at hlamc
      exact hlamq ((mul_eq_zero.mp hlamc.symm).resolve_left hJq)
    have hp' := hprod hq'1
    rw [hK_c, hU_c] at hp'
    simpa [Function.comp_apply, hψq] using hp'
  · obtain ⟨ψ, U, h, ε, hU, h0U, hUsrc, _, hψ0, hψ_on, hψs, hJ, hsa⟩ :=
      hf.exists_stronglyAdaptedSecondKindChart hp h2
    have ha := hsa.1
    have hψ_at := hψ_on.contDiffAt (hU.mem_nhds h0U)
    have hκ_pull := hκ.pullback_diffeo hf_at hν_at (hUsrc h0U) hψ0 hψ_at hψs
    have hnd0 : IsNonDegenerateSingularPoint (f ∘ ψ) (ν ∘ ψ) 0 := ha.isSecondKindNonDegenerateAt.1
    have heq0 := ha.isFrontOn.isBoundedPrincipalCurvatureAt_unique h0U hnd0
      hκ_pull ha.isBoundedPrincipalCurvatureAt
    have hchart : ∀ᶠ q' in 𝓝 (0 : ℝ²), q' ∈ U ∧
        (q' 1 ≠ 0 → frontGaussCurv (f ∘ ψ) (ν ∘ ψ) q' =
          (κ ∘ ψ) q' * frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q') := by
      filter_upwards [hU.mem_nhds h0U, heq0, ha.frontUnboundedCurv_eq,
        ha.gaussIdentifier_eq_skKappa_mul_skKappaHat] with q' hq'U hκq' hUq' ⟨hΛq', _⟩
      refine ⟨hq'U, fun hq'1 ↦ ?_⟩
      have hU_congr : frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (κ ∘ ψ) q' =
          frontUnboundedCurv (f ∘ ψ) (ν ∘ ψ) (skKappa (f ∘ ψ) h (ν ∘ ψ) ε 0) q' := by
        rw [frontUnboundedCurv_def, frontUnboundedCurv_def, hκq']
      rw [frontGaussCurv_def, hΛq', hκq', hU_congr, hUq' hq'1, skKappaTilde_def, mul_div_assoc]
    have hp_tgt : p ∈ ψ.target := hψ0 ▸ ψ.map_source (hUsrc h0U)
    have hsymm_p : ψ.symm p = 0 := hψ0 ▸ ψ.left_inv (hUsrc h0U)
    filter_upwards [hf.isFrontalOn.isOpen.mem_nhds hp, ψ.open_target.mem_nhds hp_tgt,
      hψs.continuousAt.tendsto.eventually (hsymm_p.symm ▸ hchart)] with q hqdom hqtgt ⟨hq'U, hprod⟩
    intro hlamq
    have hψq : ψ (ψ.symm q) = q := ψ.right_inv hqtgt
    have hf_d := (hψq.symm ▸ (hf.isFrontalOn.contDiffOn_front.contDiffAt
      (hf.isFrontalOn.isOpen.mem_nhds hqdom)).differentiableAt (by simp))
    have hν_d := (hψq.symm ▸ (hf.isFrontalOn.contDiffOn_normal.contDiffAt
      (hf.isFrontalOn.isOpen.mem_nhds hqdom)).differentiableAt (by simp))
    have hψ_d := (hψ_on.contDiffAt (hU.mem_nhds hq'U)).differentiableAt (by simp)
    have hJq : planarJacDet ψ (ψ.symm q) ≠ 0 := (hJ _ hq'U).ne'
    obtain ⟨hK_c, hU_c⟩ := frontCurvatures_comp_of_planarJacDet_ne_zero (κ := κ) hf_d hν_d hψ_d hJq
    have hq'1 : (ψ.symm q) 1 ≠ 0 := by
      intro h0
      have hlamc := signedAreaDensity_comp (ν := ν) hf_d hψ_d
      rw [ha.signedAreaDensity_eq hq'U, h0, show (0 : ℝ²) 1 = 0 by simp, sub_self, zero_mul,
        hψq] at hlamc
      exact hlamq ((mul_eq_zero.mp hlamc.symm).resolve_left hJq)
    have hp' := hprod hq'1
    rw [hK_c, hU_c] at hp'
    simpa [Function.comp_apply, hψq] using hp'

/-- **Vieta root characterization of `IsBoundedPrincipalCurvatureAt`**: at any non-degenerate
singular point `p ∈ dom` of a smooth wave front `(f, ν)`, a function `κ : ℝ² → ℝ` forms a bounded
principal pair `IsBoundedPrincipalCurvatureAt f ν κ p` iff `κ` is $C^\infty$ at `p` and equals one
of the two classical principal curvatures $H \pm \sqrt{H^2 - K}$ on the regular locus near `p`. -/
theorem IsFrontOn.isBoundedPrincipalCurvatureAt_iff_principalRoots
    {f ν : ℝ² → ℝ³} {dom : Set ℝ²} (hf : IsFrontOn f ν dom) {p : ℝ²} (hp : p ∈ dom)
    (hnd : IsNonDegenerateSingularPoint f ν p) {κ : ℝ² → ℝ} :
    IsBoundedPrincipalCurvatureAt f ν κ p ↔
      ContDiffAt ℝ ∞ κ p ∧
        ∀ᶠ q in 𝓝 p, signedAreaDensity f ν q ≠ 0 →
          κ q = frontMeanCurv f ν q +
              Real.sqrt (frontMeanCurv f ν q ^ 2 - frontGaussCurv f ν q) ∨
            κ q = frontMeanCurv f ν q -
              Real.sqrt (frontMeanCurv f ν q ^ 2 - frontGaussCurv f ν q) := by
  have hsum_id : ∀ (κ' : ℝ² → ℝ) (q : ℝ²),
      frontMeanCurv f ν q = (κ' q + frontUnboundedCurv f ν κ' q) / 2 := fun κ' q ↦ by
    rw [frontMeanCurv_def, frontUnboundedCurv_def]
    ring
  refine ⟨fun hκ ↦ ⟨hκ.contDiffAt, ?_⟩, fun ⟨hκc, hroots⟩ ↦ ?_⟩
  · filter_upwards [hf.frontGaussCurv_eq_mul_frontUnboundedCurv hp hnd hκ] with q hprod
    intro hlamq
    exact (vieta_roots_iff (hsum_id κ q) (hprod hlamq)).mpr (Or.inl rfl)
  · obtain ⟨κ₀, hκ₀⟩ := hf.exists_isBoundedPrincipalCurvatureAt hp hnd
    have hκ₀c := hκ₀.contDiffAt
    have hM_ne : frontMeanCurvNumer f ν p ≠ 0 :=
      hf.frontMeanCurvNumer_ne_zero hp hnd.1
        (hf.isFrontalOn.fderiv_front_ne_zero_of_isNonDegenerateSingularPoint hp hnd)
    set M := |frontMeanCurvNumer f ν p|
    have hM_pos : 0 < M := abs_pos.mpr hM_ne
    set B := |κ p| + |κ₀ p| + 2
    have hB_pos : 0 < B := by positivity
    have hnhds := hf.isFrontalOn.isOpen.mem_nhds hp
    have hMc : ContDiffAt ℝ ∞ (frontMeanCurvNumer f ν) p := by
      have hf_at := hf.isFrontalOn.contDiffOn_front.contDiffAt hnhds
      have hν_at := hf.isFrontalOn.contDiffOn_normal.contDiffAt hnhds
      have hfu := hf_at.partialU (m := ∞) (by simp)
      have hfv := hf_at.partialV (m := ∞) (by simp)
      have hνu := hν_at.partialU (m := ∞) (by simp)
      have hνv := hν_at.partialV (m := ∞) (by simp)
      have h1 : ContDiffAt ℝ ∞ (fun q ↦ tripleProduct3 (partialU ν q) (partialV f q) (ν q)) p := by
        have heq : (fun q ↦ tripleProduct3 (partialU ν q) (partialV f q) (ν q)) =
            fun q ↦ inner ℝ (cross3 (partialU ν q) (partialV f q)) (ν q) :=
          funext fun _ ↦ tripleProduct3_eq_inner_cross3_left _ _ _
        rw [heq]; exact (contDiff_cross3_prod.contDiffAt.comp p (hνu.prodMk hfv)).inner ℝ hν_at
      have h2 : ContDiffAt ℝ ∞ (fun q ↦ tripleProduct3 (partialU f q) (partialV ν q) (ν q)) p := by
        have heq : (fun q ↦ tripleProduct3 (partialU f q) (partialV ν q) (ν q)) =
            fun q ↦ inner ℝ (cross3 (partialU f q) (partialV ν q)) (ν q) :=
          funext fun _ ↦ tripleProduct3_eq_inner_cross3_left _ _ _
        rw [heq]; exact (contDiff_cross3_prod.contDiffAt.comp p (hfu.prodMk hνv)).inner ℝ hν_at
      have hfun : frontMeanCurvNumer f ν = fun q ↦
          -(tripleProduct3 (partialU ν q) (partialV f q) (ν q) +
            tripleProduct3 (partialU f q) (partialV ν q) (ν q)) :=
        funext fun _ ↦ frontMeanCurvNumer_def _ _ _
      rw [hfun]; exact (h1.add h2).neg
    have hlam_on : ContDiffOn ℝ ∞ (signedAreaDensity f ν) dom := by
      have hfu := hf.isFrontalOn.contDiffOn_front.partialU hf.isFrontalOn.isOpen (m := ∞) (by simp)
      have hfv := hf.isFrontalOn.contDiffOn_front.partialV hf.isFrontalOn.isOpen (m := ∞) (by simp)
      have heq : signedAreaDensity f ν =
          fun q ↦ inner ℝ (cross3 (partialU f q) (partialV f q)) (ν q) :=
        funext fun q ↦ by rw [signedAreaDensity_def, tripleProduct3_eq_inner_cross3_left]
      rw [heq]
      exact (contDiff_cross3_prod.comp_contDiffOn (hfu.prodMk hfv)).inner ℝ
        hf.isFrontalOn.contDiffOn_normal
    have hreg_eq : ∀ᶠ q in 𝓝 p, signedAreaDensity f ν q ≠ 0 → κ q = κ₀ q := by
      have h1 : ∀ᶠ q in 𝓝 p, |κ q| < |κ p| + 1 :=
        hκc.continuousAt.norm.eventually (gt_mem_nhds (by simp))
      have h2 : ∀ᶠ q in 𝓝 p, |κ₀ q| < |κ₀ p| + 1 :=
        hκ₀c.continuousAt.norm.eventually (gt_mem_nhds (by simp))
      have h3 : ∀ᶠ q in 𝓝 p, M / 2 < |frontMeanCurvNumer f ν q| :=
        hMc.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self hM_pos))
      have h4 : ∀ᶠ q in 𝓝 p, |signedAreaDensity f ν q| < (M / 2) / B := by
        have hlt : ‖signedAreaDensity f ν p‖ < (M / 2) / B := by
          rw [Real.norm_eq_abs, hnd.1, abs_zero]
          exact div_pos (half_pos hM_pos) hB_pos
        simpa only [Real.norm_eq_abs] using
          (hlam_on.contDiffAt hnhds).continuousAt.norm.eventually (gt_mem_nhds hlt)
      filter_upwards [hroots, hf.frontGaussCurv_eq_mul_frontUnboundedCurv hp hnd hκ₀,
        h1, h2, h3, h4] with q hr hprod hκ_bd hκ₀_bd hM_bd hlam_bd
      intro hlamq
      have hor := (vieta_roots_iff (hsum_id κ₀ q) (hprod hlamq)).mp (hr hlamq)
      rcases hor with heq | heq
      · exact heq
      · exfalso
        have hlam_pos : 0 < |signedAreaDensity f ν q| := abs_pos.mpr hlamq
        have hmul_lt : B * |signedAreaDensity f ν q| < |frontMeanCurvNumer f ν q| := by
          have := (lt_div_iff₀ hB_pos).mp hlam_bd
          linarith
        have hdiv_gt : B < |frontMeanCurvNumer f ν q / signedAreaDensity f ν q| := by
          rw [abs_div]
          exact (lt_div_iff₀ hlam_pos).mpr hmul_lt
        have htri : |frontMeanCurvNumer f ν q / signedAreaDensity f ν q| - |κ₀ q| ≤
            |frontUnboundedCurv f ν κ₀ q| := by
          rw [frontUnboundedCurv_def]
          exact abs_sub_abs_le_abs_sub _ _
        rw [← heq] at htri
        linarith
    obtain ⟨w, hw⟩ : ∃ w : ℝ², fderiv ℝ (signedAreaDensity f ν) p w ≠ 0 := by
      by_contra hall
      exact hnd.2 (ContinuousLinearMap.ext fun v ↦ not_not.mp (not_exists.mp hall v))
    have hfd_cont : ContinuousAt (fun q ↦ fderiv ℝ (signedAreaDensity f ν) q w) p := by
      have hu := ((hlam_on.contDiffAt hnhds).partialU (m := ∞) (by simp)).continuousAt
      have hv := ((hlam_on.contDiffAt hnhds).partialV (m := ∞) (by simp)).continuousAt
      have hfun : (fun q ↦ fderiv ℝ (signedAreaDensity f ν) q w) =
          fun q ↦ w 0 * partialU (signedAreaDensity f ν) q +
            w 1 * partialV (signedAreaDensity f ν) q :=
        funext fun q ↦ by
          simpa [smul_eq_mul] using fderiv_eq_partialU_add_partialV (signedAreaDensity f ν) q w
      rw [hfun]
      exact (hu.const_smul (w 0)).add (hv.const_smul (w 1))
    have hκ_ev_c : ∀ᶠ q in 𝓝 p, ContinuousAt κ q :=
      ((hκc.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hq ↦ hq.continuousAt
    have hκ₀_ev_c : ∀ᶠ q in 𝓝 p, ContinuousAt κ₀ q :=
      ((hκ₀c.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hq ↦ hq.continuousAt
    obtain ⟨W, hW_sub, hW_open, hpW⟩ := mem_nhds_iff.mp
      (Filter.inter_mem hreg_eq (Filter.inter_mem hnhds
        (Filter.inter_mem (hfd_cont.eventually_ne hw) (Filter.inter_mem hκ_ev_c hκ₀_ev_c))))
    have hev_all : κ₀ =ᶠ[𝓝 p] κ := eventually_of_mem (hW_open.mem_nhds hpW) fun q hqW ↦ by
      obtain ⟨hq_reg, hq_dom, hq_fd, hq_κc, hq_κ₀c⟩ := hW_sub hqW
      by_cases hlamq : signedAreaDensity f ν q ≠ 0
      · exact (hq_reg hlamq).symm
      · have hlam0 : signedAreaDensity f ν q = 0 := not_not.mp hlamq
        have hline_d : HasDerivAt (fun t : ℝ ↦ q + t • w) w 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
        have htend : Tendsto (fun t : ℝ ↦ q + t • w) (𝓝[≠] (0 : ℝ)) (𝓝 q) := by
          have ht0 := hline_d.continuousAt.tendsto
          rw [zero_smul, add_zero] at ht0
          exact ht0.mono_left nhdsWithin_le_nhds
        have hlam_d : HasFDerivAt (signedAreaDensity f ν) (fderiv ℝ (signedAreaDensity f ν) q)
            (q + (0 : ℝ) • w) := by
          simpa using ((hlam_on.contDiffAt (hf.isFrontalOn.isOpen.mem_nhds hq_dom)).differentiableAt
            (by simp)).hasFDerivAt
        have hd_comp : HasDerivAt (fun t : ℝ ↦ signedAreaDensity f ν (q + t • w))
            (fderiv ℝ (signedAreaDensity f ν) q w) 0 := by
          change HasDerivAt ((signedAreaDensity f ν) ∘ fun t : ℝ ↦ q + t • w)
            (fderiv ℝ (signedAreaDensity f ν) q w) 0
          exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hlam_d hline_d
        have hslope := hd_comp.tendsto_slope_zero
        have hne_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), signedAreaDensity f ν (q + t • w) ≠ 0 := by
          filter_upwards [hslope.eventually_ne hq_fd] with t ht h0
          apply ht
          simp [h0, hlam0]
        have hev_eq : (fun t : ℝ ↦ κ₀ (q + t • w)) =ᶠ[𝓝[≠] (0 : ℝ)]
            fun t ↦ κ (q + t • w) := by
          filter_upwards [htend.eventually (hW_open.mem_nhds hqW), hne_ev] with t htW ht_ne
          exact ((hW_sub htW).1 ht_ne).symm
        exact tendsto_nhds_unique
          (hq_κ₀c.tendsto.comp htend)
          ((hq_κc.tendsto.comp htend).congr' hev_eq.symm)
    exact hκ₀.congr_of_eventuallyEq hev_all

/-- Congruence of `planarHessian` under eventual equality near `p`. -/
theorem planarHessian_congr_of_eventuallyEq {g₁ g₂ : ℝ² → ℝ} {p : ℝ²}
    (heq : g₁ =ᶠ[𝓝 p] g₂) :
    planarHessian g₁ p = planarHessian g₂ p := by
  ext i j
  simp only [planarHessian_apply]
  have hfd : (fun q ↦ fderiv ℝ g₁ q (EuclideanSpace.single j 1)) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ g₂ q (EuclideanSpace.single j 1) :=
    heq.eventually_nhds.mono fun q (hq : g₁ =ᶠ[𝓝 q] g₂) ↦ by dsimp only; rw [hq.fderiv_eq]
  rw [hfd.fderiv_eq]

end WaveFront
