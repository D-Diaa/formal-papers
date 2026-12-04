module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransport
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# DiPerna–Lions Continuity-Transport Witnesses, Affine Fields, and Boundary Counterexamples

Unconditional, (under standard Lean axioms) positive witnesses and sharpness counterexamples for the
$L^{p'}$
DiPerna–Lions continuity-equation and linear transport predicates in
`PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransport`.

## Main declarations

- **Spacetime calculus & affine velocity fields**:
  `renormalizedTransport_fderiv_spacetime_eq`, `renormalizedTransport_fderiv_mul_eq`,
  `renormalizedTransport_integrable_fderiv_mul`,
  `renormalizedTransport_setIntegral_fderiv_mul_eq_zero`,
  `renormalizedTransport_affine_weakPartial_eq`, `renormalizedTransport_const_weakPartial_eq_zero`,
  `renormalizedTransport_spatialDiv_affine`, `renormalizedTransport_isSobolevField_affine`,
  `renormalizedTransport_hasLinearGrowthDiv_affine`, `renormalizedTransport_spatialDiv_smul_id`,
  `renormalizedTransport_spatialDiv_id`, `renormalizedTransport_divNeg_id`,
  `renormalizedTransport_divNegNorm_id`, `renormalizedTransport_divNeg_neg_id`,
  `renormalizedTransport_isSobolevField_id`, `renormalizedTransport_hasLinearGrowthDiv_id`.
- **Traveling Gaussian solution & balance witnesses**:
  `renormalizedTransport_contDiff_travelingGaussian`,
  `renormalizedTransport_satisfiesWeakTransport_travelingGaussian`, `memLp_travelingGaussian_zero`,
  `memLp_travelingGaussian`, `renormalizedTransport_isContWeakTransportSolution_travelingGaussian`,
  `renormalizedTransport_isLocContWeakSolution_travelingGaussian`,
  `renormalizedTransport_satisfiesRenormBalance_travelingGaussian`,
  `exists_diPernaLionsIsContWeakTransportSolution`, `exists_diPernaLionsIsLocContWeakSolution`,
  `exists_diPernaLionsSatisfiesRenormBalance`.
- **Smooth bump test & non-tautology negative witnesses**:
  `transportUnitBumpParams`, `transportUnitBump`, `isSmoothCompactTestOn_transportUnitBump`,
  `integral_transportUnitBump_pos`, `not_diPernaLionsIsSobolevField_id_zero`,
  `exists_not_diPernaLionsIsSobolevField`, `not_diPernaLionsHasLinearGrowthDiv_unbounded_div`,
  `exists_not_diPernaLionsHasLinearGrowthDiv`, `not_diPernaLionsHasLinearGrowthDiv_superlinear`,
  `not_diPernaLionsIsTransportRenormalizer_abs`, `not_diPernaLionsSatisfiesRenormContinuity_fst`,
  `exists_not_diPernaLionsSatisfiesRenormContinuity`, `not_diPernaLionsSatisfiesWeakTransport_fst`,
  `exists_not_diPernaLionsSatisfiesWeakTransport`,
  `exists_not_diPernaLionsIsContWeakTransportSolution`,
  `exists_not_diPernaLionsIsLocContWeakSolution`,
  `not_diPernaLionsSatisfiesRenormBalance_stationaryGaussian_id`,
  `exists_not_diPernaLionsSatisfiesRenormBalance`,
  `exists_not_diPernaLionsHasRenormalizedTransportProperty`.
- **Traveling-ball $L^\infty$ discontinuity witness ($p = 1, p' = \infty$ boundary)**:
  `renormalizedTransportTravelingBall`, `measurable_renormalizedTransportTravelingBall`,
  `norm_renormalizedTransportTravelingBall_le_one`,
  `eLpNorm_top_renormalizedTransportTravelingBall_le_one`,
  `memLp_renormalizedTransportTravelingBall`, `transportSpacetimeShearEquiv`,
  `measurePreserving_transportSpacetimeShearEquiv`, `integrable_weakIntegrand_travelingBall`,
  `renormalizedTransport_satisfiesWeakTransport_travelingBall`,
  `travelingBall_jump_ball_subset_closedBall`, `travelingBall_sub_eq_one_on_jump_ball`,
  `not_tendsto_eLpNorm_top_restrict_of_ae_eq_travelingBall`,
  `not_diPernaLionsIsContWeakTransportSolution_top_of_ae_eq_travelingBall`.
-/

@[expose] public section

open scoped ENNReal ContDiff RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Spacetime Integration by Parts and Affine Velocity Fields -/

section AffineVelocityFields

private lemma instAddHaarSpacetime (d : ℕ) :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

attribute [local instance] instAddHaarSpacetime

private lemma volume_restrict_prod_univ_eq (d : ℕ) (s : Set ℝ) :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict (s ×ˢ Set.univ) =
      (volume.restrict s).prod (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖v‖ ^ 2)) volume :=
  (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) (b := (c : ℂ)) (by simpa using hc) 0 0).norm.congr
    (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
      have hre : (-(c : ℂ) * (‖v‖ : ℂ) ^ 2) = ((-c * ‖v‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hre, Complex.ofReal_re])

/-- Directional spacetime derivative of a $C^1$ function splits into time and space parts. -/
lemma renormalizedTransport_fderiv_spacetime_eq {d : ℕ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ φ q (c, w) =
      c * deriv (fun t ↦ φ (t, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 w := by
  have hd := (hφ.differentiable one_ne_zero q).hasFDerivAt
  have h1 : deriv (fun t ↦ φ (t, q.2)) q.1 = fderiv ℝ φ q (1, 0) :=
    (hd.comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have h2 : fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 w = fderiv ℝ φ q (0, w) := by
    have hfx := hd.comp q.2
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))
    simpa [Function.comp_def] using congr_arg (fun L ↦ L w) hfx.fderiv
  rw [h1, h2, show (c, w) = c • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + (0, w) by simp,
    map_add, map_smul, smul_eq_mul]

/-- Pointwise product rule for the directional Fréchet derivative on spacetime. -/
lemma renormalizedTransport_fderiv_mul_eq {d : ℕ}
    {g φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) (hφ : ContDiff ℝ 1 φ)
    (q v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun p ↦ g p * φ p) q v = g q * fderiv ℝ φ q v + φ q * fderiv ℝ g q v := by
  change fderiv ℝ (g * φ) q v = _
  rw [fderiv_mul (hg.differentiable one_ne_zero q) (hφ.differentiable one_ne_zero q)]
  simp [smul_eq_mul]

/-- Directional derivative of a $C^1$-weighted compactly supported test function is integrable. -/
lemma renormalizedTransport_integrable_fderiv_mul {d : ℕ} {T : ℝ}
    {g φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ)
    (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    Integrable (fun q ↦ fderiv ℝ (fun p ↦ g p * φ p) q v) volume :=
  (((hg.mul (hφ.contDiff.of_le (by simp))).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).integrable_of_hasCompactSupport
    ((hφ.hasCompactSupport.mul_left.fderiv ℝ).comp_left
      (ContinuousLinearMap.apply ℝ ℝ v).map_zero)

/-- Spacetime integral of a directional derivative of $g \cdot \varphi$ vanishes on
$(0, T) \times \mathbb{R}^d$. -/
lemma renormalizedTransport_setIntegral_fderiv_mul_eq_zero {d : ℕ} {T : ℝ}
    {g φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g)
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ)
    (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    ∫ q in Set.Ioo 0 T ×ˢ Set.univ, fderiv ℝ (fun p ↦ g p * φ p) q v = 0 := by
  have hΨ_cd : ContDiff ℝ 1 (fun p ↦ g p * φ p) := hg.mul (hφ.contDiff.of_le (by simp))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
    have hev : (fun p ↦ g p * φ p) =ᶠ[nhds q] 0 := Filter.eventually_of_mem
      ((isClosed_tsupport _).isOpen_compl.mem_nhds
        fun hm ↦ hq (hφ.tsupport_subset (tsupport_mul_subset_right hm)))
      fun _ hy ↦ by by_contra hne; exact hy (subset_tsupport _ hne)
    simp [hev.fderiv_eq]]
  exact integral_fderiv_eq_zero_of_hasCompactSupport hΨ_cd hφ.hasCompactSupport.mul_left v

/-- Spatial integration by parts on $(0, T) \times \mathbb{R}^d$ for $b(t, x) = A x + v_0$. -/
theorem renormalizedTransport_affine_weakPartial_eq {d : ℕ} {T : ℝ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v₀ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ) :
    ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (A q.2 + v₀) i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1) =
      -∫ q in Set.Ioo 0 T ×ˢ Set.univ, A (EuclideanSpace.single j 1) i * φ q := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  let L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (A.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))))
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ L q + v₀ i
  have hg_cd : ContDiff ℝ 1 g := L.contDiff.add contDiff_const
  have hzero := renormalizedTransport_setIntegral_fderiv_mul_eq_zero hg_cd hφ
    (0, EuclideanSpace.single j 1)
  have hprod : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun p ↦ g p * φ p) q (0, EuclideanSpace.single j 1) =
        A (EuclideanSpace.single j 1) i * φ q + (A q.2 + v₀) i *
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1) := fun q ↦ by
    have hdg : fderiv ℝ g q (0, EuclideanSpace.single j 1) = A (EuclideanSpace.single j 1) i := by
      rw [(L.hasFDerivAt.add_const (v₀ i)).fderiv]; rfl
    have heq := renormalizedTransport_fderiv_mul_eq hg_cd hφ1 q (0, EuclideanSpace.single j 1)
    rw [hdg, renormalizedTransport_fderiv_spacetime_eq hφ1 q 0 (EuclideanSpace.single j 1),
      zero_mul, zero_add, show g q = (A q.2 + v₀) i by simp [g, L]] at heq; linarith
  have hiΨ := (renormalizedTransport_integrable_fderiv_mul hg_cd hφ
    (0, EuclideanSpace.single j 1)).integrableOn (s := Set.Ioo 0 T ×ˢ Set.univ)
  have hi1 : IntegrableOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ A (EuclideanSpace.single j 1) i * φ q)
      (Set.Ioo 0 T ×ˢ Set.univ) volume :=
    ((hφ1.continuous.integrable_of_hasCompactSupport
      hφ.hasCompactSupport).const_mul _).integrableOn
  have hi2 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (A q.2 + v₀) i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1))
      (Set.Ioo 0 T ×ˢ Set.univ) volume := by
    rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (A q.2 + v₀) i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        fun q ↦ fderiv ℝ (fun p ↦ g p * φ p) q (0, EuclideanSpace.single j 1) -
          A (EuclideanSpace.single j 1) i * φ q from funext fun q ↦ by linarith [hprod q]]
    exact hiΨ.sub hi1
  simp_rw [hprod] at hzero; rw [integral_add hi1 hi2] at hzero; linarith

/-- Constant velocity $v_0 \in \mathbb{R}^d$ has vanishing weak spatial partial derivatives. -/
theorem renormalizedTransport_const_weakPartial_eq_zero {d : ℕ} {T : ℝ}
    (v₀ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ) :
    ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        v₀ i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1) = 0 := by
  simpa using renormalizedTransport_affine_weakPartial_eq 0 v₀ i j hφ

/-- Explicit divergence $\mathrm{div}_x(A x + v_0) = \mathrm{tr}(A) = \sum_i A(e_i)_i$. -/
lemma renormalizedTransport_spatialDiv_affine {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportSpatialDiv (fun _ _ ↦ A) t x =
      ∑ i : Fin d, A (EuclideanSpace.single i 1) i := rfl

/-- Every affine field $b(t, x) = A x + v_0$ satisfies `DiPernaLionsIsSobolevField T p` with
constant Jacobian $Db = A$ for all $T \in \mathbb{R}$ and $p \in [0, \infty]$. -/
theorem renormalizedTransport_isSobolevField_affine {d : ℕ} {T : ℝ} (p : ℝ≥0∞)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    DiPernaLionsIsSobolevField T p (fun _ x ↦ A x + v₀) (fun _ _ ↦ A) := by
  have hb_cont : Continuous (Function.uncurry fun (_ : ℝ) x ↦ A x + v₀) :=
    (A.continuous.comp continuous_snd).add continuous_const
  have hfin : (volume.restrict (Set.Ioo 0 T)) Set.univ < ⊤ := by simp
  refine ⟨hb_cont.measurable, measurable_const, hb_cont.locallyIntegrable.locallyIntegrableOn _,
    continuous_const.locallyIntegrable.locallyIntegrableOn _, fun K hK ↦ ?_,
    fun i j _ hφ ↦ renormalizedTransport_affine_weakPartial_eq A v₀ i j hφ⟩
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn (A.continuous.add continuous_const).continuousOn
  have hmem : MemLp (fun x ↦ A x + v₀) ⊤ (volume.restrict K) :=
    memLp_top_of_bound (A.continuous.add continuous_const).aestronglyMeasurable C
      ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hC x hx)
  refine ⟨?_, ?_⟩
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top (hmem.mono_exponent le_top).eLpNorm_lt_top hfin
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top (memLp_const A (μ := volume.restrict K) (p := p)).eLpNorm_lt_top hfin

/-- Every affine field $b(t, x) = A x + v_0$ satisfies `DiPernaLionsHasLinearGrowthDiv T`. -/
theorem renormalizedTransport_hasLinearGrowthDiv_affine {d : ℕ} {T : ℝ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    DiPernaLionsHasLinearGrowthDiv T (fun _ x ↦ A x + v₀) (fun _ _ ↦ A) := by
  have hfin : (volume.restrict (Set.Ioo 0 T)) Set.univ < ⊤ := by simp
  refine ⟨⟨fun _ _ ↦ 0, fun _ x ↦ ‖A x + v₀‖ / (1 + ‖x‖), measurable_const,
    (((A.continuous.comp continuous_snd).add continuous_const).norm.div
      (continuous_const.add continuous_snd.norm)
      fun q ↦ (by positivity : 0 < 1 + ‖q.2‖).ne').measurable,
    integrableOn_zero, ?_, Filter.Eventually.of_forall fun _ ↦ by simp⟩, ?_⟩
  · have hmem : MemLp (fun x ↦ ‖A x + v₀‖ / (1 + ‖x‖)) ⊤ volume :=
      memLp_top_of_bound (((A.continuous.add continuous_const).norm).div
        (continuous_const.add continuous_norm)
        fun x ↦ (by positivity : 0 < 1 + ‖x‖).ne').aestronglyMeasurable (‖A‖ + ‖v₀‖)
        (Filter.Eventually.of_forall fun x ↦ by
          have hpos : 0 < 1 + ‖x‖ := by positivity
          rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hpos.le), div_le_iff₀ hpos]
          calc ‖A x + v₀‖ ≤ ‖A x‖ + ‖v₀‖ := norm_add_le _ _
            _ ≤ ‖A‖ * ‖x‖ + ‖v₀‖ := by gcongr; exact A.le_opNorm x
            _ ≤ (‖A‖ + ‖v₀‖) * (1 + ‖x‖) := by
              nlinarith [norm_nonneg A, norm_nonneg v₀, norm_nonneg x])
    rw [lintegral_const]; exact ENNReal.mul_lt_top hmem.eLpNorm_lt_top hfin
  · change (∫⁻ _ in Set.Ioo 0 T, eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, A (EuclideanSpace.single i 1) i) ⊤ volume) < ⊤
    rw [lintegral_const]; exact ENNReal.mul_lt_top (memLp_top_const _).eLpNorm_lt_top hfin

/-- The scaled radial field $b(t, x) = c \cdot x$ has divergence
$\mathrm{div}_x(c \cdot \mathrm{id}) = c d$. -/
lemma renormalizedTransport_spatialDiv_smul_id {d : ℕ} (c t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportSpatialDiv
      (fun _ _ ↦ c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) t x = c * (d : ℝ) := by
  simp [renormalizedTransportSpatialDiv_apply, mul_comm]

/-- The identity field $b(t, x) = x$ with $Db = \mathrm{id}$ has
$\mathrm{div}_x(\mathrm{id}) = d$. -/
lemma renormalizedTransport_spatialDiv_id {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportSpatialDiv
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) t x = (d : ℝ) := by
  simp [renormalizedTransportSpatialDiv_apply]

/-- The negative divergence part of $b(t, x) = x$ vanishes identically. -/
lemma renormalizedTransport_divNeg_id {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportDivNeg
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) t x = 0 := by
  rw [renormalizedTransportDivNeg_apply, renormalizedTransport_spatialDiv_id]
  exact max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg d))

/-- The spatial $L^\infty$ norm of $[\mathrm{div}_x(\mathrm{id})]_-$ vanishes identically. -/
lemma renormalizedTransport_divNegNorm_id {d : ℕ} (t : ℝ) :
    renormalizedTransportDivNegNorm
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) t = 0 := by
  rw [renormalizedTransportDivNegNorm_apply,
    show renormalizedTransportDivNeg (fun _ _ ↦ ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin d))) t = 0 from funext (renormalizedTransport_divNeg_id t)]
  simp

/-- The compressive radial field $b(t, x) = -x$ has $[\mathrm{div}_x(-\mathrm{id})]_- = d$. -/
lemma renormalizedTransport_divNeg_neg_id {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportDivNeg
      (fun _ _ ↦ -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) t x = (d : ℝ) := by
  rw [renormalizedTransportDivNeg_apply,
    show -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) =
      (-1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) by ext; simp,
    renormalizedTransport_spatialDiv_smul_id]; simp

/-- The identity field $b(t, x) = x$ satisfies `DiPernaLionsIsSobolevField` with
$Db = \mathrm{id}$. -/
theorem renormalizedTransport_isSobolevField_id {d : ℕ} {T : ℝ} (p : ℝ≥0∞) :
    DiPernaLionsIsSobolevField T p (fun _ x ↦ x)
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
  simpa using renormalizedTransport_isSobolevField_affine (T := T) p
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0

/-- The identity field $b(t, x) = x$ with $Db = \mathrm{id}$ satisfies
`DiPernaLionsHasLinearGrowthDiv`. -/
theorem renormalizedTransport_hasLinearGrowthDiv_id {d : ℕ} {T : ℝ} :
    DiPernaLionsHasLinearGrowthDiv T (fun _ x ↦ x)
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
  simpa using renormalizedTransport_hasLinearGrowthDiv_affine (T := T)
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0

end AffineVelocityFields

/-! ### Section 2: Traveling Gaussian Solutions and Renormalized Balance Witnesses -/

section TravelingGaussianWitnesses

/-- The uncurried traveling Gaussian profile is $C^1$ on $\mathbb{R} \times \mathbb{R}^d$. -/
lemma renormalizedTransport_contDiff_travelingGaussian {d : ℕ} (v₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1 (Function.uncurry (renormalizedTransportTravelingGaussian v₀)) :=
  Real.contDiff_exp.comp ((((contDiff_norm_sq ℝ).comp (contDiff_snd.sub
    (contDiff_fst.smul contDiff_const))).neg).div_const 2)

private lemma renormalizedTransportContIntegrand_zero_id {d : ℕ}
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    renormalizedTransportContIntegrand b 0 id u φ = renormalizedTransportWeakIntegrand b u φ := by
  ext q; simp [renormalizedTransportContIntegrand_apply, renormalizedTransportWeakIntegrand_apply]

/-- Unconditional weak continuity-equation witness: for any constant velocity $v_0$, the traveling
Gaussian satisfies $\partial_t u + \mathrm{div}_x(v_0 u) = 0$ on $(0, T) \times \mathbb{R}^d$. -/
theorem renormalizedTransport_satisfiesWeakTransport_travelingGaussian {d : ℕ} (T : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    DiPernaLionsSatisfiesWeakTransport T (fun _ _ ↦ v₀)
      (renormalizedTransportTravelingGaussian v₀) := by
  have hu_cont : Continuous (Function.uncurry (renormalizedTransportTravelingGaussian v₀)) :=
    (renormalizedTransport_contDiff_travelingGaussian v₀).continuous
  have hren := renormalizedTransport_satisfiesRenormContinuity_travelingGaussian T v₀
    (β := id) contDiff_id
  refine ⟨hu_cont.locallyIntegrable.locallyIntegrableOn _,
    (hu_cont.smul continuous_const).locallyIntegrable.locallyIntegrableOn _, fun φ hφ ↦ ?_⟩
  have h1 := hren φ hφ
  have h0 : (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin d)) ↦
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) = 0 := rfl
  rwa [h0, renormalizedTransportContIntegrand_zero_id] at h1

/-- The stationary unit Gaussian at $t = 0$ belongs to $L^{p'}(\mathbb{R}^d)$ for all $p' > 0$. -/
lemma memLp_travelingGaussian_zero {d : ℕ} {p' : ℝ≥0∞} (hp' : 0 < p') :
    MemLp (renormalizedTransportTravelingGaussian (0 : EuclideanSpace ℝ (Fin d)) 0)
      p' volume := by
  have hmeas : AEStronglyMeasurable
      (renormalizedTransportTravelingGaussian (0 : EuclideanSpace ℝ (Fin d)) 0) volume :=
    ((renormalizedTransport_contDiff_travelingGaussian 0).continuous.comp
      ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)).prodMk
        continuous_id')).aestronglyMeasurable
  rcases eq_or_ne p' ⊤ with rfl | htop
  · refine memLp_top_of_bound hmeas 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [renormalizedTransportTravelingGaussian_apply, zero_smul, sub_zero,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
  · have hq : 0 < p'.toReal := ENNReal.toReal_pos hp'.ne' htop
    have hint := integrable_exp_neg_mul_norm_sq (d := d) (c := p'.toReal / 2) (by positivity)
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'.ne' htop hmeas]
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖renormalizedTransportTravelingGaussian 0 0 x‖ₑ ^ p'.toReal) = fun x ↦
        ‖Real.exp (-(p'.toReal / 2) * ‖x‖ ^ 2)‖ₑ := funext fun x ↦ by
      simp only [renormalizedTransportTravelingGaussian_apply, zero_smul, sub_zero]
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, Real.eNorm_eq_ofReal (Real.exp_pos _).le,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
    simp_rw [heq]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hint.2.ne

/-- At every time $t$, the traveling Gaussian belongs to $L^{p'}(\mathbb{R}^d)$ for $p' > 0$. -/
lemma memLp_travelingGaussian {d : ℕ} {p' : ℝ≥0∞} (hp' : 0 < p')
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    MemLp (renormalizedTransportTravelingGaussian v₀ t) p' volume := by
  have hcomp : renormalizedTransportTravelingGaussian v₀ t =
      renormalizedTransportTravelingGaussian 0 0 ∘ fun x ↦ x - t • v₀ :=
    funext fun x ↦ by simp [renormalizedTransportTravelingGaussian_apply]
  exact hcomp.symm ▸ (memLp_travelingGaussian_zero (d := d) hp').comp_measurePreserving
    (measurePreserving_sub_right volume (t • v₀))

private lemma tendsto_eLpNorm_travelingGaussian {d : ℕ} (T : ℝ) (q : ℝ≥0∞)
    (v₀ : EuclideanSpace ℝ (Fin d)) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    Filter.Tendsto (fun t ↦ eLpNorm (renormalizedTransportTravelingGaussian v₀ t -
        renormalizedTransportTravelingGaussian v₀ t₀) q (volume.restrict K))
      (nhdsWithin t₀ (Set.Icc 0 T)) (nhds 0) := by
  have hu_cont := (renormalizedTransport_contDiff_travelingGaussian v₀).continuous
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  have hK_fin : (volume.restrict K) Set.univ < ⊤ := by
    simpa [Measure.restrict_apply_univ] using hK.measure_lt_top
  set ε' : ℝ≥0∞ := min ε 1
  set C : ℝ≥0∞ := (volume.restrict K) Set.univ ^ q.toReal⁻¹
  have hC_ne : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_fin.ne
  have hdiv_top : ε' / (C + 1) ≠ ⊤ :=
    (ENNReal.div_lt_top ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne (by simp)).ne
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hu_cont.continuousOn) _
    (ENNReal.toReal_pos (ENNReal.div_pos (lt_min hε zero_lt_one).ne' (by simp [hC_ne])).ne'
      hdiv_top)
  refine eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun t ht ht_cc ↦ ?_⟩)
  calc eLpNorm (renormalizedTransportTravelingGaussian v₀ t -
        renormalizedTransportTravelingGaussian v₀ t₀) q (volume.restrict K)
      ≤ C * ENNReal.ofReal (ε' / (C + 1)).toReal := eLpNorm_le_of_ae_bound
        (((hu_cont.comp (continuous_const.prodMk continuous_id')).sub
          (hu_cont.comp (continuous_const.prodMk continuous_id'))).aestronglyMeasurable)
        ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦
          (hdist (t, x) ⟨ht_cc, hx⟩ (t₀, x) ⟨ht₀, hx⟩
            (by simpa [Prod.dist_eq] using ht)).le)
    _ ≤ (C + 1) * (ε' / (C + 1)) := by
      rw [ENNReal.ofReal_toReal hdiv_top]; gcongr; exact le_self_add
    _ ≤ ε := (ENNReal.mul_div_cancel' (by simp) (by simp [hC_ne])).trans_le (min_le_left ε 1)

/-- Time-continuous weak continuity-equation witness: for $p' > 0$ and constant velocity $v_0$,
the traveling Gaussian satisfies `DiPernaLionsIsContWeakTransportSolution`. -/
theorem renormalizedTransport_isContWeakTransportSolution_travelingGaussian {d : ℕ} (T : ℝ)
    {p' : ℝ≥0∞} (hp' : 0 < p') (v₀ : EuclideanSpace ℝ (Fin d)) :
    DiPernaLionsIsContWeakTransportSolution T p' (fun _ _ ↦ v₀)
      (renormalizedTransportTravelingGaussian v₀) := by
  have hu_cont := (renormalizedTransport_contDiff_travelingGaussian v₀).continuous
  have hcomp : ∀ t : ℝ, renormalizedTransportTravelingGaussian v₀ t =
      renormalizedTransportTravelingGaussian 0 0 ∘ fun x ↦ x - t • v₀ := fun t ↦
    funext fun x ↦ by simp [renormalizedTransportTravelingGaussian_apply]
  refine ⟨hu_cont.measurable,
    renormalizedTransport_satisfiesWeakTransport_travelingGaussian T v₀,
    fun t _ ↦ memLp_travelingGaussian hp' v₀ t,
    ⟨(eLpNorm (renormalizedTransportTravelingGaussian 0 0) p' volume).toReal,
      ENNReal.toReal_nonneg, fun t _ ↦ by
        rw [hcomp t, eLpNorm_comp_measurePreserving
          (memLp_travelingGaussian_zero (d := d) hp').aestronglyMeasurable
          (measurePreserving_sub_right volume (t • v₀)),
          ENNReal.ofReal_toReal (memLp_travelingGaussian_zero (d := d) hp').eLpNorm_ne_top]⟩,
    fun _ hK _ ht₀ ↦ tendsto_eLpNorm_travelingGaussian T p' v₀ hK ht₀⟩

/-- Locally time-continuous weak solution witness: for every $p' > 0$ (including $p' = \infty$),
the traveling Gaussian satisfies `DiPernaLionsIsLocContWeakSolution`. -/
theorem renormalizedTransport_isLocContWeakSolution_travelingGaussian {d : ℕ} (T : ℝ)
    {p' : ℝ≥0∞} (hp' : 0 < p') (v₀ : EuclideanSpace ℝ (Fin d)) :
    DiPernaLionsIsLocContWeakSolution T p' (fun _ _ ↦ v₀)
      (renormalizedTransportTravelingGaussian v₀) := by
  have hsol := renormalizedTransport_isContWeakTransportSolution_travelingGaussian T hp' v₀
  exact ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1,
    fun q _ _ _ _ hK _ ht₀ ↦ tendsto_eLpNorm_travelingGaussian T q v₀ hK ht₀⟩

/-- Integrated renormalized balance witness: for finite $p' > 0$ and constant velocity $v_0$
($Db = 0$), the traveling Gaussian satisfies `DiPernaLionsSatisfiesRenormBalance`. -/
theorem renormalizedTransport_satisfiesRenormBalance_travelingGaussian {d : ℕ} (T : ℝ)
    {p' : ℝ≥0∞} (hp' : 0 < p') (hptop : p' ≠ ⊤) (v₀ : EuclideanSpace ℝ (Fin d)) :
    DiPernaLionsSatisfiesRenormBalance T p' (fun _ _ ↦ 0)
      (renormalizedTransportTravelingGaussian v₀) := by
  intro β hβ _ t₁ t₂ _ _ _
  obtain ⟨C, _, hC⟩ := hβ.2 hptop
  have hint : ∀ t : ℝ, Integrable
      (fun x ↦ β (renormalizedTransportTravelingGaussian v₀ t x)) volume := fun t ↦ by
    have hmem := memLp_travelingGaussian (d := d) hp' v₀ t
    refine ((hmem.integrable_norm_rpow hp'.ne' hptop).const_mul C).mono'
      (hβ.1.continuous.comp_aestronglyMeasurable hmem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact (hC _).1)
  have hdiv0 : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      renormalizedTransportSpatialDiv (d := d) (fun _ _ ↦ 0) q.1 q.2 *
        renormalizedTransportDefect β
          (renormalizedTransportTravelingGaussian v₀ q.1 q.2)) = 0 := by ext q; simp
  have hshift : ∀ t : ℝ, (∫ x, β (renormalizedTransportTravelingGaussian v₀ t x)) =
      ∫ x, β (renormalizedTransportTravelingGaussian (0 : EuclideanSpace ℝ (Fin d)) 0 x) :=
    fun t ↦ by
      have heq : (fun x ↦ β (renormalizedTransportTravelingGaussian v₀ t x)) =
          fun x ↦ β (renormalizedTransportTravelingGaussian
            (0 : EuclideanSpace ℝ (Fin d)) 0 (x - t • v₀)) :=
        funext fun x ↦ by simp [renormalizedTransportTravelingGaussian_apply]
      rw [heq, integral_sub_right_eq_self
        (f := fun x ↦ β (renormalizedTransportTravelingGaussian
          (0 : EuclideanSpace ℝ (Fin d)) 0 x)) (t • v₀)]
  refine ⟨hint t₁, hint t₂, hdiv0 ▸ integrableOn_zero, ?_⟩
  rw [hshift t₂, hshift t₁, sub_self, hdiv0]; simp

/-- Non-stationary witness for `DiPernaLionsIsContWeakTransportSolution` in dimension $d \ge 1$. -/
theorem exists_diPernaLionsIsContWeakTransportSolution {d : ℕ} [NeZero d]
    {T : ℝ} {p' : ℝ≥0∞} (hp' : 0 < p') :
    ∃ (v₀ : {v : EuclideanSpace ℝ (Fin d) // v ≠ 0})
      (u : {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ // u 1 0 ≠ u 0 0}),
      DiPernaLionsIsContWeakTransportSolution T p' (fun _ _ ↦ v₀.1) u.1 :=
  ⟨⟨EuclideanSpace.single 0 1, fun h ↦ by simpa using congr_arg (· 0) h⟩,
    ⟨renormalizedTransportTravelingGaussian (EuclideanSpace.single 0 1), by
      simp [renormalizedTransportTravelingGaussian_apply]⟩,
    renormalizedTransport_isContWeakTransportSolution_travelingGaussian T hp' _⟩

/-- Non-stationary witness for `DiPernaLionsIsLocContWeakSolution` in dimension $d \ge 1$. -/
theorem exists_diPernaLionsIsLocContWeakSolution {d : ℕ} [NeZero d]
    {T : ℝ} {p' : ℝ≥0∞} (hp' : 0 < p') :
    ∃ (v₀ : {v : EuclideanSpace ℝ (Fin d) // v ≠ 0})
      (u : {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ // u 1 0 ≠ u 0 0}),
      DiPernaLionsIsLocContWeakSolution T p' (fun _ _ ↦ v₀.1) u.1 :=
  ⟨⟨EuclideanSpace.single 0 1, fun h ↦ by simpa using congr_arg (· 0) h⟩,
    ⟨renormalizedTransportTravelingGaussian (EuclideanSpace.single 0 1), by
      simp [renormalizedTransportTravelingGaussian_apply]⟩,
    renormalizedTransport_isLocContWeakSolution_travelingGaussian T hp' _⟩

/-- Non-stationary witness for `DiPernaLionsSatisfiesRenormBalance` in dimension $d \ge 1$. -/
theorem exists_diPernaLionsSatisfiesRenormBalance {d : ℕ} [NeZero d]
    {T : ℝ} {p' : ℝ≥0∞} (hp' : 0 < p') (hptop : p' ≠ ⊤) :
    ∃ u : {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ // u 1 0 ≠ u 0 0},
      DiPernaLionsSatisfiesRenormBalance T p' (fun _ _ ↦ 0) u.1 :=
  ⟨⟨renormalizedTransportTravelingGaussian (EuclideanSpace.single 0 1), by
      simp [renormalizedTransportTravelingGaussian_apply]⟩,
    renormalizedTransport_satisfiesRenormBalance_travelingGaussian T hp' hptop _⟩

end TravelingGaussianWitnesses

/-! ### Section 3: Smooth Unit Bump Test Function and Non-Tautology Negative Witnesses -/

section NonTautologyWitnesses

attribute [local instance] instAddHaarSpacetime

/-- Parameters of the smooth unit bump centered at $(1 / 2, 0)$ with radii $(1 / 4, 3 / 8)$. -/
noncomputable def transportUnitBumpParams (d : ℕ) :
    ContDiffBump ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) :=
  ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩

/-- Smooth compactly supported unit bump test function inside $(0, 1) \times \mathbb{R}^d$. -/
noncomputable def transportUnitBump (d : ℕ) : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
  transportUnitBumpParams d

/-- Pointwise evaluation of `transportUnitBump`. -/
@[simp]
lemma transportUnitBump_apply (d : ℕ) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    transportUnitBump d q = transportUnitBumpParams d q := rfl

/-- `transportUnitBump` has compact support on $\mathbb{R} \times \mathbb{R}^d$. -/
@[simp]
lemma hasCompactSupport_transportUnitBump (d : ℕ) : HasCompactSupport (transportUnitBump d) :=
  (transportUnitBumpParams d).hasCompactSupport

/-- `transportUnitBump` is a smooth compactly supported test function on
$(0, 1) \times \mathbb{R}^d$. -/
lemma isSmoothCompactTestOn_transportUnitBump (d : ℕ) :
    IsSmoothCompactTestOn (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) (transportUnitBump d) := by
  refine ⟨(transportUnitBumpParams d).contDiff, hasCompactSupport_transportUnitBump d, ?_⟩
  rw [show tsupport (transportUnitBump d) = tsupport (transportUnitBumpParams d) from rfl,
    (transportUnitBumpParams d).tsupport_eq]
  intro q hq
  have hdist : |q.1 - 1 / 2| ≤ 3 / 8 :=
    (Real.dist_eq q.1 (1 / 2)).symm.le.trans ((le_max_left _ _).trans (Metric.mem_closedBall.mp hq))
  exact ⟨⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩, trivial⟩

/-- The integral of `transportUnitBump` over $(0, 1) \times \mathbb{R}^d$ is strictly positive. -/
lemma integral_transportUnitBump_pos (d : ℕ) :
    0 < ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ, transportUnitBump d q := by
  have hφ := isSmoothCompactTestOn_transportUnitBump d
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
    by_contra hne; exact hq (hφ.tsupport_subset (subset_tsupport _ hne))]
  have h1 : transportUnitBump d (1 / 2, 0) = 1 :=
    (transportUnitBumpParams d).one_of_mem_closedBall
      (Metric.mem_closedBall_self (transportUnitBumpParams d).rIn_pos.le)
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (1 / 2, 0)) hφ.contDiff.continuous
    (hφ.contDiff.continuous.integrable_of_hasCompactSupport hφ.hasCompactSupport)
    (fun q ↦ (transportUnitBumpParams d).nonneg' q) (by linarith)

/-- The identity field $b(t, x) = x$ paired with $Db = 0$ fails `DiPernaLionsIsSobolevField`. -/
theorem not_diPernaLionsIsSobolevField_id_zero {d : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) :
    ¬ DiPernaLionsIsSobolevField 1 p (fun _ (x : EuclideanSpace ℝ (Fin d)) ↦ x) 0 := by
  intro h
  have hφ := isSmoothCompactTestOn_transportUnitBump d
  let i₀ : Fin d := ⟨0, hd⟩
  have h1 := h.2.2.2.2.2 i₀ i₀ (transportUnitBump d) hφ
  have h2 := renormalizedTransport_affine_weakPartial_eq
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 i₀ i₀ hφ
  simp only [ContinuousLinearMap.id_apply, add_zero, PiLp.single_apply, ↓reduceIte, one_mul,
    zero_apply, Pi.zero_apply, PiLp.zero_apply, zero_mul, integral_zero, neg_zero] at h1 h2
  linarith [integral_transportUnitBump_pos d]

/-- Non-tautology witness for `DiPernaLionsIsSobolevField`. -/
theorem exists_not_diPernaLionsIsSobolevField :
    ∃ (b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Db : ℝ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      ¬ DiPernaLionsIsSobolevField 1 1 b Db :=
  ⟨fun _ x ↦ x, 0, not_diPernaLionsIsSobolevField_id_zero (by omega) 1⟩

/-- Unbounded divergence counterexample: $Db(t, x) = \lVert x \rVert \mathrm{id}$ has
$\mathrm{div}_x b = d \lVert x \rVert \notin L^\infty$, violating
`DiPernaLionsHasLinearGrowthDiv`. -/
theorem not_diPernaLionsHasLinearGrowthDiv_unbounded_div {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} (hT : 0 < T) (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ¬ DiPernaLionsHasLinearGrowthDiv T b
      (fun _ x ↦ ‖x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
  let Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun _ x ↦ ‖x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  intro h
  have htop : ∀ t : ℝ, eLpNorm (renormalizedTransportSpatialDiv Db t) ⊤ volume = ⊤ := by
    intro t; by_contra hne
    set M := eLpNorm (renormalizedTransportSpatialDiv Db t) ⊤ volume
    set R : ℝ := M.toReal + 1
    let c : EuclideanSpace ℝ (Fin d) := R • EuclideanSpace.single ⟨0, hd⟩ 1
    have hdiv_eq : renormalizedTransportSpatialDiv Db t = fun x ↦ (d : ℝ) * ‖x‖ :=
      funext fun x ↦ by simp [Db, renormalizedTransportSpatialDiv_apply, mul_comm]
    have hmeas : AEStronglyMeasurable (renormalizedTransportSpatialDiv Db t) volume :=
      hdiv_eq ▸ (continuous_const.mul continuous_norm).aestronglyMeasurable
    have hnull : volume {x | ¬ ‖renormalizedTransportSpatialDiv Db t x‖ₑ ≤ M} = 0 := by
      rw [show M = eLpNormEssSup (renormalizedTransportSpatialDiv Db t) volume from
        eLpNorm_exponent_top hmeas]
      exact ae_iff.mp (eNorm_ae_le_eLpNormEssSup _ _)
    have hsub : Metric.ball c (1 / 2) ⊆
        {x | ¬ ‖renormalizedTransportSpatialDiv Db t x‖ₑ ≤ M} := fun x hx ↦ by
      have hx_norm : R - 1 / 2 < ‖x‖ := by
        have hd' : ‖x - c‖ < 1 / 2 := by simpa [dist_eq_norm] using hx
        have hc : ‖c‖ = R := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R),
            PiLp.norm_single, norm_one, mul_one]
        linarith [norm_sub_norm_le c x, norm_sub_rev x c]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hx_gt : M.toReal < (d : ℝ) * ‖x‖ := by
        have h1 : M.toReal + 1 / 2 < ‖x‖ := by dsimp [R] at hx_norm; linarith
        nlinarith [ENNReal.toReal_nonneg (a := M)]
      have hx_pos : 0 < (d : ℝ) * ‖x‖ := lt_of_le_of_lt ENNReal.toReal_nonneg hx_gt
      change ¬ ‖renormalizedTransportSpatialDiv Db t x‖ₑ ≤ M
      rw [congr_fun hdiv_eq x, Real.eNorm_eq_ofReal hx_pos.le, not_le,
        ← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr hx_gt
    exact (Metric.measure_ball_pos volume c (by norm_num)).ne' (measure_mono_null hsub hnull)
  have hlt : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (renormalizedTransportSpatialDiv Db t) ⊤ volume < ⊤ := h.2
  simp_rw [htop] at hlt
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by linarith)).ne'] at hlt
  exact lt_irrefl ⊤ hlt

/-- Non-tautology witness for `DiPernaLionsHasLinearGrowthDiv`. -/
theorem exists_not_diPernaLionsHasLinearGrowthDiv :
    ∃ (b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Db : ℝ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      ¬ DiPernaLionsHasLinearGrowthDiv 1 b Db :=
  ⟨0, fun _ x ↦ ‖x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)),
    not_diPernaLionsHasLinearGrowthDiv_unbounded_div (by omega) zero_lt_one 0⟩

/-- Superlinear velocity counterexample: $b(t, x) = \lVert x \rVert^2 x$ ($d \ge 1$, $T > 0$)
violates the linear-growth decomposition in `DiPernaLionsHasLinearGrowthDiv` for every $Db$. -/
theorem not_diPernaLionsHasLinearGrowthDiv_superlinear {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    (Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    ¬ DiPernaLionsHasLinearGrowthDiv T (fun _ x ↦ ‖x‖ ^ 2 • x) Db := by
  intro h
  obtain ⟨b₁, b₂, hb₁_meas, hb₂_meas, hb₁_int, hb₂_lt, hae⟩ := h.1
  rw [IntegrableOn, volume_restrict_prod_univ_eq] at hb₁_int
  have hae_t : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ x ∂volume,
      ‖‖x‖ ^ 2 • x‖ / (1 + ‖x‖) = b₁ t x + b₂ t x := by
    rw [volume_restrict_prod_univ_eq] at hae
    have hml : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖‖q.2‖ ^ 2 • q.2‖ / (1 + ‖q.2‖)) := by fun_prop
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hml (hb₁_meas.add hb₂_meas))).mp hae
  have hex : ∃ t : ℝ, Integrable (b₁ t) volume ∧
      (∀ᵐ x ∂volume, ‖‖x‖ ^ 2 • x‖ / (1 + ‖x‖) = b₁ t x + b₂ t x) ∧
      eLpNorm (b₂ t) ⊤ volume ≠ ⊤ := by
    by_contra hno; push Not at hno
    have htop_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), eLpNorm (b₂ t) ⊤ volume = ⊤ :=
      (hb₁_int.prod_right_ae.and hae_t).mono fun t ⟨h1, h2⟩ ↦ hno t h1 h2
    rw [lintegral_congr_ae htop_ae, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioo, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by linarith)).ne'] at hb₂_lt
    exact lt_irrefl ⊤ hb₂_lt
  obtain ⟨t, ht_int, ht_ae, ht_top⟩ := hex
  set M : ℝ := (eLpNorm (b₂ t) ⊤ volume).toReal
  have hb₂_m : AEStronglyMeasurable (b₂ t) volume :=
    (hb₂_meas.comp measurable_prodMk_left).aestronglyMeasurable
  have hb₂_ae : ∀ᵐ x ∂volume, |b₂ t x| ≤ M :=
    (eNorm_ae_le_eLpNormEssSup (b₂ t) volume).mono fun x hx ↦ by
      rw [← eLpNorm_exponent_top hb₂_m] at hx
      simpa [M, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono ht_top hx
  set R : ℝ := max (2 * (M + 1)) 1
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | R ≤ ‖x‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hS_le : ∀ᵐ x ∂volume.restrict S, (1 : ℝ≥0∞) ≤ ‖b₁ t x‖ₑ := by
    filter_upwards [ae_restrict_of_ae (ht_ae.and hb₂_ae), ae_restrict_mem hS_meas]
      with x ⟨heq, hb2⟩ hx
    have hR1 : 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
    have hRM : 2 * (M + 1) ≤ ‖x‖ := (le_max_left _ _).trans hx
    have hnorm : ‖‖x‖ ^ 2 • x‖ = ‖x‖ ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]; ring
    have hlb : M + 1 ≤ ‖‖x‖ ^ 2 • x‖ / (1 + ‖x‖) := by
      rw [hnorm, le_div_iff₀ (by positivity : 0 < 1 + ‖x‖)]
      nlinarith [sq_nonneg (‖x‖ - 1)]
    have hb1_ge : 1 ≤ ‖b₁ t x‖ := by
      rw [Real.norm_eq_abs]; linarith [(abs_le.mp hb2).2, le_abs_self (b₁ t x)]
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hb1_ge
  have hS_fin : volume S < ⊤ :=
    calc volume S = ∫⁻ _ in S, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ x in S, ‖b₁ t x‖ₑ := lintegral_mono_ae hS_le
      _ ≤ ∫⁻ x, ‖b₁ t x‖ₑ := setLIntegral_le_lintegral S _
      _ < ⊤ := ht_int.2
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h0 ↦ by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h0⟩⟩
  have huniv_lt : (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ < ⊤ :=
    (measure_mono (fun x _ ↦ by
      by_cases hx : ‖x‖ ≤ R
      · exact Or.inl (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
      · exact Or.inr (le_of_not_ge hx) :
      (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall 0 R ∪ S)).trans_lt
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
        ⟨(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top, hS_fin⟩))
  exact huniv_lt.ne (measure_univ_of_isAddLeftInvariant volume)

/-- Sharpness witness for $C^1$ regularity: $s \mapsto \lvert s \rvert$ fails
`DiPernaLionsIsTransportRenormalizer` at every exponent $p' \in [0, \infty]$. -/
theorem not_diPernaLionsIsTransportRenormalizer_abs (p' : ℝ≥0∞) :
    ¬ DiPernaLionsIsTransportRenormalizer p' (fun s : ℝ ↦ |s|) :=
  fun h ↦ not_differentiableAt_abs_zero (h.1.differentiable one_ne_zero 0)

/-- The profile $(t, x) \mapsto t$ fails zero-drift renormalized continuity on
$(0, 1) \times \mathbb{R}^2$. -/
theorem not_diPernaLionsSatisfiesRenormContinuity_fst :
    ¬ DiPernaLionsSatisfiesRenormContinuity 1 0 0 id
      (fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦ t) := by
  intro h
  have hφ := isSmoothCompactTestOn_transportUnitBump 2
  let g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))
  have h2 := renormalizedTransport_setIntegral_fderiv_mul_eq_zero (g := g) contDiff_fst hφ (1, 0)
  have heq : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun p ↦ g p * transportUnitBump 2 p) q (1, 0) =
        transportUnitBump 2 q +
          renormalizedTransportContIntegrand 0 0 id (fun t _ ↦ t) (transportUnitBump 2) q := by
    intro q
    have hmul := renormalizedTransport_fderiv_mul_eq (g := g)
      contDiff_fst (hφ.contDiff.of_le (by simp)) q (1, 0)
    have hdg : fderiv ℝ g q (1, 0) = 1 := by
      rw [(ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.fderiv]; rfl
    rw [hdg, mul_one,
      renormalizedTransport_fderiv_spacetime_eq (hφ.contDiff.of_le (by simp)) q 1 0,
      one_mul, map_zero, add_zero, show g q = q.1 from rfl] at hmul
    simp only [renormalizedTransportContIntegrand_apply, id_eq, Pi.zero_apply, smul_zero, map_zero,
      add_zero, renormalizedTransportSpatialDiv_apply, zero_apply, PiLp.zero_apply,
      Finset.sum_const_zero, zero_mul, sub_zero]; linarith
  have hi_bump : IntegrableOn (transportUnitBump 2) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) volume :=
    (hφ.contDiff.continuous.integrable_of_hasCompactSupport hφ.hasCompactSupport).integrableOn
  simp_rw [heq] at h2
  rw [integral_add hi_bump (h (transportUnitBump 2) hφ).1, (h (transportUnitBump 2) hφ).2,
    add_zero] at h2
  linarith [integral_transportUnitBump_pos 2]

/-- Non-tautology witness for `DiPernaLionsSatisfiesRenormContinuity`. -/
theorem exists_not_diPernaLionsSatisfiesRenormContinuity :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ¬ DiPernaLionsSatisfiesRenormContinuity 1 0 0 id u :=
  ⟨fun t _ ↦ t, not_diPernaLionsSatisfiesRenormContinuity_fst⟩

/-- The profile $(t, x) \mapsto t$ fails zero-drift weak continuity on
$(0, 1) \times \mathbb{R}^2$. -/
theorem not_diPernaLionsSatisfiesWeakTransport_fst :
    ¬ DiPernaLionsSatisfiesWeakTransport 1 0 (fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦ t) :=
  fun h ↦ not_diPernaLionsSatisfiesRenormContinuity_fst fun φ hφ ↦ by
    rw [renormalizedTransportContIntegrand_zero_id]; exact h.2.2 φ hφ

/-- Non-tautology witness for `DiPernaLionsSatisfiesWeakTransport`. -/
theorem exists_not_diPernaLionsSatisfiesWeakTransport :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ, ¬ DiPernaLionsSatisfiesWeakTransport 1 0 u :=
  ⟨fun t _ ↦ t, not_diPernaLionsSatisfiesWeakTransport_fst⟩

/-- Non-tautology witness for `DiPernaLionsIsContWeakTransportSolution`. -/
theorem exists_not_diPernaLionsIsContWeakTransportSolution :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ¬ DiPernaLionsIsContWeakTransportSolution 1 1 0 u :=
  ⟨fun t _ ↦ t, fun h ↦ not_diPernaLionsSatisfiesWeakTransport_fst h.2.1⟩

/-- Non-tautology witness for `DiPernaLionsIsLocContWeakSolution`. -/
theorem exists_not_diPernaLionsIsLocContWeakSolution :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ¬ DiPernaLionsIsLocContWeakSolution 1 1 0 u :=
  ⟨fun t _ ↦ t, fun h ↦ not_diPernaLionsSatisfiesWeakTransport_fst h.2.1⟩

/-- The stationary unit Gaussian fails `DiPernaLionsSatisfiesRenormBalance` at $p' = 2$ when paired
with $Db = \mathrm{id}$ ($d \ge 1$, $T > 0$). -/
theorem not_diPernaLionsSatisfiesRenormBalance_stationaryGaussian_id {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} (hT : 0 < T) :
    ¬ DiPernaLionsSatisfiesRenormBalance T 2
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
      (renormalizedTransportTravelingGaussian (0 : EuclideanSpace ℝ (Fin d))) := by
  intro hbal
  let β : ℝ → ℝ := fun s ↦ s ^ 2
  let u₀ := renormalizedTransportTravelingGaussian (0 : EuclideanSpace ℝ (Fin d))
  have hderiv : ∀ s : ℝ, deriv β s = 2 * s := fun s ↦ by simp [β]
  have hβ : DiPernaLionsIsTransportRenormalizer 2 β := by
    refine ⟨contDiff_id.pow 2, fun _ ↦ ⟨2, by norm_num, fun s ↦ ?_⟩⟩
    rw [ENNReal.toReal_ofNat, hderiv s, Real.rpow_two]
    refine ⟨by simp only [β, abs_pow]; nlinarith [sq_nonneg |s|], ?_⟩
    rw [show s * (2 * s) = 2 * s ^ 2 by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
  have hres := (hbal β hβ (by simp [β]) 0 T le_rfl hT.le le_rfl).2.2.2
  have hlhs : (∫ x, β (u₀ T x)) - (∫ x, β (u₀ 0 x)) = 0 := by
    have heq : u₀ T = u₀ 0 := funext fun x ↦ by
      simp [u₀, renormalizedTransportTravelingGaussian_apply]
    rw [heq, sub_self]
  have hint_eq : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
      renormalizedTransportSpatialDiv
          (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) q.1 q.2 *
        renormalizedTransportDefect β (u₀ q.1 q.2) = (d : ℝ) * Real.exp (-‖q.2‖ ^ 2) :=
    fun q ↦ by
      rw [renormalizedTransport_spatialDiv_id, renormalizedTransportDefect_apply, hderiv]
      dsimp only [β, u₀]; rw [renormalizedTransportTravelingGaussian_apply]
      simp only [smul_zero, sub_zero]
      have hexp : Real.exp (-‖q.2‖ ^ 2 / 2) ^ 2 = Real.exp (-‖q.2‖ ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linear_combination (d : ℝ) * hexp
  have hrhs_pos : 0 < ∫ q in Set.Ioc 0 T ×ˢ Set.univ,
      renormalizedTransportSpatialDiv
          (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) q.1 q.2 *
        renormalizedTransportDefect β (u₀ q.1 q.2) := by
    simp_rw [hint_eq]
    rw [volume_restrict_prod_univ_eq d (Set.Ioc 0 T),
      integral_prod_mul (f := fun _ : ℝ ↦ (d : ℝ))
        (g := fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖ ^ 2))]
    have h1 : (∫ _ in Set.Ioc 0 T, (d : ℝ)) = T * (d : ℝ) := by simp [hT.le]
    have h2 : 0 < ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-‖x‖ ^ 2) :=
      integral_pos_of_integrable_nonneg_ne_zero (x := 0)
        (Real.continuous_exp.comp (continuous_norm.pow 2).neg)
        (by simpa using integrable_exp_neg_mul_norm_sq (d := d) zero_lt_one)
        (fun _ ↦ (Real.exp_pos _).le) (by simp)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [h1]; positivity
  linarith [hres, hlhs, hrhs_pos]

/-- Non-tautology witness for `DiPernaLionsSatisfiesRenormBalance`. -/
theorem exists_not_diPernaLionsSatisfiesRenormBalance :
    ∃ (Db : ℝ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      ¬ DiPernaLionsSatisfiesRenormBalance 1 2 Db u :=
  ⟨fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)),
    renormalizedTransportTravelingGaussian 0,
    not_diPernaLionsSatisfiesRenormBalance_stationaryGaussian_id (by omega) zero_lt_one⟩

/-- Non-tautology witness for `DiPernaLionsHasRenormalizedTransportProperty`: zero velocity paired
with $Db = \mathrm{id}$ fails the renormalized transport property at $p' = \infty$. -/
theorem exists_not_diPernaLionsHasRenormalizedTransportProperty :
    ∃ (b : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Db : ℝ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))),
      ¬ DiPernaLionsHasRenormalizedTransportProperty 1 ⊤ b Db := by
  let Db : ℝ → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  refine ⟨fun _ _ ↦ 0, Db, fun hprop ↦ ?_⟩
  have hweak : DiPernaLionsSatisfiesWeakTransport 1 (fun _ _ ↦ 0)
      (fun _ (_ : EuclideanSpace ℝ (Fin 2)) ↦ (1 : ℝ)) := by
    refine ⟨continuous_const.locallyIntegrable.locallyIntegrableOn _,
      (by fun_prop : Continuous _).locallyIntegrable.locallyIntegrableOn _, fun φ hφ ↦ ?_⟩
    rw [show renormalizedTransportWeakIntegrand (fun _ _ ↦ 0) (fun _ _ ↦ 1) φ =
        fun q ↦ fderiv ℝ (fun p ↦ (1 : ℝ) * φ p) q (1, 0) from funext fun q ↦ by
      simp only [one_mul, renormalizedTransportWeakIntegrand_apply, one_smul, map_zero, add_zero,
        renormalizedTransport_fderiv_spacetime_eq (hφ.contDiff.of_le (by simp)) q 1 0]]
    exact ⟨(renormalizedTransport_integrable_fderiv_mul contDiff_const hφ (1, 0)).integrableOn,
      renormalizedTransport_setIntegral_fderiv_mul_eq_zero contDiff_const hφ (1, 0)⟩
  have hren := (hprop (fun _ _ ↦ 1) measurable_const
    ⟨1, zero_le_one, Filter.Eventually.of_forall fun _ ↦ by
      rw [eLpNorm_exponent_top aestronglyMeasurable_const]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun _ ↦ by simp)⟩
    hweak).1 (fun s ↦ s ^ 2) ⟨contDiff_id.pow 2, fun h ↦ absurd rfl h⟩
  have hφ := isSmoothCompactTestOn_transportUnitBump 2
  have hdiff : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2),
      renormalizedTransportWeakIntegrand (fun _ _ ↦ 0) (fun _ _ ↦ 1) (transportUnitBump 2) q -
        renormalizedTransportContIntegrand (fun _ _ ↦ 0) Db (fun s ↦ s ^ 2) (fun _ _ ↦ 1)
          (transportUnitBump 2) q = 2 * transportUnitBump 2 q := fun q ↦ by
    have hd : deriv (fun s : ℝ ↦ s ^ 2) 1 = 2 := by simp [(hasDerivAt_pow 2 (1 : ℝ)).deriv]
    simp only [Db, renormalizedTransportWeakIntegrand_apply,
      renormalizedTransportContIntegrand_apply, renormalizedTransportSpatialDiv_apply,
      renormalizedTransportDefect_apply, one_smul, map_zero, add_zero, one_pow,
      ContinuousLinearMap.id_apply, Fin.sum_univ_two, PiLp.single_apply, ↓reduceIte, hd]; ring
  have hzero : 2 * ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ, transportUnitBump 2 q = 0 := by
    rw [← integral_const_mul]; simp_rw [← hdiff]
    rw [integral_sub (hweak.2.2 (transportUnitBump 2) hφ).1 (hren (transportUnitBump 2) hφ).1,
      (hweak.2.2 (transportUnitBump 2) hφ).2, (hren (transportUnitBump 2) hφ).2, sub_self]
  linarith [integral_transportUnitBump_pos 2]

end NonTautologyWitnesses

/-! ### Section 4: Traveling-Ball $L^\infty$ Discontinuity Witness ($p = 1, p' = \infty$) -/

section TravelingBallCounterexample

attribute [local instance] instAddHaarSpacetime

/-- Traveling open unit ball indicator $u(t, x) = \mathbf{1}_{B(0, 1)}(x - t v_0)$. -/
noncomputable def renormalizedTransportTravelingBall {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun _ ↦ (1 : ℝ)) (x - t • v₀)

/-- Pointwise formula for `renormalizedTransportTravelingBall`. -/
@[simp, grind =]
lemma renormalizedTransportTravelingBall_apply {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    renormalizedTransportTravelingBall v₀ t x =
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun _ ↦ (1 : ℝ))
        (x - t • v₀) := rfl

/-- The uncurried traveling unit ball indicator is jointly measurable. -/
lemma measurable_renormalizedTransportTravelingBall {d : ℕ} (v₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (Function.uncurry (renormalizedTransportTravelingBall v₀)) :=
  (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp
    (continuous_snd.sub (continuous_fst.smul continuous_const)).measurable

/-- Pointwise norm bound $\lvert u(t, x) \rvert \le 1$ for the traveling unit ball indicator. -/
lemma norm_renormalizedTransportTravelingBall_le_one {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖renormalizedTransportTravelingBall v₀ t x‖ ≤ 1 := by
  rw [renormalizedTransportTravelingBall_apply]
  by_cases hx : x - t • v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 <;> simp [hx]

/-- Uniform spatial $L^\infty$ bound $\lVert u(t) \rVert_{L^\infty} \le 1$ for all $t$. -/
theorem eLpNorm_top_renormalizedTransportTravelingBall_le_one {d : ℕ}
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    eLpNorm (renormalizedTransportTravelingBall v₀ t) ⊤ volume ≤ 1 := by
  have hmeas : AEStronglyMeasurable (renormalizedTransportTravelingBall v₀ t) volume :=
    ((measurable_renormalizedTransportTravelingBall v₀).comp
      measurable_prodMk_left).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
  simpa [Real.eNorm_eq_ofReal_abs] using norm_renormalizedTransportTravelingBall_le_one v₀ t x

/-- The traveling unit ball indicator belongs to $L^{p'}(\mathbb{R}^d)$ for all
$p' \in [0, \infty]$. -/
theorem memLp_renormalizedTransportTravelingBall {d : ℕ} (p' : ℝ≥0∞)
    (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    MemLp (renormalizedTransportTravelingBall v₀ t) p' volume := by
  have hball_lt : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top
  have h0 : MemLp (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      (fun _ ↦ (1 : ℝ))) p' volume :=
    memLp_indicator_const p' Metric.isOpen_ball.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr hball_lt.ne)
  exact (show renormalizedTransportTravelingBall v₀ t =
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun _ ↦ (1 : ℝ)) ∘
        fun x ↦ x - t • v₀ from rfl).symm ▸
    h0.comp_measurePreserving (measurePreserving_sub_right volume (t • v₀))

/-- Characteristic shear $(t, y) \mapsto (t, y + t v_0)$ as a measurable automorphism. -/
def transportSpacetimeShearEquiv {d : ℕ} (v₀ : EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin d)) where
  toFun q := (q.1, q.2 + q.1 • v₀)
  invFun q := (q.1, q.2 - q.1 • v₀)
  left_inv q := by simp
  right_inv q := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (measurable_fst.smul_const v₀))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (measurable_fst.smul_const v₀))

/-- Forward action of `transportSpacetimeShearEquiv`. -/
@[simp, grind =]
lemma transportSpacetimeShearEquiv_apply {d : ℕ} (v₀ : EuclideanSpace ℝ (Fin d))
    (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    transportSpacetimeShearEquiv v₀ q = (q.1, q.2 + q.1 • v₀) := rfl

/-- Inverse action of `transportSpacetimeShearEquiv`. -/
@[simp, grind =]
lemma transportSpacetimeShearEquiv_symm_apply {d : ℕ} (v₀ : EuclideanSpace ℝ (Fin d))
    (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    (transportSpacetimeShearEquiv v₀).symm q = (q.1, q.2 - q.1 • v₀) := rfl

/-- `transportSpacetimeShearEquiv` preserves Lebesgue volume on $\mathbb{R} \times \mathbb{R}^d$. -/
lemma measurePreserving_transportSpacetimeShearEquiv {d : ℕ} (v₀ : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (transportSpacetimeShearEquiv v₀) volume volume := by
  refine ⟨(transportSpacetimeShearEquiv v₀).measurable, ?_⟩
  have hsk : MeasurePreserving
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (q.1, q.2 + q.1 • v₀))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦ x + t • v₀)
      (continuous_snd.add (continuous_fst.smul continuous_const)).measurable
      (Filter.Eventually.of_forall fun t ↦ (measurePreserving_add_right volume (t • v₀)).map_eq)
  rw [Measure.volume_eq_prod]; exact hsk.map_eq

/-- Spacetime integrability of the weak transport integrand for the traveling unit ball. -/
lemma integrable_weakIntegrand_travelingBall {d : ℕ} {T : ℝ}
    (v₀ : EuclideanSpace ℝ (Fin d)) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ) :
    Integrable (renormalizedTransportWeakIntegrand (fun _ _ ↦ v₀)
      (renormalizedTransportTravelingBall v₀) φ) volume := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 v₀) =
      fun q ↦ fderiv ℝ φ q (1, v₀) := funext fun q ↦ by
    simpa using (renormalizedTransport_fderiv_spacetime_eq hφ1 q 1 v₀).symm
  have hψ_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 v₀) :=
    heq ▸ (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ_cs : HasCompactSupport (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 v₀) :=
    heq ▸ (hφ.hasCompactSupport.fderiv ℝ).comp_left
      (ContinuousLinearMap.apply ℝ ℝ (1, v₀)).map_zero
  have hw : ∀ q, renormalizedTransportWeakIntegrand (fun _ _ ↦ v₀)
        (renormalizedTransportTravelingBall v₀) φ q =
      renormalizedTransportTravelingBall v₀ q.1 q.2 *
        (deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 v₀) := fun q ↦ by
    simp [renormalizedTransportWeakIntegrand_apply, mul_add]
  refine (hψ_cont.integrable_of_hasCompactSupport hψ_cs).mono
    (((measurable_renormalizedTransportTravelingBall v₀).aestronglyMeasurable.mul
      hψ_cont.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun q ↦ (hw q).symm))
    (Filter.Eventually.of_forall fun q ↦ by
      rw [hw q, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_renormalizedTransportTravelingBall_le_one v₀ q.1 q.2))

/-- Weak continuity-equation theorem for the discontinuous traveling unit ball indicator: for
$T > 0$ and $v_0 \in \mathbb{R}^d$, $u(t, x) = \mathbf{1}_{B(0, 1)}(x - t v_0)$ solves
$\partial_t u + \mathrm{div}_x(v_0 u) = 0$ in $\mathcal{D}'((0, T) \times \mathbb{R}^d)$. -/
theorem renormalizedTransport_satisfiesWeakTransport_travelingBall {d : ℕ} {T : ℝ} (hT : 0 < T)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    DiPernaLionsSatisfiesWeakTransport T (fun _ _ ↦ v₀)
      (renormalizedTransportTravelingBall v₀) := by
  have hmeas := measurable_renormalizedTransportTravelingBall v₀
  have hloc_u : LocallyIntegrable
      (Function.uncurry (renormalizedTransportTravelingBall v₀)) volume :=
    (memLp_top_of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦
      norm_renormalizedTransportTravelingBall_le_one v₀ q.1 q.2)).locallyIntegrable le_top
  have hloc_flux : LocallyIntegrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      renormalizedTransportTravelingBall v₀ q.1 q.2 • v₀) volume :=
    (memLp_top_of_bound (hmeas.aestronglyMeasurable.smul_const v₀) ‖v₀‖
      (Filter.Eventually.of_forall fun q ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg v₀)
          (norm_renormalizedTransportTravelingBall_le_one v₀ q.1 q.2))).locallyIntegrable le_top
  refine ⟨hloc_u.locallyIntegrableOn _, hloc_flux.locallyIntegrableOn _, fun φ hφ ↦ ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hint_full := integrable_weakIntegrand_travelingBall v₀ hφ
  refine ⟨hint_full.integrableOn, ?_⟩
  have hmp := measurePreserving_transportSpacetimeShearEquiv v₀
  have hpre : transportSpacetimeShearEquiv v₀ ⁻¹' (Set.Ioo 0 T ×ˢ Set.univ) =
      Set.Ioo 0 T ×ˢ Set.univ := by ext q; simp
  have hcomp : ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
      renormalizedTransportWeakIntegrand (fun _ _ ↦ v₀)
        (renormalizedTransportTravelingBall v₀) φ (transportSpacetimeShearEquiv v₀ q) =
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun _ ↦ (1 : ℝ)) q.2 *
        deriv (fun s ↦ φ (s, q.2 + s • v₀)) q.1 := fun q ↦ by
    have hd_line : HasDerivAt (fun s : ℝ ↦ (s, q.2 + s • v₀)) (1, v₀) q.1 :=
      (hasDerivAt_id q.1).prodMk
        (by simpa using ((hasDerivAt_id q.1).smul_const v₀).const_add q.2)
    have hd_comp : deriv (fun s ↦ φ (s, q.2 + s • v₀)) q.1 =
        fderiv ℝ φ (q.1, q.2 + q.1 • v₀) (1, v₀) :=
      ((hφ1.differentiable one_ne_zero (q.1, q.2 + q.1 • v₀)).hasFDerivAt.comp_hasDerivAt q.1
        hd_line).deriv
    rw [hd_comp,
      renormalizedTransport_fderiv_spacetime_eq hφ1 (q.1, q.2 + q.1 • v₀) 1 v₀, one_mul]
    simp [renormalizedTransportWeakIntegrand_apply, mul_add]
  have hint_comp : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun _ ↦ (1 : ℝ)) q.2 *
        deriv (fun s ↦ φ (s, q.2 + s • v₀)) q.1) (Set.Ioo 0 T ×ˢ Set.univ) volume := by
    rw [← funext hcomp, ← hpre]
    exact (hmp.integrableOn_comp_preimage
      (transportSpacetimeShearEquiv v₀).measurableEmbedding).mpr hint_full.integrableOn
  rw [← hmp.setIntegral_preimage_emb (transportSpacetimeShearEquiv v₀).measurableEmbedding, hpre]
  simp_rw [hcomp]
  rw [IntegrableOn, volume_restrict_prod_univ_eq] at hint_comp
  rw [volume_restrict_prod_univ_eq, integral_prod_symm _ hint_comp]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  let ψ : ℝ → ℝ := fun s ↦ φ (s, y + s • v₀)
  have hψ : ContDiff ℝ 1 ψ := hφ1.comp
    (contDiff_id.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const)))
  have hout : ∀ t : ℝ, t ∉ Set.Ioo 0 T → ψ t = 0 := fun t ht ↦ by
    by_contra hne; exact ht (hφ.tsupport_subset (subset_tsupport _ hne)).1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ψ) (f' := deriv ψ) (a := 0)
    (b := T) (fun t _ ↦ (hψ.differentiable one_ne_zero t).hasDerivAt)
    ((hψ.continuous_deriv le_rfl).intervalIntegrable 0 T)
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT.le,
    show (∫ t in (0 : ℝ)..T, deriv ψ t) = 0 by
      simpa [ψ, hout 0 (by simp), hout T (by simp)] using hftc, mul_zero]

private lemma exists_mem_Ioo_of_ae_restrict {a b T : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ Set.Ioo 0 T) {P : ℝ → Prop}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), P t) : ∃ t ∈ Set.Ioo a b, P t := by
  have : NeZero (volume.restrict (Set.Ioo a b)) := ⟨fun h0 ↦
    (Real.volume_Ioo (a := a) (b := b) ▸ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
      (by simpa using congr_arg (fun ν ↦ ν (Set.Ioo a b)) h0)⟩
  obtain ⟨t, ht_ae, ht_mem⟩ :=
    ((ae_restrict_of_ae_restrict_of_subset hsub hae).and
      (self_mem_ae_restrict measurableSet_Ioo)).exists
  exact ⟨t, ht_mem, ht_ae⟩

/-- For $0 \le t_0$ and $t_1 \le 1$, the jump ball lies inside $\overline{B}(0, 2)$. -/
lemma travelingBall_jump_ball_subset_closedBall {d : ℕ}
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ 1) :
    Metric.ball (((1 + (t₀ + t₁) / 2) : ℝ) • v₀) ((t₁ - t₀) / 4) ⊆ Metric.closedBall 0 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  let c := ((1 + (t₀ + t₁) / 2) : ℝ) • v₀
  have hd : ‖x - c‖ < (t₁ - t₀) / 4 := by simpa [c, Metric.mem_ball, dist_eq_norm] using hx
  have hnn : 0 ≤ ‖x - c‖ := norm_nonneg _
  have hc : ‖c‖ = 1 + (t₀ + t₁) / 2 := by
    rw [norm_smul, hv₀, mul_one, Real.norm_of_nonneg (by linarith)]
  have hsum : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := by simpa [c] using norm_add_le (x - c) c
  linarith

/-- On the midpoint jump ball (with $t_1 - t_0 < 2$), the traveling unit ball jumps by $1$. -/
lemma travelingBall_sub_eq_one_on_jump_ball {d : ℕ}
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1) {t₀ t₁ : ℝ} (ht₁ : t₁ - t₀ < 2)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball (((1 + (t₀ + t₁) / 2) : ℝ) • v₀) ((t₁ - t₀) / 4)) :
    renormalizedTransportTravelingBall v₀ t₁ x -
      renormalizedTransportTravelingBall v₀ t₀ x = 1 := by
  let xStar := ((1 + (t₀ + t₁) / 2) : ℝ) • v₀
  have hd : ‖x - xStar‖ < (t₁ - t₀) / 4 := by
    simpa [xStar, Metric.mem_ball, dist_eq_norm] using hx
  have hnn : 0 ≤ ‖x - xStar‖ := norm_nonneg _
  have hc1 : xStar - t₁ • v₀ = (1 - (t₁ - t₀) / 2) • v₀ := by
    dsimp [xStar]; rw [← sub_smul]; congr 1; ring
  have hc0 : xStar - t₀ • v₀ = (1 + (t₁ - t₀) / 2) • v₀ := by
    dsimp [xStar]; rw [← sub_smul]; congr 1; ring
  have hin1 : x - t₁ • v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖x - t₁ • v₀‖ ≤ ‖x - xStar‖ + ‖xStar - t₁ • v₀‖ := by
      simpa using norm_add_le (x - xStar) (xStar - t₁ • v₀)
    have hn1 : ‖xStar - t₁ • v₀‖ = 1 - (t₁ - t₀) / 2 := by
      rw [hc1, norm_smul, hv₀, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have hout0 : x - t₀ • v₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, not_lt]
    have htri : ‖xStar - t₀ • v₀‖ ≤ ‖x - t₀ • v₀‖ + ‖xStar - x‖ := by
      simpa using norm_add_le (x - t₀ • v₀) (xStar - x)
    rw [norm_sub_rev xStar x] at htri
    have hn0 : ‖xStar - t₀ • v₀‖ = 1 + (t₁ - t₀) / 2 := by
      rw [hc0, norm_smul, hv₀, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  simp [renormalizedTransportTravelingBall_apply, Set.indicator_of_mem hin1,
    Set.indicator_of_notMem hout0]

/-- Boundary counterexample at $p = 1, p' = \infty$: no spacetime-a.e. modification of
`renormalizedTransportTravelingBall` can be continuous in $L^\infty_{\mathrm{loc}}(\mathbb{R}^d)$
on $[0, T]$ for any $d \ge 1$ and $T > 0$. -/
theorem not_tendsto_eLpNorm_top_restrict_of_ae_eq_travelingBall {d : ℕ} (hd : 1 ≤ d)
    {T : ℝ} (hT : 0 < T) (uMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), uMod t =ᵐ[volume]
      renormalizedTransportTravelingBall (EuclideanSpace.single ⟨0, hd⟩ 1) t) :
    ¬ (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ∈ Set.Icc 0 T,
      Filter.Tendsto (fun t ↦ eLpNorm (uMod t - uMod t₀) ⊤ (volume.restrict K))
        (nhdsWithin t₀ (Set.Icc 0 T)) (nhds 0)) := by
  intro hcont
  let v₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  obtain ⟨t₀, ht₀_mem, ht₀_ae⟩ := exists_mem_Ioo_of_ae_restrict (lt_min hT zero_lt_one)
    (Set.Ioo_subset_Ioo_right (min_le_left T 1)) hae
  have ht₀_cc : t₀ ∈ Set.Icc 0 T := ⟨ht₀_mem.1.le, ht₀_mem.2.le.trans (min_le_left T 1)⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hcont K (isCompact_closedBall 0 2) t₀ ht₀_cc).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))))
  obtain ⟨t₁, ht₁_mem, ht₁_ae⟩ := exists_mem_Ioo_of_ae_restrict
    (b := min (min T 1) (t₀ + δ)) (lt_min ht₀_mem.2 (by linarith))
    (fun s hs ↦ ⟨ht₀_mem.1.trans hs.1,
      hs.2.trans_le ((min_le_left _ _).trans (min_le_left T 1))⟩) hae
  have ht₁_cc : t₁ ∈ Set.Icc 0 T := ⟨(ht₀_mem.1.trans ht₁_mem.1).le,
    ht₁_mem.2.le.trans ((min_le_left _ _).trans (min_le_left T 1))⟩
  have ht₁_lt1 : t₁ < 1 := ht₁_mem.2.trans_le ((min_le_left _ _).trans (min_le_right T 1))
  have ht₁_dist : dist t₁ t₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_mem.1)]
    linarith [ht₁_mem.2.trans_le (min_le_right (min T 1) (t₀ + δ))]
  have hlt : eLpNorm (renormalizedTransportTravelingBall v₀ t₁ -
      renormalizedTransportTravelingBall v₀ t₀) ⊤ (volume.restrict K) < 1 / 2 := by
    rw [← eLpNorm_congr_ae (ae_restrict_of_ae (ht₁_ae.sub ht₀_ae))]; exact hball ht₁_dist ht₁_cc
  have hdiff_meas : AEStronglyMeasurable
      (renormalizedTransportTravelingBall v₀ t₁ - renormalizedTransportTravelingBall v₀ t₀)
      (volume.restrict K) :=
    (((measurable_renormalizedTransportTravelingBall v₀).comp measurable_prodMk_left).sub
      ((measurable_renormalizedTransportTravelingBall v₀).comp
        measurable_prodMk_left)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hdiff_meas] at hlt
  let B := Metric.ball (((1 + (t₀ + t₁) / 2) : ℝ) • v₀) ((t₁ - t₀) / 4)
  have hsubB : B ⊆ {x | ¬ ‖(renormalizedTransportTravelingBall v₀ t₁ -
      renormalizedTransportTravelingBall v₀ t₀) x‖ₑ ≤
      eLpNormEssSup (renormalizedTransportTravelingBall v₀ t₁ -
        renormalizedTransportTravelingBall v₀ t₀) (volume.restrict K)} := fun x hx ↦ by
    change ¬ ‖renormalizedTransportTravelingBall v₀ t₁ x -
      renormalizedTransportTravelingBall v₀ t₀ x‖ₑ ≤ _
    rw [travelingBall_sub_eq_one_on_jump_ball hv₀ (by linarith [ht₀_mem.1]) hx,
      eNorm_one, not_le]; exact hlt.trans_le (by norm_num)
  have hB_zero : (volume.restrict K) B = 0 :=
    measure_mono_null hsubB (ae_iff.mp (eNorm_ae_le_eLpNormEssSup _ _))
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr (travelingBall_jump_ball_subset_closedBall hv₀ ht₀_mem.1.le
      ht₁_lt1.le)] at hB_zero
  exact (Metric.measure_ball_pos volume _ (by linarith [ht₁_mem.1])).ne' hB_zero

/-- Corollary refuting strong $C([0, T]; L^\infty_{\mathrm{loc}}(\mathbb{R}^d))$ modification at
$p = 1, p' = \infty$: no spacetime-a.e. modification of `renormalizedTransportTravelingBall`
satisfies `DiPernaLionsIsContWeakTransportSolution` at exponent $p' = \infty$. -/
theorem not_diPernaLionsIsContWeakTransportSolution_top_of_ae_eq_travelingBall {d : ℕ}
    (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T) (uMod : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), uMod t =ᵐ[volume]
      renormalizedTransportTravelingBall (EuclideanSpace.single ⟨0, hd⟩ 1) t) :
    ¬ DiPernaLionsIsContWeakTransportSolution T ⊤
      (fun _ _ ↦ EuclideanSpace.single ⟨0, hd⟩ 1) uMod := fun hsol ↦
  not_tendsto_eLpNorm_top_restrict_of_ae_eq_travelingBall hd hT uMod hae hsol.2.2.2.2

end TravelingBallCounterexample

end MeasureTheory
