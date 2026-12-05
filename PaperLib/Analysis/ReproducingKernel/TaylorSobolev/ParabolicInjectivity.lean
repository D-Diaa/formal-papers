module

public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.ParabolicOperator
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# First Spatial Derivative and Unconditional Parabolic Injectivity

Establishes the bounded first spatial derivative operator and unconditional Fourier sine-mode
injectivity for the classical and time-fractional parabolic operators on mixed Taylor–Sobolev
reproducing kernel Hilbert spaces over $[0, 1]^2$:

1. **Bounded first spatial derivative**: `spatialDeriv1CLM` maps
   $\mathcal{W}_2^{(3, 2)}([0, 1]^2) \to \mathcal{W}_2^{(1, 1)}([0, 1]^2)$ boundedly and agrees
   with interior first spatial derivatives (`hasDerivAt_eval_space1`).
2. **Unconditional parabolic injectivity**: for every $\kappa, \beta, \gamma \in \mathbb{R}$,
   `classicalParabolicDirichletCLM` and (for $0 < \alpha$) `fractionalParabolicDirichletCLM` and
   `fractionalParabolicDirichletZeroVelCLM` are injective via Fourier sine-mode projection,
   Stone–Weierstrass completeness, and fractional Volterra contraction; sharpness at $\alpha = 0$
   is witnessed by explicit nonzero kernel elements when $\kappa = 0$ and $\gamma \beta = -1$.

## Main declarations

* `TaylorSobolev.spatialDeriv1CLM`, `TaylorSobolev.spatialDeriv1CLM_apply`,
  `TaylorSobolev.hasDerivAt_eval_space1`, `TaylorSobolev.spatialDeriv1CLM_tensorProd_ofContDiffOn`
* `TaylorSobolev.injective_classicalParabolicDirichletCLM`,
  `TaylorSobolev.injective_fractionalParabolicDirichletCLM`,
  `TaylorSobolev.injective_fractionalParabolicDirichletZeroVelCLM`,
  `TaylorSobolev.not_injective_fractionalParabolicDirichletCLM_zero`,
  `TaylorSobolev.not_injective_fractionalParabolicDirichletZeroVelCLM_zero`
-/

public noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Nat InnerProductSpace

namespace TaylorSobolev

private abbrev μ₁' : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private abbrev μ₂' : Measure (ℝ × ℝ) := volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureμ₁' : IsFiniteMeasure μ₁' :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma μ₂'_eq_prod : μ₂' = μ₁'.prod μ₁' := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private instance instIsFiniteMeasureμ₂' : IsFiniteMeasure μ₂' := by
  rw [μ₂'_eq_prod]; infer_instance

private lemma μ₂'_restrict_rect (ζ t : Icc (0 : ℝ) 1) :
    volume.restrict (Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ)) =
      (volume.restrict (Ioo (0 : ℝ) (ζ : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private def clampUnit' (x : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_clampUnit' : Continuous clampUnit' :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampUnit'_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clampUnit' x = ⟨x, hx⟩ := by
  ext; dsimp only [clampUnit']; rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma one_pos' : (0 : ℝ) < 1 := zero_lt_one

private lemma gamma_two' : Real.Gamma (2 : ℝ) = 1 := by
  rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

private lemma Ioo_sub_unit' (x : Icc (0 : ℝ) 1) : Ioo (0 : ℝ) (x : ℝ) ⊆ Ioo (0 : ℝ) 1 :=
  fun _ hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 x.2.2⟩

private lemma eqOn_Icc_of_eqOn_Ioo' {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (h : EqOn f g (Ioo (0 : ℝ) 1)) : EqOn f g (Icc (0 : ℝ) 1) := by
  let F : ℝ → ℝ := fun x ↦ f (clampUnit' x)
  let G : ℝ → ℝ := fun x ↦ g (clampUnit' x)
  have hF : Continuous F := hf.comp_continuous (continuous_subtype_val.comp continuous_clampUnit')
    fun x ↦ (clampUnit' x).2
  have hG : Continuous G := hg.comp_continuous (continuous_subtype_val.comp continuous_clampUnit')
    fun x ↦ (clampUnit' x).2
  have hFG : EqOn F G (Ioo (0 : ℝ) 1) := fun x hx ↦ by
    have hcl : (clampUnit' x : ℝ) = x :=
      congrArg Subtype.val (clampUnit'_of_mem (Ioo_subset_Icc_self hx))
    dsimp only [F, G]; rw [hcl]; exact h hx
  have hcl := hFG.closure hF hG
  rw [closure_Ioo zero_ne_one] at hcl
  intro x hx
  have hx' : (clampUnit' x : ℝ) = x := congrArg Subtype.val (clampUnit'_of_mem hx)
  simpa only [F, G, hx'] using hcl hx

/-! ### Bounded First Spatial Derivative Operator -/

section SpatialDeriv1

private lemma integrableOn_Lp_Ioo' (f : Lp ℝ 2 μ₁') (x : Icc (0 : ℝ) 1) :
    IntegrableOn (f : ℝ → ℝ) (Ioo (0 : ℝ) (x : ℝ)) volume :=
  ((Lp.memLp f).integrable one_le_two).mono_measure (Measure.restrict_mono (Ioo_sub_unit' x) le_rfl)

private lemma integrableOn_Lp_rect' (m : Lp ℝ 2 μ₂') (ζ t : Icc (0 : ℝ) 1) :
    IntegrableOn (m : ℝ × ℝ → ℝ) (Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ)) volume :=
  ((Lp.memLp m).integrable one_le_two).mono_measure
    (Measure.restrict_mono (Set.prod_mono (Ioo_sub_unit' ζ) (Ioo_sub_unit' t)) le_rfl)

private lemma integral_Lp_add_Ioo' (f g : Lp ℝ 2 μ₁') (x : Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) (x : ℝ), ((f + g : Lp ℝ 2 μ₁') : ℝ → ℝ) s =
      (∫ s in Ioo (0 : ℝ) (x : ℝ), (f : ℝ → ℝ) s) +
        ∫ s in Ioo (0 : ℝ) (x : ℝ), (g : ℝ → ℝ) s := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit' x) (Lp.coeFn_add f g))]
  exact integral_add (integrableOn_Lp_Ioo' f x) (integrableOn_Lp_Ioo' g x)

private lemma integral_Lp_add_rect' (m₁ m₂ : Lp ℝ 2 μ₂') (ζ t : Icc (0 : ℝ) 1) :
    ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        ((m₁ + m₂ : Lp ℝ 2 μ₂') : ℝ × ℝ → ℝ) q =
      (∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), (m₁ : ℝ × ℝ → ℝ) q) +
        ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), (m₂ : ℝ × ℝ → ℝ) q := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono (Ioo_sub_unit' ζ) (Ioo_sub_unit' t)) (Lp.coeFn_add m₁ m₂))]
  exact integral_add (integrableOn_Lp_rect' m₁ ζ t) (integrableOn_Lp_rect' m₂ ζ t)

/-- Bounded first spatial derivative operator
$\partial_\zeta : \mathcal{W}_2^{(3, 2)}([0, 1]^2) \to \mathcal{W}_2^{(1, 1)}([0, 1]^2)$. -/
def spatialDeriv1CLM :
    BivariateTaylorSobolevSpace 3 2 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  mkQuad11CLM
    (cornerJetCoordCLM 3 2 1 0)
    (constLpCLM.comp (cornerJetCoordCLM 3 2 2 0) +
      volterraIntCLM.comp (bottomEdgeCoordCLM 3 2 0))
    (constLpCLM.comp (cornerJetCoordCLM 3 2 1 1) +
      volterraIntCLM.comp (leftEdgeCoordCLM 3 2 1))
    ((lpProdRightCLM (constLpCLM 1)).comp (constLpCLM.comp (cornerJetCoordCLM 3 2 2 1)) +
      (lpProdRightCLM (constLpCLM 1)).comp (volterraIntCLM.comp (bottomEdgeCoordCLM 3 2 1)) +
      (lpProdLeftCLM (constLpCLM 1)).comp (volterraIntCLM.comp (leftEdgeCoordCLM 3 2 2)) +
      volterraSpace2DCLM.comp (volterraTime2DCLM.comp (mixedDerivCLM 3 2)))

/-- Definitional equation for `spatialDeriv1CLM`. -/
theorem spatialDeriv1CLM_def :
    spatialDeriv1CLM =
      mkQuad11CLM
        (cornerJetCoordCLM 3 2 1 0)
        (constLpCLM.comp (cornerJetCoordCLM 3 2 2 0) +
          volterraIntCLM.comp (bottomEdgeCoordCLM 3 2 0))
        (constLpCLM.comp (cornerJetCoordCLM 3 2 1 1) +
          volterraIntCLM.comp (leftEdgeCoordCLM 3 2 1))
        ((lpProdRightCLM (constLpCLM 1)).comp (constLpCLM.comp (cornerJetCoordCLM 3 2 2 1)) +
          (lpProdRightCLM (constLpCLM 1)).comp (volterraIntCLM.comp (bottomEdgeCoordCLM 3 2 1)) +
          (lpProdLeftCLM (constLpCLM 1)).comp (volterraIntCLM.comp (leftEdgeCoordCLM 3 2 2)) +
          volterraSpace2DCLM.comp (volterraTime2DCLM.comp (mixedDerivCLM 3 2))) := by rfl

/-- Explicit Peano evaluation formula for `spatialDeriv1CLM`. -/
theorem spatialDeriv1CLM_apply (u : BivariateTaylorSobolevSpace 3 2) (ζ t : Icc (0 : ℝ) 1) :
    spatialDeriv1CLM u (ζ, t) =
      u.cornerJet (1, 0) + (t : ℝ) * u.cornerJet (1, 1) +
        (ζ : ℝ) * u.cornerJet (2, 0) + (ζ : ℝ) * (t : ℝ) * u.cornerJet (2, 1) +
        (∫ s in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - s) * u.bottomEdge 0 s) +
        (t : ℝ) * (∫ s in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - s) * u.bottomEdge 1 s) +
        (∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 1 τ) +
        (ζ : ℝ) * (∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 2 τ) +
        ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
          ((ζ : ℝ) - q.1) * ((t : ℝ) - q.2) * u.mixedDeriv q := by
  have hsp1 : ∀ m : Lp ℝ 2 μ₂',
      ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
          (volterraSpace2DCLM m : ℝ × ℝ → ℝ) q =
        ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
          ((ζ : ℝ) - q.1) * (m : ℝ × ℝ → ℝ) q :=
    fun m ↦ by
      have h := integral_mul_rlSpace2DCLM_eq one_pos' m (w := fun _ ↦ (1 : ℝ)) continuousOn_const
        ζ t
      rw [show (1 : ℝ) + 1 = 2 by norm_num, gamma_two'] at h
      simpa only [volterraSpace2DCLM_def, one_mul, div_one, Real.rpow_one] using h
  have hmix : ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        (volterraSpace2DCLM (volterraTime2DCLM u.mixedDeriv) : ℝ × ℝ → ℝ) q =
      ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        ((ζ : ℝ) - q.1) * ((t : ℝ) - q.2) * u.mixedDeriv q := by
    rw [hsp1, volterraTime2DCLM_def]
    have h := integral_mul_rlTime2DCLM_eq one_pos' u.mixedDeriv (w := fun s ↦ (ζ : ℝ) - s)
      (by fun_prop) ζ t
    rw [show (1 : ℝ) + 1 = 2 by norm_num, gamma_two'] at h
    simpa only [div_one, Real.rpow_one] using h
  rw [spatialDeriv1CLM_def, coe_biv_eq_evalBivCLM, evalBivCLM_apply, mkQuad11CLM_apply]
  simp only [Fin.sum_univ_one, Fin.val_zero, show (1 : ℕ) - 1 = 0 from rfl, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_mul, cornerJet_mkQuad, bottomEdge_mkQuad,
    leftEdge_mkQuad, mixedDeriv_mkQuad, add_apply,
    ContinuousLinearMap.comp_apply, cornerJetCoordCLM_apply, bottomEdgeCoordCLM_apply,
    leftEdgeCoordCLM_apply, mixedDerivCLM_apply, lpProdLeftCLM_apply, lpProdRightCLM_apply]
  rw [integral_Lp_add_Ioo', integral_constLpCLM, integral_volterraIntCLM_eq,
    integral_Lp_add_Ioo', integral_constLpCLM, integral_volterraIntCLM_eq,
    integral_Lp_add_rect', integral_Lp_add_rect', integral_Lp_add_rect',
    integral_lpProd_rect, integral_constLpCLM, integral_constLpCLM,
    integral_lpProd_rect, integral_volterraIntCLM_eq, integral_constLpCLM,
    integral_lpProd_rect, integral_constLpCLM, integral_volterraIntCLM_eq, hmix]
  ring

private lemma volterra1_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume)
    (x : Icc (0 : ℝ) 1) :
    ∫ r in Ioo (0 : ℝ) (x : ℝ), ∫ s in Ioo (0 : ℝ) r, f s =
      ∫ s in Ioo (0 : ℝ) (x : ℝ), ((x : ℝ) - s) * f s := by
  have h := riemannLiouvilleIntegral_volterra_eq one_pos' hf x
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, sub_self, Real.Gamma_one,
    add_sub_cancel_right, show (1 : ℝ) + 1 = 2 by norm_num, gamma_two'] at h
  simpa only [Real.rpow_zero, Real.rpow_one, div_one, one_smul, smul_eq_mul, one_mul] using h

private lemma spatialDeriv1CLM_eq_add_integral (u : BivariateTaylorSobolevSpace 3 2)
    (ζ t : Icc (0 : ℝ) 1) :
    spatialDeriv1CLM u (ζ, t) =
      spatialDeriv1CLM u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) +
        ∫ s in (0 : ℝ)..(ζ : ℝ), spatialDeriv2CLM u (clampUnit' s, t) := by
  let h : ℝ → ℝ := fun s ↦
    u.bottomEdge 0 s + (t : ℝ) * u.bottomEdge 1 s +
      ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (s, τ)
  have hm_prod : Integrable (fun q : ℝ × ℝ ↦ ((t : ℝ) - q.2) * (u.mixedDeriv : ℝ × ℝ → ℝ) q)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ)))) := by
    have hm0 : Integrable (u.mixedDeriv : ℝ × ℝ → ℝ)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ)))) := by
      rw [← μ₂'_restrict_rect ⟨1, right_mem_Icc.mpr zero_le_one⟩ t]
      exact integrableOn_Lp_rect' u.mixedDeriv ⟨1, right_mem_Icc.mpr zero_le_one⟩ t
    refine (hm0.norm.const_mul 1).mono'
      ((((continuous_const.sub continuous_id).measurable.comp measurable_snd).aestronglyMeasurable
        ).mul hm0.aestronglyMeasurable) ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_restrict_mem measurableSet_Ioo)] with q hq2
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq2.2.le)]
    exact mul_le_mul_of_nonneg_right (by linarith [hq2.1, t.2.2]) (norm_nonneg _)
  have hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume :=
    (((Lp.memLp (u.bottomEdge 0)).integrable one_le_two).add
      (((Lp.memLp (u.bottomEdge 1)).integrable one_le_two).const_mul (t : ℝ))).add
      hm_prod.integral_prod_left
  have hh_prim : IntegrableOn (fun s ↦ ∫ w in Ioo (0 : ℝ) s, h w) (Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun s ↦ ∫ w in (0 : ℝ)..s, h w) (Icc (0 : ℝ) 1) :=
      (intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hh_int)
        left_mem_uIcc).mono Icc_subset_uIcc
    exact (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun s hs ↦ by
        dsimp only; rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo])
      measurableSet_Ioo
  let A₂ : ℝ := spatialDeriv2CLM u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t)
  have hsp2_pt : ∀ s ∈ Ioo (0 : ℝ) (ζ : ℝ),
      spatialDeriv2CLM u (clampUnit' s, t) = A₂ + ∫ w in Ioo (0 : ℝ) s, h w := fun s hs ↦ by
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (Ioo_sub_unit' ζ hs)
    rw [clampUnit'_of_mem hs_mem, spatialDeriv2CLM_apply]
    have hm_s : Integrable (fun q : ℝ × ℝ ↦ ((t : ℝ) - q.2) * (u.mixedDeriv : ℝ × ℝ → ℝ) q)
        ((volume.restrict (Ioo (0 : ℝ) s)).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ)))) :=
      hm_prod.mono_measure (Measure.prod_mono (Measure.restrict_mono (Ioo_sub_unit' ⟨s, hs_mem⟩)
        le_rfl) le_rfl)
    have hmix_s : ∫ q in Ioo (0 : ℝ) s ×ˢ Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - q.2) * u.mixedDeriv q =
        ∫ w in Ioo (0 : ℝ) s,
          ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (w, τ) := by
      rw [μ₂'_restrict_rect ⟨s, hs_mem⟩ t, integral_prod _ hm_s]
    have h0 : IntegrableOn (fun w ↦ u.bottomEdge 0 w) (Ioo (0 : ℝ) s) volume :=
      integrableOn_Lp_Ioo' (u.bottomEdge 0) ⟨s, hs_mem⟩
    have h1 : IntegrableOn (fun w ↦ (t : ℝ) * u.bottomEdge 1 w) (Ioo (0 : ℝ) s) volume :=
      (integrableOn_Lp_Ioo' (u.bottomEdge 1) ⟨s, hs_mem⟩).const_mul (t : ℝ)
    have h01 : IntegrableOn (fun w ↦ u.bottomEdge 0 w + (t : ℝ) * u.bottomEdge 1 w)
        (Ioo (0 : ℝ) s) volume := h0.add h1
    have h2 : IntegrableOn
        (fun w ↦ ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (w, τ))
        (Ioo (0 : ℝ) s) volume := hm_s.integral_prod_left
    have hint_s : ∫ w in Ioo (0 : ℝ) s, h w =
        (∫ w in Ioo (0 : ℝ) s, u.bottomEdge 0 w) +
          (t : ℝ) * (∫ w in Ioo (0 : ℝ) s, u.bottomEdge 1 w) +
          ∫ q in Ioo (0 : ℝ) s ×ˢ Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - q.2) * u.mixedDeriv q := by
      dsimp only [h]
      rw [integral_add h01 h2, integral_add h0 h1, integral_const_mul, hmix_s]
    rw [hint_s]; simp only [A₂, spatialDeriv2CLM_apply, Ioo_self, empty_prod,
      Measure.restrict_empty, integral_zero_measure]; ring
  have hint_sp2 : ∫ s in (0 : ℝ)..(ζ : ℝ), spatialDeriv2CLM u (clampUnit' s, t) =
      A₂ * (ζ : ℝ) + ∫ w in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - w) * h w := by
    rw [intervalIntegral.integral_of_le ζ.2.1, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hsp2_pt,
      integral_add (integrableOn_const (by simp [Real.volume_Ioo]))
        (hh_prim.mono_set (Ioo_sub_unit' ζ)),
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ζ.2.1,
      smul_eq_mul, mul_comm, volterra1_eq hh_int ζ]
  have hm_ζ : Integrable (fun q : ℝ × ℝ ↦
        ((ζ : ℝ) - q.1) * (((t : ℝ) - q.2) * (u.mixedDeriv : ℝ × ℝ → ℝ) q))
      ((volume.restrict (Ioo (0 : ℝ) (ζ : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ)))) := by
    have hm_sub := hm_prod.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioo_sub_unit' ζ) le_rfl) le_rfl)
    refine (hm_sub.norm.const_mul 1).mono'
      ((((continuous_const.sub continuous_id).measurable.comp measurable_fst).aestronglyMeasurable
        ).mul hm_sub.aestronglyMeasurable) ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioo)] with q hq1
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq1.2.le)]
    exact mul_le_mul_of_nonneg_right (by linarith [hq1.1, ζ.2.2]) (norm_nonneg _)
  have h0w : IntegrableOn (fun w ↦ ((ζ : ℝ) - w) * u.bottomEdge 0 w) (Ioo (0 : ℝ) (ζ : ℝ))
      volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ζ.2.1).mp <|
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ζ.2.1).mpr
        (integrableOn_Lp_Ioo' (u.bottomEdge 0) ζ)).continuousOn_mul (by fun_prop)
  have h1w : IntegrableOn (fun w ↦ (t : ℝ) * (((ζ : ℝ) - w) * u.bottomEdge 1 w))
      (Ioo (0 : ℝ) (ζ : ℝ)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ζ.2.1).mp <|
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ζ.2.1).mpr
        (integrableOn_Lp_Ioo' (u.bottomEdge 1) ζ)).continuousOn_mul (by fun_prop)).const_mul (t : ℝ)
  have h01w : IntegrableOn
      (fun w ↦ ((ζ : ℝ) - w) * u.bottomEdge 0 w + (t : ℝ) * (((ζ : ℝ) - w) * u.bottomEdge 1 w))
      (Ioo (0 : ℝ) (ζ : ℝ)) volume := h0w.add h1w
  have h2w_eq : (fun w ↦ ((ζ : ℝ) - w) *
        ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (w, τ)) =
      fun w ↦ ∫ τ in Ioo (0 : ℝ) (t : ℝ),
        ((ζ : ℝ) - w) * (((t : ℝ) - τ) * u.mixedDeriv (w, τ)) := by
    ext w; rw [← integral_const_mul]
  have h2w : IntegrableOn (fun w ↦ ((ζ : ℝ) - w) *
        ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (w, τ))
      (Ioo (0 : ℝ) (ζ : ℝ)) volume := h2w_eq.symm ▸ hm_ζ.integral_prod_left
  have hw_expand : ∫ w in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - w) * h w =
      (∫ w in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - w) * u.bottomEdge 0 w) +
        (t : ℝ) * (∫ w in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - w) * u.bottomEdge 1 w) +
        ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
          ((ζ : ℝ) - q.1) * ((t : ℝ) - q.2) * u.mixedDeriv q := by
    have hcongr : ∀ w, ((ζ : ℝ) - w) * h w =
        (((ζ : ℝ) - w) * u.bottomEdge 0 w + (t : ℝ) * (((ζ : ℝ) - w) * u.bottomEdge 1 w)) +
          ((ζ : ℝ) - w) * ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (w, τ) :=
      fun w ↦ by dsimp only [h]; ring
    have hprod_eq : ∫ w in Ioo (0 : ℝ) (ζ : ℝ),
          ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((ζ : ℝ) - w) * (((t : ℝ) - τ) * u.mixedDeriv (w, τ)) =
        ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
          ((ζ : ℝ) - q.1) * ((t : ℝ) - q.2) * u.mixedDeriv q := by
      rw [μ₂'_restrict_rect ζ t, ← integral_prod _ hm_ζ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by ring)
    rw [integral_congr_ae (Filter.Eventually.of_forall hcongr),
      integral_add h01w h2w, integral_add h0w h1w, integral_const_mul, h2w_eq, hprod_eq]
  rw [hint_sp2, hw_expand, spatialDeriv1CLM_apply, spatialDeriv1CLM_apply]
  simp only [A₂, spatialDeriv2CLM_apply, Ioo_self, empty_prod, Measure.restrict_empty,
    integral_zero_measure]
  ring

private lemma eval_biv32_eq_integral_space1 (u : BivariateTaylorSobolevSpace 3 2)
    (ζ t : Icc (0 : ℝ) 1) :
    u (ζ, t) =
      u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) +
        ∫ r in (0 : ℝ)..(ζ : ℝ), spatialDeriv1CLM u (clampUnit' r, t) := by
  rw [eval_biv32_eq_double_integral_space2 u ζ t]
  congr 1
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le ζ.2.1] at hr
  have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ζ.2.2⟩
  rw [clampUnit'_of_mem hr_mem, spatialDeriv1CLM_eq_add_integral u ⟨r, hr_mem⟩ t]
  have h0 : spatialDeriv1CLM u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
      u.cornerJet (1, 0) + (t : ℝ) * u.cornerJet (1, 1) +
        ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 1 τ := by
    rw [spatialDeriv1CLM_apply]
    simp only [Ioo_self, empty_prod, Measure.restrict_empty, integral_zero_measure]
    ring
  rw [h0]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr.1] at hs
  have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hr_mem.2⟩
  simp only [hs_mem, ↓reduceDIte, clampUnit'_of_mem hs_mem]

/-- Interior first spatial differentiability: for any $u \in \mathcal{W}_2^{(3, 2)}([0, 1]^2)$,
$\zeta \in (0, 1)$, $t \in [0, 1]$, and any $F : \mathbb{R} \to \mathbb{R}$ matching
$s \mapsto u(s, t)$ on $[0, 1]$, $F$ has derivative `spatialDeriv1CLM u (ζ, t)` at $\zeta$. -/
theorem hasDerivAt_eval_space1 (u : BivariateTaylorSobolevSpace 3 2)
    {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) {F : ℝ → ℝ}
    (hF : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), F s = u (⟨s, hs⟩, t)) :
    HasDerivAt F (spatialDeriv1CLM u (⟨ζ, Ioo_subset_Icc_self hζ⟩, t)) ζ := by
  let g₁ : ℝ → ℝ := fun r ↦ spatialDeriv1CLM u (clampUnit' r, t)
  have hg₁_cont : Continuous g₁ :=
    (continuous_coe_biv 1 1 (spatialDeriv1CLM u)).comp
      (continuous_clampUnit'.prodMk continuous_const)
  have hftc := (intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable 0 ζ)
    hg₁_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg₁_cont.continuousAt).const_add
      (u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t))
  have hEq : F =ᶠ[𝓝 ζ]
      fun x ↦ u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) + ∫ r in (0 : ℝ)..x, g₁ r := by
    filter_upwards [Ioo_mem_nhds hζ.1 hζ.2] with x hx
    rw [hF x (Ioo_subset_Icc_self hx),
      eval_biv32_eq_integral_space1 u ⟨x, Ioo_subset_Icc_self hx⟩ t]
  have hg₁ζ : g₁ ζ = spatialDeriv1CLM u (⟨ζ, Ioo_subset_Icc_self hζ⟩, t) := by
    dsimp only [g₁]; rw [clampUnit'_of_mem (Ioo_subset_Icc_self hζ)]
  exact hg₁ζ ▸ (by simpa using hftc : HasDerivAt _ (g₁ ζ) ζ).congr_of_eventuallyEq hEq

/-- On smooth tensor products `f ⊗ g` with $f \in C^3([0, 1])$, `spatialDeriv1CLM` evaluates to
$f'(\zeta) g(t)$. -/
theorem spatialDeriv1CLM_tensorProd_ofContDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc (0 : ℝ) 1)) (g : TaylorSobolevSpace 2 0 1)
    (ζ t : Icc (0 : ℝ) 1) :
    spatialDeriv1CLM (tensorProd (ofContDiffOn 3 0 1 f hf) g) (ζ, t) =
      iteratedDerivWithin 1 f (Icc (0 : ℝ) 1) (ζ : ℝ) * g t := by
  let L : ℝ → ℝ := fun r ↦
    spatialDeriv1CLM (tensorProd (ofContDiffOn 3 0 1 f hf) g) (clampUnit' r, t)
  let R : ℝ → ℝ := fun r ↦ iteratedDerivWithin 1 f (Icc (0 : ℝ) 1) r * g t
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) :=
    ((continuous_coe_biv 1 1 _).comp (continuous_clampUnit'.prodMk continuous_const)).continuousOn
  have hR_cont : ContinuousOn R (Icc (0 : ℝ) 1) :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc zero_lt_one)).mul
      continuousOn_const
  have hEq := eqOn_Icc_of_eqOn_Ioo' hL_cont hR_cont fun r hr ↦ by
    have hmem : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
    have hd1 := hasDerivAt_eval_space1 (tensorProd (ofContDiffOn 3 0 1 f hf) g) hr t
      (F := fun s ↦ f s * g t) fun s hs ↦ by rw [tensorProd_apply, ofContDiffOn_apply]
    have hf_da : HasDerivAt f (derivWithin f (Icc (0 : ℝ) 1) r) r := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
      exact ((hf.differentiableOn (by norm_num) r hmem).differentiableAt
        (Icc_mem_nhds hr.1 hr.2)).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ f s * g t)
        (iteratedDerivWithin 1 f (Icc (0 : ℝ) 1) r * g t) r := by
      rw [iteratedDerivWithin_one]; exact hf_da.mul_const (g t)
    dsimp only [L, R]; rw [clampUnit'_of_mem hmem]; exact hd1.unique hd2
  simpa only [L, R, clampUnit'_of_mem ζ.2] using hEq ζ.2

end SpatialDeriv1

/-! ### Fourier Sine Modes and Unconditional Parabolic Injectivity -/

section Injectivity

private def sineMode (u : BivariateTaylorSobolevSpace 3 2) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ ζ in (0 : ℝ)..1, u (clampUnit' ζ, clampUnit' t) * Real.sin (((n : ℝ) + 1) * π * ζ)

private lemma continuous_sineMode (u : BivariateTaylorSobolevSpace 3 2) (n : ℕ) :
    Continuous (sineMode u n) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t ζ ↦ u (clampUnit' ζ, clampUnit' t) * Real.sin (((n : ℝ) + 1) * π * ζ)) ?_ 0 1
  exact ((continuous_coe_biv 3 2 u).comp
    ((continuous_clampUnit'.comp continuous_snd).prodMk
      (continuous_clampUnit'.comp continuous_fst))).mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_snd))

private lemma sineMode_zero_of_dirichlet (u : bivDirichletSubmodule32) (n : ℕ) :
    sineMode u.1 n 0 = 0 := by
  have hub := (mem_bivDirichletSubmodule32_iff.mp u.2).2.2
  rw [sineMode, clampUnit'_of_mem (left_mem_Icc.mpr zero_le_one)]
  simp_rw [hub (clampUnit' _), zero_mul]
  exact intervalIntegral.integral_zero

private lemma hasDerivAt_sineMode (u : BivariateTaylorSobolevSpace 3 2) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (sineMode u n)
      (∫ ζ in (0 : ℝ)..1, timeDerivCLM u (clampUnit' ζ, clampUnit' t) *
        Real.sin (((n : ℝ) + 1) * π * ζ)) t := by
  let g : ℝ → ℝ → ℝ := fun ζ s ↦
    timeDerivCLM u (clampUnit' ζ, clampUnit' s) * Real.sin (((n : ℝ) + 1) * π * ζ)
  have hg_cont : Continuous g.uncurry :=
    ((continuous_coe_biv 1 1 (timeDerivCLM u)).comp
      ((continuous_clampUnit'.comp continuous_fst).prodMk
        (continuous_clampUnit'.comp continuous_snd))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
  have hswap_cont : Continuous (fun s ↦ ∫ ζ in (0 : ℝ)..1, g ζ s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s ζ ↦ g ζ s) (hg_cont.comp continuous_swap) 0 1
  let F : ℝ → ℝ := fun s ↦ sineMode u n 0 + ∫ r in (0 : ℝ)..s, ∫ ζ in (0 : ℝ)..1, g ζ r
  have hF_deriv : HasDerivAt F (∫ ζ in (0 : ℝ)..1, g ζ t) t := by
    simpa [F] using (intervalIntegral.integral_hasDerivAt_right (hswap_cont.intervalIntegrable 0 t)
      hswap_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hswap_cont.continuousAt).const_add
        (sineMode u n 0)
  refine hF_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hint_prod : Integrable g.uncurry
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) s))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2.le)))
  have hfub : ∫ r in (0 : ℝ)..s, ∫ ζ in (0 : ℝ)..1, g ζ r =
      ∫ ζ in (0 : ℝ)..1, ∫ r in (0 : ℝ)..s, g ζ r := by
    simp only [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hs.1.le]
    exact (MeasureTheory.integral_integral_swap hint_prod).symm
  dsimp only [F, sineMode]
  have hint_u0 : IntervalIntegrable
      (fun ζ ↦ u (clampUnit' ζ, clampUnit' 0) * Real.sin (((n : ℝ) + 1) * π * ζ))
      volume 0 1 :=
    (Continuous.mul
      ((continuous_coe_biv 3 2 u).comp (continuous_clampUnit'.prodMk continuous_const))
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [hfub, ← intervalIntegral.integral_add hint_u0
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := g) hg_cont 0
      s).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
  rw [uIcc_of_le zero_le_one] at hζ
  rw [clampUnit'_of_mem hζ, clampUnit'_of_mem hs_cc,
    clampUnit'_of_mem (left_mem_Icc.mpr zero_le_one),
    eval_biv32_eq_integral_timeDeriv u ⟨ζ, hζ⟩ ⟨s, hs_cc⟩]
  have hinner : ∫ r in (0 : ℝ)..s, g ζ r =
      (∫ τ in (0 : ℝ)..s,
        if hτ : τ ∈ Icc (0 : ℝ) 1 then timeDerivCLM u (⟨ζ, hζ⟩, ⟨τ, hτ⟩) else 0) *
        Real.sin (((n : ℝ) + 1) * π * ζ) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs.1.le] at hτ
    have hτ_cc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hs.2.le⟩
    simp only [g, hτ_cc, ↓reduceDIte, clampUnit'_of_mem hζ, clampUnit'_of_mem hτ_cc]
  rw [hinner]; ring

private lemma integral_spatialDeriv2_mul_sin (u : bivDirichletSubmodule32) (n : ℕ)
    (t : Icc (0 : ℝ) 1) :
    ∫ ζ in (0 : ℝ)..1,
        spatialDeriv2CLM u.1 (clampUnit' ζ, t) * Real.sin (((n : ℝ) + 1) * π * ζ) =
      -(((n : ℝ) + 1) * π) ^ 2 * sineMode u.1 n (t : ℝ) := by
  let ω : ℝ := ((n : ℝ) + 1) * π
  obtain ⟨G, g₁, hG_deriv, hg₁_deriv, hG_eq⟩ := exists_hasDerivAt_eval_space2 u.1 t
  obtain ⟨hu0, hu1, _⟩ := mem_bivDirichletSubmodule32_iff.mp u.2
  have hG0 : G 0 = 0 := by rw [hG_eq ⟨0, left_mem_Icc.mpr zero_le_one⟩, hu0 t]
  have hG1 : G 1 = 0 := by rw [hG_eq ⟨1, right_mem_Icc.mpr zero_le_one⟩, hu1 t]
  have hsin0 : Real.sin (ω * 0) = 0 := by simp
  have hsin1 : Real.sin (ω * 1) = 0 := by
    simpa [ω, Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (n + 1)
  let g₂ : ℝ → ℝ := fun x ↦ spatialDeriv2CLM u.1 (clampUnit' x, t)
  have hg₂_cont : Continuous g₂ :=
    (continuous_coe_biv 1 1 (spatialDeriv2CLM u.1)).comp
      (continuous_clampUnit'.prodMk continuous_const)
  have hg₁_cont : ContinuousOn g₁ (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun x hx ↦ (hg₁_deriv x hx).continuousAt.continuousWithinAt
  have hsin_d : ∀ x : ℝ, HasDerivAt (fun y ↦ Real.sin (ω * y)) (ω * Real.cos (ω * x)) x :=
    fun x ↦ ((Real.hasDerivAt_sin (ω * x)).comp x
      ((hasDerivAt_id' x).const_mul ω)).congr_deriv (by ring)
  have hcos_d : ∀ x : ℝ, HasDerivAt (fun y ↦ Real.cos (ω * y)) (-ω * Real.sin (ω * x)) x :=
    fun x ↦ ((Real.hasDerivAt_cos (ω * x)).comp x
      ((hasDerivAt_id' x).const_mul ω)).congr_deriv (by ring)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g₁) (u' := g₂) (v := fun y ↦ Real.sin (ω * y)) (v' := fun y ↦ ω * Real.cos (ω * y))
    (a := 0) (b := 1)
    (fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      simpa only [g₂, clampUnit'_of_mem hx] using hg₁_deriv x hx)
    (fun x _ ↦ hsin_d x)
    (hg₂_cont.intervalIntegrable 0 1)
    ((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := G) (u' := g₁) (v := fun y ↦ Real.cos (ω * y)) (v' := fun y ↦ -ω * Real.sin (ω * y))
    (a := 0) (b := 1)
    (fun x _ ↦ hG_deriv x)
    (fun x _ ↦ hcos_d x)
    hg₁_cont.intervalIntegrable
    ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
  rw [hsin1, hsin0, mul_zero, mul_zero, sub_self, zero_sub] at hibp1
  rw [hG1, hG0, zero_mul, zero_mul, sub_self, zero_sub] at hibp2
  have hpull1 : ∫ x in (0 : ℝ)..1, g₁ x * (ω * Real.cos (ω * x)) =
      ω * ∫ x in (0 : ℝ)..1, g₁ x * Real.cos (ω * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hpull2 : ∫ x in (0 : ℝ)..1, G x * (-ω * Real.sin (ω * x)) =
      -ω * sineMode u.1 n (t : ℝ) := by
    rw [sineMode, clampUnit'_of_mem t.2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [clampUnit'_of_mem hx, ← hG_eq ⟨x, hx⟩]; dsimp only [ω]; ring
  rw [hpull1] at hibp1
  rw [hpull2] at hibp2
  change ∫ x in (0 : ℝ)..1, g₂ x * Real.sin (ω * x) = -ω ^ 2 * sineMode u.1 n (t : ℝ)
  linear_combination hibp1 - ω * hibp2

private lemma eq_zero_of_sine_integral_eq_zero {f : Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f)
    (hsin : ∀ n : ℕ,
      ∫ ζ in (0 : ℝ)..1, f (clampUnit' ζ) * Real.sin (((n : ℝ) + 1) * π * ζ) = 0) :
    ∀ ζ : Icc (0 : ℝ) 1, f ζ = 0 := by
  have htrig : ∀ k n : ℕ,
      ∫ ζ in (0 : ℝ)..1,
        f (clampUnit' ζ) * (Real.sin (((n : ℝ) + 1) * π * ζ) * Real.cos (π * ζ) ^ k) = 0 := by
    intro k
    induction k with
    | zero => intro n; simpa using hsin n
    | succ k ih =>
      intro n
      cases n with
      | zero =>
        have hid : ∀ ζ : ℝ, f (clampUnit' ζ) *
              (Real.sin (((0 : ℕ) + 1 : ℝ) * π * ζ) * Real.cos (π * ζ) ^ (k + 1)) =
            (1 / 2 : ℝ) * (f (clampUnit' ζ) *
              (Real.sin (((1 : ℕ) + 1 : ℝ) * π * ζ) * Real.cos (π * ζ) ^ k)) := fun ζ ↦ by
          have h2 : Real.sin (((1 : ℕ) + 1 : ℝ) * π * ζ) =
              2 * Real.sin (π * ζ) * Real.cos (π * ζ) := by
            rw [show ((1 : ℕ) + 1 : ℝ) * π * ζ = 2 * (π * ζ) by push_cast; ring, Real.sin_two_mul]
          rw [show ((0 : ℕ) + 1 : ℝ) * π * ζ = π * ζ by push_cast; ring, h2, pow_succ]; ring
        simp_rw [hid]
        rw [intervalIntegral.integral_const_mul, ih 1, mul_zero]
      | succ m =>
        have hid : ∀ ζ : ℝ, f (clampUnit' ζ) *
              (Real.sin (((m + 1 : ℕ) + 1 : ℝ) * π * ζ) * Real.cos (π * ζ) ^ (k + 1)) =
            (1 / 2 : ℝ) * (f (clampUnit' ζ) *
              (Real.sin (((m + 2 : ℕ) + 1 : ℝ) * π * ζ) * Real.cos (π * ζ) ^ k) +
              f (clampUnit' ζ) *
              (Real.sin (((m : ℕ) + 1 : ℝ) * π * ζ) * Real.cos (π * ζ) ^ k)) := fun ζ ↦ by
          have hadd : Real.sin (((m + 2 : ℕ) + 1 : ℝ) * π * ζ) +
                Real.sin (((m : ℕ) + 1 : ℝ) * π * ζ) =
              2 * Real.sin (((m + 1 : ℕ) + 1 : ℝ) * π * ζ) * Real.cos (π * ζ) := by
            have ha : ((m + 2 : ℕ) + 1 : ℝ) * π * ζ =
                (((m + 1 : ℕ) + 1 : ℝ) * π * ζ) + π * ζ := by push_cast; ring
            have hb : ((m : ℕ) + 1 : ℝ) * π * ζ =
                (((m + 1 : ℕ) + 1 : ℝ) * π * ζ) - π * ζ := by push_cast; ring
            rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
          rw [pow_succ]; linear_combination -(1 / 2 : ℝ) * f (clampUnit' ζ) *
            Real.cos (π * ζ) ^ k * hadd
        have hint1 : IntervalIntegrable (fun ζ ↦ f (clampUnit' ζ) *
            (Real.sin (((m + 2 : ℕ) + 1 : ℝ) * π * ζ) * Real.cos (π * ζ) ^ k)) volume 0 1 :=
          ((hf.comp continuous_clampUnit').mul
            ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
              ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow k))
            ).intervalIntegrable 0 1
        have hint2 : IntervalIntegrable (fun ζ ↦ f (clampUnit' ζ) *
            (Real.sin (((m : ℕ) + 1 : ℝ) * π * ζ) * Real.cos (π * ζ) ^ k)) volume 0 1 :=
          ((hf.comp continuous_clampUnit').mul
            ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
              ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow k))
            ).intervalIntegrable 0 1
        simp_rw [hid]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
          ih (m + 2), ih m, add_zero, mul_zero]
  let cMap : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun ζ ↦ Real.cos (π * (ζ : ℝ)),
      Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)⟩
  let A : Subalgebra ℝ C(Icc (0 : ℝ) 1, ℝ) := (Polynomial.aeval cMap).range
  have hA_orth : ∀ h ∈ A,
      ∫ ζ in (0 : ℝ)..1, f (clampUnit' ζ) * Real.sin (π * ζ) * h (clampUnit' ζ) = 0 := by
    rintro h ⟨P, rfl⟩
    change ∫ ζ in (0 : ℝ)..1,
      f (clampUnit' ζ) * Real.sin (π * ζ) * (Polynomial.aeval cMap P) (clampUnit' ζ) = 0
    have hval : ∀ ζ : ℝ, (Polynomial.aeval cMap P) (clampUnit' ζ) =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (cMap (clampUnit' ζ)) ^ k := fun ζ ↦ by
      rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_eq_sum_range]
      simp [ContinuousMap.coe_sum, ContinuousMap.coe_pow]
    have hterm : ∀ ζ ∈ uIcc (0 : ℝ) 1,
        f (clampUnit' ζ) * Real.sin (π * ζ) * (Polynomial.aeval cMap P) (clampUnit' ζ) =
          ∑ k ∈ Finset.range (P.natDegree + 1),
            P.coeff k * (f (clampUnit' ζ) * (Real.sin (((0 : ℕ) + 1 : ℝ) * π * ζ) *
              Real.cos (π * ζ) ^ k)) := fun ζ hζ ↦ by
      rw [uIcc_of_le zero_le_one] at hζ
      rw [hval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcl : (clampUnit' ζ : ℝ) = ζ := congrArg Subtype.val (clampUnit'_of_mem hζ)
      simp only [cMap, ContinuousMap.coe_mk, hcl, Nat.cast_zero, zero_add, one_mul]; ring
    rw [intervalIntegral.integral_congr hterm, intervalIntegral.integral_finsetSum]
    · exact Finset.sum_eq_zero fun k _ ↦ by
        rw [intervalIntegral.integral_const_mul, htrig k 0, mul_zero]
    · intro k _
      exact (Continuous.mul continuous_const ((hf.comp continuous_clampUnit').mul
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow k)))
        ).intervalIntegrable 0 1
  have hcMap_mem : cMap ∈ A := ⟨Polynomial.X, Polynomial.aeval_X cMap⟩
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    refine ⟨⇑cMap, ⟨cMap, hcMap_mem, rfl⟩, fun heq ↦ hxy (Subtype.ext ?_)⟩
    have hx_mem : π * (x : ℝ) ∈ Icc 0 π :=
      ⟨mul_nonneg Real.pi_pos.le x.2.1, mul_le_of_le_one_right Real.pi_pos.le x.2.2⟩
    have hy_mem : π * (y : ℝ) ∈ Icc 0 π :=
      ⟨mul_nonneg Real.pi_pos.le y.2.1, mul_le_of_le_one_right Real.pi_pos.le y.2.2⟩
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.strictAntiOn_cos.injOn hx_mem hy_mem heq)
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let fMap : C(Icc (0 : ℝ) 1, ℝ) := ⟨f, hf⟩
  have hfsin_cont : Continuous (fun ζ : ℝ ↦ f (clampUnit' ζ) * Real.sin (π * ζ)) :=
    (hf.comp continuous_clampUnit').mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfsin_cont.continuousOn
  have hM_nn : 0 ≤ max M 1 := le_max_of_le_right zero_le_one
  have hsq_zero : ∫ ζ in (0 : ℝ)..1, (f (clampUnit' ζ)) ^ 2 * Real.sin (π * ζ) = 0 := by
    by_contra hne
    set I := ∫ ζ in (0 : ℝ)..1, (f (clampUnit' ζ)) ^ 2 * Real.sin (π * ζ)
    have hI_pos : 0 < |I| := abs_pos.mpr hne
    have hmem_cl : fMap ∈ closure (A : Set C(Icc (0 : ℝ) 1, ℝ)) := by
      change fMap ∈ (A.topologicalClosure : Set C(Icc (0 : ℝ) 1, ℝ))
      rw [htop]; trivial
    obtain ⟨h, hhA, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl (|I| / (2 * max M 1))
      (div_pos hI_pos (by positivity))
    rw [dist_eq_norm] at hdist
    have hdiff : I = ∫ ζ in (0 : ℝ)..1,
        f (clampUnit' ζ) * Real.sin (π * ζ) * (f (clampUnit' ζ) - h (clampUnit' ζ)) := by
      have hint1 : IntervalIntegrable
          (fun ζ ↦ (f (clampUnit' ζ)) ^ 2 * Real.sin (π * ζ)) volume 0 1 :=
        (((hf.comp continuous_clampUnit').pow 2).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable
          (fun ζ ↦ f (clampUnit' ζ) * Real.sin (π * ζ) * h (clampUnit' ζ)) volume 0 1 :=
        (hfsin_cont.mul (h.continuous.comp continuous_clampUnit')).intervalIntegrable 0 1
      have hcongr : ∀ ζ : ℝ,
          f (clampUnit' ζ) * Real.sin (π * ζ) * (f (clampUnit' ζ) - h (clampUnit' ζ)) =
            (f (clampUnit' ζ)) ^ 2 * Real.sin (π * ζ) -
              f (clampUnit' ζ) * Real.sin (π * ζ) * h (clampUnit' ζ) := fun _ ↦ by ring
      simp_rw [hcongr]
      rw [intervalIntegral.integral_sub hint1 hint2, hA_orth h hhA, sub_zero]
    have hbound : |I| ≤ max M 1 * ‖fMap - h‖ := by
      rw [hdiff, intervalIntegral.integral_of_le zero_le_one]
      have hvol : volume (Ioc (0 : ℝ) 1) < ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      have hle := norm_setIntegral_le_of_norm_le_const (C := max M 1 * ‖fMap - h‖) hvol
        fun ζ hζ ↦ by
        have hζ_cc : ζ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hζ
        rw [Real.norm_eq_abs, abs_mul]
        have h10 : |f (clampUnit' ζ) * Real.sin (π * ζ)| ≤ M := by
          simpa only [Real.norm_eq_abs] using hM ζ hζ_cc
        have h1 : |f (clampUnit' ζ) * Real.sin (π * ζ)| ≤ max M 1 := h10.trans (le_max_left _ _)
        have h2 : |f (clampUnit' ζ) - h (clampUnit' ζ)| ≤ ‖fMap - h‖ := by
          simpa [fMap, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (fMap - h)
            (clampUnit' ζ)
        exact mul_le_mul h1 h2 (abs_nonneg _) hM_nn
      simpa [Real.norm_eq_abs, Measure.real, Real.volume_Ioc] using hle
    have hlt : max M 1 * ‖fMap - h‖ < |I| / 2 := by
      have hm_pos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      calc max M 1 * ‖fMap - h‖
          < max M 1 * (|I| / (2 * max M 1)) := mul_lt_mul_of_pos_left hdist hm_pos
        _ = |I| / 2 := by field_simp [hm_pos.ne']
    linarith
  have hEq_oo : EqOn (fun x ↦ f (clampUnit' x)) (fun _ ↦ 0) (Ioo (0 : ℝ) 1) := fun x hx ↦ by
    by_contra hfx
    have hpos_x : 0 < (f (clampUnit' x)) ^ 2 * Real.sin (π * x) :=
      mul_pos (sq_pos_of_ne_zero hfx)
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
          (by nlinarith [Real.pi_pos, hx.2]))
    have hpos_int : 0 < ∫ ζ in (0 : ℝ)..1, (f (clampUnit' ζ)) ^ 2 * Real.sin (π * ζ) :=
      intervalIntegral.integral_pos zero_lt_one
        ((((hf.comp continuous_clampUnit').pow 2).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn)
        (fun ζ hζ ↦ mul_nonneg (sq_nonneg _)
          (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hζ.1.le)
            (mul_le_of_le_one_right Real.pi_pos.le hζ.2)))
        ⟨x, Ioo_subset_Icc_self hx, hpos_x⟩
    linarith
  have hEq_cc := eqOn_Icc_of_eqOn_Ioo' (f := fun x ↦ f (clampUnit' x)) (g := fun _ ↦ 0)
    (hf.comp continuous_clampUnit').continuousOn continuousOn_const hEq_oo
  intro ζ
  have hζ : f (clampUnit' (ζ : ℝ)) = 0 := hEq_cc ζ.2
  rwa [clampUnit'_of_mem ζ.2] at hζ

/-- **Unconditional injectivity of `classicalParabolicDirichletCLM`**: for all real parameters
$\kappa, \beta, \gamma \in \mathbb{R}$, the classical parabolic operator
$w \mapsto w_t - \kappa w_{\zeta\zeta} + \gamma \beta w$ is injective on
$\mathcal{W}_{2, \mathrm{Dir}}^{(3, 2)}([0, 1]^2)$. -/
theorem injective_classicalParabolicDirichletCLM (κ β γ : ℝ) :
    Function.Injective (classicalParabolicDirichletCLM κ β γ) := by
  intro u₁ u₂ huv
  apply sub_eq_zero.mp
  set u : bivDirichletSubmodule32 := u₁ - u₂
  have hu : classicalParabolicDirichletCLM κ β γ u = 0 := by
    rw [show u = u₁ - u₂ from rfl, ContinuousLinearMap.map_sub, huv, sub_self]
  have hpt : ∀ (ζ t : Icc (0 : ℝ) 1),
      timeDerivCLM u.1 (ζ, t) - κ * spatialDeriv2CLM u.1 (ζ, t) + γ * β * u.1 (ζ, t) = 0 :=
    fun ζ t ↦ by
      have h := congrArg (fun v : BivariateTaylorSobolevSpace 1 1 ↦ v (ζ, t)) hu
      rwa [classicalParabolicDirichletCLM_apply, RKHS.coe_zero, Pi.zero_apply] at h
  have hm_zero : ∀ (n : ℕ) (t : Icc (0 : ℝ) 1), sineMode u.1 n (t : ℝ) = 0 := fun n t ↦ by
    let ω : ℝ := ((n : ℝ) + 1) * π
    let lam : ℝ := κ * ω ^ 2 + γ * β
    let H : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * sineMode u.1 n s
    have hH_cont : Continuous H :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_sineMode u.1 n)
    have hH_zero : H 0 = 0 := by simp [H, sineMode_zero_of_dirichlet u n]
    have hH_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt H 0 s := fun s hs ↦ by
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
      have hode : (∫ ζ in (0 : ℝ)..1,
            timeDerivCLM u.1 (clampUnit' ζ, clampUnit' s) * Real.sin (ω * ζ)) +
          lam * sineMode u.1 n s = 0 := by
        have hint_td : IntervalIntegrable
            (fun ζ ↦ timeDerivCLM u.1 (clampUnit' ζ, clampUnit' s) * Real.sin (ω * ζ))
            volume 0 1 :=
          (((continuous_coe_biv 1 1 (timeDerivCLM u.1)).comp
            (continuous_clampUnit'.prodMk continuous_const)).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        have hint_sp : IntervalIntegrable
            (fun ζ ↦ spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨s, hs_cc⟩) * Real.sin (ω * ζ))
            volume 0 1 :=
          (((continuous_coe_biv 1 1 (spatialDeriv2CLM u.1)).comp
            (continuous_clampUnit'.prodMk continuous_const)).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        have hint_u : IntervalIntegrable
            (fun ζ ↦ u.1 (clampUnit' ζ, ⟨s, hs_cc⟩) * Real.sin (ω * ζ))
            volume 0 1 :=
          (((continuous_coe_biv 3 2 u.1).comp
            (continuous_clampUnit'.prodMk continuous_const)).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        have hint0 : ∫ ζ in (0 : ℝ)..1,
            (timeDerivCLM u.1 (clampUnit' ζ, ⟨s, hs_cc⟩) -
              κ * spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨s, hs_cc⟩) +
              γ * β * u.1 (clampUnit' ζ, ⟨s, hs_cc⟩)) * Real.sin (ω * ζ) = 0 := by
          simp_rw [hpt (clampUnit' _) ⟨s, hs_cc⟩, zero_mul]
          exact intervalIntegral.integral_zero
        have hexp : ∀ ζ : ℝ,
            (timeDerivCLM u.1 (clampUnit' ζ, ⟨s, hs_cc⟩) -
              κ * spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨s, hs_cc⟩) +
              γ * β * u.1 (clampUnit' ζ, ⟨s, hs_cc⟩)) * Real.sin (ω * ζ) =
            (timeDerivCLM u.1 (clampUnit' ζ, ⟨s, hs_cc⟩) * Real.sin (ω * ζ) -
              κ * (spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨s, hs_cc⟩) * Real.sin (ω * ζ))) +
              γ * β * (u.1 (clampUnit' ζ, ⟨s, hs_cc⟩) * Real.sin (ω * ζ)) := fun _ ↦ by ring
        simp_rw [hexp] at hint0
        rw [clampUnit'_of_mem hs_cc] at hint_td ⊢
        rw [intervalIntegral.integral_add (hint_td.sub (hint_sp.const_mul κ))
          (hint_u.const_mul (γ * β)),
          intervalIntegral.integral_sub hint_td (hint_sp.const_mul κ),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_spatialDeriv2_mul_sin u n ⟨s, hs_cc⟩] at hint0
        have hsm : ∫ ζ in (0 : ℝ)..1, u.1 (clampUnit' ζ, ⟨s, hs_cc⟩) * Real.sin (ω * ζ) =
            sineMode u.1 n s := by rw [sineMode, clampUnit'_of_mem hs_cc]
        rw [hsm] at hint0; dsimp only [lam, ω] at hint0 ⊢; linarith
      have hexp_d : HasDerivAt (fun r ↦ Real.exp (lam * r)) (lam * Real.exp (lam * s)) s :=
        ((Real.hasDerivAt_exp (lam * s)).comp s
          ((hasDerivAt_id' s).const_mul lam)).congr_deriv (by ring)
      have hprod := hexp_d.mul (hasDerivAt_sineMode u.1 n hs)
      refine hprod.congr_deriv ?_
      dsimp only [ω] at hode; linear_combination Real.exp (lam * s) * hode
    have hHt : H (t : ℝ) = 0 := by
      rcases eq_or_lt_of_le t.2.1 with h0 | ht_pos
      · rw [← h0, hH_zero]
      · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope H
          (fun _ ↦ (0 : ℝ)) ht_pos
          hH_cont.continuousOn fun x hx ↦ hH_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 t.2.2⟩
        simp only [hH_zero, sub_zero] at hslope
        exact (div_eq_zero_iff.mp hslope.symm).resolve_right ht_pos.ne'
    exact (mul_eq_zero.mp hHt).resolve_left (Real.exp_ne_zero _)
  apply Subtype.ext; apply RKHS.ext
  rintro ⟨ζ, t⟩
  have hf_zero := eq_zero_of_sine_integral_eq_zero
    (f := fun x ↦ u.1 (x, t))
    ((continuous_coe_biv 3 2 u.1).comp (continuous_id.prodMk continuous_const))
    (fun n ↦ by simpa [sineMode, clampUnit'_of_mem t.2] using hm_zero n t)
  simpa using hf_zero ζ

private lemma eqOn_zero_of_volterra_rpow {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) {m : ℝ → ℝ}
    (hm_cont : ContinuousOn m (Icc (0 : ℝ) 1))
    (hvol : ∀ t ∈ Icc (0 : ℝ) 1,
      |m t| ≤ C * riemannLiouvilleIntegral α 0 (fun s ↦ |m s|) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, m t = 0 := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  let R : ℝ := max 1 ((2 * (C + 1) / Real.Gamma (α + 1)) ^ (1 / α))
  let N : ℕ := ⌈R⌉₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_gt : R < (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil R]
  have hR_ge1 : (1 : ℝ) ≤ R := le_max_left _ _
  have hq_lt : C * (1 / (N : ℝ)) ^ α / Real.Gamma (α + 1) < 1 / 2 := by
    have hbase_pos : 0 < 2 * (C + 1) / Real.Gamma (α + 1) := by positivity
    have hRα : 2 * (C + 1) / Real.Gamma (α + 1) ≤ R ^ α := by
      have h1 : (2 * (C + 1) / Real.Gamma (α + 1)) ^ (1 / α) ≤ R := le_max_right _ _
      have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hbase_pos _).le h1 hα.le
      rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h2
    have hNα : R ^ α < (N : ℝ) ^ α :=
      Real.rpow_lt_rpow (zero_le_one.trans hR_ge1) hN_gt hα
    have hprod_gt : 2 * (C + 1) < (N : ℝ) ^ α * Real.Gamma (α + 1) := by
      have hstrict : R ^ α * Real.Gamma (α + 1) < (N : ℝ) ^ α * Real.Gamma (α + 1) :=
        mul_lt_mul_of_pos_right hNα hG
      linarith [(div_le_iff₀ hG).mp hRα]
    have hNα_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
    have hrew : C * (1 / (N : ℝ)) ^ α / Real.Gamma (α + 1) =
        C / ((N : ℝ) ^ α * Real.Gamma (α + 1)) := by
      rw [one_div, Real.inv_rpow hN_pos.le]
      field_simp [hNα_pos.ne', hG.ne']
    rw [hrew, div_lt_div_iff₀ (mul_pos hNα_pos hG) zero_lt_two]
    linarith
  have hstep : ∀ k : ℕ, k ≤ N → ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)), m t = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ t ht
      rw [Nat.cast_zero, zero_div] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      have h0 := hvol 0 ⟨le_rfl, zero_le_one⟩
      rw [riemannLiouvilleIntegral_same, mul_zero] at h0
      exact abs_nonpos_iff.mp h0
    | succ k ih =>
      intro hk1
      have hk : k ≤ N := Nat.le_of_succ_le hk1
      let a : ℝ := (k : ℝ) / (N : ℝ)
      let b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ha_nn : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hN_pos.le
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le
      have hb_le1 : b ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk1)
      have hcont_ab : ContinuousOn (fun s ↦ |m s|) (Icc a b) :=
        continuous_abs.comp_continuousOn
          (hm_cont.mono fun _ hx ↦ ⟨ha_nn.trans hx.1, hx.2.trans hb_le1⟩)
      obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont_ab
      set M := |m s₀|
      have hM_nn : 0 ≤ M := abs_nonneg _
      have hbound_ab : ∀ t ∈ Icc a b, |m t| ≤ (1 / 2 : ℝ) * M := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hat
        · rw [ih hk a ⟨ha_nn, le_rfl⟩, abs_zero]; positivity
        · have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ha_nn.trans ht.1, ht.2.trans hb_le1⟩
          have hrl_eq : riemannLiouvilleIntegral α 0 (fun s ↦ |m s|) t =
              riemannLiouvilleIntegral α a (fun s ↦ |m s|) t := by
            rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
            have hind : ∀ s ∈ Ioo (0 : ℝ) t,
                (((t - s) ^ (α - 1) / Real.Gamma α) • |m s|) =
                  Set.indicator (Ioo a t)
                    (fun u ↦ ((t - u) ^ (α - 1) / Real.Gamma α) • |m u|) s := fun s hs ↦ by
              by_cases hsa : a < s
              · have hs_at : s ∈ Ioo a t := ⟨hsa, hs.2⟩
                rw [Set.indicator_of_mem hs_at]
              · have hs_nat : s ∉ Ioo a t := fun h ↦ hsa h.1
                rw [Set.indicator_of_notMem hs_nat,
                  ih hk s ⟨hs.1.le, not_lt.mp hsa⟩, abs_zero, smul_zero]
            have hinter : Ioo (0 : ℝ) t ∩ Ioo a t = Ioo a t :=
              Set.inter_eq_right.mpr fun s hs ↦ ⟨ha_nn.trans_lt hs.1, hs.2⟩
            rw [setIntegral_congr_fun measurableSet_Ioo hind,
              setIntegral_indicator measurableSet_Ioo, hinter]
          have hrl_le : riemannLiouvilleIntegral α a (fun s ↦ |m s|) t ≤
              M * (1 / (N : ℝ)) ^ α / Real.Gamma (α + 1) := by
            have h1 := norm_riemannLiouvilleIntegral_le (f := fun s ↦ |m s|) hα hat.le
              (M := M) fun s hs ↦ by
                rw [Real.norm_eq_abs, abs_abs]
                exact hmax ⟨hs.1.le, hs.2.le.trans ht.2⟩
            have hnn := riemannLiouvilleIntegral_nonneg (a := a) (x := t)
              (f := fun s ↦ |m s|) hα fun s _ ↦ abs_nonneg _
            rw [Real.norm_of_nonneg hnn] at h1
            have hsub : t - a ≤ 1 / (N : ℝ) := by
              have hba : b - a = 1 / (N : ℝ) := by
                dsimp only [a, b]; push_cast; ring
              linarith [ht.2]
            exact h1.trans <| div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_pos.mpr hat).le hsub hα.le) hM_nn)
              hG.le
          calc |m t|
              ≤ C * riemannLiouvilleIntegral α 0 (fun s ↦ |m s|) t := hvol t ht01
            _ = C * riemannLiouvilleIntegral α a (fun s ↦ |m s|) t := by rw [hrl_eq]
            _ ≤ C * (M * (1 / (N : ℝ)) ^ α / Real.Gamma (α + 1)) :=
                mul_le_mul_of_nonneg_left hrl_le hC
            _ = (C * (1 / (N : ℝ)) ^ α / Real.Gamma (α + 1)) * M := by ring
            _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hq_lt.le hM_nn
      have hM_zero : M = 0 := by
        have := hbound_ab s₀ hs₀
        linarith
      intro t ht
      by_cases hta : t ≤ a
      · exact ih hk t ⟨ht.1, hta⟩
      · have hle := hbound_ab t ⟨le_of_not_ge hta, ht.2⟩
        rw [hM_zero, mul_zero] at hle
        exact abs_nonpos_iff.mp hle
  intro t ht
  exact hstep N le_rfl t (by rwa [div_self hN_pos.ne'])

private lemma eq_zero_of_fractional_parabolic_pointwise {α : ℝ} (κ β γ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (u : bivDirichletSubmodule32)
    (hpt : ∀ (ζ t : Icc (0 : ℝ) 1),
      riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then timeDerivCLM u.1 (ζ, ⟨s, hs⟩) else 0) (t : ℝ) -
        κ * spatialDeriv2CLM u.1 (ζ, t) + γ * β * u.1 (ζ, t) = 0) :
    u = 0 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hm_zero : ∀ (n : ℕ) (t : Icc (0 : ℝ) 1), sineMode u.1 n (t : ℝ) = 0 := fun n t₀ ↦ by
    let ω : ℝ := ((n : ℝ) + 1) * π
    let lam : ℝ := κ * ω ^ 2 + γ * β
    let d : ℝ → ℝ := fun s ↦
      ∫ ζ in (0 : ℝ)..1, timeDerivCLM u.1 (clampUnit' ζ, clampUnit' s) * Real.sin (ω * ζ)
    have hd_cont : Continuous d := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s ζ ↦ timeDerivCLM u.1 (clampUnit' ζ, clampUnit' s) * Real.sin (ω * ζ)) ?_ 0 1
      exact ((continuous_coe_biv 1 1 (timeDerivCLM u.1)).comp
        ((continuous_clampUnit'.comp continuous_snd).prodMk
          (continuous_clampUnit'.comp continuous_fst))).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
    have hrl_d : ∀ r ∈ Icc (0 : ℝ) 1,
        riemannLiouvilleIntegral (1 - α) 0 d r = -lam * sineMode u.1 n r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · simp [sineMode_zero_of_dirichlet u n]
      · have hint_sp : IntervalIntegrable
            (fun ζ ↦ spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨r, hr⟩) * Real.sin (ω * ζ))
            volume 0 1 :=
          (((continuous_coe_biv 1 1 (spatialDeriv2CLM u.1)).comp
            (continuous_clampUnit'.prodMk continuous_const)).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        have hint_u : IntervalIntegrable
            (fun ζ ↦ u.1 (clampUnit' ζ, ⟨r, hr⟩) * Real.sin (ω * ζ))
            volume 0 1 :=
          (((continuous_coe_biv 3 2 u.1).comp
            (continuous_clampUnit'.prodMk continuous_const)).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        let g : ℝ → ℝ → ℝ := fun ζ s ↦
          ((r - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
            (timeDerivCLM u.1 (clampUnit' ζ, clampUnit' s) * Real.sin (ω * ζ))
        have htd_sin_cont : Continuous
            (fun p : ℝ × ℝ ↦ timeDerivCLM u.1 (clampUnit' p.1, clampUnit' p.2) *
              Real.sin (ω * p.1)) :=
          ((continuous_coe_biv 1 1 (timeDerivCLM u.1)).comp
            ((continuous_clampUnit'.comp continuous_fst).prodMk
              (continuous_clampUnit'.comp continuous_snd))).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
        obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          htd_sin_cont.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        have hkern_ii : IntervalIntegrable (fun s : ℝ ↦ (r - s) ^ ((1 - α) - 1)) volume 0 r := by
          simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
            (r := (1 - α) - 1) (by linarith)).comp_sub_left r).symm
        have hkern_int : IntegrableOn
            (fun s : ℝ ↦ (max B 0 / Real.Gamma (1 - α)) * (r - s) ^ ((1 - α) - 1))
            (Ioo (0 : ℝ) r) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr0.le).mp hkern_ii).const_mul _
        have hg_prod : Integrable g.uncurry
            ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) r))) := by
          have hdom : Integrable
              (fun p : ℝ × ℝ ↦ (1 : ℝ) *
                ((max B 0 / Real.Gamma (1 - α)) * (r - p.2) ^ ((1 - α) - 1)))
              ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) r))) :=
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mul_prod
              hkern_int
          have hmeas : AEStronglyMeasurable g.uncurry
              ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) r))) := by
            rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
            refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod measurableSet_Ioo)
            refine (ContinuousOn.div_const
              (((continuousOn_const.sub continuousOn_snd).rpow_const
                fun p (hp : p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) r) ↦
                  Or.inl (sub_ne_zero.mpr hp.2.2.ne'))) _).mul htd_sin_cont.continuousOn
          refine hdom.mono' hmeas ?_
          filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
              (ae_restrict_mem measurableSet_Ioc),
            QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
              (ae_restrict_mem measurableSet_Ioo)] with p hp1 hp2
          have hp_cc : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
            ⟨Ioc_subset_Icc_self hp1, ⟨hp2.1.le, hp2.2.le.trans hr.2⟩⟩
          have hrs : 0 < r - p.2 := sub_pos.mpr hp2.2
          have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
          dsimp only [Function.uncurry, g]
          rw [one_mul, norm_mul, Real.norm_eq_abs ((r - p.2) ^ _ / _), abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hrs _), abs_of_pos hG1,
            mul_comm (max B 0 / _), ← mul_div_right_comm, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((hB p hp_cc).trans (le_max_left B 0))
              (Real.rpow_pos_of_pos hrs ((1 - α) - 1)).le) hG1.le
        have hswap : ∫ ζ in (0 : ℝ)..1,
              riemannLiouvilleIntegral (1 - α) 0
                (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then
                  timeDerivCLM u.1 (clampUnit' ζ, ⟨s, hs⟩) else 0) r * Real.sin (ω * ζ) =
            riemannLiouvilleIntegral (1 - α) 0 d r := by
          rw [intervalIntegral.integral_of_le zero_le_one, riemannLiouvilleIntegral_def]
          have h1 : (∫ ζ in Ioc (0 : ℝ) 1,
                riemannLiouvilleIntegral (1 - α) 0
                  (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then
                    timeDerivCLM u.1 (clampUnit' ζ, ⟨s, hs⟩) else 0) r * Real.sin (ω * ζ)) =
              ∫ ζ in Ioc (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) r, g ζ s := by
            refine setIntegral_congr_fun measurableSet_Ioc fun ζ _ ↦ ?_
            rw [riemannLiouvilleIntegral_def, ← integral_mul_const]
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans hr.2⟩
            simp only [g, hs_cc, ↓reduceDIte, clampUnit'_of_mem hs_cc, smul_eq_mul, mul_assoc]
          rw [h1, MeasureTheory.integral_integral_swap hg_prod]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          dsimp only [g, d]
          rw [smul_eq_mul, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
        have hint_rl : IntervalIntegrable
            (fun ζ ↦ riemannLiouvilleIntegral (1 - α) 0
              (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then
                timeDerivCLM u.1 (clampUnit' ζ, ⟨s, hs⟩) else 0) r * Real.sin (ω * ζ))
            volume 0 1 := by
          have hsub : IntervalIntegrable
              (fun ζ ↦ (κ * spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨r, hr⟩) -
                γ * β * u.1 (clampUnit' ζ, ⟨r, hr⟩)) * Real.sin (ω * ζ)) volume 0 1 := by
            have heq : (fun ζ ↦ (κ * spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨r, hr⟩) -
                  γ * β * u.1 (clampUnit' ζ, ⟨r, hr⟩)) * Real.sin (ω * ζ)) =
                fun ζ ↦ κ * (spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨r, hr⟩) * Real.sin (ω * ζ)) -
                  γ * β * (u.1 (clampUnit' ζ, ⟨r, hr⟩) * Real.sin (ω * ζ)) := by ext; ring
            rw [heq]; exact (hint_sp.const_mul κ).sub (hint_u.const_mul (γ * β))
          refine hsub.congr fun ζ _ ↦ ?_
          have h0 := hpt (clampUnit' ζ) ⟨r, hr⟩
          have : riemannLiouvilleIntegral (1 - α) 0
              (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then
                timeDerivCLM u.1 (clampUnit' ζ, ⟨s, hs⟩) else 0) r =
              κ * spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨r, hr⟩) -
                γ * β * u.1 (clampUnit' ζ, ⟨r, hr⟩) := by linarith
          rw [this]
        have hint0 : ∫ ζ in (0 : ℝ)..1,
            (riemannLiouvilleIntegral (1 - α) 0
              (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then
                timeDerivCLM u.1 (clampUnit' ζ, ⟨s, hs⟩) else 0) r -
              κ * spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨r, hr⟩) +
              γ * β * u.1 (clampUnit' ζ, ⟨r, hr⟩)) * Real.sin (ω * ζ) = 0 := by
          simp_rw [hpt (clampUnit' _) ⟨r, hr⟩, zero_mul]
          exact intervalIntegral.integral_zero
        have hexp : ∀ ζ : ℝ,
            (riemannLiouvilleIntegral (1 - α) 0
              (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then
                timeDerivCLM u.1 (clampUnit' ζ, ⟨s, hs⟩) else 0) r -
              κ * spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨r, hr⟩) +
              γ * β * u.1 (clampUnit' ζ, ⟨r, hr⟩)) * Real.sin (ω * ζ) =
            (riemannLiouvilleIntegral (1 - α) 0
              (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then
                timeDerivCLM u.1 (clampUnit' ζ, ⟨s, hs⟩) else 0) r * Real.sin (ω * ζ) -
              κ * (spatialDeriv2CLM u.1 (clampUnit' ζ, ⟨r, hr⟩) * Real.sin (ω * ζ))) +
              γ * β * (u.1 (clampUnit' ζ, ⟨r, hr⟩) * Real.sin (ω * ζ)) := fun _ ↦ by ring
        simp_rw [hexp] at hint0
        rw [intervalIntegral.integral_add (hint_rl.sub (hint_sp.const_mul κ))
          (hint_u.const_mul (γ * β)),
          intervalIntegral.integral_sub hint_rl (hint_sp.const_mul κ),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          hswap, integral_spatialDeriv2_mul_sin u n ⟨r, hr⟩] at hint0
        have hsm : ∫ ζ in (0 : ℝ)..1, u.1 (clampUnit' ζ, ⟨r, hr⟩) * Real.sin (ω * ζ) =
            sineMode u.1 n r := by rw [sineMode, clampUnit'_of_mem hr]
        rw [hsm] at hint0; dsimp only [lam, ω] at hint0 ⊢; linarith
    have hm_vol : ∀ r ∈ Icc (0 : ℝ) 1,
        sineMode u.1 n r = -lam * riemannLiouvilleIntegral α 0 (sineMode u.1 n) r := fun r hr ↦ by
      have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 h1α
        hd_cont.continuousOn hr
      rw [show α + (1 - α) = 1 by ring, riemannLiouvilleIntegral_one] at hsemi
      have hftc : ∫ s in Ioo (0 : ℝ) r, d s = sineMode u.1 n r := by
        rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
        · simp [sineMode_zero_of_dirichlet u n]
        · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_pos.le]
          have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr_pos.le
            ((continuous_sineMode u.1 n).continuousOn)
            (fun s hs ↦ hasDerivAt_sineMode u.1 n ⟨hs.1, lt_of_lt_of_le hs.2 hr.2⟩)
            (hd_cont.intervalIntegrable 0 r)
          rw [hsub, sineMode_zero_of_dirichlet u n, sub_zero]
      have hcongr : riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 d) r =
          -lam * riemannLiouvilleIntegral α 0 (sineMode u.1 n) r := by
        rw [riemannLiouvilleIntegral_congr (g := (-lam) • sineMode u.1 n)
          (fun s hs ↦ hrl_d s ⟨hs.1.le, hs.2.le.trans hr.2⟩),
          riemannLiouvilleIntegral_const_smul, smul_eq_mul]
      linarith
    exact eqOn_zero_of_volterra_rpow hα0 (abs_nonneg lam)
      (continuous_sineMode u.1 n).continuousOn
      (fun r hr ↦ by
        rw [hm_vol r hr, abs_mul, abs_neg]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg lam)
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans_eq
          (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_)
        have hrs : 0 < r - s := sub_pos.mpr hs.2
        have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hrs _),
          abs_of_pos hGα, Real.norm_eq_abs, smul_eq_mul]) t₀ t₀.2
  apply Subtype.ext; apply RKHS.ext
  rintro ⟨ζ, t⟩
  have hf_zero := eq_zero_of_sine_integral_eq_zero
    (f := fun x ↦ u.1 (x, t))
    ((continuous_coe_biv 3 2 u.1).comp (continuous_id.prodMk continuous_const))
    (fun n ↦ by simpa [sineMode, clampUnit'_of_mem t.2] using hm_zero n t)
  simpa using hf_zero ζ

/-- **Unconditional injectivity of `fractionalParabolicDirichletCLM`** for $0 < \alpha < 1/2$ and
all $\kappa, \beta, \gamma \in \mathbb{R}$. -/
theorem injective_fractionalParabolicDirichletCLM {α : ℝ} (κ β γ : ℝ)
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    Function.Injective (fractionalParabolicDirichletCLM α κ β γ hαhalf) := by
  intro u₁ u₂ huv
  apply sub_eq_zero.mp
  set u : bivDirichletSubmodule32 := u₁ - u₂
  have hu : fractionalParabolicDirichletCLM α κ β γ hαhalf u = 0 := by
    rw [show u = u₁ - u₂ from rfl, ContinuousLinearMap.map_sub, huv, sub_self]
  exact eq_zero_of_fractional_parabolic_pointwise κ β γ hα0 (by linarith) u fun ζ t ↦ by
    have h := congrArg (fun v : BivariateTaylorSobolevSpace 1 1 ↦ v (ζ, t)) hu
    rwa [fractionalParabolicDirichletCLM_apply, caputoTimeCLM_apply, RKHS.coe_zero,
      Pi.zero_apply] at h

/-- **Unconditional injectivity of `fractionalParabolicDirichletZeroVelCLM`** for $0 < \alpha < 1$
and all $\kappa, \beta, \gamma \in \mathbb{R}$. -/
theorem injective_fractionalParabolicDirichletZeroVelCLM {α : ℝ} (κ β γ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Function.Injective (fractionalParabolicDirichletZeroVelCLM α κ β γ hα1) := by
  intro u₁ u₂ huv
  apply sub_eq_zero.mp
  set u : bivDirichletZeroVelSubmodule32 := u₁ - u₂
  have hu : fractionalParabolicDirichletZeroVelCLM α κ β γ hα1 u = 0 := by
    rw [show u = u₁ - u₂ from rfl, ContinuousLinearMap.map_sub, huv, sub_self]
  have hu_dir := (mem_bivDirichletZeroVelSubmodule32_iff.mp u.2).1
  have hu' : (⟨u.1, hu_dir⟩ : bivDirichletSubmodule32) = 0 :=
    eq_zero_of_fractional_parabolic_pointwise κ β γ hα0 hα1 ⟨u.1, hu_dir⟩ fun ζ t ↦ by
      have h := congrArg (fun v : BivariateTaylorSobolevSpace 1 1 ↦ v (ζ, t)) hu
      rwa [fractionalParabolicDirichletZeroVelCLM_apply, caputoTimeZeroVelCLM_apply,
        dirichletZeroVelToZeroVelCLM_coe, RKHS.coe_zero, Pi.zero_apply] at h
  exact Subtype.ext
    (congrArg (Subtype.val : bivDirichletSubmodule32 → BivariateTaylorSobolevSpace 3 2) hu')

private def quadSpaceElem : TaylorSobolevSpace 3 0 1 :=
  ofContDiffOn 3 0 1 (fun ζ : ℝ ↦ ζ * (1 - ζ))
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn

private def sqTimeElem : TaylorSobolevSpace 2 0 1 :=
  ofContDiffOn 2 0 1 (fun t : ℝ ↦ t ^ 2) (contDiff_id.pow 2).contDiffOn

private lemma mem_dirichletZeroVel_quadTimeSq :
    tensorProd quadSpaceElem sqTimeElem ∈ bivDirichletZeroVelSubmodule32 := by
  have hg_vel : sqTimeElem.initJet.ofLp 1 = 0 := by
    rw [sqTimeElem, initJet_ofContDiffOn]
    change iteratedDerivWithin 1 (fun t : ℝ ↦ t ^ 2) (Icc 0 1) 0 = 0
    rw [iteratedDerivWithin_one,
      (show HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ)) 0 by
        simpa using hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.mpr zero_le_one))]
    norm_num
  rw [mem_bivDirichletZeroVelSubmodule32_iff]
  refine ⟨tensorProd_mem_bivDirichletSubmodule32 ?_ ?_, ?_⟩
  · rw [quadSpaceElem, mem_dirichletSubmodule3_iff, ofContDiffOn_apply, ofContDiffOn_apply]
    norm_num
  · rw [sqTimeElem, mem_zeroLeftSubmodule2_iff, ofContDiffOn_apply]; norm_num
  · rw [← mem_bivZeroVelSubmodule32_iff, mem_bivZeroVelSubmodule32_iff_components]
    exact ⟨fun i ↦ by simp [hg_vel], by simp [hg_vel]⟩

private def dirichletQuadTimeSqWitness : bivDirichletZeroVelSubmodule32 :=
  ⟨tensorProd quadSpaceElem sqTimeElem, mem_dirichletZeroVel_quadTimeSq⟩

private lemma dirichletQuadTimeSqWitness_ne_zero : dirichletQuadTimeSqWitness ≠ 0 := fun heq ↦ by
  let p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
    (⟨1 / 2, by norm_num⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩)
  have hval := congrArg (fun v : bivDirichletZeroVelSubmodule32 ↦ v.1 p) heq
  change (tensorProd quadSpaceElem sqTimeElem) p = (0 : BivariateTaylorSobolevSpace 3 2) p at hval
  rw [RKHS.coe_zero, Pi.zero_apply, tensorProd_apply, quadSpaceElem, sqTimeElem,
    ofContDiffOn_apply, ofContDiffOn_apply] at hval
  norm_num [p] at hval

/-- **Sharpness at $\alpha = 0$**: when $\alpha = 0$, $\kappa = 0$, $\beta = -1$, and $\gamma = 1$,
`fractionalParabolicDirichletZeroVelCLM` is not injective because ${}_{0^+}^c D_t^0 u = u$ on
homogeneous initial data. -/
theorem not_injective_fractionalParabolicDirichletZeroVelCLM_zero :
    ¬ Function.Injective
      (fractionalParabolicDirichletZeroVelCLM (0 : ℝ) 0 (-1) 1 zero_lt_one) := by
  intro hinj
  apply dirichletQuadTimeSqWitness_ne_zero
  refine hinj ?_
  rw [ContinuousLinearMap.map_zero]
  apply RKHS.ext
  rintro ⟨ζ, t⟩
  rw [fractionalParabolicDirichletZeroVelCLM_apply, caputoTimeZeroVelCLM_apply,
    dirichletZeroVelToZeroVelCLM_coe, RKHS.coe_zero, Pi.zero_apply, sub_zero,
    riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le t.2.1]
  have hftc := eval_biv32_eq_integral_timeDeriv dirichletQuadTimeSqWitness.1 ζ t
  have hdir := (mem_bivDirichletZeroVelSubmodule32_iff.mp dirichletQuadTimeSqWitness.2).1
  have hu0 := (mem_bivDirichletSubmodule32_iff.mp hdir).2.2 ζ
  rw [hu0, zero_add] at hftc
  rw [← hftc]; ring

/-- **Sharpness at $\alpha = 0$** on $\mathcal{W}_{2, \mathrm{Dir}}^{(3, 2)}([0, 1]^2)$: when
$\alpha = 0$, $\kappa = 0$, $\beta = -1$, and $\gamma = 1$, `fractionalParabolicDirichletCLM` is
not injective. -/
theorem not_injective_fractionalParabolicDirichletCLM_zero :
    ¬ Function.Injective
      (fractionalParabolicDirichletCLM (0 : ℝ) 0 (-1) 1 (by norm_num : (0 : ℝ) < 1 / 2)) := by
  intro hinj
  apply dirichletQuadTimeSqWitness_ne_zero
  apply Subtype.ext
  have hdir := (mem_bivDirichletZeroVelSubmodule32_iff.mp dirichletQuadTimeSqWitness.2).1
  have heq : (⟨dirichletQuadTimeSqWitness.1, hdir⟩ : bivDirichletSubmodule32) = 0 := by
    refine hinj ?_
    rw [ContinuousLinearMap.map_zero]
    apply RKHS.ext
    rintro ⟨ζ, t⟩
    rw [fractionalParabolicDirichletCLM_apply, caputoTimeCLM_apply, RKHS.coe_zero, Pi.zero_apply,
      sub_zero, riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le t.2.1]
    have hftc := eval_biv32_eq_integral_timeDeriv dirichletQuadTimeSqWitness.1 ζ t
    have hu0 := (mem_bivDirichletSubmodule32_iff.mp hdir).2.2 ζ
    rw [hu0, zero_add] at hftc
    rw [← hftc]; ring
  exact congrArg (Subtype.val : bivDirichletSubmodule32 → BivariateTaylorSobolevSpace 3 2) heq

end Injectivity

end TaylorSobolev
