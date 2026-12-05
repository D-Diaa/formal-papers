module

public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.FractionalOperator
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded Differential, Caputo, and Parabolic Operators on Mixed Taylor--Sobolev Spaces

We construct bounded linear differential, Caputo time-fractional, and fractional/classical parabolic
operators mapping the bivariate mixed Taylor--Sobolev reproducing kernel Hilbert space
$\mathcal{W}_2^{(3, 2)}([0, 1]^2)$ (and its homogeneous boundary and zero-initial-velocity closed
subspaces) into $\mathcal{W}_2^{(1, 1)}([0, 1]^2)$, and prove the sharp $L^2$-obstruction at
$\alpha \in [1/2, 1)$:

1. Bounded inclusion `inclusion32To11CLM`, second spatial derivative `spatialDeriv2CLM`
   ($\partial_\zeta^2$), and first time derivative `timeDerivCLM` ($\partial_t$) from
   $\mathcal{W}_2^{(3, 2)}([0, 1]^2)$ to $\mathcal{W}_2^{(1, 1)}([0, 1]^2)$, together with their
   Peano evaluation formulas, smooth tensor-product evaluations, and interior classical
   differentiability theorems (`hasDerivAt_eval_time`, `hasDerivAt_eval_space2`,
   `iteratedDeriv_two_eval_space`).
2. Bounded Caputo time-fractional derivative operators `caputoTimeCLM` on the full space
   $\mathcal{W}_2^{(3, 2)}([0, 1]^2)$ for $\alpha < 1/2$ and `caputoTimeZeroVelCLM` on the
   zero-initial-velocity subspace $\mathcal{W}_{2, \dot{0}}^{(3, 2)}([0, 1]^2)$ for $\alpha < 1$,
   agreeing pointwise with `MeasureTheory.caputoDeriv` and coinciding on their common domain.
3. Bounded fractional and classical parabolic operators
   $\mathcal{L} w = {}_{0^+}^c D_t^\alpha w - \kappa w_{\zeta\zeta} + \gamma \beta w$
   (`fractionalParabolicCLM`, `fractionalParabolicDirichletCLM`, `classicalParabolicCLM`,
   `classicalParabolicDirichletCLM`, `fractionalParabolicZeroVelCLM`,
   `fractionalParabolicDirichletZeroVelCLM`).
4. Sharpness obstruction for $\alpha \in [1/2, 1)$: the smooth Dirichlet witness
   `dirichletLinearTimeWitness` ($u(\zeta, t) = \zeta(1 - \zeta)t$) lies in
   $\mathcal{W}_{2, \mathrm{Dir}}^{(3, 2)}([0, 1]^2)$, yet neither its Caputo derivative nor its
   fractional parabolic image lies in $\mathcal{W}_2^{(1, 1)}([0, 1]^2)$
   (`not_exists_biv11_eq_caputo_dirichletLinearTimeWitness`,
   `not_exists_biv11_eq_fractionalParabolic_dirichletLinearTimeWitness`).

## Main declarations

* `TaylorSobolev.inclusion32To11CLM`, `TaylorSobolev.inclusion32To11CLM_apply`,
  `TaylorSobolev.spatialDeriv2CLM`, `TaylorSobolev.spatialDeriv2CLM_apply`,
  `TaylorSobolev.spatialDeriv2CLM_tensorProd_ofContDiffOn`,
  `TaylorSobolev.hasDerivAt_eval_space2`, `TaylorSobolev.exists_hasDerivAt_eval_space2`,
  `TaylorSobolev.iteratedDeriv_two_eval_space`,
  `TaylorSobolev.timeDerivCLM`, `TaylorSobolev.timeDerivCLM_apply`,
  `TaylorSobolev.eval_biv32_eq_integral_timeDeriv`,
  `TaylorSobolev.timeDerivCLM_tensorProd_ofContDiffOn`, `TaylorSobolev.hasDerivAt_eval_time`
* `TaylorSobolev.caputoTimeCLM`, `TaylorSobolev.caputoTimeCLM_apply`,
  `TaylorSobolev.caputoTimeCLM_apply_eq_caputoDeriv`,
  `TaylorSobolev.caputoTimeCLM_tensorProd_ofContDiffOn`,
  `TaylorSobolev.caputoTimeZeroVelCLM`, `TaylorSobolev.caputoTimeZeroVelCLM_apply`,
  `TaylorSobolev.caputoTimeZeroVelCLM_apply_eq_caputoDeriv`,
  `TaylorSobolev.caputoTimeZeroVelCLM_eq_caputoTimeCLM`
* `TaylorSobolev.dirichletZeroVelToZeroVelCLM`,
  `TaylorSobolev.fractionalParabolicCLM`, `TaylorSobolev.fractionalParabolicDirichletCLM`,
  `TaylorSobolev.classicalParabolicCLM`, `TaylorSobolev.classicalParabolicDirichletCLM`,
  `TaylorSobolev.fractionalParabolicZeroVelCLM`,
  `TaylorSobolev.fractionalParabolicDirichletZeroVelCLM`
* `TaylorSobolev.dirichletLinearTimeWitness`, `TaylorSobolev.dirichletLinearTimeWitness_apply`,
  `TaylorSobolev.not_exists_biv11_eq_caputo_dirichletLinearTimeWitness`,
  `TaylorSobolev.not_exists_biv11_eq_fractionalParabolic_dirichletLinearTimeWitness`
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Nat InnerProductSpace

namespace TaylorSobolev

/-! ### Private Measure, Integral, Continuity, and Peano Evaluation Helpers -/

section Helpers

private abbrev μ₁ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private abbrev μ₂ : Measure (ℝ × ℝ) := volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureμ₁ : IsFiniteMeasure μ₁ :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma μ₂_eq_prod : μ₂ = μ₁.prod μ₁ := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private instance instIsFiniteMeasureμ₂ : IsFiniteMeasure μ₂ := by rw [μ₂_eq_prod]; infer_instance

private lemma Ioo_sub_unit (x : Icc (0 : ℝ) 1) : Ioo (0 : ℝ) (x : ℝ) ⊆ Ioo (0 : ℝ) 1 :=
  fun _ hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 x.2.2⟩

private lemma μ₂_restrict_rect (ζ t : Icc (0 : ℝ) 1) :
    volume.restrict (Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ)) =
      (volume.restrict (Ioo (0 : ℝ) (ζ : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma gamma_two : Real.Gamma (2 : ℝ) = 1 := by
  rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

private lemma gamma_three : Real.Gamma (3 : ℝ) = 2 := by
  rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

private def clampUnit (x : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampUnit_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clampUnit x = ⟨x, hx⟩ := by
  ext; dsimp only [clampUnit]; rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma continuousOn_dite_Icc {f : Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f) :
    ContinuousOn (fun x : ℝ ↦ if hx : x ∈ Icc (0 : ℝ) 1 then f ⟨x, hx⟩ else 0) (Icc (0 : ℝ) 1) :=
  (hf.comp continuous_clampUnit).continuousOn.congr fun x hx ↦ by
    simp [hx, clampUnit_of_mem hx]

private lemma eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (h : EqOn f g (Ioo (0 : ℝ) 1)) :
    EqOn f g (Icc (0 : ℝ) 1) := by
  let F : ℝ → ℝ := fun x ↦ f (clampUnit x)
  let G : ℝ → ℝ := fun x ↦ g (clampUnit x)
  have hF : Continuous F := hf.comp_continuous (continuous_subtype_val.comp continuous_clampUnit)
    fun x ↦ (clampUnit x).2
  have hG : Continuous G := hg.comp_continuous (continuous_subtype_val.comp continuous_clampUnit)
    fun x ↦ (clampUnit x).2
  have hFG : EqOn F G (Ioo (0 : ℝ) 1) := fun x hx ↦ by
    have hcl : (clampUnit x : ℝ) = x :=
      congrArg Subtype.val (clampUnit_of_mem (Ioo_subset_Icc_self hx))
    dsimp only [F, G]; rw [hcl]; exact h hx
  have hcl := hFG.closure hF hG
  rw [closure_Ioo zero_ne_one] at hcl
  intro x hx
  have hx' : (clampUnit x : ℝ) = x := congrArg Subtype.val (clampUnit_of_mem hx)
  simpa only [F, G, hx'] using hcl hx

private lemma integrableOn_Lp_Ioo (f : Lp ℝ 2 μ₁) (x : Icc (0 : ℝ) 1) :
    IntegrableOn (f : ℝ → ℝ) (Ioo (0 : ℝ) (x : ℝ)) volume :=
  ((Lp.memLp f).integrable one_le_two).mono_measure (Measure.restrict_mono (Ioo_sub_unit x) le_rfl)

private lemma integrableOn_Lp_rect (m : Lp ℝ 2 μ₂) (ζ t : Icc (0 : ℝ) 1) :
    IntegrableOn (m : ℝ × ℝ → ℝ) (Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ)) volume :=
  ((Lp.memLp m).integrable one_le_two).mono_measure
    (Measure.restrict_mono (Set.prod_mono (Ioo_sub_unit ζ) (Ioo_sub_unit t)) le_rfl)

private lemma integral_Lp_add_Ioo (f g : Lp ℝ 2 μ₁) (x : Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) (x : ℝ), ((f + g : Lp ℝ 2 μ₁) : ℝ → ℝ) s =
      (∫ s in Ioo (0 : ℝ) (x : ℝ), (f : ℝ → ℝ) s) +
        ∫ s in Ioo (0 : ℝ) (x : ℝ), (g : ℝ → ℝ) s := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit x) (Lp.coeFn_add f g))]
  exact integral_add (integrableOn_Lp_Ioo f x) (integrableOn_Lp_Ioo g x)

private lemma integral_Lp_smul_Ioo (c : ℝ) (f : Lp ℝ 2 μ₁) (x : Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) (x : ℝ), ((c • f : Lp ℝ 2 μ₁) : ℝ → ℝ) s =
      c * ∫ s in Ioo (0 : ℝ) (x : ℝ), (f : ℝ → ℝ) s := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit x)
    (Lp.coeFn_smul c f))]
  exact integral_const_mul c (f : ℝ → ℝ)

private lemma integral_Lp_zero_Ioo (x : Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) (x : ℝ), ((0 : Lp ℝ 2 μ₁) : ℝ → ℝ) s = 0 := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit x)
    (Lp.coeFn_zero ℝ 2 μ₁))]
  simp only [Pi.zero_apply, integral_zero]

private lemma integral_Lp_add_rect (m₁ m₂ : Lp ℝ 2 μ₂) (ζ t : Icc (0 : ℝ) 1) :
    ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        ((m₁ + m₂ : Lp ℝ 2 μ₂) : ℝ × ℝ → ℝ) q =
      (∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), (m₁ : ℝ × ℝ → ℝ) q) +
        ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), (m₂ : ℝ × ℝ → ℝ) q := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono (Ioo_sub_unit ζ) (Ioo_sub_unit t)) (Lp.coeFn_add m₁ m₂))]
  exact integral_add (integrableOn_Lp_rect m₁ ζ t) (integrableOn_Lp_rect m₂ ζ t)

private lemma integral_Lp_smul_rect (c : ℝ) (m : Lp ℝ 2 μ₂) (ζ t : Icc (0 : ℝ) 1) :
    ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), ((c • m : Lp ℝ 2 μ₂) : ℝ × ℝ → ℝ) q =
      c * ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), (m : ℝ × ℝ → ℝ) q := by
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono (Ioo_sub_unit ζ) (Ioo_sub_unit t)) (Lp.coeFn_smul c m))]
  exact integral_const_mul c (m : ℝ × ℝ → ℝ)

private lemma eval_biv11 (v : BivariateTaylorSobolevSpace 1 1) (ζ t : Icc (0 : ℝ) 1) :
    v (ζ, t) =
      v.cornerJet (0, 0) + (∫ s in Ioo (0 : ℝ) (ζ : ℝ), v.bottomEdge 0 s) +
        (∫ τ in Ioo (0 : ℝ) (t : ℝ), v.leftEdge 0 τ) +
        ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), v.mixedDeriv q := by
  rw [coe_biv_eq_evalBivCLM, evalBivCLM_apply]; simp

private lemma eval_mkQuad11CLM {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E →L[ℝ] ℝ) (B L : E →L[ℝ] Lp ℝ 2 μ₁) (M : E →L[ℝ] Lp ℝ 2 μ₂)
    (x : E) (ζ t : Icc (0 : ℝ) 1) :
    mkQuad11CLM C B L M x (ζ, t) =
      C x + (∫ s in Ioo (0 : ℝ) (ζ : ℝ), (B x : ℝ → ℝ) s) +
        (∫ τ in Ioo (0 : ℝ) (t : ℝ), (L x : ℝ → ℝ) τ) +
        ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), (M x : ℝ × ℝ → ℝ) q := by
  rw [eval_biv11, mkQuad11CLM_apply]; simp

private lemma eval_biv32 (u : BivariateTaylorSobolevSpace 3 2) (ζ t : Icc (0 : ℝ) 1) :
    u (ζ, t) =
      u.cornerJet (0, 0) + (t : ℝ) * u.cornerJet (0, 1) +
        (ζ : ℝ) * u.cornerJet (1, 0) + (ζ : ℝ) * (t : ℝ) * u.cornerJet (1, 1) +
        (ζ : ℝ) ^ 2 / 2 * u.cornerJet (2, 0) +
        (ζ : ℝ) ^ 2 / 2 * (t : ℝ) * u.cornerJet (2, 1) +
      (∫ s in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - s) ^ 2 / 2 * u.bottomEdge 0 s) +
      (t : ℝ) * (∫ s in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - s) ^ 2 / 2 * u.bottomEdge 1 s) +
      (∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 0 τ) +
      (ζ : ℝ) * (∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 1 τ) +
      (ζ : ℝ) ^ 2 / 2 * (∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 2 τ) +
      ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        (((ζ : ℝ) - q.1) ^ 2 / 2) * ((t : ℝ) - q.2) * u.mixedDeriv q := by
  rw [coe_biv_eq_evalBivCLM, evalBivCLM_apply]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
    pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, div_one, one_mul]
  ring

private lemma integral_rl2_eq (g : Lp ℝ 2 μ₁) (x : Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) (x : ℝ), (rlL2CLM 2 two_pos g : ℝ → ℝ) s =
      ∫ s in Ioo (0 : ℝ) (x : ℝ), ((x : ℝ) - s) ^ 2 / 2 * (g : ℝ → ℝ) s := by
  have h := integral_rlL2CLM_eq two_pos g x
  rw [riemannLiouvilleIntegral_def, add_sub_cancel_right, show (2 : ℝ) + 1 = 3 by norm_num,
    gamma_three] at h
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_))
  dsimp only; rw [smul_eq_mul, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]

private lemma integral_rlSpace2_eq (m : Lp ℝ 2 μ₂) (ζ t : Icc (0 : ℝ) 1) :
    ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), (rlSpace2DCLM 2 two_pos m : ℝ × ℝ → ℝ) q =
      ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        (((ζ : ℝ) - q.1) ^ 2 / 2) * (m : ℝ × ℝ → ℝ) q := by
  have h := integral_mul_rlSpace2DCLM_eq two_pos m (w := fun _ ↦ (1 : ℝ)) continuousOn_const ζ t
  rw [show (2 : ℝ) + 1 = 3 by norm_num, gamma_three] at h
  simpa only [one_mul, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] using h

private lemma integral_volterraTime_eq (m : Lp ℝ 2 μ₂) (ζ t : Icc (0 : ℝ) 1) :
    ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), (volterraTime2DCLM m : ℝ × ℝ → ℝ) q =
      ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - q.2) * (m : ℝ × ℝ → ℝ) q := by
  have h := integral_mul_rlTime2DCLM_eq one_pos m (w := fun _ ↦ (1 : ℝ)) continuousOn_const ζ t
  rw [show (1 : ℝ) + 1 = 2 by norm_num, gamma_two] at h
  simpa only [volterraTime2DCLM_def, one_mul, div_one, Real.rpow_one] using h

private lemma integral_rlSpace2_rlTime_eq {β : ℝ} (hβ : 0 < β) (m : Lp ℝ 2 μ₂)
    (ζ t : Icc (0 : ℝ) 1) :
    ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        (rlSpace2DCLM 2 two_pos (rlTime2DCLM β hβ m) : ℝ × ℝ → ℝ) q =
      ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        (((ζ : ℝ) - q.1) ^ 2 / 2) * (((t : ℝ) - q.2) ^ β / Real.Gamma (β + 1)) *
          (m : ℝ × ℝ → ℝ) q := by
  rw [integral_rlSpace2_eq]
  exact integral_mul_rlTime2DCLM_eq hβ m (w := fun s ↦ ((ζ : ℝ) - s) ^ 2 / 2) (by fun_prop) ζ t

private lemma volterra_integral_eq {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume)
    (x : Icc (0 : ℝ) 1) :
    ∫ r in Ioo (0 : ℝ) (x : ℝ), ∫ s in Ioo (0 : ℝ) r, f s =
      ∫ s in Ioo (0 : ℝ) (x : ℝ), ((x : ℝ) - s) * f s := by
  have h := riemannLiouvilleIntegral_volterra_eq one_pos hf x
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, sub_self, Real.Gamma_one,
    add_sub_cancel_right, show (1 : ℝ) + 1 = 2 by norm_num, gamma_two] at h
  simpa only [Real.rpow_zero, Real.rpow_one, div_one, one_smul, smul_eq_mul, one_mul] using h

private lemma integrableOn_volterra_of_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) :
    IntegrableOn (fun s ↦ ∫ w in Ioo (0 : ℝ) s, f w) (Ioo (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun s ↦ ∫ w in (0 : ℝ)..s, f w) (Icc (0 : ℝ) 1) :=
    (intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf)
      left_mem_uIcc).mono Icc_subset_uIcc
  refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun s hs ↦ ?_) measurableSet_Ioo
  dsimp only; rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]

private lemma biv11_add_apply (u v : BivariateTaylorSobolevSpace 1 1)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : (u + v) p = u p + v p := by
  rw [coe_biv_eq_evalBivCLM, coe_biv_eq_evalBivCLM, coe_biv_eq_evalBivCLM, map_add]

private lemma biv11_sub_apply (u v : BivariateTaylorSobolevSpace 1 1)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : (u - v) p = u p - v p := by
  rw [coe_biv_eq_evalBivCLM, coe_biv_eq_evalBivCLM, coe_biv_eq_evalBivCLM, map_sub]

private lemma biv11_smul_apply (c : ℝ) (u : BivariateTaylorSobolevSpace 1 1)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : (c • u) p = c * u p := by
  rw [coe_biv_eq_evalBivCLM, coe_biv_eq_evalBivCLM, map_smul, smul_eq_mul]

private lemma integrable_weighted_mixed (m : Lp ℝ 2 μ₂) {w₁ w₂ : ℝ → ℝ}
    (hw₁ : ContinuousOn w₁ (Icc (0 : ℝ) 1)) (hw₂ : ContinuousOn w₂ (Icc (0 : ℝ) 1))
    (ζ t : Icc (0 : ℝ) 1) :
    Integrable (fun q : ℝ × ℝ ↦ w₁ q.1 * w₂ q.2 * (m : ℝ × ℝ → ℝ) q)
      ((volume.restrict (Ioo (0 : ℝ) (ζ : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ)))) := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hw₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hw₂
  have hm : Integrable (m : ℝ × ℝ → ℝ)
      ((volume.restrict (Ioo (0 : ℝ) (ζ : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ)))) :=
    μ₂_restrict_rect ζ t ▸ integrableOn_Lp_rect m ζ t
  have hw1m : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ w₁ q.1)
      ((volume.restrict (Ioo (0 : ℝ) (ζ : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ)))) :=
    ((hw₁.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono ((Ioo_sub_unit ζ).trans Ioo_subset_Icc_self) le_rfl)).comp_fst
  have hw2m : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ w₂ q.2)
      ((volume.restrict (Ioo (0 : ℝ) (ζ : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) (t : ℝ)))) :=
    ((hw₂.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono ((Ioo_sub_unit t).trans Ioo_subset_Icc_self) le_rfl)).comp_snd
  refine (hm.norm.const_mul (max C₁ 0 * max C₂ 0)).mono'
    ((hw1m.mul hw2m).mul hm.aestronglyMeasurable) ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioo),
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_restrict_mem measurableSet_Ioo)] with q hq1 hq2
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ((hC₁ q.1 (Ioo_subset_Icc_self (Ioo_sub_unit ζ hq1))).trans (le_max_left _ _))
      ((hC₂ q.2 (Ioo_subset_Icc_self (Ioo_sub_unit t hq2))).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)

private lemma integrableOn_mul_Lp {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    (f : Lp ℝ 2 μ₁) (x : Icc (0 : ℝ) 1) :
    IntegrableOn (fun s ↦ w s * (f : ℝ → ℝ) s) (Ioo (0 : ℝ) (x : ℝ)) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le x.2.1).mp <|
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le x.2.1).mpr
      (integrableOn_Lp_Ioo f x)).continuousOn_mul
      (hw.mono (uIcc_of_le x.2.1 ▸ Icc_subset_Icc_right x.2.2))

end Helpers

/-! ### Bounded Differential Operators from $\mathcal{W}_2^{(3, 2)}$ to $\mathcal{W}_2^{(1, 1)}$ -/

section DifferentialOperators

/-- Continuous linear inclusion $\mathcal{W}_2^{(3, 2)}([0, 1]^2) \hookrightarrow
\mathcal{W}_2^{(1, 1)}([0, 1]^2)$ preserving pointwise values. -/
def inclusion32To11CLM :
    BivariateTaylorSobolevSpace 3 2 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  mkQuad11CLM
    (cornerJetCoordCLM 3 2 0 0)
    (constLpCLM.comp (cornerJetCoordCLM 3 2 1 0) +
      (cornerJetCoordCLM 3 2 2 0).smulRight idLp +
      (rlL2CLM 2 two_pos).comp (bottomEdgeCoordCLM 3 2 0))
    (constLpCLM.comp (cornerJetCoordCLM 3 2 0 1) +
      volterraIntCLM.comp (leftEdgeCoordCLM 3 2 0))
    ((lpProdRightCLM (constLpCLM 1)).comp (constLpCLM.comp (cornerJetCoordCLM 3 2 1 1)) +
      (cornerJetCoordCLM 3 2 2 1).smulRight (lpProd idLp (constLpCLM 1)) +
      (lpProdRightCLM (constLpCLM 1)).comp ((rlL2CLM 2 two_pos).comp (bottomEdgeCoordCLM 3 2 1)) +
      (lpProdLeftCLM (constLpCLM 1)).comp (volterraIntCLM.comp (leftEdgeCoordCLM 3 2 1)) +
      (lpProdLeftCLM idLp).comp (volterraIntCLM.comp (leftEdgeCoordCLM 3 2 2)) +
      (rlSpace2DCLM 2 two_pos).comp (volterraTime2DCLM.comp (mixedDerivCLM 3 2)))

/-- `inclusion32To11CLM` preserves pointwise evaluation on $[0, 1]^2$. -/
@[simp, grind =] theorem inclusion32To11CLM_apply (u : BivariateTaylorSobolevSpace 3 2)
    (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    inclusion32To11CLM u p = u p := by
  rcases p with ⟨ζ, t⟩
  rw [inclusion32To11CLM, eval_mkQuad11CLM, eval_biv32]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, cornerJetCoordCLM_apply, bottomEdgeCoordCLM_apply,
    leftEdgeCoordCLM_apply, mixedDerivCLM_apply, lpProdLeftCLM_apply, lpProdRightCLM_apply]
  rw [integral_Lp_add_Ioo, integral_Lp_add_Ioo, integral_constLpCLM, integral_Lp_smul_Ioo,
    integral_idLp, integral_rl2_eq,
    integral_Lp_add_Ioo, integral_constLpCLM, integral_volterraIntCLM_eq,
    integral_Lp_add_rect, integral_Lp_add_rect, integral_Lp_add_rect, integral_Lp_add_rect,
    integral_Lp_add_rect,
    integral_lpProd_rect, integral_constLpCLM, integral_constLpCLM,
    integral_Lp_smul_rect, integral_lpProd_rect, integral_idLp, integral_constLpCLM,
    integral_lpProd_rect, integral_rl2_eq, integral_constLpCLM,
    integral_lpProd_rect, integral_constLpCLM, integral_volterraIntCLM_eq,
    integral_lpProd_rect, integral_idLp, integral_volterraIntCLM_eq,
    volterraTime2DCLM_def, integral_rlSpace2_rlTime_eq one_pos]
  simp only [show (1 : ℝ) + 1 = 2 by norm_num, gamma_two, div_one, Real.rpow_one, one_mul]
  ring

/-- Bounded second spatial derivative operator
$\partial_\zeta^2 : \mathcal{W}_2^{(3, 2)}([0, 1]^2) \to \mathcal{W}_2^{(1, 1)}([0, 1]^2)$. -/
def spatialDeriv2CLM :
    BivariateTaylorSobolevSpace 3 2 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  mkQuad11CLM
    (cornerJetCoordCLM 3 2 2 0)
    (bottomEdgeCoordCLM 3 2 0)
    (constLpCLM.comp (cornerJetCoordCLM 3 2 2 1) +
      volterraIntCLM.comp (leftEdgeCoordCLM 3 2 2))
    ((lpProdRightCLM (constLpCLM 1)).comp (bottomEdgeCoordCLM 3 2 1) +
      volterraTime2DCLM.comp (mixedDerivCLM 3 2))

/-- Explicit Peano evaluation formula for `spatialDeriv2CLM`. -/
theorem spatialDeriv2CLM_apply (u : BivariateTaylorSobolevSpace 3 2) (ζ t : Icc (0 : ℝ) 1) :
    spatialDeriv2CLM u (ζ, t) =
      u.cornerJet (2, 0) + (t : ℝ) * u.cornerJet (2, 1) +
        (∫ s in Ioo (0 : ℝ) (ζ : ℝ), u.bottomEdge 0 s) +
        (t : ℝ) * (∫ s in Ioo (0 : ℝ) (ζ : ℝ), u.bottomEdge 1 s) +
        (∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 2 τ) +
        ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - q.2) * u.mixedDeriv q := by
  rw [spatialDeriv2CLM, eval_mkQuad11CLM]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    cornerJetCoordCLM_apply, bottomEdgeCoordCLM_apply, leftEdgeCoordCLM_apply, mixedDerivCLM_apply,
    lpProdRightCLM_apply]
  rw [integral_Lp_add_Ioo, integral_constLpCLM, integral_volterraIntCLM_eq,
    integral_Lp_add_rect, integral_lpProd_rect, integral_constLpCLM, integral_volterraTime_eq]
  ring

/-- Bounded first time derivative operator
$\partial_t : \mathcal{W}_2^{(3, 2)}([0, 1]^2) \to \mathcal{W}_2^{(1, 1)}([0, 1]^2)$. -/
def timeDerivCLM :
    BivariateTaylorSobolevSpace 3 2 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  mkQuad11CLM
    (cornerJetCoordCLM 3 2 0 1)
    (constLpCLM.comp (cornerJetCoordCLM 3 2 1 1) +
      (cornerJetCoordCLM 3 2 2 1).smulRight idLp +
      (rlL2CLM 2 two_pos).comp (bottomEdgeCoordCLM 3 2 1))
    (leftEdgeCoordCLM 3 2 0)
    ((lpProdLeftCLM (constLpCLM 1)).comp (leftEdgeCoordCLM 3 2 1) +
      (lpProdLeftCLM idLp).comp (leftEdgeCoordCLM 3 2 2) +
      (rlSpace2DCLM 2 two_pos).comp (mixedDerivCLM 3 2))

/-- Explicit Peano evaluation formula for `timeDerivCLM`. -/
theorem timeDerivCLM_apply (u : BivariateTaylorSobolevSpace 3 2) (ζ t : Icc (0 : ℝ) 1) :
    timeDerivCLM u (ζ, t) =
      u.cornerJet (0, 1) + (ζ : ℝ) * u.cornerJet (1, 1) +
        (ζ : ℝ) ^ 2 / 2 * u.cornerJet (2, 1) +
        (∫ s in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - s) ^ 2 / 2 * u.bottomEdge 1 s) +
        (∫ τ in Ioo (0 : ℝ) (t : ℝ), u.leftEdge 0 τ) +
        (ζ : ℝ) * (∫ τ in Ioo (0 : ℝ) (t : ℝ), u.leftEdge 1 τ) +
        (ζ : ℝ) ^ 2 / 2 * (∫ τ in Ioo (0 : ℝ) (t : ℝ), u.leftEdge 2 τ) +
        ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
          (((ζ : ℝ) - q.1) ^ 2 / 2) * u.mixedDeriv q := by
  rw [timeDerivCLM, eval_mkQuad11CLM]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, cornerJetCoordCLM_apply, bottomEdgeCoordCLM_apply,
    leftEdgeCoordCLM_apply, mixedDerivCLM_apply, lpProdLeftCLM_apply]
  rw [integral_Lp_add_Ioo, integral_Lp_add_Ioo, integral_constLpCLM, integral_Lp_smul_Ioo,
    integral_idLp, integral_rl2_eq,
    integral_Lp_add_rect, integral_Lp_add_rect,
    integral_lpProd_rect, integral_constLpCLM,
    integral_lpProd_rect, integral_idLp,
    integral_rlSpace2_eq]
  ring

/-- Evaluating `timeDerivCLM u` at $t = 0$ recovers the first bottom-edge slice
`bottomSlice u 1`. -/
theorem timeDerivCLM_apply_zero (u : BivariateTaylorSobolevSpace 3 2) (ζ : Icc (0 : ℝ) 1) :
    timeDerivCLM u (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = bottomSlice u 1 ζ := by
  rw [timeDerivCLM_apply, coe_eq_evalCLM, evalCLM_apply]
  simp only [Ioo_self, prod_empty, Measure.restrict_empty, integral_zero_measure,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, initJet_bottomSlice,
    topDeriv_bottomSlice, show (3 : ℕ) - 1 = 2 from rfl, sub_zero, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one, one_mul]
  ring

private def timeSecondDerivSlice (u : BivariateTaylorSobolevSpace 3 2) (ζ : Icc (0 : ℝ) 1) :
    ℝ → ℝ := fun τ ↦
  u.leftEdge 0 τ + (ζ : ℝ) * u.leftEdge 1 τ + (ζ : ℝ) ^ 2 / 2 * u.leftEdge 2 τ +
    ∫ s in Ioo (0 : ℝ) (ζ : ℝ), (((ζ : ℝ) - s) ^ 2 / 2) * u.mixedDeriv (s, τ)

private lemma integrableOn_timeSecondDerivSlice (u : BivariateTaylorSobolevSpace 3 2)
    (ζ : Icc (0 : ℝ) 1) :
    IntegrableOn (timeSecondDerivSlice u ζ) (Ioo (0 : ℝ) 1) volume := by
  have hm := integrable_weighted_mixed u.mixedDeriv
    (w₁ := fun s ↦ ((ζ : ℝ) - s) ^ 2 / 2) (w₂ := fun _ ↦ (1 : ℝ))
    (by fun_prop) continuousOn_const ζ ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hmix : IntegrableOn
      (fun τ ↦ ∫ s in Ioo (0 : ℝ) (ζ : ℝ), (((ζ : ℝ) - s) ^ 2 / 2) * u.mixedDeriv (s, τ))
      (Ioo (0 : ℝ) 1) volume :=
    hm.integral_prod_right.congr (Filter.Eventually.of_forall fun _ ↦ by simp only [mul_one])
  exact (((((Lp.memLp (u.leftEdge 0)).integrable one_le_two).add
    (((Lp.memLp (u.leftEdge 1)).integrable one_le_two).const_mul (ζ : ℝ))).add
    (((Lp.memLp (u.leftEdge 2)).integrable one_le_two).const_mul ((ζ : ℝ) ^ 2 / 2))).add hmix)

private lemma integral_mul_timeSecondDerivSlice (u : BivariateTaylorSobolevSpace 3 2)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (ζ t : Icc (0 : ℝ) 1) :
    ∫ τ in Ioo (0 : ℝ) (t : ℝ), w τ * timeSecondDerivSlice u ζ τ =
      (∫ τ in Ioo (0 : ℝ) (t : ℝ), w τ * u.leftEdge 0 τ) +
      (ζ : ℝ) * (∫ τ in Ioo (0 : ℝ) (t : ℝ), w τ * u.leftEdge 1 τ) +
      (ζ : ℝ) ^ 2 / 2 * (∫ τ in Ioo (0 : ℝ) (t : ℝ), w τ * u.leftEdge 2 τ) +
      ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        (((ζ : ℝ) - q.1) ^ 2 / 2) * w q.2 * u.mixedDeriv q := by
  have hm := integrable_weighted_mixed u.mixedDeriv (w₁ := fun s ↦ ((ζ : ℝ) - s) ^ 2 / 2)
    (by fun_prop) hw ζ t
  have h0 := integrableOn_mul_Lp hw (u.leftEdge 0) t
  have h1 := (integrableOn_mul_Lp hw (u.leftEdge 1) t).const_mul (ζ : ℝ)
  have h2 := (integrableOn_mul_Lp hw (u.leftEdge 2) t).const_mul ((ζ : ℝ) ^ 2 / 2)
  have h3_eq : (fun τ ↦ ∫ s in Ioo (0 : ℝ) (ζ : ℝ),
        (((ζ : ℝ) - s) ^ 2 / 2) * w τ * u.mixedDeriv (s, τ)) =
      fun τ ↦ w τ * ∫ s in Ioo (0 : ℝ) (ζ : ℝ), (((ζ : ℝ) - s) ^ 2 / 2) * u.mixedDeriv (s, τ) := by
    ext τ; rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)
  have h3 : IntegrableOn (fun τ ↦ w τ *
      ∫ s in Ioo (0 : ℝ) (ζ : ℝ), (((ζ : ℝ) - s) ^ 2 / 2) * u.mixedDeriv (s, τ))
      (Ioo (0 : ℝ) (t : ℝ)) volume := h3_eq ▸ hm.integral_prod_right
  have hmix : ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        (((ζ : ℝ) - q.1) ^ 2 / 2) * w q.2 * u.mixedDeriv q =
      ∫ τ in Ioo (0 : ℝ) (t : ℝ), w τ *
        ∫ s in Ioo (0 : ℝ) (ζ : ℝ), (((ζ : ℝ) - s) ^ 2 / 2) * u.mixedDeriv (s, τ) := by
    rw [μ₂_restrict_rect, integral_prod_symm _ hm, h3_eq]
  have h01 : IntegrableOn (fun τ ↦ w τ * u.leftEdge 0 τ + (ζ : ℝ) * (w τ * u.leftEdge 1 τ))
      (Ioo (0 : ℝ) (t : ℝ)) volume := h0.add h1
  have h012 : IntegrableOn (fun τ ↦ w τ * u.leftEdge 0 τ + (ζ : ℝ) * (w τ * u.leftEdge 1 τ) +
      (ζ : ℝ) ^ 2 / 2 * (w τ * u.leftEdge 2 τ)) (Ioo (0 : ℝ) (t : ℝ)) volume := h01.add h2
  rw [integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ show w τ * timeSecondDerivSlice u ζ τ =
      (w τ * u.leftEdge 0 τ + (ζ : ℝ) * (w τ * u.leftEdge 1 τ) +
        (ζ : ℝ) ^ 2 / 2 * (w τ * u.leftEdge 2 τ)) +
      w τ * ∫ s in Ioo (0 : ℝ) (ζ : ℝ), (((ζ : ℝ) - s) ^ 2 / 2) * u.mixedDeriv (s, τ) by
        simp only [timeSecondDerivSlice]; ring),
    integral_add h012 h3, integral_add h01 h2, integral_add h0 h1,
    integral_const_mul, integral_const_mul, hmix]

private lemma timeDerivCLM_eq_add_integral (u : BivariateTaylorSobolevSpace 3 2)
    (ζ t : Icc (0 : ℝ) 1) :
    timeDerivCLM u (ζ, t) =
      bottomSlice u 1 ζ + ∫ τ in Ioo (0 : ℝ) (t : ℝ), timeSecondDerivSlice u ζ τ := by
  have h := integral_mul_timeSecondDerivSlice u (w := fun _ ↦ (1 : ℝ)) continuousOn_const ζ t
  simp only [one_mul, mul_one] at h
  rw [h, ← timeDerivCLM_apply_zero, timeDerivCLM_apply, timeDerivCLM_apply]
  simp only [Ioo_self, prod_empty, Measure.restrict_empty, integral_zero_measure]
  ring

/-- Fundamental theorem of calculus in time for $u \in \mathcal{W}_2^{(3, 2)}([0, 1]^2)$:
$u(\zeta, t) = u(\zeta, 0) + \int_0^t (\partial_t u)(\zeta, \tau)\,d\tau$. -/
theorem eval_biv32_eq_integral_timeDeriv (u : BivariateTaylorSobolevSpace 3 2)
    (ζ t : Icc (0 : ℝ) 1) :
    u (ζ, t) =
      u (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩) +
        ∫ τ in (0 : ℝ)..(t : ℝ),
          if hτ : τ ∈ Icc (0 : ℝ) 1 then timeDerivCLM u (ζ, ⟨τ, hτ⟩) else 0 := by
  have hint_g := integrableOn_timeSecondDerivSlice u ζ
  have hcongr : ∫ τ in (0 : ℝ)..(t : ℝ),
        (if hτ : τ ∈ Icc (0 : ℝ) 1 then timeDerivCLM u (ζ, ⟨τ, hτ⟩) else 0) =
      (t : ℝ) * bottomSlice u 1 ζ +
        ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * timeSecondDerivSlice u ζ τ := by
    rw [intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
    have hpt : ∀ τ ∈ Ioo (0 : ℝ) (t : ℝ),
        (if hτ : τ ∈ Icc (0 : ℝ) 1 then timeDerivCLM u (ζ, ⟨τ, hτ⟩) else 0) =
          bottomSlice u 1 ζ + ∫ r in Ioo (0 : ℝ) τ, timeSecondDerivSlice u ζ r := fun τ hτ ↦ by
      have hτ_mem : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (Ioo_sub_unit t hτ)
      simp only [hτ_mem, ↓reduceDIte]
      exact timeDerivCLM_eq_add_integral u ζ ⟨τ, hτ_mem⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hpt,
      integral_add (integrableOn_const (by simp [Real.volume_Ioo]))
        ((integrableOn_volterra_of_integrableOn hint_g).mono_set (Ioo_sub_unit t)),
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal t.2.1, smul_eq_mul, volterra_integral_eq hint_g t]
  rw [hcongr, integral_mul_timeSecondDerivSlice u (w := fun τ ↦ (t : ℝ) - τ) (by fun_prop) ζ t,
    ← timeDerivCLM_apply_zero, timeDerivCLM_apply, eval_biv32, eval_biv32]
  simp only [Ioo_self, prod_empty, Measure.restrict_empty, integral_zero_measure]
  ring

/-- Interior time differentiability: for any $u \in \mathcal{W}_2^{(3, 2)}([0, 1]^2)$,
$\zeta \in [0, 1]$, $t \in (0, 1)$, and any $F : \mathbb{R} \to \mathbb{R}$ agreeing with
$s \mapsto u(\zeta, s)$ on $[0, 1]$, $F$ is differentiable at $t$ with derivative
`timeDerivCLM u (ζ, t)`. -/
theorem hasDerivAt_eval_time (u : BivariateTaylorSobolevSpace 3 2) (ζ : Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {F : ℝ → ℝ}
    (hF : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), F s = u (ζ, ⟨s, hs⟩)) :
    HasDerivAt F (timeDerivCLM u (ζ, ⟨t, Ioo_subset_Icc_self ht⟩)) t := by
  let g : ℝ → ℝ := fun τ ↦ if hτ : τ ∈ Icc (0 : ℝ) 1 then timeDerivCLM u (ζ, ⟨τ, hτ⟩) else 0
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    continuousOn_dite_Icc <|
      (continuous_coe_biv 1 1 (timeDerivCLM u)).comp (continuous_const.prodMk continuous_id)
  have hint : IntervalIntegrable g volume 0 t :=
    (hg_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hftc := intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono Ioo_subset_Icc_self) t ht)
    ((hg_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds ht.1 ht.2))
  have hderiv : HasDerivAt
      (fun r ↦ u (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩) + ∫ τ in (0 : ℝ)..r, g τ) (g t) t := by
    simpa using hftc.const_add (u (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩))
  have heq : F =ᶠ[𝓝 t]
      fun r ↦ u (ζ, ⟨0, left_mem_Icc.mpr zero_le_one⟩) + ∫ τ in (0 : ℝ)..r, g τ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [hF r (Ioo_subset_Icc_self hr),
      eval_biv32_eq_integral_timeDeriv u ζ ⟨r, Ioo_subset_Icc_self hr⟩]
  have hgt : g t = timeDerivCLM u (ζ, ⟨t, Ioo_subset_Icc_self ht⟩) := by
    simp only [g, Ioo_subset_Icc_self ht, ↓reduceDIte]
  exact hgt ▸ hderiv.congr_of_eventuallyEq heq

/-- On smooth tensor products `f ⊗ g` with $g \in C^2([0, 1])$, `timeDerivCLM` evaluates to
$f(\zeta) g'(t)$. -/
theorem timeDerivCLM_tensorProd_ofContDiffOn (f : TaylorSobolevSpace 3 0 1)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (0 : ℝ) 1)) (ζ t : Icc (0 : ℝ) 1) :
    timeDerivCLM (tensorProd f (ofContDiffOn 2 0 1 g hg)) (ζ, t) =
      f ζ * iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) (t : ℝ) := by
  let L : ℝ → ℝ := fun r ↦ timeDerivCLM (tensorProd f (ofContDiffOn 2 0 1 g hg)) (ζ, clampUnit r)
  let R : ℝ → ℝ := fun r ↦ f ζ * iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) r
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) :=
    ((continuous_coe_biv 1 1 _).comp (continuous_const.prodMk continuous_clampUnit)).continuousOn
  have hR_cont : ContinuousOn R (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hg.continuousOn_iteratedDerivWithin (by norm_num)
      (uniqueDiffOn_Icc zero_lt_one))
  have hEq := eqOn_Icc_of_eqOn_Ioo hL_cont hR_cont fun r hr ↦ by
    have hmem : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
    have hd1 := hasDerivAt_eval_time (tensorProd f (ofContDiffOn 2 0 1 g hg)) ζ hr
      (F := fun s ↦ f ζ * g s) fun s hs ↦ by rw [tensorProd_apply, ofContDiffOn_apply]
    have hg_da : HasDerivAt g (derivWithin g (Icc (0 : ℝ) 1) r) r := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
      exact ((hg.differentiableOn (by norm_num) r hmem).differentiableAt
        (Icc_mem_nhds hr.1 hr.2)).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ f ζ * g s)
        (f ζ * iteratedDerivWithin 1 g (Icc (0 : ℝ) 1) r) r := by
      rw [iteratedDerivWithin_one]; exact hg_da.const_mul (f ζ)
    dsimp only [L, R]; rw [clampUnit_of_mem hmem]; exact hd1.unique hd2
  simpa only [L, R, clampUnit_of_mem t.2] using hEq t.2

private def spaceThirdDerivSlice (u : BivariateTaylorSobolevSpace 3 2) (t : Icc (0 : ℝ) 1) :
    ℝ → ℝ := fun s ↦
  u.bottomEdge 0 s + (t : ℝ) * u.bottomEdge 1 s +
    ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (s, τ)

private lemma integrableOn_spaceThirdDerivSlice (u : BivariateTaylorSobolevSpace 3 2)
    (t : Icc (0 : ℝ) 1) :
    IntegrableOn (spaceThirdDerivSlice u t) (Ioo (0 : ℝ) 1) volume := by
  have hm := integrable_weighted_mixed u.mixedDeriv (w₁ := fun _ ↦ (1 : ℝ))
    (w₂ := fun τ ↦ (t : ℝ) - τ) continuousOn_const (by fun_prop)
    ⟨1, right_mem_Icc.mpr zero_le_one⟩ t
  have hmix : IntegrableOn
      (fun s ↦ ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (s, τ))
      (Ioo (0 : ℝ) 1) volume :=
    hm.integral_prod_left.congr (Filter.Eventually.of_forall fun _ ↦ by simp only [one_mul])
  exact (((Lp.memLp (u.bottomEdge 0)).integrable one_le_two).add
    (((Lp.memLp (u.bottomEdge 1)).integrable one_le_two).const_mul (t : ℝ))).add hmix

private lemma integral_mul_spaceThirdDerivSlice (u : BivariateTaylorSobolevSpace 3 2)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (ζ t : Icc (0 : ℝ) 1) :
    ∫ s in Ioo (0 : ℝ) (ζ : ℝ), w s * spaceThirdDerivSlice u t s =
      (∫ s in Ioo (0 : ℝ) (ζ : ℝ), w s * u.bottomEdge 0 s) +
      (t : ℝ) * (∫ s in Ioo (0 : ℝ) (ζ : ℝ), w s * u.bottomEdge 1 s) +
      ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        w q.1 * ((t : ℝ) - q.2) * u.mixedDeriv q := by
  have hm := integrable_weighted_mixed u.mixedDeriv hw (w₂ := fun τ ↦ (t : ℝ) - τ) (by fun_prop) ζ t
  have h0 := integrableOn_mul_Lp hw (u.bottomEdge 0) ζ
  have h1 := (integrableOn_mul_Lp hw (u.bottomEdge 1) ζ).const_mul (t : ℝ)
  have h2_eq : (fun s ↦ ∫ τ in Ioo (0 : ℝ) (t : ℝ), w s * ((t : ℝ) - τ) * u.mixedDeriv (s, τ)) =
      fun s ↦ w s * ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (s, τ) := by
    ext s; rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ by ring)
  have h2 : IntegrableOn (fun s ↦ w s *
      ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (s, τ))
      (Ioo (0 : ℝ) (ζ : ℝ)) volume := h2_eq ▸ hm.integral_prod_left
  have hmix : ∫ q in Ioo (0 : ℝ) (ζ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ),
        w q.1 * ((t : ℝ) - q.2) * u.mixedDeriv q =
      ∫ s in Ioo (0 : ℝ) (ζ : ℝ), w s *
        ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (s, τ) := by
    rw [μ₂_restrict_rect, integral_prod _ hm, h2_eq]
  have h01 : IntegrableOn (fun s ↦ w s * u.bottomEdge 0 s + (t : ℝ) * (w s * u.bottomEdge 1 s))
      (Ioo (0 : ℝ) (ζ : ℝ)) volume := h0.add h1
  rw [integral_congr_ae (Filter.Eventually.of_forall fun s ↦ show w s * spaceThirdDerivSlice u t s =
      (w s * u.bottomEdge 0 s + (t : ℝ) * (w s * u.bottomEdge 1 s)) +
      w s * ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.mixedDeriv (s, τ) by
        simp only [spaceThirdDerivSlice]; ring),
    integral_add h01 h2, integral_add h0 h1, integral_const_mul, hmix]

private lemma spatialDeriv2CLM_eq_add_integral (u : BivariateTaylorSobolevSpace 3 2)
    (ζ t : Icc (0 : ℝ) 1) :
    spatialDeriv2CLM u (ζ, t) =
      spatialDeriv2CLM u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) +
        ∫ s in Ioo (0 : ℝ) (ζ : ℝ), spaceThirdDerivSlice u t s := by
  have h := integral_mul_spaceThirdDerivSlice u (w := fun _ ↦ (1 : ℝ)) continuousOn_const ζ t
  simp only [one_mul] at h
  rw [h, spatialDeriv2CLM_apply, spatialDeriv2CLM_apply]
  simp only [Ioo_self, empty_prod, Measure.restrict_empty, integral_zero_measure]
  ring

/-- Iterated spatial fundamental theorem of calculus for $u \in \mathcal{W}_2^{(3, 2)}([0, 1]^2)$
in terms of the left-edge first spatial jet and `spatialDeriv2CLM`. -/
theorem eval_biv32_eq_double_integral_space2 (u : BivariateTaylorSobolevSpace 3 2)
    (ζ t : Icc (0 : ℝ) 1) :
    u (ζ, t) =
      u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) +
        ∫ r in (0 : ℝ)..(ζ : ℝ),
          ((u.cornerJet (1, 0) + (t : ℝ) * u.cornerJet (1, 1) +
              ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 1 τ) +
            ∫ s in (0 : ℝ)..r,
              if hs : s ∈ Icc (0 : ℝ) 1 then spatialDeriv2CLM u (⟨s, hs⟩, t) else 0) := by
  let A₁ : ℝ := u.cornerJet (1, 0) + (t : ℝ) * u.cornerJet (1, 1) +
    ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 1 τ
  let A₂ : ℝ := spatialDeriv2CLM u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t)
  let h : ℝ → ℝ := spaceThirdDerivSlice u t
  have hh_int : IntegrableOn h (Ioo (0 : ℝ) 1) volume := integrableOn_spaceThirdDerivSlice u t
  have hP₁_int := integrableOn_volterra_of_integrableOn hh_int
  have hinner : ∀ r ∈ Ioo (0 : ℝ) (ζ : ℝ),
      (∫ s in (0 : ℝ)..r,
          if hs : s ∈ Icc (0 : ℝ) 1 then spatialDeriv2CLM u (⟨s, hs⟩, t) else 0) =
        A₂ * r + ∫ w in Ioo (0 : ℝ) r, (r - w) * h w := fun r hr ↦ by
    have hr_mem : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (Ioo_sub_unit ζ hr)
    rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
    have hpt : ∀ s ∈ Ioo (0 : ℝ) r,
        (if hs : s ∈ Icc (0 : ℝ) 1 then spatialDeriv2CLM u (⟨s, hs⟩, t) else 0) =
          A₂ + ∫ w in Ioo (0 : ℝ) s, h w := fun s hs ↦ by
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (Ioo_sub_unit ⟨r, hr_mem⟩ hs)
      simp only [hs_mem, ↓reduceDIte]
      exact spatialDeriv2CLM_eq_add_integral u ⟨s, hs_mem⟩ t
    rw [setIntegral_congr_fun measurableSet_Ioo hpt,
      integral_add (integrableOn_const (by simp [Real.volume_Ioo]))
        (hP₁_int.mono_set (Ioo_sub_unit ⟨r, hr_mem⟩)),
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hr.1.le, smul_eq_mul, mul_comm,
      volterra_integral_eq hh_int ⟨r, hr_mem⟩]
  have hvol2 : ∫ r in Ioo (0 : ℝ) (ζ : ℝ), ∫ w in Ioo (0 : ℝ) r, (r - w) * h w =
      ∫ w in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - w) ^ 2 / 2 * h w := by
    have h0 : ∫ r in Ioo (0 : ℝ) (ζ : ℝ), ∫ w in Ioo (0 : ℝ) r, (r - w) * h w =
        ∫ r in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - r) * ∫ w in Ioo (0 : ℝ) r, h w := by
      rw [← volterra_integral_eq hP₁_int ζ]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
        (volterra_integral_eq hh_int ⟨r, Ioo_subset_Icc_self (Ioo_sub_unit ζ hr)⟩).symm
    have h1 := riemannLiouvilleIntegral_volterra_eq two_pos hh_int ζ
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
      show (2 : ℝ) - 1 = 1 by norm_num, gamma_two, add_sub_cancel_right,
      show (2 : ℝ) + 1 = 3 by norm_num, gamma_three] at h1
    simp only [Real.rpow_one, div_one, smul_eq_mul] at h1
    refine h0.trans (h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)))
    dsimp only; rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hP₂_int : IntegrableOn (fun r ↦ ∫ w in Ioo (0 : ℝ) r, (r - w) * h w)
      (Ioo (0 : ℝ) (ζ : ℝ)) volume :=
    ((integrableOn_volterra_of_integrableOn hP₁_int).mono_set (Ioo_sub_unit ζ)).congr_fun
      (fun r hr ↦ volterra_integral_eq hh_int ⟨r, Ioo_subset_Icc_self (Ioo_sub_unit ζ hr)⟩)
      measurableSet_Ioo
  have houter : ∫ r in (0 : ℝ)..(ζ : ℝ),
        (A₁ + ∫ s in (0 : ℝ)..r,
          if hs : s ∈ Icc (0 : ℝ) 1 then spatialDeriv2CLM u (⟨s, hs⟩, t) else 0) =
      A₁ * (ζ : ℝ) + A₂ * ((ζ : ℝ) ^ 2 / 2) +
        ∫ w in Ioo (0 : ℝ) (ζ : ℝ), ((ζ : ℝ) - w) ^ 2 / 2 * h w := by
    rw [intervalIntegral.integral_of_le ζ.2.1, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by rw [hinner r hr]]
    have hA₁_int : IntegrableOn (fun _ : ℝ ↦ A₁) (Ioo (0 : ℝ) (ζ : ℝ)) volume :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hA₂_int : IntegrableOn (fun r : ℝ ↦ A₂ * r) (Ioo (0 : ℝ) (ζ : ℝ)) volume :=
      (continuousOn_const.mul continuousOn_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hA₁₂_int : IntegrableOn (fun r : ℝ ↦ A₁ + A₂ * r) (Ioo (0 : ℝ) (ζ : ℝ)) volume :=
      hA₁_int.add hA₂_int
    rw [integral_congr_ae (Filter.Eventually.of_forall fun r ↦ show
        A₁ + (A₂ * r + ∫ w in Ioo (0 : ℝ) r, (r - w) * h w) =
          (A₁ + A₂ * r) + ∫ w in Ioo (0 : ℝ) r, (r - w) * h w by ring),
      integral_add hA₁₂_int hP₂_int, integral_add hA₁_int hA₂_int,
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ζ.2.1,
      smul_eq_mul, mul_comm (ζ : ℝ) A₁, integral_const_mul,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ζ.2.1,
      integral_id, zero_pow two_ne_zero, sub_zero, hvol2]
  rw [houter, integral_mul_spaceThirdDerivSlice u (w := fun s ↦ ((ζ : ℝ) - s) ^ 2 / 2)
    (by fun_prop) ζ t, eval_biv32, eval_biv32]
  simp only [A₁, A₂, spatialDeriv2CLM_apply, Ioo_self, empty_prod, Measure.restrict_empty,
    integral_zero_measure]
  ring

/-- Interior second spatial differentiability: for any $u \in \mathcal{W}_2^{(3, 2)}([0, 1]^2)$,
$\zeta \in (0, 1)$, $t \in [0, 1]$, and any $F : \mathbb{R} \to \mathbb{R}$ agreeing with
$s \mapsto u(s, t)$ on $[0, 1]$, `deriv F` is differentiable at $\zeta$ with derivative
`spatialDeriv2CLM u (ζ, t)`. -/
theorem hasDerivAt_eval_space2 (u : BivariateTaylorSobolevSpace 3 2)
    {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) {F : ℝ → ℝ}
    (hF : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), F s = u (⟨s, hs⟩, t)) :
    HasDerivAt (deriv F) (spatialDeriv2CLM u (⟨ζ, Ioo_subset_Icc_self hζ⟩, t)) ζ := by
  let g₂ : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then spatialDeriv2CLM u (⟨s, hs⟩, t) else 0
  have hg₂_cont : ContinuousOn g₂ (Icc (0 : ℝ) 1) :=
    continuousOn_dite_Icc <|
      (continuous_coe_biv 1 1 (spatialDeriv2CLM u)).comp (continuous_id.prodMk continuous_const)
  let A₁ : ℝ := u.cornerJet (1, 0) + (t : ℝ) * u.cornerJet (1, 1) +
    ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 1 τ
  let g₁ : ℝ → ℝ := fun r ↦ A₁ + ∫ s in (0 : ℝ)..r, g₂ s
  have hg₁_cont : ContinuousOn g₁ (Icc (0 : ℝ) 1) :=
    continuousOn_const.add <|
      (intervalIntegral.continuousOn_primitive_interval'
        (hg₂_cont.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc).mono Icc_subset_uIcc
  have hderiv_g₁ : HasDerivAt g₁ (g₂ ζ) ζ := by
    have hint : IntervalIntegrable g₂ volume 0 ζ :=
      (hg₂_cont.mono (Icc_subset_Icc_right hζ.2.le)).intervalIntegrable_of_Icc hζ.1.le
    have hftc := intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg₂_cont.mono Ioo_subset_Icc_self) ζ hζ)
      ((hg₂_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hζ.1 hζ.2))
    simpa [g₁] using hftc.const_add A₁
  have hderiv_F : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt F (g₁ r) r := fun r hr ↦ by
    have hint : IntervalIntegrable g₁ volume 0 r :=
      (hg₁_cont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
    have hftc := intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg₁_cont.mono Ioo_subset_Icc_self) r hr)
      ((hg₁_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))
    have hadd : HasDerivAt
        (fun x ↦ u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) + ∫ y in (0 : ℝ)..x, g₁ y) (g₁ r) r := by
      simpa using hftc.const_add (u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t))
    have hEq : F =ᶠ[𝓝 r]
        fun x ↦ u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) + ∫ y in (0 : ℝ)..x, g₁ y := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      rw [hF x (Ioo_subset_Icc_self hx),
        eval_biv32_eq_double_integral_space2 u ⟨x, Ioo_subset_Icc_self hx⟩ t]
    exact hadd.congr_of_eventuallyEq hEq
  have hEq_deriv : deriv F =ᶠ[𝓝 ζ] g₁ := by
    filter_upwards [Ioo_mem_nhds hζ.1 hζ.2] with r hr
    exact (hderiv_F r hr).deriv
  have hg₂ζ : g₂ ζ = spatialDeriv2CLM u (⟨ζ, Ioo_subset_Icc_self hζ⟩, t) := by
    simp only [g₂, Ioo_subset_Icc_self hζ, ↓reduceDIte]
  exact hg₂ζ ▸ hderiv_g₁.congr_of_eventuallyEq hEq_deriv

/-- Global differentiable spatial extension of $s \mapsto u(s, t)$ whose second derivative on
$[0, 1]$ agrees with `spatialDeriv2CLM u (·, t)`. -/
theorem exists_hasDerivAt_eval_space2 (u : BivariateTaylorSobolevSpace 3 2) (t : Icc (0 : ℝ) 1) :
    ∃ G g₁ : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt G (g₁ x) x) ∧
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1), HasDerivAt g₁ (spatialDeriv2CLM u (⟨x, hx⟩, t)) x) ∧
      (∀ ζ : Icc (0 : ℝ) 1, G (ζ : ℝ) = u (ζ, t)) := by
  let g₂ : ℝ → ℝ := fun s ↦ spatialDeriv2CLM u (clampUnit s, t)
  have hg₂_cont : Continuous g₂ :=
    (continuous_coe_biv 1 1 (spatialDeriv2CLM u)).comp
      (continuous_clampUnit.prodMk continuous_const)
  let A₁ : ℝ := u.cornerJet (1, 0) + (t : ℝ) * u.cornerJet (1, 1) +
    ∫ τ in Ioo (0 : ℝ) (t : ℝ), ((t : ℝ) - τ) * u.leftEdge 1 τ
  let g₁ : ℝ → ℝ := fun r ↦ A₁ + ∫ s in (0 : ℝ)..r, g₂ s
  have hg₁_deriv : ∀ x : ℝ, HasDerivAt g₁ (g₂ x) x := fun x ↦ by
    simpa [g₁] using (intervalIntegral.integral_hasDerivAt_right (hg₂_cont.intervalIntegrable 0 x)
      hg₂_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg₂_cont.continuousAt).const_add A₁
  have hg₁_cont : Continuous g₁ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hg₁_deriv x).continuousAt
  let G : ℝ → ℝ := fun x ↦
    u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) + ∫ r in (0 : ℝ)..x, g₁ r
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (g₁ x) x := fun x ↦ by
    simpa [G] using (intervalIntegral.integral_hasDerivAt_right (hg₁_cont.intervalIntegrable 0 x)
      hg₁_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg₁_cont.continuousAt).const_add
        (u (⟨0, left_mem_Icc.mpr zero_le_one⟩, t))
  refine ⟨G, g₁, hG_deriv, fun x hx ↦ ?_, fun ζ ↦ ?_⟩
  · simpa only [g₂, clampUnit_of_mem hx] using hg₁_deriv x
  · rw [eval_biv32_eq_double_integral_space2 u ζ t]
    dsimp only [G, g₁, A₁]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ζ.2.1] at hr
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hr.2.trans ζ.2.2)⟩
    simp only [g₂, hs_mem, ↓reduceDIte, clampUnit_of_mem hs_mem]

/-- Interior second iterated spatial derivative of $u \in \mathcal{W}_2^{(3, 2)}([0, 1]^2)$ agrees
with `spatialDeriv2CLM u`. -/
theorem iteratedDeriv_two_eval_space (u : BivariateTaylorSobolevSpace 3 2)
    {ζ : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) (t : Icc (0 : ℝ) 1) {F : ℝ → ℝ}
    (hF : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), F s = u (⟨s, hs⟩, t)) :
    iteratedDeriv 2 F ζ = spatialDeriv2CLM u (⟨ζ, Ioo_subset_Icc_self hζ⟩, t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_eval_space2 u hζ t hF).deriv

/-- On smooth tensor products `f ⊗ g` with $f \in C^3([0, 1])$, `spatialDeriv2CLM` evaluates to
$f''(\zeta) g(t)$. -/
theorem spatialDeriv2CLM_tensorProd_ofContDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc (0 : ℝ) 1)) (g : TaylorSobolevSpace 2 0 1)
    (ζ t : Icc (0 : ℝ) 1) :
    spatialDeriv2CLM (tensorProd (ofContDiffOn 3 0 1 f hf) g) (ζ, t) =
      iteratedDerivWithin 2 f (Icc (0 : ℝ) 1) (ζ : ℝ) * g t := by
  let L : ℝ → ℝ := fun r ↦
    spatialDeriv2CLM (tensorProd (ofContDiffOn 3 0 1 f hf) g) (clampUnit r, t)
  let R : ℝ → ℝ := fun r ↦ iteratedDerivWithin 2 f (Icc (0 : ℝ) 1) r * g t
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) :=
    ((continuous_coe_biv 1 1 _).comp (continuous_clampUnit.prodMk continuous_const)).continuousOn
  have hR_cont : ContinuousOn R (Icc (0 : ℝ) 1) :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc zero_lt_one)).mul
      continuousOn_const
  have hEq := eqOn_Icc_of_eqOn_Ioo hL_cont hR_cont fun r hr ↦ by
    have hmem : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
    have h1 := iteratedDeriv_two_eval_space (tensorProd (ofContDiffOn 3 0 1 f hf) g) hr t
      (F := fun s ↦ f s * g t) fun s hs ↦ by rw [tensorProd_apply, ofContDiffOn_apply]
    have h2 : iteratedDeriv 2 (fun s ↦ f s * g t) r = iteratedDeriv 2 f r * g t := by
      have heq : (fun s ↦ f s * g t) = (g t) • f := by ext s; simp [mul_comm]
      rw [heq, iteratedDeriv_const_smul_field, smul_eq_mul, mul_comm]
    have h3 : iteratedDerivWithin 2 f (Icc (0 : ℝ) 1) r = iteratedDeriv 2 f r := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, iteratedDeriv_succ, iteratedDeriv_one,
        derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    dsimp only [L, R]; rw [clampUnit_of_mem hmem, ← h1, h2, h3]
  simpa only [L, R, clampUnit_of_mem ζ.2] using hEq ζ.2

end DifferentialOperators

/-! ### Bounded Caputo Time-Fractional Derivative Operators -/

section CaputoOperators

private def caputoTimeRegularCLM (α : ℝ) (hα1 : α < 1) :
    BivariateTaylorSobolevSpace 3 2 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  mkQuad11CLM
    0
    0
    ((rlL2CLM (1 - α) (sub_pos.mpr hα1)).comp (leftEdgeCoordCLM 3 2 0))
    ((lpProdLeftCLM (constLpCLM 1)).comp
        ((rlL2CLM (1 - α) (sub_pos.mpr hα1)).comp (leftEdgeCoordCLM 3 2 1)) +
      (lpProdLeftCLM idLp).comp
        ((rlL2CLM (1 - α) (sub_pos.mpr hα1)).comp (leftEdgeCoordCLM 3 2 2)) +
      (rlSpace2DCLM 2 two_pos).comp
        ((rlTime2DCLM (1 - α) (sub_pos.mpr hα1)).comp (mixedDerivCLM 3 2)))

private def caputoTimeSingularCLM (α : ℝ) (hαhalf : α < 1 / 2) :
    BivariateTaylorSobolevSpace 3 2 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  mkQuad11CLM
    0
    0
    ((cornerJetCoordCLM 3 2 0 1).smulRight (rpowNegLp α hαhalf))
    ((cornerJetCoordCLM 3 2 1 1).smulRight (lpProd (constLpCLM 1) (rpowNegLp α hαhalf)) +
      (cornerJetCoordCLM 3 2 2 1).smulRight (lpProd idLp (rpowNegLp α hαhalf)) +
      (lpProdRightCLM (rpowNegLp α hαhalf)).comp
        ((rlL2CLM 2 two_pos).comp (bottomEdgeCoordCLM 3 2 1)))

private lemma caputoTimeSingularCLM_apply {α : ℝ} (hαhalf : α < 1 / 2)
    (u : BivariateTaylorSobolevSpace 3 2) (ζ t : Icc (0 : ℝ) 1) :
    caputoTimeSingularCLM α hαhalf u (ζ, t) =
      bottomSlice u 1 ζ * ((t : ℝ) ^ (1 - α) / Real.Gamma (2 - α)) := by
  rw [caputoTimeSingularCLM, eval_mkQuad11CLM]
  simp only [zero_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, cornerJetCoordCLM_apply,
    bottomEdgeCoordCLM_apply, lpProdRightCLM_apply, zero_add]
  rw [integral_Lp_zero_Ioo, zero_add, integral_Lp_smul_Ioo, integral_rpowNegLp,
    integral_Lp_add_rect, integral_Lp_add_rect,
    integral_Lp_smul_rect, integral_lpProd_rect, integral_constLpCLM, integral_rpowNegLp,
    integral_Lp_smul_rect, integral_lpProd_rect, integral_idLp, integral_rpowNegLp,
    integral_lpProd_rect, integral_rl2_eq, integral_rpowNegLp,
    ← timeDerivCLM_apply_zero, timeDerivCLM_apply]
  simp only [Ioo_self, prod_empty, Measure.restrict_empty, integral_zero_measure]
  ring

private lemma caputoTimeSingularCLM_eq_zero_of_mem {α : ℝ} (hαhalf : α < 1 / 2)
    {u : BivariateTaylorSobolevSpace 3 2} (hu : u ∈ bivZeroVelSubmodule32) :
    caputoTimeSingularCLM α hαhalf u = 0 := by
  obtain ⟨hc, hb⟩ := mem_bivZeroVelSubmodule32_iff_components.mp hu
  apply ext_biv_components
  · ext _; simp [caputoTimeSingularCLM]
  · ext _; simp [caputoTimeSingularCLM]
  · ext _; simp [caputoTimeSingularCLM, hc 0]
  · simp only [caputoTimeSingularCLM, mkQuad11CLM_apply, mixedDeriv_mkQuad, mixedDeriv_zero,
      add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, cornerJetCoordCLM_apply, bottomEdgeCoordCLM_apply,
      hc 1, hc 2, hb, zero_smul, map_zero, add_zero]

private lemma caputoTimeRegularCLM_apply {α : ℝ} (hα1 : α < 1)
    (u : BivariateTaylorSobolevSpace 3 2) (ζ t : Icc (0 : ℝ) 1) :
    caputoTimeRegularCLM α hα1 u (ζ, t) =
      riemannLiouvilleIntegral (1 - α) 0
        (fun τ ↦ if hτ : τ ∈ Icc (0 : ℝ) 1 then
          timeDerivCLM u (ζ, ⟨τ, hτ⟩) - bottomSlice u 1 ζ else 0) (t : ℝ) := by
  have hβ : 0 < 1 - α := sub_pos.mpr hα1
  have hβ1 : (1 - α) + 1 = 2 - α := by ring
  have hcongr : riemannLiouvilleIntegral (1 - α) 0
        (fun τ ↦ if hτ : τ ∈ Icc (0 : ℝ) 1 then
          timeDerivCLM u (ζ, ⟨τ, hτ⟩) - bottomSlice u 1 ζ else 0) (t : ℝ) =
      riemannLiouvilleIntegral (1 - α) 0
        (fun τ ↦ ∫ r in Ioo (0 : ℝ) τ, timeSecondDerivSlice u ζ r) (t : ℝ) := by
    refine riemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (Ioo_sub_unit t hτ)
    simp only [hτ_mem, ↓reduceDIte]
    rw [timeDerivCLM_eq_add_integral u ζ ⟨τ, hτ_mem⟩, add_sub_cancel_left]
  rw [hcongr, riemannLiouvilleIntegral_volterra_eq hβ (integrableOn_timeSecondDerivSlice u ζ) t,
    riemannLiouvilleIntegral_def, add_sub_cancel_right, hβ1]
  have hw₂ : ContinuousOn (fun τ : ℝ ↦ ((t : ℝ) - τ) ^ (1 - α) / Real.Gamma (2 - α))
      (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hβ.le).div_const _
  simp_rw [smul_eq_mul]
  rw [integral_mul_timeSecondDerivSlice u hw₂ ζ t, caputoTimeRegularCLM, eval_mkQuad11CLM]
  simp only [zero_apply, add_apply, ContinuousLinearMap.comp_apply, leftEdgeCoordCLM_apply,
    mixedDerivCLM_apply, lpProdLeftCLM_apply, zero_add]
  rw [integral_Lp_zero_Ioo, zero_add, integral_rlL2CLM_eq hβ, integral_Lp_add_rect,
    integral_Lp_add_rect, integral_lpProd_rect, integral_constLpCLM, integral_rlL2CLM_eq hβ,
    integral_lpProd_rect, integral_idLp, integral_rlL2CLM_eq hβ,
    integral_rlSpace2_rlTime_eq hβ, hβ1]
  simp only [riemannLiouvilleIntegral_def, show (2 - α) - 1 = 1 - α by ring, smul_eq_mul]
  ring

/-- Bounded Caputo time-fractional derivative operator
${}_{0^+}^c D_t^\alpha : \mathcal{W}_2^{(3, 2)}([0, 1]^2) \to \mathcal{W}_2^{(1, 1)}([0, 1]^2)$
for $\alpha < 1/2$. -/
def caputoTimeCLM (α : ℝ) (hαhalf : α < 1 / 2) :
    BivariateTaylorSobolevSpace 3 2 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  caputoTimeSingularCLM α hαhalf + caputoTimeRegularCLM α (by linarith)

/-- Pointwise evaluation of `caputoTimeCLM` as the Riemann--Liouville fractional integral of
`timeDerivCLM`. -/
theorem caputoTimeCLM_apply {α : ℝ} (hαhalf : α < 1 / 2) (u : BivariateTaylorSobolevSpace 3 2)
    (ζ t : Icc (0 : ℝ) 1) :
    caputoTimeCLM α hαhalf u (ζ, t) =
      riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then timeDerivCLM u (ζ, ⟨s, hs⟩) else 0) (t : ℝ) := by
  have hα1 : α < 1 := by linarith
  have hβ : 0 < 1 - α := sub_pos.mpr hα1
  change (caputoTimeSingularCLM α hαhalf u + caputoTimeRegularCLM α hα1 u) (ζ, t) = _
  rw [biv11_add_apply, caputoTimeSingularCLM_apply hαhalf, caputoTimeRegularCLM_apply hα1]
  have hconst : bottomSlice u 1 ζ * ((t : ℝ) ^ (1 - α) / Real.Gamma (2 - α)) =
      riemannLiouvilleIntegral (1 - α) 0 (fun _ ↦ bottomSlice u 1 ζ) (t : ℝ) := by
    rw [riemannLiouvilleIntegral_const hβ t.2.1, sub_zero, show (1 - α) + 1 = 2 - α by ring,
      smul_eq_mul, mul_comm]
  have hc_int : RiemannLiouvilleIntegrable (1 - α) 0 (fun _ ↦ bottomSlice u 1 ζ) (t : ℝ) :=
    ContinuousOn.riemannLiouvilleIntegrable hβ continuousOn_const
  have hr_cont : ContinuousOn
      (fun τ ↦ if hτ : τ ∈ Icc (0 : ℝ) 1 then
        timeDerivCLM u (ζ, ⟨τ, hτ⟩) - bottomSlice u 1 ζ else 0) (Icc (0 : ℝ) (t : ℝ)) :=
    (continuousOn_dite_Icc <|
      ((continuous_coe_biv 1 1 (timeDerivCLM u)).comp
        (continuous_const.prodMk continuous_id)).sub continuous_const).mono
      (Icc_subset_Icc_right t.2.2)
  have hr_int := ContinuousOn.riemannLiouvilleIntegrable hβ hr_cont
  rw [hconst, ← riemannLiouvilleIntegral_add hc_int hr_int]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs1 : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (Ioo_sub_unit t hs)
  simp only [Pi.add_apply, hs1, ↓reduceDIte, add_sub_cancel]

/-- Pointwise evaluation of `caputoTimeCLM` agrees with `MeasureTheory.caputoDeriv` for any
function $F : \mathbb{R} \to \mathbb{R}$ matching $s \mapsto u(\zeta, s)$ on $[0, 1]$. -/
theorem caputoTimeCLM_apply_eq_caputoDeriv {α : ℝ} (hαhalf : α < 1 / 2)
    (u : BivariateTaylorSobolevSpace 3 2) (ζ t : Icc (0 : ℝ) 1) {F : ℝ → ℝ}
    (hF : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), F s = u (ζ, ⟨s, hs⟩)) :
    caputoTimeCLM α hαhalf u (ζ, t) = caputoDeriv α 0 F (t : ℝ) := by
  rw [caputoTimeCLM_apply, caputoDeriv_def]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs_oo : s ∈ Ioo (0 : ℝ) 1 := Ioo_sub_unit t hs
  have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs_oo
  simp only [hs_cc, ↓reduceDIte]
  exact (hasDerivAt_eval_time u ζ hs_oo hF).deriv.symm

/-- On smooth tensor products `f ⊗ g` with $g \in C^2([0, 1])$, `caputoTimeCLM` evaluates to
$f(\zeta) \, ({}_{0^+}^c D_t^\alpha g)(t)$. -/
theorem caputoTimeCLM_tensorProd_ofContDiffOn {α : ℝ} (hαhalf : α < 1 / 2)
    (f : TaylorSobolevSpace 3 0 1) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Icc (0 : ℝ) 1))
    (ζ t : Icc (0 : ℝ) 1) :
    caputoTimeCLM α hαhalf (tensorProd f (ofContDiffOn 2 0 1 g hg)) (ζ, t) =
      f ζ * caputoDeriv α 0 g (t : ℝ) := by
  rw [caputoTimeCLM_apply_eq_caputoDeriv hαhalf _ ζ t (F := (f ζ) • g)
    fun s hs ↦ by simp [tensorProd_apply, ofContDiffOn_apply]]
  rw [← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one, smul_eq_mul]

/-- Bounded Caputo time-fractional derivative operator on the zero-initial-velocity subspace
$\mathcal{W}_{2, \dot{0}}^{(3, 2)}([0, 1]^2)$ for all $\alpha < 1$. -/
def caputoTimeZeroVelCLM (α : ℝ) (hα1 : α < 1) :
    bivZeroVelSubmodule32 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  (caputoTimeRegularCLM α hα1).comp bivZeroVelSubmodule32.subtypeL

/-- Pointwise evaluation of `caputoTimeZeroVelCLM` as the Riemann--Liouville fractional integral
of `timeDerivCLM`. -/
theorem caputoTimeZeroVelCLM_apply {α : ℝ} (hα1 : α < 1) (u : bivZeroVelSubmodule32)
    (ζ t : Icc (0 : ℝ) 1) :
    caputoTimeZeroVelCLM α hα1 u (ζ, t) =
      riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ if hs : s ∈ Icc (0 : ℝ) 1 then timeDerivCLM u.1 (ζ, ⟨s, hs⟩) else 0) (t : ℝ) := by
  have hb0 : bottomSlice u.1 1 = 0 := mem_bivZeroVelSubmodule32_iff.mp u.2
  change caputoTimeRegularCLM α hα1 u.1 (ζ, t) = _
  rw [caputoTimeRegularCLM_apply hα1]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs1 : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (Ioo_sub_unit t hs)
  have hzero : bottomSlice u.1 1 ζ = 0 := by rw [hb0, coe_eq_evalCLM, map_zero]
  simp only [hs1, ↓reduceDIte, hzero, sub_zero]

/-- Pointwise evaluation of `caputoTimeZeroVelCLM` agrees with `MeasureTheory.caputoDeriv` for
any function $F : \mathbb{R} \to \mathbb{R}$ matching $s \mapsto u(\zeta, s)$ on $[0, 1]$. -/
theorem caputoTimeZeroVelCLM_apply_eq_caputoDeriv {α : ℝ} (hα1 : α < 1)
    (u : bivZeroVelSubmodule32) (ζ t : Icc (0 : ℝ) 1) {F : ℝ → ℝ}
    (hF : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), F s = u.1 (ζ, ⟨s, hs⟩)) :
    caputoTimeZeroVelCLM α hα1 u (ζ, t) = caputoDeriv α 0 F (t : ℝ) := by
  rw [caputoTimeZeroVelCLM_apply, caputoDeriv_def]
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  have hs_oo : s ∈ Ioo (0 : ℝ) 1 := Ioo_sub_unit t hs
  have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs_oo
  simp only [hs_cc, ↓reduceDIte]
  exact (hasDerivAt_eval_time u.1 ζ hs_oo hF).deriv.symm

/-- On the common regime $\alpha < 1/2$, `caputoTimeZeroVelCLM` coincides with the restriction of
`caputoTimeCLM` to `bivZeroVelSubmodule32`. -/
theorem caputoTimeZeroVelCLM_eq_caputoTimeCLM {α : ℝ} (hαhalf : α < 1 / 2)
    (u : bivZeroVelSubmodule32) :
    caputoTimeZeroVelCLM α (by linarith) u = caputoTimeCLM α hαhalf u.1 := by
  change caputoTimeRegularCLM α (by linarith) u.1 =
    caputoTimeSingularCLM α hαhalf u.1 + caputoTimeRegularCLM α (by linarith) u.1
  rw [caputoTimeSingularCLM_eq_zero_of_mem hαhalf u.2, zero_add]

end CaputoOperators

/-! ### Bounded Fractional and Classical Parabolic Operators -/

section ParabolicOperators

/-- Isometric inclusion of $\mathcal{W}_{2, \mathrm{Dir}, \dot{0}}^{(3, 2)}([0, 1]^2)$ into
$\mathcal{W}_{2, \dot{0}}^{(3, 2)}([0, 1]^2)$. -/
def dirichletZeroVelToZeroVelCLM :
    bivDirichletZeroVelSubmodule32 →L[ℝ] bivZeroVelSubmodule32 :=
  LinearMap.mkContinuous
    (Submodule.inclusion (bivDirichletZeroVelSubmodule32_def ▸ inf_le_right)) 1
    (fun _ ↦ by rw [one_mul]; rfl)

/-- Underlying value of `dirichletZeroVelToZeroVelCLM`. -/
@[simp, grind =] theorem dirichletZeroVelToZeroVelCLM_coe (u : bivDirichletZeroVelSubmodule32) :
    (dirichletZeroVelToZeroVelCLM u : BivariateTaylorSobolevSpace 3 2) = u.1 := by rfl

/-- Bounded time-fractional parabolic operator
$\mathcal{L} w = {}_{0^+}^c D_t^\alpha w - \kappa w_{\zeta\zeta} + \gamma \beta w$
on $\mathcal{W}_2^{(3, 2)}([0, 1]^2)$ for $\alpha < 1/2$. -/
def fractionalParabolicCLM (α κ β γ : ℝ) (hαhalf : α < 1 / 2) :
    BivariateTaylorSobolevSpace 3 2 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  caputoTimeCLM α hαhalf - κ • spatialDeriv2CLM + (γ * β) • inclusion32To11CLM

/-- Explicit definition of `fractionalParabolicCLM`. -/
theorem fractionalParabolicCLM_def (α κ β γ : ℝ) (hαhalf : α < 1 / 2) :
    fractionalParabolicCLM α κ β γ hαhalf =
      caputoTimeCLM α hαhalf - κ • spatialDeriv2CLM + (γ * β) • inclusion32To11CLM := by rfl

/-- Pointwise evaluation of `fractionalParabolicCLM`. -/
@[simp, grind =] theorem fractionalParabolicCLM_apply (α κ β γ : ℝ) (hαhalf : α < 1 / 2)
    (u : BivariateTaylorSobolevSpace 3 2) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    fractionalParabolicCLM α κ β γ hαhalf u p =
      caputoTimeCLM α hαhalf u p - κ * spatialDeriv2CLM u p + γ * β * u p := by
  rw [fractionalParabolicCLM_def]
  change (caputoTimeCLM α hαhalf u - κ • spatialDeriv2CLM u +
    (γ * β) • inclusion32To11CLM u) p = _
  rw [biv11_add_apply, biv11_sub_apply, biv11_smul_apply, biv11_smul_apply,
    inclusion32To11CLM_apply]

/-- Restriction of `fractionalParabolicCLM` to the homogeneous Dirichlet subspace
$\mathcal{W}_{2, \mathrm{Dir}}^{(3, 2)}([0, 1]^2)$ for $\alpha < 1/2$. -/
def fractionalParabolicDirichletCLM (α κ β γ : ℝ) (hαhalf : α < 1 / 2) :
    bivDirichletSubmodule32 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  (fractionalParabolicCLM α κ β γ hαhalf).comp bivDirichletSubmodule32.subtypeL

/-- Explicit definition of `fractionalParabolicDirichletCLM`. -/
theorem fractionalParabolicDirichletCLM_def (α κ β γ : ℝ) (hαhalf : α < 1 / 2) :
    fractionalParabolicDirichletCLM α κ β γ hαhalf =
      (fractionalParabolicCLM α κ β γ hαhalf).comp bivDirichletSubmodule32.subtypeL := by rfl

/-- Pointwise evaluation of `fractionalParabolicDirichletCLM`. -/
@[simp, grind =] theorem fractionalParabolicDirichletCLM_apply (α κ β γ : ℝ) (hαhalf : α < 1 / 2)
    (u : bivDirichletSubmodule32) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    fractionalParabolicDirichletCLM α κ β γ hαhalf u p =
      caputoTimeCLM α hαhalf u.1 p - κ * spatialDeriv2CLM u.1 p + γ * β * u.1 p :=
  fractionalParabolicCLM_apply α κ β γ hαhalf u.1 p

/-- Bounded classical ($\alpha = 1$) parabolic operator
$\mathcal{L}_1 w = w_t - \kappa w_{\zeta\zeta} + \gamma \beta w$
on $\mathcal{W}_2^{(3, 2)}([0, 1]^2)$. -/
def classicalParabolicCLM (κ β γ : ℝ) :
    BivariateTaylorSobolevSpace 3 2 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  timeDerivCLM - κ • spatialDeriv2CLM + (γ * β) • inclusion32To11CLM

/-- Explicit definition of `classicalParabolicCLM`. -/
theorem classicalParabolicCLM_def (κ β γ : ℝ) :
    classicalParabolicCLM κ β γ =
      timeDerivCLM - κ • spatialDeriv2CLM + (γ * β) • inclusion32To11CLM := by rfl

/-- Pointwise evaluation of `classicalParabolicCLM`. -/
@[simp, grind =] theorem classicalParabolicCLM_apply (κ β γ : ℝ)
    (u : BivariateTaylorSobolevSpace 3 2) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    classicalParabolicCLM κ β γ u p =
      timeDerivCLM u p - κ * spatialDeriv2CLM u p + γ * β * u p := by
  rw [classicalParabolicCLM_def]
  change (timeDerivCLM u - κ • spatialDeriv2CLM u + (γ * β) • inclusion32To11CLM u) p = _
  rw [biv11_add_apply, biv11_sub_apply, biv11_smul_apply, biv11_smul_apply,
    inclusion32To11CLM_apply]

/-- Restriction of `classicalParabolicCLM` to the homogeneous Dirichlet subspace
$\mathcal{W}_{2, \mathrm{Dir}}^{(3, 2)}([0, 1]^2)$. -/
def classicalParabolicDirichletCLM (κ β γ : ℝ) :
    bivDirichletSubmodule32 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  (classicalParabolicCLM κ β γ).comp bivDirichletSubmodule32.subtypeL

/-- Explicit definition of `classicalParabolicDirichletCLM`. -/
theorem classicalParabolicDirichletCLM_def (κ β γ : ℝ) :
    classicalParabolicDirichletCLM κ β γ =
      (classicalParabolicCLM κ β γ).comp bivDirichletSubmodule32.subtypeL := by rfl

/-- Pointwise evaluation of `classicalParabolicDirichletCLM`. -/
@[simp, grind =] theorem classicalParabolicDirichletCLM_apply (κ β γ : ℝ)
    (u : bivDirichletSubmodule32) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    classicalParabolicDirichletCLM κ β γ u p =
      timeDerivCLM u.1 p - κ * spatialDeriv2CLM u.1 p + γ * β * u.1 p :=
  classicalParabolicCLM_apply κ β γ u.1 p

/-- Bounded time-fractional parabolic operator on the zero-initial-velocity subspace
$\mathcal{W}_{2, \dot{0}}^{(3, 2)}([0, 1]^2)$ for all $\alpha < 1$. -/
def fractionalParabolicZeroVelCLM (α κ β γ : ℝ) (hα1 : α < 1) :
    bivZeroVelSubmodule32 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  caputoTimeZeroVelCLM α hα1 -
    (κ • spatialDeriv2CLM).comp bivZeroVelSubmodule32.subtypeL +
    ((γ * β) • inclusion32To11CLM).comp bivZeroVelSubmodule32.subtypeL

/-- Explicit definition of `fractionalParabolicZeroVelCLM`. -/
theorem fractionalParabolicZeroVelCLM_def (α κ β γ : ℝ) (hα1 : α < 1) :
    fractionalParabolicZeroVelCLM α κ β γ hα1 =
      caputoTimeZeroVelCLM α hα1 -
        (κ • spatialDeriv2CLM).comp bivZeroVelSubmodule32.subtypeL +
        ((γ * β) • inclusion32To11CLM).comp bivZeroVelSubmodule32.subtypeL := by rfl

/-- Pointwise evaluation of `fractionalParabolicZeroVelCLM`. -/
@[simp, grind =] theorem fractionalParabolicZeroVelCLM_apply (α κ β γ : ℝ) (hα1 : α < 1)
    (u : bivZeroVelSubmodule32) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    fractionalParabolicZeroVelCLM α κ β γ hα1 u p =
      caputoTimeZeroVelCLM α hα1 u p - κ * spatialDeriv2CLM u.1 p + γ * β * u.1 p := by
  rw [fractionalParabolicZeroVelCLM_def]
  change (caputoTimeZeroVelCLM α hα1 u - κ • spatialDeriv2CLM u.1 +
    (γ * β) • inclusion32To11CLM u.1) p = _
  rw [biv11_add_apply, biv11_sub_apply, biv11_smul_apply, biv11_smul_apply,
    inclusion32To11CLM_apply]

/-- Bounded time-fractional parabolic operator on the homogeneous Dirichlet zero-initial-velocity
subspace $\mathcal{W}_{2, \mathrm{Dir}, \dot{0}}^{(3, 2)}([0, 1]^2)$ for all $\alpha < 1$. -/
def fractionalParabolicDirichletZeroVelCLM (α κ β γ : ℝ) (hα1 : α < 1) :
    bivDirichletZeroVelSubmodule32 →L[ℝ] BivariateTaylorSobolevSpace 1 1 :=
  (fractionalParabolicZeroVelCLM α κ β γ hα1).comp dirichletZeroVelToZeroVelCLM

/-- Explicit definition of `fractionalParabolicDirichletZeroVelCLM`. -/
theorem fractionalParabolicDirichletZeroVelCLM_def (α κ β γ : ℝ) (hα1 : α < 1) :
    fractionalParabolicDirichletZeroVelCLM α κ β γ hα1 =
      (fractionalParabolicZeroVelCLM α κ β γ hα1).comp dirichletZeroVelToZeroVelCLM := by rfl

/-- Pointwise evaluation of `fractionalParabolicDirichletZeroVelCLM`. -/
@[simp, grind =] theorem fractionalParabolicDirichletZeroVelCLM_apply (α κ β γ : ℝ) (hα1 : α < 1)
    (u : bivDirichletZeroVelSubmodule32) (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    fractionalParabolicDirichletZeroVelCLM α κ β γ hα1 u p =
      caputoTimeZeroVelCLM α hα1 (dirichletZeroVelToZeroVelCLM u) p -
        κ * spatialDeriv2CLM u.1 p + γ * β * u.1 p := by
  rw [fractionalParabolicDirichletZeroVelCLM_def, ContinuousLinearMap.comp_apply,
    fractionalParabolicZeroVelCLM_apply, dirichletZeroVelToZeroVelCLM_coe]

end ParabolicOperators

/-! ### Sharpness Obstruction for $\alpha \in [1/2, 1)$ -/

section SharpnessObstruction

private lemma contDiffOn_dirichletQuad :
    ContDiffOn ℝ 3 (fun ζ : ℝ ↦ ζ * (1 - ζ)) (Icc (0 : ℝ) 1) :=
  (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn

private lemma contDiffOn_id2 : ContDiffOn ℝ 2 (id : ℝ → ℝ) (Icc (0 : ℝ) 1) :=
  contDiff_id.contDiffOn

/-- Smooth homogeneous Dirichlet witness $u(\zeta, t) = \zeta (1 - \zeta) t$ in
$\mathcal{W}_{2, \mathrm{Dir}}^{(3, 2)}([0, 1]^2)$ with nonvanishing initial velocity. -/
def dirichletLinearTimeWitness : bivDirichletSubmodule32 :=
  ⟨tensorProd (ofContDiffOn 3 0 1 (fun ζ : ℝ ↦ ζ * (1 - ζ)) contDiffOn_dirichletQuad)
      (ofContDiffOn 2 0 1 id contDiffOn_id2),
    tensorProd_mem_bivDirichletSubmodule32
      (by rw [mem_dirichletSubmodule3_iff, ofContDiffOn_apply, ofContDiffOn_apply]; norm_num)
      (by rw [mem_zeroLeftSubmodule2_iff, ofContDiffOn_apply]; rfl)⟩

/-- Pointwise evaluation of `dirichletLinearTimeWitness`. -/
@[simp, grind =] theorem dirichletLinearTimeWitness_apply (ζ t : Icc (0 : ℝ) 1) :
    dirichletLinearTimeWitness.1 (ζ, t) = (ζ : ℝ) * (1 - (ζ : ℝ)) * (t : ℝ) := by
  simp [dirichletLinearTimeWitness]

private lemma caputoDeriv_linear_eq {α : ℝ} (hα1 : α < 1) (c : ℝ) (t : Icc (0 : ℝ) 1) :
    caputoDeriv α 0 (fun s : ℝ ↦ c * s) (t : ℝ) =
      c * ((t : ℝ) ^ (1 - α) / Real.Gamma (2 - α)) := by
  rw [caputoDeriv_def]
  have hd : deriv (fun s : ℝ ↦ c * s) = fun _ ↦ c := by
    ext s
    simp
  rw [hd, riemannLiouvilleIntegral_const (sub_pos.mpr hα1) t.2.1, sub_zero,
    show (1 - α) + 1 = 2 - α by ring, smul_eq_mul, mul_comm]

private lemma memLp_biv11_timeSlice (v : BivariateTaylorSobolevSpace 1 1) (ζ : Icc (0 : ℝ) 1) :
    MemLp (fun τ : ℝ ↦ v.leftEdge 0 τ + ∫ s in Ioo (0 : ℝ) (ζ : ℝ), v.mixedDeriv (s, τ)) 2 μ₁ := by
  have hm_sq : Integrable (fun q : ℝ × ℝ ↦ (v.mixedDeriv : ℝ × ℝ → ℝ) q ^ 2) (μ₁.prod μ₁) :=
    μ₂_eq_prod ▸ (Lp.memLp v.mixedDeriv).integrable_sq
  set m₀ := (Lp.aestronglyMeasurable v.mixedDeriv).mk (v.mixedDeriv : ℝ × ℝ → ℝ)
  have hm₀_sm : StronglyMeasurable m₀ :=
    (Lp.aestronglyMeasurable v.mixedDeriv).stronglyMeasurable_mk
  have hm₀_ae : (v.mixedDeriv : ℝ × ℝ → ℝ) =ᵐ[μ₁.prod μ₁] m₀ :=
    μ₂_eq_prod ▸ (Lp.aestronglyMeasurable v.mixedDeriv).ae_eq_mk
  have hm₀_sq : Integrable (fun q : ℝ × ℝ ↦ m₀ q ^ 2) (μ₁.prod μ₁) :=
    hm_sq.congr (hm₀_ae.mono fun _ h ↦ by dsimp only; rw [h])
  have hae_fib : ∀ᵐ τ ∂μ₁, (fun s ↦ (v.mixedDeriv : ℝ × ℝ → ℝ) (s, τ)) =ᵐ[μ₁]
      fun s ↦ m₀ (s, τ) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ₁) (ν := μ₁)).quasiMeasurePreserving.ae hm₀_ae)
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ ∫ s in Ioo (0 : ℝ) (ζ : ℝ), (v.mixedDeriv : ℝ × ℝ → ℝ) (s, τ)) μ₁ := by
    refine (hm₀_sm.integral_prod_left'
      (μ := volume.restrict (Ioo (0 : ℝ) (ζ : ℝ)))).aestronglyMeasurable.congr ?_
    filter_upwards [hae_fib] with τ hτ
    exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit ζ) hτ)).symm
  have hsq_fib : ∀ᵐ τ ∂μ₁, Integrable (fun s ↦ m₀ (s, τ) ^ 2) μ₁ := by
    have hsq_s : Integrable (fun q : ℝ × ℝ ↦ m₀ q.swap ^ 2) (μ₁.prod μ₁) :=
      ((Measure.measurePreserving_swap (μ := μ₁) (ν := μ₁)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hm₀_sq
    exact hsq_s.prod_right_ae
  have hmix_mem : MemLp (fun τ : ℝ ↦ ∫ s in Ioo (0 : ℝ) (ζ : ℝ), v.mixedDeriv (s, τ)) 2 μ₁ := by
    rw [memLp_two_iff_integrable_sq hmeas]
    refine hm₀_sq.integral_prod_right.mono' (hmeas.pow 2) ?_
    filter_upwards [hae_fib, hsq_fib] with τ hτ_ae hτ_sq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hm_fib : MemLp (fun s ↦ m₀ (s, τ)) 2 μ₁ :=
      (memLp_two_iff_integrable_sq
        (hm₀_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr
        hτ_sq
    have hind_mem : MemLp ((Ioo (0 : ℝ) (ζ : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 μ₁ :=
      (memLp_const 1).indicator measurableSet_Ioo.nullMeasurableSet
    have hint_eq : ∫ s in Ioo (0 : ℝ) (ζ : ℝ), (v.mixedDeriv : ℝ × ℝ → ℝ) (s, τ) =
        ⟪hind_mem.toLp _, hm_fib.toLp _⟫_ℝ := by
      symm
      rw [L2.inner_def]
      have hcongr_in :
          (fun s ↦ ⟪(hind_mem.toLp _ : ℝ → ℝ) s, (hm_fib.toLp _ : ℝ → ℝ) s⟫_ℝ) =ᵐ[μ₁]
            (Ioo (0 : ℝ) (ζ : ℝ)).indicator (fun s ↦ m₀ (s, τ)) := by
        filter_upwards [hind_mem.coeFn_toLp, hm_fib.coeFn_toLp] with s hs1 hs2
        rw [RCLike.inner_apply, conj_trivial, hs1, hs2]
        by_cases hs : s ∈ Ioo (0 : ℝ) (ζ : ℝ) <;> simp [Set.indicator, hs]
      rw [integral_congr_ae hcongr_in, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left (Ioo_sub_unit ζ)]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_sub_unit ζ) hτ_ae.symm)
    have hnorm1 : ‖hind_mem.toLp _‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : (fun s ↦ ⟪(hind_mem.toLp _ : ℝ → ℝ) s, (hind_mem.toLp _ : ℝ → ℝ) s⟫_ℝ) =ᵐ[μ₁]
          (Ioo (0 : ℝ) (ζ : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) :=
        hind_mem.coeFn_toLp.mono fun s hs ↦ by
          dsimp only
          rw [RCLike.inner_apply, conj_trivial, hs]
          by_cases h : s ∈ Ioo (0 : ℝ) (ζ : ℝ) <;> simp [Set.indicator, h]
      rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left (Ioo_sub_unit ζ), setIntegral_const, Measure.real,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ζ.2.1, smul_eq_mul, mul_one]
      exact ζ.2.2
    have hnorm2 : ‖hm_fib.toLp _‖ ^ 2 = ∫ s, m₀ (s, τ) ^ 2 ∂μ₁ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (hm_fib.coeFn_toLp.mono fun s hs ↦ by
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, hs, sq])
    have hcs := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (hind_mem.toLp _) (hm_fib.toLp _)) 2
    rw [sq_abs, ← hint_eq, mul_pow, hnorm2] at hcs
    exact hcs.trans (mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) hnorm1)
  exact (Lp.memLp (v.leftEdge 0)).add hmix_mem

/-- Sharpness obstruction for the Caputo operator at $\alpha \in [1/2, 1)$: the smooth homogeneous
Dirichlet witness $u(\zeta, t) = \zeta(1 - \zeta) t$ has Caputo derivative outside
$\mathcal{W}_2^{(1, 1)}([0, 1]^2)$. -/
theorem not_exists_biv11_eq_caputo_dirichletLinearTimeWitness {α : ℝ}
    (hαhalf : 1 / 2 ≤ α) (hα1 : α < 1) :
    ¬ ∃ v : BivariateTaylorSobolevSpace 1 1,
        ∀ (ζ t : Icc (0 : ℝ) 1),
          v (ζ, t) = caputoDeriv α 0 (fun s ↦ (ζ : ℝ) * (1 - (ζ : ℝ)) * s) (t : ℝ) := by
  rintro ⟨v, hv⟩
  let ζ₀ : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let h : ℝ → ℝ := fun τ ↦ v.leftEdge 0 τ + ∫ s in Ioo (0 : ℝ) (ζ₀ : ℝ), v.mixedDeriv (s, τ)
  have hh_mem : MemLp h 2 μ₁ := memLp_biv11_timeSlice v ζ₀
  have hh_int : IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hh_mem.integrable one_le_two)
  have hval : ∀ t : Icc (0 : ℝ) 1,
      ∫ τ in (0 : ℝ)..(t : ℝ), h τ = (1 / 4 : ℝ) * ((t : ℝ) ^ (1 - α) / Real.Gamma (2 - α)) := by
    intro t
    have hv_t := hv ζ₀ t
    have hv_0 := hv ζ₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩
    rw [caputoDeriv_linear_eq hα1 _ t] at hv_t
    rw [caputoDeriv_linear_eq hα1 _ ⟨0, left_mem_Icc.mpr zero_le_one⟩,
      Real.zero_rpow (sub_pos.mpr hα1).ne', zero_div, mul_zero] at hv_0
    have hm := integrable_weighted_mixed v.mixedDeriv (w₁ := fun _ ↦ (1 : ℝ))
      (w₂ := fun _ ↦ (1 : ℝ)) continuousOn_const continuousOn_const ζ₀ t
    have hmix : ∫ q in Ioo (0 : ℝ) (ζ₀ : ℝ) ×ˢ Ioo (0 : ℝ) (t : ℝ), v.mixedDeriv q =
        ∫ τ in Ioo (0 : ℝ) (t : ℝ), ∫ s in Ioo (0 : ℝ) (ζ₀ : ℝ), v.mixedDeriv (s, τ) := by
      rw [μ₂_restrict_rect]; simpa only [one_mul] using integral_prod_symm _ hm
    have hv_diff : v (ζ₀, t) - v (ζ₀, ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
        ∫ τ in (0 : ℝ)..(t : ℝ), h τ := by
      rw [eval_biv11 v ζ₀ t, eval_biv11 v ζ₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩]
      simp only [Ioo_self, prod_empty, Measure.restrict_empty, integral_zero_measure, add_zero]
      rw [intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo,
        integral_add (integrableOn_Lp_Ioo (v.leftEdge 0) t)
          (by simpa only [one_mul] using hm.integral_prod_right), ← hmix]
      ring
    have hζ₀ : (ζ₀ : ℝ) * (1 - (ζ₀ : ℝ)) = 1 / 4 := by norm_num [ζ₀]
    rw [← hv_diff, hv_t, hv_0, sub_zero, hζ₀]
  have hae_eq : ∀ᵐ t ∂μ₁, h t = (1 / 4 : ℝ) * (t ^ (-α) / Real.Gamma (1 - α)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hh_int.ae_hasDerivAt_integral] with t ht ht_oo
    have hd1 : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, h τ) (h t) t :=
      ht (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht_oo) 0 left_mem_uIcc
    have hd2 : HasDerivAt (fun r ↦ (1 / 4 : ℝ) * (r ^ (1 - α) / Real.Gamma (2 - α)))
        ((1 / 4 : ℝ) * (t ^ (-α) / Real.Gamma (1 - α))) t := by
      have hr := ((Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl ht_oo.1.ne')).div_const
        (Real.Gamma (2 - α))).const_mul (1 / 4 : ℝ)
      have hval' : (1 / 4 : ℝ) * ((1 - α) * t ^ (1 - α - 1) / Real.Gamma (2 - α)) =
          (1 / 4 : ℝ) * (t ^ (-α) / Real.Gamma (1 - α)) := by
        rw [show 1 - α - 1 = -α by ring, show 2 - α = (1 - α) + 1 by ring,
          Real.Gamma_add_one (sub_pos.mpr hα1).ne']
        field_simp [(sub_pos.mpr hα1).ne', (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne']
      rwa [hval'] at hr
    have hEq : (fun r ↦ (1 / 4 : ℝ) * (r ^ (1 - α) / Real.Gamma (2 - α))) =ᶠ[𝓝 t]
        fun r ↦ ∫ τ in (0 : ℝ)..r, h τ := by
      filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with r hr
      exact (hval ⟨r, Ioo_subset_Icc_self hr⟩).symm
    exact (hd1.congr_of_eventuallyEq hEq).unique hd2
  have hsq_int : IntegrableOn (fun t : ℝ ↦ ((1 / 4 : ℝ) * (t ^ (-α) / Real.Gamma (1 - α))) ^ 2)
      (Ioo (0 : ℝ) 1) volume :=
    ((memLp_two_iff_integrable_sq hh_mem.aestronglyMeasurable).mp hh_mem).congr
      (hae_eq.mono fun _ ht ↦ by dsimp only; rw [ht])
  have hc_ne : ((1 / 4 : ℝ) / Real.Gamma (1 - α)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (by norm_num) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne')
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-2 * α)) (Ioo (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ ((1 / 4 : ℝ) / Real.Gamma (1 - α)) ^ 2 * t ^ (-2 * α))
        (Ioo (0 : ℝ) 1) volume := by
      refine hsq_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      have hsq : (t ^ (-α)) ^ 2 = t ^ (-2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; congr 1; ring
      calc ((1 / 4 : ℝ) * (t ^ (-α) / Real.Gamma (1 - α))) ^ 2
          = ((1 / 4 : ℝ) / Real.Gamma (1 - α)) ^ 2 * (t ^ (-α)) ^ 2 := by ring
        _ = ((1 / 4 : ℝ) / Real.Gamma (1 - α)) ^ 2 * t ^ (-2 * α) := by rw [hsq]
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_ne) _).mp h1
  have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioo (0 : ℝ) 1) volume := by
    refine hrpow_int.mono' (continuous_id.measurable.inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
  have hI : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv_int
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h0 | h1
  · norm_num at h0
  · exact h1 (by rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one)

/-- Sharpness obstruction for the full fractional parabolic operator at $\alpha \in [1/2, 1)$:
$\mathcal{L} u$ for $u(\zeta, t) = \zeta(1 - \zeta) t \in \mathcal{W}_{2, \mathrm{Dir}}^{(3, 2)}$
does not belong to $\mathcal{W}_2^{(1, 1)}([0, 1]^2)$. -/
theorem not_exists_biv11_eq_fractionalParabolic_dirichletLinearTimeWitness {α κ β γ : ℝ}
    (hαhalf : 1 / 2 ≤ α) (hα1 : α < 1) :
    ¬ ∃ v : BivariateTaylorSobolevSpace 1 1,
        ∀ (ζ t : Icc (0 : ℝ) 1),
          v (ζ, t) =
            caputoDeriv α 0 (fun s ↦ (ζ : ℝ) * (1 - (ζ : ℝ)) * s) (t : ℝ) -
              κ * (-2 * (t : ℝ)) + γ * β * ((ζ : ℝ) * (1 - (ζ : ℝ)) * (t : ℝ)) := by
  rintro ⟨v, hv⟩
  refine not_exists_biv11_eq_caputo_dirichletLinearTimeWitness hαhalf hα1 ?_
  refine ⟨v + κ • spatialDeriv2CLM dirichletLinearTimeWitness.1 -
    (γ * β) • inclusion32To11CLM dirichletLinearTimeWitness.1, fun ζ t ↦ ?_⟩
  rw [biv11_sub_apply, biv11_add_apply, biv11_smul_apply, biv11_smul_apply,
    inclusion32To11CLM_apply, dirichletLinearTimeWitness_apply, hv ζ t]
  have hsp : spatialDeriv2CLM dirichletLinearTimeWitness.1 (ζ, t) = -2 * (t : ℝ) := by
    change spatialDeriv2CLM
      (tensorProd (ofContDiffOn 3 0 1 (fun s : ℝ ↦ s * (1 - s)) contDiffOn_dirichletQuad)
        (ofContDiffOn 2 0 1 id contDiffOn_id2)) (ζ, t) = -2 * (t : ℝ)
    rw [spatialDeriv2CLM_tensorProd_ofContDiffOn, ofContDiffOn_apply, id_eq]
    have hd1 : ∀ s ∈ Icc (0 : ℝ) 1,
        derivWithin (fun x : ℝ ↦ x * (1 - x)) (Icc (0 : ℝ) 1) s = 1 - 2 * s := fun s hs ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * s) s := by
        convert (hasDerivAt_id' s).fun_mul
          ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)) using 1
        ring
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
    have hd2 : iteratedDerivWithin 2 (fun x : ℝ ↦ x * (1 - x)) (Icc (0 : ℝ) 1) (ζ : ℝ) = -2 := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
        derivWithin_congr hd1 (hd1 ζ ζ.2)]
      have hd : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) (ζ : ℝ) := by
        convert (hasDerivAt_const (ζ : ℝ) (1 : ℝ)).fun_sub
          ((hasDerivAt_id' (ζ : ℝ)).const_mul 2) using 1
        ring
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one ζ ζ.2)
    rw [hd2]
  rw [hsp]; ring

end SharpnessObstruction

end TaylorSobolev
