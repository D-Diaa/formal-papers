/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.ViscousRegularity
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.OleinikRegularity
public import PaperLib.Analysis.NonlinearKineticDecoupling.CounterPropRiemann
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher Regularity and Classical Viscous Solution Status for 1D Conservation Laws

Establishes spatial $C^3$ regularity and the differentiated PDE for $\partial_x u$, joint
space-time $C^2$ regularity on $(0, \infty) \times \mathbb{R}$, and classical viscous solution
status (`MeasureTheory.IsViscousConservationSolutionOn`) for global mild solutions of the
unit-viscosity one-dimensional scalar conservation law
$\partial_t u + \partial_x (g(u)) = \partial_{xx} u$, $u(0, \cdot) = u_0$,
with globally bounded $C^3$ flux $g$ and essentially bounded initial datum
$u_0 \in L^\infty(\mathbb{R})$.

## Main results

* `PaperLib.ConservationLaw.isMildViscousSol_deriv_pde`: spatial $C^3$ regularity, joint continuity,
  uniform bound and $1/2$-Hölder regularity of $\partial_{xxx} u$ on compact positive-time
  strips, and the pointwise differentiated parabolic PDE for $\partial_x u$.
* `PaperLib.ConservationLaw.isMildViscousSol_contDiffOn_two`: joint space-time $C^2$ regularity
  `ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ)`.
* `PaperLib.ConservationLaw.isViscousConservationSolutionOn_of_isMildViscousSol`: every global mild
  viscous solution with $C^3_b$ flux is a classical unit-viscosity conservation law solution
  `IsViscousConservationSolutionOn g 1 u₀ u`.

## Source correspondence

* `sec:slo-vhr`: module overview.
* `thm:slo-vhr-deriv-pde`: `PaperLib.ConservationLaw.isMildViscousSol_deriv_pde`.
* `thm:slo-vhr-contdiff-two`: `PaperLib.ConservationLaw.isMildViscousSol_contDiffOn_two`.
* `thm:slo-vhr-classical-sol`:
  `PaperLib.ConservationLaw.isViscousConservationSolutionOn_of_isMildViscousSol`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Real
open scoped Convolution NNReal ENNReal

open ConservationLaw

namespace PaperLib.ConservationLaw

/-! ### Private Hölder, derivative, measurability, and Duhamel helpers -/

private lemma iteratedFDeriv_two_ones (f : ℝ → ℝ) (x : ℝ) :
    iteratedFDeriv ℝ 2 f x (fun _ ↦ (1 : ℝ)) = deriv (deriv f) x := by
  rw [← iteratedDeriv_eq_iteratedFDeriv]; simp [iteratedDeriv_succ]

private lemma abs_deriv_deriv_le_norm_iteratedFDeriv_two (f : ℝ → ℝ) (x : ℝ) :
    |deriv (deriv f) x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← iteratedFDeriv_two_ones, ← Real.norm_eq_abs]
  simpa using (iteratedFDeriv ℝ 2 f x).le_opNorm (fun _ : Fin 2 ↦ (1 : ℝ))

private lemma abs_deriv_deriv_sub_le_norm_iteratedFDeriv_two (f : ℝ → ℝ) (x y : ℝ) :
    |deriv (deriv f) x - deriv (deriv f) y| ≤
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ := by
  rw [← iteratedFDeriv_two_ones, ← iteratedFDeriv_two_ones, ← sub_apply, ← Real.norm_eq_abs]
  simpa using (iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y).le_opNorm (fun _ : Fin 2 ↦ (1 : ℝ))

private lemma norm_fderiv_fderiv_real_le (f : ℝ → ℝ) (x : ℝ) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ |deriv (deriv f) x| := by
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ f) x
  · have h11 : fderiv ℝ (fderiv ℝ f) x 1 1 = deriv (deriv f) x := by
      have h := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x
        hd.hasFDerivAt).hasDerivAt
      have heq : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) ∘ fderiv ℝ f) = deriv f := by
        ext y; simp [fderiv_eq_smul_deriv]
      simpa only [heq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
        h.deriv.symm
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [show fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x (v • (1 : ℝ)) (w • (1 : ℝ))
        by simp, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, h11,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    linarith [le_of_eq (show |v| * (|w| * |deriv (deriv f) x|) =
      |deriv (deriv f) x| * |v| * |w| by ring)]
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]; exact abs_nonneg _

private lemma exists_abs_iteratedDeriv_heatKernel_conv_le (m : ℕ) :
    ∃ C ≥ 0, ∀ {h : ℝ → ℝ} {B t : ℝ}, (∀ᵐ y, |h y| ≤ B) → 0 < t → ∀ x : ℝ,
      |iteratedDeriv m (TauCeti.heatKernel t ⋆ h) x| ≤ C * B * t ^ (-(m : ℝ) / 2) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := ℝ) m
  refine ⟨max C₀ 0, le_max_right _ _, fun {h B t} hB ht x ↦ ?_⟩
  have hB0 : 0 ≤ B := by obtain ⟨y, hy⟩ := hB.exists; exact (abs_nonneg _).trans hy
  have hB_norm : ∀ᵐ y, ‖h y‖ ≤ B := hB.mono fun _ hy ↦ by rw [Real.norm_eq_abs]; exact hy
  have hm := TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le (E := ℝ) (F := ℝ) ht hB_norm m x
  have hle : |iteratedDeriv m (TauCeti.heatKernel t ⋆ h) x| ≤
      ‖iteratedFDeriv ℝ m (TauCeti.heatKernel t ⋆ h) x‖ := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← Real.norm_eq_abs]
    simpa using (iteratedFDeriv ℝ m (TauCeti.heatKernel t ⋆ h) x).le_opNorm
      (fun _ : Fin m ↦ (1 : ℝ))
  have hint := (hC₀ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
  exact hle.trans (hm.trans ((mul_le_mul_of_nonneg_right hint hB0).trans_eq (by ring)))

private lemma holderWith_of_dist_le {C r : ℝ≥0} {f : ℝ → ℝ}
    (h : ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ (r : ℝ)) : HolderWith C r f :=
  holderOnWith_univ.mp <|
    HolderOnWith.of_dist_le fun x _ y _ ↦ by simpa only [Real.dist_eq] using h x y

private lemma lip_of_contDiff_one {L : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hbd : ∀ z, |deriv φ z| ≤ L) :
    ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y| := fun x y ↦ by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hφ.differentiable one_ne_zero z)
    (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hbd z) (Set.mem_univ y) (Set.mem_univ x)

private lemma holderWith_half_of_contDiff_one {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfM : ∀ x, |f x| ≤ M) (hfL : ∀ x, |deriv f x| ≤ L) :
    HolderWith (√(2 * M * L)).toNNReal (1 / 2 : ℝ≥0) f := by
  refine holderWith_of_dist_le fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hsq : |f x - f y| ^ 2 ≤ (2 * M * L) * |x - y| := by
    calc |f x - f y| ^ 2 = |f x - f y| * |f x - f y| := sq _
      _ ≤ (2 * M) * (L * |x - y|) :=
          mul_le_mul ((abs_sub _ _).trans (by linarith [hfM x, hfM y]))
            (lip_of_contDiff_one hf hfL x y) (abs_nonneg _) (by positivity)
      _ = (2 * M * L) * |x - y| := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow |x - y|] at hsqrt

private lemma holderWith_add {C₁ C₂ r : ℝ≥0} {f₁ f₂ : ℝ → ℝ}
    (h₁ : HolderWith C₁ r f₁) (h₂ : HolderWith C₂ r f₂) :
    HolderWith (C₁ + C₂) r (fun x ↦ f₁ x + f₂ x) :=
  holderOnWith_univ.mp ((holderOnWith_univ.mpr h₁).add (holderOnWith_univ.mpr h₂))

private lemma holderWith_sub {C₁ C₂ r : ℝ≥0} {f₁ f₂ : ℝ → ℝ}
    (h₁ : HolderWith C₁ r f₁) (h₂ : HolderWith C₂ r f₂) :
    HolderWith (C₁ + C₂) r (fun x ↦ f₁ x - f₂ x) :=
  holderOnWith_univ.mp ((holderOnWith_univ.mpr h₁).sub (holderOnWith_univ.mpr h₂))

private lemma holderWith_neg {C r : ℝ≥0} {f : ℝ → ℝ} (hf : HolderWith C r f) :
    HolderWith C r (fun x ↦ -f x) :=
  holderWith_of_dist_le fun x y ↦ by
    simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hf.dist_le x y

private lemma holderWith_comp_lipschitz {L : ℝ} (hL : 0 ≤ L) {H r : ℝ≥0} {φ f : ℝ → ℝ}
    (hφ : ∀ x y, |φ x - φ y| ≤ L * |x - y|) (hf : HolderWith H r f) :
    HolderWith (L.toNNReal * H) r (fun x ↦ φ (f x)) := by
  refine holderWith_of_dist_le fun x y ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hL, mul_assoc]
  exact (hφ (f x) (f y)).trans
    (mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using hf.dist_le x y) hL)

private lemma holderWith_mul_of_bound {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {H₁ H₂ r : ℝ≥0} {f₁ f₂ : ℝ → ℝ}
    (hb₁ : ∀ x, |f₁ x| ≤ M₁) (hb₂ : ∀ x, |f₂ x| ≤ M₂)
    (hh₁ : HolderWith H₁ r f₁) (hh₂ : HolderWith H₂ r f₂) :
    HolderWith (M₁.toNNReal * H₂ + M₂.toNNReal * H₁) r (fun x ↦ f₁ x * f₂ x) := by
  refine holderWith_of_dist_le fun x y ↦ ?_
  have h1 : |f₁ x - f₁ y| ≤ H₁ * |x - y| ^ (r : ℝ) := by
    simpa only [Real.dist_eq] using hh₁.dist_le x y
  have h2 : |f₂ x - f₂ y| ≤ H₂ * |x - y| ^ (r : ℝ) := by
    simpa only [Real.dist_eq] using hh₂.dist_le x y
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    Real.coe_toNNReal _ hM₁, Real.coe_toNNReal _ hM₂, add_mul]
  calc |f₁ x * f₂ x - f₁ y * f₂ y|
      = |f₁ x * (f₂ x - f₂ y) + (f₁ x - f₁ y) * f₂ y| := by congr 1; ring
    _ ≤ |f₁ x| * |f₂ x - f₂ y| + |f₂ y| * |f₁ x - f₁ y| := by
        simpa only [abs_mul, mul_comm |f₁ x - f₁ y|] using
          abs_add_le (f₁ x * (f₂ x - f₂ y)) ((f₁ x - f₁ y) * f₂ y)
    _ ≤ M₁ * (H₂ * |x - y| ^ (r : ℝ)) + M₂ * (H₁ * |x - y| ^ (r : ℝ)) :=
        add_le_add (mul_le_mul (hb₁ x) h2 (abs_nonneg _) hM₁)
          (mul_le_mul (hb₂ y) h1 (abs_nonneg _) hM₂)
    _ = M₁ * H₂ * |x - y| ^ (r : ℝ) + M₂ * H₁ * |x - y| ^ (r : ℝ) := by ring

private lemma stronglyMeasurable_uncurry_ite_Ioo {a T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Set.Ioo a T ×ˢ Set.univ)) :
    StronglyMeasurable (Function.uncurry fun s y ↦ if s ∈ Set.Ioo a T then F s y else 0) := by
  classical
  set s : Set (ℝ × ℝ) := Set.Ioo a T ×ˢ Set.univ
  have hs : MeasurableSet s := measurableSet_Ioo.prod MeasurableSet.univ
  rw [show (Function.uncurry fun t y ↦ if t ∈ Set.Ioo a T then F t y else 0) =
      s.indicator (Function.uncurry F) by
    ext ⟨t, y⟩
    simp only [Function.uncurry, Set.indicator, Set.mem_prod, Set.mem_univ, and_true, s]]
  refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U hU ↦ ?_)
  rw [show s.indicator (Function.uncurry F) ⁻¹' U =
      (s ∩ Function.uncurry F ⁻¹' U) ∪ (sᶜ ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) by
    ext p; by_cases hp : p ∈ s <;> simp [hp]]
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.mp hF U hU
  refine (by rw [Set.inter_comm, hVeq]; exact hV.measurableSet.inter hs : MeasurableSet _).union ?_
  split_ifs <;> simp [hs.compl]

private lemma continuousAt_ite_Ioo {T : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.univ))
    {r : ℝ} (hr : r ∈ Set.Ioo 0 T) (x : ℝ) :
    ContinuousAt (fun σ ↦ if σ ∈ Set.Ioo 0 T then F σ x else 0) r :=
  ((hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hσ ↦ ⟨hσ, trivial⟩)).continuousAt (Icc_mem_nhds hr.1 hr.2)).congr
    (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2) fun _ hσ ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd hσ h).symm)

private lemma continuousOn_deriv_deriv_heatKernel_conv {h : ℝ → ℝ}
    (hh_c : Continuous h) {M : ℝ} (hh_bd : ∀ y, |h y| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (TauCeti.heatKernel p.1 ⋆ h)) p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have hnorm : ∀ᵐ y, ‖h y‖ ≤ M :=
    Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd y
  let ev2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ (fun _ ↦ (1 : ℝ))
  have hkc : Continuous (iteratedFDeriv ℝ 2 (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ)) :=
    (TauCeti.contDiff_heatKernel (E := ℝ) (1 : ℝ)
      (k := (⊤ : WithTop ℕ∞))).continuous_iteratedFDeriv (m := 2) (by simp)
  have heq_pt : ∀ t > 0, ∀ x : ℝ, deriv (deriv (TauCeti.heatKernel t ⋆ h)) x =
      (√t)⁻¹ ^ 2 * ∫ y : ℝ, deriv (deriv (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ)) y *
        h (x - √t * y) := fun t ht x ↦ by
    have hEq := congrArg ev2 (TauCeti.iteratedFDeriv_heatKernel_convolution_eq_smul_integral
      ht hh_c.aestronglyMeasurable hnorm 2 x)
    have hint : Integrable (fun y : ℝ ↦
        (iteratedFDeriv ℝ 2 (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ) y).smulRight
          (h (x - √t • y))) := by
      refine ((TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) one_pos 2).norm.mul_const
        M).mono' ?_ (Eventually.of_forall fun y ↦ by
          rw [ContinuousMultilinearMap.norm_smulRight]
          exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hh_bd _) (norm_nonneg _))
      have hsmul : Continuous
          (fun p : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ) ℝ × ℝ ↦ p.1.smulRight p.2) := by
        convert (continuous_snd.smul continuous_fst :
          Continuous (fun p : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ) ℝ × ℝ ↦ p.2 • p.1))
          using 1
        funext ⟨m, c⟩
        exact ContinuousMultilinearMap.ext fun _ ↦ by
          simp [ContinuousMultilinearMap.smulRight_apply, mul_comm]
      exact (hsmul.comp (hkc.prodMk (hh_c.comp (continuous_const.sub
        (continuous_const_smul (√t)))))).aestronglyMeasurable
    rw [show ev2 (iteratedFDeriv ℝ 2 (TauCeti.heatKernel t ⋆ h) x) =
        deriv (deriv (TauCeti.heatKernel t ⋆ h)) x from iteratedFDeriv_two_ones _ _,
      map_smul, ← ContinuousLinearMap.integral_comp_comm ev2 hint] at hEq
    rw [hEq, smul_eq_mul]; congr 1; congr 1; ext y
    change (iteratedFDeriv ℝ 2 (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ) y (fun _ ↦ 1)) •
      h (x - √t • y) = _
    rw [iteratedFDeriv_two_ones, smul_eq_mul, smul_eq_mul]
  have hcont_int : Continuous (fun p : ℝ × ℝ ↦
      ∫ y : ℝ, deriv (deriv (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ)) y * h (p.2 - √p.1 * y)) := by
    rw [continuous_iff_continuousAt]; intro ⟨t₀, x₀⟩
    have hc1 : Continuous (deriv (deriv (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ))) :=
      (ev2.continuous.comp hkc).congr fun y ↦ iteratedFDeriv_two_ones _ y
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun y : ℝ ↦ ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ) y‖ * M)
      (Eventually.of_forall fun ⟨t, x⟩ ↦
        (hc1.mul (hh_c.comp (continuous_const.sub
          (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun ⟨t, x⟩ ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_deriv_deriv_le_norm_iteratedFDeriv_two _ y) (hh_bd _)
          (abs_nonneg _) (norm_nonneg _))
      ((TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) one_pos 2).norm.mul_const M)
      (Eventually.of_forall fun y ↦ continuousAt_const.mul
        (hh_c.continuousAt.comp (continuousAt_snd.sub
          ((Real.continuous_sqrt.continuousAt.comp continuousAt_fst).mul continuousAt_const))))
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  have ht₀' : 0 < t₀ := ht₀
  have hscale : ContinuousAt (fun p : ℝ × ℝ ↦ (√p.1)⁻¹ ^ 2) (t₀, x₀) :=
    ((Real.continuous_sqrt.continuousAt.comp continuousAt_fst).inv₀
      (Real.sqrt_ne_zero'.mpr ht₀')).pow 2
  refine (hscale.mul hcont_int.continuousAt).continuousWithinAt.congr_of_eventuallyEq ?_
    (heq_pt t₀ ht₀' x₀)
  filter_upwards [nhdsWithin_le_nhds (prod_mem_nhds (Ioi_mem_nhds ht₀') Filter.univ_mem)] with
    ⟨t, x⟩ ⟨ht, _⟩
  exact heq_pt t ht x

private lemma continuousOn_deriv_deriv_heatDuhamelPotential_shift {a T₀ T B₀ : ℝ} {H : ℝ≥0}
    {f : ℝ → ℝ → ℝ} (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_bd : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 T₀), ∀ᵐ y, ‖f σ y‖ ≤ B₀)
    (hf_hol : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 T₀), HolderWith H (1 / 2 : ℝ≥0) (f σ))
    {a₁ : ℝ} (ha₁ : a ≤ a₁) (hT : T - a ≤ T₀) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (deriv (TauCeti.heatDuhamelPotential f (p.1 - a))) p.2)
      (Set.Icc a₁ T ×ˢ Set.univ) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential_slab
    (E := ℝ) (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
  let tr : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ) ℝ →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ) ℝ
      ![stdOrthonormalBasis ℝ ℝ i, stdOrthonormalBasis ℝ ℝ i]
  have hcont_slab : Continuous (fun p : TauCeti.ParabolicSpaceTime.slab (E := ℝ) 0 T₀ ↦
      Laplacian.laplacian
        (TauCeti.heatDuhamelPotential f (p : TauCeti.ParabolicSpaceTime ℝ).time)
        (p : TauCeti.ParabolicSpaceTime ℝ).space) := by
    convert tr.continuous.comp ((hC hf_meas hf_bd hf_hol).continuous (by norm_num)) using 1
    ext p; exact TauCeti.laplacian_eq_traceL_iteratedFDeriv _ _
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun p : (Set.Icc a₁ T ×ˢ (Set.univ : Set ℝ)) ↦
      TauCeti.ParabolicSpaceTime.slabMk (a := 0) (b := T₀) p.1.2
        ⟨p.1.1 - a, ⟨by linarith [p.2.1.1], by linarith [p.2.1.2]⟩⟩) :=
    TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
      ((continuous_snd.comp continuous_subtype_val).prodMk
        (((continuous_fst.comp continuous_subtype_val).sub continuous_const).subtype_mk _))
  refine (hcont_slab.comp hmap).congr fun ⟨⟨t, x⟩, ⟨_, _⟩⟩ ↦ ?_
  simp only [Function.comp_apply, Set.domRestrict_apply,
    TauCeti.ParabolicSpaceTime.time_slabMk, TauCeti.ParabolicSpaceTime.space_slabMk]
  exact laplacian_real_eq_deriv_deriv _ _

private lemma heat_add_duhamel_contDiff_two_and_dd {a₀ a T T₁ B_u B_f : ℝ} {H_f : ℝ≥0}
    (ha₀a : a₀ < a) (hTT₁ : T < T₁)
    {v : ℝ → ℝ} (hv_cont : Continuous v) (hv_bd : ∀ y, |v y| ≤ B_u)
    {f : ℝ → ℝ → ℝ} (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), ∀ᵐ y, ‖f s y‖ ≤ B_f)
    (hf_hol : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), HolderWith H_f (1 / 2 : ℝ≥0) (f s))
    {V : ℝ → ℝ → ℝ}
    (hrep : ∀ τ ∈ Set.Ioo 0 (T₁ - a₀), ∀ x : ℝ,
      V (a₀ + τ) x = (TauCeti.heatKernel τ ⋆ v) x + TauCeti.heatDuhamelPotential f τ x) :
    (∀ t ∈ Set.Icc a T, ContDiff ℝ 2 (V t)) ∧
    (∀ t ∈ Set.Icc a T, ∀ x : ℝ,
      deriv (deriv (V t)) x = deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x +
        deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (V p.1)) p.2) (Set.Icc a T ×ˢ Set.univ) ∧
    (∃ B : ℝ, ∀ t ∈ Set.Icc a T, ∀ x : ℝ, |deriv (deriv (V t)) x| ≤ B) := by
  have hB_u_nn : 0 ≤ B_u := (abs_nonneg _).trans (hv_bd 0)
  have hv_ae : ∀ᵐ y, |v y| ≤ B_u := Eventually.of_forall hv_bd
  have hv_norm : ∀ᵐ y, ‖v y‖ ≤ B_u := hv_ae.mono fun y hy ↦ by rwa [Real.norm_eq_abs]
  have hτ_mem : ∀ t ∈ Set.Icc a T, t - a₀ ∈ Set.Ioo 0 (T₁ - a₀) := fun t ht ↦
    ⟨sub_pos.mpr (ha₀a.trans_le ht.1), by linarith [ht.2]⟩
  have hc2_heat : ∀ t ∈ Set.Icc a T, ContDiff ℝ 2 (TauCeti.heatKernel (t - a₀) ⋆ v) :=
    fun t ht ↦ (TauCeti.contDiff_heatKernel_convolution (hτ_mem t ht).1 hv_norm).of_le (by norm_num)
  have hc2_duh : ∀ t ∈ Set.Icc a T, ContDiff ℝ 2 (TauCeti.heatDuhamelPotential f (t - a₀)) :=
    fun t ht ↦ TauCeti.contDiff_heatDuhamelPotential_of_holderWith hf_meas
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right (hτ_mem t ht).2.le) hf_bd)
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right (hτ_mem t ht).2.le) hf_hol)
      (by norm_num) (hτ_mem t ht).1
  have hV_eq : ∀ t ∈ Set.Icc a T,
      V t = fun x ↦ (TauCeti.heatKernel (t - a₀) ⋆ v) x +
        TauCeti.heatDuhamelPotential f (t - a₀) x := fun t ht ↦
    funext fun x ↦ by have h := hrep (t - a₀) (hτ_mem t ht) x; rwa [add_sub_cancel] at h
  have hc2 : ∀ t ∈ Set.Icc a T, ContDiff ℝ 2 (V t) := fun t ht ↦ by
    rw [hV_eq t ht]; exact (hc2_heat t ht).add (hc2_duh t ht)
  have hdd_split : ∀ t ∈ Set.Icc a T, ∀ x : ℝ,
      deriv (deriv (V t)) x = deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x +
        deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x := fun t ht x ↦ by
    rw [hV_eq t ht,
      show deriv (fun y ↦ (TauCeti.heatKernel (t - a₀) ⋆ v) y +
          TauCeti.heatDuhamelPotential f (t - a₀) y) =
        fun y ↦ deriv (TauCeti.heatKernel (t - a₀) ⋆ v) y +
          deriv (TauCeti.heatDuhamelPotential f (t - a₀)) y from funext fun y ↦
        deriv_fun_add ((hc2_heat t ht).differentiable (by norm_num) y)
          ((hc2_duh t ht).differentiable (by norm_num) y)]
    exact deriv_fun_add
      (((hc2_heat t ht).of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'.differentiable
        one_ne_zero x)
      (((hc2_duh t ht).of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'.differentiable
        one_ne_zero x)
  have hcont_dd : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (V p.1)) p.2)
      (Set.Icc a T ×ˢ Set.univ) :=
    (((continuousOn_deriv_deriv_heatKernel_conv hv_cont hv_bd).comp
        ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
        (fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ⟨(hτ_mem t ht).1, trivial⟩)).add
      (continuousOn_deriv_deriv_heatDuhamelPotential_shift (T := T) hf_meas hf_bd hf_hol
        ha₀a.le (by linarith))).congr fun ⟨t, x⟩ ⟨ht, _⟩ ↦ hdd_split t ht x
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_abs_iteratedDeriv_heatKernel_conv_le 2
  obtain ⟨C_d2, hC_d2⟩ := TauCeti.exists_norm_iteratedFDeriv_two_heatDuhamelPotential_le
    (E := ℝ) (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num)
  set B₂_heat : ℝ := C₂ * B_u * (a - a₀) ^ (-((2 : ℕ) : ℝ) / 2)
  set B₂_duh : ℝ := max C_d2 0 * H_f * (T₁ - a₀) ^ ((1 : ℝ) / 4)
  refine ⟨hc2, hdd_split, hcont_dd, B₂_heat + B₂_duh, fun t ht x ↦ ?_⟩
  have hta₀ : 0 < t - a₀ := (hτ_mem t ht).1
  have h1 : |deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x| ≤ B₂_heat := by
    have hr := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ha₀a)
      (sub_le_sub_right ht.1 a₀) (by norm_num : -((2 : ℕ) : ℝ) / 2 ≤ 0)
    have h2 := hC₂ hv_ae hta₀ x
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h2
    exact h2.trans (by dsimp only [B₂_heat]; gcongr)
  have h2 : |deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x| ≤ B₂_duh := by
    have hbd := hC_d2 hf_meas
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right (hτ_mem t ht).2.le) hf_bd)
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right (hτ_mem t ht).2.le) hf_hol)
      hta₀ x
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      show ((1 : ℝ) / 2) / 2 = 1 / 4 by norm_num] at hbd
    have hle1 : C_d2 * H_f * (t - a₀) ^ ((1 : ℝ) / 4) ≤
        max C_d2 0 * H_f * (t - a₀) ^ ((1 : ℝ) / 4) := by gcongr; exact le_max_left _ _
    have hle2 : (t - a₀) ^ ((1 : ℝ) / 4) ≤ (T₁ - a₀) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hta₀.le (hτ_mem t ht).2.le (by norm_num)
    exact (abs_deriv_deriv_le_norm_iteratedFDeriv_two _ x).trans
      (hbd.trans (hle1.trans (by dsimp only [B₂_duh]; gcongr)))
  rw [hdd_split t ht x]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma heat_add_duhamel_holderWith_half_dd {a₀ a T T₁ B_u B_f : ℝ} {H_f : ℝ≥0}
    (ha₀a : a₀ < a) (hTT₁ : T < T₁)
    {v : ℝ → ℝ} (hv_bd : ∀ᵐ y, |v y| ≤ B_u)
    {f : ℝ → ℝ → ℝ} (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), ∀ᵐ y, ‖f s y‖ ≤ B_f)
    (hf_hol : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), HolderWith H_f (1 / 2 : ℝ≥0) (f s))
    {V : ℝ → ℝ → ℝ}
    (hdd_split : ∀ t ∈ Set.Icc a T, ∀ x : ℝ,
      deriv (deriv (V t)) x = deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x +
        deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x) :
    ∃ H : ℝ≥0, ∀ t ∈ Set.Icc a T, HolderWith H (1 / 2 : ℝ≥0) (deriv (deriv (V t))) := by
  have hB_u_nn : 0 ≤ B_u := by obtain ⟨y, hy⟩ := hv_bd.exists; exact (abs_nonneg _).trans hy
  have hv_norm : ∀ᵐ y, ‖v y‖ ≤ B_u := hv_bd.mono fun y hy ↦ by rwa [Real.norm_eq_abs]
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_abs_iteratedDeriv_heatKernel_conv_le 2
  obtain ⟨C₃, hC₃_nn, hC₃⟩ := exists_abs_iteratedDeriv_heatKernel_conv_le 3
  obtain ⟨C_hol, hC_hol⟩ := TauCeti.exists_holderWith_iteratedFDeriv_two_heatDuhamelPotential
    (E := ℝ) (F := ℝ) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
  set B₂_heat : ℝ := C₂ * B_u * (a - a₀) ^ (-((2 : ℕ) : ℝ) / 2)
  set L₂_heat : ℝ := C₃ * B_u * (a - a₀) ^ (-((3 : ℕ) : ℝ) / 2)
  refine ⟨(√(2 * B₂_heat * L₂_heat)).toNNReal + C_hol * H_f, fun t ht ↦ ?_⟩
  have hta₀ : 0 < t - a₀ := sub_pos.mpr (ha₀a.trans_le ht.1)
  have hta₀_lt : t - a₀ < T₁ - a₀ := by linarith [ht.2]
  rw [show deriv (deriv (V t)) = fun x ↦
      deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x +
        deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x from funext (hdd_split t ht)]
  refine holderWith_add ?_ ?_
  · have hsm : ContDiff ℝ 1 (deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v))) :=
      (((TauCeti.contDiff_heatKernel_convolution hta₀ hv_norm).of_le
        (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'.of_le
        (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
    refine holderWith_half_of_contDiff_one
      (by have : 0 < a - a₀ := sub_pos.mpr ha₀a; positivity)
      (by have : 0 < a - a₀ := sub_pos.mpr ha₀a; positivity) hsm
      (fun x ↦ by
        have h2 := hC₂ hv_bd hta₀ x; simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h2
        have hr := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ha₀a)
          (sub_le_sub_right ht.1 a₀) (by norm_num : -((2 : ℕ) : ℝ) / 2 ≤ 0)
        exact h2.trans (by dsimp only [B₂_heat]; gcongr))
      (fun x ↦ by
        have h3 := hC₃ hv_bd hta₀ x; simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h3
        have hr := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ha₀a)
          (sub_le_sub_right ht.1 a₀) (by norm_num : -((3 : ℕ) : ℝ) / 2 ≤ 0)
        exact h3.trans (by dsimp only [L₂_heat]; gcongr))
  · have hhol := hC_hol hf_meas
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hta₀_lt.le) hf_bd)
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hta₀_lt.le) hf_hol) hta₀
    refine holderWith_of_dist_le fun x y ↦ ?_
    have hd := hhol.dist_le x y; rw [dist_eq_norm, Real.dist_eq] at hd
    exact (abs_deriv_deriv_sub_le_norm_iteratedFDeriv_two _ x y).trans hd

private lemma heat_add_duhamel_hasDerivAt {a₀ T₁ B_u B_f : ℝ} {H_f : ℝ≥0}
    {v : ℝ → ℝ} (hv_bd : ∀ᵐ y, |v y| ≤ B_u)
    {f : ℝ → ℝ → ℝ} (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), ∀ᵐ y, ‖f s y‖ ≤ B_f)
    (hf_hol : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), HolderWith H_f (1 / 2 : ℝ≥0) (f s))
    {V : ℝ → ℝ → ℝ}
    (hrep : ∀ τ ∈ Set.Ioo 0 (T₁ - a₀), ∀ x : ℝ,
      V (a₀ + τ) x = (TauCeti.heatKernel τ ⋆ v) x + TauCeti.heatDuhamelPotential f τ x)
    {t : ℝ} (ht : t ∈ Set.Ioo a₀ T₁) {x : ℝ}
    (hfx : ContinuousAt (fun σ ↦ f σ x) (t - a₀))
    (hdd : deriv (deriv (V t)) x = deriv (deriv (TauCeti.heatKernel (t - a₀) ⋆ v)) x +
      deriv (deriv (TauCeti.heatDuhamelPotential f (t - a₀))) x) :
    HasDerivAt (fun s ↦ V s x) (deriv (deriv (V t)) x + f (t - a₀) x) t := by
  have hv_norm : ∀ᵐ y, ‖v y‖ ≤ B_u := hv_bd.mono fun y hy ↦ by rwa [Real.norm_eq_abs]
  have hτ : t - a₀ ∈ Set.Ioo 0 (T₁ - a₀) := ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 a₀⟩
  have hd_heat := TauCeti.hasDerivAt_heatKernel_convolution (g := v) hτ.1 hv_norm x
  have hd_duh := TauCeti.hasDerivAt_heatDuhamelPotential hf_meas hf_bd hf_hol
    (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num) hτ hfx
  have hd_sum := (hd_heat.add hd_duh).comp t ((hasDerivAt_id t).sub_const a₀)
  rw [mul_one] at hd_sum
  have hev : (fun s ↦ V s x) =ᶠ[𝓝 t]
      fun s ↦ (TauCeti.heatKernel (s - a₀) ⋆ v) x + TauCeti.heatDuhamelPotential f (s - a₀) x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have h := hrep (s - a₀) ⟨sub_pos.mpr hs.1, sub_lt_sub_right hs.2 a₀⟩ x
    rwa [add_sub_cancel] at h
  have hval : Laplacian.laplacian (TauCeti.heatKernel (t - a₀) ⋆ v) x +
      (Laplacian.laplacian (TauCeti.heatDuhamelPotential f (t - a₀)) x + f (t - a₀) x) =
      deriv (deriv (V t)) x + f (t - a₀) x := by
    rw [laplacian_real_eq_deriv_deriv, laplacian_real_eq_deriv_deriv, hdd]; ring
  rw [← hval]; exact hd_sum.congr_of_eventuallyEq hev

private lemma deriv_heatDuhamelPotential_eq {τ B : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ → ℝ}
    (hf_meas : StronglyMeasurable (Function.uncurry f))
    (hf_bd : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 τ), ∀ᵐ y, ‖f σ y‖ ≤ B) (x : ℝ) :
    deriv (TauCeti.heatDuhamelPotential f τ) x =
      ∫ σ in (0 : ℝ)..τ, deriv (TauCeti.heatKernel (τ - σ) ⋆ f σ) x := by
  have hiter := congrFun (TauCeti.iteratedFDeriv_heatDuhamelPotential hf_meas hf_bd hτ le_rfl) x
  have hint := TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution hf_meas hf_bd hτ
    (k := 1) le_rfl x
  let ev1 : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ (fun _ ↦ (1 : ℝ))
  have hev1_eq : ∀ h : ℝ → ℝ, ev1 (iteratedFDeriv ℝ 1 h x) = deriv h x := fun h ↦ by
    simp [ev1, iteratedFDeriv_one_apply, fderiv_eq_smul_deriv]
  rw [← hev1_eq, hiter, ← ContinuousLinearMap.intervalIntegral_comp_comm ev1 hint]
  congr 1; ext σ; exact hev1_eq _

/-! ### Section 1: Spatial `C^3` regularity and differentiated PDE for `∂_x u` -/

/-- Spatial `C^3` regularity, compact-strip regularity of `∂_{xxx} u`, and the pointwise
differentiated parabolic PDE for `∂_x u` of a global mild viscous solution with `C^3_b` flux. -/
theorem isMildViscousSol_deriv_pde {g u₀ : ℝ → ℝ} {B₀ B₁ B₂ B₃ M : ℝ}
    (hg : ContDiff ℝ 3 g)
    (hg_bd : ∀ s, |g s| ≤ B₀ ∧ |deriv g s| ≤ B₁ ∧ |deriv (deriv g) s| ≤ B₂ ∧
      |deriv (deriv (deriv g)) s| ≤ B₃)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) :
    (∀ t > 0, ContDiff ℝ 3 (u t)) ∧
    (∀ a T : ℝ, 0 < a → a < T →
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (u p.1))) p.2) (Set.Icc a T ×ˢ Set.univ) ∧
      (∃ B : ℝ, ∀ t ∈ Set.Icc a T, ∀ x : ℝ, |deriv (deriv (deriv (u t))) x| ≤ B) ∧
      (∃ H : ℝ≥0, ∀ t ∈ Set.Icc a T,
        HolderWith H (1 / 2 : ℝ≥0) (deriv (deriv (deriv (u t)))))) ∧
    (∀ t > 0, ∀ x : ℝ,
      HasDerivAt (fun s ↦ deriv (u s) x)
        (deriv (deriv (deriv (u t))) x -
          (deriv (deriv g) (u t x) * (deriv (u t) x) ^ 2 +
            deriv g (u t x) * deriv (deriv (u t)) x)) t) := by
  obtain ⟨_, hu_reg, _⟩ := (isMildViscousSol_iff g u₀ u).mp hu
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg'2 : ContDiff ℝ 2 (deriv g) :=
    (hg.of_le (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).deriv'
  have hg'1 : ContDiff ℝ 1 (deriv g) := hg'2.of_le (by norm_num)
  have hg''1 : ContDiff ℝ 1 (deriv (deriv g)) :=
    (hg'2.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hg_bd 0).2.1
  have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans (hg_bd 0).2.2.1
  have hB₃ : 0 ≤ B₃ := (abs_nonneg _).trans (hg_bd 0).2.2.2
  have hg'_lip := lip_of_contDiff_one hg'1 (fun z ↦ (hg_bd z).2.2.1)
  have hg''_lip := lip_of_contDiff_one hg''1 (fun z ↦ (hg_bd z).2.2.2)
  obtain ⟨hu_c2_all, hu_dd_strip, _⟩ := isMildViscousSol_classical_pde hg2
    (fun s ↦ ⟨(hg_bd s).1, (hg_bd s).2.1, (hg_bd s).2.2.1⟩) hu₀_meas hu₀_bd hu
  have hstrip : ∀ a T : ℝ, 0 < a → a < T →
      (∀ t ∈ Set.Icc a T, ContDiff ℝ 2 (deriv (u t))) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (u p.1))) p.2) (Set.Icc a T ×ˢ Set.univ) ∧
      (∃ B : ℝ, ∀ t ∈ Set.Icc a T, ∀ x : ℝ, |deriv (deriv (deriv (u t))) x| ≤ B) ∧
      (∃ H : ℝ≥0, ∀ t ∈ Set.Icc a T,
        HolderWith H (1 / 2 : ℝ≥0) (deriv (deriv (deriv (u t))))) ∧
      (∀ t ∈ Set.Icc a T, ∀ x : ℝ,
        HasDerivAt (fun s ↦ deriv (u s) x)
          (deriv (deriv (deriv (u t))) x -
            (deriv (deriv g) (u t x) * (deriv (u t) x) ^ 2 +
              deriv g (u t x) * deriv (deriv (u t)) x)) t) := by
    intro a T ha haT
    set a₀ : ℝ := a / 2; set T₁ : ℝ := T + 1
    have ha₀ : 0 < a₀ := by positivity
    have ha₀a : a₀ < a := by dsimp only [a₀]; linarith
    have ha₀T₁ : a₀ < T₁ := by dsimp only [a₀, T₁]; linarith
    have hTT₁ : T < T₁ := by dsimp only [T₁]; linarith
    obtain ⟨H_u, hH_u⟩ := isMildViscousSol_holderWith_half hg1.continuous (fun s ↦ (hg_bd s).1)
      hu₀_meas hu₀_bd hu ha₀ ha₀T₁
    obtain ⟨hu_c1, hcont_du, ⟨B_du, hbd_du⟩, ⟨H_du, hH_du⟩, hduhamel⟩ :=
      isMildViscousSol_contDiff_one_and_duhamel hg1 (fun s ↦ ⟨(hg_bd s).1, (hg_bd s).2.1⟩)
        hu₀_meas hu₀_bd hu ha₀ ha₀T₁
    obtain ⟨hcont_ddu, ⟨B_ddu, hbd_ddu⟩, ⟨H_ddu, hH_ddu⟩⟩ := hu_dd_strip a₀ T₁ ha₀ ha₀T₁
    have hB_du : 0 ≤ B_du := (abs_nonneg _).trans (hbd_du a₀ ⟨le_rfl, ha₀T₁.le⟩ 0)
    have hB_ddu : 0 ≤ B_ddu := (abs_nonneg _).trans (hbd_ddu a₀ ⟨le_rfl, ha₀T₁.le⟩ 0)
    obtain ⟨B_u, hB_u⟩ := (hu_reg a₀ ha₀).2
    have hua₀_bd : ∀ y, |u a₀ y| ≤ B_u := fun y ↦ hB_u a₀ ⟨ha₀, le_rfl⟩ y
    have hshift_maps : Set.MapsTo (fun p : ℝ × ℝ ↦ (a₀ + p.1, p.2))
        (Set.Icc 0 (T₁ - a₀) ×ˢ Set.univ) (Set.Icc a₀ T₁ ×ˢ Set.univ) :=
      fun ⟨s, y⟩ ⟨hs, _⟩ ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩
    have hshift_cont : Continuous (fun p : ℝ × ℝ ↦ (a₀ + p.1, p.2)) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd
    have hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc a₀ T₁ ×ˢ Set.univ) :=
      (hu_reg T₁ (ha₀.trans ha₀T₁)).1.mono
        (Set.prod_mono_left fun s hs ↦ ⟨ha₀.trans_le hs.1, hs.2⟩)
    have hc_u := hu_cont.comp hshift_cont.continuousOn hshift_maps
    have hc_du := hcont_du.comp hshift_cont.continuousOn hshift_maps
    set H₀ : ℝ → ℝ → ℝ := fun s y ↦ -(deriv g (u (a₀ + s) y) * deriv (u (a₀ + s)) y)
    set H : ℝ → ℝ → ℝ := fun s y ↦ if s ∈ Set.Ioo 0 (T₁ - a₀) then H₀ s y else 0
    have hH₀_cont : ContinuousOn (Function.uncurry H₀) (Set.Icc 0 (T₁ - a₀) ×ˢ Set.univ) :=
      ((hg'1.continuous.comp_continuousOn hc_u).mul hc_du).neg
    have hH_meas : StronglyMeasurable (Function.uncurry H) :=
      stronglyMeasurable_uncurry_ite_Ioo
        (hH₀_cont.mono (Set.prod_mono_left Set.Ioo_subset_Icc_self))
    have hH_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), ∀ᵐ y, ‖H s y‖ ≤ B₁ * B_du :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ Eventually.of_forall fun y ↦ by
        rw [show H s y = H₀ s y from ite_eq_left_iff.mpr fun h ↦ absurd hs h,
          Real.norm_eq_abs, abs_neg, abs_mul]
        exact mul_le_mul (hg_bd _).2.1
          (hbd_du (a₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ y) (abs_nonneg _) hB₁
    set K₀ : ℝ → ℝ → ℝ := fun s y ↦
      -(deriv (deriv g) (u (a₀ + s) y) * (deriv (u (a₀ + s)) y) ^ 2 +
        deriv g (u (a₀ + s) y) * deriv (deriv (u (a₀ + s))) y)
    set K : ℝ → ℝ → ℝ := fun s y ↦ if s ∈ Set.Ioo 0 (T₁ - a₀) then K₀ s y else 0
    have hK₀_cont : ContinuousOn (Function.uncurry K₀) (Set.Icc 0 (T₁ - a₀) ×ˢ Set.univ) :=
      (((hg''1.continuous.comp_continuousOn hc_u).mul (hc_du.pow 2)).add
        ((hg'1.continuous.comp_continuousOn hc_u).mul
          (hcont_ddu.comp hshift_cont.continuousOn hshift_maps))).neg
    have hK_meas : StronglyMeasurable (Function.uncurry K) :=
      stronglyMeasurable_uncurry_ite_Ioo
        (hK₀_cont.mono (Set.prod_mono_left Set.Ioo_subset_Icc_self))
    have hK₀_bd : ∀ s ∈ Set.Ioo 0 (T₁ - a₀), ∀ y, |K₀ s y| ≤ B₂ * B_du ^ 2 + B₁ * B_ddu := by
      intro s hs y
      have has_mem : a₀ + s ∈ Set.Icc a₀ T₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      dsimp only [K₀]; rw [abs_neg]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_pow]; exact mul_le_mul (hg_bd _).2.2.1
              (pow_le_pow_left₀ (abs_nonneg _) (hbd_du (a₀ + s) has_mem y) 2) (by positivity) hB₂)
        (by rw [abs_mul]; exact mul_le_mul (hg_bd _).2.1
              (hbd_ddu (a₀ + s) has_mem y) (abs_nonneg _) hB₁))
    have hK_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)),
        ∀ᵐ y, ‖K s y‖ ≤ B₂ * B_du ^ 2 + B₁ * B_ddu :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ Eventually.of_forall fun y ↦ by
        rw [show K s y = K₀ s y from ite_eq_left_iff.mpr fun h ↦ absurd hs h, Real.norm_eq_abs]
        exact hK₀_bd s hs y
    set H_v2 : ℝ≥0 := B_du.toNNReal * H_du + B_du.toNNReal * H_du
    set H_K1 : ℝ≥0 := B₂.toNNReal * H_v2 + (B_du ^ 2).toNNReal * (B₃.toNNReal * H_u)
    set H_K2 : ℝ≥0 := B₁.toNNReal * H_ddu + B_ddu.toNNReal * (B₂.toNNReal * H_u)
    have hK_hol : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)),
        HolderWith (H_K1 + H_K2) (1 / 2 : ℝ≥0) (K s) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        have has_mem : a₀ + s ∈ Set.Icc a₀ T₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [show K s = K₀ s from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h]
        have hv2_hol : HolderWith H_v2 (1 / 2 : ℝ≥0) (fun y ↦ (deriv (u (a₀ + s)) y) ^ 2) := by
          simpa only [sq] using holderWith_mul_of_bound hB_du hB_du (hbd_du (a₀ + s) has_mem)
            (hbd_du (a₀ + s) has_mem) (hH_du (a₀ + s) has_mem) (hH_du (a₀ + s) has_mem)
        exact holderWith_neg (holderWith_add
          (holderWith_mul_of_bound hB₂ (by positivity) (fun _ ↦ (hg_bd _).2.2.1) (fun y ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd_du (a₀ + s) has_mem y) 2)
            (holderWith_comp_lipschitz hB₃ hg''_lip (hH_u (a₀ + s) has_mem)) hv2_hol)
          (holderWith_mul_of_bound hB₁ hB_ddu (fun _ ↦ (hg_bd _).2.1) (hbd_ddu (a₀ + s) has_mem)
            (holderWith_comp_lipschitz hB₂ hg'_lip (hH_u (a₀ + s) has_mem))
            (hH_ddu (a₀ + s) has_mem)))
    have hrep_v : ∀ τ ∈ Set.Ioo 0 (T₁ - a₀), ∀ x : ℝ,
        deriv (u (a₀ + τ)) x = (TauCeti.heatKernel τ ⋆ deriv (u a₀)) x +
          TauCeti.heatDuhamelPotential K τ x := by
      intro τ hτ x
      have hu_eq : u (a₀ + τ) = fun y ↦ (TauCeti.heatKernel τ ⋆ u a₀) y +
          TauCeti.heatDuhamelPotential H τ y := funext fun y ↦ by
        rw [hduhamel τ hτ y, TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
        congr 1; refine intervalIntegral.integral_congr_ae ?_
        rw [Set.uIoc_of_le hτ.1.le]
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ τ by rw [ae_iff]; simp] with s hsne hs
        have hs_mem : s ∈ Set.Ioo 0 (T₁ - a₀) := ⟨hs.1, (lt_of_le_of_ne hs.2 hsne).trans hτ.2⟩
        rw [show H s = H₀ s from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h]
      have hH_bd_τ := ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_right hτ.2.le) hH_bd
      have hd1 : DifferentiableAt ℝ (TauCeti.heatKernel τ ⋆ u a₀) x :=
        ((TauCeti.contDiff_heatKernel_convolution hτ.1 (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]; exact hua₀_bd y)).of_le (by norm_num)).differentiable one_ne_zero x
      have hd2 : DifferentiableAt ℝ (TauCeti.heatDuhamelPotential H τ) x :=
        (TauCeti.contDiff_heatDuhamelPotential hH_meas hH_bd_τ hτ.1).differentiable one_ne_zero x
      rw [hu_eq, deriv_fun_add hd1 hd2,
        heatDerivConv_eq_deriv_heatConv hτ.1
          (hu_c1 a₀ ⟨le_rfl, ha₀T₁.le⟩).continuous.aestronglyMeasurable
          (Eventually.of_forall hua₀_bd) x,
        heatDerivConv_eq_heatConv_deriv hτ.1 (hu_c1 a₀ ⟨le_rfl, ha₀T₁.le⟩) hua₀_bd
          (hbd_du a₀ ⟨le_rfl, ha₀T₁.le⟩) x,
        deriv_heatDuhamelPotential_eq hτ.1 hH_meas hH_bd_τ x, TauCeti.heatDuhamelPotential_def]
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le hτ.1.le]
      filter_upwards [show ∀ᵐ s : ℝ, s ≠ τ by rw [ae_iff]; simp] with s hsne hs
      have hs_lt : s < τ := lt_of_le_of_ne hs.2 hsne
      have hs_mem : s ∈ Set.Ioo 0 (T₁ - a₀) := ⟨hs.1, hs_lt.trans hτ.2⟩
      have has_mem : a₀ + s ∈ Set.Icc a₀ T₁ := ⟨by linarith [hs.1], by linarith [hs_mem.2]⟩
      have hu_s2 : ContDiff ℝ 2 (u (a₀ + s)) := hu_c2_all (a₀ + s) (by linarith [hs.1])
      have hdu_s1 : ContDiff ℝ 1 (deriv (u (a₀ + s))) :=
        (hu_s2.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
      have hH₀s_c1 : ContDiff ℝ 1 (H₀ s) :=
        ((hg'1.comp (hu_s2.of_le (by norm_num))).mul hdu_s1).neg
      have hderiv_H₀s : deriv (H₀ s) = K₀ s := funext fun y ↦ by
        have hd_g' : HasDerivAt (fun z ↦ deriv g (u (a₀ + s) z))
            (deriv (deriv g) (u (a₀ + s) y) * deriv (u (a₀ + s)) y) y :=
          (hg'1.differentiable one_ne_zero (u (a₀ + s) y)).hasDerivAt.comp y
            (hu_s2.differentiable (by norm_num) y).hasDerivAt
        rw [((hd_g'.fun_mul (hdu_s1.differentiable one_ne_zero y).hasDerivAt).fun_neg).deriv]
        dsimp only [K₀]; ring
      have hH₀s_bd : ∀ y, |H₀ s y| ≤ B₁ * B_du := fun y ↦ by
        dsimp only [H₀]; rw [abs_neg, abs_mul]
        exact mul_le_mul (hg_bd _).2.1 (hbd_du (a₀ + s) has_mem y) (abs_nonneg _) hB₁
      rw [show H s = H₀ s from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h,
        show K s = K₀ s from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h,
        heatDerivConv_eq_deriv_heatConv (sub_pos.mpr hs_lt) hH₀s_c1.continuous.aestronglyMeasurable
          (Eventually.of_forall hH₀s_bd) x,
        heatDerivConv_eq_heatConv_deriv (sub_pos.mpr hs_lt) hH₀s_c1 hH₀s_bd
          (fun y ↦ by rw [hderiv_H₀s]; exact hK₀_bd s hs_mem y) x, hderiv_H₀s]
    have hdua₀_cont : Continuous (deriv (u a₀)) :=
      ((hu_c2_all a₀ ha₀).of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'.continuous
    have hdua₀_bd : ∀ᵐ y, |deriv (u a₀) y| ≤ B_du :=
      Eventually.of_forall (hbd_du a₀ ⟨le_rfl, ha₀T₁.le⟩)
    obtain ⟨hc2_v, hdd_split, hcont_dd, hbd_dd⟩ :=
      heat_add_duhamel_contDiff_two_and_dd (V := fun t x ↦ deriv (u t) x) ha₀a hTT₁
        hdua₀_cont (hbd_du a₀ ⟨le_rfl, ha₀T₁.le⟩) hK_meas hK_bd hK_hol hrep_v
    refine ⟨hc2_v, hcont_dd, hbd_dd,
      heat_add_duhamel_holderWith_half_dd (V := fun t x ↦ deriv (u t) x) ha₀a hTT₁
        hdua₀_bd hK_meas hK_bd hK_hol hdd_split, fun t ht x ↦ ?_⟩
    have ht_open : t ∈ Set.Ioo a₀ T₁ := ⟨ha₀a.trans_le ht.1, ht.2.trans_lt hTT₁⟩
    have hτ : t - a₀ ∈ Set.Ioo 0 (T₁ - a₀) := ⟨sub_pos.mpr ht_open.1, sub_lt_sub_right ht_open.2 a₀⟩
    have hd := heat_add_duhamel_hasDerivAt (V := fun s y ↦ deriv (u s) y) hdua₀_bd hK_meas hK_bd
      hK_hol hrep_v ht_open (continuousAt_ite_Ioo hK₀_cont hτ x) (hdd_split t ht x)
    have hKval : K (t - a₀) x = -(deriv (deriv g) (u t x) * (deriv (u t) x) ^ 2 +
        deriv g (u t x) * deriv (deriv (u t)) x) := by
      rw [show K (t - a₀) x = K₀ (t - a₀) x from ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
      simp only [K₀, add_sub_cancel]
    rwa [hKval, ← sub_eq_add_neg] at hd
  refine ⟨fun t ht ↦ ?_, fun a T ha haT ↦ by
      obtain ⟨_, hcont, hbd, hhol, _⟩ := hstrip a T ha haT; exact ⟨hcont, hbd, hhol⟩,
    fun t ht x ↦ (hstrip (t / 2) (t + 1) (by positivity) (by linarith)).2.2.2.2 t
      ⟨by linarith, by linarith⟩ x⟩
  rw [show (3 : WithTop ℕ∞) = (2 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨(hu_c2_all t ht).differentiable (by norm_num), fun h ↦ by simp at h,
    (hstrip (t / 2) (t + 1) (by positivity) (by linarith)).1 t ⟨by linarith, by linarith⟩⟩

/-! ### Section 2: Joint `C^1` and `C^2` regularity from continuous partial derivatives -/

private lemma hasFDerivAt_of_partials_continuousOn {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F F_t F_x : ℝ × ℝ → ℝ}
    (hd_t : ∀ p ∈ U, HasDerivAt (fun s ↦ F (s, p.2)) (F_t p) p.1)
    (hd_x : ∀ p ∈ U, HasDerivAt (fun y ↦ F (p.1, y)) (F_x p) p.2)
    (hFt : ContinuousOn F_t U) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U) :
    HasFDerivAt F
      (F_t p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + F_x p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  set L : (ℝ × ℝ) →L[ℝ] ℝ :=
    F_t p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + F_x p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (hFt.continuousAt (hU.mem_nhds hp₀)) (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp (hd_x p₀ hp₀)))
      (by positivity : 0 < ε / 2))
  set δ : ℝ := min (min r δ₁) δ₂
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, lt_min (lt_min hr_pos hδ₁_pos) hδ₂_pos, fun ⟨ht, hx⟩ hdist ↦ ?_⟩
  rw [dist_zero_right] at hdist
  have hht_le : |ht| ≤ ‖(ht, hx)‖ := by rw [← Real.norm_eq_abs]; exact le_max_left _ _
  have hhx_le : |hx| ≤ ‖(ht, hx)‖ := by rw [← Real.norm_eq_abs]; exact le_max_right _ _
  have hterm_x : |F (p₀.1, p₀.2 + hx) - F p₀ - F_x p₀ * hx| ≤ (ε / 2) * |hx| := by
    have h := hδ₂ (y := hx) (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (hhx_le.trans_lt hdist).trans_le (min_le_right _ _))
    simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (F_x p₀) hx] using h
  have hterm_t :
      |F (p₀.1 + ht, p₀.2 + hx) - F (p₀.1, p₀.2 + hx) - F_t p₀ * ht| ≤ (ε / 2) * |ht| := by
    let φ : ℝ → ℝ := fun s ↦ F (s, p₀.2 + hx) - F_t p₀ * s
    have hseg_sub :
        Set.uIcc p₀.1 (p₀.1 + ht) ⊆ {s | (s, p₀.2 + hx) ∈ Metric.ball p₀ (min r δ₁)} := by
      intro s hs; change (s, p₀.2 + hx) ∈ Metric.ball p₀ (min r δ₁)
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
        add_sub_cancel_left]
      refine ⟨?_, (hhx_le.trans_lt hdist).trans_le (min_le_left _ _)⟩
      have habs : |s - p₀.1| ≤ |ht| := by
        rcases le_total p₀.1 (p₀.1 + ht) with hle | hle
        · rw [Set.uIcc_of_le hle] at hs
          rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]; linarith [hs.2]
        · rw [Set.uIcc_of_ge hle] at hs
          rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]; linarith [hs.1]
      exact habs.trans_lt ((hht_le.trans_lt hdist).trans_le (min_le_left _ _))
    have hφ_deriv : ∀ s ∈ Set.uIcc p₀.1 (p₀.1 + ht),
        HasDerivWithinAt φ (F_t (s, p₀.2 + hx) - F_t p₀) (Set.uIcc p₀.1 (p₀.1 + ht)) s :=
      fun s hs ↦ ((hd_t (s, p₀.2 + hx) (hr_sub (Metric.ball_subset_ball (min_le_left _ _)
        (hseg_sub hs)))).fun_sub (by simpa only [mul_one] using
          (hasDerivAt_id' s).const_mul (F_t p₀))).hasDerivWithinAt
    have hmvt := (convex_uIcc p₀.1 (p₀.1 + ht)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv (fun s hs ↦ by
        rw [← dist_eq_norm]
        exact (hδ₁ (Metric.ball_subset_ball (min_le_right _ _) (hseg_sub hs))).le)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [Real.norm_eq_abs, add_sub_cancel_left, φ] at hmvt
    convert hmvt using 2; ring
  have hsplit : F (p₀ + (ht, hx)) - F p₀ - L (ht, hx) =
      (F (p₀.1 + ht, p₀.2 + hx) - F (p₀.1, p₀.2 + hx) - F_t p₀ * ht) +
      (F (p₀.1, p₀.2 + hx) - F p₀ - F_x p₀ * hx) := by
    have hL : L (ht, hx) = F_t p₀ * ht + F_x p₀ * hx := by simp [L, smul_eq_mul]
    rw [hL]; change F (p₀.1 + ht, p₀.2 + hx) - F p₀ - (F_t p₀ * ht + F_x p₀ * hx) = _; ring
  rw [Real.norm_eq_abs, hsplit]
  have h1 := (abs_add_le _ _).trans (add_le_add hterm_t hterm_x)
  nlinarith [mul_le_mul_of_nonneg_left hht_le (by positivity : 0 ≤ ε / 2),
    mul_le_mul_of_nonneg_left hhx_le (by positivity : 0 ≤ ε / 2)]

private lemma contDiffOn_succ_of_partials {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F F_t F_x : ℝ × ℝ → ℝ} {n : ℕ}
    (hd_t : ∀ p ∈ U, HasDerivAt (fun s ↦ F (s, p.2)) (F_t p) p.1)
    (hd_x : ∀ p ∈ U, HasDerivAt (fun y ↦ F (p.1, y)) (F_x p) p.2)
    (hFt : ContDiffOn ℝ (n : WithTop ℕ∞) F_t U) (hFx : ContDiffOn ℝ (n : WithTop ℕ∞) F_x U) :
    ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) F U := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  have hfd : ∀ p ∈ U, HasFDerivAt F
      (F_t p • ContinuousLinearMap.fst ℝ ℝ ℝ + F_x p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun p hp ↦ hasFDerivAt_of_partials_continuousOn hU hd_t hd_x hFt.continuousOn hp
  refine ⟨fun p hp ↦ (hfd p hp).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  have hL_cd : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun p ↦ F_t p • ContinuousLinearMap.fst ℝ ℝ ℝ + F_x p • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
    (hFt.smul contDiffOn_const).add (hFx.smul contDiffOn_const)
  exact hL_cd.congr fun p hp ↦ (hfd p hp).fderiv

/-! ### Section 3: Time-derivative Duhamel representation and joint `C^2` regularity -/

private lemma heatKernel_conv_eq_integral_sub (r : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    (TauCeti.heatKernel r ⋆ h) x = ∫ y : ℝ, TauCeti.heatKernel r (x - y) * h y := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_sub_left_eq_self
    (fun y ↦ TauCeti.heatKernel r (x - y) * h y) volume x]; simp

private lemma intervalIntegrable_of_continuousOn_Ioo_of_bound {a b B : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioo a b))
    (hf_bd : ∀ s ∈ Set.Ioo a b, |f s| ≤ B) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine (integrableOn_const (C := B) (hs := by simp)).mono'
    (hf_cont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs]; exact hf_bd s hs

private lemma continuousOn_heatKernel_conv_time {h : ℝ → ℝ} {B a b : ℝ} (ha : 0 < a)
    (hh_c : Continuous h) (hh_bd : ∀ y, |h y| ≤ B) (x : ℝ) :
    ContinuousOn (fun r : ℝ ↦ (TauCeti.heatKernel r ⋆ h) x) (Set.Icc a b) := by
  have hcp : Continuous (fun r : ℝ ↦ TauCeti.heatCauchyPotential h r x) :=
    (TauCeti.continuous_heatCauchyPotential hh_c
      (fun y ↦ by rw [Real.norm_eq_abs]; exact hh_bd y)).comp
      (continuous_id.prodMk continuous_const)
  exact hcp.continuousOn.congr fun r (hr : r ∈ Set.Icc a b) ↦
    (TauCeti.heatCauchyPotential_eq_convolution h (ha.trans_le hr.1) x).symm

private lemma continuousAt_heatKernel_conv_param {T B : ℝ} {Φ : ℝ → ℝ → ℝ}
    (hΦ_cont : ContinuousOn (Function.uncurry Φ) (Set.Icc 0 T ×ˢ Set.univ))
    (hΦ_bd : ∀ σ ∈ Set.Icc 0 T, ∀ y, |Φ σ y| ≤ B)
    {r₀ σ₀ : ℝ} (hr₀ : 0 < r₀) (hσ₀ : σ₀ ∈ Set.Ioo 0 T) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ (TauCeti.heatKernel p.1 ⋆ Φ p.2) x) (r₀, σ₀) := by
  have hU : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 T ∈ 𝓝 (r₀, σ₀) :=
    prod_mem_nhds (Ioi_mem_nhds hr₀) (Ioo_mem_nhds hσ₀.1 hσ₀.2)
  have heq : (fun p : ℝ × ℝ ↦ (TauCeti.heatKernel p.1 ⋆ Φ p.2) x) =ᶠ[𝓝 (r₀, σ₀)]
      fun p : ℝ × ℝ ↦ ∫ y : ℝ, TauCeti.heatKernel 1 y * Φ p.2 (x - √p.1 * y) := by
    filter_upwards [hU] with ⟨r, σ⟩ ⟨hr, _⟩
    dsimp only
    rw [← TauCeti.heatCauchyPotential_eq_convolution (Φ σ) hr x, TauCeti.heatCauchyPotential_def]
    simp only [smul_eq_mul]
  rw [continuousAt_congr heq]
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun y : ℝ ↦ TauCeti.heatKernel 1 y * B) ?_ ?_
    ((TauCeti.integrable_heatKernel one_pos).mul_const B) ?_
  · refine Filter.mem_of_superset hU fun ⟨r, σ⟩ ⟨_, hσ⟩ ↦ ?_
    have hc1 : Continuous (TauCeti.heatKernel (1 : ℝ) : ℝ → ℝ) :=
      (TauCeti.contDiff_heatKernel (1 : ℝ) (k := (0 : WithTop ℕ∞))).continuous
    have hc2 : Continuous (fun y : ℝ ↦ Φ σ (x - √r * y)) :=
      hΦ_cont.comp_continuous (continuous_const.prodMk (continuous_const.sub
        (continuous_const.mul continuous_id))) fun _ ↦ ⟨⟨hσ.1.le, hσ.2.le⟩, trivial⟩
    exact (hc1.mul hc2).aestronglyMeasurable
  · filter_upwards [hU] with ⟨r, σ⟩ ⟨_, hσ⟩
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos one_pos y)]
    exact mul_le_mul_of_nonneg_left (hΦ_bd σ ⟨hσ.1.le, hσ.2.le⟩ _)
      (TauCeti.heatKernel_pos one_pos y).le
  · refine Eventually.of_forall fun y ↦ continuousAt_const.mul ?_
    have hmap : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2, x - √p.1 * y)) (r₀, σ₀) :=
      continuousAt_snd.prodMk (continuousAt_const.sub
        ((Real.continuous_sqrt.continuousAt.comp continuousAt_fst).mul continuousAt_const))
    have hmem : Set.Icc 0 T ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (σ₀, x - √r₀ * y) :=
      prod_mem_nhds (Icc_mem_nhds hσ₀.1 hσ₀.2) Filter.univ_mem
    exact (hΦ_cont.continuousAt hmem).comp (f := fun p : ℝ × ℝ ↦ (p.2, x - √p.1 * y)) hmap

private lemma heatKernel_conv_sub_eq_integral {r s₁ s₂ B₁ B₂ B' : ℝ} (hr : 0 < r) (hs : s₁ ≤ s₂)
    {Φ Φ' : ℝ → ℝ → ℝ}
    (hΦ'_cont : ContinuousOn (Function.uncurry Φ') (Set.Icc s₁ s₂ ×ˢ Set.univ))
    (hΦ'_bd : ∀ σ ∈ Set.Icc s₁ s₂, ∀ y, |Φ' σ y| ≤ B')
    (hΦ_cont₁ : Continuous (Φ s₁)) (hΦ_bd₁ : ∀ y, |Φ s₁ y| ≤ B₁)
    (hΦ_cont₂ : Continuous (Φ s₂)) (hΦ_bd₂ : ∀ y, |Φ s₂ y| ≤ B₂)
    (hderiv : ∀ σ ∈ Set.Icc s₁ s₂, ∀ y, HasDerivAt (fun s ↦ Φ s y) (Φ' σ y) σ) (x : ℝ) :
    (TauCeti.heatKernel r ⋆ Φ s₂) x - (TauCeti.heatKernel r ⋆ Φ s₁) x =
      ∫ σ in s₁..s₂, (TauCeti.heatKernel r ⋆ Φ' σ) x := by
  have hKc : Continuous (TauCeti.heatKernel r : ℝ → ℝ) :=
    (TauCeti.contDiff_heatKernel r (k := (0 : WithTop ℕ∞))).continuous
  have hKi : Integrable (TauCeti.heatKernel r : ℝ → ℝ) := TauCeti.integrable_heatKernel hr
  have hint_fn : ∀ {h : ℝ → ℝ} {B : ℝ}, Continuous h → (∀ y, |h y| ≤ B) →
      Integrable (fun y : ℝ ↦ TauCeti.heatKernel r (x - y) * h y) := fun {h B} hc hb ↦ by
    refine ((hKi.comp_sub_left x).mul_const B).mono'
      ((hKc.comp (continuous_const.sub continuous_id)).mul hc).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hr _)]
    exact mul_le_mul_of_nonneg_left (hb y) (TauCeti.heatKernel_pos hr _).le
  rw [heatKernel_conv_eq_integral_sub, heatKernel_conv_eq_integral_sub,
    ← integral_sub (hint_fn hΦ_cont₂ hΦ_bd₂) (hint_fn hΦ_cont₁ hΦ_bd₁)]
  have hpt : ∀ y : ℝ, TauCeti.heatKernel r (x - y) * Φ s₂ y -
        TauCeti.heatKernel r (x - y) * Φ s₁ y =
      ∫ σ in Set.Ioc s₁ s₂, TauCeti.heatKernel r (x - y) * Φ' σ y := fun y ↦ by
    have hftc : ∫ σ in s₁..s₂, Φ' σ y = Φ s₂ y - Φ s₁ y := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ Φ s y) (f' := fun σ ↦ Φ' σ y) ?_ ?_
      · intro σ hσ; rw [Set.uIcc_of_le hs] at hσ; exact hderiv σ hσ y
      · exact (hΦ'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun σ hσ ↦ ⟨hσ, trivial⟩)).intervalIntegrable_of_Icc hs
    rw [← mul_sub, ← hftc, intervalIntegral.integral_of_le hs, ← integral_const_mul]
  have hres : (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioc s₁ s₂)) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
        ((Set.univ : Set ℝ) ×ˢ Set.Ioc s₁ s₂) := by
    simpa [Measure.restrict_univ] using Measure.prod_restrict
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (Set.univ : Set ℝ) (Set.Ioc s₁ s₂)
  have hprod : Integrable (Function.uncurry fun y σ : ℝ ↦ TauCeti.heatKernel r (x - y) * Φ' σ y)
      (volume.prod (volume.restrict (Set.Ioc s₁ s₂))) := by
    refine ((hKi.comp_sub_left x).mul_prod (integrableOn_const (C := B') (hs := by simp))).mono'
      ?_ ?_
    · rw [hres]
      exact ((hKc.comp (continuous_const.sub continuous_fst)).continuousOn.mul
        (hΦ'_cont.comp continuous_swap.continuousOn fun ⟨_, σ⟩ ⟨_, hσ⟩ ↦
          ⟨⟨hσ.1.le, hσ.2⟩, trivial⟩)).aestronglyMeasurable
        (MeasurableSet.univ.prod measurableSet_Ioc)
    · rw [hres]
      refine (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)).mono fun ⟨y, σ⟩
          ⟨_, hσ⟩ ↦ ?_
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hr _)]
      exact mul_le_mul_of_nonneg_left (hΦ'_bd σ ⟨hσ.1.le, hσ.2⟩ y)
        (TauCeti.heatKernel_pos hr _).le
  rw [show (∫ y : ℝ, (TauCeti.heatKernel r (x - y) * Φ s₂ y - TauCeti.heatKernel r (x -
    y) * Φ s₁ y))
      = ∫ y : ℝ, ∫ σ in Set.Ioc s₁ s₂, TauCeti.heatKernel r (x - y) * Φ' σ y from
        integral_congr_ae (Eventually.of_forall hpt),
    MeasureTheory.integral_integral_swap hprod, intervalIntegral.integral_of_le hs]
  exact setIntegral_congr_fun measurableSet_Ioc fun σ _ ↦
    (heatKernel_conv_eq_integral_sub r (Φ' σ) x).symm

private lemma duhamel_sub_eq_integral_shift {T τ₁ τ₂ B_H B_Ht : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂ : τ₂ < T)
    {H₀ H_t0 : ℝ → ℝ → ℝ}
    (hH₀_cont : ContinuousOn (Function.uncurry H₀) (Set.Icc 0 T ×ˢ Set.univ))
    (hH₀_bd : ∀ σ ∈ Set.Icc 0 T, ∀ y, |H₀ σ y| ≤ B_H)
    (hHt₀_cont : ContinuousOn (Function.uncurry H_t0) (Set.Icc 0 T ×ˢ Set.univ))
    (hHt₀_bd : ∀ σ ∈ Set.Icc 0 T, ∀ y, |H_t0 σ y| ≤ B_Ht)
    (hderiv : ∀ σ ∈ Set.Icc 0 T, ∀ y, HasDerivAt (fun s ↦ H₀ s y) (H_t0 σ y) σ) (x : ℝ) :
    TauCeti.heatDuhamelPotential H₀ τ₂ x - TauCeti.heatDuhamelPotential H₀ τ₁ x =
      ∫ τ in τ₁..τ₂, ((TauCeti.heatKernel τ ⋆ H₀ 0) x +
        TauCeti.heatDuhamelPotential (fun s y ↦ if s ∈ Set.Ioo 0 T then H_t0 s y else 0) τ x) := by
  have hT0 : 0 ≤ T := (hτ₁.trans (hτ₁₂.trans hτ₂)).le
  have hB_Ht : 0 ≤ B_Ht := (abs_nonneg _).trans (hHt₀_bd 0 ⟨le_rfl, hT0⟩ 0)
  set H_t : ℝ → ℝ → ℝ := fun s y ↦ if s ∈ Set.Ioo 0 T then H_t0 s y else 0
  set J : ℝ → ℝ → ℝ := fun r τ ↦ (TauCeti.heatKernel r ⋆ H_t0 (τ - r)) x
  set S_tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  set J_tri : ℝ → ℝ → ℝ := fun r τ ↦ if r < τ then J r τ else 0
  have hrew : ∀ {τ : ℝ}, TauCeti.heatDuhamelPotential H₀ τ x =
      ∫ r in (0 : ℝ)..τ, (TauCeti.heatKernel r ⋆ H₀ (τ - r)) x := fun {τ} ↦ by
    rw [TauCeti.heatDuhamelPotential_def]
    simpa only [sub_self, sub_zero, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
      (f := fun r ↦ (TauCeti.heatKernel r ⋆ H₀ (τ - r)) x) τ (a := 0) (b := τ)
  have hint_H : ∀ {τ a b : ℝ}, τ < T → 0 ≤ a → a ≤ b → b ≤ τ →
      IntervalIntegrable (fun r ↦ (TauCeti.heatKernel r ⋆ H₀ (τ - r)) x) volume a b :=
    fun {τ a b} hτT ha0 hab hbτ ↦ intervalIntegrable_of_continuousOn_Ioo_of_bound hab
      (fun r hr ↦ ((continuousAt_heatKernel_conv_param hH₀_cont hH₀_bd (ha0.trans_lt hr.1)
        ⟨by linarith [hr.2, hbτ], by linarith [hr.1, ha0, hτT]⟩ x).comp
        (f := fun s : ℝ ↦ (s, τ - s))
        (continuousAt_id.prodMk (continuousAt_const.sub continuousAt_id))).continuousWithinAt)
      (fun r hr ↦ by
        rw [← Real.norm_eq_abs]
        exact TauCeti.norm_heatKernel_convolution_le (ha0.trans_lt hr.1)
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs]
            exact hH₀_bd (τ - r) ⟨by linarith [hr.2, hbτ], by linarith [hr.1, ha0, hτT]⟩ y) x)
  have hJ_cont : ∀ {r τ : ℝ}, 0 < r → r < τ → τ < T →
      ContinuousAt (Function.uncurry J) (r, τ) := fun {r τ} hr hrt hτT ↦ by
    have hmap : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1)) (r, τ) :=
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst)).continuousAt
    exact (continuousAt_heatKernel_conv_param hHt₀_cont hHt₀_bd hr
      ⟨sub_pos.mpr hrt, by linarith⟩ x).comp (f := fun p : ℝ × ℝ ↦ (p.1, p.2 - p.1)) hmap
  have hJ_bd : ∀ {r τ : ℝ}, 0 < r → r ≤ τ → τ ≤ T → |J r τ| ≤ B_Ht := fun {r τ} hr hrt hτT ↦ by
    rw [← Real.norm_eq_abs]
    exact TauCeti.norm_heatKernel_convolution_le hr (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hHt₀_bd (τ - r) ⟨sub_nonneg.mpr hrt, by linarith⟩ y) x
  have hJ_int_r : ∀ {τ a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ τ → τ < T →
      IntervalIntegrable (fun r ↦ J r τ) volume a b := fun {τ a b} ha0 hab hbτ hτT ↦
    intervalIntegrable_of_continuousOn_Ioo_of_bound hab
      (fun r hr ↦ ((hJ_cont (ha0.trans_lt hr.1) (hr.2.trans_le hbτ) hτT).comp
        (f := fun s : ℝ ↦ (s, τ)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)
      (fun r hr ↦ hJ_bd (ha0.trans_lt hr.1) (hr.2.le.trans hbτ) hτT.le)
  have hH₀_c_slice : ∀ s ∈ Set.Icc 0 T, Continuous (H₀ s) := fun s hs ↦
    hH₀_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hs, trivial⟩)
  have hsub_conv : ∀ {r s₁ s₂ : ℝ}, 0 < r → 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T →
      (TauCeti.heatKernel r ⋆ H₀ s₂) x - (TauCeti.heatKernel r ⋆ H₀ s₁) x =
        ∫ σ in s₁..s₂, (TauCeti.heatKernel r ⋆ H_t0 σ) x := fun {r s₁ s₂} hr hs₁ hs₁₂ hs₂ ↦
    heatKernel_conv_sub_eq_integral hr hs₁₂
      (hHt₀_cont.mono (Set.prod_mono_left fun _ hσ ↦ ⟨hs₁.trans hσ.1, hσ.2.trans hs₂⟩))
      (fun σ hσ y ↦ hHt₀_bd σ ⟨hs₁.trans hσ.1, hσ.2.trans hs₂⟩ y)
      (hH₀_c_slice s₁ ⟨hs₁, hs₁₂.trans hs₂⟩) (hH₀_bd s₁ ⟨hs₁, hs₁₂.trans hs₂⟩)
      (hH₀_c_slice s₂ ⟨hs₁.trans hs₁₂, hs₂⟩) (hH₀_bd s₂ ⟨hs₁.trans hs₁₂, hs₂⟩)
      (fun σ hσ y ↦ hderiv σ ⟨hs₁.trans hσ.1, hσ.2.trans hs₂⟩ y) x
  have hint_rect_prod : Integrable (Function.uncurry J)
      ((volume.restrict (Set.Ioo 0 τ₁)).prod (volume.restrict (Set.Ioo τ₁ τ₂))) := by
    have hres := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (Set.Ioo 0 τ₁) (Set.Ioo τ₁ τ₂)
    have : IsFiniteMeasure
        ((volume.restrict (Set.Ioo 0 τ₁)).prod (volume.restrict (Set.Ioo τ₁ τ₂))) :=
      Measure.prod.instIsFiniteMeasure _ _
    refine (integrable_const B_Ht).mono' ?_ ?_
    · rw [hres]
      exact ContinuousOn.aestronglyMeasurable (fun ⟨r, τ⟩ ⟨hr, hτ⟩ ↦
        (hJ_cont hr.1 (hr.2.trans hτ.1) (hτ.2.trans hτ₂)).continuousWithinAt)
        (measurableSet_Ioo.prod measurableSet_Ioo)
    · rw [hres]
      refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun ⟨r, τ⟩ ⟨hr,
        hτ⟩ ↦ ?_
      rw [Real.norm_eq_abs]; exact hJ_bd hr.1 (hr.2.le.trans hτ.1.le) (hτ.2.le.trans hτ₂.le)
  have hint_tri_prod : Integrable (Function.uncurry J_tri)
      ((volume.restrict (Set.Ioo τ₁ τ₂)).prod (volume.restrict (Set.Ioo τ₁ τ₂))) := by
    have hres := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (Set.Ioo τ₁ τ₂) (Set.Ioo τ₁ τ₂)
    have : IsFiniteMeasure
        ((volume.restrict (Set.Ioo τ₁ τ₂)).prod (volume.restrict (Set.Ioo τ₁ τ₂))) :=
      Measure.prod.instIsFiniteMeasure _ _
    refine (integrable_const B_Ht).mono' ?_ (by
        rw [hres]
        refine (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun ⟨r, τ⟩ ⟨hr,
          hτ⟩ ↦ ?_
        dsimp only [Function.uncurry, J_tri]; split_ifs with hlt
        · rw [Real.norm_eq_abs]; exact hJ_bd (hτ₁.trans hr.1) hlt.le (hτ.2.le.trans hτ₂.le)
        · simpa using hB_Ht)
    have hS : MeasurableSet S_tri := (isOpen_lt continuous_fst continuous_snd).measurableSet
    rw [hres, show Function.uncurry J_tri = S_tri.indicator (Function.uncurry J) from by
        ext ⟨r, τ⟩; by_cases hlt : r < τ <;> simp [J_tri, S_tri, hlt],
      aestronglyMeasurable_indicator_iff hS, Measure.restrict_restrict hS, Set.inter_comm]
    exact ContinuousOn.aestronglyMeasurable
      (fun ⟨r, τ⟩ ⟨⟨hr, hτ⟩,
        hlt⟩ ↦ (hJ_cont (hτ₁.trans hr.1) hlt (hτ.2.trans hτ₂)).continuousWithinAt)
      ((isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_fst continuous_snd)).measurableSet
  have htri_row : ∀ r ∈ Set.Ioo τ₁ τ₂,
      (∫ τ in Set.Ioo r τ₂, J r τ) = ∫ τ in Set.Ioo τ₁ τ₂, J_tri r τ := fun r hr ↦ by
    rw [show Set.Ioo r τ₂ = Set.Ioo τ₁ τ₂ ∩ Set.Ioi r by
        ext τ; simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hr.1.trans h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩,
      ← setIntegral_indicator measurableSet_Ioi]; rfl
  have htri_col : ∀ τ ∈ Set.Ioo τ₁ τ₂,
      (∫ r in Set.Ioo τ₁ τ, J r τ) = ∫ r in Set.Ioo τ₁ τ₂, J_tri r τ := fun τ hτ ↦ by
    rw [show Set.Ioo τ₁ τ = Set.Ioo τ₁ τ₂ ∩ Set.Iio τ by
        ext r; simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Iio]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hτ.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩,
      ← setIntegral_indicator measurableSet_Iio]; rfl
  have hsum_eq_duh : ∀ τ ∈ Set.Ioo τ₁ τ₂,
      (∫ r in Set.Ioo τ₁ τ, J r τ) + (∫ r in Set.Ioo 0 τ₁, J r τ) =
        TauCeti.heatDuhamelPotential H_t τ x := fun τ hτ ↦ by
    have hτT : τ < T := hτ.2.trans hτ₂
    have h1 : (∫ r in Set.Ioo 0 τ₁, J r τ) + (∫ r in Set.Ioo τ₁ τ, J r τ) =
        ∫ r in (0 : ℝ)..τ, J r τ := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hτ₁.le, ← intervalIntegral.integral_of_le hτ.1.le,
        intervalIntegral.integral_add_adjacent_intervals
          (hJ_int_r le_rfl hτ₁.le hτ.1.le hτT) (hJ_int_r hτ₁.le hτ.1.le le_rfl hτT)]
    rw [add_comm, h1, TauCeti.heatDuhamelPotential_def,
      ← show (∫ s in (0 : ℝ)..τ, (TauCeti.heatKernel (τ - s) ⋆ H_t0 s) x) =
          ∫ r in (0 : ℝ)..τ, J r τ by
        simpa only [sub_self, sub_zero,
          sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
          (f := fun r ↦ (TauCeti.heatKernel r ⋆ H_t0 (τ - r)) x) τ (a := 0) (b := τ)]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (hτ₁.trans hτ.1).le]
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ τ by rw [ae_iff]; simp] with s hsne hs
    have hs_mem : s ∈ Set.Ioo 0 T := ⟨hs.1, (lt_of_le_of_ne hs.2 hsne).trans hτT⟩
    rw [show H_t s = H_t0 s from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs_mem h]
  have hint_0 : IntervalIntegrable (fun r ↦ (TauCeti.heatKernel r ⋆ H₀ 0) x) volume τ₁ τ₂ :=
    (continuousOn_heatKernel_conv_time hτ₁ (hH₀_c_slice 0 ⟨le_rfl, hT0⟩)
      (hH₀_bd 0 ⟨le_rfl, hT0⟩) x).intervalIntegrable_of_Icc hτ₁₂.le
  have hint1 : IntegrableOn (fun τ ↦ ∫ r in Set.Ioo τ₁ τ, J r τ) (Set.Ioo τ₁ τ₂) volume :=
    hint_tri_prod.integral_prod_right.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ (htri_col τ hτ).symm)
  have hint2 : IntegrableOn (fun τ ↦ ∫ r in Set.Ioo 0 τ₁, J r τ) (Set.Ioo τ₁ τ₂) volume :=
    hint_rect_prod.integral_prod_right
  have hint_duh :
      IntervalIntegrable (fun τ ↦ TauCeti.heatDuhamelPotential H_t τ x) volume τ₁ τ₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ₁₂.le, IntegrableOn,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (hint1.add hint2).congr ((ae_restrict_mem measurableSet_Ioo).mono hsum_eq_duh)
  have hsplit_D : TauCeti.heatDuhamelPotential H₀ τ₂ x - TauCeti.heatDuhamelPotential H₀ τ₁ x =
      (∫ r in τ₁..τ₂, (TauCeti.heatKernel r ⋆ H₀ (τ₂ - r)) x) +
      (∫ r in (0 : ℝ)..τ₁, ((TauCeti.heatKernel r ⋆ H₀ (τ₂ - r)) x -
        (TauCeti.heatKernel r ⋆ H₀ (τ₁ - r)) x)) := by
    rw [hrew, hrew, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_H hτ₂ le_rfl hτ₁.le hτ₁₂.le) (hint_H hτ₂ hτ₁.le hτ₁₂.le le_rfl),
      add_sub_right_comm, add_comm, ← intervalIntegral.integral_sub
        (hint_H hτ₂ le_rfl hτ₁.le hτ₁₂.le) (hint_H (hτ₁₂.trans hτ₂) le_rfl hτ₁.le le_rfl)]
  have hpart1 : (∫ r in τ₁..τ₂, (TauCeti.heatKernel r ⋆ H₀ (τ₂ - r)) x) =
      (∫ r in τ₁..τ₂, (TauCeti.heatKernel r ⋆ H₀ 0) x) +
      (∫ r in Set.Ioo τ₁ τ₂, ∫ τ in Set.Ioo r τ₂, J r τ) := by
    have htri_int : IntervalIntegrable (fun r ↦ ∫ τ in Set.Ioo r τ₂, J r τ) volume τ₁ τ₂ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ₁₂.le, IntegrableOn,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hint_tri_prod.integral_prod_left.congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ (htri_row r hr).symm)
    rw [intervalIntegral.integral_congr_ae
        (g := fun r ↦ (TauCeti.heatKernel r ⋆ H₀ 0) x + ∫ τ in Set.Ioo r τ₂, J r τ) (by
        rw [Set.uIoc_of_le hτ₁₂.le]
        filter_upwards [show ∀ᵐ r : ℝ, r ≠ τ₂ by rw [ae_iff]; simp] with r hrne hr
        have hr2 : r < τ₂ := lt_of_le_of_ne hr.2 hrne
        have hsub := hsub_conv (hτ₁.trans hr.1) le_rfl (sub_nonneg.mpr hr2.le) (by linarith [hr.1])
        have hshift := intervalIntegral.integral_comp_sub_right
          (f := fun σ ↦ (TauCeti.heatKernel r ⋆ H_t0 σ) x) r (a := r) (b := τ₂)
        simp only [sub_self] at hshift
        rw [← hshift, intervalIntegral.integral_of_le hr2.le,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hsub
        exact sub_eq_iff_eq_add'.mp hsub),
      intervalIntegral.integral_add hint_0 htri_int]
    congr 1; rw [intervalIntegral.integral_of_le hτ₁₂.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hpart2 : (∫ r in (0 : ℝ)..τ₁, ((TauCeti.heatKernel r ⋆ H₀ (τ₂ - r)) x -
        (TauCeti.heatKernel r ⋆ H₀ (τ₁ - r)) x)) =
      ∫ r in Set.Ioo 0 τ₁, ∫ τ in Set.Ioo τ₁ τ₂, J r τ := by
    rw [intervalIntegral.integral_of_le hτ₁.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [hsub_conv hr.1 (sub_nonneg.mpr hr.2.le) (by linarith [hτ₁₂]) (by linarith [hr.1]),
      ← intervalIntegral.integral_comp_sub_right
        (f := fun σ ↦ (TauCeti.heatKernel r ⋆ H_t0 σ) x) r (a := τ₁) (b := τ₂),
      intervalIntegral.integral_of_le hτ₁₂.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  rw [hsplit_D, hpart1, hpart2, setIntegral_congr_fun measurableSet_Ioo htri_row,
    MeasureTheory.integral_integral_swap hint_tri_prod,
    ← setIntegral_congr_fun measurableSet_Ioo htri_col,
    MeasureTheory.integral_integral_swap hint_rect_prod, add_assoc, ← integral_add hint1 hint2,
    setIntegral_congr_fun measurableSet_Ioo hsum_eq_duh,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hτ₁₂.le,
    intervalIntegral.integral_add hint_0 hint_duh]

private lemma heat_duhamel_timeDeriv_rep {T B_u B_du B_ddu B_H B_Ht B_w : ℝ} {H_f : ℝ≥0}
    (hT : 0 < T) {u₀ w₀ : ℝ → ℝ} (hu₀_c2 : ContDiff ℝ 2 u₀) (hu₀_bd : ∀ y, |u₀ y| ≤ B_u)
    (hdu₀_bd : ∀ y, |deriv u₀ y| ≤ B_du) (hddu₀_c : Continuous (deriv (deriv u₀)))
    (hddu₀_bd : ∀ y, |deriv (deriv u₀) y| ≤ B_ddu) (hw₀_c : Continuous w₀)
    (hw₀_bd : ∀ y, |w₀ y| ≤ B_w) {H₀ H_t0 : ℝ → ℝ → ℝ}
    (hH₀_cont : ContinuousOn (Function.uncurry H₀) (Set.Icc 0 T ×ˢ Set.univ))
    (hH₀_bd : ∀ σ ∈ Set.Icc 0 T, ∀ y, |H₀ σ y| ≤ B_H)
    (hHt₀_cont : ContinuousOn (Function.uncurry H_t0) (Set.Icc 0 T ×ˢ Set.univ))
    (hHt₀_bd : ∀ σ ∈ Set.Icc 0 T, ∀ y, |H_t0 σ y| ≤ B_Ht)
    (hH₀_deriv : ∀ σ ∈ Set.Icc 0 T, ∀ y, HasDerivAt (fun s ↦ H₀ s y) (H_t0 σ y) σ)
    (hHt_meas : StronglyMeasurable
      (Function.uncurry fun s y ↦ if s ∈ Set.Ioo 0 T then H_t0 s y else 0))
    (hHt_bd : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 T),
      ∀ᵐ y, ‖if σ ∈ Set.Ioo 0 T then H_t0 σ y else 0‖ ≤ B_Ht)
    (hHt_hol : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 T),
      HolderWith H_f (1 / 2 : ℝ≥0) (fun y ↦ if σ ∈ Set.Ioo 0 T then H_t0 σ y else 0))
    {U_t W : ℝ → ℝ → ℝ}
    (hduhamel : ∀ τ ∈ Set.Ioo 0 T, ∀ x : ℝ,
      U_t τ x = (TauCeti.heatKernel τ ⋆ u₀) x + TauCeti.heatDuhamelPotential H₀ τ x)
    (hU_td : ∀ τ ∈ Set.Ioo 0 T, ∀ x : ℝ, HasDerivAt (fun s ↦ U_t s x) (W τ x) τ)
    (hw₀_eq : ∀ y, w₀ y = deriv (deriv u₀) y + H₀ 0 y) :
    ∀ τ ∈ Set.Ioo 0 T, ∀ x : ℝ,
      W τ x = (TauCeti.heatKernel τ ⋆ w₀) x +
        TauCeti.heatDuhamelPotential (fun s y ↦ if s ∈ Set.Ioo 0 T then H_t0 s y else 0) τ x := by
  intro τ hτ x
  set H_t : ℝ → ℝ → ℝ := fun s y ↦ if s ∈ Set.Ioo 0 T then H_t0 s y else 0
  set Ψ : ℝ → ℝ := fun r ↦ (TauCeti.heatKernel r ⋆ w₀) x + TauCeti.heatDuhamelPotential H_t r x
  have hH₀0_c : Continuous (H₀ 0) := hH₀_cont.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨⟨le_rfl, hT.le⟩, trivial⟩)
  have hduh_cont : ContinuousOn (fun r ↦ TauCeti.heatDuhamelPotential H_t r x) (Set.Ioo 0 T) :=
    fun r hr ↦ (TauCeti.hasDerivAt_heatDuhamelPotential hHt_meas hHt_bd hHt_hol
      (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num) hr
      (continuousAt_ite_Ioo hHt₀_cont hr x)).continuousAt.continuousWithinAt
  have hint_u : ∀ {τ₁ τ₂ : ℝ}, 0 < τ₁ → τ₁ < τ₂ → τ₂ < T →
      U_t τ₂ x - U_t τ₁ x = ∫ r in τ₁..τ₂, Ψ r := by
    intro τ₁ τ₂ hτ₁ hτ₁₂ hτ₂
    have hheat_sub : (TauCeti.heatKernel τ₂ ⋆ u₀) x - (TauCeti.heatKernel τ₁ ⋆ u₀) x =
        ∫ r in τ₁..τ₂, (TauCeti.heatKernel r ⋆ deriv (deriv u₀)) x := by
      have hlap_eq : Laplacian.laplacian u₀ = deriv (deriv u₀) :=
        funext (laplacian_real_eq_deriv_deriv u₀)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ TauCeti.heatCauchyPotential u₀ s x)
        (f' := fun s ↦ TauCeti.heatCauchyPotential (Laplacian.laplacian u₀) s x)
        (a := τ₁) (b := τ₂) (fun s hs ↦ by
          rw [Set.uIcc_of_le hτ₁₂.le] at hs
          exact TauCeti.hasDerivAt_heatCauchyPotential hu₀_c2
            (fun y ↦ by rw [Real.norm_eq_abs]; exact hu₀_bd y)
            (fun y ↦ by rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]; exact hdu₀_bd y)
            (fun y ↦ (norm_fderiv_fderiv_real_le u₀ y).trans (hddu₀_bd y)) (hτ₁.trans_le hs.1) x)
        (((TauCeti.continuous_heatCauchyPotential (by rwa [hlap_eq])
          (fun y ↦ by rw [hlap_eq, Real.norm_eq_abs]; exact hddu₀_bd y)).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable τ₁ τ₂)
      rw [TauCeti.heatCauchyPotential_eq_convolution u₀ (hτ₁.trans hτ₁₂) x,
        TauCeti.heatCauchyPotential_eq_convolution u₀ hτ₁ x] at hftc
      rw [← hftc]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hτ₁₂.le] at hs
      rw [TauCeti.heatCauchyPotential_eq_convolution _ (hτ₁.trans_le hs.1) x, hlap_eq]
    have hint1 : IntervalIntegrable (fun r ↦ (TauCeti.heatKernel r ⋆ deriv (deriv u₀)) x)
        volume τ₁ τ₂ := (continuousOn_heatKernel_conv_time hτ₁ hddu₀_c hddu₀_bd
        x).intervalIntegrable_of_Icc hτ₁₂.le
    have hint2 : IntervalIntegrable
        (fun r ↦ (TauCeti.heatKernel r ⋆ H₀ 0) x + TauCeti.heatDuhamelPotential H_t r x)
        volume τ₁ τ₂ := ((continuousOn_heatKernel_conv_time hτ₁ hH₀0_c (hH₀_bd 0 ⟨le_rfl, hT.le⟩)
        x).add (hduh_cont.mono fun _ hr ↦ ⟨hτ₁.trans_le hr.1,
          hr.2.trans_lt hτ₂⟩)).intervalIntegrable_of_Icc hτ₁₂.le
    rw [hduhamel τ₂ ⟨hτ₁.trans hτ₁₂, hτ₂⟩ x, hduhamel τ₁ ⟨hτ₁, hτ₁₂.trans hτ₂⟩ x, add_sub_add_comm,
      hheat_sub, duhamel_sub_eq_integral_shift hτ₁ hτ₁₂ hτ₂ hH₀_cont hH₀_bd hHt₀_cont hHt₀_bd
        hH₀_deriv x, ← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hτ₁₂.le] at hr; dsimp only [Ψ]; rw [← add_assoc]
    have hrpos : 0 < r := hτ₁.trans_le hr.1
    congr 1
    rw [← TauCeti.heatCauchyPotential_eq_convolution _ hrpos x,
      ← TauCeti.heatCauchyPotential_eq_convolution _ hrpos x,
      ← TauCeti.heatCauchyPotential_eq_convolution _ hrpos x,
      ← TauCeti.heatCauchyPotential_add hddu₀_c (fun y ↦ by rw [Real.norm_eq_abs]; exact hddu₀_bd y)
        hH₀0_c (fun y ↦ by rw [Real.norm_eq_abs]; exact hH₀_bd 0 ⟨le_rfl, hT.le⟩ y)]
    congr 1; ext y; exact (hw₀_eq y).symm
  have hΨ_cont_open : ContinuousOn Ψ (Set.Ioo 0 T) := fun r hr ↦
    ((((TauCeti.continuous_heatCauchyPotential hw₀_c
        (fun y ↦ by rw [Real.norm_eq_abs]; exact hw₀_bd y)).comp
        (continuous_id.prodMk continuous_const)).continuousAt.congr
        (Filter.mem_of_superset (Ioi_mem_nhds hr.1) fun s hs ↦
          TauCeti.heatCauchyPotential_eq_convolution _ hs x)).add
      (hduh_cont.continuousAt (Ioo_mem_nhds hr.1 hr.2))).continuousWithinAt
  have hτ₁_pos : 0 < τ / 2 := half_pos hτ.1
  have hτ₁_lt : τ / 2 < τ := half_lt_self hτ.1
  have hd_int : HasDerivAt (fun s ↦ ∫ r in (τ / 2)..s, Ψ r) (Ψ τ) τ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hΨ_cont_open.mono fun _ (hr : _ ∈ Set.Icc (τ / 2) τ) ↦
        ⟨hτ₁_pos.trans_le hr.1, hr.2.trans_lt hτ.2⟩).intervalIntegrable_of_Icc hτ₁_lt.le)
      (hΨ_cont_open.stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
      (hΨ_cont_open.continuousAt (Ioo_mem_nhds hτ.1 hτ.2))
  have hev : (fun s ↦ U_t s x - U_t (τ / 2) x) =ᶠ[𝓝 τ] fun s ↦ ∫ r in (τ / 2)..s, Ψ r :=
    Filter.mem_of_superset (Ioo_mem_nhds hτ₁_lt hτ.2) fun s hs ↦ hint_u hτ₁_pos hs.1 hs.2
  exact (((hU_td τ hτ x).sub_const (U_t (τ / 2) x)).congr_of_eventuallyEq hev.symm).unique hd_int

/-- Joint space-time `C^2` regularity of a global mild viscous solution with `C^3_b` flux on
`(0, ∞) × ℝ`. -/
theorem isMildViscousSol_contDiffOn_two {g u₀ : ℝ → ℝ} {B₀ B₁ B₂ B₃ M : ℝ}
    (hg : ContDiff ℝ 3 g)
    (hg_bd : ∀ s, |g s| ≤ B₀ ∧ |deriv g s| ≤ B₁ ∧ |deriv (deriv g) s| ≤ B₂ ∧
      |deriv (deriv (deriv g)) s| ≤ B₃)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) :
    ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  obtain ⟨_, hu_reg, _⟩ := (isMildViscousSol_iff g u₀ u).mp hu
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg'2 : ContDiff ℝ 2 (deriv g) := (hg.of_le (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).deriv'
  have hg'1 : ContDiff ℝ 1 (deriv g) := hg'2.of_le (by norm_num)
  have hg''1 : ContDiff ℝ 1 (deriv (deriv g)) :=
    (hg'2.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans (hg_bd 0).2.1
  have hB₂ : 0 ≤ B₂ := (abs_nonneg _).trans (hg_bd 0).2.2.1
  have hB₃ : 0 ≤ B₃ := (abs_nonneg _).trans (hg_bd 0).2.2.2
  have hg'_lip := lip_of_contDiff_one hg'1 (fun z ↦ (hg_bd z).2.2.1)
  have hg''_lip := lip_of_contDiff_one hg''1 (fun z ↦ (hg_bd z).2.2.2)
  obtain ⟨hu_c2_all, hu_dd_strip, hu_pde⟩ := isMildViscousSol_classical_pde hg2
    (fun s ↦ ⟨(hg_bd s).1, (hg_bd s).2.1, (hg_bd s).2.2.1⟩) hu₀_meas hu₀_bd hu
  obtain ⟨hu_c3_all, hu_ddd_strip, hv_pde⟩ :=
    isMildViscousSol_deriv_pde hg hg_bd hu₀_meas hu₀_bd hu
  set U : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hU_open : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hcont_of_strip : ∀ {F : ℝ × ℝ → ℝ},
      (∀ a T : ℝ, 0 < a → a < T → ContinuousOn F (Set.Icc a T ×ˢ Set.univ)) →
      ContinuousOn F U := fun {F} hF ⟨t, x⟩ ⟨(ht : 0 < t), _⟩ ↦
    ((hF (t / 2) (t + 1) (by positivity) (by linarith)).continuousAt
      (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) Filter.univ_mem)).continuousWithinAt
  set v : ℝ × ℝ → ℝ := fun p ↦ deriv (u p.1) p.2
  set w : ℝ × ℝ → ℝ := fun p ↦ deriv (deriv (u p.1)) p.2 - deriv g (u p.1 p.2) * deriv (u p.1) p.2
  set vt : ℝ × ℝ → ℝ := fun p ↦ deriv (deriv (deriv (u p.1))) p.2 -
    (deriv (deriv g) (u p.1 p.2) * (deriv (u p.1) p.2) ^ 2 +
      deriv g (u p.1 p.2) * deriv (deriv (u p.1)) p.2)
  have hu_cont_U : ContinuousOn (Function.uncurry u) U := hcont_of_strip fun a T ha haT ↦
    (hu_reg T (ha.trans haT)).1.mono (Set.prod_mono_left fun s hs ↦ ⟨ha.trans_le hs.1, hs.2⟩)
  have hv_cont_U : ContinuousOn v U := hcont_of_strip fun a T ha haT ↦
    (isMildViscousSol_contDiff_one_and_duhamel hg1 (fun s ↦ ⟨(hg_bd s).1, (hg_bd s).2.1⟩)
      hu₀_meas hu₀_bd hu ha haT).2.1
  have hu_dd_cont_U : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) U :=
    hcont_of_strip fun a T ha haT ↦ (hu_dd_strip a T ha haT).1
  have hu_ddd_cont_U : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (u p.1))) p.2) U :=
    hcont_of_strip fun a T ha haT ↦ (hu_ddd_strip a T ha haT).1
  have hvt_cont_U : ContinuousOn vt U :=
    hu_ddd_cont_U.sub (((hg''1.continuous.comp_continuousOn hu_cont_U).mul (hv_cont_U.pow 2)).add
      ((hg'1.continuous.comp_continuousOn hu_cont_U).mul hu_dd_cont_U))
  have hw_cont_U : ContinuousOn w U :=
    hu_dd_cont_U.sub ((hg'1.continuous.comp_continuousOn hu_cont_U).mul hv_cont_U)
  have hv_c1 : ContDiffOn ℝ 1 v U := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num]
    exact contDiffOn_succ_of_partials hU_open (fun ⟨t, x⟩ ⟨ht, _⟩ ↦ hv_pde t ht x)
      (fun ⟨t, x⟩ ⟨ht, _⟩ ↦ (((hu_c2_all t ht).of_le
        (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'.differentiable one_ne_zero x).hasDerivAt)
      (contDiffOn_zero.mpr hvt_cont_U) (contDiffOn_zero.mpr hu_dd_cont_U)
  have hu_td : ∀ p ∈ U, HasDerivAt (fun s ↦ u s p.2) (w p) p.1 := fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
    have hd := hu_pde t ht x
    have hcomp : deriv (fun y ↦ g (u t y)) x = deriv g (u t x) * deriv (u t) x :=
      deriv_comp x (hg1.differentiable one_ne_zero _)
        ((hu_c2_all t ht).differentiable (by norm_num) x)
    rwa [hcomp] at hd
  have hw_xd : ∀ p ∈ U, HasDerivAt (fun y ↦ w (p.1, y)) (vt p) p.2 := fun ⟨t, x⟩ ⟨ht, _⟩ ↦ by
    have hu3 := hu_c3_all t ht
    have hdd_d : HasDerivAt (deriv (deriv (u t))) (deriv (deriv (deriv (u t))) x) x :=
      ((((hu3.of_le (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).deriv'.of_le
        (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv').differentiable one_ne_zero x).hasDerivAt
    have hg'_d : HasDerivAt (fun y ↦ deriv g (u t y))
        (deriv (deriv g) (u t x) * deriv (u t) x) x :=
      (hg'1.differentiable one_ne_zero (u t x)).hasDerivAt.comp x
        (hu3.differentiable (by norm_num) x).hasDerivAt
    have hdu_d := (((hu3.of_le (by norm_num : (2 + 1 : WithTop ℕ∞) ≤ 3)).deriv').differentiable
      (by norm_num) x).hasDerivAt
    convert hdd_d.fun_sub (hg'_d.fun_mul hdu_d) using 1; dsimp only [vt]; ring
  have hw_strip : ∀ a T : ℝ, 0 < a → a < T →
      ∃ wt : ℝ × ℝ → ℝ, ContinuousOn wt (Set.Icc a T ×ˢ Set.univ) ∧
        ∀ p ∈ Set.Icc a T ×ˢ Set.univ, HasDerivAt (fun s ↦ w (s, p.2)) (wt p) p.1 := by
    intro a T ha haT
    set a₀ : ℝ := a / 2; set T₁ : ℝ := T + 1
    have ha₀ : 0 < a₀ := by positivity
    have ha₀a : a₀ < a := by dsimp only [a₀]; linarith
    have ha₀T₁ : a₀ < T₁ := by dsimp only [a₀, T₁]; linarith
    have hTT₁ : T < T₁ := by dsimp only [T₁]; linarith
    obtain ⟨H_u, hH_u⟩ := isMildViscousSol_holderWith_half hg1.continuous (fun s ↦ (hg_bd s).1)
      hu₀_meas hu₀_bd hu ha₀ ha₀T₁
    obtain ⟨_, hcont_du, ⟨B_du, hbd_du⟩, ⟨H_du, hH_du⟩, hduhamel⟩ :=
      isMildViscousSol_contDiff_one_and_duhamel hg1 (fun s ↦ ⟨(hg_bd s).1, (hg_bd s).2.1⟩)
        hu₀_meas hu₀_bd hu ha₀ ha₀T₁
    obtain ⟨hcont_ddu, ⟨B_ddu, hbd_ddu⟩, ⟨H_ddu, hH_ddu⟩⟩ := hu_dd_strip a₀ T₁ ha₀ ha₀T₁
    obtain ⟨_, ⟨B_dddu, hbd_dddu⟩, ⟨H_dddu, hH_dddu⟩⟩ := hu_ddd_strip a₀ T₁ ha₀ ha₀T₁
    have hB_du : 0 ≤ B_du := (abs_nonneg _).trans (hbd_du a₀ ⟨le_rfl, ha₀T₁.le⟩ 0)
    have hB_ddu : 0 ≤ B_ddu := (abs_nonneg _).trans (hbd_ddu a₀ ⟨le_rfl, ha₀T₁.le⟩ 0)
    have hB_dddu : 0 ≤ B_dddu := (abs_nonneg _).trans (hbd_dddu a₀ ⟨le_rfl, ha₀T₁.le⟩ 0)
    obtain ⟨B_u, hB_u⟩ := (hu_reg a₀ ha₀).2
    have hshift_maps : Set.MapsTo (fun p : ℝ × ℝ ↦ (a₀ + p.1, p.2))
        (Set.Icc 0 (T₁ - a₀) ×ˢ Set.univ) (Set.Icc a₀ T₁ ×ˢ Set.univ) :=
      fun ⟨_, _⟩ ⟨hs, _⟩ ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩
    have hshift_U : Set.MapsTo (fun p : ℝ × ℝ ↦ (a₀ + p.1, p.2))
        (Set.Icc 0 (T₁ - a₀) ×ˢ Set.univ) U :=
      fun ⟨s, _⟩ ⟨hs, _⟩ ↦ ⟨show 0 < a₀ + s by linarith [hs.1], trivial⟩
    have hshift_cont : Continuous (fun p : ℝ × ℝ ↦ (a₀ + p.1, p.2)) :=
      (continuous_const.add continuous_fst).prodMk continuous_snd
    have hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc a₀ T₁ ×ˢ Set.univ) :=
      (hu_reg T₁ (ha₀.trans ha₀T₁)).1.mono (Set.prod_mono_left fun _ hs ↦ ⟨ha₀.trans_le hs.1, hs.2⟩)
    set B_w : ℝ := B_ddu + B₁ * B_du
    set B_vt : ℝ := B_dddu + (B₂ * B_du ^ 2 + B₁ * B_ddu)
    have hw_bd : ∀ t ∈ Set.Icc a₀ T₁, ∀ y, |w (t, y)| ≤ B_w := fun t ht y ↦
      (abs_sub _ _).trans (add_le_add (hbd_ddu t ht y) (by
        rw [abs_mul]; exact mul_le_mul (hg_bd _).2.1 (hbd_du t ht y) (abs_nonneg _) hB₁))
    have hvt_bd : ∀ t ∈ Set.Icc a₀ T₁, ∀ y, |vt (t, y)| ≤ B_vt := fun t ht y ↦
      (abs_sub _ _).trans (add_le_add (hbd_dddu t ht y) ((abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_pow]; exact mul_le_mul (hg_bd _).2.2.1
              (pow_le_pow_left₀ (abs_nonneg _) (hbd_du t ht y) 2) (by positivity) hB₂)
        (by rw [abs_mul]; exact mul_le_mul (hg_bd _).2.1 (hbd_ddu t ht y) (abs_nonneg _) hB₁))))
    set H₀ : ℝ → ℝ → ℝ := fun s y ↦ -(deriv g (u (a₀ + s) y) * deriv (u (a₀ + s)) y)
    set H_t0 : ℝ → ℝ → ℝ := fun s y ↦
      -(deriv (deriv g) (u (a₀ + s) y) * w (a₀ + s, y) * deriv (u (a₀ + s)) y +
        deriv g (u (a₀ + s) y) * vt (a₀ + s, y))
    set H_t : ℝ → ℝ → ℝ := fun s y ↦ if s ∈ Set.Ioo 0 (T₁ - a₀) then H_t0 s y else 0
    have hu_sh := hu_cont.comp hshift_cont.continuousOn hshift_maps
    have hH₀_cont : ContinuousOn (Function.uncurry H₀) (Set.Icc 0 (T₁ - a₀) ×ˢ Set.univ) :=
      ((hg'1.continuous.comp_continuousOn hu_sh).mul
        (hcont_du.comp hshift_cont.continuousOn hshift_maps)).neg
    have hH₀_bd : ∀ σ ∈ Set.Icc 0 (T₁ - a₀), ∀ y, |H₀ σ y| ≤ B₁ * B_du := fun σ hσ y ↦ by
      dsimp only [H₀]; rw [abs_neg, abs_mul]
      exact mul_le_mul (hg_bd _).2.1
        (hbd_du (a₀ + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y) (abs_nonneg _) hB₁
    have hHt₀_cont : ContinuousOn (Function.uncurry H_t0) (Set.Icc 0 (T₁ - a₀) ×ˢ Set.univ) :=
      ((((hg''1.continuous.comp_continuousOn hu_sh).mul
        (hw_cont_U.comp hshift_cont.continuousOn hshift_U)).mul
        (hcont_du.comp hshift_cont.continuousOn hshift_maps)).add
        ((hg'1.continuous.comp_continuousOn hu_sh).mul
          (hvt_cont_U.comp hshift_cont.continuousOn hshift_U))).neg
    set B_Ht : ℝ := B₂ * B_w * B_du + B₁ * B_vt
    have hHt₀_bd : ∀ σ ∈ Set.Icc 0 (T₁ - a₀), ∀ y, |H_t0 σ y| ≤ B_Ht := fun σ hσ y ↦ by
      have has_mem : a₀ + σ ∈ Set.Icc a₀ T₁ := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      dsimp only [H_t0]; rw [abs_neg]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul (hg_bd _).2.2.1
              (hw_bd (a₀ + σ) has_mem y) (abs_nonneg _) hB₂)
              (hbd_du (a₀ + σ) has_mem y) (abs_nonneg _) (by positivity))
        (by rw [abs_mul]; exact mul_le_mul (hg_bd _).2.1 (hvt_bd (a₀ + σ) has_mem y)
              (abs_nonneg _) hB₁))
    have hH₀_deriv : ∀ σ ∈ Set.Icc 0 (T₁ - a₀), ∀ y,
        HasDerivAt (fun s ↦ H₀ s y) (H_t0 σ y) σ := fun σ hσ y ↦ by
      have hpos : 0 < a₀ + σ := by linarith [hσ.1]
      have hd_u : HasDerivAt (fun s ↦ u (a₀ + s) y) (w (a₀ + σ, y)) σ :=
        (hu_td (a₀ + σ, y) ⟨hpos, trivial⟩).comp_const_add a₀ σ
      have hd_g' : HasDerivAt (fun s ↦ deriv g (u (a₀ + s) y))
          (deriv (deriv g) (u (a₀ + σ) y) * w (a₀ + σ, y)) σ := by
        simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
          (hg'1.differentiable one_ne_zero (u (a₀ + σ) y)).hasDerivAt.scomp σ hd_u
      exact (hd_g'.fun_mul ((hv_pde (a₀ + σ) hpos y).comp_const_add a₀ σ)).fun_neg
    have hHt_meas : StronglyMeasurable (Function.uncurry H_t) :=
      stronglyMeasurable_uncurry_ite_Ioo
        (hHt₀_cont.mono (Set.prod_mono_left Set.Ioo_subset_Icc_self))
    have hHt_bd : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)), ∀ᵐ y, ‖H_t σ y‖ ≤ B_Ht :=
      (ae_restrict_mem measurableSet_Ioo).mono fun σ hσ ↦ Eventually.of_forall fun y ↦ by
        rw [show H_t σ y = H_t0 σ y from ite_eq_left_iff.mpr fun h ↦ absurd hσ h, Real.norm_eq_abs]
        exact hHt₀_bd σ ⟨hσ.1.le, hσ.2.le⟩ y
    set H_w : ℝ≥0 := H_ddu + (B₁.toNNReal * H_du + B_du.toNNReal * (B₂.toNNReal * H_u))
    set H_v2 : ℝ≥0 := B_du.toNNReal * H_du + B_du.toNNReal * H_du
    set H_vt : ℝ≥0 := H_dddu +
      ((B₂.toNNReal * H_v2 + (B_du ^ 2).toNNReal * (B₃.toNNReal * H_u)) +
        (B₁.toNNReal * H_ddu + B_ddu.toNNReal * (B₂.toNNReal * H_u)))
    set H_Ht1 : ℝ≥0 := (B₂ * B_w).toNNReal * H_du +
      B_du.toNNReal * (B₂.toNNReal * H_w + B_w.toNNReal * (B₃.toNNReal * H_u))
    set H_Ht2 : ℝ≥0 := B₁.toNNReal * H_vt + B_vt.toNNReal * (B₂.toNNReal * H_u)
    have hHt_hol : ∀ᵐ σ ∂volume.restrict (Set.Ioo 0 (T₁ - a₀)),
        HolderWith (H_Ht1 + H_Ht2) (1 / 2 : ℝ≥0) (H_t σ) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun σ hσ ↦ by
        have has_mem : a₀ + σ ∈ Set.Icc a₀ T₁ := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        rw [show H_t σ = H_t0 σ from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hσ h]
        have hg'u_hol := holderWith_comp_lipschitz hB₂ hg'_lip (hH_u (a₀ + σ) has_mem)
        have hg''u_hol := holderWith_comp_lipschitz hB₃ hg''_lip (hH_u (a₀ + σ) has_mem)
        have hw_hol : HolderWith H_w (1 / 2 : ℝ≥0) (fun y ↦ w (a₀ + σ, y)) :=
          holderWith_sub (hH_ddu (a₀ + σ) has_mem)
            (holderWith_mul_of_bound hB₁ hB_du (fun _ ↦ (hg_bd _).2.1) (hbd_du (a₀ + σ) has_mem)
              hg'u_hol (hH_du (a₀ + σ) has_mem))
        have hv2_hol : HolderWith H_v2 (1 / 2 : ℝ≥0) (fun y ↦ (deriv (u (a₀ + σ)) y) ^ 2) := by
          simpa only [sq] using holderWith_mul_of_bound hB_du hB_du (hbd_du (a₀ + σ) has_mem)
            (hbd_du (a₀ + σ) has_mem) (hH_du (a₀ + σ) has_mem) (hH_du (a₀ + σ) has_mem)
        have hvt_hol : HolderWith H_vt (1 / 2 : ℝ≥0) (fun y ↦ vt (a₀ + σ, y)) :=
          holderWith_sub (hH_dddu (a₀ + σ) has_mem) (holderWith_add
            (holderWith_mul_of_bound hB₂ (by positivity) (fun _ ↦ (hg_bd _).2.2.1) (fun y ↦ by
                rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd_du (a₀ + σ) has_mem y) 2)
              hg''u_hol hv2_hol)
            (holderWith_mul_of_bound hB₁ hB_ddu (fun _ ↦ (hg_bd _).2.1) (hbd_ddu (a₀ + σ) has_mem)
              hg'u_hol (hH_ddu (a₀ + σ) has_mem)))
        exact holderWith_neg (holderWith_add
          (holderWith_mul_of_bound (by positivity : 0 ≤ B₂ * B_w) hB_du (fun y ↦ by
              rw [abs_mul]
              exact mul_le_mul (hg_bd _).2.2.1 (hw_bd (a₀ + σ) has_mem y) (abs_nonneg _) hB₂)
            (hbd_du (a₀ + σ) has_mem)
            (holderWith_mul_of_bound hB₂ (by positivity : 0 ≤ B_w) (fun _ ↦ (hg_bd _).2.2.1)
              (hw_bd (a₀ + σ) has_mem) hg''u_hol hw_hol) (hH_du (a₀ + σ) has_mem))
          (holderWith_mul_of_bound hB₁ (by positivity : 0 ≤ B_vt) (fun _ ↦ (hg_bd _).2.1)
            (hvt_bd (a₀ + σ) has_mem) hg'u_hol hvt_hol))
    have hwa₀_cont : Continuous (fun y ↦ w (a₀, y)) :=
      hw_cont_U.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ha₀, trivial⟩)
    have hwa₀_bd : ∀ y, |w (a₀, y)| ≤ B_w := hw_bd a₀ ⟨le_rfl, ha₀T₁.le⟩
    have hrep_w : ∀ τ ∈ Set.Ioo 0 (T₁ - a₀), ∀ x : ℝ,
        w (a₀ + τ, x) = (TauCeti.heatKernel τ ⋆ (fun y ↦ w (a₀, y))) x +
          TauCeti.heatDuhamelPotential H_t τ x :=
      heat_duhamel_timeDeriv_rep (sub_pos.mpr ha₀T₁) (hu_c2_all a₀ ha₀) (hB_u a₀ ⟨ha₀, le_rfl⟩)
        (hbd_du a₀ ⟨le_rfl, ha₀T₁.le⟩)
        (hcont_ddu.comp_continuous (continuous_const.prodMk continuous_id)
          (fun _ ↦ ⟨⟨le_rfl, ha₀T₁.le⟩, trivial⟩))
        (hbd_ddu a₀ ⟨le_rfl, ha₀T₁.le⟩) hwa₀_cont hwa₀_bd hH₀_cont hH₀_bd hHt₀_cont hHt₀_bd
        hH₀_deriv hHt_meas hHt_bd hHt_hol (U_t := fun τ x ↦ u (a₀ + τ) x)
        (W := fun τ x ↦ w (a₀ + τ, x)) hduhamel
        (fun τ hτ x ↦ (hu_td (a₀ + τ, x) ⟨show 0 < a₀ + τ by linarith [hτ.1],
          trivial⟩).comp_const_add a₀ τ)
        (fun y ↦ by simp only [H₀, add_zero, w]; ring)
    obtain ⟨_, hdd_split, hcont_dd_w, _⟩ :=
      heat_add_duhamel_contDiff_two_and_dd (V := fun t x ↦ w (t, x)) ha₀a hTT₁
        hwa₀_cont hwa₀_bd hHt_meas hHt_bd hHt_hol hrep_w
    refine ⟨fun p ↦ deriv (deriv (fun y ↦ w (p.1, y))) p.2 + H_t0 (p.1 - a₀) p.2,
      hcont_dd_w.add (hHt₀_cont.comp (f := fun p : ℝ × ℝ ↦ (p.1 - a₀, p.2))
        ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
        fun ⟨t, _⟩ ⟨ht, _⟩ ↦ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩),
      fun ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_⟩
    have ht_open : t ∈ Set.Ioo a₀ T₁ := ⟨ha₀a.trans_le ht.1, ht.2.trans_lt hTT₁⟩
    have hτ : t - a₀ ∈ Set.Ioo 0 (T₁ - a₀) := ⟨sub_pos.mpr ht_open.1, sub_lt_sub_right ht_open.2 a₀⟩
    have hd := heat_add_duhamel_hasDerivAt (V := fun s y ↦ w (s, y))
      (Eventually.of_forall hwa₀_bd) hHt_meas hHt_bd hHt_hol hrep_w ht_open
      (continuousAt_ite_Ioo hHt₀_cont hτ x) (hdd_split t ht x)
    rwa [show H_t (t - a₀) x = H_t0 (t - a₀) x from ite_eq_left_iff.mpr fun h ↦ absurd hτ h] at hd
  have hw_c1 : ContDiffOn ℝ 1 w U := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num]
    refine contDiffOn_succ_of_partials hU_open (fun ⟨t, x⟩ ⟨(ht0 : 0 < t), _⟩ ↦ ?_) hw_xd
      (contDiffOn_zero.mpr (hcont_of_strip fun a T ha haT ↦ by
        obtain ⟨wt, hwt_c, hwd⟩ := hw_strip a T ha haT
        exact hwt_c.congr fun p hp ↦ (hwd p hp).deriv))
      (contDiffOn_zero.mpr hvt_cont_U)
    obtain ⟨wt, _, hwd⟩ := hw_strip (t / 2) (t + 1) (by positivity) (by linarith)
    exact (hwd (t, x) ⟨⟨by linarith, by linarith⟩, trivial⟩).differentiableAt.hasDerivAt
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num]
  exact contDiffOn_succ_of_partials (F := Function.uncurry u) (F_t := w) (F_x := v) hU_open hu_td
    (fun ⟨t, x⟩ ⟨(ht0 : 0 < t), _⟩ ↦ ((hu_c2_all t ht0).differentiable (by norm_num) x).hasDerivAt)
    hw_c1 hv_c1

/-! ### Section 4: Classical viscous conservation law solution status -/

/-- Every global mild viscous solution with `C^3_b` flux and `L^∞` initial datum is a classical
unit-viscosity conservation law solution `IsViscousConservationSolutionOn g 1 u₀ u`. -/
theorem isViscousConservationSolutionOn_of_isMildViscousSol {g u₀ : ℝ → ℝ} {B₀ B₁ B₂ B₃ M : ℝ}
    (hg : ContDiff ℝ 3 g)
    (hg_bd : ∀ s, |g s| ≤ B₀ ∧ |deriv g s| ≤ B₁ ∧ |deriv (deriv g) s| ≤ B₂ ∧
      |deriv (deriv (deriv g)) s| ≤ B₃)
    (hu₀_meas : AEStronglyMeasurable u₀ volume) (hu₀_bd : ∀ᵐ x, |u₀ x| ≤ M)
    {u : ℝ → ℝ → ℝ} (hu : IsMildViscousSol g u₀ u) :
    IsViscousConservationSolutionOn g 1 u₀ u := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  obtain ⟨_, _, hu_pde⟩ := isMildViscousSol_classical_pde hg2
    (fun s ↦ ⟨(hg_bd s).1, (hg_bd s).2.1, (hg_bd s).2.2.1⟩) hu₀_meas hu₀_bd hu
  rw [isViscousConservationSolutionOn_iff]
  refine ⟨zero_lt_one, isMildViscousSol_contDiffOn_two hg hg_bd hu₀_meas hu₀_bd hu,
    EventuallyEq.of_eq ((isMildViscousSol_iff g u₀ u).mp hu).1,
    fun K hK ↦ isMildViscousSol_tendsto_zero (fun s ↦ (hg_bd s).1) hu₀_meas hu₀_bd hu hK,
    fun t ht x ↦ ?_⟩
  rw [one_smul, (hu_pde t ht x).deriv]; ring

end PaperLib.ConservationLaw

end
