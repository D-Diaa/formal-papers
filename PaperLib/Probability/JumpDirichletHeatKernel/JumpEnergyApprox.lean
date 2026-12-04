module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution

import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Approximation and Density in the Nonlocal Euclidean Jump Dirichlet Form

Develops the (under standard Lean axioms) approximation toolkit for the nonlocal Euclidean jump
Dirichlet space
`L²(ℝᵈ) ∩ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ`:

1. Translation-invariant radial jump energy `radialJumpEnergy` and uniform ellipticity equivalence
   with `nonlocalEuclideanDirichletForm`.
2. Translation continuity in `radialJumpEnergy` via `L²(ℝᵈ × ℝᵈ)` translation continuity.
3. Bounded Lipschitz multiplier invariance, truncation, radial cutoff, and smooth mollification
   convergence simultaneously in `L²(ℝᵈ)` and in the nonlocal Dirichlet seminorm.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped Convolution ENNReal InnerProductSpace NNReal Pointwise

namespace ProbabilityTheory

/-! ### 1. Translation-Invariant Radial Jump Energy and Ellipticity Equivalence -/

section RadialJumpEnergy

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Translation-invariant radial jump energy
$\mathcal{E}^0(u) = \iint_{\mathbb{R}^d \times \mathbb{R}^d} (u(x) - u(y))^2 j(\|x - y\|)\,dx\,dy$.
-/
noncomputable def radialJumpEnergy (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
      ∂(volume.prod volume)

lemma radialJumpEnergy_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    radialJumpEnergy β α ψ u =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
          ∂(volume.prod volume) := rfl

@[simp] lemma radialJumpEnergy_zero (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ) :
    radialJumpEnergy β α ψ (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  simp [radialJumpEnergy_def]

@[simp] lemma radialJumpEnergy_const (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ) (c : ℝ) :
    radialJumpEnergy β α ψ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = 0 := by
  simp [radialJumpEnergy_def]

lemma radialJumpEnergy_nonneg (hψ : HasTemperingProfile β ψ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ radialJumpEnergy β α ψ u := by
  rw [radialJumpEnergy_def]
  exact integral_nonneg fun q ↦
    mul_nonneg (sq_nonneg _) (stableLikeRadialProfile_nonneg d α hψ _)

lemma measurable_radialProfile_pair (hψ : HasTemperingProfile β ψ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
  (measurable_stableLikeRadialProfile d α hψ).comp
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable

/-- Membership in `nonlocalEuclideanDirichletDomain` on `Set.univ` is equivalent to integrability
of the translation-invariant radial jump energy integrand. -/
theorem integrable_radialJumpEnergy_iff (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Measurable u) :
    u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ↔
      Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)
        (volume.prod volume) := by
  obtain ⟨L₃, _, _, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  rw [mem_nonlocalEuclideanDirichletDomain_iff, univ_prod_univ, integrableOn_univ]
  have hmeas_r : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
    (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2).mul
      (measurable_radialProfile_pair hadm.hasTemperingProfile)
  have hmeas_J : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2).mul
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff)
  refine ⟨fun ⟨_, hJ⟩ ↦ ?_, fun hr ↦ ⟨hu, ?_⟩⟩
  · refine (hJ.const_mul L₃).mono' hmeas_r.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hbd := (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ q.1 q.2).1
    have hj_nn := stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖q.1 - q.2‖
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hj_nn)]
    have hL₃ : 0 < L₃ := hκ.L₃_pos
    have h1 : stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ≤
        L₃ * stableLikeJumpKernel β α ψ κ q.1 q.2 := by
      have hmul := mul_le_mul_of_nonneg_left hbd hL₃.le
      rwa [← mul_assoc, mul_inv_cancel₀ hL₃.ne', one_mul] at hmul
    calc (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
        ≤ (u q.1 - u q.2) ^ 2 * (L₃ * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = L₃ * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by ring
  · refine (hr.const_mul L₃).mono' hmeas_J.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hbd := (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ q.1 q.2).2
    have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff q.1 q.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ_nn)]
    calc (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ≤ (u q.1 - u q.2) ^ 2 * (L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
          mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
      _ = L₃ * ((u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) := by ring

/-- Two-sided uniform ellipticity comparison between `radialJumpEnergy` and
`nonlocalEuclideanDirichletForm` on `Set.univ`. -/
theorem radialJumpEnergy_dirichletForm_bounds {L₃ L₄ ρ : ℝ}
    (hψ : HasTemperingProfile β ψ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    L₃⁻¹ * radialJumpEnergy β α ψ u ≤ nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u ∧
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u ≤ L₃ * radialJumpEnergy β α ψ u := by
  have hint_J : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using hu.2
  have hmeas_r : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
    (((hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)).pow_const 2).mul
      (measurable_radialProfile_pair hψ)
  have hint_r : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) (volume.prod volume) := by
    refine (hint_J.const_mul L₃).mono' hmeas_r.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hbd := (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).1
    have hj_nn := stableLikeRadialProfile_nonneg d α hψ ‖q.1 - q.2‖
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hj_nn)]
    have h1 : stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ≤
        L₃ * stableLikeJumpKernel β α ψ κ q.1 q.2 := by
      have hmul := mul_le_mul_of_nonneg_left hbd hκ.L₃_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hκ.L₃_pos.ne', one_mul] at hmul
    calc (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
        ≤ (u q.1 - u q.2) ^ 2 * (L₃ * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = L₃ * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by ring
  have hE_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_def, integral_prod _ hint_J]
    simp only [Measure.restrict_univ, sq]
  rw [hE_eq, radialJumpEnergy_def, ← integral_const_mul, ← integral_const_mul]
  refine ⟨integral_mono (hint_r.const_mul L₃⁻¹) hint_J fun q ↦ ?_,
    integral_mono hint_J (hint_r.const_mul L₃) fun q ↦ ?_⟩
  · have hbd := (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).1
    calc L₃⁻¹ * ((u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)
        = (u q.1 - u q.2) ^ 2 * (L₃⁻¹ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) := by ring
      _ ≤ (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 :=
          mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
  · have hbd := (stableLikeJumpKernel_bounds hψ hκ q.1 q.2).2
    calc (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
        ≤ (u q.1 - u q.2) ^ 2 * (L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
          mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
      _ = L₃ * ((u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) := by ring

/-- Exact translation invariance of `radialJumpEnergy`. -/
theorem radialJumpEnergy_comp_add (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    radialJumpEnergy β α ψ (fun x ↦ u (x + h)) = radialJumpEnergy β α ψ u := by
  rw [radialJumpEnergy_def, radialJumpEnergy_def]
  have hmp : MeasurePreserving (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (q.1 + h, q.2 + h)) (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_add_right volume h).prod (measurePreserving_add_right volume h)
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u (q.1 + h) - u (q.2 + h)) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) =
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) ∘
        (fun q ↦ (q.1 + h, q.2 + h)) := by
    ext ⟨x, y⟩
    simp [add_sub_add_right_eq_sub]
  rw [heq]
  exact hmp.integral_comp' (f := MeasurableEquiv.addRight (h, h))
    (g := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)

/-- Translation preserves membership in `nonlocalEuclideanDirichletDomain` on `Set.univ`. -/
lemma mem_nonlocalEuclideanDirichletDomain_comp_add (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) (h : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ u (x + h)) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  have hm : Measurable (fun x ↦ u (x + h)) := hu.1.comp (measurable_id.add measurable_const)
  rw [integrable_radialJumpEnergy_iff hadm hm]
  have hint := (integrable_radialJumpEnergy_iff hadm hu.1).mp hu
  have hmp : MeasurePreserving (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (q.1 + h, q.2 + h)) (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_add_right volume h).prod (measurePreserving_add_right volume h)
  have hcomp := (hmp.integrable_comp_emb
    (MeasurableEquiv.addRight (h, h)).measurableEmbedding).mpr hint
  refine hcomp.congr (ae_of_all _ fun q ↦ ?_)
  simp [add_sub_add_right_eq_sub]

/-- Continuity of translation in `radialJumpEnergy`: `ℰ⁰(u(· + h) - u) → 0` as `h → 0`. -/
theorem tendsto_radialJumpEnergy_translate_sub (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ radialJumpEnergy β α ψ (fun x ↦ u (x + h) - u x))
      (nhds 0) (nhds 0) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := volume.prod volume
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ (u q.1 - u q.2) * Real.sqrt (stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)
  have hF_meas : Measurable F :=
    ((hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)).mul
      (Real.continuous_sqrt.measurable.comp
        (measurable_radialProfile_pair hadm.hasTemperingProfile))
  have hF_sq : ∀ q, F q ^ 2 =
      (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ := fun q ↦ by
    dsimp only [F]
    rw [mul_pow, Real.sq_sqrt (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)]
  have hF_memLp : MemLp F 2 μ := by
    rw [memLp_two_iff_integrable_sq hF_meas.aestronglyMeasurable]
    simpa only [hF_sq] using (integrable_radialJumpEnergy_iff hadm hu.1).mp hu
  have hlim_eLp : Tendsto (fun v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      eLpNorm (fun q ↦ F (q + v) - F q) 2 μ) (nhds 0) (nhds 0) :=
    hF_memLp.tendsto_eLpNorm_comp_add_sub (by norm_num) (by norm_num)
  have hdiag : Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ (h, h)) (nhds 0) (nhds (0, 0)) :=
    continuous_id.prodMk continuous_id |>.tendsto 0
  have hlim_sq : Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦
      (eLpNorm (fun q ↦ F (q + (h, h)) - F q) 2 μ).toReal ^ 2) (nhds 0) (nhds 0) := by
    have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hlim_eLp.comp hdiag)
    simpa using h1.pow 2
  refine hlim_sq.congr fun h ↦ ?_
  have hF_h : MemLp (fun q ↦ F (q + (h, h)) - F q) 2 μ :=
    (hF_memLp.comp_measurePreserving (measurePreserving_add_right μ (h, h))).sub hF_memLp
  have heq_pt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (F (q + (h, h)) - F q) ^ 2 =
        ((u (q.1 + h) - u q.1) - (u (q.2 + h) - u q.2)) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ := fun ⟨x, y⟩ ↦ by
    dsimp only [F]
    simp only [Prod.mk_add_mk, add_sub_add_right_eq_sub]
    rw [← sub_mul, mul_pow,
      Real.sq_sqrt (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)]
    ring
  rw [radialJumpEnergy_def]
  have hnorm_sq : (eLpNorm (fun q ↦ F (q + (h, h)) - F q) 2 μ).toReal ^ 2 =
      ∫ q, (F (q + (h, h)) - F q) ^ 2 ∂μ := by
    have h1 : ‖hF_h.toLp (fun q ↦ F (q + (h, h)) - F q)‖ ^ 2 =
        (eLpNorm (fun q ↦ F (q + (h, h)) - F q) 2 μ).toReal ^ 2 := by
      rw [Lp.norm_toLp]
    rw [← h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF_h.coeFn_toLp] with q hq
    simp [hq, sq]
  rw [hnorm_sq]
  exact integral_congr_ae (ae_of_all _ fun q ↦ heq_pt q)

end RadialJumpEnergy

/-! ### 2. Domain Algebra and Truncation Convergence -/

section AlgebraAndTruncation

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma mem_nonlocalEuclideanDirichletDomain_neg {D : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    (fun x ↦ -u x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  refine ⟨hu.1.neg, hu.2.congr (ae_of_all _ fun q ↦ ?_)⟩
  dsimp only
  ring

lemma mem_nonlocalEuclideanDirichletDomain_const_mul {D : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) (c : ℝ) :
    (fun x ↦ c * u x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  refine ⟨measurable_const.mul hu.1, (hu.2.const_mul (c ^ 2)).congr (ae_of_all _ fun q ↦ ?_)⟩
  dsimp only
  ring

lemma mem_nonlocalEuclideanDirichletDomain_add (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {D : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    (fun x ↦ u x + v x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  have hm : Measurable (fun x ↦ u x + v x) := hu.1.add hv.1
  have hpair : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((u q.1 + v q.1) - (u q.2 + v q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).pow_const 2).mul
      (measurable_uncurry_stableLikeJumpKernel hψ hκ)
  refine ⟨hm, ((hu.2.add hv.2).const_mul 2).mono' hpair.aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)⟩
  have hJ := stableLikeJumpKernel_nonneg hψ hκ q.1 q.2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
  have hsq : ((u q.1 + v q.1) - (u q.2 + v q.2)) ^ 2 ≤
      2 * ((u q.1 - u q.2) ^ 2 + (v q.1 - v q.2) ^ 2) := by
    nlinarith [sq_nonneg ((u q.1 - u q.2) - (v q.1 - v q.2))]
  calc ((u q.1 + v q.1) - (u q.2 + v q.2)) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
      ≤ 2 * ((u q.1 - u q.2) ^ 2 + (v q.1 - v q.2) ^ 2) *
          stableLikeJumpKernel β α ψ κ q.1 q.2 := mul_le_mul_of_nonneg_right hsq hJ
    _ = 2 * ((u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 +
          (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) := by ring

lemma mem_nonlocalEuclideanDirichletDomain_sub (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {D : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    (fun x ↦ u x - v x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  simpa [sub_eq_add_neg] using
    mem_nonlocalEuclideanDirichletDomain_add hψ hκ hu (mem_nonlocalEuclideanDirichletDomain_neg hv)

lemma radialJumpEnergy_add_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    radialJumpEnergy β α ψ (fun x ↦ u x + v x) ≤
      2 * radialJumpEnergy β α ψ u + 2 * radialJumpEnergy β α ψ v := by
  have hint_u := (integrable_radialJumpEnergy_iff hadm hu.1).mp hu
  have hint_v := (integrable_radialJumpEnergy_iff hadm hv.1).mp hv
  have huv := mem_nonlocalEuclideanDirichletDomain_add hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff hu hv
  have hint_uv := (integrable_radialJumpEnergy_iff hadm huv.1).mp huv
  rw [radialJumpEnergy_def, radialJumpEnergy_def, radialJumpEnergy_def,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (hint_u.const_mul 2)
      (hint_v.const_mul 2)]
  refine integral_mono hint_uv ((hint_u.const_mul 2).add (hint_v.const_mul 2)) fun q ↦ ?_
  have hj := stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖q.1 - q.2‖
  have hsq : ((u q.1 + v q.1) - (u q.2 + v q.2)) ^ 2 ≤
      2 * (u q.1 - u q.2) ^ 2 + 2 * (v q.1 - v q.2) ^ 2 := by
    nlinarith [sq_nonneg ((u q.1 - u q.2) - (v q.1 - v q.2))]
  calc ((u q.1 + v q.1) - (u q.2 + v q.2)) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
      ≤ (2 * (u q.1 - u q.2) ^ 2 + 2 * (v q.1 - v q.2) ^ 2) *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ := mul_le_mul_of_nonneg_right hsq hj
    _ = 2 * ((u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) +
          2 * ((v q.1 - v q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) := by ring

lemma radialJumpEnergy_sub_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    radialJumpEnergy β α ψ (fun x ↦ u x - v x) ≤
      2 * radialJumpEnergy β α ψ u + 2 * radialJumpEnergy β α ψ v := by
  have hneg := mem_nonlocalEuclideanDirichletDomain_neg hv
  have h1 := radialJumpEnergy_add_le hadm hu hneg
  have hEq : radialJumpEnergy β α ψ (fun x ↦ -v x) = radialJumpEnergy β α ψ v := by
    rw [radialJumpEnergy_def, radialJumpEnergy_def]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only; ring
  simpa [sub_eq_add_neg, hEq] using h1

lemma radialJumpEnergy_congr_ae {u v : EuclideanSpace ℝ (Fin d) → ℝ} (huv : u =ᵐ[volume] v) :
    radialJumpEnergy β α ψ u = radialJumpEnergy β α ψ v := by
  rw [radialJumpEnergy_def, radialJumpEnergy_def]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae huv,
    Measure.quasiMeasurePreserving_snd.ae huv] with q h1 h2
  rw [h1, h2]

lemma mem_nonlocalEuclideanDirichletDomain_congr_ae {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hv_meas : Measurable v) (huv : u =ᵐ[volume] v) :
    v ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  refine ⟨hv_meas, ?_⟩
  rw [univ_prod_univ, integrableOn_univ]
  have hu' : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using hu.2
  refine hu'.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae huv,
    Measure.quasiMeasurePreserving_snd.ae huv] with q h1 h2
  rw [h1, h2]

/-- Symmetric truncation `t ↦ max (-M) (min M t)`. -/
def truncFun (M t : ℝ) : ℝ := max (-M) (min M t)

lemma truncFun_def (M t : ℝ) : truncFun M t = max (-M) (min M t) := rfl

@[simp] lemma truncFun_zero_right {M : ℝ} (hM : 0 ≤ M) : truncFun M 0 = 0 := by
  rw [truncFun_def, min_eq_right hM, max_eq_right (neg_nonpos.mpr hM)]

lemma abs_truncFun_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |truncFun M t| ≤ M := by
  rw [truncFun_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma abs_truncFun_le_abs {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |truncFun M t| ≤ |t| := by
  rw [truncFun_def, abs_le]
  constructor
  · exact le_max_of_le_right (le_min (by linarith [abs_nonneg t]) (neg_abs_le t))
  · exact max_le (by linarith [abs_nonneg t]) (le_trans (min_le_right _ _) (le_abs_self t))

lemma truncFun_eq_self {M t : ℝ} (ht : |t| ≤ M) : truncFun M t = t := by
  rw [abs_le] at ht
  rw [truncFun_def, min_eq_right ht.2, max_eq_right ht.1]

private lemma truncFun_sub_bounds {M a b : ℝ} (hab : a ≤ b) :
    0 ≤ truncFun M b - truncFun M a ∧ truncFun M b - truncFun M a ≤ b - a := by
  refine ⟨sub_nonneg.mpr (max_le_max_left (-M) (min_le_min_left M hab)), ?_⟩
  rw [truncFun_def, truncFun_def]
  have hle : max (-M) (min M b) ≤ b - a + max (-M) (min M a) := by
    refine max_le (le_trans (le_max_left _ _) (by linarith)) ?_
    rcases le_total M a with hMa | haM
    · rw [min_eq_left hMa]
      exact le_trans (min_le_left M b) (le_trans (le_max_right (-M) M) (by linarith))
    · rw [min_eq_right haM]
      exact le_trans (min_le_right M b) (by linarith [le_max_right (-M) a])
  linarith

lemma isNormalContraction_truncFun {M : ℝ} (hM : 0 ≤ M) : IsNormalContraction (truncFun M) := by
  rw [isNormalContraction_iff_abs_sub_le]
  refine ⟨truncFun_zero_right hM, fun x y ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · obtain ⟨h0, h1⟩ := truncFun_sub_bounds (M := M) hxy
    rw [abs_sub_comm (truncFun M x), abs_sub_comm x, abs_of_nonneg h0,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h1
  · obtain ⟨h0, h1⟩ := truncFun_sub_bounds (M := M) hyx
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h1

lemma isNormalContraction_sub_truncFun {M : ℝ} (hM : 0 ≤ M) :
    IsNormalContraction (fun t ↦ t - truncFun M t) := by
  rw [isNormalContraction_iff_abs_sub_le]
  refine ⟨by simp [truncFun_zero_right hM], fun x y ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · obtain ⟨h0, h1⟩ := truncFun_sub_bounds (M := M) hxy
    have hd : (y - truncFun M y) - (x - truncFun M x) = (y - x) - (truncFun M y - truncFun M x) :=
      by ring
    rw [abs_sub_comm (x - truncFun M x), abs_sub_comm x, hd, abs_of_nonneg (by linarith),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith
  · obtain ⟨h0, h1⟩ := truncFun_sub_bounds (M := M) hyx
    have hd : (x - truncFun M x) - (y - truncFun M y) = (x - y) - (truncFun M x - truncFun M y) :=
      by ring
    rw [hd, abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith

/-- Truncations `truncFun n ∘ u` converge to `u` simultaneously in `L²(ℝᵈ)` and in
`radialJumpEnergy`. -/
theorem tendsto_truncFun_approx (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_Lp : MemLp u 2 volume)
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    Tendsto (fun n : ℕ ↦ ∫ x, (truncFun (n : ℝ) (u x) - u x) ^ 2) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ radialJumpEnergy β α ψ (fun x ↦ truncFun (n : ℝ) (u x) - u x))
        atTop (nhds 0) := by
  have htrunc_meas : ∀ n : ℕ, Measurable (fun x ↦ truncFun (n : ℝ) (u x) - u x) := fun n ↦
    ((measurable_const.max (measurable_const.min hu.1)).sub hu.1)
  constructor
  · have hlim : Tendsto (fun n : ℕ ↦ ∫ x, (truncFun (n : ℝ) (u x) - u x) ^ 2) atTop
        (nhds (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * u x ^ 2)
        (fun n ↦ ((htrunc_meas n).pow_const 2).aestronglyMeasurable)
        (hu_Lp.integrable_sq.const_mul 4) (fun n ↦ ae_of_all _ fun x ↦ ?_)
        (ae_of_all _ fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have habs : |truncFun (n : ℝ) (u x) - u x| ≤ 2 * |u x| := by
          linarith [abs_sub (truncFun (n : ℝ) (u x)) (u x),
            abs_truncFun_le_abs (Nat.cast_nonneg n) (u x)]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs, mul_pow, sq_abs] at hsq
        linarith
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil |u x|)] with n hn
        have hle : |u x| ≤ (n : ℝ) := (Nat.le_ceil |u x|).trans (Nat.cast_le.mpr hn)
        simp [truncFun_eq_self hle]
    simpa using hlim
  · have hint_r := (integrable_radialJumpEnergy_iff hadm hu.1).mp hu
    simp_rw [radialJumpEnergy_def]
    have hlim : Tendsto (fun n : ℕ ↦
        ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ((truncFun (n : ℝ) (u q.1) - u q.1) - (truncFun (n : ℝ) (u q.2) - u q.2)) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ∂(volume.prod volume))
        atTop (nhds (∫ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (0 : ℝ)
          ∂(volume.prod volume))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun q ↦ (u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)
        (fun n ↦ ((((htrunc_meas n).comp measurable_fst).sub
          ((htrunc_meas n).comp measurable_snd)).pow_const 2 |>.mul
          (measurable_radialProfile_pair hadm.hasTemperingProfile)).aestronglyMeasurable)
        hint_r (fun n ↦ ae_of_all _ fun q ↦ ?_) (ae_of_all _ fun q ↦ ?_)
      · have hj := stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖q.1 - q.2‖
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hj)]
        have hnc := ((isNormalContraction_iff_abs_sub_le _).mp
          (isNormalContraction_sub_truncFun (Nat.cast_nonneg n))).2 (u q.1) (u q.2)
        have hsq : ((truncFun (n : ℝ) (u q.1) - u q.1) - (truncFun (n : ℝ) (u q.2) - u q.2)) ^ 2 ≤
            (u q.1 - u q.2) ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hnc 2
          rw [sq_abs, sq_abs] at h1
          have hrew : ((u q.1 - truncFun (n : ℝ) (u q.1)) -
              (u q.2 - truncFun (n : ℝ) (u q.2))) ^ 2 =
              ((truncFun (n : ℝ) (u q.1) - u q.1) - (truncFun (n : ℝ) (u q.2) - u q.2)) ^ 2 := by
            ring
          simpa [hrew] using h1
        exact mul_le_mul_of_nonneg_right hsq hj
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (max (Nat.ceil |u q.1|) (Nat.ceil |u q.2|))] with n hn
        have h1 : |u q.1| ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
        have h2 : |u q.2| ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
        simp [truncFun_eq_self h1, truncFun_eq_self h2]
    simpa using hlim

end AlgebraAndTruncation

/-! ### 3. Bounded Lipschitz Multipliers and Radial Cutoff -/

section LipschitzMultiplierAndCutoff

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma integrable_min_sq_one_rpow (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      if z = 0 then (0 : ℝ) else min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)) volume := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))) measurable_const
      (((continuous_norm.pow 2).min continuous_const).measurable.mul
        (continuous_norm.measurable.pow_const _))
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ by
    dsimp only [g]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) _)
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  have hball_int : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) volume := by
    have hpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 - (d : ℝ) - α))
        (Metric.ball 0 2) volume :=
      TauCeti.integrableOn_norm_rpow_ball (by rw [hfinrank]; linarith [hadm.alpha_lt_two])
    refine hpow.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn z)]; dsimp only [g]; split_ifs with hz
    · exact Real.rpow_nonneg (norm_nonneg z) _
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      calc min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
          ≤ ‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hz_pos.le _)
        _ = ‖z‖ ^ (2 : ℝ) * ‖z‖ ^ (-(d : ℝ) - α) := by rw [Real.rpow_two]
        _ = ‖z‖ ^ (2 - (d : ℝ) - α) := by rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hcompl_int :
      IntegrableOn g (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      nontrivial_euclideanSpace_of_one_le hadm.one_le_dim
    have hpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := 1) zero_lt_one).mpr
        (by rw [hfinrank]; linarith [hadm.alpha_pos])
    refine hpow.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn z)]; dsimp only [g]; split_ifs
    · exact Real.rpow_nonneg (norm_nonneg z) _
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg (norm_nonneg z) _)).trans_eq (one_mul _)
  have hunion : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∪
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = Set.univ := by
    ext z; simp only [mem_union, Metric.mem_ball, mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, mem_univ, iff_true, not_le]
    rcases le_or_gt ‖z‖ 1 with h | h; exacts [Or.inl (by linarith), Or.inr h]
  rw [← integrableOn_univ, ← hunion]; exact hball_int.union hcompl_int

/-- Quantitative scaling bound for the radial jump-tail integral
`∫ min ((‖z‖ / R)^2) 1 * j(‖z‖) dz ≤ C * R ^ (-α)`. -/
theorem radialProfile_cutoff_tail_bound (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R →
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖) volume ∧
      ∫ z : EuclideanSpace ℝ (Fin d),
        min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖ ≤ C * R ^ (-α) := by
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
  have hg₁_int : Integrable g₁ volume := integrable_min_sq_one_rpow hadm
  have hg₁_nn : ∀ z, 0 ≤ g₁ z := fun z ↦ by
    dsimp only [g₁]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨∫ z, g₁ z, integral_nonneg hg₁_nn, fun {R} hR ↦ ?_⟩
  let gR : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else min ((‖z‖ / R) ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
  have hgR_meas : Measurable gR :=
    Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))) measurable_const
      ((((continuous_norm.div_const R).pow 2).min continuous_const).measurable.mul
        (continuous_norm.measurable.pow_const _))
  have hgR_nn : ∀ z, 0 ≤ gR z := fun z ↦ by
    dsimp only [gR]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) _)
  have hgR_int : Integrable gR volume := by
    refine (hg₁_int.const_mul (max (R⁻¹ ^ 2) 1)).mono' hgR_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hgR_nn z)]
    dsimp only [gR, g₁]
    split_ifs
    · simp
    · have hmin : min ((‖z‖ / R) ^ 2) 1 ≤ max (R⁻¹ ^ 2) 1 * min (‖z‖ ^ 2) 1 := by
        rcases le_total (‖z‖ ^ 2) 1 with hz | hz
        · rw [min_eq_left hz]
          calc min ((‖z‖ / R) ^ 2) 1 ≤ (‖z‖ / R) ^ 2 := min_le_left _ _
            _ = R⁻¹ ^ 2 * ‖z‖ ^ 2 := by rw [div_eq_mul_inv, mul_pow, mul_comm]
            _ ≤ max (R⁻¹ ^ 2) 1 * ‖z‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        · rw [min_eq_right hz, mul_one]
          exact le_trans (min_le_right _ _) (le_max_right _ _)
      calc min ((‖z‖ / R) ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
          ≤ max (R⁻¹ ^ 2) 1 * min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg (norm_nonneg _) _)
        _ = max (R⁻¹ ^ 2) 1 * (min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)) := by ring
  have hf_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖) :=
    (((continuous_norm.div_const R).pow 2).min continuous_const).measurable.mul
      ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
        continuous_norm.measurable)
  have hf_le : ∀ z, min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖ ≤ gR z :=
    fun z ↦ by
      dsimp only [gR]; split_ifs with hz
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left
          (stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile (norm_pos_iff.mpr hz))
          (le_min (sq_nonneg _) zero_le_one)
  have hf_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖) volume := by
    refine hgR_int.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg _) zero_le_one)
      (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _))]
    exact hf_le z
  refine ⟨hf_int, (integral_mono hf_int hgR_int hf_le).trans_eq ?_⟩
  have hcomp : ∫ w : EuclideanSpace ℝ (Fin d), gR (R • w) =
      (R ^ d)⁻¹ * ∫ z : EuclideanSpace ℝ (Fin d), gR z := by
    have h := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) gR R (hR := hR.le)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
    simpa [hfin] using h
  have hpt : ∀ w : EuclideanSpace ℝ (Fin d), gR (R • w) = R ^ (-(d : ℝ) - α) * g₁ w := fun w ↦ by
    dsimp only [gR, g₁]
    by_cases hw : w = 0
    · simp [hw]
    · have hRw : R • w ≠ 0 := smul_ne_zero hR.ne' hw
      simp only [hRw, hw, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg hR.le, mul_div_cancel_left₀ _ hR.ne',
        Real.mul_rpow hR.le (norm_nonneg w)]
      ring
  have hscaled : ∫ w : EuclideanSpace ℝ (Fin d), gR (R • w) =
      R ^ (-(d : ℝ) - α) * ∫ w, g₁ w := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hRd_ne : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
  have hEq : ∫ z, gR z = R ^ d * (R ^ (-(d : ℝ) - α) * ∫ w, g₁ w) := by
    calc ∫ z, gR z = R ^ d * ((R ^ d)⁻¹ * ∫ z, gR z) := by field_simp [hRd_ne]
      _ = R ^ d * ∫ w, gR (R • w) := by rw [hcomp]
      _ = R ^ d * (R ^ (-(d : ℝ) - α) * ∫ w, g₁ w) := by rw [hscaled]
  rw [hEq, ← mul_assoc, ← Real.rpow_natCast R d, ← Real.rpow_add hR]
  have hexp : (d : ℝ) + (-(d : ℝ) - α) = -α := by ring
  rw [hexp, mul_comm]

/-- Bounded Lipschitz functions multiply `L²(ℝᵈ) ∩ ℱ(ℝᵈ)` into itself. -/
theorem mem_nonlocalEuclideanDirichletDomain_mul_lip (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) {g u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_lip : LipschitzWith K g) (hg_bdd : ∀ x, |g x| ≤ M)
    (hu_Lp : MemLp u 2 volume)
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    MemLp (fun x ↦ g x * u x) 2 volume ∧
      (fun x ↦ g x * u x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  have hgu_meas : Measurable (fun x ↦ g x * u x) := hg_lip.continuous.measurable.mul hu.1
  have hgu_Lp : MemLp (fun x ↦ g x * u x) 2 volume := by
    refine (hu_Lp.const_mul M).mono hgu_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hg_bdd x) (abs_nonneg _)
  refine ⟨hgu_Lp, ?_⟩
  rw [integrable_radialJumpEnergy_iff hadm hgu_meas]
  have hint_u := (integrable_radialJumpEnergy_iff hadm hu.1).mp hu
  obtain ⟨C₀, _, htail⟩ := radialProfile_cutoff_tail_bound hadm
  obtain ⟨hker_int, _⟩ := htail one_pos
  let c₀ : ℝ := max ((K : ℝ) ^ 2) (4 * M ^ 2)
  have hc₀_nn : 0 ≤ c₀ := le_trans (sq_nonneg _) (le_max_left _ _)
  let k : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    c₀ * (min (‖z‖ ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖)
  have hk_int : Integrable k volume := by
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        min (‖z‖ ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖) volume := by
      simpa using hker_int
    exact h1.const_mul c₀
  have hk_nn : ∀ z, 0 ≤ k z := fun z ↦
    mul_nonneg hc₀_nn (mul_nonneg (le_min (sq_nonneg _) zero_le_one)
      (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _))
  have hk_meas : Measurable k :=
    measurable_const.mul ((((continuous_norm.pow 2).min continuous_const).measurable).mul
      ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
        continuous_norm.measurable))
  have hterm2_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u q.2 ^ 2 * k (q.1 - q.2)) (volume.prod volume) := by
    have hsm : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u q.2 ^ 2 * k (q.1 - q.2)) (volume.prod volume) :=
      (((hu.1.comp measurable_snd).pow_const 2).mul
        (hk_meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    rw [integrable_prod_iff' hsm]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · exact (hk_int.comp_sub_right y).const_mul (u y ^ 2)
    · have hinner : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x, ‖u y ^ 2 * k (x - y)‖) =
          fun y ↦ u y ^ 2 * ∫ z, k z := by
        ext y
        have hpt : (fun x ↦ ‖u y ^ 2 * k (x - y)‖) = fun x ↦ u y ^ 2 * k (x - y) :=
          funext fun x ↦ Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hk_nn _))
        rw [hpt, integral_const_mul, integral_sub_right_eq_self k y]
      rw [hinner]
      exact hu_Lp.integrable_sq.mul_const _
  have hdom := (hint_u.const_mul (2 * M ^ 2)).add (hterm2_int.const_mul 2)
  have hmeas_lhs : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (g q.1 * u q.1 - g q.2 * u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
    (((hgu_meas.comp measurable_fst).sub (hgu_meas.comp measurable_snd)).pow_const 2).mul
      (measurable_radialProfile_pair hadm.hasTemperingProfile)
  refine hdom.mono' hmeas_lhs.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  have hj := stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖q.1 - q.2‖
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hj)]
  have hsplit : (g q.1 * u q.1 - g q.2 * u q.2) ^ 2 ≤
      2 * M ^ 2 * (u q.1 - u q.2) ^ 2 + 2 * (g q.1 - g q.2) ^ 2 * u q.2 ^ 2 := by
    have h1 : g q.1 * u q.1 - g q.2 * u q.2 =
        g q.1 * (u q.1 - u q.2) + (g q.1 - g q.2) * u q.2 := by ring
    have h2 : (g q.1 * (u q.1 - u q.2) + (g q.1 - g q.2) * u q.2) ^ 2 ≤
        2 * (g q.1 ^ 2 * (u q.1 - u q.2) ^ 2) + 2 * ((g q.1 - g q.2) ^ 2 * u q.2 ^ 2) := by
      nlinarith [sq_nonneg (g q.1 * (u q.1 - u q.2) - (g q.1 - g q.2) * u q.2)]
    have hg_sq : g q.1 ^ 2 ≤ M ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hg_bdd q.1) 2
      rwa [sq_abs] at this
    rw [h1]
    nlinarith [sq_nonneg (u q.1 - u q.2)]
  have hg_diff : (g q.1 - g q.2) ^ 2 ≤ c₀ * min (‖q.1 - q.2‖ ^ 2) 1 := by
    have hlip : (g q.1 - g q.2) ^ 2 ≤ (K : ℝ) ^ 2 * ‖q.1 - q.2‖ ^ 2 := by
      have h0 : |g q.1 - g q.2| ≤ (K : ℝ) * ‖q.1 - q.2‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hg_lip.dist_le_mul q.1 q.2
      have h1 := pow_le_pow_left₀ (abs_nonneg _) h0 2
      rwa [sq_abs, mul_pow] at h1
    have hbdd : (g q.1 - g q.2) ^ 2 ≤ 4 * M ^ 2 := by
      have h0 : |g q.1 - g q.2| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hg_bdd q.1, hg_bdd q.2])
      have h1 := pow_le_pow_left₀ (abs_nonneg _) h0 2
      rw [sq_abs] at h1
      linarith
    rcases le_total (‖q.1 - q.2‖ ^ 2) 1 with hle | hge
    · rw [min_eq_left hle]
      exact hlip.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · rw [min_eq_right hge, mul_one]
      exact hbdd.trans (le_max_right _ _)
  have hterm : (g q.1 - g q.2) ^ 2 * u q.2 ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ≤
      u q.2 ^ 2 * k (q.1 - q.2) := by
    dsimp only [k]
    have hmul := mul_le_mul_of_nonneg_right hg_diff (mul_nonneg (sq_nonneg (u q.2)) hj)
    linarith
  have hmain := mul_le_mul_of_nonneg_right hsplit hj
  simp only [Pi.add_apply]
  linarith

/-- Smoothly clamped radial cutoff `χ_R(x) = max 0 (min 1 (2 - ‖x‖ / R))`, equal to `1` on
`closedBall 0 R` and `0` outside `ball 0 (2 * R)`. -/
noncomputable def energyRadialCutoff (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (min 1 (2 - ‖x‖ / R))

lemma energyRadialCutoff_def (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    energyRadialCutoff R x = max 0 (min 1 (2 - ‖x‖ / R)) := rfl

@[simp] lemma energyRadialCutoff_zero {R : ℝ} :
    energyRadialCutoff R (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [energyRadialCutoff_def]

lemma energyRadialCutoff_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ energyRadialCutoff R x :=
  le_max_left _ _

lemma energyRadialCutoff_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    energyRadialCutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma energyRadialCutoff_eq_one {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    energyRadialCutoff R x = 1 := by
  have hdiv : ‖x‖ / R ≤ 1 := (div_le_one hR).mpr hx
  rw [energyRadialCutoff_def, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma energyRadialCutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 2 * R ≤ ‖x‖) : energyRadialCutoff R x = 0 := by
  have hdiv : 2 ≤ ‖x‖ / R := (le_div_iff₀ hR).mpr hx
  rw [energyRadialCutoff_def, min_eq_right (by linarith), max_eq_left (by linarith)]

lemma hasCompactSupport_energyRadialCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (energyRadialCutoff (d := d) R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) (2 * R))
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (energyRadialCutoff_eq_zero hR hgt.le)

lemma lipschitzWith_energyRadialCutoff {R : ℝ} (hR : 0 < R) :
    LipschitzWith R⁻¹.toNNReal (energyRadialCutoff (d := d) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hR.le)]
  have hmax0 : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rw [max_comm 0 a, max_comm 0 b]
    exact abs_max_sub_max_le_abs a b 0
  have hmin1 : ∀ a b : ℝ, |min (1 : ℝ) a - min 1 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right ha, min_eq_right hb]
  have h1 : |energyRadialCutoff R x - energyRadialCutoff R y| ≤
      |(2 - ‖x‖ / R) - (2 - ‖y‖ / R)| := by
    rw [energyRadialCutoff_def, energyRadialCutoff_def]
    exact (hmax0 _ _).trans (hmin1 _ _)
  have h2 : |(2 - ‖x‖ / R) - (2 - ‖y‖ / R)| = R⁻¹ * |‖y‖ - ‖x‖| := by
    rw [show (2 - ‖x‖ / R) - (2 - ‖y‖ / R) = R⁻¹ * (‖y‖ - ‖x‖) by field_simp [hR.ne']; ring,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le)]
  exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left
    (by simpa [norm_sub_rev] using abs_norm_sub_norm_le y x) (inv_nonneg.mpr hR.le)))

/-- Radial cutoff approximation: `energyRadialCutoff (n + 1) * u → u` simultaneously in
`L²(ℝᵈ)` and in `radialJumpEnergy`. -/
theorem tendsto_radialCutoff_approx (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_Lp : MemLp u 2 volume)
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    Tendsto (fun n : ℕ ↦ ∫ x, ((energyRadialCutoff ((n : ℝ) + 1) x - 1) * u x) ^ 2) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ radialJumpEnergy β α ψ
          (fun x ↦ (energyRadialCutoff ((n : ℝ) + 1) x - 1) * u x)) atTop (nhds 0) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  constructor
  · have hlim : Tendsto (fun n : ℕ ↦ ∫ x, ((energyRadialCutoff ((n : ℝ) + 1) x - 1) * u x) ^ 2)
        atTop (nhds (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ u x ^ 2)
        (fun n ↦ ((((lipschitzWith_energyRadialCutoff (hpos n)).continuous.measurable.sub
          measurable_const).mul hu.1).pow_const 2).aestronglyMeasurable)
        hu_Lp.integrable_sq (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h0 := energyRadialCutoff_nonneg ((n : ℝ) + 1) x
        have h1 := energyRadialCutoff_le_one ((n : ℝ) + 1) x
        have hsq : (energyRadialCutoff ((n : ℝ) + 1) x - 1) ^ 2 ≤ 1 := by nlinarith
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (one_mul _)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
        have hle : ‖x‖ ≤ (n : ℝ) + 1 :=
          (Nat.le_ceil ‖x‖).trans (le_trans (Nat.cast_le.mpr hn) (by linarith))
        simp [energyRadialCutoff_eq_one (hpos n) hle]
    simpa using hlim
  · obtain ⟨C, hC0, htail⟩ := radialProfile_cutoff_tail_bound hadm
    have hint_u := (integrable_radialJumpEnergy_iff hadm hu.1).mp hu
    have hterm1 : Tendsto (fun n : ℕ ↦
        ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          2 * (energyRadialCutoff ((n : ℝ) + 1) q.1 - 1) ^ 2 * (u q.1 - u q.2) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ∂(volume.prod volume))
        atTop (nhds 0) := by
      have hlim : Tendsto (fun n : ℕ ↦
          ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            2 * (energyRadialCutoff ((n : ℝ) + 1) q.1 - 1) ^ 2 * (u q.1 - u q.2) ^ 2 *
              stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ∂(volume.prod volume))
          atTop (nhds (∫ _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), (0 : ℝ)
            ∂(volume.prod volume))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun q ↦ 2 * ((u q.1 - u q.2) ^ 2 * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖))
          (fun n ↦ (((measurable_const.mul
            ((((lipschitzWith_energyRadialCutoff (hpos n)).continuous.measurable.comp
              measurable_fst).sub measurable_const).pow_const 2)).mul
            (((hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)).pow_const 2)).mul
            (measurable_radialProfile_pair hadm.hasTemperingProfile)).aestronglyMeasurable)
          (hint_u.const_mul 2) (fun n ↦ ae_of_all _ fun q ↦ ?_) (ae_of_all _ fun q ↦ ?_)
        · have hj := stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖q.1 - q.2‖
          rw [Real.norm_of_nonneg (by positivity)]
          have h0 := energyRadialCutoff_nonneg ((n : ℝ) + 1) q.1
          have h1 := energyRadialCutoff_le_one ((n : ℝ) + 1) q.1
          have hsq : (energyRadialCutoff ((n : ℝ) + 1) q.1 - 1) ^ 2 ≤ 1 := by nlinarith
          nlinarith [mul_nonneg (sq_nonneg (u q.1 - u q.2)) hj]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (Nat.ceil ‖q.1‖)] with n hn
          have hle : ‖q.1‖ ≤ (n : ℝ) + 1 :=
            (Nat.le_ceil ‖q.1‖).trans (le_trans (Nat.cast_le.mpr hn) (by linarith))
          simp [energyRadialCutoff_eq_one (hpos n) hle]
      simpa using hlim
    have hterm2 : Tendsto (fun n : ℕ ↦
        2 * (C * ((n : ℝ) + 1) ^ (-α)) * ∫ y, u y ^ 2) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hadm.alpha_pos).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ((hpow.const_mul C).const_mul 2).mul_const (∫ y, u y ^ 2)
    refine squeeze_zero (fun n ↦ radialJumpEnergy_nonneg hadm.hasTemperingProfile _) (fun n ↦ ?_)
      (by simpa using hterm1.add hterm2)
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := hpos n
    have hcut_mem : (fun x ↦ (energyRadialCutoff R x - 1) * u x) ∈
        nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
      have hg_bdd : ∀ x : EuclideanSpace ℝ (Fin d), |energyRadialCutoff R x - 1| ≤ 1 := fun x ↦ by
        have h0 := energyRadialCutoff_nonneg R x
        have h1 := energyRadialCutoff_le_one R x
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hg_lip : LipschitzWith R⁻¹.toNNReal
          (fun x : EuclideanSpace ℝ (Fin d) ↦ energyRadialCutoff R x - 1) := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        simpa [Real.dist_eq] using (lipschitzWith_energyRadialCutoff hR).dist_le_mul x y
      exact (mem_nonlocalEuclideanDirichletDomain_mul_lip hadm zero_le_one hg_lip hg_bdd hu_Lp hu).2
    have hlhs_int := (integrable_radialJumpEnergy_iff hadm hcut_mem.1).mp hcut_mem
    obtain ⟨hker_int, hker_le⟩ := htail hR
    let kR : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      min ((‖z‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖z‖
    have hkR_nn : ∀ z, 0 ≤ kR z := fun z ↦
      mul_nonneg (le_min (sq_nonneg _) zero_le_one)
        (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
    have hkR_meas : Measurable kR :=
      (((continuous_norm.div_const R).pow 2).min continuous_const).measurable.mul
        ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
          continuous_norm.measurable)
    have h2_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (u q.2 ^ 2 * kR (q.1 - q.2))) (volume.prod volume) := by
      have hbase : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          u q.2 ^ 2 * kR (q.1 - q.2)) (volume.prod volume) := by
        have hsm : AEStronglyMeasurable
            (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              u q.2 ^ 2 * kR (q.1 - q.2)) (volume.prod volume) :=
          (((hu.1.comp measurable_snd).pow_const 2).mul
            (hkR_meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
        rw [integrable_prod_iff' hsm]
        refine ⟨ae_of_all _ fun y ↦ (hker_int.comp_sub_right y).const_mul (u y ^ 2), ?_⟩
        have hinner : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x, ‖u y ^ 2 * kR (x - y)‖) =
            fun y ↦ u y ^ 2 * ∫ z, kR z := by
          ext y
          have hpt : (fun x ↦ ‖u y ^ 2 * kR (x - y)‖) = fun x ↦ u y ^ 2 * kR (x - y) :=
            funext fun x ↦ Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hkR_nn _))
          rw [hpt, integral_const_mul, integral_sub_right_eq_self kR y]
        rw [hinner]
        exact hu_Lp.integrable_sq.mul_const _
      exact hbase.const_mul 2
    have h1_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * (energyRadialCutoff R q.1 - 1) ^ 2 * (u q.1 - u q.2) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) (volume.prod volume) := by
      have hm1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          2 * (energyRadialCutoff R q.1 - 1) ^ 2 * (u q.1 - u q.2) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
        ((measurable_const.mul ((((lipschitzWith_energyRadialCutoff hR).continuous.measurable.comp
            measurable_fst).sub measurable_const).pow_const 2)).mul
          (((hu.1.comp measurable_fst).sub (hu.1.comp measurable_snd)).pow_const 2)).mul
          (measurable_radialProfile_pair hadm.hasTemperingProfile)
      refine (hint_u.const_mul 2).mono' hm1.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      have hj := stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖q.1 - q.2‖
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : (energyRadialCutoff R q.1 - 1) ^ 2 ≤ 1 := by
        nlinarith [energyRadialCutoff_nonneg R q.1, energyRadialCutoff_le_one R q.1]
      nlinarith [mul_nonneg (sq_nonneg (u q.1 - u q.2)) hj]
    have h2_eq : ∫ q, 2 * (u q.2 ^ 2 * kR (q.1 - q.2)) ∂(volume.prod volume) =
        2 * (∫ z, kR z) * ∫ y, u y ^ 2 := by
      rw [integral_const_mul, integral_prod_symm _ (by simpa using h2_int.div_const 2)]
      have hinner : ∀ y, ∫ x, u y ^ 2 * kR (x - y) = u y ^ 2 * ∫ z, kR z := fun y ↦ by
        rw [integral_const_mul, integral_sub_right_eq_self kR y]
      simp_rw [hinner]
      rw [integral_mul_const]
      ring
    rw [radialJumpEnergy_def]
    calc ∫ q, ((energyRadialCutoff R q.1 - 1) * u q.1 -
            (energyRadialCutoff R q.2 - 1) * u q.2) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ∂(volume.prod volume)
        ≤ ∫ q, (2 * (energyRadialCutoff R q.1 - 1) ^ 2 * (u q.1 - u q.2) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ +
            2 * (u q.2 ^ 2 * kR (q.1 - q.2))) ∂(volume.prod volume) := by
          refine integral_mono hlhs_int (h1_int.add h2_int) fun q ↦ ?_
          have hj := stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖q.1 - q.2‖
          have hsplit : ((energyRadialCutoff R q.1 - 1) * u q.1 -
              (energyRadialCutoff R q.2 - 1) * u q.2) ^ 2 ≤
              2 * (energyRadialCutoff R q.1 - 1) ^ 2 * (u q.1 - u q.2) ^ 2 +
                2 * (energyRadialCutoff R q.1 - energyRadialCutoff R q.2) ^ 2 * u q.2 ^ 2 := by
            have h1 : (energyRadialCutoff R q.1 - 1) * u q.1 -
                (energyRadialCutoff R q.2 - 1) * u q.2 =
                (energyRadialCutoff R q.1 - 1) * (u q.1 - u q.2) +
                  (energyRadialCutoff R q.1 - energyRadialCutoff R q.2) * u q.2 := by ring
            rw [h1]
            nlinarith [sq_nonneg ((energyRadialCutoff R q.1 - 1) * (u q.1 - u q.2) -
              (energyRadialCutoff R q.1 - energyRadialCutoff R q.2) * u q.2)]
          have hdiff : (energyRadialCutoff R q.1 - energyRadialCutoff R q.2) ^ 2 ≤
              min ((‖q.1 - q.2‖ / R) ^ 2) 1 := by
            refine le_min ?_ ?_
            · have hlip : |energyRadialCutoff R q.1 - energyRadialCutoff R q.2| ≤
                  ‖q.1 - q.2‖ / R := by
                have h := (lipschitzWith_energyRadialCutoff hR).dist_le_mul q.1 q.2
                rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hR.le),
                  ← div_eq_inv_mul] at h
                exact h
              have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
              rwa [sq_abs] at hsq
            · have h0 := energyRadialCutoff_nonneg R q.1
              have h1 := energyRadialCutoff_le_one R q.1
              have h2 := energyRadialCutoff_nonneg R q.2
              have h3 := energyRadialCutoff_le_one R q.2
              nlinarith
          have h2le : 2 * (energyRadialCutoff R q.1 - energyRadialCutoff R q.2) ^ 2 * u q.2 ^ 2 *
              stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ≤ 2 * (u q.2 ^ 2 * kR (q.1 - q.2)) := by
            dsimp only [kR]
            nlinarith [mul_nonneg (sq_nonneg (u q.2)) hj]
          have hmain := mul_le_mul_of_nonneg_right hsplit hj
          linarith
      _ = (∫ q, 2 * (energyRadialCutoff R q.1 - 1) ^ 2 * (u q.1 - u q.2) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ∂(volume.prod volume)) +
          2 * (∫ z, kR z) * ∫ y, u y ^ 2 := by rw [integral_add h1_int h2_int, h2_eq]
      _ ≤ (∫ q, 2 * (energyRadialCutoff R q.1 - 1) ^ 2 * (u q.1 - u q.2) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ∂(volume.prod volume)) +
          2 * (C * R ^ (-α)) * ∫ y, u y ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hker_le zero_le_two)
          (integral_nonneg fun y ↦ sq_nonneg (u y)))

end LipschitzMultiplierAndCutoff

/-! ### 4. Mollification and Whole-Space `C_c^{Lip}(ℝᵈ)` Density -/

section MollificationAndDensity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma sq_integral_mul_le_integral_mul_sq {ρ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ0 : ∀ z, 0 ≤ ρ z) (hρ_int : Integrable ρ volume) (hρ_one : ∫ z, ρ z = 1)
    (hρf : Integrable (fun z ↦ ρ z * f z) volume)
    (hρf2 : Integrable (fun z ↦ ρ z * f z ^ 2) volume) :
    (∫ z, ρ z * f z) ^ 2 ≤ ∫ z, ρ z * f z ^ 2 := by
  set c := ∫ z, ρ z * f z
  have h0 : 0 ≤ ∫ z, ρ z * (f z - c) ^ 2 :=
    integral_nonneg fun z ↦ mul_nonneg (hρ0 z) (sq_nonneg _)
  have h12 : Integrable (fun z ↦ ρ z * f z ^ 2 - 2 * c * (ρ z * f z)) volume :=
    hρf2.sub (hρf.const_mul (2 * c))
  have hexp : (fun z ↦ ρ z * (f z - c) ^ 2) =
      fun z ↦ (ρ z * f z ^ 2 - 2 * c * (ρ z * f z)) + c ^ 2 * ρ z := by
    ext z; ring
  rw [hexp, integral_add h12 (hρ_int.const_mul (c ^ 2)),
    integral_sub hρf2 (hρf.const_mul (2 * c)), integral_const_mul, integral_const_mul, hρ_one] at h0
  nlinarith

private lemma mollify_diff_sq_le {M : ℝ}
    {ρ u : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_nn : ∀ z, 0 ≤ ρ z) (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ z, ρ z = 1) (hρ_meas : Measurable ρ) (hu_meas : Measurable u)
    (hu_bdd : ∀ x, |u x| ≤ M) (x y : EuclideanSpace ℝ (Fin d)) :
    let uρ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ∫ z, ρ z * u (w - z)
    ((uρ x - u x) - (uρ y - u y)) ^ 2 ≤
      ∫ z, ρ z * ((u (x - z) - u x) - (u (y - z) - u y)) ^ 2 ∧
    Integrable (fun z ↦ ρ z * ((u (x - z) - u x) - (u (y - z) - u y)) ^ 2) volume := by
  intro uρ
  have hρu_int : ∀ w, Integrable (fun z ↦ ρ z * u (w - z)) volume := fun w ↦ by
    refine (hρ_int.const_mul M).mono'
      (hρ_meas.mul (hu_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z)]
    calc ρ z * |u (w - z)| ≤ ρ z * M := mul_le_mul_of_nonneg_left (hu_bdd _) (hρ_nn z)
      _ = M * ρ z := mul_comm _ _
  have huρ_sub : ∀ w, uρ w - u w = ∫ z, ρ z * (u (w - z) - u w) := fun w ↦ by
    calc uρ w - u w
        = (∫ z, ρ z * u (w - z)) - ∫ z, ρ z * u w := by
          rw [integral_mul_const, hρ_one, one_mul]
      _ = ∫ z, (ρ z * u (w - z) - ρ z * u w) :=
          (integral_sub (hρu_int w) (hρ_int.mul_const (u w))).symm
      _ = ∫ z, ρ z * (u (w - z) - u w) :=
          integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (u (x - z) - u x) - (u (y - z) - u y)
  have hf_meas : Measurable f :=
    ((hu_meas.comp (measurable_const.sub measurable_id)).sub measurable_const).sub
      ((hu_meas.comp (measurable_const.sub measurable_id)).sub measurable_const)
  have hf_bdd : ∀ z, |f z| ≤ 4 * M := fun z ↦ by
    dsimp only [f]
    have h1 : |u (x - z) - u x| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hu_bdd (x - z), hu_bdd x])
    have h2 : |u (y - z) - u y| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hu_bdd (y - z), hu_bdd y])
    exact (abs_sub _ _).trans (by linarith)
  have hρf_int : Integrable (fun z ↦ ρ z * f z) volume := by
    refine (hρ_int.const_mul (4 * M)).mono' (hρ_meas.mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z)]
    calc ρ z * |f z| ≤ ρ z * (4 * M) := mul_le_mul_of_nonneg_left (hf_bdd z) (hρ_nn z)
      _ = 4 * M * ρ z := mul_comm _ _
  have hρf2_int : Integrable (fun z ↦ ρ z * f z ^ 2) volume := by
    refine (hρ_int.const_mul ((4 * M) ^ 2)).mono'
      (hρ_meas.mul (hf_meas.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z), abs_of_nonneg (sq_nonneg _)]
    have hsq : f z ^ 2 ≤ (4 * M) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hf_bdd z) 2
      rwa [sq_abs] at this
    calc ρ z * f z ^ 2 ≤ ρ z * (4 * M) ^ 2 := mul_le_mul_of_nonneg_left hsq (hρ_nn z)
      _ = (4 * M) ^ 2 * ρ z := mul_comm _ _
  have hsub_eq : (uρ x - u x) - (uρ y - u y) = ∫ z, ρ z * f z := by
    have hi1 : Integrable (fun z ↦ ρ z * (u (x - z) - u x)) volume :=
      ((hρu_int x).sub (hρ_int.mul_const (u x))).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)
    have hi2 : Integrable (fun z ↦ ρ z * (u (y - z) - u y)) volume :=
      ((hρu_int y).sub (hρ_int.mul_const (u y))).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [huρ_sub x, huρ_sub y, ← integral_sub hi1 hi2]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [f]; ring)
  exact ⟨hsub_eq ▸ sq_integral_mul_le_integral_mul_sq hρ_nn hρ_int hρ_one hρf_int hρf2_int,
    hρf2_int⟩

/-- Uniform radial jump-energy bound for mollification of a bounded compactly supported function
in `ℱ(ℝᵈ)`. -/
theorem radialJumpEnergy_mollify_sub_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {M ε : ℝ} (hε : 0 ≤ ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_bdd : ∀ x, |u x| ≤ M)
    (hu_supp : HasCompactSupport u)
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (hball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) φ.rOut,
      radialJumpEnergy β α ψ (fun x ↦ u (x - z) - u x) ≤ ε) :
    let uφ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
    HasCompactSupport uφ ∧ (∃ K : ℝ≥0, LipschitzWith K uφ) ∧
      radialJumpEnergy β α ψ (fun x ↦ uφ x - u x) ≤ ε := by
  intro uφ
  set ρ : EuclideanSpace ℝ (Fin d) → ℝ := φ.normed volume
  have hρ_nn : ∀ z, 0 ≤ ρ z := φ.nonneg_normed
  have hρ_int : Integrable ρ volume := φ.integrable_normed
  have hρ_one : ∫ z, ρ z = 1 := φ.integral_normed
  have hρ_meas : Measurable ρ := φ.continuous_normed.measurable
  have huφ_supp : HasCompactSupport uφ := by
    have hsub := φ.tsupport_normed_convolution_subset (μ := volume) (g := u)
    have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) φ.rOut + tsupport u) :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) φ.rOut).add hu_supp.isCompact
    exact HasCompactSupport.of_support_subset_isCompact hcomp (subset_closure.trans hsub)
  have hu_loc : LocallyIntegrable u volume := by
    have hu_int : Integrable u volume := by
      refine ((integrableOn_const (hs := hu_supp.isCompact.measure_lt_top.ne)
          (C := M)).integrable_indicator hu_supp.isCompact.measurableSet).mono'
          hu.1.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ tsupport u
      · simp [Set.indicator_of_mem hx, hu_bdd x]
      · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    exact hu_int.locallyIntegrable
  have huφ_lip : ∃ K : ℝ≥0, LipschitzWith K uφ := by
    have hρ_cs : HasCompactSupport ρ := φ.hasCompactSupport_normed
    have hρ_cd : ContDiff ℝ 1 ρ := φ.contDiff_normed
    exact ⟨_, hρ_cs.lipschitzWith_convolution_left hρ_cd hu_loc
      (fun y ↦ by rw [Real.norm_eq_abs]; exact hu_bdd y)⟩
  refine ⟨huφ_supp, huφ_lip, ?_⟩
  obtain ⟨Kφ, hKφ⟩ := huφ_lip
  have huφ_dom : uφ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ huφ_supp hKφ
  have hdiff_dom : (fun x ↦ uφ x - u x) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff huφ_dom hu
  have hdiff_int := (integrable_radialJumpEnergy_iff hadm hdiff_dom.1).mp hdiff_dom
  let G : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ := fun q z ↦
    ((u (q.1 - z) - u q.1) - (u (q.2 - z) - u q.2)) ^ 2 *
      stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
  have hG_nn : ∀ q z, 0 ≤ G q z := fun q z ↦
    mul_nonneg (sq_nonneg _) (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
  have hG_meas : Measurable (Function.uncurry G) := by
    have h1 : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ u (p.1.1 - p.2)) :=
      hu.1.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)
    have h2 : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ u (p.1.2 - p.2)) :=
      hu.1.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
    have h3 : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ u p.1.1) :=
      hu.1.comp (measurable_fst.comp measurable_fst)
    have h4 : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ u p.1.2) :=
      hu.1.comp (measurable_snd.comp measurable_fst)
    exact (((h1.sub h3).sub (h2.sub h4)).pow_const 2).mul
      ((measurable_radialProfile_pair hadm.hasTemperingProfile).comp measurable_fst)
  have huφ_eq : ∀ w, uφ w = ∫ z, ρ z * u (w - z) := fun w ↦ by
    simp only [uφ, ρ, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hpt_and_int : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ((uφ q.1 - u q.1) - (uφ q.2 - u q.2)) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ≤
        ∫ z, ρ z * G q z ∧ Integrable (fun z ↦ ρ z * G q z) volume := fun q ↦ by
    obtain ⟨hsq, hint⟩ := mollify_diff_sq_le hρ_nn hρ_int hρ_one hρ_meas hu.1 hu_bdd q.1 q.2
    have hj := stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖q.1 - q.2‖
    refine ⟨?_, (hint.mul_const (stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖)).congr
      (ae_of_all _ fun z ↦ by dsimp only [G]; ring)⟩
    rw [huφ_eq q.1, huφ_eq q.2]
    calc ((∫ z, ρ z * u (q.1 - z)) - u q.1 - ((∫ z, ρ z * u (q.2 - z)) - u q.2)) ^ 2 *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖
        ≤ (∫ z, ρ z * ((u (q.1 - z) - u q.1) - (u (q.2 - z) - u q.2)) ^ 2) *
            stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ :=
          mul_le_mul_of_nonneg_right hsq hj
      _ = ∫ z, ρ z * G q z := by
          rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [G]; ring)
  have hpt_le : ∀ q, ((uφ q.1 - u q.1) - (uφ q.2 - u q.2)) ^ 2 *
      stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ ≤ ∫ z, ρ z * G q z := fun q ↦ (hpt_and_int q).1
  have hρG_int : ∀ q, Integrable (fun z ↦ ρ z * G q z) volume := fun q ↦ (hpt_and_int q).2
  have hlint_le : ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (((uφ q.1 - u q.1) - (uφ q.2 - u q.2)) ^ 2 *
        stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) ∂(volume.prod volume) ≤
      ENNReal.ofReal ε := by
    have h1 : ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (((uφ q.1 - u q.1) - (uφ q.2 - u q.2)) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) ∂(volume.prod volume) ≤
        ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (ρ z * G q z) ∂volume
          ∂(volume.prod volume) := by
      refine lintegral_mono fun q ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hρG_int q)
        (ae_of_all _ fun z ↦ mul_nonneg (hρ_nn z) (hG_nn q z))]
      exact ENNReal.ofReal_le_ofReal (hpt_le q)
    have h2 : ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (ρ z * G q z) ∂volume
        ∂(volume.prod volume) =
        ∫⁻ z : EuclideanSpace ℝ (Fin d),
          ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (ρ z * G q z) ∂(volume.prod volume) ∂volume := by
      refine lintegral_lintegral_swap ?_
      exact (ENNReal.measurable_ofReal.comp
        ((hρ_meas.comp measurable_snd).mul hG_meas)).aemeasurable
    have h3 : ∫⁻ z : EuclideanSpace ℝ (Fin d),
        ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (ρ z * G q z) ∂(volume.prod volume) ∂volume ≤
        ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (ρ z) * ENNReal.ofReal ε ∂volume := by
      refine lintegral_mono fun z ↦ ?_
      have hfac : ∀ q, ENNReal.ofReal (ρ z * G q z) =
          ENNReal.ofReal (ρ z) * ENNReal.ofReal (G q z) := fun q ↦
        ENNReal.ofReal_mul (hρ_nn z)
      simp_rw [hfac]
      rw [lintegral_const_mul' (ENNReal.ofReal (ρ z)) (fun q ↦ ENNReal.ofReal (G q z))
        ENNReal.ofReal_ne_top]
      by_cases hz : ρ z = 0
      · simp [hz]
      · have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) φ.rOut := by
          rw [← φ.support_normed_eq (μ := volume)]
          exact Function.mem_support.mpr hz
        have htr : (fun x ↦ u (x - z) - u x) ∈
            nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
          have hadd := mem_nonlocalEuclideanDirichletDomain_comp_add hadm hu (-z)
          have hsub : (fun x ↦ u (x - z)) = fun x ↦ u (x + (-z)) := by ext x; rw [sub_eq_add_neg]
          rw [← hsub] at hadd
          exact mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff hadd hu
        have hGz_int := (integrable_radialJumpEnergy_iff hadm htr.1).mp htr
        rw [← ofReal_integral_eq_lintegral_ofReal hGz_int (ae_of_all _ fun q ↦ hG_nn q z)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hball z hz_ball)) _
    have h4 : ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (ρ z) * ENNReal.ofReal ε ∂volume =
        ENNReal.ofReal ε := by
      rw [lintegral_mul_const' (ENNReal.ofReal ε) (fun z ↦ ENNReal.ofReal (ρ z))
          ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn), hρ_one,
        ENNReal.ofReal_one, one_mul]
    exact h1.trans (h2.trans_le (h3.trans_eq h4))
  have hEq : ENNReal.ofReal (radialJumpEnergy β α ψ (fun x ↦ uφ x - u x)) =
      ∫⁻ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (((uφ q.1 - u q.1) - (uφ q.2 - u q.2)) ^ 2 *
          stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) ∂(volume.prod volume) := by
    rw [radialJumpEnergy_def, ofReal_integral_eq_lintegral_ofReal hdiff_int
      (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _)
        (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _))]
  have hofReal_le : ENNReal.ofReal (radialJumpEnergy β α ψ (fun x ↦ uφ x - u x)) ≤
      ENNReal.ofReal ε := hEq.trans_le hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff hε).mp hofReal_le

/-- Whole-space `C_c^{Lip}(ℝᵈ)` density in `L²(ℝᵈ) ∩ ℱ(ℝᵈ)`: every `u ∈ L²(ℝᵈ) ∩ ℱ(ℝᵈ)` can be
approximated arbitrarily closely simultaneously in `L²(ℝᵈ)` and in `nonlocalEuclideanDirichletForm`
by a compactly supported Lipschitz function. -/
theorem exists_ccLip_approx_ambient (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_Lp : MemLp u 2 volume)
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (K : ℝ≥0),
      HasCompactSupport v ∧ LipschitzWith K v ∧
        ∫ x, (v x - u x) ^ 2 < ε ∧
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ v x - u x) (fun x ↦ v x - u x) <
          ε := by
  obtain ⟨L₃, _, _, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  set δ : ℝ := ε / (16 * max L₃ 1)
  have hδ : 0 < δ := by positivity
  -- Step 1: Truncation `u₁ = truncFun n₁ ∘ u`
  obtain ⟨ht1_L2, ht1_E⟩ := tendsto_truncFun_approx hadm hu_Lp hu
  have h1_ev := (ht1_L2.eventually (gt_mem_nhds hδ)).and (ht1_E.eventually (gt_mem_nhds hδ))
  obtain ⟨n₁, hn₁_L2, hn₁_E⟩ := h1_ev.exists
  let u₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ truncFun (n₁ : ℝ) (u x)
  have hu₁_bdd : ∀ x, |u₁ x| ≤ (n₁ : ℝ) := fun x ↦ abs_truncFun_le (Nat.cast_nonneg n₁) (u x)
  have hu₁_dom : u₁ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
    mem_nonlocalEuclideanDirichletDomain_comp hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff (isNormalContraction_truncFun (Nat.cast_nonneg n₁)) hu
  have hu₁_Lp : MemLp u₁ 2 volume := by
    refine hu_Lp.mono hu₁_dom.1.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simpa only [Real.norm_eq_abs] using abs_truncFun_le_abs (Nat.cast_nonneg n₁) (u x)
  -- Step 2: Radial cutoff `u₂ = energyRadialCutoff (n₂ + 1) * u₁`
  obtain ⟨ht2_L2, ht2_E⟩ := tendsto_radialCutoff_approx hadm hu₁_Lp hu₁_dom
  have h2_ev := (ht2_L2.eventually (gt_mem_nhds hδ)).and (ht2_E.eventually (gt_mem_nhds hδ))
  obtain ⟨n₂, hn₂_L2, hn₂_E⟩ := h2_ev.exists
  have hR₂ : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
  let u₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ energyRadialCutoff ((n₂ : ℝ) + 1) x * u₁ x
  have hu₂_bdd : ∀ x, |u₂ x| ≤ (n₁ : ℝ) := fun x ↦ by
    dsimp only [u₂]
    rw [abs_mul, abs_of_nonneg (energyRadialCutoff_nonneg _ x)]
    calc energyRadialCutoff ((n₂ : ℝ) + 1) x * |u₁ x|
        ≤ 1 * (n₁ : ℝ) :=
          mul_le_mul (energyRadialCutoff_le_one _ x) (hu₁_bdd x) (abs_nonneg _) zero_le_one
      _ = (n₁ : ℝ) := one_mul _
  have hu₂_supp : HasCompactSupport u₂ :=
    (hasCompactSupport_energyRadialCutoff hR₂).mul_right
  have hu₂_pair := mem_nonlocalEuclideanDirichletDomain_mul_lip hadm zero_le_one
    (lipschitzWith_energyRadialCutoff hR₂)
    (fun x ↦ by
      rw [abs_of_nonneg (energyRadialCutoff_nonneg _ x)]
      exact energyRadialCutoff_le_one _ x) hu₁_Lp hu₁_dom
  have hu₂_Lp : MemLp u₂ 2 volume := hu₂_pair.1
  have hu₂_dom : u₂ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := hu₂_pair.2
  -- Step 3: Smooth mollification `v = (shrinking 1 n₃).normed volume ⋆ u₂`
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking one_pos
  have hφ_rOut : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (nhds 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hL2_moll : Tendsto (fun n : ℕ ↦
      ∫ x, (((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₂) x - u₂ x) ^ 2)
      atTop (nhds 0) := by
    have h0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) (by norm_num) hφ_rOut hu₂_Lp
    have h1 : Tendsto (fun n : ℕ ↦
        (eLpNorm ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₂ - u₂) 2
          volume).toReal ^ 2)
        atTop (nhds 0) := by
      simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0).pow 2
    refine h1.congr fun n ↦ ?_
    have hm_Lp : MemLp
        ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₂ - u₂) 2 volume := by
      have hconv_Lp : MemLp
          ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₂) 2 volume :=
        (TauCeti.normedBumpLp (F := ℝ) (p := 2) (by norm_num) (φ n) volume
          (hu₂_Lp.toLp u₂) |> Lp.memLp).ae_eq
          (TauCeti.normedBumpLp_ae_eq_convolution (by norm_num) (φ n) hu₂_Lp)
      exact hconv_Lp.sub hu₂_Lp
    have hnorm_sq : ‖hm_Lp.toLp _‖ ^ 2 =
        (eLpNorm ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₂ - u₂) 2
          volume).toReal ^ 2 := by
      rw [Lp.norm_toLp]
    rw [← hnorm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm_Lp.coeFn_toLp] with x hx
    simp [hx, sq]
  have htr_lim : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦
      radialJumpEnergy β α ψ (fun x ↦ u₂ (x - z) - u₂ x)) (nhds 0) (nhds 0) := by
    have h := (tendsto_radialJumpEnergy_translate_sub hadm hu₂_dom).comp
      (continuous_neg.tendsto (0 : EuclideanSpace ℝ (Fin d)) |>.mono_right (by simp))
    refine h.congr fun z ↦ ?_
    simp only [Function.comp_apply, sub_eq_add_neg]
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.tendsto_nhds_nhds.mp htr_lim (δ / 2) (half_pos hδ)
  have h3_ev := (hL2_moll.eventually (gt_mem_nhds hδ)).and (hφ_rOut.eventually (gt_mem_nhds hr_pos))
  obtain ⟨n₃, hn₃_L2, hn₃_r⟩ := h3_ev.exists
  have hball_u₂ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (φ n₃).rOut,
      radialJumpEnergy β α ψ (fun x ↦ u₂ (x - z) - u₂ x) ≤ δ / 2 := fun z hz ↦ by
    have hz_r : dist z 0 < r := (Metric.mem_ball.mp hz).trans hn₃_r
    have hdist := hr_ball hz_r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (radialJumpEnergy_nonneg hadm.hasTemperingProfile _)]
      at hdist
    exact hdist.le
  obtain ⟨hv_supp, ⟨K, hv_lip⟩, hv_E⟩ := radialJumpEnergy_mollify_sub_le hadm
    (half_pos hδ).le hu₂_bdd hu₂_supp hu₂_dom (φ n₃) hball_u₂
  let v : EuclideanSpace ℝ (Fin d) → ℝ :=
    (φ n₃).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₂
  refine ⟨v, K, hv_supp, hv_lip, ?_, ?_⟩
  · have hsub1_int : Integrable (fun x ↦ (u₁ x - u x) ^ 2) volume :=
      (hu₁_Lp.sub hu_Lp).integrable_sq
    have hsub2_int : Integrable (fun x ↦ (u₂ x - u₁ x) ^ 2) volume :=
      (hu₂_Lp.sub hu₁_Lp).integrable_sq
    have hv_Lp : MemLp v 2 volume := by
      have hsq : Integrable (fun x ↦ v x ^ 2) volume :=
        (hv_lip.continuous.pow 2).integrable_of_hasCompactSupport
          (hv_supp.comp_left (zero_pow two_ne_zero))
      exact (memLp_two_iff_integrable_sq hv_lip.continuous.aestronglyMeasurable).mpr hsq
    have hsub3_int : Integrable (fun x ↦ (v x - u₂ x) ^ 2) volume :=
      (hv_Lp.sub hu₂_Lp).integrable_sq
    have htot_int : Integrable (fun x ↦ (v x - u x) ^ 2) volume := (hv_Lp.sub hu_Lp).integrable_sq
    have h12_int : Integrable (fun x ↦
        4 * (v x - u₂ x) ^ 2 + 4 * (u₂ x - u₁ x) ^ 2) volume :=
      (hsub3_int.const_mul 4).add (hsub2_int.const_mul 4)
    have hsum_int : Integrable (fun x ↦
        (4 * (v x - u₂ x) ^ 2 + 4 * (u₂ x - u₁ x) ^ 2) + 4 * (u₁ x - u x) ^ 2) volume :=
      h12_int.add (hsub1_int.const_mul 4)
    have hle : ∫ x, (v x - u x) ^ 2 ≤
        4 * (∫ x, (v x - u₂ x) ^ 2) + 4 * (∫ x, (u₂ x - u₁ x) ^ 2) +
          4 * (∫ x, (u₁ x - u x) ^ 2) := by
      have hpt : ∀ x, (v x - u x) ^ 2 ≤
          (4 * (v x - u₂ x) ^ 2 + 4 * (u₂ x - u₁ x) ^ 2) + 4 * (u₁ x - u x) ^ 2 := fun x ↦ by
        have h1 : v x - u x = (v x - u₂ x) + (u₂ x - u₁ x) + (u₁ x - u x) := by ring
        rw [h1]
        nlinarith [sq_nonneg ((v x - u₂ x) - (u₂ x - u₁ x)),
          sq_nonneg ((v x - u₂ x) - (u₁ x - u x)),
          sq_nonneg ((u₂ x - u₁ x) - (u₁ x - u x))]
      calc ∫ x, (v x - u x) ^ 2
          ≤ ∫ x, ((4 * (v x - u₂ x) ^ 2 + 4 * (u₂ x - u₁ x) ^ 2) + 4 * (u₁ x - u x) ^ 2) :=
            integral_mono htot_int hsum_int hpt
        _ = (∫ x, (4 * (v x - u₂ x) ^ 2 + 4 * (u₂ x - u₁ x) ^ 2)) +
              ∫ x, 4 * (u₁ x - u x) ^ 2 := integral_add h12_int (hsub1_int.const_mul 4)
        _ = 4 * (∫ x, (v x - u₂ x) ^ 2) + 4 * (∫ x, (u₂ x - u₁ x) ^ 2) +
              4 * (∫ x, (u₁ x - u x) ^ 2) := by
            rw [integral_add (hsub3_int.const_mul 4) (hsub2_int.const_mul 4),
              integral_const_mul, integral_const_mul, integral_const_mul]
    have hn₂_eq : ∫ x, (u₂ x - u₁ x) ^ 2 =
        ∫ x, ((energyRadialCutoff ((n₂ : ℝ) + 1) x - 1) * u₁ x) ^ 2 := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [u₂]; ring
    have hδ_le : 12 * δ ≤ ε := by
      have hmax : (1 : ℝ) ≤ max L₃ 1 := le_max_right L₃ 1
      dsimp only [δ]
      have hpos_m : 0 < 16 * max L₃ 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hpos_m]
      nlinarith
    linarith [hn₁_L2, hn₂_L2, hn₃_L2, hn₂_eq]
  · have hv_dom :=
      mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hv_supp hv_lip
    have hvu_dom := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hv_dom hu
    have hE_le := (radialJumpEnergy_dirichletForm_bounds hadm.hasTemperingProfile hκ hvu_dom).2
    have hvu₂_dom := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hv_dom hu₂_dom
    have hu₂u₁_dom := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hu₂_dom hu₁_dom
    have hu₁u_dom := mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hu₁_dom hu
    have hstep1 : radialJumpEnergy β α ψ (fun x ↦ v x - u x) ≤
        2 * radialJumpEnergy β α ψ (fun x ↦ v x - u₂ x) +
          2 * radialJumpEnergy β α ψ (fun x ↦ u₂ x - u x) := by
      have heq : (fun x ↦ v x - u x) = fun x ↦ (v x - u₂ x) + (u₂ x - u x) := by ext x; ring
      rw [heq]
      exact radialJumpEnergy_add_le hadm hvu₂_dom
        (mem_nonlocalEuclideanDirichletDomain_sub hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff hu₂_dom hu)
    have hstep2 : radialJumpEnergy β α ψ (fun x ↦ u₂ x - u x) ≤
        2 * radialJumpEnergy β α ψ (fun x ↦ u₂ x - u₁ x) +
          2 * radialJumpEnergy β α ψ (fun x ↦ u₁ x - u x) := by
      have heq : (fun x ↦ u₂ x - u x) = fun x ↦ (u₂ x - u₁ x) + (u₁ x - u x) := by ext x; ring
      rw [heq]
      exact radialJumpEnergy_add_le hadm hu₂u₁_dom hu₁u_dom
    have hn₂_E_eq : radialJumpEnergy β α ψ (fun x ↦ u₂ x - u₁ x) =
        radialJumpEnergy β α ψ (fun x ↦ (energyRadialCutoff ((n₂ : ℝ) + 1) x - 1) * u₁ x) := by
      congr 1; ext x; dsimp only [u₂]; ring
    have hrad_lt : radialJumpEnergy β α ψ (fun x ↦ v x - u x) < 10 * δ := by
      linarith [hv_E, hn₂_E, hn₁_E, hn₂_E_eq]
    have hL₃_mul : L₃ * (10 * δ) ≤ ε := by
      have hmax : L₃ ≤ max L₃ 1 := le_max_left L₃ 1
      dsimp only [δ]
      have hpos_m : 0 < 16 * max L₃ 1 := by positivity
      rw [show L₃ * (10 * (ε / (16 * max L₃ 1))) = (10 * L₃ * ε) / (16 * max L₃ 1) by ring,
        div_le_iff₀ hpos_m]
      nlinarith
    calc nonlocalEuclideanDirichletForm β α ψ κ Set.univ (fun x ↦ v x - u x) (fun x ↦ v x - u x)
        ≤ L₃ * radialJumpEnergy β α ψ (fun x ↦ v x - u x) := hE_le
      _ < L₃ * (10 * δ) := mul_lt_mul_of_pos_left hrad_lt hL₃
      _ ≤ ε := hL₃_mul

end MollificationAndDensity

end ProbabilityTheory
