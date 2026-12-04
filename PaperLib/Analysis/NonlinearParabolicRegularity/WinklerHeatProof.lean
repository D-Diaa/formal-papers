/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HodgeHeatOp
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannGradOp
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannKernelOp

import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.NonlinearParabolicRegularity.HodgeHeatEstimates

/-!
# Assembly of Winkler–Cao Neumann Heat Dispersive Bounds

This module combines (under standard Lean axioms) the scalar Neumann heat, gradient-heat,
Hodge gradient-propagator, and divergence-heat estimates under a common positive spectral gap
`lam₁ := min S.gap H.gap > 0`, supplying the combined norm-bound and `t = 0` identity clauses for
homogeneous Neumann heat dispersive estimates, together with the `L^p → L^r` semigroup
composition laws for `neumannHeatOp` and `hodgeGradPropOp`.

## Main declarations

* `PaperLib.Analysis.NonlinearParabolicRegularity.exists_winklerCao_norm_bounds`: extracts
  `lam₁, k₁, k₂, k₃, k₄ > 0` such that `neumannHeatOp S`, `neumannGradHeatOp S`,
  `hodgeGradPropOp H`, and `neumannDivHeatOp S` satisfy all dispersive, gradient-smoothing,
  diagonal-decay, `t = 0` identity, and divergence-smoothing estimates with the common decay
  rate `lam₁`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.neumannHeatOp_comp_add`: semigroup composition
  law `neumannHeatOp S p r (t + s) = (neumannHeatOp S q r t).comp (neumannHeatOp S p q s)`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.hodgeGradPropOp_comp_add`: semigroup
  composition law
  `hodgeGradPropOp H p r (t + s) = (hodgeGradPropOp H q r t).comp (hodgeGradPropOp H p q s)`.

## References

* M. Winkler, *Aggregation vs. global diffusive behavior in the higher-dimensional Keller-Segel
  model*, J. Differential Equations 248 (2010), 2889–2905, DOI:10.1016/j.jde.2010.02.008.
* X. Cao, *Global bounded solutions of the higher-dimensional Keller-Segel system under smallness
  conditions in optimal spaces*, Discrete Contin. Dyn. Syst. 35 (2015), 1891–1904,
  DOI:10.3934/dcds.2015.35.1891.
* X. Cao, *Global classical solutions in chemotaxis(-Navier)-Stokes system with rotational flux
  term*, J. Differential Equations 261 (2016), 6883–6914, DOI:10.1016/j.jde.2016.09.007.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal ContDiff InnerProductSpace

namespace PaperLib.Analysis.NonlinearParabolicRegularity

open TauCeti.PDE

section WinklerCaoAssembly

private lemma le_mul_exp_neg_of_le {v A B lam₁ mu t : ℝ}
    (h : v ≤ A * Real.exp (-mu * t) * B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hlam : lam₁ ≤ mu) :
    v ≤ A * Real.exp (-lam₁ * t) * B := by
  have hexp : Real.exp (-mu * t) ≤ Real.exp (-lam₁ * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hA) hB)

/-- Combines the spectral gaps and `L^q → L^p` norm estimates of the scalar Neumann heat
semigroup, gradient-heat operator, Hodge gradient-propagator, and divergence-heat operator under
the common strictly positive decay rate `lam₁ := min S.gap H.gap`. -/
theorem exists_winklerCao_norm_bounds {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (S : NeumannEigenbasis hn Ω hΩ ρ) (H : HodgeEigenbasis hn Ω hΩ.isSmoothBoundedDomain ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient ρ x‖ = 1) :
    ∃ (lam₁ k₁ k₂ k₃ k₄ : ℝ),
      0 < lam₁ ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ 0 < k₄ ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
        ∀ w : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), w x = 0 →
            ‖neumannHeatOp S q p t w‖ ≤
              k₁ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
                Real.exp (-lam₁ * t) * ‖w‖) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        neumannHeatOp S p p 0 = ContinuousLinearMap.id ℝ _ ∧
        ∀ {t : ℝ}, 0 ≤ t →
          ∀ w : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), w x = 0 →
              ‖neumannHeatOp S p p t w‖ ≤ k₁ * Real.exp (-lam₁ * t) * ‖w‖) ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
        ∀ w : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ‖neumannGradHeatOp S q p t w‖ ≤
            k₂ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-lam₁ * t) * ‖w‖) ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], 2 ≤ q → q ≤ p → p < ⊤ →
        ∀ {t : ℝ}, 0 < t →
          ∀ V : Lp (EuclideanSpace ℝ (Fin n)) q
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
            ‖hodgeGradPropOp H q p t V‖ ≤
              k₃ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
                Real.exp (-lam₁ * t) * ‖V‖) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ⊤ →
        hodgeGradPropOp H p p 0 = ContinuousLinearMap.id ℝ _) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ⊤ → ∀ {t : ℝ}, 0 ≤ t →
        ∀ V : Lp (EuclideanSpace ℝ (Fin n)) p
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ‖hodgeGradPropOp H p p t V‖ ≤ k₃ * Real.exp (-lam₁ * t) * ‖V‖) ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], 1 < q → q ≤ p →
        ∀ {t : ℝ}, 0 < t →
          ∀ W : Lp (EuclideanSpace ℝ (Fin n)) q
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
            ‖neumannDivHeatOp S q p t W‖ ≤
              k₄ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
                Real.exp (-lam₁ * t) * ‖W‖) := by
  let lam₁ : ℝ := min S.gap H.gap
  have hlam₁_pos : 0 < lam₁ := lt_min S.gap_pos H.gap_pos
  have hlam_S : lam₁ ≤ S.gap := min_le_left _ _
  have hlam_H : lam₁ ≤ H.gap := min_le_right _ _
  obtain ⟨k₁, hk₁_pos, hheat_disp, hheat_self⟩ :=
    exists_norm_neumannHeatOp_meanZero_bounds S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨k₂, hk₂_pos, hgrad_disp⟩ :=
    exists_norm_neumannGradHeatOp_bounds S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  obtain ⟨k₃, hk₃_ge1, hprop_disp, hprop_self⟩ :=
    exists_norm_hodgeGradPropOp_bounds S H hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  have hk₃_pos : 0 < k₃ := lt_of_lt_of_le zero_lt_one hk₃_ge1
  obtain ⟨k₄, hk₄_pos, hdiv_disp⟩ :=
    exists_norm_neumannDivHeatOp_bounds S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  have hc1 : ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
      ∀ w : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), w x = 0 →
          ‖neumannHeatOp S q p t w‖ ≤
            k₁ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-lam₁ * t) * ‖w‖ := fun q p _ _ hqp _ ht w hw ↦
    le_mul_exp_neg_of_le (hheat_disp q p hqp ht w hw)
      (mul_nonneg hk₁_pos.le (add_nonneg zero_le_one (Real.rpow_nonneg ht.le _)))
      (norm_nonneg w) ht.le hlam_S
  have hc2 : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
      neumannHeatOp S p p 0 = ContinuousLinearMap.id ℝ _ ∧
      ∀ {t : ℝ}, 0 ≤ t →
        ∀ w : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), w x = 0 →
            ‖neumannHeatOp S p p t w‖ ≤ k₁ * Real.exp (-lam₁ * t) * ‖w‖ := fun p _ ↦
    ⟨neumannHeatOp_zero_self S p, fun {_} ht w hw ↦
      le_mul_exp_neg_of_le (hheat_self p ht w hw) hk₁_pos.le (norm_nonneg w) ht hlam_S⟩
  have hc3 : ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
      ∀ w : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        ‖neumannGradHeatOp S q p t w‖ ≤
          k₂ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
            Real.exp (-lam₁ * t) * ‖w‖ := fun q p _ _ hqp _ ht w ↦
    le_mul_exp_neg_of_le (hgrad_disp q p hqp ht w)
      (mul_nonneg hk₂_pos.le (add_nonneg zero_le_one (Real.rpow_nonneg ht.le _)))
      (norm_nonneg w) ht.le hlam_S
  have hc4 : ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], 2 ≤ q → q ≤ p → p < ⊤ →
      ∀ {t : ℝ}, 0 < t →
        ∀ V : Lp (EuclideanSpace ℝ (Fin n)) q
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ‖hodgeGradPropOp H q p t V‖ ≤
            k₃ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-lam₁ * t) * ‖V‖ := fun q p _ _ hq2 hqp hpt _ ht V ↦
    le_mul_exp_neg_of_le (hprop_disp q p hq2 hqp hpt ht V)
      (mul_nonneg hk₃_pos.le (add_nonneg zero_le_one (Real.rpow_nonneg ht.le _)))
      (norm_nonneg V) ht.le hlam_H
  have hc5a : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ⊤ →
      hodgeGradPropOp H p p 0 = ContinuousLinearMap.id ℝ _ :=
    fun p _ _ _ ↦ hodgeGradPropOp_zero_self H p
  have hc5b : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 ≤ p → p < ⊤ → ∀ {t : ℝ}, 0 ≤ t →
      ∀ V : Lp (EuclideanSpace ℝ (Fin n)) p
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        ‖hodgeGradPropOp H p p t V‖ ≤ k₃ * Real.exp (-lam₁ * t) * ‖V‖ :=
    fun p _ hp2 hpt _ ht V ↦
      le_mul_exp_neg_of_le (hprop_self p hp2 hpt ht V) hk₃_pos.le (norm_nonneg V) ht hlam_H
  have hc6 : ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], 1 < q → q ≤ p →
      ∀ {t : ℝ}, 0 < t →
        ∀ W : Lp (EuclideanSpace ℝ (Fin n)) q
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ‖neumannDivHeatOp S q p t W‖ ≤
            k₄ * (1 + t ^ (-1 / 2 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-lam₁ * t) * ‖W‖ := fun q p _ _ _ hqp _ ht W ↦
    le_mul_exp_neg_of_le (hdiv_disp q p hqp ht W)
      (mul_nonneg hk₄_pos.le (add_nonneg zero_le_one (Real.rpow_nonneg ht.le _)))
      (norm_nonneg W) ht.le hlam_S
  exact ⟨lam₁, k₁, k₂, k₃, k₄, hlam₁_pos, hk₁_pos, hk₂_pos, hk₃_pos, hk₄_pos,
    hc1, hc2, hc3, hc4, hc5a, hc5b, hc6⟩

end WinklerCaoAssembly

section SemigroupComposition

open scoped BigOperators

/-- Semigroup composition law for `neumannHeatOp`: for all exponents `1 ≤ p, q, r ≤ ∞` and
positive times `t, s > 0`, `neumannHeatOp S p r (t + s) = (neumannHeatOp S q r t).comp
(neumannHeatOp S p q s)`. -/
theorem neumannHeatOp_comp_add {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (S : NeumannEigenbasis hn Ω hΩ ρ)
    (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    neumannHeatOp S p r (t + s) =
      (neumannHeatOp S q r t).comp (neumannHeatOp S p q s) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hKprod : IsCompact (closure SΩ ×ˢ closure SΩ) :=
    hΩ.isBounded.isCompact_closure.prod hΩ.isBounded.isCompact_closure
  have hKt_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      neumannHeatKernel S t z.1 z.2) :=
    (contDiff_neumannHeatKernel_uncurry_space S ht).continuous
  have hKs_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      neumannHeatKernel S s z.1 z.2) :=
    (contDiff_neumannHeatKernel_uncurry_space S hs).continuous
  obtain ⟨Mt0, hMt0⟩ := hKprod.exists_bound_of_continuousOn hKt_cont.continuousOn
  obtain ⟨Ms0, hMs0⟩ := hKprod.exists_bound_of_continuousOn hKs_cont.continuousOn
  let Mt : ℝ := max 0 Mt0
  let Ms : ℝ := max 0 Ms0
  have hMt_nn : 0 ≤ Mt := le_max_left 0 Mt0
  have hMs_nn : 0 ≤ Ms := le_max_left 0 Ms0
  have hKt_bd : ∀ x ∈ closure SΩ, ∀ z ∈ closure SΩ, |neumannHeatKernel S t x z| ≤ Mt :=
    fun x hx z hz ↦ by
      simpa only [Real.norm_eq_abs] using (hMt0 (x, z) ⟨hx, hz⟩).trans (le_max_right 0 Mt0)
  have hKs_bd : ∀ z ∈ closure SΩ, ∀ y ∈ closure SΩ, |neumannHeatKernel S s z y| ≤ Ms :=
    fun z hz y hy ↦ by
      simpa only [Real.norm_eq_abs] using (hMs0 (z, y) ⟨hz, hy⟩).trans (le_max_right 0 Ms0)
  ext1 f
  rw [ContinuousLinearMap.comp_apply, Lp.ext_iff]
  have hf_int : Integrable (f : EuclideanSpace ℝ (Fin n) → ℝ) μ :=
    (Lp.memLp f).integrable Fact.out
  have hts : 0 < t + s := add_pos ht hs
  refine (neumannHeatOp_ae_eq_integral S p r hts f).trans ?_
  refine EventuallyEq.trans ?_
    (neumannHeatOp_ae_eq_integral S q r ht (neumannHeatOp S p q s f)).symm
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
  have hinner_ae : (fun z ↦ neumannHeatKernel S t x z * (neumannHeatOp S p q s f) z) =ᵐ[μ]
      fun z ↦ neumannHeatKernel S t x z *
        ∫ y in SΩ, neumannHeatKernel S s z y * f y := by
    filter_upwards [neumannHeatOp_ae_eq_integral S p q hs f] with z hz
    rw [hz]
  rw [integral_congr_ae hinner_ae]
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ neumannHeatKernel S t x p.1 * (neumannHeatKernel S s p.1 p.2 * f p.2)
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    (hKt_cont.comp (continuous_const.prodMk continuous_fst)).aestronglyMeasurable.mul
      (hKs_cont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).comp_snd (μ := μ)))
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (Mt * Ms) * ‖f p.2‖) (μ.prod μ) :=
    (integrable_const (Mt * Ms)).mul_prod hf_int.norm
  have hG_int : Integrable G (μ.prod μ) := by
    refine hdom.mono' hG_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Ω.isOpen.measurableSet),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Ω.isOpen.measurableSet)]
      with p hz hy
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    have h1 := hKt_bd x (subset_closure hxΩ) p.1 (subset_closure hz)
    have h2 := hKs_bd p.1 (subset_closure hz) p.2 (subset_closure hy)
    calc |neumannHeatKernel S t x p.1| * (|neumannHeatKernel S s p.1 p.2| * |f p.2|)
        ≤ Mt * (Ms * |f p.2|) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
            (by positivity) hMt_nn
      _ = (Mt * Ms) * |f p.2| := by ring
  have hlhs_swap : ∫ z, neumannHeatKernel S t x z *
        (∫ y, neumannHeatKernel S s z y * f y ∂μ) ∂μ =
      ∫ z, (∫ y, G (z, y) ∂μ) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [G]
    exact (integral_const_mul (neumannHeatKernel S t x z)
      (fun y ↦ neumannHeatKernel S s z y * f y)).symm
  have hrhs_swap : ∫ y, (∫ z, G (z, y) ∂μ) ∂μ =
      ∫ y, neumannHeatKernel S (t + s) x y * f y ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have heq : (fun z ↦ G (z, y)) =
        fun z ↦ (neumannHeatKernel S t x z * neumannHeatKernel S s z y) * f y :=
      funext fun z ↦ by dsimp only [G]; ring
    rw [heq, integral_mul_const, chapmanKolmogorov_neumannHeatKernel S ht hs x y]
  change ∫ y, neumannHeatKernel S (t + s) x y * f y ∂μ =
    ∫ z, neumannHeatKernel S t x z * (∫ y, neumannHeatKernel S s z y * f y ∂μ) ∂μ
  rw [hlhs_swap, integral_integral_swap hG_int, hrhs_swap]

private def hodgeProjWeight {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (H : HodgeEigenbasis hn Ω hΩ ρ)
    (t : ℝ) (j : H.idx) : ℝ := by
  classical
  exact if j ∈ H.kerSet then 0 else Real.exp (-(H.eigval j) * t)

private lemma abs_hodgeProjWeight_le {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (H : HodgeEigenbasis hn Ω hΩ ρ)
    (t : ℝ) (j : H.idx) :
    |hodgeProjWeight H t j| ≤ Real.exp (-(H.eigval j) * t) := by
  dsimp only [hodgeProjWeight]
  split_ifs
  · simpa only [abs_zero] using (Real.exp_pos _).le
  · rw [abs_of_pos (Real.exp_pos _)]

private lemma hodgeProjWeight_mul {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (H : HodgeEigenbasis hn Ω hΩ ρ)
    (t s : ℝ) (j : H.idx) :
    hodgeProjWeight H t j * hodgeProjWeight H s j = hodgeProjWeight H (t + s) j := by
  dsimp only [hodgeProjWeight]
  split_ifs
  · ring
  · rw [← Real.exp_add]; congr 1; ring

private lemma summable_hodgeProjHeatKernel_terms {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (H : HodgeEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin n)) :
    Summable (fun j : H.idx ↦
      hodgeProjWeight H t j • vecOuterOp (H.eigfun j x) (H.eigfun j y)) := by
  refine Summable.of_norm_bounded (summable_hodgeHeatKernel_terms H ht x y).norm fun j ↦ ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_hodgeProjWeight_le H t j) (norm_nonneg _)

private lemma hodgeProjHeatKernel_eq_tsum {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (H : HodgeEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin n)) :
    hodgeProjHeatKernel H t x y =
      ∑' j : H.idx, hodgeProjWeight H t j • vecOuterOp (H.eigfun j x) (H.eigfun j y) := by
  classical
  rw [hodgeProjHeatKernel_def, hodgeHeatKernel_def, hodgeHarmonicProjKernel_def]
  let f : H.idx → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun j ↦
    Real.exp (-(H.eigval j) * t) • vecOuterOp (H.eigfun j x) (H.eigfun j y)
  have hf_sum : Summable f := summable_hodgeHeatKernel_terms H ht x y
  have hf_ker : Summable (fun j : H.idx ↦ if j ∈ H.kerSet then f j else 0) :=
    summable_of_ne_finset_zero (s := H.kerSet) fun j hj ↦ by simp [hj]
  have hf_perp : Summable (fun j : H.idx ↦ hodgeProjWeight H t j •
      vecOuterOp (H.eigfun j x) (H.eigfun j y)) :=
    summable_hodgeProjHeatKernel_terms H ht x y
  have hsplit : (∑' j : H.idx, f j) =
      (∑' j : H.idx, hodgeProjWeight H t j • vecOuterOp (H.eigfun j x) (H.eigfun j y)) +
        ∑' j : H.idx, if j ∈ H.kerSet then f j else 0 := by
    rw [← hf_perp.tsum_add hf_ker]
    refine tsum_congr fun j ↦ ?_
    dsimp only [hodgeProjWeight, f]
    split_ifs <;> simp only [zero_smul, zero_add, add_zero]
  have hker_eq : (∑' j : H.idx, if j ∈ H.kerSet then f j else 0) =
      ∑ j ∈ H.kerSet, vecOuterOp (H.eigfun j x) (H.eigfun j y) := by
    rw [tsum_eq_sum (s := H.kerSet) (fun j hj ↦ by simp [hj])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [hj, ↓reduceIte, f, (H.mem_kerSet_iff j).mp hj, neg_zero, zero_mul, Real.exp_zero,
      one_smul]
  rw [hsplit, hker_eq, add_sub_cancel_right]

private lemma hodgeProjHeatKernel_apply_eq_tsum {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (H : HodgeEigenbasis hn Ω hΩ ρ)
    {t : ℝ} (ht : 0 < t) (x y v : EuclideanSpace ℝ (Fin n)) :
    hodgeProjHeatKernel H t x y v =
      ∑' j : H.idx, (hodgeProjWeight H t j * ⟪H.eigfun j y, v⟫_ℝ) • H.eigfun j x := by
  rw [hodgeProjHeatKernel_eq_tsum H ht x y]
  change (ContinuousLinearMap.apply ℝ _ v)
      (∑' j : H.idx, hodgeProjWeight H t j • vecOuterOp (H.eigfun j x) (H.eigfun j y)) = _
  rw [(ContinuousLinearMap.apply ℝ _ v).map_tsum (summable_hodgeProjHeatKernel_terms H ht x y)]
  refine tsum_congr fun j ↦ ?_
  simp only [ContinuousLinearMap.apply_apply, smul_apply, vecOuterOp_apply, smul_smul]

private lemma continuous_hodgeProjHeatKernel_left {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (H : HodgeEigenbasis hn Ω hΩ ρ)
    {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun z ↦ hodgeProjHeatKernel H s z y) := by
  have hfun : (fun z ↦ hodgeProjHeatKernel H s z y) =
      fun z ↦ ∑' j : H.idx, hodgeProjWeight H s j • vecOuterOp (H.eigfun j z) (H.eigfun j y) :=
    funext fun z ↦ hodgeProjHeatKernel_eq_tsum H hs z y
  rw [hfun]
  refine continuous_tsum (fun j ↦ ?_)
    ((H.summable_poly_exp (2 * H.polyBoundDeg 0) hs).mul_left ((H.polyBoundC 0) ^ 2))
    (fun j z ↦ ?_)
  · exact (continuous_vecOuterOp.comp
      ((H.eigfun_contDiff j).continuous.prodMk continuous_const)).const_smul
      (hodgeProjWeight H s j)
  · rw [norm_smul, Real.norm_eq_abs]
    have h1 := norm_hodgeEigfun_le H j z
    have h2 := norm_hodgeEigfun_le H j y
    have h0 : 0 ≤ H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0) := by
      have := H.polyBoundC_nonneg 0; have := H.eigval_nonneg j; positivity
    calc |hodgeProjWeight H s j| * ‖vecOuterOp (H.eigfun j z) (H.eigfun j y)‖
        ≤ Real.exp (-(H.eigval j) * s) * (‖H.eigfun j z‖ * ‖H.eigfun j y‖) :=
          mul_le_mul (abs_hodgeProjWeight_le H s j) (norm_vecOuterOp_le _ _)
            (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (-(H.eigval j) * s) *
            ((H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0)) *
              (H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) h0) (Real.exp_pos _).le
      _ = (H.polyBoundC 0) ^ 2 *
            ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * s)) := by
          rw [two_mul, pow_add]; ring

private lemma integral_eigfun_inner_hodgeProjHeatKernel {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (H : HodgeEigenbasis hn Ω hΩ ρ)
    {s : ℝ} (hs : 0 < s) (j : H.idx) (y v : EuclideanSpace ℝ (Fin n)) :
    ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪H.eigfun j z, hodgeProjHeatKernel H s z y v⟫_ℝ =
      hodgeProjWeight H s j * ⟪H.eigfun j y, v⟫_ℝ := by
  classical
  have hcount : Countable H.idx := countable_hodgeIdx H
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let Cj : ℝ := H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0)
  have hCj_nn : 0 ≤ Cj := by have := H.polyBoundC_nonneg 0; have := H.eigval_nonneg j; positivity
  let G : H.idx → EuclideanSpace ℝ (Fin n) → ℝ := fun k z ↦
    (hodgeProjWeight H s k * ⟪H.eigfun k y, v⟫_ℝ) * ⟪H.eigfun j z, H.eigfun k z⟫_ℝ
  have hG_int : ∀ k, Integrable (G k) μ := fun k ↦ by
    have hcont : Continuous (G k) :=
      continuous_const.mul ((H.eigfun_contDiff j).continuous.inner
        (H.eigfun_contDiff k).continuous)
    exact ((hcont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
      subset_closure)
  have hG_norm : ∀ k, ∫ z in SΩ, ‖G k z‖ ≤
      (volume.real SΩ * Cj * ‖v‖ * (H.polyBoundC 0) ^ 2) *
        ((1 + H.eigval k) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval k) * s)) := by
    intro k
    have hk_bd : ∀ z ∈ SΩ, ‖G k z‖ ≤
        Cj * ‖v‖ * (H.polyBoundC 0) ^ 2 *
          ((1 + H.eigval k) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval k) * s)) := by
      intro z _
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |⟪H.eigfun k y, v⟫_ℝ| ≤
          (H.polyBoundC 0 * (1 + H.eigval k) ^ (H.polyBoundDeg 0)) * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_hodgeEigfun_le H k y) (norm_nonneg v))
      have h2 : |⟪H.eigfun j z, H.eigfun k z⟫_ℝ| ≤
          Cj * (H.polyBoundC 0 * (1 + H.eigval k) ^ (H.polyBoundDeg 0)) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (norm_hodgeEigfun_le H j z) (norm_hodgeEigfun_le H k z)
            (norm_nonneg _) hCj_nn)
      have h0 : 0 ≤ H.polyBoundC 0 * (1 + H.eigval k) ^ (H.polyBoundDeg 0) := by
        have := H.polyBoundC_nonneg 0; have := H.eigval_nonneg k; positivity
      calc (|hodgeProjWeight H s k| * |⟪H.eigfun k y, v⟫_ℝ|) * |⟪H.eigfun j z, H.eigfun k z⟫_ℝ|
          ≤ (Real.exp (-(H.eigval k) * s) *
              ((H.polyBoundC 0 * (1 + H.eigval k) ^ (H.polyBoundDeg 0)) * ‖v‖)) *
              (Cj * (H.polyBoundC 0 * (1 + H.eigval k) ^ (H.polyBoundDeg 0))) := by
            refine mul_le_mul (mul_le_mul (abs_hodgeProjWeight_le H s k) h1 (abs_nonneg _)
              (Real.exp_pos _).le) h2 (abs_nonneg _) (by positivity)
        _ = Cj * ‖v‖ * (H.polyBoundC 0) ^ 2 *
              ((1 + H.eigval k) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval k) * s)) := by
            rw [two_mul, pow_add]; ring
    refine (setIntegral_mono_on (hG_int k).norm (integrable_const _)
      Ω.isOpen.measurableSet hk_bd).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact le_of_eq (by ring)
  have hG_sum : Summable (fun k : H.idx ↦ ∫ z in SΩ, ‖G k z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_norm
      ((H.summable_poly_exp (2 * H.polyBoundDeg 0) hs).mul_left _)
  have htsum := (hasSum_integral_of_summable_integral_norm hG_int hG_sum).tsum_eq
  have heval : ∀ z, ⟪H.eigfun j z, hodgeProjHeatKernel H s z y v⟫_ℝ = ∑' k : H.idx, G k z := by
    intro z
    rw [hodgeProjHeatKernel_apply_eq_tsum H hs z y v]
    have hsum_k : Summable (fun k : H.idx ↦
        (hodgeProjWeight H s k * ⟪H.eigfun k y, v⟫_ℝ) • H.eigfun k z) := by
      have h_app := (ContinuousLinearMap.apply ℝ _ v).summable
        (summable_hodgeProjHeatKernel_terms H hs z y)
      refine h_app.congr fun k ↦ ?_
      simp only [ContinuousLinearMap.apply_apply, smul_apply, vecOuterOp_apply, smul_smul]
    change (innerSL ℝ (H.eigfun j z))
        (∑' k : H.idx, (hodgeProjWeight H s k * ⟪H.eigfun k y, v⟫_ℝ) • H.eigfun k z) = _
    rw [(innerSL ℝ (H.eigfun j z)).map_tsum hsum_k]
    refine tsum_congr fun k ↦ ?_
    simp only [G, innerSL_apply_apply, real_inner_smul_right]
  simp_rw [heval]
  change ∫ z in SΩ, ∑' k : H.idx, G k z = _
  rw [← htsum]
  have hterm : ∀ k : H.idx, ∫ z in SΩ, G k z =
      if k = j then hodgeProjWeight H s j * ⟪H.eigfun j y, v⟫_ℝ else 0 := by
    intro k
    dsimp only [G]
    rw [integral_const_mul]
    by_cases hkj : k = j
    · subst hkj; dsimp only [SΩ]
      rw [H.eigfun_inner_self, mul_one]
      simp only [↓reduceIte]
    · dsimp only [SΩ]
      rw [H.eigfun_inner_ne (Ne.symm hkj), mul_zero]
      simp only [hkj, ↓reduceIte]
  change ∑' k : H.idx, ∫ z in SΩ, G k z = _
  simp_rw [hterm]
  exact tsum_ite_eq j _

private lemma integral_hodgeProjHeatKernel_comp {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (H : HodgeEigenbasis hn Ω hΩ ρ)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y v : EuclideanSpace ℝ (Fin n)) :
    ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        hodgeProjHeatKernel H t x z (hodgeProjHeatKernel H s z y v) =
      hodgeProjHeatKernel H (t + s) x y v := by
  classical
  have hcount : Countable H.idx := countable_hodgeIdx H
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hcont_s : Continuous (fun z ↦ hodgeProjHeatKernel H s z y v) :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.comp (continuous_hodgeProjHeatKernel_left H hs y)
  obtain ⟨Ms0, hMs0⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hcont_s.continuousOn
  let Ms : ℝ := max 0 Ms0
  have hMs_nn : 0 ≤ Ms := le_max_left 0 Ms0
  have hMs_bd : ∀ z ∈ SΩ, ‖hodgeProjHeatKernel H s z y v‖ ≤ Ms := fun z hz ↦
    (hMs0 z (subset_closure hz)).trans (le_max_right 0 Ms0)
  let F : H.idx → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun j z ↦
    (hodgeProjWeight H t j * ⟪H.eigfun j z, hodgeProjHeatKernel H s z y v⟫_ℝ) • H.eigfun j x
  have hF_int : ∀ j, Integrable (F j) μ := fun j ↦ by
    have hcont : Continuous (F j) :=
      ((continuous_const_mul (hodgeProjWeight H t j)).comp
        ((H.eigfun_contDiff j).continuous.inner hcont_s)).smul continuous_const
    exact ((hcont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
      subset_closure)
  have hF_norm : ∀ j, ∫ z in SΩ, ‖F j z‖ ≤
      (volume.real SΩ * Ms * (H.polyBoundC 0) ^ 2) *
        ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t)) := by
    intro j
    have hj_bd : ∀ z ∈ SΩ, ‖F j z‖ ≤
        Ms * (H.polyBoundC 0) ^ 2 *
          ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t)) := by
      intro z hz
      dsimp only [F]
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have h1 : |⟪H.eigfun j z, hodgeProjHeatKernel H s z y v⟫_ℝ| ≤
          (H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0)) * Ms :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (norm_hodgeEigfun_le H j z) (hMs_bd z hz) (norm_nonneg _) (by
            have := H.polyBoundC_nonneg 0; have := H.eigval_nonneg j; positivity))
      have h2 := norm_hodgeEigfun_le H j x
      have h0 : 0 ≤ H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0) := by
        have := H.polyBoundC_nonneg 0; have := H.eigval_nonneg j; positivity
      calc (|hodgeProjWeight H t j| * |⟪H.eigfun j z, hodgeProjHeatKernel H s z y v⟫_ℝ|) *
            ‖H.eigfun j x‖
          ≤ (Real.exp (-(H.eigval j) * t) *
              ((H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0)) * Ms)) *
              (H.polyBoundC 0 * (1 + H.eigval j) ^ (H.polyBoundDeg 0)) := by
            refine mul_le_mul (mul_le_mul (abs_hodgeProjWeight_le H t j) h1 (abs_nonneg _)
              (Real.exp_pos _).le) h2 (norm_nonneg _) (by positivity)
        _ = Ms * (H.polyBoundC 0) ^ 2 *
              ((1 + H.eigval j) ^ (2 * H.polyBoundDeg 0) * Real.exp (-(H.eigval j) * t)) := by
            rw [two_mul, pow_add]; ring
    refine (setIntegral_mono_on (hF_int j).norm (integrable_const _)
      Ω.isOpen.measurableSet hj_bd).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact le_of_eq (by ring)
  have hF_sum : Summable (fun j : H.idx ↦ ∫ z in SΩ, ‖F j z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
      ((H.summable_poly_exp (2 * H.polyBoundDeg 0) ht).mul_left _)
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have heval : ∀ z, hodgeProjHeatKernel H t x z (hodgeProjHeatKernel H s z y v) =
      ∑' j : H.idx, F j z := fun z ↦
    hodgeProjHeatKernel_apply_eq_tsum H ht x z (hodgeProjHeatKernel H s z y v)
  simp_rw [heval]
  change ∫ z in SΩ, ∑' j : H.idx, F j z = _
  rw [← htsum, hodgeProjHeatKernel_apply_eq_tsum H (add_pos ht hs) x y v]
  refine tsum_congr fun j ↦ ?_
  dsimp only [F]
  rw [integral_smul_const, integral_const_mul,
    integral_eigfun_inner_hodgeProjHeatKernel H hs j y v, ← mul_assoc, hodgeProjWeight_mul]

/-- Semigroup composition law for `hodgeGradPropOp`: for all exponents `1 ≤ p, q, r ≤ ∞` and
positive times `t, s > 0`, `hodgeGradPropOp H p r (t + s) = (hodgeGradPropOp H q r t).comp
(hodgeGradPropOp H p q s)`. -/
theorem hodgeGradPropOp_comp_add {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (H : HodgeEigenbasis hn Ω hΩ ρ)
    (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    hodgeGradPropOp H p r (t + s) =
      (hodgeGradPropOp H q r t).comp (hodgeGradPropOp H p q s) := by
  let SΩ : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set _)
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict SΩ
  have hfin : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hKprod : IsCompact (closure SΩ ×ˢ closure SΩ) :=
    hΩ.isCompact_closure.prod hΩ.isCompact_closure
  have hKt_cont := continuousOn_hodgeProjHeatKernel H ht
  have hKs_cont := continuousOn_hodgeProjHeatKernel H hs
  obtain ⟨Mt0, hMt0⟩ := hKprod.exists_bound_of_continuousOn hKt_cont
  obtain ⟨Ms0, hMs0⟩ := hKprod.exists_bound_of_continuousOn hKs_cont
  let Mt : ℝ := max 0 Mt0
  let Ms : ℝ := max 0 Ms0
  have hMt_nn : 0 ≤ Mt := le_max_left 0 Mt0
  have hMs_nn : 0 ≤ Ms := le_max_left 0 Ms0
  have hKt_bd : ∀ x ∈ closure SΩ, ∀ z ∈ closure SΩ, ‖hodgeProjHeatKernel H t x z‖ ≤ Mt :=
    fun x hx z hz ↦ (hMt0 (x, z) ⟨hx, hz⟩).trans (le_max_right 0 Mt0)
  have hKs_bd : ∀ z ∈ closure SΩ, ∀ y ∈ closure SΩ, ‖hodgeProjHeatKernel H s z y‖ ≤ Ms :=
    fun z hz y hy ↦ (hMs0 (z, y) ⟨hz, hy⟩).trans (le_max_right 0 Ms0)
  have hts : 0 < t + s := add_pos ht hs
  ext1 V
  rw [ContinuousLinearMap.comp_apply, hodgeGradPropOp_def, hodgeGradPropOp_def,
    hodgeGradPropOp_def, dite_eq_left hts, dite_eq_left ht, dite_eq_left hs, Lp.ext_iff]
  have hV_int : Integrable (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) μ :=
    (Lp.memLp V).integrable Fact.out
  refine (continuousKernelOpLp_ae_eq hΩ.isBounded p r (hodgeProjHeatKernel H (t + s))
    (continuousOn_hodgeProjHeatKernel H hts) V).trans ?_
  refine EventuallyEq.trans ?_
    (continuousKernelOpLp_ae_eq hΩ.isBounded q r (hodgeProjHeatKernel H t) hKt_cont
      (continuousKernelOpLp hΩ.isBounded p q (hodgeProjHeatKernel H s) hKs_cont V)).symm
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
  rw [continuousKernelEval_def, continuousKernelEval_def]
  have hinner_ae : (fun z ↦ hodgeProjHeatKernel H t x z
        ((continuousKernelOpLp hΩ.isBounded p q (hodgeProjHeatKernel H s) hKs_cont V) z)) =ᵐ[μ]
      fun z ↦ hodgeProjHeatKernel H t x z
        (∫ y in SΩ, hodgeProjHeatKernel H s z y (V y)) := by
    filter_upwards [continuousKernelOpLp_ae_eq hΩ.isBounded p q (hodgeProjHeatKernel H s)
        hKs_cont V]
      with z hz
    rw [hz, continuousKernelEval_def]
  rw [integral_congr_ae hinner_ae]
  have hcomm_ae : (fun z ↦ hodgeProjHeatKernel H t x z
        (∫ y in SΩ, hodgeProjHeatKernel H s z y (V y))) =ᵐ[μ]
      fun z ↦ ∫ y in SΩ, hodgeProjHeatKernel H t x z (hodgeProjHeatKernel H s z y (V y)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact ((hodgeProjHeatKernel H t x z).integral_comp_comm
      (integrable_continuousKernel_apply hΩ.isBounded hKs_cont V (subset_closure hz))).symm
  rw [integral_congr_ae hcomm_ae]
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ hodgeProjHeatKernel H t x p.1 (hodgeProjHeatKernel H s p.1 p.2 (V p.2))
  have hprod_eq : μ.prod μ = (volume.prod volume).restrict (SΩ ×ˢ SΩ) :=
    Measure.prod_restrict SΩ SΩ
  have hK1_meas : AEStronglyMeasurable (fun z ↦ hodgeProjHeatKernel H t x z) μ :=
    ((hKt_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun z hz ↦ ⟨subset_closure hxΩ, hz⟩).mono subset_closure).aestronglyMeasurable
      Ω.isOpen.measurableSet
  have hK2_meas : AEStronglyMeasurable (Function.uncurry (hodgeProjHeatKernel H s))
      (μ.prod μ) := by
    rw [hprod_eq]
    exact (hKs_cont.mono (Set.prod_mono subset_closure subset_closure)).aestronglyMeasurable
      (Ω.isOpen.measurableSet.prod Ω.isOpen.measurableSet)
  have hK2V_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        hodgeProjHeatKernel H s p.1 p.2 (V p.2)) (μ.prod μ) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n))).continuous.comp_aestronglyMeasurable
      (hK2_meas.prodMk ((Lp.aestronglyMeasurable V).comp_snd (μ := μ)))
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n))).continuous.comp_aestronglyMeasurable
      ((hK1_meas.comp_fst (ν := μ)).prodMk hK2V_meas)
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (Mt * Ms) * ‖V p.2‖) (μ.prod μ) :=
    (integrable_const (Mt * Ms)).mul_prod hV_int.norm
  have hG_int : Integrable G (μ.prod μ) := by
    refine hdom.mono' hG_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Ω.isOpen.measurableSet),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Ω.isOpen.measurableSet)]
      with p hz hy
    dsimp only [G]
    have h1 := hKt_bd x (subset_closure hxΩ) p.1 (subset_closure hz)
    have h2 := hKs_bd p.1 (subset_closure hz) p.2 (subset_closure hy)
    calc ‖hodgeProjHeatKernel H t x p.1 (hodgeProjHeatKernel H s p.1 p.2 (V p.2))‖
        ≤ ‖hodgeProjHeatKernel H t x p.1‖ * ‖hodgeProjHeatKernel H s p.1 p.2 (V p.2)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Mt * (‖hodgeProjHeatKernel H s p.1 p.2‖ * ‖V p.2‖) :=
          mul_le_mul h1 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hMt_nn
      _ ≤ Mt * (Ms * ‖V p.2‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) hMt_nn
      _ = (Mt * Ms) * ‖V p.2‖ := by ring
  have hrhs_swap : ∫ y, (∫ z, G (z, y) ∂μ) ∂μ =
      ∫ y, hodgeProjHeatKernel H (t + s) x y (V y) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    exact integral_hodgeProjHeatKernel_comp H ht hs x y (V y)
  change ∫ y, hodgeProjHeatKernel H (t + s) x y (V y) ∂μ = ∫ z, (∫ y, G (z, y) ∂μ) ∂μ
  rw [integral_integral_swap hG_int, hrhs_swap]

end SemigroupComposition

end PaperLib.Analysis.NonlinearParabolicRegularity
