/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Basic
public import PaperLib.InformationTheory.KullbackLeibler.Transport
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.PDE.HopfLax.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.HopfLax.Integrable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Torus Diameter, Periodic Hopf–Lax Semigroup, and Space–Time Smooth Mollification

This module establishes the bounded-diameter $L^1$ transportation–entropy inequality on the
$d$-dimensional Euclidean quotient torus `Dynamics.EuclideanTorus d` and develops the periodic
Hopf–Lax semigroup together with its space–time smooth mollified subsolutions of the
Hamilton–Jacobi equation $\partial_t u + \frac{1}{2}\Vert\nabla u\Vert^2 \le 0$.

## Main declarations

* Torus diameter and $W_1$ transportation–entropy inequality:
  `PaperLib.ProbabilityTheory.dist_euclideanTorus_le_half_sqrt`,
  `PaperLib.ProbabilityTheory.hasTransportEntropy_euclideanTorus`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_one_sq_le_mul_klDiv_euclideanTorus`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_one_sq_le_half_dim_mul_klDiv_euclideanTorus`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_one_eq_iSup_euclideanTorus`.
* Periodic Hopf–Lax semigroup:
  `PaperLib.ProbabilityTheory.torusHopfLax`, `PaperLib.ProbabilityTheory.torusHopfLax_def`,
  `PaperLib.ProbabilityTheory.torusHopfLax_mk`,
  `PaperLib.ProbabilityTheory.torusHopfLax_eq_iInf_torus`,
  `PaperLib.ProbabilityTheory.le_torusHopfLax_of_add_le_dist_sq`,
  `PaperLib.ProbabilityTheory.abs_torusHopfLax_le`,
  `PaperLib.ProbabilityTheory.continuousOn_torusHopfLax`,
  `PaperLib.ProbabilityTheory.tendstoUniformly_torusHopfLax_zero`,
  `PaperLib.ProbabilityTheory.integrable_torusHopfLax_comp_euclideanTorusMk`.
* Space–time smooth mollification:
  `PaperLib.ProbabilityTheory.torusHopfLaxBump`, `PaperLib.ProbabilityTheory.torusHopfLaxBump_def`,
  `PaperLib.ProbabilityTheory.torusHopfLaxBump_rIn`,
  `PaperLib.ProbabilityTheory.torusHopfLaxBump_rOut`,
  `PaperLib.ProbabilityTheory.torusHopfLaxMollify`,
  `PaperLib.ProbabilityTheory.torusHopfLaxMollify_def`,
  `PaperLib.ProbabilityTheory.torusHopfLaxMollify_of_pos`,
  `PaperLib.ProbabilityTheory.torusHopfLaxMollify_of_nonpos`,
  `PaperLib.ProbabilityTheory.contDiff_torusHopfLaxMollify`,
  `PaperLib.ProbabilityTheory.periodic_torusHopfLaxMollify`,
  `PaperLib.ProbabilityTheory.abs_torusHopfLaxMollify_le`,
  `PaperLib.ProbabilityTheory.norm_deriv_torusHopfLaxMollify_le`,
  `PaperLib.ProbabilityTheory.norm_grad_torusHopfLaxMollify_le`,
  `PaperLib.ProbabilityTheory.deriv_add_half_norm_gradient_sq_torusHopfLaxMollify_le_zero`,
  `PaperLib.ProbabilityTheory.tendstoUniformlyOn_torusHopfLaxMollify`.
* Concrete non-vacuity and sharpness checks:
  `PaperLib.ProbabilityTheory.dist_euclideanTorus_one_le_half`,
  `PaperLib.ProbabilityTheory.dist_zero_euclideanTorusMk_half_one`,
  `PaperLib.ProbabilityTheory.torusHopfLax_const`,
  `PaperLib.ProbabilityTheory.torusHopfLaxMollify_const`.
-/

public section

namespace PaperLib.ProbabilityTheory

open Dynamics Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Exact torus diameter and bounded-diameter $W_1$ inequality -/

section TorusDiameterAndTransport

/-- Every pair of points on `Dynamics.EuclideanTorus d` lies at distance at most
$\sqrt{d} / 2$. -/
theorem dist_euclideanTorus_le_half_sqrt (d : ℕ) (x y : EuclideanTorus d) :
    dist x y ≤ Real.sqrt d / 2 := by
  obtain ⟨u', rfl⟩ := surjective_euclideanTorusMk d x
  obtain ⟨v', rfl⟩ := surjective_euclideanTorusMk d y
  set u : EuclideanSpace ℝ (Fin d) := u' - v'
  let k : Fin d → ℤ := fun i ↦ round (u.ofLp i)
  let w : EuclideanSpace ℝ (Fin d) := u - euclideanIntCastHom d k
  have heq : euclideanTorusMk d u = euclideanTorusMk d w :=
    euclideanTorusMk_eq_iff.mpr (by simp [w])
  have hnorm_le : ‖euclideanTorusMk d u‖ ≤ ‖w‖ := by
    rw [heq, euclideanTorusMk_apply]
    exact QuotientAddGroup.norm_mk_le_norm
  have hcoord : ∀ i : Fin d, ‖w.ofLp i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun i ↦ by
    have hround : |u.ofLp i - (k i : ℝ)| ≤ 1 / 2 := abs_sub_round (u.ofLp i)
    rw [Real.norm_eq_abs, sq_le_sq]
    simpa [w, k, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hround
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖w.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (Real.sqrt d / 2) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
  have hw_le : ‖w‖ ≤ Real.sqrt d / 2 := by
    have hnonneg : 0 ≤ Real.sqrt d / 2 := by positivity
    nlinarith [norm_nonneg w]
  calc dist (euclideanTorusMk d u') (euclideanTorusMk d v')
      = ‖euclideanTorusMk d u' - euclideanTorusMk d v'‖ := dist_eq_norm _ _
    _ = ‖euclideanTorusMk d u‖ := by rw [← map_sub]
    _ ≤ ‖w‖ := hnorm_le
    _ ≤ Real.sqrt d / 2 := hw_le

private lemma eq_of_isProbabilityMeasure_of_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν := by
  ext s
  exact Subsingleton.set_cases (p := fun t ↦ μ t = ν t) (by simp) (by simp) s

/-- Every Borel probability measure on `Dynamics.EuclideanTorus d` satisfies Marton's $L^1$
transportation–entropy inequality `InformationTheory.HasTransportEntropy ν (d / 16)`. -/
theorem hasTransportEntropy_euclideanTorus (d : ℕ) (ν : Measure (EuclideanTorus d))
    [IsProbabilityMeasure ν] :
    InformationTheory.HasTransportEntropy ν ((d : ℝ≥0) / 16) := by
  have hT := InformationTheory.hasTransportEntropy_of_measure_diff_eq_zero_of_dist_le_real
    (X := EuclideanTorus d) (ν := ν) (S := Set.univ) (D := Real.sqrt d / 2)
    (by positivity) (by simp) fun x _ y _ ↦ dist_euclideanTorus_le_half_sqrt d x y
  have hcoef : Real.toNNReal (Real.sqrt d / 2) ^ 2 / 4 = (d : ℝ≥0) / 16 := by
    ext
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat]
    rw [Real.coe_toNNReal _ (by positivity), div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  rwa [hcoef] at hT

/-- Bounded-diameter $W_1$ transportation–entropy inequality on `Dynamics.EuclideanTorus d`:
`W₁(μ, ν)² ≤ ENNReal.ofReal (d / 8) * klDiv μ ν` for all probability measures `μ, ν`. -/
theorem wassersteinEDist_one_sq_le_mul_klDiv_euclideanTorus (d : ℕ)
    (μ ν : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤
      ENNReal.ofReal ((d : ℝ) / 8) * InformationTheory.klDiv μ ν := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hμν : μ = ν := eq_of_isProbabilityMeasure_of_subsingleton μ ν
    subst hμν
    rw [TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist 1 μ]
    simp
  · have hc_pos : (0 : ℝ≥0) < (d : ℝ≥0) / 16 := by positivity
    have hle := (hasTransportEntropy_euclideanTorus d ν).wassersteinEDist_sq_le_of_pos hc_pos μ
    refine hle.trans_eq ?_
    congr 1
    change (((2 : ℝ≥0) : ℝ≥0∞) * (((d : ℝ≥0) / 16 : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal ((d : ℝ) / 8)
    rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    ring

/-- Coarse $W_1$ transportation–entropy bound on `Dynamics.EuclideanTorus d` with constant
`ENNReal.ofReal (d / 2)`. -/
theorem wassersteinEDist_one_sq_le_half_dim_mul_klDiv_euclideanTorus (d : ℕ)
    (μ ν : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤
      ENNReal.ofReal ((d : ℝ) / 2) * InformationTheory.klDiv μ ν := by
  refine (wassersteinEDist_one_sq_le_mul_klDiv_euclideanTorus d μ ν).trans ?_
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- Kantorovich–Rubinstein duality on `Dynamics.EuclideanTorus d`: for probability measures
`μ, ν` on `Dynamics.EuclideanTorus d`, `W₁(μ, ν)` equals the supremum of
`ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)` over `1`-Lipschitz real functions on the torus. -/
theorem wassersteinEDist_one_eq_iSup_euclideanTorus (d : ℕ)
    (μ ν : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν =
      ⨆ (f : EuclideanTorus d → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) :=
  TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace

end TorusDiameterAndTransport

/-! ### 2. Periodic Hopf–Lax semigroup on `EuclideanTorus d` -/

section PeriodicHopfLax

private lemma hopfLax_norm_sq_eq_rpow {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.hopfLax (‖·‖ ^ 2) φ s x = TauCeti.hopfLax (‖·‖ ^ (2 : ℝ)) φ s x := by
  simp only [TauCeti.hopfLax_def, Real.rpow_two]

private lemma hopfLax_comp_euclideanTorusMk_add_mem {d : ℕ} (f : EuclideanTorus d → ℝ)
    (L : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ∈ euclideanIntLattice d) :
    TauCeti.hopfLax L (f ∘ euclideanTorusMk d) s (x + k) =
      TauCeti.hopfLax L (f ∘ euclideanTorusMk d) s x := by
  simp only [TauCeti.hopfLax_def]
  refine (Equiv.subRight k).iInf_congr fun y ↦ ?_
  have hmk : euclideanTorusMk d (y - k) = euclideanTorusMk d y :=
    (euclideanTorusMk_eq_iff.mpr (by
      simpa [sub_sub_cancel_left] using (euclideanIntLattice d).neg_mem hk)).symm
  have hsub : x + k - y = x - (y - k) := by abel
  simp only [Equiv.subRight_apply, Function.comp_apply, hmk, hsub]

private lemma hopfLax_comp_euclideanTorusMk_congr {d : ℕ} (f : EuclideanTorus d → ℝ)
    (L : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : euclideanTorusMk d x = euclideanTorusMk d y) :
    TauCeti.hopfLax L (f ∘ euclideanTorusMk d) s x =
      TauCeti.hopfLax L (f ∘ euclideanTorusMk d) s y := by
  have hk : x - y ∈ euclideanIntLattice d := euclideanTorusMk_eq_iff.mp hxy
  have hadd : y + (x - y) = x := by abel
  rw [← hadd]
  exact hopfLax_comp_euclideanTorusMk_add_mem f L s y hk

/-- The periodic Hopf–Lax semigroup on `Dynamics.EuclideanTorus d` with quadratic Lagrangian:
`(torusHopfLax f t z) =
TauCeti.hopfLax (‖·‖ ^ 2) (f ∘ euclideanTorusMk d) (2 * t) (Quotient.out z)`. -/
@[expose] noncomputable def torusHopfLax {d : ℕ} (f : EuclideanTorus d → ℝ) (t : ℝ)
    (z : EuclideanTorus d) : ℝ :=
  TauCeti.hopfLax (‖·‖ ^ 2) (f ∘ euclideanTorusMk d) (2 * t) (Quotient.out z)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.torusHopfLax`. -/
lemma torusHopfLax_def {d : ℕ} (f : EuclideanTorus d → ℝ) (t : ℝ) (z : EuclideanTorus d) :
    torusHopfLax f t z =
      TauCeti.hopfLax (‖·‖ ^ 2) (f ∘ euclideanTorusMk d) (2 * t) (Quotient.out z) := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.torusHopfLax` on quotient representatives
`Dynamics.euclideanTorusMk d x`. -/
@[simp, grind =]
theorem torusHopfLax_mk {d : ℕ} (f : EuclideanTorus d → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusHopfLax f t (euclideanTorusMk d x) =
      TauCeti.hopfLax (‖·‖ ^ 2) (f ∘ euclideanTorusMk d) (2 * t) x := by
  rw [torusHopfLax_def]
  exact hopfLax_comp_euclideanTorusMk_congr f (‖·‖ ^ 2) (2 * t)
    (Quotient.out_eq (euclideanTorusMk d x))

/-- Intrinsic infimum formula for `PaperLib.ProbabilityTheory.torusHopfLax` at positive time
`0 < t`:
`torusHopfLax f t z = ⨅ w, f w + dist z w ^ 2 / (2 * t)`. -/
theorem torusHopfLax_eq_iInf_torus {d : ℕ} (f : EuclideanTorus d → ℝ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanTorus d) :
    torusHopfLax f t z = ⨅ w : EuclideanTorus d, f w + dist z w ^ 2 / (2 * t) := by
  obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk d z
  rw [torusHopfLax_mk, hopfLax_norm_sq_eq_rpow,
    TauCeti.hopfLax_norm_rpow _ (by positivity : 0 < 2 * t)]
  simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  by_cases hbdd : BddBelow (Set.range f)
  · have hbdd_euc : BddBelow (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦
        f (euclideanTorusMk d y) + ‖x - y‖ ^ 2 / (2 * t)) := by
      obtain ⟨m, hm⟩ := hbdd
      exact ⟨m, forall_mem_range.2 fun y ↦
        le_add_of_le_of_nonneg (hm (mem_range_self _)) (by positivity)⟩
    have hbdd_tor : BddBelow (Set.range fun w : EuclideanTorus d ↦
        f w + dist (euclideanTorusMk d x) w ^ 2 / (2 * t)) := by
      obtain ⟨m, hm⟩ := hbdd
      exact ⟨m, forall_mem_range.2 fun w ↦
        le_add_of_le_of_nonneg (hm (mem_range_self _)) (by positivity)⟩
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun w ↦ ?_
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let η : ℝ := min 1 (ε / 2 * t / (dist (euclideanTorusMk d x) w + 1))
      have hη_pos : 0 < η := by positivity
      obtain ⟨v, hv_eq, hv_norm⟩ := QuotientAddGroup.norm_lt_iff.mp
        (show ‖euclideanTorusMk d x - w‖ < dist (euclideanTorusMk d x) w + η by
          rw [← dist_eq_norm]; linarith)
      have hmk_v : euclideanTorusMk d (x - v) = w := by
        rw [map_sub, euclideanTorusMk_apply d v, hv_eq, sub_sub_cancel]
      have hci : (⨅ y, (f ∘ euclideanTorusMk d) y + ‖x - y‖ ^ 2 / (2 * t)) ≤
          f w + ‖v‖ ^ 2 / (2 * t) := by
        calc (⨅ y, (f ∘ euclideanTorusMk d) y + ‖x - y‖ ^ 2 / (2 * t))
            ≤ (f ∘ euclideanTorusMk d) (x - v) + ‖x - (x - v)‖ ^ 2 / (2 * t) :=
              ciInf_le hbdd_euc (x - v)
          _ = f w + ‖v‖ ^ 2 / (2 * t) := by simp [hmk_v]
      have hsq_diff : ‖v‖ ^ 2 - dist (euclideanTorusMk d x) w ^ 2 ≤ 2 * t * (ε / 2) := by
        have h1 : ‖v‖ - dist (euclideanTorusMk d x) w ≤ η := by linarith
        have h2 : ‖v‖ + dist (euclideanTorusMk d x) w ≤
            2 * (dist (euclideanTorusMk d x) w + 1) := by
          have : η ≤ 1 := min_le_left _ _
          linarith
        have hη_le : η ≤ ε / 2 * t / (dist (euclideanTorusMk d x) w + 1) := min_le_right _ _
        have hpos_sum : 0 ≤ ‖v‖ + dist (euclideanTorusMk d x) w := by positivity
        calc ‖v‖ ^ 2 - dist (euclideanTorusMk d x) w ^ 2
            = (‖v‖ - dist (euclideanTorusMk d x) w) * (‖v‖ + dist (euclideanTorusMk d x) w) := by
              ring
          _ ≤ η * (2 * (dist (euclideanTorusMk d x) w + 1)) := by
              rcases le_total 0 (‖v‖ - dist (euclideanTorusMk d x) w) with _ | hsub
              · exact mul_le_mul h1 h2 hpos_sum hη_pos.le
              · exact (mul_nonpos_of_nonpos_of_nonneg hsub hpos_sum).trans (by positivity)
          _ ≤ (ε / 2 * t / (dist (euclideanTorusMk d x) w + 1)) *
                (2 * (dist (euclideanTorusMk d x) w + 1)) := by
              gcongr
          _ = 2 * t * (ε / 2) := by field_simp
      have hdiv : ‖v‖ ^ 2 / (2 * t) < dist (euclideanTorusMk d x) w ^ 2 / (2 * t) + ε := by
        have hle_half :
            ‖v‖ ^ 2 / (2 * t) ≤ dist (euclideanTorusMk d x) w ^ 2 / (2 * t) + ε / 2 := by
          rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)]
          linarith [hsq_diff]
        linarith
      linarith
    · refine le_ciInf fun y ↦ ?_
      have hdist_le : dist (euclideanTorusMk d x) (euclideanTorusMk d y) ≤ ‖x - y‖ := by
        rw [dist_eq_norm, ← map_sub, euclideanTorusMk_apply]
        exact QuotientAddGroup.norm_mk_le_norm
      have hci := ciInf_le hbdd_tor (euclideanTorusMk d y)
      have hsq : dist (euclideanTorusMk d x) (euclideanTorusMk d y) ^ 2 ≤ ‖x - y‖ ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hdist_le 2
      have hdiv : dist (euclideanTorusMk d x) (euclideanTorusMk d y) ^ 2 / (2 * t) ≤
          ‖x - y‖ ^ 2 / (2 * t) := by gcongr
      dsimp only [Function.comp_apply] at hci ⊢
      linarith
  · have hnot1 : ¬ BddBelow (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦
        (f ∘ euclideanTorusMk d) y + ‖x - y‖ ^ 2 / (2 * t)) := by
      rintro ⟨m, hm⟩
      refine hbdd ⟨m - (Real.sqrt d / 2 + 1) ^ 2 / (2 * t), forall_mem_range.2 fun w ↦ ?_⟩
      obtain ⟨v, hv_eq, hv_norm⟩ := QuotientAddGroup.norm_lt_iff.mp
        (show ‖euclideanTorusMk d x - w‖ < Real.sqrt d / 2 + 1 by
          rw [← dist_eq_norm]
          linarith [dist_euclideanTorus_le_half_sqrt d (euclideanTorusMk d x) w])
      have hmk_v : euclideanTorusMk d (x - v) = w := by
        rw [map_sub, euclideanTorusMk_apply d v, hv_eq, sub_sub_cancel]
      have hmv := hm (mem_range_self (x - v))
      simp only [Function.comp_apply, hmk_v, sub_sub_cancel] at hmv
      have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d / 2 + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg v) hv_norm.le 2
      have hdiv : ‖v‖ ^ 2 / (2 * t) ≤ (Real.sqrt d / 2 + 1) ^ 2 / (2 * t) := by gcongr
      linarith
    have hnot2 : ¬ BddBelow (Set.range fun w : EuclideanTorus d ↦
        f w + dist (euclideanTorusMk d x) w ^ 2 / (2 * t)) := by
      rintro ⟨m, hm⟩
      refine hbdd ⟨m - (Real.sqrt d / 2) ^ 2 / (2 * t), forall_mem_range.2 fun w ↦ ?_⟩
      have hmw := hm (mem_range_self w)
      have hsq : dist (euclideanTorusMk d x) w ^ 2 ≤ (Real.sqrt d / 2) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg
          (dist_euclideanTorus_le_half_sqrt d (euclideanTorusMk d x) w) 2
      have hdiv : dist (euclideanTorusMk d x) w ^ 2 / (2 * t) ≤
          (Real.sqrt d / 2) ^ 2 / (2 * t) := by gcongr
      linarith
    rw [Real.iInf_of_not_bddBelow hnot1, Real.iInf_of_not_bddBelow hnot2]

/-- Kantorovich–Hopf–Lax bridge on `Dynamics.EuclideanTorus d`: if `φ x + ψ y ≤ dist x y ^ 2` for
all `x, y : Dynamics.EuclideanTorus d`, then `φ x / 2 ≤ torusHopfLax (fun y ↦ -(ψ y) / 2) 1 x`. -/
theorem le_torusHopfLax_of_add_le_dist_sq {d : ℕ} {φ ψ : EuclideanTorus d → ℝ}
    (h : ∀ x y, φ x + ψ y ≤ dist x y ^ 2) (x : EuclideanTorus d) :
    φ x / 2 ≤ torusHopfLax (fun y ↦ -(ψ y) / 2) 1 x := by
  rw [torusHopfLax_eq_iInf_torus _ zero_lt_one x]
  refine le_ciInf fun w ↦ ?_
  have hw := h x w
  linarith

/-- Uniform boundedness of `PaperLib.ProbabilityTheory.torusHopfLax`: if `|f z| ≤ M` everywhere on
`Dynamics.EuclideanTorus d`, then `|torusHopfLax f t z| ≤ M` for all `0 ≤ t`. -/
theorem abs_torusHopfLax_le {d : ℕ} {f : EuclideanTorus d → ℝ} {M : ℝ}
    (hfM : ∀ z, |f z| ≤ M) {t : ℝ} (ht : 0 ≤ t) (z : EuclideanTorus d) :
    |torusHopfLax f t z| ≤ M := by
  rw [torusHopfLax_def, hopfLax_norm_sq_eq_rpow]
  exact TauCeti.abs_hopfLax_norm_rpow_le (p := 2) two_ne_zero
    (fun y ↦ hfM (euclideanTorusMk d y)) (by positivity) (Quotient.out z)

/-- Joint continuity of `(t, z) ↦ torusHopfLax f t z` on `{q : ℝ × EuclideanTorus d | 0 < q.1}`
whenever `f` is continuous. -/
theorem continuousOn_torusHopfLax {d : ℕ} {f : EuclideanTorus d → ℝ} (hf : Continuous f) :
    ContinuousOn (fun q : ℝ × EuclideanTorus d ↦ torusHopfLax f q.1 q.2) {q | 0 < q.1} := by
  have hbdd : BddBelow (Set.range (f ∘ euclideanTorusMk d)) := by
    obtain ⟨m, hm⟩ := (isCompact_range hf).bddBelow
    exact ⟨m, forall_mem_range.2 fun y ↦ hm (mem_range_self _)⟩
  have hcont_euc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      torusHopfLax f q.1 (euclideanTorusMk d q.2)) {q | 0 < q.1} := by
    have hc := TauCeti.continuousOn_hopfLax_norm_rpow (E := EuclideanSpace ℝ (Fin d))
      (p := 2) (by norm_num) (hf.comp (continuous_euclideanTorusMk d)) hbdd
    have hcomp : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.hopfLax (‖·‖ ^ (2 : ℝ)) (f ∘ euclideanTorusMk d) (2 * q.1) q.2)
        {q | 0 < q.1} :=
      hc.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
        fun q (hq : 0 < q.1) ↦ mul_pos two_pos hq
    refine hcomp.congr fun q _ ↦ ?_
    rw [torusHopfLax_mk, hopfLax_norm_sq_eq_rpow]
  refine fun ⟨t₀, z₀⟩ ht₀ ↦ ContinuousAt.continuousWithinAt ?_
  obtain ⟨x₀, rfl⟩ := surjective_euclideanTorusMk d z₀
  have hopen_euc : IsOpen ({q : ℝ × EuclideanSpace ℝ (Fin d) | 0 < q.1}) :=
    isOpen_lt continuous_const continuous_fst
  have hcont_at : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      torusHopfLax f q.1 (euclideanTorusMk d q.2)) (t₀, x₀) :=
    hcont_euc.continuousAt (hopen_euc.mem_nhds ht₀)
  have hmap : Filter.map (Prod.map id (euclideanTorusMk d)) (𝓝 (t₀, x₀)) =
      𝓝 (t₀, euclideanTorusMk d x₀) := by
    have hmk_nhds : Filter.map (euclideanTorusMk d) (𝓝 x₀) = 𝓝 (euclideanTorusMk d x₀) := by
      have hfn : (euclideanTorusMk d : EuclideanSpace ℝ (Fin d) → EuclideanTorus d) =
          QuotientAddGroup.mk := funext (euclideanTorusMk_apply d)
      rw [hfn]
      exact QuotientAddGroup.isOpenQuotientMap_mk.map_nhds_eq x₀
    rw [nhds_prod_eq, nhds_prod_eq, Prod.map_def, ← Filter.prod_map_map_eq, Filter.map_id,
      hmk_nhds]
  rw [ContinuousAt, ← hmap]
  exact hcont_at.tendsto

/-- Uniform convergence of `torusHopfLax f t` to `f` as `t → 0⁺` for continuous
`f : Dynamics.EuclideanTorus d → ℝ`. -/
theorem tendstoUniformly_torusHopfLax_zero {d : ℕ} {f : EuclideanTorus d → ℝ}
    (hf : Continuous f) :
    TendstoUniformly (torusHopfLax f) f (𝓝[>] 0) := by
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨M₀, hM₀⟩ := (isCompact_range hf.norm).bddAbove
  set M : ℝ := max M₀ 0
  have hfM : ∀ z, |f z| ≤ M := fun z ↦
    (hM₀ (mem_range_self z)).trans (le_max_left _ _)
  have : 0 ≤ M := le_max_right _ _
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
  set T₀ : ℝ := δ ^ 2 / (2 * (2 * M + ε))
  have hT₀ : 0 < T₀ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hT₀] with t ⟨ht0, htT⟩ z
  have hupper : torusHopfLax f t z ≤ f z := by
    rw [torusHopfLax_eq_iInf_torus f ht0 z]
    have hbdd : BddBelow (Set.range fun w : EuclideanTorus d ↦ f w + dist z w ^ 2 / (2 * t)) :=
      ⟨-M, forall_mem_range.2 fun w ↦ by
        have hnw : 0 ≤ dist z w ^ 2 / (2 * t) :=
          div_nonneg (sq_nonneg (dist z w)) (by positivity)
        linarith [(abs_le.1 (hfM w)).1]⟩
    calc (⨅ w : EuclideanTorus d, f w + dist z w ^ 2 / (2 * t))
        ≤ f z + dist z z ^ 2 / (2 * t) := ciInf_le hbdd z
      _ = f z := by simp
  have hlower : f z - ε / 2 ≤ torusHopfLax f t z := by
    rw [torusHopfLax_eq_iInf_torus f ht0 z]
    refine le_ciInf fun w ↦ ?_
    by_cases hzw : dist z w < δ
    · have hfw : |f z - f w| < ε / 2 := hδ_uc hzw
      linarith [(abs_lt.1 hfw).2, div_nonneg (sq_nonneg (dist z w)) (by positivity : 0 ≤ 2 * t)]
    · have hδ_le : δ ≤ dist z w := not_lt.1 hzw
      have hsq : δ ^ 2 / (2 * t) ≤ dist z w ^ 2 / (2 * t) := by
        have : δ ^ 2 ≤ dist z w ^ 2 := pow_le_pow_left₀ hδ.le hδ_le 2
        gcongr
      have hbig : 2 * M + ε < δ ^ 2 / (2 * t) := by
        rw [lt_div_iff₀ (by positivity)]
        have ht_mul : t * (2 * (2 * M + ε)) < δ ^ 2 :=
          (lt_div_iff₀ (by positivity : 0 < 2 * (2 * M + ε))).1 htT
        linarith
      have hfz : f z ≤ M := (abs_le.1 (hfM z)).2
      have hfw : -M ≤ f w := (abs_le.1 (hfM w)).1
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Integrability of `x ↦ torusHopfLax f t (Dynamics.euclideanTorusMk d x)` against any finite
measure on `EuclideanSpace ℝ (Fin d)` when `f` is bounded and `0 < t`. -/
theorem integrable_torusHopfLax_comp_euclideanTorusMk {d : ℕ} {f : EuclideanTorus d → ℝ} {M : ℝ}
    (hfM : ∀ z, |f z| ≤ M) {t : ℝ} (ht : 0 < t)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ torusHopfLax f t (euclideanTorusMk d x)) μ := by
  have hint := TauCeti.integrable_hopfLax_norm_rpow (p := 2) two_pos
    (g := f ∘ euclideanTorusMk d) (fun x ↦ hfM (euclideanTorusMk d x)) (by positivity : 0 < 2 * t)
    μ
  refine hint.congr (.of_forall fun x ↦ ?_)
  simp_rw [← hopfLax_norm_sq_eq_rpow, ← torusHopfLax_mk]

end PeriodicHopfLax

/-! ### 3. Space–time smooth mollification and pointwise Hamilton–Jacobi PDE -/

section SpaceTimeMollification

private instance instIsAddHaarMeasureVolumeProdEuclideanSpace (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Space–time smooth bump kernel centered at `0 : ℝ × EuclideanSpace ℝ (Fin d)` with inner
radius `r / 2` and outer radius `r`. -/
@[expose] noncomputable def torusHopfLaxBump {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ContDiffBump (0 : ℝ × EuclideanSpace ℝ (Fin d)) where
  rIn := r / 2
  rOut := r
  rIn_pos := half_pos hr
  rIn_lt_rOut := half_lt_self hr

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.torusHopfLaxBump`. -/
lemma torusHopfLaxBump_def {d : ℕ} {r : ℝ} (hr : 0 < r) :
    torusHopfLaxBump (d := d) hr =
      ⟨r / 2, r, half_pos hr, half_lt_self hr⟩ := rfl

/-- Inner radius of `PaperLib.ProbabilityTheory.torusHopfLaxBump`. -/
@[simp, grind =]
lemma torusHopfLaxBump_rIn {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (torusHopfLaxBump (d := d) hr).rIn = r / 2 := rfl

/-- Outer radius of `PaperLib.ProbabilityTheory.torusHopfLaxBump`. -/
@[simp, grind =]
lemma torusHopfLaxBump_rOut {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (torusHopfLaxBump (d := d) hr).rOut = r := rfl

private noncomputable def torusHopfLaxRaw {d : ℕ} (f : EuclideanTorus d → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.hopfLax (‖·‖ ^ 2) (f ∘ euclideanTorusMk d) (2 * max q.1 0) q.2

private lemma torusHopfLaxRaw_of_pos {d : ℕ} (f : EuclideanTorus d → ℝ)
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : 0 < q.1) :
    torusHopfLaxRaw f q = torusHopfLax f q.1 (euclideanTorusMk d q.2) := by
  simp [torusHopfLaxRaw, max_eq_left hq.le, torusHopfLax_mk]

private lemma torusHopfLaxRaw_of_nonpos {d : ℕ} (f : EuclideanTorus d → ℝ)
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : q.1 ≤ 0) :
    torusHopfLaxRaw f q = ⨅ y : EuclideanSpace ℝ (Fin d), f (euclideanTorusMk d y) := by
  simp [torusHopfLaxRaw, TauCeti.hopfLax_def, max_eq_right hq]

private lemma abs_torusHopfLaxRaw_le {d : ℕ} {f : EuclideanTorus d → ℝ} {M : ℝ}
    (hfM : ∀ z, |f z| ≤ M) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    |torusHopfLaxRaw f q| ≤ M := by
  rw [torusHopfLaxRaw, hopfLax_norm_sq_eq_rpow]
  exact TauCeti.abs_hopfLax_norm_rpow_le (p := 2) two_ne_zero
    (fun y ↦ hfM (euclideanTorusMk d y)) (by positivity) q.2

private lemma locallyIntegrable_torusHopfLaxRaw {d : ℕ} {f : EuclideanTorus d → ℝ}
    (hf : Continuous f) : LocallyIntegrable (torusHopfLaxRaw f) volume := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_range hf.norm).bddAbove
  set M : ℝ := max M₀ 0
  have hfM : ∀ z, |f z| ≤ M := fun z ↦
    (hM₀ (mem_range_self z)).trans (le_max_left _ _)
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {q | 0 < q.1}
  have hS_open : IsOpen S := isOpen_lt continuous_const continuous_fst
  have hcont_S : ContinuousOn (torusHopfLaxRaw f) S := by
    have hbdd : BddBelow (Set.range (f ∘ euclideanTorusMk d)) := by
      obtain ⟨m, hm⟩ := (isCompact_range hf).bddBelow
      exact ⟨m, forall_mem_range.2 fun y ↦ hm (mem_range_self _)⟩
    have hc := TauCeti.continuousOn_hopfLax_norm_rpow (E := EuclideanSpace ℝ (Fin d))
      (p := 2) (by norm_num) (hf.comp (continuous_euclideanTorusMk d)) hbdd
    have hcomp : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.hopfLax (‖·‖ ^ (2 : ℝ)) (f ∘ euclideanTorusMk d) (2 * q.1) q.2) S :=
      hc.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
        fun q (hq : 0 < q.1) ↦ mul_pos two_pos hq
    refine hcomp.congr fun q hq ↦ ?_
    rw [torusHopfLaxRaw, hopfLax_norm_sq_eq_rpow, max_eq_left (le_of_lt hq)]
  let c₀ : ℝ := ⨅ y : EuclideanSpace ℝ (Fin d), f (euclideanTorusMk d y)
  have hpiece : torusHopfLaxRaw f = S.piecewise (torusHopfLaxRaw f) (fun _ ↦ c₀) := by
    ext q
    by_cases hq : q ∈ S
    · simp [Set.piecewise_eq_of_mem _ _ _ hq]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hq]
      exact torusHopfLaxRaw_of_nonpos f (not_lt.1 hq)
  have hmeas : Measurable (torusHopfLaxRaw f) := by
    rw [hpiece]
    classical
    exact hcont_S.measurable_piecewise continuousOn_const hS_open.measurableSet
  exact (locallyIntegrable_const M).mono hmeas.aestronglyMeasurable
    (.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right M₀ 0)]
      exact abs_torusHopfLaxRaw_le hfM q)

/-- Space–time smooth mollification of the periodic Hopf–Lax function at scale `r`: convolving
`torusHopfLaxBump hr` (normalized by space–time Haar `volume`) against the extended periodic
Hopf–Lax function `(t, x) ↦ TauCeti.hopfLax (‖·‖ ^ 2) (f ∘ mk) (2 * max t 0) x` for `0 < r`,
and `0` for `r ≤ 0`. -/
@[expose] noncomputable def torusHopfLaxMollify {d : ℕ} (f : EuclideanTorus d → ℝ) (r : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hr : 0 < r then
    ((torusHopfLaxBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.hopfLax (‖·‖ ^ 2) (f ∘ euclideanTorusMk d) (2 * max q.1 0) q.2) (t, x)
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.torusHopfLaxMollify`. -/
lemma torusHopfLaxMollify_def {d : ℕ} (f : EuclideanTorus d → ℝ) (r : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    torusHopfLaxMollify f r t x =
      if hr : 0 < r then
        ((torusHopfLaxBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            TauCeti.hopfLax (‖·‖ ^ 2) (f ∘ euclideanTorusMk d) (2 * max q.1 0) q.2) (t, x)
      else 0 := rfl

private lemma torusHopfLaxMollify_of_pos_raw {d : ℕ} (f : EuclideanTorus d → ℝ) {r : ℝ}
    (hr : 0 < r) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    torusHopfLaxMollify f r t x =
      ((torusHopfLaxBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        torusHopfLaxRaw f) (t, x) := by
  rw [torusHopfLaxMollify_def]
  split_ifs
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.torusHopfLaxMollify` at positive scale `0 < r`. -/
lemma torusHopfLaxMollify_of_pos {d : ℕ} (f : EuclideanTorus d → ℝ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    torusHopfLaxMollify f r t x =
      ((torusHopfLaxBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          TauCeti.hopfLax (‖·‖ ^ 2) (f ∘ euclideanTorusMk d) (2 * max q.1 0) q.2) (t, x) :=
  torusHopfLaxMollify_of_pos_raw f hr t x

/-- `PaperLib.ProbabilityTheory.torusHopfLaxMollify` vanishes for nonpositive scale `r ≤ 0`. -/
@[simp, grind =]
lemma torusHopfLaxMollify_of_nonpos {d : ℕ} (f : EuclideanTorus d → ℝ) {r : ℝ} (hr : r ≤ 0)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    torusHopfLaxMollify f r t x = 0 := by
  simp [torusHopfLaxMollify_def, not_lt.mpr hr]

/-- Space–time smoothness (`C^∞`) of `PaperLib.ProbabilityTheory.torusHopfLaxMollify` for continuous
initial data `f`. -/
theorem contDiff_torusHopfLaxMollify {d : ℕ} {f : EuclideanTorus d → ℝ} (hf : Continuous f)
    (r : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (torusHopfLaxMollify f r)) := by
  by_cases hr : 0 < r
  · have heq : Function.uncurry (torusHopfLaxMollify f r) =
        ((torusHopfLaxBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          torusHopfLaxRaw f) := by
      ext ⟨t, x⟩
      exact torusHopfLaxMollify_of_pos_raw f hr t x
    rw [heq]
    exact (torusHopfLaxBump hr).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (torusHopfLaxBump hr).contDiff_normed
      (locallyIntegrable_torusHopfLaxRaw hf)
  · have heq : Function.uncurry (torusHopfLaxMollify f r) = fun _ ↦ 0 := by
      ext ⟨t, x⟩
      exact torusHopfLaxMollify_of_nonpos f (not_lt.1 hr) t x
    rw [heq]
    exact contDiff_const

/-- Spatial periodicity of `PaperLib.ProbabilityTheory.torusHopfLaxMollify f r t` under every
integer
lattice vector `m ∈ Dynamics.euclideanIntLattice d`. -/
theorem periodic_torusHopfLaxMollify {d : ℕ} (f : EuclideanTorus d → ℝ) (r t : ℝ)
    {m : EuclideanSpace ℝ (Fin d)} (hm : m ∈ euclideanIntLattice d) :
    Function.Periodic (torusHopfLaxMollify f r t) m := by
  intro x
  by_cases hr : 0 < r
  · rw [torusHopfLaxMollify_of_pos_raw f hr, torusHopfLaxMollify_of_pos_raw f hr,
      convolution_def, convolution_def]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    have hraw : torusHopfLaxRaw f ((t, x + m) - q) = torusHopfLaxRaw f ((t, x) - q) := by
      have h1 : (t, x + m) - q = (t - q.1, (x - q.2) + m) := by ext <;> simp [add_sub_right_comm]
      have h2 : (t, x) - q = (t - q.1, x - q.2) := by ext <;> simp
      rw [h1, h2]
      exact hopfLax_comp_euclideanTorusMk_add_mem f (‖·‖ ^ 2) (2 * max (t - q.1) 0)
        (x - q.2) hm
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hraw]
  · simp [torusHopfLaxMollify_of_nonpos f (not_lt.1 hr)]

/-- Uniform sup-norm bound on `PaperLib.ProbabilityTheory.torusHopfLaxMollify`: if `|f z| ≤ M`
everywhere,
then `|torusHopfLaxMollify f r t x| ≤ M`. -/
theorem abs_torusHopfLaxMollify_le {d : ℕ} {f : EuclideanTorus d → ℝ} {M : ℝ}
    (hfM : ∀ z, |f z| ≤ M) (r t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |torusHopfLaxMollify f r t x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hfM 0)
  by_cases hr : 0 < r
  · rw [torusHopfLaxMollify_of_pos_raw f hr, ← Real.norm_eq_abs]
    refine (torusHopfLaxBump hr).norm_normed_convolution_le (μ := volume) (fun q ↦ ?_) (t, x)
    rw [Real.norm_eq_abs]
    exact abs_torusHopfLaxRaw_le hfM q
  · rwa [torusHopfLaxMollify_of_nonpos f (not_lt.1 hr), abs_zero]

private lemma deriv_torusHopfLaxMollify_eq_fderiv {d : ℕ} {f : EuclideanTorus d → ℝ}
    (hf : Continuous f) (r t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ torusHopfLaxMollify f r s x) t =
      fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x) (1, 0) := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x) :=
    ((contDiff_torusHopfLaxMollify hf r).differentiable (by simp)) (t, x)
  have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hline).deriv

private lemma inner_gradient_torusHopfLaxMollify_eq_fderiv {d : ℕ} {f : EuclideanTorus d → ℝ}
    (hf : Continuous f) (r t : ℝ) (x w : EuclideanSpace ℝ (Fin d)) :
    ⟪∇ (fun y ↦ torusHopfLaxMollify f r t y) x, w⟫ =
      fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x) (0, w) := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x) :=
    ((contDiff_torusHopfLaxMollify hf r).differentiable (by simp)) (t, x)
  have hslice : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hcomp : fderiv ℝ (fun y ↦ torusHopfLaxMollify f r t y) x =
      (fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
    (hdiff.hasFDerivAt.comp x hslice).fderiv
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hcomp]
  simp

/-- Uniform bound on the time derivative of `PaperLib.ProbabilityTheory.torusHopfLaxMollify` for
continuous `f` bounded by `M` at scale `0 < r`. -/
theorem norm_deriv_torusHopfLaxMollify_le {d : ℕ} {f : EuclideanTorus d → ℝ}
    (hf : Continuous f) {M : ℝ} (hfM : ∀ z, |f z| ≤ M) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |deriv (fun s ↦ torusHopfLaxMollify f r s x) t| ≤
      M * ∫ q : ℝ × EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ ((torusHopfLaxBump (d := d) hr).normed volume) q‖ := by
  rw [deriv_torusHopfLaxMollify_eq_fderiv hf r t x]
  have heq : Function.uncurry (torusHopfLaxMollify f r) =
      ((torusHopfLaxBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        torusHopfLaxRaw f) := by
    ext ⟨s, y⟩
    exact torusHopfLaxMollify_of_pos_raw f hr s y
  have hfd :=
    ((torusHopfLaxBump hr).hasCompactSupport_normed (μ := volume)).norm_fderiv_convolution_left_le
      (torusHopfLaxBump hr).contDiff_normed
      (locallyIntegrable_torusHopfLaxRaw hf)
      (fun q ↦ by rw [Real.norm_eq_abs]; exact abs_torusHopfLaxRaw_le hfM q) (t, x)
  rw [← heq] at hfd
  have hop : ‖fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x) (1, 0)‖ ≤
      ‖fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x)‖ := by
    have hnorm10 : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))‖ = 1 := by
      simp [Prod.norm_def]
    simpa only [hnorm10, mul_one] using
      (fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x)).le_opNorm (1, 0)
  simpa only [Real.norm_eq_abs] using hop.trans hfd

/-- Uniform bound on the spatial gradient of `PaperLib.ProbabilityTheory.torusHopfLaxMollify` for
continuous `f` bounded by `M` at scale `0 < r`. -/
theorem norm_grad_torusHopfLaxMollify_le {d : ℕ} {f : EuclideanTorus d → ℝ}
    (hf : Continuous f) {M : ℝ} (hfM : ∀ z, |f z| ≤ M) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ (fun y ↦ torusHopfLaxMollify f r t y) x‖ ≤
      M * ∫ q : ℝ × EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ ((torusHopfLaxBump (d := d) hr).normed volume) q‖ := by
  have heq : Function.uncurry (torusHopfLaxMollify f r) =
      ((torusHopfLaxBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        torusHopfLaxRaw f) := by
    ext ⟨s, y⟩
    exact torusHopfLaxMollify_of_pos_raw f hr s y
  have hfd :=
    ((torusHopfLaxBump hr).hasCompactSupport_normed (μ := volume)).norm_fderiv_convolution_left_le
      (torusHopfLaxBump hr).contDiff_normed
      (locallyIntegrable_torusHopfLaxRaw hf)
      (fun q ↦ by rw [Real.norm_eq_abs]; exact abs_torusHopfLaxRaw_le hfM q) (t, x)
  rw [← heq] at hfd
  have hgrad_le : ‖∇ (fun y ↦ torusHopfLaxMollify f r t y) x‖ ≤
      ‖fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x)‖ := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    have hdiff : DifferentiableAt ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x) :=
      ((contDiff_torusHopfLaxMollify hf r).differentiable (by simp)) (t, x)
    have hslice : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp : fderiv ℝ (fun y ↦ torusHopfLaxMollify f r t y) x =
        (fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
      (hdiff.hasFDerivAt.comp x hslice).fderiv
    rw [hcomp]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have hnorm0w : ‖((0 : ℝ), w)‖ = ‖w‖ := by simp [Prod.norm_def]
    simpa only [hnorm0w] using
      (fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x)).le_opNorm (0, w)
  exact hgrad_le.trans hfd

/-- **Pointwise Hamilton–Jacobi subsolution PDE** for the space–time smooth mollified periodic
Hopf–Lax function: for continuous `f`, `0 < r < a / 2`, `t ≥ a`, and every
`x : EuclideanSpace ℝ (Fin d)`,
`∂_t u_r(t, x) + (1 / 2) * ‖∇_x u_r(t, x)‖^2 ≤ 0`. -/
theorem deriv_add_half_norm_gradient_sq_torusHopfLaxMollify_le_zero {d : ℕ}
    {f : EuclideanTorus d → ℝ} (hf : Continuous f) {a r : ℝ} (hr : 0 < r) (hra : r < a / 2)
    {t : ℝ} (ht : a ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ torusHopfLaxMollify f r s x) t +
      (1 / 2) * ‖∇ (fun y ↦ torusHopfLaxMollify f r t y) x‖ ^ 2 ≤ 0 := by
  have : 0 < a := by linarith
  have hbdd : BddBelow (Set.range (f ∘ euclideanTorusMk d)) := by
    obtain ⟨m, hm⟩ := (isCompact_range hf).bddBelow
    exact ⟨m, forall_mem_range.2 fun y ↦ hm (mem_range_self _)⟩
  let g := ∇ (fun y ↦ torusHopfLaxMollify f r t y) x
  have hdir : fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x) (1, g) ≤
      (1 / 2) * ‖g‖ ^ 2 := by
    have heq : Function.uncurry (torusHopfLaxMollify f r) =
        ((torusHopfLaxBump hr).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          torusHopfLaxRaw f) := by
      ext ⟨s, y⟩
      exact torusHopfLaxMollify_of_pos_raw f hr s y
    rw [heq]
    refine ((torusHopfLaxBump hr).hasCompactSupport_normed
        (μ := volume)).fderiv_convolution_left_apply_le
      (torusHopfLaxBump hr).contDiff_normed
      (torusHopfLaxBump hr).nonneg_normed (torusHopfLaxBump hr).integral_normed
      (locallyIntegrable_torusHopfLaxRaw hf) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) z hz
    rw [(torusHopfLaxBump hr).support_normed_eq, mem_ball_zero_iff] at hz
    have hz1 : |z.1| < r := by
      have hfst : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
      rw [Real.norm_eq_abs] at hfst
      exact hfst.trans_lt hz
    have htz_pos : 0 < t - z.1 := by
      have : |z.1| < a / 2 := hz1.trans hra
      have hza := (abs_lt.1 this).2
      linarith
    have htzs_pos : 0 < t - z.1 + s := by linarith
    have hmax1 : max ((t, x) - z).1 0 = t - z.1 := by
      change max (t - z.1) 0 = t - z.1
      exact max_eq_left htz_pos.le
    have hmax2 : max ((t, x) - z + s • (1, g)).1 0 = t - z.1 + s := by
      change max (t - z.1 + s * 1) 0 = t - z.1 + s
      rw [mul_one, max_eq_left htzs_pos.le]
    rw [torusHopfLaxRaw, torusHopfLaxRaw, hmax1, hmax2, hopfLax_norm_sq_eq_rpow,
      hopfLax_norm_sq_eq_rpow]
    have hsub := TauCeti.hopfLax_norm_rpow_add_add_smul_le (E := EuclideanSpace ℝ (Fin d))
      (p := 2) (by norm_num) hbdd (by positivity : 0 < 2 * (t - z.1))
      (by positivity : 0 ≤ 2 * s) (x - z.2) ((1 / 2 : ℝ) • g)
    have htime : 2 * (t - z.1) + 2 * s = 2 * (t - z.1 + s) := by ring
    have hspace : x - z.2 + (2 * s) • ((1 / 2 : ℝ) • g) = ((t, x) - z + s • (1, g)).2 := by
      simp [smul_smul]; ring_nf
    have hcost : 2 * s * ‖(1 / 2 : ℝ) • g‖ ^ (2 : ℝ) = s * ((1 / 2) * ‖g‖ ^ 2) := by
      rw [Real.rpow_two, norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    rw [htime, hspace, hcost] at hsub
    exact hsub
  have hsplit : fderiv ℝ (Function.uncurry (torusHopfLaxMollify f r)) (t, x) (1, g) =
      deriv (fun s ↦ torusHopfLaxMollify f r s x) t + ‖g‖ ^ 2 := by
    have h1g : ((1 : ℝ), g) = (1, 0) + (0, g) := by ext <;> simp
    rw [h1g, map_add, ← deriv_torusHopfLaxMollify_eq_fderiv hf r t x,
      ← inner_gradient_torusHopfLaxMollify_eq_fderiv hf r t x g,
      real_inner_self_eq_norm_sq]
  linarith

/-- Uniform convergence of `torusHopfLaxMollify f r t x` to `torusHopfLax f t (mk x)` as
`r → 0⁺` on `Icc a b ×ˢ Set.univ` for continuous `f` and `0 < a`. -/
theorem tendstoUniformlyOn_torusHopfLaxMollify {d : ℕ} {f : EuclideanTorus d → ℝ}
    (hf : Continuous f) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TendstoUniformlyOn (fun r ↦ Function.uncurry (torusHopfLaxMollify f r))
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ torusHopfLax f q.1 (euclideanTorusMk d q.2))
      (𝓝[>] 0) (Icc a b ×ˢ Set.univ) := by
  have hcont_tor : ContinuousOn (fun q : ℝ × EuclideanTorus d ↦ torusHopfLax f q.1 q.2)
      (Icc (a / 2) (b + a / 2) ×ˢ Set.univ) :=
    (continuousOn_torusHopfLax hf).mono fun q hq ↦ by
      have ha2 : 0 < a / 2 := half_pos ha
      exact ha2.trans_le hq.1.1
  have hcomp_tor : IsCompact (Icc (a / 2) (b + a / 2) ×ˢ (Set.univ : Set (EuclideanTorus d))) :=
    isCompact_Icc.prod isCompact_univ
  have huc_tor : UniformContinuousOn (fun q : ℝ × EuclideanTorus d ↦ torusHopfLax f q.1 q.2)
      (Icc (a / 2) (b + a / 2) ×ˢ Set.univ) :=
    hcomp_tor.uniformContinuousOn_of_continuous hcont_tor
  have hmk_lip : LipschitzWith 1 (euclideanTorusMk d) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, euclideanTorusMk_apply, NNReal.coe_one, one_mul]
      exact QuotientAddGroup.norm_mk_le_norm
  have hmap_uc : UniformContinuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (q.1, euclideanTorusMk d q.2)) :=
    uniformContinuous_fst.prodMk (hmk_lip.uniformContinuous.comp uniformContinuous_snd)
  have huc_raw : UniformContinuousOn (torusHopfLaxRaw f)
      (Icc (a / 2) (b + a / 2) ×ˢ Set.univ) := by
    have huc_comp : UniformContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          torusHopfLax f q.1 (euclideanTorusMk d q.2))
        (Icc (a / 2) (b + a / 2) ×ˢ Set.univ) :=
      huc_tor.comp hmap_uc.uniformContinuousOn fun q hq ↦ by
        simpa [Set.mem_prod] using hq.1
    refine huc_comp.congr fun q hq ↦ ?_
    have hq_pos : 0 < q.1 := (half_pos ha).trans_le hq.1.1
    exact (torusHopfLaxRaw_of_pos f hq_pos).symm
  have hraw_meas : AEStronglyMeasurable (torusHopfLaxRaw f) volume :=
    (locallyIntegrable_torusHopfLaxRaw hf).aestronglyMeasurable
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.1 huc_raw (ε / 2) (half_pos hε)
  set δ : ℝ := min η (a / 2)
  have hδ : 0 < δ := lt_min hη (half_pos ha)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩ q hq
  have hq_pos : 0 < q.1 := ha.trans_le hq.1.1
  rw [Function.uncurry_apply_pair, torusHopfLaxMollify_of_pos_raw f hr0,
    ← torusHopfLaxRaw_of_pos f hq_pos, dist_comm]
  refine ((torusHopfLaxBump hr0).dist_normed_convolution_le (μ := volume) hraw_meas
    fun q' hq' ↦ ?_).trans_lt (half_lt_self hε)
  rw [mem_ball] at hq'
  have hq'_mem : q' ∈ Icc (a / 2) (b + a / 2) ×ˢ Set.univ := by
    have h1 : dist q'.1 q.1 < a / 2 :=
      (le_max_left _ _).trans_lt (hq'.trans_le (hrδ.le.trans (min_le_right _ _)))
    rw [Real.dist_eq, abs_lt] at h1
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩
  have hq_mem : q ∈ Icc (a / 2) (b + a / 2) ×ˢ Set.univ :=
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩
  have hq'_lt : dist q' q < η := hq'.trans_le (hrδ.le.trans (min_le_left _ _))
  exact (hη_uc q' hq'_mem q hq_mem hq'_lt).le

end SpaceTimeMollification

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section ConcreteChecks

/-- Concrete $1$-dimensional torus diameter bound: `dist x y ≤ 1 / 2` on
`Dynamics.EuclideanTorus 1`. -/
theorem dist_euclideanTorus_one_le_half (x y : EuclideanTorus 1) :
    dist x y ≤ 1 / 2 := by
  simpa using dist_euclideanTorus_le_half_sqrt 1 x y

/-- Sharpness of `PaperLib.ProbabilityTheory.dist_euclideanTorus_le_half_sqrt` in dimension $1$: the
antipodal point `euclideanTorusMk 1 (WithLp.toLp 2 (fun _ ↦ 1 / 2))` has distance `1 / 2` from `0`.
-/
theorem dist_zero_euclideanTorusMk_half_one :
    dist (0 : EuclideanTorus 1)
      (euclideanTorusMk 1 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))) = 1 / 2 := by
  set y₀ := euclideanTorusMk 1 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))
  refine le_antisymm (dist_euclideanTorus_one_le_half 0 y₀) ?_
  rw [dist_zero_left]
  refine QuotientAddGroup.le_norm_iff.2 fun m hm ↦ ?_
  have hsub : m - WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ euclideanIntLattice 1 :=
    euclideanTorusMk_eq_iff.1 (by simpa [y₀, euclideanTorusMk_apply] using hm)
  obtain ⟨k, hk⟩ := hsub
  have hk0 : (k 0 : ℝ) = m.ofLp 0 - 1 / 2 := by
    simpa [euclideanIntCastHom_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hk
  have habs : (1 / 2 : ℝ) ≤ |m.ofLp 0| := by
    have hk_ne : (k 0 : ℝ) + 1 / 2 = m.ofLp 0 := by linarith
    rw [← hk_ne]
    rcases le_or_gt (0 : ℤ) (k 0) with hkpos | hkneg
    · have hkreal : (0 : ℝ) ≤ k 0 := by exact_mod_cast hkpos
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hkreal : (k 0 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
      rw [abs_of_nonpos (by linarith)]
      linarith
  calc (1 / 2 : ℝ) ≤ |m.ofLp 0| := habs
    _ = ‖m.ofLp 0‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖m‖ := PiLp.norm_apply_le m 0

/-- Constant initial data is preserved by `PaperLib.ProbabilityTheory.torusHopfLax` for all
`0 ≤ t`. -/
theorem torusHopfLax_const {d : ℕ} (c t : ℝ) (ht : 0 ≤ t) (z : EuclideanTorus d) :
    torusHopfLax (fun _ ↦ c) t z = c := by
  rw [torusHopfLax_def, hopfLax_norm_sq_eq_rpow]
  refine le_antisymm ?_ ?_
  · exact TauCeti.hopfLax_norm_rpow_le_self (p := 2) two_ne_zero
      ⟨c, forall_mem_range.2 fun _ ↦ le_rfl⟩ (by positivity) (Quotient.out z)
  · simpa using TauCeti.add_mul_le_hopfLax (φ := (fun _ : EuclideanTorus d ↦ c) ∘
      euclideanTorusMk d) (m := c) (l := 0) (fun _ ↦ le_rfl)
      (fun w ↦ Real.rpow_nonneg (norm_nonneg w) 2) (by positivity) (Quotient.out z)

/-- Constant initial data is preserved by `PaperLib.ProbabilityTheory.torusHopfLaxMollify` for
`0 < r`. -/
theorem torusHopfLaxMollify_const {d : ℕ} (c : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusHopfLaxMollify (fun _ ↦ c) r t x = c := by
  rw [torusHopfLaxMollify_of_pos_raw _ hr]
  have hraw : torusHopfLaxRaw (fun _ : EuclideanTorus d ↦ c) = fun _ ↦ c := by
    ext ⟨s, y⟩
    by_cases hs : 0 < s
    · rw [torusHopfLaxRaw_of_pos _ hs, torusHopfLax_const c s hs.le]
    · rw [torusHopfLaxRaw_of_nonpos _ (not_lt.1 hs), ciInf_const]
  rw [hraw]
  exact (torusHopfLaxBump hr).normed_convolution_eq_right (μ := volume) fun _ _ ↦ rfl

end ConcreteChecks

end PaperLib.ProbabilityTheory
