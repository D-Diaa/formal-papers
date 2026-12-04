/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Probability.LogSobolev.Gaussian

/-!
# Gaussian Frobenius Norm and Distance Exponential-Moment Bounds

Establishes integrability, exponential-moment lower bounds, and set-distance continuity and
exponential-moment bounds for matrix Frobenius norms and Frobenius distances under i.i.d.
standard Gaussian product measures, under standard Lean axioms.

## Main declarations

* `PaperLib.ProbabilityTheory.integrable_exp_frobNorm_gaussian`: integrability of
  `H ↦ exp(a ‖H‖_F)` for all `a : ℝ` under i.i.d. standard Gaussian entries.
* `PaperLib.ProbabilityTheory.one_le_integral_exp_frobNorm_gaussian`: lower bound
  `1 ≤ 𝔼[exp(a ‖H‖_F)]` for `a ≥ 0` and i.i.d. standard Gaussian entries.
* `PaperLib.ProbabilityTheory.exp_half_sq_le_integral_exp_frobNorm_gaussian`: lower bound
  `exp(a^2 / 2) ≤ 𝔼[exp(a ‖H‖_F)]` for `δ, d > 0` and `a ≥ 0`.
* `PaperLib.ProbabilityTheory.continuous_inf_frobDist`: continuity of `G ↦ dist_F(G, S)` for
  any matrix set `S ⊆ ℝ^{m × d}`.
* `PaperLib.ProbabilityTheory.integral_exp_neg_inf_frobDist_le_one`: upper bound
  `𝔼[exp(-a dist_F(G, S))] ≤ 1` for `a ≥ 0` and any set `S ⊆ ℝ^{m × d}`.
* `PaperLib.ProbabilityTheory.integral_exp_neg_inf_frobDist_univ`: exact evaluation
  `𝔼[exp(-a dist_F(G, Set.univ))] = 1` for all `a : ℝ`.

## References

* Michel Talagrand, *Upper and Lower Bounds for Stochastic Processes*, Springer, 2014,
  DOI `10.1007/978-3-642-54075-2`.
* Roman Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  DOI `10.1017/9781108231596`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma norm_euclideanSpace_prod_eq {α β : Type*} [Fintype α] [Fintype β]
    (x : EuclideanSpace ℝ (α × β)) :
    ‖x‖ = Real.sqrt (∑ i : α, ∑ j : β, x.ofLp (i, j) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp [Real.norm_eq_abs, sq_abs]

private lemma lipschitzWith_frobNorm (δ d : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin δ × Fin d) ↦
      Real.sqrt (∑ r : Fin δ, ∑ j : Fin d, x.ofLp (r, j) ^ 2)) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin δ × Fin d) ↦
      Real.sqrt (∑ r : Fin δ, ∑ j : Fin d, x.ofLp (r, j) ^ 2)) = fun x ↦ ‖x‖ := by
    ext x
    exact (norm_euclideanSpace_prod_eq x).symm
  rw [hfun]
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul]
    exact (dist_norm_norm_le x y).trans_eq (dist_eq_norm x y)

/-- For every `a : ℝ` and i.i.d. standard Gaussian matrix `H : Fin δ × Fin d → ℝ`, the
exponential Frobenius norm `H ↦ exp(a ‖H‖_F)` is integrable. -/
public theorem integrable_exp_frobNorm_gaussian {δ d : ℕ} (a : ℝ) :
    Integrable (fun H : Fin δ × Fin d → ℝ ↦
      Real.exp (a * Real.sqrt (∑ r : Fin δ, ∑ j : Fin d, H (r, j) ^ 2)))
      (Measure.pi fun _ : Fin δ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  let μ : Measure (Fin δ × Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let f : (Fin δ × Fin d → ℝ) → ℝ := fun H ↦
    Real.sqrt (∑ r : Fin δ, ∑ j : Fin d, H (r, j) ^ 2)
  have hsub : HasSubgaussianMGF (fun H ↦ f H - ∫ Y, f Y ∂μ) (1 ^ 2) μ :=
    hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith (lipschitzWith_frobNorm δ d)
  have hexp : Integrable (fun H ↦ Real.exp (a * (f H - ∫ Y, f Y ∂μ))) μ := by
    have hmem : a ∈ integrableExpSet (fun H ↦ f H - ∫ Y, f Y ∂μ) μ := by
      rw [hsub.integrableExpSet_eq_univ]
      trivial
    exact hmem
  have heq : (fun H ↦ Real.exp (a * f H)) =
      fun H ↦ Real.exp (a * ∫ Y, f Y ∂μ) * Real.exp (a * (f H - ∫ Y, f Y ∂μ)) := by
    ext H
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact hexp.const_mul _

/-- For any `a ≥ 0` and i.i.d. standard Gaussian matrix `H : Fin δ × Fin d → ℝ`, the exponential
moment `𝔼[exp(a ‖H‖_F)]` is at least `1`. -/
public theorem one_le_integral_exp_frobNorm_gaussian {δ d : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ ∫ H : Fin δ × Fin d → ℝ,
      Real.exp (a * Real.sqrt (∑ r : Fin δ, ∑ j : Fin d, H (r, j) ^ 2))
      ∂(Measure.pi fun _ : Fin δ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  let μ : Measure (Fin δ × Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have h1 : (1 : ℝ) = ∫ _ : Fin δ × Fin d → ℝ, (1 : ℝ) ∂μ := by
    simp [integral_const, probReal_univ]
  rw [h1]
  refine integral_mono (integrable_const 1) (integrable_exp_frobNorm_gaussian a) fun H ↦ ?_
  exact Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))

/-- For `δ, d > 0`, `a ≥ 0`, and i.i.d. standard Gaussian matrix `H : Fin δ × Fin d → ℝ`, the
exponential moment `𝔼[exp(a ‖H‖_F)]` is at least `exp(a ^ 2 / 2)`. -/
public theorem exp_half_sq_le_integral_exp_frobNorm_gaussian {δ d : ℕ}
    (hδ : 0 < δ) (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (a ^ 2 / 2) ≤
      ∫ H : Fin δ × Fin d → ℝ,
        Real.exp (a * Real.sqrt (∑ r : Fin δ, ∑ j : Fin d, H (r, j) ^ 2))
        ∂(Measure.pi fun _ : Fin δ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  let μH : Measure (Fin δ × Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let p₀ : Fin δ × Fin d := (⟨0, hδ⟩, ⟨0, hd⟩)
  have hmgf : mgf (Function.eval p₀) μH a = Real.exp (a ^ 2 / 2) := by
    rw [← mgf_id_map (measurable_pi_apply p₀).aemeasurable,
      (measurePreserving_eval _ p₀).map_eq, mgf_id_gaussianReal]
    simp
  have hint₀ : Integrable (fun H : Fin δ × Fin d → ℝ ↦ Real.exp (a * H p₀)) μH :=
    mgf_pos_iff.mp (by rw [hmgf]; positivity)
  have hpt : ∀ H : Fin δ × Fin d → ℝ,
      Real.exp (a * H p₀) ≤
        Real.exp (a * Real.sqrt (∑ r : Fin δ, ∑ j : Fin d, H (r, j) ^ 2)) := by
    intro H
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) ha)
    calc
      H p₀ ^ 2 ≤ ∑ j : Fin d, H (p₀.1, j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (H (p₀.1, j))) (Finset.mem_univ p₀.2)
      _ ≤ ∑ r : Fin δ, ∑ j : Fin d, H (r, j) ^ 2 :=
        Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (H (r, j)))
          (Finset.mem_univ p₀.1)
  calc
    Real.exp (a ^ 2 / 2) = ∫ H : Fin δ × Fin d → ℝ, Real.exp (a * H p₀) ∂μH := hmgf.symm
    _ ≤ ∫ H : Fin δ × Fin d → ℝ,
        Real.exp (a * Real.sqrt (∑ r : Fin δ, ∑ j : Fin d, H (r, j) ^ 2)) ∂μH :=
      integral_mono hint₀ (integrable_exp_frobNorm_gaussian a) hpt

private lemma inf_frobDist_nonneg {m d : ℕ} (S : Set (Matrix (Fin m) (Fin d) ℝ))
    (G : Fin m × Fin d → ℝ) :
    0 ≤ sInf {r : ℝ | ∃ Q ∈ S,
      r = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (G (i, j) - Q i j) ^ 2)} :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Real.sqrt_nonneg _

/-- For any set `S : Set (Matrix (Fin m) (Fin d) ℝ)`, the Frobenius infimal distance
`G ↦ dist_F(G, S)` is continuous on `Fin m × Fin d → ℝ`. -/
public theorem continuous_inf_frobDist {m d : ℕ} (S : Set (Matrix (Fin m) (Fin d) ℝ)) :
    Continuous (fun G : Fin m × Fin d → ℝ ↦
      sInf {r : ℝ | ∃ Q ∈ S,
        r = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (G (i, j) - Q i j) ^ 2)}) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hzero : (fun G : Fin m × Fin d → ℝ ↦
        sInf {r : ℝ | ∃ Q ∈ (∅ : Set (Matrix (Fin m) (Fin d) ℝ)),
          r = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (G (i, j) - Q i j) ^ 2)}) = fun _ ↦ 0 := by
      ext G
      simp
    rw [hzero]
    exact continuous_const
  · let toEuc : (Fin m × Fin d → ℝ) → EuclideanSpace ℝ (Fin m × Fin d) :=
      WithLp.toLp 2
    let matToEuc (Q : Matrix (Fin m) (Fin d) ℝ) : EuclideanSpace ℝ (Fin m × Fin d) :=
      toEuc fun p ↦ Q p.1 p.2
    let S' : Set (EuclideanSpace ℝ (Fin m × Fin d)) := matToEuc '' S
    have heq : (fun G : Fin m × Fin d → ℝ ↦
        sInf {r : ℝ | ∃ Q ∈ S,
          r = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (G (i, j) - Q i j) ^ 2)}) =
        fun G ↦ Metric.infDist (toEuc G) S' := by
      ext G
      have hset : {r : ℝ | ∃ Q ∈ S,
          r = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (G (i, j) - Q i j) ^ 2)} =
          Set.range (fun y : S' ↦ dist (toEuc G) y.1) := by
        ext r
        constructor
        · rintro ⟨Q, hQ, rfl⟩
          refine ⟨⟨matToEuc Q, ⟨Q, hQ, rfl⟩⟩, ?_⟩
          dsimp only
          rw [dist_eq_norm, norm_euclideanSpace_prod_eq]
          rfl
        · rintro ⟨⟨_, ⟨Q, hQ, rfl⟩⟩, rfl⟩
          refine ⟨Q, hQ, ?_⟩
          dsimp only
          rw [dist_eq_norm, norm_euclideanSpace_prod_eq]
          rfl
      rw [hset, Metric.infDist_eq_iInf]
      rfl
    rw [heq]
    have htoEuc : Continuous toEuc :=
      (WithLp.linearEquiv 2 ℝ (Fin m × Fin d → ℝ)).symm.continuous_of_finiteDimensional
    exact (Metric.continuous_infDist_pt (s := S')).comp htoEuc

/-- For any set `S : Set (Matrix (Fin m) (Fin d) ℝ)` and `a ≥ 0`, the negative exponential
moment `𝔼[exp(-a dist_F(G, S))]` under an i.i.d. standard Gaussian matrix
`G : Fin m × Fin d → ℝ` is at most `1`. -/
public theorem integral_exp_neg_inf_frobDist_le_one {m d : ℕ}
    (S : Set (Matrix (Fin m) (Fin d) ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    ∫ G : Fin m × Fin d → ℝ,
      Real.exp (-a * sInf {r : ℝ | ∃ Q ∈ S,
        r = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (G (i, j) - Q i j) ^ 2)})
      ∂(Measure.pi fun _ : Fin m × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) ≤ 1 := by
  let μ : Measure (Fin m × Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let f : (Fin m × Fin d → ℝ) → ℝ := fun G ↦
    Real.exp (-a * sInf {r : ℝ | ∃ Q ∈ S,
      r = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (G (i, j) - Q i j) ^ 2)})
  have hle : ∀ G, f G ≤ 1 := fun G ↦
    Real.exp_le_one_iff.mpr (by nlinarith [inf_frobDist_nonneg S G])
  have hcont : Continuous f :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_inf_frobDist S))
  have hint : Integrable f μ :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun G ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle G)
  calc
    ∫ G, f G ∂μ ≤ ∫ _ : Fin m × Fin d → ℝ, (1 : ℝ) ∂μ :=
      integral_mono hint (integrable_const 1) hle
    _ = 1 := by simp [integral_const, probReal_univ]

/-- For `S = Set.univ` and any `a : ℝ`, the exponential moment `𝔼[exp(-a dist_F(G, Set.univ))]`
under an i.i.d. standard Gaussian matrix `G : Fin m × Fin d → ℝ` equals `1`. -/
public theorem integral_exp_neg_inf_frobDist_univ {m d : ℕ} (a : ℝ) :
    ∫ G : Fin m × Fin d → ℝ,
      Real.exp (-a * sInf {r : ℝ | ∃ Q ∈ (Set.univ : Set (Matrix (Fin m) (Fin d) ℝ)),
        r = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (G (i, j) - Q i j) ^ 2)})
      ∂(Measure.pi fun _ : Fin m × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) = 1 := by
  have hpt : ∀ G : Fin m × Fin d → ℝ,
      sInf {r : ℝ | ∃ Q ∈ (Set.univ : Set (Matrix (Fin m) (Fin d) ℝ)),
        r = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (G (i, j) - Q i j) ^ 2)} = 0 := by
    intro G
    refine le_antisymm ?_ (inf_frobDist_nonneg Set.univ G)
    refine csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Real.sqrt_nonneg _⟩ ?_
    exact ⟨Matrix.of fun i j ↦ G (i, j), Set.mem_univ _, by simp⟩
  have hint_eq : (∫ G : Fin m × Fin d → ℝ,
      Real.exp (-a * sInf {r : ℝ | ∃ Q ∈ (Set.univ : Set (Matrix (Fin m) (Fin d) ℝ)),
        r = Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (G (i, j) - Q i j) ^ 2)})
      ∂(Measure.pi fun _ : Fin m × Fin d ↦ (gaussianReal 0 1 : Measure ℝ))) =
      ∫ _ : Fin m × Fin d → ℝ, (1 : ℝ)
      ∂(Measure.pi fun _ : Fin m × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    simp_rw [hpt]
    simp
  rw [hint_eq]
  simp [integral_const, probReal_univ]

end PaperLib.ProbabilityTheory
