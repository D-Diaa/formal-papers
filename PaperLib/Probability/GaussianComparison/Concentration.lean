module

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.GaussianComparison.CGMT

import PaperLib.Probability.Concentration.PoincareExponential
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic

/-!
# Sub-Exponential Gaussian Poincaré Concentration for CGMT Programs

This module establishes centered two-sided sub-gamma moment-generating control, $L^p$ and $L^1$
integrability, and sub-exponential Gaussian Poincaré tail concentration for `gordonPrimalVal` and
`gordonAuxVal`, together with CGMT concentration transfer around the auxiliary expectation.

## Main declarations

* `ProbabilityTheory.hasTwoSidedSubGammaMGF_gordonPrimalVal_sub_integral`,
  `ProbabilityTheory.hasTwoSidedSubGammaMGF_gordonAuxVal_sub_integral`: centered two-sided
  sub-gamma MGF control under `stdGaussianMatrix` and the decoupled product Gaussian law.
* `ProbabilityTheory.gordonPrimalVal_memLp`, `ProbabilityTheory.gordonAuxVal_memLp`,
  `ProbabilityTheory.integrable_gordonPrimalVal`,
  `ProbabilityTheory.integrable_gordonAuxVal`: $L^p$ and $L^1$ integrability on nonempty compact
  sets.
* `ProbabilityTheory.mgf_gordonPrimalVal_sub_integral_le`,
  `ProbabilityTheory.mgf_gordonAuxVal_sub_integral_le`,
  `ProbabilityTheory.measureReal_abs_gordonPrimalVal_sub_integral_ge_le`,
  `ProbabilityTheory.measureReal_abs_gordonPrimalVal_sub_integral_gt_le`,
  `ProbabilityTheory.measureReal_abs_gordonAuxVal_sub_integral_ge_le`,
  `ProbabilityTheory.measureReal_abs_gordonAuxVal_sub_integral_gt_le`: explicit MGF and
  Bernstein-type tail concentration around the mean.
* `ProbabilityTheory.gordonPrimalVal_eq_const_of_mul_eq_zero`,
  `ProbabilityTheory.gordonAuxVal_eq_const_of_mul_eq_zero`: constant-value collapse when
  `R_x * R_y = 0`.
* `ProbabilityTheory.cgmt_measureReal_abs_sub_integral_gt_le`,
  `ProbabilityTheory.cgmt_measureReal_abs_sub_integral_ge_le`: CGMT concentration transfer for
  `gordonPrimalVal` around the auxiliary expectation.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section PoincareConcentration

private def toEuclideanPair {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim p.1 p.2)

private lemma measurePreserving_toEuclideanPair (m n : ℕ) :
    MeasurePreserving (toEuclideanPair (m := m) (n := n))
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
      (stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin n))) := by
  have h1 : MeasurePreserving (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Sum.elim p.1 p.2)
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
      (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1) := by
    convert MeasurePreserving.symm _
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1)) using 1
    funext ⟨g, h⟩ s; cases s <;> rfl
  have h2 : MeasurePreserving
      (WithLp.toLp 2 : (Fin m ⊕ Fin n → ℝ) → EuclideanSpace ℝ (Fin m ⊕ Fin n))
      (Measure.pi fun _ : Fin m ⊕ Fin n ↦ gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin n))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact h2.comp h1

private lemma integral_primal_eq_stdGaussian {m n : ℕ}
    (S_x : Set (EuclideanSpace ℝ (Fin n))) (S_y : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hint : Integrable
      (fun W : EuclideanSpace ℝ (Fin m × Fin n) ↦
        gordonPrimalVal S_x S_y ψ (Matrix.of fun i j ↦ W (i, j)))
      (stdGaussian (EuclideanSpace ℝ (Fin m × Fin n)))) :
    ∫ W : EuclideanSpace ℝ (Fin m × Fin n),
        gordonPrimalVal S_x S_y ψ (Matrix.of fun i j ↦ W (i, j))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))) =
      ∫ G, gordonPrimalVal S_x S_y ψ G ∂(TauCeti.Probability.stdGaussianMatrix m n) := by
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix m n
  rw [← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hint.aestronglyMeasurable)]
  refine integral_congr_ae (.of_forall fun G ↦ congrArg _ ?_)
  ext i j; rfl

private lemma integral_aux_eq_stdGaussian {m n : ℕ}
    (S_x : Set (EuclideanSpace ℝ (Fin n))) (S_y : Set (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hint : Integrable
      (fun W : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
        gordonAuxVal S_x S_y ψ (fun i ↦ W (Sum.inl i)) (fun j ↦ W (Sum.inr j)))
      (stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin n)))) :
    ∫ W : EuclideanSpace ℝ (Fin m ⊕ Fin n),
        gordonAuxVal S_x S_y ψ (fun i ↦ W (Sum.inl i)) (fun j ↦ W (Sum.inr j))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin n))) =
      ∫ p, gordonAuxVal S_x S_y ψ p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
  have hmp := measurePreserving_toEuclideanPair m n
  rw [← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hint.aestronglyMeasurable)]
  rfl

/-- Centered `gordonPrimalVal` has two-sided sub-gamma MGF with parameters
`(R_x ^ 2 * R_y ^ 2, R_x * R_y / 2)` under `stdGaussianMatrix m n`. -/
theorem hasTwoSidedSubGammaMGF_gordonPrimalVal_sub_integral {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y) :
    HasTwoSidedSubGammaMGF
      (fun G ↦ gordonPrimalVal S_x S_y ψ G -
        ∫ G', gordonPrimalVal S_x S_y ψ G' ∂(TauCeti.Probability.stdGaussianMatrix m n))
      (R_x ^ 2 * R_y ^ 2) (R_x * R_y / 2) (TauCeti.Probability.stdGaussianMatrix m n) := by
  let f : EuclideanSpace ℝ (Fin m × Fin n) → ℝ :=
    fun W ↦ gordonPrimalVal S_x S_y ψ (Matrix.of fun i j ↦ W (i, j))
  have hlip : LipschitzWith (R_x * R_y) f :=
    lipschitzWith_gordonPrimalVal hSx hSx_ne hSy hSy_ne hψ hRx hRy
  have hP : (stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))).PoincareInequality (1 : ℝ≥0) :=
    TauCeti.Probability.poincareInequality_stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))
  have hsg := hP.hasTwoSidedSubGammaMGF_sub_integral_of_lipschitzWith hlip
  have hint := hP.integrable_of_lipschitzWith hlip
  have hmp := TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix m n
  have hsg' := (hmp.map_eq ▸ hsg).of_map
    (ν := TauCeti.Probability.stdGaussianMatrix m n) hmp.measurable.aemeasurable
  rw [hmp.map_eq, integral_primal_eq_stdGaussian S_x S_y ψ hint] at hsg'
  have hparam₁ : 1 * (R_x * R_y) ^ 2 = R_x ^ 2 * R_y ^ 2 := by ring
  have hparam₂ : NNReal.sqrt 1 * (R_x * R_y) / 2 = R_x * R_y / 2 := by simp
  rw [hparam₁, hparam₂] at hsg'
  refine hsg'.congr (.of_forall fun G ↦ ?_)
  have hm : (Matrix.of fun i j ↦ WithLp.toLp 2 (fun p : Fin m × Fin n ↦ G p.1 p.2) (i, j)) = G := by
    ext i j; rfl
  simp [f, hm]

/-- Centered `gordonAuxVal` has two-sided sub-gamma MGF with parameters
`(2 * R_x ^ 2 * R_y ^ 2, NNReal.sqrt 2 * R_x * R_y / 2)` under the independent product Gaussian
law. -/
theorem hasTwoSidedSubGammaMGF_gordonAuxVal_sub_integral {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y) :
    HasTwoSidedSubGammaMGF
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ p.1 p.2 -
        ∫ q, gordonAuxVal S_x S_y ψ q.1 q.2
          ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)))
      (2 * R_x ^ 2 * R_y ^ 2) (NNReal.sqrt 2 * R_x * R_y / 2)
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
  let f : EuclideanSpace ℝ (Fin m ⊕ Fin n) → ℝ :=
    fun W ↦ gordonAuxVal S_x S_y ψ (fun i ↦ W (Sum.inl i)) (fun j ↦ W (Sum.inr j))
  have hlip : LipschitzWith (NNReal.sqrt 2 * R_x * R_y) f :=
    lipschitzWith_gordonAuxVal hSx hSx_ne hSy hSy_ne hψ hRx hRy
  have hP : (stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin n))).PoincareInequality (1 : ℝ≥0) :=
    TauCeti.Probability.poincareInequality_stdGaussian (EuclideanSpace ℝ (Fin m ⊕ Fin n))
  have hsg := hP.hasTwoSidedSubGammaMGF_sub_integral_of_lipschitzWith hlip
  have hint := hP.integrable_of_lipschitzWith hlip
  have hmp := measurePreserving_toEuclideanPair m n
  have hsg' := (hmp.map_eq ▸ hsg).of_map
    (ν := (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
    hmp.measurable.aemeasurable
  rw [hmp.map_eq, integral_aux_eq_stdGaussian S_x S_y ψ hint] at hsg'
  have hparam₁ : 1 * (NNReal.sqrt 2 * R_x * R_y) ^ 2 = 2 * R_x ^ 2 * R_y ^ 2 := by
    rw [one_mul, mul_pow, mul_pow, NNReal.sq_sqrt]
  have hparam₂ : NNReal.sqrt 1 * (NNReal.sqrt 2 * R_x * R_y) / 2 =
      NNReal.sqrt 2 * R_x * R_y / 2 := by simp
  rw [hparam₁, hparam₂] at hsg'
  exact hsg'.congr (.of_forall fun p ↦ rfl)

/-- `gordonPrimalVal` belongs to `L^p(stdGaussianMatrix m n)` for every finite `p : ℝ≥0`. -/
theorem gordonPrimalVal_memLp {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) (p : ℝ≥0) :
    MemLp (gordonPrimalVal S_x S_y ψ) p (TauCeti.Probability.stdGaussianMatrix m n) := by
  obtain ⟨R_x', hRx'⟩ := hSx.isBounded.subset_closedBall 0
  obtain ⟨R_y', hRy'⟩ := hSy.isBounded.subset_closedBall 0
  have hRx : S_x ⊆ Metric.closedBall 0 (Real.toNNReal R_x' : ℝ) :=
    hRx'.trans (Metric.closedBall_subset_closedBall (Real.le_coe_toNNReal _))
  have hRy : S_y ⊆ Metric.closedBall 0 (Real.toNNReal R_y' : ℝ) :=
    hRy'.trans (Metric.closedBall_subset_closedBall (Real.le_coe_toNNReal _))
  have hsg := hasTwoSidedSubGammaMGF_gordonPrimalVal_sub_integral
    hSx hSx_ne hSy hSy_ne hψ hRx hRy
  have hmem := (hsg.memLp p).add (memLp_const
    (∫ G', gordonPrimalVal S_x S_y ψ G' ∂(TauCeti.Probability.stdGaussianMatrix m n)))
  exact hmem.ae_eq (.of_forall fun G ↦ sub_add_cancel _ _)

/-- `gordonAuxVal` belongs to `L^p` under the independent product Gaussian law for every finite
`p : ℝ≥0`. -/
theorem gordonAuxVal_memLp {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) (p : ℝ≥0) :
    MemLp (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ q.1 q.2) p
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
  obtain ⟨R_x', hRx'⟩ := hSx.isBounded.subset_closedBall 0
  obtain ⟨R_y', hRy'⟩ := hSy.isBounded.subset_closedBall 0
  have hRx : S_x ⊆ Metric.closedBall 0 (Real.toNNReal R_x' : ℝ) :=
    hRx'.trans (Metric.closedBall_subset_closedBall (Real.le_coe_toNNReal _))
  have hRy : S_y ⊆ Metric.closedBall 0 (Real.toNNReal R_y' : ℝ) :=
    hRy'.trans (Metric.closedBall_subset_closedBall (Real.le_coe_toNNReal _))
  have hsg := hasTwoSidedSubGammaMGF_gordonAuxVal_sub_integral
    hSx hSx_ne hSy hSy_ne hψ hRx hRy
  have hmem := (hsg.memLp p).add (memLp_const
    (∫ q, gordonAuxVal S_x S_y ψ q.1 q.2
      ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))))
  exact hmem.ae_eq (.of_forall fun q ↦ sub_add_cancel _ _)

/-- `gordonPrimalVal` is integrable under `stdGaussianMatrix m n`. -/
theorem integrable_gordonPrimalVal {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) :
    Integrable (gordonPrimalVal S_x S_y ψ) (TauCeti.Probability.stdGaussianMatrix m n) :=
  (gordonPrimalVal_memLp hSx hSx_ne hSy hSy_ne hψ 1).integrable le_rfl

/-- `gordonAuxVal` is integrable under the independent product Gaussian law. -/
theorem integrable_gordonAuxVal {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y)) :
    Integrable (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ q.1 q.2)
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
  (gordonAuxVal_memLp hSx hSx_ne hSy hSy_ne hψ 1).integrable le_rfl

/-- Centered sub-exponential moment-generating bound for `gordonPrimalVal` whenever
`R_x * R_y * |t| < 2`. -/
theorem mgf_gordonPrimalVal_sub_integral_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    {t : ℝ} (ht : (R_x : ℝ) * (R_y : ℝ) * |t| < 2) :
    mgf (fun G ↦ gordonPrimalVal S_x S_y ψ G -
        ∫ G', gordonPrimalVal S_x S_y ψ G' ∂(TauCeti.Probability.stdGaussianMatrix m n))
      (TauCeti.Probability.stdGaussianMatrix m n) t ≤
      Real.exp ((R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 * t ^ 2 /
        (2 * (1 - (1 / 2 : ℝ) * (R_x : ℝ) * (R_y : ℝ) * |t|))) := by
  have hsg := hasTwoSidedSubGammaMGF_gordonPrimalVal_sub_integral
    hSx hSx_ne hSy hSy_ne hψ hRx hRy
  have hct : ((R_x * R_y / 2 : ℝ≥0) : ℝ) * |t| < 1 := by push_cast; linarith
  refine (hsg.mgf_le hct).trans_eq ?_
  congr 1; push_cast; ring

/-- Centered sub-exponential moment-generating bound for `gordonAuxVal` whenever
`R_x * R_y * |t| < √2`. -/
theorem mgf_gordonAuxVal_sub_integral_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    {t : ℝ} (ht : (R_x : ℝ) * (R_y : ℝ) * |t| < √2) :
    mgf (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ gordonAuxVal S_x S_y ψ p.1 p.2 -
        ∫ q, gordonAuxVal S_x S_y ψ q.1 q.2
          ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)))
      ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) t ≤
      Real.exp (2 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 * t ^ 2 /
        (2 * (1 - (√2 / 2 : ℝ) * (R_x : ℝ) * (R_y : ℝ) * |t|))) := by
  have hsg := hasTwoSidedSubGammaMGF_gordonAuxVal_sub_integral
    hSx hSx_ne hSy hSy_ne hψ hRx hRy
  have hct : ((NNReal.sqrt 2 * R_x * R_y / 2 : ℝ≥0) : ℝ) * |t| < 1 := by
    push_cast
    have hmul : √2 * ((R_x : ℝ) * (R_y : ℝ) * |t|) < √2 * √2 :=
      mul_lt_mul_of_pos_left ht (Real.sqrt_pos.mpr two_pos)
    rw [Real.mul_self_sqrt two_pos.le] at hmul
    linarith
  refine (hsg.mgf_le hct).trans_eq ?_
  congr 1; push_cast; ring

/-- Two-sided sub-exponential Poincaré concentration around the expectation for `gordonPrimalVal`
(`≥ t`), when `0 ≤ t`. -/
theorem measureReal_abs_gordonPrimalVal_sub_integral_ge_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | t ≤ |gordonPrimalVal S_x S_y ψ G -
          ∫ G', gordonPrimalVal S_x S_y ψ G' ∂(TauCeti.Probability.stdGaussianMatrix m n)|} ≤
      2 * Real.exp (-t ^ 2 /
        (2 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 + (R_x : ℝ) * (R_y : ℝ) * t)) := by
  have hsg := hasTwoSidedSubGammaMGF_gordonPrimalVal_sub_integral
    hSx hSx_ne hSy hSy_ne hψ hRx hRy
  refine (hsg.measureReal_abs_ge_le ht).trans_eq ?_
  congr 2; push_cast; ring

/-- Two-sided sub-exponential Poincaré concentration around the expectation for `gordonPrimalVal`
(`> t`), when `0 ≤ t`. -/
theorem measureReal_abs_gordonPrimalVal_sub_integral_gt_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | t < |gordonPrimalVal S_x S_y ψ G -
          ∫ G', gordonPrimalVal S_x S_y ψ G' ∂(TauCeti.Probability.stdGaussianMatrix m n)|} ≤
      2 * Real.exp (-t ^ 2 /
        (2 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 + (R_x : ℝ) * (R_y : ℝ) * t)) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
    (measureReal_abs_gordonPrimalVal_sub_integral_ge_le
      hSx hSx_ne hSy hSy_ne hψ hRx hRy ht)

/-- Two-sided sub-exponential Poincaré concentration around the expectation for `gordonAuxVal`
(`≥ t`), when `0 ≤ t`. -/
theorem measureReal_abs_gordonAuxVal_sub_integral_ge_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | t ≤ |gordonAuxVal S_x S_y ψ p.1 p.2 -
          ∫ q, gordonAuxVal S_x S_y ψ q.1 q.2
            ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))|} ≤
      2 * Real.exp (-t ^ 2 /
        (4 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 + √2 * (R_x : ℝ) * (R_y : ℝ) * t)) := by
  have hsg := hasTwoSidedSubGammaMGF_gordonAuxVal_sub_integral
    hSx hSx_ne hSy hSy_ne hψ hRx hRy
  refine (hsg.measureReal_abs_ge_le ht).trans_eq ?_
  congr 2; push_cast; ring

/-- Two-sided sub-exponential Poincaré concentration around the expectation for `gordonAuxVal`
(`> t`), when `0 ≤ t`. -/
theorem measureReal_abs_gordonAuxVal_sub_integral_gt_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
        {p | t < |gordonAuxVal S_x S_y ψ p.1 p.2 -
          ∫ q, gordonAuxVal S_x S_y ψ q.1 q.2
            ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))|} ≤
      2 * Real.exp (-t ^ 2 /
        (4 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 + √2 * (R_x : ℝ) * (R_y : ℝ) * t)) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
    (measureReal_abs_gordonAuxVal_sub_integral_ge_le
      hSx hSx_ne hSy hSy_ne hψ hRx hRy ht)

/-- When `R_x * R_y = 0`, `gordonPrimalVal S_x S_y ψ G` equals `gordonMinMax S_x S_y ψ`
for every matrix `G`. -/
theorem gordonPrimalVal_eq_const_of_mul_eq_zero {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    (hRxy : R_x * R_y = 0) (G : Matrix (Fin m) (Fin n) ℝ) :
    gordonPrimalVal S_x S_y ψ G = gordonMinMax S_x S_y ψ := by
  have h := abs_gordonPrimalVal_sub_le hSx hSx_ne hSy hSy_ne hψ hRx hRy G 0
  rw [hRxy, zero_mul] at h
  have heq : gordonPrimalVal S_x S_y ψ G = gordonPrimalVal S_x S_y ψ 0 :=
    sub_eq_zero.mp (abs_nonpos_iff.mp h)
  rw [heq, gordonPrimalVal_def]
  simp [gordonMinMax_def]

/-- When `R_x * R_y = 0`, `gordonAuxVal S_x S_y ψ g h` equals `gordonMinMax S_x S_y ψ`
for all `(g, h)`. -/
theorem gordonAuxVal_eq_const_of_mul_eq_zero {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    {R_x R_y : ℝ} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    (hRxy : R_x * R_y = 0) (g : Fin m → ℝ) (h : Fin n → ℝ) :
    gordonAuxVal S_x S_y ψ g h = gordonMinMax S_x S_y ψ := by
  have hbd := abs_gordonAuxVal_sub_le hSx hSx_ne hSy hSy_ne hψ hRx hRy g 0 h 0
  rw [mul_assoc √2 R_x R_y, hRxy, mul_zero, zero_mul] at hbd
  have heq : gordonAuxVal S_x S_y ψ g h = gordonAuxVal S_x S_y ψ 0 0 :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hbd)
  rw [heq, gordonAuxVal_def]
  simp [gordonMinMax_def]

/-- **CGMT concentration transfer around the auxiliary expectation (strict inequality)**: for
nonempty compact convex sets $S_x \subseteq \overline{B}(0, R_x)$ and
$S_y \subseteq \overline{B}(0, R_y)$, jointly continuous convex--concave $\psi$, and $t \ge 0$,
$\mathbb{P}_G(|\Phi(G) - \mathbb{E}[\varphi]| > t) \le
4\exp(-t^2 / (4 R_x^2 R_y^2 + \sqrt{2}\,R_x R_y\,t))$. -/
theorem cgmt_measureReal_abs_sub_integral_gt_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    (hψ_conv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ ψ x y))
    (hψ_conc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ ψ x y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | t < |gordonPrimalVal S_x S_y ψ G -
          ∫ p, gordonAuxVal S_x S_y ψ p.1 p.2
            ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))|} ≤
      4 * Real.exp (-t ^ 2 /
        (4 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 + √2 * (R_x : ℝ) * (R_y : ℝ) * t)) := by
  let μ₀ := ∫ p, gordonAuxVal S_x S_y ψ p.1 p.2
    ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
  calc (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | t < |gordonPrimalVal S_x S_y ψ G - μ₀|}
      ≤ 2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
          {p | t < |gordonAuxVal S_x S_y ψ p.1 p.2 - μ₀|} :=
        cgmt_measureReal_abs_sub_gt_le hSx hSx_ne hSy hSy_ne hψ hψ_conv hψ_conc μ₀ t
    _ ≤ 2 * (2 * Real.exp (-t ^ 2 /
          (4 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 + √2 * (R_x : ℝ) * (R_y : ℝ) * t))) :=
        mul_le_mul_of_nonneg_left
          (measureReal_abs_gordonAuxVal_sub_integral_gt_le
            hSx hSx_ne hSy hSy_ne hψ hRx hRy ht)
          two_pos.le
    _ = 4 * Real.exp (-t ^ 2 /
          (4 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 + √2 * (R_x : ℝ) * (R_y : ℝ) * t)) := by ring

/-- **CGMT concentration transfer around the auxiliary expectation (weak inequality)**: for
nonempty compact convex sets $S_x \subseteq \overline{B}(0, R_x)$ and
$S_y \subseteq \overline{B}(0, R_y)$, jointly continuous convex--concave $\psi$, and $t \ge 0$,
$\mathbb{P}_G(|\Phi(G) - \mathbb{E}[\varphi]| \ge t) \le
4\exp(-t^2 / (4 R_x^2 R_y^2 + \sqrt{2}\,R_x R_y\,t))$. -/
theorem cgmt_measureReal_abs_sub_integral_ge_le {m n : ℕ}
    {S_x : Set (EuclideanSpace ℝ (Fin n))} {S_y : Set (EuclideanSpace ℝ (Fin m))}
    (hSx : IsCompact S_x) (hSx_ne : S_x.Nonempty)
    (hSy : IsCompact S_y) (hSy_ne : S_y.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ : ContinuousOn (Function.uncurry ψ) (S_x ×ˢ S_y))
    (hψ_conv : ∀ y ∈ S_y, ConvexOn ℝ S_x (fun x ↦ ψ x y))
    (hψ_conc : ∀ x ∈ S_x, ConcaveOn ℝ S_y (fun y ↦ ψ x y))
    {R_x R_y : ℝ≥0} (hRx : S_x ⊆ Metric.closedBall 0 R_x) (hRy : S_y ⊆ Metric.closedBall 0 R_y)
    {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | t ≤ |gordonPrimalVal S_x S_y ψ G -
          ∫ p, gordonAuxVal S_x S_y ψ p.1 p.2
            ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))|} ≤
      4 * Real.exp (-t ^ 2 /
        (4 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 + √2 * (R_x : ℝ) * (R_y : ℝ) * t)) := by
  let μ₀ := ∫ p, gordonAuxVal S_x S_y ψ p.1 p.2
    ∂((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
  calc (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | t ≤ |gordonPrimalVal S_x S_y ψ G - μ₀|}
      ≤ 2 * ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).real
          {p | t ≤ |gordonAuxVal S_x S_y ψ p.1 p.2 - μ₀|} :=
        cgmt_measureReal_abs_sub_ge_le hSx hSx_ne hSy hSy_ne hψ hψ_conv hψ_conc μ₀ t
    _ ≤ 2 * (2 * Real.exp (-t ^ 2 /
          (4 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 + √2 * (R_x : ℝ) * (R_y : ℝ) * t))) :=
        mul_le_mul_of_nonneg_left
          (measureReal_abs_gordonAuxVal_sub_integral_ge_le
            hSx hSx_ne hSy hSy_ne hψ hRx hRy ht)
          two_pos.le
    _ = 4 * Real.exp (-t ^ 2 /
          (4 * (R_x : ℝ) ^ 2 * (R_y : ℝ) ^ 2 + √2 * (R_x : ℝ) * (R_y : ℝ) * t)) := by ring

end PoincareConcentration

end ProbabilityTheory

end
